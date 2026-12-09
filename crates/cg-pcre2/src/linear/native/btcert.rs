//! JS1 and JS2 for the backtracking JIT's code, proved: the facts the
//! checker's certificate needs (`btcheck::cert_bt`) at each instruction,
//! as a function of the program's layout ([`bt_facts`]), and the proof
//! that they certify the code `btemit::emit` lays out, for every program
//! ([`lemma_bt_cert`]).
//!
//! Each piece of the code starts with constant facts: a charged block
//! head with [`hd`] (the base, the position within the window, the frame
//! top in the region), a block's body and a continuation head with
//! [`bd`] (also a call charged and the credit fallen), a resume template
//! with [`rs`], the backtrack routine with [`hd`], the exits with
//! [`xf`]. A loop head inside a template has [`hd`], or [`lp`] in a
//! repeat, whose push after the loop takes the call charged. The facts
//! within a piece follow from its instructions one by one.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btcheck::{
    Facts, Shape, entry_facts, exit_bt, fsb, ok_bt, shape_ok, sub, succ_bt, transfer,
};
#[cfg(verus_keep_ghost)]
use super::btenc::{
    B_AT, B_END, B_ENDANCHORED, B_FLOOR, B_HI, B_NOTBOL, B_NOTEMPTY, B_NOTEMPTY_ATSTART, B_NOTEOL,
    B_OFFSET, B_UNSET, B_ZERO, V0,
};
#[cfg(verus_keep_ghost)]
use super::btrun::lemma_chain_len;
#[cfg(verus_keep_ghost)]
use super::btscope::vscope;
#[cfg(verus_keep_ghost)]
use super::btsim::{
    BtLay, anchor_insns, anchor_len, b_to, back_insns, bail_pc, bc, body_insns, bt_code_u, cbw,
    cbx, chain_insns, charges_ok, chg_insns, chg_len, cls_insns, cls_len, cml_pk, count_eq,
    ctl_insns, d0, disp_insns, disp_len, fill_insns, fsb_l, goes_to, gset, inst_ok, look_at_insns,
    look_insns, lunits_insns, lut_insns, match_insns, next_insns, nomatch_pc, nsites, nv, pa_len,
    pb_len, peek_insns, peeks, pk_insns, pk_tail, pkw, probe_at, probe_before, push_insns,
    push_len, ref_fit_insns, ref_insns, ref_len, ref_loop_insns, ref_u, ref_ut, refi_insns,
    refi_len, refi_loop_insns, rep_insns, restore_insns, resume_insns, rlw, scal_insns, skip_insns,
    skip_len, skip_rej, snap_insns, srej, start_insns, state_insns, store_insns, straight, takes,
    tmpl, trail_insns, units_insns, unset_ok, ut_insns, ut_len, vec_len, vs_insns, vscan_insns,
    vscan2_insns, vstart, wb_insns, wb_len, zed_insns, zed_len,
};
#[cfg(verus_keep_ghost)]
use super::btsim::{
    blast, bscan_insns, repush_insns, rliw, vend_insns, verb_insns, verb_ok, verb_res_insns, vmark,
};
#[cfg(verus_keep_ghost)]
use super::btsim::{
    gbehind_insns, gmove_insns, group_insns, group_ok, look1_insns, look1_part, mark_res_insns,
    scan_insns,
};
#[cfg(verus_keep_ghost)]
use super::check::{Cond, Insn, simm, target, wf_bt};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split, lemma_rel19, lemma_rel26, rel19, rel26};
#[cfg(verus_keep_ghost)]
use crate::vm::prog::{Anchor, Inst, Look, LookKind, Program, RepeatMode};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{VerbKind, look1_at, verb_kind};

verus! {

broadcast use super::btsim::lemma_bchk_len, super::btsim::lemma_bk, super::btsim::lemma_vs_len;

// ---- The facts ----

/// No facts.
pub(crate) open spec fn nof() -> Facts {
    Facts {
        base: false,
        lt: false,
        le: false,
        nz: false,
        b9: false,
        fc: false,
        fx2: false,
        fr: false,
        ad: false,
        sd: false,
        f167: false,
        f164: false,
        room: false,
        pop: false,
        fx: false,
        g4: false,
        le7: false,
        lk: false,
        a9: false,
        al16: false,
        l15: false,
        f151: false,
        s8: false,
        fresh8: false,
        ch: false,
        paid: false,
        inc: false,
        d10: false,
        f16: false,
        r16: false,
        c64: false,
        u10: false,
        u11: false,
        k10: false,
        k11: false,
        w1: false,
        w12: false,
        e11: false,
        f11: false,
    }
}

/// The facts at an exit: the frame top in the region.
pub(crate) open spec fn xf() -> Facts {
    Facts { fr: true, ..nof() }
}

/// The facts at a charged block head, the backtrack routine and a loop
/// head: the subject's base, the position within the window and the
/// frame top in the region.
pub(crate) open spec fn hd() -> Facts {
    Facts { base: true, le: true, fr: true, ..nof() }
}

/// The facts at a block's body (past its head's charge) and at a
/// continuation head: also a call charged and the credit fallen.
pub(crate) open spec fn bd() -> Facts {
    Facts { ch: true, paid: true, ..hd() }
}

/// The facts at a resume template: the credit fallen (the frame popped).
pub(crate) open spec fn rs() -> Facts {
    Facts { paid: true, ..hd() }
}

/// The facts at a repeat's loop head: a call charged, for the push after
/// the loop.
pub(crate) open spec fn lp() -> Facts {
    Facts { ch: true, ..hd() }
}

/// `f` has no facts of the flags.
pub(crate) open spec fn nofl(f: Facts) -> bool {
    !f.fc && !f.fx2 && !f.f167 && !f.f164 && !f.f151 && !f.s8
}

/// `f` has no facts of x16.
pub(crate) open spec fn no16f(f: Facts) -> bool {
    !f.ad && !f.sd && !f.room && !f.pop && !f.fx && !f.g4 && !f.le7 && !f.lk && !f.a9 && !f.al16
}

/// The checker's conditions at `pc`: its instruction is in the profile,
/// in bounds under its facts, and each of its edges keeps them
/// (`btcheck::cert_bt`'s).
pub(crate) open spec fn lok(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, pc: int) -> bool {
    wf_bt(is[pc]) && ok_bt(fs[pc], is[pc], sh) && succ_bt(is, fs, sh, pc)
}

/// `fs` holds the facts `ft` from `q`.
pub(crate) open spec fn at_f(fs: Seq<Facts>, q: int, ft: Seq<Facts>) -> bool {
    &&& 0 <= q
    &&& q + ft.len() <= fs.len()
    &&& forall|j: int| 0 <= j < ft.len() ==> #[trigger] fs[q + j] == ft[j]
}

/// `n` times the facts `f`.
pub(crate) open spec fn same(n: int, f: Facts) -> Seq<Facts> {
    Seq::new(n as nat, |j: int| f)
}

/// Facts holding `a + b` at `q` hold `a` at `q` and `b` after it.
pub(crate) proof fn lemma_at_f_split(fs: Seq<Facts>, q: int, a: Seq<Facts>, b: Seq<Facts>)
    requires
        at_f(fs, q, a + b),
    ensures
        at_f(fs, q, a),
        at_f(fs, q + a.len(), b),
{
    assert forall|j: int| 0 <= j < a.len() implies #[trigger] fs[q + j] == a[j] by {
        assert((a + b)[j] == a[j]);
    }
    assert forall|j: int| 0 <= j < b.len() implies #[trigger] fs[q + a.len() + j] == b[j] by {
        assert((a + b)[a.len() + j] == b[j]);
        assert(fs[q + (a.len() + j)] == (a + b)[a.len() + j]);
        assert(q + (a.len() + j) == q + a.len() + j);
    }
}

/// What every piece's proof takes of the code and its facts: the code
/// fits the branches' fields, the exits are at 2 and 4 with [`xf`], the
/// backtrack routine has [`hd`], and the layout is the shape's.
pub(crate) open spec fn lctx(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay) -> bool {
    &&& fs.len() == is.len() <= 0x3_FFFF
    &&& exit_bt(is, 2) && exit_bt(is, 4) && exit_bt(is, 6)
    &&& fs[2] == xf() && fs[4] == xf() && fs[6] == xf()
    &&& 8 <= l.back < is.len() && fs[l.back] == hd()
    &&& 1 <= nv(l) <= super::btenc::MAX_VARS
    // The slots and registers (BT-mark: `nv` alone no longer bounds them
    // below once it may count the mark).
    &&& 0 <= l.nslots + l.nregs
    &&& sh.fw as int == 4 + nv(l)
    &&& d0(l) <= sh.bw <= 0x1000
    &&& sh.slo == B_END
    &&& sh.shi as int == d0(l)
    &&& shape_ok(sh)
    &&& 1 <= l.ncl <= 256
    &&& 0 <= l.fb < 0x1000 && 0 <= l.ub < 0x1000
    // BT-scs: a layout that narrows the view holds the whole length in x12.
    &&& l.scs ==> sh.x12
}

/// A branch from `from` to `to`, both in the code, reads back as `to`.
pub(crate) proof fn lemma_br(from: int, to: int)
    requires
        0 <= from < 0x4_0000,
        0 <= to < 0x4_0000,
    ensures
        simm(rel19(from, to), 19) == to - from,
        rel19(from, to) < 0x8_0000,
        simm(rel26(from, to), 26) == to - from,
        rel26(from, to) < 0x400_0000,
        forall|c: Cond| #[trigger] target(from, bc(from, c, to)) == to,
        forall|r: u32, nz: bool| #[trigger] target(from, cbw(from, r, nz, to)) == to,
        forall|r: u32, nz: bool| #[trigger] target(from, cbx(from, r, nz, to)) == to,
        target(from, b_to(from, to)) == to,
{
    lemma_rel19(from, to);
    lemma_rel26(from, to);
}

/// `is` holds `t` at `q`: each instruction of `t` at its place.
proof fn lemma_at(is: Seq<Insn>, q: int, t: Seq<Insn>, j: int)
    requires
        at_code(is, q, t),
        0 <= j < t.len(),
    ensures
        is[q + j] == t[j],
{
}

// ---- The prologue and the charges ----

/// The prologue's facts: the entry's, the exits', and the calls loaded.
/// BT-scs: a layout that narrows the view enters at its stub
/// (`btscs::x12_stub_insns`), and its prologue's loads, which no code
/// reaches, have the calls loaded (`btcheck::x12_ok`'s edges).
pub(crate) open spec fn pro_f(l: BtLay) -> Seq<Facts> {
    seq![
        entry_facts(),
        entry_facts(),
        xf(),
        xf(),
        xf(),
        xf(),
        xf(),
        xf(),
        if l.scs {
            Facts { fresh8: false, ..entry_facts() }
        } else {
            entry_facts()
        },
        Facts { fresh8: false, ..entry_facts() },
    ]
}

/// The exits at 2, 4 and 6 return at once.
pub(crate) proof fn lemma_exits(is: Seq<Insn>, l: BtLay)
    requires
        at_code(is, 0, super::btsim::prologue_insns(l)),
    ensures
        exit_bt(is, 2),
        exit_bt(is, 4),
        exit_bt(is, 6),
{
    let t = super::btsim::prologue_insns(l);
    lemma_at(is, 0, t, 2);
    lemma_at(is, 0, t, 3);
    lemma_at(is, 0, t, 4);
    lemma_at(is, 0, t, 5);
    lemma_at(is, 0, t, 6);
    lemma_at(is, 0, t, 7);
}

/// The prologue is certified, given the first head's facts.
pub(crate) proof fn lemma_pro(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay)
    requires
        lctx(is, fs, sh, l),
        at_code(is, 0, super::btsim::prologue_insns(l)),
        at_f(fs, 0, pro_f(l)),
        10 < is.len(),
        sub(fs[10], hd()),
        0 <= super::btsim::entry_pc(l) < is.len(),
        sub(fs[super::btsim::entry_pc(l)], entry_facts()),
    ensures
        forall|pc: int| 0 <= pc < 10 ==> #[trigger] lok(is, fs, sh, pc),
{
    let t = super::btsim::prologue_insns(l);
    let ft = pro_f(l);
    lemma_br(1, super::btsim::entry_pc(l));
    assert forall|j: int| 0 <= j < 10 implies is[j] == t[j] && fs[j] == ft[j] by {
        lemma_at(is, 0, t, j);
        assert(fs[0 + j] == ft[j]);
    }
    assert(lok(is, fs, sh, 0));
    assert(lok(is, fs, sh, 1));
    assert(lok(is, fs, sh, 2));
    assert(lok(is, fs, sh, 3));
    assert(lok(is, fs, sh, 4));
    assert(lok(is, fs, sh, 5));
    assert(lok(is, fs, sh, 6));
    assert(lok(is, fs, sh, 7));
    assert(lok(is, fs, sh, 8));
    assert(lok(is, fs, sh, 9));
}

/// The facts of a charge from `s`: the charge's flags at its `b.lo`.
pub(crate) open spec fn chg_f(c: int, s: Facts) -> Seq<Facts> {
    if c > 0 {
        seq![s, Facts { s8: true, ..s }]
    } else {
        seq![]
    }
}

/// The facts past a charge from `s`: a call charged, the credit fallen.
pub(crate) open spec fn charged(s: Facts) -> Facts {
    Facts { ch: true, paid: true, ..s }
}

/// A charge of `c` calls at `q` from `s` is certified, given the facts
/// after it.
pub(crate) proof fn lemma_chg(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, c: int, s: Facts)
    requires
        lctx(is, fs, sh, l),
        0 <= c < 0x1000,
        at_code(is, q, chg_insns(q, c)),
        at_f(fs, q, chg_f(c, s)),
        s == hd() || s == rs(),
        c > 0 ==> q + 2 < is.len() && sub(fs[q + 2], charged(s)),
    ensures
        chg_insns(q, c).len() == chg_len(c),
        forall|pc: int| q <= pc < q + chg_len(c) ==> #[trigger] lok(is, fs, sh, pc),
{
    if c > 0 {
        let t = chg_insns(q, c);
        let ft = chg_f(c, s);
        lemma_br(q + 1, bail_pc());
        lemma_at(is, q, t, 0);
        lemma_at(is, q, t, 1);
        assert(fs[q + 0] == ft[0]);
        assert(fs[q + 1] == ft[1]);
        assert(lok(is, fs, sh, q));
        assert(lok(is, fs, sh, q + 1));
    }
}

// ---- The state items ----

/// `fs` has the facts `f` at `lo..hi`.
pub(crate) open spec fn all_f(fs: Seq<Facts>, lo: int, hi: int, f: Facts) -> bool {
    forall|pc: int| lo <= pc < hi ==> #[trigger] fs[pc] == f
}

/// Facts holding [`same`] hold one fact throughout.
pub(crate) proof fn lemma_same(fs: Seq<Facts>, q: int, n: int, f: Facts)
    requires
        at_f(fs, q, same(n, f)),
        0 <= n,
    ensures
        all_f(fs, q, q + n, f),
{
    assert forall|pc: int| q <= pc < q + n implies #[trigger] fs[pc] == f by {
        assert(fs[q + (pc - q)] == same(n, f)[pc - q]);
    }
}

/// A store and its trail charge at `q` ([`store_insns`]) are certified
/// with the facts `s` throughout, given the facts after them.
pub(crate) proof fn lemma_store(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    q: int,
    pre: Seq<Insn>,
    kp: u32,
    t: u32,
    k: int,
    s: Facts,
)
    requires
        lctx(is, fs, sh, l),
        pre.len() == 0 || pre == seq![Insn::LdrBlk { t: 11, k: kp }],
        (kp as int) < sh.bw,
        t == 2 || t == 11,
        B_END <= k < d0(l),
        at_code(is, q, store_insns(q, pre, t, k, l)),
        all_f(fs, q, q + pre.len() + 5, s),
        s == bd(),
        q + pre.len() + 5 < is.len(),
        sub(fs[q + pre.len() + 5], s),
    ensures
        store_insns(q, pre, t, k, l).len() == pre.len() + 5,
        forall|pc: int| q <= pc < q + pre.len() + 5 ==> #[trigger] lok(is, fs, sh, pc),
{
    let m = pre.len() as int;
    let c = q + m + 1;
    let a = pre + seq![Insn::StrBlk { t, k: k as u32 }];
    let tr = trail_insns(c, l);
    assert(store_insns(q, pre, t, k, l) == a + tr);
    lemma_at_code_split(is, q, a, tr);
    lemma_trail(is, fs, sh, l, c, s);
    if m == 1 {
        assert(a == seq![Insn::LdrBlk { t: 11, k: kp }, Insn::StrBlk { t, k: k as u32 }]);
        assert(lok(is, fs, sh, q)) by {
            lemma_at(is, q, a, 0);
        }
        assert(lok(is, fs, sh, q + 1)) by {
            lemma_at(is, q, a, 1);
        }
    } else {
        assert(a == seq![Insn::StrBlk { t, k: k as u32 }]);
        assert(lok(is, fs, sh, q)) by {
            lemma_at(is, q, a, 0);
        }
    }
}

/// A trail charge at `c` ([`trail_insns`]) is certified with the facts
/// `s` throughout, given the facts after it.
proof fn lemma_trail(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, c: int, s: Facts)
    requires
        lctx(is, fs, sh, l),
        at_code(is, c, trail_insns(c, l)),
        all_f(fs, c, c + 4, s),
        s == bd(),
        0 <= c,
        c + 4 < is.len(),
        sub(fs[c + 4], s),
    ensures
        forall|pc: int| c <= pc < c + 4 ==> #[trigger] lok(is, fs, sh, pc),
{
    let tr = trail_insns(c, l);
    lemma_br(c + 1, c + 4);
    lemma_br(c + 3, bail_pc());
    lemma_at(is, c, tr, 0);
    lemma_at(is, c, tr, 1);
    lemma_at(is, c, tr, 2);
    lemma_at(is, c, tr, 3);
    assert(lok(is, fs, sh, c));
    assert(lok(is, fs, sh, c + 1));
    assert(lok(is, fs, sh, c + 2));
    assert(lok(is, fs, sh, c + 3));
}

// ---- Pushes ----

/// The facts of a push from `s`: x16 the frame being pushed, then with
/// room for it.
pub(crate) open spec fn push_f(l: BtLay, s: Facts) -> Seq<Facts> {
    Seq::new(
        push_len(l) as nat,
        |j: int|
            if j == 0 {
                s
            } else if j == 1 {
                Facts { ad: true, ..s }
            } else if j == 2 {
                Facts { ad: true, f167: true, ..s }
            } else {
                Facts { ad: true, room: true, ..s }
            },
    )
}

/// The facts after a push from `s`: the call charged is taken.
pub(crate) open spec fn pushed(s: Facts) -> Facts {
    Facts { ch: false, ..s }
}

/// A snapshot's load or store at `pc`, with the facts `f` there and after
/// it: it keeps them.
#[verifier::spinoff_prover]
proof fn lemma_lok_same(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, pc: int, f: Facts)
    requires
        lctx(is, fs, sh, l),
        0 <= pc,
        pc + 1 < is.len(),
        fs[pc] == f && fs[pc + 1] == f,
        f.room && f.fr && f.le && !f.s8 && !f.u11 && !f.k11 && !f.e11 && !f.f11,
        (is[pc] matches Insn::LdrBlk { t, k } && t == 11 && (k as int) < V0 + nv(l))
            || (is[pc] matches Insn::FrStr { t, k } && t == 11 && 4 <= k && (k as int) < 4 + nv(l)),
    ensures
        lok(is, fs, sh, pc),
{
    let i = is[pc];
    assert(transfer(f, i, false, sh) == f);
}

/// A snapshot of the variables `j..nv` at `q`, with facts `f` that have
/// room for the frame, is certified.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_snap(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, j: int, f: Facts)
    requires
        lctx(is, fs, sh, l),
        0 <= j <= nv(l),
        at_code(is, q, snap_insns(j, nv(l))),
        forall|i: int| 0 <= i <= 2 * (nv(l) - j) ==> #[trigger] fs[q + i] == f,
        q + 2 * (nv(l) - j) < is.len(),
        f.room && f.fr && f.le && !f.s8 && !f.u11 && !f.k11 && !f.e11 && !f.f11,
    ensures
        snap_insns(j, nv(l)).len() == 2 * (nv(l) - j),
        forall|pc: int| q <= pc < q + 2 * (nv(l) - j) ==> #[trigger] lok(is, fs, sh, pc),
    decreases nv(l) - j,
{
    let n = nv(l);
    if j < n {
        let a = seq![Insn::LdrBlk { t: 11, k: (V0 + j) as u32 }, Insn::FrStr { t: 11, k: (4 + j) as u32 }];
        let rest = snap_insns(j + 1, n);
        assert(snap_insns(j, n) == a + rest);
        lemma_at_code_split(is, q, a, rest);
        lemma_at(is, q, a, 0);
        lemma_at(is, q, a, 1);
        assert(fs[q + 0] == f);
        assert(fs[q + 1] == f);
        assert(fs[q + 2] == f);
        lemma_lok_same(is, fs, sh, l, q, f);
        lemma_lok_same(is, fs, sh, l, q + 1, f);
        assert forall|i: int| 0 <= i <= 2 * (n - (j + 1)) implies #[trigger] fs[q + 2 + i] == f by {
            assert(fs[q + (2 + i)] == f);
        }
        lemma_snap(is, fs, sh, l, q + 2, j + 1, f);
    }
}

/// A push for site `st` at `q` from `s`, a call charged and nothing of
/// x16 or the flags known, is certified, given the facts after it.
pub(crate) proof fn lemma_push(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, st: int, s: Facts)
    requires
        lctx(is, fs, sh, l),
        0 <= st < 0x400,
        at_code(is, q, push_insns(q, st, l)),
        at_f(fs, q, push_f(l, s)),
        s == bd() || s == lp(),
        q + push_len(l) < is.len(),
        sub(fs[q + push_len(l)], pushed(s)),
    ensures
        push_insns(q, st, l).len() == push_len(l),
        forall|pc: int| q <= pc < q + push_len(l) ==> #[trigger] lok(is, fs, sh, pc),
{
    let n = nv(l);
    let t = push_insns(q, st, l);
    let ft = push_f(l, s);
    let h = seq![
        Insn::AddImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 7 },
        bc(q + 2, Cond::Hi, bail_pc()),
        Insn::FrStr { t: 13, k: 3 },
        Insn::SubsX13 { imm: l.fb as u32 },
        bc(q + 5, Cond::Lo, bail_pc()),
        Insn::Movz { t: 11, imm: st as u32 },
        Insn::FrStr { t: 11, k: 0 },
        Insn::FrStr { t: 2, k: 1 },
        Insn::FrStr { t: 14, k: 2 },
    ];
    let sn = snap_insns(0, n);
    let tl = seq![Insn::Mov { d: 6, s: 16 }];
    super::btrun::lemma_snap_len(0, n);
    assert(t == h + sn + tl);
    lemma_at_code_split(is, q, h + sn, tl);
    lemma_at_code_split(is, q, h, sn);
    lemma_br(q + 2, bail_pc());
    lemma_br(q + 5, bail_pc());
    let r = Facts { ad: true, room: true, ..s };
    assert forall|j: int| 3 <= j < push_len(l) implies #[trigger] fs[q + j] == r by {
        assert(fs[q + j] == ft[j]);
    }
    assert(fsb(sh) == fsb_l(l));
    assert forall|j: int| 0 <= j < 10 implies #[trigger] lok(is, fs, sh, q + j) by {
        lemma_at(is, q, h, j);
        assert(fs[q + j] == ft[j]);
        assert(fs[q + (j + 1)] == ft[j + 1]);
    }
    assert forall|i: int| 0 <= i <= 2 * (n - 0) implies #[trigger] fs[q + 10 + i] == r by {
        assert(fs[q + (10 + i)] == r);
    }
    lemma_snap(is, fs, sh, l, q + 10, 0, r);
    lemma_at(is, q + 10 + 2 * n, tl, 0);
    assert(lok(is, fs, sh, q + 10 + 2 * n));
    assert forall|pc: int| q <= pc < q + push_len(l) implies #[trigger] lok(is, fs, sh, pc) by {
        if pc < q + 10 {
            assert(lok(is, fs, sh, q + (pc - q)));
        }
    }
}

// ---- The match template ----

/// The match template's facts from `s`.
pub(crate) open spec fn match_f(s: Facts) -> Seq<Facts> {
    Seq::new(
        18,
        |j: int|
            if j == 2 {
                Facts { fx2: true, ..s }
            } else if j == 14 {
                Facts { fc: true, fx2: true, ..s }
            } else if j == 17 {
                Facts { base: false, ..s }
            } else {
                s
            },
    )
}

/// The match template at `q` from [`bd`] is certified.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_match(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        lctx(is, fs, sh, l),
        at_code(is, q, match_insns(q, l)),
        at_f(fs, q, match_f(bd())),
        q + 18 <= l.back,
        vstart(l) < sh.bw,
    ensures
        forall|pc: int| q <= pc < q + 18 ==> #[trigger] lok(is, fs, sh, pc),
{
    let t = match_insns(q, l);
    let ft = match_f(bd());
    lemma_br(q + 2, q + 11);
    lemma_br(q + 4, l.back);
    lemma_br(q + 6, q + 11);
    lemma_br(q + 10, l.back);
    lemma_br(q + 12, q + 15);
    lemma_br(q + 14, l.back);
    assert(fs[q + 0] == ft[0]);
    assert(fs[q + 1] == ft[1]);
    assert(fs[q + 2] == ft[2]);
    assert(fs[q + 3] == ft[3]);
    assert(fs[q + 4] == ft[4]);
    assert(fs[q + 5] == ft[5]);
    assert(fs[q + 6] == ft[6]);
    assert(fs[q + 7] == ft[7]);
    assert(fs[q + 8] == ft[8]);
    assert(fs[q + 9] == ft[9]);
    assert(fs[q + 10] == ft[10]);
    assert(fs[q + 11] == ft[11]);
    assert(fs[q + 12] == ft[12]);
    assert(fs[q + 13] == ft[13]);
    assert(fs[q + 14] == ft[14]);
    assert(fs[q + 15] == ft[15]);
    assert(fs[q + 16] == ft[16]);
    assert(fs[q + 17] == ft[17]);
    lemma_at(is, q, t, 0);
    lemma_at(is, q, t, 1);
    lemma_at(is, q, t, 2);
    lemma_at(is, q, t, 3);
    lemma_at(is, q, t, 4);
    lemma_at(is, q, t, 5);
    lemma_at(is, q, t, 6);
    lemma_at(is, q, t, 7);
    lemma_at(is, q, t, 8);
    lemma_at(is, q, t, 9);
    lemma_at(is, q, t, 10);
    lemma_at(is, q, t, 11);
    lemma_at(is, q, t, 12);
    lemma_at(is, q, t, 13);
    lemma_at(is, q, t, 14);
    lemma_at(is, q, t, 15);
    lemma_at(is, q, t, 16);
    lemma_at(is, q, t, 17);
    assert(lok(is, fs, sh, q + 0));
    assert(lok(is, fs, sh, q + 1));
    assert(lok(is, fs, sh, q + 2));
    assert(lok(is, fs, sh, q + 3));
    assert(lok(is, fs, sh, q + 4));
    assert(lok(is, fs, sh, q + 5));
    assert(lok(is, fs, sh, q + 6));
    assert(lok(is, fs, sh, q + 7));
    assert(lok(is, fs, sh, q + 8));
    assert(lok(is, fs, sh, q + 9));
    assert(lok(is, fs, sh, q + 10));
    assert(lok(is, fs, sh, q + 11));
    assert(lok(is, fs, sh, q + 12));
    assert(lok(is, fs, sh, q + 13));
    assert(lok(is, fs, sh, q + 14));
    assert(lok(is, fs, sh, q + 15));
    assert(lok(is, fs, sh, q + 16));
    assert(lok(is, fs, sh, q + 17));
    assert forall|pc: int| q <= pc < q + 18 implies #[trigger] lok(is, fs, sh, pc) by {
        let j = pc - q;
        assert(pc == q + j);
        assert(0 <= j < 18);
    }
}


// ---- Unit tests ----

/// `s` with the unit's class in w9 and the position before the window's
/// end.
pub(crate) open spec fn fu(s: Facts) -> Facts {
    Facts { lt: true, b9: true, ..s }
}

/// The facts of a class test's compares inside a probe: the class in w9.
pub(crate) open spec fn cb() -> Facts {
    Facts { b9: true, ..bd() }
}

/// The facts class compares run with.
pub(crate) open spec fn chain_ok(f: Facts) -> bool {
    f == fu(bd()) || f == fu(lp()) || f == fu(hd()) || f == cb() || f == fl(bd())
}

/// The class compares from `pc` ([`chain_insns`]) are certified with the
/// facts `f` throughout and after them, given the facts at `to`.
pub(crate) proof fn lemma_chain(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    pc: int,
    ins: Seq<bool>,
    take: bool,
    c: int,
    n: int,
    to: int,
    f: Facts,
)
    requires
        lctx(is, fs, sh, l),
        0 <= c <= n <= 256,
        at_code(is, pc, chain_insns(pc, ins, take, c, n, to)),
        all_f(fs, pc, pc + 2 * count_eq(ins, take, c, n) + 1, f),
        chain_ok(f),
        pc + 2 * count_eq(ins, take, c, n) < is.len(),
        0 <= to < is.len(),
        sub(fs[to], f),
        to >= pc + 2 * count_eq(ins, take, c, n) || (to < pc && f.paid && !fs[to].inc && !fs[to].paid),
    ensures
        chain_insns(pc, ins, take, c, n, to).len() == 2 * count_eq(ins, take, c, n),
        forall|x: int| pc <= x < pc + 2 * count_eq(ins, take, c, n) ==> #[trigger] lok(is, fs, sh, x),
    decreases n - c,
{
    lemma_chain_len(pc, ins, take, c, n, to);
    if c < n {
        if ins[c] == take {
            let a = seq![Insn::CmpImm { n: 9, imm: c as u32 }, bc(pc + 1, Cond::Eq, to)];
            let rest = chain_insns(pc + 2, ins, take, c + 1, n, to);
            assert(chain_insns(pc, ins, take, c, n, to) == a + rest);
            lemma_at_code_split(is, pc, a, rest);
            lemma_chain_len(pc + 2, ins, take, c + 1, n, to);
            lemma_chain2(is, fs, sh, l, pc, c, to, f);
            lemma_chain(is, fs, sh, l, pc + 2, ins, take, c + 1, n, to, f);
        } else {
            lemma_chain(is, fs, sh, l, pc, ins, take, c + 1, n, to, f);
        }
    }
}

/// One class compare at `pc` (`cmp w9, #c; b.eq to`) with the facts `f`
/// at it and after it is certified, given the facts at `to`.
#[verifier::spinoff_prover]
proof fn lemma_chain2(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, pc: int, c: int, to: int, f: Facts)
    requires
        lctx(is, fs, sh, l),
        0 <= c < 256,
        at_code(is, pc, seq![Insn::CmpImm { n: 9, imm: c as u32 }, bc(pc + 1, Cond::Eq, to)]),
        fs[pc] == f && fs[pc + 1] == f && fs[pc + 2] == f,
        chain_ok(f),
        pc + 2 < is.len(),
        0 <= to < is.len(),
        sub(fs[to], f),
        to >= pc + 2 || (to < pc && f.paid && !fs[to].inc && !fs[to].paid),
    ensures
        lok(is, fs, sh, pc),
        lok(is, fs, sh, pc + 1),
{
    let a = seq![Insn::CmpImm { n: 9, imm: c as u32 }, bc(pc + 1, Cond::Eq, to)];
    lemma_br(pc + 1, to);
    lemma_at(is, pc, a, 0);
    lemma_at(is, pc, a, 1);
}

/// A unit test's facts from `s`: the flags of `cmp x2, x1`, the position
/// before the end, then the unit's class.
#[verifier::opaque]
pub(crate) open spec fn ut_f(ins: Seq<bool>, n: int, bb: bool, s: Facts) -> Seq<Facts> {
    Seq::new(
        ut_len(ins, n, bb) as nat,
        |j: int|
            if j == 0 {
                s
            } else if j == 1 {
                Facts { fc: true, fx2: true, ..s }
            } else if j == 2 || count_eq(ins, true, 0, n) >= n {
                Facts { lt: true, ..s }
            } else {
                fu(s)
            },
    )
}

/// A unit test's facts, one by one.
pub(crate) proof fn lemma_ut_f(ins: Seq<bool>, n: int, bb: bool, s: Facts)
    requires
        0 <= n,
    ensures
        ut_f(ins, n, bb, s).len() == ut_len(ins, n, bb) >= 3,
        ut_f(ins, n, bb, s)[0] == s,
        ut_f(ins, n, bb, s)[1] == fcf(s),
        ut_f(ins, n, bb, s)[2] == (Facts { lt: true, ..s }),
        count_eq(ins, true, 0, n) < n ==> forall|j: int| 3 <= j < ut_len(ins, n, bb) ==> #[trigger] ut_f(ins, n, bb, s)[j] == fu(s),
{
    reveal(ut_f);
    super::btrep::lemma_ut_len(0, ins, n, bb, 0);
    super::btrun::lemma_count_split(ins, 0, n);
    let k = count_eq(ins, true, 0, n);
    if k < n {
        let take = takes(ins, n);
        lemma_chain_len(4, ins, take, 0, n, 0);
        lemma_chain_len(4, ins, take, 0, n, 4 + 2 * (if take { k } else { n - k }) + 1);
    }
}

/// The facts after a unit test from `s`: the position moved on.
pub(crate) open spec fn ut_out(s: Facts) -> Facts {
    Facts { nz: true, inc: true, ..s }
}

/// What a unit test at `q` from `s` takes of its code's facts: `s` is a
/// body's or a repeat loop's, the facts after it are kept, and `fail` has
/// facts `s` keeps, forward or back with the credit fallen.
pub(crate) open spec fn ut_pre(fs: Seq<Facts>, q: int, ln: int, fail: int, s: Facts) -> bool {
    &&& q + ln < fs.len()
    &&& sub(fs[q + ln], ut_out(s))
    &&& fail_ok(fs, q, ln, fail, s)
}

/// A unit test or probe at `q` of `ln` words from `s` (a body's or a
/// repeat loop's) may branch to `fail`: its facts are kept, and it is
/// forward or back with the credit fallen.
pub(crate) open spec fn fail_ok(fs: Seq<Facts>, q: int, ln: int, fail: int, s: Facts) -> bool {
    &&& s == bd() || s == lp()
    &&& 0 <= fail < fs.len()
    &&& sub(fs[fail], s)
    &&& fail >= q + ln || (fail < q && s.paid && !fs[fail].inc && !fs[fail].paid)
}

/// A unit test of every class at `q` is certified.
#[verifier::spinoff_prover]
proof fn lemma_ut_all(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, fail: int, s: Facts)
    requires
        lctx(is, fs, sh, l),
        at_code(is, q, seq![Insn::CmpX2X1, bc(q + 1, Cond::Hs, fail), Insn::AddX2]),
        fs[q] == s && fs[q + 1] == (Facts { fc: true, fx2: true, ..s }) && fs[q + 2] == (Facts { lt: true, ..s }),
        ut_pre(fs, q, 3, fail, s),
    ensures
        forall|pc: int| q <= pc < q + 3 ==> #[trigger] lok(is, fs, sh, pc),
{
    let t = seq![Insn::CmpX2X1, bc(q + 1, Cond::Hs, fail), Insn::AddX2];
    lemma_br(q + 1, fail);
    lemma_at(is, q, t, 0);
    lemma_at(is, q, t, 1);
    lemma_at(is, q, t, 2);
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 1));
    assert(lok(is, fs, sh, q + 2));
}

/// A unit test's first four words at `q` are certified: the bound, then
/// the unit's class.
#[verifier::spinoff_prover]
proof fn lemma_ut_head(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, fail: int, s: Facts)
    requires
        lctx(is, fs, sh, l),
        at_code(
            is,
            q,
            seq![
                Insn::CmpX2X1,
                bc(q + 1, Cond::Hs, fail),
                Insn::LdrbSubject { t: 9, m: 2 },
                Insn::LdrbTable { t: 9, b: 5 },
            ],
        ),
        fs[q] == s && fs[q + 1] == (Facts { fc: true, fx2: true, ..s }) && fs[q + 2] == (Facts { lt: true, ..s }),
        fs[q + 3] == fu(s) && fs[q + 4] == fu(s),
        q + 4 < fs.len(),
        fail_ok(fs, q, 4, fail, s),
    ensures
        forall|pc: int| q <= pc < q + 4 ==> #[trigger] lok(is, fs, sh, pc),
{
    let t = seq![
        Insn::CmpX2X1,
        bc(q + 1, Cond::Hs, fail),
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::LdrbTable { t: 9, b: 5 },
    ];
    lemma_br(q + 1, fail);
    lemma_at(is, q, t, 0);
    lemma_at(is, q, t, 1);
    lemma_at(is, q, t, 2);
    lemma_at(is, q, t, 3);
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 1));
    assert(lok(is, fs, sh, q + 2));
    assert(lok(is, fs, sh, q + 3));
}

/// A unit test's last words at `ok`, `b fail` before it when it tests the
/// classes in, are certified.
#[verifier::spinoff_prover]
proof fn lemma_ut_tail(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, ok: int, take: bool, fail: int, s: Facts)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        q + 4 <= ok,
        take ==> q + 4 < ok && is[ok - 1] == b_to(ok - 1, fail) && fs[ok - 1] == fu(s),
        is[ok] == Insn::AddX2,
        fs[ok] == fu(s),
        ut_pre(fs, q, ok - q + 1, fail, s),
    ensures
        take ==> lok(is, fs, sh, ok - 1),
        lok(is, fs, sh, ok),
{
    if take {
        lemma_br(ok - 1, fail);
        assert(lok(is, fs, sh, ok - 1));
    }
    assert(lok(is, fs, sh, ok));
}

/// A unit test's class compares at `h` (`q + 4`, past the bail class's
/// compare), its facts [`fu`] to `ok`.
#[verifier::spinoff_prover]
proof fn lemma_ut_chain(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    q: int,
    ins: Seq<bool>,
    n: int,
    bb: bool,
    take: bool,
    to: int,
    s: Facts,
    ok: int,
    h: int,
)
    requires
        lctx(is, fs, sh, l),
        1 <= n <= 256,
        0 <= q,
        q + 4 <= h,
        count_eq(ins, true, 0, n) < n,
        ok == q + ut_len(ins, n, bb) - 1,
        h + 2 * count_eq(ins, take, 0, n) <= ok,
        at_code(is, h, chain_insns(h, ins, take, 0, n, to)),
        at_f(fs, q, ut_f(ins, n, bb, s)),
        s == bd() || s == lp(),
        ok < is.len(),
        0 <= to < is.len(),
        sub(fs[to], fu(s)),
        to >= h + 2 * count_eq(ins, take, 0, n) || (to < h && s.paid && !fs[to].inc && !fs[to].paid),
    ensures
        forall|x: int| h <= x < h + 2 * count_eq(ins, take, 0, n) ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_ut_f(ins, n, bb, s);
    let ft = ut_f(ins, n, bb, s);
    assert forall|x: int| h <= x <= ok implies #[trigger] fs[x] == fu(s) by {
        assert(fs[q + (x - q)] == ft[x - q]);
    }
    let f = fu(s);
    assert(chain_ok(f));
    lemma_chain(is, fs, sh, l, h, ins, take, 0, n, to, f);
}

/// The bail class's compare at `pc` ([`bchk`]) with the class compares'
/// facts `f` at it and after it is certified: `cmp w9`, then a branch to
/// the bail exit.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_bchk(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, pc: int, n: int, bb: bool, f: Facts)
    requires
        lctx(is, fs, sh, l),
        1 <= n <= 256,
        0 <= pc,
        at_code(is, pc, super::btsim::bchk(pc, n, bb)),
        forall|j: int| 0 <= j <= super::btsim::bk(bb) ==> #[trigger] fs[pc + j] == f,
        chain_ok(f),
        pc + super::btsim::bk(bb) < is.len(),
    ensures
        forall|x: int| pc <= x < pc + super::btsim::bk(bb) ==> #[trigger] lok(is, fs, sh, x),
{
    reveal(super::btsim::bchk);
    reveal(super::btsim::bk);
    if bb {
        let t = super::btsim::bchk(pc, n, bb);
        lemma_br(pc + 1, super::btsim::b3_pc());
        lemma_at(is, pc, t, 0);
        lemma_at(is, pc, t, 1);
        assert(fs[pc + 0] == f && fs[pc + 1] == f && fs[pc + 2] == f);
        assert(lok(is, fs, sh, pc));
        assert(lok(is, fs, sh, pc + 1));
        assert forall|x: int| pc <= x < pc + 2 implies #[trigger] lok(is, fs, sh, x) by {
            assert(x == pc || x == pc + 1);
        }
    }
}

/// The unit test at `q` ([`ut_insns`]) from `s` is certified, given the
/// facts after it and at `fail`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_ut(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    q: int,
    ins: Seq<bool>,
    n: int,
    bb: bool,
    fail: int,
    s: Facts,
)
    requires
        lctx(is, fs, sh, l),
        1 <= n <= 256,
        at_code(is, q, ut_insns(q, ins, n, bb, fail)),
        at_f(fs, q, ut_f(ins, n, bb, s)),
        ut_pre(fs, q, ut_len(ins, n, bb), fail, s),
    ensures
        ut_insns(q, ins, n, bb, fail).len() == ut_len(ins, n, bb),
        ut_len(ins, n, bb) >= 3,
        forall|pc: int| q <= pc < q + ut_len(ins, n, bb) ==> #[trigger] lok(is, fs, sh, pc),
{
    reveal(ut_insns);
    let t = ut_insns(q, ins, n, bb, fail);
    let ft = ut_f(ins, n, bb, s);
    let k = count_eq(ins, true, 0, n);
    lemma_ut_f(ins, n, bb, s);
    super::btrep::lemma_ut_len(q, ins, n, bb, fail);
    super::btrun::lemma_count_split(ins, 0, n);
    if k >= n {
        assert(ut_len(ins, n, bb) == 3);
        assert(t == seq![Insn::CmpX2X1, bc(q + 1, Cond::Hs, fail), Insn::AddX2]);
        assert(fs[q + 0] == ft[0]);
        assert(fs[q + 1] == ft[1]);
        assert(fs[q + 2] == ft[2]);
        lemma_ut_all(is, fs, sh, l, q, fail, s);
    } else {
        let take = takes(ins, n);
        let m = if take {
            k
        } else {
            n - k
        };
        let h4 = q + 4 + super::btsim::bk(bb);
        let ok = h4 + 2 * m + if take {
            1int
        } else {
            0int
        };
        let to = if take {
            ok
        } else {
            fail
        };
        let h = seq![
            Insn::CmpX2X1,
            bc(q + 1, Cond::Hs, fail),
            Insn::LdrbSubject { t: 9, m: 2 },
            Insn::LdrbTable { t: 9, b: 5 },
        ];
        let bc_ = super::btsim::bchk(q + 4, n, bb);
        let cs = chain_insns(h4, ins, take, 0, n, to);
        let tb: Seq<Insn> = if take {
            seq![b_to(ok - 1, fail)]
        } else {
            seq![]
        };
        let tl = seq![Insn::AddX2];
        lemma_chain_len(h4, ins, take, 0, n, to);
        assert(count_eq(ins, take, 0, n) == m);
        assert(t == h + bc_ + cs + tb + tl);
        assert(ut_len(ins, n, bb) == ok - q + 1);
        lemma_at_code_split(is, q, h + bc_ + cs + tb, tl);
        lemma_at_code_split(is, q, h + bc_ + cs, tb);
        lemma_at_code_split(is, q, h + bc_, cs);
        lemma_at_code_split(is, q, h, bc_);
        assert(fs[q + 0] == ft[0]);
        assert(fs[q + 1] == ft[1]);
        assert(fs[q + 2] == ft[2]);
        assert(fs[q + 3] == ft[3]);
        assert(fs[q + 4] == ft[4]);
        lemma_ut_head(is, fs, sh, l, q, fail, s);
        assert forall|j: int| 0 <= j <= super::btsim::bk(bb) implies #[trigger] fs[q + 4 + j] == fu(s) by {
            assert(fs[q + (4 + j)] == ft[4 + j]);
        }
        assert(chain_ok(fu(s)));
        lemma_bchk(is, fs, sh, l, q + 4, n, bb, fu(s));
        assert(fs[q + (ok - q)] == ft[ok - q]);
        assert(fs[q + (ok - 1 - q)] == ft[ok - 1 - q]);
        lemma_ut_chain(is, fs, sh, l, q, ins, n, bb, take, to, s, ok, h4);
        if take {
            lemma_at(is, h4 + 2 * m, tb, 0);
        }
        lemma_at(is, ok, tl, 0);
        lemma_ut_tail(is, fs, sh, l, q, ok, take, fail, s);
        assert forall|pc: int| q <= pc < q + ut_len(ins, n, bb) implies #[trigger] lok(is, fs, sh, pc) by {
            if pc < q + 4 {
            } else if pc < h4 {
            } else if pc < h4 + 2 * m {
            } else if take && pc == ok - 1 {
            } else {
                assert(pc == ok);
            }
        }
    }
}

/// The facts of a local item's unit tests `j..` from [`bd`].
pub(crate) open spec fn units_f(sets: Seq<Seq<bool>>, j: int, n: int, bb: bool) -> Seq<Facts>
    decreases sets.len() - j,
{
    if j >= sets.len() || j < 0 {
        seq![]
    } else {
        ut_f(sets[j], n, bb, bd()) + units_f(sets, j + 1, n, bb)
    }
}

/// A local item's unit tests start with [`bd`].
proof fn lemma_units_first(sets: Seq<Seq<bool>>, j: int, n: int, bb: bool)
    requires
        0 <= j < sets.len(),
        1 <= n,
    ensures
        units_f(sets, j, n, bb).len() > 0,
        units_f(sets, j, n, bb)[0] == bd(),
{
    lemma_ut_f(sets[j], n, bb, bd());
    super::btrep::lemma_ut_len(0, sets[j], n, bb, 0);
    assert(units_f(sets, j, n, bb) == ut_f(sets[j], n, bb, bd()) + units_f(sets, j + 1, n, bb));
}

/// The unit tests `j..` of a local item at `q` ([`units_insns`]), each to
/// `fail`, are certified from [`bd`], given the facts after them.
pub(crate) proof fn lemma_units(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    q: int,
    sets: Seq<Seq<bool>>,
    j: int,
    bb: bool,
    fail: int,
)
    requires
        lctx(is, fs, sh, l),
        0 <= j,
        at_code(is, q, units_insns(q, sets, j, l.ncl, bb, fail)),
        at_f(fs, q, units_f(sets, j, l.ncl, bb)),
        q + units_insns(q, sets, j, l.ncl, bb, fail).len() < is.len(),
        sub(fs[q + units_insns(q, sets, j, l.ncl, bb, fail).len()], bd()),
        fail >= q + units_insns(q, sets, j, l.ncl, bb, fail).len(),
        fail < is.len(),
        fs[fail] == hd(),
    ensures
        units_f(sets, j, l.ncl, bb).len() == units_insns(q, sets, j, l.ncl, bb, fail).len(),
        forall|pc: int| q <= pc < q + units_insns(q, sets, j, l.ncl, bb, fail).len() ==> #[trigger] lok(is, fs, sh, pc),
    decreases sets.len() - j,
{
    let n = l.ncl;
    if j < sets.len() {
        let t = ut_insns(q, sets[j], n, bb, fail);
        let ln = ut_len(sets[j], n, bb);
        lemma_ut_f(sets[j], n, bb, bd());
        super::btrep::lemma_ut_len(q, sets[j], n, bb, fail);
        let rest = units_insns(q + ln, sets, j + 1, n, bb, fail);
        assert(units_insns(q, sets, j, n, bb, fail) == t + rest);
        assert(units_f(sets, j, n, bb) == ut_f(sets[j], n, bb, bd()) + units_f(sets, j + 1, n, bb));
        lemma_at_code_split(is, q, t, rest);
        lemma_at_f_split(fs, q, ut_f(sets[j], n, bb, bd()), units_f(sets, j + 1, n, bb));
        lemma_units(is, fs, sh, l, q + ln, sets, j + 1, bb, fail);
        if j + 1 < sets.len() {
            lemma_units_first(sets, j + 1, n, bb);
            assert(fs[q + ln + 0] == units_f(sets, j + 1, n, bb)[0]);
        }
        lemma_ut(is, fs, sh, l, q, sets[j], n, bb, fail, bd());
    }
}

// ---- One-step lookarounds (BT2a) ----

/// `s` with the cursor x15 in the window and the unit's class in w9.
pub(crate) open spec fn fl(s: Facts) -> Facts {
    Facts { l15: true, b9: true, ..s }
}

/// A one-step lookaround's unit test's facts from `s` ([`lut_insns`]):
/// the flags of `cmp x15, x1`, the cursor before the end, then the unit's
/// class. As many as a unit test's words.
#[verifier::opaque]
pub(crate) open spec fn lut_f(ins: Seq<bool>, n: int, bb: bool, s: Facts) -> Seq<Facts> {
    Seq::new(
        ut_len(ins, n, bb) as nat,
        |j: int|
            if j == 0 {
                s
            } else if j == 1 {
                Facts { f151: true, ..s }
            } else if j == 2 || count_eq(ins, true, 0, n) >= n {
                Facts { l15: true, ..s }
            } else {
                fl(s)
            },
    )
}

/// A one-step lookaround's unit test's facts, one by one.
pub(crate) proof fn lemma_lut_f(ins: Seq<bool>, n: int, bb: bool, s: Facts)
    requires
        0 <= n,
    ensures
        lut_f(ins, n, bb, s).len() == ut_len(ins, n, bb) >= 3,
        lut_f(ins, n, bb, s)[0] == s,
        lut_f(ins, n, bb, s)[1] == (Facts { f151: true, ..s }),
        lut_f(ins, n, bb, s)[2] == (Facts { l15: true, ..s }),
        count_eq(ins, true, 0, n) < n ==> forall|j: int| 3 <= j < ut_len(ins, n, bb) ==> #[trigger] lut_f(ins, n, bb, s)[j] == fl(s),
{
    reveal(lut_f);
    super::btrep::lemma_ut_len(0, ins, n, bb, 0);
}

/// The facts of a one-step lookaround's unit tests `j..` from [`bd`].
pub(crate) open spec fn lunits_f(sets: Seq<Seq<bool>>, j: int, n: int, bb: bool) -> Seq<Facts>
    decreases sets.len() - j,
{
    if j >= sets.len() || j < 0 {
        seq![]
    } else {
        lut_f(sets[j], n, bb, bd()) + lunits_f(sets, j + 1, n, bb)
    }
}

/// The facts of where a one-step lookaround puts the cursor
/// ([`look_at_insns`]) from [`bd`]: a body's, and a lookbehind's guard
/// with the bail class a unit test's ([`lut_f`]) between its two
/// subtractions.
pub(crate) open spec fn look_at_f(look: Look, n: int, bb: bool, w: bool) -> Seq<Facts> {
    match look.kind {
        LookKind::Behind { .. } => if bb {
            if w {
                same(4, bd()) + super::btlookn::wguard_f(look.kind->Behind_max as int, n, bb)
            } else {
                same(5, bd()) + lut_f(gset(n), n, bb, bd()) + seq![bd()]
            }
        } else {
            same(4, bd())
        },
        _ => same(1, bd()),
    }
}

/// The facts of a one-step lookaround's template body ([`look_insns`])
/// from [`bd`]: x2 and the frames are as they were throughout, so every
/// word keeps a body's facts but for the cursor's and the class's. A
/// lookaround the state model runs as a group has a group's
/// ([`group_f`]).
pub(crate) open spec fn look_f(p: Program<u8>, l: BtLay, k: int) -> Seq<Facts> {
    if !look1_part(p, k) {
        group_f(p, l, k)
    } else {
        look1_f(p, l, k)
    }
}

/// [`look_f`] of a one-step lookaround.
pub(crate) open spec fn look1_f(p: Program<u8>, l: BtLay, k: int) -> Seq<Facts> {
    match p.insts@[k] {
        Inst::LookStart { look, .. } => look_at_f(look, l.ncl, l.bail, super::btlookn::look1_wide(p, k)) + lunits_f(l.ins[k + 1], 0, l.ncl, l.bail) + seq![
            bd(),
        ],
        _ => seq![bd()],
    }
}

// ---- Groups (BT-group) ----

/// The facts past a scan's pop (`mov x6, x16`): the frame at x16 in the
/// region, the credit fallen.
pub(crate) open spec fn gf() -> Facts {
    Facts { fx: true, paid: true, ..hd() }
}

/// The facts of a scan ([`scan_insns`]): its loop head has [`hd`] (a back
/// edge's target has neither the advance nor the credit's fall), then the
/// pop guard's facts, then [`gf`].
pub(crate) open spec fn scan_f() -> Seq<Facts> {
    seq![
        hd(),
        Facts { sd: true, ..hd() },
        Facts { sd: true, f164: true, ..hd() },
        Facts { sd: true, f164: true, pop: true, fx: true, ..hd() },
        gf(),
        gf(),
        gf(),
    ]
}

/// A positive lookaround's `LookEnd` past its scan: the site's check, the
/// mark's position loaded and bounded again, then on.
pub(crate) open spec fn gpos_f() -> Seq<Facts> {
    let g = Facts { le: false, ..gf() };
    seq![gf(), gf(), gf(), g, Facts { fc: true, fx2: true, ..g }, Facts { fc: true, fx2: true, ..gf() }]
}

/// An assertion condition's `LookEnd` past its scan (BT-look-cond): the
/// site's check, the match start loaded from the mark's frame and stored,
/// then as [`gpos_f`]'s load, bound and branch (`cend_insns`).
pub(crate) open spec fn cend_f() -> Seq<Facts> {
    let g = Facts { le: false, ..gf() };
    seq![gf(), gf(), gf(), gf(), gf(), g, Facts { fc: true, fx2: true, ..g }, Facts { fc: true, fx2: true, ..gf() }]
}

/// A lookbehind group's move of the position past its push
/// ([`gmove_insns`]), then on.
pub(crate) open spec fn gmove_f() -> Seq<Facts> {
    let m = Facts { le: false, ..rs() };
    seq![rs(), rs(), rs(), m, Facts { fc: true, fx2: true, ..m }, Facts { fc: true, fx2: true, ..rs() }]
}

/// A lookbehind group's start's facts with the wide guard (BT-lbu-c,
/// `btsim::gwide`): the check's, the guard's (`btlookn::wguard_f`), the
/// push's and the move's. Opaque, so that the proofs that unfold
/// [`group_f`] through `body_f` do not carry the guard's facts
/// (`btreccert::lemma_body_end` went past its rlimit with them open).
#[verifier::opaque]
pub(crate) open spec fn gwide_f(l: BtLay, max: u32) -> Seq<Facts> {
    same(5, bd()) + seq![Facts { f151: true, ..bd() }] + super::btlookn::wguard_f(max as int, l.ncl, l.bail) + same(
        super::btsim::rk(l),
        bd(),
    ) + push_f(l, bd()) + gmove_f()
}

/// The facts of a group's start or end ([`group_insns`]). BT-link S2: a
/// recursion layout's link load before a mark's push has [`bd`]'s, and
/// an end's reload of it past the scan [`gf`]'s.
pub(crate) open spec fn group_f(p: Program<u8>, l: BtLay, k: int) -> Seq<Facts> {
    let ld = same(super::btsim::rk(l), bd());
    let rl = same(2 * super::btsim::rk(l), gf());
    match p.insts@[k] {
        Inst::AtomicStart => ld + push_f(l, bd()) + seq![rs()],
        Inst::AtomicEnd => scan_f() + rl + seq![gf(), gf(), gf()],
        Inst::LookStart { look, .. } => match look.kind {
            // BT-lbu-c: with the wide guard's facts ([`gwide_f`]).
            LookKind::Behind { max, .. } => if super::btsim::gwide(l, max) {
                gwide_f(l, max)
            } else {
                same(5, bd()) + seq![Facts { f151: true, ..bd() }] + ld + push_f(l, bd()) + gmove_f()
            },
            _ => ld + push_f(l, bd()) + seq![rs()],
        },
        Inst::LookEnd => if p.insts@[l.dw[k]] matches Inst::LookStart { cond_no, .. } && cond_no is Some {
            // An assertion condition (BT-look-cond): the match start put
            // back past the site's check, then as a positive lookaround.
            scan_f() + rl + cend_f()
        } else if p.insts@[l.dw[k]] matches Inst::LookStart { look, .. } && look.negated {
            scan_f() + rl + seq![gf(), gf(), gf()]
        } else {
            scan_f() + rl + gpos_f()
        },
        _ => seq![bd()],
    }
}

/// The facts of a mark's resume template ([`mark_res_insns`]).
pub(crate) open spec fn mark_res_f(p: Program<u8>, l: BtLay, k: int) -> Seq<Facts> {
    match p.insts@[k] {
        Inst::LookStart { look, cond_no, .. } => if look.negated || cond_no is Some {
            seq![rs()]
        } else {
            chg_f(1, rs()) + seq![bd()]
        },
        _ => chg_f(1, rs()) + seq![bd()],
    }
}

/// A forward `b` at `q` with the facts `f` to a place with [`hd`] is
/// certified.
proof fn lemma_b_on(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, to: int, f: Facts)
    requires
        lctx(is, fs, sh, l),
        0 <= q < to < is.len(),
        is[q] == b_to(q, to),
        fs[q] == f,
        fs[to] == hd(),
        f.base && f.le && f.fr && !f.s8,
    ensures
        lok(is, fs, sh, q),
{
    lemma_br(q, to);
}

/// A scan at `q` ([`scan_insns`]) is certified from [`scan_f`].
#[verifier::spinoff_prover]
proof fn lemma_scan_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, t: int)
    requires
        lctx(is, fs, sh, l),
        0 <= t < 0x400,
        8 <= q,
        at_code(is, q, scan_insns(q, l, t)),
        at_f(fs, q, scan_f()),
        q + 7 < fs.len(),
        fs[q + 7] == gf(),
    ensures
        forall|x: int| q <= x < q + 7 ==> #[trigger] lok(is, fs, sh, x),
{
    let ts = scan_insns(q, l, t);
    let ft = scan_f();
    lemma_br(q + 2, bail_pc());
    lemma_br(q + 6, q);
    assert(fsb(sh) == fsb_l(l));
    assert(fsb_l(l) < 0x1000);
    assert((fsb_l(l) as u32) as int == fsb_l(l));
    assert forall|j: int| 0 <= j < 7 implies fs[q + j] == #[trigger] ft[j] && is[q + j] == ts[j] by {
        lemma_at(is, q, ts, j);
    }
    assert(fs[q + 7] == gf());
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
        assert(fs[q + 0] == ft[0]);
    }
    assert forall|x: int| q <= x < q + 7 implies #[trigger] lok(is, fs, sh, x) by {
        assert(lok(is, fs, sh, q + (x - q)));
    }
}

/// BT-link S2: a recursion layout's link load before a mark's push
/// (`btsim::lk_ld`) at `q` is certified from [`bd`], on to [`bd`].
pub(crate) proof fn lemma_lk_ld_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        q + super::btsim::rk(l) < is.len(),
        at_code(is, q, super::btsim::lk_ld(l)),
        at_f(fs, q, same(super::btsim::rk(l), bd())),
        fs[q + super::btsim::rk(l)] == bd(),
    ensures
        forall|x: int| q <= x < q + super::btsim::rk(l) ==> #[trigger] lok(is, fs, sh, x),
{
    if l.rec {
        lemma_at(is, q, super::btsim::lk_ld(l), 0);
        assert(fs[q + 0] == bd());
        assert(super::btsim::blink(l) < sh.bw);
        assert((super::btsim::blink(l) as u32) as int == super::btsim::blink(l));
        assert(lok(is, fs, sh, q));
        assert forall|x: int| q <= x < q + super::btsim::rk(l) implies #[trigger] lok(is, fs, sh, x) by {
            assert(x == q);
        }
    }
}

/// BT-link S2: a recursion layout's reload of the link from the mark's
/// frame past an end's scan (`btsim::lk_rl`) at `q` is certified from
/// [`gf`], on to [`gf`].
pub(crate) proof fn lemma_lk_rl_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        q + 2 * super::btsim::rk(l) < is.len(),
        at_code(is, q, super::btsim::lk_rl(l)),
        at_f(fs, q, same(2 * super::btsim::rk(l), gf())),
        fs[q + 2 * super::btsim::rk(l)] == gf(),
    ensures
        forall|x: int| q <= x < q + 2 * super::btsim::rk(l) ==> #[trigger] lok(is, fs, sh, x),
{
    if l.rec {
        let t = super::btsim::lk_rl(l);
        lemma_at(is, q, t, 0);
        lemma_at(is, q, t, 1);
        assert(fs[q + 0] == gf());
        assert(fs[q + 1] == gf());
        assert(sh.slo <= super::btsim::blink(l) < sh.shi);
        assert((super::btsim::blink(l) as u32) as int == super::btsim::blink(l));
        assert(lok(is, fs, sh, q));
        assert(lok(is, fs, sh, q + 1));
        assert forall|x: int| q <= x < q + 2 * super::btsim::rk(l) implies #[trigger] lok(is, fs, sh, x) by {
            assert(x == q || x == q + 1);
        }
    }
}

/// BT-recurse-then (#2423): the same reload past a boundary's scan
/// (`btsim::verb_res_insns`' scoped arm) at `q`, certified from [`vgf`],
/// on to [`vgf`].
pub(crate) proof fn lemma_lk_rl_vcert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        q + 2 * super::btsim::rk(l) < is.len(),
        at_code(is, q, super::btsim::lk_rl(l)),
        at_f(fs, q, same(2 * super::btsim::rk(l), vgf())),
        fs[q + 2 * super::btsim::rk(l)] == vgf(),
    ensures
        forall|x: int| q <= x < q + 2 * super::btsim::rk(l) ==> #[trigger] lok(is, fs, sh, x),
{
    if l.rec {
        let t = super::btsim::lk_rl(l);
        lemma_at(is, q, t, 0);
        lemma_at(is, q, t, 1);
        assert(fs[q + 0] == vgf());
        assert(fs[q + 1] == vgf());
        assert(sh.slo <= super::btsim::blink(l) < sh.shi);
        assert((super::btsim::blink(l) as u32) as int == super::btsim::blink(l));
        assert(lok(is, fs, sh, q));
        assert(lok(is, fs, sh, q + 1));
        assert forall|x: int| q <= x < q + 2 * super::btsim::rk(l) implies #[trigger] lok(is, fs, sh, x) by {
            assert(x == q || x == q + 1);
        }
    }
}

/// A group's facts are its words' ([`group_f`], [`group_insns`]), from
/// [`bd`] at a start and [`hd`] at an end (the scan's loop head).
pub(crate) proof fn lemma_group_f_len(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        1 <= nv(l),
        1 <= l.ncl,
    ensures
        group_f(p, l, k).len() == group_insns(p, l, k, q).len(),
        group_f(p, l, k).len() > 0,
        group_f(p, l, k)[0] == (if p.insts@[k] is AtomicEnd || p.insts@[k] is LookEnd {
            hd()
        } else {
            bd()
        }),
{
    super::btrun::lemma_snap_len(0, nv(l));
    let r = super::btsim::rk(l);
    let ld = same(r, bd());
    assert(push_f(l, bd()).len() == push_len(l));
    assert(push_f(l, bd())[0] == bd());
    assert(push_insns(q + r, l.site[k], l).len() == push_len(l));
    if p.insts@[k] is LookStart {
        let look = p.insts@[k]->LookStart_look;
        if look.kind is Behind && super::btsim::gwide(l, look.kind->Behind_max) {
            // BT-lbu-c: the wide guard's facts, one a word.
            lemma_group_f_len_w(p, l, k, q);
        } else if look.kind is Behind {
            assert(push_insns(q + 6 + r, l.site[k], l).len() == push_len(l));
            let a = same(5, bd()) + seq![Facts { f151: true, ..bd() }];
            assert(a.len() == 6);
            assert((a + ld + push_f(l, bd()) + gmove_f())[0] == a[0]);
        } else {
            assert((ld + push_f(l, bd()) + seq![rs()])[0] == bd());
        }
    } else if p.insts@[k] is AtomicStart {
        assert((ld + push_f(l, bd()) + seq![rs()])[0] == bd());
    } else if p.insts@[k] is AtomicEnd || p.insts@[k] is LookEnd {
        assert(scan_f()[0] == hd());
    }
}

/// [`lemma_group_f_len`] for a lookbehind group's start with the wide
/// guard (BT-lbu-c, `btsim::gwide`).
#[verifier::spinoff_prover]
proof fn lemma_group_f_len_w(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        1 <= nv(l),
        1 <= l.ncl,
        p.insts@[k] matches Inst::LookStart { look, .. } && (look.kind matches LookKind::Behind { max, .. }
            && super::btsim::gwide(l, max)),
    ensures
        group_f(p, l, k).len() == group_insns(p, l, k, q).len(),
        group_f(p, l, k)[0] == bd(),
        group_f(p, l, k).len() > 0,
{
    reveal(super::btsim::gwide_insns);
    reveal(gwide_f);
    super::btrun::lemma_snap_len(0, nv(l));
    assert(push_f(l, bd()).len() == push_len(l));
    let max = p.insts@[k]->LookStart_look.kind->Behind_max;
    let no = super::btsim::gno(p, l, k);
    let w = super::btlookn::wguard_len(max as int, l.ncl);
    super::btlookn::lemma_wguard_f_len(q + 6, max, l.ncl, no);
    super::btlookn::lemma_wguard(q + 6, max, l.ncl, no);
    let r = super::btsim::rk(l);
    assert(push_insns(q + 6 + w + r, l.site[k], l).len() == push_len(l));
    assert(super::btsim::lk_ld(l).len() == r);
    let a = same(5, bd()) + seq![Facts { f151: true, ..bd() }];
    assert(a.len() == 6);
    assert((a + super::btlookn::wguard_f(max as int, l.ncl, l.bail) + same(r, bd()) + push_f(l, bd()) + gmove_f())[0]
        == a[0]);
}

/// A group's start or end at `q` ([`group_insns`]) is certified.
#[verifier::spinoff_prover]
proof fn lemma_body_group(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int, e: int)
    requires
        body_pre(is, fs, sh, l, p, k, q, e),
        gno_fwd(p, l, k, e),
        p.insts@[k] is AtomicStart || p.insts@[k] is AtomicEnd || ((p.insts@[k] is LookStart || p.insts@[k] is LookEnd)
            && !look1_part(p, k)),
        !super::btnapl::own_n(p, l, k),
        k + 1 < p.insts@.len() ==> l.heads[k + 1] == e,
        forall|j: int, t: int|
            0 <= j < p.insts@.len() && 0 <= t < p.insts@.len() && #[trigger] goes_to(p.insts@[j], j, t) ==> hd_at(fs, l, t),
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_body_eq(p, l, k, q);
    let t = group_insns(p, l, k, q);
    let ft = group_f(p, l, k);
    assert(body_insns(p, l, k, q) == t);
    assert(body_f(p, l, k) == ft);
    reveal(inst_ok);
    // BT-napl: a non-atomic lookaround's start is laid out as a group's.
    assert(group_ok(p, l, k) || super::btnapl::start_ok(p, l, k));
    let n = p.insts@.len() as int;
    assert(k + 1 < n);
    let nh = l.heads[k + 1];
    assert(nh == e && fs[e] == hd());
    super::btrun::lemma_snap_len(0, nv(l));
    lemma_group_f_len(p, l, k, q);
    assert(fsb(sh) == fsb_l(l));
    if p.insts@[k] is AtomicEnd || p.insts@[k] is LookEnd {
        lemma_group_end(is, fs, sh, l, p, k, q, e);
    } else if p.insts@[k] matches Inst::LookStart { look, .. } && look.kind is Behind {
        lemma_group_behind(is, fs, sh, l, p, k, q, e);
    } else {
        // BT-link S2: the link's load, then the mark's push.
        let r = super::btsim::rk(l);
        let ld = super::btsim::lk_ld(l);
        let pb = push_insns(q + r, l.site[k], l) + seq![b_to(q + r + push_len(l), nh)];
        let pf = push_f(l, bd()) + seq![rs()];
        assert(t == ld + pb);
        assert(ft == same(r, bd()) + pf);
        lemma_at_code_split(is, q, ld, pb);
        lemma_at_f_split(fs, q, same(r, bd()), pf);
        assert(fs[q + r] == pf[0]);
        lemma_lk_ld_cert(is, fs, sh, l, q);
        lemma_split(is, fs, sh, l, q + r, l.site[k], false, nh);
        assert forall|x: int| q <= x < e implies #[trigger] lok(is, fs, sh, x) by {
            if x >= q + r {
                assert(q + r <= x < q + r + push_len(l) + 1);
            }
        }
    }
}

/// A lookbehind group's start at `q` ([`group_insns`]) is certified. The
/// caller hands over the group's code and facts and [`group_ok`], so that
/// this proof unfolds neither [`lemma_body_eq`]'s other templates nor
/// `inst_ok` (BT-ref-iU's changes there took it past the rlimit
/// headroom). Nor does it take [`body_pre`], whose `body_insns` holds
/// every other instruction's template: only the parts it uses.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_group_behind(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int, e: int)
    requires
        lctx(is, fs, sh, l),
        0 <= k < p.insts@.len(),
        l.nslots == 2 * (p.captures + 1) && l.nregs == p.regs as int,
        sh.bw as int == d0(l) + l.data.len(),
        nsites(l) <= 1023,
        8 <= q,
        e <= l.back,
        sub(fs[e], bd()),
        fs[e] == hd(),
        forall|j: int| 0 <= j < p.insts@.len() && goes_to(p.insts@[k], k, j) ==> hd_at(fs, l, j),
        p.insts@[k] matches Inst::LookStart { look, .. } && look.kind is Behind,
        !look1_part(p, k),
        k + 1 < p.insts@.len() ==> l.heads[k + 1] == e,
        at_code(is, q, group_insns(p, l, k, q)),
        at_f(fs, q, group_f(p, l, k)),
        e == q + group_insns(p, l, k, q).len(),
        group_ok(p, l, k) || super::btnapl::start_ok(p, l, k),
        // BT-vlb-u: no variable-length lookbehind (`btnapl::own_n`).
        !super::btvlb::vlb_at(p, k),
        gno_fwd(p, l, k, e),
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    if super::btsim::gwide(l, p.insts@[k]->LookStart_look.kind->Behind_max) {
        // BT-lbu-c: with the wide guard, which needs the bail class (a
        // non-atomic lookbehind's start too, N-lb-w #2402).
        lemma_group_behind_w(is, fs, sh, l, p, k, q, e);
    } else {
        lemma_group_behind_n(is, fs, sh, l, p, k, q, e);
    }
}

/// A lookbehind group's check at `q` (`btsim::gbehind_insns`) is
/// certified from its facts, on to [`bd`] past it. On a prover of its
/// own, apart from [`lemma_group_behind_n`] (BT-mark part 2 headroom).
#[verifier::spinoff_prover]
proof fn lemma_gbehind_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, max: u32, no: int)
    requires
        lctx(is, fs, sh, l),
        8 <= q,
        q + 6 < is.len(),
        0 <= no < is.len(),
        fs[no] == hd(),
        max < 0x1000,
        at_code(is, q, gbehind_insns(q, max, no)),
        at_f(fs, q, same(5, bd()) + seq![Facts { f151: true, ..bd() }]),
        fs[q + 6] == bd(),
    ensures
        forall|j: int| 0 <= j < 6 ==> #[trigger] lok(is, fs, sh, q + j),
{
    let g = gbehind_insns(q, max, no);
    let a = same(5, bd()) + seq![Facts { f151: true, ..bd() }];
    lemma_br(q + 3, no);
    lemma_br(q + 5, no);
    assert(B_FLOOR < sh.bw);
    assert forall|j: int| 0 <= j < 5 implies #[trigger] lok(is, fs, sh, q + j) by {
        lemma_at(is, q, g, j);
        assert(fs[q + j] == a[j]);
        assert(fs[q + (j + 1)] == a[j + 1]);
    }
    lemma_at(is, q, g, 5);
    assert(fs[q + 5] == a[5]);
    assert(lok(is, fs, sh, q + 5));
}

/// A lookbehind group's move into its body at `p0`
/// (`btsim::gmove_insns`) and its branch on to `nh` are certified from
/// [`gmove_f`]. On a prover of its own, apart from
/// [`lemma_group_behind_n`] (BT-mark part 2 headroom).
#[verifier::spinoff_prover]
proof fn lemma_gmove_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p0: int, nh: int)
    requires
        lctx(is, fs, sh, l),
        8 <= p0,
        p0 + 5 < nh < is.len(),
        fs[nh] == hd(),
        at_code(is, p0, gmove_insns(p0)),
        at_code(is, p0 + 5, seq![b_to(p0 + 5, nh)]),
        at_f(fs, p0, gmove_f()),
    ensures
        forall|j: int| 0 <= j < 6 ==> #[trigger] lok(is, fs, sh, p0 + j),
{
    let mv = gmove_insns(p0);
    let tl = seq![b_to(p0 + 5, nh)];
    let gm = gmove_f();
    lemma_br(p0 + 4, bail_pc());
    assert forall|j: int| 0 <= j < 5 implies #[trigger] lok(is, fs, sh, p0 + j) by {
        lemma_at(is, p0, mv, j);
        assert(fs[p0 + j] == gm[j]);
        assert(fs[p0 + (j + 1)] == gm[j + 1]);
    }
    lemma_at(is, p0 + 5, tl, 0);
    assert(fs[p0 + 5] == gm[5]);
    lemma_b_on(is, fs, sh, l, p0 + 5, nh, gm[5]);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] lok(is, fs, sh, p0 + j) by {
        if j == 5 {
            assert(lok(is, fs, sh, p0 + 5));
        }
    }
}

/// A lookbehind's start without the wide guard: its words and facts
/// ([`group_insns`], [`group_f`]), on their own (VS-wany, #1971:
/// headroom only, so that [`lemma_group_behind_n`] does not carry their
/// matches).
proof fn lemma_behind_n_parts(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] matches Inst::LookStart { look, .. } && look.kind is Behind,
        !super::btsim::gwide(l, p.insts@[k]->LookStart_look.kind->Behind_max),
    ensures
        ({
            let max = p.insts@[k]->LookStart_look.kind->Behind_max;
            let r = super::btsim::rk(l);
            let p0 = q + 6 + r + push_len(l);
            &&& group_insns(p, l, k, q) == gbehind_insns(q, max, super::btsim::gno(p, l, k)) + super::btsim::lk_ld(l)
                + push_insns(q + 6 + r, l.site[k], l) + gmove_insns(p0) + seq![b_to(p0 + 5, l.heads[k + 1])]
            &&& group_f(p, l, k) == same(5, bd()) + seq![Facts { f151: true, ..bd() }] + same(r, bd()) + push_f(
                l,
                bd(),
            ) + gmove_f()
        }),
{
}

/// [`lemma_group_behind`] without the wide guard: on a prover of its
/// own, apart from the dispatch (BT-napl's `start_ok` beside BT-lbu-c's
/// guard took the shared query past its rlimit headroom).
#[verifier::spinoff_prover]
proof fn lemma_group_behind_n(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int, e: int)
    requires
        lctx(is, fs, sh, l),
        0 <= k < p.insts@.len(),
        l.nslots == 2 * (p.captures + 1) && l.nregs == p.regs as int,
        sh.bw as int == d0(l) + l.data.len(),
        nsites(l) <= 1023,
        8 <= q,
        e <= l.back,
        sub(fs[e], bd()),
        fs[e] == hd(),
        forall|j: int| 0 <= j < p.insts@.len() && goes_to(p.insts@[k], k, j) ==> hd_at(fs, l, j),
        p.insts@[k] matches Inst::LookStart { look, .. } && look.kind is Behind,
        !look1_part(p, k),
        k + 1 < p.insts@.len() ==> l.heads[k + 1] == e,
        at_code(is, q, group_insns(p, l, k, q)),
        at_f(fs, q, group_f(p, l, k)),
        e == q + group_insns(p, l, k, q).len(),
        group_ok(p, l, k) || super::btnapl::start_ok(p, l, k),
        gno_fwd(p, l, k, e),
        !super::btsim::gwide(l, p.insts@[k]->LookStart_look.kind->Behind_max),
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    hide(push_insns);
    // VS-wany: headroom only; the words and facts through
    // `lemma_behind_n_parts`.
    hide(group_insns);
    hide(group_f);
    let t = group_insns(p, l, k, q);
    let ft = group_f(p, l, k);
    let n = p.insts@.len() as int;
    assert(k + 1 < n);
    let nh = l.heads[k + 1];
    assert(nh == e && fs[e] == hd());
    super::btrun::lemma_snap_len(0, nv(l));
    lemma_group_f_len(p, l, k, q);
    lemma_behind_n_parts(p, l, k, q);
    assert(fsb(sh) == fsb_l(l));
    match p.insts@[k] {
        Inst::LookStart { look, end, cond_no } => {
            if let LookKind::Behind { max, .. } = look.kind {
                let r = super::btsim::rk(l);
                super::btsim::lemma_push_insns_len(q + 6 + r, l.site[k], l);
                assert(goes_to(p.insts@[k], k, end as int + 1));
                assert(hd_at(fs, l, end as int + 1));
                if let Some(tn) = cond_no {
                    // An assertion condition's "no" branch (BT-look-cond).
                    assert(goes_to(p.insts@[k], k, tn as int));
                    assert(hd_at(fs, l, tn as int));
                }
                let no = super::btsim::gno(p, l, k);
                assert(fs[no] == hd());
                let g = gbehind_insns(q, max, no);
                // BT-link S2: the link's load before the push.
                let ld = super::btsim::lk_ld(l);
                let p0 = q + 6 + r + push_len(l);
                let ps = push_insns(q + 6 + r, l.site[k], l);
                let mv = gmove_insns(p0);
                let tl = seq![b_to(p0 + 5, nh)];
                assert(t == g + ld + ps + mv + tl);
                lemma_at_code_split(is, q, g + ld + ps + mv, tl);
                lemma_at_code_split(is, q, g + ld + ps, mv);
                lemma_at_code_split(is, q, g + ld, ps);
                lemma_at_code_split(is, q, g, ld);
                let a = same(5, bd()) + seq![Facts { f151: true, ..bd() }];
                let lf = same(r, bd());
                assert(ft == a + lf + push_f(l, bd()) + gmove_f());
                lemma_at_f_split(fs, q, a + lf + push_f(l, bd()), gmove_f());
                lemma_at_f_split(fs, q, a + lf, push_f(l, bd()));
                lemma_at_f_split(fs, q, a, lf);
                assert(p0 + 5 < e);
                assert(0 <= no < is.len());
                assert(max < 0x1000 && 0 <= l.site[k] < 0x400);
                // VS-wany: headroom only; the words' certificate on a
                // prover of its own, with no program in its context.
                lemma_group_behind_nt(is, fs, sh, l, q, max, no, l.site[k], nh, e);
            }
        },
        _ => {},
    }
}

/// [`lemma_group_behind_n`]'s words from its check on, with no program in
/// its context (VS-wany, #1971: headroom only, as
/// [`lemma_group_behind_wt`]): the check, the push, the move and the
/// branch on.
#[verifier::spinoff_prover]
proof fn lemma_group_behind_nt(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    q: int,
    max: u32,
    no: int,
    site: int,
    nh: int,
    e: int,
)
    requires
        lctx(is, fs, sh, l),
        max < 0x1000,
        8 <= q,
        0 <= site < 0x400,
        fsb(sh) == fsb_l(l),
        at_code(is, q, gbehind_insns(q, max, no)),
        at_code(is, q + 6, super::btsim::lk_ld(l)),
        at_code(is, q + 6 + super::btsim::rk(l), push_insns(q + 6 + super::btsim::rk(l), site, l)),
        at_code(is, q + 6 + super::btsim::rk(l) + push_len(l), gmove_insns(q + 6 + super::btsim::rk(l) + push_len(l))),
        at_code(
            is,
            q + 6 + super::btsim::rk(l) + push_len(l) + 5,
            seq![b_to(q + 6 + super::btsim::rk(l) + push_len(l) + 5, nh)],
        ),
        at_f(fs, q, same(5, bd()) + seq![Facts { f151: true, ..bd() }]),
        at_f(fs, q + 6, same(super::btsim::rk(l), bd())),
        at_f(fs, q + 6 + super::btsim::rk(l), push_f(l, bd())),
        at_f(fs, q + 6 + super::btsim::rk(l) + push_len(l), gmove_f()),
        e == q + 6 + super::btsim::rk(l) + push_len(l) + 6,
        nh == e,
        e <= l.back,
        0 <= no < is.len(),
        fs[no] == hd(),
        fs[e] == hd(),
        sub(fs[e], bd()),
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    let g = gbehind_insns(q, max, no);
    super::btrun::lemma_snap_len(0, nv(l));
    let r = super::btsim::rk(l);
    let p0 = q + 6 + r + push_len(l);
    let mv = gmove_insns(p0);
    let tl = seq![b_to(p0 + 5, nh)];
    let a = same(5, bd()) + seq![Facts { f151: true, ..bd() }];
    lemma_br(q + 3, no);
    lemma_br(q + 5, no);
    lemma_br(p0 + 4, bail_pc());
    assert(fs[q + 6 + r + 0] == push_f(l, bd())[0]);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] lok(is, fs, sh, q + j) by {
        lemma_at(is, q, g, j);
        assert(fs[q + j] == a[j]);
        if j < 5 {
            assert(fs[q + (j + 1)] == a[j + 1]);
        } else if r > 0 {
            assert(fs[q + 6 + 0] == same(r, bd())[0]);
        }
    }
    // BT-link S2: the link's load.
    lemma_lk_ld_cert(is, fs, sh, l, q + 6);
    assert(fs[p0 + 0] == gmove_f()[0]);
    lemma_push(is, fs, sh, l, q + 6 + r, site, bd());
    let gm = gmove_f();
    assert forall|j: int| 0 <= j < 5 implies #[trigger] lok(is, fs, sh, p0 + j) by {
        lemma_at(is, p0, mv, j);
        assert(fs[p0 + j] == gm[j]);
        assert(fs[p0 + (j + 1)] == gm[j + 1]);
    }
    lemma_at(is, p0 + 5, tl, 0);
    assert(fs[p0 + 5] == gm[5]);
    lemma_b_on(is, fs, sh, l, p0 + 5, nh, gm[5]);
    assert forall|x: int| q <= x < e implies #[trigger] lok(is, fs, sh, x) by {
        if x < q + 6 {
            assert(lok(is, fs, sh, q + (x - q)));
        } else if x < q + 6 + r {
        } else if x < p0 {
        } else {
            assert(lok(is, fs, sh, p0 + (x - p0)));
        }
    }
}

/// [`lemma_group_behind`] with the wide guard (BT-lbu-c, `btsim::gwide`):
/// the check, the guard (`btlookn::lemma_wguard_cert`), the push and
/// the move, each certified.
#[verifier::spinoff_prover]
proof fn lemma_group_behind_w(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int, e: int)
    requires
        lctx(is, fs, sh, l),
        0 <= k < p.insts@.len(),
        l.nslots == 2 * (p.captures + 1) && l.nregs == p.regs as int,
        sh.bw as int == d0(l) + l.data.len(),
        nsites(l) <= 1023,
        8 <= q,
        e <= l.back,
        sub(fs[e], bd()),
        fs[e] == hd(),
        forall|j: int| 0 <= j < p.insts@.len() && goes_to(p.insts@[k], k, j) ==> hd_at(fs, l, j),
        p.insts@[k] matches Inst::LookStart { look, .. } && look.kind is Behind,
        !look1_part(p, k),
        k + 1 < p.insts@.len() ==> l.heads[k + 1] == e,
        at_code(is, q, group_insns(p, l, k, q)),
        at_f(fs, q, group_f(p, l, k)),
        e == q + group_insns(p, l, k, q).len(),
        group_ok(p, l, k) || super::btnapl::start_ok(p, l, k),
        gno_fwd(p, l, k, e),
        // BT-lbu-c: the wide guard (`btsim::gwide`).
        super::btsim::gwide(l, p.insts@[k]->LookStart_look.kind->Behind_max),
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    reveal(super::btsim::gwide_insns);
    reveal(gwide_f);
    let t = group_insns(p, l, k, q);
    let ft = group_f(p, l, k);
    let n = p.insts@.len() as int;
    assert(k + 1 < n);
    let nh = l.heads[k + 1];
    assert(nh == e && fs[e] == hd());
    super::btrun::lemma_snap_len(0, nv(l));
    lemma_group_f_len(p, l, k, q);
    assert(fsb(sh) == fsb_l(l));
    match p.insts@[k] {
        Inst::LookStart { look, end, cond_no } => {
            if let LookKind::Behind { max, .. } = look.kind {
                assert(goes_to(p.insts@[k], k, end as int + 1));
                assert(hd_at(fs, l, end as int + 1));
                if let Some(tn) = cond_no {
                    // An assertion condition's "no" branch (BT-look-cond).
                    assert(goes_to(p.insts@[k], k, tn as int));
                    assert(hd_at(fs, l, tn as int));
                }
                let no = super::btsim::gno(p, l, k);
                assert(fs[no] == hd());
                let g = gbehind_insns(q, max, no);
                // BT-lbu-c: the wide guard between the check and the push.
                let w = super::btlookn::wguard_len(max as int, l.ncl);
                let o = 6 + w;
                let wg = super::btlookn::wguard_insns(q + 6, max, l.ncl, no);
                let wf = super::btlookn::wguard_f(max as int, l.ncl, l.bail);
                super::btlookn::lemma_wguard(q + 6, max, l.ncl, no);
                super::btlookn::lemma_wguard_f_len(q + 6, max, l.ncl, no);
                // BT-link S2: the link's load before the push.
                let r = super::btsim::rk(l);
                let ld = super::btsim::lk_ld(l);
                let lf = same(r, bd());
                let p0 = q + o + r + push_len(l);
                let ps = push_insns(q + o + r, l.site[k], l);
                let mv = gmove_insns(p0);
                let tl = seq![b_to(p0 + 5, nh)];
                assert(t == g + wg + ld + ps + mv + tl);
                lemma_at_code_split(is, q, g + wg + ld + ps + mv, tl);
                lemma_at_code_split(is, q, g + wg + ld + ps, mv);
                lemma_at_code_split(is, q, g + wg + ld, ps);
                lemma_at_code_split(is, q, g + wg, ld);
                lemma_at_code_split(is, q, g, wg);
                let a = same(5, bd()) + seq![Facts { f151: true, ..bd() }];
                assert(ft == a + wf + lf + push_f(l, bd()) + gmove_f());
                lemma_at_f_split(fs, q, a + wf + lf + push_f(l, bd()), gmove_f());
                lemma_at_f_split(fs, q, a + wf + lf, push_f(l, bd()));
                lemma_at_f_split(fs, q, a + wf, lf);
                lemma_at_f_split(fs, q, a, wf);
                assert(p0 + 5 < e);
                assert(e <= no) by {
                    reveal(gno_fwd);
                }
                lemma_group_behind_wt(is, fs, sh, l, q, max, no, l.site[k], nh, e);
            }
        },
        _ => {},
    }
}

/// [`lemma_group_behind_w`]'s words from its check on, with no program in
/// its context (BT-lbu-c): the check, the wide guard
/// (`btlookn::lemma_wguard_cert`), the push, the move and the branch on.
#[verifier::spinoff_prover]
proof fn lemma_group_behind_wt(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    q: int,
    max: u32,
    no: int,
    site: int,
    nh: int,
    e: int,
)
    requires
        lctx(is, fs, sh, l),
        l.bail,
        1 <= l.ncl,
        max < 0x1000,
        8 <= q,
        0 <= site < 0x400,
        fsb(sh) == fsb_l(l),
        at_code(is, q, gbehind_insns(q, max, no)),
        at_code(is, q + 6, super::btlookn::wguard_insns(q + 6, max, l.ncl, no)),
        // BT-link S2: the link's load between the guard and the push.
        at_code(is, q + 6 + super::btlookn::wguard_len(max as int, l.ncl), super::btsim::lk_ld(l)),
        at_f(fs, q + 6 + super::btlookn::wguard_len(max as int, l.ncl), same(super::btsim::rk(l), bd())),
        at_code(is, q + 6 + super::btlookn::wguard_len(max as int, l.ncl) + super::btsim::rk(l), push_insns(q + 6 + super::btlookn::wguard_len(max as int, l.ncl) + super::btsim::rk(l), site, l)),
        at_code(is, q + 6 + super::btlookn::wguard_len(max as int, l.ncl) + super::btsim::rk(l) + push_len(l), gmove_insns(q + 6 + super::btlookn::wguard_len(max as int, l.ncl) + super::btsim::rk(l) + push_len(l))),
        at_code(is, q + 6 + super::btlookn::wguard_len(max as int, l.ncl) + super::btsim::rk(l) + push_len(l) + 5, seq![b_to(q + 6 + super::btlookn::wguard_len(max as int, l.ncl) + super::btsim::rk(l) + push_len(l) + 5, nh)]),
        at_f(fs, q, same(5, bd()) + seq![Facts { f151: true, ..bd() }]),
        at_f(fs, q + 6, super::btlookn::wguard_f(max as int, l.ncl, l.bail)),
        at_f(fs, q + 6 + super::btlookn::wguard_len(max as int, l.ncl) + super::btsim::rk(l), push_f(l, bd())),
        at_f(fs, q + 6 + super::btlookn::wguard_len(max as int, l.ncl) + super::btsim::rk(l) + push_len(l), gmove_f()),
        e == q + 6 + super::btlookn::wguard_len(max as int, l.ncl) + super::btsim::rk(l) + push_len(l) + 6,
        nh == e,
        e <= no < is.len(),
        fs[no] == hd(),
        fs[e] == hd(),
        sub(fs[e], bd()),
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    let g = gbehind_insns(q, max, no);
    let w = super::btlookn::wguard_len(max as int, l.ncl);
    let o = 6 + w;
    let wf = super::btlookn::wguard_f(max as int, l.ncl, l.bail);
    super::btlookn::lemma_wguard(q + 6, max, l.ncl, no);
    super::btlookn::lemma_wguard_f_len(q + 6, max, l.ncl, no);
    super::btrun::lemma_snap_len(0, nv(l));
    let r = super::btsim::rk(l);
    let p0 = q + o + r + push_len(l);
    let mv = gmove_insns(p0);
    let tl = seq![b_to(p0 + 5, nh)];
    let a = same(5, bd()) + seq![Facts { f151: true, ..bd() }];
        assert(0 <= no < is.len());
        lemma_br(q + 3, no);
        lemma_br(q + 5, no);
        lemma_br(p0 + 4, bail_pc());
        assert forall|j: int| 0 <= j < 6 implies #[trigger] lok(is, fs, sh, q + j) by {
            lemma_at(is, q, g, j);
            assert(fs[q + j] == a[j]);
            if j < 5 {
                assert(fs[q + (j + 1)] == a[j + 1]);
            } else {
                assert(fs[q + 6 + 0] == wf[0]);
            }
        }
        assert(fs[p0 + 0] == gmove_f()[0]);
        assert(fs[q + o + r + 0] == push_f(l, bd())[0]);
        if r > 0 {
            assert(fs[q + o + 0] == same(r, bd())[0]);
        }
        super::btlookn::lemma_wguard_cert(is, fs, sh, l, q + 6, max, no);
        lemma_lk_ld_cert(is, fs, sh, l, q + o);
        lemma_push(is, fs, sh, l, q + o + r, site, bd());
        let gm = gmove_f();
        assert forall|j: int| 0 <= j < 5 implies #[trigger] lok(is, fs, sh, p0 + j) by {
            lemma_at(is, p0, mv, j);
            assert(fs[p0 + j] == gm[j]);
            assert(fs[p0 + (j + 1)] == gm[j + 1]);
        }
        lemma_at(is, p0 + 5, tl, 0);
        assert(fs[p0 + 5] == gm[5]);
        lemma_b_on(is, fs, sh, l, p0 + 5, nh, gm[5]);
        assert forall|x: int| q <= x < e implies #[trigger] lok(is, fs, sh, x) by {
            if x < q + 6 {
                assert(lok(is, fs, sh, q + (x - q)));
            } else if x < q + o {
                assert(lok(is, fs, sh, x));
            } else if x < q + o + r {
            } else if x < p0 {
            } else {
                assert(lok(is, fs, sh, p0 + (x - p0)));
            }
        }
}

/// [`lemma_group_end_pre`]'s template split into its parts: the scan, the
/// link's reload and the rest, with their facts.
#[verifier::spinoff_prover]
proof fn lemma_group_end_parts(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int, e: int)
    requires
        body_pre(is, fs, sh, l, p, k, q, e),
        p.insts@[k] is AtomicEnd || (p.insts@[k] is LookEnd && !look1_part(p, k)),
        !super::btnapl::own_n(p, l, k),
    ensures
        ({
            let t = group_insns(p, l, k, q);
            let ft = group_f(p, l, k);
            let r = 2 * super::btsim::rk(l);
            let bound = if p.insts@[k] is AtomicEnd {
                l.m0
            } else {
                l.l0
            };
            &&& at_code(is, q, t)
            &&& at_f(fs, q, ft)
            &&& ft.len() == t.len() > 7 + r
            &&& at_code(is, q, scan_insns(q, l, bound))
            &&& at_code(is, q + 7, super::btsim::lk_rl(l))
            &&& at_code(is, q + 7 + r, t.subrange(7 + r, t.len() as int))
            &&& at_f(fs, q, scan_f())
            &&& at_f(fs, q + 7, same(r, gf()))
            &&& at_f(fs, q + 7 + r, ft.subrange(7 + r, ft.len() as int))
            &&& fs[q + 7] == gf()
            &&& fs[q + 7 + r] == gf()
        }),
{
    lemma_body_eq(p, l, k, q);
    let t = group_insns(p, l, k, q);
    let ft = group_f(p, l, k);
    assert(body_insns(p, l, k, q) == t);
    assert(body_f(p, l, k) == ft);
    assert(group_ok(p, l, k)) by {
        reveal(inst_ok);
    }
    lemma_group_f_len(p, l, k, q);
    let atomic = p.insts@[k] is AtomicEnd;
    let bound = if atomic {
        l.m0
    } else {
        l.l0
    };
    let sc = scan_insns(q, l, bound);
    let r = 2 * super::btsim::rk(l);
    let rl = super::btsim::lk_rl(l);
    let rest = t.subrange(7 + r, t.len() as int);
    assert(t.subrange(0, 7) == sc);
    assert(t.subrange(7, 7 + r) =~= rl);
    assert(t =~= sc + rl + rest);
    lemma_at_code_split(is, q, sc + rl, rest);
    lemma_at_code_split(is, q, sc, rl);
    let rf = ft.subrange(7 + r, ft.len() as int);
    assert(ft.subrange(0, 7) == scan_f());
    assert(ft.subrange(7, 7 + r) =~= same(r, gf()));
    assert(ft =~= scan_f() + same(r, gf()) + rf);
    lemma_at_f_split(fs, q, scan_f() + same(r, gf()), rf);
    lemma_at_f_split(fs, q, scan_f(), same(r, gf()));
    assert(fs[q + 7 + r] == rf[0]);
    assert(rf[0] == gf());
    if r > 0 {
        assert(fs[q + 7 + 0] == same(r, gf())[0]);
    }
    assert(fs[q + 7] == gf());
}

/// [`lemma_group_end_pre`]'s site check past the link's reload: its two
/// words are certified (BT-link S3: a prover of its own, for headroom).
#[verifier::spinoff_prover]
proof fn lemma_group_end_site(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int, e: int)
    requires
        body_pre(is, fs, sh, l, p, k, q, e),
        p.insts@[k] is AtomicEnd || (p.insts@[k] is LookEnd && !look1_part(p, k)),
        !super::btnapl::own_n(p, l, k),
    ensures
        lok(is, fs, sh, q + 7 + 2 * super::btsim::rk(l)),
        lok(is, fs, sh, q + 8 + 2 * super::btsim::rk(l)),
{
    hide(body_insns);
    hide(super::btrecurse::rec_insns);
    // Headroom (BT-link S2): `inst_ok` is revealed only for `group_ok`.
    assert(group_ok(p, l, k)) by {
        reveal(inst_ok);
    }
    let r = 2 * super::btsim::rk(l);
    let c7 = q + 7 + r;
    lemma_group_end_words(is, fs, sh, l, p, k, q, e);
    lemma_br(c7 + 1, bail_pc());
    assert(lok(is, fs, sh, c7));
    assert(lok(is, fs, sh, c7 + 1));
}

/// A group end's [`inst_ok`] is [`group_ok`] (for
/// [`lemma_group_end_words`], which reveals no `inst_ok`).
#[verifier::spinoff_prover]
proof fn lemma_end_group_ok(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        inst_ok(p, l, k),
        p.insts@[k] is AtomicEnd || (p.insts@[k] is LookEnd && !look1_part(p, k)),
        !super::btnapl::own_n(p, l, k),
    ensures
        group_ok(p, l, k),
{
    reveal(inst_ok);
}

/// The site check's two words and their facts past a group end's link
/// reload (BT-link S3: for [`lemma_group_end_site`], which unfolds no
/// template).
#[verifier::spinoff_prover]
proof fn lemma_group_end_words(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int, e: int)
    requires
        body_pre(is, fs, sh, l, p, k, q, e),
        p.insts@[k] is AtomicEnd || (p.insts@[k] is LookEnd && !look1_part(p, k)),
        !super::btnapl::own_n(p, l, k),
    ensures
        ({
            let c7 = q + 7 + 2 * super::btsim::rk(l);
            let atomic = p.insts@[k] is AtomicEnd;
            &&& 0 <= c7 && c7 + 2 < is.len() && c7 + 2 < fs.len()
            &&& is[c7] == (Insn::CmpImm {
                n: 9,
                imm: if atomic {
                    (l.l0 - 1) as u32
                } else {
                    l.site[l.dw[k]] as u32
                },
            })
            &&& is[c7 + 1] == bc(c7 + 1, if atomic { Cond::Hi } else { Cond::Ne }, bail_pc())
            &&& fs[c7] == gf() && fs[c7 + 1] == gf() && fs[c7 + 2] == gf()
        }),
{
    hide(body_insns);
    hide(super::btrecurse::rec_insns);
    let t = group_insns(p, l, k, q);
    let ft = group_f(p, l, k);
    // Headroom (BT-X-rep): `inst_ok` is revealed on a prover of its own.
    lemma_end_group_ok(p, l, k);
    lemma_group_f_len(p, l, k, q);
    let r = 2 * super::btsim::rk(l);
    let rest = t.subrange(7 + r, t.len() as int);
    let rf = ft.subrange(7 + r, ft.len() as int);
    lemma_group_end_parts(is, fs, sh, l, p, k, q, e);
    let c7 = q + 7 + r;
    lemma_at(is, q + 7 + r, rest, 0);
    lemma_at(is, q + 7 + r, rest, 1);
    assert(fs[c7 + 1] == rf[1]);
    assert(fs[c7 + 2] == rf[2]);
}

/// [`lemma_group_end`]'s words common to every end: the scan, the link's
/// reload (BT-link S2) and the site's check.
#[verifier::spinoff_prover]
proof fn lemma_group_end_pre(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int, e: int)
    requires
        body_pre(is, fs, sh, l, p, k, q, e),
        p.insts@[k] is AtomicEnd || (p.insts@[k] is LookEnd && !look1_part(p, k)),
        !super::btnapl::own_n(p, l, k),
        k + 1 < p.insts@.len() ==> l.heads[k + 1] == e,
    ensures
        forall|x: int| q <= x < q + 9 + 2 * super::btsim::rk(l) ==> #[trigger] lok(is, fs, sh, x),
{
    // Headroom (BT-link S3): the body's words come from
    // `lemma_group_end_parts` and the site's check from
    // `lemma_group_end_site`, so no template is unfolded here.
    hide(body_insns);
    hide(super::btrecurse::rec_insns);
    // BT-skipname: headroom only; `inst_ok`'s verb arm is not read here.
    hide(super::btskipn::skipn_ok);
    // Headroom (BT-link S2): `inst_ok` is revealed only for `group_ok`.
    assert(group_ok(p, l, k)) by {
        reveal(inst_ok);
    }
    let bound = if p.insts@[k] is AtomicEnd {
        l.m0
    } else {
        l.l0
    };
    let r = 2 * super::btsim::rk(l);
    // Headroom (BT-link S2): the concatenations on a prover of their own.
    lemma_group_end_parts(is, fs, sh, l, p, k, q, e);
    lemma_scan_cert(is, fs, sh, l, q, bound);
    lemma_lk_rl_cert(is, fs, sh, l, q + 7);
    lemma_group_end_site(is, fs, sh, l, p, k, q, e);
    let c7 = q + 7 + r;
    assert forall|x: int| q <= x < c7 + 2 implies #[trigger] lok(is, fs, sh, x) by {
        if x >= q + 7 && x < c7 {
            assert(x == q + 7 || x == q + 8);
        }
        if x >= c7 {
            assert(x == c7 || x == c7 + 1);
        }
    }
}

/// The words and facts of a template from `o` on, and those before it
/// (BT-link S2: keeps [`lemma_group_end`] off the concatenations).
proof fn lemma_at_tail(is: Seq<Insn>, fs: Seq<Facts>, q: int, t: Seq<Insn>, ft: Seq<Facts>, o: int)
    requires
        at_code(is, q, t),
        at_f(fs, q, ft),
        0 <= o <= t.len(),
        o <= ft.len(),
    ensures
        at_code(is, q + o, t.subrange(o, t.len() as int)),
        at_f(fs, q + o, ft.subrange(o, ft.len() as int)),
        forall|j: int| 0 <= j < o ==> #[trigger] fs[q + j] == ft[j],
{
    assert forall|j: int| 0 <= j < t.len() - o implies #[trigger] is[q + o + j] == t.subrange(o, t.len() as int)[j] by {
        assert(is[q + (o + j)] == t[o + j]);
    }
    assert forall|j: int| 0 <= j < ft.len() - o implies #[trigger] fs[q + o + j] == ft.subrange(o, ft.len() as int)[j] by {
        assert(fs[q + (o + j)] == ft[o + j]);
    }
}

/// An `AtomicEnd` or a group lookaround's `LookEnd` at `q`
/// ([`group_insns`]) is certified: the scan, the site's check, then on.
#[verifier::spinoff_prover]
proof fn lemma_group_end(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int, e: int)
    requires
        body_pre(is, fs, sh, l, p, k, q, e),
        p.insts@[k] is AtomicEnd || (p.insts@[k] is LookEnd && !look1_part(p, k)),
        !super::btnapl::own_n(p, l, k),
        k + 1 < p.insts@.len() ==> l.heads[k + 1] == e,
        forall|j: int, t: int|
            0 <= j < p.insts@.len() && 0 <= t < p.insts@.len() && #[trigger] goes_to(p.insts@[j], j, t) ==> hd_at(fs, l, t),
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_body_eq(p, l, k, q);
    let t = group_insns(p, l, k, q);
    let ft = group_f(p, l, k);
    assert(body_insns(p, l, k, q) == t);
    assert(body_f(p, l, k) == ft);
    reveal(inst_ok);
    assert(group_ok(p, l, k));
    let n = p.insts@.len() as int;
    assert(k + 1 < n);
    let nh = l.heads[k + 1];
    assert(nh == e && fs[e] == hd());
    lemma_group_f_len(p, l, k, q);
    {
        {
            // An end: the scan, the site's check, then on.
            let atomic = p.insts@[k] is AtomicEnd;
            // BT-link S2: past the scan, the link's reload (`lk_rl`),
            // `r` words, then the site's check.
            let r = 2 * super::btsim::rk(l);
            let rest = t.subrange(7 + r, t.len() as int);
            let rf = ft.subrange(7 + r, ft.len() as int);
            lemma_at_tail(is, fs, q, t, ft, 7 + r);
            assert(ft.subrange(7, 7 + r) =~= same(r, gf()));
            assert(rf[0] == gf());
            assert(fs[q + 7 + r] == rf[0]);
            if r > 0 {
                assert(ft[7] == ft.subrange(7, 7 + r)[0]);
            }
            assert(fs[q + 7] == ft[7]);
            assert(fs[q + 7] == gf());
            let c7 = q + 7 + r;
            lemma_group_end_pre(is, fs, sh, l, p, k, q, e);
            let cnd = !atomic && (p.insts@[l.dw[k]] matches Inst::LookStart { cond_no, .. } && cond_no is Some);
            let neg = !atomic && (p.insts@[l.dw[k]] matches Inst::LookStart { look, .. } && look.negated);
            if cnd {
                // An assertion condition (BT-look-cond, `cend_insns`).
                lemma_group_cend(is, fs, sh, l, p, k, q, e);
                assert forall|x: int| q <= x < e implies #[trigger] lok(is, fs, sh, x) by {
                    if x < c7 + 2 {
                        if x >= c7 {
                            assert(x == c7 || x == c7 + 1);
                        }
                    }
                }
            } else if atomic || neg {
                let to = if atomic {
                    nh
                } else {
                    l.back
                };
                lemma_at(is, q + 7 + r, rest, 2);
                assert(fs[c7 + 2] == rf[2]);
                lemma_b_on(is, fs, sh, l, c7 + 2, to, gf());
                assert forall|x: int| q <= x < e implies #[trigger] lok(is, fs, sh, x) by {
                    if x >= c7 {
                        assert(x == c7 || x == c7 + 1 || x == c7 + 2);
                    }
                }
            } else {
                lemma_br(c7 + 4, bail_pc());
                assert(lok(is, fs, sh, c7 + 2)) by {
                    lemma_at(is, q + 7 + r, rest, 2);
                    assert(fs[c7 + 2] == rf[2]);
                    assert(fs[c7 + 3] == rf[3]);
                }
                assert(lok(is, fs, sh, c7 + 3)) by {
                    lemma_at(is, q + 7 + r, rest, 3);
                    assert(fs[c7 + 3] == rf[3]);
                    assert(fs[c7 + 4] == rf[4]);
                }
                assert(lok(is, fs, sh, c7 + 4)) by {
                    lemma_at(is, q + 7 + r, rest, 4);
                    assert(fs[c7 + 4] == rf[4]);
                    assert(fs[c7 + 5] == rf[5]);
                }
                lemma_at(is, q + 7 + r, rest, 5);
                assert(fs[c7 + 5] == rf[5]);
                lemma_b_on(is, fs, sh, l, c7 + 5, nh, rf[5]);
                assert forall|x: int| q <= x < e implies #[trigger] lok(is, fs, sh, x) by {
                    if x >= c7 {
                        assert(x == c7 || x == c7 + 1 || x == c7 + 2 || x == c7 + 3 || x == c7 + 4 || x == c7 + 5);
                    }
                }
            }
        }
    }
}

/// An assertion condition's `LookEnd` at `q` past its scan and site check
/// ([`cend_insns`] at `q + 9`, BT-look-cond) is certified from
/// [`cend_f`]: the frame load and the start's store with the frame at x16,
/// then the position's load and bound, then on.
#[verifier::spinoff_prover]
proof fn lemma_group_cend(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int, e: int)
    requires
        body_pre(is, fs, sh, l, p, k, q, e),
        p.insts@[k] is LookEnd && !look1_part(p, k),
        !super::btnapl::own_n(p, l, k),
        p.insts@[l.dw[k]] matches Inst::LookStart { cond_no, .. } && cond_no is Some,
        k + 1 < p.insts@.len() ==> l.heads[k + 1] == e,
        forall|j: int, t: int|
            0 <= j < p.insts@.len() && 0 <= t < p.insts@.len() && #[trigger] goes_to(p.insts@[j], j, t) ==> hd_at(fs, l, t),
    ensures
        forall|x: int| q + 9 + 2 * super::btsim::rk(l) <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_body_eq(p, l, k, q);
    let t = group_insns(p, l, k, q);
    let ft = group_f(p, l, k);
    assert(body_insns(p, l, k, q) == t);
    assert(body_f(p, l, k) == ft);
    reveal(inst_ok);
    assert(group_ok(p, l, k));
    let n = p.insts@.len() as int;
    let j0 = l.dw[k];
    let nh = l.heads[k + 1];
    assert(nh == e && fs[e] == hd());
    lemma_group_f_len(p, l, k, q);
    let to = super::btsim::ctgt(p, l, j0);
    // BT-link S2: past the scan, the link's reload (`r` words).
    let r = 2 * super::btsim::rk(l);
    let pre = scan_insns(q, l, l.l0) + super::btsim::lk_rl(l) + seq![
        Insn::CmpImm { n: 9, imm: l.site[j0] as u32 },
        bc(q + 8 + r, Cond::Ne, bail_pc()),
    ];
    let ce = super::btsim::cend_insns(q + 9 + r, l, to);
    assert(t == pre + ce);
    lemma_at_code_split(is, q, pre, ce);
    let cf = cend_f();
    let pf = scan_f() + same(r, gf());
    assert(ft =~= pf + cf);
    lemma_at_f_split(fs, q, pf, cf);
    match p.insts@[j0] {
        Inst::LookStart { look, end, cond_no } => {
            let tn = cond_no->0 as int;
            if look.negated {
                assert(goes_to(p.insts@[j0], j0, tn));
                assert(hd_at(fs, l, tn));
                assert(to == l.heads[tn]);
            } else {
                assert(end as int == k);
                assert(to == nh);
            }
        },
        _ => {},
    }
    assert(fs[to] == hd());
    assert(0 <= to < is.len());
    assert(fsb(sh) == fsb_l(l));
    let q9 = q + 9 + r;
    assert(pf.len() == 7 + r);
    lemma_br(q9 + 4, bail_pc());
    lemma_br(q9 + 5, to);
    assert forall|i: int| 0 <= i < 6 implies #[trigger] lok(is, fs, sh, q9 + i) by {
        lemma_at(is, q9, ce, i);
        assert(fs[(q + 7 + r) + (i + 2)] == cf[i + 2]);
        if i < 5 {
            assert(fs[(q + 7 + r) + (i + 3)] == cf[i + 3]);
        }
    }
    assert forall|x: int| q9 <= x < e implies #[trigger] lok(is, fs, sh, x) by {
        assert(lok(is, fs, sh, q9 + (x - q9)));
    }
}

// ---- (*ACCEPT) (BT-accept) ----

/// The facts of an `(*ACCEPT)`'s template (`btsim::accept_insns`): at the
/// top level the match test's, inside a lookaround its `LookEnd`'s, the
/// scan and the site's check, then a negative lookaround's branch back, or
/// the match start put back and on ([`cend_f`]).
pub(crate) open spec fn accept_f(p: Program<u8>, l: BtLay, k: int) -> Seq<Facts> {
    let j = l.dw[k];
    if j == k && !super::btsim::acc_norec(p) {
        acc_rec_f()
    } else if j == k {
        match_f(bd()) + drain_f()
    } else if p.insts@[j] matches Inst::LookStart { look, cond_no, .. } && look.negated && cond_no is None {
        scan_f() + seq![gf(), gf(), gf()]
    } else {
        scan_f() + cend_f()
    }
}

/// An `(*ACCEPT)`'s facts are its words', and start with [`bd`] (the
/// match test) or [`hd`] (the scan's loop head).
proof fn lemma_accept_f_len(p: Program<u8>, l: BtLay, k: int, q: int)
    ensures
        accept_f(p, l, k).len() == super::btsim::accept_insns(p, l, k, q).len(),
        accept_f(p, l, k).len() > 0,
        accept_f(p, l, k)[0] == bd() || accept_f(p, l, k)[0] == hd(),
{
    let j = l.dw[k];
    let f = accept_f(p, l, k);
    if j != k {
        assert(f[0] == scan_f()[0]);
    } else if !super::btsim::acc_norec(p) {
        super::btsim::lemma_acc_rec_len(q, l, l.heads[super::btsim::acc_tgt(p, l)]);
        assert(f[0] == bd());
    } else {
        assert(f[0] == match_f(bd())[0]);
    }
}

/// The facts of an `(*ACCEPT)`'s template at the top level in a program
/// with recursion (BT-accept-rec, #1771, `btsim::acc_rec_insns`): the
/// level and the count from [`bd`], the scan's round holding the call
/// the body's head charged (`btreccert::round_fc`), for the push back of
/// the call's mark ([`repush_f`]) and the branch to its group's end; with
/// none, x15 past the round's failed pop guard, the repush loop
/// (`btreccert::rloop_f`) and the match test from [`hd`].
pub(crate) open spec fn acc_rec_f() -> Seq<Facts> {
    seq![bd(), lp(), lp()] + super::btreccert::round_fc(true) + repush_f() + seq![rs(), lp(), lp()]
        + super::btreccert::rloop_f() + match_f(hd()) + drain_f()
}

/// The facts of the drain (`btsim::drain_insns`): its loop head has
/// [`hd`], then the pop guard's facts, then [`gf`] past the pop.
pub(crate) open spec fn drain_f() -> Seq<Facts> {
    seq![
        hd(),
        Facts { sd: true, ..hd() },
        Facts { sd: true, f164: true, ..hd() },
        Facts { sd: true, f164: true, pop: true, fx: true, ..hd() },
        gf(),
    ]
}

/// The drain at `q` (`btsim::drain_insns`) is certified from
/// [`drain_f`]: its back edge is taken past the pop, which lowered the
/// credit.
#[verifier::spinoff_prover]
proof fn lemma_drain_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        lctx(is, fs, sh, l),
        8 <= q,
        q + 5 <= l.back,
        at_code(is, q, super::btsim::drain_insns(q, l)),
        at_f(fs, q, drain_f()),
    ensures
        forall|x: int| q <= x < q + 5 ==> #[trigger] lok(is, fs, sh, x),
{
    let ts = super::btsim::drain_insns(q, l);
    let ft = drain_f();
    lemma_br(q + 2, l.back);
    lemma_br(q + 4, q);
    assert(fsb(sh) == fsb_l(l));
    assert(fsb_l(l) < 0x1000);
    assert((fsb_l(l) as u32) as int == fsb_l(l));
    assert forall|j: int| 0 <= j < 5 implies fs[q + j] == #[trigger] ft[j] && is[q + j] == ts[j] by {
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
        assert(fs[q + 0] == ft[0]);
    }
    assert forall|x: int| q <= x < q + 5 implies #[trigger] lok(is, fs, sh, x) by {
        assert(lok(is, fs, sh, q + (x - q)));
    }
}

/// `(*ACCEPT)`'s test at the top level at `q` (`btsim::acc_top_insns`)
/// from [`bd`] is certified, as the match template is ([`lemma_match`]):
/// its `ENDANCHORED` exit goes to the drain at `q + 18`
/// ([`lemma_drain_cert`]). From [`hd`] too (BT-accept-rec, #1771: past
/// the repush loop of `btsim::acc_rec_insns`), as the facts `s`.
#[verifier::spinoff_prover]
proof fn lemma_acc_top_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, s: Facts)
    requires
        lctx(is, fs, sh, l),
        s == bd() || s == hd(),
        at_code(is, q, super::btsim::acc_top_insns(q, l)),
        at_f(fs, q, match_f(s) + drain_f()),
        8 <= q,
        q + 23 <= l.back,
        vstart(l) < sh.bw,
    ensures
        forall|pc: int| q <= pc < q + 23 ==> #[trigger] lok(is, fs, sh, pc),
{
    let t = super::btsim::acc_top_insns(q, l);
    let ft = match_f(s);
    let dr = super::btsim::drain_insns(q + 18, l);
    assert(t =~= t.subrange(0, 18) + dr);
    lemma_at_code_split(is, q, t.subrange(0, 18), dr);
    lemma_at_f_split(fs, q, ft, drain_f());
    lemma_drain_cert(is, fs, sh, l, q + 18);
    assert(fs[q + 18] == hd());
    lemma_br(q + 2, q + 11);
    lemma_br(q + 4, l.back);
    lemma_br(q + 6, q + 11);
    lemma_br(q + 10, l.back);
    lemma_br(q + 12, q + 15);
    lemma_br(q + 14, q + 18);
    assert(fs[q + 0] == ft[0]);
    assert(fs[q + 1] == ft[1]);
    assert(fs[q + 2] == ft[2]);
    assert(fs[q + 3] == ft[3]);
    assert(fs[q + 4] == ft[4]);
    assert(fs[q + 5] == ft[5]);
    assert(fs[q + 6] == ft[6]);
    assert(fs[q + 7] == ft[7]);
    assert(fs[q + 8] == ft[8]);
    assert(fs[q + 9] == ft[9]);
    assert(fs[q + 10] == ft[10]);
    assert(fs[q + 11] == ft[11]);
    assert(fs[q + 12] == ft[12]);
    assert(fs[q + 13] == ft[13]);
    assert(fs[q + 14] == ft[14]);
    assert(fs[q + 15] == ft[15]);
    assert(fs[q + 16] == ft[16]);
    assert(fs[q + 17] == ft[17]);
    lemma_at(is, q, t, 0);
    lemma_at(is, q, t, 1);
    lemma_at(is, q, t, 2);
    lemma_at(is, q, t, 3);
    lemma_at(is, q, t, 4);
    lemma_at(is, q, t, 5);
    lemma_at(is, q, t, 6);
    lemma_at(is, q, t, 7);
    lemma_at(is, q, t, 8);
    lemma_at(is, q, t, 9);
    lemma_at(is, q, t, 10);
    lemma_at(is, q, t, 11);
    lemma_at(is, q, t, 12);
    lemma_at(is, q, t, 13);
    lemma_at(is, q, t, 14);
    lemma_at(is, q, t, 15);
    lemma_at(is, q, t, 16);
    lemma_at(is, q, t, 17);
    assert(lok(is, fs, sh, q + 0));
    assert(lok(is, fs, sh, q + 1));
    assert(lok(is, fs, sh, q + 2));
    assert(lok(is, fs, sh, q + 3));
    assert(lok(is, fs, sh, q + 4));
    assert(lok(is, fs, sh, q + 5));
    assert(lok(is, fs, sh, q + 6));
    assert(lok(is, fs, sh, q + 7));
    assert(lok(is, fs, sh, q + 8));
    assert(lok(is, fs, sh, q + 9));
    assert(lok(is, fs, sh, q + 10));
    assert(lok(is, fs, sh, q + 11));
    assert(lok(is, fs, sh, q + 12));
    assert(lok(is, fs, sh, q + 13));
    assert(lok(is, fs, sh, q + 14));
    assert(lok(is, fs, sh, q + 15));
    assert(lok(is, fs, sh, q + 16));
    assert(lok(is, fs, sh, q + 17));
    assert forall|pc: int| q <= pc < q + 23 implies #[trigger] lok(is, fs, sh, pc) by {
        let j = pc - q;
        assert(pc == q + j);
        assert(0 <= j < 23);
    }
}

/// An `(*ACCEPT)`'s template at the top level in a program with recursion
/// at `q` (BT-accept-rec, #1771, `btsim::acc_rec_insns`) is certified
/// from [`acc_rec_f`]: the level and the count, the scan's round
/// (`btreccert::lemma_round_cert_c` with the call charged), the call's
/// mark put back ([`lemma_repush_cert`]) and the branch to its group's
/// end, a head; with none, x15, the repush loop
/// (`btreccert::lemma_rloop_cert`) and the match test from [`hd`]
/// ([`lemma_acc_top_cert`]).
#[verifier::spinoff_prover]
proof fn lemma_acc_rec_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, to: int)
    requires
        lctx(is, fs, sh, l),
        8 <= q,
        q + 60 <= l.back,
        vstart(l) < sh.bw,
        0 <= l.c0 < 0x100 && 0 <= l.e0 < 0x100 && 1 <= l.m0 <= 0x100,
        at_code(is, q, super::btsim::acc_rec_insns(q, l, to)),
        at_f(fs, q, acc_rec_f()),
        0 <= to < is.len(),
        fs[to] == hd(),
    ensures
        forall|x: int| q <= x < q + 60 ==> #[trigger] lok(is, fs, sh, x),
{
    reveal(super::btsim::acc_rec_insns);
    let a = super::btsim::vlv_insns();
    let sr = super::btrecurse::scan_round(q + 3, l, q + 25);
    let rp = repush_insns(q + 20, l);
    let mid = seq![b_to(q + 24, to), Insn::LdrBlk { t: 15, k: B_ZERO }, Insn::SubImm { d: 15, n: 15, imm: 1 }];
    let rl = super::btrecurse::repush_loop(q + 27, l, q + 37);
    let at = super::btsim::acc_top_insns(q + 37, l);
    let fa = seq![bd(), lp(), lp()];
    let fr = super::btreccert::round_fc(true);
    let fm = seq![rs(), lp(), lp()];
    let fl = super::btreccert::rloop_f();
    let ft = match_f(hd()) + drain_f();
    assert(super::btsim::acc_rec_insns(q, l, to) == a + sr + rp + mid + rl + at);
    assert(acc_rec_f() == fa + fr + repush_f() + fm + fl + ft);
    lemma_at_code_split(is, q, a + sr + rp + mid + rl, at);
    lemma_at_code_split(is, q, a + sr + rp + mid, rl);
    lemma_at_code_split(is, q, a + sr + rp, mid);
    lemma_at_code_split(is, q, a + sr, rp);
    lemma_at_code_split(is, q, a, sr);
    lemma_at_f_split(fs, q, fa + fr + repush_f() + fm + fl, ft);
    lemma_at_f_split(fs, q, fa + fr + repush_f() + fm, fl);
    lemma_at_f_split(fs, q, fa + fr + repush_f(), fm);
    lemma_at_f_split(fs, q, fa + fr, repush_f());
    lemma_at_f_split(fs, q, fa, fr);
    // The level and the count: loads and a subtraction into x15 and x14.
    assert forall|j: int| 0 <= j < 3 implies fs[q + j] == fa[j] && is[q + j] == #[trigger] a[j] by {
        lemma_at(is, q, a, j);
    }
    assert(fs[q + 3] == fr[0]);
    assert(B_ZERO < sh.bw);
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 1));
    assert(lok(is, fs, sh, q + 2));
    // The round, its found and none targets.
    assert(fs[q + 20] == repush_f()[0]);
    assert(fs[q + 25] == fm[1]);
    super::btreccert::lemma_round_cert_c(is, fs, sh, l, q + 3, q + 25, true);
    assert(fs[q + 24] == fm[0]);
    lemma_repush_cert(is, fs, sh, l, q + 20);
    lemma_at(is, q + 24, mid, 0);
    lemma_b_hd(is, fs, sh, l, q + 24, to, rs());
    // With none: x15 from the zero word less one, the repush loop.
    lemma_at(is, q + 24, mid, 1);
    lemma_at(is, q + 24, mid, 2);
    assert(fs[q + 26] == fm[2]);
    assert(fs[q + 27] == fl[0]);
    assert(lok(is, fs, sh, q + 25));
    assert(lok(is, fs, sh, q + 26));
    assert(fs[q + 37] == ft[0]);
    assert(ft[0] == hd());
    super::btreccert::lemma_rloop_cert(is, fs, sh, l, q + 27, q + 37);
    lemma_acc_top_cert(is, fs, sh, l, q + 37, hd());
    assert forall|x: int| q <= x < q + 60 implies #[trigger] lok(is, fs, sh, x) by {
        if x < q + 3 {
            assert(x == q || x == q + 1 || x == q + 2);
        } else if x == q + 24 || x == q + 25 || x == q + 26 {
        }
    }
}

/// An `(*ACCEPT)` at `q` (`btsim::accept_insns`) is certified: the match
/// test, or the scan, the site's check, and a negative lookaround's
/// branch back or the start's store and on, as a `LookEnd`'s.
#[verifier::spinoff_prover]
proof fn lemma_body_accept(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int, e: int)
    requires
        body_pre(is, fs, sh, l, p, k, q, e),
        crate::vm::spec::accept_at(p, k),
        forall|j: int, t: int|
            0 <= j < p.insts@.len() && 0 <= t < p.insts@.len() && #[trigger] goes_to(p.insts@[j], j, t) ==> hd_at(fs, l, t),
        forall|j: int| 0 <= j < p.insts@.len() && #[trigger] l.chg[j] > 0 ==> hd_at(fs, l, j),
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_body_eq(p, l, k, q);
    assert(body_insns(p, l, k, q) == super::btsim::accept_insns(p, l, k, q));
    assert(body_f(p, l, k) == accept_f(p, l, k));
    reveal(inst_ok);
    assert(super::btsim::accept_ok(p, l, k));
    if l.dw[k] == k && !super::btsim::acc_norec(p) {
        // BT-accept-rec: the called group's end, a charged head.
        assert(super::btsim::acc_rec_ok(p, l));
        assert(l.chg[super::btsim::acc_tgt(p, l)] > 0);
        lemma_accept_rec_cert(is, fs, sh, l, p, k, q, e);
        return;
    }
    lemma_accept_cert(is, fs, sh, l, p, k, q, e);
}

/// [`lemma_body_accept`]'s words at the top level in a program with
/// recursion (BT-accept-rec, #1771), on a prover of its own.
#[verifier::spinoff_prover]
proof fn lemma_accept_rec_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int, e: int)
    requires
        lctx(is, fs, sh, l),
        0 <= k < p.insts@.len(),
        l.nslots == 2 * (p.captures + 1) && l.nregs == p.regs as int,
        sh.bw as int == d0(l) + l.data.len(),
        nsites(l) <= 1023,
        8 <= q,
        l.dw[k] == k && !super::btsim::acc_norec(p),
        super::btsim::acc_rec_ok(p, l),
        at_code(is, q, super::btsim::accept_insns(p, l, k, q)),
        at_f(fs, q, accept_f(p, l, k)),
        e == q + super::btsim::accept_insns(p, l, k, q).len(),
        e <= l.back,
        hd_at(fs, l, super::btsim::acc_tgt(p, l)),
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    let to = l.heads[super::btsim::acc_tgt(p, l)];
    super::btsim::lemma_acc_rec_len(q, l, to);
    assert(super::btsim::accept_insns(p, l, k, q) == super::btsim::acc_rec_insns(q, l, to));
    assert(accept_f(p, l, k) == acc_rec_f());
    assert(vstart(l) < sh.bw);
    lemma_acc_rec_cert(is, fs, sh, l, q, to);
}

/// [`lemma_body_accept`]'s words, from the template and its facts alone
/// (no [`body_insns`] or [`inst_ok`] in its context), on a prover of its
/// own for rlimit headroom.
#[verifier::spinoff_prover]
proof fn lemma_accept_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int, e: int)
    requires
        lctx(is, fs, sh, l),
        0 <= k < p.insts@.len(),
        l.nslots == 2 * (p.captures + 1) && l.nregs == p.regs as int,
        sh.bw as int == d0(l) + l.data.len(),
        nsites(l) <= 1023,
        8 <= q,
        crate::vm::spec::accept_at(p, k),
        super::btsim::accept_ok(p, l, k),
        at_code(is, q, super::btsim::accept_insns(p, l, k, q)),
        at_f(fs, q, accept_f(p, l, k)),
        e == q + super::btsim::accept_insns(p, l, k, q).len(),
        e <= l.back,
        sub(fs[e], bd()),
        !straight(p.insts@[k]) ==> fs[e] == hd(),
        forall|j: int, t: int|
            0 <= j < p.insts@.len() && 0 <= t < p.insts@.len() && #[trigger] goes_to(p.insts@[j], j, t) ==> hd_at(fs, l, t),
        // The top level in a program with recursion is
        // [`lemma_accept_rec_cert`]'s (BT-accept-rec).
        !(l.dw[k] == k && !super::btsim::acc_norec(p)),
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    let t = super::btsim::accept_insns(p, l, k, q);
    let ft = accept_f(p, l, k);
    lemma_accept_f_len(p, l, k, q);
    let j0 = l.dw[k];
    if j0 == k {
        assert(t == super::btsim::acc_top_insns(q, l));
        assert(vstart(l) < sh.bw);
        lemma_acc_top_cert(is, fs, sh, l, q, bd());
        return;
    }
    let sc = scan_insns(q, l, super::btnapla::acc_t(l));
    let rest = t.subrange(7, t.len() as int);
    assert(t.subrange(0, 7) == sc);
    assert(t =~= sc + rest);
    lemma_at_code_split(is, q, sc, rest);
    let rf = ft.subrange(7, ft.len() as int);
    assert(ft.subrange(0, 7) == scan_f());
    assert(ft =~= scan_f() + rf);
    lemma_at_f_split(fs, q, scan_f(), rf);
    assert(fs[q + 7] == rf[0]);
    lemma_scan_cert(is, fs, sh, l, q, super::btnapla::acc_t(l));
    lemma_br(q + 8, bail_pc());
    assert(lok(is, fs, sh, q + 7)) by {
        lemma_at(is, q, t, 7);
        assert(fs[q + 8] == rf[1]);
    }
    assert(lok(is, fs, sh, q + 8)) by {
        lemma_at(is, q, t, 8);
        assert(fs[q + 9] == rf[2]);
    }
    if p.insts@[j0] matches Inst::LookStart { look, cond_no, .. } && look.negated && cond_no is None {
        lemma_at(is, q, t, 9);
        assert(fs[q + 9] == rf[2]);
        assert(e == q + 10);
        lemma_b_on(is, fs, sh, l, q + 9, l.back, gf());
        assert forall|x: int| q <= x < e implies #[trigger] lok(is, fs, sh, x) by {
            if x >= q + 7 {
                assert(x == q + 7 || x == q + 8 || x == q + 9);
            }
        }
        return;
    }
    let to = super::btsim::ctgt(p, l, j0);
    let pre = scan_insns(q, l, super::btnapla::acc_t(l)) + seq![
        Insn::CmpImm { n: 9, imm: l.site[j0] as u32 },
        bc(q + 8, Cond::Ne, bail_pc()),
    ];
    let ce = super::btsim::cend_insns(q + 9, l, to);
    assert(t == pre + ce);
    lemma_at_code_split(is, q, pre, ce);
    let cf = cend_f();
    match p.insts@[j0] {
        Inst::LookStart { look, end, cond_no } => {
            if look.negated {
                let tn = cond_no->0 as int;
                assert(goes_to(p.insts@[j0], j0, tn));
                assert(hd_at(fs, l, tn));
                assert(to == l.heads[tn]);
            } else {
                assert(goes_to(p.insts@[j0], j0, end + 1));
                assert(hd_at(fs, l, end + 1));
                assert(to == l.heads[end + 1]);
            }
        },
        _ => {},
    }
    assert(fs[to] == hd());
    assert(0 <= to < is.len());
    assert(fsb(sh) == fsb_l(l));
    lemma_br(q + 13, bail_pc());
    lemma_br(q + 14, to);
    assert forall|i: int| 0 <= i < 6 implies #[trigger] lok(is, fs, sh, q + 9 + i) by {
        lemma_at(is, q + 9, ce, i);
        assert(fs[q + 7 + (i + 2)] == cf[i + 2]);
        if i < 5 {
            assert(fs[q + 7 + (i + 3)] == cf[i + 3]);
        }
    }
    assert forall|x: int| q <= x < e implies #[trigger] lok(is, fs, sh, x) by {
        if x >= q + 9 {
            assert(lok(is, fs, sh, q + 9 + (x - q - 9)));
        } else if x >= q + 7 {
            assert(x == q + 7 || x == q + 8);
        }
    }
}

/// A mark's resume template at `q` ([`mark_res_insns`]) is certified
/// from [`rs`]: back to the head past a negative lookaround's `LookEnd`
/// (the credit fell with the pop), else a charge and back to the
/// backtrack routine.
#[verifier::spinoff_prover]
proof fn lemma_res_mark(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int)
    requires
        lctx(is, fs, sh, l),
        0 <= k < p.insts@.len(),
        p.insts@[k] is AtomicStart || p.insts@[k] is LookStart,
        p.insts@[k] matches Inst::LookStart { end, .. } ==> hd_at(fs, l, end as int + 1),
        p.insts@[k] matches Inst::LookStart { cond_no: Some(t), .. } ==> hd_at(fs, l, t as int),
        l.back < q,
        q == l.res[l.site[k]],
        at_code(is, q, resume_insns(p, l, k)),
        at_f(fs, q, res_f(p, l, k)),
        q + resume_insns(p, l, k).len() <= is.len(),
    ensures
        res_f(p, l, k).len() == resume_insns(p, l, k).len() >= 1,
        res_f(p, l, k)[0] == rs(),
        forall|x: int| q <= x < q + resume_insns(p, l, k).len() ==> #[trigger] lok(is, fs, sh, x),
{
    reveal(resume_insns);
    reveal(res_f);
    let r = resume_insns(p, l, k);
    let rf = res_f(p, l, k);
    assert(r == mark_res_insns(p, l, k, q));
    assert(rf == mark_res_f(p, l, k));
    let neg = p.insts@[k] matches Inst::LookStart { look, .. } && look.negated;
    let cnd = p.insts@[k] matches Inst::LookStart { cond_no, .. } && cond_no is Some;
    if neg {
        let e1 = p.insts@[k]->LookStart_end as int + 1;
        lemma_at(is, q, r, 0);
        assert(fs[q + 0] == rf[0]);
        lemma_b_hd(is, fs, sh, l, q, l.heads[e1], rs());
    } else if cnd {
        // A positive assertion condition's "no" branch (BT-look-cond).
        let tn = p.insts@[k]->LookStart_cond_no->0 as int;
        lemma_at(is, q, r, 0);
        assert(fs[q + 0] == rf[0]);
        lemma_b_hd(is, fs, sh, l, q, l.heads[tn], rs());
    } else {
        let c = chg_insns(q, 1);
        let tl = seq![b_to(q + 2, l.back)];
        assert(r == c + tl);
        lemma_at_code_split(is, q, c, tl);
        lemma_at_f_split(fs, q, chg_f(1, rs()), seq![bd()]);
        assert(fs[q + 2] == bd());
        lemma_chg(is, fs, sh, l, q, 1, rs());
        lemma_at(is, q + 2, tl, 0);
        assert(fs[q + 2 + 0] == seq![bd()][0]);
        lemma_b_hd(is, fs, sh, l, q + 2, l.back, bd());
        assert forall|x: int| q <= x < q + r.len() implies #[trigger] lok(is, fs, sh, x) by {
            if x < q + 2 {
            } else {
                assert(x == q + 2);
            }
        }
    }
}

// ---- Verbs (BT-verbs) ----

/// The facts past a boundary scan's pop: [`gf`] with the call the resume
/// charged, held for the push back of the boundary's frame.
pub(crate) open spec fn vgf() -> Facts {
    Facts { fx: true, ..bd() }
}

/// The facts of a boundary's scan ([`bscan_insns`]): its loop head holds
/// the call charged ([`lp`]), then the pop guard's facts, then [`vgf`].
pub(crate) open spec fn bscan_f() -> Seq<Facts> {
    seq![
        lp(),
        Facts { sd: true, ..lp() },
        Facts { sd: true, f164: true, ..lp() },
        Facts { sd: true, f164: true, pop: true, fx: true, ..lp() },
        vgf(),
        vgf(),
        vgf(),
    ]
}

/// The facts of the boundary's frame put back ([`repush_insns`]): the push
/// guard's, the call charged taken by `mov x6, x16`.
pub(crate) open spec fn repush_f() -> Seq<Facts> {
    seq![vgf(), Facts { ad: true, ..bd() }, Facts { ad: true, f167: true, ..bd() }, Facts { ad: true, room: true, ..bd() }]
}

/// The facts of a verb's body ([`verb_insns`]): a mark-setting verb's
/// store (BT-mark part 3, `btsim::mark_insns`), then its push and on.
/// Opaque, as `btsim::verb_insns` is: the proofs that unfold every
/// body's facts ([`body_f`]) do not carry its two shapes.
#[verifier::opaque]
pub(crate) open spec fn verb_f(p: Program<u8>, l: BtLay, k: int) -> Seq<Facts> {
    // BT-recurse-then (#2423): the link's load before the push.
    if crate::vm::spec::mark_name(p, k) is Some {
        same(7, bd()) + same(super::btsim::rk(l), bd()) + push_f(l, bd()) + seq![rs()]
    } else {
        same(super::btsim::rk(l), bd()) + push_f(l, bd()) + seq![rs()]
    }
}

/// [`verb_f`] is as long as the verb's body (`btsim::verb_insns`), from
/// [`bd`].
proof fn lemma_verb_f(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        1 <= nv(l),
    ensures
        verb_f(p, l, k).len() == verb_insns(p, l, k, q).len(),
        verb_f(p, l, k)[0] == bd(),
{
    reveal(verb_f);
    super::btsim::lemma_verb_insns(p, l, k, q);
    super::btrun::lemma_snap_len(0, nv(l));
    assert((push_f(l, bd()) + seq![rs()])[0] == push_f(l, bd())[0]);
}

/// The facts of a verb's resume template ([`verb_res_insns`]).
pub(crate) open spec fn verb_res_f(p: Program<u8>, l: BtLay, k: int) -> Seq<Facts> {
    let vk = crate::vm::spec::verb_kind_m(p, k);
    if vk == Some(VerbKind::Branch) || vk == Some(VerbKind::GroupEnd) || vk == Some(VerbKind::Mark) {
        chg_f(1, rs()) + seq![bd()]
    } else if super::btscope::vscope_m(p, l.ctx, k) >= 0 {
        // BT-recurse-then (#2423): the link's reload past the scan.
        chg_f(1, rs()) + bscan_f() + same(2 * super::btsim::rk(l), vgf()) + repush_f() + seq![rs()]
    } else if !crate::vm::spec::no_recurse(p) {
        // BT-recurse-v (`btsim::vrec_insns`): the scan's round holds the
        // call the resume charged, for the push back of the call's mark;
        // its end with none past a pop guard that failed.
        chg_f(1, rs()) + same(3, lp()) + super::btreccert::round_fc(true) + repush_f() + seq![rs()] + same(
            if vk == Some(VerbKind::Skip) {
                4
            } else {
                3
            },
            lp(),
        )
    } else {
        chg_f(1, rs()) + same(
            if vk == Some(VerbKind::Skip) {
                4
            } else {
                3
            },
            bd(),
        )
    }
}

/// A boundary's scan at `q` ([`bscan_insns`]) is certified from
/// [`bscan_f`].
#[verifier::spinoff_prover]
proof fn lemma_bscan_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, t: int)
    requires
        lctx(is, fs, sh, l),
        0 <= t < 0x400,
        8 <= q,
        at_code(is, q, bscan_insns(q, l, t)),
        at_f(fs, q, bscan_f()),
        q + 7 < fs.len(),
        fs[q + 7] == vgf(),
    ensures
        forall|x: int| q <= x < q + 7 ==> #[trigger] lok(is, fs, sh, x),
{
    let ts = bscan_insns(q, l, t);
    let ft = bscan_f();
    lemma_br(q + 2, bail_pc());
    lemma_br(q + 6, q);
    assert(fsb(sh) == fsb_l(l));
    assert(fsb_l(l) < 0x1000);
    assert((fsb_l(l) as u32) as int == fsb_l(l));
    assert forall|j: int| 0 <= j < 7 implies fs[q + j] == #[trigger] ft[j] && is[q + j] == ts[j] by {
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
        assert(fs[q + 0] == ft[0]);
    }
    assert forall|x: int| q <= x < q + 7 implies #[trigger] lok(is, fs, sh, x) by {
        assert(lok(is, fs, sh, q + (x - q)));
    }
}

/// The boundary's frame put back at `q` ([`repush_insns`]) is certified
/// from [`repush_f`], [`rs`] after it.
#[verifier::spinoff_prover]
proof fn lemma_repush_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        lctx(is, fs, sh, l),
        8 <= q,
        at_code(is, q, repush_insns(q, l)),
        at_f(fs, q, repush_f()),
        q + 4 < fs.len(),
        fs[q + 4] == rs(),
    ensures
        forall|x: int| q <= x < q + 4 ==> #[trigger] lok(is, fs, sh, x),
{
    let ts = repush_insns(q, l);
    let ft = repush_f();
    lemma_br(q + 2, bail_pc());
    assert(fsb(sh) == fsb_l(l));
    assert(fsb_l(l) < 0x1000);
    assert((fsb_l(l) as u32) as int == fsb_l(l));
    assert forall|j: int| 0 <= j < 4 implies fs[q + j] == #[trigger] ft[j] && is[q + j] == ts[j] by {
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
    assert(lok(is, fs, sh, q + 3));
    assert forall|x: int| q <= x < q + 4 implies #[trigger] lok(is, fs, sh, x) by {
        assert(lok(is, fs, sh, q + (x - q)));
    }
}

/// A verb's end at `q` ([`vend_insns`]) is certified from [`bd`], or from
/// [`lp`] (BT-recurse-v, past a scan's failed pop guard): stores into
/// result words, a data word's load, the no-match exit.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_vend_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, skip: bool, dw: int, f: Facts)
    requires
        lctx(is, fs, sh, l),
        8 <= q,
        d0(l) <= dw < sh.bw,
        f == bd() || f == lp(),
        at_code(is, q, vend_insns(q, skip, dw)),
        at_f(fs, q, same(vend_insns(q, skip, dw).len() as int, f)),
    ensures
        forall|x: int| q <= x < q + vend_insns(q, skip, dw).len() ==> #[trigger] lok(is, fs, sh, x),
{
    let ts = vend_insns(q, skip, dw);
    let n = ts.len() as int;
    lemma_br(q + n - 1, nomatch_pc());
    assert(B_END < B_AT && B_AT < d0(l));
    assert forall|j: int| 0 <= j < n implies fs[q + j] == f && is[q + j] == #[trigger] ts[j] by {
        lemma_at(is, q, ts, j);
    }
    assert forall|x: int| q <= x < q + n implies #[trigger] lok(is, fs, sh, x) by {
        let j = x - q;
        assert(is[q + j] == ts[j]);
        if j + 1 < n {
            assert(fs[q + (j + 1)] == f);
        }
    }
}

/// The group tests `gs[i..]` of a condition at `a` (BT-cond,
/// `btsim::clist_insns`) are certified with [`bd`] throughout, given
/// facts within [`bd`] past them (a "yes" head's [`hd`], or BT-scs's
/// bounds) and within [`hd`] at the "no" head.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_clist_cert(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    a: int,
    gs: Seq<u32>,
    i: int,
    yes: int,
    no: int,
)
    requires
        lctx(is, fs, sh, l),
        0 <= a,
        0 <= i <= gs.len(),
        yes == a + 6 * (gs.len() - i),
        at_code(is, a, super::btsim::clist_insns(a, gs, i, yes, no)),
        all_f(fs, a, yes, bd()),
        yes <= l.back,
        sub(fs[yes], bd()),
        0 <= no < is.len(),
        sub(fs[no], hd()),
        forall|j: int| 0 <= j < gs.len() ==> V0 + 2 * (#[trigger] gs[j]) + 1 < sh.bw,
    ensures
        forall|pc: int| a <= pc < yes ==> #[trigger] lok(is, fs, sh, pc),
    decreases gs.len() - i,
{
    if i < gs.len() {
        let g = gs[i] as int;
        let last = i == gs.len() - 1;
        let t = super::btsim::clist_insns(a, gs, i, yes, no);
        let h = super::btsim::cgrp_insns(a, g, last, yes, no);
        let rest = super::btsim::clist_insns(a + 6, gs, i + 1, yes, no);
        assert(t == h + rest);
        lemma_at_code_split(is, a, h, rest);
        lemma_clist_cert(is, fs, sh, l, a + 6, gs, i + 1, yes, no);
        let skip = if last {
            no
        } else {
            a + 6
        };
        lemma_br(a + 2, skip);
        lemma_br(a + 5, no);
        lemma_br(a + 5, yes);
        assert(V0 + 2 * g + 1 < sh.bw);
        assert forall|j: int| 0 <= j < 6 implies #[trigger] lok(is, fs, sh, a + j) by {
            lemma_at(is, a, h, j);
            assert(fs[a + j] == bd());
            if j + 1 < 6 {
                assert(fs[a + j + 1] == bd());
            } else if !last {
                assert(fs[a + 6] == bd());
            }
        }
        assert forall|pc: int| a <= pc < yes implies #[trigger] lok(is, fs, sh, pc) by {
            if pc < a + 6 {
                assert(lok(is, fs, sh, a + (pc - a)));
            }
        }
    }
}

/// A condition at `q` ([`cond_insns`], BT-cond) is certified.
#[verifier::spinoff_prover]
proof fn lemma_body_cond(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int, e: int)
    requires
        body_pre(is, fs, sh, l, p, k, q, e),
        p.insts@[k] is Cond,
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] inst_ok(p, l, j),
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_body_eq(p, l, k, q);
    reveal(inst_ok);
    if crate::vm::spec::cond_r_inst(p.insts@[k]) {
        // BT-cond-R: a recursion condition's scan, compare and repushes.
        let cond = p.insts@[k]->cond;
        let no = p.insts@[k]->no as int;
        let m = super::btsim::condr_calls(p, cond).len() as int;
        reveal(condr_fwd);
        super::btsim::lemma_condr_len(p, l, k, q);
        assert(body_insns(p, l, k, q) == super::btsim::condr_insns(p, l, k, q));
        assert(body_f(p, l, k) == super::btcondr::condr_f(m));
        assert(goes_to(p.insts@[k], k, no));
        assert(hd_at(fs, l, no));
        assert(!straight(p.insts@[k]));
        assert forall|j: int| 0 <= j < p.insts@.len() && p.insts@[j] is Recurse implies 0 <= #[trigger] l.site[j]
            < 0x100 by {
            assert(inst_ok(p, l, j));
        }
        super::btcondr::lemma_condr_cert(is, fs, sh, l, p, k, q, e);
    } else if let Inst::Cond { cond, no } = p.insts@[k] {
        let gs = super::btsim::cond_groups(p, cond);
        let m = gs.len() as int;
        let yes = q + super::btsim::cond_len(m);
        let nh = l.heads[no as int];
        super::btcond::lemma_clist_len(q, gs, 0, yes, nh);
        assert(body_insns(p, l, k, q) == super::btsim::clist_insns(q, gs, 0, yes, nh));
        assert(e == yes);
        assert(goes_to(p.insts@[k], k, no as int));
        assert(hd_at(fs, l, no as int));
        lemma_same(fs, q, super::btsim::cond_len(m), bd());
        assert(forall|j: int| 0 <= j < gs.len() ==> V0 + 2 * (#[trigger] gs[j]) + 1 < sh.bw);
        lemma_clist_cert(is, fs, sh, l, q, gs, 0, yes, nh);
    }
}

/// The facts of a counted group's test or an empty-iteration check
/// (BT-count, `btsim::count_insns`): [`bd`] through a `Repeat`'s tests,
/// then its push from [`bd`], and a lazy one's branch with [`rs`]; [`bd`]
/// through a `NullCheck`.
pub(crate) open spec fn count_f(l: BtLay, inst: Inst) -> Seq<Facts> {
    match inst {
        Inst::Repeat { greedy, .. } => same(7, bd()) + push_f(l, bd()) + (if greedy {
            seq![]
        } else {
            seq![rs()]
        }),
        _ => same(3, bd()),
    }
}

/// A counted group's test's or an empty-iteration check's facts are its
/// words', from [`bd`].
proof fn lemma_count_f_len(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        p.insts@[k] is Repeat || p.insts@[k] is NullCheck,
        1 <= nv(l),
    ensures
        count_f(l, p.insts@[k]).len() == super::btsim::count_insns(p, l, k, q).len(),
        count_f(l, p.insts@[k])[0] == bd(),
{
    super::btrun::lemma_snap_len(0, nv(l));
    assert(push_insns(q + 7, l.site[k], l).len() == push_len(l));
}

/// What a counted group's test, an empty-iteration check or a count's
/// increment takes of [`inst_ok`] (BT-count).
proof fn lemma_count_ok(p: Program<u8>, l: BtLay, k: int)
    requires
        inst_ok(p, l, k),
        0 <= k < p.insts@.len(),
    ensures
        p.insts@[k] matches Inst::Repeat { reg, exit, .. } ==> (reg as int) < l.nregs && k + 1 < p.insts@.len()
            && (exit as int) < p.insts@.len() && d0(l) <= l.dw[k] && l.dw[k] + 1 < d0(l) + l.data.len() && 0
            <= l.site[k] < nsites(l),
        p.insts@[k] matches Inst::NullCheck { reg, exit } ==> (reg as int) < l.nregs && (exit as int)
            < p.insts@.len(),
        p.insts@[k] matches Inst::RegIncr { reg } ==> (reg as int) < l.nregs && d0(l) <= l.dw[k] < d0(l)
            + l.data.len(),
{
    reveal(inst_ok);
}

/// A counted group's test or an empty-iteration check at `q`
/// ([`count_f`], BT-count) is certified: loads of a register and data
/// words, compares, branches to heads with [`hd`], and a `Repeat`'s
/// push as a `Split`'s ([`lemma_split`]).
#[verifier::spinoff_prover]
proof fn lemma_body_count(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int, e: int)
    requires
        body_pre(is, fs, sh, l, p, k, q, e),
        k + 1 < p.insts@.len() ==> l.heads[k + 1] == e,
        p.insts@[k] is Repeat || p.insts@[k] is NullCheck,
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    // The push's words are `lemma_split`'s (BT-mark part 2).
    hide(push_insns);
    lemma_body_eq_count(p, l, k, q);
    lemma_count_ok(p, l, k);
    lemma_count_f_len(p, l, k, q);
    super::btsim::lemma_push_insns_len(q + 7, l.site[k], l);
    let inst = p.insts@[k];
    let vreg = V0 + l.nslots;
    let t = super::btsim::count_insns(p, l, k, q);
    match inst {
        Inst::NullCheck { reg, exit } => {
            assert(goes_to(inst, k, exit as int));
            assert(hd_at(fs, l, exit as int));
            let eh = l.heads[exit as int];
            assert(e == q + 3);
            lemma_same(fs, q, 3, bd());
            lemma_br(q + 2, eh);
            assert(vreg + reg < sh.bw);
            assert forall|j: int| 0 <= j < 3 implies #[trigger] lok(is, fs, sh, q + j) by {
                lemma_at(is, q, t, j);
            }
            assert forall|x: int| q <= x < e implies #[trigger] lok(is, fs, sh, x) by {
                assert(lok(is, fs, sh, q + (x - q)));
            }
        },
        Inst::Repeat { reg, greedy, exit, .. } => {
            assert(goes_to(inst, k, exit as int));
            assert(hd_at(fs, l, exit as int));
            let eh = l.heads[exit as int];
            let d = l.dw[k];
            let s = l.site[k];
            super::btrun::lemma_snap_len(0, nv(l));
            let ts = t.subrange(0, 7);
            let ps = push_insns(q + 7, s, l);
            let tb: Seq<Insn> = if !greedy {
                seq![b_to(q + 7 + push_len(l), eh)]
            } else {
                seq![]
            };
            let tf: Seq<Facts> = if !greedy {
                seq![rs()]
            } else {
                seq![]
            };
            assert(t =~= ts + (ps + tb));
            assert(count_f(l, inst) =~= same(7, bd()) + (push_f(l, bd()) + tf));
            lemma_at_code_split(is, q, ts, ps + tb);
            lemma_at_f_split(fs, q, same(7, bd()), push_f(l, bd()) + tf);
            lemma_same(fs, q, 7, bd());
            assert(fs[q + 7] == push_f(l, bd())[0]);
            assert(e == q + 7 + push_len(l) + if greedy { 0int } else { 1int });
            assert(fs[e] == hd());
            lemma_br(q + 3, e);
            lemma_br(q + 6, eh);
            assert(vreg + reg < sh.bw && d + 1 < sh.bw);
            assert forall|j: int| 0 <= j < 7 implies #[trigger] lok(is, fs, sh, q + j) by {
                lemma_at(is, q, ts, j);
            }
            lemma_split(is, fs, sh, l, q + 7, s, greedy, eh);
            assert forall|x: int| q <= x < e implies #[trigger] lok(is, fs, sh, x) by {
                if x < q + 7 {
                    assert(lok(is, fs, sh, q + (x - q)));
                }
            }
        },
        _ => {},
    }
}

/// The facts of a script run's check (BT-sr, `btsim::sr_insns`): [`bd`]
/// at the register's load, [`hd`] at the unit loop's head and its exit
/// test, the charge's from [`hd`], then [`bd`] through the add and the
/// back edge, which the charge before it pays for (JS2).
pub(crate) open spec fn sr_f() -> Seq<Facts> {
    seq![bd(), hd(), hd()] + chg_f(1, hd()) + seq![bd(), bd()]
}

/// A script run's check at `q` ([`sr_f`], BT-sr) is certified: the
/// register's load, the loop's test to the next head (with [`hd`]), the
/// charge to the bail exit, the add, and the back edge to the loop's head
/// past the charge.
#[verifier::spinoff_prover]
proof fn lemma_body_sr(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int, e: int)
    requires
        body_pre(is, fs, sh, l, p, k, q, e),
        p.insts@[k] is ScriptRun,
        !l.bail,
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_body_eq(p, l, k, q);
    reveal(inst_ok);
    reveal(super::btsim::sr_insns);
    let r = p.insts@[k]->ScriptRun_reg as int;
    let t = super::btsim::sr_insns(q, l, r);
    let ft = sr_f();
    assert(t.len() == 7);
    assert(ft.len() == 7);
    assert(e == q + 7);
    assert(fs[e] == hd());
    let kw = V0 + l.nslots + r;
    assert(0 <= kw < sh.bw);
    assert((kw as u32) as int == kw);
    lemma_br(q + 2, q + 7);
    lemma_br(q + 4, bail_pc());
    lemma_br(q + 6, q + 1);
    assert(t[0] == Insn::LdrBlk { t: 11, k: kw as u32 });
    assert(t[3] == Insn::SubsW8 { imm: 1 });
    assert(t[4] == bc(q + 4, Cond::Lo, bail_pc()));
    assert(ft[0] == bd());
    assert(ft[3] == hd());
    assert(ft[4] == Facts { s8: true, ..hd() });
    assert forall|j: int| 0 <= j < 7 implies is[q + j] == t[j] && fs[q + j] == ft[j] by {
        lemma_at(is, q, t, j);
    }
    // The charge, from [`hd`], to [`bd`] past it.
    let ch = chg_insns(q + 3, 1);
    let cf = chg_f(1, hd());
    assert(ch.len() == 2 && cf.len() == 2);
    assert forall|j: int| 0 <= j < ch.len() implies #[trigger] is[q + 3 + j] == ch[j] by {
        assert(is[q + (3 + j)] == t[3 + j]);
        assert(q + (3 + j) == q + 3 + j);
    }
    assert forall|j: int| 0 <= j < cf.len() implies #[trigger] fs[q + 3 + j] == cf[j] by {
        assert(fs[q + (3 + j)] == ft[3 + j]);
        assert(q + (3 + j) == q + 3 + j);
    }
    assert(charged(hd()) == bd());
    assert(ft[5] == bd());
    assert(fs[q + 5] == bd());
    assert(sub(fs[q + 5], charged(hd())));
    lemma_chg(is, fs, sh, l, q + 3, 1, hd());
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 1));
    assert(lok(is, fs, sh, q + 2));
    assert(lok(is, fs, sh, q + 3));
    assert(lok(is, fs, sh, q + 4));
    assert(lok(is, fs, sh, q + 5));
    assert(lok(is, fs, sh, q + 6));
    assert forall|x: int| q <= x < e implies #[trigger] lok(is, fs, sh, x) by {
        assert(lok(is, fs, sh, q + (x - q)));
    }
}

/// A count's increment at `q` ([`incr_insns`](super::btsim::incr_insns),
/// BT-count) is certified with [`bd`] throughout: its register and the
/// data word loaded and compared, the bail exit, the add, then a store
/// with its trail charge.
#[verifier::spinoff_prover]
proof fn lemma_body_incr(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int, e: int)
    requires
        body_pre(is, fs, sh, l, p, k, q, e),
        p.insts@[k] is RegIncr,
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_body_eq(p, l, k, q);
    lemma_count_ok(p, l, k);
    let inst = p.insts@[k];
    let vreg = V0 + l.nslots;
    let reg = inst->RegIncr_reg as int;
    let w = vreg + reg;
    let d = l.dw[k];
    let t = super::btsim::incr_insns(p, l, k, q);
    let head = seq![
        Insn::LdrBlk { t: 11, k: w as u32 },
        Insn::LdrBlk { t: 15, k: d as u32 },
        Insn::CmpReg { n: 11, m: 15 },
        bc(q + 3, Cond::Hs, bail_pc()),
        Insn::AddImm { d: 11, n: 11, imm: 1 },
    ];
    let rest = store_insns(q + 5, seq![], 11, w, l);
    assert(t =~= head + rest);
    assert(e == q + 10);
    lemma_at_code_split(is, q, head, rest);
    lemma_same(fs, q, 10, bd());
    lemma_br(q + 3, bail_pc());
    assert(w < sh.bw && d < sh.bw);
    assert forall|j: int| 0 <= j < 5 implies #[trigger] lok(is, fs, sh, q + j) by {
        lemma_at(is, q, head, j);
    }
    lemma_store(is, fs, sh, l, q + 5, seq![], 0, 11, w, bd());
    assert forall|x: int| q <= x < e implies #[trigger] lok(is, fs, sh, x) by {
        if x < q + 5 {
            assert(lok(is, fs, sh, q + (x - q)));
        }
    }
}

/// A verb at `q` ([`verb_insns`]) is certified: its push, then on.
#[verifier::spinoff_prover]
proof fn lemma_body_verb(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int, e: int)
    requires
        body_pre(is, fs, sh, l, p, k, q, e),
        p.insts@[k] is Verb,
        !crate::vm::spec::accept_at(p, k),
        k + 1 < p.insts@.len() ==> l.heads[k + 1] == e,
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_body_eq(p, l, k, q);
    reveal(inst_ok);
    reveal(verb_insns);
    reveal(verb_f);
    assert(verb_ok(p, l, k) || super::btskipn::skipn_ok(p, l, k));
    let n = p.insts@.len() as int;
    assert(k + 1 < n);
    let nh = l.heads[k + 1];
    assert(nh == e && fs[e] == hd());
    super::btrun::lemma_snap_len(0, nv(l));
    assert(fsb(sh) == fsb_l(l));
    // BT-recurse-then (#2423): the link's load before the push.
    let r = super::btsim::rk(l);
    let ld = super::btsim::lk_ld(l);
    if crate::vm::spec::mark_name(p, k) is Some {
        // BT-mark part 3: the mark's store, then the push.
        let nm = crate::vm::spec::mark_name(p, k)->0 as int;
        let m = super::btsim::mark_st(l, nm, q);
        let pu = push_insns(q + 7 + r, l.site[k], l) + seq![b_to(q + 7 + r + push_len(l), nh)];
        assert(m.len() == 7);
        assert(body_insns(p, l, k, q) == m + (ld + pu));
        lemma_at_code_split(is, q, m, ld + pu);
        lemma_at_code_split(is, q + 7, ld, pu);
        let pf = push_f(l, bd()) + seq![rs()];
        assert(body_f(p, l, k) == same(7, bd()) + (same(r, bd()) + pf));
        lemma_at_f_split(fs, q, same(7, bd()), same(r, bd()) + pf);
        lemma_at_f_split(fs, q + 7, same(r, bd()), pf);
        assert(pf[0] == bd());
        assert(fs[q + 7 + r] == pf[0]);
        assert(fs[q + 7] == bd()) by {
            if r > 0 {
                assert(fs[q + 7 + 0] == same(r, bd())[0]);
            }
        }
        assert(all_f(fs, q, q + 7, bd())) by {
            assert forall|x: int| q <= x < q + 7 implies #[trigger] fs[x] == bd() by {
                assert(fs[q + (x - q)] == same(7, bd())[x - q]);
            }
        }
        lemma_body_mark(is, fs, sh, l, nm, q);
        lemma_lk_ld_cert(is, fs, sh, l, q + 7);
        lemma_split(is, fs, sh, l, q + 7 + r, l.site[k], false, nh);
        assert forall|x: int| q <= x < e implies #[trigger] lok(is, fs, sh, x) by {
            if q + 7 <= x < q + 7 + r {
                assert(q + 7 <= x < q + 7 + r);
            }
        }
    } else {
        let pu = push_insns(q + r, l.site[k], l) + seq![b_to(q + r + push_len(l), nh)];
        assert(body_insns(p, l, k, q) == ld + pu);
        lemma_at_code_split(is, q, ld, pu);
        let pf = push_f(l, bd()) + seq![rs()];
        assert(body_f(p, l, k) == same(r, bd()) + pf);
        lemma_at_f_split(fs, q, same(r, bd()), pf);
        assert(fs[q + r] == pf[0]);
        lemma_lk_ld_cert(is, fs, sh, l, q);
        lemma_split(is, fs, sh, l, q + r, l.site[k], false, nh);
        assert forall|x: int| q <= x < e implies #[trigger] lok(is, fs, sh, x) by {
            if x >= q + r {
                assert(q + r <= x < q + r + push_len(l) + 1);
            }
        }
    }
}

/// A mark-setting verb's store of the name `n` at `q` (BT-mark part 3,
/// `btsim::mark_st`) is certified with [`bd`] throughout: the name's
/// data word below the block's words, the mark variable and `B_LAST` (in
/// a layout with the mark's words) in the store range, below `d0`.
#[verifier::spinoff_prover]
proof fn lemma_body_mark(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, n: int, q: int)
    requires
        lctx(is, fs, sh, l),
        l.mark,
        0 <= n,
        d0(l) + n < sh.bw,
        d0(l) + n < 0x1000,
        at_code(is, q, super::btsim::mark_st(l, n, q)),
        all_f(fs, q, q + 7, bd()),
        q + 7 < is.len(),
        sub(fs[q + 7], bd()),
    ensures
        forall|x: int| q <= x < q + 7 ==> #[trigger] lok(is, fs, sh, x),
{
    let kp = (d0(l) + n) as u32;
    let pre = seq![Insn::LdrBlk { t: 11, k: kp }];
    let st = store_insns(q, pre, 11, vmark(l), l);
    let m = super::btsim::mark_st(l, n, q);
    let mb = seq![Insn::StrBlk { t: 11, k: blast(l) as u32 }];
    assert(m == st + mb);
    assert(st.len() == 6);
    lemma_at_code_split(is, q, st, mb);
    assert(all_f(fs, q, q + 6, bd()));
    lemma_store(is, fs, sh, l, q, pre, kp, 11, vmark(l), bd());
    assert(lok(is, fs, sh, q + 6)) by {
        lemma_at(is, q, m, 6);
        assert(is[q + 6] == Insn::StrBlk { t: 11, k: blast(l) as u32 });
    }
}

/// A verb's resume template at `q` ([`verb_res_insns`]) is certified.
#[verifier::spinoff_prover]
proof fn lemma_res_verb(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int)
    requires
        lctx(is, fs, sh, l),
        sh.bw as int == d0(l) + l.data.len(),
        nsites(l) <= 1023,
        0 <= k < p.insts@.len(),
        p.insts@[k] is Verb,
        inst_ok(p, l, k),
        l.site[k] != -1,
        l.back < q,
        q == l.res[l.site[k]],
        at_code(is, q, resume_insns(p, l, k)),
        at_f(fs, q, res_f(p, l, k)),
        q + resume_insns(p, l, k).len() <= is.len(),
    ensures
        res_f(p, l, k).len() == resume_insns(p, l, k).len() >= 1,
        res_f(p, l, k)[0] == rs(),
        forall|x: int| q <= x < q + resume_insns(p, l, k).len() ==> #[trigger] lok(is, fs, sh, x),
{
    // BT-refu-wide: a site's instruction is no `BackrefWide`.
    hide(super::btrefw::refw_ok);
    // BT-propw: nor a property or its possessive repeat (headroom).
    hide(super::btpropw::pw_ok);
    // BT-X-rep: nor a `\X` repeat (headroom).
    hide(super::btxgrep::xgrep_ok);
    if crate::vm::spec::skip_named(p, k) is Some {
        // BT-skipname (`btskipn::lemma_skipn_cert`), on its own.
        super::btskipn::lemma_skipn_res_cert(is, fs, sh, l, p, k, q);
        return;
    }
    reveal(resume_insns);
    reveal(res_f);
    reveal(inst_ok);
    // An `(*ACCEPT)` has no site (BT-accept).
    assert(!crate::vm::spec::accept_at(p, k));
    assert(verb_ok(p, l, k));
    let r = resume_insns(p, l, k);
    let rf = res_f(p, l, k);
    assert(r == verb_res_insns(p, l, k, q));
    assert(rf == verb_res_f(p, l, k));
    let vk = crate::vm::spec::verb_kind_m(p, k);
    let c = chg_insns(q, 1);
    let tl = r.subrange(2, r.len() as int);
    let tf = rf.subrange(2, rf.len() as int);
    assert(r == c + tl);
    assert(rf == chg_f(1, rs()) + tf);
    lemma_at_code_split(is, q, c, tl);
    lemma_at_f_split(fs, q, chg_f(1, rs()), tf);
    if vk == Some(VerbKind::Branch) || vk == Some(VerbKind::GroupEnd) || vk == Some(VerbKind::Mark) {
        assert(tl == seq![b_to(q + 2, l.back)]);
        assert(fs[q + 2] == bd());
        lemma_chg(is, fs, sh, l, q, 1, rs());
        lemma_at(is, q + 2, tl, 0);
        assert(fs[q + 2 + 0] == tf[0]);
        lemma_b_hd(is, fs, sh, l, q + 2, l.back, bd());
        assert forall|x: int| q <= x < q + r.len() implies #[trigger] lok(is, fs, sh, x) by {
            if x >= q + 2 {
                assert(x == q + 2);
            }
        }
    } else if super::btscope::vscope_m(p, l.ctx, k) >= 0 {
        let ss = l.site[l.dw[k]];
        assert(0 <= ss < nsites(l));
        // BT-recurse-then (#2423): the link's reload past the scan.
        let rr = 2 * super::btsim::rk(l);
        let sc = bscan_insns(q + 2, l, ss);
        let rl = super::btsim::lk_rl(l);
        let rp = repush_insns(q + 9 + rr, l);
        let bb = seq![b_to(q + 13 + rr, l.back)];
        let fl = same(rr, vgf());
        assert(rl.len() == rr);
        assert(tl == sc + rl + rp + bb);
        assert(tf == bscan_f() + fl + repush_f() + seq![rs()]);
        lemma_at_code_split(is, q + 2, sc + rl + rp, bb);
        lemma_at_code_split(is, q + 2, sc + rl, rp);
        lemma_at_code_split(is, q + 2, sc, rl);
        lemma_at_f_split(fs, q + 2, bscan_f() + fl + repush_f(), seq![rs()]);
        lemma_at_f_split(fs, q + 2, bscan_f() + fl, repush_f());
        lemma_at_f_split(fs, q + 2, bscan_f(), fl);
        assert(fs[q + 2] == lp());
        assert(sub(fs[q + 2], charged(rs())));
        lemma_chg(is, fs, sh, l, q, 1, rs());
        assert(fs[q + 9 + rr] == repush_f()[0]);
        assert(fs[q + 9] == vgf()) by {
            if rr > 0 {
                assert(fs[q + 9 + 0] == fl[0]);
            }
        }
        lemma_bscan_cert(is, fs, sh, l, q + 2, ss);
        lemma_lk_rl_vcert(is, fs, sh, l, q + 9);
        assert(fs[q + 13 + rr] == seq![rs()][0]);
        lemma_repush_cert(is, fs, sh, l, q + 9 + rr);
        lemma_at(is, q + 13 + rr, bb, 0);
        lemma_b_hd(is, fs, sh, l, q + 13 + rr, l.back, rs());
        assert forall|x: int| q <= x < q + r.len() implies #[trigger] lok(is, fs, sh, x) by {
            if q + 9 <= x < q + 9 + rr {
                assert(q + 9 <= x < q + 9 + rr);
            }
            if x >= q + 13 + rr {
                assert(x == q + 13 + rr);
            }
        }
    } else if !crate::vm::spec::no_recurse(p) {
        lemma_vrec_cert(is, fs, sh, l, p, k, q);
    } else {
        let skip = vk == Some(VerbKind::Skip);
        let ve = vend_insns(q + 2, skip, l.dw[k]);
        assert(tl == ve);
        assert(tf == same(ve.len() as int, bd()));
        assert(fs[q + 2] == bd());
        lemma_chg(is, fs, sh, l, q, 1, rs());
        lemma_vend_cert(is, fs, sh, l, q + 2, skip, l.dw[k], bd());
    }
}

/// [`lemma_res_verb`]'s arm of a cutting verb with no scope in a program
/// with recursion (BT-recurse-v, `btsim::vrec_insns`).
#[verifier::spinoff_prover]
proof fn lemma_vrec_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int)
    requires
        lctx(is, fs, sh, l),
        sh.bw as int == d0(l) + l.data.len(),
        8 <= q,
        0 <= k < p.insts@.len(),
        p.insts@[k] is Verb,
        verb_ok(p, l, k),
        crate::vm::spec::verb_kind_m(p, k) != Some(VerbKind::Branch) && crate::vm::spec::verb_kind_m(p, k) != Some(
            VerbKind::GroupEnd,
        ) && crate::vm::spec::verb_kind_m(p, k) != Some(VerbKind::Mark),
        super::btscope::vscope_m(p, l.ctx, k) < 0,
        !crate::vm::spec::no_recurse(p),
        at_code(is, q, verb_res_insns(p, l, k, q)),
        at_f(fs, q, verb_res_f(p, l, k)),
        q + verb_res_insns(p, l, k, q).len() <= is.len(),
    ensures
        forall|x: int| q <= x < q + verb_res_insns(p, l, k, q).len() ==> #[trigger] lok(is, fs, sh, x),
{
    let vk = crate::vm::spec::verb_kind_m(p, k);
    let skip = vk == Some(VerbKind::Skip);
    let dw = l.dw[k];
    let r = verb_res_insns(p, l, k, q);
    let rf = verb_res_f(p, l, k);
    let c = chg_insns(q, 1);
    let a = super::btsim::vlv_insns();
    let sr = super::btrecurse::scan_round(q + 5, l, q + 27);
    let rp = repush_insns(q + 22, l);
    let bb = seq![b_to(q + 26, l.back)];
    let ve = vend_insns(q + 27, skip, dw);
    let nv = ve.len() as int;
    let fa = same(3, lp());
    let fr = super::btreccert::round_fc(true);
    let fe = same(nv, lp());
    assert(r == c + a + sr + rp + bb + ve);
    assert(rf == chg_f(1, rs()) + fa + fr + repush_f() + seq![rs()] + fe);
    lemma_at_code_split(is, q, c + a + sr + rp + bb, ve);
    lemma_at_code_split(is, q, c + a + sr + rp, bb);
    lemma_at_code_split(is, q, c + a + sr, rp);
    lemma_at_code_split(is, q, c + a, sr);
    lemma_at_code_split(is, q, c, a);
    lemma_at_f_split(fs, q, chg_f(1, rs()) + fa + fr + repush_f() + seq![rs()], fe);
    lemma_at_f_split(fs, q, chg_f(1, rs()) + fa + fr + repush_f(), seq![rs()]);
    lemma_at_f_split(fs, q, chg_f(1, rs()) + fa + fr, repush_f());
    lemma_at_f_split(fs, q, chg_f(1, rs()) + fa, fr);
    lemma_at_f_split(fs, q, chg_f(1, rs()), fa);
    assert(fs[q + 2] == lp());
    assert(sub(fs[q + 2], charged(rs())));
    lemma_chg(is, fs, sh, l, q, 1, rs());
    // The level and the count: loads and a subtraction into x15 and x14.
    assert forall|j: int| 0 <= j < 3 implies fs[q + 2 + j] == lp() && is[q + 2 + j] == #[trigger] a[j] by {
        lemma_at(is, q + 2, a, j);
    }
    assert(fs[q + 5] == fr[0]);
    assert(B_ZERO < sh.bw);
    assert(lok(is, fs, sh, q + 2));
    assert(lok(is, fs, sh, q + 3));
    assert(lok(is, fs, sh, q + 4));
    // The round, its found and none targets.
    assert(fs[q + 22] == repush_f()[0]);
    assert(fs[q + 27] == fe[0]);
    super::btreccert::lemma_round_cert_c(is, fs, sh, l, q + 5, q + 27, true);
    assert(fs[q + 26] == seq![rs()][0]);
    lemma_repush_cert(is, fs, sh, l, q + 22);
    lemma_at(is, q + 26, bb, 0);
    lemma_b_hd(is, fs, sh, l, q + 26, l.back, rs());
    lemma_vend_cert(is, fs, sh, l, q + 27, skip, dw, lp());
    assert forall|x: int| q <= x < q + r.len() implies #[trigger] lok(is, fs, sh, x) by {
        if q + 2 <= x < q + 5 {
            assert(lok(is, fs, sh, q + 2 + (x - q - 2)));
        } else if x == q + 26 {
        }
    }
}

/// A one-step lookaround's unit test's first four words at `q`, when it
/// reads the unit, are certified: the window, then the class at x15.
#[verifier::spinoff_prover]
proof fn lemma_lut_head(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, fail: int)
    requires
        lctx(is, fs, sh, l),
        at_code(
            is,
            q,
            seq![
                Insn::CmpReg { n: 15, m: 1 },
                bc(q + 1, Cond::Hs, fail),
                Insn::LdrbSubject { t: 9, m: 15 },
                Insn::LdrbTable { t: 9, b: 5 },
            ],
        ),
        fs[q] == bd() && fs[q + 1] == (Facts { f151: true, ..bd() }) && fs[q + 2] == (Facts { l15: true, ..bd() }),
        fs[q + 3] == fl(bd()) && fs[q + 4] == fl(bd()),
        0 <= q,
        q + 4 < fs.len(),
        q + 4 <= fail < fs.len(),
        fs[fail] == hd(),
    ensures
        forall|pc: int| q <= pc < q + 4 ==> #[trigger] lok(is, fs, sh, pc),
{
    let t = seq![
        Insn::CmpReg { n: 15, m: 1 },
        bc(q + 1, Cond::Hs, fail),
        Insn::LdrbSubject { t: 9, m: 15 },
        Insn::LdrbTable { t: 9, b: 5 },
    ];
    lemma_br(q + 1, fail);
    lemma_at(is, q, t, 0);
    lemma_at(is, q, t, 1);
    lemma_at(is, q, t, 2);
    lemma_at(is, q, t, 3);
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 1));
    assert(lok(is, fs, sh, q + 2));
    assert(lok(is, fs, sh, q + 3));
}

/// The one-step lookaround's unit test at `q` ([`lut_insns`]) from
/// [`bd`] is certified, given the facts after it and at `fail`, a head
/// past it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_lut(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    q: int,
    ins: Seq<bool>,
    n: int,
    bb: bool,
    fail: int,
)
    requires
        lctx(is, fs, sh, l),
        1 <= n <= 256,
        0 <= q,
        at_code(is, q, lut_insns(q, ins, n, bb, fail)),
        at_f(fs, q, lut_f(ins, n, bb, bd())),
        q + ut_len(ins, n, bb) < fs.len(),
        sub(fs[q + ut_len(ins, n, bb)], bd()),
        q + ut_len(ins, n, bb) <= fail < fs.len(),
        fs[fail] == hd(),
    ensures
        lut_insns(q, ins, n, bb, fail).len() == ut_len(ins, n, bb),
        forall|pc: int| q <= pc < q + ut_len(ins, n, bb) ==> #[trigger] lok(is, fs, sh, pc),
{
    reveal(lut_insns);
    let s = bd();
    let t = lut_insns(q, ins, n, bb, fail);
    let ft = lut_f(ins, n, bb, s);
    let k = count_eq(ins, true, 0, n);
    lemma_lut_f(ins, n, bb, s);
    super::btlook::lemma_lut_len(q, ins, n, bb, fail);
    super::btrep::lemma_ut_len(q, ins, n, bb, fail);
    super::btrun::lemma_count_split(ins, 0, n);
    assert(fs[q + 0] == ft[0]);
    assert(fs[q + 1] == ft[1]);
    assert(fs[q + 2] == ft[2]);
    if k >= n {
        let a = seq![Insn::CmpReg { n: 15, m: 1 }, bc(q + 1, Cond::Hs, fail), Insn::AddImm { d: 15, n: 15, imm: 1 }];
        assert(t == a);
        lemma_br(q + 1, fail);
        lemma_at(is, q, a, 0);
        lemma_at(is, q, a, 1);
        lemma_at(is, q, a, 2);
        assert(lok(is, fs, sh, q));
        assert(lok(is, fs, sh, q + 1));
        assert(lok(is, fs, sh, q + 2));
    } else {
        lemma_lut_test(is, fs, sh, l, q, ins, n, bb, fail);
    }
}

/// [`lemma_lut`] for a set of some classes: the head, the bail compare,
/// the class compares and the tail.
#[verifier::spinoff_prover]
proof fn lemma_lut_test(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, ins: Seq<bool>, n: int, bb: bool, fail: int)
    requires
        lctx(is, fs, sh, l),
        1 <= n <= 256,
        0 <= q,
        count_eq(ins, true, 0, n) < n,
        at_code(is, q, lut_insns(q, ins, n, bb, fail)),
        at_f(fs, q, lut_f(ins, n, bb, bd())),
        q + ut_len(ins, n, bb) < fs.len(),
        sub(fs[q + ut_len(ins, n, bb)], bd()),
        q + ut_len(ins, n, bb) <= fail < fs.len(),
        fs[fail] == hd(),
    ensures
        forall|pc: int| q <= pc < q + ut_len(ins, n, bb) ==> #[trigger] lok(is, fs, sh, pc),
{
    reveal(lut_insns);
    let s = bd();
    let t = lut_insns(q, ins, n, bb, fail);
    let ft = lut_f(ins, n, bb, s);
    let k = count_eq(ins, true, 0, n);
    lemma_lut_f(ins, n, bb, s);
    super::btrep::lemma_ut_len(q, ins, n, bb, fail);
    super::btrun::lemma_count_split(ins, 0, n);
    assert(fs[q + 0] == ft[0]);
    assert(fs[q + 1] == ft[1]);
    assert(fs[q + 2] == ft[2]);
    {
        let take = takes(ins, n);
        let m = if take {
            k
        } else {
            n - k
        };
        let h4 = q + 4 + super::btsim::bk(bb);
        let ok = h4 + 2 * m + if take {
            1int
        } else {
            0int
        };
        let to = if take {
            ok
        } else {
            fail
        };
        let h = seq![
            Insn::CmpReg { n: 15, m: 1 },
            bc(q + 1, Cond::Hs, fail),
            Insn::LdrbSubject { t: 9, m: 15 },
            Insn::LdrbTable { t: 9, b: 5 },
        ];
        let bc_ = super::btsim::bchk(q + 4, n, bb);
        let cs = chain_insns(h4, ins, take, 0, n, to);
        let tb: Seq<Insn> = if take {
            seq![b_to(ok - 1, fail)]
        } else {
            seq![]
        };
        let tl = seq![Insn::AddImm { d: 15, n: 15, imm: 1 }];
        lemma_chain_len(h4, ins, take, 0, n, to);
        assert(count_eq(ins, take, 0, n) == m);
        assert(t == h + bc_ + cs + tb + tl);
        assert(ut_len(ins, n, bb) == ok - q + 1);
        lemma_at_code_split(is, q, h + bc_ + cs + tb, tl);
        lemma_at_code_split(is, q, h + bc_ + cs, tb);
        lemma_at_code_split(is, q, h + bc_, cs);
        lemma_at_code_split(is, q, h, bc_);
        assert(fs[q + 3] == ft[3]);
        assert(fs[q + 4] == ft[4]);
        lemma_lut_head(is, fs, sh, l, q, fail);
        assert forall|x: int| q + 4 <= x <= ok implies #[trigger] fs[x] == fl(s) by {
            assert(fs[q + (x - q)] == ft[x - q]);
        }
        assert(chain_ok(fl(s)));
        assert forall|j: int| 0 <= j <= super::btsim::bk(bb) implies #[trigger] fs[q + 4 + j] == fl(s) by {
            assert(q + 4 <= q + 4 + j <= ok);
        }
        lemma_bchk(is, fs, sh, l, q + 4, n, bb, fl(s));
        lemma_chain(is, fs, sh, l, h4, ins, take, 0, n, to, fl(s));
        if take {
            lemma_at(is, h4 + 2 * m, tb, 0);
            lemma_br(ok - 1, fail);
            assert(lok(is, fs, sh, ok - 1));
        }
        lemma_at(is, ok, tl, 0);
        assert(lok(is, fs, sh, ok));
        assert forall|pc: int| q <= pc < q + ut_len(ins, n, bb) implies #[trigger] lok(is, fs, sh, pc) by {
            if pc < q + 4 {
            } else if pc < h4 {
            } else if pc < h4 + 2 * m {
            } else if take && pc == ok - 1 {
            } else {
                assert(pc == ok);
            }
        }
    }
}

/// A one-step lookaround's unit tests start with [`bd`].
pub(crate) proof fn lemma_lunits_first(sets: Seq<Seq<bool>>, j: int, n: int, bb: bool)
    requires
        0 <= j < sets.len(),
        1 <= n,
    ensures
        lunits_f(sets, j, n, bb).len() > 0,
        lunits_f(sets, j, n, bb)[0] == bd(),
{
    lemma_lut_f(sets[j], n, bb, bd());
    assert(lunits_f(sets, j, n, bb) == lut_f(sets[j], n, bb, bd()) + lunits_f(sets, j + 1, n, bb));
}

/// A one-step lookaround's unit tests' facts are their words'.
pub(crate) proof fn lemma_lunits_f_len(q: int, sets: Seq<Seq<bool>>, j: int, n: int, bb: bool, fail: int)
    requires
        0 <= j,
        0 <= n,
    ensures
        lunits_f(sets, j, n, bb).len() == lunits_insns(q, sets, j, n, bb, fail).len(),
    decreases sets.len() - j,
{
    if j < sets.len() {
        let ln = ut_len(sets[j], n, bb);
        super::btlook::lemma_lut_len(q, sets[j], n, bb, fail);
        lemma_lut_f(sets[j], n, bb, bd());
        lemma_lunits_f_len(q + ln, sets, j + 1, n, bb, fail);
        assert(lunits_insns(q, sets, j, n, bb, fail) == lut_insns(q, sets[j], n, bb, fail) + lunits_insns(
            q + ln,
            sets,
            j + 1,
            n,
            bb,
            fail,
        ));
    }
}

/// Where a one-step lookaround puts the cursor: its facts are its words'
/// and start with [`bd`].
proof fn lemma_look_at_f_len(q: int, look: Look, no: int, n: int, bb: bool, w: bool)
    requires
        1 <= n,
    ensures
        look_at_f(look, n, bb, w).len() == look_at_insns(q, super::btlook::look_behind(look), no, n, bb, w).len(),
        look_at_f(look, n, bb, w).len() > 0,
        look_at_f(look, n, bb, w)[0] == bd(),
{
    super::btlook::lemma_look_at_len(q, look, no, n, bb, w);
    lemma_lut_f(gset(n), n, bb, bd());
    if let LookKind::Behind { max, .. } = look.kind {
        super::btlookn::lemma_wguard_f_len(q + 4, max, n, no);
    }
}

/// A one-step lookaround's facts are its words', and start with [`bd`].
proof fn lemma_look_f_len(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is LookStart || p.insts@[k] is LookEnd,
        1 <= l.ncl,
        1 <= nv(l),
    ensures
        look_f(p, l, k).len() == look_insns(p, l, k, q).len(),
        look_f(p, l, k).len() > 0,
        look_f(p, l, k)[0] == bd() || (p.insts@[k] is LookEnd && look_f(p, l, k)[0] == hd()),
{
    if !look1_part(p, k) {
        lemma_group_f_len(p, l, k, q);
        return;
    }
    match p.insts@[k] {
        Inst::LookStart { look, .. } => {
            let w = super::btlookn::look1_wide(p, k);
            let af = look_at_f(look, l.ncl, l.bail, w);
            let rest = lunits_f(l.ins[k + 1], 0, l.ncl, l.bail) + seq![bd()];
            assert(look_f(p, l, k) == af + lunits_f(l.ins[k + 1], 0, l.ncl, l.bail) + seq![bd()]);
            assert(af + lunits_f(l.ins[k + 1], 0, l.ncl, l.bail) + seq![bd()] =~= af + rest);
            let cont = l.heads[k + 3];
            let no = if look.negated {
                cont
            } else {
                l.back
            };
            lemma_look_at_f_len(q, look, no, l.ncl, l.bail, w);
            assert((af + rest)[0] == af[0]);
            let a = look_at_insns(q, super::btlook::look_behind(look), no, l.ncl, l.bail, w);
            lemma_lunits_f_len(q + a.len(), l.ins[k + 1], 0, l.ncl, l.bail, no);
        },
        _ => {},
    }
}

/// The one-step lookaround's unit tests `j..` at `q`
/// ([`lunits_insns`]), each to `fail`, are certified from [`bd`], given
/// the facts after them.
pub(crate) proof fn lemma_lunits(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, sets: Seq<Seq<bool>>, j: int, fail: int)
    requires
        lctx(is, fs, sh, l),
        0 <= j,
        0 <= q,
        at_code(is, q, lunits_insns(q, sets, j, l.ncl, l.bail, fail)),
        at_f(fs, q, lunits_f(sets, j, l.ncl, l.bail)),
        q + lunits_insns(q, sets, j, l.ncl, l.bail, fail).len() < is.len(),
        sub(fs[q + lunits_insns(q, sets, j, l.ncl, l.bail, fail).len()], bd()),
        fail >= q + lunits_insns(q, sets, j, l.ncl, l.bail, fail).len(),
        fail < is.len(),
        fs[fail] == hd(),
    ensures
        lunits_f(sets, j, l.ncl, l.bail).len() == lunits_insns(q, sets, j, l.ncl, l.bail, fail).len(),
        forall|pc: int| q <= pc < q + lunits_insns(q, sets, j, l.ncl, l.bail, fail).len() ==> #[trigger] lok(is, fs, sh, pc),
    decreases sets.len() - j,
{
    let n = l.ncl;
    let bb = l.bail;
    if j < sets.len() {
        let t = lut_insns(q, sets[j], n, bb, fail);
        let ln = ut_len(sets[j], n, bb);
        lemma_lut_f(sets[j], n, bb, bd());
        super::btlook::lemma_lut_len(q, sets[j], n, bb, fail);
        let rest = lunits_insns(q + ln, sets, j + 1, n, bb, fail);
        assert(lunits_insns(q, sets, j, n, bb, fail) == t + rest);
        assert(lunits_f(sets, j, n, bb) == lut_f(sets[j], n, bb, bd()) + lunits_f(sets, j + 1, n, bb));
        lemma_at_code_split(is, q, t, rest);
        lemma_at_f_split(fs, q, lut_f(sets[j], n, bb, bd()), lunits_f(sets, j + 1, n, bb));
        lemma_lunits(is, fs, sh, l, q + ln, sets, j + 1, fail);
        if j + 1 < sets.len() {
            lemma_lunits_first(sets, j + 1, n, bb);
            assert(fs[q + ln + 0] == lunits_f(sets, j + 1, n, bb)[0]);
        }
        lemma_lut(is, fs, sh, l, q, sets[j], n, bb, fail);
    }
}

/// Where a one-step lookaround puts the cursor ([`look_at_insns`]) at `q`,
/// with [`look_at_f`]'s facts, is certified, given a head with [`hd`] at
/// `no` past it and a body's facts after it.
#[verifier::spinoff_prover]
proof fn lemma_look_at_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, look: Look, no: int, w: bool)
    requires
        lctx(is, fs, sh, l),
        1 <= l.ncl <= 256,
        0 <= q,
        at_code(is, q, look_at_insns(q, super::btlook::look_behind(look), no, l.ncl, l.bail, w)),
        at_f(fs, q, look_at_f(look, l.ncl, l.bail, w)),
        q + look_at_f(look, l.ncl, l.bail, w).len() < fs.len(),
        sub(fs[q + look_at_f(look, l.ncl, l.bail, w).len()], bd()),
        q + look_at_f(look, l.ncl, l.bail, w).len() <= no < fs.len(),
        fs[no] == hd(),
        look.kind matches LookKind::Behind { max, .. } ==> max < 0x1000,
    ensures
        forall|x: int| q <= x < q + look_at_f(look, l.ncl, l.bail, w).len() ==> #[trigger] lok(is, fs, sh, x),
{
    reveal(super::btsim::look_at_insns);
    let n = l.ncl;
    let bb = l.bail;
    let a = look_at_insns(q, super::btlook::look_behind(look), no, n, bb, w);
    let af = look_at_f(look, n, bb, w);
    lemma_look_at_f_len(q, look, no, n, bb, w);
    match look.kind {
        LookKind::Behind { max, .. } => {
            let a4 = seq![
                Insn::LdrBlk { t: 11, k: super::btenc::B_FLOOR },
                Insn::SubImm { d: 15, n: 2, imm: max },
                Insn::CmpReg { n: 11, m: 15 },
                bc(q + 3, Cond::Hi, no),
            ];
            lemma_br(q + 3, no);
            if bb && w {
                // The wide guard (BT-look1-un).
                let wg = super::btlookn::wguard_insns(q + 4, max, n, no);
                let wf = super::btlookn::wguard_f(max as int, n, bb);
                super::btlookn::lemma_wguard_f_len(q + 4, max, n, no);
                super::btlookn::lemma_wguard(q + 4, max, n, no);
                assert(a == a4 + wg);
                assert(af == same(4, bd()) + wf);
                lemma_at_code_split(is, q, a4, wg);
                lemma_at_f_split(fs, q, same(4, bd()), wf);
                assert forall|x: int| q <= x < q + 4 implies #[trigger] fs[x] == bd() by {
                    assert(fs[q + (x - q)] == same(4, bd())[x - q]);
                }
                assert(fs[q + 4 + 0] == wf[0]);
                super::btlookn::lemma_wguard_cert(is, fs, sh, l, q + 4, max, no);
                lemma_at(is, q, a4, 0);
                lemma_at(is, q, a4, 1);
                lemma_at(is, q, a4, 2);
                lemma_at(is, q, a4, 3);
                assert(lok(is, fs, sh, q));
                assert(lok(is, fs, sh, q + 1));
                assert(lok(is, fs, sh, q + 2));
                assert(lok(is, fs, sh, q + 3));
                assert forall|x: int| q <= x < q + af.len() implies #[trigger] lok(is, fs, sh, x) by {
                    if x < q + 4 {
                        assert(x == q || x == q + 1 || x == q + 2 || x == q + 3);
                    }
                }
            } else if bb {
                let gs = gset(n);
                let gl = lut_insns(q + 5, gs, n, bb, no);
                let s1 = seq![Insn::SubImm { d: 15, n: 2, imm: 1 }];
                let s2 = seq![Insn::SubImm { d: 15, n: 2, imm: max }];
                let gf = lut_f(gs, n, bb, bd());
                lemma_lut_f(gs, n, bb, bd());
                super::btlook::lemma_lut_len(q + 5, gs, n, bb, no);
                let L = ut_len(gs, n, bb);
                assert(a == a4 + s1 + gl + s2);
                assert(af == same(5, bd()) + gf + seq![bd()]);
                lemma_at_code_split(is, q, a4 + s1 + gl, s2);
                lemma_at_code_split(is, q, a4 + s1, gl);
                lemma_at_code_split(is, q, a4, s1);
                lemma_at_f_split(fs, q, same(5, bd()) + gf, seq![bd()]);
                lemma_at_f_split(fs, q, same(5, bd()), gf);
                assert forall|x: int| q <= x < q + 5 implies #[trigger] fs[x] == bd() by {
                    assert(fs[q + (x - q)] == same(5, bd())[x - q]);
                }
                assert(fs[q + 5 + L + 0] == seq![bd()][0]);
                lemma_lut(is, fs, sh, l, q + 5, gs, n, bb, no);
                lemma_at(is, q, a4, 0);
                lemma_at(is, q, a4, 1);
                lemma_at(is, q, a4, 2);
                lemma_at(is, q, a4, 3);
                lemma_at(is, q + 4, s1, 0);
                lemma_at(is, q + 5 + L, s2, 0);
                assert(lok(is, fs, sh, q));
                assert(lok(is, fs, sh, q + 1));
                assert(lok(is, fs, sh, q + 2));
                assert(lok(is, fs, sh, q + 3));
                assert(lok(is, fs, sh, q + 4));
                assert(lok(is, fs, sh, q + 5 + L));
                assert forall|x: int| q <= x < q + af.len() implies #[trigger] lok(is, fs, sh, x) by {
                    if x < q + 5 {
                        assert(x == q || x == q + 1 || x == q + 2 || x == q + 3 || x == q + 4);
                    } else if x < q + 5 + L {
                    } else {
                        assert(x == q + 5 + L);
                    }
                }
            } else {
                assert(a == a4);
                assert forall|x: int| q <= x < q + 4 implies #[trigger] fs[x] == bd() by {
                    assert(fs[q + (x - q)] == same(4, bd())[x - q]);
                }
                lemma_at(is, q, a, 0);
                lemma_at(is, q, a, 1);
                lemma_at(is, q, a, 2);
                lemma_at(is, q, a, 3);
                assert(lok(is, fs, sh, q));
                assert(lok(is, fs, sh, q + 1));
                assert(lok(is, fs, sh, q + 2));
                assert(lok(is, fs, sh, q + 3));
                assert forall|x: int| q <= x < q + af.len() implies #[trigger] lok(is, fs, sh, x) by {
                    assert(x == q || x == q + 1 || x == q + 2 || x == q + 3);
                }
            }
        },
        _ => {
            assert(fs[q + 0] == same(1, bd())[0]);
            lemma_at(is, q, a, 0);
            assert(lok(is, fs, sh, q));
            assert forall|x: int| q <= x < q + af.len() implies #[trigger] lok(is, fs, sh, x) by {
                assert(x == q);
            }
        },
    }
}

/// What a one-step lookaround takes of [`inst_ok`]: its `LookEnd` and an
/// instruction after it.
proof fn lemma_look_ok(p: Program<u8>, l: BtLay, k: int)
    requires
        inst_ok(p, l, k),
        0 <= k < p.insts@.len(),
        p.insts@[k] is LookStart,
        look1_at(p, k),
    ensures
        k + 3 < p.insts@.len(),
        p.insts@[k]->LookStart_look.kind matches LookKind::Behind { max, .. } ==> max < 0x1000,
{
    reveal(inst_ok);
}

/// A one-step lookaround's body at `q`, or its `LookEnd`'s, is
/// certified: x2 does not move and no frame is pushed, so a body's facts
/// hold throughout, and each branch goes forward to a head with [`hd`]
/// (the backtrack routine, or the head past the `LookEnd`).
#[verifier::spinoff_prover]
proof fn lemma_body_look1(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int, e: int)
    requires
        body_pre(is, fs, sh, l, p, k, q, e),
        p.insts@[k] is LookStart || p.insts@[k] is LookEnd,
        look1_part(p, k),
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_body_eq(p, l, k, q);
    let t = look_insns(p, l, k, q);
    let ft = look_f(p, l, k);
    assert(t == look1_insns(p, l, k, q));
    assert(ft == look1_f(p, l, k));
    match p.insts@[k] {
        Inst::LookStart { look, .. } => {
            lemma_look_ok(p, l, k);
            assert(goes_to(p.insts@[k], k, k + 3));
            assert(hd_at(fs, l, k + 3));
            let cont = l.heads[k + 3];
            let (ok, no) = if look.negated {
                (l.back, cont)
            } else {
                (cont, l.back)
            };
            let w = super::btlookn::look1_wide(p, k);
            let a = look_at_insns(q, super::btlook::look_behind(look), no, l.ncl, l.bail, w);
            let af = look_at_f(look, l.ncl, l.bail, w);
            lemma_look_at_f_len(q, look, no, l.ncl, l.bail, w);
            let al = a.len() as int;
            let sets = l.ins[k + 1];
            let u = lunits_insns(q + al, sets, 0, l.ncl, l.bail, no);
            let uf = lunits_f(sets, 0, l.ncl, l.bail);
            let b = seq![b_to(q + al + u.len(), ok)];
            assert(t == a + u + b);
            assert(ft == af + uf + seq![bd()]);
            lemma_at_code_split(is, q, a + u, b);
            lemma_at_code_split(is, q, a, u);
            lemma_at_f_split(fs, q, af + uf, seq![bd()]);
            lemma_at_f_split(fs, q, af, uf);
            let ue = q + al + u.len();
            if sets.len() > 0 {
                lemma_lunits_first(sets, 0, l.ncl, l.bail);
                assert(fs[q + al + 0] == uf[0]);
            }
            lemma_lunits_f_len(q + al, sets, 0, l.ncl, l.bail, no);
            assert(fs[ue + 0] == seq![bd()][0]);
            lemma_lunits(is, fs, sh, l, q + al, sets, 0, no);
            lemma_at(is, ue, b, 0);
            lemma_b_hd(is, fs, sh, l, ue, ok, bd());
            // The cursor's place.
            lemma_look_at_cert(is, fs, sh, l, q, look, no, w);
            assert forall|x: int| q <= x < e implies #[trigger] lok(is, fs, sh, x) by {
                if x < q + al {
                } else if x < ue {
                } else {
                    assert(x == ue);
                }
            }
        },
        _ => {
            assert(t == seq![b_to(q, bail_pc())]);
            assert(fs[q + 0] == ft[0]);
            lemma_at(is, q, t, 0);
            lemma_br(q, bail_pc());
            assert(lok(is, fs, sh, q));
        },
    }
}

// ---- Control and state items ----

/// The head of instruction `j` has [`hd`]: it is charged.
pub(crate) open spec fn hd_at(fs: Seq<Facts>, l: BtLay, j: int) -> bool {
    0 <= l.heads[j] < fs.len() && fs[l.heads[j]] == hd()
}

/// A `b` at `q` with the facts `f` (a body's or a resume's) to a place
/// with [`hd`] is certified.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_b_hd(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, to: int, f: Facts)
    requires
        lctx(is, fs, sh, l),
        0 <= q < is.len(),
        is[q] == b_to(q, to),
        fs[q] == f,
        f == bd() || f == rs() || f == hd(),
        0 <= to < is.len(),
        fs[to] == hd(),
        to <= q ==> f.paid,
    ensures
        lok(is, fs, sh, q),
{
    lemma_br(q, to);
}

/// The facts of the control item at `k` ([`ctl_insns`]).
pub(crate) open spec fn ctl_f(p: Program<u8>, l: BtLay, k: int) -> Seq<Facts> {
    match p.insts@[k] {
        Inst::Split { first, .. } => push_f(l, bd()) + (if first as int != k + 1 {
            seq![rs()]
        } else {
            seq![]
        }),
        Inst::Jump(t) => if t as int != k + 1 {
            seq![bd()]
        } else {
            seq![]
        },
        // A callout point (BT-callout-nop, #1831): no words.
        Inst::Callout(_) => seq![],
        _ => seq![bd()],
    }
}

/// A `Split`'s template at `q` (`first` its first branch's head, `st`
/// its site) from [`bd`] is certified.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_split(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, st: int, fall: bool, h: int)
    requires
        lctx(is, fs, sh, l),
        0 <= st < 0x400,
        at_code(is, q, push_insns(q, st, l) + (if !fall {
            seq![b_to(q + push_len(l), h)]
        } else {
            seq![]
        })),
        at_f(fs, q, push_f(l, bd()) + (if !fall {
            seq![rs()]
        } else {
            seq![]
        })),
        q + push_len(l) < is.len(),
        fall ==> sub(fs[q + push_len(l)], rs()),
        !fall ==> 0 <= h < is.len() && fs[h] == hd(),
    ensures
        forall|pc: int| q <= pc < q + push_len(l) + (if fall { 0int } else { 1int }) ==> #[trigger] lok(is, fs, sh, pc),
{
    let pu = push_insns(q, st, l);
    let tb: Seq<Insn> = if !fall {
        seq![b_to(q + push_len(l), h)]
    } else {
        seq![]
    };
    let tf: Seq<Facts> = if !fall {
        seq![rs()]
    } else {
        seq![]
    };
    super::btrun::lemma_snap_len(0, nv(l));
    lemma_at_code_split(is, q, pu, tb);
    lemma_at_f_split(fs, q, push_f(l, bd()), tf);
    if !fall {
        lemma_at(is, q + push_len(l), tb, 0);
        assert(fs[q + push_len(l) + 0] == tf[0]);
        lemma_b_hd(is, fs, sh, l, q + push_len(l), h, rs());
        assert(sub(fs[q + push_len(l)], rs()));
    }
    lemma_push(is, fs, sh, l, q, st, bd());
}

/// What the control item at `k` takes of [`inst_ok`]: a `Split`'s
/// branches and site, a `Jump`'s target.
proof fn lemma_ctl_ok(p: Program<u8>, l: BtLay, k: int)
    requires
        inst_ok(p, l, k),
        0 <= k < p.insts@.len(),
    ensures
        p.insts@[k] matches Inst::Split { first, second } ==> (first as int) < p.insts@.len() && 0 <= l.site[k]
            < nsites(l),
        p.insts@[k] matches Inst::Jump(t) ==> (t as int) < p.insts@.len(),
{
    reveal(inst_ok);
}

/// The control item at `k` at `q` from [`bd`] is certified, given the
/// facts at the heads it goes to and after it (a `Split`'s push taken).
pub(crate) proof fn lemma_ctl(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int)
    requires
        lctx(is, fs, sh, l),
        p.insts@[k] is Split || p.insts@[k] is Jump || p.insts@[k] is Fail || p.insts@[k] is Callout,
        0 <= k < p.insts@.len(),
        inst_ok(p, l, k),
        nsites(l) <= 1023,
        at_code(is, q, ctl_insns(p, l, k, q)),
        at_f(fs, q, ctl_f(p, l, k)),
        q + ctl_insns(p, l, k, q).len() <= l.back,
        sub(fs[q + ctl_insns(p, l, k, q).len()], rs()),
        forall|j: int| 0 <= j < p.insts@.len() && goes_to(p.insts@[k], k, j) ==> hd_at(fs, l, j),
    ensures
        ctl_f(p, l, k).len() == ctl_insns(p, l, k, q).len(),
        forall|pc: int| q <= pc < q + ctl_insns(p, l, k, q).len() ==> #[trigger] lok(is, fs, sh, pc),
{
    lemma_ctl_ok(p, l, k);
    match p.insts@[k] {
        Inst::Split { first, second } => {
            assert(goes_to(p.insts@[k], k, first as int));
            assert(hd_at(fs, l, first as int));
            super::btrun::lemma_snap_len(0, nv(l));
            let tb: Seq<Insn> = if first as int != k + 1 {
                seq![b_to(q + push_len(l), l.heads[first as int])]
            } else {
                seq![]
            };
            let tf: Seq<Facts> = if first as int != k + 1 {
                seq![rs()]
            } else {
                seq![]
            };
            assert(ctl_insns(p, l, k, q) == push_insns(q, l.site[k], l) + tb);
            assert(ctl_f(p, l, k) == push_f(l, bd()) + tf);
            assert(push_insns(q, l.site[k], l).len() == push_len(l));
            lemma_split(is, fs, sh, l, q, l.site[k], first as int == k + 1, l.heads[first as int]);
        },
        Inst::Jump(t) => {
            assert(goes_to(p.insts@[k], k, t as int));
            assert(hd_at(fs, l, t as int));
            if t as int != k + 1 {
                lemma_at(is, q, ctl_insns(p, l, k, q), 0);
                assert(fs[q + 0] == ctl_f(p, l, k)[0]);
                lemma_b_hd(is, fs, sh, l, q, l.heads[t as int], bd());
            }
        },
        // A callout point (BT-callout-nop, #1831): no words.
        Inst::Callout(_) => {},
        _ => {
            lemma_at(is, q, ctl_insns(p, l, k, q), 0);
            assert(fs[q + 0] == ctl_f(p, l, k)[0]);
            lemma_b_hd(is, fs, sh, l, q, l.back, bd());
        },
    }
}

/// The words of the state item at `k` ([`state_insns`]).
pub(crate) open spec fn state_len(p: Program<u8>, k: int) -> int {
    match p.insts@[k] {
        Inst::Capture { .. } => 11,
        Inst::RegSet { .. } => 6,
        _ => 5,
    }
}

/// What the state item at `k` takes of [`inst_ok`]: its slot, register,
/// group and data word are in the layout.
proof fn lemma_state_ok(p: Program<u8>, l: BtLay, k: int)
    requires
        inst_ok(p, l, k),
        0 <= k < p.insts@.len(),
    ensures
        p.insts@[k] matches Inst::Save(j) ==> (j as int) < l.nslots,
        p.insts@[k] matches Inst::Capture { group, reg } ==> (reg as int) < l.nregs && group <= p.captures,
        p.insts@[k] matches Inst::RegSavePos { reg } ==> (reg as int) < l.nregs,
        p.insts@[k] matches Inst::RegSet { reg, .. } ==> (reg as int) < l.nregs && d0(l) <= l.dw[k] < d0(l)
            + l.data.len(),
{
    reveal(inst_ok);
}

/// The state item at `k` at `q` is certified with [`bd`] throughout,
/// given the facts after it.
pub(crate) proof fn lemma_state(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int)
    requires
        lctx(is, fs, sh, l),
        p.insts@[k] is SetStart || p.insts@[k] is Save || p.insts@[k] is Capture || p.insts@[k] is RegSavePos
            || p.insts@[k] is RegSet,
        0 <= k < p.insts@.len(),
        inst_ok(p, l, k),
        l.nslots == 2 * (p.captures + 1) && l.nregs == p.regs as int,
        sh.bw as int == d0(l) + l.data.len(),
        at_code(is, q, state_insns(p, l, k, q)),
        at_f(fs, q, same(state_len(p, k), bd())),
        q + state_len(p, k) < is.len(),
        sub(fs[q + state_len(p, k)], bd()),
    ensures
        state_insns(p, l, k, q).len() == state_len(p, k),
        forall|pc: int| q <= pc < q + state_len(p, k) ==> #[trigger] lok(is, fs, sh, pc),
{
    lemma_state_ok(p, l, k);
    let vreg = V0 + l.nslots;
    lemma_same(fs, q, state_len(p, k), bd());
    match p.insts@[k] {
        Inst::Save(j) => {
            lemma_store(is, fs, sh, l, q, seq![], 0, 2, V0 + j, bd());
        },
        Inst::Capture { group, reg } => {
            let a = store_insns(q, seq![Insn::LdrBlk { t: 11, k: (vreg + reg) as u32 }], 11, V0 + 2 * group, l);
            let b = store_insns(q + 6, seq![], 2, V0 + 2 * group + 1, l);
            assert(a.len() == 6);
            lemma_at_code_split(is, q, a, b);
            lemma_store(is, fs, sh, l, q, seq![Insn::LdrBlk { t: 11, k: (vreg + reg) as u32 }], (vreg + reg) as u32, 11, V0 + 2 * group, bd());
            lemma_store(is, fs, sh, l, q + 6, seq![], 0, 2, V0 + 2 * group + 1, bd());
        },
        Inst::RegSavePos { reg } => {
            lemma_store(is, fs, sh, l, q, seq![], 0, 2, vreg + reg, bd());
        },
        Inst::RegSet { reg, .. } => {
            lemma_store(is, fs, sh, l, q, seq![Insn::LdrBlk { t: 11, k: l.dw[k] as u32 }], l.dw[k] as u32, 11, vreg + reg, bd());
        },
        _ => {
            lemma_store(is, fs, sh, l, q, seq![], 0, 2, vstart(l), bd());
        },
    }
}


// ---- Repeats ----

/// `f` with the flags of a compare of x2 with a register.
pub(crate) open spec fn fx2f(f: Facts) -> Facts {
    Facts { fx2: true, ..f }
}

/// The facts of the `RepeatOne` at `k` ([`rep_insns`]) from [`bd`]: the
/// run's loop head has [`lp`], and the frame is pushed from it; with `pk`,
/// the peek after the run has [`lp`]'s too.
pub(crate) open spec fn rep_f(l: BtLay, k: int, mode: RepeatMode, pk: bool) -> Seq<Facts> {
    let ins = l.ins[k + 1][0];
    if mode == RepeatMode::Lazy {
        seq![bd(), lp()] + ut_f(ins, l.ncl, l.bail, lp()) + seq![ut_out(lp()), ut_out(lp())] + pk_tail_f(l.ncl, l.bail, pk)
            + seq![lp(), lp()] + push_f(l, lp()) + seq![hd()]
    } else {
        seq![bd(), bd(), lp()] + ut_f(ins, l.ncl, l.bail, lp()) + seq![ut_out(lp()), ut_out(lp())] + pk_tail_f(
            l.ncl,
            l.bail,
            pk,
        ) + seq![lp(), lp(), lp(), fx2f(lp())] + (if mode == RepeatMode::Greedy {
            seq![fx2f(lp())] + push_f(l, lp())
        } else {
            seq![]
        }) + seq![hd()]
    }
}

/// What the `RepeatOne` at `k` takes of [`inst_ok`]: its item, its data
/// words and its site.
proof fn lemma_rep_ok(p: Program<u8>, l: BtLay, k: int)
    requires
        inst_ok(p, l, k),
        0 <= k < p.insts@.len(),
        p.insts@[k] is RepeatOne,
    ensures
        k + 2 < p.insts@.len(),
        d0(l) <= l.dw[k] && l.dw[k] + 1 < d0(l) + l.data.len(),
        p.insts@[k]->RepeatOne_mode != RepeatMode::Possessive ==> 0 <= l.site[k] < nsites(l),
{
    reveal(inst_ok);
}

/// A lazy repeat's first words at `q`: the count, then the loop head.
#[verifier::spinoff_prover]
proof fn lemma_rep_lz0(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, d: int, done: int)
    requires
        lctx(is, fs, sh, l),
        0 <= q && q + 2 < done < is.len(),
        d < sh.bw,
        0 <= d,
        is[q] == (Insn::LdrBlk { t: 15, k: d as u32 }),
        is[q + 1] == cbx(q + 1, 15, false, done),
        fs[q] == bd() && fs[q + 1] == lp() && fs[q + 2] == lp() && fs[done] == lp(),
    ensures
        lok(is, fs, sh, q),
        lok(is, fs, sh, q + 1),
{
    lemma_br(q + 1, done);
}

/// A greedy or possessive repeat's first words at `q`: the position
/// kept, the count, then the loop head.
#[verifier::spinoff_prover]
proof fn lemma_rep_gr0(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, d: int, done: int)
    requires
        lctx(is, fs, sh, l),
        0 <= q && q + 3 < done < is.len(),
        d < sh.bw,
        0 <= d,
        is[q] == (Insn::Mov { d: 17, s: 2 }),
        is[q + 1] == (Insn::LdrBlk { t: 15, k: d as u32 }),
        is[q + 2] == cbx(q + 2, 15, false, done),
        fs[q] == bd() && fs[q + 1] == bd() && fs[q + 2] == lp() && fs[q + 3] == lp() && fs[done] == lp(),
    ensures
        forall|pc: int| q <= pc < q + 3 ==> #[trigger] lok(is, fs, sh, pc),
{
    lemma_br(q + 2, done);
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 1));
    assert(lok(is, fs, sh, q + 2));
}

/// What a repeat's proof takes of its place: its data words, its site,
/// the head after it and its continuation's (charged), and its end before
/// the backtrack routine.
pub(crate) open spec fn rep_pre(fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, len: int, d: int, st: int, nh: int) -> bool {
    &&& 0 <= q
    &&& d0(l) <= d && d + 1 < sh.bw
    &&& 0 <= st < 0x400
    &&& q + len <= l.back
    &&& q + len <= nh < fs.len()
    &&& fs[nh] == hd()
}

/// A repeat item's peek's words and facts ([`pk_tail`], [`pk_tail_f`])
/// are [`pkw`]'s, a peek's from [`lp`].
pub(crate) proof fn lemma_pk_tail_len(q: int, n: int, bb: bool, pk: bool)
    requires
        0 <= n,
    ensures
        pk_tail(q, n, bb, pk).len() == pkw(n, bb, pk),
        pk_tail_f(n, bb, pk).len() == pkw(n, bb, pk),
        0 <= pkw(n, bb, pk) <= 7,
        pk ==> pk_tail_f(n, bb, pk)[0] == lp(),
{
}

/// A repeat loop's count down at `r` and its back edge to its head `h`.
#[verifier::spinoff_prover]
proof fn lemma_rep_back_edge(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, r: int, h: int)
    requires
        lctx(is, fs, sh, l),
        0 <= h < r,
        r + 1 < is.len(),
        is[r] == (Insn::SubImm { d: 15, n: 15, imm: 1 }),
        is[r + 1] == b_to(r + 1, h),
        fs[r] == ut_out(lp()) && fs[r + 1] == ut_out(lp()) && fs[h] == lp(),
    ensures
        lok(is, fs, sh, r),
        lok(is, fs, sh, r + 1),
{
    lemma_br(r + 1, h);
    assert(lok(is, fs, sh, r));
    assert(lok(is, fs, sh, r + 1));
}

/// A lazy repeat's words past its run at `t0`: the counts left, and the
/// branch past the push to `nx` when there are none.
#[verifier::spinoff_prover]
proof fn lemma_rep_lz2(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, t0: int, d: int, nx: int)
    requires
        lctx(is, fs, sh, l),
        0 <= t0 && t0 + 2 < nx < is.len(),
        d < sh.bw,
        0 <= d,
        is[t0] == (Insn::LdrBlk { t: 14, k: d as u32 }),
        is[t0 + 1] == cbx(t0 + 1, 14, false, nx),
        fs[t0] == lp() && fs[t0 + 1] == lp() && fs[t0 + 2] == lp() && fs[nx] == hd(),
    ensures
        lok(is, fs, sh, t0),
        lok(is, fs, sh, t0 + 1),
{
    lemma_br(t0 + 1, nx);
    assert(lok(is, fs, sh, t0));
    assert(lok(is, fs, sh, t0 + 1));
}

/// A greedy or possessive repeat's words past its run at `t0`: the floor
/// and its test, and a greedy one's branch past its push to `nx`.
#[verifier::spinoff_prover]
proof fn lemma_rep_gr2(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, t0: int, d: int, greedy: bool, nx: int)
    requires
        lctx(is, fs, sh, l),
        0 <= t0,
        t0 + 4 + (if greedy { 1int } else { 0int }) < is.len(),
        t0 + 4 + (if greedy { 1int } else { 0int }) <= nx < is.len(),
        nx < l.back,
        d < sh.bw,
        0 <= d,
        is[t0] == (Insn::LdrBlk { t: 15, k: d as u32 }),
        is[t0 + 1] == (Insn::AddReg { d: 14, n: 17, m: 15 }),
        is[t0 + 2] == (Insn::CmpReg { n: 2, m: 14 }),
        is[t0 + 3] == bc(t0 + 3, Cond::Lo, l.back),
        greedy ==> is[t0 + 4] == bc(t0 + 4, Cond::Ls, nx),
        !greedy ==> nx == t0 + 4,
        fs[t0] == lp() && fs[t0 + 1] == lp() && fs[t0 + 2] == lp() && fs[t0 + 3] == fx2f(lp()) && fs[nx] == hd(),
        greedy ==> fs[t0 + 4] == fx2f(lp()) && fs[t0 + 5] == lp(),
    ensures
        forall|pc: int| t0 <= pc < t0 + 4 + (if greedy { 1int } else { 0int }) ==> #[trigger] lok(is, fs, sh, pc),
{
    lemma_br(t0 + 3, l.back);
    assert(lok(is, fs, sh, t0));
    assert(lok(is, fs, sh, t0 + 1));
    assert(lok(is, fs, sh, t0 + 2));
    if greedy {
        lemma_br(t0 + 4, nx);
        assert(lok(is, fs, sh, t0 + 3));
        assert(lok(is, fs, sh, t0 + 4));
    } else {
        assert(lok(is, fs, sh, t0 + 3));
    }
}

/// A repeat's run at `q`, its loop head at `q + h0` (`h0` its count's
/// words, 2 for a greedy or possessive repeat's, 1 for a lazy one's): the
/// count's words `a`, the loop head, the item's unit test to `fail`, the
/// count down and the back edge, then with `pk` the peek.
pub(crate) open spec fn run_insns(q: int, a: Seq<Insn>, l: BtLay, k: int, fail: int, pk: bool) -> Seq<Insn> {
    let ins = l.ins[k + 1][0];
    let u = ut_len(ins, l.ncl, l.bail);
    let h = q + a.len();
    a + seq![cbx(h, 15, false, h + 3 + u)] + ut_insns(h + 1, ins, l.ncl, l.bail, fail) + seq![
        Insn::SubImm { d: 15, n: 15, imm: 1 },
        b_to(h + 2 + u, h),
    ] + pk_tail(h + 3 + u, l.ncl, l.bail, pk)
}

/// [`run_insns`]' facts, `fa` the count's.
pub(crate) open spec fn run_f(fa: Seq<Facts>, l: BtLay, k: int, pk: bool) -> Seq<Facts> {
    fa + seq![lp()] + ut_f(l.ins[k + 1][0], l.ncl, l.bail, lp()) + seq![ut_out(lp()), ut_out(lp())] + pk_tail_f(
        l.ncl,
        l.bail,
        pk,
    )
}

/// A repeat's run at `q` ([`run_insns`]) is certified from the count's
/// facts `fa`, its words' each certified, given the facts at its end and
/// at `fail`.
#[verifier::spinoff_prover]
proof fn lemma_run(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    k: int,
    q: int,
    a: Seq<Insn>,
    fa: Seq<Facts>,
    fail: int,
    pk: bool,
)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        1 <= a.len() <= 2,
        fa.len() == a.len(),
        at_code(is, q, run_insns(q, a, l, k, fail, pk)),
        at_f(fs, q, run_f(fa, l, k, pk)),
        q + run_insns(q, a, l, k, fail, pk).len() < is.len(),
        fs[q + run_insns(q, a, l, k, fail, pk).len()] == lp(),
        fail_ok(fs, q + a.len() + 1, ut_len(l.ins[k + 1][0], l.ncl, l.bail), fail, lp()),
        fail < is.len(),
    ensures
        run_insns(q, a, l, k, fail, pk).len() == a.len() + 3 + ut_len(l.ins[k + 1][0], l.ncl, l.bail) + pkw(
            l.ncl,
            l.bail,
            pk,
        ),
        run_f(fa, l, k, pk).len() == run_insns(q, a, l, k, fail, pk).len(),
        forall|pc: int| q + a.len() <= pc < q + run_insns(q, a, l, k, fail, pk).len() ==> #[trigger] lok(is, fs, sh, pc),
{
    let ins = l.ins[k + 1][0];
    let n = l.ncl;
    let bb = l.bail;
    let u = ut_len(ins, n, bb);
    let z = pkw(n, bb, pk);
    let h = q + a.len();
    let hc = seq![cbx(h, 15, false, h + 3 + u)];
    let ui = ut_insns(h + 1, ins, n, bb, fail);
    let b1 = seq![Insn::SubImm { d: 15, n: 15, imm: 1 }, b_to(h + 2 + u, h)];
    let pkc = pk_tail(h + 3 + u, n, bb, pk);
    let fh = seq![lp()];
    let fu_ = ut_f(ins, n, bb, lp());
    let fb1 = seq![ut_out(lp()), ut_out(lp())];
    let fpk = pk_tail_f(n, bb, pk);
    lemma_ut_f(ins, n, bb, lp());
    super::btrep::lemma_ut_len(h + 1, ins, n, bb, fail);
    lemma_pk_tail_len(h + 3 + u, n, bb, pk);
    lemma_at_code_split(is, q, a + hc + ui + b1, pkc);
    lemma_at_code_split(is, q, a + hc + ui, b1);
    lemma_at_code_split(is, q, a + hc, ui);
    lemma_at_code_split(is, q, a, hc);
    lemma_at_f_split(fs, q, fa + fh + fu_ + fb1, fpk);
    lemma_at_f_split(fs, q, fa + fh + fu_, fb1);
    lemma_at_f_split(fs, q, fa + fh, fu_);
    lemma_at_f_split(fs, q, fa, fh);
    let e = h + 3 + u;
    lemma_at(is, h, hc, 0);
    assert(fs[h + 0] == fh[0]);
    assert(fs[h + 1 + 0] == fu_[0]);
    lemma_at(is, h + 1 + u, b1, 0);
    lemma_at(is, h + 1 + u, b1, 1);
    assert(fs[h + 1 + u + 0] == fb1[0] && fs[h + 1 + u + 1] == fb1[1]);
    // The loop head: on, or past the run to its peek or its end.
    assert(fs[e] == lp()) by {
        if pk {
            assert(fs[e + 0] == fpk[0]);
        }
    }
    lemma_br(h, e);
    assert(lok(is, fs, sh, h));
    lemma_ut(is, fs, sh, l, h + 1, ins, n, bb, fail, lp());
    lemma_rep_back_edge(is, fs, sh, l, h + 1 + u, h);
    if pk {
        assert(pkc == peek_insns(e, n, bb));
        lemma_peek(is, fs, sh, l, e, lp());
    }
    assert forall|pc: int| h <= pc < e + z implies #[trigger] lok(is, fs, sh, pc) by {
        if pc == h {
        } else if pc < h + 1 + u {
        } else if pc < e {
            assert(pc == h + 1 + u || pc == h + 2 + u);
        } else {
        }
    }
}

/// Where a lazy repeat's parts ([`rep_insns`], [`rep_f`]) are: its run
/// ([`run_insns`]) at `q`, its counts past the minimum at `t0`, its frame
/// past them, and its branch on at `nx`.
#[verifier::spinoff_prover]
proof fn lemma_lz_layout(is: Seq<Insn>, fs: Seq<Facts>, q: int, l: BtLay, k: int, pk: bool)
    requires
        at_code(is, q, rep_insns(q, l, k, RepeatMode::Lazy, pk)),
        at_f(fs, q, rep_f(l, k, RepeatMode::Lazy, pk)),
        1 <= l.ncl <= 256,
        1 <= nv(l),
        0 <= l.dw[k] < 0x1000,
    ensures
        ({
            let ins = l.ins[k + 1][0];
            let u = ut_len(ins, l.ncl, l.bail);
            let ln = u + pkw(l.ncl, l.bail, pk);
            let d = l.dw[k];
            let t0 = q + 4 + ln;
            let nx = q + 6 + ln + push_len(l);
            let a = seq![Insn::LdrBlk { t: 15, k: d as u32 }];
            &&& at_code(is, q, run_insns(q, a, l, k, l.back, pk))
            &&& at_f(fs, q, run_f(seq![bd()], l, k, pk))
            &&& run_insns(q, a, l, k, l.back, pk).len() == 4 + ln
            &&& is[q] == (Insn::LdrBlk { t: 15, k: d as u32 }) && is[q + 1] == cbx(q + 1, 15, false, q + 4 + u)
            &&& fs[q] == bd() && fs[q + 1] == lp() && fs[q + 2] == lp() && fs[q + 4 + u] == lp()
            &&& is[t0] == (Insn::LdrBlk { t: 14, k: (d + 1) as u32 }) && is[t0 + 1] == cbx(t0 + 1, 14, false, nx)
            &&& fs[t0] == lp() && fs[t0 + 1] == lp() && fs[t0 + 2] == lp()
            &&& at_code(is, t0 + 2, push_insns(t0 + 2, l.site[k], l))
            &&& at_f(fs, t0 + 2, push_f(l, lp()))
            &&& is[nx] == b_to(nx, l.heads[k + 2]) && fs[nx] == hd()
            &&& rep_insns(q, l, k, RepeatMode::Lazy, pk).len() == nx + 1 - q
            &&& rep_f(l, k, RepeatMode::Lazy, pk).len() == rep_insns(q, l, k, RepeatMode::Lazy, pk).len()
            &&& 0 <= u
        }),
{
    let ins = l.ins[k + 1][0];
    let n = l.ncl;
    let bb = l.bail;
    let u = ut_len(ins, n, bb);
    let ln = u + pkw(n, bb, pk);
    let d = l.dw[k];
    let t0 = q + 4 + ln;
    let nx = q + 6 + ln + push_len(l);
    let a = seq![Insn::LdrBlk { t: 15, k: d as u32 }];
    let c0 = seq![cbx(q + 1, 15, false, q + 4 + u)];
    let a2 = seq![Insn::LdrBlk { t: 15, k: d as u32 }, cbx(q + 1, 15, false, q + 4 + u)];
    let ui = ut_insns(q + 2, ins, n, bb, l.back);
    let b1 = seq![Insn::SubImm { d: 15, n: 15, imm: 1 }, b_to(q + 3 + u, q + 1)];
    let pkc = pk_tail(q + 4 + u, n, bb, pk);
    let b2 = seq![Insn::LdrBlk { t: 14, k: (d + 1) as u32 }, cbx(q + 5 + ln, 14, false, nx)];
    let pu = push_insns(q + 6 + ln, l.site[k], l);
    let c = seq![b_to(nx, l.heads[k + 2])];
    let fa2 = seq![bd(), lp()];
    let fu_ = ut_f(ins, n, bb, lp());
    let fb1 = seq![ut_out(lp()), ut_out(lp())];
    let fpk = pk_tail_f(n, bb, pk);
    let fb2 = seq![lp(), lp()];
    let fp = push_f(l, lp());
    let fc_ = seq![hd()];
    super::btrep::lemma_ut_len(q + 2, ins, n, bb, l.back);
    lemma_pk_tail_len(q + 4 + u, n, bb, pk);
    lemma_ut_f(ins, n, bb, lp());
    super::btrun::lemma_snap_len(0, nv(l));
    assert(a + c0 =~= a2);
    assert(seq![bd()] + seq![lp()] =~= fa2);
    assert(run_insns(q, a, l, k, l.back, pk) == a2 + ui + b1 + pkc);
    assert(run_f(seq![bd()], l, k, pk) == fa2 + fu_ + fb1 + fpk);
    assert(rep_insns(q, l, k, RepeatMode::Lazy, pk) == a2 + ui + b1 + pkc + b2 + pu + c);
    assert(rep_f(l, k, RepeatMode::Lazy, pk) == fa2 + fu_ + fb1 + fpk + fb2 + fp + fc_);
    let run = a2 + ui + b1 + pkc;
    let frun = fa2 + fu_ + fb1 + fpk;
    lemma_at_code_split(is, q, run + b2 + pu, c);
    lemma_at_code_split(is, q, run + b2, pu);
    lemma_at_code_split(is, q, run, b2);
    lemma_at_f_split(fs, q, frun + fb2 + fp, fc_);
    lemma_at_f_split(fs, q, frun + fb2, fp);
    lemma_at_f_split(fs, q, frun, fb2);
    lemma_at_f_split(fs, q, fa2 + fu_ + fb1, fpk);
    lemma_at_f_split(fs, q, fa2 + fu_, fb1);
    lemma_at_f_split(fs, q, fa2, fu_);
    lemma_at_code_split(is, q, a2 + ui + b1, pkc);
    lemma_at_code_split(is, q, a2 + ui, b1);
    lemma_at_code_split(is, q, a2, ui);
    lemma_at(is, t0, b2, 0);
    lemma_at(is, t0, b2, 1);
    assert(fs[t0 + 0] == fb2[0] && fs[t0 + 1] == fb2[1]);
    assert(fs[t0 + 2 + 0] == fp[0]);
    assert(fs[nx + 0] == fc_[0]);
    lemma_at(is, nx, c, 0);
    lemma_at(is, q, a2, 0);
    lemma_at(is, q, a2, 1);
    assert(fs[q + 0] == fa2[0] && fs[q + 1] == fa2[1]);
    assert(fs[q + 2 + 0] == fu_[0]);
    if pk {
        assert(fs[q + 4 + u + 0] == fpk[0]);
    } else {
        assert(q + 4 + u == t0);
    }
}

/// Where a greedy or possessive repeat's parts ([`rep_insns`], [`rep_f`])
/// are: its run ([`run_insns`]) at `q`, its floor test at `done`, a greedy
/// repeat's frame past it, and its branch on at `nx`.
#[verifier::spinoff_prover]
proof fn lemma_go_layout(is: Seq<Insn>, fs: Seq<Facts>, q: int, l: BtLay, k: int, mode: RepeatMode, pk: bool)
    requires
        mode != RepeatMode::Lazy,
        at_code(is, q, rep_insns(q, l, k, mode, pk)),
        at_f(fs, q, rep_f(l, k, mode, pk)),
        1 <= l.ncl <= 256,
        1 <= nv(l),
        0 <= l.dw[k] < 0x1000,
    ensures
        ({
            let ins = l.ins[k + 1][0];
            let u = ut_len(ins, l.ncl, l.bail);
            let ln = u + pkw(l.ncl, l.bail, pk);
            let d = l.dw[k];
            let done = q + 5 + ln;
            let greedy = mode == RepeatMode::Greedy;
            let nx = if greedy {
                q + 10 + ln + push_len(l)
            } else {
                q + 9 + ln
            };
            let a = seq![Insn::Mov { d: 17, s: 2 }, Insn::LdrBlk { t: 15, k: (d + 1) as u32 }];
            &&& at_code(is, q, run_insns(q, a, l, k, done, pk))
            &&& at_f(fs, q, run_f(seq![bd(), bd()], l, k, pk))
            &&& run_insns(q, a, l, k, done, pk).len() == 5 + ln
            &&& is[q] == (Insn::Mov { d: 17, s: 2 }) && is[q + 1] == (Insn::LdrBlk { t: 15, k: (d + 1) as u32 })
            &&& is[q + 2] == cbx(q + 2, 15, false, q + 5 + u)
            &&& fs[q] == bd() && fs[q + 1] == bd() && fs[q + 2] == lp() && fs[q + 3] == lp() && fs[q + 5 + u] == lp()
            &&& is[done] == (Insn::LdrBlk { t: 15, k: d as u32 }) && is[done + 1] == (Insn::AddReg { d: 14, n: 17, m: 15 })
            &&& is[done + 2] == (Insn::CmpReg { n: 2, m: 14 }) && is[done + 3] == bc(done + 3, Cond::Lo, l.back)
            &&& fs[done] == lp() && fs[done + 1] == lp() && fs[done + 2] == lp() && fs[done + 3] == fx2f(lp())
            &&& greedy ==> is[done + 4] == bc(done + 4, Cond::Ls, nx) && fs[done + 4] == fx2f(lp()) && fs[done + 5] == lp()
                && at_code(is, done + 5, push_insns(done + 5, l.site[k], l)) && at_f(fs, done + 5, push_f(l, lp()))
            &&& !greedy ==> nx == done + 4
            &&& is[nx] == b_to(nx, l.heads[k + 2]) && fs[nx] == hd()
            &&& rep_insns(q, l, k, mode, pk).len() == nx + 1 - q
            &&& rep_f(l, k, mode, pk).len() == rep_insns(q, l, k, mode, pk).len()
            &&& 0 <= u
        }),
{
    // The code's and the facts' halves, each on a prover of its own
    // (BT-mark part 2 headroom).
    lemma_go_code(is, q, l, k, mode, pk);
    lemma_go_facts(fs, q, l, k, mode, pk);
}

/// [`lemma_go_layout`]'s code: the parts of [`rep_insns`].
#[verifier::spinoff_prover]
proof fn lemma_go_code(is: Seq<Insn>, q: int, l: BtLay, k: int, mode: RepeatMode, pk: bool)
    requires
        mode != RepeatMode::Lazy,
        at_code(is, q, rep_insns(q, l, k, mode, pk)),
        1 <= l.ncl <= 256,
        1 <= nv(l),
        0 <= l.dw[k] < 0x1000,
    ensures
        ({
            let ins = l.ins[k + 1][0];
            let u = ut_len(ins, l.ncl, l.bail);
            let ln = u + pkw(l.ncl, l.bail, pk);
            let d = l.dw[k];
            let done = q + 5 + ln;
            let greedy = mode == RepeatMode::Greedy;
            let nx = if greedy {
                q + 10 + ln + push_len(l)
            } else {
                q + 9 + ln
            };
            let a = seq![Insn::Mov { d: 17, s: 2 }, Insn::LdrBlk { t: 15, k: (d + 1) as u32 }];
            &&& at_code(is, q, run_insns(q, a, l, k, done, pk))
            &&& run_insns(q, a, l, k, done, pk).len() == 5 + ln
            &&& is[q] == (Insn::Mov { d: 17, s: 2 }) && is[q + 1] == (Insn::LdrBlk { t: 15, k: (d + 1) as u32 })
            &&& is[q + 2] == cbx(q + 2, 15, false, q + 5 + u)
            &&& is[done] == (Insn::LdrBlk { t: 15, k: d as u32 }) && is[done + 1] == (Insn::AddReg { d: 14, n: 17, m: 15 })
            &&& is[done + 2] == (Insn::CmpReg { n: 2, m: 14 }) && is[done + 3] == bc(done + 3, Cond::Lo, l.back)
            &&& greedy ==> is[done + 4] == bc(done + 4, Cond::Ls, nx) && at_code(
                is,
                done + 5,
                push_insns(done + 5, l.site[k], l),
            )
            &&& !greedy ==> nx == done + 4
            &&& is[nx] == b_to(nx, l.heads[k + 2])
            &&& rep_insns(q, l, k, mode, pk).len() == nx + 1 - q
            &&& 0 <= u
        }),
{
    // The push's words are the caller's (BT-mark part 2: unfolding them
    // here took this past 65% of the default rlimit).
    hide(push_insns);
    let ins = l.ins[k + 1][0];
    let n = l.ncl;
    let bb = l.bail;
    let u = ut_len(ins, n, bb);
    let ln = u + pkw(n, bb, pk);
    let d = l.dw[k];
    let done = q + 5 + ln;
    super::btsim::lemma_push_insns_len(q + 10 + ln, l.site[k], l);
    let greedy = mode == RepeatMode::Greedy;
    let nx = if greedy {
        q + 10 + ln + push_len(l)
    } else {
        q + 9 + ln
    };
    let a = seq![Insn::Mov { d: 17, s: 2 }, Insn::LdrBlk { t: 15, k: (d + 1) as u32 }];
    let c0 = seq![cbx(q + 2, 15, false, q + 5 + u)];
    let a3 = seq![Insn::Mov { d: 17, s: 2 }, Insn::LdrBlk { t: 15, k: (d + 1) as u32 }, cbx(q + 2, 15, false, q + 5 + u)];
    let ui = ut_insns(q + 3, ins, n, bb, done);
    let b1 = seq![Insn::SubImm { d: 15, n: 15, imm: 1 }, b_to(q + 4 + u, q + 2)];
    let pkc = pk_tail(q + 5 + u, n, bb, pk);
    let b2 = seq![
        Insn::LdrBlk { t: 15, k: d as u32 },
        Insn::AddReg { d: 14, n: 17, m: 15 },
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 8 + ln, Cond::Lo, l.back),
    ];
    let g: Seq<Insn> = if greedy {
        seq![bc(q + 9 + ln, Cond::Ls, nx)] + push_insns(q + 10 + ln, l.site[k], l)
    } else {
        seq![]
    };
    let c = seq![b_to(nx, l.heads[k + 2])];
    super::btrep::lemma_ut_len(q + 3, ins, n, bb, done);
    lemma_pk_tail_len(q + 5 + u, n, bb, pk);
    assert(a + c0 =~= a3);
    assert(run_insns(q, a, l, k, done, pk) == a3 + ui + b1 + pkc);
    assert(rep_insns(q, l, k, mode, pk) == a3 + ui + b1 + pkc + b2 + g + c);
    let run = a3 + ui + b1 + pkc;
    lemma_at_code_split(is, q, run + b2 + g, c);
    lemma_at_code_split(is, q, run + b2, g);
    lemma_at_code_split(is, q, run, b2);
    lemma_at_code_split(is, q, a3 + ui + b1, pkc);
    lemma_at_code_split(is, q, a3 + ui, b1);
    lemma_at_code_split(is, q, a3, ui);
    assert forall|j: int| 0 <= j < 4 implies is[done + j] == b2[j] by {
        lemma_at(is, done, b2, j);
    }
    lemma_at(is, nx, c, 0);
    if greedy {
        let pu = push_insns(q + 10 + ln, l.site[k], l);
        lemma_at_code_split(is, done + 4, seq![bc(q + 9 + ln, Cond::Ls, nx)], pu);
        lemma_at(is, done + 4, seq![bc(q + 9 + ln, Cond::Ls, nx)], 0);
    }
    lemma_at(is, q, a3, 0);
    lemma_at(is, q, a3, 1);
    lemma_at(is, q, a3, 2);
}

/// [`lemma_go_layout`]'s facts: the parts of [`rep_f`].
#[verifier::spinoff_prover]
proof fn lemma_go_facts(fs: Seq<Facts>, q: int, l: BtLay, k: int, mode: RepeatMode, pk: bool)
    requires
        mode != RepeatMode::Lazy,
        at_f(fs, q, rep_f(l, k, mode, pk)),
        1 <= l.ncl <= 256,
        1 <= nv(l),
    ensures
        ({
            let ins = l.ins[k + 1][0];
            let u = ut_len(ins, l.ncl, l.bail);
            let ln = u + pkw(l.ncl, l.bail, pk);
            let done = q + 5 + ln;
            let greedy = mode == RepeatMode::Greedy;
            let nx = if greedy {
                q + 10 + ln + push_len(l)
            } else {
                q + 9 + ln
            };
            &&& at_f(fs, q, run_f(seq![bd(), bd()], l, k, pk))
            &&& fs[q] == bd() && fs[q + 1] == bd() && fs[q + 2] == lp() && fs[q + 3] == lp() && fs[q + 5 + u] == lp()
            &&& fs[done] == lp() && fs[done + 1] == lp() && fs[done + 2] == lp() && fs[done + 3] == fx2f(lp())
            &&& greedy ==> fs[done + 4] == fx2f(lp()) && fs[done + 5] == lp() && at_f(fs, done + 5, push_f(l, lp()))
            &&& fs[nx] == hd()
            &&& rep_f(l, k, mode, pk).len() == nx + 1 - q
        }),
{
    let ins = l.ins[k + 1][0];
    let n = l.ncl;
    let bb = l.bail;
    let u = ut_len(ins, n, bb);
    let ln = u + pkw(n, bb, pk);
    let done = q + 5 + ln;
    let greedy = mode == RepeatMode::Greedy;
    let nx = if greedy {
        q + 10 + ln + push_len(l)
    } else {
        q + 9 + ln
    };
    let fa3 = seq![bd(), bd(), lp()];
    let fu_ = ut_f(ins, n, bb, lp());
    let fb1 = seq![ut_out(lp()), ut_out(lp())];
    let fpk = pk_tail_f(n, bb, pk);
    let fb2 = seq![lp(), lp(), lp(), fx2f(lp())];
    let fg: Seq<Facts> = if greedy {
        seq![fx2f(lp())] + push_f(l, lp())
    } else {
        seq![]
    };
    let fc_ = seq![hd()];
    lemma_ut_f(ins, n, bb, lp());
    super::btrep::lemma_ut_len(q + 3, ins, n, bb, done);
    lemma_pk_tail_len(q + 5 + u, n, bb, pk);
    assert(seq![bd(), bd()] + seq![lp()] =~= fa3);
    assert(run_f(seq![bd(), bd()], l, k, pk) == fa3 + fu_ + fb1 + fpk);
    assert(rep_f(l, k, mode, pk) == fa3 + fu_ + fb1 + fpk + fb2 + fg + fc_);
    let frun = fa3 + fu_ + fb1 + fpk;
    lemma_at_f_split(fs, q, frun + fb2 + fg, fc_);
    lemma_at_f_split(fs, q, frun + fb2, fg);
    lemma_at_f_split(fs, q, frun, fb2);
    lemma_at_f_split(fs, q, fa3 + fu_ + fb1, fpk);
    lemma_at_f_split(fs, q, fa3 + fu_, fb1);
    lemma_at_f_split(fs, q, fa3, fu_);
    assert forall|j: int| 0 <= j < 4 implies fs[done + j] == fb2[j] by {
        assert(fs[done + j] == fb2[j]);
    }
    assert(fs[nx + 0] == fc_[0]);
    if greedy {
        lemma_at_f_split(fs, done + 4, seq![fx2f(lp())], push_f(l, lp()));
        assert(fs[done + 4 + 0] == fg[0]);
        assert(fs[done + 5 + 0] == push_f(l, lp())[0]);
    }
    assert(fs[q + 0] == fa3[0] && fs[q + 1] == fa3[1] && fs[q + 2] == fa3[2]);
    assert(fs[q + 3 + 0] == fu_[0]);
    if pk {
        assert(fs[q + 5 + u + 0] == fpk[0]);
    } else {
        assert(q + 5 + u == done);
    }
}

/// A lazy `RepeatOne` at `q` from [`bd`] is certified.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rep_lazy(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    k: int,
    q: int,
    st: int,
    nh: int,
    pk: bool,
)
    requires
        lctx(is, fs, sh, l),
        st == l.site[k],
        nh == l.heads[k + 2],
        at_code(is, q, rep_insns(q, l, k, RepeatMode::Lazy, pk)),
        at_f(fs, q, rep_f(l, k, RepeatMode::Lazy, pk)),
        rep_pre(fs, sh, l, q, rep_insns(q, l, k, RepeatMode::Lazy, pk).len() as int, l.dw[k], st, nh),
    ensures
        rep_f(l, k, RepeatMode::Lazy, pk).len() == rep_insns(q, l, k, RepeatMode::Lazy, pk).len(),
        forall|pc: int| q <= pc < q + rep_insns(q, l, k, RepeatMode::Lazy, pk).len() ==> #[trigger] lok(is, fs, sh, pc),
{
    let ins = l.ins[k + 1][0];
    let u = ut_len(ins, l.ncl, l.bail);
    let ln = u + pkw(l.ncl, l.bail, pk);
    let d = l.dw[k];
    let t0 = q + 4 + ln;
    let nx = q + 6 + ln + push_len(l);
    let a = seq![Insn::LdrBlk { t: 15, k: d as u32 }];
    lemma_lz_layout(is, fs, q, l, k, pk);
    lemma_pk_tail_len(q + 4 + u, l.ncl, l.bail, pk);
    super::btrun::lemma_snap_len(0, nv(l));
    assert(push_len(l) > 0);
    assert(q + 4 + u < t0 + 2 < nx < l.back < is.len());
    lemma_rep_lz0(is, fs, sh, l, q, d, q + 4 + u);
    lemma_run(is, fs, sh, l, k, q, a, seq![bd()], l.back, pk);
    lemma_rep_lz2(is, fs, sh, l, t0, d + 1, nx);
    lemma_push(is, fs, sh, l, t0 + 2, st, lp());
    lemma_b_hd(is, fs, sh, l, nx, nh, hd());
    let len = rep_insns(q, l, k, RepeatMode::Lazy, pk).len() as int;
    assert(len == nx + 1 - q);
    assert forall|pc: int| q <= pc < q + len implies #[trigger] lok(is, fs, sh, pc) by {
        if pc < q + 2 {
            assert(pc == q || pc == q + 1);
        } else if pc < t0 {
        } else if pc < t0 + 2 {
            assert(pc == t0 || pc == t0 + 1);
        } else if pc < nx {
        } else {
            assert(pc == nx);
        }
    }
}

/// A greedy or possessive repeat's words up to its floor test at `done`
/// ([`lemma_rep_greedy`]'s first part) are certified.
#[verifier::spinoff_prover]
proof fn lemma_go_head_ok(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q: int, mode: RepeatMode, pk: bool)
    requires
        lctx(is, fs, sh, l),
        mode != RepeatMode::Lazy,
        at_code(is, q, rep_insns(q, l, k, mode, pk)),
        at_f(fs, q, rep_f(l, k, mode, pk)),
        rep_pre(fs, sh, l, q, rep_insns(q, l, k, mode, pk).len() as int, l.dw[k], 0, l.heads[k + 2]),
    ensures
        forall|pc: int|
            q <= pc < q + 5 + ut_len(l.ins[k + 1][0], l.ncl, l.bail) + pkw(l.ncl, l.bail, pk) ==> #[trigger] lok(
                is,
                fs,
                sh,
                pc,
            ),
{
    let ins = l.ins[k + 1][0];
    let u = ut_len(ins, l.ncl, l.bail);
    let ln = u + pkw(l.ncl, l.bail, pk);
    let d = l.dw[k];
    let done = q + 5 + ln;
    let a = seq![Insn::Mov { d: 17, s: 2 }, Insn::LdrBlk { t: 15, k: (d + 1) as u32 }];
    lemma_go_layout(is, fs, q, l, k, mode, pk);
    lemma_pk_tail_len(q + 5 + u, l.ncl, l.bail, pk);
    lemma_rep_gr0(is, fs, sh, l, q, d + 1, q + 5 + u);
    lemma_run(is, fs, sh, l, k, q, a, seq![bd(), bd()], done, pk);
    assert forall|pc: int| q <= pc < done implies #[trigger] lok(is, fs, sh, pc) by {
        if pc < q + 2 {
            assert(pc == q || pc == q + 1);
        }
    }
}

/// A greedy or possessive repeat's words from its floor test at `done` on
/// ([`lemma_rep_greedy`]'s second part) are certified.
#[verifier::spinoff_prover]
proof fn lemma_go_tail_ok(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    k: int,
    q: int,
    mode: RepeatMode,
    st: int,
    nh: int,
    pk: bool,
)
    requires
        lctx(is, fs, sh, l),
        mode != RepeatMode::Lazy,
        mode == RepeatMode::Greedy ==> st == l.site[k],
        nh == l.heads[k + 2],
        at_code(is, q, rep_insns(q, l, k, mode, pk)),
        at_f(fs, q, rep_f(l, k, mode, pk)),
        rep_pre(fs, sh, l, q, rep_insns(q, l, k, mode, pk).len() as int, l.dw[k], st, nh),
    ensures
        rep_f(l, k, mode, pk).len() == rep_insns(q, l, k, mode, pk).len(),
        q + 5 + ut_len(l.ins[k + 1][0], l.ncl, l.bail) + pkw(l.ncl, l.bail, pk) <= q + rep_insns(q, l, k, mode, pk).len(),
        forall|pc: int|
            q + 5 + ut_len(l.ins[k + 1][0], l.ncl, l.bail) + pkw(l.ncl, l.bail, pk) <= pc < q + rep_insns(
                q,
                l,
                k,
                mode,
                pk,
            ).len() ==> #[trigger] lok(is, fs, sh, pc),
{
    let ins = l.ins[k + 1][0];
    let u = ut_len(ins, l.ncl, l.bail);
    let ln = u + pkw(l.ncl, l.bail, pk);
    let d = l.dw[k];
    let done = q + 5 + ln;
    let greedy = mode == RepeatMode::Greedy;
    let nx = if greedy {
        q + 10 + ln + push_len(l)
    } else {
        q + 9 + ln
    };
    lemma_go_layout(is, fs, q, l, k, mode, pk);
    super::btrun::lemma_snap_len(0, nv(l));
    if greedy {
        lemma_push(is, fs, sh, l, done + 5, st, lp());
    }
    lemma_rep_gr2(is, fs, sh, l, done, d, greedy, nx);
    lemma_b_hd(is, fs, sh, l, nx, nh, hd());
    assert forall|pc: int| done <= pc <= nx implies #[trigger] lok(is, fs, sh, pc) by {
        if pc < done + 4 + (if greedy { 1int } else { 0int }) {
        } else if pc < nx {
        } else {
            assert(pc == nx);
        }
    }
}

/// A greedy or possessive `RepeatOne` at `q` from [`bd`] is certified.
pub(crate) proof fn lemma_rep_greedy(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    k: int,
    q: int,
    mode: RepeatMode,
    st: int,
    nh: int,
    pk: bool,
)
    requires
        lctx(is, fs, sh, l),
        mode != RepeatMode::Lazy,
        mode == RepeatMode::Greedy ==> st == l.site[k],
        nh == l.heads[k + 2],
        at_code(is, q, rep_insns(q, l, k, mode, pk)),
        at_f(fs, q, rep_f(l, k, mode, pk)),
        rep_pre(fs, sh, l, q, rep_insns(q, l, k, mode, pk).len() as int, l.dw[k], st, nh),
    ensures
        rep_f(l, k, mode, pk).len() == rep_insns(q, l, k, mode, pk).len(),
        forall|pc: int| q <= pc < q + rep_insns(q, l, k, mode, pk).len() ==> #[trigger] lok(is, fs, sh, pc),
{
    lemma_go_head_ok(is, fs, sh, l, k, q, mode, pk);
    lemma_go_tail_ok(is, fs, sh, l, k, q, mode, st, nh, pk);
    let done = q + 5 + ut_len(l.ins[k + 1][0], l.ncl, l.bail) + pkw(l.ncl, l.bail, pk);
    assert forall|pc: int| q <= pc < q + rep_insns(q, l, k, mode, pk).len() implies #[trigger] lok(is, fs, sh, pc) by {
        if pc < done {
        }
    }
}

// ---- Backreferences ----

/// `f` with the flags of `cmp x2, x1`.
pub(crate) open spec fn fcf(f: Facts) -> Facts {
    Facts { fc: true, fx2: true, ..f }
}

/// The facts of a backreference's unit loop ([`ref_loop_insns`]) from its
/// head, [`hd`]: the position and the cursor bounded, then moved on. With
/// the bail class, the bail check's after the compare: the unit at the
/// position loaded into w9, as `.`'s peek loads it ([`peek_f`]).
pub(crate) open spec fn ref_loop_f(bb: bool) -> Seq<Facts> {
    let lu = Facts { lt: true, l15: true, ..hd() };
    Seq::new(
        (13 + rlw(bb)) as nat,
        |j: int|
            if j <= 2 {
                hd()
            } else if j == 3 {
                fcf(hd())
            } else if j == 4 {
                Facts { lt: true, ..hd() }
            } else if j == 5 {
                Facts { lt: true, f151: true, ..hd() }
            } else if j <= 10 {
                lu
            } else if bb && j <= 12 {
                fu(lu)
            } else if bb && j == 13 {
                lu
            } else {
                Facts { nz: true, inc: true, ..hd() }
            },
    )
}

/// The facts of a backreference's template ([`ref_insns`]) from [`bd`].
pub(crate) open spec fn ref_f(unset: bool, bb: bool) -> Seq<Facts> {
    same(if unset { 14 } else { 10 }, bd()) + ref_loop_f(bb)
}

/// The facts of a duplicate-name reference's template over `m` groups
/// (`btsim::reflist_insns`, BT-reflist) from [`bd`]: [`bd`] through the
/// group tests, then the last group's backreference's ([`ref_f`]).
pub(crate) open spec fn reflist_f(m: int, unset: bool, bb: bool) -> Seq<Facts> {
    same(super::btsim::rsel_len(m), bd()) + ref_f(unset, bb)
}

/// A backreference's unit loop at `lp` is certified, given the facts at
/// its end.
#[verifier::spinoff_prover]
proof fn lemma_ref_loop(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, lp: int)
    requires
        lctx(is, fs, sh, l),
        0 <= lp,
        at_code(is, lp, ref_loop_insns(lp, l)),
        at_f(fs, lp, ref_loop_f(l.bail)),
        lp + 13 + rlw(l.bail) <= l.back,
        sub(fs[lp + 13 + rlw(l.bail)], hd()),
    ensures
        forall|pc: int| lp <= pc < lp + 13 + rlw(l.bail) ==> #[trigger] lok(is, fs, sh, pc),
{
    let w = rlw(l.bail);
    let n = 13 + w;
    let t = ref_loop_insns(lp, l);
    let ft = ref_loop_f(l.bail);
    assert(t.len() == n && ft.len() == n);
    lemma_br(lp + 1, lp + n);
    lemma_br(lp + 3, l.back);
    lemma_br(lp + 5, l.back);
    lemma_br(lp + 9, l.back);
    lemma_br(lp + 12 + w, lp);
    if l.bail {
        lemma_br(lp + 12, super::btsim::b3_pc());
    }
    assert(lok(is, fs, sh, lp + 0)) by {
        lemma_at(is, lp, t, 0);
        assert(fs[lp + 0] == ft[0]);
        assert(fs[lp + 1] == ft[1]);
    }
    assert(lok(is, fs, sh, lp + 1)) by {
        lemma_at(is, lp, t, 1);
        assert(fs[lp + 1] == ft[1]);
        assert(fs[lp + 2] == ft[2]);
    }
    assert(lok(is, fs, sh, lp + 2)) by {
        lemma_at(is, lp, t, 2);
        assert(fs[lp + 2] == ft[2]);
        assert(fs[lp + 3] == ft[3]);
    }
    assert(lok(is, fs, sh, lp + 3)) by {
        lemma_at(is, lp, t, 3);
        assert(fs[lp + 3] == ft[3]);
        assert(fs[lp + 4] == ft[4]);
    }
    assert(lok(is, fs, sh, lp + 4)) by {
        lemma_at(is, lp, t, 4);
        assert(fs[lp + 4] == ft[4]);
        assert(fs[lp + 5] == ft[5]);
    }
    assert(lok(is, fs, sh, lp + 5)) by {
        lemma_at(is, lp, t, 5);
        assert(fs[lp + 5] == ft[5]);
        assert(fs[lp + 6] == ft[6]);
    }
    assert(lok(is, fs, sh, lp + 6)) by {
        lemma_at(is, lp, t, 6);
        assert(fs[lp + 6] == ft[6]);
        assert(fs[lp + 7] == ft[7]);
    }
    assert(lok(is, fs, sh, lp + 7)) by {
        lemma_at(is, lp, t, 7);
        assert(fs[lp + 7] == ft[7]);
        assert(fs[lp + 8] == ft[8]);
    }
    assert(lok(is, fs, sh, lp + 8)) by {
        lemma_at(is, lp, t, 8);
        assert(fs[lp + 8] == ft[8]);
        assert(fs[lp + 9] == ft[9]);
    }
    assert(lok(is, fs, sh, lp + 9)) by {
        lemma_at(is, lp, t, 9);
        assert(fs[lp + 9] == ft[9]);
        assert(fs[lp + 10] == ft[10]);
    }
    assert(lok(is, fs, sh, lp + 10)) by {
        lemma_at(is, lp, t, 10);
        assert(fs[lp + 10] == ft[10]);
        assert(fs[lp + 11] == ft[11]);
    }
    assert(lok(is, fs, sh, lp + 11)) by {
        lemma_at(is, lp, t, 11);
        assert(fs[lp + 11] == ft[11]);
        assert(fs[lp + 12] == ft[12]);
    }
    assert(lok(is, fs, sh, lp + 12)) by {
        lemma_at(is, lp, t, 12);
        assert(fs[lp + 12] == ft[12]);
        if 13 < n {
            assert(fs[lp + 13] == ft[13]);
        }
    }
    if l.bail {
        assert(lok(is, fs, sh, lp + 13)) by {
            lemma_at(is, lp, t, 13);
            assert(fs[lp + 13] == ft[13]);
            if 14 < n {
                assert(fs[lp + 14] == ft[14]);
            }
        }
        assert(lok(is, fs, sh, lp + 14)) by {
            lemma_at(is, lp, t, 14);
            assert(fs[lp + 14] == ft[14]);
            if 15 < n {
                assert(fs[lp + 15] == ft[15]);
            }
        }
        assert(lok(is, fs, sh, lp + 15)) by {
            lemma_at(is, lp, t, 15);
            assert(fs[lp + 15] == ft[15]);
            if 16 < n {
                assert(fs[lp + 16] == ft[16]);
            }
        }
    }
    assert forall|pc: int| lp <= pc < lp + n implies #[trigger] lok(is, fs, sh, pc) by {
        assert(lok(is, fs, sh, lp + (pc - lp)));
    }
}

/// A backreference's words before its loop at `q` (`sb` the group's
/// start slot) are certified with [`bd`] throughout.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_ref_pre(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, sb: int, unset: bool, end: int, x: int)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        V0 <= sb && sb + 1 < sh.bw,
        at_code(is, q, (seq![Insn::LdrBlk { t: 15, k: sb as u32 }, Insn::LdrBlk { t: 14, k: (sb + 1) as u32 }] + (if unset {
            seq![
                Insn::AddImm { d: 11, n: 15, imm: 1 },
                cbx(q + 3, 11, false, end),
                Insn::AddImm { d: 11, n: 14, imm: 1 },
                cbx(q + 5, 11, false, end),
            ]
        } else {
            seq![]
        })) + seq![
            Insn::CmpReg { n: 14, m: 1 },
            bc(q + 3 + (if unset { 4int } else { 0int }), Cond::Hi, x),
            Insn::CmpReg { n: 15, m: 14 },
            bc(q + 5 + (if unset { 4int } else { 0int }), Cond::Hi, l.back),
        ]),
        all_f(fs, q, q + (if unset { 10int } else { 6int }), bd()),
        sub(fs[q + (if unset { 10int } else { 6int })], bd()),
        q + 10 < end <= l.back,
        sub(fs[end], hd()),
        x == l.back || x == super::btsim::bail_pc(),
    ensures
        forall|pc: int| q <= pc < q + (if unset { 10int } else { 6int }) ==> #[trigger] lok(is, fs, sh, pc),
{
    let u = if unset { 4int } else { 0int };
    let a = seq![Insn::LdrBlk { t: 15, k: sb as u32 }, Insn::LdrBlk { t: 14, k: (sb + 1) as u32 }];
    let m: Seq<Insn> = if unset {
        seq![
            Insn::AddImm { d: 11, n: 15, imm: 1 },
            cbx(q + 3, 11, false, end),
            Insn::AddImm { d: 11, n: 14, imm: 1 },
            cbx(q + 5, 11, false, end),
        ]
    } else {
        seq![]
    };
    let b = seq![
        Insn::CmpReg { n: 14, m: 1 },
        bc(q + 3 + u, Cond::Hi, x),
        Insn::CmpReg { n: 15, m: 14 },
        bc(q + 5 + u, Cond::Hi, l.back),
    ];
    lemma_at_code_split(is, q, a + m, b);
    lemma_at_code_split(is, q, a, m);
    lemma_at(is, q, a, 0);
    lemma_at(is, q, a, 1);
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 1));
    if unset {
        lemma_ref_pre_unset(is, fs, sh, l, q, end);
    }
    lemma_br(q + 3 + u, x);
    lemma_br(q + 5 + u, l.back);
    assert forall|j: int| 0 <= j < 4 implies is[q + 2 + u + j] == b[j] by {
        lemma_at(is, q + 2 + u, b, j);
    }
    assert(lok(is, fs, sh, q + 2 + u));
    assert(lok(is, fs, sh, q + 3 + u));
    assert(lok(is, fs, sh, q + 4 + u));
    assert(lok(is, fs, sh, q + 5 + u));
    assert forall|pc: int| q <= pc < q + 6 + u implies #[trigger] lok(is, fs, sh, pc) by {
        if pc < q + 2 {
            assert(pc == q || pc == q + 1);
        } else if pc < q + 2 + u {
            assert(pc == q + 2 || pc == q + 3 || pc == q + 4 || pc == q + 5);
        } else {
            assert(pc == q + 2 + u || pc == q + 3 + u || pc == q + 4 + u || pc == q + 5 + u);
        }
    }
}

/// [`lemma_ref_pre`]'s unset-group checks at `q + 2`, on a prover of
/// their own.
#[verifier::spinoff_prover]
proof fn lemma_ref_pre_unset(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, end: int)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        at_code(
            is,
            q + 2,
            seq![
                Insn::AddImm { d: 11, n: 15, imm: 1 },
                cbx(q + 3, 11, false, end),
                Insn::AddImm { d: 11, n: 14, imm: 1 },
                cbx(q + 5, 11, false, end),
            ],
        ),
        all_f(fs, q, q + 10, bd()),
        q + 10 < end <= l.back,
        sub(fs[end], hd()),
    ensures
        forall|pc: int| q + 2 <= pc < q + 6 ==> #[trigger] lok(is, fs, sh, pc),
{
    let m = seq![
        Insn::AddImm { d: 11, n: 15, imm: 1 },
        cbx(q + 3, 11, false, end),
        Insn::AddImm { d: 11, n: 14, imm: 1 },
        cbx(q + 5, 11, false, end),
    ];
    lemma_br(q + 3, end);
    lemma_br(q + 5, end);
    assert forall|j: int| 0 <= j < 4 implies is[q + 2 + j] == m[j] by {
        lemma_at(is, q + 2, m, j);
    }
    assert(lok(is, fs, sh, q + 2));
    assert(lok(is, fs, sh, q + 3));
    assert(lok(is, fs, sh, q + 4));
    assert(lok(is, fs, sh, q + 5));
    assert forall|pc: int| q + 2 <= pc < q + 6 implies #[trigger] lok(is, fs, sh, pc) by {
        assert(pc == q + 2 || pc == q + 3 || pc == q + 4 || pc == q + 5);
    }
}

/// A backreference's length check at `a` ([`ref_fit_insns`]) is certified
/// with [`bd`] throughout: the sums into x11 and x10 hold no fact of
/// [`bd`]'s, and the compare's back edge goes to the backtrack routine.
#[verifier::spinoff_prover]
proof fn lemma_ref_fit(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, a: int)
    requires
        lctx(is, fs, sh, l),
        0 <= a,
        at_code(is, a, ref_fit_insns(a, l)),
        all_f(fs, a, a + 4, bd()),
        sub(fs[a + 4], bd()),
        a + 4 < l.back,
    ensures
        forall|pc: int| a <= pc < a + 4 ==> #[trigger] lok(is, fs, sh, pc),
{
    let t = ref_fit_insns(a, l);
    lemma_br(a + 3, l.back);
    assert forall|j: int| 0 <= j < 4 implies is[a + j] == t[j] by {
        lemma_at(is, a, t, j);
    }
    assert(lok(is, fs, sh, a));
    assert(lok(is, fs, sh, a + 1));
    assert(lok(is, fs, sh, a + 2));
    assert(lok(is, fs, sh, a + 3));
    assert forall|pc: int| a <= pc < a + 4 implies #[trigger] lok(is, fs, sh, pc) by {
        assert(pc == a || pc == a + 1 || pc == a + 2 || pc == a + 3);
    }
}

/// A backreference to group `g` at `q` ([`ref_insns`]) from [`bd`] is
/// certified, given the facts after it.
pub(crate) proof fn lemma_ref(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, g: int, unset: bool)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        0 <= g && V0 + 2 * g + 1 < sh.bw,
        at_code(is, q, ref_insns(q, l, g, unset)),
        at_f(fs, q, ref_f(ref_u(l, unset), l.bail)),
        q + ref_len(ref_u(l, unset), l.bail) <= l.back,
        sub(fs[q + ref_len(ref_u(l, unset), l.bail)], hd()),
    ensures
        ref_f(ref_u(l, unset), l.bail).len() == ref_insns(q, l, g, unset).len() == ref_len(ref_u(l, unset), l.bail),
        forall|pc: int| q <= pc < q + ref_len(ref_u(l, unset), l.bail) ==> #[trigger] lok(is, fs, sh, pc),
{
    let sb = V0 + 2 * g;
    let uu = ref_u(l, unset);
    let ut = ref_ut(q, l, unset);
    let u = if uu { 4int } else { 0int };
    let a = seq![Insn::LdrBlk { t: 15, k: sb as u32 }, Insn::LdrBlk { t: 14, k: (sb + 1) as u32 }];
    let m: Seq<Insn> = if uu {
        seq![
            Insn::AddImm { d: 11, n: 15, imm: 1 },
            cbx(q + 3, 11, false, ut),
            Insn::AddImm { d: 11, n: 14, imm: 1 },
            cbx(q + 5, 11, false, ut),
        ]
    } else {
        seq![]
    };
    let b = seq![
        Insn::CmpReg { n: 14, m: 1 },
        bc(q + 3 + u, Cond::Hi, super::btsim::ref_x(l)),
        Insn::CmpReg { n: 15, m: 14 },
        bc(q + 5 + u, Cond::Hi, l.back),
    ];
    let fa = q + 6 + u;
    let fit = ref_fit_insns(fa, l);
    let lp = q + 10 + u;
    let lo = ref_loop_insns(lp, l);
    assert(ref_insns(q, l, g, unset) == (a + m) + b + fit + lo);
    lemma_at_code_split(is, q, (a + m) + b + fit, lo);
    lemma_at_code_split(is, q, (a + m) + b, fit);
    lemma_at_f_split(fs, q, same(10 + u, bd()), ref_loop_f(l.bail));
    lemma_same(fs, q, 10 + u, bd());
    assert(fs[lp + 0] == ref_loop_f(l.bail)[0]);
    lemma_ref_pre(is, fs, sh, l, q, sb, uu, ut, super::btsim::ref_x(l));
    assert(all_f(fs, fa, fa + 4, bd()));
    lemma_ref_fit(is, fs, sh, l, fa);
    lemma_ref_loop(is, fs, sh, l, lp);
    assert forall|pc: int| q <= pc < q + ref_len(uu, l.bail) implies #[trigger] lok(is, fs, sh, pc) by {
        if pc < fa {
        } else if pc < lp {
        } else {
        }
    }
}

/// The group tests `gs[i..]` but the last of a duplicate-name reference at
/// `a` (BT-reflist, `btsim::rsel_insns`) are certified with [`bd`]
/// throughout, given [`bd`] at the last group's template past them and
/// at `yes`, inside that template.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rsel_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, a: int, gs: Seq<u32>, i: int, yes: int)
    requires
        lctx(is, fs, sh, l),
        0 <= a,
        0 <= i <= gs.len() - 1,
        at_code(is, a, super::btsim::rsel_insns(a, gs, i, yes)),
        all_f(fs, a, a + 6 * (gs.len() - 1 - i) + 1, bd()),
        a + 6 * (gs.len() - 1 - i) < yes < l.back,
        sub(fs[yes], bd()),
        forall|j: int| 0 <= j < gs.len() ==> V0 + 2 * (#[trigger] gs[j]) + 1 < sh.bw,
    ensures
        forall|pc: int| a <= pc < a + 6 * (gs.len() - 1 - i) ==> #[trigger] lok(is, fs, sh, pc),
    decreases gs.len() - i,
{
    if i < gs.len() - 1 {
        let g = gs[i] as int;
        let t = super::btsim::rsel_insns(a, gs, i, yes);
        let h = super::btsim::cgrp_insns(a, g, false, yes, a + 6);
        let rest = super::btsim::rsel_insns(a + 6, gs, i + 1, yes);
        assert(t == h + rest);
        lemma_at_code_split(is, a, h, rest);
        lemma_rsel_cert(is, fs, sh, l, a + 6, gs, i + 1, yes);
        lemma_br(a + 2, a + 6);
        lemma_br(a + 5, yes);
        assert(V0 + 2 * g + 1 < sh.bw);
        assert forall|j: int| 0 <= j < 6 implies #[trigger] lok(is, fs, sh, a + j) by {
            lemma_at(is, a, h, j);
            assert(fs[a + j] == bd());
            assert(fs[a + j + 1] == bd());
            assert(fs[a + 6] == bd());
        }
        assert forall|pc: int| a <= pc < a + 6 * (gs.len() - 1 - i) implies #[trigger] lok(is, fs, sh, pc) by {
            if pc < a + 6 {
                assert(lok(is, fs, sh, a + (pc - a)));
            }
        }
    }
}

/// A duplicate-name reference over the groups `gs` at `q`
/// (`btsim::reflist_insns`, BT-reflist) from [`bd`] is certified, given
/// the facts after it: its group tests ([`lemma_rsel_cert`]), then the
/// last group's backreference ([`lemma_ref`]).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_reflist_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, gs: Seq<u32>, unset: bool)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        1 <= gs.len(),
        forall|j: int| 0 <= j < gs.len() ==> V0 + 2 * (#[trigger] gs[j]) + 1 < sh.bw,
        at_code(is, q, super::btsim::reflist_insns(q, l, gs, unset)),
        at_f(fs, q, reflist_f(gs.len() as int, ref_u(l, unset), l.bail)),
        q + super::btsim::reflist_len(gs.len() as int, ref_u(l, unset), l.bail) <= l.back,
        sub(fs[q + super::btsim::reflist_len(gs.len() as int, ref_u(l, unset), l.bail)], hd()),
    ensures
        forall|pc: int| q <= pc < q + super::btsim::reflist_len(gs.len() as int, ref_u(l, unset), l.bail) ==> #[trigger] lok(is, fs, sh, pc),
{
    let n = gs.len() as int;
    let m = super::btsim::rsel_len(n);
    let r0 = q + m;
    let last = gs.last() as int;
    let sel = super::btsim::rsel_insns(q, gs, 0, r0 + 2);
    let rf = ref_insns(r0, l, last, unset);
    super::btref::lemma_reflist_len(q, l, gs, unset);
    assert(super::btsim::reflist_insns(q, l, gs, unset) == sel + rf);
    lemma_at_code_split(is, q, sel, rf);
    lemma_at_f_split(fs, q, same(m, bd()), ref_f(ref_u(l, unset), l.bail));
    lemma_same(fs, q, m, bd());
    assert(V0 + 2 * gs[n - 1] + 1 < sh.bw);
    lemma_ref(is, fs, sh, l, r0, last, unset);
    // The last group's template's first words, [`bd`].
    assert(fs[r0 + 0] == ref_f(ref_u(l, unset), l.bail)[0]);
    assert(fs[r0 + 2] == ref_f(ref_u(l, unset), l.bail)[2]);
    assert(all_f(fs, q, r0 + 1, bd()));
    lemma_rsel_cert(is, fs, sh, l, q, gs, 0, r0 + 2);
    assert forall|pc: int| q <= pc < q + super::btsim::reflist_len(n, ref_u(l, unset), l.bail) implies #[trigger] lok(is, fs, sh, pc) by {
        if pc < r0 {
        } else {
        }
    }
}

/// The facts of a caseless backreference's unit loop
/// ([`refi_loop_insns`], BT-ref-i) from its head, [`hd`]: the position
/// and the cursor bounded; each unit a byte, then its fold table index
/// (`k10`, `k11`) for the table load, then moved on. With the bail class
/// (`bb`, BT-ref-iU), the bail check's before the loads: each unit
/// loaded into w9, as `.`'s peek loads it ([`peek_f`]), the group's
/// twice (#1440).
pub(crate) open spec fn refi_loop_f(bb: bool) -> Seq<Facts> {
    let lu = Facts { lt: true, l15: true, ..hd() };
    let w = rliw(bb);
    Seq::new(
        (17 + w) as nat,
        |j: int|
            if j <= 2 {
                hd()
            } else if j == 3 {
                fcf(hd())
            } else if j == 4 {
                Facts { lt: true, ..hd() }
            } else if j == 5 {
                Facts { lt: true, f151: true, ..hd() }
            } else if bb && j < 21 {
                if j == 6 || j == 9 || j == 12 {
                    lu
                } else {
                    fu(lu)
                }
            } else if j == 6 + w {
                lu
            } else if j == 7 + w {
                Facts { u10: true, ..lu }
            } else if j == 8 + w {
                Facts { u10: true, u11: true, ..lu }
            } else if j == 9 + w {
                Facts { k10: true, u11: true, ..lu }
            } else if j == 10 + w {
                Facts { u11: true, ..lu }
            } else if j == 11 + w {
                Facts { k11: true, ..lu }
            } else if j <= 14 + w {
                lu
            } else {
                Facts { nz: true, inc: true, ..hd() }
            },
    )
}

/// The facts of a caseless backreference's template ([`refi_insns`])
/// from [`bd`].
pub(crate) open spec fn refi_f(unset: bool, bb: bool) -> Seq<Facts> {
    same(if unset { 10 } else { 6 }, bd()) + refi_loop_f(bb)
}

/// A caseless backreference's unit loop at `lp` is certified, given the
/// facts at its end.
#[verifier::spinoff_prover]
proof fn lemma_refi_loop(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, lp: int)
    requires
        lctx(is, fs, sh, l),
        0 <= lp,
        at_code(is, lp, refi_loop_insns(lp, l)),
        at_f(fs, lp, refi_loop_f(l.bail)),
        lp + 17 + rliw(l.bail) <= l.back,
        sub(fs[lp + 17 + rliw(l.bail)], hd()),
    ensures
        forall|pc: int| lp <= pc < lp + 17 + rliw(l.bail) ==> #[trigger] lok(is, fs, sh, pc),
{
    let n = 17 + rliw(l.bail);
    let t = refi_loop_insns(lp, l);
    let ft = refi_loop_f(l.bail);
    assert(t.len() == n && ft.len() == n);
    assert forall|j: int| 0 <= j < n implies #[trigger] lok(is, fs, sh, lp + j) by {
        lemma_at(is, lp, t, j);
        assert(fs[lp + j] == ft[j]);
        if j + 1 < n {
            assert(fs[lp + (j + 1)] == ft[j + 1]);
        }
        lemma_refi_loop_at(is, fs, sh, l, lp, j);
    }
    assert forall|pc: int| lp <= pc < lp + n implies #[trigger] lok(is, fs, sh, pc) by {
        assert(lok(is, fs, sh, lp + (pc - lp)));
    }
}

/// [`lemma_refi_loop`] at its word `j`.
#[verifier::spinoff_prover]
proof fn lemma_refi_loop_at(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, lp: int, j: int)
    requires
        lctx(is, fs, sh, l),
        0 <= lp,
        0 <= j < 17 + rliw(l.bail),
        at_code(is, lp, refi_loop_insns(lp, l)),
        at_f(fs, lp, refi_loop_f(l.bail)),
        lp + 17 + rliw(l.bail) <= l.back,
        sub(fs[lp + 17 + rliw(l.bail)], hd()),
        is[lp + j] == refi_loop_insns(lp, l)[j],
        fs[lp + j] == refi_loop_f(l.bail)[j],
        j + 1 < 17 + rliw(l.bail) ==> fs[lp + j + 1] == refi_loop_f(l.bail)[j + 1],
    ensures
        lok(is, fs, sh, lp + j),
{
    let w = rliw(l.bail);
    if l.bail && 6 <= j < 21 {
        lemma_refi_check_at(is, fs, sh, l, lp, j);
        return;
    }
    if j >= 6 + w {
        lemma_refi_cmp_at(is, fs, sh, l, lp, j);
        return;
    }
    lemma_br(lp + 1, lp + 17 + w);
    lemma_br(lp + 3, l.back);
    lemma_br(lp + 5, l.back);
    if j == 1 {
        assert(fs[lp + 2] == refi_loop_f(l.bail)[2]);
    }
}

/// [`lemma_refi_loop_at`] at a word `j` of the compare
/// (`btsim::refi_cmp_insns`), on a prover of its own for headroom.
#[verifier::spinoff_prover]
proof fn lemma_refi_cmp_at(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, lp: int, j: int)
    requires
        lctx(is, fs, sh, l),
        0 <= lp,
        6 + rliw(l.bail) <= j < 17 + rliw(l.bail),
        at_code(is, lp, refi_loop_insns(lp, l)),
        at_f(fs, lp, refi_loop_f(l.bail)),
        lp + 17 + rliw(l.bail) <= l.back,
        sub(fs[lp + 17 + rliw(l.bail)], hd()),
        is[lp + j] == refi_loop_insns(lp, l)[j],
        fs[lp + j] == refi_loop_f(l.bail)[j],
        j + 1 < 17 + rliw(l.bail) ==> fs[lp + j + 1] == refi_loop_f(l.bail)[j + 1],
    ensures
        lok(is, fs, sh, lp + j),
{
    let w = rliw(l.bail);
    lemma_br(lp + 13 + w, l.back);
    lemma_br(lp + 16 + w, lp);
    if j == 16 + w {
        assert(fs[lp + 0] == refi_loop_f(l.bail)[0]);
    }
}

/// [`lemma_refi_loop_at`] at a word `j` of the bail class's check
/// (`btsim::refi_bail_insns`, #1440): its branches go to the bail exit,
/// and the subject's `b.lo` to the compare.
#[verifier::spinoff_prover]
proof fn lemma_refi_check_at(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, lp: int, j: int)
    requires
        lctx(is, fs, sh, l),
        0 <= lp,
        l.bail,
        6 <= j < 21,
        at_code(is, lp, refi_loop_insns(lp, l)),
        at_f(fs, lp, refi_loop_f(l.bail)),
        lp + 17 + rliw(l.bail) <= l.back,
        sub(fs[lp + 17 + rliw(l.bail)], hd()),
        is[lp + j] == refi_loop_insns(lp, l)[j],
        fs[lp + j] == refi_loop_f(l.bail)[j],
        fs[lp + j + 1] == refi_loop_f(l.bail)[j + 1],
    ensures
        lok(is, fs, sh, lp + j),
{
    if j == 11 {
        lemma_br(lp + 11, lp + 21);
        assert(fs[lp + 21] == refi_loop_f(l.bail)[21]);
    } else if j == 8 || j == 14 || j == 16 || j == 18 || j == 20 {
        lemma_br(lp + j, super::btsim::b3_pc());
    }
}

/// A caseless backreference to group `g` at `q` ([`refi_insns`]) from
/// [`bd`] is certified, given the facts after it.
pub(crate) proof fn lemma_refi(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, g: int, unset: bool)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        0 <= g && V0 + 2 * g + 1 < sh.bw,
        at_code(is, q, refi_insns(q, l, g, unset)),
        at_f(fs, q, refi_f(unset, l.bail)),
        q + refi_len(unset, l.bail) <= l.back,
        sub(fs[q + refi_len(unset, l.bail)], hd()),
    ensures
        refi_f(unset, l.bail).len() == refi_insns(q, l, g, unset).len() == refi_len(unset, l.bail),
        forall|pc: int| q <= pc < q + refi_len(unset, l.bail) ==> #[trigger] lok(is, fs, sh, pc),
{
    let sb = V0 + 2 * g;
    let u = if unset { 4int } else { 0int };
    let a = seq![Insn::LdrBlk { t: 15, k: sb as u32 }, Insn::LdrBlk { t: 14, k: (sb + 1) as u32 }];
    let m: Seq<Insn> = if unset {
        seq![
            Insn::AddImm { d: 11, n: 15, imm: 1 },
            cbx(q + 3, 11, false, q + refi_len(unset, l.bail)),
            Insn::AddImm { d: 11, n: 14, imm: 1 },
            cbx(q + 5, 11, false, q + refi_len(unset, l.bail)),
        ]
    } else {
        seq![]
    };
    let b = seq![
        Insn::CmpReg { n: 14, m: 1 },
        bc(q + 3 + u, Cond::Hi, l.back),
        Insn::CmpReg { n: 15, m: 14 },
        bc(q + 5 + u, Cond::Hi, l.back),
    ];
    let lp = q + 6 + u;
    let lo = refi_loop_insns(lp, l);
    assert(refi_insns(q, l, g, unset) == (a + m) + b + lo);
    lemma_at_code_split(is, q, (a + m) + b, lo);
    lemma_at_f_split(fs, q, same(6 + u, bd()), refi_loop_f(l.bail));
    lemma_same(fs, q, 6 + u, bd());
    assert(fs[lp + 0] == refi_loop_f(l.bail)[0]);
    lemma_ref_pre(is, fs, sh, l, q, sb, unset, q + refi_len(unset, l.bail), l.back);
    lemma_refi_loop(is, fs, sh, l, lp);
}

// ---- Probes, anchors and word boundaries ----

/// A `b` at `q` with the facts `f` to a place `to` past it whose facts
/// `f` keeps is certified.
#[verifier::spinoff_prover]
proof fn lemma_b_fwd(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, to: int, f: Facts)
    requires
        lctx(is, fs, sh, l),
        0 <= q < to < is.len(),
        is[q] == b_to(q, to),
        fs[q] == f,
        chain_ok(f) || f == bd(),
        sub(fs[to], f),
    ensures
        lok(is, fs, sh, q),
{
    lemma_br(q, to);
}

/// A class test at `pc` ([`cls_insns`]) is certified with the facts `f`
/// throughout, given the facts at `yes` and `no`, both past it.
pub(crate) proof fn lemma_cls(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    pc: int,
    ins: Seq<bool>,
    yes: int,
    no: int,
    f: Facts,
)
    requires
        lctx(is, fs, sh, l),
        0 <= pc,
        at_code(is, pc, cls_insns(pc, ins, l.ncl, yes, no)),
        all_f(fs, pc, pc + cls_len(ins, l.ncl), f),
        f == fu(bd()) || f == cb(),
        pc + cls_len(ins, l.ncl) <= yes < is.len() && sub(fs[yes], bd()),
        pc + cls_len(ins, l.ncl) <= no < is.len() && sub(fs[no], bd()),
    ensures
        cls_insns(pc, ins, l.ncl, yes, no).len() == cls_len(ins, l.ncl),
        forall|x: int| pc <= x < pc + cls_len(ins, l.ncl) ==> #[trigger] lok(is, fs, sh, x),
{
    let n = l.ncl;
    let take = takes(ins, n);
    let to = if take {
        yes
    } else {
        no
    };
    let other = if take {
        no
    } else {
        yes
    };
    let ch = chain_insns(pc, ins, take, 0, n, to);
    super::btanchor::lemma_cls_len(pc, ins, n, yes, no);
    lemma_chain_len(pc, ins, take, 0, n, to);
    let m = 2 * count_eq(ins, take, 0, n);
    assert(cls_len(ins, n) == m + 1);
    let tb = seq![b_to(pc + ch.len(), other)];
    assert(cls_insns(pc, ins, n, yes, no) == ch + tb);
    lemma_at_code_split(is, pc, ch, tb);
    lemma_chain(is, fs, sh, l, pc, ins, take, 0, n, to, f);
    lemma_at(is, pc + m, tb, 0);
    lemma_b_fwd(is, fs, sh, l, pc + m, other, f);
}

/// A probe's facts at the position ([`probe_at`]) from [`bd`].
pub(crate) open spec fn pa_f(ins: Seq<bool>, n: int, bb: bool) -> Seq<Facts> {
    seq![bd(), fcf(bd()), Facts { lt: true, ..bd() }] + same(1 + super::btsim::bk(bb) + cls_len(ins, n), fu(bd()))
}

/// A probe of the unit at the position at `q` ([`probe_at`]) from [`bd`]
/// is certified, given the facts at its targets, all past it.
pub(crate) proof fn lemma_pa(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    q: int,
    ins: Seq<bool>,
    end: int,
    yes: int,
    no: int,
)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        at_code(is, q, probe_at(q, ins, l.ncl, l.bail, end, yes, no)),
        at_f(fs, q, pa_f(ins, l.ncl, l.bail)),
        q + pa_len(ins, l.ncl, l.bail) <= end < is.len() && sub(fs[end], bd()),
        q + pa_len(ins, l.ncl, l.bail) <= yes < is.len() && sub(fs[yes], bd()),
        q + pa_len(ins, l.ncl, l.bail) <= no < is.len() && sub(fs[no], bd()),
    ensures
        probe_at(q, ins, l.ncl, l.bail, end, yes, no).len() == pa_len(ins, l.ncl, l.bail),
        pa_f(ins, l.ncl, l.bail).len() == pa_len(ins, l.ncl, l.bail),
        forall|x: int| q <= x < q + pa_len(ins, l.ncl, l.bail) ==> #[trigger] lok(is, fs, sh, x),
{
    let n = l.ncl;
    let bb = l.bail;
    let h = seq![
        Insn::CmpX2X1,
        bc(q + 1, Cond::Hs, end),
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::LdrbTable { t: 9, b: 5 },
    ];
    let kb = super::btsim::bk(bb);
    let bc_ = super::btsim::bchk(q + 4, n, bb);
    let c = cls_insns(q + 4 + kb, ins, n, yes, no);
    reveal(probe_at);
    super::btanchor::lemma_cls_len(q + 4 + kb, ins, n, yes, no);
    let fh = seq![bd(), fcf(bd()), Facts { lt: true, ..bd() }];
    let fr = same(1 + kb + cls_len(ins, n), fu(bd()));
    assert(probe_at(q, ins, n, bb, end, yes, no) == h + bc_ + c);
    lemma_at_code_split(is, q, h + bc_, c);
    lemma_at_code_split(is, q, h, bc_);
    lemma_at_f_split(fs, q, fh, fr);
    lemma_same(fs, q + 3, 1 + kb + cls_len(ins, n), fu(bd()));
    assert(fs[q + 0] == fh[0] && fs[q + 1] == fh[1] && fs[q + 2] == fh[2]);
    lemma_ut_head(is, fs, sh, l, q, end, bd());
    assert(chain_ok(fu(bd())));
    lemma_bchk(is, fs, sh, l, q + 4, n, bb, fu(bd()));
    lemma_cls(is, fs, sh, l, q + 4 + kb, ins, yes, no, fu(bd()));
}

/// The facts of a peek ([`peek_insns`]) from `s`: the compare with the
/// window's end, the unit loaded, then its compare with 0x80.
pub(crate) open spec fn peek_f(n: int, bb: bool, s: Facts) -> Seq<Facts> {
    seq![s, fcf(s), Facts { lt: true, ..s }, fu(s), fu(s)]
}

/// A repeat item's peek's facts ([`pk_tail`]) from [`lp`]: [`peek_f`]'s
/// with `pk`, else none.
pub(crate) open spec fn pk_tail_f(n: int, bb: bool, pk: bool) -> Seq<Facts> {
    if pk {
        peek_f(n, bb, lp())
    } else {
        seq![]
    }
}

/// A peek at `q` ([`peek_insns`]) from `s`, a body's or a repeat loop's,
/// is certified, given the facts at its end.
pub(crate) proof fn lemma_peek(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, s: Facts)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        s == bd() || s == lp(),
        at_code(is, q, peek_insns(q, l.ncl, l.bail)),
        at_f(fs, q, peek_f(l.ncl, l.bail, s)),
        q + 5 < is.len(),
        sub(fs[q + 5], s),
    ensures
        peek_insns(q, l.ncl, l.bail).len() == 5,
        peek_f(l.ncl, l.bail, s).len() == 5,
        forall|x: int| q <= x < q + 5 ==> #[trigger] lok(is, fs, sh, x),
{
    let t = peek_insns(q, l.ncl, l.bail);
    let ft = peek_f(l.ncl, l.bail, s);
    lemma_br(q + 1, q + 5);
    lemma_br(q + 4, super::btsim::b3_pc());
    lemma_at(is, q, t, 0);
    lemma_at(is, q, t, 1);
    lemma_at(is, q, t, 2);
    lemma_at(is, q, t, 3);
    lemma_at(is, q, t, 4);
    assert(fs[q + 0] == ft[0] && fs[q + 1] == ft[1] && fs[q + 2] == ft[2] && fs[q + 3] == ft[3] && fs[q + 4] == ft[4]);
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 1));
    assert(lok(is, fs, sh, q + 2));
    assert(lok(is, fs, sh, q + 3));
    assert(lok(is, fs, sh, q + 4));
    assert forall|x: int| q <= x < q + 5 implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == q || x == q + 1 || x == q + 2 || x == q + 3 || x == q + 4);
    }
}

/// A probe's facts before the position ([`probe_before`]) from [`bd`].
pub(crate) open spec fn pb_f(ins: Seq<bool>, n: int, bb: bool) -> Seq<Facts> {
    seq![
        bd(),
        bd(),
        Facts { f151: true, ..bd() },
        Facts { l15: true, ..bd() },
        Facts { l15: true, b9: true, ..bd() },
    ] + same(super::btsim::bk(bb) + cls_len(ins, n), cb())
}

/// A probe before's first words at `q`: the unit's index, its bound, its
/// class.
#[verifier::spinoff_prover]
proof fn lemma_pb_head(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        at_code(
            is,
            q,
            seq![
                Insn::SubImm { d: 15, n: 2, imm: 1 },
                Insn::CmpReg { n: 15, m: 1 },
                bc(q + 2, Cond::Hs, bail_pc()),
                Insn::LdrbSubject { t: 9, m: 15 },
                Insn::LdrbTable { t: 9, b: 5 },
            ],
        ),
        fs[q] == bd() && fs[q + 1] == bd() && fs[q + 2] == (Facts { f151: true, ..bd() }),
        fs[q + 3] == (Facts { l15: true, ..bd() }) && fs[q + 4] == (Facts { l15: true, b9: true, ..bd() }),
        q + 5 < is.len() && fs[q + 5] == cb(),
    ensures
        forall|x: int| q <= x < q + 5 ==> #[trigger] lok(is, fs, sh, x),
{
    let t = seq![
        Insn::SubImm { d: 15, n: 2, imm: 1 },
        Insn::CmpReg { n: 15, m: 1 },
        bc(q + 2, Cond::Hs, bail_pc()),
        Insn::LdrbSubject { t: 9, m: 15 },
        Insn::LdrbTable { t: 9, b: 5 },
    ];
    lemma_br(q + 2, bail_pc());
    assert forall|j: int| 0 <= j < 5 implies is[q + j] == t[j] by {
        lemma_at(is, q, t, j);
    }
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 1));
    assert(lok(is, fs, sh, q + 2));
    assert(lok(is, fs, sh, q + 3));
    assert(lok(is, fs, sh, q + 4));
}

/// A probe of the unit before the position at `q` ([`probe_before`])
/// from [`bd`] is certified, given the facts at its targets, past it.
pub(crate) proof fn lemma_pb(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, ins: Seq<bool>, yes: int, no: int)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        at_code(is, q, probe_before(q, ins, l.ncl, l.bail, yes, no)),
        at_f(fs, q, pb_f(ins, l.ncl, l.bail)),
        q + pb_len(ins, l.ncl, l.bail) <= yes < is.len() && sub(fs[yes], bd()),
        q + pb_len(ins, l.ncl, l.bail) <= no < is.len() && sub(fs[no], bd()),
    ensures
        probe_before(q, ins, l.ncl, l.bail, yes, no).len() == pb_len(ins, l.ncl, l.bail),
        pb_f(ins, l.ncl, l.bail).len() == pb_len(ins, l.ncl, l.bail),
        forall|x: int| q <= x < q + pb_len(ins, l.ncl, l.bail) ==> #[trigger] lok(is, fs, sh, x),
{
    let n = l.ncl;
    let bb = l.bail;
    let h = seq![
        Insn::SubImm { d: 15, n: 2, imm: 1 },
        Insn::CmpReg { n: 15, m: 1 },
        bc(q + 2, Cond::Hs, bail_pc()),
        Insn::LdrbSubject { t: 9, m: 15 },
        Insn::LdrbTable { t: 9, b: 5 },
    ];
    let kb = super::btsim::bk(bb);
    let bc_ = super::btsim::bchk(q + 5, n, bb);
    let c = cls_insns(q + 5 + kb, ins, n, yes, no);
    reveal(probe_before);
    super::btanchor::lemma_cls_lens(ins, n);
    let fh = seq![
        bd(),
        bd(),
        Facts { f151: true, ..bd() },
        Facts { l15: true, ..bd() },
        Facts { l15: true, b9: true, ..bd() },
    ];
    let fr = same(kb + cls_len(ins, n), cb());
    assert(probe_before(q, ins, n, bb, yes, no) == h + bc_ + c);
    lemma_at_code_split(is, q, h + bc_, c);
    lemma_at_code_split(is, q, h, bc_);
    lemma_at_f_split(fs, q, fh, fr);
    lemma_same(fs, q + 5, kb + cls_len(ins, n), cb());
    assert(fs[q + 0] == fh[0] && fs[q + 1] == fh[1] && fs[q + 2] == fh[2] && fs[q + 3] == fh[3]
        && fs[q + 4] == fh[4]);
    lemma_pb_head(is, fs, sh, l, q);
    assert(chain_ok(cb()));
    lemma_bchk(is, fs, sh, l, q + 5, n, bb, cb());
    lemma_cls(is, fs, sh, l, q + 5 + kb, ins, yes, no, cb());
}


/// `\Z`'s facts ([`zed_insns`]) from [`bd`].
pub(crate) open spec fn zed_f(ins: Seq<bool>, n: int, bb: bool) -> Seq<Facts> {
    seq![bd(), fcf(bd()), bd(), bd(), Facts { f151: true, ..bd() }] + pa_f(ins, n, bb)
}

/// `\Z`'s test at `q` ([`zed_insns`]) from [`bd`] is certified, given
/// the facts at `e`, past it.
pub(crate) proof fn lemma_zed(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, ins: Seq<bool>, e: int)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        at_code(is, q, zed_insns(q, ins, l.ncl, l.bail, e, l.back)),
        at_f(fs, q, zed_f(ins, l.ncl, l.bail)),
        q + zed_len(ins, l.ncl, l.bail) <= e < is.len() && sub(fs[e], bd()),
        q + zed_len(ins, l.ncl, l.bail) <= l.back,
    ensures
        zed_insns(q, ins, l.ncl, l.bail, e, l.back).len() == zed_len(ins, l.ncl, l.bail),
        zed_f(ins, l.ncl, l.bail).len() == zed_len(ins, l.ncl, l.bail),
        forall|x: int| q <= x < q + zed_len(ins, l.ncl, l.bail) ==> #[trigger] lok(is, fs, sh, x),
{
    let n = l.ncl;
    let bb = l.bail;
    let h = seq![
        Insn::CmpX2X1,
        bc(q + 1, Cond::Eq, e),
        Insn::AddImm { d: 15, n: 2, imm: 1 },
        Insn::CmpReg { n: 15, m: 1 },
        bc(q + 4, Cond::Ne, l.back),
    ];
    let fh = seq![bd(), fcf(bd()), bd(), bd(), Facts { f151: true, ..bd() }];
    let pa = probe_at(q + 5, ins, n, bb, l.back, e, l.back);
    assert(zed_insns(q, ins, n, bb, e, l.back) == h + pa);
    lemma_at_code_split(is, q, h, pa);
    lemma_at_f_split(fs, q, fh, pa_f(ins, n, bb));
    super::btanchor::lemma_cls_lens(ins, n);
    assert(fs[q + 5 + 0] == pa_f(ins, n, bb)[0]);
    lemma_zed_head(is, fs, sh, l, q, e);
    lemma_pa(is, fs, sh, l, q + 5, ins, l.back, e, l.back);
}

/// `\Z`'s first words at `q`: at the end, or one unit before it.
#[verifier::spinoff_prover]
proof fn lemma_zed_head(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, e: int)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        at_code(
            is,
            q,
            seq![
                Insn::CmpX2X1,
                bc(q + 1, Cond::Eq, e),
                Insn::AddImm { d: 15, n: 2, imm: 1 },
                Insn::CmpReg { n: 15, m: 1 },
                bc(q + 4, Cond::Ne, l.back),
            ],
        ),
        at_f(fs, q, seq![bd(), fcf(bd()), bd(), bd(), Facts { f151: true, ..bd() }]),
        q + 5 <= l.back,
        q + 5 < e < is.len() && sub(fs[e], bd()),
        fs[q + 5] == bd(),
    ensures
        forall|x: int| q <= x < q + 5 ==> #[trigger] lok(is, fs, sh, x),
{
    let t = seq![
        Insn::CmpX2X1,
        bc(q + 1, Cond::Eq, e),
        Insn::AddImm { d: 15, n: 2, imm: 1 },
        Insn::CmpReg { n: 15, m: 1 },
        bc(q + 4, Cond::Ne, l.back),
    ];
    let ft = seq![bd(), fcf(bd()), bd(), bd(), Facts { f151: true, ..bd() }];
    lemma_br(q + 1, e);
    lemma_br(q + 4, l.back);
    assert forall|j: int| 0 <= j < 5 implies is[q + j] == t[j] && fs[q + j] == ft[j] by {
        lemma_at(is, q, t, j);
    }
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 1));
    assert(lok(is, fs, sh, q + 2));
    assert(lok(is, fs, sh, q + 3));
    assert(lok(is, fs, sh, q + 4));
}

/// The facts of the anchor `a`'s template ([`anchor_insns`]) from [`bd`].
pub(crate) open spec fn anchor_f(l: BtLay, a: Anchor, ins: Seq<bool>) -> Seq<Facts> {
    let n = l.ncl;
    let bb = l.bail;
    match a {
        Anchor::SubjectStart => seq![bd()],
        Anchor::SubjectEnd => seq![bd(), fcf(bd())],
        Anchor::MatchStart => seq![bd(), bd(), fx2f(bd())],
        Anchor::Circ => seq![bd(), bd(), bd()],
        Anchor::Dollar { endonly } => seq![bd(), bd()] + if endonly {
            seq![bd(), fcf(bd())]
        } else {
            zed_f(ins, n, bb)
        },
        Anchor::SubjectEndOrNewline => zed_f(ins, n, bb),
        Anchor::DollarMultiline => pa_f(ins, n, bb) + seq![bd(), bd()],
        Anchor::CircMultiline { alt_circumflex } => seq![bd(), bd(), bd(), bd()] + (if alt_circumflex {
            seq![]
        } else {
            seq![bd(), fcf(bd())]
        }) + (if cml_pk(alt_circumflex, bb) {
            peek_f(n, bb, bd())
        } else {
            seq![]
        }) + pb_f(ins, n, bb),
    }
}

/// The short anchors' templates (`\A`, `\z`, `\G`, `^`, `$` with
/// `PCRE2_DOLLAR_ENDONLY`) at `q` are certified, given the facts at `e`.
#[verifier::spinoff_prover]
proof fn lemma_anchor_short(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, a: Anchor, ins: Seq<bool>, e: int)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        a is SubjectStart || a is SubjectEnd || a is MatchStart || a is Circ || a == (Anchor::Dollar { endonly: true }),
        e == q + anchor_len(a, ins, l.ncl, l.bail),
        at_code(is, q, anchor_insns(q, l, a, ins)),
        at_f(fs, q, anchor_f(l, a, ins)),
        e <= l.back,
        sub(fs[e], bd()),
    ensures
        anchor_f(l, a, ins).len() == anchor_insns(q, l, a, ins).len() == anchor_len(a, ins, l.ncl, l.bail),
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    let t = anchor_insns(q, l, a, ins);
    let ft = anchor_f(l, a, ins);
    let back = l.back;
    match a {
        Anchor::SubjectStart => {
            lemma_br(q, back);
            lemma_at(is, q, t, 0);
            assert(fs[q + 0] == ft[0]);
            assert(lok(is, fs, sh, q));
        },
        Anchor::SubjectEnd => {
            lemma_br(q + 1, back);
            lemma_at(is, q, t, 0);
            lemma_at(is, q, t, 1);
            assert(fs[q + 0] == ft[0] && fs[q + 1] == ft[1]);
            assert(lok(is, fs, sh, q));
            assert(lok(is, fs, sh, q + 1));
        },
        Anchor::MatchStart => {
            lemma_br(q + 2, back);
            lemma_at(is, q, t, 0);
            lemma_at(is, q, t, 1);
            lemma_at(is, q, t, 2);
            assert(fs[q + 0] == ft[0] && fs[q + 1] == ft[1] && fs[q + 2] == ft[2]);
            assert(lok(is, fs, sh, q));
            assert(lok(is, fs, sh, q + 1));
            assert(lok(is, fs, sh, q + 2));
        },
        Anchor::Circ => {
            lemma_br(q, back);
            lemma_br(q + 2, back);
            lemma_at(is, q, t, 0);
            lemma_at(is, q, t, 1);
            lemma_at(is, q, t, 2);
            assert(fs[q + 0] == ft[0] && fs[q + 1] == ft[1] && fs[q + 2] == ft[2]);
            assert(lok(is, fs, sh, q));
            assert(lok(is, fs, sh, q + 1));
            assert(lok(is, fs, sh, q + 2));
        },
        _ => {
            let h = seq![Insn::LdrBlk { t: 11, k: B_NOTEOL }, cbw(q + 1, 11, true, back)];
            let z = seq![Insn::CmpX2X1, bc(q + 3, Cond::Ne, back)];
            assert(t == h + z);
            assert(ft == seq![bd(), bd()] + seq![bd(), fcf(bd())]);
            lemma_at_code_split(is, q, h, z);
            lemma_at_f_split(fs, q, seq![bd(), bd()], seq![bd(), fcf(bd())]);
            assert(fs[q + 0] == bd() && fs[q + 1] == bd());
            assert(fs[q + 2 + 0] == bd() && fs[q + 2 + 1] == fcf(bd()));
            lemma_flag_back(is, fs, sh, l, q, B_NOTEOL);
            lemma_br(q + 3, back);
            lemma_at(is, q + 2, z, 0);
            lemma_at(is, q + 2, z, 1);
            assert(lok(is, fs, sh, q + 2));
            assert(lok(is, fs, sh, q + 3));
        },
    }
    assert forall|x: int| q <= x < e implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == q || x == q + 1 || x == q + 2 || x == q + 3);
    }
}

/// Two words at `q`, `ldr x11, [x3, #8k]; cbnz w11, back`, with [`bd`]
/// at both and after them, are certified.
#[verifier::spinoff_prover]
proof fn lemma_flag_back(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, k: u32)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        (k as int) < sh.bw,
        at_code(is, q, seq![Insn::LdrBlk { t: 11, k }, cbw(q + 1, 11, true, l.back)]),
        fs[q] == bd() && fs[q + 1] == bd(),
        q + 2 < is.len() && sub(fs[q + 2], bd()),
        q + 2 <= l.back,
    ensures
        lok(is, fs, sh, q),
        lok(is, fs, sh, q + 1),
{
    lemma_br(q + 1, l.back);
    lemma_at(is, q, seq![Insn::LdrBlk { t: 11, k }, cbw(q + 1, 11, true, l.back)], 0);
    lemma_at(is, q, seq![Insn::LdrBlk { t: 11, k }, cbw(q + 1, 11, true, l.back)], 1);
}

/// Multiline `^`'s first words at `q`: past the start to its probe at
/// `q + 4` (`pq`, past `\Z`'s end test without `PCRE2_ALT_CIRCUMFLEX`),
/// else `NOTBOL` and on to `e`.
#[verifier::spinoff_prover]
proof fn lemma_circ_head(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, alt: bool, e: int)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        at_code(
            is,
            q,
            seq![cbx(q, 2, true, q + 4), Insn::LdrBlk { t: 11, k: B_NOTBOL }, cbw(q + 2, 11, true, l.back), b_to(q + 3, e)]
                + (if alt {
                seq![]
            } else {
                seq![Insn::CmpX2X1, bc(q + 5, Cond::Eq, l.back)]
            }),
        ),
        at_f(fs, q, seq![bd(), bd(), bd(), bd()] + (if alt {
            seq![]
        } else {
            seq![bd(), fcf(bd())]
        })),
        fs[q + 4 + (if alt { 0int } else { 2int })] == bd(),
        q + 6 < e < is.len() && sub(fs[e], bd()),
        e <= l.back,
    ensures
        forall|x: int| q <= x < q + 4 + (if alt { 0int } else { 2int }) ==> #[trigger] lok(is, fs, sh, x),
{
    let a = seq![cbx(q, 2, true, q + 4), Insn::LdrBlk { t: 11, k: B_NOTBOL }, cbw(q + 2, 11, true, l.back), b_to(q + 3, e)];
    let b: Seq<Insn> = if alt {
        seq![]
    } else {
        seq![Insn::CmpX2X1, bc(q + 5, Cond::Eq, l.back)]
    };
    let fa = seq![bd(), bd(), bd(), bd()];
    let fb_: Seq<Facts> = if alt {
        seq![]
    } else {
        seq![bd(), fcf(bd())]
    };
    lemma_at_code_split(is, q, a, b);
    lemma_at_f_split(fs, q, fa, fb_);
    lemma_br(q, q + 4);
    lemma_br(q + 2, l.back);
    lemma_br(q + 3, e);
    assert forall|j: int| 0 <= j < 4 implies is[q + j] == a[j] && fs[q + j] == fa[j] by {
        lemma_at(is, q, a, j);
    }
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 1));
    assert(lok(is, fs, sh, q + 2));
    assert(lok(is, fs, sh, q + 3));
    if !alt {
        lemma_br(q + 5, l.back);
        lemma_at(is, q + 4, b, 0);
        lemma_at(is, q + 4, b, 1);
        assert(fs[q + 4 + 0] == fb_[0] && fs[q + 4 + 1] == fb_[1]);
        assert(lok(is, fs, sh, q + 4));
        assert(lok(is, fs, sh, q + 5));
    }
}

/// The anchor `a`'s template at `q` ([`anchor_insns`]) from [`bd`] is
/// certified, given the facts after it.
pub(crate) proof fn lemma_anchor(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, a: Anchor, ins: Seq<bool>)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        at_code(is, q, anchor_insns(q, l, a, ins)),
        at_f(fs, q, anchor_f(l, a, ins)),
        q + anchor_len(a, ins, l.ncl, l.bail) <= l.back,
        sub(fs[q + anchor_len(a, ins, l.ncl, l.bail)], bd()),
    ensures
        anchor_f(l, a, ins).len() == anchor_insns(q, l, a, ins).len() == anchor_len(a, ins, l.ncl, l.bail),
        forall|x: int| q <= x < q + anchor_len(a, ins, l.ncl, l.bail) ==> #[trigger] lok(is, fs, sh, x),
{
    let n = l.ncl;
    let bb = l.bail;
    let e = q + anchor_len(a, ins, n, bb);
    super::btanchor::lemma_cls_lens(ins, n);
    match a {
        Anchor::Dollar { endonly } => {
            if endonly {
                lemma_anchor_short(is, fs, sh, l, q, a, ins, e);
            } else {
                lemma_anchor_dollar(is, fs, sh, l, q, a, ins);
            }
        },
        Anchor::SubjectEndOrNewline => {
            lemma_zed(is, fs, sh, l, q, ins, e);
        },
        Anchor::DollarMultiline => {
            lemma_anchor_dml(is, fs, sh, l, q, a, ins);
        },
        Anchor::CircMultiline { .. } => {
            lemma_anchor_cml(is, fs, sh, l, q, a, ins);
        },
        _ => {
            lemma_anchor_short(is, fs, sh, l, q, a, ins, e);
        },
    }
}

/// [`lemma_anchor`] for `$` but at the end only: `\Z` after the flag.
#[verifier::spinoff_prover]
proof fn lemma_anchor_dollar(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, a: Anchor, ins: Seq<bool>)
    requires
        a == (Anchor::Dollar { endonly: false }),
        lctx(is, fs, sh, l),
        0 <= q,
        at_code(is, q, anchor_insns(q, l, a, ins)),
        at_f(fs, q, anchor_f(l, a, ins)),
        q + anchor_len(a, ins, l.ncl, l.bail) <= l.back,
        sub(fs[q + anchor_len(a, ins, l.ncl, l.bail)], bd()),
    ensures
        anchor_f(l, a, ins).len() == anchor_insns(q, l, a, ins).len() == anchor_len(a, ins, l.ncl, l.bail),
        forall|x: int| q <= x < q + anchor_len(a, ins, l.ncl, l.bail) ==> #[trigger] lok(is, fs, sh, x),
{
    let n = l.ncl;
    let bb = l.bail;
    let e = q + anchor_len(a, ins, n, bb);
    super::btanchor::lemma_cls_lens(ins, n);
    let h = seq![Insn::LdrBlk { t: 11, k: B_NOTEOL }, cbw(q + 1, 11, true, l.back)];
    let z = zed_insns(q + 2, ins, n, bb, e, l.back);
    assert(anchor_insns(q, l, a, ins) == h + z);
    assert(anchor_f(l, a, ins) == seq![bd(), bd()] + zed_f(ins, n, bb));
    lemma_at_code_split(is, q, h, z);
    lemma_at_f_split(fs, q, seq![bd(), bd()], zed_f(ins, n, bb));
    assert(fs[q + 0] == bd() && fs[q + 1] == bd());
    assert(fs[q + 2 + 0] == zed_f(ins, n, bb)[0]);
    lemma_flag_back(is, fs, sh, l, q, B_NOTEOL);
    lemma_zed(is, fs, sh, l, q + 2, ins, e);
    assert forall|x: int| q <= x < e implies #[trigger] lok(is, fs, sh, x) by {
        if x < q + 2 {
            assert(x == q || x == q + 1);
        }
    }
}

/// [`lemma_anchor`] for multiline `$`.
#[verifier::spinoff_prover]
proof fn lemma_anchor_dml(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, a: Anchor, ins: Seq<bool>)
    requires
        a == Anchor::DollarMultiline,
        lctx(is, fs, sh, l),
        0 <= q,
        at_code(is, q, anchor_insns(q, l, a, ins)),
        at_f(fs, q, anchor_f(l, a, ins)),
        q + anchor_len(a, ins, l.ncl, l.bail) <= l.back,
        sub(fs[q + anchor_len(a, ins, l.ncl, l.bail)], bd()),
    ensures
        anchor_f(l, a, ins).len() == anchor_insns(q, l, a, ins).len() == anchor_len(a, ins, l.ncl, l.bail),
        forall|x: int| q <= x < q + anchor_len(a, ins, l.ncl, l.bail) ==> #[trigger] lok(is, fs, sh, x),
{
    let n = l.ncl;
    let bb = l.bail;
    let e = q + anchor_len(a, ins, n, bb);
    super::btanchor::lemma_cls_lens(ins, n);
    match a {
        Anchor::DollarMultiline => {
            let at_end = q + pa_len(ins, n, bb);
            let pa = probe_at(q, ins, n, bb, at_end, e, l.back);
            let t = seq![Insn::LdrBlk { t: 11, k: B_NOTEOL }, cbw(at_end + 1, 11, true, l.back)];
            assert(anchor_insns(q, l, a, ins) == pa + t);
            lemma_at_code_split(is, q, pa, t);
            lemma_at_f_split(fs, q, pa_f(ins, n, bb), seq![bd(), bd()]);
            assert(fs[at_end + 0] == bd() && fs[at_end + 1] == bd());
            lemma_pa(is, fs, sh, l, q, ins, at_end, e, l.back);
            lemma_flag_back(is, fs, sh, l, at_end, B_NOTEOL);
            assert forall|x: int| q <= x < e implies #[trigger] lok(is, fs, sh, x) by {
                if x >= at_end {
                    assert(x == at_end || x == at_end + 1);
                }
            }
        },
        _ => {},
    }
}

/// [`lemma_anchor`] for multiline `^`.
#[verifier::spinoff_prover]
proof fn lemma_anchor_cml(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, a: Anchor, ins: Seq<bool>)
    requires
        a is CircMultiline,
        lctx(is, fs, sh, l),
        0 <= q,
        at_code(is, q, anchor_insns(q, l, a, ins)),
        at_f(fs, q, anchor_f(l, a, ins)),
        q + anchor_len(a, ins, l.ncl, l.bail) <= l.back,
        sub(fs[q + anchor_len(a, ins, l.ncl, l.bail)], bd()),
    ensures
        anchor_f(l, a, ins).len() == anchor_insns(q, l, a, ins).len() == anchor_len(a, ins, l.ncl, l.bail),
        forall|x: int| q <= x < q + anchor_len(a, ins, l.ncl, l.bail) ==> #[trigger] lok(is, fs, sh, x),
{
    let n = l.ncl;
    let bb = l.bail;
    let e = q + anchor_len(a, ins, n, bb);
    super::btanchor::lemma_cls_lens(ins, n);
    match a {
        Anchor::CircMultiline { alt_circumflex } => {
            let a2 = if alt_circumflex {
                0int
            } else {
                2int
            };
            let h = seq![cbx(q, 2, true, q + 4), Insn::LdrBlk { t: 11, k: B_NOTBOL }, cbw(q + 2, 11, true, l.back), b_to(q + 3, e)]
                + (if alt_circumflex {
                seq![]
            } else {
                seq![Insn::CmpX2X1, bc(q + 5, Cond::Eq, l.back)]
            });
            let fh = seq![bd(), bd(), bd(), bd()] + (if alt_circumflex {
                seq![]
            } else {
                seq![bd(), fcf(bd())]
            });
            let pk = cml_pk(alt_circumflex, bb);
            let w = pkw(n, bb, pk);
            let k = pk_tail(q + 4 + a2, n, bb, pk);
            let fk: Seq<Facts> = if pk {
                peek_f(n, bb, bd())
            } else {
                seq![]
            };
            let b0 = q + 4 + a2 + w;
            let pb = probe_before(b0, ins, n, bb, e, l.back);
            assert(anchor_insns(q, l, a, ins) == h + k + pb);
            assert(anchor_f(l, a, ins) == fh + fk + pb_f(ins, n, bb));
            assert(k.len() == w && fk.len() == w);
            lemma_at_code_split(is, q, h + k, pb);
            lemma_at_f_split(fs, q, fh + fk, pb_f(ins, n, bb));
            lemma_at_code_split(is, q, h, k);
            lemma_at_f_split(fs, q, fh, fk);
            assert(fs[b0 + 0] == pb_f(ins, n, bb)[0]);
            if pk {
                assert(fs[q + 4 + a2 + 0] == fk[0]);
            }
            lemma_circ_head(is, fs, sh, l, q, alt_circumflex, e);
            if pk {
                assert(k == peek_insns(q + 4 + a2, n, bb));
                lemma_peek(is, fs, sh, l, q + 4 + a2, bd());
            }
            lemma_pb(is, fs, sh, l, b0, ins, e, l.back);
        },
        _ => {},
    }
}

/// A word boundary's facts ([`wb_insns`]) from [`bd`].
pub(crate) open spec fn wb_f(ins: Seq<bool>, n: int, bb: bool) -> Seq<Facts> {
    seq![bd(), bd(), fx2f(bd())] + pb_f(ins, n, bb) + pa_f(ins, n, bb) + pa_f(ins, n, bb)
}

/// A word boundary's first words at `q`: past the floor to `bn`.
#[verifier::spinoff_prover]
proof fn lemma_wb_head(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, bn: int)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        at_code(is, q, seq![Insn::LdrBlk { t: 11, k: B_FLOOR }, Insn::CmpReg { n: 2, m: 11 }, bc(q + 2, Cond::Ls, bn)]),
        at_f(fs, q, seq![bd(), bd(), fx2f(bd())]),
        fs[q + 3] == bd(),
        q + 3 < bn < is.len() && fs[bn] == bd(),
    ensures
        forall|x: int| q <= x < q + 3 ==> #[trigger] lok(is, fs, sh, x),
{
    let t = seq![Insn::LdrBlk { t: 11, k: B_FLOOR }, Insn::CmpReg { n: 2, m: 11 }, bc(q + 2, Cond::Ls, bn)];
    let ft = seq![bd(), bd(), fx2f(bd())];
    lemma_br(q + 2, bn);
    assert forall|j: int| 0 <= j < 3 implies is[q + j] == t[j] && fs[q + j] == ft[j] by {
        lemma_at(is, q, t, j);
    }
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 1));
    assert(lok(is, fs, sh, q + 2));
}

/// `\b` (`\B` when `neg`) at `q` ([`wb_insns`]) from [`bd`] is
/// certified, given the facts after it.
pub(crate) proof fn lemma_wb(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, neg: bool, ins: Seq<bool>)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        at_code(is, q, wb_insns(q, l, neg, ins)),
        at_f(fs, q, wb_f(ins, l.ncl, l.bail)),
        q + wb_len(ins, l.ncl, l.bail) <= l.back,
        sub(fs[q + wb_len(ins, l.ncl, l.bail)], bd()),
    ensures
        wb_f(ins, l.ncl, l.bail).len() == wb_insns(q, l, neg, ins).len() == wb_len(ins, l.ncl, l.bail),
        forall|x: int| q <= x < q + wb_len(ins, l.ncl, l.bail) ==> #[trigger] lok(is, fs, sh, x),
{
    let n = l.ncl;
    let bb = l.bail;
    let back = l.back;
    let bw = q + 3 + pb_len(ins, n, bb);
    let bn = bw + pa_len(ins, n, bb);
    let e = bn + pa_len(ins, n, bb);
    let rne = if neg {
        back
    } else {
        e
    };
    let req = if neg {
        e
    } else {
        back
    };
    super::btanchor::lemma_cls_lens(ins, n);
    let h = seq![Insn::LdrBlk { t: 11, k: B_FLOOR }, Insn::CmpReg { n: 2, m: 11 }, bc(q + 2, Cond::Ls, bn)];
    let pb = probe_before(q + 3, ins, n, bb, bw, bn);
    let p1 = probe_at(bw, ins, n, bb, rne, req, rne);
    let p2 = probe_at(bn, ins, n, bb, req, rne, req);
    let fh = seq![bd(), bd(), fx2f(bd())];
    assert(wb_insns(q, l, neg, ins) == h + pb + p1 + p2);
    lemma_at_code_split(is, q, h + pb + p1, p2);
    lemma_at_code_split(is, q, h + pb, p1);
    lemma_at_code_split(is, q, h, pb);
    lemma_at_f_split(fs, q, fh + pb_f(ins, n, bb) + pa_f(ins, n, bb), pa_f(ins, n, bb));
    lemma_at_f_split(fs, q, fh + pb_f(ins, n, bb), pa_f(ins, n, bb));
    lemma_at_f_split(fs, q, fh, pb_f(ins, n, bb));
    assert(fs[q + 3 + 0] == pb_f(ins, n, bb)[0]);
    assert(fs[bw + 0] == pa_f(ins, n, bb)[0]);
    assert(fs[bn + 0] == pa_f(ins, n, bb)[0]);
    lemma_wb_head(is, fs, sh, l, q, bn);
    lemma_pb(is, fs, sh, l, q + 3, ins, bw, bn);
    lemma_pa(is, fs, sh, l, bw, ins, rne, req, rne);
    lemma_pa(is, fs, sh, l, bn, ins, req, rne, req);
}


// ---- The backtrack routine ----

/// The facts in the backtrack routine past its pop: the frame at x16 in
/// the region, the credit fallen.
pub(crate) open spec fn bk() -> Facts {
    Facts { fx: true, paid: true, ..hd() }
}

/// The restore of the variables `j..nv` at `q` ([`restore_insns`]) is
/// certified with [`bk`] throughout and after it.
proof fn lemma_restore(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, j: int)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        0 <= j <= nv(l),
        at_code(is, q, restore_insns(j, nv(l))),
        all_f(fs, q, q + 2 * (nv(l) - j) + 1, bk()),
        q + 2 * (nv(l) - j) < is.len(),
    ensures
        restore_insns(j, nv(l)).len() == 2 * (nv(l) - j),
        forall|pc: int| q <= pc < q + 2 * (nv(l) - j) ==> #[trigger] lok(is, fs, sh, pc),
    decreases nv(l) - j,
{
    let n = nv(l);
    if j < n {
        let a = seq![Insn::FrLdr { t: 11, k: (4 + j) as u32 }, Insn::StrBlk { t: 11, k: (V0 + j) as u32 }];
        let rest = restore_insns(j + 1, n);
        assert(restore_insns(j, n) == a + rest);
        lemma_at_code_split(is, q, a, rest);
        lemma_at(is, q, a, 0);
        lemma_at(is, q, a, 1);
        assert(lok(is, fs, sh, q));
        assert(lok(is, fs, sh, q + 1));
        lemma_restore(is, fs, sh, l, q + 2, j + 1);
    }
}

/// The dispatch's search tree over the sites `lo..hi` at `pc`
/// ([`super::btsim::disp_tree`]), a miss going to `x` past it, is
/// certified with [`bk`] throughout and at `x`, given [`rs`] at each
/// site's resume template, past `x`. Every branch of it goes forward.
proof fn lemma_tree(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, pc: int, lo: int, hi: int, x: int)
    requires
        lctx(is, fs, sh, l),
        0 <= pc,
        0 <= lo <= hi <= nsites(l) <= 1023,
        at_code(is, pc, super::btsim::disp_tree(pc, lo, hi, x, l)),
        all_f(fs, pc, pc + 4 * (hi - lo) + 1, bk()),
        pc + 4 * (hi - lo) < x < is.len(),
        fs[x] == bk(),
        forall|z: int| 0 <= z < nsites(l) ==> x <= #[trigger] l.res[z] < is.len() && fs[l.res[z]] == rs(),
    ensures
        forall|y: int| pc <= y < pc + 4 * (hi - lo) + 1 ==> #[trigger] lok(is, fs, sh, y),
    decreases hi - lo,
{
    super::btrun::lemma_tree_len(pc, lo, hi, x, l);
    if lo < hi {
        let mid = (lo + hi) / 2;
        let left = pc + 4 * (hi - mid);
        super::btrun::lemma_disp_node(is, pc, lo, hi, x, l);
        lemma_disp3(is, fs, sh, l, pc, mid, l.res[mid], left);
        lemma_tree(is, fs, sh, l, pc + 3, mid + 1, hi, x);
        lemma_tree(is, fs, sh, l, left, lo, mid, x);
    } else {
        let t = super::btsim::disp_tree(pc, lo, hi, x, l);
        assert(t == seq![b_to(pc, x)]);
        lemma_at(is, pc, t, 0);
        lemma_disp_miss(is, fs, sh, l, pc, x);
    }
}

/// The dispatch over every site at `pc` ([`disp_insns`]) is certified
/// with [`bk`] throughout and after it, given [`rs`] at each site's resume
/// template, past it.
proof fn lemma_disp(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, pc: int)
    requires
        lctx(is, fs, sh, l),
        0 <= pc,
        nsites(l) <= 1023,
        at_code(is, pc, disp_insns(pc, l)),
        all_f(fs, pc, pc + disp_len(l) + 1, bk()),
        pc + disp_len(l) < is.len(),
        forall|z: int| 0 <= z < nsites(l) ==> pc + disp_len(l) <= #[trigger] l.res[z] < is.len() && fs[l.res[z]] == rs(),
    ensures
        disp_insns(pc, l).len() == disp_len(l),
        forall|y: int| pc <= y < pc + disp_len(l) ==> #[trigger] lok(is, fs, sh, y),
{
    super::btrun::lemma_disp_len(pc, l);
    if super::btsim::disp_is_chain(l) {
        lemma_dchain(is, fs, sh, l, pc, 0);
    } else {
        lemma_tree(is, fs, sh, l, pc, 0, nsites(l), pc + disp_len(l));
    }
}

/// The dispatch's chain over the sites `s..` at `pc`
/// ([`super::btsim::disp_chain`]) is certified with [`bk`] throughout and
/// after it, given [`rs`] at each site's resume template, past it.
proof fn lemma_dchain(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, pc: int, s: int)
    requires
        lctx(is, fs, sh, l),
        0 <= pc,
        0 <= s <= nsites(l) <= 1023,
        at_code(is, pc, super::btsim::disp_chain(pc, s, l)),
        all_f(fs, pc, pc + 2 * (nsites(l) - s) + 1, bk()),
        pc + 2 * (nsites(l) - s) < is.len(),
        forall|z: int| 0 <= z < nsites(l) ==> pc + 2 * (nsites(l) - s) <= #[trigger] l.res[z] < is.len() && fs[l.res[z]] == rs(),
    ensures
        super::btsim::disp_chain(pc, s, l).len() == 2 * (nsites(l) - s),
        forall|x: int| pc <= x < pc + 2 * (nsites(l) - s) ==> #[trigger] lok(is, fs, sh, x),
    decreases nsites(l) - s,
{
    super::btrun::lemma_dchain_len(pc, s, l);
    if s < nsites(l) {
        let a = seq![Insn::CmpImm { n: 9, imm: s as u32 }, bc(pc + 1, Cond::Eq, l.res[s])];
        let rest = super::btsim::disp_chain(pc + 2, s + 1, l);
        assert(super::btsim::disp_chain(pc, s, l) == a + rest);
        lemma_at_code_split(is, pc, a, rest);
        assert(l.res[s] >= pc + 2 * (nsites(l) - s));
        lemma_dchain2(is, fs, sh, l, pc, s, l.res[s]);
        lemma_dchain(is, fs, sh, l, pc + 2, s + 1);
    }
}

/// One chain compare at `pc` to the resume template at `to`.
#[verifier::spinoff_prover]
proof fn lemma_dchain2(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, pc: int, s: int, to: int)
    requires
        lctx(is, fs, sh, l),
        0 <= pc,
        0 <= s < 1023,
        at_code(is, pc, seq![Insn::CmpImm { n: 9, imm: s as u32 }, bc(pc + 1, Cond::Eq, to)]),
        fs[pc] == bk() && fs[pc + 1] == bk() && fs[pc + 2] == bk(),
        pc + 2 <= to < is.len() && fs[to] == rs(),
    ensures
        lok(is, fs, sh, pc),
        lok(is, fs, sh, pc + 1),
{
    let a = seq![Insn::CmpImm { n: 9, imm: s as u32 }, bc(pc + 1, Cond::Eq, to)];
    lemma_br(pc + 1, to);
    lemma_at(is, pc, a, 0);
    lemma_at(is, pc, a, 1);
}

/// A node of the dispatch's tree at `pc`: the compare with the site `s`,
/// its `b.eq` to the resume template at `to`, the `b.lo` to `left`.
#[verifier::spinoff_prover]
proof fn lemma_disp3(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, pc: int, s: int, to: int, left: int)
    requires
        lctx(is, fs, sh, l),
        0 <= pc,
        0 <= s < 1023,
        is[pc] == (Insn::CmpImm { n: 9, imm: s as u32 }),
        is[pc + 1] == bc(pc + 1, Cond::Eq, to),
        is[pc + 2] == bc(pc + 2, Cond::Lo, left),
        fs[pc] == bk() && fs[pc + 1] == bk() && fs[pc + 2] == bk() && fs[pc + 3] == bk(),
        pc + 3 <= left < is.len() && fs[left] == bk(),
        pc + 2 <= to < is.len() && fs[to] == rs(),
    ensures
        lok(is, fs, sh, pc),
        lok(is, fs, sh, pc + 1),
        lok(is, fs, sh, pc + 2),
{
    lemma_br(pc + 1, to);
    lemma_br(pc + 2, left);
}

/// A miss of the dispatch's tree at `pc`: `b` on to `x`.
#[verifier::spinoff_prover]
proof fn lemma_disp_miss(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, pc: int, x: int)
    requires
        lctx(is, fs, sh, l),
        0 <= pc < x < is.len(),
        is[pc] == b_to(pc, x),
        fs[pc] == bk() && fs[x] == bk(),
    ensures
        lok(is, fs, sh, pc),
{
    lemma_br(pc, x);
}

/// The backtrack routine's pop's facts from [`hd`]: x16 the top frame,
/// then the frame popped and the position restored.
pub(crate) open spec fn pop_f() -> Seq<Facts> {
    seq![
        hd(),
        Facts { sd: true, ..hd() },
        Facts { sd: true, f164: true, ..hd() },
        Facts { sd: true, pop: true, fx: true, ..hd() },
        bk(),
        Facts { le: false, ..bk() },
        fcf(Facts { le: false, ..bk() }),
    ]
}

/// The backtrack routine's pop at `q`: no frame to `nq`, else the frame
/// popped and its position bounded.
#[verifier::spinoff_prover]
proof fn lemma_pop(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, nq: int)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        q + 7 < nq < is.len(),
        fs[nq] == hd(),
        at_code(
            is,
            q,
            seq![
                Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
                Insn::CmpReg { n: 16, m: 4 },
                bc(q + 2, Cond::Lo, nq),
                Insn::Mov { d: 6, s: 16 },
                Insn::FrLdr { t: 2, k: 1 },
                Insn::CmpX2X1,
                bc(q + 6, Cond::Hi, bail_pc()),
            ],
        ),
        at_f(fs, q, pop_f()),
        fs[q + 7] == bk(),
    ensures
        forall|x: int| q <= x < q + 7 ==> #[trigger] lok(is, fs, sh, x),
{
    let t = seq![
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 2, Cond::Lo, nq),
        Insn::Mov { d: 6, s: 16 },
        Insn::FrLdr { t: 2, k: 1 },
        Insn::CmpX2X1,
        bc(q + 6, Cond::Hi, bail_pc()),
    ];
    let ft = pop_f();
    lemma_br(q + 2, nq);
    lemma_br(q + 6, bail_pc());
    assert(fsb(sh) == fsb_l(l));
    assert forall|j: int| 0 <= j < 7 implies is[q + j] == t[j] && fs[q + j] == ft[j] by {
        lemma_at(is, q, t, j);
    }
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 1));
    assert(lok(is, fs, sh, q + 2));
    assert(lok(is, fs, sh, q + 3));
    assert(lok(is, fs, sh, q + 4));
    assert(lok(is, fs, sh, q + 5));
    assert(lok(is, fs, sh, q + 6));
}

/// Two frame loads (the heap figure, x14) at `q` with [`bk`].
#[verifier::spinoff_prover]
proof fn lemma_ld2(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        at_code(is, q, seq![Insn::FrLdr { t: 13, k: 3 }, Insn::FrLdr { t: 14, k: 2 }]),
        fs[q] == bk() && fs[q + 1] == bk() && fs[q + 2] == bk(),
        q + 2 < is.len(),
    ensures
        lok(is, fs, sh, q),
        lok(is, fs, sh, q + 1),
{
    lemma_at(is, q, seq![Insn::FrLdr { t: 13, k: 3 }, Insn::FrLdr { t: 14, k: 2 }], 0);
    lemma_at(is, q, seq![Insn::FrLdr { t: 13, k: 3 }, Insn::FrLdr { t: 14, k: 2 }], 1);
}

/// The site load and the unknown site's bail at `q` and `b` with [`bk`].
#[verifier::spinoff_prover]
proof fn lemma_site_ld(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, b: int)
    requires
        lctx(is, fs, sh, l),
        0 <= q < b < is.len(),
        is[q] == (Insn::FrLdr { t: 9, k: 0 }),
        is[b] == b_to(b, bail_pc()),
        fs[q] == bk() && fs[q + 1] == bk() && fs[b] == bk(),
    ensures
        lok(is, fs, sh, q),
        lok(is, fs, sh, b),
{
    lemma_br(b, bail_pc());
}

/// The next start's facts ([`next_insns`]'s first ten words) from
/// [`hd`]: the next attempt's call charged, its start one on.
pub(crate) open spec fn nx_f() -> Seq<Facts> {
    seq![
        hd(),
        hd(),
        hd(),
        hd(),
        hd(),
        Facts { s8: true, ..hd() },
        bd(),
        Facts { le: false, ..bd() },
        fcf(Facts { le: false, ..bd() }),
        Facts { lt: true, le: false, ..bd() },
    ]
}

/// The next start's first ten words at `q` are certified, given the
/// facts after them.
#[verifier::spinoff_prover]
proof fn lemma_nx(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        q + 10 < is.len(),
        at_code(
            is,
            q,
            seq![
                Insn::LdrBlk { t: 11, k: B_AT },
                Insn::LdrBlk { t: 15, k: B_HI },
                Insn::CmpReg { n: 11, m: 15 },
                bc(q + 3, Cond::Hs, nomatch_pc()),
                Insn::SubsW8 { imm: 1 },
                bc(q + 5, Cond::Lo, bail_pc()),
                Insn::LdrBlk { t: 2, k: B_AT },
                Insn::CmpX2X1,
                bc(q + 8, Cond::Hs, nomatch_pc()),
                Insn::AddX2,
            ],
        ),
        at_f(fs, q, nx_f()),
        sub(fs[q + 10], ut_out(bd())),
    ensures
        forall|x: int| q <= x < q + 10 ==> #[trigger] lok(is, fs, sh, x),
{
    let t = seq![
        Insn::LdrBlk { t: 11, k: B_AT },
        Insn::LdrBlk { t: 15, k: B_HI },
        Insn::CmpReg { n: 11, m: 15 },
        bc(q + 3, Cond::Hs, nomatch_pc()),
        Insn::SubsW8 { imm: 1 },
        bc(q + 5, Cond::Lo, bail_pc()),
        Insn::LdrBlk { t: 2, k: B_AT },
        Insn::CmpX2X1,
        bc(q + 8, Cond::Hs, nomatch_pc()),
        Insn::AddX2,
    ];
    let ft = nx_f();
    lemma_br(q + 3, nomatch_pc());
    lemma_br(q + 5, bail_pc());
    lemma_br(q + 8, nomatch_pc());
    assert forall|j: int| 0 <= j < 10 implies is[q + j] == t[j] && fs[q + j] == ft[j] by {
        lemma_at(is, q, t, j);
    }
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 1));
    assert(lok(is, fs, sh, q + 2));
    assert(lok(is, fs, sh, q + 3));
    assert(lok(is, fs, sh, q + 4));
    assert(lok(is, fs, sh, q + 5));
    assert(lok(is, fs, sh, q + 6));
    assert(lok(is, fs, sh, q + 7));
    assert(lok(is, fs, sh, q + 8));
    assert(lok(is, fs, sh, q + 9));
}

/// The words of the next attempt's set-up ([`start_insns`]), the mark's
/// store among them in a layout with the mark's words (BT-mark part 3).
pub(crate) open spec fn start_len(l: BtLay) -> int {
    5 + l.nslots + l.nregs + super::btsim::mk(l)
}

/// The block stores of x11 at `pc` ([`fill_insns`]) into variables are
/// certified with [`bd`] throughout and after them.
proof fn lemma_fill(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, pc: int, k0: int, n: int)
    requires
        lctx(is, fs, sh, l),
        0 <= pc,
        0 <= n,
        B_END <= k0 && k0 + n <= d0(l),
        at_code(is, pc, fill_insns(k0, n)),
        all_f(fs, pc, pc + n + 1, bd()),
        pc + n < is.len(),
    ensures
        forall|x: int| pc <= x < pc + n ==> #[trigger] lok(is, fs, sh, x),
{
    assert forall|x: int| pc <= x < pc + n implies #[trigger] lok(is, fs, sh, x) by {
        lemma_at(is, pc, fill_insns(k0, n), x - pc);
        assert(is[x] == Insn::StrBlk { t: 11, k: (k0 + (x - pc)) as u32 });
        assert(fs[x] == bd() && fs[x + 1] == bd());
    }
}

/// Three words at `q` (`str x2` to `B_AT` and the match start, the unset
/// word's load) with [`bd`].
#[verifier::spinoff_prover]
proof fn lemma_start3(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        at_code(is, q, seq![
            Insn::StrBlk { t: 2, k: B_AT },
            Insn::StrBlk { t: 2, k: vstart(l) as u32 },
            Insn::LdrBlk { t: 11, k: B_UNSET },
        ]),
        fs[q] == bd() && fs[q + 1] == bd() && fs[q + 2] == bd() && fs[q + 3] == bd(),
        q + 3 < is.len(),
    ensures
        lok(is, fs, sh, q),
        lok(is, fs, sh, q + 1),
        lok(is, fs, sh, q + 2),
{
    let t = seq![
        Insn::StrBlk { t: 2, k: B_AT },
        Insn::StrBlk { t: 2, k: vstart(l) as u32 },
        Insn::LdrBlk { t: 11, k: B_UNSET },
    ];
    lemma_at(is, q, t, 0);
    lemma_at(is, q, t, 1);
    lemma_at(is, q, t, 2);
}

/// One plain word at `q` with [`bd`] at it and after it (a block load).
#[verifier::spinoff_prover]
proof fn lemma_ld11(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, k: u32)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        (k as int) < sh.bw,
        is[q] == (Insn::LdrBlk { t: 11, k }),
        fs[q] == bd() && fs[q + 1] == bd(),
        q + 1 < is.len(),
    ensures
        lok(is, fs, sh, q),
{
}

/// The next attempt's set-up at `q` ([`start_insns`]) is certified with
/// [`bd`] throughout.
pub(crate) proof fn lemma_start(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        lctx(is, fs, sh, l),
        8 <= q,
        l.nslots >= 0 && l.nregs >= 0,
        at_code(is, q, start_insns(q, l)),
        at_f(fs, q, same(start_len(l), bd())),
        10 < is.len() && fs[10] == hd(),
    ensures
        start_insns(q, l).len() == start_len(l),
        forall|x: int| q <= x < q + start_len(l) ==> #[trigger] lok(is, fs, sh, x),
{
    let ns = l.nslots;
    let nr = l.nregs;
    let a = seq![
        Insn::StrBlk { t: 2, k: B_AT },
        Insn::StrBlk { t: 2, k: vstart(l) as u32 },
        Insn::LdrBlk { t: 11, k: B_UNSET },
    ];
    let mk = super::btsim::mk(l);
    let f1 = fill_insns(V0 as int, ns);
    let fm = fill_insns(super::btsim::vmark(l), mk);
    let z = seq![Insn::LdrBlk { t: 11, k: B_ZERO }];
    let f2 = fill_insns(V0 + ns, nr);
    let b = seq![b_to(q + 4 + ns + nr + mk, super::btsim::head0_pc())];
    assert(start_insns(q, l) == a + f1 + fm + z + f2 + b);
    lemma_at_code_split(is, q, a + f1 + fm + z + f2, b);
    lemma_at_code_split(is, q, a + f1 + fm + z, f2);
    lemma_at_code_split(is, q, a + f1 + fm, z);
    lemma_at_code_split(is, q, a + f1, fm);
    lemma_at_code_split(is, q, a, f1);
    lemma_same(fs, q, start_len(l), bd());
    lemma_start3(is, fs, sh, l, q);
    lemma_fill(is, fs, sh, l, q + 3, V0 as int, ns);
    // BT-mark part 3: the mark's store, below `d0`.
    lemma_fill(is, fs, sh, l, q + 3 + ns, super::btsim::vmark(l), mk);
    lemma_at(is, q + 3 + ns + mk, z, 0);
    lemma_ld11(is, fs, sh, l, q + 3 + ns + mk, B_ZERO);
    lemma_fill(is, fs, sh, l, q + 4 + ns + mk, V0 + ns, nr);
    lemma_at(is, q + 4 + ns + nr + mk, b, 0);
    lemma_b_hd(is, fs, sh, l, q + 4 + ns + nr + mk, 10, bd());
    assert forall|x: int| q <= x < q + start_len(l) implies #[trigger] lok(is, fs, sh, x) by {
        if x < q + 3 {
            assert(x == q || x == q + 1 || x == q + 2);
        }
    }
}

/// The next start's skip's facts ([`skip_insns`]): [`hd`] at its first
/// word (the next start's and the entry's stub's), the vector scan's
/// ([`vscan_f`]) when there is one, then the per-unit loop's head has
/// [`hd`], and the start it finds is charged again.
pub(crate) open spec fn skip_f(l: BtLay) -> Seq<Facts> {
    if l.skip.len() == 0 {
        seq![]
    } else {
        seq![hd()] + vs_f(l) + seq![hd(), fcf(hd()), Facts { lt: true, ..hd() }] + same(skip_rej(0, l) - 3 - vec_len(l), fu(hd())) + seq![
            ut_out(hd()),
            hd(),
            fx2f(hd()),
            hd(),
            Facts { s8: true, ..hd() },
        ]
    }
}

/// The vector scan's facts ([`vscan_insns`]): its loop head has [`hd`],
/// the units left are 16 or more past its `b.lo`, the bit count is at
/// most 64 before the move by it, and the move by 16 raises `inc` for the
/// back edge.
pub(crate) open spec fn vscan_f() -> Seq<Facts> {
    let r = Facts { r16: true, ..hd() };
    seq![
        hd(),
        hd(),
        Facts { d10: true, ..hd() },
        Facts { d10: true, f16: true, ..hd() },
        r,
        r,
        r,
        r,
        r,
        r,
        r,
        Facts { nz: true, inc: true, ..hd() },
        r,
        r,
        Facts { r16: true, c64: true, ..hd() },
    ]
}

/// [`vscan_f`] for two ranges ([`vscan2_insns`]): the second range's
/// constants' load and its mask words past the first's.
pub(crate) open spec fn vscan2_f() -> Seq<Facts> {
    let r = Facts { r16: true, ..hd() };
    seq![
        hd(),
        hd(),
        hd(),
        Facts { d10: true, ..hd() },
        Facts { d10: true, f16: true, ..hd() },
        r,
        r,
        r,
        r,
        r,
        r,
        r,
        r,
        r,
        r,
        Facts { nz: true, inc: true, ..hd() },
        r,
        r,
        Facts { r16: true, c64: true, ..hd() },
    ]
}

/// The skip's vector scan's facts: none, or for one range or two.
pub(crate) open spec fn vs_f(l: BtLay) -> Seq<Facts> {
    if !l.vec {
        seq![]
    } else if l.vec2 {
        vscan2_f()
    } else {
        vscan_f()
    }
}

/// The vector scan at `q` ([`vscan_insns`]) is certified, given [`hd`] at
/// the per-unit loop's head after it.
#[verifier::spinoff_prover]
proof fn lemma_vscan_f(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        at_code(is, q, vscan_insns(q)),
        at_f(fs, q, vscan_f()),
        q + 15 < is.len(),
        sub(fs[q + 15], hd()),
    ensures
        forall|x: int| q <= x < q + 15 ==> #[trigger] lok(is, fs, sh, x),
{
    let t = vscan_insns(q);
    let ft = vscan_f();
    lemma_br(q + 3, q + 15);
    lemma_br(q + 9, q + 12);
    lemma_br(q + 11, q + 1);
    assert forall|j: int| 0 <= j < 15 implies is[q + j] == t[j] && fs[q + j] == ft[j] by {
        lemma_at(is, q, t, j);
    }
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 1));
    assert(lok(is, fs, sh, q + 2));
    assert(lok(is, fs, sh, q + 3));
    assert(lok(is, fs, sh, q + 4));
    assert(lok(is, fs, sh, q + 5));
    assert(lok(is, fs, sh, q + 6));
    assert(lok(is, fs, sh, q + 7));
    assert(lok(is, fs, sh, q + 8));
    assert(lok(is, fs, sh, q + 9));
    assert(lok(is, fs, sh, q + 10));
    assert(lok(is, fs, sh, q + 11));
    assert(lok(is, fs, sh, q + 12));
    assert(lok(is, fs, sh, q + 13));
    assert(lok(is, fs, sh, q + 14));
}

/// [`lemma_vscan_f`] for two ranges ([`vscan2_insns`]).
#[verifier::spinoff_prover]
proof fn lemma_vscan2_f(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        at_code(is, q, vscan2_insns(q)),
        at_f(fs, q, vscan2_f()),
        q + 19 < is.len(),
        sub(fs[q + 19], hd()),
    ensures
        forall|x: int| q <= x < q + 19 ==> #[trigger] lok(is, fs, sh, x),
{
    let t = vscan2_insns(q);
    let ft = vscan2_f();
    lemma_br(q + 4, q + 19);
    lemma_br(q + 13, q + 16);
    lemma_br(q + 15, q + 2);
    assert forall|j: int| 0 <= j < 19 implies is[q + j] == t[j] && fs[q + j] == ft[j] by {
        lemma_at(is, q, t, j);
    }
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 1));
    assert(lok(is, fs, sh, q + 2));
    assert(lok(is, fs, sh, q + 3));
    assert(lok(is, fs, sh, q + 4));
    assert(lok(is, fs, sh, q + 5));
    assert(lok(is, fs, sh, q + 6));
    assert(lok(is, fs, sh, q + 7));
    assert(lok(is, fs, sh, q + 8));
    assert(lok(is, fs, sh, q + 9));
    assert(lok(is, fs, sh, q + 10));
    assert(lok(is, fs, sh, q + 11));
    assert(lok(is, fs, sh, q + 12));
    assert(lok(is, fs, sh, q + 13));
    assert(lok(is, fs, sh, q + 14));
    assert(lok(is, fs, sh, q + 15));
    assert(lok(is, fs, sh, q + 16));
    assert(lok(is, fs, sh, q + 17));
    assert(lok(is, fs, sh, q + 18));
}

/// The per-unit loop's first words at its head `t`: the bound and the
/// unit's class.
#[verifier::spinoff_prover]
proof fn lemma_skip_head(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, t: int)
    requires
        lctx(is, fs, sh, l),
        0 <= t,
        at_code(
            is,
            t,
            seq![
                Insn::CmpX2X1,
                bc(t + 1, Cond::Hs, nomatch_pc()),
                Insn::LdrbSubject { t: 9, m: 2 },
                Insn::LdrbTable { t: 9, b: 5 },
            ],
        ),
        at_f(fs, t, seq![hd(), fcf(hd()), Facts { lt: true, ..hd() }]),
        fs[t + 3] == fu(hd()) && fs[t + 4] == fu(hd()),
        t + 4 < is.len(),
    ensures
        forall|x: int| t <= x < t + 4 ==> #[trigger] lok(is, fs, sh, x),
{
    let c = seq![
        Insn::CmpX2X1,
        bc(t + 1, Cond::Hs, nomatch_pc()),
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::LdrbTable { t: 9, b: 5 },
    ];
    let ft = seq![hd(), fcf(hd()), Facts { lt: true, ..hd() }];
    lemma_br(t + 1, nomatch_pc());
    assert forall|j: int| 0 <= j < 4 implies is[t + j] == c[j] by {
        lemma_at(is, t, c, j);
    }
    assert forall|j: int| 0 <= j < 3 implies fs[t + j] == ft[j] by {}
    assert(lok(is, fs, sh, t));
    assert(lok(is, fs, sh, t + 1));
    assert(lok(is, fs, sh, t + 2));
    assert(lok(is, fs, sh, t + 3));
}

/// The skip's last words at `rej`: a rejected start's step and the back
/// edge to the loop head `t`, then the start found bounded and charged.
#[verifier::spinoff_prover]
proof fn lemma_skip_tail(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, t: int, rej: int)
    requires
        lctx(is, fs, sh, l),
        0 <= t < rej,
        rej + 6 < is.len(),
        at_code(
            is,
            rej,
            seq![
                Insn::AddX2,
                b_to(rej + 1, t),
                Insn::CmpReg { n: 2, m: 11 },
                bc(rej + 3, Cond::Hi, nomatch_pc()),
                Insn::SubsW8 { imm: 1 },
                bc(rej + 5, Cond::Lo, bail_pc()),
            ],
        ),
        fs[rej] == fu(hd()),
        at_f(fs, rej + 1, seq![ut_out(hd()), hd(), fx2f(hd()), hd(), Facts { s8: true, ..hd() }]),
        fs[t] == hd(),
        sub(fs[rej + 6], bd()),
    ensures
        forall|x: int| rej <= x < rej + 6 ==> #[trigger] lok(is, fs, sh, x),
{
    let c = seq![
        Insn::AddX2,
        b_to(rej + 1, t),
        Insn::CmpReg { n: 2, m: 11 },
        bc(rej + 3, Cond::Hi, nomatch_pc()),
        Insn::SubsW8 { imm: 1 },
        bc(rej + 5, Cond::Lo, bail_pc()),
    ];
    let ft = seq![ut_out(hd()), hd(), fx2f(hd()), hd(), Facts { s8: true, ..hd() }];
    lemma_br(rej + 1, t);
    lemma_br(rej + 3, nomatch_pc());
    lemma_br(rej + 5, bail_pc());
    assert forall|j: int| 0 <= j < 6 implies is[rej + j] == c[j] by {
        lemma_at(is, rej, c, j);
    }
    assert(fs[rej + 1 + 0] == ft[0] && fs[rej + 1 + 1] == ft[1] && fs[rej + 1 + 2] == ft[2]);
    assert(fs[rej + 1 + 3] == ft[3] && fs[rej + 1 + 4] == ft[4]);
    assert(lok(is, fs, sh, rej));
    assert(lok(is, fs, sh, rej + 1));
    assert(lok(is, fs, sh, rej + 2));
    assert(lok(is, fs, sh, rej + 3));
    assert(lok(is, fs, sh, rej + 4));
    assert(lok(is, fs, sh, rej + 5));
}

/// The per-unit loop's facts in [`skip_f`].
pub(crate) open spec fn scal_f(l: BtLay) -> Seq<Facts> {
    seq![hd(), fcf(hd()), Facts { lt: true, ..hd() }] + same(srej(0, l) - 2, fu(hd())) + seq![
        ut_out(hd()),
        hd(),
        fx2f(hd()),
        hd(),
        Facts { s8: true, ..hd() },
    ]
}

/// The skip's parts at `q`: the last start's load, the vector scan and its
/// facts, the per-unit loop and its facts.
#[verifier::spinoff_prover]
proof fn lemma_skip_split(is: Seq<Insn>, fs: Seq<Facts>, l: BtLay, q: int)
    requires
        l.skip.len() > 0,
        0 <= l.ncl,
        at_code(is, q, skip_insns(q, l)),
        at_f(fs, q, skip_f(l)),
    ensures
        is[q] == (Insn::LdrBlk { t: 11, k: B_HI }),
        fs[q] == hd(),
        fs[q + 1] == hd(),
        at_code(is, q + 1, vs_insns(q + 1, l)) && at_f(fs, q + 1, vs_f(l)),
        at_code(is, q + 1 + vec_len(l), scal_insns(q + 1 + vec_len(l), l)),
        at_f(fs, q + 1 + vec_len(l), scal_f(l)),
        srej(q + 1 + vec_len(l), l) + 6 == q + skip_len(l),
{
    let t = q + 1 + vec_len(l);
    let a = seq![Insn::LdrBlk { t: 11, k: B_HI }];
    let vs = vs_insns(q + 1, l);
    let fa = seq![hd()];
    let fv = vs_f(l);
    super::btskip::lemma_skip_len(q, l);
    super::btskip::lemma_skip_len(0, l);
    assert(skip_rej(0, l) - 3 - vec_len(l) == srej(0, l) - 2);
    assert(skip_insns(q, l) == a + vs + scal_insns(t, l));
    assert(skip_f(l) =~= fa + fv + scal_f(l));
    lemma_at_code_split(is, q, a + vs, scal_insns(t, l));
    lemma_at_code_split(is, q, a, vs);
    lemma_at_f_split(fs, q, fa + fv, scal_f(l));
    lemma_at_f_split(fs, q, fa, fv);
    lemma_at(is, q, a, 0);
    if l.vec {
        assert(fs[q + 1] == fv[0]);
    } else {
        assert(fs[q + 1] == scal_f(l)[0]);
    }
}

/// The next start's skip at `q` ([`skip_insns`]) is certified, given the
/// facts after it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_skip(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        l.skip.len() > 0,
        at_code(is, q, skip_insns(q, l)),
        at_f(fs, q, skip_f(l)),
        q + skip_len(l) < is.len(),
        sub(fs[q + skip_len(l)], bd()),
    ensures
        skip_f(l).len() == skip_insns(q, l).len() == skip_len(l),
        forall|x: int| q <= x < q + skip_len(l) ==> #[trigger] lok(is, fs, sh, x),
{
    let t = q + 1 + vec_len(l);
    super::btskip::lemma_skip_len(q, l);
    lemma_skip_split(is, fs, l, q);
    assert(skip_f(l).len() == skip_len(l)) by {
        super::btskip::lemma_skip_len(0, l);
        assert(skip_rej(0, l) - 3 - vec_len(l) == srej(0, l) - 2);
    }
    assert(lok(is, fs, sh, q));
    if l.vec {
        assert(fs[t] == hd()) by {
            assert(fs[t + 0] == scal_f(l)[0]);
        }
        reveal(vs_insns);
        if l.vec2 {
            lemma_vscan2_f(is, fs, sh, l, q + 1);
        } else {
            lemma_vscan_f(is, fs, sh, l, q + 1);
        }
    }
    lemma_scal(is, fs, sh, l, t);
    assert forall|x: int| q <= x < q + skip_len(l) implies #[trigger] lok(is, fs, sh, x) by {
        if x == q {
        } else if x < t {
            assert(l.vec && q + 1 <= x < q + 1 + vec_len(l));
        } else {
            assert(t <= x < srej(t, l) + 6);
        }
    }
}

/// The skip's per-unit loop at `t` ([`scal_insns`]) is certified, given
/// the facts after it.
#[verifier::spinoff_prover]
proof fn lemma_scal(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, t: int)
    requires
        lctx(is, fs, sh, l),
        1 <= t,
        l.skip.len() > 0,
        at_code(is, t, scal_insns(t, l)),
        at_f(fs, t, scal_f(l)),
        srej(t, l) + 6 < is.len(),
        sub(fs[srej(t, l) + 6], bd()),
    ensures
        forall|x: int| t <= x < srej(t, l) + 6 ==> #[trigger] lok(is, fs, sh, x),
{
    let n = l.ncl;
    let take = takes(l.skip, n);
    let rej = srej(t, l);
    let go = rej + 2;
    let k = count_eq(l.skip, true, 0, n);
    let m = if take {
        k
    } else {
        n - k
    };
    let to = if take {
        go
    } else {
        rej
    };
    super::btrun::lemma_count_split(l.skip, 0, n);
    lemma_chain_len(t + 4, l.skip, take, 0, n, to);
    assert(count_eq(l.skip, take, 0, n) == m);
    let h = seq![
        Insn::CmpX2X1,
        bc(t + 1, Cond::Hs, nomatch_pc()),
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::LdrbTable { t: 9, b: 5 },
    ];
    let cs = chain_insns(t + 4, l.skip, take, 0, n, to);
    let tb: Seq<Insn> = if take {
        seq![]
    } else {
        seq![b_to(rej - 1, go)]
    };
    let tl = seq![
        Insn::AddX2,
        b_to(rej + 1, t),
        Insn::CmpReg { n: 2, m: 11 },
        bc(go + 1, Cond::Hi, nomatch_pc()),
        Insn::SubsW8 { imm: 1 },
        bc(go + 3, Cond::Lo, bail_pc()),
    ];
    let fa = seq![hd(), fcf(hd()), Facts { lt: true, ..hd() }];
    let fm = same(srej(0, l) - 2, fu(hd()));
    let fz = seq![ut_out(hd()), hd(), fx2f(hd()), hd(), Facts { s8: true, ..hd() }];
    assert(rej == t + srej(0, l));
    assert(scal_insns(t, l) == h + cs + tb + tl);
    lemma_at_code_split(is, t, h + cs + tb, tl);
    lemma_at_code_split(is, t, h + cs, tb);
    lemma_at_code_split(is, t, h, cs);
    lemma_at_f_split(fs, t, fa + fm, fz);
    lemma_at_f_split(fs, t, fa, fm);
    lemma_same(fs, t + 3, srej(0, l) - 2, fu(hd()));
    assert(fs[t + 0] == fa[0]);
    assert(fs[t + (fa.len() + fm.len()) + 1] == fz[1]);
    assert(fs[go] == hd());
    lemma_skip_head(is, fs, sh, l, t);
    lemma_chain(is, fs, sh, l, t + 4, l.skip, take, 0, n, to, fu(hd()));
    if !take {
        lemma_at(is, rej - 1, tb, 0);
        lemma_b_fwd(is, fs, sh, l, rej - 1, go, fu(hd()));
    }
    lemma_skip_tail(is, fs, sh, l, t, rej);
    assert forall|x: int| t <= x < rej + 6 implies #[trigger] lok(is, fs, sh, x) by {
        if x < t + 4 {
        } else if x < t + 4 + 2 * m {
        } else if !take && x == rej - 1 {
        } else {
            assert(rej <= x < rej + 6);
        }
    }
}

/// The backtrack routine's words ([`back_insns`]).
pub(crate) open spec fn back_len(l: BtLay) -> int {
    21 + 2 * nv(l) + disp_len(l) + super::btsim::stub_len(l) + skip_len(l) + super::btsim::sread_len(l) + start_len(l)
}

/// The backtrack routine's facts ([`back_insns`]) from [`hd`]: the pop,
/// then [`bk`] to the dispatch's end, then the entry's stub's and the next
/// start's.
#[verifier::opaque]
pub(crate) open spec fn back_f(l: BtLay) -> Seq<Facts> {
    pop_f() + same(4 + 2 * nv(l) + disp_len(l), bk()) + stub_f(l) + nx_f() + skip_f(l) + sread_f(l) + same(start_len(l), bd())
}

/// The entry's stub's facts ([`stub_insns`]): the entry's, the calls loaded.
pub(crate) open spec fn stub_f(l: BtLay) -> Seq<Facts> {
    if l.scs {
        super::btscs::x12_stub_f() + super::btscs::scs_guard_f()
    } else if l.skip.len() == 0 && !l.rec {
        seq![]
    } else if l.skip.len() == 0 {
        // BT-link S2: the call's charge from `hd`, then `bd` to the branch
        // back to the first template.
        seq![entry_facts(), Facts { fresh8: false, ..entry_facts() }] + chg_f(1, hd()) + same(3, bd())
    } else {
        seq![entry_facts(), Facts { fresh8: false, ..entry_facts() }, Facts { fresh8: false, ..entry_facts() }] + same(
            2 * super::btsim::rk(l),
            Facts { fresh8: false, ..entry_facts() },
        )
    }
}

/// The entry's stub at `sp` is certified, given [`hd`] where it goes
/// (`btsim::stub_to`: the skip, or BT-link S2 without one the first
/// template). A recursion layout's stores the link's zero
/// (`btsim::lz_insns`) within the stores' range.
#[verifier::spinoff_prover]
proof fn lemma_stub(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, sp: int)
    requires
        lctx(is, fs, sh, l),
        l.skip.len() > 0 || l.rec,
        !l.scs,
        super::btsim::head0_pc() < sp,
        sp + 3 + super::btsim::lz_len(l) <= is.len(),
        0 <= super::btsim::stub_to(l) < is.len(),
        // With a skip the stub goes forward, past itself.
        l.skip.len() > 0 ==> sp + 3 + super::btsim::lz_len(l) <= super::btsim::stub_to(l),
        at_code(is, sp, super::btsim::stub_insns(sp, l)),
        at_f(fs, sp, stub_f(l)),
        fs[super::btsim::stub_to(l)] == hd(),
    ensures
        forall|x: int| sp <= x < sp + 3 + super::btsim::lz_len(l) ==> #[trigger] lok(is, fs, sh, x),
{
    if l.rec && l.skip.len() == 0 {
        lemma_stub_rc(is, fs, sh, l, sp);
        return;
    }
    let t = super::btsim::stub_insns(sp, l);
    let ft = stub_f(l);
    let n = 3 + super::btsim::lz_len(l);
    let bb = b_to(sp + n - 1, super::btsim::stub_to(l));
    let l8 = Insn::LdrBlk { t: 8, k: 0 };
    let l13 = Insn::LdrBlk { t: 13, k: 1 };
    let nf = Facts { fresh8: false, ..entry_facts() };
    if l.rec {
        assert((super::btsim::blink(l) as u32) as int == super::btsim::blink(l));
        assert(t =~= seq![l8, l13, Insn::LdrBlk { t: 11, k: B_ZERO }, Insn::StrBlk { t: 11, k: super::btsim::blink(l) as u32 }, bb]);
        assert(ft =~= seq![entry_facts(), nf, nf, nf, nf]);
    } else {
        assert(t =~= seq![l8, l13, bb]);
        assert(ft =~= seq![entry_facts(), nf, nf]);
    }
    assert(ft[n - 1] == nf);
    assert(t.len() == n && ft.len() == n);
    lemma_br(sp + n - 1, super::btsim::stub_to(l));
    assert forall|j: int| 0 <= j < n implies is[sp + j] == t[j] && fs[sp + j] == ft[j] by {
        lemma_at(is, sp, t, j);
    }
    if l.rec {
        // BT-link S2: the zero's load and its store into the link.
        assert(sh.slo <= super::btsim::blink(l) < sh.shi);
        assert(lok(is, fs, sh, sp + 2));
        assert(lok(is, fs, sh, sp + 3));
    }
    assert(lok(is, fs, sh, sp));
    assert(lok(is, fs, sh, sp + 1));
    let lb = sp + n - 1;
    assert(is[sp + (n - 1)] == t[n - 1] && fs[sp + (n - 1)] == ft[n - 1]);
    assert(is[lb] == bb && fs[lb] == nf);
    assert(lok(is, fs, sh, lb));
    assert forall|x: int| sp <= x < sp + n implies #[trigger] lok(is, fs, sh, x) by {
        if l.rec {
            assert(x == sp || x == sp + 1 || x == sp + 2 || x == sp + 3 || x == sp + 4);
        } else {
            assert(x == sp || x == sp + 1 || x == sp + 2);
        }
    }
}

/// [`lemma_stub_rc`]'s last words at `q`, from [`bd`]: the zero's load,
/// its store into the link, and the branch back to the first template
/// (paid).
#[verifier::spinoff_prover]
proof fn lemma_stub_rc_tail(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        lctx(is, fs, sh, l),
        l.rec,
        super::btsim::head0_pc() < q,
        q + 3 <= is.len(),
        is[q] == (Insn::LdrBlk { t: 11, k: B_ZERO }),
        is[q + 1] == (Insn::StrBlk { t: 11, k: super::btsim::blink(l) as u32 }),
        is[q + 2] == b_to(q + 2, super::btsim::head0_pc()),
        fs[q] == bd() && fs[q + 1] == bd() && fs[q + 2] == bd(),
        fs[super::btsim::head0_pc()] == hd(),
    ensures
        lok(is, fs, sh, q),
        lok(is, fs, sh, q + 1),
        lok(is, fs, sh, q + 2),
{
    assert((super::btsim::blink(l) as u32) as int == super::btsim::blink(l));
    assert(sh.slo <= super::btsim::blink(l) < sh.shi);
    lemma_br(q + 2, super::btsim::head0_pc());
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 1));
    assert(lok(is, fs, sh, q + 2));
}

/// [`lemma_stub`] for a recursion layout without a skip (BT-link S2):
/// the calls and the heap figure, a call's charge (so the branch back to
/// the first template is paid, JS2), the link's zero, the branch.
#[verifier::spinoff_prover]
proof fn lemma_stub_rc(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, sp: int)
    requires
        lctx(is, fs, sh, l),
        l.skip.len() == 0 && l.rec,
        !l.scs,
        super::btsim::head0_pc() < sp,
        sp + 7 <= is.len(),
        at_code(is, sp, super::btsim::stub_insns(sp, l)),
        at_f(fs, sp, stub_f(l)),
        fs[super::btsim::head0_pc()] == hd(),
    ensures
        forall|x: int| sp <= x < sp + 7 ==> #[trigger] lok(is, fs, sh, x),
{
    let t = super::btsim::stub_insns(sp, l);
    let ft = stub_f(l);
    let nf = Facts { fresh8: false, ..entry_facts() };
    let h = seq![Insn::LdrBlk { t: 8, k: 0 }, Insn::LdrBlk { t: 13, k: 1 }];
    let c = chg_insns(sp + 2, 1);
    let tl = seq![
        Insn::LdrBlk { t: 11, k: B_ZERO },
        Insn::StrBlk { t: 11, k: super::btsim::blink(l) as u32 },
        b_to(sp + 6, super::btsim::head0_pc()),
    ];
    assert((super::btsim::blink(l) as u32) as int == super::btsim::blink(l));
    assert(t =~= h + c + tl);
    lemma_at_code_split(is, sp, h + c, tl);
    lemma_at_code_split(is, sp, h, c);
    let fh = seq![entry_facts(), nf];
    let fc = chg_f(1, hd());
    let fl = same(3, bd());
    assert(ft =~= fh + fc + fl);
    lemma_at_f_split(fs, sp, fh + fc, fl);
    lemma_at_f_split(fs, sp, fh, fc);
    assert forall|j: int| 0 <= j < 2 implies is[sp + j] == h[j] && fs[sp + j] == fh[j] by {
        lemma_at(is, sp, h, j);
    }
    assert forall|j: int| 0 <= j < 3 implies is[sp + 4 + j] == tl[j] && fs[sp + 4 + j] == fl[j] by {
        lemma_at(is, sp + 4, tl, j);
    }
    assert(fs[sp + 2] == hd()) by {
        assert(fs[sp + 2 + 0] == fc[0]);
    }
    assert(fs[sp + 4] == bd());
    lemma_chg(is, fs, sh, l, sp + 2, 1, hd());
    assert(lok(is, fs, sh, sp));
    assert(lok(is, fs, sh, sp + 1));
    lemma_stub_rc_tail(is, fs, sh, l, sp + 4);
    assert forall|x: int| sp <= x < sp + 7 implies #[trigger] lok(is, fs, sh, x) by {
        if x == sp + 2 || x == sp + 3 {
        } else {
            assert(x == sp || x == sp + 1 || x == sp + 4 || x == sp + 5 || x == sp + 6);
        }
    }
}

/// The backtrack routine's facts start with [`hd`] and are its words'.
pub(crate) proof fn lemma_back_f(l: BtLay)
    requires
        0 <= l.ncl,
        1 <= nv(l),
        l.nslots >= 0 && l.nregs >= 0,
    ensures
        back_f(l).len() == back_len(l) == back_insns(l).len(),
        back_len(l) >= 21,
        back_f(l)[0] == hd(),
{
    lemma_back_f_len(l);
    lemma_back_insns_len(l);
}

/// [`back_f`] has [`back_len`] facts, the first [`hd`].
#[verifier::spinoff_prover]
proof fn lemma_back_f_len(l: BtLay)
    requires
        0 <= l.ncl,
        l.nslots >= 0 && l.nregs >= 0,
    ensures
        back_f(l).len() == back_len(l),
        back_len(l) >= 21,
        back_f(l)[0] == hd(),
{
    reveal(back_f);
    assert(stub_f(l).len() == super::btsim::stub_len(l));
    if l.skip.len() > 0 {
        super::btskip::lemma_skip_len(0, l);
    }
    assert(sread_f(l).len() == super::btsim::sread_len(l));
}

/// [`back_insns`] has [`back_len`] words.
#[verifier::spinoff_prover]
proof fn lemma_back_insns_len(l: BtLay)
    requires
        0 <= l.ncl,
        1 <= nv(l),
        l.nslots >= 0 && l.nregs >= 0,
    ensures
        back_insns(l).len() == back_len(l),
{
    reveal(back_insns);
    let n = nv(l);
    super::btrun::lemma_restore_len(0, n);
    super::btrun::lemma_disp_len(l.back + 10 + 2 * n, l);
    super::btscs::lemma_x12_stub_len(super::btsim::stub_pc(l), super::btsim::stub_to(l));
    assert(super::btsim::stub_insns(super::btsim::stub_pc(l), l).len() == super::btsim::stub_len(l));
    if l.skip.len() > 0 {
        super::btskip::lemma_skip_len(super::btsim::next_pc(l) + 10, l);
    }
    assert(start_insns(super::btsim::next_pc(l) + 10 + skip_len(l) + super::btsim::sread_len(l), l).len() == start_len(l));
    assert(super::btsim::sread_insns(super::btsim::next_pc(l) + 10 + skip_len(l), l).len() == super::btsim::sread_len(l));
}

/// The backtrack routine's pop, restore and dispatch at `q`
/// ([`back_insns`]'s words before the next start).
pub(crate) open spec fn pop_insns(q: int, l: BtLay) -> Seq<Insn> {
    let n = nv(l);
    let dq = q + 10 + 2 * n;
    seq![
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 2, Cond::Lo, super::btsim::back_nx(l)),
        Insn::Mov { d: 6, s: 16 },
        Insn::FrLdr { t: 2, k: 1 },
        Insn::CmpX2X1,
        bc(q + 6, Cond::Hi, bail_pc()),
    ] + seq![Insn::FrLdr { t: 13, k: 3 }, Insn::FrLdr { t: 14, k: 2 }] + restore_insns(0, n) + seq![
        Insn::FrLdr { t: 9, k: 0 },
    ] + disp_insns(dq, l) + seq![b_to(dq + disp_len(l), bail_pc())]
}

/// The backtrack routine is its pop and dispatch, then the next start.
proof fn lemma_back_parts(is: Seq<Insn>, fs: Seq<Facts>, l: BtLay)
    requires
        0 <= l.ncl,
        1 <= nv(l),
        l.nslots >= 0 && l.nregs >= 0,
        at_code(is, l.back, back_insns(l)),
        at_f(fs, l.back, back_f(l)),
    ensures
        super::btsim::stub_pc(l) == l.back + 11 + 2 * nv(l) + disp_len(l),
        super::btsim::next_pc(l) == super::btsim::stub_pc(l) + super::btsim::stub_len(l),
        at_code(is, super::btsim::stub_pc(l), super::btsim::stub_insns(super::btsim::stub_pc(l), l)),
        at_f(fs, super::btsim::stub_pc(l), stub_f(l)),
        stub_f(l).len() == super::btsim::stub_len(l),
        pop_insns(l.back, l).len() == 11 + 2 * nv(l) + disp_len(l),
        at_code(is, l.back, pop_insns(l.back, l)),
        at_f(fs, l.back, pop_f() + same(4 + 2 * nv(l) + disp_len(l), bk())),
        at_code(is, super::btsim::next_pc(l), next_insns(super::btsim::next_pc(l), l)),
        at_f(fs, super::btsim::next_pc(l), nx_f() + skip_f(l) + sread_f(l) + same(start_len(l), bd())),
        next_insns(super::btsim::next_pc(l), l).len() == 10 + skip_len(l) + super::btsim::sread_len(l) + start_len(l),
        (nx_f() + skip_f(l) + sread_f(l) + same(start_len(l), bd())).len() == 10 + skip_len(l) + super::btsim::sread_len(l) + start_len(l),
{
    lemma_back_f(l);
    lemma_back_code_parts(is, l);
    lemma_back_f_parts(fs, l);
}

/// [`lemma_back_parts`]'s words: the pop and dispatch, the entry's stub,
/// the next start.
#[verifier::spinoff_prover]
proof fn lemma_back_code_parts(is: Seq<Insn>, l: BtLay)
    requires
        0 <= l.ncl,
        1 <= nv(l),
        l.nslots >= 0 && l.nregs >= 0,
        at_code(is, l.back, back_insns(l)),
    ensures
        super::btsim::stub_pc(l) == l.back + 11 + 2 * nv(l) + disp_len(l),
        super::btsim::next_pc(l) == super::btsim::stub_pc(l) + super::btsim::stub_len(l),
        at_code(is, super::btsim::stub_pc(l), super::btsim::stub_insns(super::btsim::stub_pc(l), l)),
        pop_insns(l.back, l).len() == 11 + 2 * nv(l) + disp_len(l),
        at_code(is, l.back, pop_insns(l.back, l)),
        at_code(is, super::btsim::next_pc(l), next_insns(super::btsim::next_pc(l), l)),
        next_insns(super::btsim::next_pc(l), l).len() == 10 + skip_len(l) + super::btsim::sread_len(l) + start_len(l),
{
    // BT-scs: the stub's words stay folded (its cases are the layout's).
    hide(super::btsim::stub_insns);
    lemma_back_insns_len(l);
    reveal(back_insns);
    super::btscs::lemma_stub_len(super::btsim::stub_pc(l), l);
    let q = l.back;
    let n = nv(l);
    let nq = super::btsim::next_pc(l);
    super::btrun::lemma_restore_len(0, n);
    super::btrun::lemma_disp_len(q + 10 + 2 * n, l);
    let sp = super::btsim::stub_pc(l);
    let stb = super::btsim::stub_insns(sp, l);
    assert(back_insns(l) == pop_insns(q, l) + stb + next_insns(nq, l));
    lemma_at_code_split(is, q, pop_insns(q, l) + stb, next_insns(nq, l));
    lemma_at_code_split(is, q, pop_insns(q, l), stb);
}

/// [`lemma_back_parts`]'s facts: the pop's and dispatch's, the entry's
/// stub's, the next start's.
#[verifier::spinoff_prover]
proof fn lemma_back_f_parts(fs: Seq<Facts>, l: BtLay)
    requires
        0 <= l.ncl,
        l.nslots >= 0 && l.nregs >= 0,
        at_f(fs, l.back, back_f(l)),
    ensures
        at_f(fs, super::btsim::stub_pc(l), stub_f(l)),
        stub_f(l).len() == super::btsim::stub_len(l),
        at_f(fs, l.back, pop_f() + same(4 + 2 * nv(l) + disp_len(l), bk())),
        at_f(fs, super::btsim::next_pc(l), nx_f() + skip_f(l) + sread_f(l) + same(start_len(l), bd())),
        (nx_f() + skip_f(l) + sread_f(l) + same(start_len(l), bd())).len() == 10 + skip_len(l) + super::btsim::sread_len(l) + start_len(l),
{
    lemma_back_f_len(l);
    reveal(back_f);
    let q = l.back;
    let a = pop_f() + same(4 + 2 * nv(l) + disp_len(l), bk());
    let b = nx_f() + skip_f(l) + sread_f(l) + same(start_len(l), bd());
    assert(back_f(l) == a + stub_f(l) + b);
    lemma_at_f_split(fs, q, a + stub_f(l), b);
    lemma_at_f_split(fs, q, a, stub_f(l));
}

/// The backtrack routine's pop, restore and dispatch at `q` are
/// certified.
#[verifier::spinoff_prover]
proof fn lemma_back_pop(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, nq: int)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        nsites(l) <= 1023,
        nq == super::btsim::back_nx(l),
        super::btsim::stub_pc(l) == q + 11 + 2 * nv(l) + disp_len(l) <= nq,
        nq < is.len() && fs[nq] == hd(),
        at_code(is, q, pop_insns(q, l)),
        at_f(fs, q, pop_f() + same(4 + 2 * nv(l) + disp_len(l), bk())),
        forall|z: int| 0 <= z < nsites(l) ==> nq <= #[trigger] l.res[z] < is.len() && fs[l.res[z]] == rs(),
    ensures
        forall|x: int| q <= x < super::btsim::stub_pc(l) ==> #[trigger] lok(is, fs, sh, x),
{
    let n = nv(l);
    let dl = disp_len(l);
    let dq = q + 10 + 2 * n;
    super::btrun::lemma_restore_len(0, n);
    super::btrun::lemma_disp_len(dq, l);
    let p7 = seq![
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 2, Cond::Lo, nq),
        Insn::Mov { d: 6, s: 16 },
        Insn::FrLdr { t: 2, k: 1 },
        Insn::CmpX2X1,
        bc(q + 6, Cond::Hi, bail_pc()),
    ];
    let l2 = seq![Insn::FrLdr { t: 13, k: 3 }, Insn::FrLdr { t: 14, k: 2 }];
    let rst = restore_insns(0, n);
    let s9 = seq![Insn::FrLdr { t: 9, k: 0 }];
    let dsp = disp_insns(dq, l);
    let bb = seq![b_to(dq + dl, bail_pc())];
    assert(pop_insns(q, l) == p7 + l2 + rst + s9 + dsp + bb);
    lemma_at_code_split(is, q, p7 + l2 + rst + s9 + dsp, bb);
    lemma_at_code_split(is, q, p7 + l2 + rst + s9, dsp);
    lemma_at_code_split(is, q, p7 + l2 + rst, s9);
    lemma_at_code_split(is, q, p7 + l2, rst);
    lemma_at_code_split(is, q, p7, l2);
    let fu4 = same(4 + 2 * n + dl, bk());
    lemma_at_f_split(fs, q, pop_f(), fu4);
    lemma_same(fs, q + 7, 4 + 2 * n + dl, bk());
    lemma_pop(is, fs, sh, l, q, nq);
    lemma_ld2(is, fs, sh, l, q + 7);
    lemma_restore(is, fs, sh, l, q + 9, 0);
    lemma_at(is, q + 9 + 2 * n, s9, 0);
    lemma_at(is, dq + dl, bb, 0);
    lemma_site_ld(is, fs, sh, l, q + 9 + 2 * n, dq + dl);
    lemma_disp(is, fs, sh, l, dq);
    assert forall|x: int| q <= x < super::btsim::stub_pc(l) implies #[trigger] lok(is, fs, sh, x) by {
        if x < q + 7 {
        } else if x < q + 9 {
            assert(x == q + 7 || x == q + 8);
        } else if x < q + 9 + 2 * n {
        } else if x == q + 9 + 2 * n {
        } else if x < dq + dl {
        } else {
            assert(x == dq + dl);
        }
    }
}

/// The next start at `nq` ([`next_insns`]) is certified, given [`hd`]
/// at the first head.
#[verifier::spinoff_prover]
proof fn lemma_next_start(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, nq: int)
    requires
        lctx(is, fs, sh, l),
        8 <= nq,
        l.nslots >= 0 && l.nregs >= 0,
        at_code(is, nq, next_insns(nq, l)),
        at_f(fs, nq, nx_f() + skip_f(l) + sread_f(l) + same(start_len(l), bd())),
        next_insns(nq, l).len() == 10 + skip_len(l) + super::btsim::sread_len(l) + start_len(l),
        nq + 10 + skip_len(l) + super::btsim::sread_len(l) + start_len(l) <= is.len(),
        fs[10] == hd(),
    ensures
        forall|x: int| nq <= x < nq + 10 + skip_len(l) + super::btsim::sread_len(l) + start_len(l) ==> #[trigger] lok(is, fs, sh, x),
{
    // The template's and the facts' parts on a prover of their own, and
    // each word's certificate taken whole from its part's lemma (rlimit
    // headroom, #2290).
    hide(lok);
    let rq = nq + 10 + skip_len(l);
    let sq = rq + super::btsim::sread_len(l);
    lemma_next_code(is, fs, sh, l, nq);
    lemma_next_facts(is, fs, sh, l, nq);
    if l.skip.len() > 0 {
        lemma_nx(is, fs, sh, l, nq);
        lemma_skip(is, fs, sh, l, nq + 10);
    } else if super::btsim::sreads(l) {
        lemma_nx(is, fs, sh, l, nq);
        lemma_sread_c(is, fs, sh, l, rq);
    } else {
        lemma_nx(is, fs, sh, l, nq);
    }
    lemma_start(is, fs, sh, l, sq);
    assert forall|x: int| nq <= x < nq + 10 + skip_len(l) + super::btsim::sread_len(l) + start_len(l) implies #[trigger] lok(is, fs, sh, x) by {
        if x < nq + 10 {
        } else if x < rq {
        } else if x < sq {
        } else {
        }
    }
}

/// [`next_insns`]'s first ten words at `q`: [`lemma_nx`]'s template.
spec fn nx_insns(q: int) -> Seq<Insn> {
    seq![
        Insn::LdrBlk { t: 11, k: B_AT },
        Insn::LdrBlk { t: 15, k: B_HI },
        Insn::CmpReg { n: 11, m: 15 },
        bc(q + 3, Cond::Hs, nomatch_pc()),
        Insn::SubsW8 { imm: 1 },
        bc(q + 5, Cond::Lo, bail_pc()),
        Insn::LdrBlk { t: 2, k: B_AT },
        Insn::CmpX2X1,
        bc(q + 8, Cond::Hs, nomatch_pc()),
        Insn::AddX2,
    ]
}

/// [`lemma_next_start`]'s code: the next start's four templates each in
/// place.
#[verifier::spinoff_prover]
proof fn lemma_next_code(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, nq: int)
    requires
        lctx(is, fs, sh, l),
        8 <= nq,
        l.nslots >= 0 && l.nregs >= 0,
        at_code(is, nq, next_insns(nq, l)),
        next_insns(nq, l).len() == 10 + skip_len(l) + super::btsim::sread_len(l) + start_len(l),
        nq + 10 + skip_len(l) + super::btsim::sread_len(l) + start_len(l) <= is.len(),
    ensures
        at_code(is, nq, nx_insns(nq)),
        at_code(is, nq + 10, skip_insns(nq + 10, l)),
        at_code(is, nq + 10 + skip_len(l), super::btsim::sread_insns(nq + 10 + skip_len(l), l)),
        at_code(
            is,
            nq + 10 + skip_len(l) + super::btsim::sread_len(l),
            start_insns(nq + 10 + skip_len(l) + super::btsim::sread_len(l), l),
        ),
        skip_insns(nq + 10, l).len() == skip_len(l),
        super::btsim::sread_insns(nq + 10 + skip_len(l), l).len() == super::btsim::sread_len(l),
{
    let nn = nx_insns(nq);
    assert(nn == seq![
        Insn::LdrBlk { t: 11, k: B_AT },
        Insn::LdrBlk { t: 15, k: B_HI },
        Insn::CmpReg { n: 11, m: 15 },
        bc(nq + 3, Cond::Hs, nomatch_pc()),
        Insn::SubsW8 { imm: 1 },
        bc(nq + 5, Cond::Lo, bail_pc()),
        Insn::LdrBlk { t: 2, k: B_AT },
        Insn::CmpX2X1,
        bc(nq + 8, Cond::Hs, nomatch_pc()),
        Insn::AddX2,
    ]);
    let sk = skip_insns(nq + 10, l);
    let rq = nq + 10 + skip_len(l);
    let sr = super::btsim::sread_insns(rq, l);
    let sq = rq + super::btsim::sread_len(l);
    let st = start_insns(sq, l);
    if l.skip.len() > 0 {
        super::btskip::lemma_skip_len(nq + 10, l);
    }
    assert(sk.len() == skip_len(l));
    assert(sr.len() == super::btsim::sread_len(l));
    assert(next_insns(nq, l) == nn + sk + sr + st);
    lemma_at_code_split(is, nq, nn + sk + sr, st);
    lemma_at_code_split(is, nq, nn + sk, sr);
    lemma_at_code_split(is, nq, nn, sk);
}

/// [`lemma_next_start`]'s facts: the four parts' facts each in place, and
/// the facts at each part's first word its lemma takes.
#[verifier::spinoff_prover]
proof fn lemma_next_facts(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, nq: int)
    requires
        lctx(is, fs, sh, l),
        8 <= nq,
        l.nslots >= 0 && l.nregs >= 0,
        at_f(fs, nq, nx_f() + skip_f(l) + sread_f(l) + same(start_len(l), bd())),
        nq + 10 + skip_len(l) + super::btsim::sread_len(l) + start_len(l) <= is.len(),
    ensures
        at_f(fs, nq, nx_f()),
        at_f(fs, nq + 10, skip_f(l)),
        at_f(fs, nq + 10 + skip_len(l), sread_f(l)),
        at_f(fs, nq + 10 + skip_len(l) + super::btsim::sread_len(l), same(start_len(l), bd())),
        sread_f(l).len() == super::btsim::sread_len(l),
        fs[nq + 10 + skip_len(l) + super::btsim::sread_len(l)] == bd(),
        l.skip.len() > 0 ==> fs[nq + 10] == skip_f(l)[0],
        super::btsim::sreads(l) ==> fs[nq + 10 + skip_len(l)] == sread_f(l)[0],
{
    let rq = nq + 10 + skip_len(l);
    let sq = rq + super::btsim::sread_len(l);
    if l.skip.len() > 0 {
        super::btskip::lemma_skip_len(nq + 10, l);
    }
    assert(sread_f(l).len() == super::btsim::sread_len(l));
    let fst = same(start_len(l), bd());
    lemma_at_f_split(fs, nq, nx_f() + skip_f(l) + sread_f(l), fst);
    lemma_at_f_split(fs, nq, nx_f() + skip_f(l), sread_f(l));
    lemma_at_f_split(fs, nq, nx_f(), skip_f(l));
    assert(fs[sq + 0] == fst[0]);
    if l.skip.len() > 0 {
        assert(fs[nq + 10 + 0] == skip_f(l)[0]);
    } else if super::btsim::sreads(l) {
        assert(fs[rq + 0] == sread_f(l)[0]);
    }
}

/// The next start's read's facts ([`super::btsim::sread_insns`]) from
/// [`bd`]: the start stored, the bound compared and below it, the unit
/// and its class in w9, the bail class's compare. None without it.
pub(crate) open spec fn sread_f(l: BtLay) -> Seq<Facts> {
    if super::btsim::sreads(l) {
        seq![bd(), bd(), fcf(bd()), Facts { lt: true, ..bd() }, fu(bd()), fu(bd()), fu(bd())]
    } else {
        seq![]
    }
}

/// The next start's read at `q` is certified, given [`bd`] past it.
#[verifier::spinoff_prover]
proof fn lemma_sread_c(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        lctx(is, fs, sh, l),
        super::btsim::sreads(l),
        8 <= q,
        at_code(is, q, super::btsim::sread_insns(q, l)),
        at_f(fs, q, sread_f(l)),
        q + 7 < is.len(),
        fs[q + 7] == bd(),
    ensures
        forall|x: int| q <= x < q + 7 ==> #[trigger] lok(is, fs, sh, x),
{
    let t = super::btsim::sread_insns(q, l);
    let f = sread_f(l);
    assert forall|j: int| 0 <= j < 7 implies is[q + j] == #[trigger] t[j] && fs[q + j] == f[j] by {
        lemma_at(is, q, t, j);
    }
    lemma_br(q + 2, q + 7);
    lemma_br(q + 6, super::btsim::b3_pc());
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 1));
    assert(lok(is, fs, sh, q + 2));
    assert(lok(is, fs, sh, q + 3));
    assert(lok(is, fs, sh, q + 4));
    assert(lok(is, fs, sh, q + 5));
    assert(lok(is, fs, sh, q + 6));
    assert forall|x: int| q <= x < q + 7 implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == q || x == q + 1 || x == q + 2 || x == q + 3 || x == q + 4 || x == q + 5 || x == q + 6);
    }
}

/// Two stretches of certified words make one.
proof fn lemma_lok_join(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, a: int, b: int, c: int)
    requires
        a <= b <= c,
        forall|x: int| a <= x < b ==> #[trigger] lok(is, fs, sh, x),
        forall|x: int| b <= x < c ==> #[trigger] lok(is, fs, sh, x),
    ensures
        forall|x: int| a <= x < c ==> #[trigger] lok(is, fs, sh, x),
{
}

/// Where the entry goes holds the entry's facts: the prologue's loads
/// before the first template, or the entry's stub.
proof fn lemma_entry_f(is: Seq<Insn>, fs: Seq<Facts>, l: BtLay)
    requires
        0 <= l.ncl,
        1 <= nv(l),
        l.nslots >= 0 && l.nregs >= 0,
        8 <= l.back,
        l.back + back_len(l) <= is.len(),
        at_code(is, l.back, back_insns(l)),
        at_f(fs, l.back, back_f(l)),
        at_f(fs, 0, pro_f(l)),
    ensures
        sub(fs[super::btsim::entry_pc(l)], entry_facts()),
        0 <= super::btsim::entry_pc(l) < is.len(),
{
    if l.skip.len() > 0 || l.scs || l.rec {
        lemma_back_f(l);
        lemma_back_parts(is, fs, l);
        assert(fs[super::btsim::stub_pc(l) + 0] == stub_f(l)[0]);
    } else {
        assert(fs[0int + 8] == pro_f(l)[8]);
    }
}

/// The entry's stub in the backtrack routine is certified.
#[verifier::spinoff_prover]
proof fn lemma_back_stub(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay)
    requires
        lctx(is, fs, sh, l),
        l.nslots >= 0 && l.nregs >= 0,
        at_code(is, l.back, back_insns(l)),
        at_f(fs, l.back, back_f(l)),
        l.back + back_len(l) <= is.len(),
        fs[10] == hd(),
    ensures
        forall|x: int|
            super::btsim::stub_pc(l) <= x < super::btsim::next_pc(l) ==> #[trigger] lok(is, fs, sh, x),
{
    if l.scs {
        let sp = super::btsim::stub_pc(l);
        let g = sp + super::btscs::x12_stub_len();
        lemma_back_stub_scs(is, fs, l);
        super::btscs::lemma_x12_stub_len(sp, super::btsim::stub_to(l));
        super::btscs::lemma_x12_stub_cert(is, fs, sh, l, sp, super::btsim::stub_to(l));
        super::btscs::lemma_scs_guard_cert(is, fs, sh, l, g);
        assert forall|x: int| sp <= x < super::btsim::next_pc(l) implies #[trigger] lok(is, fs, sh, x) by {
            if x >= g {
            }
        }
    } else if l.skip.len() > 0 || l.rec {
        lemma_back_stub_at(is, fs, l);
        lemma_stub(is, fs, sh, l, super::btsim::stub_pc(l));
    }
}

/// BT-scs: [`lemma_back_stub`]'s premises of
/// `btscs::lemma_x12_stub_cert` but the context: the stub's words and
/// facts at its place, and [`hd`] where it goes (`btsim::stub_to`).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_back_stub_scs(is: Seq<Insn>, fs: Seq<Facts>, l: BtLay)
    requires
        l.scs,
        1 <= l.ncl <= 256,
        8 <= l.back,
        l.nslots >= 0 && l.nregs >= 0,
        at_code(is, l.back, back_insns(l)),
        at_f(fs, l.back, back_f(l)),
        l.back + back_len(l) <= is.len(),
        fs[10] == hd(),
    ensures
        8 <= super::btsim::stub_pc(l),
        super::btsim::stub_pc(l) + super::btscs::x12_stub_len() + 2 == super::btsim::next_pc(l),
        super::btsim::next_pc(l) < is.len(),
        0 <= super::btsim::stub_to(l) < is.len(),
        fs[super::btsim::stub_to(l)] == hd(),
        fs[super::btsim::next_pc(l)] == hd(),
        at_code(is, super::btsim::stub_pc(l), super::btscs::x12_stub_insns(super::btsim::stub_pc(l), super::btsim::stub_to(l))),
        at_f(fs, super::btsim::stub_pc(l), super::btscs::x12_stub_f()),
        at_code(
            is,
            super::btsim::stub_pc(l) + super::btscs::x12_stub_len(),
            super::btscs::scs_guard(super::btsim::stub_pc(l) + super::btscs::x12_stub_len()),
        ),
        at_f(fs, super::btsim::stub_pc(l) + super::btscs::x12_stub_len(), super::btscs::scs_guard_f()),
{
    lemma_back_f(l);
    lemma_back_parts(is, fs, l);
    let nq = super::btsim::next_pc(l);
    let sp = super::btsim::stub_pc(l);
    let to = super::btsim::stub_to(l);
    super::btscs::lemma_x12_stub_len(sp, to);
    lemma_nx_hd(fs, l, nq);
    let a = super::btscs::x12_stub_insns(sp, to);
    let g = super::btscs::scs_guard(sp + super::btscs::x12_stub_len());
    lemma_at_code_split(is, sp, a, g);
    lemma_at_f_split(fs, sp, super::btscs::x12_stub_f(), super::btscs::scs_guard_f());
    if l.skip.len() > 0 {
        super::btskip::lemma_skip_len(nq + 10, l);
        lemma_back_stub_skip(fs, l, nq);
    }
}

/// [`lemma_back_stub`]'s premises of [`lemma_stub`] but the context, on a
/// prover of their own (BT-vars): the stub's words and facts at its
/// place, and the skip's first facts, [`hd`], past it (BT-link S2: with
/// a skip; a recursion layout's stub without one goes to the first
/// template).
#[verifier::spinoff_prover]
proof fn lemma_back_stub_at(is: Seq<Insn>, fs: Seq<Facts>, l: BtLay)
    requires
        l.skip.len() > 0 || l.rec,
        !l.scs,
        1 <= l.ncl <= 256,
        0 <= l.back,
        l.nslots >= 0 && l.nregs >= 0,
        at_code(is, l.back, back_insns(l)),
        at_f(fs, l.back, back_f(l)),
        l.back + back_len(l) <= is.len(),
    ensures
        0 <= super::btsim::stub_pc(l),
        super::btsim::stub_pc(l) + 3 + super::btsim::lz_len(l) <= is.len(),
        0 <= super::btsim::stub_to(l) < is.len(),
        l.skip.len() > 0 ==> super::btsim::stub_pc(l) + 3 + super::btsim::lz_len(l) <= super::btsim::stub_to(l),
        at_code(is, super::btsim::stub_pc(l), super::btsim::stub_insns(super::btsim::stub_pc(l), l)),
        at_f(fs, super::btsim::stub_pc(l), stub_f(l)),
        l.skip.len() > 0 ==> fs[super::btsim::stub_to(l)] == hd(),
{
    lemma_back_f(l);
    lemma_back_parts(is, fs, l);
    let nq = super::btsim::next_pc(l);
    if l.skip.len() > 0 {
        super::btskip::lemma_skip_len(nq + 10, l);
        lemma_back_stub_skip(fs, l, nq);
    }
}

/// [`lemma_back_stub_at`]'s skip: the facts at `nq + 10`, the skip's
/// first.
proof fn lemma_back_stub_skip(fs: Seq<Facts>, l: BtLay, nq: int)
    requires
        l.skip.len() > 0,
        0 <= l.ncl,
        0 <= nq,
        at_f(fs, nq, nx_f() + skip_f(l) + sread_f(l) + same(start_len(l), bd())),
    ensures
        fs[nq + 10] == skip_f(l)[0],
{
    super::btskip::lemma_skip_len(nq + 10, l);
    assert(sread_f(l) =~= Seq::<Facts>::empty());
    assert(nx_f() + skip_f(l) + sread_f(l) + same(start_len(l), bd()) =~= nx_f() + skip_f(l) + same(start_len(l), bd()));
    lemma_at_f_split(fs, nq, nx_f() + skip_f(l), same(start_len(l), bd()));
    lemma_at_f_split(fs, nq, nx_f(), skip_f(l));
    assert(fs[nq + 10 + 0] == skip_f(l)[0]);
}

/// [`lemma_back`]'s pop and dispatch, from `l.back` to the stub.
#[verifier::spinoff_prover]
proof fn lemma_back_head(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay)
    requires
        lctx(is, fs, sh, l),
        8 <= l.back,
        nsites(l) <= 1023,
        l.nslots >= 0 && l.nregs >= 0,
        at_code(is, l.back, back_insns(l)),
        at_f(fs, l.back, back_f(l)),
        forall|z: int| 0 <= z < nsites(l) ==> l.back + back_len(l) <= #[trigger] l.res[z] < is.len() && fs[l.res[z]] == rs(),
    ensures
        forall|x: int| l.back <= x < super::btsim::stub_pc(l) ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_back_parts(is, fs, l);
    let nq = super::btsim::next_pc(l);
    lemma_nx_hd(fs, l, nq);
    lemma_back_end(l);
    // BT-scs: no frame left goes to the next start's guard, with [`hd`].
    super::btscs::lemma_back_nx_hd(fs, l);
    lemma_back_pop(is, fs, sh, l, l.back, super::btsim::back_nx(l));
}

/// The next start's first word has [`hd`].
#[verifier::spinoff_prover]
proof fn lemma_nx_hd(fs: Seq<Facts>, l: BtLay, nq: int)
    requires
        at_f(fs, nq, nx_f() + skip_f(l) + sread_f(l) + same(start_len(l), bd())),
    ensures
        fs[nq] == hd(),
{
    assert(fs[nq + 0] == (nx_f() + skip_f(l) + sread_f(l) + same(start_len(l), bd()))[0]);
}

/// The next start is inside the backtrack routine.
#[verifier::spinoff_prover]
proof fn lemma_back_end(l: BtLay)
    requires
        0 <= l.ncl,
        1 <= nv(l),
        l.nslots >= 0 && l.nregs >= 0,
    ensures
        super::btsim::next_pc(l) < l.back + back_len(l),
{
    lemma_back_f(l);
    reveal(back_insns);
    let n = nv(l);
    super::btrun::lemma_restore_len(0, n);
    super::btrun::lemma_disp_len(l.back + 10 + 2 * n, l);
}

/// [`lemma_back`]'s stub and next start, from the stub to the routine's
/// end.
#[verifier::spinoff_prover]
proof fn lemma_back_tail(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay)
    requires
        lctx(is, fs, sh, l),
        8 <= l.back,
        nsites(l) <= 1023,
        l.nslots >= 0 && l.nregs >= 0,
        at_code(is, l.back, back_insns(l)),
        at_f(fs, l.back, back_f(l)),
        l.back + back_len(l) <= is.len(),
        fs[10] == hd(),
    ensures
        l.back <= super::btsim::stub_pc(l) <= l.back + back_len(l),
        forall|x: int| super::btsim::stub_pc(l) <= x < l.back + back_len(l) ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_back_f(l);
    lemma_back_parts(is, fs, l);
    let nq = super::btsim::next_pc(l);
    lemma_next_start(is, fs, sh, l, nq);
    lemma_back_stub(is, fs, sh, l);
    let sp = super::btsim::stub_pc(l);
    lemma_lok_join(is, fs, sh, sp, nq, l.back + back_len(l));
}

/// The backtrack routine at `l.back` ([`back_insns`]) is certified, given
/// [`rs`] at each site's resume template past it and [`hd`] at the first
/// head.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_back(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay)
    requires
        lctx(is, fs, sh, l),
        8 <= l.back,
        nsites(l) <= 1023,
        l.nslots >= 0 && l.nregs >= 0,
        at_code(is, l.back, back_insns(l)),
        at_f(fs, l.back, back_f(l)),
        forall|z: int| 0 <= z < nsites(l) ==> l.back + back_len(l) <= #[trigger] l.res[z] < is.len() && fs[l.res[z]] == rs(),
        fs[10] == hd(),
    ensures
        back_f(l).len() == back_len(l) == back_insns(l).len(),
        back_f(l)[0] == hd(),
        forall|x: int| l.back <= x < l.back + back_len(l) ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_back_f(l);
    lemma_back_head(is, fs, sh, l);
    lemma_back_tail(is, fs, sh, l);
    lemma_lok_join(is, fs, sh, l.back, super::btsim::stub_pc(l), l.back + back_len(l));
}


// ---- Resume templates ----

/// The facts of the resume template of the site at `k`
/// ([`resume_insns`]) from [`rs`]: a repeat's charges its step, then
/// pushes its frame again from [`bd`].
#[verifier::opaque]
pub(crate) open spec fn res_f(p: Program<u8>, l: BtLay, k: int) -> Seq<Facts> {
    match p.insts@[k] {
        Inst::Split { .. } | Inst::Repeat { .. } => seq![rs()],
        // A `\R` repeat's (BT-R-rep).
        Inst::RepeatOne { .. } if p.insts@[k + 1] is AnyNewline => super::btnlrep::nlrep_res_f(l),
        // A repeat of the view's UTF `\R` (BT-R-rep-utf).
        Inst::RepeatOne { .. } if p.insts@[k + 1] is NlWide => super::btnlu2::nlrepw_res_f(l),
        // A `\X` repeat's (BT-X-rep).
        Inst::RepeatOne { .. } if p.insts@[k + 1] is ExtGrapheme => super::btxgrep::xgrep_res_f(p, l, k),
        // A repeated literal's (BT-rep-lit).
        Inst::RepeatOne { .. } if super::btreplit::rlit_at(p, k) => super::btreplit::rlit_res_f(l, super::btreplit::rlit_lit(p, k).len() as int),
        Inst::RepeatOne { max, mode, .. } => chg_f(1, rs()) + if mode == RepeatMode::Lazy {
            seq![bd()] + ut_f(l.ins[k + 1][0], l.ncl, l.bail, bd()) + res_cnt_f(
                l.ncl,
                l.bail,
                peeks(p.insts@[k + 1], l.bail),
                max != u32::MAX,
            ) + push_f(l, bd()) + seq![rs()]
        } else {
            seq![bd(), fx2f(bd()), Facts { nz: true, ..bd() }, bd(), fx2f(bd())] + push_f(l, bd()) + seq![rs()]
        },
        // A group's mark (BT-group).
        Inst::AtomicStart | Inst::LookStart { .. } => mark_res_f(p, l, k),
        // A verb's frame (BT-verbs).
        // A `(*SKIP:NAME)`'s (BT-skipname).
        Inst::Verb { .. } if crate::vm::spec::skip_named(p, k) is Some => super::btskipn::skipn_res_f(l, k, p),
        Inst::Verb { .. } => verb_res_f(p, l, k),
        // A call's or a return's mark (BT-recurse).
        // BT-link: and the link's store first.
        Inst::Recurse { .. } | Inst::GroupEnd { .. } => chg_f(1, rs()) + seq![bd(), bd(), bd()],
        // A closed marker's frame (BT-napl), the restore site's (BT-scs).
        Inst::LookEnd | Inst::Match => super::btnapl::lres_f(p, l, k),
        _ => seq![],
    }
}

/// A lazy resume's first word at `q`: no counts left, bail.
#[verifier::spinoff_prover]
proof fn lemma_cbx_bail(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        lctx(is, fs, sh, l),
        8 <= q,
        q + 1 < is.len(),
        is[q] == cbx(q, 14, false, bail_pc()),
        fs[q] == bd() && fs[q + 1] == bd(),
    ensures
        lok(is, fs, sh, q),
{
    lemma_br(q, bail_pc());
}

/// A bounded lazy resume's count down at `q`, to `cont` with none left.
#[verifier::spinoff_prover]
proof fn lemma_res_count(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, cont: int)
    requires
        lctx(is, fs, sh, l),
        0 <= q && q + 2 < cont < is.len(),
        is[q] == (Insn::SubImm { d: 14, n: 14, imm: 1 }),
        is[q + 1] == cbx(q + 1, 14, false, cont),
        fs[q] == fs[q + 1] && (fs[q] == ut_out(bd()) || fs[q] == bd()),
        fs[q + 2] == bd() && fs[cont] == rs(),
    ensures
        lok(is, fs, sh, q),
        lok(is, fs, sh, q + 1),
{
    lemma_br(q + 1, cont);
}

/// A greedy resume's give-back at `q`: bail at the floor, else one unit
/// back, then to `cont` at the floor.
#[verifier::spinoff_prover]
proof fn lemma_res_give(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, cont: int)
    requires
        lctx(is, fs, sh, l),
        8 <= q && q + 5 < cont < is.len(),
        at_code(
            is,
            q,
            seq![
                Insn::CmpReg { n: 2, m: 14 },
                bc(q + 1, Cond::Ls, bail_pc()),
                Insn::SubX2 { t: 2 },
                Insn::CmpReg { n: 2, m: 14 },
                bc(q + 4, Cond::Ls, cont),
            ],
        ),
        at_f(fs, q, seq![bd(), fx2f(bd()), Facts { nz: true, ..bd() }, bd(), fx2f(bd())]),
        fs[q + 5] == bd() && fs[cont] == rs(),
    ensures
        forall|x: int| q <= x < q + 5 ==> #[trigger] lok(is, fs, sh, x),
{
    let t = seq![
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 1, Cond::Ls, bail_pc()),
        Insn::SubX2 { t: 2 },
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 4, Cond::Ls, cont),
    ];
    let ft = seq![bd(), fx2f(bd()), Facts { nz: true, ..bd() }, bd(), fx2f(bd())];
    lemma_br(q + 1, bail_pc());
    lemma_br(q + 4, cont);
    assert forall|j: int| 0 <= j < 5 implies is[q + j] == t[j] && fs[q + j] == ft[j] by {
        lemma_at(is, q, t, j);
    }
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 1));
    assert(lok(is, fs, sh, q + 2));
    assert(lok(is, fs, sh, q + 3));
    assert(lok(is, fs, sh, q + 4));
}

/// What a resume template's proof takes of its place: past the backtrack
/// routine, its continuation's head charged, its site.
pub(crate) open spec fn res_pre(fs: Seq<Facts>, l: BtLay, q: int, st: int, nh: int) -> bool {
    &&& l.back < q
    &&& 0 <= st < 0x400
    &&& 0 <= nh < fs.len()
    &&& fs[nh] == hd()
}

/// A lazy resume's facts past its item's unit test (from [`bd`]): with
/// `pk` the peek's, then [`bd`] at the count down; else the test's out
/// facts at it.
pub(crate) open spec fn res_cnt_f(n: int, bb: bool, pk: bool, bounded: bool) -> Seq<Facts> {
    (if pk {
        peek_f(n, bb, bd())
    } else {
        seq![]
    }) + (if bounded {
        if pk {
            seq![bd(), bd()]
        } else {
            seq![ut_out(bd()), ut_out(bd())]
        }
    } else {
        seq![]
    })
}

/// A lazy resume's words past its item's unit test at `q`: with `pk` the
/// peek, then with `bounded` the count down, to `cont` with none left.
pub(crate) open spec fn res_cnt_insns(q: int, n: int, bb: bool, pk: bool, bounded: bool, cont: int) -> Seq<Insn> {
    pk_tail(q, n, bb, pk) + (if bounded {
        seq![Insn::SubImm { d: 14, n: 14, imm: 1 }, cbx(q + pkw(n, bb, pk) + 1, 14, false, cont)]
    } else {
        seq![]
    })
}

/// The resume template of a lazy repeat at `q` is certified.
#[verifier::spinoff_prover]
proof fn lemma_res_lazy(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    q: int,
    ins: Seq<bool>,
    bounded: bool,
    st: int,
    nh: int,
    pk: bool,
)
    requires
        lctx(is, fs, sh, l),
        res_pre(fs, l, q, st, nh),
        ({
            let u = ut_len(ins, l.ncl, l.bail);
            let ln = u + pkw(l.ncl, l.bail, pk);
            let p0 = q + 1 + ln + if bounded { 2int } else { 0int };
            let cont = p0 + push_len(l);
            &&& at_code(is, q, seq![cbx(q, 14, false, bail_pc())] + ut_insns(q + 1, ins, l.ncl, l.bail, l.back)
                + res_cnt_insns(q + 1 + u, l.ncl, l.bail, pk, bounded, cont) + push_insns(p0, st, l) + seq![b_to(cont, nh)])
            &&& at_f(fs, q, seq![bd()] + ut_f(ins, l.ncl, l.bail, bd()) + res_cnt_f(l.ncl, l.bail, pk, bounded) + push_f(l, bd())
                + seq![rs()])
            &&& cont < is.len()
        }),
    ensures
        ({
            let ln = ut_len(ins, l.ncl, l.bail) + pkw(l.ncl, l.bail, pk);
            let cont = q + 1 + ln + (if bounded { 2int } else { 0int }) + push_len(l);
            forall|x: int| q <= x <= cont ==> #[trigger] lok(is, fs, sh, x)
        }),
{
    lemma_res_lazy_a(is, fs, sh, l, q, ins, bounded, st, nh, pk);
    lemma_res_lazy_b(is, fs, sh, l, q, ins, bounded, st, nh, pk);
    let m = q + 1 + ut_len(ins, l.ncl, l.bail) + pkw(l.ncl, l.bail, pk);
    let cont = m + (if bounded { 2int } else { 0int }) + push_len(l);
    assert forall|x: int| q <= x <= cont implies #[trigger] lok(is, fs, sh, x) by {
        if x < m {
        }
    }
}

/// [`lemma_res_lazy`]'s words up to the count down: the counts left
/// tested, the item's unit test and its peek.
#[verifier::spinoff_prover]
proof fn lemma_res_lazy_a(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    q: int,
    ins: Seq<bool>,
    bounded: bool,
    st: int,
    nh: int,
    pk: bool,
)
    requires
        lctx(is, fs, sh, l),
        res_pre(fs, l, q, st, nh),
        ({
            let u = ut_len(ins, l.ncl, l.bail);
            let ln = u + pkw(l.ncl, l.bail, pk);
            let p0 = q + 1 + ln + if bounded { 2int } else { 0int };
            let cont = p0 + push_len(l);
            &&& at_code(is, q, seq![cbx(q, 14, false, bail_pc())] + ut_insns(q + 1, ins, l.ncl, l.bail, l.back)
                + res_cnt_insns(q + 1 + u, l.ncl, l.bail, pk, bounded, cont) + push_insns(p0, st, l) + seq![b_to(cont, nh)])
            &&& at_f(fs, q, seq![bd()] + ut_f(ins, l.ncl, l.bail, bd()) + res_cnt_f(l.ncl, l.bail, pk, bounded) + push_f(l, bd())
                + seq![rs()])
            &&& cont < is.len()
        }),
    ensures
        forall|x: int|
            q <= x < q + 1 + ut_len(ins, l.ncl, l.bail) + pkw(l.ncl, l.bail, pk) ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_res_lazy_code(is, fs, sh, l, q, ins, bounded, st, nh, pk);
    lemma_res_lazy_facts(is, fs, sh, l, q, ins, bounded, st, nh, pk);
    lemma_res_lazy_ok(is, fs, sh, l, q, ins, pk);
}

/// [`lemma_res_lazy_a`]'s words in place: the counts left tested, the
/// item's unit test and with `pk` its peek.
#[verifier::spinoff_prover]
proof fn lemma_res_lazy_code(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    q: int,
    ins: Seq<bool>,
    bounded: bool,
    st: int,
    nh: int,
    pk: bool,
)
    requires
        lctx(is, fs, sh, l),
        res_pre(fs, l, q, st, nh),
        ({
            let u = ut_len(ins, l.ncl, l.bail);
            let ln = u + pkw(l.ncl, l.bail, pk);
            let p0 = q + 1 + ln + if bounded { 2int } else { 0int };
            let cont = p0 + push_len(l);
            &&& at_code(is, q, seq![cbx(q, 14, false, bail_pc())] + ut_insns(q + 1, ins, l.ncl, l.bail, l.back)
                + res_cnt_insns(q + 1 + u, l.ncl, l.bail, pk, bounded, cont) + push_insns(p0, st, l) + seq![b_to(cont, nh)])
            &&& at_f(fs, q, seq![bd()] + ut_f(ins, l.ncl, l.bail, bd()) + res_cnt_f(l.ncl, l.bail, pk, bounded) + push_f(l, bd())
                + seq![rs()])
            &&& cont < is.len()
        }),
    ensures
        q + 1 < is.len(),
        is[q] == cbx(q, 14, false, bail_pc()),
        at_code(is, q + 1, ut_insns(q + 1, ins, l.ncl, l.bail, l.back)),
        ({
            let p = q + 1 + ut_len(ins, l.ncl, l.bail);
            pk ==> at_code(is, p, peek_insns(p, l.ncl, l.bail)) && p + 5 < is.len()
        }),
{
    let n = l.ncl;
    let bb = l.bail;
    let u = ut_len(ins, n, bb);
    let z = pkw(n, bb, pk);
    let ln = u + z;
    let p0 = q + 1 + ln + if bounded {
        2int
    } else {
        0int
    };
    let cont = p0 + push_len(l);
    let a = seq![cbx(q, 14, false, bail_pc())];
    let ui = ut_insns(q + 1, ins, n, bb, l.back);
    let pkc = pk_tail(q + 1 + u, n, bb, pk);
    let b: Seq<Insn> = if bounded {
        seq![Insn::SubImm { d: 14, n: 14, imm: 1 }, cbx(q + 2 + ln, 14, false, cont)]
    } else {
        seq![]
    };
    let pu = push_insns(p0, st, l);
    let c = seq![b_to(cont, nh)];
    super::btrep::lemma_ut_len(q + 1, ins, n, bb, l.back);
    lemma_pk_tail_len(q + 1 + u, n, bb, pk);
    super::btrun::lemma_snap_len(0, nv(l));
    assert(res_cnt_insns(q + 1 + u, n, bb, pk, bounded, cont) == pkc + b);
    assert(a + ui + (pkc + b) + pu + c == a + ui + pkc + b + pu + c);
    lemma_at_code_split(is, q, a + ui + pkc + b + pu, c);
    lemma_at_code_split(is, q, a + ui + pkc + b, pu);
    lemma_at_code_split(is, q, a + ui + pkc, b);
    lemma_at_code_split(is, q, a + ui, pkc);
    lemma_at_code_split(is, q, a, ui);
    lemma_at(is, q, a, 0);
    if pk {
        assert(pkc == peek_insns(q + 1 + u, n, bb));
    }
}

/// [`lemma_res_lazy_a`]'s facts in place: [`bd`] at the counts left
/// tested, the unit test's from it and what follows them, and with `pk`
/// the peek's from [`bd`] and what follows it.
#[verifier::spinoff_prover]
proof fn lemma_res_lazy_facts(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    q: int,
    ins: Seq<bool>,
    bounded: bool,
    st: int,
    nh: int,
    pk: bool,
)
    requires
        lctx(is, fs, sh, l),
        res_pre(fs, l, q, st, nh),
        ({
            let u = ut_len(ins, l.ncl, l.bail);
            let ln = u + pkw(l.ncl, l.bail, pk);
            let p0 = q + 1 + ln + if bounded { 2int } else { 0int };
            let cont = p0 + push_len(l);
            &&& at_code(is, q, seq![cbx(q, 14, false, bail_pc())] + ut_insns(q + 1, ins, l.ncl, l.bail, l.back)
                + res_cnt_insns(q + 1 + u, l.ncl, l.bail, pk, bounded, cont) + push_insns(p0, st, l) + seq![b_to(cont, nh)])
            &&& at_f(fs, q, seq![bd()] + ut_f(ins, l.ncl, l.bail, bd()) + res_cnt_f(l.ncl, l.bail, pk, bounded) + push_f(l, bd())
                + seq![rs()])
            &&& cont < is.len()
        }),
    ensures
        fs[q] == bd() && fs[q + 1] == bd(),
        at_f(fs, q + 1, ut_f(ins, l.ncl, l.bail, bd())),
        ut_pre(fs, q + 1, ut_len(ins, l.ncl, l.bail), l.back, bd()),
        ({
            let p = q + 1 + ut_len(ins, l.ncl, l.bail);
            pk ==> at_f(fs, p, peek_f(l.ncl, l.bail, bd())) && sub(fs[p + 5], bd())
        }),
{
    let n = l.ncl;
    let bb = l.bail;
    let u = ut_len(ins, n, bb);
    let z = pkw(n, bb, pk);
    let ln = u + z;
    let p0 = q + 1 + ln + if bounded {
        2int
    } else {
        0int
    };
    let cont = p0 + push_len(l);
    let fa = seq![bd()];
    let fu_ = ut_f(ins, n, bb, bd());
    let fpk: Seq<Facts> = if pk {
        peek_f(n, bb, bd())
    } else {
        seq![]
    };
    let fb_: Seq<Facts> = if bounded {
        if pk {
            seq![bd(), bd()]
        } else {
            seq![ut_out(bd()), ut_out(bd())]
        }
    } else {
        seq![]
    };
    let fp = push_f(l, bd());
    let fc_ = seq![rs()];
    super::btrep::lemma_ut_len(q + 1, ins, n, bb, l.back);
    lemma_ut_f(ins, n, bb, bd());
    lemma_pk_tail_len(q + 1 + u, n, bb, pk);
    super::btrun::lemma_snap_len(0, nv(l));
    assert(fpk.len() == z);
    assert(res_cnt_f(n, bb, pk, bounded) == fpk + fb_);
    assert(fa + fu_ + (fpk + fb_) + fp + fc_ == fa + fu_ + fpk + fb_ + fp + fc_);
    lemma_at_f_split(fs, q, fa + fu_ + fpk + fb_ + fp, fc_);
    lemma_at_f_split(fs, q, fa + fu_ + fpk + fb_, fp);
    lemma_at_f_split(fs, q, fa + fu_ + fpk, fb_);
    lemma_at_f_split(fs, q, fa + fu_, fpk);
    lemma_at_f_split(fs, q, fa, fu_);
    assert(fs[q + 0] == fa[0]);
    assert(fs[q + 1 + 0] == fu_[0]);
    assert(fs[p0 + 0] == fp[0]);
    assert(fs[cont + 0] == fc_[0]);
    if pk {
        assert(fs[q + 1 + u + 0] == fpk[0]);
    }
}

/// [`lemma_res_lazy_a`] from its pieces in place: the counts left tested,
/// the item's unit test and its peek are each certified.
#[verifier::spinoff_prover]
proof fn lemma_res_lazy_ok(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, ins: Seq<bool>, pk: bool)
    requires
        lctx(is, fs, sh, l),
        8 <= q,
        q + 1 < is.len(),
        is[q] == cbx(q, 14, false, bail_pc()),
        fs[q] == bd() && fs[q + 1] == bd(),
        1 <= l.ncl <= 256,
        at_code(is, q + 1, ut_insns(q + 1, ins, l.ncl, l.bail, l.back)),
        at_f(fs, q + 1, ut_f(ins, l.ncl, l.bail, bd())),
        ut_pre(fs, q + 1, ut_len(ins, l.ncl, l.bail), l.back, bd()),
        ({
            let p = q + 1 + ut_len(ins, l.ncl, l.bail);
            pk ==> at_code(is, p, peek_insns(p, l.ncl, l.bail)) && at_f(fs, p, peek_f(l.ncl, l.bail, bd())) && p + 5
                < is.len() && sub(fs[p + 5], bd())
        }),
    ensures
        forall|x: int|
            q <= x < q + 1 + ut_len(ins, l.ncl, l.bail) + pkw(l.ncl, l.bail, pk) ==> #[trigger] lok(is, fs, sh, x),
{
    let u = ut_len(ins, l.ncl, l.bail);
    lemma_cbx_bail(is, fs, sh, l, q);
    if pk {
        lemma_peek(is, fs, sh, l, q + 1 + u, bd());
    }
    lemma_ut(is, fs, sh, l, q + 1, ins, l.ncl, l.bail, l.back, bd());
    assert forall|x: int| q <= x < q + 1 + u + pkw(l.ncl, l.bail, pk) implies #[trigger] lok(is, fs, sh, x) by {
        if x == q {
        } else if x < q + 1 + u {
        } else {
        }
    }
}

/// [`lemma_res_lazy`]'s words from the count down on: the count, the frame
/// and the branch on.
#[verifier::spinoff_prover]
proof fn lemma_res_lazy_b(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    q: int,
    ins: Seq<bool>,
    bounded: bool,
    st: int,
    nh: int,
    pk: bool,
)
    requires
        lctx(is, fs, sh, l),
        res_pre(fs, l, q, st, nh),
        ({
            let u = ut_len(ins, l.ncl, l.bail);
            let ln = u + pkw(l.ncl, l.bail, pk);
            let p0 = q + 1 + ln + if bounded { 2int } else { 0int };
            let cont = p0 + push_len(l);
            &&& at_code(is, q, seq![cbx(q, 14, false, bail_pc())] + ut_insns(q + 1, ins, l.ncl, l.bail, l.back)
                + res_cnt_insns(q + 1 + u, l.ncl, l.bail, pk, bounded, cont) + push_insns(p0, st, l) + seq![b_to(cont, nh)])
            &&& at_f(fs, q, seq![bd()] + ut_f(ins, l.ncl, l.bail, bd()) + res_cnt_f(l.ncl, l.bail, pk, bounded) + push_f(l, bd())
                + seq![rs()])
            &&& cont < is.len()
        }),
    ensures
        forall|x: int|
            q + 1 + ut_len(ins, l.ncl, l.bail) + pkw(l.ncl, l.bail, pk) <= x <= q + 1 + ut_len(ins, l.ncl, l.bail) + pkw(
                l.ncl,
                l.bail,
                pk,
            ) + (if bounded { 2int } else { 0int }) + push_len(l) ==> #[trigger] lok(is, fs, sh, x),
{
    hide(lok);
    let n = l.ncl;
    let bb = l.bail;
    let u = ut_len(ins, n, bb);
    let z = pkw(n, bb, pk);
    let ln = u + z;
    let p0 = q + 1 + ln + if bounded {
        2int
    } else {
        0int
    };
    let cont = p0 + push_len(l);
    let a = seq![cbx(q, 14, false, bail_pc())];
    let ui = ut_insns(q + 1, ins, n, bb, l.back);
    let pkc = pk_tail(q + 1 + u, n, bb, pk);
    let b: Seq<Insn> = if bounded {
        seq![Insn::SubImm { d: 14, n: 14, imm: 1 }, cbx(q + 2 + ln, 14, false, cont)]
    } else {
        seq![]
    };
    let pu = push_insns(p0, st, l);
    let c = seq![b_to(cont, nh)];
    let fa = seq![bd()];
    let fu_ = ut_f(ins, n, bb, bd());
    let fpk: Seq<Facts> = if pk {
        peek_f(n, bb, bd())
    } else {
        seq![]
    };
    let fb_: Seq<Facts> = if bounded {
        if pk {
            seq![bd(), bd()]
        } else {
            seq![ut_out(bd()), ut_out(bd())]
        }
    } else {
        seq![]
    };
    let fp = push_f(l, bd());
    let fc_ = seq![rs()];
    super::btrep::lemma_ut_len(q + 1, ins, n, bb, l.back);
    lemma_ut_f(ins, n, bb, bd());
    lemma_pk_tail_len(q + 1 + u, n, bb, pk);
    super::btrun::lemma_snap_len(0, nv(l));
    assert(fpk.len() == z);
    assert(res_cnt_insns(q + 1 + u, n, bb, pk, bounded, cont) == pkc + b);
    assert(res_cnt_f(n, bb, pk, bounded) == fpk + fb_);
    assert(a + ui + (pkc + b) + pu + c == a + ui + pkc + b + pu + c);
    assert(fa + fu_ + (fpk + fb_) + fp + fc_ == fa + fu_ + fpk + fb_ + fp + fc_);
    lemma_at_code_split(is, q, a + ui + pkc + b + pu, c);
    lemma_at_code_split(is, q, a + ui + pkc + b, pu);
    lemma_at_code_split(is, q, a + ui + pkc, b);
    lemma_at_code_split(is, q, a + ui, pkc);
    lemma_at_code_split(is, q, a, ui);
    lemma_at_f_split(fs, q, fa + fu_ + fpk + fb_ + fp, fc_);
    lemma_at_f_split(fs, q, fa + fu_ + fpk + fb_, fp);
    lemma_at_f_split(fs, q, fa + fu_ + fpk, fb_);
    lemma_at_f_split(fs, q, fa + fu_, fpk);
    lemma_at_f_split(fs, q, fa, fu_);
    lemma_at(is, q, a, 0);
    assert(fs[q + 0] == fa[0]);
    assert(fs[q + 1 + 0] == fu_[0]);
    assert(fs[p0 + 0] == fp[0]);
    assert(fs[cont + 0] == fc_[0]);
    if bounded {
        lemma_at(is, q + 1 + ln, b, 0);
        lemma_at(is, q + 1 + ln, b, 1);
        assert(fs[q + 1 + ln + 0] == fb_[0] && fs[q + 1 + ln + 1] == fb_[1]);
        lemma_res_count(is, fs, sh, l, q + 1 + ln, cont);
    }
    lemma_push(is, fs, sh, l, p0, st, bd());
    lemma_at(is, cont, c, 0);
    lemma_b_hd(is, fs, sh, l, cont, nh, rs());
    assert forall|x: int| q + 1 + ln <= x <= cont implies #[trigger] lok(is, fs, sh, x) by {
        if x < p0 {
            assert(x == q + 1 + ln || x == q + 2 + ln);
        } else if x < cont {
        } else {
        }
    }
}


/// The resume template of a greedy repeat at `q` is certified.
#[verifier::spinoff_prover]
proof fn lemma_res_greedy(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, st: int, nh: int)
    requires
        lctx(is, fs, sh, l),
        8 <= q,
        res_pre(fs, l, q, st, nh),
        at_code(is, q, seq![
            Insn::CmpReg { n: 2, m: 14 },
            bc(q + 1, Cond::Ls, bail_pc()),
            Insn::SubX2 { t: 2 },
            Insn::CmpReg { n: 2, m: 14 },
            bc(q + 4, Cond::Ls, q + 5 + push_len(l)),
        ] + push_insns(q + 5, st, l) + seq![b_to(q + 5 + push_len(l), nh)]),
        at_f(fs, q, seq![bd(), fx2f(bd()), Facts { nz: true, ..bd() }, bd(), fx2f(bd())] + push_f(l, bd()) + seq![rs()]),
        q + 5 + push_len(l) < is.len(),
    ensures
        forall|x: int| q <= x <= q + 5 + push_len(l) ==> #[trigger] lok(is, fs, sh, x),
{
    let cont = q + 5 + push_len(l);
    let a = seq![
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 1, Cond::Ls, bail_pc()),
        Insn::SubX2 { t: 2 },
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 4, Cond::Ls, cont),
    ];
    let pu = push_insns(q + 5, st, l);
    let c = seq![b_to(cont, nh)];
    let fa = seq![bd(), fx2f(bd()), Facts { nz: true, ..bd() }, bd(), fx2f(bd())];
    let fp = push_f(l, bd());
    let fc_ = seq![rs()];
    super::btrun::lemma_snap_len(0, nv(l));
    lemma_at_code_split(is, q, a + pu, c);
    lemma_at_code_split(is, q, a, pu);
    lemma_at_f_split(fs, q, fa + fp, fc_);
    lemma_at_f_split(fs, q, fa, fp);
    assert(fs[q + 5 + 0] == fp[0]);
    assert(fs[cont + 0] == fc_[0]);
    lemma_res_give(is, fs, sh, l, q, cont);
    lemma_push(is, fs, sh, l, q + 5, st, bd());
    lemma_at(is, cont, c, 0);
    lemma_b_hd(is, fs, sh, l, cont, nh, rs());
    assert forall|x: int| q <= x <= cont implies #[trigger] lok(is, fs, sh, x) by {
        if x < q + 5 {
        } else if x < cont {
        } else {
        }
    }
}

/// What the resume template of the site at `k` takes of the layout: its
/// instruction pushes (a `Split`, or a repeat but a possessive one), and
/// its continuation's head.
proof fn lemma_res_ok(p: Program<u8>, l: BtLay, k: int)
    requires
        inst_ok(p, l, k),
        0 <= k < p.insts@.len(),
        l.site[k] != -1,
    ensures
        p.insts@[k] is Split || (p.insts@[k] is RepeatOne && p.insts@[k]->RepeatOne_mode != RepeatMode::Possessive)
            || p.insts@[k] is AtomicStart || p.insts@[k] is LookStart || p.insts@[k] is Verb || p.insts@[k] is Repeat
            || p.insts@[k] is Recurse || p.insts@[k] is GroupEnd || p.insts@[k] is LookEnd || p.insts@[k] is Match,
        p.insts@[k] matches Inst::Split { second, .. } ==> (second as int) < p.insts@.len(),
        p.insts@[k] matches Inst::Repeat { exit, .. } ==> (exit as int) < p.insts@.len() && k + 1 < p.insts@.len(),
        p.insts@[k] is RepeatOne ==> k + 2 < p.insts@.len(),
        p.insts@[k] matches Inst::LookStart { end, .. } ==> (end as int) + 1 < p.insts@.len() && 0 <= end,
        0 <= l.site[k] < nsites(l),
{
    reveal(inst_ok);
}

/// What a repeat's resume template's proof takes: its place, its
/// instruction, its continuation's head with [`hd`].
pub(crate) open spec fn rres_pre(is: Seq<Insn>, fs: Seq<Facts>, l: BtLay, p: Program<u8>, k: int, q: int) -> bool {
    &&& 0 <= k && k + 2 < p.insts@.len()
    &&& p.insts@[k] is RepeatOne
    &&& 0 <= l.site[k] < 0x400
    &&& l.back < q
    &&& q == l.res[l.site[k]]
    &&& at_code(is, q, resume_insns(p, l, k))
    &&& at_f(fs, q, res_f(p, l, k))
    &&& q + resume_insns(p, l, k).len() <= is.len()
    &&& hd_at(fs, l, k + 2)
}

/// A lazy repeat's resume template and its facts, unfolded.
proof fn lemma_res_rl_eq(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is RepeatOne,
        p.insts@[k]->RepeatOne_mode == RepeatMode::Lazy,
        !(p.insts@[k + 1] is AnyNewline),
        !(p.insts@[k + 1] is NlWide),
        !(p.insts@[k + 1] is ExtGrapheme),
    ensures
        ({
            let q = l.res[l.site[k]];
            let st = l.site[k];
            let max = p.insts@[k]->RepeatOne_max;
            let nh = l.heads[k + 2];
            let ins = l.ins[k + 1][0];
            let n = l.ncl;
            let bb = l.bail;
            let pk = peeks(p.insts@[k + 1], l.bail);
            let u = ut_len(ins, n, bb);
            let ln = u + pkw(n, bb, pk);
            let bounded = max != u32::MAX;
            let p0 = q + 2 + 1 + ln + if bounded { 2int } else { 0int };
            let cont = p0 + push_len(l);
            &&& resume_insns(p, l, k) == chg_insns(q, 1) + (seq![cbx(q + 2, 14, false, bail_pc())] + ut_insns(q + 2 + 1, ins, n, bb, l.back)
                + res_cnt_insns(q + 2 + 1 + u, n, bb, pk, bounded, cont) + push_insns(p0, st, l) + seq![b_to(cont, nh)])
            &&& res_f(p, l, k) == chg_f(1, rs()) + (seq![bd()] + ut_f(ins, n, bb, bd()) + res_cnt_f(n, bb, pk, bounded) + push_f(l, bd())
                + seq![rs()])
        }),
{
    let q = l.res[l.site[k]];
    let ins = l.ins[k + 1][0];
    let n = l.ncl;
    let bb = l.bail;
    let pk = peeks(p.insts@[k + 1], l.bail);
    let u = ut_len(ins, n, bb);
    let ln = u + pkw(n, bb, pk);
    let max = p.insts@[k]->RepeatOne_max;
    let bounded = max != u32::MAX;
    let p0 = q + 2 + 1 + ln + if bounded { 2int } else { 0int };
    let cont = p0 + push_len(l);
    reveal(resume_insns);
    reveal(res_f);
    let a = seq![cbx(q + 2, 14, false, bail_pc())];
    let ui = ut_insns(q + 2 + 1, ins, n, bb, l.back);
    let pkc = pk_tail(q + 2 + 1 + u, n, bb, pk);
    let b: Seq<Insn> = if bounded {
        seq![Insn::SubImm { d: 14, n: 14, imm: 1 }, cbx(q + 2 + 2 + ln, 14, false, cont)]
    } else {
        seq![]
    };
    assert(res_cnt_insns(q + 2 + 1 + u, n, bb, pk, bounded, cont) == pkc + b);
    assert(a + ui + (pkc + b) =~= a + ui + pkc + b);
}

/// A greedy repeat's resume template and its facts, unfolded.
proof fn lemma_res_rg_eq(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is RepeatOne,
        p.insts@[k]->RepeatOne_mode != RepeatMode::Lazy,
        !(p.insts@[k + 1] is AnyNewline),
        !(p.insts@[k + 1] is NlWide),
        !(p.insts@[k + 1] is ExtGrapheme),
        !super::btreplit::rlit_at(p, k),
    ensures
        ({
            let q = l.res[l.site[k]];
            let st = l.site[k];
            let nh = l.heads[k + 2];
            let cont = q + 2 + 5 + push_len(l);
            &&& resume_insns(p, l, k) == chg_insns(q, 1) + (seq![
                Insn::CmpReg { n: 2, m: 14 },
                bc(q + 2 + 1, Cond::Ls, bail_pc()),
                Insn::SubX2 { t: 2 },
                Insn::CmpReg { n: 2, m: 14 },
                bc(q + 2 + 4, Cond::Ls, cont),
            ] + push_insns(q + 2 + 5, st, l) + seq![b_to(cont, nh)])
            &&& res_f(p, l, k) == chg_f(1, rs()) + (seq![bd(), fx2f(bd()), Facts { nz: true, ..bd() }, bd(), fx2f(bd())]
                + push_f(l, bd()) + seq![rs()])
        }),
{
    reveal(resume_insns);
    reveal(res_f);
}

/// The resume template of a lazy repeat at `k`, at `q`, is certified.
#[verifier::spinoff_prover]
proof fn lemma_res_rl(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int)
    requires
        lctx(is, fs, sh, l),
        rres_pre(is, fs, l, p, k, q),
        p.insts@[k]->RepeatOne_mode == RepeatMode::Lazy,
        !(p.insts@[k + 1] is AnyNewline),
        !(p.insts@[k + 1] is NlWide),
        !(p.insts@[k + 1] is ExtGrapheme),
    ensures
        res_f(p, l, k).len() == resume_insns(p, l, k).len() >= 1,
        res_f(p, l, k)[0] == rs(),
        forall|x: int| q <= x < q + resume_insns(p, l, k).len() ==> #[trigger] lok(is, fs, sh, x),
{
    let st = l.site[k];
    let max = p.insts@[k]->RepeatOne_max;
    let nh = l.heads[k + 2];
    let ins = l.ins[k + 1][0];
    let n = l.ncl;
    let bb = l.bail;
    let pk = peeks(p.insts@[k + 1], l.bail);
    let u = ut_len(ins, n, bb);
    let ln = u + pkw(n, bb, pk);
    super::btrun::lemma_snap_len(0, nv(l));
    super::btrep::lemma_ut_len(q + 3, ins, n, bb, l.back);
    lemma_ut_f(ins, n, bb, bd());
    lemma_pk_tail_len(q + 3 + u, n, bb, pk);
    let ch = chg_insns(q, 1);
    let fch = chg_f(1, rs());
    let bounded = max != u32::MAX;
    let p0 = q + 2 + 1 + ln + if bounded {
        2int
    } else {
        0int
    };
    let cont = p0 + push_len(l);
    let rest = seq![cbx(q + 2, 14, false, bail_pc())] + ut_insns(q + 2 + 1, ins, n, bb, l.back) + res_cnt_insns(
        q + 2 + 1 + u,
        n,
        bb,
        pk,
        bounded,
        cont,
    ) + push_insns(p0, st, l) + seq![b_to(cont, nh)];
    let frest = seq![bd()] + ut_f(ins, n, bb, bd()) + res_cnt_f(n, bb, pk, bounded) + push_f(l, bd()) + seq![rs()];
    lemma_res_rl_eq(p, l, k);
    lemma_at_code_split(is, q, ch, rest);
    lemma_at_f_split(fs, q, fch, frest);
    assert(fs[q + 2 + 0] == frest[0]);
    lemma_chg(is, fs, sh, l, q, 1, rs());
    lemma_res_lazy(is, fs, sh, l, q + 2, ins, bounded, st, nh, pk);
    assert forall|x: int| q <= x < q + resume_insns(p, l, k).len() implies #[trigger] lok(is, fs, sh, x) by {
        if x < q + 2 {
        }
    }
}

/// The resume template of a greedy repeat at `k`, at `q`, is certified.
#[verifier::spinoff_prover]
proof fn lemma_res_rg(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int)
    requires
        lctx(is, fs, sh, l),
        rres_pre(is, fs, l, p, k, q),
        p.insts@[k]->RepeatOne_mode != RepeatMode::Lazy,
        !(p.insts@[k + 1] is AnyNewline),
        !(p.insts@[k + 1] is NlWide),
        !(p.insts@[k + 1] is ExtGrapheme),
        !super::btreplit::rlit_at(p, k),
    ensures
        res_f(p, l, k).len() == resume_insns(p, l, k).len() >= 1,
        res_f(p, l, k)[0] == rs(),
        forall|x: int| q <= x < q + resume_insns(p, l, k).len() ==> #[trigger] lok(is, fs, sh, x),
{
    let st = l.site[k];
    let nh = l.heads[k + 2];
    super::btrun::lemma_snap_len(0, nv(l));
    let ch = chg_insns(q, 1);
    let fch = chg_f(1, rs());
    let cont = q + 2 + 5 + push_len(l);
    let rest = seq![
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 2 + 1, Cond::Ls, bail_pc()),
        Insn::SubX2 { t: 2 },
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 2 + 4, Cond::Ls, cont),
    ] + push_insns(q + 2 + 5, st, l) + seq![b_to(cont, nh)];
    let frest = seq![bd(), fx2f(bd()), Facts { nz: true, ..bd() }, bd(), fx2f(bd())] + push_f(l, bd()) + seq![rs()];
    lemma_res_rg_eq(p, l, k);
    lemma_at_code_split(is, q, ch, rest);
    lemma_at_f_split(fs, q, fch, frest);
    assert(fs[q + 2 + 0] == frest[0]);
    lemma_chg(is, fs, sh, l, q, 1, rs());
    lemma_res_greedy(is, fs, sh, l, q + 2, st, nh);
    assert forall|x: int| q <= x < q + resume_insns(p, l, k).len() implies #[trigger] lok(is, fs, sh, x) by {
        if x < q + 2 {
        }
    }
}

/// The resume template of a `Split` at `k`, at `q`, is certified.
#[verifier::spinoff_prover]
proof fn lemma_res_split(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int)
    requires
        lctx(is, fs, sh, l),
        0 <= k < p.insts@.len(),
        p.insts@[k] is Split,
        hd_at(fs, l, p.insts@[k]->Split_second as int),
        l.back < q,
        q == l.res[l.site[k]],
        at_code(is, q, resume_insns(p, l, k)),
        at_f(fs, q, res_f(p, l, k)),
        q + resume_insns(p, l, k).len() <= is.len(),
    ensures
        res_f(p, l, k).len() == resume_insns(p, l, k).len() >= 1,
        res_f(p, l, k)[0] == rs(),
        forall|x: int| q <= x < q + resume_insns(p, l, k).len() ==> #[trigger] lok(is, fs, sh, x),
{
    reveal(resume_insns);
    reveal(res_f);
    let second = p.insts@[k]->Split_second;
    lemma_at(is, q, resume_insns(p, l, k), 0);
    assert(fs[q + 0] == res_f(p, l, k)[0]);
    lemma_b_hd(is, fs, sh, l, q, l.heads[second as int], rs());
}

/// The resume template of a counted group's test at `k`, at `q`, is
/// certified (BT-count): a `b` to its other way's head.
#[verifier::spinoff_prover]
proof fn lemma_res_repeat(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int)
    requires
        lctx(is, fs, sh, l),
        0 <= k < p.insts@.len(),
        p.insts@[k] is Repeat,
        hd_at(fs, l, super::btsim::count_res(p.insts@[k], k)),
        l.back < q,
        q == l.res[l.site[k]],
        at_code(is, q, resume_insns(p, l, k)),
        at_f(fs, q, res_f(p, l, k)),
        q + resume_insns(p, l, k).len() <= is.len(),
    ensures
        res_f(p, l, k).len() == resume_insns(p, l, k).len() >= 1,
        res_f(p, l, k)[0] == rs(),
        forall|x: int| q <= x < q + resume_insns(p, l, k).len() ==> #[trigger] lok(is, fs, sh, x),
{
    reveal(resume_insns);
    reveal(res_f);
    let t = super::btsim::count_res(p.insts@[k], k);
    lemma_at(is, q, resume_insns(p, l, k), 0);
    assert(fs[q + 0] == res_f(p, l, k)[0]);
    lemma_b_hd(is, fs, sh, l, q, l.heads[t], rs());
}

/// The resume template of the site at `k` ([`resume_insns`]) is
/// certified from [`rs`], given [`hd`] at the heads it goes to.
pub(crate) proof fn lemma_res(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int)
    requires
        lctx(is, fs, sh, l),
        sh.bw as int == d0(l) + l.data.len(),
        0 <= k < p.insts@.len(),
        inst_ok(p, l, k),
        l.site[k] != -1,
        nsites(l) <= 1023,
        l.res[l.site[k]] > l.back,
        at_code(is, l.res[l.site[k]], resume_insns(p, l, k)),
        at_f(fs, l.res[l.site[k]], res_f(p, l, k)),
        l.res[l.site[k]] + resume_insns(p, l, k).len() <= is.len(),
        forall|j: int| 0 <= j < p.insts@.len() && goes_to(p.insts@[k], k, j) ==> hd_at(fs, l, j),
        // BT-vlb: a retry's resume goes on at a charged head.
        forall|j: int| 0 <= j < p.insts@.len() && #[trigger] l.chg[j] > 0 ==> hd_at(fs, l, j),
        forall|j: int| 0 <= j < p.insts@.len() ==> 0 <= #[trigger] l.chg[j] && (l.chg[j] == 0 ==> j >= 1 && straight(p.insts@[j - 1])),
    ensures
        res_f(p, l, k).len() == resume_insns(p, l, k).len() >= 1,
        res_f(p, l, k)[0] == rs(),
        forall|x: int| l.res[l.site[k]] <= x < l.res[l.site[k]] + resume_insns(p, l, k).len() ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_res_ok(p, l, k);
    let q = l.res[l.site[k]];
    if p.insts@[k] is Recurse || p.insts@[k] is GroupEnd {
        // A call's or a return's mark (BT-recurse): a charged step back.
        super::btreccert::lemma_rec_lay(p, l, k);
        super::btreccert::lemma_res_rec(is, fs, sh, l, p, k, q);
    } else if p.insts@[k] is LookEnd || p.insts@[k] is Match {
        // A closed marker's frame (BT-napl): a charged step back; the
        // restore site's (BT-scs).
        super::btnapl::lemma_res_closed(is, fs, sh, l, p, k, q);
    } else if p.insts@[k] is Verb {
        lemma_res_verb(is, fs, sh, l, p, k, q);
    } else if p.insts@[k] is AtomicStart || p.insts@[k] is LookStart {
        // A group's mark (BT-group).
        if let Inst::LookStart { end, cond_no, .. } = p.insts@[k] {
            assert(goes_to(p.insts@[k], k, end as int + 1));
            if let Some(tn) = cond_no {
                assert((tn as int) < p.insts@.len()) by {
                    reveal(inst_ok);
                    crate::vm::spec::lemma_look_g_not_c(p, k);
                }
                assert(goes_to(p.insts@[k], k, tn as int));
            }
        }
        lemma_res_mark(is, fs, sh, l, p, k, q);
    } else if p.insts@[k] is Split {
        let second = p.insts@[k]->Split_second;
        assert(goes_to(p.insts@[k], k, second as int));
        assert(hd_at(fs, l, second as int));
        lemma_res_split(is, fs, sh, l, p, k, q);
    } else if p.insts@[k] is Repeat {
        // A counted group's test's choice point (BT-count): its other
        // way, a head it goes to.
        let t = super::btsim::count_res(p.insts@[k], k);
        assert(goes_to(p.insts@[k], k, t));
        assert(hd_at(fs, l, t));
        lemma_res_repeat(is, fs, sh, l, p, k, q);
    } else {
        assert(goes_to(p.insts@[k], k, k + 2));
        assert(hd_at(fs, l, k + 2));
        if p.insts@[k + 1] is AnyNewline {
            // A `\R` repeat (BT-R-rep).
            super::btnlrep::lemma_res_nlrep(is, fs, sh, l, p, k, q);
        } else if p.insts@[k + 1] is NlWide {
            // A repeat of the view's UTF `\R` (BT-R-rep-utf).
            super::btnlu2::lemma_res_nlrepw(is, fs, sh, l, p, k, q);
        } else if p.insts@[k + 1] is ExtGrapheme {
            // A `\X` repeat (BT-X-rep).
            super::btxgrep::lemma_res_xgrep(is, fs, sh, l, p, k, q);
        } else if super::btreplit::rlit_at(p, k) {
            // A repeated literal (BT-rep-lit).
            super::btreplit::lemma_res_rlit(is, fs, sh, l, p, k, q);
        } else if p.insts@[k]->RepeatOne_mode == RepeatMode::Lazy {
            lemma_res_rl(is, fs, sh, l, p, k, q);
        } else {
            // A possessive UTF property repeat has no site (BT-propw).
            if super::btpropwr::pwrep_at(p, k) {
                super::btpropwr::lemma_pwrep_ok_of(p, l, k);
            }
            lemma_res_rg(is, fs, sh, l, p, k, q);
        }
    }
}


// ---- The code's facts ----

/// The facts of instruction `k`'s body ([`body_insns`]) from [`bd`].
#[verifier::opaque]
pub(crate) open spec fn body_f(p: Program<u8>, l: BtLay, k: int) -> Seq<Facts> {
    match p.insts@[k] {
        Inst::Split { .. } | Inst::Jump(_) | Inst::Fail | Inst::Callout(_) => ctl_f(p, l, k),
        Inst::Match => match_f(bd()),
        Inst::SetStart | Inst::Save(_) | Inst::Capture { .. } | Inst::RegSavePos { .. } | Inst::RegSet { .. } => same(
            state_len(p, k),
            bd(),
        ),
        // A `\R` repeat's (BT-R-rep).
        Inst::RepeatOne { mode, .. } if p.insts@[k + 1] is AnyNewline => super::btnlrep::nlrep_f(l, mode, super::btnl::nl_uni(p)),
        // A repeat of the view's UTF `\R` (BT-R-rep-utf).
        Inst::RepeatOne { mode, .. } if p.insts@[k + 1] is NlWide => super::btnlu2::nlrepv_f(l, mode, super::btnl::nl_uni(p)),
        // A `\X` repeat's (BT-X-rep).
        Inst::RepeatOne { mode, .. } if p.insts@[k + 1] is ExtGrapheme => super::btxgrep::xgrep_f(l, mode),
        // A repeated literal's (BT-rep-lit).
        Inst::RepeatOne { mode, .. } if super::btreplit::rlit_at(p, k) => super::btreplit::rlit_f(l, mode, super::btreplit::rlit_lit(p, k)),
        // A possessive UTF property repeat's (BT-propw).
        Inst::RepeatOne { .. } if super::btpropwr::pwrep_at(p, k) => super::btpropwr::pwr_f(l.ins[k + 1][0], l.ncl, super::btpropwr::pwrep_set(p, k)),
        Inst::RepeatOne { mode, .. } => rep_f(l, k, mode, peeks(p.insts@[k + 1], l.bail)),
        Inst::Backref { caseless, .. } => if caseless {
            refi_f(unset_ok(p), l.bail)
        } else {
            ref_f(ref_u(l, unset_ok(p)), l.bail)
        },
        // A duplicate-name reference (BT-reflist), caseless (BT-reflist-i).
        Inst::BackrefList { list, caseless } => if caseless {
            super::btreflisti::reflisti_f(super::btsim::ref_groups(p, list).len() as int, unset_ok(p), l.bail)
        } else {
            reflist_f(super::btsim::ref_groups(p, list).len() as int, ref_u(l, unset_ok(p)), l.bail)
        },
        Inst::Assert(a) => anchor_f(l, a, l.ins[k][0]),
        Inst::WordBoundary { .. } => wb_f(l.ins[k][0], l.ncl, l.bail),
        // A group's end in a layout with a non-atomic lookaround (BT-napl).
        Inst::LookStart { .. } | Inst::LookEnd => if super::btnapl::own_n(p, l, k) {
            super::btnapl::end_f(p, l, k)
        } else {
            look_f(p, l, k)
        },
        Inst::AtomicStart | Inst::AtomicEnd => if super::btnapl::own_n(p, l, k) {
            super::btnapl::end_f(p, l, k)
        } else {
            group_f(p, l, k)
        },
        Inst::Verb { .. } => if crate::vm::spec::accept_at(p, k) {
            accept_f(p, l, k)
        } else {
            verb_f(p, l, k)
        },
        Inst::Cond { cond, .. } => if crate::vm::spec::cond_r_inst(p.insts@[k]) {
            super::btcondr::condr_f(super::btsim::condr_calls(p, cond).len() as int)
        } else {
            same(super::btsim::cond_len(super::btsim::cond_groups(p, cond).len() as int), bd())
        },
        Inst::Repeat { .. } | Inst::NullCheck { .. } => count_f(l, p.insts@[k]),
        Inst::RegIncr { .. } => same(10, bd()),
        // A call and a called group's end (BT-recurse).
        Inst::Recurse { .. } | Inst::GroupEnd { .. } => super::btreccert::rec_f(p, l, k),
        // A lone `\R` (BT-R).
        Inst::AnyNewline => super::btnl::nl_f(super::btnl::nl_uni(p)),
        // A script run's check (BT-sr).
        Inst::ScriptRun { .. } => if l.bail { super::btsru::sru_f() } else { sr_f() },
        // The native view's `LiteralAlt` (BT-wide).
        Inst::LiteralAlt { first, count } => super::btwide::lalt_f(p.literals@, first, count),
        Inst::BackrefWide { .. } => super::btrefw::refw_f(p, k),
        // The native view's `AnyWide` (BT-wany).
        Inst::AnyWide { nl } => super::btwany::wany_n_f(nl, p.newline),
        // The native view's `NlWide` (BT-R-utf).
        Inst::NlWide => super::btnlu::nlw_f(super::btnlu::nlw_uni(p)),
        Inst::PropWide { .. } => super::btpropw::pw_body_f(p, l, k),
        // A lone `\X` (BT-X).
        Inst::ExtGrapheme => super::btxg::xg_f(l.bail),
        Inst::AnyNotNewline if super::btcrlf::crlf_at(p) => super::btcrlf::crlf_f(),
        _ => units_f(l.ins[k], 0, l.ncl, super::btnarrow::ibail(p, l, k)) + pk_f(p.insts@[k], l.ncl, l.bail),
    }
}

/// The facts of a local item's words after its unit tests ([`pk_insns`]).
pub(crate) open spec fn pk_f(inst: Inst, n: int, bb: bool) -> Seq<Facts> {
    if peeks(inst, bb) {
        peek_f(n, bb, bd())
    } else {
        seq![]
    }
}

/// The facts of instruction `k`'s template ([`tmpl`]): a charged head's
/// [`hd`] and its charge, then the body's.
#[verifier::opaque]
pub(crate) open spec fn tmpl_f(p: Program<u8>, l: BtLay, k: int) -> Seq<Facts> {
    chg_f(l.chg[k], hd()) + body_f(p, l, k)
}

/// The facts of the templates `k..`, one after the other.
pub(crate) open spec fn tmpls_f(p: Program<u8>, l: BtLay, k: int) -> Seq<Facts>
    decreases p.insts@.len() - k,
{
    if 0 <= k < p.insts@.len() {
        tmpl_f(p, l, k) + tmpls_f(p, l, k + 1)
    } else {
        seq![]
    }
}

/// The facts of instruction `k`'s resume template, none for no site.
pub(crate) open spec fn res_or(p: Program<u8>, l: BtLay, k: int) -> Seq<Facts> {
    if l.site[k] != -1 {
        res_f(p, l, k)
    } else {
        seq![]
    }
}

/// The facts of the resume templates of instructions `k..`.
pub(crate) open spec fn ress_f(p: Program<u8>, l: BtLay, k: int) -> Seq<Facts>
    decreases p.insts@.len() - k,
{
    if 0 <= k < p.insts@.len() {
        res_or(p, l, k) + ress_f(p, l, k + 1)
    } else {
        seq![]
    }
}

/// The words of instruction `k`'s resume template, none for no site.
pub(crate) open spec fn res_len(p: Program<u8>, l: BtLay, k: int) -> int {
    if l.site[k] != -1 {
        resume_insns(p, l, k).len() as int
    } else {
        0
    }
}

/// Where the resume templates of instructions `k..` start: past the
/// backtrack routine and those before `k`.
pub(crate) open spec fn res_end(p: Program<u8>, l: BtLay, k: int) -> int
    decreases k,
{
    if k <= 0 {
        l.back + back_insns(l).len()
    } else {
        res_end(p, l, k - 1) + res_len(p, l, k - 1)
    }
}

/// The code `is` is exactly the encoder's for `p` with layout `l`: the
/// prologue, each instruction's template in order, the backtrack routine
/// right after the last, then each site's resume template in instruction
/// order, and nothing after the last.
pub(crate) open spec fn bt_exact(is: Seq<Insn>, p: Program<u8>, l: BtLay) -> bool {
    let n = p.insts@.len() as int;
    &&& l.back == l.heads[n - 1] + tmpl(p, l, n - 1).len()
    &&& forall|k: int| 0 <= k < n && l.site[k] != -1 ==> #[trigger] l.res[l.site[k]] == res_end(p, l, k)
    &&& is.len() == res_end(p, l, n)
}

/// The facts certifying the code of `p` with layout `l`
/// (`btcheck::cert_bt`): the prologue's, each template's, the backtrack
/// routine's and each resume template's, in the code's order.
pub(crate) open spec fn bt_facts(is: Seq<Insn>, p: Program<u8>, l: BtLay, sh: Shape) -> Seq<Facts> {
    pro_f(l) + tmpls_f(p, l, 0) + back_f(l) + ress_f(p, l, 0)
}

// ---- Lengths ----

/// A local item's unit tests' facts are its words'.
proof fn lemma_units_len(q: int, sets: Seq<Seq<bool>>, j: int, n: int, bb: bool, fail: int)
    requires
        0 <= j,
        0 <= n,
    ensures
        units_f(sets, j, n, bb).len() == units_insns(q, sets, j, n, bb, fail).len(),
        j < sets.len() ==> units_f(sets, j, n, bb).len() > 0 && units_f(sets, j, n, bb)[0] == bd(),
    decreases sets.len() - j,
{
    if j < sets.len() {
        let ln = ut_len(sets[j], n, bb);
        super::btrep::lemma_ut_len(q, sets[j], n, bb, fail);
        lemma_ut_f(sets[j], n, bb, bd());
        lemma_units_len(q + ln, sets, j + 1, n, bb, fail);
        assert(units_insns(q, sets, j, n, bb, fail) == ut_insns(q, sets[j], n, bb, fail) + units_insns(q + ln, sets, j + 1, n, bb, fail));
        assert(units_f(sets, j, n, bb) == ut_f(sets[j], n, bb, bd()) + units_f(sets, j + 1, n, bb));
    }
}

/// The facts of an anchor's and a word boundary's probes are their words'.
proof fn lemma_probe_f_len(ins: Seq<bool>, n: int, bb: bool)
    requires
        1 <= n <= 256,
    ensures
        pa_f(ins, n, bb).len() == pa_len(ins, n, bb),
        pb_f(ins, n, bb).len() == pb_len(ins, n, bb),
        zed_f(ins, n, bb).len() == zed_len(ins, n, bb),
        wb_f(ins, n, bb).len() == wb_len(ins, n, bb),
        pa_f(ins, n, bb)[0] == bd() && pb_f(ins, n, bb)[0] == bd() && zed_f(ins, n, bb)[0] == bd() && wb_f(ins, n, bb)[0] == bd(),
{
    super::btanchor::lemma_cls_lens(ins, n);
}

/// What a local item is: none of the other kinds.
pub(crate) open spec fn local_inst(inst: Inst) -> bool {
    !(inst is Split || inst is Jump || inst is Fail || inst is Match || inst is SetStart || inst is Save
        || inst is Capture || inst is RegSavePos || inst is RegSet || inst is RepeatOne || inst is Backref
        || inst is BackrefList || inst is Assert || inst is WordBoundary || inst is LookStart || inst is LookEnd || inst is AtomicStart
        || inst is AtomicEnd || inst is Verb || inst is Cond || inst is Repeat || inst is NullCheck || inst is RegIncr
        || inst is Recurse || inst is GroupEnd || inst is AnyNewline || inst is ScriptRun || inst is Callout
        || inst is LiteralAlt || inst is BackrefWide || inst is AnyWide || inst is NlWide || inst is PropWide
        || inst is ExtGrapheme)
}

/// A body's words and facts by its instruction's kind.
pub(crate) proof fn lemma_body_eq(p: Program<u8>, l: BtLay, k: int, q: int)
    ensures
        ({
            let inst = p.insts@[k];
            let bi = body_insns(p, l, k, q);
            let bf = body_f(p, l, k);
            &&& (inst is Split || inst is Jump || inst is Fail || inst is Callout) ==> bi == ctl_insns(p, l, k, q) && bf == ctl_f(p, l, k)
            &&& inst is Match ==> bi == match_insns(q, l) && bf == match_f(bd())
            &&& (inst is SetStart || inst is Save || inst is Capture || inst is RegSavePos || inst is RegSet) ==> bi
                == state_insns(p, l, k, q) && bf == same(state_len(p, k), bd())
            &&& inst is RepeatOne && !(p.insts@[k + 1] is AnyNewline) && !(p.insts@[k + 1] is NlWide)
                && !(p.insts@[k + 1] is ExtGrapheme) && !super::btreplit::rlit_at(p, k)
                && !super::btpropwr::pwrep_at(p, k) ==> bi == rep_insns(q, l, k, inst->RepeatOne_mode, peeks(p.insts@[k + 1], l.bail)) && bf
                == rep_f(l, k, inst->RepeatOne_mode, peeks(p.insts@[k + 1], l.bail))
            &&& inst is Backref && !inst->Backref_caseless ==> bi == ref_insns(q, l, inst->Backref_group as int, unset_ok(p)) && bf == ref_f(
                ref_u(l, unset_ok(p)),
                l.bail,
            )
            &&& inst is Backref && inst->Backref_caseless ==> bi == refi_insns(q, l, inst->Backref_group as int, unset_ok(p)) && bf
                == refi_f(unset_ok(p), l.bail)
            &&& inst is Assert ==> bi == anchor_insns(q, l, inst->Assert_0, l.ins[k][0]) && bf == anchor_f(
                l,
                inst->Assert_0,
                l.ins[k][0],
            )
            &&& inst is WordBoundary ==> bi == wb_insns(q, l, inst->WordBoundary_negated, l.ins[k][0]) && bf == wb_f(
                l.ins[k][0],
                l.ncl,
                l.bail,
            )
            &&& (inst is LookStart || inst is LookEnd) && !super::btnapl::own_n(p, l, k) ==> bi == look_insns(p, l, k, q)
                && bf == look_f(p, l, k)
            &&& (inst is AtomicStart || inst is AtomicEnd) && !super::btnapl::own_n(p, l, k) ==> bi == group_insns(
                p,
                l,
                k,
                q,
            ) && bf == group_f(p, l, k)
            &&& inst is Verb && !crate::vm::spec::accept_at(p, k) ==> bi == verb_insns(p, l, k, q) && bf == verb_f(p, l, k)
            &&& inst is Verb && crate::vm::spec::accept_at(p, k) ==> bi == super::btsim::accept_insns(p, l, k, q) && bf
                == accept_f(p, l, k)
            &&& crate::vm::spec::cond_r_inst(inst) ==> bi == super::btsim::condr_insns(p, l, k, q) && bf
                == super::btcondr::condr_f(super::btsim::condr_calls(p, inst->Cond_cond).len() as int)
            &&& inst is Cond && !crate::vm::spec::cond_r_inst(inst) ==> bi == super::btsim::cond_insns(p, l, k, q) && bf == same(
                super::btsim::cond_len(super::btsim::cond_groups(p, inst->Cond_cond).len() as int),
                bd(),
            )
            &&& (inst is Repeat || inst is NullCheck) ==> bi == super::btsim::count_insns(p, l, k, q) && bf == count_f(l, inst)
            &&& inst is RegIncr ==> bi == super::btsim::incr_insns(p, l, k, q) && bf == same(10, bd())
            &&& (inst is Recurse || inst is GroupEnd) ==> bi == super::btrecurse::rec_insns(p, l, k, q) && bf
                == super::btreccert::rec_f(p, l, k)
            &&& inst is ScriptRun && !l.bail ==> bi == super::btsim::sr_insns(q, l, inst->ScriptRun_reg as int) && bf == sr_f()
            &&& (inst is LookStart || inst is LookEnd) && !look1_part(p, k) && !super::btnapl::own_n(p, l, k) ==> bi
                == group_insns(p, l, k, q) && bf == group_f(p, l, k)
            &&& local_inst(inst) && !super::btcrlf::crlf_inst(p, inst) ==> bi == units_insns(q, l.ins[k], 0, l.ncl, super::btnarrow::ibail(p, l, k), l.back)
                + pk_insns(
                inst,
                q + units_insns(q, l.ins[k], 0, l.ncl, super::btnarrow::ibail(p, l, k), l.back).len(),
                l.ncl,
                l.bail,
            ) && bf == units_f(l.ins[k], 0, l.ncl, super::btnarrow::ibail(p, l, k)) + pk_f(inst, l.ncl, l.bail)
        }),
{
    // BT-napl: its guard is the same term in the template and here.
    hide(super::btnapl::own_n);
    reveal(body_f);
}

/// [`lemma_body_eq`]'s counted group lines alone (BT-count): its caller
/// went past its rlimit share with BT-reflist's arm beside them.
proof fn lemma_body_eq_count(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        p.insts@[k] is Repeat || p.insts@[k] is NullCheck,
    ensures
        body_insns(p, l, k, q) == super::btsim::count_insns(p, l, k, q),
        body_f(p, l, k) == count_f(l, p.insts@[k]),
{
    reveal(body_f);
}

/// [`lemma_body_len`] for a duplicate-name reference (BT-reflist).
proof fn lemma_body_len_reflist(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        p.insts@[k] is BackrefList,
    ensures
        body_f(p, l, k).len() == body_insns(p, l, k, q).len(),
        body_f(p, l, k).len() > 0 && body_f(p, l, k)[0] == bd(),
{
    let gs = super::btsim::ref_groups(p, p.insts@[k]->BackrefList_list);
    lemma_body_eq_reflist(p, l, k, q);
    if p.insts@[k]->BackrefList_caseless {
        // A caseless one (BT-reflist-i).
        super::btreflisti::lemma_reflisti_len(q, l, gs, unset_ok(p));
        let rf = super::btreflisti::reflisti_f(gs.len() as int, unset_ok(p), l.bail);
        assert(rf[0] == bd());
    } else {
        super::btref::lemma_reflist_len(q, l, gs, unset_ok(p));
        let rf = reflist_f(gs.len() as int, ref_u(l, unset_ok(p)), l.bail);
        assert(rf[0] == bd());
    }
}

/// [`lemma_body_eq`] for a duplicate-name reference (BT-reflist), on its
/// own so that the other kinds' callers do not weigh it.
pub(crate) proof fn lemma_body_eq_reflist(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        p.insts@[k] is BackrefList,
    ensures
        ({
            let gs = super::btsim::ref_groups(p, p.insts@[k]->BackrefList_list);
            let ci = p.insts@[k]->BackrefList_caseless;
            &&& !ci ==> body_insns(p, l, k, q) == super::btsim::reflist_insns(q, l, gs, unset_ok(p))
            &&& !ci ==> body_f(p, l, k) == reflist_f(gs.len() as int, ref_u(l, unset_ok(p)), l.bail)
            // A caseless one (BT-reflist-i).
            &&& ci ==> body_insns(p, l, k, q) == super::btreflisti::reflisti_insns(q, l, gs, unset_ok(p))
            &&& ci ==> body_f(p, l, k) == super::btreflisti::reflisti_f(gs.len() as int, unset_ok(p), l.bail)
        }),
{
    reveal(body_f);
}

/// A control item's facts are its words'.
proof fn lemma_ctl_len(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        p.insts@[k] is Split || p.insts@[k] is Jump || p.insts@[k] is Fail || p.insts@[k] is Callout,
        1 <= nv(l),
    ensures
        ctl_f(p, l, k).len() == ctl_insns(p, l, k, q).len(),
        ctl_f(p, l, k).len() > 0 ==> ctl_f(p, l, k)[0] == bd(),
{
    super::btrun::lemma_snap_len(0, nv(l));
    if p.insts@[k] is Split {
        assert(push_insns(q, l.site[k], l).len() == push_len(l));
    }
}

/// A state item's facts are its words'.
proof fn lemma_state_len(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        p.insts@[k] is SetStart || p.insts@[k] is Save || p.insts@[k] is Capture || p.insts@[k] is RegSavePos
            || p.insts@[k] is RegSet,
    ensures
        state_insns(p, l, k, q).len() == state_len(p, k),
{
}

/// A repeat's facts are its words'.
proof fn lemma_rep_len(l: BtLay, k: int, q: int, mode: RepeatMode, pk: bool)
    requires
        1 <= l.ncl <= 256,
        1 <= nv(l),
    ensures
        rep_f(l, k, mode, pk).len() == rep_insns(q, l, k, mode, pk).len(),
        rep_f(l, k, mode, pk)[0] == bd(),
{
    let ins = l.ins[k + 1][0];
    let n = l.ncl;
    let bb = l.bail;
    let u = ut_len(ins, n, bb);
    super::btrun::lemma_snap_len(0, nv(l));
    super::btrep::lemma_ut_len(q + 2, ins, n, bb, l.back);
    super::btrep::lemma_ut_len(q + 3, ins, n, bb, q + 5 + u + pkw(n, bb, pk));
    lemma_pk_tail_len(q + 4 + u, n, bb, pk);
    lemma_pk_tail_len(q + 5 + u, n, bb, pk);
    lemma_ut_f(ins, n, bb, lp());
}

/// An anchor's facts are its words'.
proof fn lemma_anchor_f_len(q: int, l: BtLay, a: Anchor, ins: Seq<bool>)
    requires
        1 <= l.ncl <= 256,
    ensures
        anchor_f(l, a, ins).len() == anchor_insns(q, l, a, ins).len(),
        anchor_f(l, a, ins)[0] == bd(),
{
    lemma_probe_f_len(ins, l.ncl, l.bail);
    super::btanchor::lemma_anchor_len(q, l, ins, a);
}

/// A body's facts are its words', and start with [`bd`].
pub(crate) proof fn lemma_body_len(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        1 <= l.ncl <= 256,
        1 <= nv(l),
    ensures
        body_f(p, l, k).len() == body_insns(p, l, k, q).len(),
        body_f(p, l, k).len() > 0 ==> body_f(p, l, k)[0] == bd() || ((p.insts@[k] is AtomicEnd
            || p.insts@[k] is LookEnd || p.insts@[k] is Verb) && body_f(p, l, k)[0] == hd()),
{
    if p.insts@[k] is BackrefList {
        lemma_body_len_reflist(p, l, k, q);
    } else if p.insts@[k] is AnyNewline {
        super::btnl::lemma_body_nl_eq(p, l, k, q);
    } else if p.insts@[k] is RepeatOne && p.insts@[k + 1] is AnyNewline {
        // A `\R` repeat (BT-R-rep).
        super::btnlrep::lemma_body_nlrep_eq(p, l, k, q);
    } else if p.insts@[k] is RepeatOne && p.insts@[k + 1] is NlWide {
        // A repeat of the view's UTF `\R` (BT-R-rep-utf).
        super::btnlu2::lemma_body_nlrepw_eq(p, l, k, q);
    } else if p.insts@[k] is RepeatOne && p.insts@[k + 1] is ExtGrapheme {
        // A `\X` repeat (BT-X-rep).
        super::btxgrep::lemma_body_xgrep_eq(p, l, k, q);
    } else if p.insts@[k] is RepeatOne && super::btreplit::rlit_at(p, k) {
        // A repeated literal (BT-rep-lit).
        super::btreplit::lemma_body_rlit_eq(p, l, k, q);
    } else if p.insts@[k] is RepeatOne && super::btpropwr::pwrep_at(p, k) {
        // A possessive UTF property repeat (BT-propw).
        super::btpropwr::lemma_body_pwr_eq(p, l, k, q);
    } else if super::btnapl::own_n(p, l, k) {
        // BT-napl.
        super::btnapl::lemma_end_body_f(p, l, k, q);
    } else if p.insts@[k] is LiteralAlt {
        super::btwide::lemma_body_lalt_eq(p, l, k, q);
    } else if p.insts@[k] is BackrefWide {
        super::btrefw::lemma_body_refw_eq(p, l, k, q);
    } else if p.insts@[k] is AnyWide {
        super::btwany::lemma_body_wany_eq(p, l, k, q);
    } else if p.insts@[k] is AnyNotNewline && super::btcrlf::crlf_at(p) {
        super::btcrlf::lemma_body_crlf_eq(p, l, k, q);
    } else if p.insts@[k] is NlWide {
        super::btnlu::lemma_body_nlw_eq(p, l, k, q);
    } else if p.insts@[k] is PropWide {
        super::btpropw::lemma_body_pw_eq(p, l, k, q);
    } else if p.insts@[k] is ScriptRun && l.bail {
        // A script run's check in UTF mode (BT-sr-u).
        super::btsru::lemma_body_sru_eq(p, l, k, q);
    } else if p.insts@[k] is ExtGrapheme {
        super::btxg::lemma_body_xg_eq(p, l, k, q);
    } else {
        lemma_body_len_other(p, l, k, q);
    }
}

/// [`lemma_body_len`] for every kind but a duplicate-name reference's.
#[verifier::spinoff_prover]
proof fn lemma_body_len_other(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        1 <= l.ncl <= 256,
        1 <= nv(l),
        !(p.insts@[k] is BackrefList),
        !(p.insts@[k] is AnyNewline),
        !(p.insts@[k] is RepeatOne && p.insts@[k + 1] is AnyNewline),
        !(p.insts@[k] is RepeatOne && p.insts@[k + 1] is NlWide),
        !(p.insts@[k] is RepeatOne && p.insts@[k + 1] is ExtGrapheme),
        !(p.insts@[k] is RepeatOne && super::btreplit::rlit_at(p, k)),
        !(p.insts@[k] is RepeatOne && super::btpropwr::pwrep_at(p, k)),
        !super::btnapl::own_n(p, l, k),
        !(p.insts@[k] is LiteralAlt),
        !(p.insts@[k] is BackrefWide),
        !(p.insts@[k] is AnyWide),
        !(p.insts@[k] is NlWide),
        !(p.insts@[k] is PropWide),
        !(p.insts@[k] is ScriptRun && l.bail),
        !(p.insts@[k] is ExtGrapheme),
        !super::btcrlf::crlf_inst(p, p.insts@[k]),
    ensures
        body_f(p, l, k).len() == body_insns(p, l, k, q).len(),
        body_f(p, l, k).len() > 0 ==> body_f(p, l, k)[0] == bd() || ((p.insts@[k] is AtomicEnd
            || p.insts@[k] is LookEnd || p.insts@[k] is Verb) && body_f(p, l, k)[0] == hd()),
{
    let inst = p.insts@[k];
    if inst is Split || inst is Jump || inst is Fail || inst is Callout || inst is Match || inst is SetStart || inst is Save
        || inst is Capture || inst is RegSavePos || inst is RegSet {
        lemma_body_len_ctl(p, l, k, q);
    } else if inst is RepeatOne || inst is Backref || inst is Assert || inst is WordBoundary {
        lemma_body_len_subj(p, l, k, q);
    } else if inst is LookStart || inst is LookEnd || inst is Verb {
        lemma_body_len_look(p, l, k, q);
    } else {
        lemma_body_len_rest(p, l, k, q);
    }
}

/// The kinds [`lemma_body_len_ctl`], [`lemma_body_len_subj`] and
/// [`lemma_body_len_look`] take.
spec fn first_kinds(inst: Inst) -> bool {
    inst is Split || inst is Jump || inst is Fail || inst is Callout || inst is Match || inst is SetStart || inst is Save
        || inst is Capture || inst is RegSavePos || inst is RegSet || inst is RepeatOne || inst is Backref || inst is Assert
        || inst is WordBoundary || inst is LookStart || inst is LookEnd || inst is Verb
}

/// [`lemma_body_len_other`] for a control item (a split, jump, fail or
/// callout), `Match`, and an item that writes the state.
#[verifier::spinoff_prover]
proof fn lemma_body_len_ctl(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        1 <= l.ncl <= 256,
        1 <= nv(l),
        p.insts@[k] is Split || p.insts@[k] is Jump || p.insts@[k] is Fail || p.insts@[k] is Callout
            || p.insts@[k] is Match || p.insts@[k] is SetStart || p.insts@[k] is Save || p.insts@[k] is Capture
            || p.insts@[k] is RegSavePos || p.insts@[k] is RegSet,
    ensures
        body_f(p, l, k).len() == body_insns(p, l, k, q).len(),
        body_f(p, l, k).len() > 0 ==> body_f(p, l, k)[0] == bd() || ((p.insts@[k] is AtomicEnd
            || p.insts@[k] is LookEnd || p.insts@[k] is Verb) && body_f(p, l, k)[0] == hd()),
{
    hide(super::btnapl::own_n);
    lemma_body_eq(p, l, k, q);
    let inst = p.insts@[k];
    if inst is Split || inst is Jump || inst is Fail || inst is Callout {
        lemma_ctl_len(p, l, k, q);
    } else if inst is Match {
    } else {
        lemma_state_len(p, l, k, q);
    }
}

/// [`lemma_body_len_other`] for a `RepeatOne`, a backreference, an anchor
/// and a word boundary.
#[verifier::spinoff_prover]
proof fn lemma_body_len_subj(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        1 <= l.ncl <= 256,
        1 <= nv(l),
        p.insts@[k] is RepeatOne || p.insts@[k] is Backref || p.insts@[k] is Assert || p.insts@[k] is WordBoundary,
        !(p.insts@[k] is RepeatOne && p.insts@[k + 1] is AnyNewline),
        !(p.insts@[k] is RepeatOne && p.insts@[k + 1] is NlWide),
        !(p.insts@[k] is RepeatOne && p.insts@[k + 1] is ExtGrapheme),
        !(p.insts@[k] is RepeatOne && super::btreplit::rlit_at(p, k)),
        !(p.insts@[k] is RepeatOne && super::btpropwr::pwrep_at(p, k)),
    ensures
        body_f(p, l, k).len() == body_insns(p, l, k, q).len(),
        body_f(p, l, k).len() > 0 ==> body_f(p, l, k)[0] == bd() || ((p.insts@[k] is AtomicEnd
            || p.insts@[k] is LookEnd || p.insts@[k] is Verb) && body_f(p, l, k)[0] == hd()),
{
    hide(super::btnapl::own_n);
    // BT-propw: the possessive property repeat's guard (headroom).
    hide(super::btpropwr::pwrep_at);
    hide(super::btpropwr::pwrep_body);
    lemma_body_eq(p, l, k, q);
    let inst = p.insts@[k];
    let n = l.ncl;
    let bb = l.bail;
    if inst is RepeatOne {
        lemma_rep_len(l, k, q, inst->RepeatOne_mode, peeks(p.insts@[k + 1], l.bail));
    } else if inst is Backref {
    } else if inst is Assert {
        lemma_anchor_f_len(q, l, inst->Assert_0, l.ins[k][0]);
    } else {
        lemma_probe_f_len(l.ins[k][0], n, bb);
        super::btanchor::lemma_wb_len(q, l, l.ins[k][0], inst->WordBoundary_negated);
    }
}

/// [`lemma_body_len_other`] for a lookaround's start or end and a verb.
#[verifier::spinoff_prover]
proof fn lemma_body_len_look(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        1 <= l.ncl <= 256,
        1 <= nv(l),
        p.insts@[k] is LookStart || p.insts@[k] is LookEnd || p.insts@[k] is Verb,
        !super::btnapl::own_n(p, l, k),
    ensures
        body_f(p, l, k).len() == body_insns(p, l, k, q).len(),
        body_f(p, l, k).len() > 0 ==> body_f(p, l, k)[0] == bd() || ((p.insts@[k] is AtomicEnd
            || p.insts@[k] is LookEnd || p.insts@[k] is Verb) && body_f(p, l, k)[0] == hd()),
{
    hide(super::btnapl::own_n);
    lemma_body_eq(p, l, k, q);
    let inst = p.insts@[k];
    if inst is LookStart || inst is LookEnd {
        lemma_look_f_len(p, l, k, q);
    } else {
        if crate::vm::spec::accept_at(p, k) {
            lemma_accept_f_len(p, l, k, q);
        } else {
            lemma_verb_f(p, l, k, q);
        }
    }
}

/// [`lemma_body_len_other`] for the kinds but the [`first_kinds`].
#[verifier::spinoff_prover]
proof fn lemma_body_len_rest(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        1 <= l.ncl <= 256,
        1 <= nv(l),
        !first_kinds(p.insts@[k]),
        !(p.insts@[k] is BackrefList),
        !(p.insts@[k] is AnyNewline),
        !super::btnapl::own_n(p, l, k),
        !(p.insts@[k] is LiteralAlt),
        !(p.insts@[k] is BackrefWide),
        !(p.insts@[k] is AnyWide),
        !(p.insts@[k] is NlWide),
        !(p.insts@[k] is PropWide),
        !(p.insts@[k] is ScriptRun && l.bail),
        !(p.insts@[k] is ExtGrapheme),
        !super::btcrlf::crlf_inst(p, p.insts@[k]),
    ensures
        body_f(p, l, k).len() == body_insns(p, l, k, q).len(),
        body_f(p, l, k).len() > 0 ==> body_f(p, l, k)[0] == bd() || ((p.insts@[k] is AtomicEnd
            || p.insts@[k] is LookEnd || p.insts@[k] is Verb) && body_f(p, l, k)[0] == hd()),
{
    // BT-napl: its guard read as a term (`btnapl::own_n`).
    hide(super::btnapl::own_n);
    // BT-propw: the possessive property repeat's guard too (headroom).
    hide(super::btpropwr::pwrep_at);
    hide(super::btpropwr::pwrep_body);
    lemma_body_eq(p, l, k, q);
    let inst = p.insts@[k];
    let n = l.ncl;
    let bb = l.bail;
    if inst is AtomicStart || inst is AtomicEnd {
        lemma_group_f_len(p, l, k, q);
    } else if crate::vm::spec::cond_r_inst(inst) {
        super::btsim::lemma_condr_len(p, l, k, q);
        super::btcondr::lemma_condr_f_len(super::btsim::condr_calls(p, inst->cond).len() as int);
    } else if let Inst::Cond { cond, no } = inst {
        let gs = super::btsim::cond_groups(p, cond);
        super::btcond::lemma_clist_len(q, gs, 0, q + super::btsim::cond_len(gs.len() as int), l.heads[no as int]);
    } else if inst is Repeat || inst is NullCheck {
        lemma_count_f_len(p, l, k, q);
    } else if inst is RegIncr {
    } else if inst is Recurse || inst is GroupEnd {
        super::btreccert::lemma_rec_f_len(p, l, k, q);
    } else if inst is ScriptRun {
        super::btsr::lemma_sr_len(q, l, inst->ScriptRun_reg as int);
        assert(sr_f()[0] == bd());
    } else {
        assert(local_inst(inst));
        let ub = super::btnarrow::ibail(p, l, k);
        lemma_units_len(q, l.ins[k], 0, n, ub, l.back);
        let u = units_insns(q, l.ins[k], 0, n, ub, l.back);
        lemma_pk_len(inst, q + u.len(), n, bb);
        let uf = units_f(l.ins[k], 0, n, ub);
        let kf = pk_f(inst, n, bb);
        if uf.len() > 0 {
            assert((uf + kf)[0] == uf[0]);
        } else {
            assert(uf + kf =~= kf);
        }
    }
}

/// A local item's words after its unit tests ([`pk_insns`]) and their facts
/// ([`pk_f`]) are as many, from [`bd`].
proof fn lemma_pk_len(inst: Inst, q: int, n: int, bb: bool)
    requires
        1 <= n <= 256,
    ensures
        pk_f(inst, n, bb).len() == pk_insns(inst, q, n, bb).len(),
        pk_f(inst, n, bb).len() > 0 ==> pk_f(inst, n, bb)[0] == bd(),
{
    if peeks(inst, bb) {
        assert(peek_f(n, bb, bd()).len() == 5);
    }
}

/// A resume template's facts are its words', and start with [`rs`].
pub(crate) proof fn lemma_res_f_len(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        1 <= l.ncl <= 256,
        1 <= nv(l),
    ensures
        res_f(p, l, k).len() == resume_insns(p, l, k).len(),
        res_f(p, l, k).len() > 0 ==> res_f(p, l, k)[0] == rs(),
{
    if p.insts@[k] is RepeatOne && p.insts@[k + 1] is AnyNewline {
        // A `\R` repeat (BT-R-rep).
        super::btnlrep::lemma_res_f_len_nlrep(p, l, k);
        return;
    }
    if p.insts@[k] is RepeatOne && p.insts@[k + 1] is NlWide {
        // A repeat of the view's UTF `\R` (BT-R-rep-utf).
        super::btnlu2::lemma_res_f_len_nlrepw(p, l, k);
        return;
    }
    if p.insts@[k] is RepeatOne && p.insts@[k + 1] is ExtGrapheme {
        // A `\X` repeat (BT-X-rep).
        super::btxgrep::lemma_res_f_len_xgrep(p, l, k);
        return;
    }
    if p.insts@[k] is RepeatOne && super::btreplit::rlit_at(p, k) {
        // A repeated literal (BT-rep-lit).
        super::btreplit::lemma_res_f_len_rlit(p, l, k);
        return;
    }
    // BT-napl, BT-vlb: a `LookEnd`'s site's; BT-scs: the restore site's.
    if p.insts@[k] is LookEnd || p.insts@[k] is Match {
        reveal(resume_insns);
        reveal(res_f);
        super::btnapl::lemma_lres_f_len(p, l, k, l.res[l.site[k]]);
        return;
    }
    // A `(*SKIP:NAME)`'s (BT-skipname).
    if crate::vm::spec::skip_named(p, k) is Some {
        super::btskipn::lemma_skipn_res_f_len(p, l, k);
        return;
    }
    // Headroom (BT-link S2): a repeat's and the rest, each on a prover of
    // its own.
    if p.insts@[k] is RepeatOne {
        lemma_res_f_len_rep(p, l, k);
    } else {
        lemma_res_f_len_other(p, l, k);
    }
}

/// [`lemma_res_f_len`] for a `RepeatOne` neither a `\R` repeat nor a
/// repeated literal.
#[verifier::spinoff_prover]
proof fn lemma_res_f_len_rep(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        1 <= l.ncl <= 256,
        1 <= nv(l),
        p.insts@[k] is RepeatOne,
        !(p.insts@[k + 1] is AnyNewline),
        !(p.insts@[k + 1] is NlWide),
        !(p.insts@[k + 1] is ExtGrapheme),
        !super::btreplit::rlit_at(p, k),
    ensures
        res_f(p, l, k).len() == resume_insns(p, l, k).len(),
        res_f(p, l, k).len() > 0 ==> res_f(p, l, k)[0] == rs(),
{
    reveal(resume_insns);
    reveal(res_f);
    super::btrun::lemma_snap_len(0, nv(l));
    let ins = l.ins[k + 1][0];
    let q = l.res[l.site[k]];
    super::btrep::lemma_ut_len(q + 3, ins, l.ncl, l.bail, l.back);
    lemma_ut_f(ins, l.ncl, l.bail, bd());
    let u = ut_len(ins, l.ncl, l.bail);
    lemma_pk_tail_len(q + 3 + u, l.ncl, l.bail, peeks(p.insts@[k + 1], l.bail));
}

/// [`lemma_res_f_len`] for an instruction neither a `RepeatOne` nor a
/// `LookEnd` nor a `Match`.
#[verifier::spinoff_prover]
proof fn lemma_res_f_len_other(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        1 <= l.ncl <= 256,
        1 <= nv(l),
        !(p.insts@[k] is RepeatOne),
        !(p.insts@[k] is LookEnd),
        !(p.insts@[k] is Match),
        crate::vm::spec::skip_named(p, k) is None,
    ensures
        res_f(p, l, k).len() == resume_insns(p, l, k).len(),
        res_f(p, l, k).len() > 0 ==> res_f(p, l, k)[0] == rs(),
{
    reveal(resume_insns);
    reveal(res_f);
    super::btrun::lemma_snap_len(0, nv(l));
    if p.insts@[k] is Verb {
        let q = l.res[l.site[k]];
        assert(verb_res_insns(p, l, k, q).len() == verb_res_f(p, l, k).len());
    }
    if p.insts@[k] is AtomicStart || p.insts@[k] is LookStart {
        let q = l.res[l.site[k]];
        assert(mark_res_insns(p, l, k, q).len() == mark_res_f(p, l, k).len());
    }
}

/// A template's facts are its words'; a charged head has [`hd`], an
/// uncharged one with a body [`bd`].
pub(crate) proof fn lemma_tmpl_f(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        1 <= l.ncl <= 256,
        1 <= nv(l),
        0 <= l.chg[k],
    ensures
        tmpl_f(p, l, k).len() == tmpl(p, l, k).len(),
        l.chg[k] > 0 ==> tmpl_f(p, l, k).len() >= 2 && tmpl_f(p, l, k)[0] == hd(),
        l.chg[k] == 0 && tmpl_f(p, l, k).len() > 0 ==> tmpl_f(p, l, k)[0] == bd() || ((p.insts@[k] is AtomicEnd
            || p.insts@[k] is LookEnd || p.insts@[k] is Verb) && tmpl_f(p, l, k)[0] == hd()),
{
    reveal(tmpl);
    reveal(tmpl_f);
    let h = l.heads[k];
    lemma_body_len(p, l, k, h + chg_len(l.chg[k]));
}


// ---- Each template ----

/// What a body's proof takes of the code around it: the layout's facts,
/// the body's words and facts at `q`, and the facts at its end `e` (a
/// charged head's but after an item that goes on inside its block), at
/// the heads it goes to, and at the head after a repeat's continuation.
pub(crate) open spec fn body_pre(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int, e: int) -> bool {
    &&& lctx(is, fs, sh, l)
    &&& 0 <= k < p.insts@.len()
    &&& inst_ok(p, l, k)
    &&& l.nslots == 2 * (p.captures + 1) && l.nregs == p.regs as int
    &&& sh.bw as int == d0(l) + l.data.len()
    &&& nsites(l) <= 1023
    &&& 8 <= q
    &&& at_code(is, q, body_insns(p, l, k, q))
    &&& at_f(fs, q, body_f(p, l, k))
    &&& e == q + body_insns(p, l, k, q).len()
    &&& e <= l.back
    &&& sub(fs[e], bd())
    &&& !straight(p.insts@[k]) ==> fs[e] == hd()
    &&& forall|j: int| 0 <= j < p.insts@.len() && goes_to(p.insts@[k], k, j) ==> hd_at(fs, l, j)
    &&& p.insts@[k] is RepeatOne ==> e <= l.heads[k + 2]
    &&& p.insts@[k] is LookStart && look1_at(p, k) ==> e <= l.heads[k + 3]
    &&& condr_fwd(p, l, k, e)
}

/// BT-cond-R: a recursion condition's repush loop's exit to its "no"
/// branch goes forward. Opaque, so that the other bodies' proofs, which
/// unfold [`body_pre`], do not weigh it (`btreccert::lemma_body_end` rose
/// toward its rlimit share with it open).
#[verifier::opaque]
pub(crate) open spec fn condr_fwd(p: Program<u8>, l: BtLay, k: int, e: int) -> bool {
    crate::vm::spec::cond_r_inst(p.insts@[k]) ==> e <= l.heads[p.insts@[k]->no as int]
}

/// BT-lbu-c: a lookbehind group's start's exit past its `LookEnd` goes
/// forward, past the wide guard (`btlookn::lemma_wguard_cert` asks it).
/// Opaque, as [`condr_fwd`] is, and not a [`body_pre`] conjunct but a
/// premise of [`lemma_body`] and the group starts' proofs beside it: as a
/// conjunct it took `btreccert::lemma_body_end` past its rlimit headroom.
#[verifier::opaque]
pub(crate) open spec fn gno_fwd(p: Program<u8>, l: BtLay, k: int, e: int) -> bool {
    match p.insts@[k] {
        Inst::LookStart { end, .. } => k < end as int && (end as int) + 1 < p.insts@.len() ==> e <= l.heads[end as int + 1],
        _ => true,
    }
}

/// The heads are laid out in order: `heads[a] <= heads[b]` for `a <= b`.
proof fn lemma_heads_mono(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, a: int, b: int)
    requires
        tctx(is, fs, sh, l, p),
        0 <= a <= b < p.insts@.len(),
    ensures
        l.heads[a] <= l.heads[b],
    decreases b - a,
{
    if a < b {
        lemma_heads_mono(is, fs, sh, l, p, a + 1, b);
        assert(l.heads[a + 1] == l.heads[a] + tmpl(p, l, a).len());
    }
}

/// What a backreference takes of [`inst_ok`]: its group's slots.
proof fn lemma_ref_ok(p: Program<u8>, l: BtLay, k: int)
    requires
        inst_ok(p, l, k),
        0 <= k < p.insts@.len(),
        p.insts@[k] is Backref,
    ensures
        p.insts@[k]->Backref_group <= p.captures,
{
    reveal(inst_ok);
}

/// A repeat's body at `q` is certified.
#[verifier::spinoff_prover]
proof fn lemma_body_rep(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int, e: int)
    requires
        body_pre(is, fs, sh, l, p, k, q, e),
        p.insts@[k] is RepeatOne,
        !(p.insts@[k + 1] is AnyNewline),
        !(p.insts@[k + 1] is NlWide),
        !(p.insts@[k + 1] is ExtGrapheme),
        !super::btreplit::rlit_at(p, k),
        !super::btpropwr::pwrep_at(p, k),
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_body_eq(p, l, k, q);
    lemma_rep_ok(p, l, k);
    let mode = p.insts@[k]->RepeatOne_mode;
    assert(goes_to(p.insts@[k], k, k + 2));
    assert(hd_at(fs, l, k + 2));
    let nh = l.heads[k + 2];
    if mode == RepeatMode::Lazy {
        lemma_rep_lazy(is, fs, sh, l, k, q, l.site[k], nh, peeks(p.insts@[k + 1], l.bail));
    } else {
        let st = if mode == RepeatMode::Greedy {
            l.site[k]
        } else {
            0
        };
        lemma_rep_greedy(is, fs, sh, l, k, q, mode, st, nh, peeks(p.insts@[k + 1], l.bail));
    }
}

/// A backreference's body at `q` is certified ([`lemma_body_look`]'s
/// backreference case, apart for its rlimit headroom since #1440's longer
/// caseless loop).
#[verifier::spinoff_prover]
proof fn lemma_body_backref(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int, e: int)
    requires
        body_pre(is, fs, sh, l, p, k, q, e),
        p.insts@[k] is Backref,
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    let inst = p.insts@[k];
    lemma_ref_ok(p, l, k);
    if inst->Backref_caseless {
        lemma_body_refi(is, fs, sh, l, p, k, q, e);
    } else {
        lemma_body_eq_ref(p, l, k, q);
        lemma_ref(is, fs, sh, l, q, inst->Backref_group as int, unset_ok(p));
    }
}

/// [`lemma_body_backref`]'s caseless case, on its own for rlimit headroom.
#[verifier::spinoff_prover]
proof fn lemma_body_refi(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int, e: int)
    requires
        body_pre(is, fs, sh, l, p, k, q, e),
        p.insts@[k] is Backref,
        p.insts@[k]->Backref_caseless,
        p.insts@[k]->Backref_group <= p.captures,
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_body_eq_ref(p, l, k, q);
    lemma_refi(is, fs, sh, l, q, p.insts@[k]->Backref_group as int, unset_ok(p));
}

/// A duplicate-name reference's body at `q` is certified (BT-reflist).
#[verifier::spinoff_prover]
proof fn lemma_body_reflist(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int, e: int)
    requires
        body_pre(is, fs, sh, l, p, k, q, e),
        p.insts@[k] is BackrefList,
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    let list = p.insts@[k]->BackrefList_list;
    let gs = super::btsim::ref_groups(p, list);
    assert(super::btsim::reflist_ok(p, list)) by {
        reveal(inst_ok);
    }
    lemma_body_eq_reflist(p, l, k, q);
    assert(forall|j: int| 0 <= j < gs.len() ==> V0 + 2 * (#[trigger] gs[j]) + 1 < sh.bw);
    if p.insts@[k]->BackrefList_caseless {
        // A caseless one (BT-reflist-i).
        super::btreflisti::lemma_reflisti_len(q, l, gs, unset_ok(p));
        super::btreflisti::lemma_reflisti_cert(is, fs, sh, l, q, gs, unset_ok(p));
    } else {
        super::btref::lemma_reflist_len(q, l, gs, unset_ok(p));
        lemma_reflist_cert(is, fs, sh, l, q, gs, unset_ok(p));
    }
}

/// [`lemma_body_eq`]'s backreference lines alone.
proof fn lemma_body_eq_ref(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        p.insts@[k] is Backref,
    ensures
        ({
            let inst = p.insts@[k];
            let bi = body_insns(p, l, k, q);
            let bf = body_f(p, l, k);
            &&& !inst->Backref_caseless ==> bi == ref_insns(q, l, inst->Backref_group as int, unset_ok(p)) && bf
                == ref_f(ref_u(l, unset_ok(p)), l.bail)
            &&& inst->Backref_caseless ==> bi == refi_insns(q, l, inst->Backref_group as int, unset_ok(p)) && bf
                == refi_f(unset_ok(p), l.bail)
        }),
{
    lemma_body_eq(p, l, k, q);
}

/// A backreference's, an anchor's or a word boundary's body at `q` is
/// certified.
#[verifier::spinoff_prover]
proof fn lemma_body_look(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int, e: int)
    requires
        body_pre(is, fs, sh, l, p, k, q, e),
        p.insts@[k] is Backref || p.insts@[k] is Assert || p.insts@[k] is WordBoundary,
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    let inst = p.insts@[k];
    if inst is Backref {
        lemma_body_backref(is, fs, sh, l, p, k, q, e);
        return;
    }
    lemma_body_eq(p, l, k, q);
    if inst is Assert {
        super::btanchor::lemma_anchor_len(q, l, l.ins[k][0], inst->Assert_0);
        lemma_anchor(is, fs, sh, l, q, inst->Assert_0, l.ins[k][0]);
    } else {
        super::btanchor::lemma_wb_len(q, l, l.ins[k][0], inst->WordBoundary_negated);
        lemma_wb(is, fs, sh, l, q, inst->WordBoundary_negated, l.ins[k][0]);
    }
}

/// A control, match, state or local item's body at `q` is certified.
#[verifier::spinoff_prover]
proof fn lemma_body_plain(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int, e: int)
    requires
        body_pre(is, fs, sh, l, p, k, q, e),
        !(p.insts@[k] is RepeatOne || p.insts@[k] is Backref || p.insts@[k] is BackrefList || p.insts@[k] is Assert
            || p.insts@[k] is WordBoundary || p.insts@[k] is LookStart || p.insts@[k] is LookEnd || p.insts@[k] is AtomicStart
            || p.insts@[k] is AtomicEnd || p.insts@[k] is Verb || p.insts@[k] is Cond || p.insts@[k] is Repeat
            || p.insts@[k] is NullCheck || p.insts@[k] is RegIncr || p.insts@[k] is Recurse || p.insts@[k] is GroupEnd
            || p.insts@[k] is AnyNewline || p.insts@[k] is ScriptRun || p.insts@[k] is LiteralAlt || p.insts@[k] is BackrefWide
            || p.insts@[k] is AnyWide || p.insts@[k] is NlWide || p.insts@[k] is PropWide
            || p.insts@[k] is ExtGrapheme),
        !super::btcrlf::crlf_inst(p, p.insts@[k]),
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_body_eq(p, l, k, q);
    let inst = p.insts@[k];
    if inst is Split || inst is Jump || inst is Fail || inst is Callout {
        lemma_ctl(is, fs, sh, l, p, k, q);
    } else if inst is Match {
        lemma_match(is, fs, sh, l, q);
    } else if inst is SetStart || inst is Save || inst is Capture || inst is RegSavePos || inst is RegSet {
        lemma_state(is, fs, sh, l, p, k, q);
    } else {
        assert(local_inst(inst));
        let n = l.ncl;
        let bb = l.bail;
        // A narrow item's tests have no bail compare (BT-narrow).
        let ub = super::btnarrow::ibail(p, l, k);
        let u = units_insns(q, l.ins[k], 0, n, ub, l.back);
        let pk = pk_insns(inst, q + u.len(), n, bb);
        lemma_units_len(q, l.ins[k], 0, n, ub, l.back);
        lemma_pk_len(inst, q + u.len(), n, bb);
        lemma_at_code_split(is, q, u, pk);
        lemma_at_f_split(fs, q, units_f(l.ins[k], 0, n, ub), pk_f(inst, n, bb));
        if peeks(inst, bb) {
            // The peek's facts start with `bd`, the facts after the unit
            // tests; it ends at the body's end.
            assert(fs[q + u.len() + 0] == peek_f(n, bb, bd())[0]);
            lemma_units(is, fs, sh, l, q, l.ins[k], 0, ub, l.back);
            assert(q + u.len() + 5 == e);
            assert(pk == peek_insns(q + u.len(), n, bb));
            lemma_peek(is, fs, sh, l, q + u.len(), bd());
        } else {
            assert(u + pk =~= u);
            lemma_units(is, fs, sh, l, q, l.ins[k], 0, ub, l.back);
        }
    }
}

/// Instruction `k`'s body at `q` is certified.
proof fn lemma_body(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int, e: int)
    requires
        body_pre(is, fs, sh, l, p, k, q, e),
        // BT-lbu-c: beside `body_pre`, for the group starts' proofs only
        // (in `body_pre` it took `btreccert::lemma_body_end` past its
        // rlimit headroom).
        gno_fwd(p, l, k, e),
        k + 1 < p.insts@.len() ==> l.heads[k + 1] == e,
        forall|j: int| 0 <= j && j + 1 < p.insts@.len() && #[trigger] p.insts@[j] is Recurse ==> hd_at(fs, l, j + 1),
        // Every charged head (BT-accept-rec: an `(*ACCEPT)` goes to its
        // call's group's end).
        forall|j: int| 0 <= j < p.insts@.len() && #[trigger] l.chg[j] > 0 ==> hd_at(fs, l, j),
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] inst_ok(p, l, j),
        // Every head a branch goes to (BT-look-cond: an assertion
        // condition's `LookEnd` goes to its `LookStart`'s "no" branch).
        forall|j: int, t: int|
            0 <= j < p.insts@.len() && 0 <= t < p.insts@.len() && #[trigger] goes_to(p.insts@[j], j, t) ==> hd_at(fs, l, t),
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    let inst = p.insts@[k];
    if inst is Recurse || inst is GroupEnd {
        super::btreccert::lemma_body_rec(is, fs, sh, l, p, k, q, e);
    } else if inst is RepeatOne && p.insts@[k + 1] is AnyNewline {
        // A `\R` repeat (BT-R-rep).
        super::btnlrep::lemma_body_nlrep_cert(is, fs, sh, l, p, k, q, e);
    } else if inst is RepeatOne && p.insts@[k + 1] is NlWide {
        // A repeat of the view's UTF `\R` (BT-R-rep-utf).
        super::btnlu2::lemma_body_nlrepw_cert(is, fs, sh, l, p, k, q, e);
    } else if inst is RepeatOne && p.insts@[k + 1] is ExtGrapheme {
        // A `\X` repeat (BT-X-rep).
        super::btxgrep::lemma_body_xgrep_cert(is, fs, sh, l, p, k, q, e);
    } else if inst is RepeatOne && super::btreplit::rlit_at(p, k) {
        // A repeated literal (BT-rep-lit).
        super::btreplit::lemma_body_rlit_cert(is, fs, sh, l, p, k, q, e);
    } else if inst is RepeatOne && super::btpropwr::pwrep_at(p, k) {
        // A possessive UTF property repeat (BT-propw).
        super::btpropwr::lemma_body_pwr_cert(is, fs, sh, l, p, k, q, e);
    } else if inst is RepeatOne {
        lemma_body_rep(is, fs, sh, l, p, k, q, e);
    } else if inst is Backref || inst is Assert || inst is WordBoundary {
        lemma_body_look(is, fs, sh, l, p, k, q, e);
    } else if inst is AnyNewline {
        super::btnl::lemma_body_nl_cert(is, fs, sh, l, p, k, q, e);
    } else if inst is LiteralAlt {
        super::btwide::lemma_body_lalt_cert(is, fs, sh, l, p, k, q, e);
    } else if inst is BackrefWide {
        super::btrefw::lemma_body_refw_cert(is, fs, sh, l, p, k, q, e);
    } else if inst is AnyWide {
        super::btwany::lemma_body_wany_cert(is, fs, sh, l, p, k, q, e);
    } else if inst is AnyNotNewline && super::btcrlf::crlf_at(p) {
        super::btcrlf::lemma_body_crlf_cert(is, fs, sh, l, p, k, q, e);
    } else if inst is NlWide {
        super::btnlu::lemma_body_nlw_cert(is, fs, sh, l, p, k, q, e);
    } else if inst is PropWide {
        super::btpropw::lemma_body_pw_cert(is, fs, sh, l, p, k, q, e);
    } else if inst is ExtGrapheme {
        super::btxg::lemma_body_xg_cert(is, fs, sh, l, p, k, q, e);
    } else if inst is BackrefList {
        lemma_body_reflist(is, fs, sh, l, p, k, q, e);
    } else if (inst is LookStart || inst is LookEnd) && look1_part(p, k) {
        lemma_body_look1(is, fs, sh, l, p, k, q, e);
    } else if inst is Verb {
        if crate::vm::spec::accept_at(p, k) {
            lemma_body_accept(is, fs, sh, l, p, k, q, e);
        } else {
            lemma_body_verb(is, fs, sh, l, p, k, q, e);
        }
    } else if inst is Cond {
        lemma_body_cond(is, fs, sh, l, p, k, q, e);
    } else if inst is Repeat || inst is NullCheck {
        lemma_body_count(is, fs, sh, l, p, k, q, e);
    } else if inst is RegIncr {
        lemma_body_incr(is, fs, sh, l, p, k, q, e);
    } else if inst is ScriptRun && l.bail {
        super::btsru::lemma_body_sru_cert(is, fs, sh, l, p, k, q, e);
    } else if inst is ScriptRun {
        lemma_body_sr(is, fs, sh, l, p, k, q, e);
    } else if super::btnapl::own_n(p, l, k) {
        super::btnapl::lemma_body_end_cert(is, fs, sh, l, p, k, q, e);
    } else if inst is LookStart || inst is LookEnd || inst is AtomicStart || inst is AtomicEnd {
        lemma_body_group(is, fs, sh, l, p, k, q, e);
    } else {
        lemma_body_plain(is, fs, sh, l, p, k, q, e);
    }
}

/// A template is its charge, then its body; so are its facts.
proof fn lemma_tmpl_split(is: Seq<Insn>, fs: Seq<Facts>, p: Program<u8>, l: BtLay, k: int)
    requires
        at_code(is, l.heads[k], tmpl(p, l, k)),
        at_f(fs, l.heads[k], tmpl_f(p, l, k)),
        0 <= l.chg[k] < 0x1000,
    ensures
        ({
            let h = l.heads[k];
            let q = h + chg_len(l.chg[k]);
            &&& at_code(is, h, chg_insns(h, l.chg[k]))
            &&& at_f(fs, h, chg_f(l.chg[k], hd()))
            &&& at_code(is, q, body_insns(p, l, k, q))
            &&& at_f(fs, q, body_f(p, l, k))
            &&& tmpl(p, l, k).len() == chg_len(l.chg[k]) + body_insns(p, l, k, q).len()
        }),
{
    reveal(tmpl);
    reveal(tmpl_f);
    let h = l.heads[k];
    let c = l.chg[k];
    assert(chg_insns(h, c).len() == chg_len(c));
    assert(chg_f(c, hd()).len() == chg_len(c));
    lemma_at_code_split(is, h, chg_insns(h, c), body_insns(p, l, k, h + chg_len(c)));
    lemma_at_f_split(fs, h, chg_f(c, hd()), body_f(p, l, k));
}

/// The facts at the end of instruction `k`'s template: the next head's or
/// the backtrack routine's.
pub(crate) open spec fn tnext_ok(fs: Seq<Facts>, p: Program<u8>, l: BtLay, k: int) -> bool {
    let e = l.heads[k] + tmpl(p, l, k).len();
    &&& e <= l.back
    &&& sub(fs[e], bd())
    &&& !straight(p.insts@[k]) ==> fs[e] == hd()
}

/// What the templates' proofs take of the code and its facts.
pub(crate) open spec fn tctx(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>) -> bool {
    let n = p.insts@.len() as int;
    &&& lctx(is, fs, sh, l)
    &&& 1 <= n
    &&& l.heads.len() == n
    &&& l.nslots == 2 * (p.captures + 1) && l.nregs == p.regs as int
    &&& sh.bw as int == d0(l) + l.data.len()
    &&& nsites(l) <= 1023
    &&& forall|k: int| 0 <= k < n ==> #[trigger] inst_ok(p, l, k)
    &&& forall|k: int|
        0 <= k < n ==> 8 <= #[trigger] l.heads[k] && at_code(is, l.heads[k], tmpl(p, l, k)) && at_f(
            fs,
            l.heads[k],
            tmpl_f(p, l, k),
        ) && 0 <= l.chg[k] < 0x1000 && tnext_ok(fs, p, l, k)
    &&& forall|k: int| 0 <= k < n - 1 ==> #[trigger] l.heads[k + 1] == l.heads[k] + tmpl(p, l, k).len()
    &&& l.back == l.heads[n - 1] + tmpl(p, l, n - 1).len()
    &&& forall|j: int| 0 <= j < n && #[trigger] l.chg[j] > 0 ==> hd_at(fs, l, j)
    &&& forall|j: int, k: int| 0 <= j < n && 0 <= k < n && #[trigger] goes_to(p.insts@[j], j, k) ==> l.chg[k] > 0
    // An uncharged head follows an item that goes on (BT-recurse: so the
    // instruction after a call, where a return goes on, is charged).
    &&& forall|k: int| 0 <= k < n && #[trigger] l.chg[k] == 0 ==> k >= 1 && straight(p.insts@[k - 1])
}

/// Instruction `k`'s template is certified.
#[verifier::spinoff_prover]
proof fn lemma_tmpl_ok(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int)
    requires
        tctx(is, fs, sh, l, p),
        0 <= k < p.insts@.len(),
    ensures
        forall|x: int| l.heads[k] <= x < l.heads[k] + tmpl(p, l, k).len() ==> #[trigger] lok(is, fs, sh, x),
{
    let n = p.insts@.len() as int;
    let h = l.heads[k];
    let c = l.chg[k];
    let q = h + chg_len(c);
    assert(inst_ok(p, l, k));
    assert(8 <= l.heads[k]);
    lemma_tmpl_split(is, fs, p, l, k);
    let e = q + body_insns(p, l, k, q).len();
    lemma_body_len(p, l, k, q);
    if body_insns(p, l, k, q).len() > 0 {
        assert(fs[q + 0] == body_f(p, l, k)[0]);
    }
    assert forall|j: int| 0 <= j < n && goes_to(p.insts@[k], k, j) implies hd_at(fs, l, j) by {
        assert(l.chg[j] > 0);
    }
    if p.insts@[k] is RepeatOne {
        lemma_rep_ok(p, l, k);
        assert(l.heads[k + 1] == e);
        assert(l.heads[(k + 1) + 1] == l.heads[k + 1] + tmpl(p, l, k + 1).len());
    }
    if p.insts@[k] is LookStart && look1_at(p, k) {
        lemma_look_ok(p, l, k);
        assert(l.heads[k + 1] == e);
        assert(l.heads[(k + 1) + 1] == l.heads[k + 1] + tmpl(p, l, k + 1).len());
        assert(l.heads[(k + 2) + 1] == l.heads[k + 2] + tmpl(p, l, k + 2).len());
    }
    if k + 1 < n {
        assert(l.heads[k + 1] == e);
    }
    if crate::vm::spec::cond_r_inst(p.insts@[k]) {
        reveal(inst_ok);
        let no = p.insts@[k]->no as int;
        assert(k < no < n);
        assert(l.heads[k + 1] == e);
        lemma_heads_mono(is, fs, sh, l, p, k + 1, no);
    }
    // BT-lbu-c: a lookbehind group's exit past its `LookEnd` is forward.
    if let Inst::LookStart { end, .. } = p.insts@[k] {
        if k < end as int && (end as int) + 1 < n {
            assert(l.heads[k + 1] == e);
            lemma_heads_mono(is, fs, sh, l, p, k + 1, end as int + 1);
        }
    }
    assert(gno_fwd(p, l, k, e)) by {
        reveal(gno_fwd);
    }
    assert(condr_fwd(p, l, k, e)) by {
        reveal(condr_fwd);
    }
    lemma_chg(is, fs, sh, l, h, c, hd());
    // The instruction after a call (BT-recurse), where a return goes on,
    // is a charged head: it follows one not straight.
    assert forall|j: int| 0 <= j && j + 1 < n && #[trigger] p.insts@[j] is Recurse implies hd_at(fs, l, j + 1) by {
        assert(8 <= l.heads[j + 1] && 0 <= l.chg[j + 1] < 0x1000);
        if l.chg[j + 1] == 0 {
            assert(straight(p.insts@[(j + 1) - 1]));
            assert(p.insts@[(j + 1) - 1] == p.insts@[j]);
        }
        assert(l.chg[j + 1] > 0);
    }
    assert forall|j: int, t: int| 0 <= j < n && 0 <= t < n && #[trigger] goes_to(p.insts@[j], j, t) implies hd_at(
        fs,
        l,
        t,
    ) by {
        assert(l.chg[t] > 0);
    }
    lemma_body(is, fs, sh, l, p, k, q, e);
}

/// The templates of instructions `k..` are certified.
proof fn lemma_tmpls_ok(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int)
    requires
        tctx(is, fs, sh, l, p),
        0 <= k < p.insts@.len(),
    ensures
        forall|x: int| l.heads[k] <= x < l.back ==> #[trigger] lok(is, fs, sh, x),
    decreases p.insts@.len() - k,
{
    lemma_tmpl_ok(is, fs, sh, l, p, k);
    if k + 1 < p.insts@.len() {
        lemma_tmpls_ok(is, fs, sh, l, p, k + 1);
        assert(l.heads[k + 1] == l.heads[k] + tmpl(p, l, k).len());
    }
}


// ---- The whole code ----

/// What the proof takes of [`charges_ok`]: the charges' range, the first
/// head charged, an uncharged head only after an item that goes on, and
/// every head a branch goes to charged.
pub(crate) proof fn lemma_charges_c(p: Program<u8>, l: BtLay)
    requires
        charges_ok(p, l),
        p.insts@.len() >= 1,
    ensures
        l.chg.len() == p.insts@.len(),
        l.chg[0] > 0,
        forall|k: int| 0 <= k < p.insts@.len() ==> 0 <= #[trigger] l.chg[k] < 0x1000,
        forall|k: int| 0 <= k < p.insts@.len() && #[trigger] l.chg[k] == 0 ==> k >= 1 && straight(p.insts@[k - 1]),
        forall|j: int, k: int|
            0 <= j < p.insts@.len() && 0 <= k < p.insts@.len() && #[trigger] goes_to(p.insts@[j], j, k) ==> l.chg[k] > 0,
{
    reveal(charges_ok);
}

/// The layout's facts the templates' sequence takes: the heads one after
/// the other from 8, the backtrack routine right after the last.
pub(crate) open spec fn heads_ok(p: Program<u8>, l: BtLay) -> bool {
    let n = p.insts@.len() as int;
    &&& 1 <= n
    &&& l.heads.len() == n
    &&& l.heads[0] == 10
    &&& forall|k: int| 0 <= k < n - 1 ==> #[trigger] l.heads[k + 1] == l.heads[k] + tmpl(p, l, k).len()
    &&& l.back == l.heads[n - 1] + tmpl(p, l, n - 1).len()
    &&& 1 <= l.ncl <= 256
    &&& 1 <= nv(l)
    &&& forall|k: int| 0 <= k < n ==> 0 <= #[trigger] l.chg[k] < 0x1000
}

/// The heads are past the prologue and the templates end by the
/// backtrack routine.
proof fn lemma_heads(p: Program<u8>, l: BtLay, k: int)
    requires
        heads_ok(p, l),
        0 <= k < p.insts@.len(),
    ensures
        8 <= l.heads[k],
        l.heads[k] + tmpl(p, l, k).len() <= l.back,
    decreases p.insts@.len() - k,
{
    lemma_heads_ge(p, l, k);
    if k + 1 < p.insts@.len() {
        lemma_heads(p, l, k + 1);
        assert(l.heads[k + 1] == l.heads[k] + tmpl(p, l, k).len());
        lemma_heads_ge(p, l, k + 1);
    }
}

/// The heads are past the prologue.
proof fn lemma_heads_ge(p: Program<u8>, l: BtLay, k: int)
    requires
        heads_ok(p, l),
        0 <= k < p.insts@.len(),
    ensures
        8 <= l.heads[k],
    decreases k,
{
    if k > 0 {
        lemma_heads_ge(p, l, k - 1);
        assert(l.heads[(k - 1) + 1] == l.heads[k - 1] + tmpl(p, l, k - 1).len());
    }
}

/// The templates' facts from `k` fill the code to the backtrack routine,
/// each template's at its head.
proof fn lemma_tmpls_at(fs: Seq<Facts>, p: Program<u8>, l: BtLay, k: int)
    requires
        heads_ok(p, l),
        0 <= k < p.insts@.len(),
        at_f(fs, l.heads[k], tmpls_f(p, l, k)),
    ensures
        tmpls_f(p, l, k).len() == l.back - l.heads[k],
        forall|j: int| k <= j < p.insts@.len() ==> #[trigger] at_f(fs, l.heads[j], tmpl_f(p, l, j)),
    decreases p.insts@.len() - k,
{
    let a = tmpl_f(p, l, k);
    let b = tmpls_f(p, l, k + 1);
    lemma_tmpl_f(p, l, k);
    assert(tmpls_f(p, l, k) == a + b);
    lemma_at_f_split(fs, l.heads[k], a, b);
    if k + 1 < p.insts@.len() {
        assert(l.heads[k + 1] == l.heads[k] + a.len());
        lemma_tmpls_at(fs, p, l, k + 1);
    } else {
        assert(b.len() == 0);
    }
}

/// The resume templates' starts only grow.
proof fn lemma_res_end_mono(p: Program<u8>, l: BtLay, k: int, j: int)
    requires
        0 <= k <= j,
    ensures
        res_end(p, l, k) <= res_end(p, l, j),
    decreases j - k,
{
    if k < j {
        lemma_res_end_mono(p, l, k, j - 1);
    }
}

/// The resume templates' facts from `k` fill the code to its end, each
/// site's at its template.
proof fn lemma_ress_at(fs: Seq<Facts>, p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k <= p.insts@.len(),
        1 <= l.ncl <= 256,
        1 <= nv(l),
        at_f(fs, res_end(p, l, k), ress_f(p, l, k)),
    ensures
        ress_f(p, l, k).len() == res_end(p, l, p.insts@.len() as int) - res_end(p, l, k),
        forall|j: int| k <= j < p.insts@.len() && l.site[j] != -1 ==> #[trigger] at_f(fs, res_end(p, l, j), res_f(p, l, j)),
    decreases p.insts@.len() - k,
{
    if k < p.insts@.len() {
        let a = res_or(p, l, k);
        let b = ress_f(p, l, k + 1);
        lemma_res_f_len(p, l, k);
        assert(ress_f(p, l, k) == a + b);
        assert(a.len() == res_len(p, l, k));
        assert(res_end(p, l, k + 1) == res_end(p, l, k) + res_len(p, l, k));
        lemma_at_f_split(fs, res_end(p, l, k), a, b);
        lemma_ress_at(fs, p, l, k + 1);
    }
}

/// What the resume templates' proofs take of the code and its facts.
pub(crate) open spec fn rctx(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>) -> bool {
    let n = p.insts@.len() as int;
    &&& lctx(is, fs, sh, l)
    &&& nsites(l) <= 1023
    &&& sh.bw as int == d0(l) + l.data.len()
    &&& 1 <= nv(l)
    &&& res_end(p, l, n) <= is.len()
    &&& l.back < res_end(p, l, 0)
    &&& forall|k: int| 0 <= k < n ==> #[trigger] inst_ok(p, l, k)
    &&& forall|k: int|
        0 <= k < n && #[trigger] l.site[k] != -1 ==> l.res[l.site[k]] == res_end(p, l, k) && at_code(
            is,
            res_end(p, l, k),
            resume_insns(p, l, k),
        ) && at_f(fs, res_end(p, l, k), res_f(p, l, k))
    &&& forall|j: int, k: int|
        0 <= j < n && 0 <= k < n && #[trigger] goes_to(p.insts@[j], j, k) ==> hd_at(fs, l, k)
    // BT-vlb: the charged heads, where a retry's resume goes on.
    &&& forall|j: int| 0 <= j < n && #[trigger] l.chg[j] > 0 ==> hd_at(fs, l, j)
    &&& forall|j: int| 0 <= j < n ==> 0 <= #[trigger] l.chg[j] && (l.chg[j] == 0 ==> j >= 1 && straight(p.insts@[j - 1]))
}

/// The resume templates of instructions `k..` are certified.
proof fn lemma_ress_ok(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int)
    requires
        rctx(is, fs, sh, l, p),
        0 <= k <= p.insts@.len(),
    ensures
        forall|x: int| res_end(p, l, k) <= x < res_end(p, l, p.insts@.len() as int) ==> #[trigger] lok(is, fs, sh, x),
    decreases p.insts@.len() - k,
{
    let n = p.insts@.len() as int;
    if k < n {
        lemma_ress_ok(is, fs, sh, l, p, k + 1);
        assert(res_end(p, l, k + 1) == res_end(p, l, k) + res_len(p, l, k));
        if l.site[k] != -1 {
            lemma_res_end_mono(p, l, 0, k);
            lemma_res_end_mono(p, l, k + 1, n);
            assert(inst_ok(p, l, k));
            assert forall|j: int| 0 <= j < n && goes_to(p.insts@[k], k, j) implies hd_at(fs, l, j) by {}
            lemma_res(is, fs, sh, l, p, k);
        }
    }
}

/// A body has words, but a `Jump` to the next instruction's: a local
/// item's ([`lemma_body_some_local`]) and every other kind's
/// ([`lemma_body_some_other`]), each on a prover of its own. In one query
/// the kinds took 18.4M on CI with BT-prop's arm beside them.
proof fn lemma_body_some(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        inst_ok(p, l, k),
        1 <= l.ncl <= 256,
        1 <= nv(l),
    ensures
        body_insns(p, l, k, q).len() == 0 ==> (p.insts@[k] matches Inst::Jump(t) && t as int == k + 1 && (t as int)
            < p.insts@.len()) || (p.insts@[k] is Callout && k + 1 < p.insts@.len()),
{
    if super::btcrlf::crlf_inst(p, p.insts@[k]) {
        super::btcrlf::lemma_body_crlf_eq(p, l, k, q);
    } else if local_inst(p.insts@[k]) {
        lemma_body_some_local(p, l, k, q);
    } else {
        lemma_body_some_other(p, l, k, q);
    }
}

/// [`lemma_body_some`] for a local item: its units have words.
#[verifier::spinoff_prover]
proof fn lemma_body_some_local(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        inst_ok(p, l, k),
        1 <= l.ncl <= 256,
        1 <= nv(l),
        local_inst(p.insts@[k]),
        !super::btcrlf::crlf_inst(p, p.insts@[k]),
    ensures
        body_insns(p, l, k, q).len() > 0,
{
    // BT-prop (#1792): the units' own tests are not needed here.
    hide(super::btsim::unit_ok);
    lemma_body_len(p, l, k, q);
    lemma_body_eq(p, l, k, q);
    reveal(inst_ok);
    let inst = p.insts@[k];
    let sets = l.ins[k];
    if inst is Literal {
        assert(sets.len() >= 1);
    } else {
        assert(sets.len() == 1);
    }
    lemma_units_len(q, sets, 0, l.ncl, super::btnarrow::ibail(p, l, k), l.back);
}

/// [`lemma_body_some`]'s kinds in three groups, so that each group's
/// arms are on a prover of their own: the control and state kinds.
pub(crate) open spec fn body_kind_a(inst: Inst) -> bool {
    inst is Split || inst is Jump || inst is Fail || inst is Match || inst is SetStart || inst is Save
        || inst is Capture || inst is RegSavePos || inst is RegSet || inst is RepeatOne || inst is Backref
        || inst is Callout
}

/// [`lemma_body_some`]'s second group: the anchors, lookarounds, verbs
/// and atomic groups.
pub(crate) open spec fn body_kind_b(inst: Inst) -> bool {
    inst is Assert || inst is WordBoundary || inst is LookStart || inst is LookEnd || inst is Verb
        || inst is AtomicStart || inst is AtomicEnd
}

/// [`lemma_body_some`] for every kind but a local item's, by its group.
proof fn lemma_body_some_other(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        inst_ok(p, l, k),
        1 <= l.ncl <= 256,
        1 <= nv(l),
        !local_inst(p.insts@[k]),
    ensures
        body_insns(p, l, k, q).len() == 0 ==> (p.insts@[k] matches Inst::Jump(t) && t as int == k + 1 && (t as int)
            < p.insts@.len()) || (p.insts@[k] is Callout && k + 1 < p.insts@.len()),
{
    if body_kind_a(p.insts@[k]) {
        lemma_body_some_a(p, l, k, q);
    } else if body_kind_b(p.insts@[k]) {
        lemma_body_some_b(p, l, k, q);
    } else {
        lemma_body_some_c(p, l, k, q);
    }
}

/// [`lemma_body_some`] for the control and state kinds ([`body_kind_a`]).
#[verifier::spinoff_prover]
proof fn lemma_body_some_a(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        inst_ok(p, l, k),
        1 <= l.ncl <= 256,
        1 <= nv(l),
        body_kind_a(p.insts@[k]),
    ensures
        body_insns(p, l, k, q).len() == 0 ==> (p.insts@[k] matches Inst::Jump(t) && t as int == k + 1 && (t as int)
            < p.insts@.len()) || (p.insts@[k] is Callout && k + 1 < p.insts@.len()),
{
    // BT-prop (#1792): the units' own tests are not needed here.
    hide(super::btsim::unit_ok);
    lemma_body_len(p, l, k, q);
    lemma_body_eq(p, l, k, q);
    if p.insts@[k] is RepeatOne && p.insts@[k + 1] is AnyNewline {
        // A `\R` repeat (BT-R-rep).
        super::btnlrep::lemma_body_nlrep_eq(p, l, k, q);
    }
    if p.insts@[k] is RepeatOne && p.insts@[k + 1] is NlWide {
        // A repeat of the view's UTF `\R` (BT-R-rep-utf).
        super::btnlu2::lemma_body_nlrepw_eq(p, l, k, q);
    }
    if p.insts@[k] is RepeatOne && p.insts@[k + 1] is ExtGrapheme {
        // A `\X` repeat (BT-X-rep).
        super::btxgrep::lemma_body_xgrep_eq(p, l, k, q);
    }
    if p.insts@[k] is RepeatOne && super::btreplit::rlit_at(p, k) {
        // A repeated literal (BT-rep-lit).
        super::btreplit::lemma_body_rlit_eq(p, l, k, q);
    }
    if p.insts@[k] is RepeatOne && super::btpropwr::pwrep_at(p, k) {
        // A possessive UTF property repeat (BT-propw).
        super::btpropwr::lemma_body_pwr_eq(p, l, k, q);
    }
    reveal(inst_ok);
    let inst = p.insts@[k];
    if inst is Split || inst is RepeatOne {
        super::btrun::lemma_snap_len(0, nv(l));
    }
}

/// [`lemma_body_some`] for the anchors, lookarounds, verbs and atomic
/// groups ([`body_kind_b`]).
#[verifier::spinoff_prover]
proof fn lemma_body_some_b(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        inst_ok(p, l, k),
        1 <= l.ncl <= 256,
        1 <= nv(l),
        body_kind_b(p.insts@[k]),
    ensures
        body_insns(p, l, k, q).len() > 0,
{
    // BT-prop (#1792): the units' own tests are not needed here.
    hide(super::btsim::unit_ok);
    if super::btnapl::own_n(p, l, k) {
        super::btnapl::lemma_end_body_f(p, l, k, q);
        return;
    }
    lemma_body_len(p, l, k, q);
    lemma_body_eq(p, l, k, q);
    reveal(inst_ok);
    let inst = p.insts@[k];
    if inst is Assert {
        super::btanchor::lemma_anchor_len(q, l, l.ins[k][0], inst->Assert_0);
    } else if inst is WordBoundary {
        super::btanchor::lemma_wb_len(q, l, l.ins[k][0], inst->WordBoundary_negated);
        super::btanchor::lemma_cls_lens(l.ins[k][0], l.ncl);
    } else if inst is LookStart || inst is LookEnd {
        lemma_look_f_len(p, l, k, q);
    } else if inst is Verb {
        super::btrun::lemma_snap_len(0, nv(l));
        if crate::vm::spec::accept_at(p, k) {
            lemma_accept_f_len(p, l, k, q);
        } else {
            super::btsim::lemma_verb_insns(p, l, k, q);
        }
    } else {
        lemma_group_f_len(p, l, k, q);
    }
}

/// [`lemma_body_some`] for the rest: the counted groups, duplicate-name
/// references, `\R`, conditions and recursions.
#[verifier::spinoff_prover]
proof fn lemma_body_some_c(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        inst_ok(p, l, k),
        1 <= l.ncl <= 256,
        1 <= nv(l),
        !local_inst(p.insts@[k]),
        !body_kind_a(p.insts@[k]),
        !body_kind_b(p.insts@[k]),
    ensures
        body_insns(p, l, k, q).len() > 0,
{
    // BT-prop (#1792): the units' own tests are not needed here.
    hide(super::btsim::unit_ok);
    lemma_body_len(p, l, k, q);
    lemma_body_eq(p, l, k, q);
    reveal(inst_ok);
    let inst = p.insts@[k];
    if crate::vm::spec::cond_r_inst(inst) {
        lemma_body_some_condr(p, l, k, q);
    } else if inst is Repeat || inst is NullCheck || inst is RegIncr {
        super::btrun::lemma_snap_len(0, nv(l));
    } else if inst is BackrefList {
        lemma_body_some_reflist(p, l, k, q);
    } else if inst is AnyNewline {
        super::btnl::lemma_body_nl_eq(p, l, k, q);
    } else if inst is LiteralAlt {
        super::btwide::lemma_body_lalt_eq(p, l, k, q);
    } else if inst is BackrefWide {
        super::btrefw::lemma_body_refw_eq(p, l, k, q);
    } else if inst is AnyWide {
        super::btwany::lemma_body_wany_eq(p, l, k, q);
    } else if inst is NlWide {
        super::btnlu::lemma_body_nlw_eq(p, l, k, q);
    } else if inst is PropWide {
        super::btpropw::lemma_body_pw_eq(p, l, k, q);
    } else if inst is ScriptRun && l.bail {
        super::btsru::lemma_body_sru_eq(p, l, k, q);
    } else if inst is ExtGrapheme {
        super::btxg::lemma_body_xg_eq(p, l, k, q);
    }
}

/// [`lemma_body_some`] at a recursion condition (BT-cond-R), on its own
/// prover so that the arms of `lemma_body_some` share no query with it.
#[verifier::spinoff_prover]
proof fn lemma_body_some_condr(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        crate::vm::spec::cond_r_inst(p.insts@[k]),
    ensures
        body_insns(p, l, k, q).len() > 0,
{
    lemma_body_eq(p, l, k, q);
    super::btsim::lemma_condr_len(p, l, k, q);
}

/// [`lemma_body_some`] at a duplicate-name reference (BT-reflist,
/// BT-reflist-i), on its own prover as [`lemma_body_some_condr`].
#[verifier::spinoff_prover]
proof fn lemma_body_some_reflist(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is BackrefList,
        inst_ok(p, l, k),
        1 <= l.ncl <= 256,
        1 <= nv(l),
    ensures
        body_insns(p, l, k, q).len() > 0,
{
    let inst = p.insts@[k];
    lemma_body_len(p, l, k, q);
    lemma_body_eq(p, l, k, q);
    reveal(inst_ok);
    lemma_body_eq_reflist(p, l, k, q);
    super::btref::lemma_reflist_len(q, l, super::btsim::ref_groups(p, inst->BackrefList_list), unset_ok(p));
    super::btreflisti::lemma_reflisti_len(q, l, super::btsim::ref_groups(p, inst->BackrefList_list), unset_ok(p));
}

/// The facts at a template's end ([`tnext_ok`]).
#[verifier::spinoff_prover]
proof fn lemma_tnext(fs: Seq<Facts>, p: Program<u8>, l: BtLay, k: int)
    requires
        heads_ok(p, l),
        0 <= k < p.insts@.len(),
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] inst_ok(p, l, j),
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] at_f(fs, l.heads[j], tmpl_f(p, l, j)),
        forall|j: int| 0 <= j < p.insts@.len() && #[trigger] l.chg[j] == 0 ==> j >= 1 && straight(p.insts@[j - 1]),
        forall|i: int, j: int|
            0 <= i < p.insts@.len() && 0 <= j < p.insts@.len() && #[trigger] goes_to(p.insts@[i], i, j) ==> l.chg[j] > 0,
        l.back < fs.len() && fs[l.back] == hd(),
    ensures
        tnext_ok(fs, p, l, k),
{
    let n = p.insts@.len() as int;
    let e = l.heads[k] + tmpl(p, l, k).len();
    lemma_heads(p, l, k);
    if k + 1 < n {
        let j = k + 1;
        assert(l.heads[k + 1] == e);
        lemma_tmpl_f(p, l, j);
        if l.chg[j] > 0 {
            assert(at_f(fs, l.heads[j], tmpl_f(p, l, j)));
            assert(fs[l.heads[j] + 0] == tmpl_f(p, l, j)[0]);
        } else {
            assert(straight(p.insts@[k]));
            lemma_tmpl_len0(p, l, j);
            let q = l.heads[j];
            if tmpl(p, l, j).len() > 0 {
                assert(at_f(fs, l.heads[j], tmpl_f(p, l, j)));
                assert(fs[l.heads[j] + 0] == tmpl_f(p, l, j)[0]);
            } else {
                assert(inst_ok(p, l, j));
                lemma_body_some(p, l, j, q);
                if p.insts@[j] is Callout {
                    // A callout point (BT-callout-nop): not straight, so
                    // the next head charges.
                    assert(!straight(p.insts@[j]));
                    assert(l.chg[j + 1] > 0) by {
                        if l.chg[j + 1] == 0 {
                            assert(straight(p.insts@[j + 1 - 1]));
                        }
                    }
                } else {
                    assert(goes_to(p.insts@[j], j, j + 1));
                }
                assert(l.chg[j + 1] > 0);
                lemma_tmpl_f(p, l, j + 1);
                assert(at_f(fs, l.heads[j + 1], tmpl_f(p, l, j + 1)));
                assert(l.heads[j + 1] == l.heads[j] + tmpl(p, l, j).len());
                assert(fs[l.heads[j + 1] + 0] == tmpl_f(p, l, j + 1)[0]);
            }
        }
    }
}

/// An uncharged template is its body.
proof fn lemma_tmpl_len0(p: Program<u8>, l: BtLay, k: int)
    requires
        l.chg[k] == 0,
    ensures
        tmpl(p, l, k) == body_insns(p, l, k, l.heads[k]),
{
    reveal(tmpl);
    assert(chg_insns(l.heads[k], 0) =~= seq![]);
    assert(chg_insns(l.heads[k], 0) + body_insns(p, l, k, l.heads[k]) =~= body_insns(p, l, k, l.heads[k]));
}

/// The templates' facts from `k` reach the backtrack routine.
pub(crate) proof fn lemma_tmpls_len(p: Program<u8>, l: BtLay, k: int)
    requires
        heads_ok(p, l),
        0 <= k < p.insts@.len(),
    ensures
        tmpls_f(p, l, k).len() == l.back - l.heads[k],
    decreases p.insts@.len() - k,
{
    lemma_tmpl_f(p, l, k);
    assert(tmpls_f(p, l, k) == tmpl_f(p, l, k) + tmpls_f(p, l, k + 1));
    if k + 1 < p.insts@.len() {
        lemma_tmpls_len(p, l, k + 1);
        assert(l.heads[k + 1] == l.heads[k] + tmpl(p, l, k).len());
    }
}

/// The resume templates' facts from `k` reach the code's end.
proof fn lemma_ress_len(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k <= p.insts@.len(),
        1 <= l.ncl <= 256,
        1 <= nv(l),
    ensures
        ress_f(p, l, k).len() == res_end(p, l, p.insts@.len() as int) - res_end(p, l, k),
    decreases p.insts@.len() - k,
{
    if k < p.insts@.len() {
        lemma_res_f_len(p, l, k);
        assert(ress_f(p, l, k) == res_or(p, l, k) + ress_f(p, l, k + 1));
        lemma_ress_len(p, l, k + 1);
    }
}

/// A site's resume template has words.
proof fn lemma_res_some(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        inst_ok(p, l, k),
        l.site[k] != -1,
    ensures
        resume_insns(p, l, k).len() >= 1,
{
    // BT-napl, BT-vlb: a `LookEnd`'s site's; BT-scs: the restore site's.
    if p.insts@[k] is LookEnd || p.insts@[k] is Match {
        reveal(resume_insns);
        super::btnapl::lemma_lres_first(p, l, k, l.res[l.site[k]]);
        return;
    }
    // A `(*SKIP:NAME)`'s (BT-skipname).
    if crate::vm::spec::skip_named(p, k) is Some {
        super::btskipn::lemma_skipn_res_is(p, l, k);
        super::btskipn::lemma_skipn_res_len(p, l, k, l.res[l.site[k]]);
        return;
    }
    lemma_res_ok(p, l, k);
    reveal(resume_insns);
    // A `\R` repeat (BT-R-rep).
    reveal(super::btnlrep::nlrep_res_insns);
    // A repeat of the view's UTF `\R` (BT-R-rep-utf).
    reveal(super::btnlu2::nlrepw_res_insns);
    // A `\X` repeat (BT-X-rep).
    reveal(super::btxgrep::xgrep_res_of);
    // A repeated literal (BT-rep-lit).
    reveal(super::btreplit::rlit_res_insns);
}

/// The facts [`bt_facts`] are the code's length, and hold each part's
/// facts at its place.
pub(crate) proof fn lemma_fs_parts(is: Seq<Insn>, p: Program<u8>, l: BtLay, sh: Shape)
    requires
        heads_ok(p, l),
        l.nslots >= 0 && l.nregs >= 0,
        is.len() == res_end(p, l, p.insts@.len() as int),
    ensures
        ({
            let fs = bt_facts(is, p, l, sh);
            &&& fs.len() == is.len()
            &&& at_f(fs, 0, pro_f(l))
            &&& forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] at_f(fs, l.heads[j], tmpl_f(p, l, j))
            &&& at_f(fs, l.back, back_f(l))
            &&& res_end(p, l, 0) == l.back + back_len(l)
            &&& forall|j: int| 0 <= j < p.insts@.len() && l.site[j] != -1 ==> #[trigger] at_f(fs, res_end(p, l, j), res_f(p, l, j))
        }),
{
    let fs = bt_facts(is, p, l, sh);
    let n = p.insts@.len() as int;
    let a = pro_f(l);
    let t = tmpls_f(p, l, 0);
    let b = back_f(l);
    let r = ress_f(p, l, 0);
    lemma_tmpls_len(p, l, 0);
    lemma_back_f(l);
    lemma_ress_len(p, l, 0);
    assert(fs == a + t + b + r);
    assert(at_f(fs, 0, fs));
    lemma_at_f_split(fs, 0, a + t + b, r);
    lemma_at_f_split(fs, 0, a + t, b);
    lemma_at_f_split(fs, 0, a, t);
    assert(a.len() == 10);
    lemma_tmpls_at(fs, p, l, 0);
    lemma_ress_at(fs, p, l, 0);
}

/// JS1 and JS2 for the backtracking JIT's code by construction: the facts
/// [`bt_facts`] certify the code of every program the encoder lays out
/// exactly ([`bt_code_u`], [`bt_exact`]), for the shape its layout gives
/// (`btcheck::cert_bt` of the code's words). On a prover of its own: in
/// the module's shared query it went past its rlimit once BT-count's
/// lemmas joined this module.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_bt_cert(is: Seq<Insn>, p: Program<u8>, l: BtLay, sh: Shape)
    requires
        bt_code_u(is, p, l),
        bt_exact(is, p, l),
        sh.fw as int == 4 + nv(l),
        sh.bw as int == d0(l) + l.data.len(),
        sh.slo == B_END,
        sh.shi as int == d0(l),
        // BT-scs: a layout that narrows the view holds the whole length
        // in x12.
        l.scs ==> sh.x12,
    ensures
        forall|pc: int| 0 <= pc < is.len() ==> wf_bt(#[trigger] is[pc]),
        shape_ok(sh),
        bt_facts(is, p, l, sh).len() == is.len(),
        sub(bt_facts(is, p, l, sh)[0], entry_facts()),
        forall|pc: int|
            0 <= pc < is.len() ==> ok_bt(#[trigger] bt_facts(is, p, l, sh)[pc], is[pc], sh) && succ_bt(
                is,
                bt_facts(is, p, l, sh),
                sh,
                pc,
            ),
{
    let n = p.insts@.len() as int;
    let fs = bt_facts(is, p, l, sh);
    lemma_charges_c(p, l);
    assert(heads_ok(p, l));
    lemma_fs_parts(is, p, l, sh);
    lemma_back_f(l);
    lemma_exits(is, l);
    lemma_heads(p, l, n - 1);
    assert(at_f(fs, l.back, back_f(l)));
    assert(fs[0int + 0] == pro_f(l)[0] && fs[0int + 2] == pro_f(l)[2] && fs[0int + 4] == pro_f(l)[4]
        && fs[0int + 6] == pro_f(l)[6]);
    assert(fs[l.back + 0] == back_f(l)[0]);
    assert(shape_ok(sh));
    assert(lctx(is, fs, sh, l));
    // The heads: charged ones have [`hd`].
    assert forall|j: int| 0 <= j < n && #[trigger] l.chg[j] > 0 implies hd_at(fs, l, j) by {
        lemma_tmpl_f(p, l, j);
        lemma_heads(p, l, j);
        assert(at_f(fs, l.heads[j], tmpl_f(p, l, j)));
        assert(fs[l.heads[j] + 0] == tmpl_f(p, l, j)[0]);
    }
    assert forall|k: int| 0 <= k < n implies 8 <= #[trigger] l.heads[k] && at_code(is, l.heads[k], tmpl(p, l, k)) && at_f(
        fs,
        l.heads[k],
        tmpl_f(p, l, k),
    ) && 0 <= l.chg[k] < 0x1000 && tnext_ok(fs, p, l, k) by {
        lemma_heads(p, l, k);
        lemma_tnext(fs, p, l, k);
    }
    assert(tctx(is, fs, sh, l, p));
    lemma_tmpls_ok(is, fs, sh, l, p, 0);
    assert(fs[l.heads[0]] == hd());
    lemma_entry_f(is, fs, l);
    lemma_pro(is, fs, sh, l);
    // The resume templates.
    assert forall|z: int| 0 <= z < nsites(l) implies l.back + back_len(l) <= #[trigger] l.res[z] < is.len() && fs[l.res[z]]
        == rs() by {
        let k = l.sitek[z];
        assert(0 <= k < n && l.site[k] == z);
        assert(inst_ok(p, l, k));
        lemma_res_some(p, l, k);
        lemma_res_f_len(p, l, k);
        lemma_res_end_mono(p, l, 0, k);
        lemma_res_end_mono(p, l, k + 1, n);
        assert(at_f(fs, res_end(p, l, k), res_f(p, l, k)));
        assert(fs[res_end(p, l, k) + 0] == res_f(p, l, k)[0]);
    }
    lemma_back(is, fs, sh, l);
    assert forall|k: int| 0 <= k < n && #[trigger] l.site[k] != -1 implies l.res[l.site[k]] == res_end(p, l, k) && at_code(
        is,
        res_end(p, l, k),
        resume_insns(p, l, k),
    ) && at_f(fs, res_end(p, l, k), res_f(p, l, k)) by {
        let s = l.site[k];
        assert(0 <= s < nsites(l) && l.sitek[s] == k);
    }
    assert forall|j: int, k: int| 0 <= j < n && 0 <= k < n && #[trigger] goes_to(p.insts@[j], j, k) implies hd_at(fs, l, k) by {
        assert(l.chg[k] > 0);
    }
    assert(rctx(is, fs, sh, l, p));
    lemma_ress_ok(is, fs, sh, l, p, 0);
    assert forall|pc: int| 0 <= pc < is.len() implies #[trigger] lok(is, fs, sh, pc) by {
        if pc < 8 {
        } else if pc < l.back {
        } else if pc < l.back + back_len(l) {
        } else {
        }
    }
    assert forall|pc: int| 0 <= pc < is.len() implies wf_bt(#[trigger] is[pc]) by {
        assert(lok(is, fs, sh, pc));
    }
    assert forall|pc: int| 0 <= pc < is.len() implies ok_bt(#[trigger] fs[pc], is[pc], sh) && succ_bt(is, fs, sh, pc) by {
        assert(lok(is, fs, sh, pc));
    }
}

} // verus!
