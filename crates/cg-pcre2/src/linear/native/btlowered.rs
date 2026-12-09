//! JS7 for the backtracking JIT's emitted code: every instruction of
//! every template `btemit::emit` appends is one
//! `templates::from_program_bt` admits for the program's class and site
//! counts ([`cx`]). A compare with an immediate is `cmp w9` with a class
//! index (a unit test's class chain, `btsim::chain_insns`) or a site id
//! (the backtrack routine's dispatch, `btsim::disp_insns`), and a `movz`
//! writes a status (0 to 3) into w0 or a site id into w11 (a frame
//! push, `btsim::push_insns`). No unit or count of the pattern is an
//! immediate, and the one other value of it that is, a one-step
//! lookbehind's length (`btsim::look_at_insns`, below 0x1000), only
//! offsets the cursor: the rest of each template's fields are its own,
//! or offsets the layout gives.
//!
//! Each lemma states [`lowered`] of one template spec of `btsim`, from
//! those of its parts ([`lemma_cat`]).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btenc::{B_AT, B_FLOOR, B_HI, B_NOTBOL, B_NOTEOL, B_UNSET, B_ZERO, Ctx, V0};
#[cfg(verus_keep_ghost)]
use super::btsim::{
    BtLay, anchor_insns, anchor_len, b_to, back_insns, bail_pc, bc, bchk, bk, body_insns, cbw, cbx,
    chain_insns, chg_insns, chg_len, cls_insns, cml_pk, count_eq, ctl_insns, disp_insns,
    fill_insns, fsb_l, head0_pc, inst_ok, look_at_insns, look_insns, lunits_insns, lut_insns,
    match_insns, next_insns, next_pc, nomatch_pc, nsites, nv, pa_len, pb_len, peek_insns, peeks,
    pk_insns, pk_tail, pkw, probe_at, probe_before, prologue_insns, push_insns, push_len,
    ref_fit_insns, ref_insns, ref_loop_insns, refi_insns, refi_len, refi_loop_insns, rep_insns,
    restore_insns, resume_insns, scal_insns, skip_insns, skip_len, skip_rej, snap_insns, srej,
    start_insns, state_insns, store_insns, takes, tmpl, trail_insns, units_insns, unset_ok,
    ut_insns, ut_len, vec_len, vs_insns, vstart, wb_insns, zed_insns,
};
#[cfg(verus_keep_ghost)]
use super::check::{Cond, Insn, enc};
#[cfg(verus_keep_ghost)]
use super::templates::from_program_bt;
#[cfg(verus_keep_ghost)]
use crate::vm::prog::{Anchor, Inst, LookKind, Program, RepeatMode};

verus! {

broadcast use super::btsim::lemma_bchk_len, super::btsim::lemma_bk, super::btsim::lemma_vs_len;

/// What the words of code with layout `l` may carry (JS7): its class
/// count and its site count.
pub(crate) open spec fn cx(l: BtLay) -> Ctx {
    Ctx { classes: l.ncl, sites: nsites(l) }
}

/// Every instruction of `s` is one JS7 admits for `c`.
pub open spec fn lowered(s: Seq<Insn>, c: Ctx) -> bool {
    forall|j: int| 0 <= j < s.len() ==> from_program_bt(#[trigger] s[j], c)
}

/// JS7 of words: they are `check::enc` of instructions each one JS7
/// admits for `c` ([`lowered`]).
pub open spec fn words_lowered(ws: Seq<u32>, c: Ctx) -> bool {
    exists|is: Seq<Insn>|
        #![trigger lowered(is, c)]
        is.len() == ws.len() && lowered(is, c) && forall|pc: int| 0 <= pc < ws.len() ==> enc(#[trigger] is[pc]) == ws[pc]
}

/// [`lowered`] of two pieces is of the two in turn.
pub(crate) proof fn lemma_cat(a: Seq<Insn>, b: Seq<Insn>, c: Ctx)
    requires
        lowered(a, c),
        lowered(b, c),
    ensures
        lowered(a + b, c),
{
    assert forall|j: int| 0 <= j < (a + b).len() implies from_program_bt(#[trigger] (a + b)[j], c) by {
        if j < a.len() {
            assert((a + b)[j] == a[j]);
        } else {
            assert((a + b)[j] == b[j - a.len()]);
        }
    }
}

/// A unit test's class chain compares class indices below `n`.
proof fn lemma_chain(pc: int, ins: Seq<bool>, take: bool, c0: int, n: int, to: int, c: Ctx)
    requires
        0 <= c0,
        n <= c.classes,
        n <= 256,
    ensures
        lowered(chain_insns(pc, ins, take, c0, n, to), c),
    decreases n - c0,
{
    if c0 < n {
        if ins[c0] == take {
            lemma_chain(pc + 2, ins, take, c0 + 1, n, to, c);
            let h = seq![Insn::CmpImm { n: 9, imm: c0 as u32 }, bc(pc + 1, Cond::Eq, to)];
            assert(lowered(h, c));
            lemma_cat(h, chain_insns(pc + 2, ins, take, c0 + 1, n, to), c);
        } else {
            lemma_chain(pc, ins, take, c0 + 1, n, to, c);
        }
    }
}

/// The bail class's compare: `cmp w9` with the last class index.
proof fn lemma_bchk(pc: int, n: int, bb: bool, c: Ctx)
    requires
        1 <= n <= c.classes,
        n <= 256,
    ensures
        lowered(bchk(pc, n, bb), c),
{
    reveal(bchk);
}

/// A unit test.
pub(crate) proof fn lemma_ut(q: int, ins: Seq<bool>, n: int, bb: bool, fail: int, c: Ctx)
    requires
        1 <= n <= c.classes,
        n <= 256,
    ensures
        lowered(ut_insns(q, ins, n, bb, fail), c),
{
    reveal(ut_insns);
    let k = count_eq(ins, true, 0, n);
    if k < n {
        let take = takes(ins, n);
        let m = if take {
            k
        } else {
            n - k
        };
        let h = q + 4 + bk(bb);
        let ok = h + 2 * m + if take {
            1int
        } else {
            0int
        };
        let to = if take {
            ok
        } else {
            fail
        };
        let a = seq![
            Insn::CmpX2X1,
            bc(q + 1, Cond::Hs, fail),
            Insn::LdrbSubject { t: 9, m: 2 },
            Insn::LdrbTable { t: 9, b: 5 },
        ];
        let bc_ = bchk(q + 4, n, bb);
        let ch = chain_insns(h, ins, take, 0, n, to);
        let t: Seq<Insn> = if take {
            seq![b_to(ok - 1, fail)]
        } else {
            seq![]
        };
        let e = seq![Insn::AddX2];
        assert(lowered(a, c));
        lemma_bchk(q + 4, n, bb, c);
        lemma_chain(h, ins, take, 0, n, to, c);
        assert(lowered(t, c));
        assert(lowered(e, c));
        lemma_cat(a, bc_, c);
        lemma_cat(a + bc_, ch, c);
        lemma_cat(a + bc_ + ch, t, c);
        lemma_cat(a + bc_ + ch + t, e, c);
        assert(ut_insns(q, ins, n, bb, fail) == a + bc_ + ch + t + e);
    } else {
        assert(lowered(ut_insns(q, ins, n, bb, fail), c));
    }
}

/// A local item's unit tests.
proof fn lemma_units(q: int, sets: Seq<Seq<bool>>, j: int, n: int, bb: bool, fail: int, c: Ctx)
    requires
        1 <= n <= c.classes,
        n <= 256,
    ensures
        lowered(units_insns(q, sets, j, n, bb, fail), c),
    decreases sets.len() - j,
{
    if j < sets.len() && j >= 0 {
        let t = ut_insns(q, sets[j], n, bb, fail);
        lemma_ut(q, sets[j], n, bb, fail, c);
        lemma_units(q + t.len(), sets, j + 1, n, bb, fail, c);
        lemma_cat(t, units_insns(q + t.len(), sets, j + 1, n, bb, fail), c);
    }
}

/// A one-step lookaround's unit test.
proof fn lemma_lut(q: int, ins: Seq<bool>, n: int, bb: bool, fail: int, c: Ctx)
    requires
        1 <= n <= c.classes,
        n <= 256,
    ensures
        lowered(lut_insns(q, ins, n, bb, fail), c),
{
    reveal(lut_insns);
    let k = count_eq(ins, true, 0, n);
    if k < n {
        let take = takes(ins, n);
        let m = if take {
            k
        } else {
            n - k
        };
        let h = q + 4 + bk(bb);
        let ok = h + 2 * m + if take {
            1int
        } else {
            0int
        };
        let to = if take {
            ok
        } else {
            fail
        };
        let a = seq![
            Insn::CmpReg { n: 15, m: 1 },
            bc(q + 1, Cond::Hs, fail),
            Insn::LdrbSubject { t: 9, m: 15 },
            Insn::LdrbTable { t: 9, b: 5 },
        ];
        let ch = chain_insns(h, ins, take, 0, n, to);
        let t: Seq<Insn> = if take {
            seq![b_to(ok - 1, fail)]
        } else {
            seq![]
        };
        let e = seq![Insn::AddImm { d: 15, n: 15, imm: 1 }];
        let bc_ = bchk(q + 4, n, bb);
        assert(lowered(a, c));
        lemma_bchk(q + 4, n, bb, c);
        lemma_chain(h, ins, take, 0, n, to, c);
        assert(lowered(t, c));
        assert(lowered(e, c));
        lemma_cat(a, bc_, c);
        lemma_cat(a + bc_, ch, c);
        lemma_cat(a + bc_ + ch, t, c);
        lemma_cat(a + bc_ + ch + t, e, c);
        assert(lut_insns(q, ins, n, bb, fail) == a + bc_ + ch + t + e);
    } else {
        assert(lowered(lut_insns(q, ins, n, bb, fail), c));
    }
}

/// A one-step lookaround's body's unit tests.
pub(crate) proof fn lemma_lunits(q: int, sets: Seq<Seq<bool>>, j: int, n: int, bb: bool, fail: int, c: Ctx)
    requires
        1 <= n <= c.classes,
        n <= 256,
    ensures
        lowered(lunits_insns(q, sets, j, n, bb, fail), c),
    decreases sets.len() - j,
{
    if j < sets.len() && j >= 0 {
        let t = lut_insns(q, sets[j], n, bb, fail);
        lemma_lut(q, sets[j], n, bb, fail, c);
        lemma_lunits(q + t.len(), sets, j + 1, n, bb, fail, c);
        lemma_cat(t, lunits_insns(q + t.len(), sets, j + 1, n, bb, fail), c);
    }
}

/// A one-step lookaround's template, or its `LookEnd`'s: the cursor's
/// place (a lookbehind's length is the one pattern value in an
/// immediate, of `sub x15, x2, #len`, which JS7 leaves free), the body's
/// unit tests and a branch.
pub(crate) proof fn lemma_look1(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        1 <= l.ncl <= 256,
        super::btsim::look1_part(p, k),
    ensures
        lowered(look_insns(p, l, k, q), cx(l)),
{
    reveal(super::btsim::look_at_insns);
    let c = cx(l);
    assert(look_insns(p, l, k, q) == super::btsim::look1_insns(p, l, k, q));
    match p.insts@[k] {
        Inst::LookStart { look, .. } => {
            let cont = l.heads[k + 3];
            let (ok, no) = if look.negated {
                (l.back, cont)
            } else {
                (cont, l.back)
            };
            let behind = match look.kind {
                LookKind::Behind { max, .. } => Some(max),
                _ => None,
            };
            let w = super::btlookn::look1_wide(p, k);
            let a = look_at_insns(q, behind, no, l.ncl, l.bail, w);
            let u = lunits_insns(q + a.len(), l.ins[k + 1], 0, l.ncl, l.bail, no);
            let e = seq![b_to(q + a.len() + u.len(), ok)];
            if let Some(len) = behind {
                let a4 = seq![
                    Insn::LdrBlk { t: 11, k: super::btenc::B_FLOOR },
                    Insn::SubImm { d: 15, n: 2, imm: len },
                    Insn::CmpReg { n: 11, m: 15 },
                    bc(q + 3, Cond::Hi, no),
                ];
                assert(lowered(a4, c));
                if l.bail && w {
                    let wg = super::btlookn::wguard_insns(q + 4, len, l.ncl, no);
                    super::btlookn::lemma_wguard_lowered(q + 4, len, l.ncl, no, c);
                    lemma_cat(a4, wg, c);
                    assert(a == a4 + wg);
                } else if l.bail {
                    let s1 = seq![Insn::SubImm { d: 15, n: 2, imm: 1 }];
                    let gl = lut_insns(q + 5, super::btsim::gset(l.ncl), l.ncl, l.bail, no);
                    let s2 = seq![Insn::SubImm { d: 15, n: 2, imm: len }];
                    assert(lowered(s1, c));
                    assert(lowered(s2, c));
                    lemma_lut(q + 5, super::btsim::gset(l.ncl), l.ncl, l.bail, no, c);
                    lemma_cat(a4, s1, c);
                    lemma_cat(a4 + s1, gl, c);
                    lemma_cat(a4 + s1 + gl, s2, c);
                    assert(a == a4 + s1 + gl + s2);
                } else {
                    assert(a == a4);
                }
            }
            assert(lowered(a, c));
            lemma_lunits(q + a.len(), l.ins[k + 1], 0, l.ncl, l.bail, no, c);
            assert(lowered(e, c));
            lemma_cat(a, u, c);
            lemma_cat(a + u, e, c);
        },
        _ => {
            assert(lowered(look_insns(p, l, k, q), c));
        },
    }
}

/// A class test.
proof fn lemma_cls(pc: int, ins: Seq<bool>, n: int, yes: int, no: int, c: Ctx)
    requires
        1 <= n <= c.classes,
        n <= 256,
    ensures
        lowered(cls_insns(pc, ins, n, yes, no), c),
{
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
    lemma_chain(pc, ins, take, 0, n, to, c);
    let b = seq![b_to(pc + ch.len(), other)];
    assert(lowered(b, c));
    lemma_cat(ch, b, c);
    assert(cls_insns(pc, ins, n, yes, no) == ch + b);
}

/// A probe of the unit at the position.
proof fn lemma_probe_at(q: int, ins: Seq<bool>, n: int, bb: bool, end: int, yes: int, no: int, c: Ctx)
    requires
        1 <= n <= c.classes,
        n <= 256,
    ensures
        lowered(probe_at(q, ins, n, bb, end, yes, no), c),
{
    let a = seq![
        Insn::CmpX2X1,
        bc(q + 1, Cond::Hs, end),
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::LdrbTable { t: 9, b: 5 },
    ];
    reveal(probe_at);
    assert(lowered(a, c));
    lemma_bchk(q + 4, n, bb, c);
    lemma_cls(q + 4 + bk(bb), ins, n, yes, no, c);
    lemma_cat(a, bchk(q + 4, n, bb), c);
    lemma_cat(a + bchk(q + 4, n, bb), cls_insns(q + 4 + bk(bb), ins, n, yes, no), c);
}

/// A probe of the unit before the position.
proof fn lemma_probe_before(q: int, ins: Seq<bool>, n: int, bb: bool, yes: int, no: int, c: Ctx)
    requires
        1 <= n <= c.classes,
        n <= 256,
    ensures
        lowered(probe_before(q, ins, n, bb, yes, no), c),
{
    let a = seq![
        Insn::SubImm { d: 15, n: 2, imm: 1 },
        Insn::CmpReg { n: 15, m: 1 },
        bc(q + 2, Cond::Hs, bail_pc()),
        Insn::LdrbSubject { t: 9, m: 15 },
        Insn::LdrbTable { t: 9, b: 5 },
    ];
    reveal(probe_before);
    assert(lowered(a, c));
    lemma_bchk(q + 5, n, bb, c);
    lemma_cls(q + 5 + bk(bb), ins, n, yes, no, c);
    lemma_cat(a, bchk(q + 5, n, bb), c);
    lemma_cat(a + bchk(q + 5, n, bb), cls_insns(q + 5 + bk(bb), ins, n, yes, no), c);
}

/// `\Z`'s test.
proof fn lemma_zed(q: int, ins: Seq<bool>, n: int, bb: bool, e: int, back: int, c: Ctx)
    requires
        1 <= n <= c.classes,
        n <= 256,
    ensures
        lowered(zed_insns(q, ins, n, bb, e, back), c),
{
    let a = seq![
        Insn::CmpX2X1,
        bc(q + 1, Cond::Eq, e),
        Insn::AddImm { d: 15, n: 2, imm: 1 },
        Insn::CmpReg { n: 15, m: 1 },
        bc(q + 4, Cond::Ne, back),
    ];
    assert(lowered(a, c));
    lemma_probe_at(q + 5, ins, n, bb, back, e, back, c);
    lemma_cat(a, probe_at(q + 5, ins, n, bb, back, e, back), c);
}

/// An anchor's template.
proof fn lemma_anchor(q: int, l: BtLay, a: Anchor, ins: Seq<bool>)
    requires
        1 <= l.ncl <= 256,
    ensures
        lowered(anchor_insns(q, l, a, ins), cx(l)),
{
    let c = cx(l);
    let n = l.ncl;
    let bb = l.bail;
    let back = l.back;
    let e = q + anchor_len(a, ins, n, bb);
    match a {
        Anchor::Dollar { endonly } => {
            let h = seq![Insn::LdrBlk { t: 11, k: B_NOTEOL }, cbw(q + 1, 11, true, back)];
            assert(lowered(h, c));
            if endonly {
                let t = seq![Insn::CmpX2X1, bc(q + 3, Cond::Ne, back)];
                assert(lowered(t, c));
                lemma_cat(h, t, c);
            } else {
                lemma_zed(q + 2, ins, n, bb, e, back, c);
                lemma_cat(h, zed_insns(q + 2, ins, n, bb, e, back), c);
            }
        },
        Anchor::SubjectEndOrNewline => {
            lemma_zed(q, ins, n, bb, e, back, c);
        },
        Anchor::DollarMultiline => {
            let at_end = q + pa_len(ins, n, bb);
            lemma_probe_at(q, ins, n, bb, at_end, e, back, c);
            let t = seq![Insn::LdrBlk { t: 11, k: B_NOTEOL }, cbw(at_end + 1, 11, true, back)];
            assert(lowered(t, c));
            lemma_cat(probe_at(q, ins, n, bb, at_end, e, back), t, c);
        },
        Anchor::CircMultiline { alt_circumflex } => {
            let a2 = if alt_circumflex {
                0int
            } else {
                2int
            };
            let h = seq![
                cbx(q, 2, true, q + 4),
                Insn::LdrBlk { t: 11, k: B_NOTBOL },
                cbw(q + 2, 11, true, back),
                b_to(q + 3, e),
            ];
            let m: Seq<Insn> = if alt_circumflex {
                seq![]
            } else {
                seq![Insn::CmpX2X1, bc(q + 5, Cond::Eq, back)]
            };
            let pk = cml_pk(alt_circumflex, bb);
            let k = pk_tail(q + 4 + a2, n, bb, pk);
            let b0 = q + 4 + a2 + pkw(n, bb, pk);
            assert(lowered(h, c));
            assert(lowered(m, c));
            lemma_pk_tail(q + 4 + a2, n, bb, pk, c);
            lemma_probe_before(b0, ins, n, bb, e, back, c);
            lemma_cat(h, m, c);
            lemma_cat(h + m, k, c);
            lemma_cat(h + m + k, probe_before(b0, ins, n, bb, e, back), c);
        },
        _ => {
            assert(lowered(anchor_insns(q, l, a, ins), c));
        },
    }
}

/// A word boundary's template.
proof fn lemma_wb(q: int, l: BtLay, neg: bool, ins: Seq<bool>)
    requires
        1 <= l.ncl <= 256,
    ensures
        lowered(wb_insns(q, l, neg, ins), cx(l)),
{
    let c = cx(l);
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
    let h = seq![Insn::LdrBlk { t: 11, k: B_FLOOR }, Insn::CmpReg { n: 2, m: 11 }, bc(q + 2, Cond::Ls, bn)];
    let pb = probe_before(q + 3, ins, n, bb, bw, bn);
    let p1 = probe_at(bw, ins, n, bb, rne, req, rne);
    let p2 = probe_at(bn, ins, n, bb, req, rne, req);
    assert(lowered(h, c));
    lemma_probe_before(q + 3, ins, n, bb, bw, bn, c);
    lemma_probe_at(bw, ins, n, bb, rne, req, rne, c);
    lemma_probe_at(bn, ins, n, bb, req, rne, req, c);
    lemma_cat(h, pb, c);
    lemma_cat(h + pb, p1, c);
    lemma_cat(h + pb + p1, p2, c);
}

/// The snapshot of the variables into a frame.
pub(crate) proof fn lemma_snap(j: int, n: int, c: Ctx)
    ensures
        lowered(snap_insns(j, n), c),
    decreases n - j,
{
    if j < n {
        lemma_snap(j + 1, n, c);
        let h = seq![Insn::LdrBlk { t: 11, k: (V0 + j) as u32 }, Insn::FrStr { t: 11, k: (4 + j) as u32 }];
        assert(lowered(h, c));
        lemma_cat(h, snap_insns(j + 1, n), c);
    }
}

/// The restore of the variables from a frame.
proof fn lemma_restore(j: int, n: int, c: Ctx)
    ensures
        lowered(restore_insns(j, n), c),
    decreases n - j,
{
    if j < n {
        lemma_restore(j + 1, n, c);
        let h = seq![Insn::FrLdr { t: 11, k: (4 + j) as u32 }, Insn::StrBlk { t: 11, k: (V0 + j) as u32 }];
        assert(lowered(h, c));
        lemma_cat(h, restore_insns(j + 1, n), c);
    }
}

/// A frame push for site `s`: its `movz w11` is the site id.
pub(crate) proof fn lemma_push(q: int, s: int, l: BtLay)
    requires
        0 <= s < nsites(l),
        nsites(l) <= 1023,
    ensures
        lowered(push_insns(q, s, l), cx(l)),
{
    let c = cx(l);
    let h = seq![
        Insn::AddImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 7 },
        bc(q + 2, Cond::Hi, bail_pc()),
        Insn::FrStr { t: 13, k: 3 },
        Insn::SubsX13 { imm: l.fb as u32 },
        bc(q + 5, Cond::Lo, bail_pc()),
        Insn::Movz { t: 11, imm: s as u32 },
        Insn::FrStr { t: 11, k: 0 },
        Insn::FrStr { t: 2, k: 1 },
        Insn::FrStr { t: 14, k: 2 },
    ];
    assert((s as u32) as int == s);
    assert(lowered(h, c));
    lemma_snap(0, nv(l), c);
    let t = seq![Insn::Mov { d: 6, s: 16 }];
    assert(lowered(t, c));
    lemma_cat(h, snap_insns(0, nv(l)), c);
    lemma_cat(h + snap_insns(0, nv(l)), t, c);
}

/// A state item's store and trail charge.
proof fn lemma_store(q: int, pre: Seq<Insn>, t: u32, k: int, l: BtLay)
    requires
        lowered(pre, cx(l)),
    ensures
        lowered(store_insns(q, pre, t, k, l), cx(l)),
{
    let c = cx(l);
    let s = seq![Insn::StrBlk { t, k: k as u32 }];
    let tr = trail_insns(q + pre.len() + 1, l);
    assert(lowered(s, c));
    assert(lowered(tr, c));
    lemma_cat(pre, s, c);
    lemma_cat(pre + s, tr, c);
}

/// A state item's template.
proof fn lemma_state(p: Program<u8>, l: BtLay, k: int, q: int)
    ensures
        lowered(state_insns(p, l, k, q), cx(l)),
{
    let c = cx(l);
    let vreg = V0 + l.nslots;
    let e: Seq<Insn> = seq![];
    assert(lowered(e, c));
    match p.insts@[k] {
        Inst::Save(j) => lemma_store(q, e, 2, V0 + j, l),
        Inst::Capture { group, reg } => {
            let pre = seq![Insn::LdrBlk { t: 11, k: (vreg + reg) as u32 }];
            assert(lowered(pre, c));
            lemma_store(q, pre, 11, V0 + 2 * group, l);
            lemma_store(q + 6, e, 2, V0 + 2 * group + 1, l);
            lemma_cat(store_insns(q, pre, 11, V0 + 2 * group, l), store_insns(q + 6, e, 2, V0 + 2 * group + 1, l), c);
        },
        Inst::RegSavePos { reg } => lemma_store(q, e, 2, vreg + reg, l),
        Inst::RegSet { reg, .. } => {
            let pre = seq![Insn::LdrBlk { t: 11, k: l.dw[k] as u32 }];
            assert(lowered(pre, c));
            lemma_store(q, pre, 11, vreg + reg, l);
        },
        _ => lemma_store(q, e, 2, vstart(l), l),
    }
}

/// A backreference's template.
proof fn lemma_ref(q: int, l: BtLay, g: int, unset: bool)
    ensures
        lowered(ref_insns(q, l, g, unset), cx(l)),
{
    let c = cx(l);
    let sb = (V0 + 2 * g) as u32;
    let uu = super::btsim::ref_u(l, unset);
    let u = if uu {
        4int
    } else {
        0int
    };
    let lp = q + 10 + u;
    let ut = super::btsim::ref_ut(q, l, unset);
    let a = seq![Insn::LdrBlk { t: 15, k: sb }, Insn::LdrBlk { t: 14, k: (sb + 1) as u32 }];
    let b: Seq<Insn> = if uu {
        seq![
            Insn::AddImm { d: 11, n: 15, imm: 1 },
            cbx(q + 3, 11, false, ut),
            Insn::AddImm { d: 11, n: 14, imm: 1 },
            cbx(q + 5, 11, false, ut),
        ]
    } else {
        seq![]
    };
    let m = seq![
        Insn::CmpReg { n: 14, m: 1 },
        bc(q + 3 + u, Cond::Hi, super::btsim::ref_x(l)),
        Insn::CmpReg { n: 15, m: 14 },
        bc(q + 5 + u, Cond::Hi, l.back),
    ];
    let fit = ref_fit_insns(q + 6 + u, l);
    let lo = ref_loop_insns(lp, l);
    assert(lowered(a, c));
    assert(lowered(b, c));
    assert(lowered(m, c));
    assert(lowered(fit, c));
    assert(lowered(lo, c));
    lemma_cat(a, b, c);
    lemma_cat(a + b, m, c);
    lemma_cat(a + b + m, fit, c);
    lemma_cat(a + b + m + fit, lo, c);
}

/// A caseless backreference's template (BT-ref-i): the fold table's
/// offset is the layout's constant `FOLD`, no value of the pattern.
pub(crate) proof fn lemma_refi(q: int, l: BtLay, g: int, unset: bool)
    ensures
        lowered(refi_insns(q, l, g, unset), cx(l)),
{
    let c = cx(l);
    let t = refi_insns(q, l, g, unset);
    assert forall|j: int| 0 <= j < t.len() implies from_program_bt(#[trigger] t[j], c) by {
        let lp = q + 6 + if unset {
            4int
        } else {
            0int
        };
        let sb = (V0 + 2 * g) as u32;
        let a = seq![Insn::LdrBlk { t: 15, k: sb }, Insn::LdrBlk { t: 14, k: (sb + 1) as u32 }];
        let b: Seq<Insn> = if unset {
            seq![
                Insn::AddImm { d: 11, n: 15, imm: 1 },
                cbx(q + 3, 11, false, q + refi_len(unset, l.bail)),
                Insn::AddImm { d: 11, n: 14, imm: 1 },
                cbx(q + 5, 11, false, q + refi_len(unset, l.bail)),
            ]
        } else {
            seq![]
        };
        let m = seq![
            Insn::CmpReg { n: 14, m: 1 },
            bc(q + 3 + if unset { 4int } else { 0int }, Cond::Hi, l.back),
            Insn::CmpReg { n: 15, m: 14 },
            bc(q + 5 + if unset { 4int } else { 0int }, Cond::Hi, l.back),
        ];
        let lo = refi_loop_insns(lp, l);
        assert(t == a + b + m + lo);
        assert(lowered(a, c));
        assert(lowered(b, c));
        assert(lowered(m, c));
        assert(lowered(lo, c));
        lemma_cat(a, b, c);
        lemma_cat(a + b, m, c);
        lemma_cat(a + b + m, lo, c);
    }
}

/// A control item's template: a split's push is for its site.
proof fn lemma_ctl(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        inst_ok(p, l, k),
        nsites(l) <= 1023,
    ensures
        lowered(ctl_insns(p, l, k, q), cx(l)),
{
    reveal(inst_ok);
    let c = cx(l);
    match p.insts@[k] {
        Inst::Split { first, .. } => {
            lemma_push(q, l.site[k], l);
            let t: Seq<Insn> = if first as int != k + 1 {
                seq![b_to(q + push_len(l), l.heads[first as int])]
            } else {
                seq![]
            };
            assert(lowered(t, c));
            lemma_cat(push_insns(q, l.site[k], l), t, c);
        },
        _ => {
            assert(lowered(ctl_insns(p, l, k, q), c));
        },
    }
}

/// A repeat item's peek ([`pk_tail`]).
proof fn lemma_pk_tail(q: int, n: int, bb: bool, pk: bool, c: Ctx)
    requires
        1 <= n <= c.classes,
        n <= 256,
    ensures
        lowered(pk_tail(q, n, bb, pk), c),
{
    if pk {
        assert(pk_tail(q, n, bb, pk) == peek_insns(q, n, bb));
        assert(lowered(peek_insns(q, n, bb), c));
    } else {
        assert(lowered(pk_tail(q, n, bb, pk), c));
    }
}

/// A repeat's forward template: its push, if any, is for its site.
proof fn lemma_rep(q: int, l: BtLay, k: int, mode: RepeatMode, pk: bool)
    requires
        1 <= l.ncl <= 256,
        nsites(l) <= 1023,
        mode != RepeatMode::Possessive ==> 0 <= l.site[k] < nsites(l),
    ensures
        lowered(rep_insns(q, l, k, mode, pk), cx(l)),
{
    let c = cx(l);
    let d = l.dw[k] as u32;
    let ins = l.ins[k + 1][0];
    let u0 = ut_len(ins, l.ncl, l.bail);
    let ln = u0 + pkw(l.ncl, l.bail, pk);
    let next_head = l.heads[k + 2];
    if mode == RepeatMode::Lazy {
        let nx = q + 6 + ln + push_len(l);
        let a = seq![Insn::LdrBlk { t: 15, k: d }, cbx(q + 1, 15, false, q + 4 + u0)];
        let u = ut_insns(q + 2, ins, l.ncl, l.bail, l.back);
        let b1 = seq![Insn::SubImm { d: 15, n: 15, imm: 1 }, b_to(q + 3 + u0, q + 1)];
        let pkc = pk_tail(q + 4 + u0, l.ncl, l.bail, pk);
        let b2 = seq![Insn::LdrBlk { t: 14, k: (d + 1) as u32 }, cbx(q + 5 + ln, 14, false, nx)];
        let pu = push_insns(q + 6 + ln, l.site[k], l);
        let e = seq![b_to(nx, next_head)];
        assert(lowered(a, c));
        lemma_ut(q + 2, ins, l.ncl, l.bail, l.back, c);
        assert(lowered(b1, c));
        lemma_pk_tail(q + 4 + u0, l.ncl, l.bail, pk, c);
        assert(lowered(b2, c));
        lemma_push(q + 6 + ln, l.site[k], l);
        assert(lowered(e, c));
        lemma_cat(a, u, c);
        lemma_cat(a + u, b1, c);
        lemma_cat(a + u + b1, pkc, c);
        lemma_cat(a + u + b1 + pkc, b2, c);
        lemma_cat(a + u + b1 + pkc + b2, pu, c);
        lemma_cat(a + u + b1 + pkc + b2 + pu, e, c);
    } else {
        let done = q + 5 + ln;
        let greedy = mode == RepeatMode::Greedy;
        let nx = if greedy {
            q + 10 + ln + push_len(l)
        } else {
            q + 9 + ln
        };
        let a = seq![Insn::Mov { d: 17, s: 2 }, Insn::LdrBlk { t: 15, k: (d + 1) as u32 }, cbx(q + 2, 15, false, q + 5 + u0)];
        let u = ut_insns(q + 3, ins, l.ncl, l.bail, done);
        let b1 = seq![Insn::SubImm { d: 15, n: 15, imm: 1 }, b_to(q + 4 + u0, q + 2)];
        let pkc = pk_tail(q + 5 + u0, l.ncl, l.bail, pk);
        let b2 = seq![
            Insn::LdrBlk { t: 15, k: d },
            Insn::AddReg { d: 14, n: 17, m: 15 },
            Insn::CmpReg { n: 2, m: 14 },
            bc(q + 8 + ln, Cond::Lo, l.back),
        ];
        let g: Seq<Insn> = if greedy {
            seq![bc(q + 9 + ln, Cond::Ls, nx)] + push_insns(q + 10 + ln, l.site[k], l)
        } else {
            seq![]
        };
        let e = seq![b_to(nx, next_head)];
        assert(lowered(a, c));
        lemma_ut(q + 3, ins, l.ncl, l.bail, done, c);
        assert(lowered(b1, c));
        lemma_pk_tail(q + 5 + u0, l.ncl, l.bail, pk, c);
        assert(lowered(b2, c));
        if greedy {
            let g0 = seq![bc(q + 9 + ln, Cond::Ls, nx)];
            assert(lowered(g0, c));
            lemma_push(q + 10 + ln, l.site[k], l);
            lemma_cat(g0, push_insns(q + 10 + ln, l.site[k], l), c);
        } else {
            assert(lowered(g, c));
        }
        assert(lowered(e, c));
        lemma_cat(a, u, c);
        lemma_cat(a + u, b1, c);
        lemma_cat(a + u + b1, pkc, c);
        lemma_cat(a + u + b1 + pkc, b2, c);
        lemma_cat(a + u + b1 + pkc + b2, g, c);
        lemma_cat(a + u + b1 + pkc + b2 + g, e, c);
    }
}

/// A group's start or end (BT-group, `btsim::group_insns`): a mark's
/// push for its site, and the scans' and checks' compares with a site id
/// (a mark bound, `m0`, `l0` or `l0 - 1`, below the site count, or a
/// lookaround's site); a lookbehind's length offsets the cursor, as a
/// one-step lookbehind's does.
pub(crate) proof fn lemma_group(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        inst_ok(p, l, k),
        nsites(l) <= 1023,
        1 <= l.ncl <= 256,
        p.insts@[k] is AtomicStart || p.insts@[k] is AtomicEnd || ((p.insts@[k] is LookStart || p.insts@[k] is LookEnd)
            && !super::btsim::look1_part(p, k)),
        p.insts@[k] is LookStart || !super::btnapl::own_n(p, l, k),
    ensures
        lowered(super::btsim::group_insns(p, l, k, q), cx(l)),
{
    reveal(inst_ok);
    // BT-napl: a non-atomic lookaround's start is laid out as a group's.
    assert(super::btsim::group_ok(p, l, k) || super::btnapl::start_ok(p, l, k));
    let c = cx(l);
    let t = super::btsim::group_insns(p, l, k, q);
    let pl = push_len(l);
    // BT-link S2: the link's load before a mark's push.
    let r = super::btsim::rk(l);
    let ld = super::btsim::lk_ld(l);
    assert(lowered(ld, c));
    match p.insts@[k] {
        Inst::AtomicStart => {
            lemma_push(q + r, l.site[k], l);
            let tl = seq![b_to(q + r + pl, l.heads[k + 1])];
            assert(lowered(tl, c));
            lemma_cat(ld, push_insns(q + r, l.site[k], l), c);
            lemma_cat(ld + push_insns(q + r, l.site[k], l), tl, c);
        },
        Inst::LookStart { look, end, .. } => {
            match look.kind {
                LookKind::Behind { max, .. } => if super::btsim::gwide(l, max) {
                    // BT-lbu-c: with the wide guard.
                    reveal(super::btsim::gwide_insns);
                    let no = super::btsim::gno(p, l, k);
                    let g = super::btsim::gbehind_insns(q, max, no);
                    let wg = super::btlookn::wguard_insns(q + 6, max, l.ncl, no);
                    let o = 6 + super::btlookn::wguard_len(max as int, l.ncl);
                    let ps = push_insns(q + o + r, l.site[k], l);
                    let p0 = q + o + r + pl;
                    let mv = super::btsim::gmove_insns(p0);
                    let tl = seq![b_to(p0 + 5, l.heads[k + 1])];
                    assert(lowered(g, c));
                    assert(lowered(mv, c));
                    assert(lowered(tl, c));
                    super::btlookn::lemma_wguard_lowered(q + 6, max, l.ncl, no, c);
                    lemma_push(q + o + r, l.site[k], l);
                    lemma_cat(g, wg, c);
                    lemma_cat(g + wg, ld, c);
                    lemma_cat(g + wg + ld, ps, c);
                    lemma_cat(g + wg + ld + ps, mv, c);
                    lemma_cat(g + wg + ld + ps + mv, tl, c);
                } else {
                    let no = super::btsim::gno(p, l, k);
                    let g = super::btsim::gbehind_insns(q, max, no);
                    let p0 = q + 6 + r + pl;
                    let ps = push_insns(q + 6 + r, l.site[k], l);
                    let mv = super::btsim::gmove_insns(p0);
                    let tl = seq![b_to(p0 + 5, l.heads[k + 1])];
                    assert(lowered(g, c));
                    assert(lowered(mv, c));
                    assert(lowered(tl, c));
                    lemma_push(q + 6 + r, l.site[k], l);
                    lemma_cat(g, ld, c);
                    lemma_cat(g + ld, ps, c);
                    lemma_cat(g + ld + ps, mv, c);
                    lemma_cat(g + ld + ps + mv, tl, c);
                },
                _ => {
                    lemma_push(q + r, l.site[k], l);
                    let tl = seq![b_to(q + r + pl, l.heads[k + 1])];
                    assert(lowered(tl, c));
                    lemma_cat(ld, push_insns(q + r, l.site[k], l), c);
                    lemma_cat(ld + push_insns(q + r, l.site[k], l), tl, c);
                },
            }
        },
        _ => {
            let atomic = p.insts@[k] is AtomicEnd;
            let bound = if atomic {
                l.m0
            } else {
                l.l0
            };
            let sc = super::btsim::scan_insns(q, l, bound);
            assert(lowered(sc, c));
            // BT-link S2: the link's reload past the scan is in `rest`.
            assert(lowered(super::btsim::lk_rl(l), c));
            let rest = t.subrange(7, t.len() as int);
            assert(t =~= sc + rest);
            assert(lowered(rest, c));
            lemma_cat(sc, rest, c);
        },
    }
}

/// A condition's group tests (BT-cond).
pub(crate) proof fn lemma_clist(a: int, gs: Seq<u32>, i: int, yes: int, no: int, c: Ctx)
    ensures
        lowered(super::btsim::clist_insns(a, gs, i, yes, no), c),
    decreases gs.len() - i,
{
    if 0 <= i < gs.len() {
        let h = super::btsim::cgrp_insns(a, gs[i] as int, i == gs.len() - 1, yes, no);
        assert(lowered(h, c));
        lemma_clist(a + 6, gs, i + 1, yes, no, c);
        lemma_cat(h, super::btsim::clist_insns(a + 6, gs, i + 1, yes, no), c);
    } else {
        assert(super::btsim::clist_insns(a, gs, i, yes, no) =~= Seq::<Insn>::empty());
    }
}

/// A duplicate-name reference's group tests (BT-reflist), BT-cond's.
pub(crate) proof fn lemma_rsel(a: int, gs: Seq<u32>, i: int, yes: int, c: Ctx)
    ensures
        lowered(super::btsim::rsel_insns(a, gs, i, yes), c),
    decreases gs.len() - i,
{
    if 0 <= i < gs.len() - 1 {
        let h = super::btsim::cgrp_insns(a, gs[i] as int, false, yes, a + 6);
        assert(lowered(h, c));
        lemma_rsel(a + 6, gs, i + 1, yes, c);
        lemma_cat(h, super::btsim::rsel_insns(a + 6, gs, i + 1, yes), c);
    } else {
        assert(super::btsim::rsel_insns(a, gs, i, yes) =~= Seq::<Insn>::empty());
    }
}

/// A duplicate-name reference's template (BT-reflist): its group tests,
/// then the last group's backreference.
proof fn lemma_reflist(q: int, l: BtLay, gs: Seq<u32>, unset: bool)
    ensures
        lowered(super::btsim::reflist_insns(q, l, gs, unset), cx(l)),
{
    let r0 = q + super::btsim::rsel_len(gs.len() as int);
    let sel = super::btsim::rsel_insns(q, gs, 0, r0 + 2);
    lemma_rsel(q, gs, 0, r0 + 2, cx(l));
    lemma_ref(r0, l, gs.last() as int, unset);
    lemma_cat(sel, ref_insns(r0, l, gs.last() as int, unset), cx(l));
}

/// An instruction's template: its charge and its body. On a prover of its
/// own: on #1701's tree the module's shared query put it at 55.4% of its
/// rlimit, too near the limit for arm64.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_tmpl(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        inst_ok(p, l, k),
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] inst_ok(p, l, j),
        1 <= l.ncl <= 256,
        nsites(l) <= 1023,
    ensures
        lowered(tmpl(p, l, k), cx(l)),
{
    hide(body_insns);
    reveal(tmpl);
    let c = cx(l);
    let h = l.heads[k];
    let q = h + chg_len(l.chg[k]);
    assert(lowered(chg_insns(h, l.chg[k]), c));
    // The body, in two halves on provers of their own (#2454: after #2438
    // this lemma used 64.2% of its rlimit on arm64).
    if tmpl_a(p, k) {
        lemma_body_a(p, l, k, q);
    } else {
        lemma_body_b(p, l, k, q);
    }
    lemma_cat(chg_insns(h, l.chg[k]), body_insns(p, l, k, q), c);
}

/// [`lemma_tmpl`]'s first half: `.` under CRLF, and the control, state,
/// repeat, reference, anchor and group-boundary instructions.
pub(crate) open spec fn tmpl_a(p: Program<u8>, k: int) -> bool {
    super::btcrlf::crlf_inst(p, p.insts@[k]) || match p.insts@[k] {
        Inst::Split { .. } | Inst::Jump(_) | Inst::Fail | Inst::Callout(_) | Inst::Match | Inst::SetStart
        | Inst::Save(_) | Inst::Capture { .. } | Inst::RegSavePos { .. } | Inst::RegSet { .. }
        | Inst::RepeatOne { .. } | Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::Assert(_)
        | Inst::WordBoundary { .. } | Inst::LookStart { .. } | Inst::LookEnd | Inst::AtomicStart
        | Inst::AtomicEnd => true,
        _ => false,
    }
}

/// [`lemma_tmpl`]'s body for a [`tmpl_a`] instruction.
#[verifier::spinoff_prover]
proof fn lemma_body_a(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        inst_ok(p, l, k),
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] inst_ok(p, l, j),
        1 <= l.ncl <= 256,
        nsites(l) <= 1023,
        q == l.heads[k] + chg_len(l.chg[k]),
        tmpl_a(p, k),
    ensures
        lowered(body_insns(p, l, k, q), cx(l)),
{
    // BT-atomic-u: headroom only; a group's arm is `lemma_group`'s, which
    // takes `inst_ok` itself.
    hide(super::btsim::group_ok);
    // BT-mark part 3: a verb's arm is `lemma_verb_lowered`'s.
    hide(super::btsim::verb_ok);
    // BT-skipname: so is a `(*SKIP:NAME)`'s.
    hide(super::btskipn::skipn_ok);
    reveal(inst_ok);
    let c = cx(l);
    // `.` under CRLF (BT-crlf), apart from the match: headroom.
    if super::btcrlf::crlf_inst(p, p.insts@[k]) {
        super::btcrlf::lemma_crlf_lowered(q, l.back, c);
    } else {
    match p.insts@[k] {
        Inst::Split { .. } | Inst::Jump(_) | Inst::Fail | Inst::Callout(_) => lemma_ctl(p, l, k, q),
        Inst::Match => assert(lowered(match_insns(q, l), c)),
        Inst::SetStart | Inst::Save(_) | Inst::Capture { .. } | Inst::RegSavePos { .. } | Inst::RegSet { .. } =>
            lemma_state(p, l, k, q),
        // A `\R` repeat (BT-R-rep).
        Inst::RepeatOne { mode, .. } => if p.insts@[k + 1] is AnyNewline {
            super::btnlrep::lemma_nlrep_lowered(q, l, k, mode, super::btnl::nl_uni(p))
        } else if p.insts@[k + 1] is NlWide {
            // A repeat of the view's UTF `\R` (BT-R-rep-utf).
            super::btnlu2::lemma_nlrepv_lowered(q, l, k, mode, super::btnl::nl_uni(p))
        } else if p.insts@[k + 1] is ExtGrapheme {
            // A `\X` repeat (BT-X-rep).
            super::btxgrep::lemma_xgrep_lowered(q, l, k, mode)
        } else if super::btreplit::rlit_at(p, k) {
            // A repeated literal (BT-rep-lit).
            super::btreplit::lemma_rlit_lowered(q, l, k, mode, super::btreplit::rlit_lit(p, k))
        } else if super::btpropwr::pwrep_at(p, k) {
            // A possessive UTF property repeat (BT-propw).
            super::btpropwr::lemma_pwr_lowered(
                q,
                l.dw[k] as u32,
                l.ins[k + 1][0],
                l.ncl,
                super::btpropwr::pwrep_set(p, k),
                l.back,
                l.heads[k + 2],
                c,
            )
        } else {
            lemma_rep(q, l, k, mode, peeks(p.insts@[k + 1], l.bail))
        },
        Inst::Backref { group, caseless } => if caseless {
            lemma_refi(q, l, group as int, unset_ok(p))
        } else {
            lemma_ref(q, l, group as int, unset_ok(p))
        },
        // A duplicate-name reference (BT-reflist).
        Inst::BackrefList { list, caseless } => if caseless {
            super::btreflisti::lemma_reflisti_lowered(q, l, super::btsim::ref_groups(p, list), unset_ok(p))
        } else {
            lemma_reflist(q, l, super::btsim::ref_groups(p, list), unset_ok(p))
        },
        Inst::Assert(a) => lemma_anchor(q, l, a, l.ins[k][0]),
        Inst::WordBoundary { negated } => lemma_wb(q, l, negated, l.ins[k][0]),
        // A lookaround's or an atomic group's start or end (headroom,
        // BT-vlb).
        Inst::LookStart { .. } | Inst::LookEnd | Inst::AtomicStart | Inst::AtomicEnd =>
            super::btvlb::lemma_look_body_lowered(p, l, k, q),
        _ => {},
    }
    }
}

/// [`lemma_tmpl`]'s body for an instruction that is not [`tmpl_a`]'s.
#[verifier::spinoff_prover]
proof fn lemma_body_b(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        inst_ok(p, l, k),
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] inst_ok(p, l, j),
        1 <= l.ncl <= 256,
        nsites(l) <= 1023,
        q == l.heads[k] + chg_len(l.chg[k]),
        !tmpl_a(p, k),
    ensures
        lowered(body_insns(p, l, k, q), cx(l)),
{
    hide(super::btsim::group_ok);
    hide(super::btsim::verb_ok);
    hide(super::btskipn::skipn_ok);
    reveal(inst_ok);
    let c = cx(l);
    match p.insts@[k] {
        // A condition (BT-cond): slot loads, adds and branches, no
        // immediate of the pattern but the slots' offsets.
        // A recursion condition (BT-cond-R): its own template, whose
        // immediates are the call sites' numbers.
        Inst::Cond { .. } if crate::vm::spec::cond_r_inst(p.insts@[k]) => {
            assert forall|j: int| 0 <= j < p.insts@.len() && p.insts@[j] is Recurse implies 0 <= #[trigger] l.site[j]
                < nsites(l) by {
                assert(inst_ok(p, l, j));
            }
            super::btcondr::lemma_condr_lowered(p, l, k, q);
        },
        Inst::Cond { cond, no } => {
            let gs = super::btsim::cond_groups(p, cond);
            lemma_clist(q, gs, 0, q + super::btsim::cond_len(gs.len() as int), l.heads[no as int], c);
        },
        // A counted group's test (BT-count): register and data word
        // loads, compares, branches and its push for its site.
        Inst::Repeat { greedy, exit, .. } => {
            let t = super::btsim::count_insns(p, l, k, q);
            let ts = t.subrange(0, 7);
            let pu = push_insns(q + 7, l.site[k], l);
            let tl: Seq<Insn> = if greedy {
                seq![]
            } else {
                seq![b_to(q + 7 + push_len(l), l.heads[exit as int])]
            };
            assert(t =~= ts + pu + tl);
            assert(lowered(ts, c));
            lemma_push(q + 7, l.site[k], l);
            assert(lowered(tl, c));
            lemma_cat(ts, pu, c);
            lemma_cat(ts + pu, tl, c);
        },
        // An empty-iteration check and a count's increment (BT-count):
        // loads, a compare, branches, an add of one and a store.
        Inst::NullCheck { .. } => assert(lowered(body_insns(p, l, k, q), c)),
        Inst::RegIncr { .. } => assert(lowered(body_insns(p, l, k, q), c)),
        // A script run's check (BT-sr): its register's load, a compare,
        // branches, the charge and an add of one.
        Inst::ScriptRun { reg } => if l.bail { super::btsru::lemma_sru_lowered(q, l, reg as int) } else { super::btsr::lemma_sr_lowered(q, l, reg as int) },
        // A call and a called group's end (BT-recurse): the sites' compares
        // and the push's site, all below the sites.
        Inst::Recurse { .. } | Inst::GroupEnd { .. } => super::btreccert::lemma_rec_lowered(p, l, k, q),
        // A lone `\R` (BT-R).
        Inst::AnyNewline => super::btnl::lemma_nl_lowered(q, l.back, super::btnl::nl_uni(p), c),
        // The native view's `LiteralAlt` (BT-wide).
        Inst::LiteralAlt { first, count } => {
            super::btwide::lemma_lalt_body(p, l, k);
            super::btwide::lemma_lalt_lowered(q, p.literals@, first, count, l.back, c);
        },
        Inst::BackrefWide { .. } => super::btrefw::lemma_refw_body_lowered(p, l, k, q),
        // The native view's `AnyWide` (BT-wany).
        Inst::AnyWide { .. } => super::btwany::lemma_wany_body_lowered(p, l, k, q, c),
        // The native view's `NlWide` (BT-R-utf).
        Inst::NlWide => super::btnlu::lemma_nlw_body_lowered(p, l, k, q, c),
        Inst::PropWide { .. } => {
            super::btpropw::lemma_body_pw_eq(p, l, k, q);
            super::btpropw::lemma_pw_body_lowered(p, l, k, q, c);
        },
        // A lone `\X` (BT-X).
        Inst::ExtGrapheme => super::btxg::lemma_xg_lowered(q, l.back, l.bail, c),
        // An `(*ACCEPT)` (BT-accept): the match test's, or the scan's and
        // its lookaround's site's compares and the frame's words.
        Inst::Verb { .. } if crate::vm::spec::accept_at(p, k) => {
            reveal(inst_ok);
            assert(super::btsim::accept_ok(p, l, k));
            let t = super::btsim::accept_insns(p, l, k, q);
            assert(body_insns(p, l, k, q) == t);
            if l.dw[k] == k && !super::btsim::acc_norec(p) {
                lemma_acc_rec_lowered(p, l, q);
            } else if l.dw[k] == k {
                assert(lowered(super::btsim::acc_top_insns(q, l), c));
            } else {
                let sc = super::btsim::scan_insns(q, l, super::btnapla::acc_t(l));
                assert(lowered(sc, c));
                let rest = t.subrange(7, t.len() as int);
                assert(t =~= sc + rest);
                assert(lowered(rest, c));
                lemma_cat(sc, rest, c);
            }
        },
        Inst::Verb { .. } => {
            assert(body_insns(p, l, k, q) == super::btsim::verb_insns(p, l, k, q));
            lemma_verb_lowered(p, l, k, q);
        },
        _ => {
            let ub = super::btnarrow::ibail(p, l, k);
            let u = units_insns(q, l.ins[k], 0, l.ncl, ub, l.back);
            let pk = pk_insns(p.insts@[k], q + u.len(), l.ncl, l.bail);
            lemma_units(q, l.ins[k], 0, l.ncl, ub, l.back, c);
            if peeks(p.insts@[k], l.bail) {
                let qk = q + u.len();
                assert(pk == peek_insns(qk, l.ncl, l.bail));
                lemma_pk_tail(qk, l.ncl, l.bail, true, c);
            } else {
                assert(pk =~= Seq::<Insn>::empty());
                assert(lowered(pk, c));
            }
            lemma_cat(u, pk, c);
        },
    }
}

/// [`lemma_tmpl`]'s verb arm, on a prover of its own (BT-mark part 3,
/// headroom): a mark-setting verb's store (loads, stores and the
/// trail's charge, no immediate of the pattern), then the push.
#[verifier::spinoff_prover]
proof fn lemma_verb_lowered(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        inst_ok(p, l, k),
        p.insts@[k] is Verb,
        !crate::vm::spec::accept_at(p, k),
        nsites(l) <= 1023,
    ensures
        lowered(super::btsim::verb_insns(p, l, k, q), cx(l)),
{
    let c = cx(l);
    reveal(inst_ok);
    assert(super::btsim::verb_ok(p, l, k) || super::btskipn::skipn_ok(p, l, k));
    reveal(super::btsim::verb_insns);
    // BT-recurse-then (#2423): the link's load before the push.
    let r = super::btsim::rk(l);
    let ld = super::btsim::lk_ld(l);
    assert(lowered(ld, c));
    if crate::vm::spec::mark_name(p, k) is Some {
        let m = super::btsim::mark_insns(p, l, k, q);
        let tl = seq![b_to(q + 7 + r + push_len(l), l.heads[k + 1])];
        assert(lowered(m, c));
        lemma_push(q + 7 + r, l.site[k], l);
        assert(lowered(tl, c));
        lemma_cat(m, ld, c);
        lemma_cat(m + ld, push_insns(q + 7 + r, l.site[k], l), c);
        lemma_cat(m + ld + push_insns(q + 7 + r, l.site[k], l), tl, c);
    } else {
        let tl = seq![b_to(q + r + push_len(l), l.heads[k + 1])];
        lemma_push(q + r, l.site[k], l);
        assert(lowered(tl, c));
        lemma_cat(ld, push_insns(q + r, l.site[k], l), c);
        lemma_cat(ld + push_insns(q + r, l.site[k], l), tl, c);
    }
}

/// A site's resume template: its push is for its site.
pub(crate) proof fn lemma_resume(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        0 <= l.site[k] < nsites(l),
        inst_ok(p, l, k),
        1 <= l.ncl <= 256,
        nsites(l) <= 1023,
    ensures
        lowered(resume_insns(p, l, k), cx(l)),
{
    reveal(resume_insns);
    let c = cx(l);
    let q0 = l.res[l.site[k]];
    match p.insts@[k] {
        // A `\R` repeat (BT-R-rep).
        Inst::RepeatOne { .. } if p.insts@[k + 1] is AnyNewline => super::btnlrep::lemma_nlrep_res_lowered(q0, l, k),
        // A repeat of the view's UTF `\R` (BT-R-rep-utf).
        Inst::RepeatOne { .. } if p.insts@[k + 1] is NlWide => super::btnlu2::lemma_nlrepw_res_lowered(q0, l, k),
        // A `\X` repeat (BT-X-rep).
        Inst::RepeatOne { .. } if p.insts@[k + 1] is ExtGrapheme => super::btxgrep::lemma_xgrep_res_lowered(p, q0, l, k),
        // A repeated literal (BT-rep-lit).
        Inst::RepeatOne { .. } if super::btreplit::rlit_at(p, k) => super::btreplit::lemma_rlit_res_lowered(q0, l, k, super::btreplit::rlit_lit(p, k).len() as int),
        Inst::RepeatOne { max, mode, .. } => {
            let ch = chg_insns(q0, 1);
            assert(lowered(ch, c));
            let q = q0 + 2;
            let ins = l.ins[k + 1][0];
            let u0 = ut_len(ins, l.ncl, l.bail);
            let pk = peeks(p.insts@[k + 1], l.bail);
            let ln = u0 + pkw(l.ncl, l.bail, pk);
            if mode == RepeatMode::Lazy {
                let bounded = max != u32::MAX;
                let p0 = q + 1 + ln + if bounded {
                    2int
                } else {
                    0int
                };
                let cont = p0 + push_len(l);
                let a = seq![cbx(q, 14, false, bail_pc())];
                let u = ut_insns(q + 1, ins, l.ncl, l.bail, l.back);
                let pkc = pk_tail(q + 1 + u0, l.ncl, l.bail, pk);
                let b: Seq<Insn> = if bounded {
                    seq![Insn::SubImm { d: 14, n: 14, imm: 1 }, cbx(q + 2 + ln, 14, false, cont)]
                } else {
                    seq![]
                };
                let pu = push_insns(p0, l.site[k], l);
                let e = seq![b_to(cont, l.heads[k + 2])];
                assert(lowered(a, c));
                lemma_ut(q + 1, ins, l.ncl, l.bail, l.back, c);
                lemma_pk_tail(q + 1 + u0, l.ncl, l.bail, pk, c);
                assert(lowered(b, c));
                lemma_push(p0, l.site[k], l);
                assert(lowered(e, c));
                lemma_cat(a, u, c);
                lemma_cat(a + u, pkc, c);
                lemma_cat(a + u + pkc, b, c);
                lemma_cat(a + u + pkc + b, pu, c);
                lemma_cat(a + u + pkc + b + pu, e, c);
                lemma_cat(ch, a + u + pkc + b + pu + e, c);
            } else {
                let cont = q + 5 + push_len(l);
                let a = seq![
                    Insn::CmpReg { n: 2, m: 14 },
                    bc(q + 1, Cond::Ls, bail_pc()),
                    Insn::SubX2 { t: 2 },
                    Insn::CmpReg { n: 2, m: 14 },
                    bc(q + 4, Cond::Ls, cont),
                ];
                let pu = push_insns(q + 5, l.site[k], l);
                let e = seq![b_to(cont, l.heads[k + 2])];
                assert(lowered(a, c));
                lemma_push(q + 5, l.site[k], l);
                assert(lowered(e, c));
                lemma_cat(a, pu, c);
                lemma_cat(a + pu, e, c);
                lemma_cat(ch, a + pu + e, c);
            }
        },
        // A closed marker's frame (BT-napl) or a retry (BT-vlb).
        Inst::LookEnd | Inst::Match => super::btnapl::lemma_lres_lowered(p, l, k, q0),
        // A verb's frame (BT-verbs): the boundary's site, compared.
        Inst::Verb { .. } => {
            lemma_resume_verb(p, l, k);
        },
        _ => {
            assert(lowered(resume_insns(p, l, k), c));
        },
    }
}

/// An `(*ACCEPT)`'s template at the top level in a program with recursion
/// at `q` (BT-accept-rec, #1771, `btsim::acc_rec_insns`), on a prover of
/// its own: the scan's compares with the recursion's sites, below the
/// layout's, the repush loop's charge and the match test's words.
#[verifier::spinoff_prover]
proof fn lemma_acc_rec_lowered(p: Program<u8>, l: BtLay, q: int)
    requires
        super::btsim::acc_rec_ok(p, l),
        1 <= l.ncl <= 256,
        nsites(l) <= 1023,
    ensures
        lowered(super::btsim::acc_rec_insns(q, l, l.heads[super::btsim::acc_tgt(p, l)]), cx(l)),
{
    let c = cx(l);
    let to = l.heads[super::btsim::acc_tgt(p, l)];
    reveal(super::btsim::acc_rec_insns);
    let a = super::btsim::vlv_insns();
    let sr = super::btrecurse::scan_round(q + 3, l, q + 25);
    let rp = super::btsim::repush_insns(q + 20, l);
    let mid = seq![b_to(q + 24, to), Insn::LdrBlk { t: 15, k: B_ZERO }, Insn::SubImm { d: 15, n: 15, imm: 1 }];
    let rl = super::btrecurse::repush_loop(q + 27, l, q + 37);
    let at = super::btsim::acc_top_insns(q + 37, l);
    assert(l.c0 < nsites(l) && l.e0 < nsites(l) && l.m0 - 1 < nsites(l) && l.m0 >= 1);
    assert(lowered(a, c));
    assert(lowered(sr, c));
    assert(lowered(rp, c));
    assert(lowered(mid, c));
    assert(lowered(rl, c));
    assert(lowered(at, c));
    lemma_cat(a, sr, c);
    lemma_cat(a + sr, rp, c);
    lemma_cat(a + sr + rp, mid, c);
    lemma_cat(a + sr + rp + mid, rl, c);
    lemma_cat(a + sr + rp + mid + rl, at, c);
    assert(super::btsim::acc_rec_insns(q, l, to) == a + sr + rp + mid + rl + at);
}

/// [`lemma_resume`]'s verb arm, on a prover of its own: the boundary's
/// site, compared; in a program with recursion (BT-recurse-v), the scan's
/// compares with the recursion's sites, below the layout's.
#[verifier::spinoff_prover]
proof fn lemma_resume_verb(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        0 <= l.site[k] < nsites(l),
        inst_ok(p, l, k),
        p.insts@[k] is Verb,
        1 <= l.ncl <= 256,
        nsites(l) <= 1023,
    ensures
        lowered(resume_insns(p, l, k), cx(l)),
{
    reveal(resume_insns);
    if crate::vm::spec::skip_named(p, k) is Some {
        // BT-skipname (`btskipn::lemma_skipn_lowered`), on its own.
        super::btskipn::lemma_skipn_lowered(p, l, k);
        return;
    }
    reveal(inst_ok);
    let c = cx(l);
    let q0 = l.res[l.site[k]];
    assert(super::btsim::verb_ok(p, l, k));
    let vk = crate::vm::spec::verb_kind_m(p, k);
    if super::btscope::vscope_m(p, l.ctx, k) >= 0 {
        assert(0 <= l.site[l.dw[k]] < nsites(l));
        // BT-recurse-then (#2423): the link's reload past the scan.
        assert(lowered(super::btsim::lk_rl(l), c));
    } else if !(vk == Some(crate::vm::spec::VerbKind::Branch) || vk == Some(crate::vm::spec::VerbKind::GroupEnd)
        || vk == Some(crate::vm::spec::VerbKind::Mark)) && !crate::vm::spec::no_recurse(p) {
        let q = q0 + 2;
        let skip = vk == Some(crate::vm::spec::VerbKind::Skip);
        let a = super::btsim::vlv_insns();
        let sr = super::btrecurse::scan_round(q + 3, l, q + 25);
        let rp = super::btsim::repush_insns(q + 20, l);
        let bb = seq![b_to(q + 24, l.back)];
        let ve = super::btsim::vend_insns(q + 25, skip, l.dw[k]);
        assert(l.c0 < nsites(l) && l.e0 < nsites(l) && l.m0 - 1 < nsites(l) && l.m0 >= 1);
        assert(lowered(a, c));
        assert(lowered(sr, c));
        assert(lowered(rp, c));
        assert(lowered(bb, c));
        assert(lowered(ve, c));
        lemma_cat(a, sr, c);
        lemma_cat(a + sr, rp, c);
        lemma_cat(a + sr + rp, bb, c);
        lemma_cat(a + sr + rp + bb, ve, c);
        assert(super::btsim::vrec_insns(q, l, skip, l.dw[k]) == a + sr + rp + bb + ve);
        let ch = chg_insns(q0, 1);
        assert(lowered(ch, c));
        lemma_cat(ch, a + sr + rp + bb + ve, c);
        assert(resume_insns(p, l, k) == ch + super::btsim::vrec_insns(q, l, skip, l.dw[k]));
    }
    assert(lowered(resume_insns(p, l, k), c));
}

/// The backtrack routine's site dispatch's search tree over `lo..hi`
/// compares site ids.
proof fn lemma_tree(pc: int, lo: int, hi: int, x: int, l: BtLay)
    requires
        0 <= lo <= hi <= nsites(l) <= 1023,
    ensures
        lowered(super::btsim::disp_tree(pc, lo, hi, x, l), cx(l)),
    decreases hi - lo,
{
    if lo < hi {
        let mid = (lo + hi) / 2;
        let left = pc + 4 * (hi - mid);
        lemma_tree(pc + 3, mid + 1, hi, x, l);
        lemma_tree(left, lo, mid, x, l);
        let h = seq![Insn::CmpImm { n: 9, imm: mid as u32 }, bc(pc + 1, Cond::Eq, l.res[mid]), bc(pc + 2, Cond::Lo, left)];
        assert((mid as u32) as int == mid);
        assert(lowered(h, cx(l)));
        let rt = super::btsim::disp_tree(pc + 3, mid + 1, hi, x, l);
        lemma_cat(h, rt, cx(l));
        lemma_cat(h + rt, super::btsim::disp_tree(left, lo, mid, x, l), cx(l));
        assert(super::btsim::disp_tree(pc, lo, hi, x, l) == h + rt + super::btsim::disp_tree(left, lo, mid, x, l));
    } else {
        assert(lowered(seq![b_to(pc, x)], cx(l)));
    }
}

/// The backtrack routine's site dispatch compares site ids.
proof fn lemma_disp(pc: int, l: BtLay)
    requires
        nsites(l) <= 1023,
    ensures
        lowered(disp_insns(pc, l), cx(l)),
{
    if super::btsim::disp_is_chain(l) {
        lemma_dchain(pc, 0, l);
    } else {
        lemma_tree(pc, 0, nsites(l), pc + super::btsim::disp_len(l), l);
    }
}

/// The backtrack routine's site dispatch's chain from site `s` compares
/// site ids.
proof fn lemma_dchain(pc: int, s: int, l: BtLay)
    requires
        nsites(l) <= 1023,
    ensures
        lowered(super::btsim::disp_chain(pc, s, l), cx(l)),
    decreases nsites(l) - s,
{
    if s < nsites(l) && s >= 0 {
        lemma_dchain(pc + 2, s + 1, l);
        let h = seq![Insn::CmpImm { n: 9, imm: s as u32 }, bc(pc + 1, Cond::Eq, l.res[s])];
        assert((s as u32) as int == s);
        assert(lowered(h, cx(l)));
        lemma_cat(h, super::btsim::disp_chain(pc + 2, s + 1, l), cx(l));
    }
}

/// A run of block stores.
proof fn lemma_fill(k0: int, n: int, c: Ctx)
    ensures
        lowered(fill_insns(k0, n), c),
{
}

/// The skip: the last start's load, the vector scan (no immediate of the
/// pattern's: its range's constants are data past the class map) and the
/// per-unit loop.
proof fn lemma_skip(q: int, l: BtLay)
    requires
        0 <= l.ncl <= 256,
    ensures
        lowered(skip_insns(q, l), cx(l)),
{
    let c = cx(l);
    if l.skip.len() != 0 {
        let t = q + 1 + vec_len(l);
        let a = seq![Insn::LdrBlk { t: 11, k: B_HI }];
        reveal(vs_insns);
        let vs = vs_insns(q + 1, l);
        assert(lowered(a, c));
        assert(lowered(vs, c));
        lemma_scal(t, l);
        lemma_cat(a, vs, c);
        lemma_cat(a + vs, scal_insns(t, l), c);
    }
}

/// The skip's per-unit loop: its class chain compares class indices.
proof fn lemma_scal(t: int, l: BtLay)
    requires
        0 <= l.ncl <= 256,
    ensures
        lowered(scal_insns(t, l), cx(l)),
{
    let c = cx(l);
    let n = l.ncl;
    let take = takes(l.skip, n);
    let rej = srej(t, l);
    let go = rej + 2;
    let a = seq![
        Insn::CmpX2X1,
        bc(t + 1, Cond::Hs, nomatch_pc()),
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::LdrbTable { t: 9, b: 5 },
    ];
    let to = if take {
        go
    } else {
        rej
    };
    let ch = chain_insns(t + 4, l.skip, take, 0, n, to);
    let b: Seq<Insn> = if take {
        seq![]
    } else {
        seq![b_to(rej - 1, go)]
    };
    let e = seq![
        Insn::AddX2,
        b_to(rej + 1, t),
        Insn::CmpReg { n: 2, m: 11 },
        bc(go + 1, Cond::Hi, nomatch_pc()),
        Insn::SubsW8 { imm: 1 },
        bc(go + 3, Cond::Lo, bail_pc()),
    ];
    assert(lowered(a, c));
    lemma_chain(t + 4, l.skip, take, 0, n, to, c);
    assert(lowered(b, c));
    assert(lowered(e, c));
    lemma_cat(a, ch, c);
    lemma_cat(a + ch, b, c);
    lemma_cat(a + ch + b, e, c);
    assert(scal_insns(t, l) == a + ch + b + e);
}

/// A start's setup.
proof fn lemma_start(q: int, l: BtLay)
    ensures
        lowered(start_insns(q, l), cx(l)),
{
    let c = cx(l);
    let a = seq![
        Insn::StrBlk { t: 2, k: B_AT },
        Insn::StrBlk { t: 2, k: vstart(l) as u32 },
        Insn::LdrBlk { t: 11, k: B_UNSET },
    ];
    let mk = super::btsim::mk(l);
    let f1 = fill_insns(V0 as int, l.nslots);
    let fm = fill_insns(super::btsim::vmark(l), mk);
    let b = seq![Insn::LdrBlk { t: 11, k: B_ZERO }];
    let f2 = fill_insns(V0 + l.nslots, l.nregs);
    let e = seq![b_to(q + 4 + l.nslots + l.nregs + mk, head0_pc())];
    assert(lowered(a, c));
    lemma_fill(V0 as int, l.nslots, c);
    // BT-mark part 3: the mark's store.
    lemma_fill(super::btsim::vmark(l), mk, c);
    assert(lowered(b, c));
    lemma_fill(V0 + l.nslots, l.nregs, c);
    assert(lowered(e, c));
    lemma_cat(a, f1, c);
    lemma_cat(a + f1, fm, c);
    lemma_cat(a + f1 + fm, b, c);
    lemma_cat(a + f1 + fm + b, f2, c);
    lemma_cat(a + f1 + fm + b + f2, e, c);
}

/// The next start.
proof fn lemma_next(q: int, l: BtLay)
    requires
        1 <= l.ncl <= 256,
    ensures
        lowered(next_insns(q, l), cx(l)),
{
    let c = cx(l);
    let a = seq![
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
    let sk = skip_insns(q + 10, l);
    let rq = q + 10 + skip_len(l);
    let sr = super::btsim::sread_insns(rq, l);
    let st = start_insns(rq + super::btsim::sread_len(l), l);
    assert(lowered(a, c));
    lemma_skip(q + 10, l);
    // The read: a class compare JS7 admits (the bail class, `ncl - 1`).
    assert(lowered(sr, c));
    lemma_start(rq + super::btsim::sread_len(l), l);
    lemma_cat(a, sk, c);
    lemma_cat(a + sk, sr, c);
    lemma_cat(a + sk + sr, st, c);
}

/// The backtrack routine.
pub(crate) proof fn lemma_back(l: BtLay)
    requires
        1 <= l.ncl <= 256,
        nsites(l) <= 1023,
    ensures
        lowered(back_insns(l), cx(l)),
{
    // The dispatch's length stays folded: no word here reads its value
    // (headroom, #2349).
    hide(super::btsim::disp_len);
    reveal(back_insns);
    let c = cx(l);
    let q = l.back;
    let dq = q + 10 + 2 * nv(l);
    let np = next_pc(l);
    let a = seq![
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 2, Cond::Lo, super::btsim::back_nx(l)),
        Insn::Mov { d: 6, s: 16 },
        Insn::FrLdr { t: 2, k: 1 },
        Insn::CmpX2X1,
        bc(q + 6, Cond::Hi, bail_pc()),
        Insn::FrLdr { t: 13, k: 3 },
        Insn::FrLdr { t: 14, k: 2 },
    ];
    let r = restore_insns(0, nv(l));
    let b = seq![Insn::FrLdr { t: 9, k: 0 }];
    let d = disp_insns(dq, l);
    let e = seq![b_to(dq + super::btsim::disp_len(l), bail_pc())];
    let nx = next_insns(np, l);
    let st = super::btsim::stub_insns(super::btsim::stub_pc(l), l);
    if l.scs {
        // BT-scs: the entry's stub of a narrowed view's layout, and the
        // next start's guard.
        let sp = super::btsim::stub_pc(l);
        let g = super::btscs::scs_guard(sp + super::btscs::x12_stub_len());
        super::btscs::lemma_x12_stub_lowered(l, sp, super::btsim::stub_to(l));
        assert(lowered(g, c));
        lemma_cat(super::btscs::x12_stub_insns(sp, super::btsim::stub_to(l)), g, c);
    }
    assert(lowered(st, c));
    assert(lowered(a, c));
    lemma_restore(0, nv(l), c);
    assert(lowered(b, c));
    lemma_disp(dq, l);
    assert(lowered(e, c));
    lemma_next(np, l);
    lemma_cat(a, r, c);
    lemma_cat(a + r, b, c);
    lemma_cat(a + r + b, d, c);
    lemma_cat(a + r + b + d, e, c);
    lemma_cat(a + r + b + d + e, st, c);
    lemma_cat(a + r + b + d + e + st, nx, c);
}

/// The prologue: its `movz w0`s are statuses.
pub(crate) proof fn lemma_prologue(l: BtLay, c: Ctx)
    ensures
        lowered(prologue_insns(l), c),
{
}

} // verus!
