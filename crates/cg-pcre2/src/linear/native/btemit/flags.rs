//! The flags rule (`op::nflags_ok`) of the backtracking emitter's code,
//! proved template by template from what the code is
//! (`btsim::bt_code_u`, `btcert::bt_exact`): each `b.cond` follows its own
//! compare, and no branch goes to a `b.cond` or to a vector operation's
//! later word (`op::land`). The places outside a template its branches
//! go to are the exits, the backtrack routine, the templates' heads, the
//! resume templates ([`bctx`]) and the template's own end; each is a
//! `emit::flags::lab`.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::btcert::{bt_exact, res_end, res_len};
#[cfg(verus_keep_ghost)]
use super::super::btenc::{B_AT, B_HI, B_NOTBOL, B_NOTEOL, MAX_WORDS, V0};
#[cfg(verus_keep_ghost)]
use super::super::btsim::{
    BtLay, anchor_insns, anchor_len, b_to, b3_pc, back_insns, bail_pc, bc, bchk, bk, body_insns,
    bt_code_u, cbw, cbx, chain_insns, charges_ok, chg_insns, chg_len, cls_insns, cls_len, cml_pk,
    count_eq, ctl_insns, disp_insns, disp_len, entry_pc, fsb_l, head0_pc, inst_ok, look_at_insns,
    look_insns, lunits_insns, lut_insns, match_insns, next_insns, next_pc, nomatch_pc, nsites, nv,
    pa_len, pb_len, peek_insns, pk_insns, pk_tail, pkw, probe_at, probe_before, prologue_insns,
    push_insns, push_len, ref_insns, ref_len, ref_loop_insns, refi_insns, refi_len,
    refi_loop_insns, rep_insns, restore_insns, resume_insns, rlw, scal_insns, skip_insns, skip_len,
    snap_insns, sread_insns, sread_len, sreads, srej, start_insns, state_insns, store_insns,
    stub_insns, stub_pc, takes, tmpl, trail_insns, units_insns, ut_insns, ut_len, vec_len,
    vs_insns, vstart, wb_insns, wb_len, zed_insns, zed_len,
};
#[cfg(verus_keep_ghost)]
use super::super::btsim::{
    blast, d0, group_insns, group_ok, look1_part, rliw, verb_insns, verb_ok, vmark,
};
#[cfg(verus_keep_ghost)]
use super::super::check::{Cond, Insn};
#[cfg(verus_keep_ghost)]
use super::super::emit::flags::{
    lab, lemma_at, lemma_at_sub, lemma_in_cat, lemma_plain, plain_code,
};
#[cfg(verus_keep_ghost)]
use super::super::emit::{lemma_f19, lemma_f26};
#[cfg(verus_keep_ghost)]
use super::super::op::{aflag_at, aflags_in, aflags_ok, land};
#[cfg(verus_keep_ghost)]
use super::super::sim::{at_code, lemma_at_code_split};
#[cfg(verus_keep_ghost)]
use crate::vm::prog::{Anchor, Inst, LookKind, Program, RepeatMode};

verus! {

broadcast use lemma_f19, lemma_f26, super::super::btsim::lemma_bchk_len, super::super::btsim::lemma_bk, super::super::btsim::lemma_vs_len;

/// The code's size and its exits, each a [`lab`]: what every template's
/// branches to the exits need.
pub(crate) open spec fn bx(is: Seq<Insn>) -> bool {
    &&& is.len() <= MAX_WORDS
    &&& lab(is, nomatch_pc()) && lab(is, bail_pc()) && lab(is, b3_pc())
}

/// The places outside a template that its branches go to, each a
/// [`lab`]: the exits, the backtrack routine, the heads that charge (every
/// head a branch goes to charges, `btsim::charges_ok`) and the resume
/// templates.
pub(crate) open spec fn bctx(is: Seq<Insn>, l: BtLay) -> bool {
    &&& bx(is)
    &&& lab(is, l.back)
    &&& l.chg.len() == l.heads.len()
    &&& forall|k: int| 0 <= k < l.heads.len() && l.chg[k] > 0 ==> lab(is, #[trigger] l.heads[k])
    &&& forall|s: int| 0 <= s < l.res.len() ==> lab(is, #[trigger] l.res[s])
}

/// A snapshot of the variables does not branch.
pub(crate) proof fn lemma_snap_plain(j: int, n: int)
    ensures
        plain_code(snap_insns(j, n)),
    decreases n - j,
{
    if j < n {
        lemma_snap_plain(j + 1, n);
        let a = seq![Insn::LdrBlk { t: 11, k: (V0 + j) as u32 }, Insn::FrStr { t: 11, k: (4 + j) as u32 }];
        assert(snap_insns(j, n) == a + snap_insns(j + 1, n));
    }
}

/// A restore of the variables does not branch.
proof fn lemma_restore_plain(j: int, n: int)
    ensures
        plain_code(restore_insns(j, n)),
    decreases n - j,
{
    if j < n {
        lemma_restore_plain(j + 1, n);
        let a = seq![Insn::FrLdr { t: 11, k: (4 + j) as u32 }, Insn::StrBlk { t: 11, k: (V0 + j) as u32 }];
        assert(restore_insns(j, n) == a + restore_insns(j + 1, n));
    }
}

// ---- The unit tests ----

/// A unit test's or a class test's compares, each `b.eq` after its
/// `cmp`, to `to`.
proof fn lemma_chain(is: Seq<Insn>, pc: int, ins: Seq<bool>, take: bool, c: int, n: int, to: int)
    requires
        is.len() <= MAX_WORDS,
        at_code(is, pc, chain_insns(pc, ins, take, c, n, to)),
        lab(is, to),
    ensures
        aflags_in(is, pc, pc + chain_insns(pc, ins, take, c, n, to).len()),
        chain_insns(pc, ins, take, c, n, to).len() > 0 ==> chain_insns(pc, ins, take, c, n, to)[0] is CmpImm,
    decreases n - c,
{
    if c < n {
        if ins[c] == take {
            let t = chain_insns(pc, ins, take, c, n, to);
            let r = chain_insns(pc + 2, ins, take, c + 1, n, to);
            assert(t == seq![Insn::CmpImm { n: 9, imm: c as u32 }, bc(pc + 1, Cond::Eq, to)] + r);
            lemma_at_sub(is, pc, t, 2, r);
            lemma_chain(is, pc + 2, ins, take, c + 1, n, to);
            assert forall|x: int| pc <= x < pc + 2 implies #[trigger] aflag_at(is, x) by {
                lemma_at(is, pc, t, x);
            }
        } else {
            lemma_chain(is, pc, ins, take, c + 1, n, to);
        }
    }
}

/// The bail class's compare.
proof fn lemma_bchk(is: Seq<Insn>, pc: int, n: int, bb: bool)
    requires
        bx(is),
        at_code(is, pc, bchk(pc, n, bb)),
    ensures
        aflags_in(is, pc, pc + bk(bb)),
{
    reveal(bchk);
    let t = bchk(pc, n, bb);
    assert forall|x: int| pc <= x < pc + bk(bb) implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, pc, t, x);
    }
}

/// A unit test, to `fail`: its first instruction is `cmp x2, x1`.
pub(crate) proof fn lemma_ut(is: Seq<Insn>, q: int, ins: Seq<bool>, n: int, bb: bool, fail: int)
    requires
        bx(is),
        0 <= n,
        at_code(is, q, ut_insns(q, ins, n, bb, fail)),
        lab(is, fail),
    ensures
        aflags_in(is, q, q + ut_len(ins, n, bb)),
        is[q] is CmpX2X1,
{
    super::super::btrep::lemma_ut_len(q, ins, n, bb, fail);
    if count_eq(ins, true, 0, n) >= n {
        reveal(ut_insns);
        let t = ut_insns(q, ins, n, bb, fail);
        assert forall|x: int| q <= x < q + 3 implies #[trigger] aflag_at(is, x) by {
            lemma_at(is, q, t, x);
        }
        lemma_at(is, q, t, q);
    } else {
        lemma_ut_test(is, q, ins, n, bb, fail);
    }
}

/// A unit test that reads a unit: the bound, the unit's class, the bail
/// compare and the class compares.
#[verifier::spinoff_prover]
proof fn lemma_ut_test(is: Seq<Insn>, q: int, ins: Seq<bool>, n: int, bb: bool, fail: int)
    requires
        bx(is),
        0 <= n,
        count_eq(ins, true, 0, n) < n,
        at_code(is, q, ut_insns(q, ins, n, bb, fail)),
        lab(is, fail),
    ensures
        aflags_in(is, q, q + ut_len(ins, n, bb)),
        is[q] is CmpX2X1,
{
    super::super::btrep::lemma_ut_len(q, ins, n, bb, fail);
    super::super::btrun::lemma_count_split(ins, 0, n);
    let t = ut_insns(q, ins, n, bb, fail);
    let k = count_eq(ins, true, 0, n);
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
    let b = bchk(q + 4, n, bb);
    let ch = chain_insns(h, ins, take, 0, n, to);
    let tl = (if take {
        seq![super::super::btsim::b_to(ok - 1, fail)]
    } else {
        seq![]
    }) + seq![Insn::AddX2];
    assert(t == a + b + ch + tl) by {
        reveal(ut_insns);
    }
    super::super::btrun::lemma_chain_len(h, ins, take, 0, n, to);
    lemma_at_sub(is, q, t, 0, a);
    lemma_at_sub(is, q, t, 4, b);
    lemma_at_sub(is, q, t, 4 + bk(bb), ch);
    lemma_at_sub(is, q, t, 4 + bk(bb) + 2 * m, tl);
    lemma_bchk(is, q + 4, n, bb);
    if take {
        lemma_at(is, h + 2 * m, tl, ok);
    }
    lemma_chain(is, h, ins, take, 0, n, to);
    assert forall|x: int| q <= x < q + 4 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, a, x);
    }
    assert forall|x: int| h + 2 * m <= x < h + 2 * m + tl.len() implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, h + 2 * m, tl, x);
    }
    lemma_at(is, q, a, q);
}

/// A local item's unit tests from `j`, each to `fail`.
proof fn lemma_units(is: Seq<Insn>, q: int, sets: Seq<Seq<bool>>, j: int, n: int, bb: bool, fail: int)
    requires
        bx(is),
        0 <= n,
        0 <= j,
        at_code(is, q, units_insns(q, sets, j, n, bb, fail)),
        lab(is, fail),
    ensures
        aflags_in(is, q, q + units_insns(q, sets, j, n, bb, fail).len()),
        units_insns(q, sets, j, n, bb, fail).len() > 0 ==> is[q] is CmpX2X1,
    decreases sets.len() - j,
{
    if j < sets.len() {
        let u = ut_insns(q, sets[j], n, bb, fail);
        let t = units_insns(q, sets, j, n, bb, fail);
        let r = units_insns(q + u.len(), sets, j + 1, n, bb, fail);
        assert(t == u + r);
        super::super::btrep::lemma_ut_len(q, sets[j], n, bb, fail);
        lemma_at_sub(is, q, t, 0, u);
        lemma_at_sub(is, q, t, u.len() as int, r);
        lemma_ut(is, q, sets[j], n, bb, fail);
        lemma_units(is, q + u.len(), sets, j + 1, n, bb, fail);
    }
}

/// A one-step lookaround's unit test, to `fail`: its first instruction is
/// `cmp x15, x1`.
#[verifier::spinoff_prover]
proof fn lemma_lut(is: Seq<Insn>, q: int, ins: Seq<bool>, n: int, bb: bool, fail: int)
    requires
        bx(is),
        0 <= n,
        at_code(is, q, lut_insns(q, ins, n, bb, fail)),
        lab(is, fail),
    ensures
        aflags_in(is, q, q + lut_insns(q, ins, n, bb, fail).len()),
        is[q] is CmpReg,
{
    reveal(lut_insns);
    super::super::btrun::lemma_count_split(ins, 0, n);
    let t = lut_insns(q, ins, n, bb, fail);
    let k = count_eq(ins, true, 0, n);
    if k >= n {
        assert forall|x: int| q <= x < q + 3 implies #[trigger] aflag_at(is, x) by {
            lemma_at(is, q, t, x);
        }
        lemma_at(is, q, t, q);
    } else {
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
        let b = bchk(q + 4, n, bb);
        let ch = chain_insns(h, ins, take, 0, n, to);
        let tl = (if take {
            seq![super::super::btsim::b_to(ok - 1, fail)]
        } else {
            seq![]
        }) + seq![Insn::AddImm { d: 15, n: 15, imm: 1 }];
        assert(t == a + b + ch + tl);
        super::super::btrun::lemma_chain_len(h, ins, take, 0, n, to);
        lemma_at_sub(is, q, t, 0, a);
        lemma_at_sub(is, q, t, 4, b);
        lemma_at_sub(is, q, t, 4 + bk(bb), ch);
        lemma_at_sub(is, q, t, 4 + bk(bb) + 2 * m, tl);
        lemma_bchk(is, q + 4, n, bb);
        if take {
            lemma_at(is, h + 2 * m, tl, ok);
        }
        lemma_chain(is, h, ins, take, 0, n, to);
        assert forall|x: int| q <= x < q + 4 implies #[trigger] aflag_at(is, x) by {
            lemma_at(is, q, a, x);
        }
        assert forall|x: int| h + 2 * m <= x < h + 2 * m + tl.len() implies #[trigger] aflag_at(is, x) by {
            lemma_at(is, h + 2 * m, tl, x);
        }
        lemma_at(is, q, a, q);
    }
}

/// A one-step lookaround's body's unit tests from `j`, each to `fail`.
pub(crate) proof fn lemma_lunits(is: Seq<Insn>, q: int, sets: Seq<Seq<bool>>, j: int, n: int, bb: bool, fail: int)
    requires
        bx(is),
        0 <= n,
        0 <= j,
        at_code(is, q, lunits_insns(q, sets, j, n, bb, fail)),
        lab(is, fail),
    ensures
        aflags_in(is, q, q + lunits_insns(q, sets, j, n, bb, fail).len()),
    decreases sets.len() - j,
{
    if j < sets.len() {
        let u = lut_insns(q, sets[j], n, bb, fail);
        let t = lunits_insns(q, sets, j, n, bb, fail);
        let r = lunits_insns(q + u.len(), sets, j + 1, n, bb, fail);
        assert(t == u + r);
        lemma_at_sub(is, q, t, 0, u);
        lemma_at_sub(is, q, t, u.len() as int, r);
        lemma_lut(is, q, sets[j], n, bb, fail);
        lemma_lunits(is, q + u.len(), sets, j + 1, n, bb, fail);
    }
}

/// Where a one-step lookaround puts the cursor (`btsim::look_at_insns`),
/// a lookbehind's guard with the bail class included.
#[verifier::spinoff_prover]
proof fn lemma_look_at(is: Seq<Insn>, q: int, behind: Option<u32>, no: int, n: int, bb: bool, w: bool)
    requires
        bx(is),
        0 <= n,
        at_code(is, q, look_at_insns(q, behind, no, n, bb, w)),
        lab(is, no),
    ensures
        aflags_in(is, q, q + look_at_insns(q, behind, no, n, bb, w).len()),
{
    reveal(super::super::btsim::look_at_insns);
    let a = look_at_insns(q, behind, no, n, bb, w);
    match behind {
        Some(len) => {
            let a4 = seq![
                Insn::LdrBlk { t: 11, k: super::super::btenc::B_FLOOR },
                Insn::SubImm { d: 15, n: 2, imm: len },
                Insn::CmpReg { n: 11, m: 15 },
                bc(q + 3, Cond::Hi, no),
            ];
            lemma_at_sub(is, q, a, 0, a4);
            assert forall|x: int| q <= x < q + 4 implies #[trigger] aflag_at(is, x) by {
                lemma_at(is, q, a4, x);
            }
            if bb && w {
                let wg = super::super::btlookn::wguard_insns(q + 4, len, n, no);
                assert(a == a4 + wg);
                lemma_at_sub(is, q, a, 4, wg);
                super::super::btlookn::lemma_wguard_flags(is, q + 4, len, n, no);
                lemma_in_cat(is, q, q + 4, q + a.len());
            } else if bb {
                let s1 = seq![Insn::SubImm { d: 15, n: 2, imm: 1 }];
                let gl = lut_insns(q + 5, super::super::btsim::gset(n), n, bb, no);
                let s2 = seq![Insn::SubImm { d: 15, n: 2, imm: len }];
                assert(a == a4 + s1 + gl + s2);
                lemma_at_sub(is, q, a, 4, s1);
                lemma_at_sub(is, q, a, 5, gl);
                lemma_at_sub(is, q, a, 5 + gl.len() as int, s2);
                lemma_lut(is, q + 5, super::super::btsim::gset(n), n, bb, no);
                lemma_at(is, q + 4, s1, q + 4);
                lemma_at(is, q + 5 + gl.len(), s2, q + 5 + gl.len());
                assert forall|x: int| q <= x < q + a.len() implies #[trigger] aflag_at(is, x) by {
                    if x < q + 4 {
                    } else if x == q + 4 {
                    } else if x < q + 5 + gl.len() {
                    } else {
                        assert(x == q + 5 + gl.len());
                    }
                }
            } else {
                assert(a == a4);
            }
        },
        None => {
            assert forall|x: int| q <= x < q + a.len() implies #[trigger] aflag_at(is, x) by {
                lemma_at(is, q, a, x);
            }
        },
    }
}

/// A one-step lookaround's template body at `q`, or its `LookEnd`'s, on
/// to its end: each branch goes to the backtrack routine or to the head
/// past its `LookEnd`, which charges (`btsim::charges_ok`).
#[verifier::spinoff_prover]
proof fn lemma_look1(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        bctx(is, l),
        charges_ok(p, l),
        0 <= k < p.insts@.len() == l.heads.len(),
        1 <= l.ncl <= 256,
        inst_ok(p, l, k),
        p.insts@[k] is LookStart || p.insts@[k] is LookEnd,
        super::super::btsim::look1_part(p, k),
        at_code(is, q, look_insns(p, l, k, q)),
        lab(is, q + look_insns(p, l, k, q).len()),
    ensures
        aflags_in(is, q, q + look_insns(p, l, k, q).len()),
        lab(is, q),
{
    reveal(super::super::btsim::look_at_insns);
    reveal(inst_ok);
    reveal(charges_ok);
    let t = look_insns(p, l, k, q);
    assert(t == super::super::btsim::look1_insns(p, l, k, q));
    match p.insts@[k] {
        Inst::LookStart { look, .. } => {
            assert(super::super::btsim::goes_to(p.insts@[k], k, k + 3));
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
            let w = super::super::btlookn::look1_wide(p, k);
            let a = look_at_insns(q, behind, no, l.ncl, l.bail, w);
            let u = lunits_insns(q + a.len(), l.ins[k + 1], 0, l.ncl, l.bail, no);
            let e = seq![super::super::btsim::b_to(q + a.len() + u.len(), ok)];
            assert(t == a + u + e);
            lemma_at_sub(is, q, t, 0, a);
            lemma_at_sub(is, q, t, a.len() as int, u);
            lemma_at_sub(is, q, t, (a.len() + u.len()) as int, e);
            lemma_look_at(is, q, behind, no, l.ncl, l.bail, w);
            lemma_lunits(is, q + a.len(), l.ins[k + 1], 0, l.ncl, l.bail, no);
            assert forall|x: int| q + a.len() + u.len() <= x < q + t.len() implies #[trigger] aflag_at(is, x) by {
                lemma_at(is, q + a.len() + u.len(), e, x);
            }
            lemma_at(is, q, a, q);
        },
        _ => {
            assert forall|x: int| q <= x < q + 1 implies #[trigger] aflag_at(is, x) by {
                lemma_at(is, q, t, x);
            }
            lemma_at(is, q, t, q);
        },
    }
}

// ---- Charges, pushes and peeks ----

/// A charge of `c` match calls.
pub(crate) proof fn lemma_chg(is: Seq<Insn>, q: int, c: int)
    requires
        bx(is),
        at_code(is, q, chg_insns(q, c)),
    ensures
        aflags_in(is, q, q + chg_len(c)),
        chg_insns(q, c).len() == chg_len(c),
        c > 0 ==> is[q] is SubsW8,
{
    let t = chg_insns(q, c);
    assert forall|x: int| q <= x < q + chg_len(c) implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
    }
    if c > 0 {
        lemma_at(is, q, t, q);
    }
}

/// A frame push: its first instruction is an `add`.
///
/// On a prover of its own (#2097): in the module's shared prover its
/// count swung from 1% to past its rlimit with unrelated changes to the
/// module (36.2% before).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_push(is: Seq<Insn>, q: int, s: int, l: BtLay)
    requires
        bx(is),
        1 <= nv(l),
        at_code(is, q, push_insns(q, s, l)),
    ensures
        aflags_in(is, q, q + push_len(l)),
        push_insns(q, s, l).len() == push_len(l),
        is[q] is AddImm,
{
    let t = push_insns(q, s, l);
    let sn = snap_insns(0, nv(l));
    super::super::btrun::lemma_snap_len(0, nv(l));
    lemma_at_sub(is, q, t, 10, sn);
    lemma_snap_plain(0, nv(l));
    lemma_plain(is, q + 10, sn);
    assert forall|x: int| q <= x < q + 10 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
    }
    lemma_at(is, q, t, q + push_len(l) - 1);
    lemma_at(is, q, t, q);
}

/// The peek at the unit at the position, on to `q + 5`.
proof fn lemma_peek(is: Seq<Insn>, q: int, n: int, bb: bool)
    requires
        bx(is),
        at_code(is, q, peek_insns(q, n, bb)),
        lab(is, q + 5),
    ensures
        aflags_in(is, q, q + 5),
        is[q] is CmpX2X1,
{
    let t = peek_insns(q, n, bb);
    assert forall|x: int| q <= x < q + 5 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
    }
    lemma_at(is, q, t, q);
}

/// A repeat item's peek, if it has one.
proof fn lemma_pk_tail(is: Seq<Insn>, q: int, n: int, bb: bool, pk: bool)
    requires
        bx(is),
        at_code(is, q, pk_tail(q, n, bb, pk)),
        lab(is, q + pkw(n, bb, pk)),
    ensures
        aflags_in(is, q, q + pkw(n, bb, pk)),
        pk_tail(q, n, bb, pk).len() == pkw(n, bb, pk),
        lab(is, q),
{
    if pk {
        lemma_peek(is, q, n, bb);
    }
}

/// A local item's peek after its unit tests, if it has one.
proof fn lemma_pk(is: Seq<Insn>, inst: Inst, q: int, n: int, bb: bool)
    requires
        bx(is),
        at_code(is, q, pk_insns(inst, q, n, bb)),
        lab(is, q + pk_insns(inst, q, n, bb).len()),
    ensures
        aflags_in(is, q, q + pk_insns(inst, q, n, bb).len()),
        lab(is, q),
{
    if super::super::btsim::peeks(inst, bb) {
        lemma_peek(is, q, n, bb);
    }
}

// ---- The templates without unit tests ----

/// The match template, which goes to the backtrack routine where the
/// match is refused.
proof fn lemma_match(is: Seq<Insn>, q: int, l: BtLay)
    requires
        bctx(is, l),
        at_code(is, q, match_insns(q, l)),
    ensures
        aflags_in(is, q, q + 18),
        match_insns(q, l).len() == 18,
        is[q] is LdrBlk,
{
    let t = match_insns(q, l);
    assert forall|x: int| q <= x < q + 18 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
        lemma_at(is, q, t, q + 11);
        lemma_at(is, q, t, q + 15);
    }
    lemma_at(is, q, t, q);
}

/// A state item's store and trail charge, on to its end.
proof fn lemma_store(is: Seq<Insn>, q: int, pre: Seq<Insn>, r: u32, k: int, l: BtLay)
    requires
        bctx(is, l),
        pre.len() <= 1,
        plain_code(pre),
        pre.len() == 1 ==> pre[0] is LdrBlk,
        at_code(is, q, store_insns(q, pre, r, k, l)),
        lab(is, q + pre.len() + 5),
    ensures
        aflags_in(is, q, q + pre.len() + 5),
        store_insns(q, pre, r, k, l).len() == pre.len() + 5,
        land(is[q]),
{
    let t = store_insns(q, pre, r, k, l);
    let a = pre + seq![Insn::StrBlk { t: r, k: k as u32 }];
    let tr = trail_insns(q + pre.len() + 1, l);
    assert(t == a + tr);
    lemma_at_sub(is, q, t, 0, a);
    lemma_at_sub(is, q, t, a.len() as int, tr);
    lemma_plain(is, q, a);
    lemma_trail(is, q + pre.len() + 1, l);
    lemma_at(is, q, t, q);
}

/// A variable write's trail charge, on to its end.
proof fn lemma_trail(is: Seq<Insn>, q: int, l: BtLay)
    requires
        bx(is),
        at_code(is, q, trail_insns(q, l)),
        lab(is, q + 4),
    ensures
        aflags_in(is, q, q + 4),
{
    let t = trail_insns(q, l);
    assert forall|x: int| q <= x < q + 4 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
    }
}

// ---- Repeats and backreferences ----

/// The forward template of the `RepeatOne` at `k`.
proof fn lemma_rep(is: Seq<Insn>, q: int, l: BtLay, k: int, mode: RepeatMode, pk: bool)
    requires
        bctx(is, l),
        l.chg[k + 2] > 0,
        1 <= nv(l),
        0 <= l.ncl,
        0 <= k,
        k + 2 < l.heads.len(),
        k + 1 < l.ins.len(),
        k < l.dw.len(),
        k < l.site.len(),
        at_code(is, q, rep_insns(q, l, k, mode, pk)),
    ensures
        aflags_in(is, q, q + rep_insns(q, l, k, mode, pk).len()),
        land(is[q]),
{
    if mode == RepeatMode::Lazy {
        lemma_rep_lazy(is, q, l, k, pk);
    } else {
        lemma_rep_greedy(is, q, l, k, mode, pk);
    }
}

/// The run of a lazy `RepeatOne`'s floor: [`rep_insns`] up to its frame,
/// every way out of it inside, to the backtrack routine or to `nx`.
spec fn lazy_run(q: int, l: BtLay, k: int, pk: bool, nx: int) -> Seq<Insn> {
    let d = l.dw[k] as u32;
    let ins = l.ins[k + 1][0];
    let u = ut_len(ins, l.ncl, l.bail);
    let ln = u + pkw(l.ncl, l.bail, pk);
    seq![Insn::LdrBlk { t: 15, k: d }, cbx(q + 1, 15, false, q + 4 + u)] + ut_insns(q + 2, ins, l.ncl, l.bail, l.back)
        + seq![Insn::SubImm { d: 15, n: 15, imm: 1 }, b_to(q + 3 + u, q + 1)] + pk_tail(q + 4 + u, l.ncl, l.bail, pk)
        + seq![Insn::LdrBlk { t: 14, k: (d + 1) as u32 }, cbx(q + 5 + ln, 14, false, nx)]
}

/// [`lazy_run`] keeps the rule.
#[verifier::spinoff_prover]
proof fn lemma_lazy_run(is: Seq<Insn>, q: int, l: BtLay, k: int, pk: bool, nx: int)
    requires
        bctx(is, l),
        0 <= l.ncl,
        0 <= k,
        k + 1 < l.ins.len(),
        k < l.dw.len(),
        at_code(is, q, lazy_run(q, l, k, pk, nx)),
        lab(is, nx),
    ensures
        lazy_run(q, l, k, pk, nx).len() == 6 + ut_len(l.ins[k + 1][0], l.ncl, l.bail) + pkw(l.ncl, l.bail, pk),
        aflags_in(is, q, q + lazy_run(q, l, k, pk, nx).len()),
        land(is[q]),
{
    let t = lazy_run(q, l, k, pk, nx);
    let d = l.dw[k] as u32;
    let ins = l.ins[k + 1][0];
    let n = l.ncl;
    let bb = l.bail;
    let u = ut_len(ins, n, bb);
    let ln = u + pkw(n, bb, pk);
    let a = seq![Insn::LdrBlk { t: 15, k: d }, cbx(q + 1, 15, false, q + 4 + u)];
    let ut = ut_insns(q + 2, ins, n, bb, l.back);
    let b = seq![Insn::SubImm { d: 15, n: 15, imm: 1 }, b_to(q + 3 + u, q + 1)];
    let pt = pk_tail(q + 4 + u, n, bb, pk);
    let c = seq![Insn::LdrBlk { t: 14, k: (d + 1) as u32 }, cbx(q + 5 + ln, 14, false, nx)];
    super::super::btrep::lemma_ut_len(q + 2, ins, n, bb, l.back);
    super::super::btcert::lemma_pk_tail_len(q + 4 + u, n, bb, pk);
    assert(t == a + ut + b + pt + c);
    lemma_at_code_split(is, q, a + ut + b + pt, c);
    lemma_at_code_split(is, q, a + ut + b, pt);
    lemma_at_code_split(is, q, a + ut, b);
    lemma_at_code_split(is, q, a, ut);
    lemma_at(is, q + 4 + ln, c, q + 4 + ln);
    lemma_pk_tail(is, q + 4 + u, n, bb, pk);
    lemma_ut(is, q + 2, ins, n, bb, l.back);
    lemma_at(is, q, a, q + 1);
    assert forall|x: int| q <= x < q + 2 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, a, x);
    }
    assert forall|x: int| q + 2 + u <= x < q + 4 + u implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q + 2 + u, b, x);
    }
    assert forall|x: int| q + 4 + ln <= x < q + 6 + ln implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q + 4 + ln, c, x);
    }
    lemma_at(is, q, a, q);
}

/// A lazy `RepeatOne`'s forward template: the run of its floor's counts,
/// then its frame when it may take more.
#[verifier::spinoff_prover]
proof fn lemma_rep_lazy(is: Seq<Insn>, q: int, l: BtLay, k: int, pk: bool)
    requires
        bctx(is, l),
        l.chg[k + 2] > 0,
        1 <= nv(l),
        0 <= l.ncl,
        0 <= k,
        k + 2 < l.heads.len(),
        k + 1 < l.ins.len(),
        k < l.dw.len(),
        k < l.site.len(),
        at_code(is, q, rep_insns(q, l, k, RepeatMode::Lazy, pk)),
    ensures
        aflags_in(is, q, q + rep_insns(q, l, k, RepeatMode::Lazy, pk).len()),
        land(is[q]),
{
    let t = rep_insns(q, l, k, RepeatMode::Lazy, pk);
    let ln = ut_len(l.ins[k + 1][0], l.ncl, l.bail) + pkw(l.ncl, l.bail, pk);
    let nx = q + 6 + ln + push_len(l);
    let r = lazy_run(q, l, k, pk, nx);
    let pu = push_insns(q + 6 + ln, l.site[k], l);
    let e = seq![b_to(nx, l.heads[k + 2])];
    lemma_push_len(q + 6 + ln, l.site[k], l);
    super::super::btrep::lemma_ut_len(q + 2, l.ins[k + 1][0], l.ncl, l.bail, l.back);
    super::super::btcert::lemma_pk_tail_len(q + 4 + ut_len(l.ins[k + 1][0], l.ncl, l.bail), l.ncl, l.bail, pk);
    assert(r.len() == 6 + ln);
    assert(t == r + pu + e);
    lemma_at_code_split(is, q, r + pu, e);
    lemma_at_code_split(is, q, r, pu);
    lemma_at(is, nx, e, nx);
    lemma_lazy_run(is, q, l, k, pk, nx);
    lemma_push(is, q + 6 + ln, l.site[k], l);
    assert(aflag_at(is, nx));
}

/// The run of a greedy or possessive `RepeatOne`'s counts and its floor:
/// [`rep_insns`] up to its frame, every way out of it inside or to the
/// backtrack routine. It ends with a `b.lo`.
spec fn rep_run(q: int, l: BtLay, k: int, pk: bool) -> Seq<Insn> {
    let d = l.dw[k] as u32;
    let ins = l.ins[k + 1][0];
    let u = ut_len(ins, l.ncl, l.bail);
    let ln = u + pkw(l.ncl, l.bail, pk);
    let done = q + 5 + ln;
    seq![Insn::Mov { d: 17, s: 2 }, Insn::LdrBlk { t: 15, k: (d + 1) as u32 }, cbx(q + 2, 15, false, q + 5 + u)]
        + ut_insns(q + 3, ins, l.ncl, l.bail, done) + seq![Insn::SubImm { d: 15, n: 15, imm: 1 }, b_to(q + 4 + u, q + 2)]
        + pk_tail(q + 5 + u, l.ncl, l.bail, pk) + seq![
        Insn::LdrBlk { t: 15, k: d },
        Insn::AddReg { d: 14, n: 17, m: 15 },
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 8 + ln, Cond::Lo, l.back),
    ]
}

/// [`rep_run`] keeps the rule.
#[verifier::spinoff_prover]
proof fn lemma_rep_run(is: Seq<Insn>, q: int, l: BtLay, k: int, pk: bool)
    requires
        bctx(is, l),
        0 <= l.ncl,
        0 <= k,
        k + 1 < l.ins.len(),
        k < l.dw.len(),
        at_code(is, q, rep_run(q, l, k, pk)),
    ensures
        rep_run(q, l, k, pk).len() == 9 + ut_len(l.ins[k + 1][0], l.ncl, l.bail) + pkw(l.ncl, l.bail, pk),
        aflags_in(is, q, q + rep_run(q, l, k, pk).len()),
        is[q + rep_run(q, l, k, pk).len() - 1] is BCond,
        land(is[q]),
{
    let t = rep_run(q, l, k, pk);
    let d = l.dw[k] as u32;
    let ins = l.ins[k + 1][0];
    let n = l.ncl;
    let bb = l.bail;
    let u = ut_len(ins, n, bb);
    let ln = u + pkw(n, bb, pk);
    let done = q + 5 + ln;
    let a = seq![Insn::Mov { d: 17, s: 2 }, Insn::LdrBlk { t: 15, k: (d + 1) as u32 }, cbx(q + 2, 15, false, q + 5 + u)];
    let ut = ut_insns(q + 3, ins, n, bb, done);
    let b = seq![Insn::SubImm { d: 15, n: 15, imm: 1 }, b_to(q + 4 + u, q + 2)];
    let pt = pk_tail(q + 5 + u, n, bb, pk);
    let c = seq![
        Insn::LdrBlk { t: 15, k: d },
        Insn::AddReg { d: 14, n: 17, m: 15 },
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 8 + ln, Cond::Lo, l.back),
    ];
    super::super::btrep::lemma_ut_len(q + 3, ins, n, bb, done);
    super::super::btcert::lemma_pk_tail_len(q + 5 + u, n, bb, pk);
    assert(t == a + ut + b + pt + c);
    lemma_at_code_split(is, q, a + ut + b + pt, c);
    lemma_at_code_split(is, q, a + ut + b, pt);
    lemma_at_code_split(is, q, a + ut, b);
    lemma_at_code_split(is, q, a, ut);
    lemma_at(is, done, c, done);
    lemma_at(is, done, c, done + 3);
    lemma_ut(is, q + 3, ins, n, bb, done);
    lemma_pk_tail(is, q + 5 + u, n, bb, pk);
    lemma_at(is, q, a, q + 2);
    assert forall|x: int| q <= x < q + 3 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, a, x);
    }
    assert forall|x: int| q + 3 + u <= x < q + 5 + u implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q + 3 + u, b, x);
    }
    assert forall|x: int| done <= x < done + 4 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, done, c, x);
    }
    lemma_at(is, q, a, q);
}

/// A greedy or possessive `RepeatOne`'s forward template: the run of its
/// counts left, the floor, and a greedy one's frame.
#[verifier::spinoff_prover]
proof fn lemma_rep_greedy(is: Seq<Insn>, q: int, l: BtLay, k: int, mode: RepeatMode, pk: bool)
    requires
        bctx(is, l),
        l.chg[k + 2] > 0,
        1 <= nv(l),
        0 <= l.ncl,
        0 <= k,
        mode != RepeatMode::Lazy,
        k + 2 < l.heads.len(),
        k + 1 < l.ins.len(),
        k < l.dw.len(),
        k < l.site.len(),
        at_code(is, q, rep_insns(q, l, k, mode, pk)),
    ensures
        aflags_in(is, q, q + rep_insns(q, l, k, mode, pk).len()),
        land(is[q]),
{
    // Each mode on a prover of its own (BT-mark part 2: the mark word in
    // `btsim::nv` took the two together past half the default rlimit).
    if mode == RepeatMode::Greedy {
        lemma_rep_greedy_g(is, q, l, k, pk);
    } else {
        lemma_rep_greedy_p(is, q, l, k, mode, pk);
    }
}

/// [`lemma_rep_greedy`] for a greedy `RepeatOne`: the run, the floor and
/// the frame.
#[verifier::spinoff_prover]
proof fn lemma_rep_greedy_g(is: Seq<Insn>, q: int, l: BtLay, k: int, pk: bool)
    requires
        bctx(is, l),
        l.chg[k + 2] > 0,
        1 <= nv(l),
        0 <= l.ncl,
        0 <= k,
        k + 2 < l.heads.len(),
        k + 1 < l.ins.len(),
        k < l.dw.len(),
        k < l.site.len(),
        at_code(is, q, rep_insns(q, l, k, RepeatMode::Greedy, pk)),
    ensures
        aflags_in(is, q, q + rep_insns(q, l, k, RepeatMode::Greedy, pk).len()),
        land(is[q]),
{
    let t = rep_insns(q, l, k, RepeatMode::Greedy, pk);
    let ln = ut_len(l.ins[k + 1][0], l.ncl, l.bail) + pkw(l.ncl, l.bail, pk);
    let nx = q + 10 + ln + push_len(l);
    let r = rep_run(q, l, k, pk);
    let g = seq![bc(q + 9 + ln, Cond::Ls, nx)] + push_insns(q + 10 + ln, l.site[k], l);
    let e = seq![b_to(nx, l.heads[k + 2])];
    lemma_push_len(q + 10 + ln, l.site[k], l);
    assert(t == r + g + e);
    lemma_at_code_split(is, q, r + g, e);
    lemma_at_code_split(is, q, r, g);
    lemma_rep_run(is, q, l, k, pk);
    lemma_at(is, nx, e, nx);
    let pu = push_insns(q + 10 + ln, l.site[k], l);
    lemma_at_code_split(is, q + 9 + ln, seq![bc(q + 9 + ln, Cond::Ls, nx)], pu);
    lemma_push(is, q + 10 + ln, l.site[k], l);
    lemma_at(is, q + 9 + ln, g, q + 9 + ln);
    assert(aflag_at(is, q + 9 + ln));
}

/// [`lemma_rep_greedy`] for a possessive `RepeatOne`: the run and the
/// floor, no frame.
#[verifier::spinoff_prover]
proof fn lemma_rep_greedy_p(is: Seq<Insn>, q: int, l: BtLay, k: int, mode: RepeatMode, pk: bool)
    requires
        bctx(is, l),
        l.chg[k + 2] > 0,
        1 <= nv(l),
        0 <= l.ncl,
        0 <= k,
        mode != RepeatMode::Lazy,
        mode != RepeatMode::Greedy,
        k + 2 < l.heads.len(),
        k + 1 < l.ins.len(),
        k < l.dw.len(),
        k < l.site.len(),
        at_code(is, q, rep_insns(q, l, k, mode, pk)),
    ensures
        aflags_in(is, q, q + rep_insns(q, l, k, mode, pk).len()),
        land(is[q]),
{
    let t = rep_insns(q, l, k, mode, pk);
    let ln = ut_len(l.ins[k + 1][0], l.ncl, l.bail) + pkw(l.ncl, l.bail, pk);
    let nx = q + 9 + ln;
    let r = rep_run(q, l, k, pk);
    let g = Seq::<Insn>::empty();
    let e = seq![b_to(nx, l.heads[k + 2])];
    assert(t == r + g + e);
    lemma_at_code_split(is, q, r + g, e);
    lemma_at_code_split(is, q, r, g);
    lemma_rep_run(is, q, l, k, pk);
    lemma_at(is, nx, e, nx);
}

/// A push's words, wherever it is.
proof fn lemma_push_len(q: int, s: int, l: BtLay)
    requires
        1 <= nv(l),
    ensures
        push_insns(q, s, l).len() == push_len(l),
{
    super::super::btrun::lemma_snap_len(0, nv(l));
}

/// A backreference's template, on to its end.
#[verifier::spinoff_prover]
proof fn lemma_ref(is: Seq<Insn>, q: int, l: BtLay, g: int, unset: bool)
    requires
        bctx(is, l),
        at_code(is, q, ref_insns(q, l, g, unset)),
        lab(is, q + ref_len(super::super::btsim::ref_u(l, unset), l.bail)),
    ensures
        aflags_in(is, q, q + ref_len(super::super::btsim::ref_u(l, unset), l.bail)),
        ref_insns(q, l, g, unset).len() == ref_len(super::super::btsim::ref_u(l, unset), l.bail),
        land(is[q]),
{
    let t = ref_insns(q, l, g, unset);
    let u = if super::super::btsim::ref_u(l, unset) {
        4int
    } else {
        0int
    };
    let lp = q + 10 + u;
    let lo = ref_loop_insns(lp, l);
    assert(t.len() == ref_len(super::super::btsim::ref_u(l, unset), l.bail));
    lemma_at_sub(is, q, t, 10 + u, lo);
    lemma_ref_loop(is, lp, l);
    lemma_at(is, q, t, lp);
    // The checks and the length check apart
    // ([`lemma_ref_chk`]), on a prover of their own: the end's check goes
    // to `ref_x(l)`, the bail exit under the flag.
    let xt = super::super::btsim::ref_x(l);
    let ck = seq![
        Insn::CmpReg { n: 14, m: 1 },
        bc(q + 3 + u, Cond::Hi, xt),
        Insn::CmpReg { n: 15, m: 14 },
        bc(q + 5 + u, Cond::Hi, l.back),
    ] + super::super::btsim::ref_fit_insns(q + 6 + u, l);
    assert forall|j: int| 0 <= j < ck.len() implies t[2 + u + j] == #[trigger] ck[j] by {
        assert(t[2 + u + j] == ck[j]);
    }
    lemma_at_sub(is, q, t, 2 + u, ck);
    assert(lab(is, xt)) by {
        if l.scs {
            assert(xt == bail_pc());
        }
    }
    lemma_ref_chk(is, q + 2 + u, xt, l);
    assert forall|x: int| q <= x < q + 2 + u implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
    }
    assert forall|x: int| q <= x < lp implies #[trigger] aflag_at(is, x) by {
        if x < q + 2 + u {
            assert(aflag_at(is, x));
        } else {
            assert(aflag_at(is, x));
        }
    }
    lemma_at(is, q, t, q);
}

/// A backreference's checks and length check at `a`, the end's going to
/// `xt` ([`super::super::btsim::ref_x`], #2097).
#[verifier::spinoff_prover]
proof fn lemma_ref_chk(is: Seq<Insn>, a: int, xt: int, l: BtLay)
    requires
        bctx(is, l),
        1 <= a,
        at_code(
            is,
            a,
            seq![
                Insn::CmpReg { n: 14, m: 1 },
                bc(a + 1, Cond::Hi, xt),
                Insn::CmpReg { n: 15, m: 14 },
                bc(a + 3, Cond::Hi, l.back),
            ] + super::super::btsim::ref_fit_insns(a + 4, l),
        ),
        lab(is, xt),
    ensures
        aflags_in(is, a, a + 8),
{
    let t = seq![
        Insn::CmpReg { n: 14, m: 1 },
        bc(a + 1, Cond::Hi, xt),
        Insn::CmpReg { n: 15, m: 14 },
        bc(a + 3, Cond::Hi, l.back),
    ] + super::super::btsim::ref_fit_insns(a + 4, l);
    assert forall|x: int| a <= x < a + 8 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, a, t, x);
    }
}

/// A backreference's unit loop, on to its end; with the bail class, the
/// unit that matched bails at or above 0x80 before the advance.
#[verifier::spinoff_prover]
proof fn lemma_ref_loop(is: Seq<Insn>, lp: int, l: BtLay)
    requires
        bctx(is, l),
        at_code(is, lp, ref_loop_insns(lp, l)),
        lab(is, lp + 13 + rlw(l.bail)),
    ensures
        aflags_in(is, lp, lp + 13 + rlw(l.bail)),
{
    // The compares and the subject's read, then the rest, each on a
    // prover of its own (rlimit headroom, #2290).
    lemma_ref_loop_head(is, lp, l);
    lemma_ref_loop_tail(is, lp, l);
}

/// [`lemma_ref_loop`]'s first ten words: the end and bound checks, the
/// units' compare.
#[verifier::spinoff_prover]
proof fn lemma_ref_loop_head(is: Seq<Insn>, lp: int, l: BtLay)
    requires
        bctx(is, l),
        at_code(is, lp, ref_loop_insns(lp, l)),
        lab(is, lp + 13 + rlw(l.bail)),
    ensures
        aflags_in(is, lp, lp + 10),
{
    let t = ref_loop_insns(lp, l);
    assert(t.len() == 13 + rlw(l.bail));
    assert forall|x: int| lp <= x < lp + 10 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, lp, t, x);
    }
}

/// [`lemma_ref_loop`]'s words from the tenth: the bail class's check, the
/// advance and the branch back to the loop's head.
#[verifier::spinoff_prover]
proof fn lemma_ref_loop_tail(is: Seq<Insn>, lp: int, l: BtLay)
    requires
        bctx(is, l),
        at_code(is, lp, ref_loop_insns(lp, l)),
    ensures
        aflags_in(is, lp + 10, lp + 13 + rlw(l.bail)),
{
    let t = ref_loop_insns(lp, l);
    assert(t.len() == 13 + rlw(l.bail));
    lemma_at(is, lp, t, lp);
    assert forall|x: int| lp + 10 <= x < lp + 13 + rlw(l.bail) implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, lp, t, x);
    }
}

/// A caseless backreference's template (BT-ref-i), on to its end.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_refi(is: Seq<Insn>, q: int, l: BtLay, g: int, unset: bool)
    requires
        bctx(is, l),
        at_code(is, q, refi_insns(q, l, g, unset)),
        lab(is, q + refi_len(unset, l.bail)),
    ensures
        aflags_in(is, q, q + refi_len(unset, l.bail)),
        refi_insns(q, l, g, unset).len() == refi_len(unset, l.bail),
        land(is[q]),
{
    let t = refi_insns(q, l, g, unset);
    let u = if unset {
        4int
    } else {
        0int
    };
    let lp = q + 6 + u;
    let lo = refi_loop_insns(lp, l);
    assert(t.len() == refi_len(unset, l.bail));
    lemma_at_sub(is, q, t, 6 + u, lo);
    lemma_refi_loop(is, lp, l);
    lemma_at(is, q, t, lp);
    assert forall|x: int| q <= x < lp implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
    }
    lemma_at(is, q, t, q);
}

/// A caseless backreference's unit loop, on to its end; with the bail
/// class, the pair's bail check before the compare (BT-ref-iU, #1440).
#[verifier::spinoff_prover]
proof fn lemma_refi_loop(is: Seq<Insn>, lp: int, l: BtLay)
    requires
        bctx(is, l),
        at_code(is, lp, refi_loop_insns(lp, l)),
        lab(is, lp + 17 + rliw(l.bail)),
    ensures
        aflags_in(is, lp, lp + 17 + rliw(l.bail)),
{
    let t = refi_loop_insns(lp, l);
    assert(t.len() == 17 + rliw(l.bail));
    lemma_at(is, lp, t, lp);
    if l.bail {
        // The subject's check's `b.lo` to the compare (#1440).
        lemma_at(is, lp, t, lp + 21);
    }
    assert forall|x: int| lp <= x < lp + 17 + rliw(l.bail) implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, lp, t, x);
    }
}

// ---- Class tests, probes, anchors and word boundaries ----

/// A class test, to `yes` or `no`.
proof fn lemma_cls(is: Seq<Insn>, pc: int, ins: Seq<bool>, n: int, yes: int, no: int)
    requires
        is.len() <= MAX_WORDS,
        0 <= n,
        at_code(is, pc, cls_insns(pc, ins, n, yes, no)),
        lab(is, yes),
        lab(is, no),
    ensures
        aflags_in(is, pc, pc + cls_len(ins, n)),
        land(is[pc]),
{
    let take = takes(ins, n);
    let to = if take {
        yes
    } else {
        no
    };
    let t = cls_insns(pc, ins, n, yes, no);
    let ch = chain_insns(pc, ins, take, 0, n, to);
    super::super::btanchor::lemma_cls_len(pc, ins, n, yes, no);
    lemma_at_sub(is, pc, t, 0, ch);
    lemma_chain(is, pc, ins, take, 0, n, to);
    let e = pc + ch.len();
    lemma_at(is, pc, t, e);
    assert(aflag_at(is, e));
    lemma_at(is, pc, t, pc);
}

/// A probe of the unit at the position: to `end` at the window's end,
/// else to `yes` or `no`. Its first instruction is `cmp x2, x1`.
#[verifier::spinoff_prover]
proof fn lemma_probe_at(is: Seq<Insn>, q: int, ins: Seq<bool>, n: int, bb: bool, end: int, yes: int, no: int)
    requires
        bx(is),
        0 <= n,
        at_code(is, q, probe_at(q, ins, n, bb, end, yes, no)),
        lab(is, end),
        lab(is, yes),
        lab(is, no),
    ensures
        aflags_in(is, q, q + pa_len(ins, n, bb)),
        probe_at(q, ins, n, bb, end, yes, no).len() == pa_len(ins, n, bb),
        is[q] is CmpX2X1,
{
    reveal(probe_at);
    let t = probe_at(q, ins, n, bb, end, yes, no);
    let b = bchk(q + 4, n, bb);
    let c = cls_insns(q + 4 + bk(bb), ins, n, yes, no);
    super::super::btanchor::lemma_cls_len(q + 4 + bk(bb), ins, n, yes, no);
    lemma_at_sub(is, q, t, 4, b);
    lemma_at_sub(is, q, t, 4 + bk(bb), c);
    lemma_bchk(is, q + 4, n, bb);
    lemma_cls(is, q + 4 + bk(bb), ins, n, yes, no);
    assert forall|x: int| q <= x < q + 4 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
    }
    lemma_at(is, q, t, q);
}

/// A probe of the unit before the position: to `yes` or `no`. Its first
/// instruction is a `sub`.
#[verifier::spinoff_prover]
proof fn lemma_probe_before(is: Seq<Insn>, q: int, ins: Seq<bool>, n: int, bb: bool, yes: int, no: int)
    requires
        bx(is),
        0 <= n,
        at_code(is, q, probe_before(q, ins, n, bb, yes, no)),
        lab(is, yes),
        lab(is, no),
    ensures
        aflags_in(is, q, q + pb_len(ins, n, bb)),
        probe_before(q, ins, n, bb, yes, no).len() == pb_len(ins, n, bb),
        is[q] is SubImm,
{
    reveal(probe_before);
    let t = probe_before(q, ins, n, bb, yes, no);
    let b = bchk(q + 5, n, bb);
    let c = cls_insns(q + 5 + bk(bb), ins, n, yes, no);
    super::super::btanchor::lemma_cls_len(q + 5 + bk(bb), ins, n, yes, no);
    lemma_at_sub(is, q, t, 5, b);
    lemma_at_sub(is, q, t, 5 + bk(bb), c);
    lemma_bchk(is, q + 5, n, bb);
    lemma_cls(is, q + 5 + bk(bb), ins, n, yes, no);
    assert forall|x: int| q <= x < q + 5 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
    }
    lemma_at(is, q, t, q);
}

/// `\Z`'s test, to `e` where it holds and `back` where not.
proof fn lemma_zed(is: Seq<Insn>, q: int, ins: Seq<bool>, n: int, bb: bool, e: int, back: int)
    requires
        bx(is),
        0 <= n,
        at_code(is, q, zed_insns(q, ins, n, bb, e, back)),
        lab(is, e),
        lab(is, back),
    ensures
        aflags_in(is, q, q + zed_len(ins, n, bb)),
        zed_insns(q, ins, n, bb, e, back).len() == zed_len(ins, n, bb),
        is[q] is CmpX2X1,
{
    let t = zed_insns(q, ins, n, bb, e, back);
    let pa = probe_at(q + 5, ins, n, bb, back, e, back);
    super::super::btanchor::lemma_cls_lens(ins, n);
    lemma_at_sub(is, q, t, 5, pa);
    lemma_probe_at(is, q + 5, ins, n, bb, back, e, back);
    assert forall|x: int| q <= x < q + 5 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
    }
    lemma_at(is, q, t, q);
}

/// An anchor's template, on to its end where it holds.
proof fn lemma_anchor(is: Seq<Insn>, q: int, l: BtLay, a: Anchor, ins: Seq<bool>)
    requires
        bctx(is, l),
        1 <= l.ncl <= 256,
        at_code(is, q, anchor_insns(q, l, a, ins)),
        lab(is, q + anchor_len(a, ins, l.ncl, l.bail)),
    ensures
        aflags_in(is, q, q + anchor_len(a, ins, l.ncl, l.bail)),
        land(is[q]),
{
    let e = q + anchor_len(a, ins, l.ncl, l.bail);
    let t = anchor_insns(q, l, a, ins);
    super::super::btanchor::lemma_anchor_len(q, l, ins, a);
    match a {
        Anchor::Dollar { endonly } => {
            if endonly {
                lemma_anchor_lit(is, q, l, a, ins);
            } else {
                lemma_anchor_dollar(is, q, l, ins);
            }
        },
        Anchor::SubjectEndOrNewline => {
            super::super::btanchor::lemma_cls_lens(ins, l.ncl);
            lemma_zed(is, q, ins, l.ncl, l.bail, e, l.back);
        },
        Anchor::DollarMultiline => {
            lemma_anchor_dml(is, q, l, ins);
        },
        Anchor::CircMultiline { alt_circumflex } => {
            lemma_anchor_cml(is, q, l, ins, alt_circumflex);
        },
        _ => {
            lemma_anchor_lit(is, q, l, a, ins);
        },
    }
}

/// An anchor whose template is a few instructions, each named.
#[verifier::spinoff_prover]
proof fn lemma_anchor_lit(is: Seq<Insn>, q: int, l: BtLay, a: Anchor, ins: Seq<bool>)
    requires
        bctx(is, l),
        1 <= l.ncl <= 256,
        a is SubjectStart || a is SubjectEnd || a is MatchStart || a is Circ || a == (Anchor::Dollar { endonly: true }),
        at_code(is, q, anchor_insns(q, l, a, ins)),
        lab(is, q + anchor_len(a, ins, l.ncl, l.bail)),
    ensures
        aflags_in(is, q, q + anchor_len(a, ins, l.ncl, l.bail)),
        land(is[q]),
{
    if a is SubjectStart || a is SubjectEnd || a is MatchStart {
        lemma_anchor_lit_a(is, q, l, a, ins);
    } else {
        lemma_anchor_lit_b(is, q, l, a, ins);
    }
}

/// [`lemma_anchor_lit`] for `\A`, `\z` and `\G`.
#[verifier::spinoff_prover]
proof fn lemma_anchor_lit_a(is: Seq<Insn>, q: int, l: BtLay, a: Anchor, ins: Seq<bool>)
    requires
        bctx(is, l),
        1 <= l.ncl <= 256,
        a is SubjectStart || a is SubjectEnd || a is MatchStart,
        at_code(is, q, anchor_insns(q, l, a, ins)),
        lab(is, q + anchor_len(a, ins, l.ncl, l.bail)),
    ensures
        aflags_in(is, q, q + anchor_len(a, ins, l.ncl, l.bail)),
        land(is[q]),
{
    let t = anchor_insns(q, l, a, ins);
    super::super::btanchor::lemma_anchor_len(q, l, ins, a);
    assert forall|x: int| q <= x < q + t.len() implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
    }
    lemma_at(is, q, t, q);
}

/// [`lemma_anchor_lit`] for `^` and `$` with `PCRE2_DOLLAR_ENDONLY`.
#[verifier::spinoff_prover]
proof fn lemma_anchor_lit_b(is: Seq<Insn>, q: int, l: BtLay, a: Anchor, ins: Seq<bool>)
    requires
        bctx(is, l),
        1 <= l.ncl <= 256,
        a is Circ || a == (Anchor::Dollar { endonly: true }),
        at_code(is, q, anchor_insns(q, l, a, ins)),
        lab(is, q + anchor_len(a, ins, l.ncl, l.bail)),
    ensures
        aflags_in(is, q, q + anchor_len(a, ins, l.ncl, l.bail)),
        land(is[q]),
{
    // One anchor a prover: the two together cost the prover more.
    if a is Circ {
        lemma_anchor_circ(is, q, l, ins);
    } else {
        lemma_anchor_endonly(is, q, l, ins);
    }
}

/// [`lemma_anchor_lit_b`] for `^`.
#[verifier::spinoff_prover]
proof fn lemma_anchor_circ(is: Seq<Insn>, q: int, l: BtLay, ins: Seq<bool>)
    requires
        bctx(is, l),
        1 <= l.ncl <= 256,
        at_code(is, q, anchor_insns(q, l, Anchor::Circ, ins)),
        lab(is, q + anchor_len(Anchor::Circ, ins, l.ncl, l.bail)),
    ensures
        aflags_in(is, q, q + anchor_len(Anchor::Circ, ins, l.ncl, l.bail)),
        land(is[q]),
{
    let t = anchor_insns(q, l, Anchor::Circ, ins);
    super::super::btanchor::lemma_anchor_len(q, l, ins, Anchor::Circ);
    assert forall|x: int| q <= x < q + t.len() implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
    }
    lemma_at(is, q, t, q);
}

/// [`lemma_anchor_lit_b`] for `$` with `PCRE2_DOLLAR_ENDONLY`.
#[verifier::spinoff_prover]
proof fn lemma_anchor_endonly(is: Seq<Insn>, q: int, l: BtLay, ins: Seq<bool>)
    requires
        bctx(is, l),
        1 <= l.ncl <= 256,
        at_code(is, q, anchor_insns(q, l, Anchor::Dollar { endonly: true }, ins)),
        lab(is, q + anchor_len(Anchor::Dollar { endonly: true }, ins, l.ncl, l.bail)),
    ensures
        aflags_in(is, q, q + anchor_len(Anchor::Dollar { endonly: true }, ins, l.ncl, l.bail)),
        land(is[q]),
{
    let a = Anchor::Dollar { endonly: true };
    let t = anchor_insns(q, l, a, ins);
    super::super::btanchor::lemma_anchor_len(q, l, ins, a);
    assert forall|x: int| q <= x < q + t.len() implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
    }
    lemma_at(is, q, t, q);
}

/// `$` but with `PCRE2_DOLLAR_ENDONLY`: the `NOTEOL` word, then `\Z`.
#[verifier::spinoff_prover]
proof fn lemma_anchor_dollar(is: Seq<Insn>, q: int, l: BtLay, ins: Seq<bool>)
    requires
        bctx(is, l),
        1 <= l.ncl <= 256,
        at_code(is, q, anchor_insns(q, l, Anchor::Dollar { endonly: false }, ins)),
        lab(is, q + anchor_len(Anchor::Dollar { endonly: false }, ins, l.ncl, l.bail)),
    ensures
        aflags_in(is, q, q + anchor_len(Anchor::Dollar { endonly: false }, ins, l.ncl, l.bail)),
        land(is[q]),
{
    let n = l.ncl;
    let bb = l.bail;
    let e = q + anchor_len(Anchor::Dollar { endonly: false }, ins, n, bb);
    let t = anchor_insns(q, l, Anchor::Dollar { endonly: false }, ins);
    let a = seq![Insn::LdrBlk { t: 11, k: B_NOTEOL }, cbw(q + 1, 11, true, l.back)];
    let z = zed_insns(q + 2, ins, n, bb, e, l.back);
    assert(t == a + z);
    super::super::btanchor::lemma_cls_lens(ins, n);
    lemma_at_code_split(is, q, a, z);
    lemma_zed(is, q + 2, ins, n, bb, e, l.back);
    assert forall|x: int| q <= x < q + 2 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, a, x);
    }
    lemma_at(is, q, a, q);
}

/// Multiline `$`: the probe of the unit at the position, then the
/// `NOTEOL` word at the end.
#[verifier::spinoff_prover]
proof fn lemma_anchor_dml(is: Seq<Insn>, q: int, l: BtLay, ins: Seq<bool>)
    requires
        bctx(is, l),
        1 <= l.ncl <= 256,
        at_code(is, q, anchor_insns(q, l, Anchor::DollarMultiline, ins)),
        lab(is, q + anchor_len(Anchor::DollarMultiline, ins, l.ncl, l.bail)),
    ensures
        aflags_in(is, q, q + anchor_len(Anchor::DollarMultiline, ins, l.ncl, l.bail)),
        land(is[q]),
{
    let n = l.ncl;
    let bb = l.bail;
    let e = q + anchor_len(Anchor::DollarMultiline, ins, n, bb);
    let t = anchor_insns(q, l, Anchor::DollarMultiline, ins);
    let at_end = q + pa_len(ins, n, bb);
    let pa = probe_at(q, ins, n, bb, at_end, e, l.back);
    let b = seq![Insn::LdrBlk { t: 11, k: B_NOTEOL }, cbw(at_end + 1, 11, true, l.back)];
    assert(t == pa + b);
    super::super::btanchor::lemma_cls_lens(ins, n);
    lemma_at_code_split(is, q, pa, b);
    lemma_at(is, at_end, b, at_end);
    lemma_probe_at(is, q, ins, n, bb, at_end, e, l.back);
    assert forall|x: int| at_end <= x < at_end + 2 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, at_end, b, x);
    }
}

/// Multiline `^`: at the start, the `NOTBOL` word; else (not at the end,
/// without `PCRE2_ALT_CIRCUMFLEX`) the probe of the unit before.
#[verifier::spinoff_prover]
proof fn lemma_anchor_cml(is: Seq<Insn>, q: int, l: BtLay, ins: Seq<bool>, alt: bool)
    requires
        bctx(is, l),
        1 <= l.ncl <= 256,
        at_code(is, q, anchor_insns(q, l, Anchor::CircMultiline { alt_circumflex: alt }, ins)),
        lab(is, q + anchor_len(Anchor::CircMultiline { alt_circumflex: alt }, ins, l.ncl, l.bail)),
    ensures
        aflags_in(is, q, q + anchor_len(Anchor::CircMultiline { alt_circumflex: alt }, ins, l.ncl, l.bail)),
        land(is[q]),
{
    let n = l.ncl;
    let bb = l.bail;
    let back = l.back;
    let e = q + anchor_len(Anchor::CircMultiline { alt_circumflex: alt }, ins, n, bb);
    let t = anchor_insns(q, l, Anchor::CircMultiline { alt_circumflex: alt }, ins);
    let a2 = if alt {
        0int
    } else {
        2int
    };
    let a = seq![
        cbx(q, 2, true, q + 4),
        Insn::LdrBlk { t: 11, k: B_NOTBOL },
        cbw(q + 2, 11, true, back),
        b_to(q + 3, e),
    ];
    let b = if alt {
        seq![]
    } else {
        seq![Insn::CmpX2X1, bc(q + 5, Cond::Eq, back)]
    };
    let pk = cml_pk(alt, bb);
    let w = pkw(n, bb, pk);
    let pt = pk_tail(q + 4 + a2, n, bb, pk);
    let pb = probe_before(q + 4 + a2 + w, ins, n, bb, e, back);
    assert(t == a + b + pt + pb);
    super::super::btanchor::lemma_cls_lens(ins, n);
    lemma_at_code_split(is, q, a + b + pt, pb);
    lemma_at_code_split(is, q, a + b, pt);
    lemma_at_code_split(is, q, a, b);
    lemma_probe_before(is, q + 4 + a2 + w, ins, n, bb, e, back);
    lemma_pk_tail(is, q + 4 + a2, n, bb, pk);
    if !alt {
        lemma_at(is, q + 4, b, q + 4);
    }
    assert forall|x: int| q <= x < q + 4 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, a, x);
    }
    assert forall|x: int| q + 4 <= x < q + 4 + a2 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q + 4, b, x);
    }
    lemma_at(is, q, a, q);
}

/// A word boundary's template, on to its end where it holds.
#[verifier::spinoff_prover]
proof fn lemma_wb(is: Seq<Insn>, q: int, l: BtLay, neg: bool, ins: Seq<bool>)
    requires
        bctx(is, l),
        1 <= l.ncl <= 256,
        at_code(is, q, wb_insns(q, l, neg, ins)),
        lab(is, q + wb_len(ins, l.ncl, l.bail)),
    ensures
        aflags_in(is, q, q + wb_len(ins, l.ncl, l.bail)),
        land(is[q]),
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
    let t = wb_insns(q, l, neg, ins);
    super::super::btanchor::lemma_cls_lens(ins, n);
    let pb = probe_before(q + 3, ins, n, bb, bw, bn);
    let p1 = probe_at(bw, ins, n, bb, rne, req, rne);
    let p2 = probe_at(bn, ins, n, bb, req, rne, req);
    lemma_at_sub(is, q, t, 3, pb);
    lemma_at_sub(is, q, t, bw - q, p1);
    lemma_at_sub(is, q, t, bn - q, p2);
    lemma_probe_at(is, bn, ins, n, bb, req, rne, req);
    lemma_probe_at(is, bw, ins, n, bb, rne, req, rne);
    lemma_probe_before(is, q + 3, ins, n, bb, bw, bn);
    assert forall|x: int| q <= x < q + 3 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
    }
    lemma_at(is, q, t, q);
}

// ---- The templates ----

/// The control item at `k`, at `q`.
proof fn lemma_ctl(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        bctx(is, l),
        charges_ok(p, l),
        1 <= nv(l),
        0 <= k < p.insts@.len() == l.heads.len() == l.site.len(),
        inst_ok(p, l, k),
        at_code(is, q, ctl_insns(p, l, k, q)),
        lab(is, q + ctl_insns(p, l, k, q).len()),
    ensures
        aflags_in(is, q, q + ctl_insns(p, l, k, q).len()),
        lab(is, q),
{
    reveal(inst_ok);
    reveal(charges_ok);
    let t = ctl_insns(p, l, k, q);
    match p.insts@[k] {
        Inst::Split { first, .. } => {
            assert(super::super::btsim::goes_to(p.insts@[k], k, first as int));
            let pu = push_insns(q, l.site[k], l);
            lemma_push_len(q, l.site[k], l);
            lemma_at_sub(is, q, t, 0, pu);
            lemma_push(is, q, l.site[k], l);
            assert forall|x: int| q + push_len(l) <= x < q + t.len() implies #[trigger] aflag_at(is, x) by {
                lemma_at(is, q, t, x);
            }
        },
        _ => {
            if let Inst::Jump(j) = p.insts@[k] {
                assert(super::super::btsim::goes_to(p.insts@[k], k, j as int));
            }
            assert forall|x: int| q <= x < q + t.len() implies #[trigger] aflag_at(is, x) by {
                lemma_at(is, q, t, x);
            }
            if t.len() > 0 {
                lemma_at(is, q, t, q);
            }
        },
    }
}

/// A group's start or end at `k`, at `q` ([`group_insns`], BT-group), on to
/// its end: each `b.cond` after its compare, each branch to a place that
/// lands (the scan's back edge to its own first word, a `sub`).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_group(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        bctx(is, l),
        charges_ok(p, l),
        1 <= nv(l),
        0 <= l.ncl,
        0 <= k < p.insts@.len() == l.heads.len() == l.site.len() == l.dw.len() == l.chg.len(),
        inst_ok(p, l, k),
        p.insts@[k] is AtomicStart || p.insts@[k] is AtomicEnd || ((p.insts@[k] is LookStart || p.insts@[k] is LookEnd)
            && !look1_part(p, k)),
        p.insts@[k] is LookStart || !super::super::btnapl::own_n(p, l, k),
        at_code(is, q, group_insns(p, l, k, q)),
        lab(is, q + group_insns(p, l, k, q).len()),
    ensures
        aflags_in(is, q, q + group_insns(p, l, k, q).len()),
        lab(is, q),
{
    reveal(inst_ok);
    reveal(charges_ok);
    // BT-napl: a non-atomic lookaround's start is laid out as a group's.
    assert(group_ok(p, l, k) || super::super::btnapl::start_ok(p, l, k));
    assert(0 <= l.chg[k + 1]);
    assert(l.chg[k + 1] > 0);
    assert(lab(is, l.heads[k + 1]));
    if let Inst::LookStart { end, cond_no, .. } = p.insts@[k] {
        assert(super::super::btsim::goes_to(p.insts@[k], k, end as int + 1));
        assert(l.chg[end as int + 1] > 0);
        assert(lab(is, l.heads[end as int + 1]));
        // An assertion condition's "no" branch (BT-look-cond).
        if let Some(tn) = cond_no {
            assert(super::super::btsim::goes_to(p.insts@[k], k, tn as int));
            assert(l.chg[tn as int] > 0);
            assert(lab(is, l.heads[tn as int]));
        }
    }
    if p.insts@[k] is LookEnd {
        let j0 = l.dw[k];
        assert(0 <= j0 < k);
        if let Inst::LookStart { cond_no: Some(tn), .. } = p.insts@[j0] {
            assert((tn as int) < p.insts@.len());
            assert(super::super::btsim::goes_to(p.insts@[j0], j0, tn as int));
            assert(l.chg[tn as int] > 0);
            assert(lab(is, l.heads[tn as int]));
            assert(p.insts@[j0]->LookStart_end as int == k);
            assert(lab(is, super::super::btsim::ctgt(p, l, j0)));
        }
    }
    lemma_group_body(is, p, l, k, q);
}

/// A verb's push at `q` ([`verb_insns`], BT-verbs), on to the next head.
#[verifier::spinoff_prover]
proof fn lemma_verb(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        bctx(is, l),
        charges_ok(p, l),
        1 <= nv(l),
        0 <= k < p.insts@.len() == l.heads.len() == l.site.len() == l.dw.len() == l.chg.len(),
        inst_ok(p, l, k),
        p.insts@[k] is Verb,
        !crate::vm::spec::accept_at(p, k),
        at_code(is, q, verb_insns(p, l, k, q)),
        lab(is, q + verb_insns(p, l, k, q).len()),
    ensures
        aflags_in(is, q, q + verb_insns(p, l, k, q).len()),
        lab(is, q),
{
    reveal(inst_ok);
    reveal(charges_ok);
    reveal(verb_insns);
    assert(verb_ok(p, l, k) || super::super::btskipn::skipn_ok(p, l, k));
    assert(0 <= l.chg[k + 1]);
    assert(l.chg[k + 1] > 0);
    assert(lab(is, l.heads[k + 1]));
    let t = verb_insns(p, l, k, q);
    let pl = push_len(l);
    // BT-recurse-then (#2423): the link's load before the push.
    let r = super::super::btsim::rk(l);
    let h = l.heads[k + 1];
    if crate::vm::spec::mark_name(p, k) is Some {
        // BT-mark part 3: the mark's store, then the push.
        let m = super::super::btsim::mark_insns(p, l, k, q);
        let q7 = q + 7;
        let tl = verb_tail(q7, l.site[k], h, l);
        assert(t == m + tl);
        assert(m.len() == 7);
        lemma_at_sub(is, q, t, 7, tl);
        lemma_verb_tail(is, q7, l.site[k], h, l);
        lemma_mark(is, p, l, k, q);
        lemma_in_cat(is, q, q7, q7 + r + pl + 1);
    } else {
        let tl = verb_tail(q, l.site[k], h, l);
        assert(t == tl);
        lemma_verb_tail(is, q, l.site[k], h, l);
    }
}

/// A verb's push from `q` (BT-recurse-then, #2423): the link's load
/// ([`lk_ld`](super::super::btsim::lk_ld)), the push of site `s` and the
/// branch to `h`.
spec fn verb_tail(q: int, s: int, h: int, l: BtLay) -> Seq<Insn> {
    let r = super::super::btsim::rk(l);
    super::super::btsim::lk_ld(l) + push_insns(q + r, s, l) + seq![b_to(q + r + push_len(l), h)]
}

/// [`verb_tail`]'s flags, and its first word a landing one.
proof fn lemma_verb_tail(is: Seq<Insn>, q: int, s: int, h: int, l: BtLay)
    requires
        bx(is),
        1 <= nv(l),
        at_code(is, q, verb_tail(q, s, h, l)),
        lab(is, h),
    ensures
        aflags_in(is, q, q + super::super::btsim::rk(l) + push_len(l) + 1),
        verb_tail(q, s, h, l).len() == super::super::btsim::rk(l) + push_len(l) + 1,
        lab(is, q),
{
    let t = verb_tail(q, s, h, l);
    let pl = push_len(l);
    let r = super::super::btsim::rk(l);
    let ld = super::super::btsim::lk_ld(l);
    lemma_push_len(q + r, s, l);
    let pu = push_insns(q + r, s, l);
    assert(ld.len() == r);
    lemma_at_sub(is, q, t, 0, ld);
    lemma_at_sub(is, q, t, r, pu);
    lemma_push(is, q + r, s, l);
    lemma_at(is, q, t, q + r + pl);
    assert(aflag_at(is, q + r + pl));
    if r > 0 {
        lemma_at(is, q, ld, q);
        assert(aflag_at(is, q));
    }
    assert(aflags_in(is, q, q + r));
    lemma_in_cat(is, q, q + r, q + r + pl);
    lemma_in_cat(is, q, q + r + pl, q + r + pl + 1);
    assert(lab(is, q));
}

/// A mark-setting verb's store at `q` (BT-mark part 3,
/// `btsim::mark_insns`): a store with its trail charge, then a plain
/// store, the push after it.
proof fn lemma_mark(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        bctx(is, l),
        1 <= nv(l),
        crate::vm::spec::mark_name(p, k) is Some,
        at_code(is, q, verb_insns(p, l, k, q)),
    ensures
        aflags_in(is, q, q + 7),
        land(is[q]),
{
    reveal(verb_insns);
    let t = verb_insns(p, l, k, q);
    let n = crate::vm::spec::mark_name(p, k)->0 as int;
    let pre = seq![Insn::LdrBlk { t: 11, k: (d0(l) + n) as u32 }];
    let st = store_insns(q, pre, 11, vmark(l), l);
    let sb = seq![Insn::StrBlk { t: 11, k: blast(l) as u32 }];
    assert(super::super::btsim::mark_insns(p, l, k, q) == st + sb);
    assert(st.len() == 6);
    lemma_push_len(q + 7, l.site[k], l);
    assert(t.len() > 7);
    lemma_at_sub(is, q, t, 0, st);
    lemma_at_sub(is, q, t, 6, sb);
    lemma_at(is, q, t, q + 7);
    // BT-recurse-then (#2423): the link's load, or the push's first word.
    assert(is[q + 7] is AddImm || is[q + 7] is LdrBlk);
    assert(lab(is, q + 6));
    lemma_store(is, q, pre, 11, vmark(l), l);
    lemma_plain(is, q + 6, sb);
    lemma_in_cat(is, q, q + 6, q + 7);
}

/// An `(*ACCEPT)`'s template at `q` (`btsim::accept_insns`, BT-accept),
/// on to its end: the match test, whose `ENDANCHORED` exit is the drain,
/// its back edge to its own pop guard, to the backtrack routine; or a `LookEnd`'s scan and site check, then the backtrack routine
/// or the start's store and on to `ctgt`, a charged head.
#[verifier::spinoff_prover]
proof fn lemma_accept(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        bctx(is, l),
        charges_ok(p, l),
        1 <= nv(l),
        0 <= k < p.insts@.len() == l.heads.len() == l.site.len() == l.dw.len() == l.chg.len(),
        inst_ok(p, l, k),
        crate::vm::spec::accept_at(p, k),
        at_code(is, q, super::super::btsim::accept_insns(p, l, k, q)),
    ensures
        aflags_in(is, q, q + super::super::btsim::accept_insns(p, l, k, q).len()),
        lab(is, q),
{
    // BT-vlb (headroom): no variable-length lookbehind's facts are read.
    hide(crate::vm::spec_vlb::look_v_at);
    hide(super::super::btvlb::v_ok);
    if l.dw[k] == k && !super::super::btsim::acc_norec(p) {
        lemma_accept_rec_at(is, p, l, k, q);
        return;
    }
    if l.dw[k] != k {
        lemma_accept_look(is, p, l, k, q);
        return;
    }
    reveal(inst_ok);
    reveal(charges_ok);
    assert(super::super::btsim::accept_ok(p, l, k));
    let t = super::super::btsim::accept_insns(p, l, k, q);
    assert(t == super::super::btsim::acc_top_insns(q, l));
    lemma_acc_top(is, l, q);
}

/// [`lemma_accept`] inside the lookaround `dw[k]` names: the scan and
/// site check, then the backtrack routine or the start's store and on to
/// `ctgt`, a charged head.
#[verifier::spinoff_prover]
proof fn lemma_accept_look(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        bctx(is, l),
        charges_ok(p, l),
        1 <= nv(l),
        0 <= k < p.insts@.len() == l.heads.len() == l.site.len() == l.dw.len() == l.chg.len(),
        inst_ok(p, l, k),
        crate::vm::spec::accept_at(p, k),
        at_code(is, q, super::super::btsim::accept_insns(p, l, k, q)),
        l.dw[k] != k,
    ensures
        aflags_in(is, q, q + super::super::btsim::accept_insns(p, l, k, q).len()),
        lab(is, q),
{
    hide(crate::vm::spec_vlb::look_v_at);
    hide(super::super::btvlb::v_ok);
    reveal(inst_ok);
    reveal(charges_ok);
    assert(super::super::btsim::accept_ok(p, l, k));
    let t = super::super::btsim::accept_insns(p, l, k, q);
    let j0 = l.dw[k];
    if let Inst::LookStart { end, cond_no, .. } = p.insts@[j0] {
        assert(super::super::btsim::goes_to(p.insts@[j0], j0, end as int + 1));
        assert(l.chg[end as int + 1] > 0);
        assert(lab(is, l.heads[end as int + 1]));
        if let Some(tn) = cond_no {
            assert(super::super::btsim::goes_to(p.insts@[j0], j0, tn as int));
            assert(l.chg[tn as int] > 0);
            assert(lab(is, l.heads[tn as int]));
        }
    }
    assert(lab(is, super::super::btsim::ctgt(p, l, j0)));
    let sc = super::super::btsim::scan_insns(q, l, super::super::btnapla::acc_t(l));
    assert(t.subrange(0, 7) == sc);
    lemma_at_sub(is, q, t, 0, sc);
    assert forall|x: int| q <= x < q + t.len() implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
        lemma_at(is, q, t, q);
    }
    lemma_at(is, q, t, q);
}

/// An `(*ACCEPT)`'s template at the top level in a program with recursion
/// at `q` (BT-accept-rec, #1771, `btsim::acc_rec_insns`), on a prover of
/// its own: the scan's round's branches (to itself, its call's test, the
/// found frame's repush and the no-call path), the branch to the called
/// group's end `to`, a charged head, the repush loop's, and the match
/// test's.
#[verifier::spinoff_prover]
proof fn lemma_accept_rec(is: Seq<Insn>, l: BtLay, q: int, to: int)
    requires
        bctx(is, l),
        lab(is, to),
        at_code(is, q, super::super::btsim::acc_rec_insns(q, l, to)),
    ensures
        aflags_in(is, q, q + 60),
        lab(is, q),
{
    reveal(super::super::btsim::acc_rec_insns);
    let a = super::super::btsim::vlv_insns();
    let sr = super::super::btrecurse::scan_round(q + 3, l, q + 25);
    let rp = super::super::btsim::repush_insns(q + 20, l);
    let mid = seq![
        b_to(q + 24, to),
        Insn::LdrBlk { t: 15, k: super::super::btenc::B_ZERO },
        Insn::SubImm { d: 15, n: 15, imm: 1 },
    ];
    let rl = super::super::btrecurse::repush_loop(q + 27, l, q + 37);
    let at = super::super::btsim::acc_top_insns(q + 37, l);
    assert(super::super::btsim::acc_rec_insns(q, l, to) == a + sr + rp + mid + rl + at);
    lemma_at_code_split(is, q, a + sr + rp + mid + rl, at);
    lemma_at_code_split(is, q, a + sr + rp + mid, rl);
    lemma_at_code_split(is, q, a + sr + rp, mid);
    lemma_at_code_split(is, q, a + sr, rp);
    lemma_at_code_split(is, q, a, sr);
    // The places branched to inside: the found frame's repush, the
    // no-call path, the match test.
    lemma_at(is, q + 20, rp, q + 20);
    lemma_at(is, q + 24, mid, q + 25);
    lemma_at(is, q + 37, at, q + 37);
    assert(lab(is, q + 20) && lab(is, q + 25) && lab(is, q + 37));
    // The level and the count: no branch.
    assert forall|x: int| q <= x < q + 3 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, a, x);
    }
    lemma_at(is, q, a, q);
    lemma_rround(is, l, q + 3, q + 25);
    assert forall|x: int| q + 20 <= x < q + 27 implies #[trigger] aflag_at(is, x) by {
        if x < q + 24 {
            lemma_at(is, q + 20, rp, x);
        } else {
            lemma_at(is, q + 24, mid, x);
        }
    }
    lemma_rloop(is, l, q + 27, q + 37);
    lemma_acc_top(is, l, q + 37);
    lemma_in_cat(is, q, q + 3, q + 20);
    lemma_in_cat(is, q, q + 20, q + 27);
    lemma_in_cat(is, q, q + 27, q + 37);
    lemma_in_cat(is, q, q + 37, q + 60);
}

/// An `(*ACCEPT)`'s template at the top level in a program with recursion
/// (BT-accept-rec): [`lemma_accept`]'s arm on a prover of its own, its
/// group's end a charged head.
#[verifier::spinoff_prover]
proof fn lemma_accept_rec_at(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        bctx(is, l),
        0 <= k < p.insts@.len() == l.heads.len() == l.site.len() == l.dw.len() == l.chg.len(),
        inst_ok(p, l, k),
        crate::vm::spec::accept_at(p, k),
        l.dw[k] == k && !super::super::btsim::acc_norec(p),
        at_code(is, q, super::super::btsim::accept_insns(p, l, k, q)),
    ensures
        aflags_in(is, q, q + super::super::btsim::accept_insns(p, l, k, q).len()),
        lab(is, q),
{
    reveal(inst_ok);
    assert(super::super::btsim::accept_ok(p, l, k));
    assert(super::super::btsim::acc_rec_ok(p, l));
    let r = super::super::btsim::acc_tgt(p, l);
    assert(l.chg[r] > 0);
    assert(lab(is, l.heads[r]));
    let t = super::super::btsim::acc_rec_insns(q, l, l.heads[r]);
    super::super::btsim::lemma_acc_rec_len(q, l, l.heads[r]);
    assert(super::super::btsim::accept_insns(p, l, k, q) == t);
    lemma_accept_rec(is, l, q, l.heads[r]);
}

/// The compare over `cs[i..]` at `at` (BT-cond-R, #1794,
/// `btsim::ctree_insns`): each `b.eq` after its compare, to `yes`, a
/// [`lab`].
proof fn lemma_ctree_flags(is: Seq<Insn>, l: BtLay, cs: Seq<int>, i: int, at: int, yes: int)
    requires
        bx(is),
        0 <= at,
        0 <= i <= cs.len(),
        at_code(is, at, super::super::btsim::ctree_insns(l, cs, i, at, yes)),
        lab(is, yes),
    ensures
        aflags_in(is, at, at + 2 * (cs.len() - i)),
    decreases cs.len() - i,
{
    if i < cs.len() {
        let t = super::super::btsim::ctree_insns(l, cs, i, at, yes);
        let h = seq![Insn::CmpImm { n: 9, imm: l.site[cs[i]] as u32 }, bc(at + 1, Cond::Eq, yes)];
        let rest = super::super::btsim::ctree_insns(l, cs, i + 1, at + 2, yes);
        assert(t == h + rest);
        lemma_at_code_split(is, at, h, rest);
        lemma_ctree_flags(is, l, cs, i + 1, at + 2, yes);
        assert forall|x: int| at <= x < at + 2 implies #[trigger] aflag_at(is, x) by {
            lemma_at(is, at, h, x);
        }
        lemma_in_cat(is, at, at + 2, at + 2 * (cs.len() - i));
    }
}

/// A recursion condition's template at `q` (BT-cond-R, #1794,
/// `btsim::condr_insns`; BT-link S4, #2255), on a prover of its own: the
/// call link's load's branches ([`lemma_rlink`], to the "no" branch's
/// head and the bail exit), the compare's to the next head, the `b` to
/// a branch's head, each a [`lab`]. `lemma_cond` takes it for a
/// recursion condition.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_condr_flags(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        bctx(is, l),
        0 <= q,
        0 <= k < p.insts@.len(),
        p.insts@[k] is Cond,
        at_code(is, q, super::super::btsim::condr_insns(p, l, k, q)),
        lab(is, q + super::super::btsim::condr_len(super::super::btsim::condr_calls(p, p.insts@[k]->cond).len() as int)),
        lab(is, l.heads[p.insts@[k]->no as int]),
    ensures
        aflags_in(
            is,
            q,
            q + super::super::btsim::condr_len(super::super::btsim::condr_calls(p, p.insts@[k]->cond).len() as int),
        ),
        lab(is, q),
{
    reveal(super::super::btsim::condr_insns);
    let cond = p.insts@[k]->cond;
    let no = p.insts@[k]->no as int;
    let nh = l.heads[no];
    let cs = super::super::btsim::condr_calls(p, cond);
    let m = cs.len() as int;
    let t = q + 11 + 2 * m;
    let e = q + super::super::btsim::condr_len(m);
    let to = if cond is Recursion {
        e
    } else {
        nh
    };
    let a = super::super::btrecurse::link_insns(q, l, nh);
    let tr = super::super::btsim::ctree_insns(l, cs, 0, q + 11, e);
    let mb = seq![b_to(t, to)];
    super::super::btsim::lemma_ctree_len(l, cs, 0, q + 11, e);
    assert(super::super::btsim::condr_insns(p, l, k, q) =~= a + tr + mb);
    lemma_at_code_split(is, q, a + tr, mb);
    lemma_at_code_split(is, q, a, tr);
    // The call link's load (BT-link S4), to the "no" branch's head.
    lemma_rlink(is, l, q, nh);
    lemma_ctree_flags(is, l, cs, 0, q + 11, e);
    lemma_at(is, t, mb, t);
    assert(aflag_at(is, t));
    assert(aflags_in(is, t, e));
    lemma_in_cat(is, q, q + 11, t);
    lemma_in_cat(is, q, t, e);
}

/// `(*ACCEPT)`'s match test at `q` (`btsim::acc_top_insns`): its
/// `ENDANCHORED` exit is the drain, its back edge to its own pop guard, to
/// the backtrack routine.
#[verifier::spinoff_prover]
proof fn lemma_acc_top(is: Seq<Insn>, l: BtLay, q: int)
    requires
        bctx(is, l),
        at_code(is, q, super::super::btsim::acc_top_insns(q, l)),
    ensures
        aflags_in(is, q, q + 23),
        lab(is, q),
{
    let t = super::super::btsim::acc_top_insns(q, l);
    assert forall|x: int| q <= x < q + 23 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
        lemma_at(is, q, t, q + 11);
        lemma_at(is, q, t, q + 15);
        lemma_at(is, q, t, q + 18);
    }
    lemma_at(is, q, t, q);
}

/// [`lemma_group`] given the places its branches go to.
#[verifier::spinoff_prover]
proof fn lemma_group_body(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        bctx(is, l),
        1 <= nv(l),
        0 <= l.ncl,
        0 <= k,
        k + 1 < p.insts@.len() == l.heads.len(),
        p.insts@[k] is AtomicStart || p.insts@[k] is AtomicEnd || ((p.insts@[k] is LookStart || p.insts@[k] is LookEnd)
            && !look1_part(p, k)),
        at_code(is, q, group_insns(p, l, k, q)),
        lab(is, q + group_insns(p, l, k, q).len()),
        lab(is, l.heads[k + 1]),
        p.insts@[k] matches Inst::LookStart { end, .. } ==> (end as int) + 1 < l.heads.len() && lab(
            is,
            l.heads[end as int + 1],
        ),
        // An assertion condition's "no" branch (BT-look-cond).
        p.insts@[k] matches Inst::LookStart { cond_no: Some(tn), .. } ==> 0 <= (tn as int) < l.heads.len() && lab(
            is,
            l.heads[tn as int],
        ),
        p.insts@[k] is LookEnd && (p.insts@[l.dw[k]] matches Inst::LookStart {
            cond_no: Some(_),
            ..
        }) ==> lab(is, super::super::btsim::ctgt(p, l, l.dw[k])),
    ensures
        aflags_in(is, q, q + group_insns(p, l, k, q).len()),
        lab(is, q),
{
    let t = group_insns(p, l, k, q);
    let pl = push_len(l);
    let r = super::super::btsim::rk(l);
    lemma_push_len(q + r, l.site[k], l);
    let behind = p.insts@[k] matches Inst::LookStart { look, .. } && look.kind is Behind;
    if p.insts@[k] is AtomicStart || (p.insts@[k] is LookStart && !behind) {
        // BT-link S2: the link's load, then the push.
        let ld = super::super::btsim::lk_ld(l);
        let pu = push_insns(q + r, l.site[k], l);
        let tl = seq![b_to(q + r + pl, l.heads[k + 1])];
        assert(t == ld + pu + tl);
        lemma_at_sub(is, q, t, 0, ld);
        lemma_at_sub(is, q, t, r, pu);
        lemma_push(is, q + r, l.site[k], l);
        lemma_at(is, q, t, q + r + pl);
        assert(aflag_at(is, q + r + pl));
        if r > 0 {
            lemma_at(is, q, ld, q);
            assert(aflag_at(is, q));
            assert(lab(is, q));
        }
        assert(aflags_in(is, q, q + r));
        lemma_in_cat(is, q, q + r, q + r + pl);
        lemma_in_cat(is, q, q + r + pl, q + r + pl + 1);
    } else if behind {
        lemma_group_behind_f(is, p, l, k, q);
    } else {
        lemma_group_end_f(is, p, l, k, q);
    }
}

/// [`lemma_group_body`] for a lookbehind's start.
#[verifier::spinoff_prover]
proof fn lemma_group_behind_f(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        bctx(is, l),
        1 <= nv(l),
        0 <= l.ncl,
        0 <= k,
        k + 1 < p.insts@.len() == l.heads.len(),
        p.insts@[k] matches Inst::LookStart { look, .. } && look.kind is Behind,
        at_code(is, q, group_insns(p, l, k, q)),
        lab(is, l.heads[k + 1]),
        p.insts@[k] matches Inst::LookStart { end, .. } ==> (end as int) + 1 < l.heads.len() && lab(
            is,
            l.heads[end as int + 1],
        ),
        // An assertion condition's "no" branch (BT-look-cond).
        p.insts@[k] matches Inst::LookStart { cond_no: Some(tn), .. } ==> 0 <= (tn as int) < l.heads.len() && lab(
            is,
            l.heads[tn as int],
        ),
        p.insts@[k] is LookEnd && (p.insts@[l.dw[k]] matches Inst::LookStart {
            cond_no: Some(_),
            ..
        }) ==> lab(is, super::super::btsim::ctgt(p, l, l.dw[k])),
    ensures
        aflags_in(is, q, q + group_insns(p, l, k, q).len()),
        lab(is, q),
{
    let t = group_insns(p, l, k, q);
    let pl = push_len(l);
    let r = super::super::btsim::rk(l);
    lemma_push_len(q + 6 + r, l.site[k], l);
    if let Inst::LookStart { look, end, .. } = p.insts@[k] {
        if let LookKind::Behind { max, .. } = look.kind {
            if super::super::btsim::gwide(l, max) {
                // BT-lbu-c: with the wide guard.
                reveal(super::super::btsim::gwide_insns);
                let no = super::super::btsim::gno(p, l, k);
                assert(lab(is, no));
                lemma_behind_parts_w(is, l, q, max, no, l.site[k], l.heads[k + 1]);
                return;
            }
            let no = super::super::btsim::gno(p, l, k);
            let g = super::super::btsim::gbehind_insns(q, max, no);
            let ld = super::super::btsim::lk_ld(l);
            let pu = push_insns(q + 6 + r, l.site[k], l);
            let p0 = q + 6 + r + pl;
            let mv = super::super::btsim::gmove_insns(p0);
            let tl = seq![b_to(p0 + 5, l.heads[k + 1])];
            assert(t == g + ld + pu + mv + tl);
            assert(lab(is, no));
            lemma_behind_parts(is, l, q, max, no, l.site[k], l.heads[k + 1]);
        }
    }
}

/// [`lemma_group_behind_f`]'s words, with no program in its context: the
/// lookbehind's check, the frame's push, the move and the branch on.
#[verifier::spinoff_prover]
proof fn lemma_behind_parts(is: Seq<Insn>, l: BtLay, q: int, max: u32, no: int, site: int, h: int)
    requires
        lab(is, no),
        lab(is, h),
        bctx(is, l),
        1 <= nv(l),
        at_code(
            is,
            q,
            super::super::btsim::gbehind_insns(q, max, no) + super::super::btsim::lk_ld(l) + push_insns(
                q + 6 + super::super::btsim::rk(l),
                site,
                l,
            ) + super::super::btsim::gmove_insns(q + 6 + super::super::btsim::rk(l) + push_len(l)) + seq![
                b_to(q + 6 + super::super::btsim::rk(l) + push_len(l) + 5, h),
            ],
        ),
    ensures
        aflags_in(is, q, q + 6 + super::super::btsim::rk(l) + push_len(l) + 6),
        lab(is, q),
{
    // The push's words are [`lemma_push`]'s, as in [`lemma_behind_parts_w`].
    hide(push_insns);
    let pl = push_len(l);
    let r = super::super::btsim::rk(l);
    lemma_push_len(q + 6 + r, site, l);
    let g = super::super::btsim::gbehind_insns(q, max, no);
    let ld = super::super::btsim::lk_ld(l);
    let pu = push_insns(q + 6 + r, site, l);
    let p0 = q + 6 + r + pl;
    let mv = super::super::btsim::gmove_insns(p0);
    let tl = seq![b_to(p0 + 5, h)];
    let t = g + ld + pu + mv + tl;
    lemma_at_sub(is, q, t, 0, g);
    lemma_at_sub(is, q, t, 6, ld);
    lemma_at_sub(is, q, t, 6 + r, pu);
    lemma_at_sub(is, q, t, 6 + r + pl, mv);
    lemma_at_sub(is, q, t, 6 + r + pl + 5, tl);
    lemma_push(is, q + 6 + r, site, l);
    assert forall|x: int| q <= x < q + 6 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, g, x);
    }
    // BT-link S2: the link's load, no branch.
    assert forall|x: int| q + 6 <= x < q + 6 + r implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q + 6, ld, x);
    }
    assert forall|x: int| p0 <= x < p0 + 5 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, p0, mv, x);
    }
    lemma_at(is, p0 + 5, tl, p0 + 5);
    assert(aflag_at(is, p0 + 5));
    lemma_in_cat(is, q, q + 6, q + 6 + r);
    lemma_in_cat(is, q, q + 6 + r, p0);
    lemma_in_cat(is, q, p0, p0 + 5);
    lemma_in_cat(is, q, p0 + 5, p0 + 6);
    lemma_at(is, q, g, q);
}

/// [`lemma_behind_parts`] with the wide guard (BT-lbu-c, `btsim::gwide`)
/// at `q + 6` (`btlookn::lemma_wguard_flags`).
#[verifier::spinoff_prover]
proof fn lemma_behind_parts_w(is: Seq<Insn>, l: BtLay, q: int, max: u32, no: int, site: int, h: int)
    requires
        lab(is, no),
        lab(is, h),
        bctx(is, l),
        1 <= nv(l),
        0 <= l.ncl,
        at_code(
            is,
            q,
            super::super::btsim::gbehind_insns(q, max, no) + super::super::btlookn::wguard_insns(q + 6, max, l.ncl, no)
                + super::super::btsim::lk_ld(l)
                + push_insns(q + 6 + super::super::btlookn::wguard_len(max as int, l.ncl) + super::super::btsim::rk(l), site, l)
                + super::super::btsim::gmove_insns(q + 6 + super::super::btlookn::wguard_len(max as int, l.ncl) + super::super::btsim::rk(l) + push_len(l))
                + seq![b_to(q + 6 + super::super::btlookn::wguard_len(max as int, l.ncl) + super::super::btsim::rk(l) + push_len(l) + 5, h)],
        ),
    ensures
        aflags_in(
            is,
            q,
            q + (super::super::btsim::gbehind_insns(q, max, no) + super::super::btlookn::wguard_insns(q + 6, max, l.ncl, no)
                + super::super::btsim::lk_ld(l)
                + push_insns(q + 6 + super::super::btlookn::wguard_len(max as int, l.ncl) + super::super::btsim::rk(l), site, l)
                + super::super::btsim::gmove_insns(q + 6 + super::super::btlookn::wguard_len(max as int, l.ncl) + super::super::btsim::rk(l) + push_len(l))
                + seq![b_to(q + 6 + super::super::btlookn::wguard_len(max as int, l.ncl) + super::super::btsim::rk(l) + push_len(l) + 5, h)]).len(),
        ),
        lab(is, q),
{
    // The push's words are [`lemma_push`]'s (BT-mark part 2: unfolding
    // them here took this past 60% of the default rlimit).
    hide(push_insns);
    let pl = push_len(l);
    let w = super::super::btlookn::wguard_len(max as int, l.ncl);
    let o = 6 + w;
    let r = super::super::btsim::rk(l);
    super::super::btlookn::lemma_wguard(q + 6, max, l.ncl, no);
    lemma_push_len(q + o + r, site, l);
    let g = super::super::btsim::gbehind_insns(q, max, no);
    let wg = super::super::btlookn::wguard_insns(q + 6, max, l.ncl, no);
    let ld = super::super::btsim::lk_ld(l);
    let pu = push_insns(q + o + r, site, l);
    let p0 = q + o + r + pl;
    let mv = super::super::btsim::gmove_insns(p0);
    let tl = seq![b_to(p0 + 5, h)];
    let t = g + wg + ld + pu + mv + tl;
    // BT-link S2: the words past the guard are [`lemma_mark_tail`]'s
    // (headroom: inline, they took this past 90% of the default rlimit).
    let tail = ld + pu + mv + tl;
    assert(ld.len() == r);
    assert(t =~= g + wg + tail);
    assert(t.len() == o + r + pl + 6);
    lemma_at_sub(is, q, t, 0, g);
    lemma_at_sub(is, q, t, 6, wg);
    lemma_at_sub(is, q, t, o, tail);
    super::super::btlookn::lemma_wguard_flags(is, q + 6, max, l.ncl, no);
    lemma_mark_tail(is, l, q + o, site, h);
    assert forall|x: int| q <= x < q + 6 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, g, x);
    }
    lemma_in_cat(is, q, q + 6, q + o);
    lemma_in_cat(is, q, q + o, p0 + 6);
    lemma_at(is, q, g, q);
}

/// A lookbehind mark's words past its guard at `a`: the link's load
/// (BT-link S2, `btsim::lk_ld`), the mark's push, the move back
/// (`btsim::gmove_insns`) and the branch to `h`.
#[verifier::spinoff_prover]
proof fn lemma_mark_tail(is: Seq<Insn>, l: BtLay, a: int, site: int, h: int)
    requires
        lab(is, h),
        bctx(is, l),
        1 <= nv(l),
        0 <= a,
        at_code(
            is,
            a,
            super::super::btsim::lk_ld(l) + push_insns(a + super::super::btsim::rk(l), site, l)
                + super::super::btsim::gmove_insns(a + super::super::btsim::rk(l) + push_len(l))
                + seq![b_to(a + super::super::btsim::rk(l) + push_len(l) + 5, h)],
        ),
    ensures
        aflags_in(is, a, a + super::super::btsim::rk(l) + push_len(l) + 6),
{
    hide(push_insns);
    let pl = push_len(l);
    let r = super::super::btsim::rk(l);
    lemma_push_len(a + r, site, l);
    let ld = super::super::btsim::lk_ld(l);
    let pu = push_insns(a + r, site, l);
    let p0 = a + r + pl;
    let mv = super::super::btsim::gmove_insns(p0);
    let tl = seq![b_to(p0 + 5, h)];
    let t = ld + pu + mv + tl;
    assert(ld.len() == r);
    assert(t.len() == r + pl + 6);
    lemma_at_sub(is, a, t, 0, ld);
    lemma_at_sub(is, a, t, r, pu);
    lemma_at_sub(is, a, t, r + pl, mv);
    lemma_at_sub(is, a, t, r + pl + 5, tl);
    lemma_push(is, a + r, site, l);
    assert forall|x: int| a <= x < a + r implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, a, ld, x);
    }
    assert forall|x: int| p0 <= x < p0 + 5 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, p0, mv, x);
    }
    lemma_at(is, p0 + 5, tl, p0 + 5);
    assert(aflag_at(is, p0 + 5));
    lemma_in_cat(is, a, a + r, p0);
    lemma_in_cat(is, a, p0, p0 + 5);
    lemma_in_cat(is, a, p0 + 5, p0 + 6);
}

/// [`lemma_group_body`] for an end: the scan, the site's check, then on.
#[verifier::spinoff_prover]
proof fn lemma_group_end_f(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        bctx(is, l),
        1 <= nv(l),
        0 <= k,
        k + 1 < p.insts@.len() == l.heads.len(),
        p.insts@[k] is AtomicEnd || (p.insts@[k] is LookEnd && !look1_part(p, k)),
        at_code(is, q, group_insns(p, l, k, q)),
        lab(is, l.heads[k + 1]),
        p.insts@[k] is LookEnd && (p.insts@[l.dw[k]] matches Inst::LookStart {
            cond_no: Some(_),
            ..
        }) ==> lab(is, super::super::btsim::ctgt(p, l, l.dw[k])),
    ensures
        aflags_in(is, q, q + group_insns(p, l, k, q).len()),
        lab(is, q),
{
    // The template is read once, in its own scope (headroom).
    hide(group_insns);
    let t = group_insns(p, l, k, q);
    let atomic = p.insts@[k] is AtomicEnd;
    let bound = if atomic {
        l.m0
    } else {
        l.l0
    };
    let sc = super::super::btsim::scan_insns(q, l, bound);
    // BT-link S2: the link's reload (`lk_rl`, `r` words, no branch)
    // between the scan and the site's check.
    let r = 2 * super::super::btsim::rk(l);
    let rl = super::super::btsim::lk_rl(l);
    let c7 = q + 7 + r;
    // The site's check and on ([`gend_rest`], read in [`lemma_gend_rest_f`]
    // for headroom, BT-link S2).
    let rest = gend_rest(p, l, k, c7);
    assert(t =~= sc + rl + rest) by {
        reveal(group_insns);
        reveal(gend_rest);
    }
    assert(rl.len() == r);
    lemma_at_code_split(is, q, sc + rl, rest);
    lemma_at_code_split(is, q, sc, rl);
    lemma_gend_rest_f(is, p, l, k, c7);
    // The scan's loop goes back to its first word.
    lemma_at(is, q, sc, q);
    assert forall|x: int| q <= x < q + 7 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, sc, x);
    }
    assert forall|x: int| q + 7 <= x < q + 7 + r implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q + 7, rl, x);
    }
    lemma_in_cat(is, q, q + 7, q + 7 + r);
    lemma_in_cat(is, q, q + 7 + r, q + t.len());
    lemma_at(is, q, sc, q);
}

/// An `AtomicEnd`'s or a group `LookEnd`'s words from its site check at
/// `c7` on ([`group_insns`] past the scan and the link's reload).
#[verifier::opaque]
spec fn gend_rest(p: Program<u8>, l: BtLay, k: int, c7: int) -> Seq<Insn> {
    let j = l.dw[k];
    let s2 = seq![
        Insn::CmpImm { n: 9, imm: l.site[j] as u32 },
        super::super::btsim::bc(c7 + 1, Cond::Ne, bail_pc()),
    ];
    if p.insts@[k] is AtomicEnd {
        seq![
            Insn::CmpImm { n: 9, imm: (l.l0 - 1) as u32 },
            super::super::btsim::bc(c7 + 1, Cond::Hi, bail_pc()),
            b_to(c7 + 2, l.heads[k + 1]),
        ]
    } else if p.insts@[j] matches Inst::LookStart { cond_no, .. } && cond_no is Some {
        s2 + super::super::btsim::cend_insns(c7 + 2, l, super::super::btsim::ctgt(p, l, j))
    } else if p.insts@[j] matches Inst::LookStart { look, .. } && look.negated {
        s2 + seq![b_to(c7 + 2, l.back)]
    } else {
        s2 + seq![
            Insn::FrLdr { t: 2, k: 1 },
            Insn::CmpX2X1,
            super::super::btsim::bc(c7 + 4, Cond::Hi, bail_pc()),
            b_to(c7 + 5, l.heads[k + 1]),
        ]
    }
}

/// [`gend_rest`]'s words meet the flags rule.
#[verifier::spinoff_prover]
proof fn lemma_gend_rest_f(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, c7: int)
    requires
        bctx(is, l),
        0 <= k,
        k + 1 < p.insts@.len() == l.heads.len(),
        p.insts@[k] is AtomicEnd || p.insts@[k] is LookEnd,
        0 <= c7,
        at_code(is, c7, gend_rest(p, l, k, c7)),
        lab(is, l.heads[k + 1]),
        p.insts@[k] is LookEnd && (p.insts@[l.dw[k]] matches Inst::LookStart {
            cond_no: Some(_),
            ..
        }) ==> lab(is, super::super::btsim::ctgt(p, l, l.dw[k])),
    ensures
        aflags_in(is, c7, c7 + gend_rest(p, l, k, c7).len()),
{
    reveal(gend_rest);
    let rest = gend_rest(p, l, k, c7);
    assert forall|x: int| c7 <= x < c7 + rest.len() implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, c7, rest, x);
    }
}

/// The state item at `k`, at `q`, on to its end.
proof fn lemma_state(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        bctx(is, l),
        0 <= k < p.insts@.len(),
        at_code(is, q, state_insns(p, l, k, q)),
        lab(is, q + state_insns(p, l, k, q).len()),
    ensures
        aflags_in(is, q, q + state_insns(p, l, k, q).len()),
        lab(is, q),
{
    let t = state_insns(p, l, k, q);
    let vreg = V0 + l.nslots;
    let e: Seq<Insn> = seq![];
    match p.insts@[k] {
        Inst::Save(j) => {
            lemma_store(is, q, e, 2, V0 + j, l);
        },
        Inst::Capture { group, reg } => {
            let ld = seq![Insn::LdrBlk { t: 11, k: (vreg + reg) as u32 }];
            let s1 = store_insns(q, ld, 11, V0 + 2 * group, l);
            let s2 = store_insns(q + 6, e, 2, V0 + 2 * group + 1, l);
            assert(s1.len() == 6 && s2.len() == 5);
            lemma_at_sub(is, q, t, 0, s1);
            lemma_at_sub(is, q, t, 6, s2);
            lemma_store(is, q + 6, e, 2, V0 + 2 * group + 1, l);
            lemma_store(is, q, ld, 11, V0 + 2 * group, l);
        },
        Inst::RegSavePos { reg } => {
            lemma_store(is, q, e, 2, vreg + reg, l);
        },
        Inst::RegSet { reg, .. } => {
            lemma_store(is, q, seq![Insn::LdrBlk { t: 11, k: l.dw[k] as u32 }], 11, vreg + reg, l);
        },
        _ => {
            lemma_store(is, q, e, 2, vstart(l), l);
        },
    }
}

/// The body of instruction `k`'s template at `q`, on to its end.
#[verifier::spinoff_prover]
proof fn lemma_body(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        bctx(is, l),
        charges_ok(p, l),
        1 <= nv(l),
        1 <= l.ncl <= 256,
        0 <= k < p.insts@.len() == l.heads.len() == l.site.len() == l.ins.len() == l.dw.len(),
        inst_ok(p, l, k),
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] inst_ok(p, l, j),
        at_code(is, q, body_insns(p, l, k, q)),
        lab(is, q + body_insns(p, l, k, q).len()),
    ensures
        aflags_in(is, q, q + body_insns(p, l, k, q).len()),
        lab(is, q),
{
    let t = body_insns(p, l, k, q);
    let n = l.ncl;
    let bb = l.bail;
    match p.insts@[k] {
        Inst::Split { .. } | Inst::Jump(_) | Inst::Fail | Inst::Callout(_) => {
            lemma_ctl(is, p, l, k, q);
        },
        Inst::Match => {
            lemma_match(is, q, l);
        },
        Inst::SetStart | Inst::Save(_) | Inst::Capture { .. } | Inst::RegSavePos { .. } | Inst::RegSet { .. } => {
            lemma_state(is, p, l, k, q);
        },
        Inst::RepeatOne { mode, .. } => {
            reveal(inst_ok);
            reveal(charges_ok);
            assert(super::super::btsim::goes_to(p.insts@[k], k, k + 2));
            if p.insts@[k + 1] is AnyNewline {
                // A `\R` repeat (BT-R-rep).
                super::super::btnlrep::lemma_nlrep_flags(is, q, l, k, mode, super::super::btnl::nl_uni(p));
                return;
            }
            if p.insts@[k + 1] is NlWide {
                // A repeat of the view's UTF `\R` (BT-R-rep-utf).
                super::super::btnlu2::lemma_nlrepv_flags(is, q, l, k, mode, super::super::btnl::nl_uni(p));
                return;
            }
            if p.insts@[k + 1] is ExtGrapheme {
                // A `\X` repeat (BT-X-rep).
                super::super::btxgrep::lemma_xgrep_flags(is, q, l, k, mode);
                return;
            }
            if super::super::btreplit::rlit_at(p, k) {
                // A repeated literal (BT-rep-lit).
                super::super::btreplit::lemma_rlit_flags(is, q, l, k, mode, super::super::btreplit::rlit_lit(p, k));
                return;
            }
            if super::super::btpropwr::pwrep_at(p, k) {
                // A possessive UTF property repeat (BT-propw).
                assert(lab(is, l.heads[k + 2]));
                super::super::btpropwr::lemma_pwr_flags(
                    is,
                    q,
                    l.dw[k] as u32,
                    l.ins[k + 1][0],
                    n,
                    super::super::btpropwr::pwrep_set(p, k),
                    l.back,
                    l.heads[k + 2],
                );
                super::super::btpropwr::lemma_pwr_len(
                    q,
                    l.dw[k] as u32,
                    l.ins[k + 1][0],
                    n,
                    super::super::btpropwr::pwrep_set(p, k),
                    l.back,
                    l.heads[k + 2],
                );
                return;
            }
            lemma_rep(is, q, l, k, mode, super::super::btsim::peeks(p.insts@[k + 1], bb));
        },
        Inst::Backref { .. } | Inst::Assert(_) | Inst::WordBoundary { .. } => {
            lemma_body_look(is, p, l, k, q);
        },
        // A duplicate-name reference (BT-reflist).
        Inst::BackrefList { .. } => {
            lemma_body_reflist(is, p, l, k, q);
        },
        Inst::LookStart { .. } | Inst::LookEnd => {
            if super::super::btsim::look1_part(p, k) {
                lemma_look1(is, p, l, k, q);
            } else if super::super::btnapl::own_n(p, l, k) {
                super::super::btnapl::lemma_end_flags(is, p, l, k, q);
            } else {
                lemma_group(is, p, l, k, q);
            }
        },
        Inst::Verb { .. } => {
            if crate::vm::spec::accept_at(p, k) {
                lemma_accept(is, p, l, k, q);
            } else {
                lemma_verb(is, p, l, k, q);
            }
        },
        Inst::Cond { .. } => {
            lemma_cond(is, p, l, k, q);
        },
        Inst::Repeat { .. } | Inst::NullCheck { .. } => {
            lemma_count(is, p, l, k, q);
        },
        Inst::RegIncr { .. } => {
            lemma_incr(is, p, l, k, q);
        },
        // A call and a called group's end (BT-recurse).
        Inst::Recurse { .. } | Inst::GroupEnd { .. } => {
            lemma_rec(is, p, l, k, q);
        },
        // A lone `\R` (BT-R).
        Inst::AnyNewline => super::super::btnl::lemma_nl_flags(is, q, l.back, super::super::btnl::nl_uni(p)),
        // A script run's check (BT-sr).
        Inst::ScriptRun { .. } => if l.bail { super::super::btsru::lemma_sru_body_flags(is, p, l, k, q) } else { lemma_sr(is, p, l, k, q) },
        // The native view's `LiteralAlt` (BT-wide).
        Inst::LiteralAlt { first, count } => {
            reveal(inst_ok);
            super::super::btwide::lemma_lalt_body(p, l, k);
            super::super::btwide::lemma_lalt_flags(is, q, p.literals@, first, count, l.back);
        },
        Inst::BackrefWide { .. } => {
            reveal(inst_ok);
            super::super::btrefw::lemma_refw_body_flags(is, p, l, k, q);
        },
        // The native view's `AnyWide` (BT-wany).
        Inst::AnyWide { .. } => {
            reveal(inst_ok);
            super::super::btwany::lemma_wany_body_flags(is, p, l, k, q);
        },
        // The native view's `NlWide` (BT-R-utf).
        Inst::NlWide => super::super::btnlu::lemma_nlw_body_flags(is, p, l, k, q),
        Inst::AnyNotNewline if super::super::btcrlf::crlf_at(p) => super::super::btcrlf::lemma_crlf_body_flags(is, p, l, k, q),
        Inst::PropWide { .. } => {
            reveal(inst_ok);
            super::super::btpropw::lemma_body_pw_eq(p, l, k, q);
            super::super::btpropw::lemma_pw_body_flags(is, p, l, k, q);
        },
        // A lone `\X` (BT-X).
        Inst::ExtGrapheme => super::super::btxg::lemma_xg_body_flags(is, p, l, k, q),
        Inst::AtomicStart | Inst::AtomicEnd => {
            if super::super::btnapl::own_n(p, l, k) {
                super::super::btnapl::lemma_end_flags(is, p, l, k, q);
            } else {
                lemma_group(is, p, l, k, q);
            }
        },
        _ => {
            let ub = super::super::btnarrow::ibail(p, l, k);
            let u = units_insns(q, l.ins[k], 0, n, ub, l.back);
            let pk = pk_insns(p.insts@[k], q + u.len(), n, bb);
            assert(t == u + pk);
            lemma_at_sub(is, q, t, 0, u);
            lemma_at_sub(is, q, t, u.len() as int, pk);
            lemma_pk(is, p.insts@[k], q + u.len(), n, bb);
            lemma_units(is, q, l.ins[k], 0, n, ub, l.back);
        },
    }
}

/// A counted group's test's or an empty-iteration check's template
/// (BT-count), on to its end: each `b.cond` after its compare, to the
/// next head or the exit's, which charge; a `Repeat`'s push, and a lazy
/// one's `b` to its exit's head.
#[verifier::spinoff_prover]
proof fn lemma_count(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        bctx(is, l),
        charges_ok(p, l),
        1 <= nv(l),
        0 <= k < p.insts@.len() == l.heads.len() == l.site.len() == l.ins.len() == l.dw.len(),
        inst_ok(p, l, k),
        p.insts@[k] is Repeat || p.insts@[k] is NullCheck,
        at_code(is, q, body_insns(p, l, k, q)),
        lab(is, q + body_insns(p, l, k, q).len()),
    ensures
        aflags_in(is, q, q + body_insns(p, l, k, q).len()),
        lab(is, q),
{
    reveal(inst_ok);
    reveal(charges_ok);
    let t = super::super::btsim::count_insns(p, l, k, q);
    assert(body_insns(p, l, k, q) == t);
    match p.insts@[k] {
        Inst::NullCheck { exit, .. } => {
            assert(super::super::btsim::goes_to(p.insts@[k], k, exit as int));
            assert(lab(is, l.heads[exit as int]));
            assert forall|x: int| q <= x < q + t.len() implies #[trigger] aflag_at(is, x) by {
                lemma_at(is, q, t, x);
                if x == q + 2 {
                    lemma_at(is, q, t, q + 1);
                }
            }
            lemma_at(is, q, t, q);
        },
        Inst::Repeat { greedy, exit, .. } => {
            assert(super::super::btsim::goes_to(p.insts@[k], k, exit as int));
            assert(super::super::btsim::goes_to(p.insts@[k], k, k + 1));
            assert(lab(is, l.heads[exit as int]));
            assert(lab(is, l.heads[k + 1]));
            let pu = push_insns(q + 7, l.site[k], l);
            lemma_push_len(q + 7, l.site[k], l);
            lemma_at_sub(is, q, t, 7, pu);
            lemma_push(is, q + 7, l.site[k], l);
            assert forall|x: int| q <= x < q + 7 implies #[trigger] aflag_at(is, x) by {
                lemma_at(is, q, t, x);
                if x == q + 3 || x == q + 6 {
                    lemma_at(is, q, t, x - 1);
                }
            }
            assert forall|x: int| q + 7 + push_len(l) <= x < q + t.len() implies #[trigger] aflag_at(is, x) by {
                lemma_at(is, q, t, x);
            }
            assert forall|x: int| q <= x < q + t.len() implies #[trigger] aflag_at(is, x) by {
                if q + 7 <= x < q + 7 + push_len(l) {
                    assert(aflags_in(is, q + 7, q + 7 + push_len(l)));
                }
            }
            lemma_at(is, q, t, q);
        },
        _ => {},
    }
}

/// A script run's check's template (BT-sr), on to its end: its `b.ls`
/// after its compare, to the next head, its charge's `b.lo` after the
/// `subs`, to the bail exit, and the back edge to the compare.
#[verifier::spinoff_prover]
proof fn lemma_sr(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        bctx(is, l),
        0 <= k < p.insts@.len(),
        p.insts@[k] is ScriptRun,
        !l.bail,
        at_code(is, q, body_insns(p, l, k, q)),
        lab(is, q + body_insns(p, l, k, q).len()),
    ensures
        aflags_in(is, q, q + body_insns(p, l, k, q).len()),
        lab(is, q),
{
    reveal(super::super::btsim::sr_insns);
    let t = super::super::btsim::sr_insns(q, l, p.insts@[k]->ScriptRun_reg as int);
    assert(body_insns(p, l, k, q) == t);
    assert(t.len() == 7);
    lemma_at(is, q, t, q + 1);
    assert forall|x: int| q <= x < q + 7 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
    }
    lemma_at(is, q, t, q);
}

/// A count's increment's template (BT-count), on to its end: its
/// `b.hs` after its compare, to the bail exit, then a store.
#[verifier::spinoff_prover]
proof fn lemma_incr(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        bctx(is, l),
        0 <= k < p.insts@.len(),
        p.insts@[k] is RegIncr,
        at_code(is, q, body_insns(p, l, k, q)),
        lab(is, q + body_insns(p, l, k, q).len()),
    ensures
        aflags_in(is, q, q + body_insns(p, l, k, q).len()),
        lab(is, q),
{
    let t = super::super::btsim::incr_insns(p, l, k, q);
    assert(body_insns(p, l, k, q) == t);
    let w = V0 + l.nslots + p.insts@[k]->RegIncr_reg;
    let st = store_insns(q + 5, seq![], 11, w, l);
    assert(t.subrange(5, 10) =~= st);
    assert(t.len() == 10);
    lemma_at_sub(is, q, t, 5, st);
    let e: Seq<Insn> = seq![];
    lemma_store(is, q + 5, e, 11, w, l);
    assert forall|x: int| q <= x < q + 5 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
        if x == q + 3 {
            lemma_at(is, q, t, x - 1);
        }
    }
    lemma_in_cat(is, q, q + 5, q + 10);
    lemma_at(is, q, t, q);
}

/// The tests of the groups `gs[i..]` of a condition's template at `a`
/// (BT-cond), on to its end: each branch goes to the next test, the
/// "yes" head or the "no" head, and none is a `b.cond`.
pub(crate) proof fn lemma_clist(is: Seq<Insn>, a: int, gs: Seq<u32>, i: int, yes: int, no: int)
    requires
        bx(is),
        at_code(is, a, super::super::btsim::clist_insns(a, gs, i, yes, no)),
        lab(is, yes),
        lab(is, no),
        0 <= a,
        0 <= i <= gs.len(),
        yes == a + 6 * (gs.len() - i),
    ensures
        aflags_in(is, a, yes),
        i < gs.len() ==> lab(is, a),
    decreases gs.len() - i,
{
    if i < gs.len() {
        let t = super::super::btsim::clist_insns(a, gs, i, yes, no);
        let h = super::super::btsim::cgrp_insns(a, gs[i] as int, i == gs.len() - 1, yes, no);
        let rest = super::super::btsim::clist_insns(a + 6, gs, i + 1, yes, no);
        assert(t == h + rest);
        super::super::btcond::lemma_clist_len(a + 6, gs, i + 1, yes, no);
        lemma_at_sub(is, a, t, 6, rest);
        lemma_clist(is, a + 6, gs, i + 1, yes, no);
        assert(lab(is, a + 6));
        assert forall|x: int| a <= x < a + 6 implies #[trigger] aflag_at(is, x) by {
            lemma_at(is, a, t, x);
        }
        lemma_at(is, a, t, a);
        assert forall|x: int| a <= x < yes implies #[trigger] aflag_at(is, x) by {
            if x >= a + 6 {
                assert(aflags_in(is, a + 6, yes));
            }
        }
    }
}

/// The tests of the groups `gs[i..]` but the last of a duplicate-name
/// reference's template at `a` (BT-reflist), on to the last group's
/// template: each branch goes to the next test, that template, or `yes`
/// inside it, and none is a `b.cond`.
pub(crate) proof fn lemma_rsel(is: Seq<Insn>, a: int, gs: Seq<u32>, i: int, yes: int)
    requires
        bx(is),
        at_code(is, a, super::super::btsim::rsel_insns(a, gs, i, yes)),
        lab(is, yes),
        lab(is, a + 6 * (gs.len() - 1 - i)),
        0 <= a,
        0 <= i <= gs.len() - 1,
    ensures
        aflags_in(is, a, a + 6 * (gs.len() - 1 - i)),
        i < gs.len() - 1 ==> lab(is, a),
    decreases gs.len() - i,
{
    if i < gs.len() - 1 {
        let e = a + 6 * (gs.len() - 1 - i);
        let t = super::super::btsim::rsel_insns(a, gs, i, yes);
        let h = super::super::btsim::cgrp_insns(a, gs[i] as int, false, yes, a + 6);
        let rest = super::super::btsim::rsel_insns(a + 6, gs, i + 1, yes);
        assert(t == h + rest);
        super::super::btref::lemma_rsel_len(a + 6, gs, i + 1, yes);
        lemma_at_sub(is, a, t, 6, rest);
        lemma_rsel(is, a + 6, gs, i + 1, yes);
        assert(lab(is, a + 6));
        assert forall|x: int| a <= x < a + 6 implies #[trigger] aflag_at(is, x) by {
            lemma_at(is, a, t, x);
        }
        lemma_at(is, a, t, a);
        assert forall|x: int| a <= x < e implies #[trigger] aflag_at(is, x) by {
            if x >= a + 6 {
                assert(aflags_in(is, a + 6, e));
            }
        }
    }
}

/// A duplicate-name reference's template (BT-reflist) at `q`, on to its
/// end: its group tests ([`lemma_rsel`]), whose set group goes into the
/// last group's backreference past its loads, to an add or a compare,
/// then that backreference ([`lemma_ref`]).
#[verifier::spinoff_prover]
proof fn lemma_reflist(is: Seq<Insn>, q: int, l: BtLay, gs: Seq<u32>, unset: bool)
    requires
        bctx(is, l),
        0 <= q,
        1 <= gs.len(),
        at_code(is, q, super::super::btsim::reflist_insns(q, l, gs, unset)),
        lab(is, q + super::super::btsim::reflist_len(gs.len() as int, super::super::btsim::ref_u(l, unset), l.bail)),
    ensures
        aflags_in(is, q, q + super::super::btsim::reflist_len(gs.len() as int, super::super::btsim::ref_u(l, unset), l.bail)),
        land(is[q]),
{
    let n = gs.len() as int;
    let r0 = q + super::super::btsim::rsel_len(n);
    let last = gs.last() as int;
    let sel = super::super::btsim::rsel_insns(q, gs, 0, r0 + 2);
    let rf = ref_insns(r0, l, last, unset);
    let t = super::super::btsim::reflist_insns(q, l, gs, unset);
    super::super::btref::lemma_reflist_len(q, l, gs, unset);
    assert(t == sel + rf);
    lemma_at_sub(is, q, t, sel.len() as int, rf);
    lemma_ref(is, r0, l, last, unset);
    let e = q + super::super::btsim::reflist_len(n, super::super::btsim::ref_u(l, unset), l.bail);
    assert(r0 + ref_len(super::super::btsim::ref_u(l, unset), l.bail) == e);
    // The set group's way in: an add (under `PCRE2_MATCH_UNSET_BACKREF`)
    // or a compare.
    lemma_at(is, r0, rf, r0 + 2);
    assert(land(is[r0 + 2]));
    assert(lab(is, r0 + 2));
    assert(lab(is, r0));
    if n > 1 {
        assert forall|j: int| 0 <= j < sel.len() implies #[trigger] is[q + j] == sel[j] by {
            assert(is[q + j] == t[j]);
        }
        lemma_rsel(is, q, gs, 0, r0 + 2);
        lemma_in_cat(is, q, r0, e);
    }
}

/// A duplicate-name reference's body at `q` (BT-reflist), on to its end.
#[verifier::spinoff_prover]
proof fn lemma_body_reflist(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        bctx(is, l),
        0 <= k < p.insts@.len(),
        0 <= q,
        inst_ok(p, l, k),
        p.insts@[k] is BackrefList,
        at_code(is, q, body_insns(p, l, k, q)),
        lab(is, q + body_insns(p, l, k, q).len()),
    ensures
        aflags_in(is, q, q + body_insns(p, l, k, q).len()),
        lab(is, q),
{
    reveal(inst_ok);
    let gs = super::super::btsim::ref_groups(p, p.insts@[k]->BackrefList_list);
    let unset = super::super::btsim::unset_ok(p);
    // A caseless one (BT-reflist-i).
    if p.insts@[k]->BackrefList_caseless {
        super::super::btreflisti::lemma_reflisti_len(q, l, gs, unset);
        super::super::btreflisti::lemma_reflisti_flags(is, q, l, gs, unset);
        return;
    }
    super::super::btref::lemma_reflist_len(q, l, gs, unset);
    assert(body_insns(p, l, k, q) == super::super::btsim::reflist_insns(q, l, gs, unset));
    lemma_reflist(is, q, l, gs, unset);
}

/// A condition's template (BT-cond), on to its end.
#[verifier::spinoff_prover]
proof fn lemma_cond(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        bctx(is, l),
        charges_ok(p, l),
        0 <= k < p.insts@.len() == l.heads.len() == l.site.len() == l.ins.len() == l.dw.len(),
        inst_ok(p, l, k),
        p.insts@[k] is Cond,
        at_code(is, q, body_insns(p, l, k, q)),
        lab(is, q + body_insns(p, l, k, q).len()),
    ensures
        aflags_in(is, q, q + body_insns(p, l, k, q).len()),
        lab(is, q),
{
    reveal(inst_ok);
    reveal(charges_ok);
    if crate::vm::spec::cond_r_inst(p.insts@[k]) {
        // A recursion condition (BT-cond-R).
        let no = p.insts@[k]->no as int;
        assert(super::super::btsim::goes_to(p.insts@[k], k, no));
        assert(l.chg[no] > 0);
        assert(lab(is, l.heads[no]));
        super::super::btsim::lemma_condr_len(p, l, k, q);
        assert(body_insns(p, l, k, q) == super::super::btsim::condr_insns(p, l, k, q));
        lemma_condr_flags(is, p, l, k, q);
    } else if let Inst::Cond { cond, no } = p.insts@[k] {
        let gs = super::super::btsim::cond_groups(p, cond);
        let yes = q + super::super::btsim::cond_len(gs.len() as int);
        let nh = l.heads[no as int];
        assert(super::super::btsim::goes_to(p.insts@[k], k, no as int));
        assert(l.chg[no as int] > 0);
        assert(lab(is, nh));
        super::super::btcond::lemma_clist_len(q, gs, 0, yes, nh);
        assert(body_insns(p, l, k, q) == super::super::btsim::clist_insns(q, gs, 0, yes, nh));
        lemma_clist(is, q, gs, 0, yes, nh);
    }
}

/// The body of a backreference's, an anchor's or a word boundary's
/// template at `q`, on to its end ([`lemma_body`]'s arms that read the
/// subject around the position). Each arm is a lemma of its own
/// (VS-propw, #2118: together they took this past verus/RLIMIT's
/// max-share).
#[verifier::spinoff_prover]
proof fn lemma_body_look(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        bctx(is, l),
        1 <= l.ncl <= 256,
        0 <= k < p.insts@.len() == l.ins.len(),
        p.insts@[k] is Backref || p.insts@[k] is Assert || p.insts@[k] is WordBoundary,
        at_code(is, q, body_insns(p, l, k, q)),
        lab(is, q + body_insns(p, l, k, q).len()),
    ensures
        aflags_in(is, q, q + body_insns(p, l, k, q).len()),
        lab(is, q),
{
    if p.insts@[k] is Backref {
        lemma_body_look_ref(is, p, l, k, q);
    } else if p.insts@[k] is Assert {
        lemma_body_look_anchor(is, p, l, k, q);
    } else {
        lemma_body_look_wb(is, p, l, k, q);
    }
}

/// [`lemma_body_look`] for a backreference.
#[verifier::spinoff_prover]
proof fn lemma_body_look_ref(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        bctx(is, l),
        1 <= l.ncl <= 256,
        0 <= k < p.insts@.len() == l.ins.len(),
        p.insts@[k] is Backref,
        at_code(is, q, body_insns(p, l, k, q)),
        lab(is, q + body_insns(p, l, k, q).len()),
    ensures
        aflags_in(is, q, q + body_insns(p, l, k, q).len()),
        lab(is, q),
{
    // The body is the reference's template, of its length, with neither
    // unfolded here (#2118: unfolding them took this past
    // verus/RLIMIT's max-share).
    hide(body_insns);
    hide(ref_insns);
    hide(refi_insns);
    lemma_body_ref_eq(p, l, k, q);
    let group = p.insts@[k]->Backref_group;
    if p.insts@[k]->Backref_caseless {
        lemma_refi(is, q, l, group as int, super::super::btsim::unset_ok(p));
    } else {
        lemma_ref(is, q, l, group as int, super::super::btsim::unset_ok(p));
    }
}

/// A backreference's body is its template, and the template's words
/// are its length ([`lemma_body_look_ref`]).
proof fn lemma_body_ref_eq(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is Backref,
    ensures
        ({
            let g = p.insts@[k]->Backref_group as int;
            let u = super::super::btsim::unset_ok(p);
            &&& body_insns(p, l, k, q) == if p.insts@[k]->Backref_caseless {
                refi_insns(q, l, g, u)
            } else {
                ref_insns(q, l, g, u)
            }
            &&& refi_insns(q, l, g, u).len() == refi_len(u, l.bail)
            &&& ref_insns(q, l, g, u).len() == ref_len(super::super::btsim::ref_u(l, u), l.bail)
        }),
{
}

/// [`lemma_body_look`] for an anchor.
#[verifier::spinoff_prover]
proof fn lemma_body_look_anchor(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        bctx(is, l),
        1 <= l.ncl <= 256,
        0 <= k < p.insts@.len() == l.ins.len(),
        p.insts@[k] is Assert,
        at_code(is, q, body_insns(p, l, k, q)),
        lab(is, q + body_insns(p, l, k, q).len()),
    ensures
        aflags_in(is, q, q + body_insns(p, l, k, q).len()),
        lab(is, q),
{
    let a = p.insts@[k]->Assert_0;
    super::super::btanchor::lemma_anchor_len(q, l, l.ins[k][0], a);
    lemma_anchor(is, q, l, a, l.ins[k][0]);
}

/// [`lemma_body_look`] for a word boundary.
#[verifier::spinoff_prover]
proof fn lemma_body_look_wb(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        bctx(is, l),
        1 <= l.ncl <= 256,
        0 <= k < p.insts@.len() == l.ins.len(),
        p.insts@[k] is WordBoundary,
        at_code(is, q, body_insns(p, l, k, q)),
        lab(is, q + body_insns(p, l, k, q).len()),
    ensures
        aflags_in(is, q, q + body_insns(p, l, k, q).len()),
        lab(is, q),
{
    let negated = p.insts@[k]->WordBoundary_negated;
    super::super::btanchor::lemma_wb_len(q, l, l.ins[k][0], negated);
    lemma_wb(is, q, l, negated, l.ins[k][0]);
}

/// Instruction `k`'s template, on to its end.
pub(crate) proof fn lemma_tmpl(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int)
    requires
        bctx(is, l),
        charges_ok(p, l),
        1 <= nv(l),
        1 <= l.ncl <= 256,
        0 <= k < p.insts@.len() == l.heads.len() == l.site.len() == l.ins.len() == l.dw.len() == l.chg.len(),
        inst_ok(p, l, k),
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] inst_ok(p, l, j),
        at_code(is, l.heads[k], tmpl(p, l, k)),
        lab(is, l.heads[k] + tmpl(p, l, k).len()),
    ensures
        aflags_in(is, l.heads[k], l.heads[k] + tmpl(p, l, k).len()),
        lab(is, l.heads[k]),
{
    reveal(tmpl);
    let h = l.heads[k];
    let t = tmpl(p, l, k);
    let c = chg_insns(h, l.chg[k]);
    let b = body_insns(p, l, k, h + chg_len(l.chg[k]));
    assert(c.len() == chg_len(l.chg[k]));
    lemma_at_sub(is, h, t, 0, c);
    lemma_at_sub(is, h, t, c.len() as int, b);
    lemma_body(is, p, l, k, h + chg_len(l.chg[k]));
    lemma_chg(is, h, l.chg[k]);
}


// ---- The backtrack routine and the next start ----

/// The backtrack routine's dispatch's search tree over `lo..hi` at `pc`,
/// a miss to `x`: each `b.eq` after its `cmp`, to the site's resume
/// template, each `b.lo` after that `b.eq`, to a compare or a miss's `b`
/// of the tree, and each miss's `b` to `x`. On a prover of its own
/// (#2454: headroom).
#[verifier::spinoff_prover]
proof fn lemma_tree(is: Seq<Insn>, pc: int, lo: int, hi: int, x: int, l: BtLay)
    requires
        bctx(is, l),
        l.res.len() == nsites(l),
        0 <= lo <= hi <= nsites(l),
        lab(is, x),
        at_code(is, pc, super::super::btsim::disp_tree(pc, lo, hi, x, l)),
    ensures
        aflags_in(is, pc, pc + 4 * (hi - lo) + 1),
    decreases hi - lo,
{
    super::super::btrun::lemma_tree_len(pc, lo, hi, x, l);
    if lo < hi {
        let mid = (lo + hi) / 2;
        let left = pc + 4 * (hi - mid);
        super::super::btrun::lemma_disp_node(is, pc, lo, hi, x, l);
        super::super::btrun::lemma_tree_len(pc + 3, mid + 1, hi, x, l);
        super::super::btrun::lemma_tree_len(left, lo, mid, x, l);
        lemma_tree(is, pc + 3, mid + 1, hi, x, l);
        lemma_tree(is, left, lo, mid, x, l);
        lemma_tree_node(is, pc, lo, hi, x, l);
        // The node's words, then the right tree, then the left tree.
        lemma_in_cat(is, pc, pc + 3, left);
        lemma_in_cat(is, pc, left, pc + 4 * (hi - lo) + 1);
    } else {
        let t = super::super::btsim::disp_tree(pc, lo, hi, x, l);
        assert(t == seq![b_to(pc, x)]);
        lemma_at(is, pc, t, pc);
        assert(aflag_at(is, pc));
    }
}

/// [`lemma_tree`]'s node at `pc` over `lo..hi`: its `cmp`, its `b.eq`
/// and its `b.lo`, whose target is the left tree's first word (a
/// compare, or a miss's `b`).
#[verifier::spinoff_prover]
proof fn lemma_tree_node(is: Seq<Insn>, pc: int, lo: int, hi: int, x: int, l: BtLay)
    requires
        bctx(is, l),
        l.res.len() == nsites(l),
        0 <= lo < hi <= nsites(l),
        lab(is, x),
        at_code(is, pc, super::super::btsim::disp_tree(pc, lo, hi, x, l)),
    ensures
        aflags_in(is, pc, pc + 3),
{
    let mid = (lo + hi) / 2;
    let left = pc + 4 * (hi - mid);
    super::super::btrun::lemma_disp_node(is, pc, lo, hi, x, l);
    if lo < mid {
        super::super::btrun::lemma_disp_node(is, left, lo, mid, x, l);
    } else {
        assert(super::super::btsim::disp_tree(left, lo, mid, x, l) == seq![b_to(left, x)]);
        assert(is[left] == super::super::btsim::disp_tree(left, lo, mid, x, l)[0]);
    }
    assert(aflag_at(is, pc));
    assert(aflag_at(is, pc + 1));
    assert(aflag_at(is, pc + 2));
    assert forall|y: int| pc <= y < pc + 3 implies #[trigger] aflag_at(is, y) by {
        assert(y == pc || y == pc + 1 || y == pc + 2);
    }
}

/// The backtrack routine's dispatch, its miss to the word after it.
proof fn lemma_disp(is: Seq<Insn>, pc: int, l: BtLay)
    requires
        bctx(is, l),
        l.res.len() == nsites(l),
        lab(is, pc + disp_len(l)),
        at_code(is, pc, disp_insns(pc, l)),
    ensures
        aflags_in(is, pc, pc + disp_len(l)),
{
    if super::super::btsim::disp_is_chain(l) {
        super::super::btrun::lemma_dchain_len(pc, 0, l);
        lemma_dchain(is, pc, 0, l);
    } else {
        lemma_tree(is, pc, 0, nsites(l), pc + disp_len(l), l);
    }
}

/// The backtrack routine's dispatch's chain from site `s` on, each `b.eq`
/// after its `cmp`, to the site's resume template.
proof fn lemma_dchain(is: Seq<Insn>, pc: int, s: int, l: BtLay)
    requires
        bctx(is, l),
        l.res.len() == nsites(l),
        0 <= s,
        at_code(is, pc, super::super::btsim::disp_chain(pc, s, l)),
    ensures
        aflags_in(is, pc, pc + super::super::btsim::disp_chain(pc, s, l).len()),
    decreases nsites(l) - s,
{
    if s < nsites(l) {
        let t = super::super::btsim::disp_chain(pc, s, l);
        let r = super::super::btsim::disp_chain(pc + 2, s + 1, l);
        assert(t == seq![Insn::CmpImm { n: 9, imm: s as u32 }, bc(pc + 1, Cond::Eq, l.res[s])] + r);
        lemma_at_sub(is, pc, t, 2, r);
        lemma_dchain(is, pc + 2, s + 1, l);
        assert forall|x: int| pc <= x < pc + 2 implies #[trigger] aflag_at(is, x) by {
            lemma_at(is, pc, t, x);
        }
    }
}

/// The skip's vector scan, on to the per-unit loop at its end.
#[verifier::spinoff_prover]
proof fn lemma_vs(is: Seq<Insn>, q: int, l: BtLay)
    requires
        bx(is),
        at_code(is, q, vs_insns(q, l)),
        lab(is, q + vec_len(l)),
    ensures
        aflags_in(is, q, q + vec_len(l)),
{
    reveal(vs_insns);
    let t = vs_insns(q, l);
    assert forall|x: int| q <= x < q + vec_len(l) implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
        if l.vec {
            if l.vec2 {
                lemma_at(is, q, t, q + 2);
                lemma_at(is, q, t, q + 16);
            } else {
                lemma_at(is, q, t, q + 1);
                lemma_at(is, q, t, q + 12);
            }
        }
    }
}

/// The skip's per-unit loop at `t`: its first instruction is `cmp x2, x1`.
#[verifier::spinoff_prover]
proof fn lemma_scal(is: Seq<Insn>, t: int, l: BtLay)
    requires
        bx(is),
        0 <= l.ncl,
        l.skip.len() == l.ncl,
        at_code(is, t, scal_insns(t, l)),
    ensures
        aflags_in(is, t, t + scal_insns(t, l).len()),
        is[t] is CmpX2X1,
{
    let n = l.ncl;
    let c = scal_insns(t, l);
    let take = takes(l.skip, n);
    let rej = srej(t, l);
    let go = rej + 2;
    let to = if take {
        go
    } else {
        rej
    };
    let k = count_eq(l.skip, true, 0, n);
    let m = if take {
        k
    } else {
        n - k
    };
    let a = seq![
        Insn::CmpX2X1,
        bc(t + 1, Cond::Hs, nomatch_pc()),
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::LdrbTable { t: 9, b: 5 },
    ];
    let ch = chain_insns(t + 4, l.skip, take, 0, n, to);
    let j = if take {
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
    assert(c == a + ch + j + e);
    super::super::btrun::lemma_count_split(l.skip, 0, n);
    super::super::btrun::lemma_chain_len(t + 4, l.skip, take, 0, n, to);
    assert(ch.len() == 2 * m);
    lemma_at_code_split(is, t, a + ch + j, e);
    lemma_at_code_split(is, t, a + ch, j);
    lemma_at_code_split(is, t, a, ch);
    lemma_at(is, rej, e, rej);
    lemma_at(is, rej, e, go);
    lemma_at(is, t, a, t);
    lemma_chain(is, t + 4, l.skip, take, 0, n, to);
    assert forall|x: int| t <= x < t + 4 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, t, a, x);
    }
    assert forall|x: int| rej - j.len() <= x < rej implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, rej - j.len(), j, x);
    }
    assert forall|x: int| rej <= x < rej + 6 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, rej, e, x);
    }
}

/// The next start's skip, if it has one: its first instruction is a load.
#[verifier::spinoff_prover]
proof fn lemma_skip(is: Seq<Insn>, q: int, l: BtLay)
    requires
        bx(is),
        0 <= l.ncl,
        l.skip.len() == 0 || l.skip.len() == l.ncl,
        at_code(is, q, skip_insns(q, l)),
    ensures
        aflags_in(is, q, q + skip_len(l)),
        skip_insns(q, l).len() == skip_len(l),
        l.skip.len() > 0 ==> is[q] is LdrBlk,
{
    if l.skip.len() > 0 {
        let t = skip_insns(q, l);
        let v = vs_insns(q + 1, l);
        let s = scal_insns(q + 1 + vec_len(l), l);
        super::super::btskip::lemma_skip_len(q, l);
        assert(t == seq![Insn::LdrBlk { t: 11, k: B_HI }] + v + s);
        lemma_at_code_split(is, q, seq![Insn::LdrBlk { t: 11, k: B_HI }] + v, s);
        lemma_at_code_split(is, q, seq![Insn::LdrBlk { t: 11, k: B_HI }], v);
        lemma_scal(is, q + 1 + vec_len(l), l);
        lemma_vs(is, q + 1, l);
        lemma_at(is, q, t, q);
        assert(aflag_at(is, q));
    }
}

/// The next start's read of its unit, if it has one, on to its end.
proof fn lemma_sread(is: Seq<Insn>, q: int, l: BtLay)
    requires
        bx(is),
        at_code(is, q, sread_insns(q, l)),
        lab(is, q + sread_len(l)),
    ensures
        aflags_in(is, q, q + sread_len(l)),
        lab(is, q),
{
    let t = sread_insns(q, l);
    assert forall|x: int| q <= x < q + sread_len(l) implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
    }
    if sreads(l) {
        lemma_at(is, q, t, q);
    }
}

/// The next attempt's set-up, to the first template.
proof fn lemma_start(is: Seq<Insn>, q: int, l: BtLay)
    requires
        bx(is),
        0 <= l.nslots,
        0 <= l.nregs,
        lab(is, head0_pc()),
        at_code(is, q, start_insns(q, l)),
    ensures
        aflags_in(is, q, q + 5 + l.nslots + l.nregs + super::super::btsim::mk(l)),
        start_insns(q, l).len() == 5 + l.nslots + l.nregs + super::super::btsim::mk(l),
        is[q] is StrBlk,
{
    let t = start_insns(q, l);
    assert(t.len() == 5 + l.nslots + l.nregs + super::super::btsim::mk(l));
    assert forall|x: int| q <= x < q + t.len() implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
    }
    lemma_at(is, q, t, q);
}

/// The next start (BT-F): its first instruction is a load.
#[verifier::spinoff_prover]
proof fn lemma_next(is: Seq<Insn>, q: int, l: BtLay)
    requires
        bx(is),
        0 <= l.ncl,
        0 <= l.nslots,
        0 <= l.nregs,
        l.skip.len() == 0 || l.skip.len() == l.ncl,
        lab(is, head0_pc()),
        at_code(is, q, next_insns(q, l)),
    ensures
        aflags_in(is, q, q + next_insns(q, l).len()),
        is[q] is LdrBlk,
        l.skip.len() > 0 ==> is[q + 10] is LdrBlk,
{
    let t = next_insns(q, l);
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
    let q1 = q + 10 + skip_len(l);
    let sr = sread_insns(q1, l);
    let q2 = q1 + sread_len(l);
    let st = start_insns(q2, l);
    if l.skip.len() > 0 {
        super::super::btskip::lemma_skip_len(q + 10, l);
    }
    assert(sk.len() == skip_len(l));
    assert(t == a + sk + sr + st);
    lemma_at_code_split(is, q, a + sk + sr, st);
    lemma_at_code_split(is, q, a + sk, sr);
    lemma_at_code_split(is, q, a, sk);
    lemma_start(is, q2, l);
    lemma_sread(is, q1, l);
    lemma_skip(is, q + 10, l);
    assert forall|x: int| q <= x < q + 10 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, a, x);
    }
    lemma_at(is, q, a, q);
}

/// The backtrack routine up to its stub: the pop, the restore and the
/// site dispatch, every way out of it to the next start, a resume
/// template or the bail exit.
#[verifier::opaque]
spec fn back_head(l: BtLay) -> Seq<Insn> {
    let q = l.back;
    let dq = q + 10 + 2 * nv(l);
    seq![
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 2, Cond::Lo, super::super::btsim::back_nx(l)),
        Insn::Mov { d: 6, s: 16 },
        Insn::FrLdr { t: 2, k: 1 },
        Insn::CmpX2X1,
        bc(q + 6, Cond::Hi, bail_pc()),
        Insn::FrLdr { t: 13, k: 3 },
        Insn::FrLdr { t: 14, k: 2 },
    ] + restore_insns(0, nv(l)) + seq![Insn::FrLdr { t: 9, k: 0 }] + disp_insns(dq, l) + seq![
        b_to(dq + disp_len(l), bail_pc()),
    ]
}

/// [`back_head`] keeps the rule.
#[verifier::spinoff_prover]
proof fn lemma_back_head(is: Seq<Insn>, l: BtLay)
    requires
        bctx(is, l),
        l.res.len() == nsites(l),
        1 <= nv(l),
        lab(is, super::super::btsim::back_nx(l)),
        at_code(is, l.back, back_head(l)),
    ensures
        l.back + back_head(l).len() == stub_pc(l),
        aflags_in(is, l.back, l.back + back_head(l).len()),
{
    reveal(back_head);
    let q = l.back;
    let t = back_head(l);
    let dq = q + 10 + 2 * nv(l);
    let a = seq![
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 2, Cond::Lo, super::super::btsim::back_nx(l)),
        Insn::Mov { d: 6, s: 16 },
        Insn::FrLdr { t: 2, k: 1 },
        Insn::CmpX2X1,
        bc(q + 6, Cond::Hi, bail_pc()),
        Insn::FrLdr { t: 13, k: 3 },
        Insn::FrLdr { t: 14, k: 2 },
    ];
    let r = restore_insns(0, nv(l));
    let f = seq![Insn::FrLdr { t: 9, k: 0 }];
    let d = disp_insns(dq, l);
    let b = seq![b_to(dq + disp_len(l), bail_pc())];
    super::super::btrun::lemma_restore_len(0, nv(l));
    super::super::btrun::lemma_disp_len(dq, l);
    assert(t == a + r + f + d + b);
    lemma_at_code_split(is, q, a + r + f + d, b);
    lemma_at_code_split(is, q, a + r + f, d);
    lemma_at_code_split(is, q, a + r, f);
    lemma_at_code_split(is, q, a, r);
    lemma_at(is, dq + disp_len(l), b, dq + disp_len(l));
    assert(lab(is, dq + disp_len(l)));
    lemma_disp(is, dq, l);
    lemma_restore_plain(0, nv(l));
    lemma_plain(is, q + 9, r);
    lemma_plain(is, q + 9 + r.len(), f);
    assert forall|x: int| q <= x < q + 9 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, a, x);
    }
    assert(aflag_at(is, dq + disp_len(l))) by {
        lemma_at(is, dq + disp_len(l), b, dq + disp_len(l));
    }
}

/// [`back_head`]'s words.
proof fn lemma_back_head_len(l: BtLay)
    requires
        1 <= nv(l),
    ensures
        l.back + back_head(l).len() == stub_pc(l),
{
    reveal(back_head);
    super::super::btrun::lemma_restore_len(0, nv(l));
    super::super::btrun::lemma_disp_len(l.back + 10 + 2 * nv(l), l);
}

/// The backtrack routine is [`back_head`], the stub and the next start.
#[verifier::spinoff_prover]
proof fn lemma_back_shape(l: BtLay)
    ensures
        back_insns(l) == back_head(l) + stub_insns(stub_pc(l), l) + next_insns(next_pc(l), l),
{
    reveal(back_insns);
    reveal(back_head);
}

/// [`rl_run`]'s words.
proof fn lemma_rl_run_len(q: int, l: BtLay, k: int, pk: bool, bounded: bool, cont: int)
    requires
        0 <= l.ncl,
    ensures
        rl_run(q, l, k, pk, bounded, cont).len() == 1 + ut_len(l.ins[k + 1][0], l.ncl, l.bail) + pkw(l.ncl, l.bail, pk) + (
        if bounded {
            2int
        } else {
            0int
        }),
{
    reveal(rl_run);
    let u = ut_len(l.ins[k + 1][0], l.ncl, l.bail);
    super::super::btrep::lemma_ut_len(q + 1, l.ins[k + 1][0], l.ncl, l.bail, l.back);
    super::super::btcert::lemma_pk_tail_len(q + 1 + u, l.ncl, l.bail, pk);
}

/// The backtrack routine, with the entry's stub and the next start.
#[verifier::spinoff_prover]
proof fn lemma_back(is: Seq<Insn>, l: BtLay)
    requires
        bctx(is, l),
        l.res.len() == nsites(l),
        0 <= l.ncl,
        0 <= l.nslots,
        0 <= l.nregs,
        l.skip.len() == 0 || l.skip.len() == l.ncl,
        lab(is, head0_pc()),
        at_code(is, l.back, back_insns(l)),
    ensures
        aflags_in(is, l.back, l.back + back_insns(l).len()),
        l.skip.len() > 0 || l.scs || l.rec ==> lab(is, stub_pc(l)),
{
    // The dispatch's length stays folded: `lemma_back_head_len` gives the
    // stub's place (headroom, #2349).
    hide(super::super::btsim::disp_len);
    let q = l.back;
    let t = back_insns(l);
    let h = back_head(l);
    let sb = stub_insns(stub_pc(l), l);
    let nx = next_insns(next_pc(l), l);
    lemma_back_shape(l);
    lemma_back_head_len(l);
    super::super::btscs::lemma_x12_stub_len(stub_pc(l), super::super::btsim::stub_to(l));
    lemma_at_code_split(is, q, h + sb, nx);
    lemma_at_code_split(is, q, h, sb);
    lemma_next(is, next_pc(l), l);
    if l.skip.len() > 0 {
        assert(lab(is, next_pc(l) + 10));
    }
    lemma_back_stub(is, l);
    lemma_back_head(is, l);
}

/// [`lemma_back`]'s entry stub keeps the rule, and is a place a branch
/// may go when there is one. On a prover of its own (headroom, #2349).
#[verifier::spinoff_prover]
proof fn lemma_back_stub(is: Seq<Insn>, l: BtLay)
    requires
        bctx(is, l),
        0 <= l.ncl,
        0 <= l.nslots,
        0 <= l.nregs,
        l.skip.len() == 0 || l.skip.len() == l.ncl,
        lab(is, head0_pc()),
        l.skip.len() > 0 ==> lab(is, next_pc(l) + 10),
        at_code(is, stub_pc(l), stub_insns(stub_pc(l), l)),
        stub_insns(stub_pc(l), l).len() == super::super::btsim::stub_len(l),
    ensures
        aflags_in(is, stub_pc(l), stub_pc(l) + super::super::btsim::stub_len(l)),
        l.skip.len() > 0 || l.scs || l.rec ==> lab(is, stub_pc(l)),
{
    let sb = stub_insns(stub_pc(l), l);
    if l.scs {
        // BT-scs: the entry's stub of a narrowed view's layout, and the
        // next start's guard, where no frame left goes (`btsim::back_nx`).
        let sp = stub_pc(l);
        let g = sp + super::super::btscs::x12_stub_len();
        let a = super::super::btscs::x12_stub_insns(sp, super::super::btsim::stub_to(l));
        super::super::btscs::lemma_x12_stub_len(sp, super::super::btsim::stub_to(l));
        lemma_at_code_split(is, sp, a, super::super::btscs::scs_guard(g));
        super::super::btscs::lemma_x12_stub_flags(is, sp, super::super::btsim::stub_to(l));
        super::super::btscs::lemma_scs_guard_flags(is, g);
        super::super::emit::flags::lemma_in_cat(is, sp, g, g + 2);
    } else if l.skip.len() > 0 || l.rec {
        // BT-link S2: a recursion layout's stub, with the link's zero,
        // goes to the skip or the first template.
        assert forall|x: int| stub_pc(l) <= x < stub_pc(l) + sb.len() implies #[trigger] aflag_at(is, x) by {
            lemma_at(is, stub_pc(l), sb, x);
        }
        lemma_at(is, stub_pc(l), sb, stub_pc(l));
    }
}

// ---- The resume templates and the prologue ----

/// [`lemma_resume`]'s arm for a group's mark (BT-group, a non-atomic
/// lookaround's too, BT-napl), moved whole onto a prover of its own.
#[verifier::spinoff_prover]
proof fn lemma_resume_mark(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int)
    requires
        bctx(is, l),
        charges_ok(p, l),
        1 <= nv(l),
        0 <= l.ncl,
        0 <= k < p.insts@.len() == l.heads.len() == l.site.len() == l.ins.len(),
        inst_ok(p, l, k),
        0 <= l.site[k] < l.res.len(),
        at_code(is, l.res[l.site[k]], resume_insns(p, l, k)),
        p.insts@[k] is AtomicStart || p.insts@[k] is LookStart,
    ensures
        aflags_in(is, l.res[l.site[k]], l.res[l.site[k]] + resume_insns(p, l, k).len()),
        resume_insns(p, l, k).len() > 0 && land(is[l.res[l.site[k]]]),
{
    hide(crate::vm::spec_napl::look_n_at);
    reveal(charges_ok);
    reveal(inst_ok);
    reveal(resume_insns);
    let q = l.res[l.site[k]];
    let t = resume_insns(p, l, k);
    if let Inst::LookStart { end, cond_no, .. } = p.insts@[k] {
        assert(super::super::btsim::goes_to(p.insts@[k], k, end as int + 1));
        if !super::super::btsim::look1_part(p, k) {
            assert(super::super::btsim::group_ok(p, l, k) || super::super::btnapl::start_ok(p, l, k));
        }
        // An assertion condition's "no" branch (BT-look-cond).
        if let Some(tn) = cond_no {
            assert(super::super::btsim::goes_to(p.insts@[k], k, tn as int));
        }
    }
    assert(t == super::super::btsim::mark_res_insns(p, l, k, q));
    assert forall|x: int| q <= x < q + t.len() implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
    }
    lemma_at(is, q, t, q);
}

/// The resume template of the site at `k`.
#[verifier::spinoff_prover]
proof fn lemma_resume(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int)
    requires
        bctx(is, l),
        charges_ok(p, l),
        1 <= nv(l),
        0 <= l.ncl,
        0 <= k < p.insts@.len() == l.heads.len() == l.site.len() == l.ins.len(),
        inst_ok(p, l, k),
        0 <= l.site[k] < l.res.len(),
        at_code(is, l.res[l.site[k]], resume_insns(p, l, k)),
    ensures
        aflags_in(is, l.res[l.site[k]], l.res[l.site[k]] + resume_insns(p, l, k).len()),
        resume_insns(p, l, k).len() > 0 && land(is[l.res[l.site[k]]]),
{
    // BT-napl: a non-atomic lookaround's start is read through its arm
    // of `inst_ok`, not unfolded; a mark's arm is on a prover of its own.
    hide(crate::vm::spec_napl::look_n_at);
    if p.insts@[k] is AtomicStart || p.insts@[k] is LookStart {
        lemma_resume_mark(is, p, l, k);
        return;
    }
    reveal(charges_ok);
    reveal(inst_ok);
    reveal(resume_insns);
    let q = l.res[l.site[k]];
    let t = resume_insns(p, l, k);
    match p.insts@[k] {
        Inst::Split { second, .. } => {
            assert(super::super::btsim::goes_to(p.insts@[k], k, second as int));
            lemma_at(is, q, t, q);
            assert(aflag_at(is, q));
        },
        // A counted group's test's choice point (BT-count): a branch to
        // its other way's head.
        Inst::Repeat { .. } => {
            let r = super::super::btsim::count_res(p.insts@[k], k);
            assert(super::super::btsim::goes_to(p.insts@[k], k, r));
            lemma_at(is, q, t, q);
            assert(aflag_at(is, q));
        },
        // A group's mark (BT-group): [`lemma_resume_mark`], above.
        // A verb's frame (BT-verbs).
        Inst::Verb { .. } => {
            lemma_resume_verb(is, p, l, k);
        },
        // A call's or a return's mark (BT-recurse): a charge and a branch
        // back.
        Inst::Recurse { .. } | Inst::GroupEnd { .. } => {
            assert(t == super::super::btrecurse::rec_res_insns(l, q));
            assert forall|x: int| q <= x < q + t.len() implies #[trigger] aflag_at(is, x) by {
                lemma_at(is, q, t, x);
            }
            lemma_at(is, q, t, q);
        },
        // A closed marker's frame (BT-napl), or a retry (BT-vlb); the
        // restore site's (BT-scs).
        Inst::LookEnd | Inst::Match => {
            super::super::btnapl::lemma_lres_flags(is, p, l, k, q);
        },
        Inst::RepeatOne { max, mode, .. } => {
            assert(super::super::btsim::goes_to(p.insts@[k], k, k + 2));
            if p.insts@[k + 1] is AnyNewline {
                // A `\R` repeat (BT-R-rep).
                super::super::btnlrep::lemma_nlrep_res_len(q, l, k);
                super::super::btnlrep::lemma_nlrep_res_flags(is, q, l, k);
            } else if p.insts@[k + 1] is NlWide {
                // A repeat of the view's UTF `\R` (BT-R-rep-utf).
                super::super::btnlu2::lemma_nlrepw_res_len(q, l, k);
                super::super::btnlu2::lemma_nlrepw_res_flags(is, q, l, k);
            } else if p.insts@[k + 1] is ExtGrapheme {
                // A `\X` repeat (BT-X-rep).
                super::super::btxgrep::lemma_xgrep_res_len(p, q, l, k);
                super::super::btxgrep::lemma_xgrep_res_flags(is, p, q, l, k);
            } else if super::super::btreplit::rlit_at(p, k) {
                // A repeated literal (BT-rep-lit).
                super::super::btreplit::lemma_rlit_res_len(q, l, k, super::super::btreplit::rlit_lit(p, k).len() as int);
                super::super::btreplit::lemma_rlit_res_flags(is, q, l, k, super::super::btreplit::rlit_lit(p, k).len() as int);
            } else if mode == RepeatMode::Lazy {
                lemma_resume_lazy(is, p, l, k, max != u32::MAX);
            } else {
                lemma_resume_greedy(is, p, l, k);
            }
        },
        _ => {},
    }
}

/// A verb with a site's [`inst_ok`] is [`verb_ok`], and its
/// [`resume_insns`] are
/// [`verb_res_insns`](super::super::btsim::verb_res_insns): revealed here
/// alone, so that [`lemma_resume_verb`] does not carry the other
/// instructions' arms (#1440's changes took it past the rlimit headroom).
proof fn lemma_verb_ok(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len() == l.site.len(),
        inst_ok(p, l, k),
        p.insts@[k] is Verb,
        crate::vm::spec::skip_named(p, k) is None,
        0 <= l.site[k],
    ensures
        verb_ok(p, l, k),
        resume_insns(p, l, k) == super::super::btsim::verb_res_insns(p, l, k, l.res[l.site[k]]),
{
    reveal(inst_ok);
    reveal(resume_insns);
    // An `(*ACCEPT)` has no site (BT-accept).
    assert(!crate::vm::spec::accept_at(p, k)) by {
        if crate::vm::spec::accept_at(p, k) {
            assert(super::super::btsim::accept_ok(p, l, k));
        }
    }
}

/// A verb's resume template ([`verb_res_insns`], BT-verbs): a charge, then
/// a branch back, a boundary's scan and push back, or the verb's end, each
/// in a proof of its own over [`resume_verb_pre`].
#[verifier::spinoff_prover]
proof fn lemma_resume_verb(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int)
    requires
        bctx(is, l),
        0 <= k < p.insts@.len() == l.heads.len() == l.site.len() == l.ins.len(),
        inst_ok(p, l, k),
        p.insts@[k] is Verb,
        0 <= l.site[k] < l.res.len(),
        at_code(is, l.res[l.site[k]], resume_insns(p, l, k)),
    ensures
        aflags_in(is, l.res[l.site[k]], l.res[l.site[k]] + resume_insns(p, l, k).len()),
        resume_insns(p, l, k).len() > 0 && land(is[l.res[l.site[k]]]),
{
    if crate::vm::spec::skip_named(p, k) is Some {
        // BT-skipname (`btskipn::lemma_skipn_flags`).
        super::super::btskipn::lemma_skipn_res_is(p, l, k);
        super::super::btskipn::lemma_skipn_flags(is, p, l, k, l.res[l.site[k]]);
        return;
    }
    lemma_verb_ok(p, l, k);
    let q = l.res[l.site[k]];
    if vback(p, k) {
        lemma_resume_verb_back(is, p, l, k, q);
    } else if super::super::btscope::vscope_m(p, l.ctx, k) >= 0 {
        lemma_resume_verb_scan(is, p, l, k, q);
    } else {
        lemma_resume_verb_end(is, p, l, k, q);
    }
}

/// The verb at `k` is a `ThenBranch` or `ThenGroupEnd` marker, whose
/// resume template backtracks on ([`verb_res_insns`]'s first arm).
spec fn vback(p: Program<u8>, k: int) -> bool {
    let vk = crate::vm::spec::verb_kind_m(p, k);
    vk == Some(crate::vm::spec::VerbKind::Branch) || vk == Some(crate::vm::spec::VerbKind::GroupEnd) || vk == Some(
        crate::vm::spec::VerbKind::Mark,
    )
}

/// What [`lemma_resume_verb`]'s cases take: the context, the verb's
/// [`verb_ok`] and its resume template at `q`.
spec fn resume_verb_pre(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int) -> bool {
    &&& bctx(is, l)
    &&& 0 <= k < p.insts@.len() == l.heads.len() == l.site.len() == l.ins.len()
    &&& verb_ok(p, l, k)
    &&& p.insts@[k] is Verb
    &&& 0 <= l.site[k] < l.res.len()
    &&& q == l.res[l.site[k]]
    &&& at_code(is, q, super::super::btsim::verb_res_insns(p, l, k, q))
}

/// [`lemma_resume_verb`] for a [`vback`] marker: the charge, then on
/// back.
#[verifier::spinoff_prover]
proof fn lemma_resume_verb_back(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        resume_verb_pre(is, p, l, k, q),
        vback(p, k),
    ensures
        aflags_in(is, q, q + super::super::btsim::verb_res_insns(p, l, k, q).len()),
        super::super::btsim::verb_res_insns(p, l, k, q).len() > 0 && land(is[q]),
{
    let t = super::super::btsim::verb_res_insns(p, l, k, q);
    if t.len() > 2 {
        lemma_at(is, q, t, q + 2);
    }
    assert forall|x: int| q <= x < q + t.len() implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
        if x > q {
            lemma_at(is, q, t, x - 1);
        }
    }
    lemma_at(is, q, t, q);
}

/// [`lemma_resume_verb`] for a cutting verb with a boundary: the charge,
/// the boundary's scan and push back.
#[verifier::spinoff_prover]
proof fn lemma_resume_verb_scan(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        resume_verb_pre(is, p, l, k, q),
        !vback(p, k),
        super::super::btscope::vscope_m(p, l.ctx, k) >= 0,
    ensures
        aflags_in(is, q, q + super::super::btsim::verb_res_insns(p, l, k, q).len()),
        super::super::btsim::verb_res_insns(p, l, k, q).len() > 0 && land(is[q]),
{
    let t = super::super::btsim::verb_res_insns(p, l, k, q);
    if t.len() > 2 {
        lemma_at(is, q, t, q + 2);
    }
    assert forall|x: int| q <= x < q + t.len() implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
        if x > q {
            lemma_at(is, q, t, x - 1);
        }
    }
    lemma_at(is, q, t, q);
}

/// [`lemma_resume_verb`] for a cutting verb with no boundary: the charge,
/// then the attempt's end.
#[verifier::spinoff_prover]
proof fn lemma_resume_verb_end(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        resume_verb_pre(is, p, l, k, q),
        !vback(p, k),
        super::super::btscope::vscope_m(p, l.ctx, k) < 0,
    ensures
        aflags_in(is, q, q + super::super::btsim::verb_res_insns(p, l, k, q).len()),
        super::super::btsim::verb_res_insns(p, l, k, q).len() > 0 && land(is[q]),
{
    // Each of the three shapes on a prover of its own, with neither the
    // verb's kind nor its scope (`btscope::vscope`) in its context
    // (BT-look-cond-v).
    let vk = crate::vm::spec::verb_kind_m(p, k);
    if vk == Some(crate::vm::spec::VerbKind::Branch) || vk == Some(crate::vm::spec::VerbKind::GroupEnd) || vk == Some(
        crate::vm::spec::VerbKind::Mark,
    ) {
        lemma_res_marker_at(is, l, q);
    } else if super::super::btscope::vscope_m(p, l.ctx, k) >= 0 {
        lemma_res_scan_at(is, l, q, l.site[l.dw[k]]);
    } else if !crate::vm::spec::no_recurse(p) {
        lemma_res_rec_at(is, l, q, vk == Some(crate::vm::spec::VerbKind::Skip), l.dw[k]);
    } else {
        lemma_res_end_at(is, l, q, vk == Some(crate::vm::spec::VerbKind::Skip), l.dw[k]);
    }
}

/// A cutting verb's resume template with no scope in a program with
/// recursion, its words at `q` (BT-recurse-v, `btsim::vrec_insns`): the
/// charge, the level and the count, the scan's round (its branches to
/// itself, to its call's test, to `q + 22` and to `q + 27`), the found
/// frame's repush and the branch to the backtrack routine, and the
/// attempt's end.
#[verifier::spinoff_prover]
proof fn lemma_res_rec_at(is: Seq<Insn>, l: BtLay, q: int, skip: bool, dw: int)
    requires
        bctx(is, l),
        at_code(is, q, chg_insns(q, 1) + super::super::btsim::vrec_insns(q + 2, l, skip, dw)),
    ensures
        aflags_in(is, q, q + (chg_insns(q, 1) + super::super::btsim::vrec_insns(q + 2, l, skip, dw)).len()),
        (chg_insns(q, 1) + super::super::btsim::vrec_insns(q + 2, l, skip, dw)).len() > 0 && land(is[q]),
{
    // The charge, the level and the scan's round, then the repush, the
    // branch and the attempt's end, each on a prover of its own (rlimit
    // headroom, #2290).
    let t = chg_insns(q, 1) + super::super::btsim::vrec_insns(q + 2, l, skip, dw);
    lemma_res_rec_scan(is, l, q, skip, dw);
    lemma_res_rec_end(is, l, q, skip, dw);
    lemma_at(is, q, t, q);
}

/// [`lemma_res_rec_at`]'s first 22 words: the charge, the level and the
/// count, and the scan's round with its branches to itself, to its call's
/// test, to `q + 22` and to `q + 27`.
#[verifier::spinoff_prover]
proof fn lemma_res_rec_scan(is: Seq<Insn>, l: BtLay, q: int, skip: bool, dw: int)
    requires
        bctx(is, l),
        at_code(is, q, chg_insns(q, 1) + super::super::btsim::vrec_insns(q + 2, l, skip, dw)),
    ensures
        aflags_in(is, q, q + 22),
{
    let t = chg_insns(q, 1) + super::super::btsim::vrec_insns(q + 2, l, skip, dw);
    lemma_at(is, q, t, q + 5);
    lemma_at(is, q, t, q + 19);
    lemma_at(is, q, t, q + 22);
    lemma_at(is, q, t, q + 27);
    assert forall|x: int| q <= x < q + 22 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
        if x > q {
            lemma_at(is, q, t, x - 1);
        }
    }
}

/// [`lemma_res_rec_at`]'s words from `q + 22`: the found frame's repush,
/// the branch to the backtrack routine and the attempt's end.
#[verifier::spinoff_prover]
proof fn lemma_res_rec_end(is: Seq<Insn>, l: BtLay, q: int, skip: bool, dw: int)
    requires
        bctx(is, l),
        at_code(is, q, chg_insns(q, 1) + super::super::btsim::vrec_insns(q + 2, l, skip, dw)),
    ensures
        aflags_in(is, q + 22, q + (chg_insns(q, 1) + super::super::btsim::vrec_insns(q + 2, l, skip, dw)).len()),
{
    let t = chg_insns(q, 1) + super::super::btsim::vrec_insns(q + 2, l, skip, dw);
    assert forall|x: int| q + 22 <= x < q + t.len() implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
        lemma_at(is, q, t, x - 1);
    }
}

/// A `ThenBranch` or `ThenGroupEnd` marker's resume template's words at
/// `q` (BT-verbs): the charge and the branch to the backtrack routine.
#[verifier::spinoff_prover]
proof fn lemma_res_marker_at(is: Seq<Insn>, l: BtLay, q: int)
    requires
        bctx(is, l),
        at_code(is, q, chg_insns(q, 1) + seq![b_to(q + 2, l.back)]),
    ensures
        aflags_in(is, q, q + (chg_insns(q, 1) + seq![b_to(q + 2, l.back)]).len()),
        (chg_insns(q, 1) + seq![b_to(q + 2, l.back)]).len() > 0 && land(is[q]),
{
    let t = chg_insns(q, 1) + seq![b_to(q + 2, l.back)];
    assert forall|x: int| q <= x < q + t.len() implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
        if x > q {
            lemma_at(is, q, t, x - 1);
        }
    }
    lemma_at(is, q, t, q);
}

/// A cutting verb's resume template with a boundary, its words at `q`
/// (BT-verbs): the charge, the scan for the frame of site `s`, its
/// repush and the branch to the backtrack routine.
#[verifier::spinoff_prover]
proof fn lemma_res_scan_at(is: Seq<Insn>, l: BtLay, q: int, s: int)
    requires
        bctx(is, l),
        at_code(is, q, res_scan(q, l, s)),
    ensures
        aflags_in(is, q, q + res_scan(q, l, s).len()),
        res_scan(q, l, s).len() > 0 && land(is[q]),
{
    let t = res_scan(q, l, s);
    lemma_at(is, q, t, q + 2);
    assert forall|x: int| q <= x < q + t.len() implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
        if x > q {
            lemma_at(is, q, t, x - 1);
        }
    }
    lemma_at(is, q, t, q);
}

/// [`lemma_res_scan_at`]'s template: `btsim::verb_res_insns` with a
/// boundary at site `s`.
spec fn res_scan(q: int, l: BtLay, s: int) -> Seq<Insn> {
    // BT-recurse-then (#2423): the link's reload past the scan.
    chg_insns(q, 1) + super::super::btsim::bscan_insns(q + 2, l, s) + super::super::btsim::lk_rl(l)
        + super::super::btsim::repush_insns(q + 9 + 2 * super::super::btsim::rk(l), l) + seq![
        b_to(q + 13 + 2 * super::super::btsim::rk(l), l.back),
    ]
}

/// A cutting verb's resume template with no boundary, its words at `q`
/// (BT-verbs): the charge and the attempt's end.
#[verifier::spinoff_prover]
proof fn lemma_res_end_at(is: Seq<Insn>, l: BtLay, q: int, skip: bool, dw: int)
    requires
        bctx(is, l),
        at_code(is, q, chg_insns(q, 1) + super::super::btsim::vend_insns(q + 2, skip, dw)),
    ensures
        aflags_in(is, q, q + (chg_insns(q, 1) + super::super::btsim::vend_insns(q + 2, skip, dw)).len()),
        (chg_insns(q, 1) + super::super::btsim::vend_insns(q + 2, skip, dw)).len() > 0 && land(is[q]),
{
    let t = chg_insns(q, 1) + super::super::btsim::vend_insns(q + 2, skip, dw);
    lemma_at(is, q, t, q + 2);
    assert forall|x: int| q <= x < q + t.len() implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
        if x > q {
            lemma_at(is, q, t, x - 1);
        }
    }
    lemma_at(is, q, t, q);
}

/// A greedy `RepeatOne`'s resume template at `q0`: [`resume_insns`]'s.
spec fn res_greedy(q0: int, l: BtLay, k: int) -> Seq<Insn> {
    let q = q0 + 2;
    let cont = q + 5 + push_len(l);
    chg_insns(q0, 1) + seq![
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 1, Cond::Ls, bail_pc()),
        Insn::SubX2 { t: 2 },
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 4, Cond::Ls, cont),
    ] + push_insns(q + 5, l.site[k], l) + seq![b_to(cont, l.heads[k + 2])]
}

/// A lazy `RepeatOne`'s resume template at `q0`: [`resume_insns`]'s.
spec fn res_lazy(q0: int, l: BtLay, k: int, pk: bool, bounded: bool) -> Seq<Insn> {
    let q = q0 + 2;
    let ln = ut_len(l.ins[k + 1][0], l.ncl, l.bail) + pkw(l.ncl, l.bail, pk);
    let p0 = q + 1 + ln + if bounded {
        2int
    } else {
        0int
    };
    let cont = p0 + push_len(l);
    chg_insns(q0, 1) + rl_run(q, l, k, pk, bounded, cont) + push_insns(p0, l.site[k], l) + seq![b_to(cont, l.heads[k + 2])]
}

/// A lazy `RepeatOne`'s resume template at `q` past its charge, up to its
/// frame: the one more count, and a bounded one's counts left, to `cont`
/// when none is.
#[verifier::opaque]
spec fn rl_run(q: int, l: BtLay, k: int, pk: bool, bounded: bool, cont: int) -> Seq<Insn> {
    let ins = l.ins[k + 1][0];
    let u = ut_len(ins, l.ncl, l.bail);
    let ln = u + pkw(l.ncl, l.bail, pk);
    seq![cbx(q, 14, false, bail_pc())] + ut_insns(q + 1, ins, l.ncl, l.bail, l.back) + pk_tail(q + 1 + u, l.ncl, l.bail, pk)
        + (if bounded {
        seq![Insn::SubImm { d: 14, n: 14, imm: 1 }, cbx(q + 2 + ln, 14, false, cont)]
    } else {
        seq![]
    })
}

/// [`rl_run`] keeps the rule.
#[verifier::spinoff_prover]
proof fn lemma_rl_run(is: Seq<Insn>, q: int, l: BtLay, k: int, pk: bool, bounded: bool, cont: int)
    requires
        bctx(is, l),
        0 <= l.ncl,
        0 <= k,
        k + 1 < l.ins.len(),
        at_code(is, q, rl_run(q, l, k, pk, bounded, cont)),
        lab(is, cont),
        lab(is, q + rl_run(q, l, k, pk, bounded, cont).len()),
    ensures
        rl_run(q, l, k, pk, bounded, cont).len() == 1 + ut_len(l.ins[k + 1][0], l.ncl, l.bail) + pkw(l.ncl, l.bail, pk) + (
        if bounded {
            2int
        } else {
            0int
        }),
        aflags_in(is, q, q + rl_run(q, l, k, pk, bounded, cont).len()),
        land(is[q]),
{
    reveal(rl_run);
    let t = rl_run(q, l, k, pk, bounded, cont);
    let ins = l.ins[k + 1][0];
    let n = l.ncl;
    let bb = l.bail;
    let u = ut_len(ins, n, bb);
    let ln = u + pkw(n, bb, pk);
    let a = seq![cbx(q, 14, false, bail_pc())];
    let ut = ut_insns(q + 1, ins, n, bb, l.back);
    let pt = pk_tail(q + 1 + u, n, bb, pk);
    let bd = if bounded {
        seq![Insn::SubImm { d: 14, n: 14, imm: 1 }, cbx(q + 2 + ln, 14, false, cont)]
    } else {
        seq![]
    };
    super::super::btrep::lemma_ut_len(q + 1, ins, n, bb, l.back);
    super::super::btcert::lemma_pk_tail_len(q + 1 + u, n, bb, pk);
    assert(t == a + ut + pt + bd);
    lemma_at_code_split(is, q, a + ut + pt, bd);
    lemma_at_code_split(is, q, a + ut, pt);
    lemma_at_code_split(is, q, a, ut);
    if bounded {
        lemma_at(is, q + 1 + ln, bd, q + 1 + ln);
        assert forall|x: int| q + 1 + ln <= x < q + 3 + ln implies #[trigger] aflag_at(is, x) by {
            lemma_at(is, q + 1 + ln, bd, x);
        }
    }
    lemma_pk_tail(is, q + 1 + u, n, bb, pk);
    lemma_ut(is, q + 1, ins, n, bb, l.back);
    assert(aflag_at(is, q)) by {
        lemma_at(is, q, a, q);
    }
    lemma_at(is, q, a, q);
}

/// A `RepeatOne`'s resume template is [`res_lazy`] or [`res_greedy`].
#[verifier::spinoff_prover]
proof fn lemma_res_shape(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is RepeatOne,
        !(p.insts@[k + 1] is AnyNewline),
        !(p.insts@[k + 1] is NlWide),
        !(p.insts@[k + 1] is ExtGrapheme),
        !super::super::btreplit::rlit_at(p, k),
    ensures
        p.insts@[k] matches Inst::RepeatOne { max, mode, .. } && (if mode == RepeatMode::Lazy {
            resume_insns(p, l, k) == res_lazy(
                l.res[l.site[k]],
                l,
                k,
                super::super::btsim::peeks(p.insts@[k + 1], l.bail),
                max != u32::MAX,
            )
        } else {
            resume_insns(p, l, k) == res_greedy(l.res[l.site[k]], l, k)
        }),
{
    reveal(resume_insns);
    reveal(rl_run);
}

/// A lazy `RepeatOne`'s resume template: one more count, then its frame
/// again (a bounded one's while it has counts left).
#[verifier::spinoff_prover]
proof fn lemma_resume_lazy(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, bounded: bool)
    requires
        bctx(is, l),
        l.chg[k + 2] > 0,
        1 <= nv(l),
        0 <= l.ncl,
        0 <= k,
        k + 2 < p.insts@.len() == l.heads.len() == l.site.len() == l.ins.len(),
        p.insts@[k] matches Inst::RepeatOne { max, mode, .. } && mode == RepeatMode::Lazy && bounded == (max != u32::MAX),
        !(p.insts@[k + 1] is AnyNewline),
        !(p.insts@[k + 1] is NlWide),
        !(p.insts@[k + 1] is ExtGrapheme),
        0 <= l.site[k] < l.res.len(),
        at_code(is, l.res[l.site[k]], resume_insns(p, l, k)),
    ensures
        aflags_in(is, l.res[l.site[k]], l.res[l.site[k]] + resume_insns(p, l, k).len()),
        resume_insns(p, l, k).len() > 0 && land(is[l.res[l.site[k]]]),
{
    lemma_res_shape(p, l, k);
    let q0 = l.res[l.site[k]];
    let t = resume_insns(p, l, k);
    let q = q0 + 2;
    let pk = super::super::btsim::peeks(p.insts@[k + 1], l.bail);
    let ln = ut_len(l.ins[k + 1][0], l.ncl, l.bail) + pkw(l.ncl, l.bail, pk);
    let p0 = q + 1 + ln + if bounded {
        2int
    } else {
        0int
    };
    let cont = p0 + push_len(l);
    let c = chg_insns(q0, 1);
    let r = rl_run(q, l, k, pk, bounded, cont);
    let pu = push_insns(p0, l.site[k], l);
    let e = seq![b_to(cont, l.heads[k + 2])];
    lemma_rl_run_len(q, l, k, pk, bounded, cont);
    lemma_push_len(p0, l.site[k], l);
    assert(t == c + r + pu + e);
    lemma_at_code_split(is, q0, c + r + pu, e);
    lemma_at_code_split(is, q0, c + r, pu);
    lemma_at_code_split(is, q0, c, r);
    lemma_chg(is, q0, 1);
    lemma_at(is, cont, e, cont);
    lemma_push(is, p0, l.site[k], l);
    lemma_rl_run(is, q, l, k, pk, bounded, cont);
    assert(aflag_at(is, cont));
}


/// A greedy `RepeatOne`'s resume template: one count fewer, then its frame
/// again while it is above its floor.
#[verifier::spinoff_prover]
proof fn lemma_resume_greedy(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int)
    requires
        bctx(is, l),
        l.chg[k + 2] > 0,
        1 <= nv(l),
        0 <= k,
        k + 2 < p.insts@.len() == l.heads.len() == l.site.len() == l.ins.len(),
        p.insts@[k] matches Inst::RepeatOne { mode, .. } && mode != RepeatMode::Lazy,
        !(p.insts@[k + 1] is AnyNewline),
        !(p.insts@[k + 1] is NlWide),
        !(p.insts@[k + 1] is ExtGrapheme),
        !super::super::btreplit::rlit_at(p, k),
        0 <= l.site[k] < l.res.len(),
        at_code(is, l.res[l.site[k]], resume_insns(p, l, k)),
    ensures
        aflags_in(is, l.res[l.site[k]], l.res[l.site[k]] + resume_insns(p, l, k).len()),
        resume_insns(p, l, k).len() > 0 && land(is[l.res[l.site[k]]]),
{
    lemma_res_shape(p, l, k);
    let q0 = l.res[l.site[k]];
    let t = resume_insns(p, l, k);
    let q = q0 + 2;
    let cont = q + 5 + push_len(l);
    let c = chg_insns(q0, 1);
    let a = seq![
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 1, Cond::Ls, bail_pc()),
        Insn::SubX2 { t: 2 },
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 4, Cond::Ls, cont),
    ];
    let pu = push_insns(q + 5, l.site[k], l);
    let e = seq![b_to(cont, l.heads[k + 2])];
    lemma_push_len(q + 5, l.site[k], l);
    assert(t == c + a + pu + e);
    lemma_at_code_split(is, q0, c + a + pu, e);
    lemma_at_code_split(is, q0, c + a, pu);
    lemma_at_code_split(is, q0, c, a);
    lemma_chg(is, q0, 1);
    lemma_at(is, cont, e, cont);
    lemma_push(is, q + 5, l.site[k], l);
    assert forall|x: int| q <= x < q + 5 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, a, x);
    }
    assert(aflag_at(is, cont));
}

/// The entry, the exits and the prologue.
proof fn lemma_prologue(is: Seq<Insn>, l: BtLay)
    requires
        is.len() <= MAX_WORDS,
        at_code(is, 0, prologue_insns(l)),
        lab(is, entry_pc(l)),
    ensures
        aflags_in(is, 0, 10),
        bx(is),
{
    let t = prologue_insns(l);
    assert forall|x: int| 0 <= x < 10 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, 0, t, x);
    }
    lemma_at(is, 0, t, 2);
    lemma_at(is, 0, t, 4);
    lemma_at(is, 0, t, 6);
}


// ---- The program ----

/// A head that charges starts with the charge's `subs`.
proof fn lemma_head_charged(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int)
    requires
        l.chg[k] > 0,
        at_code(is, l.heads[k], tmpl(p, l, k)),
    ensures
        is[l.heads[k]] is SubsW8,
{
    reveal(tmpl);
    let t = tmpl(p, l, k);
    lemma_at(is, l.heads[k], t, l.heads[k]);
}

/// A site's resume template starts with an `op::land`.
proof fn lemma_res_first(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is Split || p.insts@[k] is RepeatOne || p.insts@[k] is AtomicStart || p.insts@[k] is LookStart
            || p.insts@[k] is Verb || p.insts@[k] is Repeat || p.insts@[k] is Recurse || p.insts@[k] is GroupEnd
            // BT-napl: the closed site's; BT-scs: the restore site's.
            || p.insts@[k] is LookEnd || p.insts@[k] is Match,
        at_code(is, q, resume_insns(p, l, k)),
    ensures
        0 <= q < is.len() && land(is[q]),
{
    lemma_res_first_t(p, l, k);
    lemma_at(is, q, resume_insns(p, l, k), q);
}

/// A site's resume template is not empty and starts with an `op::land`:
/// [`lemma_res_first`]'s template half, on its own so that the reveals
/// below do not share a context with `at_code`.
proof fn lemma_res_first_t(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is Split || p.insts@[k] is RepeatOne || p.insts@[k] is AtomicStart || p.insts@[k] is LookStart
            || p.insts@[k] is Verb || p.insts@[k] is Repeat || p.insts@[k] is Recurse || p.insts@[k] is GroupEnd
            // BT-napl: the closed site's; BT-scs: the restore site's.
            || p.insts@[k] is LookEnd || p.insts@[k] is Match,
    ensures
        resume_insns(p, l, k).len() > 0,
        land(resume_insns(p, l, k)[0]),
{
    if crate::vm::spec::skip_named(p, k) is Some {
        // BT-skipname (`btskipn::skipn_res_insns`), on its own.
        super::super::btskipn::lemma_skipn_res_is(p, l, k);
        super::super::btskipn::lemma_skipn_res_first(p, l, k, l.res[l.site[k]]);
        return;
    }
    if p.insts@[k] is RepeatOne && !(p.insts@[k + 1] is AnyNewline) && !(p.insts@[k + 1] is NlWide) && !(p.insts@[
        k + 1
    ] is ExtGrapheme) && !super::super::btreplit::rlit_at(p, k) {
        lemma_res_first_rep(p, l, k);
        return;
    }
    lemma_res_first_r(p, l, k);
}

/// [`lemma_res_first_t`]'s other arms, on their own so that their reveals
/// do not share a context with its dispatch (N-lb-w, #2402: headroom on
/// the arm64 verus check).
proof fn lemma_res_first_r(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is Split || p.insts@[k] is RepeatOne || p.insts@[k] is AtomicStart || p.insts@[k] is LookStart
            || p.insts@[k] is Verb || p.insts@[k] is Repeat || p.insts@[k] is Recurse || p.insts@[k] is GroupEnd
            || p.insts@[k] is LookEnd || p.insts@[k] is Match,
        crate::vm::spec::skip_named(p, k) is None,
        !(p.insts@[k] is RepeatOne && !(p.insts@[k + 1] is AnyNewline) && !(p.insts@[k + 1] is NlWide) && !(
        p.insts@[k + 1] is ExtGrapheme) && !super::super::btreplit::rlit_at(p, k)),
    ensures
        resume_insns(p, l, k).len() > 0,
        land(resume_insns(p, l, k)[0]),
{
    if p.insts@[k] is RepeatOne {
        lemma_res_first_rw(p, l, k);
    } else {
        reveal(resume_insns);
        // BT-napl, BT-vlb: a `LookEnd`'s site's resume starts with a
        // charge; BT-scs: the restore site's with an `add`.
        if p.insts@[k] is LookEnd || p.insts@[k] is Match {
            super::super::btnapl::lemma_lres_first(p, l, k, l.res[l.site[k]]);
        }
    }
}

/// [`lemma_res_first_r`]'s `RepeatOne` arms (`\R`, the view's UTF `\R`,
/// `\X` and a repeated literal), with their reveals on their own.
proof fn lemma_res_first_rw(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is RepeatOne,
        p.insts@[k + 1] is AnyNewline || p.insts@[k + 1] is NlWide || p.insts@[k + 1] is ExtGrapheme
            || super::super::btreplit::rlit_at(p, k),
    ensures
        resume_insns(p, l, k).len() > 0,
        land(resume_insns(p, l, k)[0]),
{
    reveal(resume_insns);
    reveal(super::super::btnlrep::nlrep_res_insns);
    // A repeat of the view's UTF `\R` (BT-R-rep-utf).
    reveal(super::super::btnlu2::nlrepw_res_insns);
    // A `\X` repeat (BT-X-rep).
    reveal(super::super::btxgrep::xgrep_res_of);
    // A repeated literal (BT-rep-lit).
    reveal(super::super::btreplit::rlit_res_insns);
}

/// [`lemma_res_first_t`]'s plain `RepeatOne` arm, on its own: its resume
/// template starts with a charge.
proof fn lemma_res_first_rep(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is RepeatOne,
        !(p.insts@[k + 1] is AnyNewline),
        !(p.insts@[k + 1] is NlWide),
        !(p.insts@[k + 1] is ExtGrapheme),
        !super::super::btreplit::rlit_at(p, k),
    ensures
        resume_insns(p, l, k).len() > 0,
        land(resume_insns(p, l, k)[0]),
{
    reveal(resume_insns);
    let q = l.res[l.site[k]];
    assert(resume_insns(p, l, k)[0] == super::super::btsim::chg_insns(q, 1)[0]);
}

/// The backtrack routine starts with a `sub`.
proof fn lemma_back_first(is: Seq<Insn>, l: BtLay)
    requires
        at_code(is, l.back, back_insns(l)),
    ensures
        0 <= l.back < is.len() && is[l.back] is SubImm,
{
    reveal(back_insns);
    lemma_at(is, l.back, back_insns(l), l.back);
}

/// The templates from `k` on, up to the backtrack routine.
proof fn lemma_tmpls(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int)
    requires
        bt_code_u(is, p, l),
        bt_exact(is, p, l),
        bctx(is, l),
        0 <= k < p.insts@.len(),
    ensures
        aflags_in(is, l.heads[k], l.back),
        lab(is, l.heads[k]),
    decreases p.insts@.len() - k,
{
    let n = p.insts@.len() as int;
    reveal(charges_ok);
    if k + 1 < n {
        lemma_tmpls(is, p, l, k + 1);
    }
    lemma_tmpl(is, p, l, k);
}

/// The resume templates of the sites at instructions `k..`.
proof fn lemma_ress(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int)
    requires
        bt_code_u(is, p, l),
        bt_exact(is, p, l),
        bctx(is, l),
        0 <= k <= p.insts@.len(),
    ensures
        aflags_in(is, res_end(p, l, k), res_end(p, l, p.insts@.len() as int)),
    decreases p.insts@.len() - k,
{
    let n = p.insts@.len() as int;
    if k < n {
        lemma_ress(is, p, l, k + 1);
        if l.site[k] != -1 {
            let s = l.site[k];
            assert(l.sitek[s] == k);
            reveal(charges_ok);
            lemma_resume(is, p, l, k);
        }
        assert(res_end(p, l, k + 1) == res_end(p, l, k) + res_len(p, l, k));
    }
}

/// The flags rule of the backtracking code (rule 5): the code that
/// `btsim::bt_code_u` and `btcert::bt_exact` describe keeps it at every
/// instruction.
pub(crate) proof fn lemma_bt_flags(is: Seq<Insn>, p: Program<u8>, l: BtLay)
    requires
        bt_code_u(is, p, l),
        bt_exact(is, p, l),
    ensures
        aflags_ok(is),
{
    let n = p.insts@.len() as int;
    reveal(charges_ok);
    reveal(inst_ok);
    let pro = prologue_insns(l);
    lemma_at(is, 0, pro, 2);
    lemma_at(is, 0, pro, 4);
    lemma_at(is, 0, pro, 6);
    lemma_at(is, 0, pro, 8);
    lemma_back_first(is, l);
    assert forall|k: int| 0 <= k < l.heads.len() && l.chg[k] > 0 implies lab(is, #[trigger] l.heads[k]) by {
        lemma_head_charged(is, p, l, k);
    }
    assert forall|s: int| 0 <= s < l.res.len() implies lab(is, #[trigger] l.res[s]) by {
        let k = l.sitek[s];
        assert(inst_ok(p, l, k));
        lemma_res_first(is, p, l, k, l.res[s]);
    }
    assert(bctx(is, l));
    lemma_tmpls(is, p, l, 0);
    lemma_back(is, l);
    lemma_prologue(is, l);
    lemma_ress(is, p, l, 0);
    assert(res_end(p, l, 0) == l.back + back_insns(l).len());
    reveal(aflags_ok);
}

// ---- Recursion (BT-recurse) ----

/// The call link's load at `q` (BT-link S3, `btrecurse::link_insns`):
/// each `b.cond` after its compare, to `none` (a [`lab`]) or the bail
/// exit, the `cbnz` to the bail exit.
proof fn lemma_rlink(is: Seq<Insn>, l: BtLay, q: int, none: int)
    requires
        bx(is),
        0 <= q,
        at_code(is, q, super::super::btrecurse::link_insns(q, l, none)),
        lab(is, none),
    ensures
        aflags_in(is, q, q + 11),
        land(is[q]),
{
    let t = super::super::btrecurse::link_insns(q, l, none);
    lemma_at(is, q, t, q);
    assert forall|x: int| q <= x < q + 11 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
    }
}

/// The scan's round at `d`: each `b.cond` after its compare, back to the
/// round or to its call's test inside it, to `none` and `d + 17`, each a
/// [`lab`].
proof fn lemma_rround(is: Seq<Insn>, l: BtLay, d: int, none: int)
    requires
        bx(is),
        at_code(is, d, super::super::btrecurse::scan_round(d, l, none)),
        lab(is, none),
        lab(is, d + 17),
        0 <= d,
    ensures
        aflags_in(is, d, d + 17),
        land(is[d]),
{
    let t = super::super::btrecurse::scan_round(d, l, none);
    lemma_at(is, d, t, d);
    lemma_at(is, d, t, d + 14);
    assert forall|x: int| d <= x < d + 17 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, d, t, x);
    }
}

/// The repush loop at `u`: its `b.eq` to `done`, a [`lab`], its charge's
/// and push guard's `b.cond` to the bail exit, its branch back.
pub(crate) proof fn lemma_rloop(is: Seq<Insn>, l: BtLay, u: int, done: int)
    requires
        bx(is),
        at_code(is, u, super::super::btrecurse::repush_loop(u, l, done)),
        lab(is, done),
        0 <= u,
    ensures
        aflags_in(is, u, u + 10),
        land(is[u]),
{
    let t = super::super::btrecurse::repush_loop(u, l, done);
    lemma_at(is, u, t, u);
    assert forall|x: int| u <= x < u + 10 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, u, t, x);
    }
}

/// The return from the call at `j` at `at`: the restore (no branch), the
/// link's words, the charge's `b.lo` and the branch past the call.
proof fn lemma_rret(is: Seq<Insn>, p: Program<u8>, l: BtLay, j: int, at: int)
    requires
        bx(is),
        0 <= at,
        at_code(is, at, super::super::btrecurse::ret_insns(p, l, j, at)),
        lab(is, l.heads[j + 1]),
    ensures
        aflags_in(is, at, at + super::super::btrecurse::ret_len(p, l, j)),
        land(is[at]),
{
    let list = super::super::btrecurse::list_at(p, j);
    let vs = super::super::btrecurse::ret_vars(l, list, 0);
    let rv = super::super::btrecurse::restore_vars(vs, 0);
    super::super::btrecurse::lemma_restore_len(vs, 0);
    let u = at + 2 * vs.len() + 2;
    let g = seq![
        Insn::FrLdr { t: 11, k: 2 },
        Insn::StrBlk { t: 11, k: super::super::btsim::blink(l) as u32 },
        Insn::SubsW8 { imm: super::super::btrecurse::ret_cost_l(l, list) as u32 },
        bc(u + 1, Cond::Lo, bail_pc()),
        b_to(u + 2, l.heads[j + 1]),
    ];
    let t = super::super::btrecurse::ret_insns(p, l, j, at);
    assert(t == rv + g);
    lemma_at_code_split(is, at, rv, g);
    lemma_rrestore_plain(vs, 0);
    lemma_plain(is, at, rv);
    assert forall|x: int| u - 2 <= x < u + 3 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, u - 2, g, x);
    }
    if vs.len() > 0 {
        assert(rv[0] == (Insn::FrLdr { t: 11, k: (4 + vs[0]) as u32 }));
        lemma_at(is, at, rv, at);
    } else {
        lemma_at(is, u - 2, g, u - 2);
    }
    assert forall|x: int| at <= x < at + super::super::btrecurse::ret_len(p, l, j) implies #[trigger] aflag_at(is, x) by {
        if x < at + 2 * vs.len() {
        } else {
        }
    }
}

/// A restore does not branch.
proof fn lemma_rrestore_plain(vs: Seq<int>, i: int)
    requires
        0 <= i <= vs.len(),
    ensures
        plain_code(super::super::btrecurse::restore_vars(vs, i)),
    decreases vs.len() - i,
{
    if i < vs.len() {
        lemma_rrestore_plain(vs, i + 1);
        let h = seq![
            Insn::FrLdr { t: 11, k: (4 + vs[i]) as u32 },
            Insn::StrBlk { t: 11, k: (super::super::btenc::V0 + vs[i]) as u32 },
        ];
        let r = super::super::btrecurse::restore_vars(vs, i + 1);
        assert(super::super::btrecurse::restore_vars(vs, i) == h + r);
        assert forall|j: int| 0 <= j < (h + r).len() implies !(#[trigger] (h + r)[j] is B) && !super::super::check::is_cond((h + r)[j]) by {
            if j >= 2 {
                assert((h + r)[j] == r[j - 2]);
            }
        }
    }
}

/// The returns from `cs[i..]` at `at`, each first word a [`lab`].
proof fn lemma_rrets(is: Seq<Insn>, p: Program<u8>, l: BtLay, cs: Seq<int>, i: int, at: int)
    requires
        bx(is),
        0 <= at,
        0 <= i <= cs.len(),
        at_code(is, at, super::super::btrecurse::rets_insns(p, l, cs, i, at)),
        forall|j: int| 0 <= j < cs.len() ==> lab(is, l.heads[#[trigger] cs[j] + 1]),
        at + super::super::btrecurse::rets_len(p, l, cs, i) <= is.len(),
    ensures
        aflags_in(is, at, at + super::super::btrecurse::rets_len(p, l, cs, i)),
        forall|j: int| i <= j < cs.len() ==> lab(is, #[trigger] super::super::btreccert::tree_to(p, l, cs, i, j, at)),
    decreases cs.len() - i,
{
    if i < cs.len() {
        let a = super::super::btrecurse::ret_insns(p, l, cs[i], at);
        let rl = super::super::btrecurse::ret_len(p, l, cs[i]);
        let b = super::super::btrecurse::rets_insns(p, l, cs, i + 1, at + rl);
        super::super::btrecurse::lemma_ret_len(p, l, cs[i], at);
        super::super::btrecurse::lemma_rets_len(p, l, cs, i + 1, at + rl);
        lemma_at_code_split(is, at, a, b);
        lemma_rret(is, p, l, cs[i], at);
        lemma_rrets_pos(p, l, cs, i + 1);
        lemma_rrets(is, p, l, cs, i + 1, at + rl);
        lemma_in_cat(is, at, at + rl, at + super::super::btrecurse::rets_len(p, l, cs, i));
        assert forall|j: int| i <= j < cs.len() implies lab(is, #[trigger] super::super::btreccert::tree_to(p, l, cs, i, j, at)) by {
            if j == i {
                assert(super::super::btreccert::tree_to(p, l, cs, i, j, at) == at);
            } else {
                assert(super::super::btreccert::tree_to(p, l, cs, i, j, at) == super::super::btreccert::tree_to(
                    p,
                    l,
                    cs,
                    i + 1,
                    j,
                    at + rl,
                ));
            }
        }
    }
}

/// The returns' words are not negative.
proof fn lemma_rrets_pos(p: Program<u8>, l: BtLay, cs: Seq<int>, i: int)
    requires
        0 <= i <= cs.len(),
    ensures
        super::super::btrecurse::rets_len(p, l, cs, i) >= 0,
    decreases cs.len() - i,
{
    if i < cs.len() {
        lemma_rrets_pos(p, l, cs, i + 1);
    }
}

/// The compare tree over `cs[i..]` at `at`: each `b.eq` after its
/// compare, to its call's return, a [`lab`].
proof fn lemma_rtree(is: Seq<Insn>, p: Program<u8>, l: BtLay, cs: Seq<int>, i: int, at: int, rj: int)
    requires
        bx(is),
        0 <= at,
        0 <= i <= cs.len(),
        at_code(is, at, super::super::btrecurse::tree_insns(p, l, cs, i, at, rj)),
        forall|j: int| i <= j < cs.len() ==> lab(is, #[trigger] super::super::btreccert::tree_to(p, l, cs, i, j, rj)),
    ensures
        aflags_in(is, at, at + 2 * (cs.len() - i)),
    decreases cs.len() - i,
{
    if i < cs.len() {
        let t = super::super::btrecurse::tree_insns(p, l, cs, i, at, rj);
        let h = seq![Insn::CmpImm { n: 9, imm: l.site[cs[i]] as u32 }, bc(at + 1, Cond::Eq, rj)];
        let rest = super::super::btrecurse::tree_insns(p, l, cs, i + 1, at + 2, rj + super::super::btrecurse::ret_len(p, l, cs[i]));
        assert(t == h + rest);
        lemma_at_code_split(is, at, h, rest);
        assert forall|j: int| i + 1 <= j < cs.len() implies lab(
            is,
            #[trigger] super::super::btreccert::tree_to(p, l, cs, i + 1, j, rj + super::super::btrecurse::ret_len(p, l, cs[i])),
        ) by {
            assert(super::super::btreccert::tree_to(p, l, cs, i + 1, j, rj + super::super::btrecurse::ret_len(p, l, cs[i]))
                == super::super::btreccert::tree_to(p, l, cs, i, j, rj));
        }
        lemma_rtree(is, p, l, cs, i + 1, at + 2, rj + super::super::btrecurse::ret_len(p, l, cs[i]));
        assert(super::super::btreccert::tree_to(p, l, cs, i, i, rj) == rj);
        assert forall|x: int| at <= x < at + 2 implies #[trigger] aflag_at(is, x) by {
            lemma_at(is, at, h, x);
        }
        lemma_in_cat(is, at, at + 2, at + 2 * (cs.len() - i));
    }
}

/// A recursion's template at `q` (BT-recurse), on to its end.
#[verifier::spinoff_prover]
proof fn lemma_rec(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        bctx(is, l),
        charges_ok(p, l),
        1 <= nv(l),
        0 <= k < p.insts@.len() == l.heads.len() == l.site.len() == l.ins.len() == l.dw.len(),
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] inst_ok(p, l, j),
        p.insts@[k] is Recurse || p.insts@[k] is GroupEnd,
        0 <= q,
        at_code(is, q, body_insns(p, l, k, q)),
        lab(is, q + body_insns(p, l, k, q).len()),
    ensures
        aflags_in(is, q, q + body_insns(p, l, k, q).len()),
        lab(is, q),
{
    if p.insts@[k] is Recurse {
        lemma_rec_call(is, p, l, k, q);
    } else {
        lemma_rec_labs(is, p, l, k);
        lemma_rec_end(is, p, l, k, q);
    }
}

/// The places a `GroupEnd`'s template branches to outside it: past each
/// call into its group and past itself, charged heads.
#[verifier::spinoff_prover]
proof fn lemma_rec_labs(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int)
    requires
        bctx(is, l),
        charges_ok(p, l),
        0 <= k < p.insts@.len() == l.heads.len(),
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] inst_ok(p, l, j),
        p.insts@[k] is GroupEnd,
    ensures
        forall|j: int|
            0 <= j < super::super::btrecurse::calls_into(p, p.insts@[k]->GroupEnd_group, 0).len() ==> lab(
                is,
                l.heads[#[trigger] super::super::btrecurse::calls_into(p, p.insts@[k]->GroupEnd_group, 0)[j] + 1],
            ),
        lab(is, l.heads[k + 1]),
{
    reveal(inst_ok);
    reveal(charges_ok);
    let group = p.insts@[k]->GroupEnd_group;
    let cs = super::super::btrecurse::calls_into(p, group, 0);
    super::super::btrecurse::lemma_calls_into(p, group, 0);
    assert(inst_ok(p, l, k));
    assert forall|j: int| 0 <= j < cs.len() implies lab(is, l.heads[#[trigger] cs[j] + 1]) by {
        assert(inst_ok(p, l, cs[j]));
        assert(cs[j] + 1 < p.insts@.len());
        if l.chg[cs[j] + 1] == 0 {
            assert(super::super::btsim::straight(p.insts@[(cs[j] + 1) - 1]));
            assert(p.insts@[(cs[j] + 1) - 1] == p.insts@[cs[j]]);
        }
    }
    assert(k + 1 < p.insts@.len());
    if l.chg[k + 1] == 0 {
        assert(super::super::btsim::straight(p.insts@[(k + 1) - 1]));
        assert(p.insts@[(k + 1) - 1] == p.insts@[k]);
    }
}

/// A call's template at `q` (BT-recurse): its charge's `b.lo`, its push,
/// its branch to the group, a charged head.
#[verifier::spinoff_prover]
proof fn lemma_rec_call(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        bctx(is, l),
        charges_ok(p, l),
        1 <= nv(l),
        0 <= k < p.insts@.len() == l.heads.len() == l.site.len() == l.ins.len() == l.dw.len(),
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] inst_ok(p, l, j),
        p.insts@[k] is Recurse,
        0 <= q,
        at_code(is, q, body_insns(p, l, k, q)),
    ensures
        aflags_in(is, q, q + body_insns(p, l, k, q).len()),
        lab(is, q),
{
    reveal(inst_ok);
    reveal(charges_ok);
    assert(inst_ok(p, l, k));
    let t = body_insns(p, l, k, q);
    match p.insts@[k] {
        Inst::Recurse { group, target, .. } => {
            assert(super::super::btsim::goes_to(p.insts@[k], k, target as int));
            assert(lab(is, l.heads[target as int]));
            // BT-link: the link's load before the push, its store after.
            let pu = push_insns(q + 3, l.site[k], l);
            lemma_push_len(q + 3, l.site[k], l);
            lemma_at_sub(is, q, t, 3, pu);
            lemma_push(is, q + 3, l.site[k], l);
            assert forall|x: int| q <= x < q + 3 implies #[trigger] aflag_at(is, x) by {
                lemma_at(is, q, t, x);
            }
            assert forall|x: int| q + 3 + push_len(l) <= x < q + t.len() implies #[trigger] aflag_at(is, x) by {
                lemma_at(is, q, t, x);
            }
            assert forall|x: int| q <= x < q + t.len() implies #[trigger] aflag_at(is, x) by {
                if q + 3 <= x < q + 3 + push_len(l) {
                    assert(aflags_in(is, q + 3, q + 3 + push_len(l)));
                }
            }
            lemma_at(is, q, t, q);
        },
        _ => {},
    }
}

/// A `GroupEnd`'s template at `q` (BT-recurse, BT-link S3), on to its
/// end: the link's loads' and the compares' `b.cond` each after its
/// compare, the returns' charges, to places that are [`lab`]s.
#[verifier::spinoff_prover]
proof fn lemma_rec_end(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        bx(is),
        1 <= nv(l),
        0 <= k < p.insts@.len() == l.heads.len(),
        p.insts@[k] is GroupEnd,
        0 <= q,
        at_code(is, q, body_insns(p, l, k, q)),
        forall|j: int|
            0 <= j < super::super::btrecurse::calls_into(p, p.insts@[k]->GroupEnd_group, 0).len() ==> lab(
                is,
                l.heads[#[trigger] super::super::btrecurse::calls_into(p, p.insts@[k]->GroupEnd_group, 0)[j] + 1],
            ),
        lab(is, l.heads[k + 1]),
    ensures
        aflags_in(is, q, q + body_insns(p, l, k, q).len()),
        lab(is, q),
{
    // BT-napl: no group end's template is `btnapl`'s.
    hide(super::super::btnapl::own_n);
    // The body is the recursion's template (BT-mark part 2: unfolding
    // `body_insns` here took this past half the default rlimit).
    hide(body_insns);
    lemma_body_rec(p, l, k, q);
    let t = body_insns(p, l, k, q);
    match p.insts@[k] {
        Inst::GroupEnd { group } => {
            let cs = super::super::btrecurse::calls_into(p, group, 0);
            let m = cs.len() as int;
            let nx = l.heads[k + 1];
            let r = super::super::btrecurse::end_r(q, m);
            let a = r + 1 + push_len(l);
            let t2 = a + 11;
            let r0 = super::super::btrecurse::end_r0(l, q, m);
            super::super::btrecurse::lemma_end_code(is, l, p, k, q, group);
            let e = q + t.len();
            super::super::btrecurse::lemma_rets_len(p, l, cs, 0, r0);
            lemma_rrets_pos(p, l, cs, 0);
            assert(e == r0 + super::super::btrecurse::rets_len(p, l, cs, 0));
            // The link's load and the first compare, to the return's path.
            lemma_rlink(is, l, q, nx);
            lemma_rec_end_head(is, l, l.site[k], r);
            lemma_ctree_flags(is, l, cs, 0, q + 11, r);
            lemma_at(is, q + 11 + 2 * m, seq![b_to(q + 11 + 2 * m, nx)], q + 11 + 2 * m);
            assert(aflag_at(is, q + 11 + 2 * m));
            assert(aflags_in(is, q + 11 + 2 * m, r));
            lemma_in_cat(is, q, q + 11, q + 11 + 2 * m);
            lemma_in_cat(is, q, q + 11 + 2 * m, r);
            lemma_in_cat(is, q, r, a);
            // The return's path past its mark.
            lemma_rec_end_tail(is, p, l, cs, a);
            lemma_in_cat(is, q, a, e);
        },
        _ => {},
    }
}

/// [`lemma_rec_end`]'s return's mark at `q` (BT-link S2): the link's
/// load, then the mark's push.
proof fn lemma_rec_end_head(is: Seq<Insn>, l: BtLay, s: int, q: int)
    requires
        bx(is),
        1 <= nv(l),
        0 <= q,
        at_code(is, q, seq![Insn::LdrBlk { t: 14, k: super::super::btsim::blink(l) as u32 }]),
        at_code(is, q + 1, push_insns(q + 1, s, l)),
    ensures
        aflags_in(is, q, q + 1 + push_len(l)),
        lab(is, q),
{
    let ld = seq![Insn::LdrBlk { t: 14, k: super::super::btsim::blink(l) as u32 }];
    lemma_at(is, q, ld, q);
    assert(aflag_at(is, q));
    assert(aflags_in(is, q, q + 1));
    assert(land(is[q]));
    lemma_push_len(q + 1, s, l);
    lemma_push(is, q + 1, s, l);
    lemma_in_cat(is, q, q + 1, q + 1 + push_len(l));
}

/// A `GroupEnd`'s body is the recursion's template.
proof fn lemma_body_rec(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is GroupEnd,
    ensures
        body_insns(p, l, k, q) == super::super::btrecurse::rec_insns(p, l, k, q),
{
}

/// [`lemma_rec_end`] from the second link's load at `a` on: the load, the
/// compare tree, its `b` to the bail exit, and the returns, to the end.
#[verifier::spinoff_prover]
proof fn lemma_rec_end_tail(is: Seq<Insn>, p: Program<u8>, l: BtLay, cs: Seq<int>, a: int)
    requires
        bx(is),
        0 <= a,
        at_code(is, a, super::super::btrecurse::link_insns(a, l, bail_pc())),
        at_code(is, a + 11, super::super::btrecurse::tree_insns(p, l, cs, 0, a + 11, a + 12 + 2 * cs.len())),
        at_code(is, a + 11 + 2 * cs.len(), seq![b_to(a + 11 + 2 * cs.len(), bail_pc())]),
        at_code(is, a + 12 + 2 * cs.len(), super::super::btrecurse::rets_insns(p, l, cs, 0, a + 12 + 2 * cs.len())),
        a + 12 + 2 * cs.len() + super::super::btrecurse::rets_len(p, l, cs, 0) <= is.len(),
        forall|j: int| 0 <= j < cs.len() ==> lab(is, l.heads[#[trigger] cs[j] + 1]),
    ensures
        aflags_in(is, a, a + 12 + 2 * cs.len() + super::super::btrecurse::rets_len(p, l, cs, 0)),
{
    let m = cs.len() as int;
    let t2 = a + 11;
    let r0 = t2 + 2 * m + 1;
    let e = r0 + super::super::btrecurse::rets_len(p, l, cs, 0);
    lemma_rrets_pos(p, l, cs, 0);
    lemma_rrets(is, p, l, cs, 0, r0);
    lemma_rlink(is, l, a, bail_pc());
    lemma_rtree(is, p, l, cs, 0, t2, r0);
    lemma_at(is, t2 + 2 * m, seq![b_to(t2 + 2 * m, bail_pc())], t2 + 2 * m);
    assert(aflag_at(is, t2 + 2 * m));
    assert(aflags_in(is, t2 + 2 * m, r0));
    lemma_in_cat(is, a, t2, t2 + 2 * m);
    lemma_in_cat(is, a, t2 + 2 * m, r0);
    lemma_in_cat(is, a, r0, e);
}

} // verus!
