//! BT-R-rep-utf (#1783 part 2, verus/theorems/JIT-NL-rep-utf.md): a UTF
//! `\R` template under `PCRE2_BSR_UNICODE` with no cursor, for the body
//! of a `RepeatOne` over `\R` in UTF mode (under `PCRE2_BSR_ANYCRLF` the
//! body is `btnlrep`'s one-unit loops, [`nlrepv_insns`]).
//!
//! `btnlu::nlu_insns` reads the units after the position through x15,
//! which `btnlrep::nlr_loop` holds the count in, and the operand table has
//! no other count register its loop forms take. This template
//! ([`nlu2_insns`]) writes only the position, x9 and (on a near miss) w8:
//! it moves the position on one unit at a time, each load after `cmp x2,
//! x1; b.hs`, and on a near miss after the lead (C2 or E2) moves it back.
//! After E2 80 it moves back twice; the second move is certified by `cmp
//! x2, x14; b.ls fail` (x14, the repeat's floor in its second loop, is at
//! or below the position; in its first loop the miss goes to the
//! backtrack routine, which reads no position).
//!
//! A move back must be paid for (JS2, `btcheck::ok_bt`'s `sub x2`), and
//! inside a loop of the run the facts are `btcert::lp`'s, which do not
//! have `paid`. So each back-out charges one call first (`subs w8, w8,
//! #1; b.lo bail`), which gives `paid` (`btcheck::t_cond`'s `s8` rule):
//! a charge per near miss (C2 not followed by 85, E2 not followed by 80
//! A8 or 80 A9), not per `\R` or per unit; a newline stepped leaves x8
//! unchanged, and the run's count is x15's. A charge only
//! lowers w8, so the relation's `w32(x8) <= f` holds after it, and a
//! failed one is the bail exit. The back-outs come last but for the
//! one-unit newlines' step, so every branch to them is forward (a back
//! edge needs the position moved on or the credit fallen, and its head
//! neither).
//!
//! JS3' ([`lemma_nlu2_run`]): the template ends where `btnlu::nlu_at`
//! says, which is `nl_end(s, true, Unicode, pos)` on any subject
//! (`btnlu::lemma_nlu_bridge`), else at `fail` (or the bail exit, on a
//! near miss with no call left), with the position kept where x14 is at
//! or below it. JS1 and JS2 inside a loop: [`lemma_nlu2_cert`]; JS7:
//! [`lemma_nlu2_lowered`]; the flags rule: [`lemma_nlu2_flags`]; the
//! builder: [`nlu2_b`].

use vstd::prelude::*;

use super::btvalidate::{BtLayout, b_to_x, bc_x};
use super::check::Cond;
use super::op::{Op, Ops};

#[cfg(verus_keep_ghost)]
use super::btcert::{at_f, fcf, fu, fx2f, hd, lctx, lemma_at_f_split, lemma_br, lok, lp, ut_out};
#[cfg(verus_keep_ghost)]
use super::btcheck::{Facts, Shape, giveback2};
#[cfg(verus_keep_ghost)]
use super::btnl::{lemma_cmpb, nl_lt};
#[cfg(verus_keep_ghost)]
use super::btnlu::{lemma_nlu_bridge, nlu_at};
#[cfg(verus_keep_ghost)]
use super::btrep::{lemma_s_addreg, lemma_s_cbx, lemma_s_mov, lemma_s_subimm, lemma_s_subx2};
#[cfg(verus_keep_ghost)]
use super::btrun::{
    lemma_at, lemma_charge, lemma_s_add2, lemma_s_b, lemma_s_bc, lemma_s_cmp21, lemma_s_cmpreg,
    lemma_s_ldr, lemma_s_unit, lemma_then, place, regs_ok,
};
#[cfg(verus_keep_ghost)]
use super::btsim::{
    BMem, Bm, BtLay, b_to, bail_pc, bc, cbx, chg_insns, exec_b, nsites, nv, push_insns, push_len,
};
#[cfg(verus_keep_ghost)]
use super::check::{Insn, w32};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
#[cfg(verus_keep_ghost)]
use crate::vm::nlrep::take_nl;
#[cfg(verus_keep_ghost)]
use crate::vm::prog::{Bsr, Inst, Program, RepeatMode};

verus! {

// ---- The template ----

/// The template's words.
pub(crate) open spec fn nlu2_len() -> int {
    58
}

/// The head at `q`, fifteen words: to `fail` at the window's end; the
/// unit; a CR to `q + 39`, an LF, VT or FF to `q + 57`, 0xC2 to the NEL's
/// test at `q + 31`, anything but 0xE2 to `fail`.
pub(crate) open spec fn nlu2_hd(q: int, fail: int) -> Seq<Insn> {
    seq![
        Insn::CmpX2X1,
        bc(q + 1, Cond::Hs, fail),
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::CmpImm { n: 9, imm: 0x0d },
        bc(q + 4, Cond::Eq, q + 39),
        Insn::CmpImm { n: 9, imm: 0x0a },
        bc(q + 6, Cond::Eq, q + 57),
        Insn::CmpImm { n: 9, imm: 0x0b },
        bc(q + 8, Cond::Eq, q + 57),
        Insn::CmpImm { n: 9, imm: 0x0c },
        bc(q + 10, Cond::Eq, q + 57),
        Insn::CmpImm { n: 9, imm: 0xc2 },
        bc(q + 12, Cond::Eq, q + 31),
        Insn::CmpImm { n: 9, imm: 0xe2 },
        bc(q + 14, Cond::Ne, fail),
    ]
}

/// The E2's test at `q + 15`, sixteen words: past the E2, an 0x80 inside
/// the window (else one back, `q + 53`), past it, an 0xA8 or 0xA9 inside
/// the window (else two back, `q + 47`), past it and on to the end.
pub(crate) open spec fn nlu2_e2(q: int) -> Seq<Insn> {
    let a = q + 15;
    seq![
        Insn::AddX2,
        Insn::CmpX2X1,
        bc(a + 2, Cond::Hs, q + 53),
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::CmpImm { n: 9, imm: 0x80 },
        bc(a + 5, Cond::Ne, q + 53),
        Insn::AddX2,
        Insn::CmpX2X1,
        bc(a + 8, Cond::Hs, q + 47),
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::CmpImm { n: 9, imm: 0xa8 },
        bc(a + 11, Cond::Eq, a + 14),
        Insn::CmpImm { n: 9, imm: 0xa9 },
        bc(a + 13, Cond::Ne, q + 47),
        Insn::AddX2,
        b_to(a + 15, q + 58),
    ]
}

/// A step past a lead at `a`, eight words: past the lead, the unit `u`
/// inside the window (else to `m`), past it and on to `e`
/// ([`nlu2_nel`], [`nlu2_cr`]).
pub(crate) open spec fn nlu2_step(a: int, u: u32, m: int, e: int) -> Seq<Insn> {
    seq![
        Insn::AddX2,
        Insn::CmpX2X1,
        bc(a + 2, Cond::Hs, m),
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::CmpImm { n: 9, imm: u },
        bc(a + 5, Cond::Ne, m),
        Insn::AddX2,
        b_to(a + 7, e),
    ]
}

/// The NEL's test at `q + 31`: past the C2, an 0x85 inside the window
/// (else one back at `q + 53`), past it and on to the end.
pub(crate) open spec fn nlu2_nel(q: int) -> Seq<Insn> {
    nlu2_step(q + 31, 0x85, q + 53, q + 58)
}

/// The CR at `q + 39`: past it, and past an LF after it inside the
/// window; on to the end.
pub(crate) open spec fn nlu2_cr(q: int) -> Seq<Insn> {
    nlu2_step(q + 39, 0x0a, q + 58, q + 58)
}

/// Two back at `q + 47` past its charge (`q + 49`), four words: one unit
/// back, the second above x14, then on at the one-back's move (`q + 55`).
pub(crate) open spec fn nlu2_b2(q: int, fail: int) -> Seq<Insn> {
    seq![Insn::SubX2 { t: 2 }, Insn::CmpReg { n: 2, m: 14 }, bc(q + 51, Cond::Ls, fail), b_to(q + 52, q + 55)]
}

/// One back past its charge (`q + 55`), two words: one unit back, to
/// `fail`.
pub(crate) open spec fn nlu2_b1(q: int, fail: int) -> Seq<Insn> {
    seq![Insn::SubX2 { t: 2 }, b_to(q + 56, fail)]
}

/// The near misses at `q + 47`, ten words: two back (a charge, then
/// [`nlu2_b2`]), and from `q + 53` one back (a charge, then
/// [`nlu2_b1`]); each move back paid for by its charge.
pub(crate) open spec fn nlu2_back(q: int, fail: int) -> Seq<Insn> {
    chg_insns(q + 47, 1) + nlu2_b2(q, fail) + chg_insns(q + 53, 1) + nlu2_b1(q, fail)
}

/// The template at `q`, to `fail` where no `\R` starts.
#[verifier::opaque]
pub(crate) open spec fn nlu2_insns(q: int, fail: int) -> Seq<Insn> {
    nlu2_hd(q, fail) + nlu2_e2(q) + nlu2_nel(q) + nlu2_cr(q) + nlu2_back(q, fail) + seq![Insn::AddX2]
}

/// [`nlu2_insns`]' parts, where they are, and its length.
pub(crate) proof fn lemma_nlu2_parts(is: Seq<Insn>, q: int, fail: int)
    requires
        at_code(is, q, nlu2_insns(q, fail)),
    ensures
        nlu2_insns(q, fail).len() == nlu2_len(),
        at_code(is, q, nlu2_hd(q, fail)),
        at_code(is, q + 15, nlu2_e2(q)),
        at_code(is, q + 31, nlu2_nel(q)),
        at_code(is, q + 39, nlu2_cr(q)),
        at_code(is, q + 47, nlu2_back(q, fail)),
        at_code(is, q + 47, chg_insns(q + 47, 1)),
        at_code(is, q + 49, nlu2_b2(q, fail)),
        at_code(is, q + 53, chg_insns(q + 53, 1)),
        at_code(is, q + 55, nlu2_b1(q, fail)),
        is[q + 57] == Insn::AddX2,
        0 <= q + 57 < is.len(),
{
    reveal(nlu2_insns);
    let h = nlu2_hd(q, fail);
    let e = nlu2_e2(q);
    let n = nlu2_nel(q);
    let r = nlu2_cr(q);
    let c2 = chg_insns(q + 47, 1);
    let b2 = nlu2_b2(q, fail);
    let c1 = chg_insns(q + 53, 1);
    let b1 = nlu2_b1(q, fail);
    let b = nlu2_back(q, fail);
    let o = seq![Insn::AddX2];
    lemma_at_code_split(is, q, h + e + n + r + b, o);
    lemma_at_code_split(is, q, h + e + n + r, b);
    lemma_at_code_split(is, q, h + e + n, r);
    lemma_at_code_split(is, q, h + e, n);
    lemma_at_code_split(is, q, h, e);
    lemma_at_code_split(is, q + 47, c2 + b2 + c1, b1);
    lemma_at_code_split(is, q + 47, c2 + b2, c1);
    lemma_at_code_split(is, q + 47, c2, b2);
    lemma_at(is, q + 57, o, 0);
}

// ---- JS3': the parts' runs ----

/// `d` writes only the position, x9 and w8 of `c`'s registers.
pub(crate) open spec fn kept298(d: Bm, c: Bm) -> bool {
    &&& regs_ok(d.m)
    &&& forall|r: int| 0 <= r < 32 && r != 2 && r != 9 && r != 8 ==> #[trigger] d.m.x[r] == c.m.x[r]
    &&& d.blk == c.blk
    &&& d.fr == c.fr
}

/// w8 of `d` is `c`'s, or one call fewer of `c`'s count.
pub(crate) open spec fn x8_le(d: Bm, c: Bm) -> bool {
    d.m.x[8] == c.m.x[8] || (w32(c.m.x[8]) >= 1 && d.m.x[8] == w32(c.m.x[8]) - 1)
}

/// [`x8_le`] says the count does not grow.
pub(crate) proof fn lemma_x8_le(d: Bm, c: Bm)
    requires
        x8_le(d, c),
    ensures
        w32(d.m.x[8]) <= w32(c.m.x[8]),
{
    if d.m.x[8] != c.m.x[8] {
        assert(0 <= w32(c.m.x[8]) < 0x1_0000_0000) by {
            vstd::arithmetic::div_mod::lemma_mod_bound(c.m.x[8] as int, 0x1_0000_0000);
        }
        vstd::arithmetic::div_mod::lemma_small_mod(d.m.x[8] as nat, 0x1_0000_0000nat);
    }
}

/// Where the head at `q` goes for the unit `u`.
pub(crate) open spec fn nlu2_way(u: u8, q: int, fail: int) -> int {
    if u == 0x0d {
        q + 39
    } else if u == 0x0a || u == 0x0b || u == 0x0c {
        q + 57
    } else if u == 0xc2 {
        q + 31
    } else if u == 0xe2 {
        q + 15
    } else {
        fail
    }
}

/// The head at `q` ([`nlu2_hd`]): to `fail` at the window's end, else to
/// [`nlu2_way`] of the unit, the position kept.
proof fn lemma_nlu2_hd_run(is: Seq<Insn>, c: Bm, mem: BMem, q: int, fail: int) -> (r: (nat, Bm))
    requires
        at_code(is, q, nlu2_hd(q, fail)),
        c.m.pc == q,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] <= c.m.x[1],
        0 <= q,
        place(q + 58),
        place(fail),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        super::btrun::kept29(r.1, c),
        r.1.m.x[2] == c.m.x[2],
        r.1.m.pc == if c.m.x[2] >= mem.subj.len() {
            fail
        } else {
            nlu2_way(mem.subj[c.m.x[2]], q, fail)
        },
{
    let h = nlu2_hd(q, fail);
    let s = mem.subj;
    let x2 = c.m.x[2];
    lemma_at(is, q, h, 0);
    lemma_s_cmp21(is, c, mem);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_at(is, q, h, 1);
    lemma_s_bc(is, c1, mem, Cond::Hs, fail);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    if x2 >= s.len() {
        return (2, c2);
    }
    lemma_at(is, q, h, 2);
    lemma_s_unit(is, c2, mem);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    let u = s[x2];
    lemma_at(is, q, h, 3);
    lemma_at(is, q, h, 4);
    let c5 = lemma_cmpb(is, c3, mem, 0x0d, Cond::Eq, q + 39);
    lemma_then(is, c, c3, c5, mem, 3, 2);
    if u == 0x0d {
        return (5, c5);
    }
    lemma_at(is, q, h, 5);
    lemma_at(is, q, h, 6);
    let c7 = lemma_cmpb(is, c5, mem, 0x0a, Cond::Eq, q + 57);
    lemma_then(is, c, c5, c7, mem, 5, 2);
    if u == 0x0a {
        return (7, c7);
    }
    lemma_at(is, q, h, 7);
    lemma_at(is, q, h, 8);
    let c9 = lemma_cmpb(is, c7, mem, 0x0b, Cond::Eq, q + 57);
    lemma_then(is, c, c7, c9, mem, 7, 2);
    if u == 0x0b {
        return (9, c9);
    }
    lemma_at(is, q, h, 9);
    lemma_at(is, q, h, 10);
    let c11 = lemma_cmpb(is, c9, mem, 0x0c, Cond::Eq, q + 57);
    lemma_then(is, c, c9, c11, mem, 9, 2);
    if u == 0x0c {
        return (11, c11);
    }
    lemma_at(is, q, h, 11);
    lemma_at(is, q, h, 12);
    let c13 = lemma_cmpb(is, c11, mem, 0xc2, Cond::Eq, q + 31);
    lemma_then(is, c, c11, c13, mem, 11, 2);
    if u == 0xc2 {
        return (13, c13);
    }
    lemma_at(is, q, h, 13);
    lemma_at(is, q, h, 14);
    let c15 = lemma_cmpb(is, c13, mem, 0xe2, Cond::Ne, fail);
    lemma_then(is, c, c13, c15, mem, 13, 2);
    (15, c15)
}

/// The E2's test at `q + 15` from the E2 at `pos`: on to the end past
/// E2 80 A8 or A9; two back's entry (`q + 47`) at `pos + 2` past E2 80;
/// else one back's (`q + 53`) at `pos + 1`.
proof fn lemma_nlu2_e2_run(is: Seq<Insn>, c: Bm, mem: BMem, q: int) -> (r: (nat, Bm))
    requires
        at_code(is, q + 15, nlu2_e2(q)),
        c.m.pc == q + 15,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] < c.m.x[1],
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= q,
        place(q + 58),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        super::btrun::kept29(r.1, c),
        ({
            let s = mem.subj;
            let pos = c.m.x[2];
            let m1 = pos + 1 < s.len() && s[pos + 1] == 0x80;
            let m2 = m1 && pos + 2 < s.len() && (s[pos + 2] == 0xa8 || s[pos + 2] == 0xa9);
            if m2 {
                r.1.m.pc == q + 58 && r.1.m.x[2] == pos + 3
            } else if m1 {
                r.1.m.pc == q + 47 && r.1.m.x[2] == pos + 2
            } else {
                r.1.m.pc == q + 53 && r.1.m.x[2] == pos + 1
            }
        }),
{
    let a = q + 15;
    let h = nlu2_e2(q);
    let s = mem.subj;
    let x2 = c.m.x[2];
    lemma_at(is, a, h, 0);
    lemma_s_add2(is, c, mem);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_at(is, a, h, 1);
    lemma_s_cmp21(is, c1, mem);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_at(is, a, h, 2);
    lemma_s_bc(is, c2, mem, Cond::Hs, q + 53);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    if x2 + 1 >= s.len() {
        return (3, c3);
    }
    lemma_at(is, a, h, 3);
    lemma_s_unit(is, c3, mem);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    lemma_at(is, a, h, 4);
    lemma_at(is, a, h, 5);
    let c6 = lemma_cmpb(is, c4, mem, 0x80, Cond::Ne, q + 53);
    lemma_then(is, c, c4, c6, mem, 4, 2);
    if s[x2 + 1] != 0x80 {
        return (6, c6);
    }
    lemma_at(is, a, h, 6);
    lemma_s_add2(is, c6, mem);
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_then(is, c, c6, c7, mem, 6, 1);
    lemma_at(is, a, h, 7);
    lemma_s_cmp21(is, c7, mem);
    let c8 = exec_b(is, c7, mem, 1)->0;
    lemma_then(is, c, c7, c8, mem, 7, 1);
    lemma_at(is, a, h, 8);
    lemma_s_bc(is, c8, mem, Cond::Hs, q + 47);
    let c9 = exec_b(is, c8, mem, 1)->0;
    lemma_then(is, c, c8, c9, mem, 8, 1);
    if x2 + 2 >= s.len() {
        return (9, c9);
    }
    lemma_at(is, a, h, 9);
    lemma_s_unit(is, c9, mem);
    let c10 = exec_b(is, c9, mem, 1)->0;
    lemma_then(is, c, c9, c10, mem, 9, 1);
    lemma_at(is, a, h, 10);
    lemma_at(is, a, h, 11);
    let c12 = lemma_cmpb(is, c10, mem, 0xa8, Cond::Eq, a + 14);
    lemma_then(is, c, c10, c12, mem, 10, 2);
    let (j, c14) = if s[x2 + 2] == 0xa8 {
        (12nat, c12)
    } else {
        lemma_at(is, a, h, 12);
        lemma_at(is, a, h, 13);
        let c14 = lemma_cmpb(is, c12, mem, 0xa9, Cond::Ne, q + 47);
        lemma_then(is, c, c12, c14, mem, 12, 2);
        if s[x2 + 2] != 0xa9 {
            return (14, c14);
        }
        (14nat, c14)
    };
    assert(c14.m.pc == a + 14 && c14.m.x[2] == x2 + 2);
    lemma_at(is, a, h, 14);
    lemma_s_add2(is, c14, mem);
    let c15 = exec_b(is, c14, mem, 1)->0;
    lemma_then(is, c, c14, c15, mem, j, 1);
    lemma_at(is, a, h, 15);
    lemma_s_b(is, c15, mem, q + 58);
    let c16 = exec_b(is, c15, mem, 1)->0;
    lemma_then(is, c, c15, c16, mem, j + 1, 1);
    ((j + 2) as nat, c16)
}

/// One back's move at `q + 55` ([`nlu2_b1`]) from `x2 >= 1`: the position
/// one unit back, to `fail`.
proof fn lemma_nlu2_b1_run(is: Seq<Insn>, c: Bm, mem: BMem, q: int, fail: int) -> (r: (nat, Bm))
    requires
        at_code(is, q + 55, nlu2_b1(q, fail)),
        c.m.pc == q + 55,
        regs_ok(c.m),
        1 <= c.m.x[2],
        0 <= q,
        place(q + 57),
        place(fail),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        super::btrun::kept29(r.1, c),
        r.1.m.pc == fail,
        r.1.m.x[2] == c.m.x[2] - 1,
{
    let h = nlu2_b1(q, fail);
    lemma_at(is, q + 55, h, 0);
    lemma_s_subx2(is, c, mem);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_at(is, q + 55, h, 1);
    lemma_s_b(is, c1, mem, fail);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    (2, c2)
}

/// One back at `q + 53` from `x2 >= 1`: its charge, then the position one
/// unit back to `fail`; or the bail exit, with no call left.
proof fn lemma_nlu2_back1_run(is: Seq<Insn>, c: Bm, mem: BMem, q: int, fail: int) -> (r: (nat, Bm))
    requires
        at_code(is, q + 53, chg_insns(q + 53, 1)),
        at_code(is, q + 55, nlu2_b1(q, fail)),
        c.m.pc == q + 53,
        regs_ok(c.m),
        1 <= c.m.x[2],
        0 <= q,
        place(q + 57),
        place(fail),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept298(r.1, c),
        r.1.m.pc != bail_pc() ==> x8_le(r.1, c),
        r.1.m.x[2] <= c.m.x[2],
        r.1.m.pc == bail_pc() || (r.1.m.pc == fail && r.1.m.x[2] == c.m.x[2] - 1),
{
    let (j0, c1) = lemma_charge(is, c, mem, q + 53, 1);
    if c1.m.pc == bail_pc() {
        return (j0, c1);
    }
    let (j1, c2) = lemma_nlu2_b1_run(is, c1, mem, q, fail);
    lemma_then(is, c, c1, c2, mem, j0, j1);
    ((j0 + j1) as nat, c2)
}

/// Two back at `q + 47` from `x2 >= 2`: its charge, then to `fail` with
/// the position two units back where x14 is at or below that, else one;
/// or the bail exit, with no call left.
proof fn lemma_nlu2_back2_run(is: Seq<Insn>, c: Bm, mem: BMem, q: int, fail: int) -> (r: (nat, Bm))
    requires
        at_code(is, q + 47, chg_insns(q + 47, 1)),
        at_code(is, q + 49, nlu2_b2(q, fail)),
        at_code(is, q + 55, nlu2_b1(q, fail)),
        c.m.pc == q + 47,
        regs_ok(c.m),
        2 <= c.m.x[2],
        0 <= q,
        place(q + 57),
        place(fail),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept298(r.1, c),
        r.1.m.pc != bail_pc() ==> x8_le(r.1, c),
        r.1.m.x[2] <= c.m.x[2],
        r.1.m.pc == bail_pc() || (r.1.m.pc == fail && (c.m.x[14] <= c.m.x[2] - 2 ==> r.1.m.x[2] == c.m.x[2] - 2)
            && c.m.x[2] - 2 <= r.1.m.x[2] <= c.m.x[2] - 1),
{
    let (j0, c0) = lemma_charge(is, c, mem, q + 47, 1);
    if c0.m.pc == bail_pc() {
        return (j0, c0);
    }
    let h = nlu2_b2(q, fail);
    lemma_at(is, q + 49, h, 0);
    lemma_s_subx2(is, c0, mem);
    let c1 = exec_b(is, c0, mem, 1)->0;
    lemma_then(is, c, c0, c1, mem, j0, 1);
    lemma_at(is, q + 49, h, 1);
    lemma_s_cmpreg(is, c1, mem, 2, 14);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, j0 + 1, 1);
    lemma_at(is, q + 49, h, 2);
    lemma_s_bc(is, c2, mem, Cond::Ls, fail);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, j0 + 2, 1);
    if c.m.x[2] - 1 <= c.m.x[14] {
        return ((j0 + 3) as nat, c3);
    }
    lemma_at(is, q + 49, h, 3);
    lemma_s_b(is, c3, mem, q + 55);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, j0 + 3, 1);
    let (j, d) = lemma_nlu2_b1_run(is, c4, mem, q, fail);
    lemma_then(is, c, c4, d, mem, (j0 + 4) as nat, j);
    ((j0 + 4 + j) as nat, d)
}

/// A step past a lead at `a` ([`nlu2_step`]) from the lead at `pos`: on to
/// `e` past the unit `u` after it inside the window, else to `m` at
/// `pos + 1`.
proof fn lemma_nlu2_step_run(is: Seq<Insn>, c: Bm, mem: BMem, a: int, u: u32, m: int, e: int) -> (r: (nat, Bm))
    requires
        at_code(is, a, nlu2_step(a, u, m, e)),
        c.m.pc == a,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] < c.m.x[1],
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= a,
        u < 0x100,
        place(a + 8),
        place(m),
        place(e),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        super::btrun::kept29(r.1, c),
        ({
            let s = mem.subj;
            let pos = c.m.x[2];
            if pos + 1 < s.len() && s[pos + 1] as int == u as int {
                r.1.m.pc == e && r.1.m.x[2] == pos + 2
            } else {
                r.1.m.pc == m && r.1.m.x[2] == pos + 1
            }
        }),
{
    let h = nlu2_step(a, u, m, e);
    let s = mem.subj;
    let x2 = c.m.x[2];
    lemma_at(is, a, h, 0);
    lemma_s_add2(is, c, mem);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_at(is, a, h, 1);
    lemma_s_cmp21(is, c1, mem);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_at(is, a, h, 2);
    lemma_s_bc(is, c2, mem, Cond::Hs, m);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    if x2 + 1 >= s.len() {
        return (3, c3);
    }
    lemma_at(is, a, h, 3);
    lemma_s_unit(is, c3, mem);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    lemma_at(is, a, h, 4);
    lemma_at(is, a, h, 5);
    let c6 = lemma_cmpb(is, c4, mem, u, Cond::Ne, m);
    lemma_then(is, c, c4, c6, mem, 4, 2);
    if s[x2 + 1] as int != u as int {
        return (6, c6);
    }
    lemma_at(is, a, h, 6);
    lemma_s_add2(is, c6, mem);
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_then(is, c, c6, c7, mem, 6, 1);
    lemma_at(is, a, h, 7);
    lemma_s_b(is, c7, mem, e);
    let c8 = exec_b(is, c7, mem, 1)->0;
    lemma_then(is, c, c7, c8, mem, 7, 1);
    (8, c8)
}

// ---- JS3': the template's run ----

/// The template's run from `q` ([`nlu2_insns`]): to its end at
/// [`nlu_at`]'s end where a `\R` starts at the position, else to `fail`,
/// the position kept where x14 is at or below it, or (on a near miss
/// with no call left) the bail exit; it writes only the position, x9, w8
/// (one call fewer, on a near miss) and the flags.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_nlu2_run(is: Seq<Insn>, c: Bm, mem: BMem, q: int, fail: int) -> (r: (nat, Bm))
    requires
        at_code(is, q, nlu2_insns(q, fail)),
        c.m.pc == q,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] <= c.m.x[1],
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= q,
        place(q + 58),
        place(fail),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept298(r.1, c),
        r.1.m.pc != bail_pc() ==> x8_le(r.1, c),
        r.1.m.x[2] <= c.m.x[1],
        r.1.m.pc == bail_pc() || r.1.m.pc == match nlu_at(mem.subj, c.m.x[2]) {
            Some(_) => q + 58,
            None => fail,
        },
        r.1.m.pc == bail_pc() ==> nlu_at(mem.subj, c.m.x[2]) is None,
        nlu_at(mem.subj, c.m.x[2]) matches Some(e) ==> r.1.m.x[2] == e && r.1.m.x[8] == c.m.x[8],
        nlu_at(mem.subj, c.m.x[2]) is None && r.1.m.pc != bail_pc() && c.m.x[14] <= c.m.x[2] ==> r.1.m.x[2] == c.m.x[2],
{
    lemma_nlu2_parts(is, q, fail);
    let s = mem.subj;
    let x2 = c.m.x[2];
    let (j1, c1) = lemma_nlu2_hd_run(is, c, mem, q, fail);
    if x2 >= s.len() {
        return (j1, c1);
    }
    let u = s[x2];
    if u == 0x0d {
        let (j2, c2) = lemma_nlu2_step_run(is, c1, mem, q + 39, 0x0a, q + 58, q + 58);
        lemma_then(is, c, c1, c2, mem, j1, j2);
        return ((j1 + j2) as nat, c2);
    }
    if u == 0x0a || u == 0x0b || u == 0x0c {
        lemma_s_add2(is, c1, mem);
        let c2 = exec_b(is, c1, mem, 1)->0;
        lemma_then(is, c, c1, c2, mem, j1, 1);
        return ((j1 + 1) as nat, c2);
    }
    if u == 0xc2 {
        let (j2, c2) = lemma_nlu2_step_run(is, c1, mem, q + 31, 0x85, q + 53, q + 58);
        lemma_then(is, c, c1, c2, mem, j1, j2);
        if c2.m.pc == q + 58 {
            return ((j1 + j2) as nat, c2);
        }
        let (j3, c3) = lemma_nlu2_back1_run(is, c2, mem, q, fail);
        lemma_then(is, c, c2, c3, mem, (j1 + j2) as nat, j3);
        return ((j1 + j2 + j3) as nat, c3);
    }
    if u != 0xe2 {
        return (j1, c1);
    }
    let (j2, c2) = lemma_nlu2_e2_run(is, c1, mem, q);
    lemma_then(is, c, c1, c2, mem, j1, j2);
    if c2.m.pc == q + 58 {
        return ((j1 + j2) as nat, c2);
    }
    if c2.m.pc == q + 53 {
        let (j3, c3) = lemma_nlu2_back1_run(is, c2, mem, q, fail);
        lemma_then(is, c, c2, c3, mem, (j1 + j2) as nat, j3);
        return ((j1 + j2 + j3) as nat, c3);
    }
    let (j3, c3) = lemma_nlu2_back2_run(is, c2, mem, q, fail);
    lemma_then(is, c, c2, c3, mem, (j1 + j2) as nat, j3);
    ((j1 + j2 + j3) as nat, c3)
}

// ---- JS1 and JS2: the facts inside a loop ----

/// The facts past a unit's step from a loop head's [`lp`]: the unit in
/// w9, the position moved on.
pub(crate) open spec fn n2g() -> Facts {
    Facts { b9: true, ..ut_out(lp()) }
}

/// The facts past a back-out's charge: the credit fallen.
pub(crate) open spec fn n2p() -> Facts {
    Facts { paid: true, ..n2g() }
}

/// The facts at the one-back's move, where two back joins it: the credit
/// fallen and the position above zero.
pub(crate) open spec fn n2k() -> Facts {
    Facts { paid: true, nz: true, b9: true, ..lp() }
}

/// The head's facts ([`nlu2_hd`]) from [`lp`].
pub(crate) open spec fn nlu2_hd_f() -> Seq<Facts> {
    let s = lp();
    let u = fu(s);
    seq![s, fcf(s), nl_lt(s), u, u, u, u, u, u, u, u, u, u, u, u]
}

/// The E2's test's facts ([`nlu2_e2`]).
pub(crate) open spec fn nlu2_e2_f() -> Seq<Facts> {
    let s = lp();
    let g = n2g();
    seq![fu(s), g, fcf(g), nl_lt(g), fu(g), fu(g), fu(g), g, fcf(g), nl_lt(g), fu(g), fu(g), fu(g), fu(g), fu(g), g]
}

/// A step past a lead's facts ([`nlu2_step`]).
pub(crate) open spec fn nlu2_step_f() -> Seq<Facts> {
    let s = lp();
    let g = n2g();
    seq![fu(s), g, fcf(g), nl_lt(g), fu(g), fu(g), fu(g), g]
}

/// The near misses' facts ([`nlu2_back`]).
pub(crate) open spec fn nlu2_back_f() -> Seq<Facts> {
    let g = n2g();
    let h = giveback2(n2p());
    seq![
        g,
        Facts { s8: true, ..g },
        n2p(),
        h,
        fx2f(h),
        Facts { nz: true, ..h },
        g,
        Facts { s8: true, ..g },
        n2k(),
        giveback2(n2k()),
    ]
}

/// The template's facts ([`nlu2_insns`]) from [`lp`].
#[verifier::opaque]
pub(crate) open spec fn nlu2_f() -> Seq<Facts> {
    nlu2_hd_f() + nlu2_e2_f() + nlu2_step_f() + nlu2_step_f() + nlu2_back_f() + seq![fu(lp())]
}

/// [`nlu2_f`]'s parts, where they are.
pub(crate) proof fn lemma_nlu2_f_parts(fs: Seq<Facts>, q: int)
    requires
        at_f(fs, q, nlu2_f()),
    ensures
        nlu2_f().len() == nlu2_len(),
        forall|j: int| 0 <= j < 15 ==> #[trigger] fs[q + j] == nlu2_hd_f()[j],
        forall|j: int| 0 <= j < 16 ==> #[trigger] fs[q + 15 + j] == nlu2_e2_f()[j],
        forall|j: int| 0 <= j < 8 ==> #[trigger] fs[q + 31 + j] == nlu2_step_f()[j],
        forall|j: int| 0 <= j < 8 ==> #[trigger] fs[q + 39 + j] == nlu2_step_f()[j],
        forall|j: int| 0 <= j < 10 ==> #[trigger] fs[q + 47 + j] == nlu2_back_f()[j],
        fs[q + 15] == fu(lp()),
        fs[q + 31] == fu(lp()),
        fs[q + 39] == fu(lp()),
        fs[q + 47] == n2g(),
        fs[q + 53] == n2g(),
        fs[q + 57] == fu(lp()),
{
    reveal(nlu2_f);
    let f = nlu2_f();
    assert forall|j: int| 0 <= j < 15 implies #[trigger] fs[q + j] == nlu2_hd_f()[j] by {
        assert(f[j] == nlu2_hd_f()[j]);
        assert(fs[q + j] == f[j]);
    }
    assert forall|j: int| 0 <= j < 16 implies #[trigger] fs[q + 15 + j] == nlu2_e2_f()[j] by {
        assert(f[15 + j] == nlu2_e2_f()[j]);
        assert(fs[q + (15 + j)] == f[15 + j]);
    }
    assert forall|j: int| 0 <= j < 8 implies #[trigger] fs[q + 31 + j] == nlu2_step_f()[j] by {
        assert(f[31 + j] == nlu2_step_f()[j]);
        assert(fs[q + (31 + j)] == f[31 + j]);
    }
    assert forall|j: int| 0 <= j < 8 implies #[trigger] fs[q + 39 + j] == nlu2_step_f()[j] by {
        assert(f[39 + j] == nlu2_step_f()[j]);
        assert(fs[q + (39 + j)] == f[39 + j]);
    }
    assert forall|j: int| 0 <= j < 10 implies #[trigger] fs[q + 47 + j] == nlu2_back_f()[j] by {
        assert(f[47 + j] == nlu2_back_f()[j]);
        assert(fs[q + (47 + j)] == f[47 + j]);
    }
    assert(f[15] == fu(lp()) && fs[q + 15] == f[15]);
    assert(f[31] == fu(lp()) && fs[q + 31] == f[31]);
    assert(f[39] == fu(lp()) && fs[q + 39] == f[39]);
    assert(f[47] == n2g() && fs[q + 47] == f[47]);
    assert(f[53] == n2g() && fs[q + 53] == f[53]);
    assert(f[57] == fu(lp()) && fs[q + 57] == f[57]);
}

/// What the template's certificate inside a loop takes at `q`: the words
/// and their facts, its failure target `fl` past it with the backtrack
/// routine's facts or the loop head's, and its end's facts the count
/// down's.
pub(crate) open spec fn nlu2_cpre(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, fl: int) -> bool {
    &&& lctx(is, fs, sh, l)
    &&& 8 <= q
    &&& at_code(is, q, nlu2_insns(q, fl))
    &&& at_f(fs, q, nlu2_f())
    &&& q + 58 < is.len()
    &&& fs[q + 58] == ut_out(lp())
    &&& q + 58 <= fl < is.len()
    &&& (fs[fl] == hd() || fs[fl] == lp())
}

/// The head inside a loop is certified.
#[verifier::spinoff_prover]
proof fn lemma_nlu2_hd_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, fl: int)
    requires
        nlu2_cpre(is, fs, sh, l, q, fl),
    ensures
        forall|x: int| q <= x < q + 15 ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_nlu2_parts(is, q, fl);
    lemma_nlu2_f_parts(fs, q);
    let t = nlu2_hd(q, fl);
    let ft = nlu2_hd_f();
    assert forall|j: int| 0 <= j < 15 implies is[q + j] == t[j] && fs[q + j] == ft[j] by {
        lemma_at(is, q, t, j);
    }
    lemma_br(q + 1, fl);
    lemma_br(q + 4, q + 39);
    lemma_br(q + 6, q + 57);
    lemma_br(q + 8, q + 57);
    lemma_br(q + 10, q + 57);
    lemma_br(q + 12, q + 31);
    lemma_br(q + 14, fl);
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
    assert forall|x: int| q <= x < q + 15 implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == q + 0 || x == q + 1 || x == q + 2 || x == q + 3 || x == q + 4 || x == q + 5 || x == q + 6 || x == q
            + 7 || x == q + 8 || x == q + 9 || x == q + 10 || x == q + 11 || x == q + 12 || x == q + 13 || x == q + 14);
    }
}

/// The E2's test inside a loop is certified.
#[verifier::spinoff_prover]
proof fn lemma_nlu2_e2_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, fl: int)
    requires
        nlu2_cpre(is, fs, sh, l, q, fl),
    ensures
        forall|x: int| q + 15 <= x < q + 31 ==> #[trigger] lok(is, fs, sh, x),
{
    // The first eight words, the next four and the last four, each on a
    // prover of its own (rlimit headroom, #2300).
    lemma_nlu2_e2_cert_lo(is, fs, sh, l, q, fl);
    lemma_nlu2_e2_cert_mid(is, fs, sh, l, q, fl);
    lemma_nlu2_e2_cert_hi(is, fs, sh, l, q, fl);
}

/// [`lemma_nlu2_e2_cert`]'s first eight words: the first continuation
/// unit's bound check, load and compare, and the second's advance and
/// bound compare.
#[verifier::spinoff_prover]
proof fn lemma_nlu2_e2_cert_lo(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, fl: int)
    requires
        nlu2_cpre(is, fs, sh, l, q, fl),
    ensures
        forall|x: int| q + 15 <= x < q + 23 ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_nlu2_parts(is, q, fl);
    lemma_nlu2_f_parts(fs, q);
    let a = q + 15;
    let t = nlu2_e2(q);
    let ft = nlu2_e2_f();
    assert forall|j: int| 0 <= j < 8 implies is[a + j] == t[j] && fs[a + j] == ft[j] by {
        lemma_at(is, a, t, j);
    }
    lemma_br(a + 2, q + 53);
    lemma_br(a + 5, q + 53);
    assert(lok(is, fs, sh, a + 0));
    assert(lok(is, fs, sh, a + 1));
    assert(lok(is, fs, sh, a + 2));
    assert(lok(is, fs, sh, a + 3));
    assert(lok(is, fs, sh, a + 4));
    assert(lok(is, fs, sh, a + 5));
    assert(lok(is, fs, sh, a + 6));
    assert(lok(is, fs, sh, a + 7));
    assert forall|x: int| a <= x < a + 8 implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == a + 0 || x == a + 1 || x == a + 2 || x == a + 3 || x == a + 4 || x == a + 5 || x == a + 6 || x == a
            + 7);
    }
}

/// [`lemma_nlu2_e2_cert`]'s words eight to eleven: the second
/// continuation unit's bound branch, load and first compare.
#[verifier::spinoff_prover]
proof fn lemma_nlu2_e2_cert_mid(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, fl: int)
    requires
        nlu2_cpre(is, fs, sh, l, q, fl),
    ensures
        forall|x: int| q + 23 <= x < q + 27 ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_nlu2_parts(is, q, fl);
    lemma_nlu2_f_parts(fs, q);
    let a = q + 15;
    let t = nlu2_e2(q);
    let ft = nlu2_e2_f();
    assert forall|j: int| 8 <= j < 15 implies is[a + j] == t[j] && fs[a + j] == ft[j] by {
        lemma_at(is, a, t, j);
    }
    lemma_br(a + 8, q + 47);
    lemma_br(a + 11, a + 14);
    assert(lok(is, fs, sh, a + 8));
    assert(lok(is, fs, sh, a + 9));
    assert(lok(is, fs, sh, a + 10));
    assert(lok(is, fs, sh, a + 11));
    assert forall|x: int| a + 8 <= x < a + 12 implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == a + 8 || x == a + 9 || x == a + 10 || x == a + 11);
    }
}

/// [`lemma_nlu2_e2_cert`]'s words from the twelfth: the second compare
/// and the branches back and on.
#[verifier::spinoff_prover]
proof fn lemma_nlu2_e2_cert_hi(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, fl: int)
    requires
        nlu2_cpre(is, fs, sh, l, q, fl),
    ensures
        forall|x: int| q + 27 <= x < q + 31 ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_nlu2_parts(is, q, fl);
    lemma_nlu2_f_parts(fs, q);
    let a = q + 15;
    let t = nlu2_e2(q);
    let ft = nlu2_e2_f();
    assert forall|j: int| 12 <= j < 16 implies is[a + j] == t[j] && fs[a + j] == ft[j] by {
        lemma_at(is, a, t, j);
    }
    lemma_br(a + 13, q + 47);
    lemma_br(a + 15, q + 58);
    assert(lok(is, fs, sh, a + 12));
    assert(lok(is, fs, sh, a + 13));
    assert(lok(is, fs, sh, a + 14));
    assert(lok(is, fs, sh, a + 15));
    assert forall|x: int| a + 12 <= x < a + 16 implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == a + 12 || x == a + 13 || x == a + 14 || x == a + 15);
    }
}

/// A step past a lead at `a` inside a loop is certified, its miss to `m`
/// and its end at `e`, both past it.
#[verifier::spinoff_prover]
proof fn lemma_nlu2_step_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, a: int, u: u32, m: int, e: int)
    requires
        lctx(is, fs, sh, l),
        8 <= a && a + 8 <= e < is.len(),
        a + 8 <= m < is.len(),
        u < 0x100,
        at_code(is, a, nlu2_step(a, u, m, e)),
        forall|j: int| 0 <= j < 8 ==> #[trigger] fs[a + j] == nlu2_step_f()[j],
        fs[m] == n2g() || fs[m] == ut_out(lp()),
        fs[e] == ut_out(lp()),
    ensures
        forall|x: int| a <= x < a + 8 ==> #[trigger] lok(is, fs, sh, x),
{
    let t = nlu2_step(a, u, m, e);
    let ft = nlu2_step_f();
    assert forall|j: int| 0 <= j < 8 implies is[a + j] == t[j] && fs[a + j] == ft[j] by {
        lemma_at(is, a, t, j);
    }
    lemma_br(a + 2, m);
    lemma_br(a + 5, m);
    lemma_br(a + 7, e);
    assert(lok(is, fs, sh, a + 0));
    assert(lok(is, fs, sh, a + 1));
    assert(lok(is, fs, sh, a + 2));
    assert(lok(is, fs, sh, a + 3));
    assert(lok(is, fs, sh, a + 4));
    assert(lok(is, fs, sh, a + 5));
    assert(lok(is, fs, sh, a + 6));
    assert(lok(is, fs, sh, a + 7));
    assert forall|x: int| a <= x < a + 8 implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == a + 0 || x == a + 1 || x == a + 2 || x == a + 3 || x == a + 4 || x == a + 5 || x == a + 6 || x == a
            + 7);
    }
}

/// The near misses inside a loop are certified: each move back after its
/// charge's `b.lo` (`paid`), the second of two after `cmp x2, x14`'s
/// `b.ls` (`nz`); every branch out of them is forward.
#[verifier::spinoff_prover]
proof fn lemma_nlu2_back_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, fl: int)
    requires
        nlu2_cpre(is, fs, sh, l, q, fl),
    ensures
        forall|x: int| q + 47 <= x < q + 57 ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_nlu2_parts(is, q, fl);
    lemma_nlu2_f_parts(fs, q);
    let a = q + 47;
    let t = nlu2_back(q, fl);
    let ft = nlu2_back_f();
    assert(t =~= seq![
        Insn::SubsW8 { imm: 1 },
        bc(q + 48, Cond::Lo, bail_pc()),
        Insn::SubX2 { t: 2 },
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 51, Cond::Ls, fl),
        b_to(q + 52, q + 55),
        Insn::SubsW8 { imm: 1 },
        bc(q + 54, Cond::Lo, bail_pc()),
        Insn::SubX2 { t: 2 },
        b_to(q + 56, fl),
    ]);
    assert forall|j: int| 0 <= j < 10 implies is[a + j] == t[j] && fs[a + j] == ft[j] by {
        lemma_at(is, a, t, j);
    }
    lemma_br(q + 48, bail_pc());
    lemma_br(q + 51, fl);
    lemma_br(q + 52, q + 55);
    lemma_br(q + 54, bail_pc());
    lemma_br(q + 56, fl);
    assert(lok(is, fs, sh, a + 0));
    assert(lok(is, fs, sh, a + 1));
    assert(lok(is, fs, sh, a + 2));
    assert(lok(is, fs, sh, a + 3));
    assert(lok(is, fs, sh, a + 4));
    assert(lok(is, fs, sh, a + 5));
    assert(lok(is, fs, sh, a + 6));
    assert(lok(is, fs, sh, a + 7));
    assert(lok(is, fs, sh, a + 8));
    assert(lok(is, fs, sh, a + 9));
    assert forall|x: int| a <= x < a + 10 implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == a + 0 || x == a + 1 || x == a + 2 || x == a + 3 || x == a + 4 || x == a + 5 || x == a + 6 || x == a
            + 7 || x == a + 8 || x == a + 9);
    }
}

/// The template inside a loop at `q` is certified (JS1, JS2): every unit
/// read is inside the window (`cmp x2, x1; b.hs` before it), each move
/// back is paid for by its charge, and every branch is forward.
pub(crate) proof fn lemma_nlu2_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, fl: int)
    requires
        nlu2_cpre(is, fs, sh, l, q, fl),
    ensures
        forall|x: int| q <= x < q + 58 ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_nlu2_parts(is, q, fl);
    lemma_nlu2_f_parts(fs, q);
    lemma_nlu2_hd_cert(is, fs, sh, l, q, fl);
    lemma_nlu2_e2_cert(is, fs, sh, l, q, fl);
    lemma_nlu2_step_cert(is, fs, sh, l, q + 31, 0x85, q + 53, q + 58);
    lemma_nlu2_step_cert(is, fs, sh, l, q + 39, 0x0a, q + 58, q + 58);
    lemma_nlu2_back_cert(is, fs, sh, l, q, fl);
    assert(lok(is, fs, sh, q + 57));
    assert forall|x: int| q <= x < q + 58 implies #[trigger] lok(is, fs, sh, x) by {
        if x < q + 15 {
        } else if x < q + 31 {
        } else if x < q + 39 {
        } else if x < q + 47 {
        } else if x < q + 57 {
        } else {
            assert(x == q + 57);
        }
    }
}

// ---- JS7 ----

/// JS7 of the template: its immediates are the `\R` units (CR, LF, VT,
/// FF, and the leads and continuation units of NEL, LS and PS) and a
/// charge's one call; no value of the pattern's.
pub(crate) proof fn lemma_nlu2_lowered(q: int, fail: int, c: super::btenc::Ctx)
    ensures
        super::btlowered::lowered(nlu2_insns(q, fail), c),
{
    reveal(nlu2_insns);
    let h = nlu2_hd(q, fail);
    let e = nlu2_e2(q);
    let n = nlu2_nel(q);
    let r = nlu2_cr(q);
    let b = nlu2_back(q, fail);
    let o = seq![Insn::AddX2];
    assert(super::templates::wide_unit(0x80) && super::templates::wide_unit(0x85) && super::templates::wide_unit(0xa8)
        && super::templates::wide_unit(0xa9) && super::templates::wide_unit(0xc2) && super::templates::wide_unit(0xe2));
    assert(super::btlowered::lowered(h, c));
    assert(super::btlowered::lowered(e, c));
    assert(super::btlowered::lowered(n, c));
    assert(super::btlowered::lowered(r, c));
    assert(super::btlowered::lowered(b, c));
    assert(super::btlowered::lowered(o, c));
    super::btlowered::lemma_cat(h, e, c);
    super::btlowered::lemma_cat(h + e, n, c);
    super::btlowered::lemma_cat(h + e + n, r, c);
    super::btlowered::lemma_cat(h + e + n + r, b, c);
    super::btlowered::lemma_cat(h + e + n + r + b, o, c);
}

// ---- The flags rule ----

/// The template at `q` keeps the flags rule, on to its end, and starts at
/// a landing word: each `b.cond` after its compare or its charge, each
/// target a landing word.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_nlu2_flags(is: Seq<Insn>, q: int, fail: int)
    requires
        at_code(is, q, nlu2_insns(q, fail)),
        0 <= q,
        place(q + 58),
        place(fail),
        super::emit::flags::lab(is, fail),
        super::emit::flags::lab(is, q + 58),
        super::emit::flags::lab(is, bail_pc()),
    ensures
        super::op::aflags_in(is, q, q + 58),
        super::op::land(is[q]),
{
    reveal(nlu2_insns);
    let t = nlu2_insns(q, fail);
    assert(t.len() == 58);
    lemma_at(is, q, t, 0);
    lemma_nlu2_flags_lo(is, q, fail);
    lemma_nlu2_flags_hi(is, q, fail);
    assert forall|x: int| q <= x < q + 58 implies #[trigger] super::op::aflag_at(is, x) by {
        if x < q + 29 {
        } else {
        }
    }
}

/// [`lemma_nlu2_flags`]' first 29 words (split for its rlimit share).
#[verifier::spinoff_prover]
proof fn lemma_nlu2_flags_lo(is: Seq<Insn>, q: int, fail: int)
    requires
        at_code(is, q, nlu2_insns(q, fail)),
        0 <= q,
        place(q + 58),
        place(fail),
        super::emit::flags::lab(is, fail),
        super::emit::flags::lab(is, q + 58),
        super::emit::flags::lab(is, bail_pc()),
    ensures
        forall|x: int| q <= x < q + 29 ==> #[trigger] super::op::aflag_at(is, x),
{
    reveal(nlu2_insns);
    let t = nlu2_insns(q, fail);
    assert(t.len() == 58);
    assert forall|j: int| 0 <= j < 58 implies #[trigger] is[q + j] == t[j] by {
        lemma_at(is, q, t, j);
    }
    lemma_at(is, q, t, 0);
    lemma_at(is, q, t, 29);
    lemma_at(is, q, t, 31);
    lemma_at(is, q, t, 39);
    lemma_at(is, q, t, 47);
    lemma_at(is, q, t, 53);
    lemma_at(is, q, t, 57);
    super::emit::lemma_f19(q + 1, fail);
    super::emit::lemma_f19(q + 4, q + 39);
    super::emit::lemma_f19(q + 6, q + 57);
    super::emit::lemma_f19(q + 8, q + 57);
    super::emit::lemma_f19(q + 10, q + 57);
    super::emit::lemma_f19(q + 12, q + 31);
    super::emit::lemma_f19(q + 14, fail);
    super::emit::lemma_f19(q + 17, q + 53);
    super::emit::lemma_f19(q + 20, q + 53);
    super::emit::lemma_f19(q + 23, q + 47);
    super::emit::lemma_f19(q + 26, q + 29);
    super::emit::lemma_f19(q + 28, q + 47);
    assert forall|x: int| q <= x < q + 29 implies #[trigger] super::op::aflag_at(is, x) by {
        assert(is[q + (x - q)] == t[x - q]);
        if x > q {
            assert(is[q + (x - 1 - q)] == t[x - 1 - q]);
        }
    }
}

/// [`lemma_nlu2_flags`]' words from 29 on (split for its rlimit share).
#[verifier::spinoff_prover]
proof fn lemma_nlu2_flags_hi(is: Seq<Insn>, q: int, fail: int)
    requires
        at_code(is, q, nlu2_insns(q, fail)),
        0 <= q,
        place(q + 58),
        place(fail),
        super::emit::flags::lab(is, fail),
        super::emit::flags::lab(is, q + 58),
        super::emit::flags::lab(is, bail_pc()),
    ensures
        forall|x: int| q + 29 <= x < q + 58 ==> #[trigger] super::op::aflag_at(is, x),
{
    reveal(nlu2_insns);
    let t = nlu2_insns(q, fail);
    assert(t.len() == 58);
    assert forall|j: int| 0 <= j < 58 implies #[trigger] is[q + j] == t[j] by {
        lemma_at(is, q, t, j);
    }
    lemma_at(is, q, t, 53);
    lemma_at(is, q, t, 55);
    super::emit::lemma_f19(q + 33, q + 53);
    super::emit::lemma_f19(q + 36, q + 53);
    super::emit::lemma_f19(q + 41, q + 58);
    super::emit::lemma_f19(q + 44, q + 58);
    super::emit::lemma_f19(q + 48, bail_pc());
    super::emit::lemma_f19(q + 51, fail);
    super::emit::lemma_f19(q + 54, bail_pc());
    super::emit::lemma_f26(q + 30, q + 58);
    super::emit::lemma_f26(q + 38, q + 58);
    super::emit::lemma_f26(q + 46, q + 58);
    super::emit::lemma_f26(q + 52, q + 55);
    super::emit::lemma_f26(q + 56, fail);
    assert forall|x: int| q + 29 <= x < q + 58 implies #[trigger] super::op::aflag_at(is, x) by {
        assert(is[q + (x - q)] == t[x - q]);
        assert(is[q + (x - 1 - q)] == t[x - 1 - q]);
    }
}

// ---- The emitter's builder ----

/// Appends a step past a lead at `a` to `out` ([`nlu2_step`]).
fn nlu2_step_b(out: &mut Ops, a: usize, u: u32, m: usize, e: usize)
    requires
        a + 8 < 0x4000_0000,
        m < 0x4000_0000,
        e < 0x4000_0000,
        u < 0x100,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + nlu2_step(a as int, u, m as int, e as int),
{
    let ghost pre = out@;
    out.push(Op::IncPos);
    out.push(Op::CmpPosLen);
    out.push(bc_x(a + 2, Cond::Hs, m));
    out.push(Op::LoadUnit { t: 9, m: 2 });
    out.push(Op::CmpWImm { n: 9, imm: u });
    out.push(bc_x(a + 5, Cond::Ne, m));
    out.push(Op::IncPos);
    out.push(b_to_x(a + 7, e));
    assert(out@ =~= pre + nlu2_step(a as int, u, m as int, e as int));
}

/// Appends the template at `q` to `out`, to `fail` where no `\R` starts
/// ([`nlu2_insns`]; [`nlrw_loop_b`] calls it).
pub(crate) fn nlu2_b(out: &mut Ops, q: usize, fail: usize)
    requires
        q + 58 < 0x4000_0000,
        fail < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + nlu2_insns(q as int, fail as int),
{
    let ghost pre = out@;
    nlu2_hd_b(out, q, fail);
    let ghost o1 = out@;
    nlu2_e2_b(out, q);
    nlu2_step_b(out, q + 31, 0x85, q + 53, q + 58);
    nlu2_step_b(out, q + 39, 0x0a, q + 58, q + 58);
    let ghost o3 = out@;
    nlu2_back_b(out, q, fail);
    out.push(Op::IncPos);
    proof {
        reveal(nlu2_insns);
        assert(o3 =~= o1 + nlu2_e2(q as int) + nlu2_nel(q as int) + nlu2_cr(q as int));
    }
    assert(out@ =~= pre + nlu2_insns(q as int, fail as int));
}

/// Appends [`nlu2_hd`] at `q` to `out` ([`nlu2_b`]'s first part).
fn nlu2_hd_b(out: &mut Ops, q: usize, fail: usize)
    requires
        q + 58 < 0x4000_0000,
        fail < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + nlu2_hd(q as int, fail as int),
{
    let ghost pre = out@;
    out.push(Op::CmpPosLen);
    out.push(bc_x(q + 1, Cond::Hs, fail));
    out.push(Op::LoadUnit { t: 9, m: 2 });
    out.push(Op::CmpWImm { n: 9, imm: 0x0d });
    out.push(bc_x(q + 4, Cond::Eq, q + 39));
    out.push(Op::CmpWImm { n: 9, imm: 0x0a });
    out.push(bc_x(q + 6, Cond::Eq, q + 57));
    out.push(Op::CmpWImm { n: 9, imm: 0x0b });
    out.push(bc_x(q + 8, Cond::Eq, q + 57));
    out.push(Op::CmpWImm { n: 9, imm: 0x0c });
    out.push(bc_x(q + 10, Cond::Eq, q + 57));
    out.push(Op::CmpWImm { n: 9, imm: 0xc2 });
    out.push(bc_x(q + 12, Cond::Eq, q + 31));
    out.push(Op::CmpWImm { n: 9, imm: 0xe2 });
    out.push(bc_x(q + 14, Cond::Ne, fail));
    assert(out@ =~= pre + nlu2_hd(q as int, fail as int));
}

/// Appends [`nlu2_e2`] at `q` to `out` ([`nlu2_b`]'s second part).
fn nlu2_e2_b(out: &mut Ops, q: usize)
    requires
        q + 58 < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + nlu2_e2(q as int),
{
    let ghost o1 = out@;
    let a = q + 15;
    out.push(Op::IncPos);
    out.push(Op::CmpPosLen);
    out.push(bc_x(a + 2, Cond::Hs, q + 53));
    out.push(Op::LoadUnit { t: 9, m: 2 });
    out.push(Op::CmpWImm { n: 9, imm: 0x80 });
    out.push(bc_x(a + 5, Cond::Ne, q + 53));
    out.push(Op::IncPos);
    out.push(Op::CmpPosLen);
    out.push(bc_x(a + 8, Cond::Hs, q + 47));
    out.push(Op::LoadUnit { t: 9, m: 2 });
    out.push(Op::CmpWImm { n: 9, imm: 0xa8 });
    out.push(bc_x(a + 11, Cond::Eq, a + 14));
    out.push(Op::CmpWImm { n: 9, imm: 0xa9 });
    out.push(bc_x(a + 13, Cond::Ne, q + 47));
    out.push(Op::IncPos);
    out.push(b_to_x(a + 15, q + 58));
    assert(out@ =~= o1 + nlu2_e2(q as int));
}

/// Appends [`nlu2_back`] at `q` to `out` ([`nlu2_b`]'s back-outs).
fn nlu2_back_b(out: &mut Ops, q: usize, fail: usize)
    requires
        q + 58 < 0x4000_0000,
        fail < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + nlu2_back(q as int, fail as int),
{
    let ghost o3 = out@;
    out.push(Op::ChargeCalls { imm: 1 });
    out.push(bc_x(q + 48, Cond::Lo, 4));
    out.push(Op::PrevPos { t: 2 });
    out.push(Op::CmpReg { n: 2, m: 14 });
    out.push(bc_x(q + 51, Cond::Ls, fail));
    out.push(b_to_x(q + 52, q + 55));
    out.push(Op::ChargeCalls { imm: 1 });
    out.push(bc_x(q + 54, Cond::Lo, 4));
    out.push(Op::PrevPos { t: 2 });
    out.push(b_to_x(q + 56, fail));
    proof {
        assert(bail_pc() == 4);
        assert(out@ =~= o3 + nlu2_back(q as int, fail as int));
    }
}

// ---- The read-set bridge's facts of a repeat of `NlWide` ----

/// A repeat of the view's `NlWide` (`nlrep::nlw_rep`) from a position at
/// least `m` (at least 0) keeps `btutf::rep_ge`, pushes a choice point
/// at its own `pc` (`spec::rep_at`) that `btutf::rep_frame_ok` holds of
/// (`NlWide` is no `btutf::char_item`): `btutf::lemma_run_view_cv`'s
/// premises at its start.
pub(crate) proof fn lemma_nlw_rep_start_ge(
    p: Program<u8>,
    s: Seq<u8>,
    pc: int,
    pos: int,
    min: u32,
    max: u32,
    mode: RepeatMode,
    m: int,
)
    requires
        crate::vm::nlrep::nlw_rep(p, pc),
        p.insts@[pc] == (Inst::RepeatOne { min, max, mode }),
        0 <= m <= pos,
    ensures
        super::btutf::rep_ge(p, crate::vm::nlrep::nrep_start(p, s, pc, pos, min, max, mode), m),
        super::btutf::rep_frame_ok(p, s, crate::vm::nlrep::nrep_start(p, s, pc, pos, min, max, mode)),
        crate::vm::spec::rep_at(p, crate::vm::nlrep::nrep_start(p, s, pc, pos, min, max, mode), pc),
{
    let u = crate::vm::nlrep::nl_utf(p, pc);
    crate::vm::nlrep::lemma_take_nl_bounds(s, u, p.bsr, pos, crate::vm::spec::rep_want(min, max, mode));
    crate::vm::nlrep::lemma_take_nl_bounds(s, u, p.bsr, pos, min as nat);
    assert(!super::btutf::char_item(p.insts@[pc + 1]));
}

/// [`lemma_nlw_rep_start_ge`] for backtracking onto its choice point at
/// `pos`, a greedy one's floor `aux` at least `m` too.
pub(crate) proof fn lemma_nlw_rep_back_ge(p: Program<u8>, s: Seq<u8>, pc: int, pos: int, aux: int, m: int)
    requires
        crate::vm::nlrep::nlw_rep(p, pc),
        0 <= m <= pos,
        super::btutf::greedy_at(p, pc) ==> aux >= m,
    ensures
        super::btutf::rep_ge(p, crate::vm::nlrep::nrep_back(p, s, pc, pos, aux), m),
        super::btutf::rep_frame_ok(p, s, crate::vm::nlrep::nrep_back(p, s, pc, pos, aux)),
        crate::vm::spec::rep_at(p, crate::vm::nlrep::nrep_back(p, s, pc, pos, aux), pc),
{
    let u = crate::vm::nlrep::nl_utf(p, pc);
    let item = p.insts@[pc + 1];
    assert(!super::btutf::char_item(item));
    match p.insts@[pc] {
        Inst::RepeatOne { mode, .. } => match mode {
            RepeatMode::Greedy => {
                if pos > aux && crate::vm::nlrep::give_back_n(p, s, item, pos, aux) is Some {
                    crate::vm::nlrep::lemma_give_back_n_bounds(p, s, item, pos, aux);
                }
            },
            RepeatMode::Lazy => {
                if crate::vm::spec::nl_end(s, u, p.bsr, pos) is Some {
                    crate::vm::spec::lemma_nl_end_within(s, u, p.bsr, pos);
                }
            },
            RepeatMode::Possessive => {},
        },
        _ => {},
    }
}

// ---- The wide run's loop ----

/// [`nlu2_insns`]' length, without its words.
pub(crate) proof fn lemma_nlu2_len(q: int, fail: int)
    ensures
        nlu2_insns(q, fail).len() == 58,
{
    reveal(nlu2_insns);
}

/// One loop of a UTF run at its head `h` ([`nlu2_insns`] for
/// `btnlrep::nlr_loop`'s lone template): `cbz x15` past it when the count
/// is spent, one `\R` failing to `fail`, the count down and the back
/// edge; 61 words.
pub(crate) open spec fn nlrw_loop(h: int, fail: int) -> Seq<Insn> {
    seq![cbx(h, 15, false, h + 61)] + nlu2_insns(h + 1, fail) + seq![
        Insn::SubImm { d: 15, n: 15, imm: 1 },
        b_to(h + 60, h),
    ]
}

/// [`nlrw_loop`]'s parts, where they are.
proof fn lemma_nlrw_parts(is: Seq<Insn>, h: int, fail: int)
    requires
        0 <= h,
        at_code(is, h, nlrw_loop(h, fail)),
    ensures
        nlrw_loop(h, fail).len() == 61,
        is[h] == cbx(h, 15, false, h + 61),
        at_code(is, h + 1, nlu2_insns(h + 1, fail)),
        is[h + 59] == (Insn::SubImm { d: 15, n: 15, imm: 1 }),
        is[h + 60] == b_to(h + 60, h),
        h + 60 < is.len(),
{
    let a = seq![cbx(h, 15, false, h + 61)];
    let m = nlu2_insns(h + 1, fail);
    let b = seq![Insn::SubImm { d: 15, n: 15, imm: 1 }, b_to(h + 60, h)];
    lemma_nlu2_len(h + 1, fail);
    lemma_at_code_split(is, h, a + m, b);
    lemma_at_code_split(is, h, a, m);
    lemma_at(is, h, a, 0);
    lemma_at(is, h + 59, b, 0);
    lemma_at(is, h + 59, b, 1);
}

/// `d` writes only the position, x9, w8 and the count x15 of `c`'s
/// registers.
pub(crate) open spec fn kept_wloop(d: Bm, c: Bm) -> bool {
    &&& regs_ok(d.m)
    &&& forall|r: int| 0 <= r < 32 && r != 2 && r != 9 && r != 8 && r != 15 ==> #[trigger] d.m.x[r] == c.m.x[r]
    &&& d.blk == c.blk
    &&& d.fr == c.fr
}

/// A loop of the UTF run at its head `h` ([`nlrw_loop`]), the count `w`
/// in x15: the run of at most `w` UTF `\R`s from the position
/// (`take_nl` in UTF mode under `PCRE2_BSR_UNICODE`), to the loop's end
/// when it took `w`, else to `fail` or (on a near miss with no call left)
/// the bail exit; with the counts left in x15, the position at the run's
/// end when it took `w` or x14 is at or below that end, and w8 not
/// grown.
pub(crate) proof fn lemma_nlrw_run(is: Seq<Insn>, c: Bm, mem: BMem, h: int, fail: int, w: nat) -> (r: (nat, Bm))
    requires
        at_code(is, h, nlrw_loop(h, fail)),
        c.m.pc == h,
        c.m.x[15] == w,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] <= c.m.x[1],
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= h,
        place(h + 61),
        place(fail),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept_wloop(r.1, c),
        r.1.m.x[2] <= c.m.x[1],
        r.1.m.pc != bail_pc() ==> w32(r.1.m.x[8]) <= w32(c.m.x[8]),
        ({
            let t = take_nl(mem.subj, true, Bsr::Unicode, c.m.x[2] as int, w);
            &&& r.1.m.pc == bail_pc() ==> t.0 < w
            &&& r.1.m.pc != bail_pc() ==> {
                &&& r.1.m.x[15] == w - t.0
                &&& r.1.m.pc == if t.0 == w {
                    h + 61
                } else {
                    fail
                }
                &&& (t.0 == w || c.m.x[14] <= t.1) ==> r.1.m.x[2] == t.1
            }
        }),
    decreases w,
{
    let x2 = c.m.x[2];
    let s = mem.subj;
    lemma_nlrw_parts(is, h, fail);
    lemma_s_cbx(is, c, mem, 15, false, h + 61);
    let c1 = exec_b(is, c, mem, 1)->0;
    reveal_with_fuel(take_nl, 2);
    if w == 0 {
        return (1, c1);
    }
    lemma_nlu_bridge(s, x2 as int);
    let (j, d) = lemma_nlu2_run(is, c1, mem, h + 1, fail);
    lemma_then(is, c, c1, d, mem, 1, j);
    if d.m.pc == bail_pc() {
        return ((1 + j) as nat, d);
    }
    lemma_x8_le(d, c1);
    match nlu_at(s, x2 as int) {
        None => ((1 + j) as nat, d),
        Some(e) => {
            lemma_s_subimm(is, d, mem, 15, 15, 1);
            let d1 = exec_b(is, d, mem, 1)->0;
            lemma_s_b(is, d1, mem, h);
            let d2 = exec_b(is, d1, mem, 1)->0;
            lemma_then(is, c, d, d1, mem, (1 + j) as nat, 1);
            lemma_then(is, c, d1, d2, mem, (1 + j + 1) as nat, 1);
            let (j3, f2) = lemma_nlrw_run(is, d2, mem, h, fail, (w - 1) as nat);
            lemma_then(is, c, d2, f2, mem, (j + 3) as nat, j3);
            ((j + 3 + j3) as nat, f2)
        },
    }
}

/// The facts of a loop of the UTF run ([`nlrw_loop`]): the head's
/// [`lp`], the template's, and the count down's and the back edge's past
/// it.
pub(crate) open spec fn nlrw_loop_f() -> Seq<Facts> {
    seq![lp()] + nlu2_f() + seq![ut_out(lp()), ut_out(lp())]
}

/// A loop of the UTF run at its head `h` is certified, given the facts at
/// its end (the loop head's) and at `fail`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_nlrw_loop_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, h: int, fl: int)
    requires
        lctx(is, fs, sh, l),
        7 <= h,
        at_code(is, h, nlrw_loop(h, fl)),
        at_f(fs, h, nlrw_loop_f()),
        h + 61 <= fl < is.len(),
        fs[h + 61] == lp(),
        fs[fl] == hd() || fs[fl] == lp(),
    ensures
        nlrw_loop(h, fl).len() == 61,
        nlrw_loop_f().len() == 61,
        forall|x: int| h <= x < h + 61 ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_nlrw_parts(is, h, fl);
    let fa = seq![lp()];
    let fm = nlu2_f();
    let fb = seq![ut_out(lp()), ut_out(lp())];
    lemma_at_f_split(fs, h, fa + fm, fb);
    lemma_at_f_split(fs, h, fa, fm);
    lemma_nlu2_f_parts(fs, h + 1);
    assert(fs[h + 0] == fa[0]);
    assert(fs[h + 1 + 0] == nlu2_hd_f()[0]);
    assert(fs[h + 1] == lp());
    assert(fs[h + 1 + 58] == fb[0] && fs[h + 1 + 58 + 1] == fb[1]);
    lemma_br(h, h + 61);
    lemma_br(h + 60, h);
    assert(lok(is, fs, sh, h));
    lemma_nlu2_cert(is, fs, sh, l, h + 1, fl);
    assert(lok(is, fs, sh, h + 59));
    assert(lok(is, fs, sh, h + 60));
    assert forall|x: int| h <= x < h + 61 implies #[trigger] lok(is, fs, sh, x) by {
        if x == h {
        } else if x < h + 59 {
        } else {
            assert(x == h + 59 || x == h + 60);
        }
    }
}

/// JS7 of a loop of the UTF run: [`lemma_nlu2_lowered`]'s, and the count
/// down's one.
pub(crate) proof fn lemma_nlrw_loop_lowered(h: int, fail: int, c: super::btenc::Ctx)
    ensures
        super::btlowered::lowered(nlrw_loop(h, fail), c),
{
    let a = seq![cbx(h, 15, false, h + 61)];
    let m = nlu2_insns(h + 1, fail);
    let b = seq![Insn::SubImm { d: 15, n: 15, imm: 1 }, b_to(h + 60, h)];
    assert(super::btlowered::lowered(a, c));
    lemma_nlu2_lowered(h + 1, fail, c);
    assert(super::btlowered::lowered(b, c));
    super::btlowered::lemma_cat(a, m, c);
    super::btlowered::lemma_cat(a + m, b, c);
}

/// A loop of the UTF run at `h` keeps the flags rule, on to its end.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_nlrw_loop_flags(is: Seq<Insn>, h: int, fail: int)
    requires
        0 <= h,
        at_code(is, h, nlrw_loop(h, fail)),
        place(h + 61),
        place(fail),
        super::emit::flags::lab(is, fail),
        super::emit::flags::lab(is, h + 61),
        super::emit::flags::lab(is, bail_pc()),
    ensures
        super::op::aflags_in(is, h, h + 61),
{
    lemma_nlrw_parts(is, h, fail);
    assert(super::emit::flags::lab(is, h + 59));
    lemma_nlu2_flags(is, h + 1, fail);
    super::emit::lemma_f19(h, h + 61);
    super::emit::lemma_f26(h + 60, h);
    lemma_br(h, h + 61);
    lemma_br(h + 60, h);
    assert(super::op::aflag_at(is, h));
    assert(super::op::aflag_at(is, h + 59));
    assert(super::op::aflag_at(is, h + 60));
    assert forall|x: int| h <= x < h + 61 implies #[trigger] super::op::aflag_at(is, x) by {
        if x == h {
        } else if x < h + 59 {
        } else {
            assert(x == h + 59 || x == h + 60);
        }
    }
}

/// Appends [`nlrw_loop`] at `h` to `out`.
pub(crate) fn nlrw_loop_b(out: &mut Ops, h: usize, fail: usize)
    requires
        h < 0x0800_0800,
        fail < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + nlrw_loop(h as int, fail as int),
{
    let ghost s0 = old(out)@;
    out.push(super::btvalidate::cbx_x(h, 15, false, h + 61));
    nlu2_b(out, h + 1, fail);
    out.push(Op::SubImm { d: 15, n: 15, imm: 1 });
    out.push(b_to_x(h + 60, h));
    assert(out@ =~= s0 + nlrw_loop(h as int, fail as int));
}

// ---- The wide body: `btnlrep::nlrep_insns` with the wide loops ----

/// Where the wide body's second loop's head is.
pub(crate) open spec fn nlw_h2(q: int) -> int {
    q + 65
}

/// Where the wide body's run ends.
pub(crate) open spec fn nlw_done(q: int) -> int {
    q + 126
}

/// The wide body's words.
pub(crate) open spec fn nlrepw_len(l: BtLay, mode: RepeatMode) -> int {
    126 + super::btnlrep::nlr_tail_len(l, mode == RepeatMode::Greedy)
}

/// The forward template of a greedy or possessive `RepeatOne` over the
/// view's `NlWide` at `k` under `PCRE2_BSR_UNICODE` (at `q`): as
/// `btnlrep::nlrep_insns`, the minimum's count from block word `d`, the
/// loop of the minimum's `\R`s to the backtrack routine, the floor, the
/// loop of the counts past it, and a greedy repeat's frame, each loop
/// [`nlrw_loop`].
#[verifier::opaque]
pub(crate) open spec fn nlrepw_insns(q: int, l: BtLay, k: int, mode: RepeatMode) -> Seq<Insn> {
    let d = l.dw[k] as u32;
    seq![Insn::LdrBlk { t: 15, k: d }] + nlrw_loop(q + 1, l.back) + super::btnlrep::nlr_mid(d) + nlrw_loop(nlw_h2(q), nlw_done(q))
        + super::btnlrep::nlr_tail(nlw_done(q), l, l.site[k], l.heads[k + 2], mode == RepeatMode::Greedy)
}

/// [`nlrepw_insns`] unfolded, and its length.
pub(crate) proof fn lemma_nlrepw_len(q: int, l: BtLay, k: int, mode: RepeatMode)
    requires
        0 <= nv(l),
    ensures
        nlrw_loop(q + 1, l.back).len() == 61,
        nlrw_loop(nlw_h2(q), nlw_done(q)).len() == 61,
        super::btnlrep::nlr_tail(nlw_done(q), l, l.site[k], l.heads[k + 2], mode == RepeatMode::Greedy).len()
            == super::btnlrep::nlr_tail_len(l, mode == RepeatMode::Greedy),
        nlrepw_insns(q, l, k, mode) == seq![Insn::LdrBlk { t: 15, k: l.dw[k] as u32 }] + nlrw_loop(q + 1, l.back)
            + super::btnlrep::nlr_mid(l.dw[k] as u32) + nlrw_loop(nlw_h2(q), nlw_done(q)) + super::btnlrep::nlr_tail(
            nlw_done(q),
            l,
            l.site[k],
            l.heads[k + 2],
            mode == RepeatMode::Greedy,
        ),
        nlrepw_insns(q, l, k, mode).len() == nlrepw_len(l, mode),
{
    reveal(nlrepw_insns);
    lemma_nlu2_len(q + 2, l.back);
    lemma_nlu2_len(nlw_h2(q) + 1, nlw_done(q));
    super::btrun::lemma_snap_len(0, nv(l));
}

/// The body of a `RepeatOne` over the view's `NlWide` by its `\R`
/// convention (`uni`, `btnl::nl_uni`): [`nlrepw_insns`] under
/// `PCRE2_BSR_UNICODE`, else `btnlrep::nlrep_insns`' run of one-unit
/// `\R`s, since under `PCRE2_BSR_ANYCRLF` a UTF `\R` is a CR, an LF or a
/// CR LF, all ASCII ([`lemma_take_nl_crlf`]). The resume is
/// [`nlrepw_res_insns`] under both: its give-back is UTF's on any subject.
/// Opaque, as its two arms are, so that a context unfolding
/// `btsim::body_insns` sees one term.
#[verifier::opaque]
pub(crate) open spec fn nlrepv_insns(q: int, l: BtLay, k: int, mode: RepeatMode, uni: bool) -> Seq<Insn> {
    if uni {
        nlrepw_insns(q, l, k, mode)
    } else {
        super::btnlrep::nlrep_insns(q, l, k, mode, false)
    }
}

/// [`nlrepv_insns`]' facts (opaque, as `btcert::body_f`'s arms are).
#[verifier::opaque]
pub(crate) open spec fn nlrepv_f(l: BtLay, mode: RepeatMode, uni: bool) -> Seq<Facts> {
    if uni {
        nlrepw_f(l, mode)
    } else {
        super::btnlrep::nlrep_f(l, mode, false)
    }
}

/// [`nlrepv_insns`]' words.
pub(crate) open spec fn nlrepv_len(l: BtLay, mode: RepeatMode, uni: bool) -> int {
    if uni {
        nlrepw_len(l, mode)
    } else {
        super::btnlrep::nlrep_len(l, mode, false)
    }
}

/// [`nlrepv_insns`]' length.
pub(crate) proof fn lemma_nlrepv_len(q: int, l: BtLay, k: int, mode: RepeatMode, uni: bool)
    requires
        0 <= nv(l),
    ensures
        nlrepv_insns(q, l, k, mode, uni).len() == nlrepv_len(l, mode, uni),
{
    reveal(nlrepv_insns);
    if uni {
        lemma_nlrepw_len(q, l, k, mode);
    } else {
        super::btnlrep::lemma_nlrep_len(q, l, k, mode, false);
    }
}

/// Under `PCRE2_BSR_ANYCRLF` a run of `\R`s in UTF mode is the run
/// outside it (`btnlu::lemma_nlu_crlf`: a unit at or above 0x80 starts
/// no CR or LF, and the CR, LF and CR LF it takes are one unit each).
pub(crate) proof fn lemma_take_nl_crlf(s: Seq<u8>, pos: int, want: nat)
    ensures
        take_nl(s, true, Bsr::AnyCrLf, pos, want) == take_nl(s, false, Bsr::AnyCrLf, pos, want),
    decreases want,
{
    reveal(take_nl);
    if want > 0 {
        super::btnlu::lemma_nlu_crlf(s, pos);
        super::btnl::lemma_nl_byte(s, Bsr::AnyCrLf, pos);
        match crate::vm::spec::nl_end(s, true, Bsr::AnyCrLf, pos) {
            Some(e) => lemma_take_nl_crlf(s, e, (want - 1) as nat),
            None => {},
        }
    }
}

/// [`nlrepw_insns`]' parts, where they are.
proof fn lemma_nlrepw_parts(is: Seq<Insn>, q: int, l: BtLay, k: int, mode: RepeatMode)
    requires
        at_code(is, q, nlrepw_insns(q, l, k, mode)),
        1 <= nv(l),
    ensures
        ({
            let d = l.dw[k] as u32;
            let done = nlw_done(q);
            let nh = l.heads[k + 2];
            &&& is[q] == (Insn::LdrBlk { t: 15, k: d })
            &&& at_code(is, q + 1, nlrw_loop(q + 1, l.back))
            &&& at_code(is, q + 62, super::btnlrep::nlr_mid(d))
            &&& at_code(is, nlw_h2(q), nlrw_loop(nlw_h2(q), done))
            &&& mode == RepeatMode::Greedy ==> ({
                let nx = done + 2 + push_len(l);
                &&& at_code(is, done, seq![Insn::CmpReg { n: 2, m: 14 }, bc(done + 1, Cond::Ls, nx)])
                &&& at_code(is, done + 2, push_insns(done + 2, l.site[k], l))
                &&& at_code(is, nx, seq![b_to(nx, nh)])
            })
            &&& mode != RepeatMode::Greedy ==> at_code(is, done, seq![b_to(done, nh)])
            &&& q + nlrepw_len(l, mode) <= is.len()
        }),
{
    let d = l.dw[k] as u32;
    let h2 = nlw_h2(q);
    let done = nlw_done(q);
    let greedy = mode == RepeatMode::Greedy;
    let a = seq![Insn::LdrBlk { t: 15, k: d }];
    let l1 = nlrw_loop(q + 1, l.back);
    let m = super::btnlrep::nlr_mid(d);
    let l2 = nlrw_loop(h2, done);
    let tl = super::btnlrep::nlr_tail(done, l, l.site[k], l.heads[k + 2], greedy);
    lemma_nlrepw_len(q, l, k, mode);
    lemma_at_code_split(is, q, a + l1 + m + l2, tl);
    lemma_at_code_split(is, q, a + l1 + m, l2);
    lemma_at_code_split(is, q, a + l1, m);
    lemma_at_code_split(is, q, a, l1);
    lemma_at(is, q, a, 0);
    super::btrun::lemma_snap_len(0, nv(l));
    if greedy {
        let nx = done + 2 + push_len(l);
        let t1 = seq![Insn::CmpReg { n: 2, m: 14 }, bc(done + 1, Cond::Ls, nx)];
        let pp = push_insns(done + 2, l.site[k], l);
        assert(tl == t1 + pp + seq![b_to(nx, l.heads[k + 2])]);
        lemma_at_code_split(is, done, t1 + pp, seq![b_to(nx, l.heads[k + 2])]);
        lemma_at_code_split(is, done, t1, pp);
    }
}

/// `d` writes only the position, w8, x9, the floor x14, the count x15
/// and x17 of `c`'s registers: `btrep::kept_rep` and the near misses'
/// charges.
pub(crate) open spec fn kept_wrep(d: Bm, c: Bm) -> bool {
    &&& regs_ok(d.m)
    &&& forall|r: int|
        0 <= r < 32 && r != 2 && r != 8 && r != 9 && r != 14 && r != 15 && r != 17 ==> #[trigger] d.m.x[r] == c.m.x[r]
    &&& d.blk == c.blk
    &&& d.fr == c.fr
}

/// The wide body's run at `q` up to its tail (JS3', as
/// `btnlrep::lemma_nlrep_run` in UTF mode): the minimum from block word
/// `d`, its loop of UTF `\R`s (`take_nl(s, true, Unicode, ..)` of `min`),
/// short of it to `back`; else the floor where it ended into x14, the
/// counts past it from `d + 1`, and their loop from the floor, to the
/// run's end; or the bail exit on a near miss with no call left; w8 not
/// grown otherwise.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_nlrepw_run(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    l: BtLay,
    k: int,
    q: int,
    mode: RepeatMode,
    min: u32,
    w2: int,
) -> (r: (nat, Bm))
    requires
        at_code(is, q, nlrepw_insns(q, l, k, mode)),
        1 <= nv(l),
        is.len() < 0x4_0000,
        place(l.back),
        0 <= q,
        c.m.pc == q,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] <= c.m.x[1],
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= l.dw[k] < 0x1000,
        l.dw[k] + 1 < c.blk.len(),
        c.blk[l.dw[k]] == min as int,
        c.blk[l.dw[k] + 1] == w2,
        0 <= w2 < 0x1_0000_0000_0000_0000,
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept_wrep(r.1, c),
        r.1.m.x[2] <= c.m.x[1],
        r.1.m.pc != bail_pc() ==> w32(r.1.m.x[8]) <= w32(c.m.x[8]),
        ({
            let a = take_nl(mem.subj, true, Bsr::Unicode, c.m.x[2] as int, min as nat);
            &&& r.1.m.pc == bail_pc() || r.1.m.pc == if a.0 < min {
                l.back
            } else {
                nlw_done(q)
            }
            &&& r.1.m.pc != bail_pc() && a.0 == min ==> r.1.m.x[14] == a.1 && r.1.m.x[2] == take_nl(
                mem.subj,
                true,
                Bsr::Unicode,
                a.1,
                w2 as nat,
            ).1
        }),
{
    let d = l.dw[k] as u32;
    let h2 = nlw_h2(q);
    let done = nlw_done(q);
    let s = mem.subj;
    let pos = c.m.x[2];
    lemma_nlrepw_parts(is, q, l, k, mode);
    lemma_nlrepw_len(q, l, k, mode);
    assert(d as int == l.dw[k]);
    lemma_s_ldr(is, c, mem, 15, d);
    let c1 = exec_b(is, c, mem, 1)->0;
    let (j1, c2) = lemma_nlrw_run(is, c1, mem, q + 1, l.back, min as nat);
    lemma_then(is, c, c1, c2, mem, 1, j1);
    let a = take_nl(s, true, Bsr::Unicode, pos as int, min as nat);
    crate::vm::nlrep::lemma_take_nl_bounds(s, true, Bsr::Unicode, pos as int, min as nat);
    if c2.m.pc == bail_pc() || a.0 < min {
        assert(kept_wrep(c2, c));
        return ((1 + j1) as nat, c2);
    }
    let m = super::btnlrep::nlr_mid(d);
    lemma_at(is, q + 62, m, 0);
    lemma_s_mov(is, c2, mem, 17, 2);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_at(is, q + 62, m, 1);
    lemma_s_addreg(is, c3, mem, 14, 17, 15);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_at(is, q + 62, m, 2);
    assert((d + 1) as u32 as int == l.dw[k] + 1);
    lemma_s_ldr(is, c4, mem, 15, (d + 1) as u32);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, (1 + j1) as nat, 1);
    lemma_then(is, c, c3, c4, mem, (2 + j1) as nat, 1);
    lemma_then(is, c, c4, c5, mem, (3 + j1) as nat, 1);
    assert(c5.m.x[14] == a.1);
    let (j2, c6) = lemma_nlrw_run(is, c5, mem, h2, done, w2 as nat);
    lemma_then(is, c, c5, c6, mem, (4 + j1) as nat, j2);
    crate::vm::nlrep::lemma_take_nl_bounds(s, true, Bsr::Unicode, a.1, w2 as nat);
    assert(kept_wrep(c6, c));
    ((4 + j1 + j2) as nat, c6)
}

/// The facts of the wide body ([`nlrepw_insns`]) from `btcert::bd`.
#[verifier::opaque]
pub(crate) open spec fn nlrepw_f(l: BtLay, mode: RepeatMode) -> Seq<Facts> {
    seq![super::btcert::bd()] + nlrw_loop_f() + seq![lp(), lp(), lp()] + nlrw_loop_f() + super::btnlrep::nlr_tail_f(
        l,
        mode == RepeatMode::Greedy,
    )
}

/// What the wide body's proof takes of its layout, as
/// `btnlrep::nlrep_cpre`, and its head at least 8 (past the exits).
pub(crate) open spec fn nlrepw_cpre(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q: int, mode: RepeatMode) -> bool {
    &&& lctx(is, fs, sh, l)
    &&& mode != RepeatMode::Lazy
    &&& 0 <= k
    &&& 8 <= q
    &&& at_code(is, q, nlrepw_insns(q, l, k, mode))
    &&& at_f(fs, q, nlrepw_f(l, mode))
    &&& super::btcert::rep_pre(fs, sh, l, q, nlrepw_len(l, mode), l.dw[k], if mode == RepeatMode::Greedy {
        l.site[k]
    } else {
        0
    }, l.heads[k + 2])
}

/// The wide body's parts at their places, with their facts.
#[verifier::spinoff_prover]
proof fn lemma_nlrepw_layout(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q: int, mode: RepeatMode)
    requires
        nlrepw_cpre(is, fs, sh, l, k, q, mode),
    ensures
        ({
            let d = l.dw[k] as u32;
            let h2 = nlw_h2(q);
            let done = nlw_done(q);
            let greedy = mode == RepeatMode::Greedy;
            &&& is[q] == (Insn::LdrBlk { t: 15, k: d }) && fs[q] == super::btcert::bd()
            &&& at_code(is, q + 1, nlrw_loop(q + 1, l.back)) && at_f(fs, q + 1, nlrw_loop_f())
            &&& is[q + 62] == (Insn::Mov { d: 17, s: 2 }) && is[q + 63] == (Insn::AddReg { d: 14, n: 17, m: 15 })
            &&& is[q + 64] == (Insn::LdrBlk { t: 15, k: (d + 1) as u32 })
            &&& fs[q + 62] == lp() && fs[q + 63] == lp() && fs[q + 64] == lp()
            &&& at_code(is, h2, nlrw_loop(h2, done)) && at_f(fs, h2, nlrw_loop_f())
            &&& at_code(is, done, super::btnlrep::nlr_tail(done, l, l.site[k], l.heads[k + 2], greedy))
            &&& at_f(fs, done, super::btnlrep::nlr_tail_f(l, greedy))
            &&& fs[h2] == lp() && fs[done] == lp() && fs[q + 1] == lp()
            &&& super::btnlrep::nlr_tail_f(l, greedy).len() == super::btnlrep::nlr_tail_len(l, greedy)
            &&& nlrepw_f(l, mode).len() == nlrepw_len(l, mode)
        }),
{
    let d = l.dw[k] as u32;
    let h2 = nlw_h2(q);
    let done = nlw_done(q);
    let greedy = mode == RepeatMode::Greedy;
    let a = seq![Insn::LdrBlk { t: 15, k: d }];
    let l1 = nlrw_loop(q + 1, l.back);
    let m = super::btnlrep::nlr_mid(d);
    let l2 = nlrw_loop(h2, done);
    let tl = super::btnlrep::nlr_tail(done, l, l.site[k], l.heads[k + 2], greedy);
    let fa = seq![super::btcert::bd()];
    let fl1 = nlrw_loop_f();
    let fm = seq![lp(), lp(), lp()];
    let ft = super::btnlrep::nlr_tail_f(l, greedy);
    lemma_nlrepw_len(q, l, k, mode);
    lemma_nlu2_f_len();
    reveal(nlrepw_f);
    super::btrun::lemma_snap_len(0, nv(l));
    assert(nlrepw_f(l, mode) == fa + fl1 + fm + fl1 + ft);
    lemma_at_code_split(is, q, a + l1 + m + l2, tl);
    lemma_at_code_split(is, q, a + l1 + m, l2);
    lemma_at_code_split(is, q, a + l1, m);
    lemma_at_code_split(is, q, a, l1);
    lemma_at_f_split(fs, q, fa + fl1 + fm + fl1, ft);
    lemma_at_f_split(fs, q, fa + fl1 + fm, fl1);
    lemma_at_f_split(fs, q, fa + fl1, fm);
    lemma_at_f_split(fs, q, fa, fl1);
    lemma_at(is, q, a, 0);
    assert(fs[q + 0] == fa[0]);
    lemma_at(is, q + 62, m, 0);
    lemma_at(is, q + 62, m, 1);
    lemma_at(is, q + 62, m, 2);
    assert(fs[q + 62 + 0] == fm[0] && fs[q + 62 + 1] == fm[1] && fs[q + 62 + 2] == fm[2]);
    assert(fs[q + 1 + 0] == fl1[0]);
    assert(fs[h2 + 0] == fl1[0]);
    assert(fs[done + 0] == ft[0]);
}

/// [`nlu2_f`]'s length, without its facts.
pub(crate) proof fn lemma_nlu2_f_len()
    ensures
        nlu2_f().len() == 58,
        nlrw_loop_f().len() == 61,
{
    reveal(nlu2_f);
}

/// The wide body's first word, the words between its loops, and a
/// possessive repeat's branch on are certified.
#[verifier::spinoff_prover]
proof fn lemma_nlrepw_cert_mid(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q: int, mode: RepeatMode)
    requires
        nlrepw_cpre(is, fs, sh, l, k, q, mode),
    ensures
        lok(is, fs, sh, q),
        forall|x: int| q + 62 <= x < nlw_h2(q) ==> #[trigger] lok(is, fs, sh, x),
        mode != RepeatMode::Greedy ==> lok(is, fs, sh, nlw_done(q)),
{
    let done = nlw_done(q);
    lemma_nlrepw_layout(is, fs, sh, l, k, q, mode);
    lemma_nlrepw_len(q, l, k, mode);
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 62));
    assert(lok(is, fs, sh, q + 63));
    assert(lok(is, fs, sh, q + 64));
    assert forall|x: int| q + 62 <= x < nlw_h2(q) implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == q + 62 || x == q + 63 || x == q + 64);
    }
    if mode != RepeatMode::Greedy {
        let tl = super::btnlrep::nlr_tail(done, l, l.site[k], l.heads[k + 2], false);
        lemma_at(is, done, tl, 0);
        assert(fs[done + 0] == super::btnlrep::nlr_tail_f(l, false)[0]);
        lemma_br(done, l.heads[k + 2]);
        assert(lok(is, fs, sh, done));
    }
}

/// A greedy repeat's words after the wide run are certified.
#[verifier::spinoff_prover]
proof fn lemma_nlrepw_cert_push(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q: int)
    requires
        nlrepw_cpre(is, fs, sh, l, k, q, RepeatMode::Greedy),
    ensures
        forall|x: int| nlw_done(q) <= x < q + nlrepw_len(l, RepeatMode::Greedy) ==> #[trigger] lok(is, fs, sh, x),
{
    let done = nlw_done(q);
    let st = l.site[k];
    let nh = l.heads[k + 2];
    let nx = done + 2 + push_len(l);
    lemma_nlrepw_layout(is, fs, sh, l, k, q, RepeatMode::Greedy);
    lemma_nlrepw_len(q, l, k, RepeatMode::Greedy);
    super::btrun::lemma_snap_len(0, nv(l));
    let c = seq![Insn::CmpReg { n: 2, m: 14 }, bc(done + 1, Cond::Ls, nx)];
    let pu = push_insns(done + 2, st, l);
    let e = seq![b_to(nx, nh)];
    let fc_ = seq![lp(), fx2f(lp())];
    let fp = super::btcert::push_f(l, lp());
    let fe = seq![hd()];
    assert(super::btnlrep::nlr_tail(done, l, st, nh, true) == c + pu + e);
    lemma_at_code_split(is, done, c + pu, e);
    lemma_at_code_split(is, done, c, pu);
    lemma_at_f_split(fs, done, fc_ + fp, fe);
    lemma_at_f_split(fs, done, fc_, fp);
    lemma_at(is, done, c, 0);
    lemma_at(is, done, c, 1);
    lemma_at(is, nx, e, 0);
    assert(fs[done + 0] == fc_[0] && fs[done + 1] == fc_[1]);
    assert(fs[done + 2 + 0] == fp[0]);
    assert(fs[nx + 0] == fe[0]);
    lemma_br(done + 1, nx);
    assert(lok(is, fs, sh, done));
    assert(lok(is, fs, sh, done + 1));
    super::btcert::lemma_push(is, fs, sh, l, done + 2, st, lp());
    super::btcert::lemma_b_hd(is, fs, sh, l, nx, nh, hd());
    assert forall|x: int| done <= x < q + nlrepw_len(l, RepeatMode::Greedy) implies #[trigger] lok(is, fs, sh, x) by {
        if x < done + 2 {
            assert(x == done || x == done + 1);
        } else if x < nx {
        } else {
            assert(x == nx);
        }
    }
}

/// The wide body at `q` from `btcert::bd` is certified (JS1, JS2), as
/// `btnlrep::lemma_nlrep_cert`: its loops by [`lemma_nlrw_loop_cert`].
pub(crate) proof fn lemma_nlrepw_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q: int, mode: RepeatMode)
    requires
        nlrepw_cpre(is, fs, sh, l, k, q, mode),
    ensures
        nlrepw_f(l, mode).len() == nlrepw_insns(q, l, k, mode).len(),
        forall|x: int| q <= x < q + nlrepw_insns(q, l, k, mode).len() ==> #[trigger] lok(is, fs, sh, x),
{
    let h2 = nlw_h2(q);
    let done = nlw_done(q);
    lemma_nlrepw_layout(is, fs, sh, l, k, q, mode);
    lemma_nlrepw_len(q, l, k, mode);
    lemma_nlrw_loop_cert(is, fs, sh, l, q + 1, l.back);
    lemma_nlrw_loop_cert(is, fs, sh, l, h2, done);
    lemma_nlrepw_cert_mid(is, fs, sh, l, k, q, mode);
    if mode == RepeatMode::Greedy {
        lemma_nlrepw_cert_push(is, fs, sh, l, k, q);
    }
    assert forall|x: int| q <= x < q + nlrepw_insns(q, l, k, mode).len() implies #[trigger] lok(is, fs, sh, x) by {
        if x == q {
        } else if x < q + 62 {
        } else if x < h2 {
        } else if x < done {
        } else {
        }
    }
}

/// JS7 of the wide body: its loops' (the `\R` units and a charge's one
/// call) and a greedy repeat's push its site id.
pub(crate) proof fn lemma_nlrepw_lowered(q: int, l: BtLay, k: int, mode: RepeatMode)
    requires
        nsites(l) <= 1023,
        mode == RepeatMode::Greedy ==> 0 <= l.site[k] < nsites(l),
    ensures
        super::btlowered::lowered(nlrepw_insns(q, l, k, mode), super::btlowered::cx(l)),
{
    let c = super::btlowered::cx(l);
    let d = l.dw[k] as u32;
    let done = nlw_done(q);
    let greedy = mode == RepeatMode::Greedy;
    reveal(nlrepw_insns);
    let a = seq![Insn::LdrBlk { t: 15, k: d }];
    let l1 = nlrw_loop(q + 1, l.back);
    let m = super::btnlrep::nlr_mid(d);
    let l2 = nlrw_loop(nlw_h2(q), done);
    let tl = super::btnlrep::nlr_tail(done, l, l.site[k], l.heads[k + 2], greedy);
    assert(super::btlowered::lowered(a, c));
    lemma_nlrw_loop_lowered(q + 1, l.back, c);
    assert(super::btlowered::lowered(m, c));
    lemma_nlrw_loop_lowered(nlw_h2(q), done, c);
    if greedy {
        let nx = done + 2 + push_len(l);
        let c0 = seq![Insn::CmpReg { n: 2, m: 14 }, bc(done + 1, Cond::Ls, nx)];
        let pu = push_insns(done + 2, l.site[k], l);
        let e = seq![b_to(nx, l.heads[k + 2])];
        assert(super::btlowered::lowered(c0, c));
        super::btlowered::lemma_push(done + 2, l.site[k], l);
        assert(super::btlowered::lowered(e, c));
        super::btlowered::lemma_cat(c0, pu, c);
        super::btlowered::lemma_cat(c0 + pu, e, c);
    } else {
        assert(super::btlowered::lowered(tl, c));
    }
    super::btlowered::lemma_cat(a, l1, c);
    super::btlowered::lemma_cat(a + l1, m, c);
    super::btlowered::lemma_cat(a + l1 + m, l2, c);
    super::btlowered::lemma_cat(a + l1 + m + l2, tl, c);
}

/// The wide body keeps the flags rule, on to its end, and starts at a
/// landing word.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_nlrepw_flags(is: Seq<Insn>, q: int, l: BtLay, k: int, mode: RepeatMode)
    requires
        super::btemit::flags::bctx(is, l),
        1 <= nv(l),
        0 <= q,
        0 <= k,
        k + 2 < l.heads.len(),
        l.chg[k + 2] > 0,
        at_code(is, q, nlrepw_insns(q, l, k, mode)),
    ensures
        super::op::aflags_in(is, q, q + nlrepw_insns(q, l, k, mode).len()),
        super::op::land(is[q]),
{
    let d = l.dw[k] as u32;
    let h2 = nlw_h2(q);
    let done = nlw_done(q);
    let greedy = mode == RepeatMode::Greedy;
    let nh = l.heads[k + 2];
    lemma_nlrepw_len(q, l, k, mode);
    lemma_nlrepw_parts(is, q, l, k, mode);
    let a = seq![Insn::LdrBlk { t: 15, k: d }];
    let l1 = nlrw_loop(q + 1, l.back);
    let m = super::btnlrep::nlr_mid(d);
    let l2 = nlrw_loop(h2, done);
    let tl = super::btnlrep::nlr_tail(done, l, l.site[k], nh, greedy);
    lemma_at_code_split(is, q, a + l1 + m + l2, tl);
    lemma_at_code_split(is, q, a + l1 + m, l2);
    lemma_at_code_split(is, q, a + l1, m);
    lemma_at_code_split(is, q, a, l1);
    lemma_at(is, q, a, 0);
    lemma_at(is, q + 62, m, 0);
    lemma_at(is, q + 62, m, 1);
    lemma_at(is, q + 62, m, 2);
    assert(super::emit::flags::lab(is, nh));
    assert(super::emit::flags::lab(is, q + 62));
    super::btnlrep::lemma_nlr_tail_flags(is, done, l, l.site[k], nh, greedy);
    assert(super::emit::flags::lab(is, done));
    lemma_nlrw_loop_flags(is, q + 1, l.back);
    lemma_nlrw_loop_flags(is, h2, done);
    assert(super::op::aflag_at(is, q));
    assert(super::op::aflag_at(is, q + 62));
    assert(super::op::aflag_at(is, q + 63));
    assert(super::op::aflag_at(is, q + 64));
    assert forall|x: int| q <= x < q + nlrepw_len(l, mode) implies #[trigger] super::op::aflag_at(is, x) by {
        if x == q {
        } else if x < q + 62 {
        } else if x < h2 {
            assert(x == q + 62 || x == q + 63 || x == q + 64);
        } else if x < done {
        } else {
        }
    }
}

/// [`nlrepv_insns`]' JS7 (`btlowered::lemma_tmpl`'s arm).
pub(crate) proof fn lemma_nlrepv_lowered(q: int, l: BtLay, k: int, mode: RepeatMode, uni: bool)
    requires
        nsites(l) <= 1023,
        mode == RepeatMode::Greedy ==> 0 <= l.site[k] < nsites(l),
    ensures
        super::btlowered::lowered(nlrepv_insns(q, l, k, mode, uni), super::btlowered::cx(l)),
{
    reveal(nlrepv_insns);
    if uni {
        lemma_nlrepw_lowered(q, l, k, mode);
    } else {
        super::btnlrep::lemma_nlrep_lowered(q, l, k, mode, false);
    }
}

/// [`nlrepv_insns`]' flags rule (`btemit::flags::lemma_body`'s arm).
pub(crate) proof fn lemma_nlrepv_flags(is: Seq<Insn>, q: int, l: BtLay, k: int, mode: RepeatMode, uni: bool)
    requires
        super::btemit::flags::bctx(is, l),
        1 <= nv(l),
        0 <= q,
        0 <= k,
        k + 2 < l.heads.len(),
        l.chg[k + 2] > 0,
        at_code(is, q, nlrepv_insns(q, l, k, mode, uni)),
    ensures
        super::op::aflags_in(is, q, q + nlrepv_insns(q, l, k, mode, uni).len()),
        super::op::land(is[q]),
{
    reveal(nlrepv_insns);
    if uni {
        lemma_nlrepw_flags(is, q, l, k, mode);
    } else {
        super::btnlrep::lemma_nlrep_flags(is, q, l, k, mode, false);
    }
}

/// Appends the wide body at `q` to `out` ([`nlrepw_insns`] unfolded, as
/// `btnlrep::nlrep_seq_b`; [`nlrepw_body_b`] calls it).
pub(crate) fn nlrepw_seq_b(out: &mut Ops, q: usize, d: u32, greedy: bool, site: u32, nh: usize, l: &BtLayout)
    requires
        q < 0x0800_0010,
        d < 0x1000,
        nh < 0x0800_0000,
        l.back < 0x1000_0000,
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        l.fb < 0x1000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + (seq![Insn::LdrBlk { t: 15, k: d }] + nlrw_loop(q + 1, l.back as int)
            + super::btnlrep::nlr_mid(d) + nlrw_loop(nlw_h2(q as int), nlw_done(q as int)) + super::btnlrep::nlr_tail(
            nlw_done(q as int),
            l.lay(),
            site as int,
            nh as int,
            greedy,
        )),
{
    let ghost s0 = old(out)@;
    out.push(Op::LoadBlk { t: 15, k: d });
    nlrw_loop_b(out, q + 1, l.back);
    let ghost o1 = out@;
    out.push(Op::Mov { d: 17, s: 2 });
    out.push(Op::AddReg { d: 14, n: 17, m: 15 });
    out.push(Op::LoadBlk { t: 15, k: d + 1 });
    let ghost o2 = out@;
    assert(o2 =~= o1 + super::btnlrep::nlr_mid(d));
    nlrw_loop_b(out, q + 65, q + 126);
    super::btnlrep::nlr_tail_b(out, q + 126, l, site, nh, greedy);
    assert(out@ =~= s0 + (seq![Insn::LdrBlk { t: 15, k: d }] + nlrw_loop(q + 1, l.back as int)
        + super::btnlrep::nlr_mid(d) + nlrw_loop(nlw_h2(q as int), nlw_done(q as int)) + super::btnlrep::nlr_tail(
        nlw_done(q as int),
        l.lay(),
        site as int,
        nh as int,
        greedy,
    )));
}

// ---- The wide resume: `btnlrep::nlrep_res_insns` with `btnlru::nlru_give` ----

/// The wide resume's words.
pub(crate) open spec fn nlrepw_res_len(l: BtLay) -> int {
    49 + push_len(l)
}

/// The resume template of a greedy `RepeatOne` over the view's `NlWide`
/// at `k`, at `q0` (its site's resume): the step's charge, the give-back
/// of one UTF `\R` (`btnlru::nlru_give`), the frame again, and on to the
/// head after the item.
#[verifier::opaque]
pub(crate) open spec fn nlrepw_res_insns(q0: int, l: BtLay, k: int) -> Seq<Insn> {
    let q = q0 + 2;
    let cont = q + 46 + push_len(l);
    chg_insns(q0, 1) + super::btnlru::nlru_give(q, cont) + push_insns(q + 46, l.site[k], l) + seq![
        b_to(cont, l.heads[k + 2]),
    ]
}

/// [`nlrepw_res_insns`] unfolded, and its length.
pub(crate) proof fn lemma_nlrepw_res_len(q0: int, l: BtLay, k: int)
    requires
        0 <= nv(l),
    ensures
        nlrepw_res_insns(q0, l, k) == chg_insns(q0, 1) + super::btnlru::nlru_give(q0 + 2, q0 + 48 + push_len(l))
            + push_insns(q0 + 48, l.site[k], l) + seq![b_to(q0 + 48 + push_len(l), l.heads[k + 2])],
        nlrepw_res_insns(q0, l, k).len() == nlrepw_res_len(l),
        push_insns(q0 + 48, l.site[k], l).len() == push_len(l),
        super::btnlru::nlru_give(q0 + 2, q0 + 48 + push_len(l)).len() == 46,
{
    reveal(nlrepw_res_insns);
    reveal(super::btnlru::nlru_give);
    super::btrun::lemma_snap_len(0, nv(l));
}

/// The wide resume's facts ([`nlrepw_res_insns`]) from `btcert::rs`.
#[verifier::opaque]
pub(crate) open spec fn nlrepw_res_f(l: BtLay) -> Seq<Facts> {
    super::btcert::chg_f(1, super::btcert::rs()) + super::btnlru::nlru_f() + super::btcert::push_f(l, super::btcert::bd())
        + seq![super::btcert::rs()]
}

/// What the wide resume's proof takes of its layout, as
/// `btnlrep::nlrep_res_cpre`.
pub(crate) open spec fn nlrepw_res_cpre(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q0: int) -> bool {
    &&& lctx(is, fs, sh, l)
    &&& l.back < q0
    &&& 0 <= l.site[k] < 0x400
    &&& at_code(is, q0, nlrepw_res_insns(q0, l, k))
    &&& at_f(fs, q0, nlrepw_res_f(l))
    &&& q0 + nlrepw_res_len(l) <= is.len()
    &&& 0 <= l.heads[k + 2] < is.len()
    &&& fs[l.heads[k + 2]] == hd()
}

/// The wide resume at `q0` is certified (JS1, JS2): its charge pays for
/// the position's moves back and for the branch on.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_nlrepw_res_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q0: int)
    requires
        nlrepw_res_cpre(is, fs, sh, l, k, q0),
    ensures
        nlrepw_res_f(l).len() == nlrepw_res_insns(q0, l, k).len(),
        nlrepw_res_f(l)[0] == super::btcert::rs(),
        forall|x: int| q0 <= x < q0 + nlrepw_res_insns(q0, l, k).len() ==> #[trigger] lok(is, fs, sh, x),
{
    let q = q0 + 2;
    let cont = q + 46 + push_len(l);
    let st = l.site[k];
    let nh = l.heads[k + 2];
    lemma_nlrepw_res_len(q0, l, k);
    reveal(nlrepw_res_f);
    let ch = chg_insns(q0, 1);
    let gv = super::btnlru::nlru_give(q, cont);
    let pu = push_insns(q + 46, st, l);
    let e = seq![b_to(cont, nh)];
    let fch = super::btcert::chg_f(1, super::btcert::rs());
    let fg = super::btnlru::nlru_f();
    let fp = super::btcert::push_f(l, super::btcert::bd());
    let fe = seq![super::btcert::rs()];
    assert(fg.len() == 46 && fg[0] == super::btcert::bd()) by {
        reveal(super::btnlru::nlru_f);
    }
    lemma_at_code_split(is, q0, ch + gv + pu, e);
    lemma_at_code_split(is, q0, ch + gv, pu);
    lemma_at_code_split(is, q0, ch, gv);
    lemma_at_f_split(fs, q0, fch + fg + fp, fe);
    lemma_at_f_split(fs, q0, fch + fg, fp);
    lemma_at_f_split(fs, q0, fch, fg);
    assert(fs[q + 0] == fg[0]);
    assert(fs[q + 46 + 0] == fp[0]);
    assert(fs[cont + 0] == fe[0]);
    super::btcert::lemma_chg(is, fs, sh, l, q0, 1, super::btcert::rs());
    super::btnlru::lemma_nlru_give_cert(is, fs, sh, l, q, cont);
    super::btcert::lemma_push(is, fs, sh, l, q + 46, st, super::btcert::bd());
    lemma_at(is, cont, e, 0);
    super::btcert::lemma_b_hd(is, fs, sh, l, cont, nh, super::btcert::rs());
    assert forall|x: int| q0 <= x < q0 + nlrepw_res_insns(q0, l, k).len() implies #[trigger] lok(is, fs, sh, x) by {
        if x < q {
        } else if x < q + 46 {
        } else if x < cont {
        } else {
            assert(x == cont);
        }
    }
}

/// JS7 of the wide resume: the give-back's units and its push's site id.
pub(crate) proof fn lemma_nlrepw_res_lowered(q0: int, l: BtLay, k: int)
    requires
        nsites(l) <= 1023,
        0 <= l.site[k] < nsites(l),
    ensures
        super::btlowered::lowered(nlrepw_res_insns(q0, l, k), super::btlowered::cx(l)),
{
    let c = super::btlowered::cx(l);
    let q = q0 + 2;
    let cont = q + 46 + push_len(l);
    reveal(nlrepw_res_insns);
    let ch = chg_insns(q0, 1);
    let gv = super::btnlru::nlru_give(q, cont);
    let pu = push_insns(q + 46, l.site[k], l);
    let e = seq![b_to(cont, l.heads[k + 2])];
    assert(super::btlowered::lowered(ch, c));
    super::btnlru::lemma_nlru_lowered(q, cont, c);
    super::btlowered::lemma_push(q + 46, l.site[k], l);
    assert(super::btlowered::lowered(e, c));
    super::btlowered::lemma_cat(ch, gv, c);
    super::btlowered::lemma_cat(ch + gv, pu, c);
    super::btlowered::lemma_cat(ch + gv + pu, e, c);
}

/// The wide resume keeps the flags rule, on to its end, and starts at a
/// landing word (its charge).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_nlrepw_res_flags(is: Seq<Insn>, q0: int, l: BtLay, k: int)
    requires
        super::btemit::flags::bctx(is, l),
        1 <= nv(l),
        0 <= q0,
        0 <= k,
        k + 2 < l.heads.len(),
        l.chg[k + 2] > 0,
        at_code(is, q0, nlrepw_res_insns(q0, l, k)),
    ensures
        super::op::aflags_in(is, q0, q0 + nlrepw_res_insns(q0, l, k).len()),
        super::op::land(is[q0]),
{
    let q = q0 + 2;
    let cont = q + 46 + push_len(l);
    let nh = l.heads[k + 2];
    lemma_nlrepw_res_len(q0, l, k);
    let ch = chg_insns(q0, 1);
    let gv = super::btnlru::nlru_give(q, cont);
    let pu = push_insns(q + 46, l.site[k], l);
    let e = seq![b_to(cont, nh)];
    lemma_at_code_split(is, q0, ch + gv + pu, e);
    lemma_at_code_split(is, q0, ch + gv, pu);
    lemma_at_code_split(is, q0, ch, gv);
    super::btemit::flags::lemma_chg(is, q0, 1);
    super::btemit::flags::lemma_push(is, q + 46, l.site[k], l);
    lemma_at(is, cont, e, 0);
    assert(super::emit::flags::lab(is, nh));
    assert(super::emit::flags::lab(is, cont));
    super::btnlru::lemma_nlru_flags(is, l, q, cont);
    super::emit::lemma_f26(cont, nh);
    assert(super::op::aflag_at(is, cont));
    assert forall|x: int| q0 <= x < q0 + nlrepw_res_len(l) implies #[trigger] super::op::aflag_at(is, x) by {
        if x < q {
        } else if x < q + 46 {
        } else if x < cont {
        } else {
            assert(x == cont);
        }
    }
}

/// Appends the wide resume at `q0` to `out`, of site `site`, on to `nh`
/// ([`nlrepw_res_insns`] unfolded; [`nlrepw_res_b`] calls it).
pub(crate) fn nlrepw_res_seq_b(out: &mut Ops, q0: usize, site: u32, nh: usize, l: &BtLayout)
    requires
        q0 < 0x0800_0000,
        nh < 0x0800_0000,
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        l.fb < 0x1000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + (chg_insns(q0 as int, 1) + super::btnlru::nlru_give(
            q0 + 2,
            q0 + 48 + push_len(l.lay()),
        ) + push_insns(q0 + 48, site as int, l.lay()) + seq![b_to(q0 + 48 + push_len(l.lay()), nh as int)]),
{
    let ghost s0 = old(out)@;
    let plen = 11 + 2 * (super::btvalidate::nv_x(l) as usize);
    proof {
        super::btrun::lemma_snap_len(0, nv(l.lay()));
    }
    assert(plen as int == push_len(l.lay()));
    let cont = q0 + 48 + plen;
    super::btvalidate::chg_b(out, q0, 1);
    super::btnlru::nlru_give_b(out, q0 + 2, cont);
    super::btvalidate::push_b(out, q0 + 48, site, l);
    out.push(b_to_x(cont, nh));
    assert(out@ =~= s0 + (chg_insns(q0 as int, 1) + super::btnlru::nlru_give(q0 + 2, q0 + 48 + push_len(l.lay()))
        + push_insns(q0 + 48, site as int, l.lay()) + seq![b_to(q0 + 48 + push_len(l.lay()), nh as int)]));
}

// ---- JS3': the wide body against the state model ----

/// Two UTF runs that want more `\R`s than the window from `x` holds are
/// the same run (`btnlrep::lemma_take_nl_long` in UTF mode).
proof fn lemma_take_nlw_long(s: Seq<u8>, x: int, a: nat, b: nat)
    requires
        0 <= x <= s.len(),
        s.len() - x < a,
        s.len() - x < b,
    ensures
        take_nl(s, true, Bsr::Unicode, x, a) == take_nl(s, true, Bsr::Unicode, x, b),
{
    if a <= b {
        crate::vm::nlrep::lemma_take_nl_width(s, true, Bsr::Unicode, x, b);
        crate::vm::nlrep::lemma_take_nl_prefix(s, true, Bsr::Unicode, x, a, b);
    } else {
        crate::vm::nlrep::lemma_take_nl_width(s, true, Bsr::Unicode, x, a);
        crate::vm::nlrep::lemma_take_nl_prefix(s, true, Bsr::Unicode, x, b, a);
    }
}

/// `nrep_start`'s UTF run in the wide body's two parts
/// (`btnlrep::lemma_nlrep_take` in UTF mode).
proof fn lemma_nlrepw_take(s: Seq<u8>, pos: int, min: u32, max: u32, mode: RepeatMode)
    requires
        min <= max,
        mode != RepeatMode::Lazy,
        0 <= pos <= s.len(),
        s.len() < usize::MAX,
        s.len() < 0x8000_0000_0000_0000,
    ensures
        ({
            let a = take_nl(s, true, Bsr::Unicode, pos, min as nat);
            let run = take_nl(s, true, Bsr::Unicode, pos, crate::vm::spec::rep_want(min, max, mode));
            &&& a.0 <= min
            &&& (a.0 < min) == (run.0 < min)
            &&& a.0 == min ==> pos <= a.1 <= s.len()
            &&& pos <= run.1 <= s.len()
            &&& a.0 == min ==> take_nl(s, true, Bsr::Unicode, a.1, super::btsim::rep_data(min, max, RepeatMode::Lazy) as nat).1
                == run.1
        }),
{
    let u = Bsr::Unicode;
    let want = crate::vm::spec::rep_want(min, max, mode);
    let a = take_nl(s, true, u, pos, min as nat);
    crate::vm::nlrep::lemma_take_nl_bounds(s, true, u, pos, min as nat);
    crate::vm::nlrep::lemma_take_nl_width(s, true, u, pos, min as nat);
    assert(min <= want);
    crate::vm::nlrep::lemma_take_nl_prefix(s, true, u, pos, min as nat, want);
    crate::vm::nlrep::lemma_take_nl_bounds(s, true, u, pos, want);
    crate::vm::nlrep::lemma_take_nl_width(s, true, u, pos, want);
    if a.0 == min {
        crate::vm::nlrep::lemma_take_nl_split(s, true, u, pos, min as nat, want);
        if max == u32::MAX {
            assert(a.1 - pos >= min);
            lemma_take_nlw_long(s, a.1, (want - min) as nat, super::btsim::rep_data(min, max, RepeatMode::Lazy) as nat);
        }
    }
}

/// `btsim::inst_ok` of a `RepeatOne` over the view's `NlWide` at `k`:
/// `btnlrep::nlrep_ok` under either `\R` convention, with the bail class
/// allowed (a UTF program's layout has it), in a layout with verbs
/// (`vm::spec_nl::plain_nl` asks `nlw_free`, so its answers are over
/// `vm_run_cv`), and with no recursion (`btutf_rec::cv_okr` refuses a
/// repeated `NlWide`; `btutf::cv_okl` takes it).
pub(crate) open spec fn nlrepw_ok(p: Program<u8>, l: BtLay, k: int) -> bool {
    let (min, max, mode) = super::btrep::rep_args(p.insts@[k]);
    &&& l.verbs
    &&& crate::vm::spec::no_recurse(p)
    &&& mode != RepeatMode::Lazy
    &&& min <= max
    &&& super::btsim::data_at(l, l.dw[k], min as int)
    &&& super::btsim::data_at(l, l.dw[k] + 1, super::btsim::rep_data(min, max, RepeatMode::Lazy))
    &&& if mode == RepeatMode::Possessive {
        l.site[k] == -1
    } else {
        0 <= l.site[k] < nsites(l)
    }
}

/// A `RepeatOne` over the view's `NlWide` laid out with its templates:
/// `btnlrep::nlrep_code` with [`nlrepv_insns`] and [`nlrepw_res_insns`],
/// and the bail class allowed (a UTF program's code has it, `btcall`).
pub(crate) open spec fn nlrepw_code(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int) -> bool {
    let (min, max, mode) = super::btrep::rep_args(p.insts@[k]);
    let q = l.heads[k] + super::btsim::chg_len(l.chg[k]);
    &&& 0 <= k
    &&& k + 2 < p.insts@.len()
    &&& p.insts@[k] is RepeatOne
    &&& p.insts@[k + 1] is NlWide
    &&& mode != RepeatMode::Lazy
    &&& min <= max
    &&& l.chg[k + 2] > 0
    &&& super::btsim::data_at(l, l.dw[k], min as int)
    &&& super::btsim::data_at(l, l.dw[k] + 1, super::btsim::rep_data(min, max, RepeatMode::Lazy))
    &&& at_code(is, q, nlrepv_insns(q, l, k, mode, super::btnl::nl_uni(p)))
    &&& (mode == RepeatMode::Possessive) == (l.site[k] == -1)
    &&& mode == RepeatMode::Greedy ==> 0 <= l.site[k] < nsites(l) && l.sitek[l.site[k]] == k && at_code(
        is,
        l.res[l.site[k]],
        nlrepw_res_insns(l.res[l.site[k]], l, k),
    )
}

/// The wide body (past its head's charge) steps as `vm_run_cs` does
/// (JS3', as `btnlrep::lemma_nlrep_go`): `nrep_start`'s UTF run, short of
/// the minimum to the backtrack routine; else on after the item at the
/// run's end, a greedy repeat with `rep_choice`'s frame when the end is
/// past the floor; or the bail exit on a near miss with no call left.
/// With the bail class it keeps the read set: `btutf::reads_ascii` of a
/// repeat of `NlWide` is the reads of where its answer goes. Under
/// `PCRE2_BSR_ANYCRLF` the body is `btnlrep`'s ([`lemma_nlrepw_go_crlf`]).
pub(crate) proof fn lemma_nlrepw_go(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    c: Bm,
    cfg: crate::vm::spec::Config,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
) -> (w: super::btnative::Way)
    requires
        super::btsim::bt_code(is, p, l),
        super::btnative::at_body(c, mem, p, l, v, cfg, st, f),
        nlrepw_code(is, p, l, cfg.pc),
    ensures
        super::btnative::way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
{
    if super::btnl::nl_uni(p) {
        lemma_nlrepw_go_u(is, mem, p, l, v, c, cfg, st, f)
    } else {
        lemma_nlrepw_go_crlf(is, mem, p, l, v, c, cfg, st, f)
    }
}

/// [`lemma_nlrepw_go`] under `PCRE2_BSR_ANYCRLF`: `btnlrep`'s body
/// (`lemma_nlrep_run`) runs `take_nl` outside UTF mode, which is the
/// view's UTF run ([`lemma_take_nl_crlf`]); it has no bail exit but the
/// frame's push.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_nlrepw_go_crlf(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    c: Bm,
    cfg: crate::vm::spec::Config,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
) -> (w: super::btnative::Way)
    requires
        super::btsim::bt_code(is, p, l),
        super::btnative::at_body(c, mem, p, l, v, cfg, st, f),
        nlrepw_code(is, p, l, cfg.pc),
        !super::btnl::nl_uni(p),
    ensures
        super::btnative::way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
{
    use super::btnative::{Nx, Way};
    hide(super::btnative::stack_enc);
    let k = cfg.pc;
    let q = c.m.pc;
    let pos = cfg.pos;
    let s = v.s;
    let bsr = p.bsr;
    assert(bsr == Bsr::AnyCrLf);
    reveal(nlrepv_insns);
    let (min, max, mode) = super::btrep::rep_args(p.insts@[k]);
    super::btnative::lemma_charges(p, l, k);
    let dw = l.dw[k];
    let w2 = super::btsim::rep_data(min, max, RepeatMode::Lazy);
    assert(c.blk[super::btsim::d0(l) + (dw - super::btsim::d0(l))] == l.data[dw - super::btsim::d0(l)]);
    assert(c.blk[super::btsim::d0(l) + (dw + 1 - super::btsim::d0(l))] == l.data[dw + 1 - super::btsim::d0(l)]);
    let (j0, c1) = super::btnlrep::lemma_nlrep_run(is, c, mem, l, k, q, mode, bsr, min, w2);
    super::btnlrep::lemma_nlrep_parts(is, q, l, k, mode, false);
    let f1 = (f - 1) as nat;
    let t = super::btnative::run_t(p, l, v, mem, cfg, st, f);
    super::btnlrep::lemma_vm_nlrep(p, l, v, mem, cfg, st, f);
    super::btnlrep::lemma_nlrep_take(s, bsr, pos, min, max, mode);
    let want = crate::vm::spec::rep_want(min, max, mode);
    lemma_take_nl_crlf(s, pos, min as nat);
    lemma_take_nl_crlf(s, pos, want);
    let r = crate::vm::nlrep::nrep_start(p, s, k, pos, min, max, mode);
    super::btrep::lemma_vm_rep_cs(p, l, v, mem, cfg, r, st, f1);
    assert(crate::vm::nlrep::nl_rep(p, k));
    assert(crate::vm::nlrep::nl_utf(p, k));
    // The read set: a repeat of `NlWide` reads as its answer's.
    assert(l.bail ==> super::btutf::reads_ascii(p, v, cfg, st, f) == super::btutf::reads_rep(p, v, cfg, r, st, f1)) by {
        reveal_with_fuel(super::btutf::reads_ascii, 1);
        assert(crate::vm::nlrep::nlw_rep(p, k));
    }
    super::btutf::lemma_reads_rep_c(p, v, cfg, r, st, f1);
    assert(super::btnative::rel_core(c1, mem, p, l, v, st));
    let a = take_nl(s, false, bsr, pos, min as nat);
    if a.0 < min {
        assert(r == crate::vm::spec::RepNext::Fail);
        return Way { j: j0, e: c1, nx: Nx::Back(st, f1) };
    }
    let run = take_nl(s, false, bsr, pos, want);
    let floor = a.1;
    let ch = crate::vm::spec::rep_choice(k, run.1, floor, min, max, mode);
    assert(r == crate::vm::spec::RepNext::Go(run.1, ch));
    let cfg2 = crate::vm::spec::moved(cfg, k + 2, run.1);
    super::btnative::lemma_moved_vars(c.blk, l, cfg, k + 2, run.1);
    let done = super::btnlrep::nlr_done(q, false);
    if mode == RepeatMode::Greedy {
        let nx = done + 2 + push_len(l);
        let t1 = seq![Insn::CmpReg { n: 2, m: 14 }, bc(done + 1, Cond::Ls, nx)];
        lemma_at(is, done, t1, 0);
        lemma_s_cmpreg(is, c1, mem, 2, 14);
        let c2 = exec_b(is, c1, mem, 1)->0;
        lemma_at(is, done, t1, 1);
        lemma_s_bc(is, c2, mem, Cond::Ls, nx);
        let c3 = exec_b(is, c2, mem, 1)->0;
        lemma_then(is, c, c1, c2, mem, j0, 1);
        lemma_then(is, c, c2, c3, mem, j0 + 1, 1);
        assert(super::btnative::rel_core(c3, mem, p, l, v, st));
        if run.1 <= floor {
            assert(ch is None);
            let w2 = super::btrep::lemma_rep_cont(is, mem, p, l, v, c3, st, k, cfg2, f1);
            return super::btnative::lemma_way_after(is, mem, p, l, v, c, c3, j0 + 2, w2, t);
        }
        let y = crate::vm::spec::moved(cfg, k, run.1);
        super::btnative::lemma_moved_vars(c.blk, l, cfg, k, run.1);
        let (jp, c4) = super::btrep::lemma_rep_push(is, mem, p, l, v, c3, st, k, y, floor, done + 2);
        lemma_then(is, c, c3, c4, mem, j0 + 2, jp);
        if c4.m.pc == bail_pc() {
            return Way { j: j0 + 2 + jp, e: c4, nx: Nx::Bail };
        }
        let st2 = st.push(crate::vm::spec::ChoiceC::Rep(y, floor));
        assert(crate::vm::spec::push_lift(st, ch, cfg) == st2);
        let w2 = super::btrep::lemma_rep_cont(is, mem, p, l, v, c4, st2, k, cfg2, f1);
        super::btnative::lemma_way_after(is, mem, p, l, v, c, c4, j0 + 2 + jp, w2, t)
    } else {
        assert(ch is None);
        let w2 = super::btrep::lemma_rep_cont(is, mem, p, l, v, c1, st, k, cfg2, f1);
        super::btnative::lemma_way_after(is, mem, p, l, v, c, c1, j0, w2, t)
    }
}

/// [`lemma_nlrepw_go`] under `PCRE2_BSR_UNICODE`: the wide body.
#[verifier::spinoff_prover]
proof fn lemma_nlrepw_go_u(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    c: Bm,
    cfg: crate::vm::spec::Config,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
) -> (w: super::btnative::Way)
    requires
        super::btsim::bt_code(is, p, l),
        super::btnative::at_body(c, mem, p, l, v, cfg, st, f),
        nlrepw_code(is, p, l, cfg.pc),
        super::btnl::nl_uni(p),
    ensures
        super::btnative::way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
{
    use super::btnative::{Nx, Way};
    hide(super::btnative::stack_enc);
    let k = cfg.pc;
    let q = c.m.pc;
    let pos = cfg.pos;
    let s = v.s;
    reveal(nlrepv_insns);
    let (min, max, mode) = super::btrep::rep_args(p.insts@[k]);
    super::btnative::lemma_charges(p, l, k);
    let dw = l.dw[k];
    let w2 = super::btsim::rep_data(min, max, RepeatMode::Lazy);
    assert(c.blk[super::btsim::d0(l) + (dw - super::btsim::d0(l))] == l.data[dw - super::btsim::d0(l)]);
    assert(c.blk[super::btsim::d0(l) + (dw + 1 - super::btsim::d0(l))] == l.data[dw + 1 - super::btsim::d0(l)]);
    let (j0, c1) = lemma_nlrepw_run(is, c, mem, l, k, q, mode, min, w2);
    lemma_nlrepw_parts(is, q, l, k, mode);
    let f1 = (f - 1) as nat;
    let t = super::btnative::run_t(p, l, v, mem, cfg, st, f);
    super::btnlrep::lemma_vm_nlrep(p, l, v, mem, cfg, st, f);
    lemma_nlrepw_take(s, pos, min, max, mode);
    let r = crate::vm::nlrep::nrep_start(p, s, k, pos, min, max, mode);
    super::btrep::lemma_vm_rep_cs(p, l, v, mem, cfg, r, st, f1);
    assert(crate::vm::nlrep::nl_rep(p, k));
    assert(crate::vm::nlrep::nl_utf(p, k));
    // The read set: a repeat of `NlWide` reads as its answer's.
    assert(l.bail ==> super::btutf::reads_ascii(p, v, cfg, st, f) == super::btutf::reads_rep(p, v, cfg, r, st, f1)) by {
        reveal_with_fuel(super::btutf::reads_ascii, 1);
        assert(crate::vm::nlrep::nlw_rep(p, k));
    }
    super::btutf::lemma_reads_rep_c(p, v, cfg, r, st, f1);
    if c1.m.pc == bail_pc() {
        return Way { j: j0, e: c1, nx: Nx::Bail };
    }
    assert(super::btnative::rel_core(c1, mem, p, l, v, st));
    let a = take_nl(s, true, Bsr::Unicode, pos, min as nat);
    if a.0 < min {
        assert(r == crate::vm::spec::RepNext::Fail);
        return Way { j: j0, e: c1, nx: Nx::Back(st, f1) };
    }
    let run = take_nl(s, true, Bsr::Unicode, pos, crate::vm::spec::rep_want(min, max, mode));
    let floor = a.1;
    let ch = crate::vm::spec::rep_choice(k, run.1, floor, min, max, mode);
    assert(r == crate::vm::spec::RepNext::Go(run.1, ch));
    let cfg2 = crate::vm::spec::moved(cfg, k + 2, run.1);
    super::btnative::lemma_moved_vars(c.blk, l, cfg, k + 2, run.1);
    let done = nlw_done(q);
    if mode == RepeatMode::Greedy {
        let nx = done + 2 + push_len(l);
        let t1 = seq![Insn::CmpReg { n: 2, m: 14 }, bc(done + 1, Cond::Ls, nx)];
        lemma_at(is, done, t1, 0);
        lemma_s_cmpreg(is, c1, mem, 2, 14);
        let c2 = exec_b(is, c1, mem, 1)->0;
        lemma_at(is, done, t1, 1);
        lemma_s_bc(is, c2, mem, Cond::Ls, nx);
        let c3 = exec_b(is, c2, mem, 1)->0;
        lemma_then(is, c, c1, c2, mem, j0, 1);
        lemma_then(is, c, c2, c3, mem, j0 + 1, 1);
        assert(super::btnative::rel_core(c3, mem, p, l, v, st));
        if run.1 <= floor {
            assert(ch is None);
            let w2 = super::btrep::lemma_rep_cont(is, mem, p, l, v, c3, st, k, cfg2, f1);
            return super::btnative::lemma_way_after(is, mem, p, l, v, c, c3, j0 + 2, w2, t);
        }
        let y = crate::vm::spec::moved(cfg, k, run.1);
        super::btnative::lemma_moved_vars(c.blk, l, cfg, k, run.1);
        let (jp, c4) = super::btrep::lemma_rep_push(is, mem, p, l, v, c3, st, k, y, floor, done + 2);
        lemma_then(is, c, c3, c4, mem, j0 + 2, jp);
        if c4.m.pc == bail_pc() {
            return Way { j: j0 + 2 + jp, e: c4, nx: Nx::Bail };
        }
        let st2 = st.push(crate::vm::spec::ChoiceC::Rep(y, floor));
        assert(crate::vm::spec::push_lift(st, ch, cfg) == st2);
        let w2 = super::btrep::lemma_rep_cont(is, mem, p, l, v, c4, st2, k, cfg2, f1);
        super::btnative::lemma_way_after(is, mem, p, l, v, c, c4, j0 + 2 + jp, w2, t)
    } else {
        assert(ch is None);
        let w2 = super::btrep::lemma_rep_cont(is, mem, p, l, v, c1, st, k, cfg2, f1);
        super::btnative::lemma_way_after(is, mem, p, l, v, c, c1, j0, w2, t)
    }
}

/// `nrep_back`'s greedy arm for a repeat of the view's `NlWide`, in
/// either mode: stuck at or below the floor, else on at the give-back
/// (one character back, `back_char_spec`, and the CR of a CRLF too), with
/// the frame again while above the floor (`btnlru::lemma_nrep_back_nlu`
/// for `NlWide`, whose give-back is `nlrep::wide_back`).
pub(crate) proof fn lemma_nrep_back_nlw(p: Program<u8>, s: Seq<u8>, k: int, pos: int, aux: int)
    requires
        crate::vm::nlrep::nl_rep(p, k),
        p.insts@[k + 1] is NlWide,
        p.insts@[k] matches Inst::RepeatOne { mode, .. } && mode == RepeatMode::Greedy,
        0 <= aux,
        pos <= s.len(),
    ensures
        pos <= aux ==> crate::vm::nlrep::nrep_back(p, s, k, pos, aux) == crate::vm::spec::RepNext::Stuck,
        pos > aux ==> ({
            let b = crate::vm::spec::back_char_spec(s, pos - 1, aux);
            let g = if crate::vm::nlrep::lf_after_cr(s, aux, b) {
                b - 1
            } else {
                b
            };
            &&& aux <= b < pos
            &&& crate::vm::nlrep::nrep_back(p, s, k, pos, aux) == crate::vm::spec::RepNext::Go(
                g,
                if g > aux {
                    Some(crate::vm::spec::Choice::Rep(k, g, aux))
                } else {
                    None
                },
            )
        }),
{
    if pos > aux {
        let b = crate::vm::spec::back_char_spec(s, pos - 1, aux);
        super::btnlru::lemma_back_char_range(s, pos - 1, aux);
        assert(crate::vm::nlrep::wide_back(s, pos, aux) == Some(b));
        assert(crate::vm::nlrep::nl_back1(p, s, p.insts@[k + 1], pos, aux) == Some(b));
        assert(crate::vm::nlrep::give_back_n(p, s, p.insts@[k + 1], pos, aux) == Some(
            if crate::vm::nlrep::lf_after_cr(s, aux, b) {
                b - 1
            } else {
                b
            },
        ));
    }
}

/// The wide resume of a greedy `RepeatOne` over the view's `NlWide` steps
/// as `vm_back_cs` does onto its frame (JS3', as
/// `btnlrep::lemma_nlrep_resume`): its charge, then `nrep_back`'s UTF
/// give-back, stuck to the bail exit at or below the floor, the B3 exit
/// at a fourth continuation unit, else on after the item with the frame
/// again while above the floor. With the bail class it keeps the read
/// set, as [`lemma_nlrepw_go`].
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_nlrepw_resume(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    c: Bm,
    st: Seq<crate::vm::spec::ChoiceC>,
    x: crate::vm::spec::Config,
    aux: int,
    f: nat,
) -> (w: super::btnative::Way)
    requires
        super::btsim::bt_code(is, p, l),
        super::btnative::at_resume_rep(c, mem, p, l, v, st, x, aux, f),
        nlrepw_code(is, p, l, x.pc),
    ensures
        super::btnative::way_ok(
            is,
            mem,
            p,
            l,
            v,
            c,
            w,
            super::btnative::back_t(p, l, v, mem, st.push(crate::vm::spec::ChoiceC::Rep(x, aux)), f),
        ),
        l.bail ==> super::btnative::way_reads(
            p,
            v,
            w,
            super::btutf::reads_back(p, v, st.push(crate::vm::spec::ChoiceC::Rep(x, aux)), f),
        ),
{
    use super::btnative::{Nx, Way};
    use crate::vm::spec::{ChoiceC, Choice, RepNext};
    hide(super::btnative::stack_enc);
    let k = x.pc;
    let pos = x.pos;
    let (min, max, mode) = super::btrep::rep_args(p.insts@[k]);
    assert(mode == RepeatMode::Greedy);
    let sidx = l.site[k];
    let q0 = l.res[sidx];
    let q = q0 + 2;
    let cont = q + 46 + push_len(l);
    lemma_nlrepw_res_len(q0, l, k);
    let ch = chg_insns(q0, 1);
    let gv = super::btnlru::nlru_give(q, cont);
    let pp = push_insns(q + 46, sidx, l);
    let z = seq![b_to(cont, l.heads[k + 2])];
    lemma_at_code_split(is, q0, ch + gv + pp, z);
    lemma_at_code_split(is, q0, ch + gv, pp);
    lemma_at_code_split(is, q0, ch, gv);
    let t = super::btnative::back_t(p, l, v, mem, st.push(ChoiceC::Rep(x, aux)), f);
    let (j1, c1) = lemma_charge(is, c, mem, q0, 1);
    if c1.m.pc == bail_pc() {
        return Way { j: j1, e: c1, nx: Nx::Bail };
    }
    let f1 = (f - 1) as nat;
    crate::vm::spec_vlb::lemma_rep_not_retry(p, x.pc);
    super::btnlrep::lemma_vm_back_nlrep(p, l, v, mem, st, x, aux, f);
    assert(super::btnative::rel_core(c1, mem, p, l, v, st));
    let (j2, c2) = super::btnlru::lemma_nlru_give_run(is, c1, mem, q, cont);
    lemma_then(is, c, c1, c2, mem, j1, j2);
    assert(crate::vm::nlrep::nl_rep(p, k));
    lemma_nrep_back_nlw(p, v.s, k, pos, aux);
    let rb = crate::vm::nlrep::nrep_back(p, v.s, k, pos, aux);
    // The read set: a repeat of `NlWide` reads as its answer's.
    assert(l.bail ==> super::btutf::reads_back(p, v, st.push(ChoiceC::Rep(x, aux)), f) == super::btutf::reads_rep(
        p,
        v,
        x,
        rb,
        st,
        f1,
    )) by {
        reveal_with_fuel(super::btutf::reads_back, 1);
        assert(crate::vm::nlrep::nlw_rep(p, k));
        assert(st.push(ChoiceC::Rep(x, aux)).drop_last() =~= st);
    }
    super::btutf::lemma_reads_rep_c(p, v, x, rb, st, f1);
    if pos <= aux {
        return Way { j: j1 + j2, e: c2, nx: Nx::Bail };
    }
    super::btnlru::lemma_nlru_walk(v.s, pos - 1, aux);
    if super::btnlru::nlru_walk(v.s, pos - 1, aux) is None {
        return Way { j: j1 + j2, e: c2, nx: Nx::B3 };
    }
    let g = c2.m.x[2];
    let chb = if g > aux {
        Some(Choice::Rep(k, g, aux))
    } else {
        None
    };
    assert(rb == RepNext::Go(g, chb));
    super::btrep::lemma_vm_rep_cs(p, l, v, mem, x, rb, st, f1);
    let cfg2 = crate::vm::spec::moved(x, k + 2, g);
    super::btnative::lemma_moved_vars(c.blk, l, x, k + 2, g);
    assert(super::btnative::rel_core(c2, mem, p, l, v, st));
    if g <= aux {
        let w2 = super::btrep::lemma_rep_cont(is, mem, p, l, v, c2, st, k, cfg2, f1);
        return super::btnative::lemma_way_after(is, mem, p, l, v, c, c2, j1 + j2, w2, t);
    }
    let y = crate::vm::spec::moved(x, k, g);
    super::btnative::lemma_moved_vars(c.blk, l, x, k, g);
    let (jp, c3) = super::btrep::lemma_rep_push(is, mem, p, l, v, c2, st, k, y, aux, q + 46);
    lemma_then(is, c, c2, c3, mem, j1 + j2, jp);
    if c3.m.pc == bail_pc() {
        return Way { j: j1 + j2 + jp, e: c3, nx: Nx::Bail };
    }
    let st2 = st.push(ChoiceC::Rep(y, aux));
    assert(crate::vm::spec::push_lift(st, chb, x) == st2);
    let w2 = super::btrep::lemma_rep_cont(is, mem, p, l, v, c3, st2, k, cfg2, f1);
    super::btnative::lemma_way_after(is, mem, p, l, v, c, c3, j1 + j2 + jp, w2, t)
}

// ---- The dispatch: `btnlrep`'s slice 4 for the wide templates ----

/// `btsim::inst_ok` of a `RepeatOne` over `NlWide`: [`nlrepw_ok`],
/// revealed here alone.
pub(crate) proof fn lemma_nlrepw_ok_of(p: Program<u8>, l: BtLay, k: int)
    requires
        super::btsim::inst_ok(p, l, k),
        p.insts@[k] is RepeatOne,
        p.insts@[k + 1] is NlWide,
    ensures
        nlrepw_ok(p, l, k),
        k + 2 < p.insts@.len(),
{
    reveal(super::btsim::inst_ok);
}

/// [`nlrepw_code`] of a `RepeatOne` over `NlWide` from `bt_code`: its
/// `inst_ok`, its body, its site's resume and the head after its item
/// charging (`btnlrep::lemma_nlrep_code`).
pub(crate) proof fn lemma_nlrepw_code(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int)
    requires
        super::btsim::bt_code(is, p, l),
        0 <= k < p.insts@.len(),
        p.insts@[k] is RepeatOne,
        p.insts@[k + 1] is NlWide,
    ensures
        nlrepw_code(is, p, l, k),
{
    reveal(super::btsim::inst_ok);
    assert(super::btsim::inst_ok(p, l, k));
    super::btnative::lemma_body_code(is, p, l, k);
    super::btnative::lemma_charges(p, l, k);
    assert(super::btsim::goes_to(p.insts@[k], k, k + 2));
    if super::btrep::rep_args(p.insts@[k]).2 == RepeatMode::Greedy {
        let s = l.site[k];
        assert(l.sitek[s] == k);
        assert(at_code(is, l.res[s], super::btsim::resume_insns(p, l, l.sitek[s])));
        reveal(super::btsim::resume_insns);
    }
}

/// The wide body's facts are its words', and start with `bd`.
pub(crate) proof fn lemma_nlrepw_f_len(q: int, l: BtLay, k: int, mode: RepeatMode)
    requires
        1 <= nv(l),
    ensures
        nlrepw_f(l, mode).len() == nlrepw_insns(q, l, k, mode).len(),
        nlrepw_f(l, mode)[0] == super::btcert::bd(),
{
    lemma_nlrepw_len(q, l, k, mode);
    lemma_nlu2_f_len();
    reveal(nlrepw_f);
    super::btrun::lemma_snap_len(0, nv(l));
}

/// `btcert::lemma_body_eq`'s line for a repeat over `NlWide`.
pub(crate) proof fn lemma_body_nlrepw_eq(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is RepeatOne,
        p.insts@[k + 1] is NlWide,
        1 <= nv(l),
    ensures
        super::btsim::body_insns(p, l, k, q) == nlrepv_insns(q, l, k, super::btrep::rep_args(p.insts@[k]).2, super::btnl::nl_uni(p)),
        super::btcert::body_f(p, l, k) == nlrepv_f(l, super::btrep::rep_args(p.insts@[k]).2, super::btnl::nl_uni(p)),
        super::btcert::body_f(p, l, k).len() == super::btsim::body_insns(p, l, k, q).len(),
        super::btcert::body_f(p, l, k).len() > 0 && super::btcert::body_f(p, l, k)[0] == super::btcert::bd(),
{
    let mode = super::btrep::rep_args(p.insts@[k]).2;
    reveal(super::btcert::body_f);
    reveal(nlrepv_insns);
    reveal(nlrepv_f);
    if super::btnl::nl_uni(p) {
        lemma_nlrepw_f_len(q, l, k, mode);
        lemma_nlrepw_len(q, l, k, mode);
    } else {
        super::btnlrep::lemma_nlrep_f_len(q, l, k, mode, false);
        super::btnlrep::lemma_nlrep_len(q, l, k, mode, false);
    }
}

/// A repeat over `NlWide`'s body at `q` is certified
/// (`btcert::lemma_body`'s arm).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_nlrepw_cert(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    p: Program<u8>,
    k: int,
    q: int,
    e: int,
)
    requires
        super::btcert::body_pre(is, fs, sh, l, p, k, q, e),
        p.insts@[k] is RepeatOne,
        p.insts@[k + 1] is NlWide,
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    let mode = super::btrep::rep_args(p.insts@[k]).2;
    lemma_body_nlrepw_eq(p, l, k, q);
    reveal(nlrepv_insns);
    reveal(nlrepv_f);
    lemma_nlrepw_ok_of(p, l, k);
    assert(super::btsim::goes_to(p.insts@[k], k, k + 2));
    assert(super::btcert::hd_at(fs, l, k + 2));
    if super::btnl::nl_uni(p) {
        lemma_nlrepw_len(q, l, k, mode);
        lemma_nlrepw_cert(is, fs, sh, l, k, q, mode);
    } else {
        super::btnlrep::lemma_nlrep_len(q, l, k, mode, false);
        super::btnlrep::lemma_nlrep_cert(is, fs, sh, l, k, q, mode, false);
    }
}

/// A repeat over `NlWide`'s resume template at `q` is certified
/// (`btcert::lemma_res`'s arm).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_res_nlrepw(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int)
    requires
        lctx(is, fs, sh, l),
        super::btcert::rres_pre(is, fs, l, p, k, q),
        p.insts@[k + 1] is NlWide,
    ensures
        super::btcert::res_f(p, l, k).len() == super::btsim::resume_insns(p, l, k).len() >= 1,
        super::btcert::res_f(p, l, k)[0] == super::btcert::rs(),
        forall|x: int| q <= x < q + super::btsim::resume_insns(p, l, k).len() ==> #[trigger] lok(is, fs, sh, x),
{
    assert(super::btsim::resume_insns(p, l, k) == nlrepw_res_insns(q, l, k)) by {
        reveal(super::btsim::resume_insns);
    }
    assert(super::btcert::res_f(p, l, k) == nlrepw_res_f(l)) by {
        reveal(super::btcert::res_f);
    }
    lemma_nlrepw_res_len(q, l, k);
    lemma_nlrepw_res_cert(is, fs, sh, l, k, q);
}

/// `btcert::lemma_res_f_len` for a repeat over `NlWide`.
pub(crate) proof fn lemma_res_f_len_nlrepw(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is RepeatOne,
        p.insts@[k + 1] is NlWide,
        0 <= nv(l),
    ensures
        super::btcert::res_f(p, l, k).len() == super::btsim::resume_insns(p, l, k).len(),
        super::btcert::res_f(p, l, k).len() > 0 ==> super::btcert::res_f(p, l, k)[0] == super::btcert::rs(),
{
    reveal(super::btsim::resume_insns);
    reveal(super::btcert::res_f);
    reveal(nlrepw_res_f);
    reveal(super::btnlru::nlru_f);
    lemma_nlrepw_res_len(l.res[l.site[k]], l, k);
    super::btrun::lemma_snap_len(0, nv(l));
}

/// `btvalidate::lemma_tmpl_len` for a repeat over `NlWide`.
pub(crate) proof fn lemma_tmpl_len_nlrepw(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is RepeatOne,
        p.insts@[k + 1] is NlWide,
        0 <= nv(l),
    ensures
        super::btsim::tmpl(p, l, k).len() == super::btvalidate::tmpl_len(p, l, k),
{
    reveal(super::btsim::tmpl);
    lemma_nlrepv_len(
        l.heads[k] + super::btsim::chg_len(l.chg[k]),
        l,
        k,
        super::btrep::rep_args(p.insts@[k]).2,
        super::btnl::nl_uni(p),
    );
}

} // verus!

verus! {

// ---- The dispatch's exec checks, lengths and builders ----

/// The instruction at `k` is a `RepeatOne` over the view's `NlWide`.
pub(crate) fn nlrepw_at_x(p: &crate::vm::prog::Program<u8>, k: usize) -> (r: bool)
    requires
        k < p.insts@.len(),
    ensures
        r == (p.insts@[k as int] is RepeatOne && k + 1 < p.insts@.len() && p.insts@[k + 1] is NlWide),
{
    matches!(p.insts[k], crate::vm::prog::Inst::RepeatOne { .. }) && p.insts.len() - k > 1 && matches!(
        p.insts[k + 1],
        crate::vm::prog::Inst::NlWide
    )
}

/// `btsim::inst_ok` of a `RepeatOne` over `NlWide` at `k`: [`nlrepw_ok`],
/// computed.
pub(crate) fn nlrepw_inst_ok_x(p: &crate::vm::prog::Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is RepeatOne,
        k + 1 < p.insts@.len(),
        p.insts@[k + 1] is NlWide,
    ensures
        r == super::btsim::inst_ok(*p, l.lay(), k as int),
{
    use crate::vm::prog::{Inst, RepeatMode};
    proof {
        reveal(super::btsim::inst_ok);
    }
    let ghost lay = l.lay();
    let n = p.insts.len();
    let site = l.site[k];
    assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
    let none = site == u32::MAX;
    let site_ok = site != u32::MAX && (site as usize) < l.sitek.len();
    assert(site_ok == (0 <= lay.site[k as int] < nsites(lay)));
    match p.insts[k] {
        Inst::RepeatOne { min, max, mode } => {
            k + 2 < n && l.verbs && crate::vm::bt::no_rec_x(p) && !matches!(
                mode,
                RepeatMode::Lazy,
            ) && min <= max
                && super::btvalidate::data_at_x(l, l.dw[k], min as u64) && super::btvalidate::data_at_x(
                l,
                l.dw[k] + 1,
                super::btvalidate::rep_data_x(min, max, RepeatMode::Lazy),
            ) && if matches!(mode, RepeatMode::Possessive) {
                none
            } else {
                site_ok
            }
        },
        _ => false,
    }
}

/// `btvalidate::tmpl_len` of a `RepeatOne` over `NlWide` at `k`: its
/// charge, then [`nlrepw_len`].
pub(crate) fn nlrepw_tmpl_len_x(p: &crate::vm::prog::Program<u8>, l: &BtLayout, k: usize) -> (r: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is RepeatOne,
        k + 1 < p.insts@.len(),
        p.insts@[k + 1] is NlWide,
    ensures
        r as int == super::btvalidate::tmpl_len(*p, l.lay(), k as int),
        r <= 0x10000,
{
    use crate::vm::prog::{Bsr, Inst, RepeatMode};
    let ghost lay = l.lay();
    assert(lay.chg[k as int] == l.chg@[k as int] as int);
    let c: usize = if l.chg[k] > 0 {
        2
    } else {
        0
    };
    let push = 11 + 2 * (super::btvalidate::nv_x(l) as usize);
    let t: usize = match p.insts[k] {
        Inst::RepeatOne { mode, .. } => if matches!(mode, RepeatMode::Greedy) {
            3 + push
        } else {
            1
        },
        _ => 1,
    };
    // `btnlrep`'s body under `PCRE2_BSR_ANYCRLF`: two loops of 15 words.
    let b: usize = if matches!(p.bsr, Bsr::Unicode) {
        126
    } else {
        40
    };
    c + b + t
}

/// `btvalidate::resume_len` of a `RepeatOne` over `NlWide` at `k`:
/// [`nlrepw_res_len`].
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub(crate) fn nlrepw_res_len_x(p: &crate::vm::prog::Program<u8>, l: &BtLayout, k: usize) -> (r: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is RepeatOne,
        k + 1 < p.insts@.len(),
        p.insts@[k + 1] is NlWide,
    ensures
        r as int == super::btvalidate::resume_len(*p, l.lay(), k as int),
        r <= 0x1000,
{
    49 + 11 + 2 * (super::btvalidate::nv_x(l) as usize)
}

/// Appends the body of the `RepeatOne` over `NlWide` at `k` at `q` to
/// `out` (`btvalidate::tmpl_b`'s arm): [`nlrepv_insns`], stated as
/// `body_insns`.
pub(crate) fn nlrepw_body_b(out: &mut Ops, p: &crate::vm::prog::Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is RepeatOne,
        k + 1 < p.insts@.len(),
        p.insts@[k + 1] is NlWide,
        super::btsim::inst_ok(*p, l.lay(), k as int),
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + super::btsim::body_insns(*p, l.lay(), k as int, q as int),
{
    use crate::vm::prog::{Bsr, Inst, RepeatMode};
    let ghost lay = l.lay();
    proof {
        lemma_nlrepw_ok_of(*p, lay, k as int);
    }
    let mode = match p.insts[k] {
        Inst::RepeatOne { mode, .. } => mode,
        _ => RepeatMode::Greedy,
    };
    let d = l.dw[k];
    assert(lay.dw[k as int] == d as int);
    let nh = l.heads[k + 2];
    assert(lay.heads[k + 2] == nh as int);
    let greedy = matches!(mode, RepeatMode::Greedy);
    let site = l.site[k];
    if greedy {
        assert(lay.site[k as int] == site as int);
    }
    if matches!(p.bsr, Bsr::Unicode) {
        nlrepw_seq_b(out, q, d, greedy, site, nh, l);
        proof {
            lemma_nlrepw_len(q as int, lay, k as int, mode);
            reveal(nlrepv_insns);
        }
    } else {
        // `PCRE2_BSR_ANYCRLF`: `btnlrep`'s body (`nlrepv_insns`).
        super::btnlrep::nlrep_seq_b(out, q, d, false, greedy, site, nh, l);
        proof {
            super::btnlrep::lemma_nlrep_len(q as int, lay, k as int, mode, false);
            reveal(nlrepv_insns);
        }
    }
}

/// Appends the resume template of the greedy `RepeatOne` over `NlWide` at
/// `k`, of site `site`, at `q` to `out` (`btvalidate::resume_b`'s arm):
/// [`nlrepw_res_insns`], stated as `resume_insns`.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub(crate) fn nlrepw_res_b(
    out: &mut Ops,
    p: &crate::vm::prog::Program<u8>,
    l: &BtLayout,
    k: usize,
    site: u32,
    q: usize,
)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        l.site@[k as int] < l.res@.len(),
        site == l.site@[k as int],
        q == l.res@[site as int],
        p.insts@[k as int] is RepeatOne,
        k + 1 < p.insts@.len(),
        p.insts@[k + 1] is NlWide,
        super::btsim::inst_ok(*p, l.lay(), k as int),
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + super::btsim::resume_insns(*p, l.lay(), k as int),
{
    let ghost lay = l.lay();
    assert(lay.site[k as int] == site as int);
    assert(lay.res[site as int] == q as int);
    proof {
        lemma_nlrepw_ok_of(*p, lay, k as int);
    }
    let nh = l.heads[k + 2];
    assert(lay.heads[k + 2] == nh as int);
    nlrepw_res_seq_b(out, q, site, nh, l);
    proof {
        reveal(super::btsim::resume_insns);
        lemma_nlrepw_res_len(q as int, lay, k as int);
    }
}

} // verus!
