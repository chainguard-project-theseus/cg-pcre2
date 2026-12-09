//! BT-rep-lit (#2002, verus/theorems/JIT-UTF-replit.md): native
//! backtracking code for a greedy or possessive `RepeatOne` over a
//! `Literal` of one to four units, each at or above 0x80: what the
//! compiler makes of a repeated wide character in UTF mode
//! (`\x{123}{2,4}+`, `\x{100}*`).
//!
//! - The forward template ([`rlit_insns`]) is the shape of a greedy or
//!   possessive repeat of a unit item (`btsim::rep_insns`): the run start
//!   in x17, the counts (block word `d + 1`, the maximum or `u64::MAX`)
//!   in x14, the loop of the literal's step, then the floor test and a
//!   greedy repeat's frame. The step ([`rl_step`]) compares the literal's
//!   units with immediates through the cursor x15 (btwide's `chk_insns`),
//!   failing to the loop's end with the position kept, then moves the
//!   position over them (btwide's `adv_insns`). The loop counts in x14,
//!   as x15 is the cursor. Block word `d` holds `min * w` (`w` the
//!   literal's units), so the floor test's `x14 = x17 + [d]` is where the
//!   minimum ended, and `b.lo back` is a run of fewer than `min`.
//! - The resume template ([`rlit_res_insns`]) gives back the literal's
//!   `w` units one at a time, each after a test against the floor that
//!   bails at or below it: `rep_back` is `Stuck` there (at or below the
//!   floor, or with less than `w` units above it).
//! - The step reads its units by immediates in either mode, so the code
//!   is the program's outside UTF mode (`btsim::nonutf`) and its reads are
//!   not the bail class's (`btutf::rlit_free`): a literal steps and gives
//!   back by its length in either mode.
//! - No new form, operand or checker fact; JS7 admits the units as
//!   `templates::wide_unit` immediates.

use vstd::prelude::*;

use super::btvalidate::{BtLayout, b_to_x, bc_x};
use super::check::Cond;
use super::op::{Op, Ops};
use crate::vm::prog::{Inst, Program, RepeatMode};

#[cfg(verus_keep_ghost)]
use super::btcert::{
    at_f, bd, fcf, fx2f, hd, lctx, lemma_at_f_split, lemma_b_hd, lemma_br, lok, lp, push_f,
    rep_pre, rs, ut_out,
};
#[cfg(verus_keep_ghost)]
use super::btcheck::{Facts, Shape, sub};
#[cfg(verus_keep_ghost)]
use super::btref::{lemma_s_addimm, lemma_s_ldrb};
#[cfg(verus_keep_ghost)]
use super::btrep::{
    kept_loop, kept_rep, lemma_s_addreg, lemma_s_cbx, lemma_s_mov, lemma_s_subimm, lemma_s_subx2,
    rep_args,
};
#[cfg(verus_keep_ghost)]
use super::btrun::{
    lemma_at, lemma_s_add2, lemma_s_b, lemma_s_bc, lemma_s_cmp9, lemma_s_cmp21, lemma_s_cmpreg,
    lemma_s_ldr, lemma_then, place, regs_ok,
};
#[cfg(verus_keep_ghost)]
use super::btsim::{
    BMem, Bm, BtLay, b_to, bail_pc, bc, cbx, chg_insns, exec_b, nsites, nv, push_insns, push_len,
};
#[cfg(verus_keep_ghost)]
use super::btwide::{adv_insns, chk_insns, lemma_adv_len, lemma_chk_len};
#[cfg(verus_keep_ghost)]
use super::check::{Insn, m64};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{literal_spec, local_item_spec, take_run};

verus! {

// ---- The templates ----

/// The literal `b`'s step at `a`, `9 * b.len()` words: its units compared
/// through the cursor x15, to `fail` at the first that differs or is past
/// the window, then the position moved over them (bounded, to `back`,
/// which a run past the compares never takes).
pub(crate) open spec fn rl_step(a: int, b: Seq<u8>, fail: int, back: int) -> Seq<Insn> {
    let n = b.len() as int;
    chk_insns(a, b, 0, fail) + adv_insns(a + 6 * n, n, back)
}

/// The run's loop at its head `h`: `cbz x14` past it when the counts are
/// spent, the literal's step failing past it, the count down and the back
/// edge.
pub(crate) open spec fn rl_loop(h: int, b: Seq<u8>, back: int) -> Seq<Insn> {
    let n = b.len() as int;
    seq![cbx(h, 14, false, h + 3 + 9 * n)] + rl_step(h + 1, b, h + 3 + 9 * n, back) + seq![
        Insn::SubImm { d: 14, n: 14, imm: 1 },
        b_to(h + 2 + 9 * n, h),
    ]
}

/// The floor test at `x`: block word `d` (the minimum's units) and the
/// run start in x17 summed into x14, the position compared with it, and
/// below it to `back`.
pub(crate) open spec fn rl_floor(x: int, d: u32, back: int) -> Seq<Insn> {
    seq![
        Insn::LdrBlk { t: 15, k: d },
        Insn::AddReg { d: 14, n: 17, m: 15 },
        Insn::CmpReg { n: 2, m: 14 },
        bc(x + 3, Cond::Lo, back),
    ]
}

/// Where the run's loop ends: the floor test.
pub(crate) open spec fn rl_done(q: int, n: int) -> int {
    q + 5 + 9 * n
}

/// Where the branch on is.
pub(crate) open spec fn rl_nx(q: int, n: int, l: BtLay, greedy: bool) -> int {
    if greedy {
        rl_done(q, n) + 5 + push_len(l)
    } else {
        rl_done(q, n) + 4
    }
}

/// The words after the floor test: a greedy repeat's frame, pushed when
/// the run ended past the floor.
pub(crate) open spec fn rl_push(q: int, n: int, l: BtLay, st: int, greedy: bool) -> Seq<Insn> {
    if greedy {
        seq![bc(rl_done(q, n) + 4, Cond::Ls, rl_nx(q, n, l, greedy))] + push_insns(rl_done(q, n) + 5, st, l)
    } else {
        seq![]
    }
}

/// The body's words.
pub(crate) open spec fn rlit_len(l: BtLay, mode: RepeatMode, n: int) -> int {
    if mode == RepeatMode::Greedy {
        9 * n + 11 + push_len(l)
    } else {
        9 * n + 10
    }
}

/// The forward template of the greedy or possessive `RepeatOne` at `k`
/// over the literal `b`, at `q` (BT-rep-lit).
#[verifier::opaque]
pub(crate) open spec fn rlit_insns(q: int, l: BtLay, k: int, mode: RepeatMode, b: Seq<u8>) -> Seq<Insn> {
    let n = b.len() as int;
    let d = l.dw[k] as u32;
    let greedy = mode == RepeatMode::Greedy;
    seq![Insn::Mov { d: 17, s: 2 }, Insn::LdrBlk { t: 14, k: (d + 1) as u32 }] + rl_loop(q + 2, b, l.back) + rl_floor(
        rl_done(q, n),
        d,
        l.back,
    ) + rl_push(q, n, l, l.site[k], greedy) + seq![b_to(rl_nx(q, n, l, greedy), l.heads[k + 2])]
}

/// The give-back at `q` of `n` units: each a test against the floor in
/// x14, to the bail exit at or below it, and a unit back.
pub(crate) open spec fn rl_give(q: int, n: int) -> Seq<Insn>
    decreases n,
{
    if n <= 0 {
        seq![]
    } else {
        seq![Insn::CmpReg { n: 2, m: 14 }, bc(q + 1, Cond::Ls, bail_pc()), Insn::SubX2 { t: 2 }] + rl_give(q + 3, n - 1)
    }
}

/// The resume's words.
pub(crate) open spec fn rlit_res_len(l: BtLay, n: int) -> int {
    3 * n + 5 + push_len(l)
}

/// The resume template of the greedy `RepeatOne` at `k` over a literal of
/// `n` units, at `q0` (its site's resume): the step's charge, the
/// give-back, the floor test, the frame again above it, and on to the
/// head after the item.
#[verifier::opaque]
pub(crate) open spec fn rlit_res_insns(q0: int, l: BtLay, k: int, n: int) -> Seq<Insn> {
    let e = q0 + 2 + 3 * n;
    let cont = e + 2 + push_len(l);
    chg_insns(q0, 1) + rl_give(q0 + 2, n) + seq![Insn::CmpReg { n: 2, m: 14 }, bc(e + 1, Cond::Ls, cont)] + push_insns(
        e + 2,
        l.site[k],
        l,
    ) + seq![b_to(cont, l.heads[k + 2])]
}

// ---- Lengths ----

/// [`rl_give`]'s words.
pub(crate) proof fn lemma_give_len(q: int, n: int)
    requires
        0 <= n,
    ensures
        rl_give(q, n).len() == 3 * n,
    decreases n,
{
    if n > 0 {
        lemma_give_len(q + 3, n - 1);
    }
}

/// [`rl_step`]'s words.
pub(crate) proof fn lemma_step_len(a: int, b: Seq<u8>, fail: int, back: int)
    ensures
        rl_step(a, b, fail, back).len() == 9 * b.len(),
        chk_insns(a, b, 0, fail).len() == 6 * b.len(),
        adv_insns(a + 6 * b.len(), b.len() as int, back).len() == 3 * b.len(),
{
    lemma_chk_len(a, b, 0, fail);
    lemma_adv_len(a + 6 * b.len(), b.len() as int, back);
}

/// [`rlit_insns`]' parts and its length.
pub(crate) proof fn lemma_rlit_len(q: int, l: BtLay, k: int, mode: RepeatMode, b: Seq<u8>)
    requires
        0 <= nv(l),
    ensures
        rl_loop(q + 2, b, l.back).len() == 9 * b.len() + 3,
        rl_push(q, b.len() as int, l, l.site[k], mode == RepeatMode::Greedy).len() == if mode == RepeatMode::Greedy {
            1 + push_len(l)
        } else {
            0
        },
        rlit_insns(q, l, k, mode, b) == seq![Insn::Mov { d: 17, s: 2 }, Insn::LdrBlk { t: 14, k: (l.dw[k] as u32 + 1) as u32 }]
            + rl_loop(q + 2, b, l.back) + rl_floor(rl_done(q, b.len() as int), l.dw[k] as u32, l.back) + rl_push(
            q,
            b.len() as int,
            l,
            l.site[k],
            mode == RepeatMode::Greedy,
        ) + seq![b_to(rl_nx(q, b.len() as int, l, mode == RepeatMode::Greedy), l.heads[k + 2])],
        rlit_insns(q, l, k, mode, b).len() == rlit_len(l, mode, b.len() as int),
{
    reveal(rlit_insns);
    lemma_step_len(q + 3, b, q + 5 + 9 * b.len(), l.back);
    super::btrun::lemma_snap_len(0, nv(l));
}

/// [`rlit_res_insns`]' parts and length.
pub(crate) proof fn lemma_rlit_res_len(q0: int, l: BtLay, k: int, n: int)
    requires
        0 <= nv(l),
        0 <= n,
    ensures
        rlit_res_insns(q0, l, k, n) == chg_insns(q0, 1) + rl_give(q0 + 2, n) + seq![
            Insn::CmpReg { n: 2, m: 14 },
            bc(q0 + 3 + 3 * n, Cond::Ls, q0 + 4 + 3 * n + push_len(l)),
        ] + push_insns(q0 + 4 + 3 * n, l.site[k], l) + seq![b_to(q0 + 4 + 3 * n + push_len(l), l.heads[k + 2])],
        rlit_res_insns(q0, l, k, n).len() == rlit_res_len(l, n),
        push_insns(q0 + 4 + 3 * n, l.site[k], l).len() == push_len(l),
        rl_give(q0 + 2, n).len() == 3 * n,
{
    reveal(rlit_res_insns);
    lemma_give_len(q0 + 2, n);
    super::btrun::lemma_snap_len(0, nv(l));
}

} // verus!

verus! {

// ---- JS3': the step and the loop ----

/// The literal of the `Literal` item `item` of `p`, when it has one.
pub(crate) open spec fn lit_of(p: Program<u8>, item: Inst) -> Seq<u8> {
    match item {
        Inst::Literal(i) => p.literals@[i as int]@,
        _ => seq![],
    }
}

/// `item` is a `Literal` of `p` of one to four units.
pub(crate) open spec fn lit_ok(p: Program<u8>, item: Inst) -> bool {
    item matches Inst::Literal(i) && i < p.literals@.len() && 1 <= p.literals@[i as int]@.len() <= 4
}

/// A literal is there where its units are, from 0.
proof fn lemma_there_lit(s: Seq<u8>, pos: int, b: Seq<u8>)
    requires
        0 <= pos,
    ensures
        super::btwide::there_from(s, pos, b, 0) == literal_spec(s, pos, b),
{
    reveal(literal_spec);
    if super::btwide::there_from(s, pos, b, 0) {
        assert(s.subrange(pos, pos + b.len()) =~= b);
    }
    if literal_spec(s, pos, b) {
        assert forall|i: int| 0 <= i < b.len() implies s[pos + i] == #[trigger] b[i] by {
            assert(s.subrange(pos, pos + b.len())[i] == s[pos + i]);
        }
    }
}

/// The compares from unit `j` ([`chk_insns`]): on past them where the
/// units `b[j..]` are there, else to `next`; the position kept.
proof fn lemma_rl_chk_run(is: Seq<Insn>, c: Bm, mem: BMem, a: int, b: Seq<u8>, j: int, next: int) -> (r: (nat, Bm))
    requires
        at_code(is, a, chk_insns(a, b, j, next)),
        0 <= j <= b.len() <= 4,
        1 <= b.len(),
        0 < j ==> c.m.x[2] + j <= c.m.x[1],
        c.m.pc == a,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] <= c.m.x[1],
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= a,
        place(a + 6 * (b.len() - j)),
        place(next),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        super::btwide::kept2915(r.1, c),
        r.1.m.x[2] == c.m.x[2],
        r.1.m.pc == if super::btwide::there_from(mem.subj, c.m.x[2], b, j) {
            a + 6 * (b.len() - j)
        } else {
            next
        },
    decreases b.len() - j,
{
    let x2 = c.m.x[2];
    let s = mem.subj;
    if j >= b.len() {
        assert(exec_b(is, c, mem, 0) == Some(c)) by {
            reveal_with_fuel(exec_b, 1);
        }
        return (0, c);
    }
    let t = chk_insns(a, b, j, next);
    let h = seq![
        Insn::AddImm { d: 15, n: 2, imm: j as u32 },
        Insn::CmpReg { n: 15, m: 1 },
        bc(a + 2, Cond::Hs, next),
        Insn::LdrbSubject { t: 9, m: 15 },
        Insn::CmpImm { n: 9, imm: b[j] as u32 },
        bc(a + 5, Cond::Ne, next),
    ];
    assert(t == h + chk_insns(a + 6, b, j + 1, next));
    lemma_at_code_split(is, a, h, chk_insns(a + 6, b, j + 1, next));
    lemma_chk_len(a + 6, b, j + 1, next);
    lemma_at(is, a, h, 0);
    lemma_at(is, a, h, 1);
    lemma_at(is, a, h, 2);
    lemma_s_addimm(is, c, mem, 15, 2, j as u32);
    let c1 = exec_b(is, c, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod((x2 + j) as nat, m64() as nat);
    assert(c1.m.x[15] == x2 + j);
    lemma_s_cmpreg(is, c1, mem, 15, 1);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_s_bc(is, c2, mem, Cond::Hs, next);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    assert(super::btwide::kept2915(c3, c));
    if x2 + j >= s.len() {
        return (3, c3);
    }
    lemma_at(is, a, h, 3);
    lemma_at(is, a, h, 4);
    lemma_at(is, a, h, 5);
    lemma_s_ldrb(is, c3, mem, 9, 15);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    assert(c4.m.x[9] == s[x2 + j]);
    lemma_s_cmp9(is, c4, mem, b[j] as u32);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c4, c5, mem, 4, 1);
    lemma_s_bc(is, c5, mem, Cond::Ne, next);
    let c6 = exec_b(is, c5, mem, 1)->0;
    lemma_then(is, c, c5, c6, mem, 5, 1);
    assert(super::btwide::kept2915(c6, c));
    if s[x2 + j] != b[j] {
        return (6, c6);
    }
    assert(c6.m.pc == a + 6);
    let (k, d) = lemma_rl_chk_run(is, c6, mem, a + 6, b, j + 1, next);
    lemma_then(is, c, c6, d, mem, 6, k);
    assert(super::btwide::there_from(s, x2, b, j) == super::btwide::there_from(s, x2, b, j + 1));
    ((6 + k) as nat, d)
}

/// The moves at `a` ([`adv_insns`]) inside the window: on past them, `n`
/// units on.
proof fn lemma_rl_adv_run(is: Seq<Insn>, c: Bm, mem: BMem, a: int, n: int, back: int) -> (r: (nat, Bm))
    requires
        at_code(is, a, adv_insns(a, n, back)),
        0 <= n,
        c.m.pc == a,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2],
        c.m.x[2] + n <= c.m.x[1],
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= a,
        place(a + 3 * n),
        place(back),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        super::btwide::kept2915(r.1, c),
        r.1.m.x[2] == c.m.x[2] + n,
        r.1.m.x[15] == c.m.x[15],
        r.1.m.pc == a + 3 * n,
    decreases n,
{
    if n <= 0 {
        assert(exec_b(is, c, mem, 0) == Some(c)) by {
            reveal_with_fuel(exec_b, 1);
        }
        return (0, c);
    }
    let h = seq![Insn::CmpX2X1, bc(a + 1, Cond::Hs, back), Insn::AddX2];
    assert(adv_insns(a, n, back) == h + adv_insns(a + 3, n - 1, back));
    lemma_at_code_split(is, a, h, adv_insns(a + 3, n - 1, back));
    lemma_adv_len(a + 3, n - 1, back);
    lemma_at(is, a, h, 0);
    lemma_at(is, a, h, 1);
    lemma_at(is, a, h, 2);
    lemma_s_cmp21(is, c, mem);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_bc(is, c1, mem, Cond::Hs, back);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_s_add2(is, c2, mem);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    let (k, d) = lemma_rl_adv_run(is, c3, mem, a + 3, n - 1, back);
    lemma_then(is, c, c3, d, mem, 3, k);
    ((3 + k) as nat, d)
}

/// The literal's step at `a` ([`rl_step`]): past it with the position
/// over the literal where it is there, else to `fail` with the position
/// kept; writing only the position, x9, x15 and the flags.
pub(crate) proof fn lemma_rl_step_run(is: Seq<Insn>, c: Bm, mem: BMem, a: int, b: Seq<u8>, fail: int, back: int) -> (r: (
    nat,
    Bm,
))
    requires
        at_code(is, a, rl_step(a, b, fail, back)),
        1 <= b.len() <= 4,
        c.m.pc == a,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] <= c.m.x[1],
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= a,
        place(a + 9 * b.len()),
        place(fail),
        place(back),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        super::btwide::kept2915(r.1, c),
        literal_spec(mem.subj, c.m.x[2], b) ==> r.1.m.pc == a + 9 * b.len() && r.1.m.x[2] == c.m.x[2] + b.len(),
        !literal_spec(mem.subj, c.m.x[2], b) ==> r.1.m.pc == fail && r.1.m.x[2] == c.m.x[2],
{
    let n = b.len() as int;
    let ck = chk_insns(a, b, 0, fail);
    let ad = adv_insns(a + 6 * n, n, back);
    lemma_step_len(a, b, fail, back);
    lemma_at_code_split(is, a, ck, ad);
    lemma_there_lit(mem.subj, c.m.x[2], b);
    let (k1, c1) = lemma_rl_chk_run(is, c, mem, a, b, 0, fail);
    if !super::btwide::there_from(mem.subj, c.m.x[2], b, 0) {
        return (k1, c1);
    }
    let (k2, c2) = lemma_rl_adv_run(is, c1, mem, a + 6 * n, n, back);
    lemma_then(is, c, c1, c2, mem, k1, k2);
    ((k1 + k2) as nat, c2)
}

/// A literal's step in the state model: on by its length where it is
/// there.
pub(crate) proof fn lemma_lit_item(p: Program<u8>, s: Seq<u8>, pos: int, item: Inst)
    requires
        lit_ok(p, item),
    ensures
        local_item_spec(p, s, pos, item) == if literal_spec(s, pos, lit_of(p, item)) {
            Some(pos + lit_of(p, item).len())
        } else {
            None::<int>
        },
        crate::vm::spec::moves(p, item),
{
}

/// The run of a literal of `n` units ends `n` units on per item, inside
/// the window from a place in it.
pub(crate) proof fn lemma_take_lit(p: Program<u8>, s: Seq<u8>, item: Inst, pos: int, want: nat)
    requires
        lit_ok(p, item),
        0 <= pos <= s.len(),
    ensures
        take_run(p, s, item, pos, want).1 == pos + take_run(p, s, item, pos, want).0 * lit_of(p, item).len(),
        take_run(p, s, item, pos, want).1 <= s.len(),
        take_run(p, s, item, pos, want).0 <= want,
    decreases want,
{
    reveal_with_fuel(take_run, 2);
    let n = lit_of(p, item).len();
    lemma_lit_item(p, s, pos, item);
    if want > 0 {
        if literal_spec(s, pos, lit_of(p, item)) {
            reveal(literal_spec);
            lemma_take_lit(p, s, item, pos + n, (want - 1) as nat);
            let r = take_run(p, s, item, pos + n, (want - 1) as nat);
            assert(take_run(p, s, item, pos, want) == ((r.0 + 1) as nat, r.1));
            assert(pos + n + r.0 * n == pos + (r.0 + 1) * n) by (nonlinear_arith);
        }
    }
}

/// The run's loop at `h` ([`rl_loop`]), the count `w` in x14: the
/// literal's run of at most `w` from the position (`take_run`), to the
/// loop's end, with the position at the run's end.
pub(crate) proof fn lemma_rl_loop_run(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    p: Program<u8>,
    item: Inst,
    h: int,
    back: int,
    w: nat,
) -> (r: (nat, Bm))
    requires
        lit_ok(p, item),
        at_code(is, h, rl_loop(h, lit_of(p, item), back)),
        c.m.pc == h,
        c.m.x[14] == w,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] <= c.m.x[1],
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= h,
        place(h + 3 + 9 * lit_of(p, item).len()),
        place(back),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept_rep(r.1, c),
        r.1.m.x[17] == c.m.x[17],
        r.1.m.x[2] == take_run(p, mem.subj, item, c.m.x[2], w).1,
        r.1.m.pc == h + 3 + 9 * lit_of(p, item).len(),
    decreases w,
{
    let b = lit_of(p, item);
    let n = b.len() as int;
    let done = h + 3 + 9 * n;
    let x2 = c.m.x[2];
    let s = mem.subj;
    let a = seq![cbx(h, 14, false, done)];
    let u = rl_step(h + 1, b, done, back);
    let z = seq![Insn::SubImm { d: 14, n: 14, imm: 1 }, b_to(h + 2 + 9 * n, h)];
    lemma_step_len(h + 1, b, done, back);
    lemma_at_code_split(is, h, a + u, z);
    lemma_at_code_split(is, h, a, u);
    lemma_at(is, h, a, 0);
    lemma_s_cbx(is, c, mem, 14, false, done);
    let c1 = exec_b(is, c, mem, 1)->0;
    reveal_with_fuel(take_run, 2);
    lemma_lit_item(p, s, x2, item);
    if w == 0 {
        return (1, c1);
    }
    let (j, d) = lemma_rl_step_run(is, c1, mem, h + 1, b, done, back);
    lemma_then(is, c, c1, d, mem, 1, j);
    if !literal_spec(s, x2, b) {
        return ((1 + j) as nat, d);
    }
    assert(x2 + n <= s.len()) by {
        reveal(literal_spec);
    }
    lemma_at(is, h + 1 + 9 * n, z, 0);
    lemma_s_subimm(is, d, mem, 14, 14, 1);
    let d1 = exec_b(is, d, mem, 1)->0;
    lemma_at(is, h + 1 + 9 * n, z, 1);
    lemma_s_b(is, d1, mem, h);
    let d2 = exec_b(is, d1, mem, 1)->0;
    lemma_then(is, c, d, d1, mem, (1 + j) as nat, 1);
    lemma_then(is, c, d1, d2, mem, (1 + j + 1) as nat, 1);
    let (j3, e) = lemma_rl_loop_run(is, d2, mem, p, item, h, back, (w - 1) as nat);
    lemma_then(is, c, d2, e, mem, (j + 3) as nat, j3);
    ((j + 3 + j3) as nat, e)
}

} // verus!

verus! {

// ---- JS1 and JS2: the facts ----

/// [`lp`] with the flags of `cmp x15, x1`.
pub(crate) open spec fn lp151() -> Facts {
    Facts { f151: true, ..lp() }
}

/// [`lp`] with the cursor before the window's end.
pub(crate) open spec fn lp15() -> Facts {
    Facts { l15: true, ..lp() }
}

/// [`lp`] with a unit in w9.
pub(crate) open spec fn lp9() -> Facts {
    Facts { b9: true, ..lp() }
}

/// `s` with the position before the window's end.
pub(crate) open spec fn ltf(s: Facts) -> Facts {
    Facts { lt: true, ..s }
}

/// The facts of [`chk_insns`] from unit `j` inside the loop.
pub(crate) open spec fn rc_f(b: Seq<u8>, j: int) -> Seq<Facts>
    decreases b.len() - j,
{
    if j < 0 || j >= b.len() {
        seq![]
    } else {
        seq![lp(), lp(), lp151(), lp15(), lp9(), lp()] + rc_f(b, j + 1)
    }
}

/// The facts of [`adv_insns`] of `n` units inside the loop, from `s`.
pub(crate) open spec fn ra_f(n: int, s: Facts) -> Seq<Facts>
    decreases n,
{
    if n <= 0 {
        seq![]
    } else {
        seq![s, fcf(s), ltf(s)] + ra_f(n - 1, ut_out(lp()))
    }
}

/// The facts of the run's loop ([`rl_loop`]): [`lp`] at its head and
/// through the compares, then the moves, then the count down and the back
/// edge with the position moved on.
pub(crate) open spec fn rl_loop_f(b: Seq<u8>) -> Seq<Facts> {
    seq![lp()] + rc_f(b, 0) + ra_f(b.len() as int, lp()) + seq![ut_out(lp()), ut_out(lp())]
}

/// The facts of the floor test and what follows it.
pub(crate) open spec fn rl_tail_f(l: BtLay, greedy: bool) -> Seq<Facts> {
    seq![lp(), lp(), lp(), fx2f(lp())] + (if greedy {
        seq![fx2f(lp())] + push_f(l, lp())
    } else {
        seq![]
    }) + seq![hd()]
}

/// The facts of the body ([`rlit_insns`]) from [`bd`].
#[verifier::opaque]
pub(crate) open spec fn rlit_f(l: BtLay, mode: RepeatMode, b: Seq<u8>) -> Seq<Facts> {
    seq![bd(), bd()] + rl_loop_f(b) + rl_tail_f(l, mode == RepeatMode::Greedy)
}

/// [`rc_f`]'s length.
proof fn lemma_rc_f_len(b: Seq<u8>, j: int)
    requires
        0 <= j <= b.len(),
    ensures
        rc_f(b, j).len() == 6 * (b.len() - j),
    decreases b.len() - j,
{
    if j < b.len() {
        lemma_rc_f_len(b, j + 1);
    }
}

/// [`ra_f`]'s length.
proof fn lemma_ra_f_len(n: int, s: Facts)
    requires
        0 <= n,
    ensures
        ra_f(n, s).len() == 3 * n,
    decreases n,
{
    if n > 0 {
        lemma_ra_f_len(n - 1, ut_out(lp()));
    }
}

/// The body's facts: their length, the parts, and the first.
pub(crate) proof fn lemma_rlit_f(l: BtLay, mode: RepeatMode, b: Seq<u8>)
    requires
        0 <= nv(l),
    ensures
        rl_loop_f(b).len() == 9 * b.len() + 3,
        rl_tail_f(l, mode == RepeatMode::Greedy).len() == if mode == RepeatMode::Greedy {
            6 + push_len(l)
        } else {
            5
        },
        rlit_f(l, mode, b) == seq![bd(), bd()] + rl_loop_f(b) + rl_tail_f(l, mode == RepeatMode::Greedy),
        rlit_f(l, mode, b).len() == rlit_len(l, mode, b.len() as int),
        rlit_f(l, mode, b)[0] == bd(),
{
    reveal(rlit_f);
    lemma_rc_f_len(b, 0);
    lemma_ra_f_len(b.len() as int, lp());
    super::btrun::lemma_snap_len(0, nv(l));
}

/// The compares from unit `j` inside the loop are certified.
proof fn lemma_rc_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, a: int, b: Seq<u8>, j: int, next: int)
    requires
        lctx(is, fs, sh, l),
        0 <= j <= b.len() <= 4,
        0 <= a,
        at_code(is, a, chk_insns(a, b, j, next)),
        at_f(fs, a, rc_f(b, j)),
        a + 6 * (b.len() - j) < next < is.len(),
        sub(fs[next], lp()),
        a + 6 * (b.len() - j) < is.len(),
        sub(fs[a + 6 * (b.len() - j)], lp()),
    ensures
        forall|x: int| a <= x < a + 6 * (b.len() - j) ==> #[trigger] lok(is, fs, sh, x),
    decreases b.len() - j,
{
    if j >= b.len() {
        return;
    }
    let h = seq![
        Insn::AddImm { d: 15, n: 2, imm: j as u32 },
        Insn::CmpReg { n: 15, m: 1 },
        bc(a + 2, Cond::Hs, next),
        Insn::LdrbSubject { t: 9, m: 15 },
        Insn::CmpImm { n: 9, imm: b[j] as u32 },
        bc(a + 5, Cond::Ne, next),
    ];
    let hf = seq![lp(), lp(), lp151(), lp15(), lp9(), lp()];
    assert(chk_insns(a, b, j, next) == h + chk_insns(a + 6, b, j + 1, next));
    assert(rc_f(b, j) == hf + rc_f(b, j + 1));
    lemma_at_code_split(is, a, h, chk_insns(a + 6, b, j + 1, next));
    lemma_at_f_split(fs, a, hf, rc_f(b, j + 1));
    lemma_chk_len(a + 6, b, j + 1, next);
    lemma_rc_f_len(b, j + 1);
    lemma_rc_cert(is, fs, sh, l, a + 6, b, j + 1, next);
    lemma_at(is, a, h, 0);
    lemma_at(is, a, h, 1);
    lemma_at(is, a, h, 2);
    lemma_at(is, a, h, 3);
    lemma_at(is, a, h, 4);
    lemma_at(is, a, h, 5);
    assert(fs[a + 0] == lp() && fs[a + 1] == lp() && fs[a + 2] == lp151() && fs[a + 3] == lp15() && fs[a + 4] == lp9()
        && fs[a + 5] == lp());
    if j + 1 < b.len() {
        assert(rc_f(b, j + 1)[0] == lp());
        assert(fs[a + 6 + 0] == lp());
    }
    assert(sub(fs[a + 6], lp()));
    lemma_br(a + 2, next);
    lemma_br(a + 5, next);
    assert(b[j] < 256);
    assert(lok(is, fs, sh, a));
    assert(lok(is, fs, sh, a + 1));
    assert(lok(is, fs, sh, a + 2));
    assert(lok(is, fs, sh, a + 3));
    assert(lok(is, fs, sh, a + 4));
    assert(lok(is, fs, sh, a + 5));
    assert forall|x: int| a <= x < a + 6 * (b.len() - j) implies #[trigger] lok(is, fs, sh, x) by {
        if x < a + 6 {
            assert(x == a || x == a + 1 || x == a + 2 || x == a + 3 || x == a + 4 || x == a + 5);
        }
    }
}

/// The moves of `n` units inside the loop, from `s`, are certified.
proof fn lemma_ra_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, a: int, n: int, s: Facts)
    requires
        lctx(is, fs, sh, l),
        0 <= n <= 4,
        0 <= a,
        s == lp() || s == ut_out(lp()),
        at_code(is, a, adv_insns(a, n, l.back)),
        at_f(fs, a, ra_f(n, s)),
        a + 3 * n < l.back,
        n > 0 ==> sub(fs[a + 3 * n], ut_out(lp())),
    ensures
        forall|x: int| a <= x < a + 3 * n ==> #[trigger] lok(is, fs, sh, x),
    decreases n,
{
    if n <= 0 {
        return;
    }
    let h = seq![Insn::CmpX2X1, bc(a + 1, Cond::Hs, l.back), Insn::AddX2];
    let hf = seq![s, fcf(s), ltf(s)];
    assert(adv_insns(a, n, l.back) == h + adv_insns(a + 3, n - 1, l.back));
    assert(ra_f(n, s) == hf + ra_f(n - 1, ut_out(lp())));
    lemma_at_code_split(is, a, h, adv_insns(a + 3, n - 1, l.back));
    lemma_at_f_split(fs, a, hf, ra_f(n - 1, ut_out(lp())));
    lemma_adv_len(a + 3, n - 1, l.back);
    lemma_ra_f_len(n - 1, ut_out(lp()));
    if n > 1 {
        assert(ra_f(n - 1, ut_out(lp()))[0] == ut_out(lp()));
        assert(fs[a + 3 + 0] == ut_out(lp()));
    }
    assert(sub(fs[a + 3], ut_out(lp())));
    lemma_ra_cert(is, fs, sh, l, a + 3, n - 1, ut_out(lp()));
    lemma_at(is, a, h, 0);
    lemma_at(is, a, h, 1);
    lemma_at(is, a, h, 2);
    assert(fs[a + 0] == s && fs[a + 1] == fcf(s) && fs[a + 2] == ltf(s));
    lemma_br(a + 1, l.back);
    assert(lok(is, fs, sh, a));
    assert(lok(is, fs, sh, a + 1));
    assert(lok(is, fs, sh, a + 2));
    assert forall|x: int| a <= x < a + 3 * n implies #[trigger] lok(is, fs, sh, x) by {
        if x < a + 3 {
            assert(x == a || x == a + 1 || x == a + 2);
        }
    }
}

/// The run's loop at its head `h` is certified, given [`lp`] at its end
/// (the floor test): its back edge is taken only after the position moved
/// on.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rl_loop_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, h: int, b: Seq<u8>)
    requires
        lctx(is, fs, sh, l),
        0 <= h,
        1 <= b.len() <= 4,
        at_code(is, h, rl_loop(h, b, l.back)),
        at_f(fs, h, rl_loop_f(b)),
        h + 3 + 9 * b.len() < l.back,
        fs[h + 3 + 9 * b.len()] == lp(),
    ensures
        forall|x: int| h <= x < h + 3 + 9 * b.len() ==> #[trigger] lok(is, fs, sh, x),
{
    let n = b.len() as int;
    let done = h + 3 + 9 * n;
    let a = seq![cbx(h, 14, false, done)];
    let ck = chk_insns(h + 1, b, 0, done);
    let ad = adv_insns(h + 1 + 6 * n, n, l.back);
    let z = seq![Insn::SubImm { d: 14, n: 14, imm: 1 }, b_to(h + 2 + 9 * n, h)];
    let fa = seq![lp()];
    let fc = rc_f(b, 0);
    let fd = ra_f(n, lp());
    let fz = seq![ut_out(lp()), ut_out(lp())];
    lemma_step_len(h + 1, b, done, l.back);
    lemma_rc_f_len(b, 0);
    lemma_ra_f_len(n, lp());
    assert(rl_loop(h, b, l.back) == a + ck + ad + z);
    assert(rl_loop_f(b) == fa + fc + fd + fz);
    lemma_at_code_split(is, h, a + ck + ad, z);
    lemma_at_code_split(is, h, a + ck, ad);
    lemma_at_code_split(is, h, a, ck);
    lemma_at_f_split(fs, h, fa + fc + fd, fz);
    lemma_at_f_split(fs, h, fa + fc, fd);
    lemma_at_f_split(fs, h, fa, fc);
    lemma_at(is, h, a, 0);
    lemma_at(is, h + 1 + 9 * n, z, 0);
    lemma_at(is, h + 1 + 9 * n, z, 1);
    assert(fs[h + 0] == lp());
    assert(fs[h + 1 + 0] == fc[0]);
    assert(fc[0] == lp());
    assert(fs[h + 1 + 6 * n + 0] == lp());
    assert(fs[h + 1 + 9 * n + 0] == ut_out(lp()) && fs[h + 1 + 9 * n + 1] == ut_out(lp()));
    lemma_rc_cert(is, fs, sh, l, h + 1, b, 0, done);
    lemma_ra_cert(is, fs, sh, l, h + 1 + 6 * n, n, lp());
    lemma_br(h, done);
    lemma_br(h + 2 + 9 * n, h);
    assert(lok(is, fs, sh, h));
    assert(lok(is, fs, sh, h + 1 + 9 * n));
    assert(lok(is, fs, sh, h + 2 + 9 * n));
    assert forall|x: int| h <= x < done implies #[trigger] lok(is, fs, sh, x) by {
        if x == h {
        } else if x < h + 1 + 6 * n {
        } else if x < h + 1 + 9 * n {
        } else {
            assert(x == h + 1 + 9 * n || x == h + 2 + 9 * n);
        }
    }
}

/// What the body's proof takes of its layout: [`lctx`]'s, its data words,
/// site and next head ([`rep_pre`]), the code and its facts.
pub(crate) open spec fn rlit_cpre(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    k: int,
    q: int,
    mode: RepeatMode,
    b: Seq<u8>,
) -> bool {
    &&& lctx(is, fs, sh, l)
    &&& mode != RepeatMode::Lazy
    &&& 0 <= k
    &&& 1 <= b.len() <= 4
    &&& 1 <= nv(l)
    &&& at_code(is, q, rlit_insns(q, l, k, mode, b))
    &&& at_f(fs, q, rlit_f(l, mode, b))
    &&& rep_pre(fs, sh, l, q, rlit_len(l, mode, b.len() as int), l.dw[k], if mode == RepeatMode::Greedy {
        l.site[k]
    } else {
        0
    }, l.heads[k + 2])
}

/// The words of the body's tail at `done`: the floor test, a greedy
/// repeat's frame, the branch on to `nh`.
pub(crate) open spec fn rl_tail(done: int, d: u32, l: BtLay, st: int, nh: int, greedy: bool) -> Seq<Insn> {
    let nx = if greedy {
        done + 5 + push_len(l)
    } else {
        done + 4
    };
    rl_floor(done, d, l.back) + (if greedy {
        seq![bc(done + 4, Cond::Ls, nx)] + push_insns(done + 5, st, l)
    } else {
        seq![]
    }) + seq![b_to(nx, nh)]
}

/// The body's tail at its place, with its facts, and what its proof takes
/// of the layout.
#[verifier::spinoff_prover]
proof fn lemma_rlit_tail_parts(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q: int, mode: RepeatMode, b: Seq<u8>)
    requires
        rlit_cpre(is, fs, sh, l, k, q, mode, b),
    ensures
        ({
            let n = b.len() as int;
            let done = rl_done(q, n);
            let greedy = mode == RepeatMode::Greedy;
            let st = if greedy {
                l.site[k]
            } else {
                0
            };
            &&& at_code(is, done, rl_tail(done, l.dw[k] as u32, l, st, l.heads[k + 2], greedy))
            &&& at_f(fs, done, rl_tail_f(l, greedy))
            &&& rl_tail_f(l, greedy).len() == rl_tail(done, l.dw[k] as u32, l, st, l.heads[k + 2], greedy).len()
            &&& done + rl_tail_f(l, greedy).len() == q + rlit_len(l, mode, n)
            &&& 0 <= done
            &&& 0 <= st < 0x400
            &&& (l.dw[k] as u32 as int) < sh.bw
            &&& q + rlit_len(l, mode, n) <= l.back
            &&& q + rlit_len(l, mode, n) <= l.heads[k + 2] < fs.len()
            &&& fs[l.heads[k + 2]] == hd()
        }),
{
    let n = b.len() as int;
    let d = l.dw[k] as u32;
    let greedy = mode == RepeatMode::Greedy;
    let done = rl_done(q, n);
    let st = l.site[k];
    lemma_rlit_len(q, l, k, mode, b);
    lemma_rlit_f(l, mode, b);
    let a = seq![Insn::Mov { d: 17, s: 2 }, Insn::LdrBlk { t: 14, k: (d + 1) as u32 }];
    let lo = rl_loop(q + 2, b, l.back);
    let fl = rl_floor(done, d, l.back);
    let pu = rl_push(q, n, l, st, greedy);
    let e = seq![b_to(rl_nx(q, n, l, greedy), l.heads[k + 2])];
    lemma_at_code_split(is, q, a + lo, fl + pu + e);
    assert(a + lo + fl + pu + e == a + lo + (fl + pu + e));
    let tst = if greedy {
        st
    } else {
        0
    };
    assert(fl + pu + e == rl_tail(done, d, l, tst, l.heads[k + 2], greedy));
    let fa = seq![bd(), bd()];
    let flo = rl_loop_f(b);
    let ft = rl_tail_f(l, greedy);
    lemma_at_f_split(fs, q, fa + flo, ft);
    super::btrun::lemma_snap_len(0, nv(l));
}

/// The body's tail at `done` (the floor test, a greedy repeat's frame,
/// the branch on) is certified, with no program in its context.
#[verifier::spinoff_prover]
proof fn lemma_rl_tail_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, done: int, d: u32, st: int, nh: int, greedy: bool)
    requires
        lctx(is, fs, sh, l),
        0 <= done,
        0 <= st < 0x400,
        (d as int) < sh.bw,
        at_code(is, done, rl_tail(done, d, l, st, nh, greedy)),
        at_f(fs, done, rl_tail_f(l, greedy)),
        rl_tail_f(l, greedy).len() == rl_tail(done, d, l, st, nh, greedy).len(),
        done + rl_tail_f(l, greedy).len() <= l.back,
        done + rl_tail_f(l, greedy).len() <= nh < fs.len(),
        fs[nh] == hd(),
    ensures
        forall|x: int| done <= x < done + rl_tail_f(l, greedy).len() ==> #[trigger] lok(is, fs, sh, x),
{
    let nx = if greedy {
        done + 5 + push_len(l)
    } else {
        done + 4
    };
    let fl = rl_floor(done, d, l.back);
    let pu = if greedy {
        seq![bc(done + 4, Cond::Ls, nx)] + push_insns(done + 5, st, l)
    } else {
        seq![]
    };
    let e = seq![b_to(nx, nh)];
    super::btrun::lemma_snap_len(0, nv(l));
    lemma_at_code_split(is, done, fl + pu, e);
    lemma_at_code_split(is, done, fl, pu);
    let ft = rl_tail_f(l, greedy);
    let tf = seq![lp(), lp(), lp(), fx2f(lp())];
    assert(ft[0] == lp() && ft[1] == lp() && ft[2] == lp() && ft[3] == fx2f(lp()));
    assert(fs[done + 0] == ft[0] && fs[done + 1] == ft[1] && fs[done + 2] == ft[2] && fs[done + 3] == ft[3]);
    lemma_at(is, done, fl, 0);
    lemma_at(is, done, fl, 1);
    lemma_at(is, done, fl, 2);
    lemma_at(is, done, fl, 3);
    lemma_br(done + 3, l.back);
    assert(lok(is, fs, sh, done));
    assert(lok(is, fs, sh, done + 1));
    assert(lok(is, fs, sh, done + 2));
    assert(lok(is, fs, sh, done + 3));
    assert(fs[nx] == hd()) by {
        assert(ft[ft.len() - 1] == hd());
        assert(fs[done + (ft.len() - 1)] == ft[ft.len() - 1]);
    }
    lemma_at(is, nx, e, 0);
    lemma_b_hd(is, fs, sh, l, nx, nh, hd());
    if greedy {
        let c = seq![bc(done + 4, Cond::Ls, nx)];
        let pp = push_insns(done + 5, st, l);
        assert(pu == c + pp);
        lemma_at_code_split(is, done + 4, c, pp);
        lemma_at(is, done + 4, c, 0);
        let gt = seq![fx2f(lp())] + push_f(l, lp());
        assert(ft == tf + gt + seq![hd()]);
        lemma_at_f_split(fs, done, tf + gt, seq![hd()]);
        lemma_at_f_split(fs, done, tf, gt);
        lemma_at_f_split(fs, done + 4, seq![fx2f(lp())], push_f(l, lp()));
        assert(fs[done + 4 + 0] == fx2f(lp()));
        lemma_br(done + 4, nx);
        assert(lok(is, fs, sh, done + 4));
        super::btcert::lemma_push(is, fs, sh, l, done + 5, st, lp());
    }
    assert forall|x: int| done <= x < done + ft.len() implies #[trigger] lok(is, fs, sh, x) by {
        if x < done + 4 {
            assert(x == done || x == done + 1 || x == done + 2 || x == done + 3);
        } else if x < nx {
        } else {
            assert(x == nx);
        }
    }
}

/// The body of a greedy or possessive `RepeatOne` over a literal at `q`
/// from [`bd`] is certified (JS1, JS2): every word in the profile, in
/// bounds under its facts, keeping them along each edge; its back edge is
/// taken only after the literal moved the position on.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rlit_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q: int, mode: RepeatMode, b: Seq<u8>)
    requires
        rlit_cpre(is, fs, sh, l, k, q, mode, b),
    ensures
        rlit_f(l, mode, b).len() == rlit_insns(q, l, k, mode, b).len(),
        forall|x: int| q <= x < q + rlit_insns(q, l, k, mode, b).len() ==> #[trigger] lok(is, fs, sh, x),
{
    let n = b.len() as int;
    let d = l.dw[k] as u32;
    let greedy = mode == RepeatMode::Greedy;
    let done = rl_done(q, n);
    lemma_rlit_len(q, l, k, mode, b);
    lemma_rlit_f(l, mode, b);
    let a = seq![Insn::Mov { d: 17, s: 2 }, Insn::LdrBlk { t: 14, k: (d + 1) as u32 }];
    let lo = rl_loop(q + 2, b, l.back);
    let fl = rl_floor(done, d, l.back);
    let pu = rl_push(q, n, l, l.site[k], greedy);
    let e = seq![b_to(rl_nx(q, n, l, greedy), l.heads[k + 2])];
    lemma_at_code_split(is, q, a + lo + fl + pu, e);
    lemma_at_code_split(is, q, a + lo + fl, pu);
    lemma_at_code_split(is, q, a + lo, fl);
    lemma_at_code_split(is, q, a, lo);
    let fa = seq![bd(), bd()];
    let flo = rl_loop_f(b);
    let ft = rl_tail_f(l, greedy);
    lemma_at_f_split(fs, q, fa + flo, ft);
    lemma_at_f_split(fs, q, fa, flo);
    assert(fs[q + 0] == bd() && fs[q + 1] == bd());
    assert(fs[q + 2 + 0] == flo[0]);
    assert(fs[done + 0] == ft[0]);
    lemma_at(is, q, a, 0);
    lemma_at(is, q, a, 1);
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 1));
    lemma_rl_loop_cert(is, fs, sh, l, q + 2, b);
    lemma_rlit_tail_parts(is, fs, sh, l, k, q, mode, b);
    lemma_rl_tail_cert(is, fs, sh, l, done, d, if greedy {
        l.site[k]
    } else {
        0
    }, l.heads[k + 2], greedy);
    assert forall|x: int| q <= x < q + rlit_insns(q, l, k, mode, b).len() implies #[trigger] lok(is, fs, sh, x) by {
        if x < q + 2 {
            assert(x == q || x == q + 1);
        } else if x < done {
        } else {
        }
    }
}

/// The facts of the give-back of `n` units ([`rl_give`]) from [`bd`]:
/// each test's, the position above the floor past it.
pub(crate) open spec fn give_f(n: int) -> Seq<Facts>
    decreases n,
{
    if n <= 0 {
        seq![]
    } else {
        seq![bd(), fx2f(bd()), Facts { nz: true, ..bd() }] + give_f(n - 1)
    }
}

/// [`give_f`]'s length.
proof fn lemma_give_f_len(n: int)
    requires
        0 <= n,
    ensures
        give_f(n).len() == 3 * n,
    decreases n,
{
    if n > 0 {
        lemma_give_f_len(n - 1);
    }
}

/// The resume's facts ([`rlit_res_insns`]) from [`rs`].
#[verifier::opaque]
pub(crate) open spec fn rlit_res_f(l: BtLay, n: int) -> Seq<Facts> {
    super::btcert::chg_f(1, rs()) + give_f(n) + seq![bd(), fx2f(bd())] + push_f(l, bd()) + seq![rs()]
}

/// The give-back at `q` is certified. In a prover of its own: in the
/// module's shared one it ran past the rlimit once BT-sr-u's arms were
/// in layer 1 (#2027), at 0.67M on main.
#[verifier::spinoff_prover]
proof fn lemma_give_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, n: int)
    requires
        lctx(is, fs, sh, l),
        8 <= q,
        0 <= n,
        q + 3 * n < is.len(),
        at_code(is, q, rl_give(q, n)),
        at_f(fs, q, give_f(n)),
        fs[q + 3 * n] == bd(),
    ensures
        forall|x: int| q <= x < q + 3 * n ==> #[trigger] lok(is, fs, sh, x),
    decreases n,
{
    if n <= 0 {
        return;
    }
    let h = seq![Insn::CmpReg { n: 2, m: 14 }, bc(q + 1, Cond::Ls, bail_pc()), Insn::SubX2 { t: 2 }];
    let hf = seq![bd(), fx2f(bd()), Facts { nz: true, ..bd() }];
    assert(rl_give(q, n) == h + rl_give(q + 3, n - 1));
    assert(give_f(n) == hf + give_f(n - 1));
    lemma_at_code_split(is, q, h, rl_give(q + 3, n - 1));
    lemma_at_f_split(fs, q, hf, give_f(n - 1));
    lemma_give_len(q + 3, n - 1);
    lemma_give_f_len(n - 1);
    if n > 1 {
        assert(give_f(n - 1)[0] == bd());
        assert(fs[q + 3 + 0] == bd());
    }
    assert(fs[q + 3] == bd());
    lemma_give_cert(is, fs, sh, l, q + 3, n - 1);
    lemma_at(is, q, h, 0);
    lemma_at(is, q, h, 1);
    lemma_at(is, q, h, 2);
    assert(fs[q + 0] == bd() && fs[q + 1] == fx2f(bd()) && fs[q + 2] == (Facts { nz: true, ..bd() }));
    lemma_br(q + 1, bail_pc());
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 1));
    assert(lok(is, fs, sh, q + 2));
    assert forall|x: int| q <= x < q + 3 * n implies #[trigger] lok(is, fs, sh, x) by {
        if x < q + 3 {
            assert(x == q || x == q + 1 || x == q + 2);
        }
    }
}

/// What the resume's proof takes: [`lctx`]'s, its place past the
/// backtrack routine, its site, the code and its facts, and its
/// continuation's head with [`hd`].
pub(crate) open spec fn rlit_res_cpre(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q0: int, n: int) -> bool {
    &&& lctx(is, fs, sh, l)
    &&& l.back < q0
    &&& 0 <= n
    &&& 0 <= l.site[k] < 0x400
    &&& at_code(is, q0, rlit_res_insns(q0, l, k, n))
    &&& at_f(fs, q0, rlit_res_f(l, n))
    &&& q0 + rlit_res_len(l, n) <= is.len()
    &&& 0 <= l.heads[k + 2] < is.len()
    &&& fs[l.heads[k + 2]] == hd()
}

/// The resume template of a greedy `RepeatOne` over a literal at `q0` is
/// certified (JS1, JS2): its charge pays for the position's moves back
/// and for the branch on.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rlit_res_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q0: int, n: int)
    requires
        rlit_res_cpre(is, fs, sh, l, k, q0, n),
    ensures
        rlit_res_f(l, n).len() == rlit_res_insns(q0, l, k, n).len(),
        rlit_res_f(l, n)[0] == rs(),
        forall|x: int| q0 <= x < q0 + rlit_res_insns(q0, l, k, n).len() ==> #[trigger] lok(is, fs, sh, x),
{
    let q = q0 + 2;
    let e = q + 3 * n;
    let cont = e + 2 + push_len(l);
    let st = l.site[k];
    let nh = l.heads[k + 2];
    lemma_rlit_res_len(q0, l, k, n);
    lemma_give_f_len(n);
    reveal(rlit_res_f);
    let ch = chg_insns(q0, 1);
    let gv = rl_give(q, n);
    let t = seq![Insn::CmpReg { n: 2, m: 14 }, bc(e + 1, Cond::Ls, cont)];
    let pu = push_insns(e + 2, st, l);
    let z = seq![b_to(cont, nh)];
    let fch = super::btcert::chg_f(1, rs());
    let fg = give_f(n);
    let ftt = seq![bd(), fx2f(bd())];
    let fp = push_f(l, bd());
    let fz = seq![rs()];
    super::btrun::lemma_snap_len(0, nv(l));
    lemma_at_code_split(is, q0, ch + gv + t + pu, z);
    lemma_at_code_split(is, q0, ch + gv + t, pu);
    lemma_at_code_split(is, q0, ch + gv, t);
    lemma_at_code_split(is, q0, ch, gv);
    lemma_at_f_split(fs, q0, fch + fg + ftt + fp, fz);
    lemma_at_f_split(fs, q0, fch + fg + ftt, fp);
    lemma_at_f_split(fs, q0, fch + fg, ftt);
    lemma_at_f_split(fs, q0, fch, fg);
    assert(fs[e + 0] == bd() && fs[e + 1] == fx2f(bd()));
    if n > 0 {
        assert(fs[q + 0] == fg[0]);
    }
    assert(fs[e + 2 + 0] == fp[0]);
    assert(fs[cont + 0] == rs());
    super::btcert::lemma_chg(is, fs, sh, l, q0, 1, rs());
    lemma_give_cert(is, fs, sh, l, q, n);
    lemma_at(is, e, t, 0);
    lemma_at(is, e, t, 1);
    lemma_br(e + 1, cont);
    assert(lok(is, fs, sh, e));
    assert(lok(is, fs, sh, e + 1));
    super::btcert::lemma_push(is, fs, sh, l, e + 2, st, bd());
    lemma_at(is, cont, z, 0);
    lemma_b_hd(is, fs, sh, l, cont, nh, rs());
    assert forall|x: int| q0 <= x < q0 + rlit_res_insns(q0, l, k, n).len() implies #[trigger] lok(is, fs, sh, x) by {
        if x < q {
        } else if x < e {
        } else if x < e + 2 {
            assert(x == e || x == e + 1);
        } else if x < cont {
        } else {
            assert(x == cont);
        }
    }
}

// ---- The dispatch: the certificate's arms ----

/// `btcert::lemma_body_eq`'s line for a repeated literal: its body and
/// its facts are this module's.
pub(crate) proof fn lemma_body_rlit_eq(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is RepeatOne,
        rlit_at(p, k),
        1 <= nv(l),
    ensures
        super::btsim::body_insns(p, l, k, q) == rlit_insns(q, l, k, rep_args(p.insts@[k]).2, rlit_lit(p, k)),
        super::btcert::body_f(p, l, k) == rlit_f(l, rep_args(p.insts@[k]).2, rlit_lit(p, k)),
        super::btcert::body_f(p, l, k).len() == super::btsim::body_insns(p, l, k, q).len(),
        super::btcert::body_f(p, l, k).len() > 0 && super::btcert::body_f(p, l, k)[0] == bd(),
{
    reveal(super::btcert::body_f);
    lemma_rlit_f(l, rep_args(p.insts@[k]).2, rlit_lit(p, k));
    lemma_rlit_len(q, l, k, rep_args(p.insts@[k]).2, rlit_lit(p, k));
}

/// A repeated literal's body at `q` is certified (`btcert::lemma_body`'s
/// arm).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_rlit_cert(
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
        rlit_at(p, k),
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    let mode = rep_args(p.insts@[k]).2;
    let b = rlit_lit(p, k);
    lemma_body_rlit_eq(p, l, k, q);
    lemma_rlit_ok_of(p, l, k);
    assert(super::btsim::goes_to(p.insts@[k], k, k + 2));
    assert(super::btcert::hd_at(fs, l, k + 2));
    lemma_rlit_len(q, l, k, mode, b);
    assert(rlit_cpre(is, fs, sh, l, k, q, mode, b));
    lemma_rlit_cert(is, fs, sh, l, k, q, mode, b);
}

/// A repeated literal's resume template at `q` is certified
/// (`btcert::lemma_res`'s arm).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_res_rlit(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int)
    requires
        lctx(is, fs, sh, l),
        super::btcert::rres_pre(is, fs, l, p, k, q),
        rlit_at(p, k),
    ensures
        super::btcert::res_f(p, l, k).len() == super::btsim::resume_insns(p, l, k).len() >= 1,
        super::btcert::res_f(p, l, k)[0] == rs(),
        forall|x: int| q <= x < q + super::btsim::resume_insns(p, l, k).len() ==> #[trigger] lok(is, fs, sh, x),
{
    let n = rlit_lit(p, k).len() as int;
    assert(super::btsim::resume_insns(p, l, k) == rlit_res_insns(q, l, k, n)) by {
        reveal(super::btsim::resume_insns);
    }
    assert(super::btcert::res_f(p, l, k) == rlit_res_f(l, n)) by {
        reveal(super::btcert::res_f);
    }
    lemma_rlit_res_len(q, l, k, n);
    lemma_rlit_res_cert(is, fs, sh, l, k, q, n);
}

/// `btcert::lemma_res_f_len` for a repeated literal: the resume's facts
/// are its words', and start with `rs`.
pub(crate) proof fn lemma_res_f_len_rlit(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is RepeatOne,
        rlit_at(p, k),
        0 <= nv(l),
    ensures
        super::btcert::res_f(p, l, k).len() == super::btsim::resume_insns(p, l, k).len(),
        super::btcert::res_f(p, l, k).len() > 0 ==> super::btcert::res_f(p, l, k)[0] == rs(),
{
    let n = rlit_lit(p, k).len() as int;
    reveal(super::btsim::resume_insns);
    reveal(super::btcert::res_f);
    reveal(rlit_res_f);
    lemma_rlit_res_len(l.res[l.site[k]], l, k, n);
    lemma_give_f_len(n);
    super::btrun::lemma_snap_len(0, nv(l));
}

} // verus!

verus! {

// ---- The emitter's builders, checks and lengths ----

/// `btvalidate::lemma_tmpl_len` for a repeated literal.
pub(crate) proof fn lemma_tmpl_len_rlit(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is RepeatOne,
        rlit_at(p, k),
        0 <= nv(l),
    ensures
        super::btsim::tmpl(p, l, k).len() == super::btvalidate::tmpl_len(p, l, k),
{
    reveal(super::btsim::tmpl);
    lemma_rlit_len(l.heads[k] + super::btsim::chg_len(l.chg[k]), l, k, rep_args(p.insts@[k]).2, rlit_lit(p, k));
}

/// The instruction at `k` is a greedy or possessive `RepeatOne` over a
/// `Literal` ([`rlit_at`]).
pub(crate) fn rlit_at_x(p: &Program<u8>, k: usize) -> (r: bool)
    requires
        k < p.insts@.len(),
    ensures
        r == (k + 1 < p.insts@.len() && rlit_at(*p, k as int)),
{
    p.insts.len() - k > 1 && matches!(p.insts[k], Inst::RepeatOne { mode: RepeatMode::Greedy | RepeatMode::Possessive, .. })
        && matches!(p.insts[k + 1], Inst::Literal(_))
}

/// The first data word the layout gives the `RepeatOne` at `k` of
/// minimum `min` (`btvalidate::plan`): a repeated literal's minimum's
/// units ([`rlit_ok`]), any other's minimum.
pub(crate) fn rlit_min_x(p: &Program<u8>, k: usize, min: u32) -> u64
    requires
        k < p.insts@.len(),
{
    if p.insts.len() - k > 1 && rlit_at_x(p, k) {
        if let Inst::Literal(i) = p.insts[k + 1] {
            if (i as usize) < p.literals.len() && p.literals[i as usize].len() <= 4 {
                let w = p.literals[i as usize].len() as u64;
                assert((min as u64) * w <= 4 * 0xFFFF_FFFF) by (nonlinear_arith)
                    requires
                        min <= 0xFFFF_FFFF,
                        w <= 4,
                ;
                return (min as u64) * w;
            }
        }
    }
    min as u64
}

/// The literal's units, each at or above 0x80, one to four of them.
fn wide_lit_x(b: &Vec<u8>) -> (r: bool)
    ensures
        r == (1 <= b@.len() <= 4 && forall|i: int| 0 <= i < b@.len() ==> 0x80 <= #[trigger] b@[i]),
{
    let n = b.len();
    if n == 0 || n > 4 {
        return false;
    }
    let mut j: usize = 0;
    while j < n
        invariant
            n == b@.len(),
            j <= n,
            forall|i: int| 0 <= i < j ==> 0x80 <= #[trigger] b@[i],
        decreases n - j,
    {
        if b[j] < 0x80 {
            return false;
        }
        j += 1;
    }
    true
}

/// `btsim::inst_ok` of a repeated literal at `k`: [`rlit_ok`], computed.
pub(crate) fn rlit_inst_ok_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        k + 1 < p.insts@.len(),
        rlit_at(*p, k as int),
    ensures
        r == super::btsim::inst_ok(*p, l.lay(), k as int),
{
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
    if k + 2 >= n || p.compile_options & crate::options::MATCH_INVALID_UTF != 0 {
        return false;
    }
    let i = match p.insts[k + 1] {
        Inst::Literal(i) => i,
        _ => return false,
    };
    if i as usize >= p.literals.len() {
        return false;
    }
    let b = &p.literals[i as usize];
    if !wide_lit_x(b) {
        return false;
    }
    let w = b.len() as u64;
    match p.insts[k] {
        Inst::RepeatOne { min, max, mode } => {
            assert((min as u64) * w <= 4 * 0xFFFF_FFFF) by (nonlinear_arith)
                requires
                    min <= 0xFFFF_FFFF,
                    1 <= w <= 4,
            ;
            data_at_lit(l, l.dw[k], (min as u64) * w) && super::btvalidate::data_at_x(
                l,
                l.dw[k] + 1,
                super::btvalidate::rep_data_x(min, max, mode),
            ) && if matches!(mode, RepeatMode::Possessive) {
                none
            } else {
                site_ok
            }
        },
        _ => false,
    }
}

/// `btsim::data_at` of block word `b`, computed (`btvalidate::data_at_x`).
fn data_at_lit(l: &BtLayout, b: u32, w: u64) -> (r: bool)
    requires
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        b <= 0x1000,
    ensures
        r == super::btsim::data_at(l.lay(), b as int, w as int),
{
    super::btvalidate::data_at_x(l, b, w)
}

/// `btvalidate::tmpl_len` of a repeated literal at `k`: its charge, then
/// [`rlit_len`].
pub(crate) fn rlit_tmpl_len_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        k + 1 < p.insts@.len(),
        rlit_at(*p, k as int),
        super::btsim::inst_ok(*p, l.lay(), k as int),
    ensures
        r as int == super::btvalidate::tmpl_len(*p, l.lay(), k as int),
        r <= 0x10000,
{
    let ghost lay = l.lay();
    proof {
        lemma_rlit_ok_of(*p, lay, k as int);
    }
    assert(lay.chg[k as int] == l.chg@[k as int] as int);
    let c: usize = if l.chg[k] > 0 {
        2
    } else {
        0
    };
    let n: usize = match p.insts[k + 1] {
        Inst::Literal(i) => p.literals[i as usize].len(),
        _ => 0,
    };
    let push = 11 + 2 * (super::btvalidate::nv_x(l) as usize);
    let t: usize = match p.insts[k] {
        Inst::RepeatOne { mode, .. } => if matches!(mode, RepeatMode::Greedy) {
            11 + push
        } else {
            10
        },
        _ => 10,
    };
    c + 9 * n + t
}

/// `btvalidate::resume_len` of a repeated literal at `k`:
/// [`rlit_res_len`].
pub(crate) fn rlit_res_len_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        k + 1 < p.insts@.len(),
        rlit_at(*p, k as int),
        super::btsim::inst_ok(*p, l.lay(), k as int),
    ensures
        r as int == super::btvalidate::resume_len(*p, l.lay(), k as int),
        r <= 0x1000,
{
    proof {
        lemma_rlit_ok_of(*p, l.lay(), k as int);
    }
    let n: usize = match p.insts[k + 1] {
        Inst::Literal(i) => p.literals[i as usize].len(),
        _ => 0,
    };
    3 * n + 5 + 11 + 2 * (super::btvalidate::nv_x(l) as usize)
}

/// Appends the compares of the literal `b` at `a` to `out` ([`chk_insns`]
/// from 0), to `next`.
fn rc_b(out: &mut Ops, a: usize, b: &Vec<u8>, next: usize)
    requires
        a + 6 * b@.len() < 0x4000_0000,
        b@.len() <= 4,
        next < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + chk_insns(a as int, b@, 0, next as int),
{
    let ghost start = old(out)@;
    let n = b.len();
    let mut j: usize = 0;
    assert(start + chk_insns(a as int, b@, 0, next as int) =~= out@ + chk_insns(a as int, b@, 0, next as int));
    while j < n
        invariant
            n == b@.len() <= 4,
            j <= n,
            a + 6 * n < 0x4000_0000,
            next < 0x4000_0000,
            out.low(),
            start + chk_insns(a as int, b@, 0, next as int) == out@ + chk_insns(a + 6 * j, b@, j as int, next as int),
        decreases n - j,
    {
        let ghost pre = out@;
        let at = a + 6 * j;
        out.push(Op::AddImm { d: 15, n: 2, imm: j as u32 });
        out.push(Op::CmpReg { n: 15, m: 1 });
        out.push(bc_x(at + 2, Cond::Hs, next));
        out.push(Op::LoadUnit { t: 9, m: 15 });
        out.push(Op::CmpWImm { n: 9, imm: b[j] as u32 });
        out.push(bc_x(at + 5, Cond::Ne, next));
        proof {
            let h = seq![
                Insn::AddImm { d: 15, n: 2, imm: j as u32 },
                Insn::CmpReg { n: 15, m: 1 },
                bc(at + 2, Cond::Hs, next as int),
                Insn::LdrbSubject { t: 9, m: 15 },
                Insn::CmpImm { n: 9, imm: b@[j as int] as u32 },
                bc(at + 5, Cond::Ne, next as int),
            ];
            assert(out@ =~= pre + h);
            assert(chk_insns(at as int, b@, j as int, next as int) == h + chk_insns(at + 6, b@, j + 1, next as int));
            assert(pre + chk_insns(at as int, b@, j as int, next as int) =~= out@ + chk_insns(at + 6, b@, j + 1, next as int));
        }
        j += 1;
    }
    assert(chk_insns(a + 6 * n, b@, n as int, next as int) =~= Seq::<Insn>::empty());
    assert(out@ =~= start + chk_insns(a as int, b@, 0, next as int));
}

/// Appends the moves of `n` units at `a` to `out` ([`adv_insns`]).
fn ra_b(out: &mut Ops, a: usize, n: usize, back: usize)
    requires
        a + 3 * n < 0x4000_0000,
        n <= 4,
        back < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + adv_insns(a as int, n as int, back as int),
{
    let ghost start = old(out)@;
    let mut i: usize = 0;
    assert(start + adv_insns(a as int, n as int, back as int) =~= out@ + adv_insns(a as int, n as int, back as int));
    while i < n
        invariant
            i <= n <= 4,
            a + 3 * n < 0x4000_0000,
            back < 0x4000_0000,
            out.low(),
            start + adv_insns(a as int, n as int, back as int) == out@ + adv_insns(a + 3 * i, n - i, back as int),
        decreases n - i,
    {
        let ghost pre = out@;
        let at = a + 3 * i;
        out.push(Op::CmpPosLen);
        out.push(bc_x(at + 1, Cond::Hs, back));
        out.push(Op::IncPos);
        proof {
            let h = seq![Insn::CmpX2X1, bc(at + 1, Cond::Hs, back as int), Insn::AddX2];
            assert(out@ =~= pre + h);
            assert(adv_insns(at as int, n - i, back as int) == h + adv_insns(at + 3, n - i - 1, back as int));
            assert(pre + adv_insns(at as int, n - i, back as int) =~= out@ + adv_insns(at + 3, n - i - 1, back as int));
        }
        i += 1;
    }
    assert(adv_insns(a + 3 * n, 0, back as int) =~= Seq::<Insn>::empty());
    assert(out@ =~= start + adv_insns(a as int, n as int, back as int));
}

/// Appends [`rl_loop`] at `h` to `out`.
fn rl_loop_b(out: &mut Ops, h: usize, b: &Vec<u8>, back: usize)
    requires
        h < 0x0800_1000,
        1 <= b@.len() <= 4,
        back < 0x1000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + rl_loop(h as int, b@, back as int),
{
    let ghost s0 = old(out)@;
    let n = b.len();
    let done = h + 3 + 9 * n;
    out.push(super::btvalidate::cbx_x(h, 14, false, done));
    rc_b(out, h + 1, b, done);
    ra_b(out, h + 1 + 6 * n, n, back);
    out.push(Op::SubImm { d: 14, n: 14, imm: 1 });
    out.push(b_to_x(h + 2 + 9 * n, h));
    assert(out@ =~= s0 + rl_loop(h as int, b@, back as int));
}

/// Appends [`rlit_insns`]' words at `q` to `out`, from their operands:
/// block word `d`, the literal `b`, the site `site`, the next head `nh`.
/// Its own prover: in the module's shared one its count moves with what
/// the others declare (#2047's full run: 79% of its rlimit; 34% on main,
/// 44% alone).
#[allow(clippy::too_many_arguments)]
#[verifier::spinoff_prover]
fn rlit_seq_b(out: &mut Ops, q: usize, d: u32, b: &Vec<u8>, greedy: bool, site: u32, nh: usize, l: &BtLayout)
    requires
        q < 0x0800_0010,
        d < 0x1000,
        1 <= b@.len() <= 4,
        nh < 0x0800_0000,
        l.back < 0x1000_0000,
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        l.fb < 0x1000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + (seq![Insn::Mov { d: 17, s: 2 }, Insn::LdrBlk { t: 14, k: (d + 1) as u32 }] + rl_loop(
            q + 2,
            b@,
            l.back as int,
        ) + rl_floor(rl_done(q as int, b@.len() as int), d, l.back as int) + rl_push(
            q as int,
            b@.len() as int,
            l.lay(),
            site as int,
            greedy,
        ) + seq![b_to(rl_nx(q as int, b@.len() as int, l.lay(), greedy), nh as int)]),
{
    let ghost s0 = old(out)@;
    let n = b.len();
    let done = q + 5 + 9 * n;
    let push = 11 + 2 * (super::btvalidate::nv_x(l) as usize);
    let nx = if greedy {
        done + 5 + push
    } else {
        done + 4
    };
    proof {
        super::btrun::lemma_snap_len(0, nv(l.lay()));
    }
    assert(nx as int == rl_nx(q as int, n as int, l.lay(), greedy));
    out.push(Op::Mov { d: 17, s: 2 });
    out.push(Op::LoadBlk { t: 14, k: d + 1 });
    let ghost o1 = out@;
    rl_loop_b(out, q + 2, b, l.back);
    let ghost o2 = out@;
    out.push(Op::LoadBlk { t: 15, k: d });
    out.push(Op::AddReg { d: 14, n: 17, m: 15 });
    out.push(Op::CmpReg { n: 2, m: 14 });
    out.push(bc_x(done + 3, Cond::Lo, l.back));
    let ghost o3 = out@;
    assert(o3 =~= o2 + rl_floor(done as int, d, l.back as int));
    if greedy {
        out.push(bc_x(done + 4, Cond::Ls, nx));
        super::btvalidate::push_b(out, done + 5, site, l);
    }
    let ghost o4 = out@;
    assert(o4 =~= o3 + rl_push(q as int, n as int, l.lay(), site as int, greedy));
    out.push(b_to_x(nx, nh));
    assert(out@ =~= s0 + (seq![Insn::Mov { d: 17, s: 2 }, Insn::LdrBlk { t: 14, k: (d + 1) as u32 }] + rl_loop(
        q + 2,
        b@,
        l.back as int,
    ) + rl_floor(rl_done(q as int, n as int), d, l.back as int) + rl_push(q as int, n as int, l.lay(), site as int, greedy)
        + seq![b_to(rl_nx(q as int, n as int, l.lay(), greedy), nh as int)]));
}

/// Appends the body of the repeated literal at `k` at `q` to `out`
/// (`btvalidate::tmpl_b`'s arm): [`rlit_insns`], stated as `body_insns`.
pub(crate) fn rlit_body_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        k + 1 < p.insts@.len(),
        p.insts@[k as int] is RepeatOne,
        rlit_at(*p, k as int),
        super::btsim::inst_ok(*p, l.lay(), k as int),
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + super::btsim::body_insns(*p, l.lay(), k as int, q as int),
{
    let ghost lay = l.lay();
    proof {
        lemma_rlit_ok_of(*p, lay, k as int);
    }
    let mode = match p.insts[k] {
        Inst::RepeatOne { mode, .. } => mode,
        _ => RepeatMode::Greedy,
    };
    let b = match p.insts[k + 1] {
        Inst::Literal(i) => &p.literals[i as usize],
        _ => &p.literals[0],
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
    rlit_seq_b(out, q, d, b, greedy, site, nh, l);
    proof {
        lemma_rlit_len(q as int, lay, k as int, mode, b@);
    }
}

/// Appends the resume template of the greedy repeated literal at `k`, of
/// site `site`, at `q` to `out` (`btvalidate::resume_b`'s arm):
/// [`rlit_res_insns`], stated as `resume_insns`.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub(crate) fn rlit_res_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, site: u32, q: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] super::btsim::inst_ok(*p, l.lay(), j),
        l.site@[k as int] < l.res@.len(),
        site == l.site@[k as int],
        q == l.res@[site as int],
        p.insts@[k as int] is RepeatOne,
        k + 1 < p.insts@.len(),
        rlit_at(*p, k as int),
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + super::btsim::resume_insns(*p, l.lay(), k as int),
{
    let ghost start = old(out)@;
    let ghost lay = l.lay();
    assert(lay.site[k as int] == site as int);
    assert(lay.res[site as int] == q as int);
    assert(super::btsim::inst_ok(*p, lay, k as int));
    proof {
        lemma_rlit_ok_of(*p, lay, k as int);
    }
    let n: usize = match p.insts[k + 1] {
        Inst::Literal(i) => p.literals[i as usize].len(),
        _ => 0,
    };
    let nh = l.heads[k + 2];
    assert(lay.heads[k + 2] == nh as int);
    let plen = 11 + 2 * (super::btvalidate::nv_x(l) as usize);
    super::btvalidate::chg_b(out, q, 1);
    let ghost o1 = out@;
    let q2 = q + 2;
    let e = q2 + 3 * n;
    let cont = e + 2 + plen;
    let mut j: usize = 0;
    while j < n
        invariant
            n <= 4,
            j <= n,
            q2 < 0x0800_0010,
            out.low(),
            o1 + rl_give(q2 as int, n as int) == out@ + rl_give(q2 + 3 * j, n - j),
        decreases n - j,
    {
        let ghost pre = out@;
        let at = q2 + 3 * j;
        out.push(Op::CmpReg { n: 2, m: 14 });
        out.push(bc_x(at + 1, Cond::Ls, 4));
        out.push(Op::PrevPos { t: 2 });
        proof {
            let h = seq![Insn::CmpReg { n: 2, m: 14 }, bc(at + 1, Cond::Ls, bail_pc()), Insn::SubX2 { t: 2 }];
            assert(out@ =~= pre + h);
            assert(rl_give(at as int, n - j) == h + rl_give(at + 3, n - j - 1));
        }
        j += 1;
    }
    assert(rl_give(q2 + 3 * n, 0) =~= Seq::<Insn>::empty());
    out.push(Op::CmpReg { n: 2, m: 14 });
    out.push(bc_x(e + 1, Cond::Ls, cont));
    super::btvalidate::push_b(out, e + 2, site, l);
    out.push(b_to_x(cont, nh));
    proof {
        reveal(super::btsim::resume_insns);
        reveal(rlit_res_insns);
        super::btrun::lemma_snap_len(0, nv(lay));
    }
    assert(out@ =~= start + super::btsim::resume_insns(*p, lay, k as int));
}

/// `vm::bt::bt_scan`'s admission of the `RepeatOne` at `i` over the
/// `Literal` after it: greedy or possessive, the literal one the spec
/// covers (`spec::moves`), of at most four units, and no lazy cut
/// (`btutf::rlit_free`). Layer 1 takes it ([`rlit_ok`]) when its units
/// are at or above 0x80.
pub(crate) fn rlit_scan_x<U>(p: &Program<U>, i: usize) -> (r: bool)
    requires
        i + 1 < p.insts@.len(),
        p.insts@[i as int] is RepeatOne,
        p.insts@[i + 1] is Literal,
    ensures
        r ==> crate::vm::spec::moves(*p, p.insts@[i + 1]) && !super::btutf::lazy_cut(*p),
{
    let _n = p.insts.len();
    if p.compile_options & crate::options::MATCH_INVALID_UTF != 0 {
        return false;
    }
    let lazy = match p.insts[i] {
        Inst::RepeatOne { mode, .. } => matches!(mode, RepeatMode::Lazy),
        _ => true,
    };
    if lazy {
        return false;
    }
    match p.insts[i + 1] {
        Inst::Literal(j) => (j as usize) < p.literals.len() && 1 <= p.literals[j as usize].len()
            && p.literals[j as usize].len() <= 4,
        _ => false,
    }
}

} // verus!

verus! {

// ---- JS3': the premise ----

/// The `RepeatOne` at `k` is a greedy or possessive one over a
/// `Literal`: the dispatch's arm (BT-rep-lit).
pub(crate) open spec fn rlit_at(p: Program<u8>, k: int) -> bool {
    &&& p.insts@[k] matches Inst::RepeatOne { mode, .. } && mode != RepeatMode::Lazy
    &&& p.insts@[k + 1] is Literal
}

/// The literal of the `RepeatOne` at `k`.
pub(crate) open spec fn rlit_lit(p: Program<u8>, k: int) -> Seq<u8> {
    lit_of(p, p.insts@[k + 1])
}

/// `btsim::inst_ok` of a `RepeatOne` over a literal at `k`: one to four
/// units, each at or above 0x80; no lazy cut (its compares read units at
/// or above 0x80 without bailing, `btutf::rlit_free`); its data words
/// (the minimum's units, and `rep_data`'s figure of the counts); and a
/// site exactly when it is greedy.
pub(crate) open spec fn rlit_ok(p: Program<u8>, l: BtLay, k: int) -> bool {
    let (min, max, mode) = rep_args(p.insts@[k]);
    let b = rlit_lit(p, k);
    &&& lit_ok(p, p.insts@[k + 1])
    &&& forall|i: int| 0 <= i < b.len() ==> 0x80 <= #[trigger] b[i]
    &&& !super::btutf::lazy_cut(p)
    &&& super::btsim::data_at(l, l.dw[k], min * b.len())
    &&& super::btsim::data_at(l, l.dw[k] + 1, super::btsim::rep_data(min, max, mode))
    &&& if mode == RepeatMode::Possessive {
        l.site[k] == -1
    } else {
        0 <= l.site[k] < nsites(l)
    }
}

/// The body of the `RepeatOne` over a literal at `k` at `q`
/// (`btsim::body_insns`' arm): [`rlit_insns`], opaque, of the repeat's
/// mode and literal.
pub(crate) open spec fn rlit_body(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    rlit_insns(q, l, k, rep_args(p.insts@[k]).2, rlit_lit(p, k))
}

/// [`rlit_body`] unfolded.
pub(crate) proof fn lemma_rlit_body(p: Program<u8>, l: BtLay, k: int, q: int)
    ensures
        rlit_body(p, l, k, q) == rlit_insns(q, l, k, rep_args(p.insts@[k]).2, rlit_lit(p, k)),
{
}

/// The resume of the greedy `RepeatOne` over a literal at `k` at `q0`
/// (`btsim::resume_insns`' arm).
pub(crate) open spec fn rlit_res(p: Program<u8>, l: BtLay, k: int, q0: int) -> Seq<Insn> {
    rlit_res_insns(q0, l, k, rlit_lit(p, k).len() as int)
}

/// [`rlit_res`] unfolded.
pub(crate) proof fn lemma_rlit_res(p: Program<u8>, l: BtLay, k: int, q0: int)
    ensures
        rlit_res(p, l, k, q0) == rlit_res_insns(q0, l, k, rlit_lit(p, k).len() as int),
{
}

/// What the dispatch gives of the `RepeatOne` over a literal at `k` from
/// `bt_code`: [`rlit_ok`], the body past its head's charge, a greedy
/// repeat's site and resume template, and the head after its item
/// charging.
pub(crate) open spec fn rlit_code(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int) -> bool {
    let (min, max, mode) = rep_args(p.insts@[k]);
    let q = l.heads[k] + super::btsim::chg_len(l.chg[k]);
    &&& 0 <= k
    &&& k + 2 < p.insts@.len()
    &&& !p.utf
    &&& rlit_at(p, k)
    &&& rlit_ok(p, l, k)
    &&& l.chg[k + 2] > 0
    &&& 1 <= nv(l)
    &&& at_code(is, q, rlit_insns(q, l, k, mode, rlit_lit(p, k)))
    &&& (mode == RepeatMode::Possessive) == (l.site[k] == -1)
    &&& mode == RepeatMode::Greedy ==> 0 <= l.site[k] < nsites(l) && l.sitek[l.site[k]] == k && at_code(
        is,
        l.res[l.site[k]],
        rlit_res_insns(l.res[l.site[k]], l, k, rlit_lit(p, k).len() as int),
    )
}

/// `btsim::inst_ok` of a `RepeatOne` over a literal: [`rlit_ok`],
/// revealed here alone so that its callers do not carry `inst_ok`'s other
/// arms.
pub(crate) proof fn lemma_rlit_ok_of(p: Program<u8>, l: BtLay, k: int)
    requires
        super::btsim::inst_ok(p, l, k),
        rlit_at(p, k),
    ensures
        rlit_ok(p, l, k),
        k + 2 < p.insts@.len(),
{
    reveal(super::btsim::inst_ok);
}

/// [`rlit_code`] of a `RepeatOne` over a literal from `bt_code`.
pub(crate) proof fn lemma_rlit_code(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int)
    requires
        super::btsim::bt_code(is, p, l),
        0 <= k < p.insts@.len(),
        rlit_at(p, k),
    ensures
        rlit_code(is, p, l, k),
{
    assert(super::btsim::inst_ok(p, l, k));
    lemma_rlit_ok_of(p, l, k);
    super::btnative::lemma_body_code(is, p, l, k);
    super::btnative::lemma_charges(p, l, k);
    assert(super::btsim::goes_to(p.insts@[k], k, k + 2));
    if rep_args(p.insts@[k]).2 == RepeatMode::Greedy {
        let s = l.site[k];
        assert(l.sitek[s] == k);
        assert(at_code(is, l.res[s], super::btsim::resume_insns(p, l, l.sitek[s])));
        reveal(super::btsim::resume_insns);
    }
}

// ---- JS3': the spec's steps ----

/// `run_t`'s step (`vm_run_csm`'s) at a `RepeatOne` the spec covers:
/// `rep_start`'s.
proof fn lemma_vm_rl(
    p: Program<u8>,
    l: super::btsim::BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    mem: super::btsim::BMem,
    cfg: crate::vm::spec::Config,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
)
    requires
        f >= 1,
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is RepeatOne,
        crate::vm::spec::rep_local(p, cfg.pc),
    ensures
        ({
            let (min, max, mode) = rep_args(p.insts@[cfg.pc]);
            super::btnative::run_t(p, l, v, mem, cfg, st, f) == super::btnative::rep_t(
                p,
                l,
                v,
                mem,
                cfg,
                crate::vm::spec::rep_start(p, v.s, cfg.pc, cfg.pos, min, max, mode),
                st,
                (f - 1) as nat,
            )
        }),
{
    crate::vm::nlrep::lemma_local_not_nl(p, cfg.pc);
    reveal_with_fuel(crate::vm::spec_csm::vm_run_csm, 1);
    reveal_with_fuel(crate::vm::spec_csm::vm_back_csm, 1);
    reveal_with_fuel(crate::vm::spec_csm::vm_rep_csm, 1);
}

/// `back_t` (`vm_back_csm`) onto a repeat's choice point: `rep_back`'s
/// step.
proof fn lemma_vm_back_rl(
    p: Program<u8>,
    l: super::btsim::BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    mem: super::btsim::BMem,
    st: Seq<crate::vm::spec::ChoiceC>,
    x: crate::vm::spec::Config,
    aux: int,
    f: nat,
)
    requires
        f >= 1,
        crate::vm::spec::rep_local(p, x.pc),
    ensures
        super::btnative::back_t(p, l, v, mem, st.push(crate::vm::spec::ChoiceC::Rep(x, aux)), f)
            == super::btnative::rep_t(
            p,
            l,
            v,
            mem,
            x,
            crate::vm::spec::rep_back(p, v.s, x.pc, x.pos, aux),
            st,
            (f - 1) as nat,
        ),
{
    crate::vm::nlrep::lemma_local_not_nl(p, x.pc);
    crate::vm::spec_vlb::lemma_rep_not_retry(p, x.pc);
    reveal_with_fuel(crate::vm::spec_csm::vm_run_csm, 1);
    reveal_with_fuel(crate::vm::spec_csm::vm_back_csm, 1);
    reveal_with_fuel(crate::vm::spec_csm::vm_rep_csm, 1);
    let s2 = st.push(crate::vm::spec::ChoiceC::Rep(x, aux));
    assert(s2.drop_last() =~= st);
    assert(s2.last() == crate::vm::spec::ChoiceC::Rep(x, aux));
}

/// The repeat over a literal is one the spec covers, and its run fails at
/// once on nothing.
proof fn lemma_rl_local(p: Program<u8>, s: Seq<u8>, k: int, pos: int)
    requires
        0 <= k,
        k + 2 < p.insts@.len(),
        k < 0x1000,
        p.insts@[k] is RepeatOne,
        lit_ok(p, p.insts@[k + 1]),
    ensures
        crate::vm::spec::rep_local(p, k),
        !crate::vm::spec::rep_quick_fail(p, s, pos, rep_args(p.insts@[k]).0, p.insts@[k + 1]),
{
    crate::vm::spec::lemma_rep_local_is(p, k);
    assert(crate::vm::spec::moves(p, p.insts@[k + 1]));
    reveal(crate::vm::spec::rep_quick_fail);
    reveal(crate::vm::spec::any_unit_spec);
    assert(!crate::vm::spec::any_unit_spec(p, p.insts@[k + 1]));
}

// ---- JS3': the body ----

/// The floor test at `x` ([`rl_floor`]): block word `d` and the run start
/// in x17 summed into x14, the position compared with it, and below it to
/// `back`.
proof fn lemma_rl_floor_run(is: Seq<Insn>, c: Bm, mem: BMem, d: u32, back: int) -> (r: Bm)
    requires
        at_code(is, c.m.pc, rl_floor(c.m.pc, d, back)),
        regs_ok(c.m),
        0 <= d < c.blk.len(),
        0 <= c.blk[d as int],
        c.m.x[17] + c.blk[d as int] < m64(),
        place(c.m.pc + 3),
        place(back),
    ensures
        exec_b(is, c, mem, 4) == Some(r),
        regs_ok(r.m),
        r.m.x[14] == c.m.x[17] + c.blk[d as int],
        forall|i: int| 0 <= i < 32 && i != 14 && i != 15 ==> #[trigger] r.m.x[i] == c.m.x[i],
        r.blk == c.blk && r.fr == c.fr,
        r.m.fa == c.m.x[2] && r.m.fb == r.m.x[14],
        r.m.pc == if c.m.x[2] < r.m.x[14] {
            back
        } else {
            c.m.pc + 4
        },
{
    let x = c.m.pc;
    let t = rl_floor(x, d, back);
    lemma_at(is, x, t, 0);
    lemma_s_ldr(is, c, mem, 15, d);
    let c4 = exec_b(is, c, mem, 1)->0;
    lemma_at(is, x, t, 1);
    lemma_s_addreg(is, c4, mem, 14, 17, 15);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_at(is, x, t, 2);
    lemma_s_cmpreg(is, c5, mem, 2, 14);
    let c6 = exec_b(is, c5, mem, 1)->0;
    lemma_at(is, x, t, 3);
    lemma_s_bc(is, c6, mem, Cond::Lo, back);
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_then(is, c, c4, c5, mem, 1, 1);
    lemma_then(is, c, c5, c6, mem, 2, 1);
    lemma_then(is, c, c6, c7, mem, 3, 1);
    c7
}

/// The body's parts at their places (code only).
proof fn lemma_rlit_parts(is: Seq<Insn>, q: int, l: BtLay, k: int, mode: RepeatMode, b: Seq<u8>)
    requires
        at_code(is, q, rlit_insns(q, l, k, mode, b)),
        1 <= nv(l),
    ensures
        ({
            let n = b.len() as int;
            let d = l.dw[k] as u32;
            let done = rl_done(q, n);
            let greedy = mode == RepeatMode::Greedy;
            let nx = rl_nx(q, n, l, greedy);
            &&& is[q] == (Insn::Mov { d: 17, s: 2 })
            &&& is[q + 1] == (Insn::LdrBlk { t: 14, k: (d + 1) as u32 })
            &&& at_code(is, q + 2, rl_loop(q + 2, b, l.back))
            &&& at_code(is, done, rl_floor(done, d, l.back))
            &&& greedy ==> at_code(is, done + 4, seq![bc(done + 4, Cond::Ls, nx)]) && at_code(
                is,
                done + 5,
                push_insns(done + 5, l.site[k], l),
            )
            &&& at_code(is, nx, seq![b_to(nx, l.heads[k + 2])])
            &&& q + rlit_len(l, mode, n) <= is.len()
            &&& nx + 1 == q + rlit_len(l, mode, n)
        }),
{
    let n = b.len() as int;
    let d = l.dw[k] as u32;
    let done = rl_done(q, n);
    let greedy = mode == RepeatMode::Greedy;
    let nx = rl_nx(q, n, l, greedy);
    lemma_rlit_len(q, l, k, mode, b);
    let a = seq![Insn::Mov { d: 17, s: 2 }, Insn::LdrBlk { t: 14, k: (d + 1) as u32 }];
    let lo = rl_loop(q + 2, b, l.back);
    let fl = rl_floor(done, d, l.back);
    let pu = rl_push(q, n, l, l.site[k], greedy);
    let e = seq![b_to(nx, l.heads[k + 2])];
    lemma_at_code_split(is, q, a + lo + fl + pu, e);
    lemma_at_code_split(is, q, a + lo + fl, pu);
    lemma_at_code_split(is, q, a + lo, fl);
    lemma_at_code_split(is, q, a, lo);
    lemma_at(is, q, a, 0);
    lemma_at(is, q, a, 1);
    super::btrun::lemma_snap_len(0, nv(l));
    if greedy {
        let c0 = seq![bc(done + 4, Cond::Ls, nx)];
        let pp = push_insns(done + 5, l.site[k], l);
        assert(pu == c0 + pp);
        lemma_at_code_split(is, done + 4, c0, pp);
    }
}

/// The body's run at `q` up to its tail: the run start in x17, the counts
/// (block word `d + 1`) in x14, the literal's run under them, then the
/// floor (the start plus the minimum's units, block word `d`) in x14, to
/// the backtrack routine when the run ends below it.
#[verifier::spinoff_prover]
proof fn lemma_rlit_pre(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    c: Bm,
    st: Seq<crate::vm::spec::ChoiceC>,
    k: int,
) -> (r: (nat, Bm))
    requires
        super::btsim::bt_code(is, p, l),
        super::btnative::rel_core(c, mem, p, l, v, st),
        rlit_code(is, p, l, k),
        c.m.pc == l.heads[k] + super::btsim::chg_len(l.chg[k]),
        c.m.x[2] <= v.s.len(),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept_rep(r.1, c),
        ({
            let (min, max, mode) = rep_args(p.insts@[k]);
            let n = rlit_lit(p, k).len() as int;
            let run = take_run(p, v.s, p.insts@[k + 1], c.m.x[2], super::btsim::rep_data(min, max, mode) as nat);
            &&& r.1.m.x[2] == run.1
            &&& r.1.m.x[14] == c.m.x[2] + min * n
            &&& r.1.m.fa == r.1.m.x[2] && r.1.m.fb == r.1.m.x[14]
            &&& r.1.m.pc == if run.1 < c.m.x[2] + min * n {
                l.back
            } else {
                rl_done(c.m.pc, n) + 4
            }
        }),
{
    hide(super::btnative::stack_enc);
    let q = c.m.pc;
    let (min, max, mode) = rep_args(p.insts@[k]);
    let item = p.insts@[k + 1];
    let b = rlit_lit(p, k);
    let n = b.len() as int;
    let d = l.dw[k] as u32;
    let dd = l.dw[k];
    let done = rl_done(q, n);
    lemma_rlit_parts(is, q, l, k, mode, b);
    assert(c.blk[super::btsim::d0(l) + (dd - super::btsim::d0(l))] == l.data[dd - super::btsim::d0(l)]);
    assert(c.blk[super::btsim::d0(l) + (dd + 1 - super::btsim::d0(l))] == l.data[dd + 1 - super::btsim::d0(l)]);
    assert(d as int == dd && (d + 1) as u32 as int == dd + 1);
    let w = super::btsim::rep_data(min, max, mode);
    lemma_s_mov(is, c, mem, 17, 2);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_ldr(is, c1, mem, 14, (d + 1) as u32);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    assert(c2.m.x[14] == w && c2.m.x[17] == c.m.x[2] && c2.m.x[2] == c.m.x[2]);
    let (j3, c3) = lemma_rl_loop_run(is, c2, mem, p, item, q + 2, l.back, w as nat);
    lemma_then(is, c, c2, c3, mem, 2, j3);
    assert(c3.m.pc == done);
    assert(c.blk[dd] == min * n);
    assert(0 <= min * n <= 4 * 0xFFFF_FFFF) by (nonlinear_arith)
        requires
            0 <= min <= 0xFFFF_FFFF,
            1 <= n <= 4,
    ;
    let c7 = lemma_rl_floor_run(is, c3, mem, d, l.back);
    lemma_then(is, c, c3, c7, mem, (2 + j3) as nat, 4);
    assert(kept_rep(c7, c));
    ((2 + j3 + 4) as nat, c7)
}

/// The body of a greedy or possessive `RepeatOne` over a literal (past
/// its head's charge) steps as `run_t` does (JS3'): `rep_start`'s run
/// of the literal under the maximum, short of the minimum to the
/// backtrack routine; else on after the item, a greedy repeat with the
/// frame of its counts to give back when it took more than the minimum.
/// The run reads no unit through the class map and never bails, and its
/// read set is the next term's (`btutf::rlit_free`).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rlit_go(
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
        rlit_code(is, p, l, cfg.pc),
    ensures
        super::btnative::way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
{
    hide(super::btnative::stack_enc);
    let k = cfg.pc;
    let q = c.m.pc;
    let pos = cfg.pos;
    let s = v.s;
    let (min, max, mode) = rep_args(p.insts@[k]);
    let item = p.insts@[k + 1];
    let b = rlit_lit(p, k);
    let n = b.len() as int;
    let done = rl_done(q, n);
    let greedy = mode == RepeatMode::Greedy;
    let nx = rl_nx(q, n, l, greedy);
    super::btnative::lemma_charges(p, l, k);
    lemma_rlit_parts(is, q, l, k, mode, b);
    let (j0, c7) = lemma_rlit_pre(is, mem, p, l, v, c, st, k);
    let wd = super::btsim::rep_data(min, max, mode) as nat;
    let run = take_run(p, s, item, pos, wd);
    lemma_take_lit(p, s, item, pos, wd);
    // The spec's step: the same run under `rep_want`, which bounds no run
    // short of `usize::MAX`.
    let f1 = (f - 1) as nat;
    let t = super::btnative::run_t(p, l, v, mem, cfg, st, f);
    lemma_rl_local(p, s, k, pos);
    lemma_vm_rl(p, l, v, mem, cfg, st, f);
    lemma_lit_item(p, s, pos, item);
    let want = crate::vm::spec::rep_want(min, max, mode);
    if max == u32::MAX {
        assert(run.0 <= s.len()) by (nonlinear_arith)
            requires
                run.1 == pos + run.0 * n,
                run.1 <= s.len(),
                0 <= pos,
                1 <= n,
        ;
        crate::vm::spec::lemma_take_prefix(p, s, item, pos, want, wd);
    }
    assert(crate::vm::spec::take_run(p, s, item, pos, want) == run);
    let r = crate::vm::spec::rep_start(p, s, k, pos, min, max, mode);
    super::btrep::lemma_vm_rep_cs(p, l, v, mem, cfg, r, st, f1);
    super::btutf::lemma_reads_rep(p, v, cfg, st, f, min, max, mode);
    super::btutf::lemma_reads_rep_c(p, v, cfg, r, st, f1);
    assert(super::btutf::rlit_free(p, k));
    if run.1 < pos + min * n {
        assert(run.0 < min) by (nonlinear_arith)
            requires
                run.1 == pos + run.0 * n,
                run.1 < pos + min * n,
                1 <= n,
        ;
        assert(r == crate::vm::spec::RepNext::Fail);
        assert(super::btnative::rel_core(c7, mem, p, l, v, st));
        return super::btnative::Way { j: j0, e: c7, nx: super::btnative::Nx::Back(st, f1) };
    }
    assert(run.0 >= min) by (nonlinear_arith)
        requires
            run.1 == pos + run.0 * n,
            run.1 >= pos + min * n,
            1 <= n,
    ;
    crate::vm::spec::lemma_take_prefix(p, s, item, pos, min as nat, wd);
    lemma_take_lit(p, s, item, pos, min as nat);
    let floor = pos + min * n;
    assert(take_run(p, s, item, pos, min as nat).1 == floor);
    let ch = crate::vm::spec::rep_choice(k, run.1, floor, min, max, mode);
    assert(r == crate::vm::spec::RepNext::Go(run.1, ch));
    let cfg2 = crate::vm::spec::moved(cfg, k + 2, run.1);
    super::btnative::lemma_moved_vars(c.blk, l, cfg, k + 2, run.1);
    assert(super::btnative::rel_core(c7, mem, p, l, v, st));
    if greedy {
        lemma_at(is, done + 4, seq![bc(done + 4, Cond::Ls, nx)], 0);
        lemma_s_bc(is, c7, mem, Cond::Ls, nx);
        let c8 = exec_b(is, c7, mem, 1)->0;
        lemma_then(is, c, c7, c8, mem, j0, 1);
        if run.1 <= floor {
            assert(ch is None);
            let w2 = super::btrep::lemma_rep_cont(is, mem, p, l, v, c8, st, k, cfg2, f1);
            return super::btnative::lemma_way_after(is, mem, p, l, v, c, c8, j0 + 1, w2, t);
        }
        let y = crate::vm::spec::moved(cfg, k, run.1);
        super::btnative::lemma_moved_vars(c.blk, l, cfg, k, run.1);
        let (jp, c9) = super::btrep::lemma_rep_push(is, mem, p, l, v, c8, st, k, y, floor, done + 5);
        lemma_then(is, c, c8, c9, mem, j0 + 1, jp);
        if c9.m.pc == bail_pc() {
            return super::btnative::Way { j: j0 + 1 + jp, e: c9, nx: super::btnative::Nx::Bail };
        }
        let st2 = st.push(crate::vm::spec::ChoiceC::Rep(y, floor));
        assert(crate::vm::spec::push_lift(st, ch, cfg) == st2);
        let w2 = super::btrep::lemma_rep_cont(is, mem, p, l, v, c9, st2, k, cfg2, f1);
        super::btnative::lemma_way_after(is, mem, p, l, v, c, c9, j0 + 1 + jp, w2, t)
    } else {
        assert(ch is None);
        let w2 = super::btrep::lemma_rep_cont(is, mem, p, l, v, c7, st, k, cfg2, f1);
        super::btnative::lemma_way_after(is, mem, p, l, v, c, c7, j0, w2, t)
    }
}

// ---- JS3': the resume ----

/// The give-back at `q` of `n` units ([`rl_give`]) from the run's end in
/// x2 and its floor in x14: to the bail exit where fewer than `n` units
/// are above the floor, else on past it `n` units back.
proof fn lemma_rl_give_run(is: Seq<Insn>, c: Bm, mem: BMem, q: int, n: int) -> (r: (nat, Bm))
    requires
        at_code(is, q, rl_give(q, n)),
        0 <= n,
        n >= 1 || c.m.x[2] >= c.m.x[14],
        c.m.pc == q,
        regs_ok(c.m),
        0 <= c.m.x[14],
        place(q + 3 * n),
        place(bail_pc()),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        regs_ok(r.1.m),
        forall|i: int| 0 <= i < 32 && i != 2 ==> #[trigger] r.1.m.x[i] == c.m.x[i],
        r.1.blk == c.blk && r.1.fr == c.fr,
        r.1.m.pc == if c.m.x[2] >= c.m.x[14] + n {
            q + 3 * n
        } else {
            bail_pc()
        },
        c.m.x[2] >= c.m.x[14] + n ==> r.1.m.x[2] == c.m.x[2] - n,
    decreases n,
{
    if n <= 0 {
        assert(exec_b(is, c, mem, 0) == Some(c)) by {
            reveal_with_fuel(exec_b, 1);
        }
        return (0, c);
    }
    let h = seq![Insn::CmpReg { n: 2, m: 14 }, bc(q + 1, Cond::Ls, bail_pc()), Insn::SubX2 { t: 2 }];
    assert(rl_give(q, n) == h + rl_give(q + 3, n - 1));
    lemma_at_code_split(is, q, h, rl_give(q + 3, n - 1));
    lemma_give_len(q + 3, n - 1);
    lemma_at(is, q, h, 0);
    lemma_at(is, q, h, 1);
    lemma_at(is, q, h, 2);
    lemma_s_cmpreg(is, c, mem, 2, 14);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_bc(is, c1, mem, Cond::Ls, bail_pc());
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    if c.m.x[2] <= c.m.x[14] {
        return (2, c2);
    }
    lemma_s_subx2(is, c2, mem);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    let (j, d) = lemma_rl_give_run(is, c3, mem, q + 3, n - 1);
    lemma_then(is, c, c3, d, mem, 3, j);
    ((3 + j) as nat, d)
}

/// The resume template of a greedy `RepeatOne` over a literal steps as
/// `back_t` does onto its frame (JS3'): its charge, then `rep_back`'s
/// give-back of the literal's units, stuck to the bail exit where fewer
/// are above the floor, else on after the item with the frame again while
/// above the floor.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rlit_resume(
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
        rlit_code(is, p, l, x.pc),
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
    hide(super::btnative::stack_enc);
    let k = x.pc;
    let pos = x.pos;
    let (min, max, mode) = rep_args(p.insts@[k]);
    assert(mode == RepeatMode::Greedy);
    let item = p.insts@[k + 1];
    let n = rlit_lit(p, k).len() as int;
    let sidx = l.site[k];
    let q0 = l.res[sidx];
    let q = q0 + 2;
    let e = q + 3 * n;
    let cont = e + 2 + push_len(l);
    lemma_rlit_res_len(q0, l, k, n);
    let ch = chg_insns(q0, 1);
    let gv = rl_give(q, n);
    let tt = seq![Insn::CmpReg { n: 2, m: 14 }, bc(e + 1, Cond::Ls, cont)];
    let pp = push_insns(e + 2, sidx, l);
    let z = seq![b_to(cont, l.heads[k + 2])];
    lemma_at_code_split(is, q0, ch + gv + tt + pp, z);
    lemma_at_code_split(is, q0, ch + gv + tt, pp);
    lemma_at_code_split(is, q0, ch + gv, tt);
    lemma_at_code_split(is, q0, ch, gv);
    let t = super::btnative::back_t(p, l, v, mem, st.push(crate::vm::spec::ChoiceC::Rep(x, aux)), f);
    let (j1, c1) = super::btrun::lemma_charge(is, c, mem, q0, 1);
    if c1.m.pc == bail_pc() {
        return super::btnative::Way { j: j1, e: c1, nx: super::btnative::Nx::Bail };
    }
    let f1 = (f - 1) as nat;
    lemma_rl_local(p, v.s, k, pos);
    lemma_vm_back_rl(p, l, v, mem, st, x, aux, f);
    assert(super::btnative::rel_core(c1, mem, p, l, v, st));
    assert(c1.m.x[14] == aux && c1.m.x[2] == pos);
    let (j2, c2) = lemma_rl_give_run(is, c1, mem, q, n);
    lemma_then(is, c, c1, c2, mem, j1, j2);
    if pos < aux + n {
        return super::btnative::Way { j: j1 + j2, e: c2, nx: super::btnative::Nx::Bail };
    }
    // `rep_back`: one literal back, its units.
    let bk = pos - n;
    assert(crate::vm::spec::give_back_spec(p, v.s, item, pos, aux) == Some(bk));
    let rb = crate::vm::spec::rep_back(p, v.s, k, pos, aux);
    let chb = if bk > aux {
        Some(crate::vm::spec::Choice::Rep(k, bk, aux))
    } else {
        None
    };
    assert(rb == crate::vm::spec::RepNext::Go(bk, chb));
    super::btrep::lemma_vm_rep_cs(p, l, v, mem, x, rb, st, f1);
    let cfg2 = crate::vm::spec::moved(x, k + 2, bk);
    super::btnative::lemma_moved_vars(c.blk, l, x, k + 2, bk);
    assert(st.push(crate::vm::spec::ChoiceC::Rep(x, aux)).drop_last() =~= st);
    super::btutf::lemma_reads_back(p, v, st.push(crate::vm::spec::ChoiceC::Rep(x, aux)), f);
    super::btutf::lemma_reads_rep_c(p, v, x, rb, st, f1);
    assert(super::btnative::rel_core(c2, mem, p, l, v, st));
    lemma_at(is, e, tt, 0);
    lemma_at(is, e, tt, 1);
    lemma_s_cmpreg(is, c2, mem, 2, 14);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_s_bc(is, c3, mem, Cond::Ls, cont);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, j1 + j2, 1);
    lemma_then(is, c, c3, c4, mem, j1 + j2 + 1, 1);
    assert(super::btnative::rel_core(c4, mem, p, l, v, st));
    if bk <= aux {
        let w2 = super::btrep::lemma_rep_cont(is, mem, p, l, v, c4, st, k, cfg2, f1);
        return super::btnative::lemma_way_after(is, mem, p, l, v, c, c4, j1 + j2 + 2, w2, t);
    }
    let y = crate::vm::spec::moved(x, k, bk);
    super::btnative::lemma_moved_vars(c.blk, l, x, k, bk);
    let (jp, c5) = super::btrep::lemma_rep_push(is, mem, p, l, v, c4, st, k, y, aux, e + 2);
    lemma_then(is, c, c4, c5, mem, j1 + j2 + 2, jp);
    if c5.m.pc == bail_pc() {
        return super::btnative::Way { j: j1 + j2 + 2 + jp, e: c5, nx: super::btnative::Nx::Bail };
    }
    let st2 = st.push(crate::vm::spec::ChoiceC::Rep(y, aux));
    assert(crate::vm::spec::push_lift(st, chb, x) == st2);
    let w2 = super::btrep::lemma_rep_cont(is, mem, p, l, v, c5, st2, k, cfg2, f1);
    super::btnative::lemma_way_after(is, mem, p, l, v, c, c5, j1 + j2 + 2 + jp, w2, t)
}

} // verus!

verus! {

// ---- JS7 ----

/// The compares carry the literal's units, each at or above 0x80
/// (`templates::wide_unit`), and the cursor's offsets.
proof fn lemma_rc_lowered(a: int, b: Seq<u8>, j: int, next: int, c: super::btenc::Ctx)
    requires
        forall|i: int| 0 <= i < b.len() ==> 0x80 <= #[trigger] b[i],
    ensures
        super::btlowered::lowered(chk_insns(a, b, j, next), c),
    decreases b.len() - j,
{
    if !(j < 0 || j >= b.len()) {
        let h = seq![
            Insn::AddImm { d: 15, n: 2, imm: j as u32 },
            Insn::CmpReg { n: 15, m: 1 },
            bc(a + 2, Cond::Hs, next),
            Insn::LdrbSubject { t: 9, m: 15 },
            Insn::CmpImm { n: 9, imm: b[j] as u32 },
            bc(a + 5, Cond::Ne, next),
        ];
        assert(super::templates::wide_unit(b[j] as u32));
        assert(super::btlowered::lowered(h, c));
        lemma_rc_lowered(a + 6, b, j + 1, next, c);
        super::btlowered::lemma_cat(h, chk_insns(a + 6, b, j + 1, next), c);
    }
}

/// The moves carry no immediate.
proof fn lemma_ra_lowered(a: int, n: int, back: int, c: super::btenc::Ctx)
    ensures
        super::btlowered::lowered(adv_insns(a, n, back), c),
    decreases n,
{
    if n > 0 {
        let h = seq![Insn::CmpX2X1, bc(a + 1, Cond::Hs, back), Insn::AddX2];
        assert(super::btlowered::lowered(h, c));
        lemma_ra_lowered(a + 3, n - 1, back, c);
        super::btlowered::lemma_cat(h, adv_insns(a + 3, n - 1, back), c);
    }
}

/// JS7 of the body: the literal's units (`templates::wide_unit`), and a
/// greedy repeat's push its site id, below the layout's site count.
pub(crate) proof fn lemma_rlit_lowered(q: int, l: BtLay, k: int, mode: RepeatMode, b: Seq<u8>)
    requires
        nsites(l) <= 1023,
        mode == RepeatMode::Greedy ==> 0 <= l.site[k] < nsites(l),
        forall|i: int| 0 <= i < b.len() ==> 0x80 <= #[trigger] b[i],
    ensures
        super::btlowered::lowered(rlit_insns(q, l, k, mode, b), super::btlowered::cx(l)),
{
    let c = super::btlowered::cx(l);
    let n = b.len() as int;
    let d = l.dw[k] as u32;
    let greedy = mode == RepeatMode::Greedy;
    let done = rl_done(q, n);
    let h = q + 2;
    reveal(rlit_insns);
    let a = seq![Insn::Mov { d: 17, s: 2 }, Insn::LdrBlk { t: 14, k: (d + 1) as u32 }];
    let lc = seq![cbx(h, 14, false, h + 3 + 9 * n)];
    let ck = chk_insns(h + 1, b, 0, h + 3 + 9 * n);
    let ad = adv_insns(h + 1 + 6 * n, n, l.back);
    let lz = seq![Insn::SubImm { d: 14, n: 14, imm: 1 }, b_to(h + 2 + 9 * n, h)];
    let fl = rl_floor(done, d, l.back);
    let pu = rl_push(q, n, l, l.site[k], greedy);
    let e = seq![b_to(rl_nx(q, n, l, greedy), l.heads[k + 2])];
    assert(rl_loop(h, b, l.back) == lc + ck + ad + lz);
    assert(super::btlowered::lowered(a, c));
    assert(super::btlowered::lowered(lc, c));
    lemma_rc_lowered(h + 1, b, 0, h + 3 + 9 * n, c);
    lemma_ra_lowered(h + 1 + 6 * n, n, l.back, c);
    assert(super::btlowered::lowered(lz, c));
    super::btlowered::lemma_cat(lc, ck, c);
    super::btlowered::lemma_cat(lc + ck, ad, c);
    super::btlowered::lemma_cat(lc + ck + ad, lz, c);
    assert(super::btlowered::lowered(fl, c));
    if greedy {
        let c0 = seq![bc(done + 4, Cond::Ls, rl_nx(q, n, l, greedy))];
        assert(super::btlowered::lowered(c0, c));
        super::btlowered::lemma_push(done + 5, l.site[k], l);
        super::btlowered::lemma_cat(c0, push_insns(done + 5, l.site[k], l), c);
    } else {
        assert(super::btlowered::lowered(pu, c));
    }
    assert(super::btlowered::lowered(e, c));
    super::btlowered::lemma_cat(a, rl_loop(h, b, l.back), c);
    super::btlowered::lemma_cat(a + rl_loop(h, b, l.back), fl, c);
    super::btlowered::lemma_cat(a + rl_loop(h, b, l.back) + fl, pu, c);
    super::btlowered::lemma_cat(a + rl_loop(h, b, l.back) + fl + pu, e, c);
}

/// The give-back carries no immediate.
proof fn lemma_give_lowered(q: int, n: int, c: super::btenc::Ctx)
    ensures
        super::btlowered::lowered(rl_give(q, n), c),
    decreases n,
{
    if n > 0 {
        let h = seq![Insn::CmpReg { n: 2, m: 14 }, bc(q + 1, Cond::Ls, bail_pc()), Insn::SubX2 { t: 2 }];
        assert(super::btlowered::lowered(h, c));
        lemma_give_lowered(q + 3, n - 1, c);
        super::btlowered::lemma_cat(h, rl_give(q + 3, n - 1), c);
    }
}

/// JS7 of the resume: its push's site id.
pub(crate) proof fn lemma_rlit_res_lowered(q0: int, l: BtLay, k: int, n: int)
    requires
        nsites(l) <= 1023,
        0 <= l.site[k] < nsites(l),
    ensures
        super::btlowered::lowered(rlit_res_insns(q0, l, k, n), super::btlowered::cx(l)),
{
    let c = super::btlowered::cx(l);
    let e = q0 + 2 + 3 * n;
    let cont = e + 2 + push_len(l);
    reveal(rlit_res_insns);
    let ch = chg_insns(q0, 1);
    let gv = rl_give(q0 + 2, n);
    let t = seq![Insn::CmpReg { n: 2, m: 14 }, bc(e + 1, Cond::Ls, cont)];
    let pu = push_insns(e + 2, l.site[k], l);
    let z = seq![b_to(cont, l.heads[k + 2])];
    assert(super::btlowered::lowered(ch, c));
    lemma_give_lowered(q0 + 2, n, c);
    assert(super::btlowered::lowered(t, c));
    super::btlowered::lemma_push(e + 2, l.site[k], l);
    assert(super::btlowered::lowered(z, c));
    super::btlowered::lemma_cat(ch, gv, c);
    super::btlowered::lemma_cat(ch + gv, t, c);
    super::btlowered::lemma_cat(ch + gv + t, pu, c);
    super::btlowered::lemma_cat(ch + gv + t + pu, z, c);
}

} // verus!

verus! {

// ---- The flags rule ----

/// The compares from unit `j` keep the flags rule: each `b.cond` follows
/// its compare, and goes to `next`, where a branch may land.
proof fn lemma_rc_flags(is: Seq<Insn>, a: int, b: Seq<u8>, j: int, next: int)
    requires
        0 <= j <= b.len(),
        0 <= a,
        at_code(is, a, chk_insns(a, b, j, next)),
        a + 6 * (b.len() - j) < 0x4_0000,
        0 <= next < 0x4_0000,
        super::emit::flags::lab(is, next),
    ensures
        super::op::aflags_in(is, a, a + 6 * (b.len() - j)),
    decreases b.len() - j,
{
    if j >= b.len() {
        return;
    }
    let h = seq![
        Insn::AddImm { d: 15, n: 2, imm: j as u32 },
        Insn::CmpReg { n: 15, m: 1 },
        bc(a + 2, Cond::Hs, next),
        Insn::LdrbSubject { t: 9, m: 15 },
        Insn::CmpImm { n: 9, imm: b[j] as u32 },
        bc(a + 5, Cond::Ne, next),
    ];
    assert(chk_insns(a, b, j, next) == h + chk_insns(a + 6, b, j + 1, next));
    lemma_at_code_split(is, a, h, chk_insns(a + 6, b, j + 1, next));
    lemma_chk_len(a + 6, b, j + 1, next);
    lemma_rc_flags(is, a + 6, b, j + 1, next);
    lemma_at(is, a, h, 0);
    lemma_at(is, a, h, 1);
    lemma_at(is, a, h, 2);
    lemma_at(is, a, h, 3);
    lemma_at(is, a, h, 4);
    lemma_at(is, a, h, 5);
    lemma_br(a + 2, next);
    lemma_br(a + 5, next);
    assert forall|pc: int| a <= pc < a + 6 * (b.len() - j) implies #[trigger] super::op::aflag_at(is, pc) by {
        if pc < a + 6 {
            assert(pc == a || pc == a + 1 || pc == a + 2 || pc == a + 3 || pc == a + 4 || pc == a + 5);
        }
    }
}

/// The moves keep the flags rule: each `b.hs` follows `cmp x2, x1`, to
/// `back`.
proof fn lemma_ra_flags(is: Seq<Insn>, a: int, n: int, back: int)
    requires
        0 <= n,
        0 <= a,
        at_code(is, a, adv_insns(a, n, back)),
        a + 3 * n < 0x4_0000,
        0 <= back < 0x4_0000,
        super::emit::flags::lab(is, back),
    ensures
        super::op::aflags_in(is, a, a + 3 * n),
    decreases n,
{
    if n <= 0 {
        return;
    }
    let h = seq![Insn::CmpX2X1, bc(a + 1, Cond::Hs, back), Insn::AddX2];
    assert(adv_insns(a, n, back) == h + adv_insns(a + 3, n - 1, back));
    lemma_at_code_split(is, a, h, adv_insns(a + 3, n - 1, back));
    lemma_adv_len(a + 3, n - 1, back);
    lemma_ra_flags(is, a + 3, n - 1, back);
    lemma_at(is, a, h, 0);
    lemma_at(is, a, h, 1);
    lemma_at(is, a, h, 2);
    lemma_br(a + 1, back);
    assert forall|pc: int| a <= pc < a + 3 * n implies #[trigger] super::op::aflag_at(is, pc) by {
        if pc < a + 3 {
            assert(pc == a || pc == a + 1 || pc == a + 2);
        }
    }
}

/// The run's loop at `h` keeps the flags rule: its `cbz` goes past it,
/// the step's branches to its end and to the backtrack routine, and the
/// back edge to the loop's `cbz`.
#[verifier::spinoff_prover]
proof fn lemma_rl_loop_flags(is: Seq<Insn>, h: int, b: Seq<u8>, back: int)
    requires
        is.len() <= super::btenc::MAX_WORDS,
        0 <= h,
        1 <= b.len() <= 4,
        at_code(is, h, rl_loop(h, b, back)),
        h + 3 + 9 * b.len() < 0x4_0000,
        0 <= back < 0x4_0000,
        super::emit::flags::lab(is, back),
        super::emit::flags::lab(is, h + 3 + 9 * b.len()),
    ensures
        super::op::aflags_in(is, h, h + 3 + 9 * b.len()),
{
    let n = b.len() as int;
    let done = h + 3 + 9 * n;
    let a = seq![cbx(h, 14, false, done)];
    let ck = chk_insns(h + 1, b, 0, done);
    let ad = adv_insns(h + 1 + 6 * n, n, back);
    let z = seq![Insn::SubImm { d: 14, n: 14, imm: 1 }, b_to(h + 2 + 9 * n, h)];
    lemma_step_len(h + 1, b, done, back);
    assert(rl_loop(h, b, back) == a + ck + ad + z);
    lemma_at_code_split(is, h, a + ck + ad, z);
    lemma_at_code_split(is, h, a + ck, ad);
    lemma_at_code_split(is, h, a, ck);
    lemma_at(is, h, a, 0);
    lemma_at(is, h + 1 + 9 * n, z, 0);
    lemma_at(is, h + 1 + 9 * n, z, 1);
    lemma_rc_flags(is, h + 1, b, 0, done);
    lemma_ra_flags(is, h + 1 + 6 * n, n, back);
    lemma_br(h, done);
    lemma_br(h + 2 + 9 * n, h);
    assert(super::op::aflag_at(is, h));
    assert(super::op::aflag_at(is, h + 1 + 9 * n));
    assert(super::op::aflag_at(is, h + 2 + 9 * n));
    assert forall|x: int| h <= x < done implies #[trigger] super::op::aflag_at(is, x) by {
        if x == h {
        } else if x < h + 1 + 6 * n {
        } else if x < h + 1 + 9 * n {
        } else {
            assert(x == h + 1 + 9 * n || x == h + 2 + 9 * n);
        }
    }
}

/// The body ([`rlit_insns`]) keeps the flags rule, on to its end, and
/// starts at a landing word.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rlit_flags(is: Seq<Insn>, q: int, l: BtLay, k: int, mode: RepeatMode, b: Seq<u8>)
    requires
        super::btemit::flags::bctx(is, l),
        1 <= nv(l),
        0 <= q,
        0 <= k,
        1 <= b.len() <= 4,
        k + 2 < l.heads.len(),
        l.chg[k + 2] > 0,
        at_code(is, q, rlit_insns(q, l, k, mode, b)),
    ensures
        super::op::aflags_in(is, q, q + rlit_insns(q, l, k, mode, b).len()),
        super::op::land(is[q]),
{
    let n = b.len() as int;
    let d = l.dw[k] as u32;
    let greedy = mode == RepeatMode::Greedy;
    let done = rl_done(q, n);
    let nx = rl_nx(q, n, l, greedy);
    let nh = l.heads[k + 2];
    lemma_rlit_len(q, l, k, mode, b);
    let a = seq![Insn::Mov { d: 17, s: 2 }, Insn::LdrBlk { t: 14, k: (d + 1) as u32 }];
    let lo = rl_loop(q + 2, b, l.back);
    let fl = rl_floor(done, d, l.back);
    let pu = rl_push(q, n, l, l.site[k], greedy);
    let e = seq![b_to(nx, nh)];
    lemma_at_code_split(is, q, a + lo + fl + pu, e);
    lemma_at_code_split(is, q, a + lo + fl, pu);
    lemma_at_code_split(is, q, a + lo, fl);
    lemma_at_code_split(is, q, a, lo);
    lemma_at(is, q, a, 0);
    lemma_at(is, q, a, 1);
    lemma_at(is, done, fl, 0);
    lemma_at(is, done, fl, 1);
    lemma_at(is, done, fl, 2);
    lemma_at(is, done, fl, 3);
    lemma_at(is, nx, e, 0);
    assert(super::emit::flags::lab(is, nh));
    assert(super::emit::flags::lab(is, l.back));
    assert(super::emit::flags::lab(is, done));
    lemma_rl_loop_flags(is, q + 2, b, l.back);
    super::emit::lemma_f19(done + 3, l.back);
    super::emit::lemma_f26(nx, nh);
    assert(super::op::aflag_at(is, q));
    assert(super::op::aflag_at(is, q + 1));
    assert(super::op::aflag_at(is, done));
    assert(super::op::aflag_at(is, done + 1));
    assert(super::op::aflag_at(is, done + 2));
    assert(super::op::aflag_at(is, done + 3));
    assert(super::op::aflag_at(is, nx));
    if greedy {
        let c0 = seq![bc(done + 4, Cond::Ls, nx)];
        let pp = push_insns(done + 5, l.site[k], l);
        assert(pu == c0 + pp);
        lemma_at_code_split(is, done + 4, c0, pp);
        lemma_at(is, done + 4, c0, 0);
        super::btemit::flags::lemma_push(is, done + 5, l.site[k], l);
        assert(super::emit::flags::lab(is, nx));
        super::emit::lemma_f19(done + 4, nx);
        assert(super::op::aflag_at(is, done + 4));
    }
    assert forall|x: int| q <= x < q + rlit_len(l, mode, n) implies #[trigger] super::op::aflag_at(is, x) by {
        if x < q + 2 {
            assert(x == q || x == q + 1);
        } else if x < done {
        } else if x < done + 4 {
            assert(x == done || x == done + 1 || x == done + 2 || x == done + 3);
        } else if x < nx {
            if x == done + 4 {
            }
        } else {
            assert(x == nx);
        }
    }
}

/// The give-back keeps the flags rule: each `b.ls` follows its compare.
proof fn lemma_give_flags(is: Seq<Insn>, q: int, n: int)
    requires
        super::btemit::flags::bx(is),
        0 <= n,
        0 <= q,
        q + 3 * n < 0x4_0000,
        at_code(is, q, rl_give(q, n)),
    ensures
        super::op::aflags_in(is, q, q + 3 * n),
    decreases n,
{
    if n <= 0 {
        return;
    }
    let h = seq![Insn::CmpReg { n: 2, m: 14 }, bc(q + 1, Cond::Ls, bail_pc()), Insn::SubX2 { t: 2 }];
    assert(rl_give(q, n) == h + rl_give(q + 3, n - 1));
    lemma_at_code_split(is, q, h, rl_give(q + 3, n - 1));
    lemma_give_len(q + 3, n - 1);
    lemma_give_flags(is, q + 3, n - 1);
    lemma_at(is, q, h, 0);
    lemma_at(is, q, h, 1);
    lemma_at(is, q, h, 2);
    super::emit::lemma_f19(q + 1, bail_pc());
    assert forall|pc: int| q <= pc < q + 3 * n implies #[trigger] super::op::aflag_at(is, pc) by {
        if pc < q + 3 {
            assert(pc == q || pc == q + 1 || pc == q + 2);
        }
    }
}

/// The resume ([`rlit_res_insns`]) keeps the flags rule, on to its end,
/// and starts at a landing word (its charge).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rlit_res_flags(is: Seq<Insn>, q0: int, l: BtLay, k: int, n: int)
    requires
        super::btemit::flags::bctx(is, l),
        1 <= nv(l),
        0 <= q0,
        0 <= k,
        0 <= n,
        k + 2 < l.heads.len(),
        l.chg[k + 2] > 0,
        at_code(is, q0, rlit_res_insns(q0, l, k, n)),
    ensures
        super::op::aflags_in(is, q0, q0 + rlit_res_insns(q0, l, k, n).len()),
        super::op::land(is[q0]),
{
    let q = q0 + 2;
    let e = q + 3 * n;
    let cont = e + 2 + push_len(l);
    let nh = l.heads[k + 2];
    lemma_rlit_res_len(q0, l, k, n);
    let ch = chg_insns(q0, 1);
    let gv = rl_give(q, n);
    let t = seq![Insn::CmpReg { n: 2, m: 14 }, bc(e + 1, Cond::Ls, cont)];
    let pu = push_insns(e + 2, l.site[k], l);
    let z = seq![b_to(cont, nh)];
    lemma_at_code_split(is, q0, ch + gv + t + pu, z);
    lemma_at_code_split(is, q0, ch + gv + t, pu);
    lemma_at_code_split(is, q0, ch + gv, t);
    lemma_at_code_split(is, q0, ch, gv);
    super::btemit::flags::lemma_chg(is, q0, 1);
    lemma_give_flags(is, q, n);
    super::btemit::flags::lemma_push(is, e + 2, l.site[k], l);
    lemma_at(is, e, t, 0);
    lemma_at(is, e, t, 1);
    lemma_at(is, cont, z, 0);
    assert(super::emit::flags::lab(is, nh));
    super::emit::lemma_f19(e + 1, cont);
    super::emit::lemma_f26(cont, nh);
    assert(is[e + 2] is AddImm);
    assert(super::op::aflag_at(is, e));
    assert(super::op::aflag_at(is, e + 1));
    assert(super::op::aflag_at(is, cont));
    assert forall|x: int| q0 <= x < q0 + rlit_res_len(l, n) implies #[trigger] super::op::aflag_at(is, x) by {
        if x < q {
        } else if x < e {
        } else if x < e + 2 {
            assert(x == e || x == e + 1);
        } else if x < cont {
        } else {
            assert(x == cont);
        }
    }
}

} // verus!
