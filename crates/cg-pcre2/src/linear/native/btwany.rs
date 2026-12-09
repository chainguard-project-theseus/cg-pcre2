//! BT-wany (#1971): native backtracking code for `Inst::AnyWide`, the
//! view-only `.` that steps as UTF mode's whatever the program's mode
//! (`vm::spec::wany_spec`; verus/theorems/JIT-UTF-wany.md).
//!
//! - The template ([`wany_insns`]): to the backtrack routine at the
//!   window's end, and with `nl` where the unit is the newline unit (a
//!   one-unit convention, LF or CR); then the units after the position,
//!   through the cursor x15 (`x15 = x2 + j`, bounded by the window,
//!   loaded), each a continuation unit (0x80 to 0xBF) or the end of the
//!   character, up to three; at a fourth continuation unit, the bail exit
//!   (the VM reruns the attempt). The position then moves on over the
//!   lead and its continuation units, one unit at a time, and on to the
//!   template's end. No class map; no new form, operand or checker fact.
//! - JS3' ([`lemma_wany_run`]): the template ends where `wany_spec` says
//!   ([`lemma_wany_bridge`]), else at the backtrack routine or the bail
//!   exit, writing only the position, x9, x15 and the flags.
//! - Its compare immediates are 0x80 and 0xC0 (`templates::wide_unit`)
//!   and the newline unit, 0x0A or 0x0D (`templates::cmp_const`).

use vstd::prelude::*;

use super::btvalidate::{BtLayout, bc_x};
use super::check::Cond;
use super::op::{Op, Ops};
use crate::vm::prog::{Inst, Newline, Program};

#[cfg(verus_keep_ghost)]
use super::btnative::{
    Nx, Way, at_back, at_body, at_head, lemma_body_code, lemma_charges, lemma_core_vars,
    lemma_moved_vars, way_ok, way_reads,
};
#[cfg(verus_keep_ghost)]
use super::btsim::{body_insns, bt_code, falls, inst_ok};
#[cfg(verus_keep_ghost)]
use super::btutf::reads_ascii;
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{AttemptView, ChoiceC, Config, moved};

#[cfg(verus_keep_ghost)]
use super::btcert::{at_f, bd, cb, fcf, lctx, lemma_at_f_split, lemma_br, lok, ut_out};
#[cfg(verus_keep_ghost)]
use super::btcheck::{Facts, Shape, sub};
#[cfg(verus_keep_ghost)]
use super::btref::{lemma_s_addimm, lemma_s_ldrb};
#[cfg(verus_keep_ghost)]
use super::btrun::{
    lemma_at, lemma_s_bc, lemma_s_cmp9, lemma_s_cmp21, lemma_s_cmpreg, lemma_then, place, regs_ok,
};
#[cfg(verus_keep_ghost)]
use super::btsim::BtLay;
#[cfg(verus_keep_ghost)]
use super::btsim::{BMem, Bm, b3_pc, bc, exec_b};
#[cfg(verus_keep_ghost)]
use super::btwide::{adv_f, f151f, l15f, lemma_adv_cert, ltf};
#[cfg(verus_keep_ghost)]
use super::btwide::{adv_insns, kept2915, lemma_adv_len, lemma_adv_run};
#[cfg(verus_keep_ghost)]
use super::check::{Insn, m64};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
#[cfg(verus_keep_ghost)]
use crate::vm::exec::CodeUnit;
#[cfg(verus_keep_ghost)]
use crate::vm::spec::across_char_spec;

verus! {

// ---- The template ----

/// The lead's words: two, five with the newline test.
pub(crate) open spec fn lead_len(nl: bool) -> int {
    if nl {
        5
    } else {
        2
    }
}

/// The lead at `q`: to `back` at the window's end; with `nl`, the unit
/// at the position, to `back` where it is `nu`.
pub(crate) open spec fn lead_insns(q: int, nl: bool, nu: u32, back: int) -> Seq<Insn> {
    if nl {
        seq![
            Insn::CmpX2X1,
            bc(q + 1, Cond::Hs, back),
            Insn::LdrbSubject { t: 9, m: 2 },
            Insn::CmpImm { n: 9, imm: nu },
            bc(q + 4, Cond::Eq, back),
        ]
    } else {
        seq![Insn::CmpX2X1, bc(q + 1, Cond::Hs, back)]
    }
}

/// The test at `a` of the unit `j` past the position, eight words: the
/// cursor at it, to `to` past the window's end, the unit, to `to` where
/// it is no continuation unit (below 0x80 or at or above 0xC0); on where
/// it is one, or, the `last`, to the bail exit.
pub(crate) open spec fn cont_insns(a: int, j: int, to: int, last: bool) -> Seq<Insn> {
    seq![
        Insn::AddImm { d: 15, n: 2, imm: j as u32 },
        Insn::CmpReg { n: 15, m: 1 },
        bc(a + 2, Cond::Hs, to),
        Insn::LdrbSubject { t: 9, m: 15 },
        Insn::CmpImm { n: 9, imm: 0x80 },
        bc(a + 5, Cond::Lo, to),
        Insn::CmpImm { n: 9, imm: 0xc0 },
        if last {
            bc(a + 7, Cond::Lo, b3_pc())
        } else {
            bc(a + 7, Cond::Hs, to)
        },
    ]
}

/// The tests from the unit `j` (1 to 4) at `a`, each to the moves of `j`
/// units at `e + 3 * (4 - j)`, then the moves of four units at `e`.
pub(crate) open spec fn conts_insns(a: int, j: int, e: int, back: int) -> Seq<Insn>
    decreases 5 - j,
{
    if j < 1 || j > 4 {
        adv_insns(e, 4, back)
    } else {
        cont_insns(a, j, e + 3 * (4 - j), j == 4) + conts_insns(a + 8, j + 1, e, back)
    }
}

/// The template's words.
pub(crate) open spec fn wany_len(nl: bool) -> int {
    lead_len(nl) + 44
}

/// The template of `AnyWide { nl }` at `q` (BT-wany), `nu` the newline
/// unit, `back` the backtrack routine.
#[verifier::opaque]
pub(crate) open spec fn wany_insns(q: int, nl: bool, nu: u32, back: int) -> Seq<Insn> {
    let a = q + lead_len(nl);
    lead_insns(q, nl, nu, back) + conts_insns(a, 1, a + 32, back)
}

/// [`conts_insns`]' length.
pub(crate) proof fn lemma_conts_len(a: int, j: int, e: int, back: int)
    requires
        1 <= j <= 5,
    ensures
        conts_insns(a, j, e, back).len() == 8 * (5 - j) + 12,
    decreases 5 - j,
{
    if j <= 4 {
        lemma_conts_len(a + 8, j + 1, e, back);
    } else {
        lemma_adv_len(e, 4, back);
    }
}

/// [`wany_insns`]' length.
pub(crate) proof fn lemma_wany_len(q: int, nl: bool, nu: u32, back: int)
    ensures
        wany_insns(q, nl, nu, back).len() == wany_len(nl),
        wany_len(nl) <= 49,
{
    reveal(wany_insns);
    lemma_conts_len(q + lead_len(nl), 1, q + lead_len(nl) + 32, back);
}

/// [`adv_insns`] of `n` units is one unit's, then `n - 1`.
pub(crate) proof fn lemma_adv_one(a: int, n: int, back: int)
    requires
        n >= 1,
    ensures
        adv_insns(a, n, back) == adv_insns(a, 1, back) + adv_insns(a + 3, n - 1, back),
{
    assert(adv_insns(a + 3, 0, back) =~= Seq::<Insn>::empty());
    assert(adv_insns(a, 1, back) =~= seq![Insn::CmpX2X1, bc(a + 1, Cond::Hs, back), Insn::AddX2]);
}

// ---- JS3': the template's run ----

/// The unit at `i` of `s` is a continuation unit there.
pub(crate) open spec fn cont_at(s: Seq<u8>, i: int) -> bool {
    0 <= i < s.len() && s[i].spec_continuation()
}

/// The template bails at `pos` of `s`: the four units after the position
/// are continuation units.
pub(crate) open spec fn wany_bails(s: Seq<u8>, pos: int) -> bool {
    cont_at(s, pos + 1) && cont_at(s, pos + 2) && cont_at(s, pos + 3) && cont_at(s, pos + 4)
}

/// Where the template moves the position from `pos` of `s`, or nothing:
/// nothing at the window's end, or with `nl` at the unit `nu`; else past
/// the unit and the continuation units after it.
pub(crate) open spec fn wany_at(s: Seq<u8>, pos: int, nl: bool, nu: u32) -> Option<int> {
    if !(0 <= pos < s.len()) {
        None
    } else if nl && s[pos] as u32 == nu {
        None
    } else {
        Some(across_char_spec(s, pos + 1))
    }
}

/// The units from `i` that are not continuation units end the character
/// there: [`across_char_spec`] at `i`, as many on as the continuation
/// units it passes.
proof fn lemma_across(s: Seq<u8>, i: int)
    requires
        0 <= i,
    ensures
        !cont_at(s, i) ==> across_char_spec(s, i) == i,
        cont_at(s, i) ==> across_char_spec(s, i) == across_char_spec(s, i + 1),
{
    reveal_with_fuel(across_char_spec, 1);
    <u8 as CodeUnit>::lemma_width();
}

/// The test of the unit `j` at `a` ([`cont_insns`]): to `to` where the
/// unit at `x2 + j` is past the window or no continuation unit, else on
/// past it, or, the `last`, to the bail exit; the position kept.
proof fn lemma_cont_run(is: Seq<Insn>, c: Bm, mem: BMem, a: int, j: int, to: int, last: bool) -> (r: (nat, Bm))
    requires
        at_code(is, a, cont_insns(a, j, to, last)),
        1 <= j <= 4,
        last ==> to == a + 8,
        c.m.pc == a,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] < c.m.x[1],
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= a,
        place(a + 8),
        place(to),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept2915(r.1, c),
        r.1.m.x[2] == c.m.x[2],
        r.1.m.pc == if !cont_at(mem.subj, c.m.x[2] + j) {
            to
        } else if last {
            b3_pc()
        } else {
            a + 8
        },
{
    let x2 = c.m.x[2];
    let s = mem.subj;
    let h = cont_insns(a, j, to, last);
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
    lemma_s_bc(is, c2, mem, Cond::Hs, to);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    assert(kept2915(c3, c));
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
    lemma_s_cmp9(is, c4, mem, 0x80);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c4, c5, mem, 4, 1);
    lemma_s_bc(is, c5, mem, Cond::Lo, to);
    let c6 = exec_b(is, c5, mem, 1)->0;
    lemma_then(is, c, c5, c6, mem, 5, 1);
    assert(kept2915(c6, c));
    if s[x2 + j] < 0x80 {
        return (6, c6);
    }
    lemma_at(is, a, h, 6);
    lemma_at(is, a, h, 7);
    lemma_s_cmp9(is, c6, mem, 0xc0);
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_then(is, c, c6, c7, mem, 6, 1);
    if last {
        lemma_s_bc(is, c7, mem, Cond::Lo, b3_pc());
    } else {
        lemma_s_bc(is, c7, mem, Cond::Hs, to);
    }
    let c8 = exec_b(is, c7, mem, 1)->0;
    lemma_then(is, c, c7, c8, mem, 7, 1);
    assert(kept2915(c8, c));
    assert(c7.m.fa == s[x2 + j] as int && c7.m.fb == 0xc0);
    assert(cont_at(s, x2 + j) == (s[x2 + j] < 0xc0));
    (8, c8)
}

/// The lead at `q` ([`lead_insns`]): to `back` where [`wany_at`] has
/// nothing, else on past it; the position kept.
proof fn lemma_lead_run(is: Seq<Insn>, c: Bm, mem: BMem, q: int, nl: bool, nu: u32, back: int) -> (r: (nat, Bm))
    requires
        at_code(is, q, lead_insns(q, nl, nu, back)),
        c.m.pc == q,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] <= c.m.x[1],
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= q,
        place(q + lead_len(nl)),
        place(back),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept2915(r.1, c),
        r.1.m.x[2] == c.m.x[2],
        r.1.m.pc == if wany_at(mem.subj, c.m.x[2], nl, nu) is None {
            back
        } else {
            q + lead_len(nl)
        },
{
    let x2 = c.m.x[2];
    let s = mem.subj;
    let h = lead_insns(q, nl, nu, back);
    lemma_at(is, q, h, 0);
    lemma_at(is, q, h, 1);
    lemma_s_cmp21(is, c, mem);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_bc(is, c1, mem, Cond::Hs, back);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    assert(kept2915(c2, c));
    if x2 >= s.len() || !nl {
        return (2, c2);
    }
    lemma_at(is, q, h, 2);
    lemma_at(is, q, h, 3);
    lemma_at(is, q, h, 4);
    lemma_s_ldrb(is, c2, mem, 9, 2);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    assert(c3.m.x[9] == s[x2]);
    lemma_s_cmp9(is, c3, mem, nu);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    lemma_s_bc(is, c4, mem, Cond::Eq, back);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c4, c5, mem, 4, 1);
    assert(kept2915(c5, c));
    (5, c5)
}

/// The tests from the unit `j` at `a` ([`conts_insns`]), the lead's
/// units passed: to the template's end `e + 12` with the position past
/// the character, else, at a fourth continuation unit, to the bail exit.
proof fn lemma_conts_run(is: Seq<Insn>, c: Bm, mem: BMem, a: int, j: int, e: int, back: int) -> (r: (nat, Bm))
    requires
        at_code(is, a, conts_insns(a, j, e, back)),
        1 <= j <= 4,
        a + 8 * (5 - j) == e,
        j >= 2 ==> cont_at(mem.subj, c.m.x[2] + 1),
        j >= 3 ==> cont_at(mem.subj, c.m.x[2] + 2),
        j >= 4 ==> cont_at(mem.subj, c.m.x[2] + 3),
        c.m.pc == a,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] < c.m.x[1],
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= a,
        place(e + 12),
        place(back),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept2915(r.1, c),
        wany_bails(mem.subj, c.m.x[2]) ==> r.1.m.pc == b3_pc(),
        !wany_bails(mem.subj, c.m.x[2]) ==> r.1.m.pc == e + 12 && r.1.m.x[2] == across_char_spec(mem.subj, c.m.x[2] + 1),
    decreases 4 - j,
{
    let x2 = c.m.x[2];
    let s = mem.subj;
    let to = e + 3 * (4 - j);
    let h = cont_insns(a, j, to, j == 4);
    let t = conts_insns(a + 8, j + 1, e, back);
    assert(conts_insns(a, j, e, back) == h + t);
    lemma_at_code_split(is, a, h, t);
    let (k1, c1) = lemma_cont_run(is, c, mem, a, j, to, j == 4);
    if cont_at(s, x2 + j) && j == 4 {
        return (k1, c1);
    }
    if cont_at(s, x2 + j) {
        let (k2, c2) = lemma_conts_run(is, c1, mem, a + 8, j + 1, e, back);
        lemma_then(is, c, c1, c2, mem, k1, k2);
        return ((k1 + k2) as nat, c2);
    }
    // The character ends at `x2 + j`: the moves of `j` units at `to`.
    assert(!wany_bails(s, x2));
    lemma_across(s, x2 + j);
    if j >= 2 {
        lemma_across(s, x2 + j - 1);
    }
    if j >= 3 {
        lemma_across(s, x2 + j - 2);
    }
    if j >= 4 {
        lemma_across(s, x2 + j - 3);
    }
    assert(across_char_spec(s, x2 + 1) == x2 + j);
    assert(x2 + j <= s.len()) by {
        if j >= 2 {
            assert(cont_at(s, x2 + j - 1));
        }
    }
    lemma_conts_adv(is, a + 8, j + 1, e, back);
    lemma_adv_skip(is, e, 4 - j, j, back);
    let (k2, c2) = lemma_adv_run(is, c1, mem, to, j, back);
    lemma_then(is, c, c1, c2, mem, k1, k2);
    ((k1 + k2) as nat, c2)
}

/// The tests from `j` at `a` end with the moves of four units at `e`.
proof fn lemma_conts_adv(is: Seq<Insn>, a: int, j: int, e: int, back: int)
    requires
        at_code(is, a, conts_insns(a, j, e, back)),
        1 <= j <= 5,
        a + 8 * (5 - j) == e,
    ensures
        at_code(is, e, adv_insns(e, 4, back)),
    decreases 5 - j,
{
    if j <= 4 {
        let h = cont_insns(a, j, e + 3 * (4 - j), j == 4);
        let t = conts_insns(a + 8, j + 1, e, back);
        assert(conts_insns(a, j, e, back) == h + t);
        lemma_at_code_split(is, a, h, t);
        lemma_conts_adv(is, a + 8, j + 1, e, back);
    } else {
        assert(conts_insns(a, j, e, back) == adv_insns(e, 4, back));
    }
}

/// The moves of `4` units at `e` hold, from `e + 3 * i`, the moves of
/// `4 - i` units.
proof fn lemma_adv_skip(is: Seq<Insn>, e: int, i: int, n: int, back: int)
    requires
        at_code(is, e, adv_insns(e, 4, back)),
        0 <= i <= 4,
        n == 4 - i,
    ensures
        at_code(is, e + 3 * i, adv_insns(e + 3 * i, n, back)),
    decreases i,
{
    if i > 0 {
        lemma_adv_skip(is, e, i - 1, n + 1, back);
        lemma_adv_one(e + 3 * (i - 1), n + 1, back);
        lemma_at_code_split(is, e + 3 * (i - 1), adv_insns(e + 3 * (i - 1), 1, back), adv_insns(e + 3 * i, n, back));
        lemma_adv_len(e + 3 * (i - 1), 1, back);
    }
}

/// What the template's run needs of `c` at `q`.
pub(crate) open spec fn wany_pre(is: Seq<Insn>, c: Bm, mem: BMem, q: int, nl: bool, nu: u32, back: int) -> bool {
    &&& at_code(is, q, wany_insns(q, nl, nu, back))
    &&& c.m.pc == q
    &&& regs_ok(c.m)
    &&& c.m.x[1] == mem.subj.len()
    &&& 0 <= c.m.x[2] <= c.m.x[1]
    &&& c.m.x[1] < 0x8000_0000_0000_0000
    &&& 0 <= q
    &&& place(q + wany_len(nl))
    &&& place(back)
}

/// The template's run from `q` ([`wany_insns`]): to its end with the
/// position where [`wany_at`] ends, else to `back` where it has nothing,
/// or to the bail exit at a fourth continuation unit; writing only the
/// position, x9, x15 and the flags.
pub(crate) proof fn lemma_wany_run(is: Seq<Insn>, c: Bm, mem: BMem, q: int, nl: bool, nu: u32, back: int) -> (r: (nat, Bm))
    requires
        wany_pre(is, c, mem, q, nl, nu, back),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept2915(r.1, c),
        r.1.m.pc == match wany_at(mem.subj, c.m.x[2], nl, nu) {
            Some(_) => if wany_bails(mem.subj, c.m.x[2]) {
                b3_pc()
            } else {
                q + wany_len(nl)
            },
            None => back,
        },
        !wany_bails(mem.subj, c.m.x[2]) ==> (wany_at(mem.subj, c.m.x[2], nl, nu) matches Some(e) ==> r.1.m.x[2] == e),
{
    reveal(wany_insns);
    let a = q + lead_len(nl);
    let ld = lead_insns(q, nl, nu, back);
    let cs = conts_insns(a, 1, a + 32, back);
    lemma_at_code_split(is, q, ld, cs);
    let (k1, c1) = lemma_lead_run(is, c, mem, q, nl, nu, back);
    if wany_at(mem.subj, c.m.x[2], nl, nu) is None {
        return (k1, c1);
    }
    let (k2, c2) = lemma_conts_run(is, c1, mem, a, 1, a + 32, back);
    lemma_then(is, c, c1, c2, mem, k1, k2);
    ((k1 + k2) as nat, c2)
}

/// The newline conventions the templates take for `AnyWide { nl: true }`:
/// a newline of one unit below 0x80 that a compare immediate may hold
/// (`templates::cmp_const`), LF or CR, in [`wany_insns`]; and (BT-wany-crlf)
/// CRLF, in [`wanyc_insns`].
pub(crate) open spec fn wany_nl_ok(nl: bool, newline: Newline) -> bool {
    !nl || newline == Newline::Lf || newline == Newline::Cr || newline == Newline::CrLf
}

/// The newline unit the template compares with.
pub(crate) open spec fn wany_nu(newline: Newline) -> u32 {
    if newline == Newline::Cr {
        0x0d
    } else {
        0x0a
    }
}

/// The bridge (JS3'): where [`wany_nl_ok`] holds, other than under CRLF
/// ([`lemma_wanyc_bridge`]), the template's [`wany_at`] is `AnyWide`'s
/// step ([`crate::vm::spec::wany_spec`]).
pub(crate) proof fn lemma_wany_bridge(p: Program<u8>, s: Seq<u8>, pos: int, nl: bool)
    requires
        wany_nl_ok(nl, p.newline),
        !wany_crlf(nl, p.newline),
    ensures
        crate::vm::spec::wany_spec(p, s, pos, nl) == wany_at(s, pos, nl, wany_nu(p.newline)),
{
    reveal(crate::vm::spec::newline_at_spec);
}

// ---- BT-wany-crlf (#2009): `AnyWide { nl: true }` under CRLF ----

/// The template is the CRLF one ([`wanyc_insns`]): `AnyWide { nl: true }`
/// under `(*CRLF)`, whose newline is two units.
pub(crate) open spec fn wany_crlf(nl: bool, newline: Newline) -> bool {
    nl && newline == Newline::CrLf
}

/// The CRLF template's words: BT-crlf's tests (`btcrlf::crlf_head`),
/// then the continuation units' tests and moves.
pub(crate) open spec fn wanyc_len() -> int {
    55
}

/// The template of `AnyWide { nl: true }` under CRLF at `q` (BT-wany-crlf),
/// `back` the backtrack routine: `btcrlf::crlf_head`, which goes to
/// `back` at the window's end and at a CR before an LF, else on to
/// `q + 11`; then [`conts_insns`] from there, as [`wany_insns`].
#[verifier::opaque]
pub(crate) open spec fn wanyc_insns(q: int, back: int) -> Seq<Insn> {
    super::btcrlf::crlf_head(q, back) + conts_insns(q + 11, 1, q + 43, back)
}

/// [`wanyc_insns`]' parts and length.
pub(crate) proof fn lemma_wanyc_len(q: int, back: int)
    ensures
        wanyc_insns(q, back).len() == wanyc_len(),
        wanyc_insns(q, back) == super::btcrlf::crlf_head(q, back) + conts_insns(q + 11, 1, q + 43, back),
        super::btcrlf::crlf_head(q, back).len() == 11,
{
    reveal(wanyc_insns);
    lemma_conts_len(q + 11, 1, q + 43, back);
}

/// Where the CRLF template moves the position from `pos` of `s`, or
/// nothing: nothing at the window's end or at a CR before an LF; else
/// past the unit and the continuation units after it.
pub(crate) open spec fn wanyc_at(s: Seq<u8>, pos: int) -> Option<int> {
    if !(0 <= pos < s.len()) {
        None
    } else if s[pos] == 0x0d && pos + 1 < s.len() && s[pos + 1] == 0x0a {
        None
    } else {
        Some(across_char_spec(s, pos + 1))
    }
}

/// `btcrlf::crlf_head` at `q`: to `back` where [`wanyc_at`] has nothing,
/// else on to `q + 11`; the position kept.
proof fn lemma_crlf_lead_run(is: Seq<Insn>, c: Bm, mem: BMem, q: int, back: int) -> (r: (nat, Bm))
    requires
        at_code(is, q, super::btcrlf::crlf_head(q, back)),
        c.m.pc == q,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] <= c.m.x[1],
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= q,
        place(q + 11),
        place(back),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept2915(r.1, c),
        r.1.m.x[2] == c.m.x[2],
        r.1.m.pc == if wanyc_at(mem.subj, c.m.x[2]) is None {
            back
        } else {
            q + 11
        },
{
    let x2 = c.m.x[2];
    let s = mem.subj;
    let h = super::btcrlf::crlf_head(q, back);
    lemma_at(is, q, h, 0);
    lemma_at(is, q, h, 1);
    lemma_s_cmp21(is, c, mem);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_bc(is, c1, mem, Cond::Hs, back);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    assert(kept2915(c2, c));
    if x2 >= s.len() {
        return (2, c2);
    }
    lemma_at(is, q, h, 2);
    lemma_at(is, q, h, 3);
    lemma_at(is, q, h, 4);
    lemma_s_ldrb(is, c2, mem, 9, 2);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    assert(c3.m.x[9] == s[x2]);
    lemma_s_cmp9(is, c3, mem, 0x0d);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    lemma_s_bc(is, c4, mem, Cond::Ne, q + 11);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c4, c5, mem, 4, 1);
    assert(kept2915(c5, c));
    if s[x2] != 0x0d {
        return (5, c5);
    }
    lemma_at(is, q, h, 5);
    lemma_at(is, q, h, 6);
    lemma_at(is, q, h, 7);
    lemma_s_addimm(is, c5, mem, 15, 2, 1);
    let c6 = exec_b(is, c5, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod((x2 + 1) as nat, m64() as nat);
    assert(c6.m.x[15] == x2 + 1);
    lemma_then(is, c, c5, c6, mem, 5, 1);
    lemma_s_cmpreg(is, c6, mem, 15, 1);
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_then(is, c, c6, c7, mem, 6, 1);
    lemma_s_bc(is, c7, mem, Cond::Hs, q + 11);
    let c8 = exec_b(is, c7, mem, 1)->0;
    lemma_then(is, c, c7, c8, mem, 7, 1);
    assert(kept2915(c8, c));
    if x2 + 1 >= s.len() {
        return (8, c8);
    }
    lemma_at(is, q, h, 8);
    lemma_at(is, q, h, 9);
    lemma_at(is, q, h, 10);
    lemma_s_ldrb(is, c8, mem, 9, 15);
    let c9 = exec_b(is, c8, mem, 1)->0;
    lemma_then(is, c, c8, c9, mem, 8, 1);
    assert(c9.m.x[9] == s[x2 + 1]);
    lemma_s_cmp9(is, c9, mem, 0x0a);
    let c10 = exec_b(is, c9, mem, 1)->0;
    lemma_then(is, c, c9, c10, mem, 9, 1);
    lemma_s_bc(is, c10, mem, Cond::Eq, back);
    let c11 = exec_b(is, c10, mem, 1)->0;
    lemma_then(is, c, c10, c11, mem, 10, 1);
    assert(kept2915(c11, c));
    (11, c11)
}

/// What the CRLF template's run needs of `c` at `q`.
pub(crate) open spec fn wanyc_pre(is: Seq<Insn>, c: Bm, mem: BMem, q: int, back: int) -> bool {
    &&& at_code(is, q, wanyc_insns(q, back))
    &&& c.m.pc == q
    &&& regs_ok(c.m)
    &&& c.m.x[1] == mem.subj.len()
    &&& 0 <= c.m.x[2] <= c.m.x[1]
    &&& c.m.x[1] < 0x8000_0000_0000_0000
    &&& 0 <= q
    &&& place(q + wanyc_len())
    &&& place(back)
}

/// The CRLF template's run from `q` ([`wanyc_insns`]): to its end with
/// the position where [`wanyc_at`] ends, else to `back` where it has
/// nothing, or to the bail exit at a fourth continuation unit; writing
/// only the position, x9, x15 and the flags.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_wanyc_run(is: Seq<Insn>, c: Bm, mem: BMem, q: int, back: int) -> (r: (nat, Bm))
    requires
        wanyc_pre(is, c, mem, q, back),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept2915(r.1, c),
        r.1.m.pc == match wanyc_at(mem.subj, c.m.x[2]) {
            Some(_) => if wany_bails(mem.subj, c.m.x[2]) {
                b3_pc()
            } else {
                q + wanyc_len()
            },
            None => back,
        },
        !wany_bails(mem.subj, c.m.x[2]) ==> (wanyc_at(mem.subj, c.m.x[2]) matches Some(e) ==> r.1.m.x[2] == e),
{
    lemma_wanyc_len(q, back);
    let a = q + 11;
    let ld = super::btcrlf::crlf_head(q, back);
    let cs = conts_insns(a, 1, a + 32, back);
    lemma_at_code_split(is, q, ld, cs);
    let (k1, c1) = lemma_crlf_lead_run(is, c, mem, q, back);
    if wanyc_at(mem.subj, c.m.x[2]) is None {
        return (k1, c1);
    }
    let (k2, c2) = lemma_conts_run(is, c1, mem, a, 1, a + 32, back);
    lemma_then(is, c, c1, c2, mem, k1, k2);
    ((k1 + k2) as nat, c2)
}

/// The bridge (JS3') under CRLF: the CRLF template's [`wanyc_at`] is
/// `AnyWide { nl: true }`'s step ([`crate::vm::spec::wany_spec`]).
pub(crate) proof fn lemma_wanyc_bridge(p: Program<u8>, s: Seq<u8>, pos: int)
    requires
        p.newline == Newline::CrLf,
    ensures
        crate::vm::spec::wany_spec(p, s, pos, true) == wanyc_at(s, pos),
{
    reveal(crate::vm::spec::newline_at_spec);
}

} // verus!

verus! {

// ---- JS1 and JS2: the facts ----

/// The facts of [`lead_insns`].
pub(crate) open spec fn lead_f(nl: bool) -> Seq<Facts> {
    if nl {
        seq![bd(), fcf(bd()), ltf(bd()), bd(), bd()]
    } else {
        seq![bd(), fcf(bd())]
    }
}

/// The facts of [`cont_insns`].
pub(crate) open spec fn cont_f() -> Seq<Facts> {
    seq![bd(), bd(), f151f(), l15f(), cb(), bd(), bd(), bd()]
}

/// The facts of one unit's move: each entered from a test with [`bd`].
pub(crate) open spec fn adv1_f() -> Seq<Facts> {
    seq![bd(), fcf(bd()), ltf(bd())]
}

/// The facts of [`conts_insns`] from `j`.
pub(crate) open spec fn conts_f(j: int) -> Seq<Facts>
    decreases 5 - j,
{
    if j < 1 || j > 4 {
        adv1_f() + adv1_f() + adv1_f() + adv1_f()
    } else {
        cont_f() + conts_f(j + 1)
    }
}

/// The facts of [`wany_insns`] (`btcert::body_f`'s arm).
#[verifier::opaque]
pub(crate) open spec fn wany_f(nl: bool) -> Seq<Facts> {
    lead_f(nl) + conts_f(1)
}

/// [`conts_f`]' length and its first facts.
proof fn lemma_conts_f_len(j: int)
    requires
        1 <= j <= 5,
    ensures
        conts_f(j).len() == 8 * (5 - j) + 12,
        conts_f(j)[0] == bd(),
    decreases 5 - j,
{
    if j <= 4 {
        lemma_conts_f_len(j + 1);
    }
}

/// [`wany_f`]'s length and its first facts.
pub(crate) proof fn lemma_wany_f(nl: bool)
    ensures
        wany_f(nl).len() == wany_len(nl),
        wany_f(nl)[0] == bd(),
{
    reveal(wany_f);
    lemma_conts_f_len(1);
}

/// The lead at `q` is certified.
proof fn lemma_lead_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, nl: bool, nu: u32)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        nu < 256,
        at_code(is, q, lead_insns(q, nl, nu, l.back)),
        at_f(fs, q, lead_f(nl)),
        q + lead_len(nl) < l.back,
        sub(fs[q + lead_len(nl)], bd()),
    ensures
        forall|x: int| q <= x < q + lead_len(nl) ==> #[trigger] lok(is, fs, sh, x),
{
    let h = lead_insns(q, nl, nu, l.back);
    let hf = lead_f(nl);
    lemma_at(is, q, h, 0);
    lemma_at(is, q, h, 1);
    assert(fs[q + 0] == hf[0] && fs[q + 1] == hf[1]);
    lemma_br(q + 1, l.back);
    assert(lok(is, fs, sh, q));
    if nl {
        lemma_at(is, q, h, 2);
        lemma_at(is, q, h, 3);
        lemma_at(is, q, h, 4);
        assert(fs[q + 2] == hf[2] && fs[q + 3] == hf[3] && fs[q + 4] == hf[4]);
        lemma_br(q + 4, l.back);
        assert(lok(is, fs, sh, q + 1));
        assert(lok(is, fs, sh, q + 2));
        assert(lok(is, fs, sh, q + 3));
        assert(lok(is, fs, sh, q + 4));
        assert forall|x: int| q <= x < q + lead_len(nl) implies #[trigger] lok(is, fs, sh, x) by {
            assert(x == q || x == q + 1 || x == q + 2 || x == q + 3 || x == q + 4);
        }
    } else {
        assert(lok(is, fs, sh, q + 1));
        assert forall|x: int| q <= x < q + lead_len(nl) implies #[trigger] lok(is, fs, sh, x) by {
            assert(x == q || x == q + 1);
        }
    }
}

/// The test of unit `j` at `a` is certified.
proof fn lemma_cont_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, a: int, j: int, to: int, last: bool)
    requires
        lctx(is, fs, sh, l),
        1 <= j <= 4,
        0 <= a,
        at_code(is, a, cont_insns(a, j, to, last)),
        at_f(fs, a, cont_f()),
        a + 8 <= to < is.len(),
        sub(fs[to], bd()),
        a + 8 < is.len(),
        sub(fs[a + 8], bd()),
    ensures
        forall|x: int| a <= x < a + 8 ==> #[trigger] lok(is, fs, sh, x),
{
    let h = cont_insns(a, j, to, last);
    let hf = cont_f();
    lemma_at(is, a, h, 0);
    lemma_at(is, a, h, 1);
    lemma_at(is, a, h, 2);
    lemma_at(is, a, h, 3);
    lemma_at(is, a, h, 4);
    lemma_at(is, a, h, 5);
    lemma_at(is, a, h, 6);
    lemma_at(is, a, h, 7);
    assert(fs[a + 0] == hf[0] && fs[a + 1] == hf[1] && fs[a + 2] == hf[2] && fs[a + 3] == hf[3]);
    assert(fs[a + 4] == hf[4] && fs[a + 5] == hf[5] && fs[a + 6] == hf[6] && fs[a + 7] == hf[7]);
    lemma_br(a + 2, to);
    lemma_br(a + 5, to);
    if last {
        lemma_br(a + 7, b3_pc());
    } else {
        lemma_br(a + 7, to);
    }
    assert(lok(is, fs, sh, a));
    assert(lok(is, fs, sh, a + 1));
    assert(lok(is, fs, sh, a + 2));
    assert(lok(is, fs, sh, a + 3));
    assert(lok(is, fs, sh, a + 4));
    assert(lok(is, fs, sh, a + 5));
    assert(lok(is, fs, sh, a + 6));
    assert(lok(is, fs, sh, a + 7));
    assert forall|x: int| a <= x < a + 8 implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == a || x == a + 1 || x == a + 2 || x == a + 3 || x == a + 4 || x == a + 5 || x == a + 6 || x
            == a + 7);
    }
}

/// The moves of four units at `e` (each entered with [`bd`]) are
/// certified.
proof fn lemma_advs_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, e: int, i: int)
    requires
        lctx(is, fs, sh, l),
        0 <= e,
        0 <= i <= 4,
        at_code(is, e + 3 * i, adv_insns(e + 3 * i, 4 - i, l.back)),
        forall|t: int| i <= t < 4 ==> at_f(fs, e + 3 * t, #[trigger] adv1_f_at(t)),
        e + 12 <= l.back,
        sub(fs[e + 12], bd()),
    ensures
        forall|x: int| e + 3 * i <= x < e + 12 ==> #[trigger] lok(is, fs, sh, x),
    decreases 4 - i,
{
    if i >= 4 {
        return;
    }
    let a = e + 3 * i;
    lemma_adv_one(a, 4 - i, l.back);
    lemma_adv_len(a, 1, l.back);
    lemma_at_code_split(is, a, adv_insns(a, 1, l.back), adv_insns(a + 3, 4 - i - 1, l.back));
    assert(adv1_f_at(i) == adv1_f());
    assert(at_f(fs, a, adv1_f()));
    reveal_with_fuel(adv_f, 2);
    assert(adv_f(1, bd()) =~= adv1_f());
    if i < 3 {
        assert(at_f(fs, e + 3 * (i + 1), adv1_f_at(i + 1)));
        assert(fs[e + 3 * (i + 1) + 0] == adv1_f()[0]);
    }
    assert(sub(fs[a + 3], ut_out(bd())));
    lemma_adv_cert(is, fs, sh, l, a, 1, bd());
    lemma_advs_cert(is, fs, sh, l, e, i + 1);
}

/// [`adv1_f`], indexed (a trigger for [`lemma_advs_cert`]).
pub(crate) open spec fn adv1_f_at(t: int) -> Seq<Facts> {
    adv1_f()
}

/// The tests from `j` at `a` are certified.
proof fn lemma_conts_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, a: int, j: int, e: int)
    requires
        lctx(is, fs, sh, l),
        1 <= j <= 5,
        0 <= a,
        a + 8 * (5 - j) == e,
        at_code(is, a, conts_insns(a, j, e, l.back)),
        at_f(fs, a, conts_f(j)),
        e + 12 <= l.back,
        sub(fs[e + 12], bd()),
    ensures
        forall|x: int| a <= x < e + 12 ==> #[trigger] lok(is, fs, sh, x),
    decreases 5 - j,
{
    if j > 4 {
        assert(conts_insns(a, j, e, l.back) == adv_insns(e, 4, l.back));
        let f4 = adv1_f() + adv1_f() + adv1_f() + adv1_f();
        assert(conts_f(j) == f4);
        assert forall|t: int| 0 <= t < 4 implies at_f(fs, e + 3 * t, #[trigger] adv1_f_at(t)) by {
            assert forall|u: int| 0 <= u < 3 implies #[trigger] fs[e + 3 * t + u] == adv1_f()[u] by {
                assert(fs[e + (3 * t + u)] == f4[3 * t + u]);
            }
        }
        lemma_advs_cert(is, fs, sh, l, e, 0);
        return;
    }
    let to = e + 3 * (4 - j);
    let h = cont_insns(a, j, to, j == 4);
    let t = conts_insns(a + 8, j + 1, e, l.back);
    assert(conts_insns(a, j, e, l.back) == h + t);
    assert(conts_f(j) == cont_f() + conts_f(j + 1));
    lemma_at_code_split(is, a, h, t);
    lemma_at_f_split(fs, a, cont_f(), conts_f(j + 1));
    lemma_conts_f_len(j + 1);
    lemma_conts_cert(is, fs, sh, l, a + 8, j + 1, e);
    // The moves' first facts at `to` and at `a + 8`.
    lemma_conts_f_len(1);
    assert(fs[a + 8 + 0] == bd());
    lemma_conts_bd(fs, a + 8, j + 1, e, 4 - j);
    lemma_cont_cert(is, fs, sh, l, a, j, to, j == 4);
}

/// Where the tests from `j` at `a` hold their facts, each unit's move at
/// `e + 3 * t` starts with [`bd`].
proof fn lemma_conts_bd(fs: Seq<Facts>, a: int, j: int, e: int, t: int)
    requires
        1 <= j <= 5,
        a + 8 * (5 - j) == e,
        at_f(fs, a, conts_f(j)),
        0 <= t < 4,
    ensures
        fs[e + 3 * t] == bd(),
    decreases 5 - j,
{
    if j <= 4 {
        assert(conts_f(j) == cont_f() + conts_f(j + 1));
        lemma_at_f_split(fs, a, cont_f(), conts_f(j + 1));
        lemma_conts_bd(fs, a + 8, j + 1, e, t);
    } else {
        let f4 = adv1_f() + adv1_f() + adv1_f() + adv1_f();
        assert(conts_f(j) == f4);
        assert(f4[3 * t] == bd());
        assert(fs[a + 3 * t] == f4[3 * t]);
    }
}

/// What the template's certificate takes of the code around it at `q`.
pub(crate) open spec fn wany_cpre(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, nl: bool, nu: u32) -> bool {
    &&& lctx(is, fs, sh, l)
    &&& nu < 256
    &&& 0 <= q
    &&& at_code(is, q, wany_insns(q, nl, nu, l.back))
    &&& at_f(fs, q, wany_f(nl))
    &&& q + wany_len(nl) <= l.back
    &&& sub(fs[q + wany_len(nl)], bd())
}

/// The template at `q` is certified (JS1, JS2): every word in the
/// profile, in bounds under its facts, keeping them along each edge, and
/// no back edge but to the bail exit.
pub(crate) proof fn lemma_wany_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, nl: bool, nu: u32)
    requires
        wany_cpre(is, fs, sh, l, q, nl, nu),
    ensures
        forall|x: int| q <= x < q + wany_len(nl) ==> #[trigger] lok(is, fs, sh, x),
{
    reveal(wany_insns);
    reveal(wany_f);
    let a = q + lead_len(nl);
    let ld = lead_insns(q, nl, nu, l.back);
    let cs = conts_insns(a, 1, a + 32, l.back);
    lemma_conts_len(a, 1, a + 32, l.back);
    lemma_conts_f_len(1);
    lemma_at_code_split(is, q, ld, cs);
    lemma_at_f_split(fs, q, lead_f(nl), conts_f(1));
    assert(fs[a + 0] == bd());
    lemma_lead_cert(is, fs, sh, l, q, nl, nu);
    lemma_conts_cert(is, fs, sh, l, a, 1, a + 32);
}

/// The facts of [`wanyc_insns`] (`btcert::body_f`'s arm under CRLF):
/// BT-crlf's tests' (`btcrlf::crlf_head_f`), then [`conts_f`]'s.
#[verifier::opaque]
pub(crate) open spec fn wanyc_f() -> Seq<Facts> {
    super::btcrlf::crlf_head_f() + conts_f(1)
}

/// [`wanyc_f`]'s length and its first facts.
pub(crate) proof fn lemma_wanyc_f()
    ensures
        wanyc_f().len() == wanyc_len(),
        wanyc_f()[0] == bd(),
        wanyc_f() == super::btcrlf::crlf_head_f() + conts_f(1),
{
    reveal(wanyc_f);
    lemma_conts_f_len(1);
}

/// `btcrlf::crlf_head` at `q` is certified (as `btcrlf`'s own lemma of
/// its tests, which goes on to the template's move, not to the tests of
/// the continuation units).
#[verifier::spinoff_prover]
proof fn lemma_crlf_lead_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        at_code(is, q, super::btcrlf::crlf_head(q, l.back)),
        at_f(fs, q, super::btcrlf::crlf_head_f()),
        q + 11 < l.back,
        fs[q + 11] == bd(),
    ensures
        forall|x: int| q <= x < q + 11 ==> #[trigger] lok(is, fs, sh, x),
{
    let h = super::btcrlf::crlf_head(q, l.back);
    let hf = super::btcrlf::crlf_head_f();
    lemma_at(is, q, h, 0);
    lemma_at(is, q, h, 1);
    lemma_at(is, q, h, 2);
    lemma_at(is, q, h, 3);
    lemma_at(is, q, h, 4);
    lemma_at(is, q, h, 5);
    lemma_at(is, q, h, 6);
    lemma_at(is, q, h, 7);
    lemma_at(is, q, h, 8);
    lemma_at(is, q, h, 9);
    lemma_at(is, q, h, 10);
    assert(fs[q + 0] == hf[0] && fs[q + 1] == hf[1] && fs[q + 2] == hf[2] && fs[q + 3] == hf[3]);
    assert(fs[q + 4] == hf[4] && fs[q + 5] == hf[5] && fs[q + 6] == hf[6] && fs[q + 7] == hf[7]);
    assert(fs[q + 8] == hf[8] && fs[q + 9] == hf[9] && fs[q + 10] == hf[10]);
    lemma_br(q + 1, l.back);
    lemma_br(q + 4, q + 11);
    lemma_br(q + 7, q + 11);
    lemma_br(q + 10, l.back);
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
    assert forall|x: int| q <= x < q + 11 implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == q || x == q + 1 || x == q + 2 || x == q + 3 || x == q + 4 || x == q + 5 || x == q + 6 || x
            == q + 7 || x == q + 8 || x == q + 9 || x == q + 10);
    }
}

/// What the CRLF template's certificate takes of the code around it at
/// `q`.
pub(crate) open spec fn wanyc_cpre(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int) -> bool {
    &&& lctx(is, fs, sh, l)
    &&& 0 <= q
    &&& at_code(is, q, wanyc_insns(q, l.back))
    &&& at_f(fs, q, wanyc_f())
    &&& q + wanyc_len() <= l.back
    &&& sub(fs[q + wanyc_len()], bd())
}

/// The CRLF template at `q` is certified (JS1, JS2), as [`lemma_wany_cert`].
pub(crate) proof fn lemma_wanyc_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        wanyc_cpre(is, fs, sh, l, q),
    ensures
        forall|x: int| q <= x < q + wanyc_len() ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_wanyc_len(q, l.back);
    lemma_wanyc_f();
    let a = q + 11;
    let ld = super::btcrlf::crlf_head(q, l.back);
    let cs = conts_insns(a, 1, a + 32, l.back);
    lemma_conts_len(a, 1, a + 32, l.back);
    lemma_conts_f_len(1);
    lemma_at_code_split(is, q, ld, cs);
    lemma_at_f_split(fs, q, super::btcrlf::crlf_head_f(), conts_f(1));
    assert(fs[a + 0] == bd());
    lemma_crlf_lead_cert(is, fs, sh, l, q);
    lemma_conts_cert(is, fs, sh, l, a, 1, a + 32);
}

} // verus!

verus! {

// ---- JS7 ----

/// The tests from `j` carry 0x80 and 0xC0 (`templates::wide_unit`) and
/// the cursor's offsets.
proof fn lemma_conts_lowered(a: int, j: int, e: int, back: int, c: super::btenc::Ctx)
    ensures
        super::btlowered::lowered(conts_insns(a, j, e, back), c),
    decreases 5 - j,
{
    if j < 1 || j > 4 {
        super::btwide::lemma_adv_lowered(e, 4, back, c);
    } else {
        let h = cont_insns(a, j, e + 3 * (4 - j), j == 4);
        assert(super::templates::wide_unit(0x80) && super::templates::wide_unit(0xc0));
        assert(super::btlowered::lowered(h, c));
        lemma_conts_lowered(a + 8, j + 1, e, back, c);
        super::btlowered::lemma_cat(h, conts_insns(a + 8, j + 1, e, back), c);
    }
}

/// JS7 of the template: its immediates are 0x80, 0xC0, the newline unit
/// (`templates::cmp_const`) and the cursor's offsets.
pub(crate) proof fn lemma_wany_lowered(q: int, nl: bool, nu: u32, back: int, c: super::btenc::Ctx)
    requires
        nu == 0x0a || nu == 0x0d,
    ensures
        super::btlowered::lowered(wany_insns(q, nl, nu, back), c),
{
    reveal(wany_insns);
    let ld = lead_insns(q, nl, nu, back);
    assert(super::templates::cmp_const(nu));
    assert(super::btlowered::lowered(ld, c));
    lemma_conts_lowered(q + lead_len(nl), 1, q + lead_len(nl) + 32, back, c);
    super::btlowered::lemma_cat(ld, conts_insns(q + lead_len(nl), 1, q + lead_len(nl) + 32, back), c);
}

/// JS7 of the CRLF template: its immediates are 0x0D and 0x0A
/// (`templates::cmp_const`), 0x80 and 0xC0, and the cursor's offsets.
pub(crate) proof fn lemma_wanyc_lowered(q: int, back: int, c: super::btenc::Ctx)
    ensures
        super::btlowered::lowered(wanyc_insns(q, back), c),
{
    lemma_wanyc_len(q, back);
    let h = super::btcrlf::crlf_head(q, back);
    assert(super::templates::cmp_const(0x0d) && super::templates::cmp_const(0x0a));
    assert(super::btlowered::lowered(h, c));
    lemma_conts_lowered(q + 11, 1, q + 43, back, c);
    super::btlowered::lemma_cat(h, conts_insns(q + 11, 1, q + 43, back), c);
}

// ---- The flags rule ----

/// The tests from `j` at `a` keep the flags rule: each `b.cond` follows
/// its compare, and goes to a unit's move, where a branch may land, or to
/// the bail exit.
proof fn lemma_conts_flags(is: Seq<Insn>, a: int, j: int, e: int, back: int)
    requires
        1 <= j <= 5,
        0 <= a,
        a + 8 * (5 - j) == e,
        at_code(is, a, conts_insns(a, j, e, back)),
        e + 12 < 0x4_0000,
        0 <= back < 0x4_0000,
        super::emit::flags::lab(is, back),
        super::emit::flags::lab(is, b3_pc()),
        super::emit::flags::lab(is, e + 12),
    ensures
        super::op::aflags_in(is, a, e + 12),
        super::emit::flags::lab(is, a),
        forall|t: int| 0 <= t < 4 ==> super::emit::flags::lab(is, #[trigger] (e + 3 * t)),
    decreases 5 - j,
{
    if j > 4 {
        assert(conts_insns(a, j, e, back) == adv_insns(e, 4, back));
        super::btwide::lemma_adv_flags(is, e, 4, back);
        lemma_adv_len(e, 4, back);
        assert forall|t: int| 0 <= t < 4 implies super::emit::flags::lab(is, #[trigger] (e + 3 * t)) by {
            lemma_adv_skip(is, e, t, 4 - t, back);
            lemma_at(is, e + 3 * t, adv_insns(e + 3 * t, 4 - t, back), 0);
        }
        lemma_at(is, e, adv_insns(e, 4, back), 0);
        return;
    }
    let to = e + 3 * (4 - j);
    let h = cont_insns(a, j, to, j == 4);
    let t = conts_insns(a + 8, j + 1, e, back);
    assert(conts_insns(a, j, e, back) == h + t);
    lemma_at_code_split(is, a, h, t);
    lemma_conts_flags(is, a + 8, j + 1, e, back);
    assert(super::emit::flags::lab(is, to)) by {
        assert(super::emit::flags::lab(is, e + 3 * (4 - j)));
    }
    lemma_at(is, a, h, 0);
    lemma_at(is, a, h, 1);
    lemma_at(is, a, h, 2);
    lemma_at(is, a, h, 3);
    lemma_at(is, a, h, 4);
    lemma_at(is, a, h, 5);
    lemma_at(is, a, h, 6);
    lemma_at(is, a, h, 7);
    lemma_br(a + 2, to);
    lemma_br(a + 5, to);
    if j == 4 {
        lemma_br(a + 7, b3_pc());
    } else {
        lemma_br(a + 7, to);
    }
    assert forall|pc: int| a <= pc < a + 8 implies #[trigger] super::op::aflag_at(is, pc) by {
        assert(pc == a || pc == a + 1 || pc == a + 2 || pc == a + 3 || pc == a + 4 || pc == a + 5 || pc == a + 6
            || pc == a + 7);
    }
    super::emit::flags::lemma_in_cat(is, a, a + 8, e + 12);
}

/// The template at `q` keeps the flags rule (`op::aflags_ok`), on to its
/// end: each `b.cond` follows its compare, and its branches go to a
/// unit's move, the backtrack routine and the bail exit.
pub(crate) proof fn lemma_wany_flags(is: Seq<Insn>, q: int, nl: bool, nu: u32, back: int)
    requires
        is.len() <= super::btenc::MAX_WORDS,
        0 <= q,
        at_code(is, q, wany_insns(q, nl, nu, back)),
        0 <= back,
        super::emit::flags::lab(is, back),
        super::emit::flags::lab(is, b3_pc()),
        super::emit::flags::lab(is, q + wany_insns(q, nl, nu, back).len()),
    ensures
        super::op::aflags_in(is, q, q + wany_insns(q, nl, nu, back).len()),
        super::emit::flags::lab(is, q),
{
    lemma_wany_len(q, nl, nu, back);
    reveal(wany_insns);
    assert(super::btenc::MAX_WORDS < 0x4_0000);
    if back > is.len() {
        assert(super::emit::flags::lab(is, back));
    }
    let a = q + lead_len(nl);
    let ld = lead_insns(q, nl, nu, back);
    let cs = conts_insns(a, 1, a + 32, back);
    lemma_at_code_split(is, q, ld, cs);
    lemma_conts_flags(is, a, 1, a + 32, back);
    lemma_at(is, q, ld, 0);
    lemma_at(is, q, ld, 1);
    lemma_br(q + 1, back);
    if nl {
        lemma_at(is, q, ld, 2);
        lemma_at(is, q, ld, 3);
        lemma_at(is, q, ld, 4);
        lemma_br(q + 4, back);
    }
    assert forall|pc: int| q <= pc < a implies #[trigger] super::op::aflag_at(is, pc) by {
        assert(pc == q || pc == q + 1 || pc == q + 2 || pc == q + 3 || pc == q + 4);
    }
    super::emit::flags::lemma_in_cat(is, q, a, a + 44);
}

/// The CRLF template at `q` keeps the flags rule, as [`lemma_wany_flags`]:
/// BT-crlf's tests' branches go to the backtrack routine and to the tests
/// at `q + 11`, where a branch may land.
pub(crate) proof fn lemma_wanyc_flags(is: Seq<Insn>, q: int, back: int)
    requires
        is.len() <= super::btenc::MAX_WORDS,
        0 <= q,
        at_code(is, q, wanyc_insns(q, back)),
        0 <= back,
        super::emit::flags::lab(is, back),
        super::emit::flags::lab(is, b3_pc()),
        super::emit::flags::lab(is, q + wanyc_insns(q, back).len()),
    ensures
        super::op::aflags_in(is, q, q + wanyc_insns(q, back).len()),
        super::emit::flags::lab(is, q),
{
    lemma_wanyc_len(q, back);
    assert(super::btenc::MAX_WORDS < 0x4_0000);
    if back > is.len() {
        assert(super::emit::flags::lab(is, back));
    }
    let a = q + 11;
    let h = super::btcrlf::crlf_head(q, back);
    let cs = conts_insns(a, 1, a + 32, back);
    lemma_at_code_split(is, q, h, cs);
    lemma_conts_flags(is, a, 1, a + 32, back);
    lemma_at(is, q, h, 0);
    lemma_at(is, q, h, 1);
    lemma_at(is, q, h, 2);
    lemma_at(is, q, h, 3);
    lemma_at(is, q, h, 4);
    lemma_at(is, q, h, 5);
    lemma_at(is, q, h, 6);
    lemma_at(is, q, h, 7);
    lemma_at(is, q, h, 8);
    lemma_at(is, q, h, 9);
    lemma_at(is, q, h, 10);
    lemma_br(q + 1, back);
    lemma_br(q + 4, a);
    lemma_br(q + 7, a);
    lemma_br(q + 10, back);
    assert forall|pc: int| q <= pc < a implies #[trigger] super::op::aflag_at(is, pc) by {
        assert(pc == q || pc == q + 1 || pc == q + 2 || pc == q + 3 || pc == q + 4 || pc == q + 5 || pc == q + 6
            || pc == q + 7 || pc == q + 8 || pc == q + 9 || pc == q + 10);
    }
    super::emit::flags::lemma_in_cat(is, q, a, a + 44);
}

} // verus!

verus! {

// ---- The emitter's builder ----

/// Appends [`cont_insns`] at `a` to `out`.
fn cont_b(out: &mut Ops, a: usize, j: usize, to: usize, last: bool)
    requires
        a + 8 < 0x4000_0000,
        1 <= j <= 4,
        to < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + cont_insns(a as int, j as int, to as int, last),
{
    let ghost pre = out@;
    out.push(Op::AddImm { d: 15, n: 2, imm: j as u32 });
    out.push(Op::CmpReg { n: 15, m: 1 });
    out.push(bc_x(a + 2, Cond::Hs, to));
    out.push(Op::LoadUnit { t: 9, m: 15 });
    out.push(Op::CmpWImm { n: 9, imm: 0x80 });
    out.push(bc_x(a + 5, Cond::Lo, to));
    out.push(Op::CmpWImm { n: 9, imm: 0xc0 });
    if last {
        out.push(bc_x(a + 7, Cond::Lo, 6));
    } else {
        out.push(bc_x(a + 7, Cond::Hs, to));
    }
    proof {
        assert(b3_pc() == 6);
    }
    assert(out@ =~= pre + cont_insns(a as int, j as int, to as int, last));
}

/// Appends [`wany_insns`] at `q` to `out` (BT-wany).
pub(crate) fn wany_b(out: &mut Ops, q: usize, nl: bool, nu: u32, back: usize)
    requires
        q < 0x0800_0010,
        back < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + wany_insns(q as int, nl, nu, back as int),
{
    let ghost start = old(out)@;
    proof {
        reveal(wany_insns);
    }
    out.push(Op::CmpPosLen);
    out.push(bc_x(q + 1, Cond::Hs, back));
    if nl {
        out.push(Op::LoadUnit { t: 9, m: 2 });
        out.push(Op::CmpWImm { n: 9, imm: nu });
        out.push(bc_x(q + 4, Cond::Eq, back));
    }
    let a = if nl {
        q + 5
    } else {
        q + 2
    };
    let e = a + 32;
    assert(out@ =~= start + lead_insns(q as int, nl, nu, back as int));
    let ghost s1 = out@;
    cont_b(out, a, 1, e + 9, false);
    cont_b(out, a + 8, 2, e + 6, false);
    cont_b(out, a + 16, 3, e + 3, false);
    cont_b(out, a + 24, 4, e, true);
    super::btwide::adv_b(out, e, 4, back);
    proof {
        lemma_wany_b_tail(s1, a as int, e as int, back as int);
        vstd::seq_lib::lemma_concat_associative(
            start,
            lead_insns(q as int, nl, nu, back as int),
            conts_insns(a as int, 1, e as int, back as int),
        );
    }
}

/// Appends [`wanyc_insns`] at `q` to `out` (BT-wany-crlf).
pub(crate) fn wanyc_b(out: &mut Ops, q: usize, back: usize)
    requires
        q < 0x0800_0010,
        back < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + wanyc_insns(q as int, back as int),
{
    let ghost start = old(out)@;
    proof {
        lemma_wanyc_len(q as int, back as int);
    }
    let a = q + 11;
    out.push(Op::CmpPosLen);
    out.push(bc_x(q + 1, Cond::Hs, back));
    out.push(Op::LoadUnit { t: 9, m: 2 });
    out.push(Op::CmpWImm { n: 9, imm: 0x0d });
    out.push(bc_x(q + 4, Cond::Ne, a));
    out.push(Op::AddImm { d: 15, n: 2, imm: 1 });
    out.push(Op::CmpReg { n: 15, m: 1 });
    out.push(bc_x(q + 7, Cond::Hs, a));
    out.push(Op::LoadUnit { t: 9, m: 15 });
    out.push(Op::CmpWImm { n: 9, imm: 0x0a });
    out.push(bc_x(q + 10, Cond::Eq, back));
    let e = a + 32;
    assert(out@ =~= start + super::btcrlf::crlf_head(q as int, back as int));
    let ghost s1 = out@;
    cont_b(out, a, 1, e + 9, false);
    cont_b(out, a + 8, 2, e + 6, false);
    cont_b(out, a + 16, 3, e + 3, false);
    cont_b(out, a + 24, 4, e, true);
    super::btwide::adv_b(out, e, 4, back);
    proof {
        lemma_wany_b_tail(s1, a as int, e as int, back as int);
        vstd::seq_lib::lemma_concat_associative(
            start,
            super::btcrlf::crlf_head(q as int, back as int),
            conts_insns(a as int, 1, e as int, back as int),
        );
    }
}

/// [`wany_b`]'s words after the lead, appended in turn, are
/// [`conts_insns`] from 1. On a prover of its own: inline, it took
/// [`wany_b`] to 61% of its rlimit.
#[verifier::spinoff_prover]
proof fn lemma_wany_b_tail(s1: Seq<Insn>, ai: int, ei: int, b: int)
    requires
        ai + 32 == ei,
    ensures
        s1 + cont_insns(ai, 1, ei + 9, false) + cont_insns(ai + 8, 2, ei + 6, false) + cont_insns(ai + 16, 3, ei + 3, false)
            + cont_insns(ai + 24, 4, ei, true) + adv_insns(ei, 4, b) == s1 + conts_insns(ai, 1, ei, b),
{
    assert(conts_insns(ai + 32, 5, ei, b) == adv_insns(ei, 4, b));
    assert(conts_insns(ai + 24, 4, ei, b) == cont_insns(ai + 24, 4, ei, true) + conts_insns(ai + 32, 5, ei, b));
    assert(conts_insns(ai + 16, 3, ei, b) == cont_insns(ai + 16, 3, ei + 3, false) + conts_insns(ai + 24, 4, ei, b));
    assert(conts_insns(ai + 8, 2, ei, b) == cont_insns(ai + 8, 2, ei + 6, false) + conts_insns(ai + 16, 3, ei, b));
    assert(conts_insns(ai, 1, ei, b) == cont_insns(ai, 1, ei + 9, false) + conts_insns(ai + 8, 2, ei, b));
    assert(s1 + cont_insns(ai, 1, ei + 9, false) + cont_insns(ai + 8, 2, ei + 6, false) + cont_insns(ai + 16, 3, ei + 3, false)
        + cont_insns(ai + 24, 4, ei, true) + adv_insns(ei, 4, b) =~= s1 + conts_insns(ai, 1, ei, b));
}

} // verus!

verus! {

// ---- The dispatch: layer 1's arms ----

/// What layer 1 asks of an `AnyWide { nl }` at `k`: a newline convention
/// a template takes ([`wany_nl_ok`]), and no site: `btsim::inst_ok`'s
/// arm, stated there over its matched `nl`.
pub(crate) open spec fn wany_ok(p: Program<u8>, l: BtLay, k: int) -> bool {
    &&& p.insts@[k] matches Inst::AnyWide { nl } && wany_nl_ok(nl, p.newline)
    &&& l.site[k] == -1
}

/// The words of the template of `AnyWide { nl }` under `newline`
/// (`btvalidate::tmpl_len`'s arm): [`wanyc_len`] under CRLF
/// ([`wany_crlf`]), else [`wany_len`].
pub(crate) open spec fn wany_n_len(nl: bool, newline: Newline) -> int {
    if wany_crlf(nl, newline) {
        wanyc_len()
    } else {
        wany_len(nl)
    }
}

/// The facts of the template of `AnyWide { nl }` under `newline`
/// (`btcert::body_f`'s arm): [`wanyc_f`] under CRLF, else [`wany_f`].
pub(crate) open spec fn wany_n_f(nl: bool, newline: Newline) -> Seq<Facts> {
    if wany_crlf(nl, newline) {
        wanyc_f()
    } else {
        wany_f(nl)
    }
}

/// Other than for `AnyWide { nl: true }` under CRLF, the length, facts and
/// words are those before BT-wany-crlf: [`wany_len`], [`wany_f`] and
/// [`wany_insns`] with the newline unit. So no program other than a CRLF
/// `AnyWide { nl: true }` view gets a different layout or code.
pub(crate) proof fn lemma_wany_n_same(nl: bool, newline: Newline, q: int, back: int)
    requires
        !wany_crlf(nl, newline),
    ensures
        wany_n_len(nl, newline) == wany_len(nl),
        wany_n_f(nl, newline) == wany_f(nl),
        wany_n_insns(q, nl, newline, back) == wany_insns(q, nl, wany_nu(newline), back),
{
}

/// The template of `AnyWide { nl }` under `newline` at `q`: [`wanyc_insns`]
/// under CRLF, else [`wany_insns`] with the newline unit.
pub(crate) open spec fn wany_n_insns(q: int, nl: bool, newline: Newline, back: int) -> Seq<Insn> {
    if wany_crlf(nl, newline) {
        wanyc_insns(q, back)
    } else {
        wany_insns(q, nl, wany_nu(newline), back)
    }
}

/// The template of the `AnyWide` at `k` at `q` (`btsim::body_insns`'
/// arm).
pub(crate) closed spec fn wany_body(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    wany_n_insns(q, p.insts@[k]->AnyWide_nl, p.newline, l.back)
}

/// [`wany_body`] unfolded, for `btsim::body_insns`' readers outside this
/// module.
pub(crate) proof fn lemma_wany_body(p: Program<u8>, l: BtLay, k: int)
    ensures
        forall|q: int| #[trigger] wany_body(p, l, k, q) == wany_n_insns(q, p.insts@[k]->AnyWide_nl, p.newline, l.back),
{
}

/// `run_t`'s step (`vm_run_csm`'s) at an `AnyWide`.
proof fn lemma_vm_wany(p: Program<u8>, l: BtLay, v: AttemptView<u8>, mem: BMem, cfg: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is AnyWide,
    ensures
        super::btnative::run_t(p, l, v, mem, cfg, st, f) == match crate::vm::spec::wany_spec(p, v.s, cfg.pos, p.insts@[cfg.pc]->AnyWide_nl) {
            Some(e) => super::btnative::run_t(p, l, v, mem, moved(cfg, cfg.pc + 1, e), st, (f - 1) as nat),
            None => super::btnative::back_t(p, l, v, mem, st, (f - 1) as nat),
        },
{
    reveal_with_fuel(crate::vm::spec_csm::vm_run_csm, 1);
}

/// `reads_ascii`'s step at an `AnyWide`: the reads of where it goes.
proof fn lemma_reads_wany(p: Program<u8>, v: AttemptView<u8>, cfg: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is AnyWide,
    ensures
        reads_ascii(p, v, cfg, st, f) == match crate::vm::spec::wany_spec(p, v.s, cfg.pos, p.insts@[cfg.pc]->AnyWide_nl) {
            Some(e) => reads_ascii(p, v, moved(cfg, cfg.pc + 1, e), st, (f - 1) as nat),
            None => super::btutf::reads_back(p, v, st, (f - 1) as nat),
        },
{
    reveal_with_fuel(reads_ascii, 1);
}

/// An `AnyWide`'s body ([`wany_body`]): to the next head at the position
/// past the character, else to the backtrack routine, one `run_t`
/// step either way, or to the bail exit at a fourth continuation unit.
/// It reads no unit through the class map, so its read set is the next
/// term's. Under CRLF, [`lemma_body_wanyc`]'s; else [`lemma_body_wany1`]'s.
pub(crate) proof fn lemma_body_wany(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        at_body(c, mem, p, l, v, cfg, st, f),
        p.insts@[cfg.pc] is AnyWide,
    ensures
        way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
{
    if wany_crlf(p.insts@[cfg.pc]->AnyWide_nl, p.newline) {
        lemma_body_wanyc(is, mem, p, l, v, c, cfg, st, f)
    } else {
        lemma_body_wany1(is, mem, p, l, v, c, cfg, st, f)
    }
}

/// [`lemma_body_wany`] under CRLF (BT-wany-crlf): [`wanyc_insns`]' run,
/// [`lemma_wanyc_bridge`].
#[verifier::spinoff_prover]
proof fn lemma_body_wanyc(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        at_body(c, mem, p, l, v, cfg, st, f),
        p.insts@[cfg.pc] is AnyWide,
        wany_crlf(p.insts@[cfg.pc]->AnyWide_nl, p.newline),
    ensures
        way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
{
    hide(body_insns);
    let k = cfg.pc;
    let q = c.m.pc;
    let x2 = c.m.x[2];
    assert(inst_ok(p, l, k));
    assert(wany_ok(p, l, k)) by {
        reveal(inst_ok);
    }
    lemma_body_wany_eq(p, l, k, q);
    assert(falls(p, k));
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    assert(k + 1 < p.insts@.len());
    lemma_charges(p, l, k + 1);
    lemma_wanyc_len(q, l.back);
    assert(l.heads[k + 1] == q + wanyc_len());
    let (j, d) = lemma_wanyc_run(is, c, mem, q, l.back);
    let f1 = (f - 1) as nat;
    lemma_vm_wany(p, l, v, mem, cfg, st, f);
    lemma_reads_wany(p, v, cfg, st, f);
    lemma_wanyc_bridge(p, v.s, x2);
    crate::vm::spec::lemma_wany_moves(p, v.s, x2, true);
    lemma_core_vars(c, d, mem, p, l, v, st);
    if wanyc_at(v.s, x2) is Some && wany_bails(v.s, x2) {
        return Way { j, e: d, nx: Nx::B3 };
    }
    match wanyc_at(v.s, x2) {
        Some(e) => {
            let n2 = moved(cfg, k + 1, e);
            lemma_moved_vars(c.blk, l, cfg, k + 1, e);
            assert(d.m.x[8] == c.m.x[8]);
            assert(at_head(d, mem, p, l, v, n2, st, f1));
            Way { j, e: d, nx: Nx::Head(n2, st, f1) }
        },
        None => {
            assert(at_back(d, mem, p, l, v, st, f1));
            Way { j, e: d, nx: Nx::Back(st, f1) }
        },
    }
}

/// [`lemma_body_wany`] other than under CRLF: [`wany_insns`]' run,
/// [`lemma_wany_bridge`].
#[verifier::spinoff_prover]
proof fn lemma_body_wany1(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        at_body(c, mem, p, l, v, cfg, st, f),
        p.insts@[cfg.pc] is AnyWide,
        !wany_crlf(p.insts@[cfg.pc]->AnyWide_nl, p.newline),
    ensures
        way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
{
    hide(body_insns);
    let k = cfg.pc;
    let q = c.m.pc;
    let x2 = c.m.x[2];
    let inst = p.insts@[k];
    let nl = inst->AnyWide_nl;
    let nu = wany_nu(p.newline);
    assert(inst_ok(p, l, k));
    assert(wany_ok(p, l, k)) by {
        reveal(inst_ok);
    }
    lemma_body_wany_eq(p, l, k, q);
    assert(falls(p, k));
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    assert(k + 1 < p.insts@.len());
    lemma_charges(p, l, k + 1);
    lemma_wany_len(q, nl, nu, l.back);
    assert(l.heads[k + 1] == q + wany_len(nl));
    let (j, d) = lemma_wany_run(is, c, mem, q, nl, nu, l.back);
    let f1 = (f - 1) as nat;
    lemma_vm_wany(p, l, v, mem, cfg, st, f);
    lemma_reads_wany(p, v, cfg, st, f);
    lemma_wany_bridge(p, v.s, x2, nl);
    crate::vm::spec::lemma_wany_moves(p, v.s, x2, nl);
    lemma_core_vars(c, d, mem, p, l, v, st);
    if wany_at(v.s, x2, nl, nu) is Some && wany_bails(v.s, x2) {
        return Way { j, e: d, nx: Nx::B3 };
    }
    match wany_at(v.s, x2, nl, nu) {
        Some(e) => {
            let n2 = moved(cfg, k + 1, e);
            lemma_moved_vars(c.blk, l, cfg, k + 1, e);
            assert(d.m.x[8] == c.m.x[8]);
            assert(at_head(d, mem, p, l, v, n2, st, f1));
            Way { j, e: d, nx: Nx::Head(n2, st, f1) }
        },
        None => {
            assert(at_back(d, mem, p, l, v, st, f1));
            Way { j, e: d, nx: Nx::Back(st, f1) }
        },
    }
}

/// An `AnyWide`'s body and its facts (`btcert::body_f`): the template's,
/// as many, from [`bd`].
pub(crate) proof fn lemma_body_wany_eq(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is AnyWide,
    ensures
        body_insns(p, l, k, q) == wany_body(p, l, k, q),
        super::btcert::body_f(p, l, k) == wany_n_f(p.insts@[k]->AnyWide_nl, p.newline),
        super::btcert::body_f(p, l, k).len() == body_insns(p, l, k, q).len(),
        super::btcert::body_f(p, l, k).len() > 0 && super::btcert::body_f(p, l, k)[0] == bd(),
        wany_body(p, l, k, q).len() == wany_n_len(p.insts@[k]->AnyWide_nl, p.newline),
{
    reveal(super::btcert::body_f);
    let nl = p.insts@[k]->AnyWide_nl;
    lemma_wany_len(q, nl, wany_nu(p.newline), l.back);
    lemma_wany_f(nl);
    lemma_wanyc_len(q, l.back);
    lemma_wanyc_f();
}

/// An `AnyWide`'s body at `q` is certified.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_wany_cert(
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
        p.insts@[k] is AnyWide,
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    let nl = p.insts@[k]->AnyWide_nl;
    lemma_body_wany_eq(p, l, k, q);
    if wany_crlf(nl, p.newline) {
        lemma_wanyc_len(q, l.back);
        lemma_wanyc_cert(is, fs, sh, l, q);
    } else {
        lemma_wany_len(q, nl, wany_nu(p.newline), l.back);
        lemma_wany_cert(is, fs, sh, l, q, nl, wany_nu(p.newline));
    }
}

/// [`lemma_tmpl_len`](super::btvalidate::lemma_tmpl_len) for an
/// `AnyWide`.
pub(crate) proof fn lemma_tmpl_len_wany(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is AnyWide,
    ensures
        super::btsim::tmpl(p, l, k).len() == super::btvalidate::tmpl_len(p, l, k),
{
    reveal(super::btsim::tmpl);
    let q = l.heads[k] + super::btsim::chg_len(l.chg[k]);
    lemma_body_wany_eq(p, l, k, q);
}

/// JS7 of an `AnyWide`'s body (`btlowered::lemma_tmpl`'s arm).
pub(crate) proof fn lemma_wany_body_lowered(p: Program<u8>, l: BtLay, k: int, q: int, c: super::btenc::Ctx)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is AnyWide,
    ensures
        super::btlowered::lowered(wany_body(p, l, k, q), c),
{
    if wany_crlf(p.insts@[k]->AnyWide_nl, p.newline) {
        lemma_wanyc_lowered(q, l.back, c);
    } else {
        lemma_wany_lowered(q, p.insts@[k]->AnyWide_nl, wany_nu(p.newline), l.back, c);
    }
}

/// The flags rule of an `AnyWide`'s body (`btemit::flags::lemma_body`'s
/// arm).
pub(crate) proof fn lemma_wany_body_flags(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        super::btemit::flags::bctx(is, l),
        0 <= k < p.insts@.len(),
        p.insts@[k] is AnyWide,
        0 <= q,
        at_code(is, q, wany_body(p, l, k, q)),
        super::emit::flags::lab(is, q + wany_body(p, l, k, q).len()),
    ensures
        super::op::aflags_in(is, q, q + wany_body(p, l, k, q).len()),
        super::emit::flags::lab(is, q),
{
    let b = l.back;
    assert(0 <= b);
    if wany_crlf(p.insts@[k]->AnyWide_nl, p.newline) {
        lemma_wanyc_flags(is, q, b);
    } else {
        lemma_wany_flags(is, q, p.insts@[k]->AnyWide_nl, wany_nu(p.newline), b);
    }
}

/// [`wany_nu`], computed.
fn wany_nu_x(newline: Newline) -> (r: u32)
    ensures
        r == wany_nu(newline),
{
    match newline {
        Newline::Cr => 0x0d,
        _ => 0x0a,
    }
}

/// [`inst_ok`](super::btsim::inst_ok) of the `AnyWide` at `k`:
/// [`wany_ok`], computed.
pub(crate) fn wany_inst_ok_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is AnyWide,
    ensures
        r == super::btsim::inst_ok(*p, l.lay(), k as int),
{
    proof {
        reveal(super::btsim::inst_ok);
    }
    let ghost lay = l.lay();
    let site = l.site[k];
    assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
    match p.insts[k] {
        Inst::AnyWide { nl } => site == u32::MAX && (!nl || matches!(p.newline, Newline::Lf | Newline::Cr | Newline::CrLf)),
        _ => false,
    }
}

/// [`tmpl_len`](super::btvalidate::tmpl_len) of the `AnyWide` at `k`
/// (layer 1 takes it): its charge, then its words ([`wany_len`]).
pub(crate) fn wany_tmpl_len_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is AnyWide,
        super::btsim::inst_ok(*p, l.lay(), k as int),
    ensures
        r as int == super::btvalidate::tmpl_len(*p, l.lay(), k as int),
        r <= 0x10000,
{
    let ghost lay = l.lay();
    assert(lay.chg[k as int] == l.chg@[k as int] as int);
    let c: usize = if l.chg[k] > 0 {
        2
    } else {
        0
    };
    match p.insts[k] {
        Inst::AnyWide { nl } => c + if nl && matches!(p.newline, Newline::CrLf) {
            55
        } else if nl {
            49
        } else {
            46
        },
        _ => 0,
    }
}

/// Appends the body of the `AnyWide` at `k` at `q` to `out`
/// (`btvalidate::tmpl_b`'s arm), stated as `body_insns`.
pub(crate) fn wany_body_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is AnyWide,
        super::btsim::inst_ok(*p, l.lay(), k as int),
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + super::btsim::body_insns(*p, l.lay(), k as int, q as int),
{
    proof {
        lemma_body_wany_eq(*p, l.lay(), k as int, q as int);
    }
    match p.insts[k] {
        Inst::AnyWide { nl } => if nl && matches!(p.newline, Newline::CrLf) {
            wanyc_b(out, q, l.back)
        } else {
            wany_b(out, q, nl, wany_nu_x(p.newline), l.back)
        },
        _ => {},
    }
}

} // verus!
