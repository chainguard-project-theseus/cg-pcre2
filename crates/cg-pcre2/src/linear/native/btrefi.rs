//! JS3' for the backtracking profile, the caseless backreference template
//! (BT-ref-i, docs/jit.md section 3.10): a caseless `Backref` outside UTF
//! and UCP mode steps as the VM spec's state-model run does
//! (`vm::spec::ref_next_c`'s caseless arm, `refi_end_c`, VS-ref-i).
//!
//! - The template ([`lemma_refi`], `btsim::refi_insns`): the
//!   case-sensitive template's span checks (its slots, an unset slot
//!   under `PCRE2_MATCH_UNSET_BACKREF`, an end past the window or a start
//!   past the end), then the unit loop ([`lemma_refi_loop`]), which reads
//!   both units through the fold table past the class map (`add xT, xT,
//!   #FOLD; ldrb wT, [x5, xT]`) before it compares them, to the
//!   template's end where the whole span is there up to the table
//!   ([`refi_text`]), else to the backtrack routine.
//! - The step ([`lemma_body_refi`]): with the window the whole subject and
//!   the table the program's tables' lower-case map (`btsim::fold_ok`),
//!   that is `refi_end_c`'s answer, one `vm_run_c` step.
//! - With the bail class (a UTF program's code, BT-ref-iU), the loop
//!   checks each pair in w9 first ([`lemma_refi_check`],
//!   `btsim::refi_bail_insns`) and goes to the bail exit where
//!   `btsim::refi_bails` holds: the group's unit at or above 0x80, or the
//!   subject's at or above 0x80 against a group's `K`, `k`, `S` or `s`
//!   (#1440). A subject's unit at or above 0x80 against any other ASCII
//!   group unit goes on to the compare, where the fold table keeps the two
//!   apart (`btsim::fold_apart`): a mismatch, and the loop backtracks
//!   natively. So a step that does not bail read its group units below
//!   0x80, and its subject units below 0x80 but for such a mismatch, the
//!   last pair it compares ([`refi_rdf`], `btutf::ref_reads`); the copy it
//!   takes is below 0x80 ([`ref_ascii`]). That is what carries its answer
//!   to the UTF program's (`btutf::lemma_step_ref`,
//!   `btutf::lemma_refu_ascii`).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btcheck::FOLD;
#[cfg(verus_keep_ghost)]
use super::btenc::V0;
#[cfg(verus_keep_ghost)]
use super::btnative::{
    Nx, Way, at_back, at_body, at_head, lemma_body_code, lemma_charges, lemma_core_vars,
    lemma_moved_vars, pend, way_ok,
};
#[cfg(verus_keep_ghost)]
use super::btref::{kept_ref, lemma_s_addimm, lemma_s_ldrb, ref_ascii};
#[cfg(verus_keep_ghost)]
use super::btrep::lemma_s_cbx;
#[cfg(verus_keep_ghost)]
use super::btrun::{
    enc_slot, lemma_at, lemma_s, lemma_s_add2, lemma_s_b, lemma_s_bc, lemma_s_cmp9, lemma_s_cmp21,
    lemma_s_cmpreg, lemma_s_ldr, lemma_then, place, regs_ok,
};
#[cfg(verus_keep_ghost)]
use super::btsim::{
    BMem, Bm, BtLay, b3_pc, bc, body_insns, bt_code, cbx, exec_b, falls, fold_apart, fold_ok,
    refi_bails, refi_insns, refi_len, refi_loop_insns, rliw, unset_ok,
};
#[cfg(verus_keep_ghost)]
use super::btutf::refi_rd;
#[cfg(verus_keep_ghost)]
use super::check::{Cond, Insn, Mach, m64};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
#[cfg(verus_keep_ghost)]
use crate::vm::prog::{Inst, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    AttemptView, ChoiceC, Config, lemma_ref_next_c, lemma_run_cs_ref, literal_i_spec,
    lower_unit_spec, moved, ref_next_c, ref_span_c, refi_end_c, vm_run_cs,
};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::units::CodeUnit;

verus! {

// ---- Steps ----

/// `ldrb wT, [x5, xT]` (`t` 10 or 11) with xT inside the fold table: the
/// table's byte there.
proof fn lemma_s_fold(is: Seq<Insn>, c: Bm, mem: BMem, t: u32)
    requires
        0 <= c.m.pc < is.len(),
        t == 10 || t == 11,
        is[c.m.pc] == (Insn::LdrbTable { t, b: 5 }),
        FOLD <= c.m.x[t as int] < FOLD + 256,
        mem.fold.len() == 256,
    ensures
        exec_b(is, c, mem, 1) == Some(
            Bm {
                m: Mach { x: c.m.x.update(t as int, mem.fold[c.m.x[t as int] - FOLD] as int), pc: c.m.pc + 1, ..c.m },
                ..c
            },
        ),
{
    lemma_s(is, c, mem, Insn::LdrbTable { t, b: 5 });
    vstd::arithmetic::div_mod::lemma_small_mod(mem.fold[c.m.x[t as int] - FOLD] as nat, 256nat);
}

/// `cmp w10, w11` of two bytes.
proof fn lemma_s_cmpw(is: Seq<Insn>, c: Bm, mem: BMem)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == Insn::CmpW10W11,
        0 <= c.m.x[10] < 256,
        0 <= c.m.x[11] < 256,
    ensures
        exec_b(is, c, mem, 1) == Some(Bm { m: Mach { fa: c.m.x[10], fb: c.m.x[11], pc: c.m.pc + 1, ..c.m }, ..c }),
{
    lemma_s(is, c, mem, Insn::CmpW10W11);
    vstd::arithmetic::div_mod::lemma_small_mod(c.m.x[10] as nat, 0x1_0000_0000nat);
    vstd::arithmetic::div_mod::lemma_small_mod(c.m.x[11] as nat, 0x1_0000_0000nat);
}

/// `add xT, xT, #FOLD` of a byte: its index into the fold table.
proof fn lemma_s_addfold(is: Seq<Insn>, c: Bm, mem: BMem, t: u32)
    requires
        0 <= c.m.pc < is.len(),
        t == 10 || t == 11,
        is[c.m.pc] == (Insn::AddImm { d: t, n: t, imm: FOLD }),
        0 <= c.m.x[t as int] < 256,
    ensures
        exec_b(is, c, mem, 1) == Some(
            Bm { m: Mach { x: c.m.x.update(t as int, c.m.x[t as int] + FOLD), pc: c.m.pc + 1, ..c.m }, ..c },
        ),
{
    lemma_s_addimm(is, c, mem, t, t, FOLD);
    vstd::arithmetic::div_mod::lemma_small_mod((c.m.x[t as int] + FOLD) as nat, m64() as nat);
}

// ---- The template ----

/// The units `b..e` of `s` are there at `pos` up to the fold table
/// `fold`: what the caseless unit loop checks.
pub(crate) open spec fn refi_text(s: Seq<u8>, fold: Seq<u8>, pos: int, b: int, e: int) -> bool {
    &&& pos + (e - b) <= s.len()
    &&& forall|i: int| 0 <= i < e - b ==> #[trigger] fold[s[pos + i] as int] == fold[s[b + i] as int]
}

/// What the caseless unit loop reads of `s` from the position `pos` and
/// the cursor `b` to the span's end `e` through the fold table `fold`
/// (BT-ref-iU): a pair a turn while the window has a unit at the
/// position, none the bail check sends to the bail exit (the group's
/// unit below 0x80, and the subject's below 0x80 or the group's not
/// [`kkss`], #1440), up to the first pair whose folds differ
/// (`btutf::refi_rd` over the table).
pub(crate) open spec fn refi_rdf(fold: Seq<u8>, s: Seq<u8>, pos: int, b: int, e: int) -> bool
    decreases e - b,
{
    if b >= e || !(0 <= pos < s.len()) || !(0 <= b < s.len()) {
        true
    } else {
        &&& !refi_bails(s, pos, b)
        &&& fold[s[pos] as int] == fold[s[b] as int] ==> refi_rdf(fold, s, pos + 1, b + 1, e)
    }
}

/// The bail class's check of the pair at the position and the cursor
/// ([`refi_bail_insns`] at `lp + 6`, BT-ref-iU, #1440): to the bail exit
/// at a pair [`refi_bails`] holds of, else on to the compare at
/// `lp + 21`, with the position, the cursor and the span's end kept.
#[verifier::spinoff_prover]
proof fn lemma_refi_check(is: Seq<Insn>, c: Bm, mem: BMem, lp: int, l: BtLay) -> (r: (nat, Bm))
    requires
        l.bail,
        at_code(is, lp, refi_loop_insns(lp, l)),
        c.m.pc == lp + 6,
        regs_ok(c.m),
        place(lp),
        place(lp + 32),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] < c.m.x[1],
        0 <= c.m.x[15] < c.m.x[1],
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept_ref(r.1, c),
        r.1.m.x[2] == c.m.x[2] && r.1.m.x[15] == c.m.x[15] && r.1.m.x[14] == c.m.x[14],
        refi_bails(mem.subj, c.m.x[2], c.m.x[15]) ==> r.1.m.pc == b3_pc(),
        !refi_bails(mem.subj, c.m.x[2], c.m.x[15]) ==> r.1.m.pc == lp + 21,
{
    let t = refi_loop_insns(lp, l);
    let x = c.m.x;
    let ua = mem.subj[x[2]];
    let ub = mem.subj[x[15]];
    lemma_at(is, lp, t, 6);
    lemma_at(is, lp, t, 7);
    lemma_at(is, lp, t, 8);
    lemma_at(is, lp, t, 9);
    lemma_at(is, lp, t, 10);
    lemma_at(is, lp, t, 11);
    // The group's unit at or above 0x80: the bail exit.
    lemma_s_ldrb(is, c, mem, 9, 15);
    let d1 = exec_b(is, c, mem, 1)->0;
    lemma_s_cmp9(is, d1, mem, 0x80);
    let d2 = exec_b(is, d1, mem, 1)->0;
    lemma_s_bc(is, d2, mem, Cond::Hs, b3_pc());
    let d3 = exec_b(is, d2, mem, 1)->0;
    lemma_then(is, c, d1, d2, mem, 1, 1);
    lemma_then(is, c, d2, d3, mem, 2, 1);
    if ub >= 0x80 {
        return (3, d3);
    }
    // The subject's unit below 0x80: the compare.
    lemma_s_ldrb(is, d3, mem, 9, 2);
    let d4 = exec_b(is, d3, mem, 1)->0;
    lemma_s_cmp9(is, d4, mem, 0x80);
    let d5 = exec_b(is, d4, mem, 1)->0;
    lemma_s_bc(is, d5, mem, Cond::Lo, lp + 21);
    let d6 = exec_b(is, d5, mem, 1)->0;
    lemma_then(is, c, d3, d4, mem, 3, 1);
    lemma_then(is, c, d4, d5, mem, 4, 1);
    lemma_then(is, c, d5, d6, mem, 5, 1);
    if ua < 0x80 {
        return (6, d6);
    }
    // Else the group's unit again, to the bail exit at `K`, `k`, `S`, `s`.
    lemma_at(is, lp, t, 12);
    lemma_at(is, lp, t, 13);
    lemma_at(is, lp, t, 14);
    lemma_at(is, lp, t, 15);
    lemma_at(is, lp, t, 16);
    lemma_at(is, lp, t, 17);
    lemma_at(is, lp, t, 18);
    lemma_at(is, lp, t, 19);
    lemma_at(is, lp, t, 20);
    lemma_s_ldrb(is, d6, mem, 9, 15);
    let e0 = exec_b(is, d6, mem, 1)->0;
    lemma_then(is, c, d6, e0, mem, 6, 1);
    lemma_s_cmp9(is, e0, mem, 0x4b);
    let e1 = exec_b(is, e0, mem, 1)->0;
    lemma_s_bc(is, e1, mem, Cond::Eq, b3_pc());
    let e2 = exec_b(is, e1, mem, 1)->0;
    lemma_then(is, c, e0, e1, mem, 7, 1);
    lemma_then(is, c, e1, e2, mem, 8, 1);
    if ub == 0x4b {
        return (9, e2);
    }
    lemma_s_cmp9(is, e2, mem, 0x6b);
    let e3 = exec_b(is, e2, mem, 1)->0;
    lemma_s_bc(is, e3, mem, Cond::Eq, b3_pc());
    let e4 = exec_b(is, e3, mem, 1)->0;
    lemma_then(is, c, e2, e3, mem, 9, 1);
    lemma_then(is, c, e3, e4, mem, 10, 1);
    if ub == 0x6b {
        return (11, e4);
    }
    lemma_s_cmp9(is, e4, mem, 0x53);
    let e5 = exec_b(is, e4, mem, 1)->0;
    lemma_s_bc(is, e5, mem, Cond::Eq, b3_pc());
    let e6 = exec_b(is, e5, mem, 1)->0;
    lemma_then(is, c, e4, e5, mem, 11, 1);
    lemma_then(is, c, e5, e6, mem, 12, 1);
    if ub == 0x53 {
        return (13, e6);
    }
    lemma_s_cmp9(is, e6, mem, 0x73);
    let e7 = exec_b(is, e6, mem, 1)->0;
    lemma_s_bc(is, e7, mem, Cond::Eq, b3_pc());
    let e8 = exec_b(is, e7, mem, 1)->0;
    lemma_then(is, c, e6, e7, mem, 13, 1);
    lemma_then(is, c, e7, e8, mem, 14, 1);
    (15, e8)
}

/// One turn of the caseless unit loop at `lp` ([`refi_loop_insns`]) from
/// its head: with the cursor at the end, to the template's end; out of
/// the window to the backtrack routine; with the bail class, at a pair
/// [`refi_bails`] holds of, to the bail exit (BT-ref-iU, #1440); at units
/// whose folds differ, to the backtrack routine; else back at the head
/// with the position and the cursor one on.
#[verifier::spinoff_prover]
proof fn lemma_refi_turn(is: Seq<Insn>, c: Bm, mem: BMem, lp: int, l: BtLay) -> (r: (nat, Bm))
    requires
        at_code(is, lp, refi_loop_insns(lp, l)),
        c.m.pc == lp,
        regs_ok(c.m),
        place(lp),
        place(lp + 17 + rliw(l.bail)),
        place(l.back),
        mem.fold.len() == 256,
        c.m.x[1] == mem.subj.len(),
        c.m.x[15] <= c.m.x[14] <= c.m.x[1],
        c.m.x[2] <= c.m.x[1],
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept_ref(r.1, c),
        r.1.m.x[14] == c.m.x[14],
        c.m.x[15] == c.m.x[14] ==> r.1.m.pc == lp + 17 + rliw(l.bail) && r.1.m.x[2] == c.m.x[2],
        c.m.x[15] < c.m.x[14] && c.m.x[2] >= c.m.x[1] ==> r.1.m.pc == l.back,
        c.m.x[15] < c.m.x[14] && c.m.x[2] < c.m.x[1] && l.bail && refi_bails(mem.subj, c.m.x[2], c.m.x[15]) ==> r.1.m.pc
            == b3_pc(),
        c.m.x[15] < c.m.x[14] && c.m.x[2] < c.m.x[1] && !(l.bail && refi_bails(mem.subj, c.m.x[2], c.m.x[15]))
            && mem.fold[mem.subj[c.m.x[2]] as int] != mem.fold[mem.subj[c.m.x[15]] as int] ==> r.1.m.pc == l.back,
        c.m.x[15] < c.m.x[14] && c.m.x[2] < c.m.x[1] && !(l.bail && refi_bails(mem.subj, c.m.x[2], c.m.x[15]))
            && mem.fold[mem.subj[c.m.x[2]] as int] == mem.fold[mem.subj[c.m.x[15]] as int] ==> r.1.m.pc == lp && r.1.m.x[2]
            == c.m.x[2] + 1 && r.1.m.x[15] == c.m.x[15] + 1,
{
    let t = refi_loop_insns(lp, l);
    let w = rliw(l.bail);
    let x = c.m.x;
    lemma_at(is, lp, t, 0);
    lemma_at(is, lp, t, 1);
    lemma_s_cmpreg(is, c, mem, 15, 14);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_bc(is, c1, mem, Cond::Hs, lp + 17 + w);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    if x[15] >= x[14] {
        return (2, c2);
    }
    lemma_at(is, lp, t, 2);
    lemma_at(is, lp, t, 3);
    lemma_s_cmp21(is, c2, mem);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_s_bc(is, c3, mem, Cond::Hs, l.back);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    lemma_then(is, c, c3, c4, mem, 3, 1);
    if x[2] >= x[1] {
        return (4, c4);
    }
    lemma_at(is, lp, t, 4);
    lemma_at(is, lp, t, 5);
    lemma_s_cmpreg(is, c4, mem, 15, 1);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_s_bc(is, c5, mem, Cond::Hs, l.back);
    let c6 = exec_b(is, c5, mem, 1)->0;
    lemma_then(is, c, c4, c5, mem, 4, 1);
    lemma_then(is, c, c5, c6, mem, 5, 1);
    assert(c6.m.pc == lp + 6 && c6.m.x == x);
    let ua = mem.subj[x[2]];
    let ub = mem.subj[x[15]];
    // The bail class's check of both units (BT-ref-iU).
    let mut k: nat = 6;
    let mut ck = c6;
    if l.bail {
        let (j1, d1) = lemma_refi_check(is, c6, mem, lp, l);
        lemma_then(is, c, c6, d1, mem, 6, j1);
        if refi_bails(mem.subj, x[2], x[15]) {
            return (6 + j1, d1);
        }
        k = 6 + j1;
        ck = d1;
    }
    assert(exec_b(is, c, mem, k) == Some(ck));
    assert(ck.m.pc == lp + 6 + w && ck.m.x[2] == x[2] && ck.m.x[15] == x[15] && ck.m.x[14] == x[14]);
    assert(kept_ref(ck, c));
    let a = 6 + w;
    lemma_at(is, lp, t, a);
    lemma_at(is, lp, t, a + 1);
    lemma_at(is, lp, t, a + 2);
    lemma_at(is, lp, t, a + 3);
    lemma_at(is, lp, t, a + 4);
    lemma_at(is, lp, t, a + 5);
    lemma_s_ldrb(is, ck, mem, 10, 2);
    let c7 = exec_b(is, ck, mem, 1)->0;
    lemma_s_ldrb(is, c7, mem, 11, 15);
    let c8 = exec_b(is, c7, mem, 1)->0;
    assert(c8.m.x[10] == ua as int && c8.m.x[11] == ub as int);
    lemma_s_addfold(is, c8, mem, 10);
    let c9 = exec_b(is, c8, mem, 1)->0;
    lemma_s_fold(is, c9, mem, 10);
    let c10 = exec_b(is, c9, mem, 1)->0;
    assert(c10.m.x[10] == mem.fold[ua as int] as int);
    lemma_s_addfold(is, c10, mem, 11);
    let c11 = exec_b(is, c10, mem, 1)->0;
    lemma_s_fold(is, c11, mem, 11);
    let c12 = exec_b(is, c11, mem, 1)->0;
    assert(c12.m.x[11] == mem.fold[ub as int] as int && c12.m.x[10] == mem.fold[ua as int] as int);
    lemma_then(is, c, ck, c7, mem, k, 1);
    lemma_then(is, c, c7, c8, mem, k + 1, 1);
    lemma_then(is, c, c8, c9, mem, k + 2, 1);
    lemma_then(is, c, c9, c10, mem, k + 3, 1);
    lemma_then(is, c, c10, c11, mem, k + 4, 1);
    lemma_then(is, c, c11, c12, mem, k + 5, 1);
    lemma_at(is, lp, t, a + 6);
    lemma_at(is, lp, t, a + 7);
    lemma_s_cmpw(is, c12, mem);
    let c13 = exec_b(is, c12, mem, 1)->0;
    lemma_s_bc(is, c13, mem, Cond::Ne, l.back);
    let c14 = exec_b(is, c13, mem, 1)->0;
    lemma_then(is, c, c12, c13, mem, k + 6, 1);
    lemma_then(is, c, c13, c14, mem, k + 7, 1);
    if mem.fold[ua as int] != mem.fold[ub as int] {
        return (k + 8, c14);
    }
    assert(c14.m.pc == lp + a + 8 && c14.m.x[2] == x[2] && c14.m.x[15] == x[15] && c14.m.x[14] == x[14]);
    lemma_at(is, lp, t, a + 8);
    lemma_at(is, lp, t, a + 9);
    lemma_at(is, lp, t, a + 10);
    lemma_s_add2(is, c14, mem);
    let c15 = exec_b(is, c14, mem, 1)->0;
    lemma_s_addimm(is, c15, mem, 15, 15, 1);
    let c16 = exec_b(is, c15, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod((x[15] + 1) as nat, m64() as nat);
    lemma_s_b(is, c16, mem, lp);
    let c17 = exec_b(is, c16, mem, 1)->0;
    lemma_then(is, c, c14, c15, mem, k + 8, 1);
    lemma_then(is, c, c15, c16, mem, k + 9, 1);
    lemma_then(is, c, c16, c17, mem, k + 10, 1);
    (k + 11, c17)
}

/// The caseless unit loop at `lp` from its head, with the cursor `x15` in
/// the span `b..e` (its end in x14) and the position as far past `pos` as
/// the cursor is past `b`, every unit so far the same up to the fold
/// table (and, with the bail class, below 0x80): with the bail class, to
/// the bail exit only; else to the template's end at `pos + (e - b)` when
/// the whole span is there at `pos` up to the table ([`refi_text`]), and
/// to the backtrack routine when it is not. With the bail class, a run
/// that does not bail read no pair [`refi_bails`] holds of ([`refi_rdf`]:
/// its group units below 0x80, a subject unit at or above 0x80 only in a
/// mismatch), and the copy it took is below 0x80 ([`ref_ascii`]).
pub(crate) proof fn lemma_refi_loop(is: Seq<Insn>, c: Bm, mem: BMem, lp: int, l: BtLay, b: int, e: int, pos: int) -> (r: (nat, Bm))
    requires
        at_code(is, lp, refi_loop_insns(lp, l)),
        c.m.pc == lp,
        regs_ok(c.m),
        place(lp),
        place(lp + 17 + rliw(l.bail)),
        place(l.back),
        mem.fold.len() == 256,
        l.bail ==> fold_apart(mem.fold),
        c.m.x[1] == mem.subj.len(),
        0 <= b <= c.m.x[15] <= e <= c.m.x[1],
        c.m.x[14] == e,
        0 <= pos,
        c.m.x[2] == pos + (c.m.x[15] - b),
        c.m.x[2] <= c.m.x[1],
        forall|i: int|
            0 <= i < c.m.x[15] - b ==> #[trigger] mem.fold[mem.subj[pos + i] as int] == mem.fold[mem.subj[b + i] as int],
        l.bail ==> ref_ascii(mem.subj, pos, c.m.x[15] - b),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept_ref(r.1, c),
        !(l.bail && r.1.m.pc == b3_pc()) && refi_text(mem.subj, mem.fold, pos, b, e) ==> r.1.m.pc == lp + 17 + rliw(l.bail)
            && r.1.m.x[2] == pos + (e - b),
        !(l.bail && r.1.m.pc == b3_pc()) && !refi_text(mem.subj, mem.fold, pos, b, e) ==> r.1.m.pc == l.back,
        l.bail && r.1.m.pc != b3_pc() ==> refi_rdf(mem.fold, mem.subj, c.m.x[2], c.m.x[15], e),
        l.bail && r.1.m.pc != b3_pc() && refi_text(mem.subj, mem.fold, pos, b, e) ==> ref_ascii(mem.subj, pos, e - b),
    decreases e - c.m.x[15],
{
    let x = c.m.x;
    let (j, d) = lemma_refi_turn(is, c, mem, lp, l);
    if x[15] == e {
        return (j, d);
    }
    let i0 = x[15] - b;
    if x[2] >= x[1] {
        return (j, d);
    }
    if l.bail && refi_bails(mem.subj, x[2], x[15]) {
        return (j, d);
    }
    if mem.fold[mem.subj[x[2]] as int] != mem.fold[mem.subj[x[15]] as int] {
        assert(mem.fold[mem.subj[pos + i0] as int] != mem.fold[mem.subj[b + i0] as int]);
        return (j, d);
    }
    assert forall|i: int| 0 <= i < d.m.x[15] - b implies #[trigger] mem.fold[mem.subj[pos + i] as int] == mem.fold[mem.subj[b
        + i] as int] by {
        if i == i0 {
            assert(pos + i == x[2] && b + i == x[15]);
        }
    }
    assert(l.bail ==> ref_ascii(mem.subj, pos, d.m.x[15] - b)) by {
        if l.bail {
            assert forall|i: int| 0 <= i < d.m.x[15] - b implies #[trigger] mem.subj[pos + i] < 0x80 by {
                if i == i0 {
                    // The group's unit is below 0x80 (no bail), and a unit
                    // at or above 0x80 folds apart from it (#1440).
                    assert(pos + i == x[2] && b + i == x[15]);
                    assert(mem.subj[x[15]] < 0x80);
                    assert(mem.fold[mem.subj[x[15]] as int] < 0x80);
                    assert((mem.fold[mem.subj[x[2]] as int] < 0x80) == (mem.subj[x[2]] < 0x80));
                }
            }
        }
    }
    let (j2, d2) = lemma_refi_loop(is, d, mem, lp, l, b, e, pos);
    lemma_then(is, c, d, d2, mem, j, j2);
    assert forall|r: int| 0 <= r < 32 && r != 2 && r != 9 && r != 10 && r != 11 && r != 14 && r != 15 implies #[trigger] d2.m.x[r]
        == c.m.x[r] by {
        assert(d2.m.x[r] == d.m.x[r]);
    }
    (j + j2, d2)
}

/// The caseless backreference template to group `g` at `q`
/// ([`refi_insns`]): with `b` and `e` its slots' words and `pos` the
/// position, on to the template's end at `pos` for an unset slot under
/// `unset`; else on at `pos + (e - b)` when `b <= e` is inside the window
/// and the span is there at `pos` up to the fold table ([`refi_text`]),
/// and to the backtrack routine when not. With the bail class it may go
/// to the bail exit instead (BT-ref-iU); when it does not, it read no
/// pair of its compare that [`refi_bails`] holds of ([`refi_rdf`]), and
/// the copy it took is below 0x80.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_refi(is: Seq<Insn>, c: Bm, mem: BMem, q: int, l: BtLay, g: int, unset: bool) -> (r: (nat, Bm))
    requires
        at_code(is, q, refi_insns(q, l, g, unset)),
        c.m.pc == q,
        regs_ok(c.m),
        place(q),
        place(q + refi_len(unset, l.bail)),
        place(l.back),
        mem.fold.len() == 256,
        l.bail ==> fold_apart(mem.fold),
        c.m.x[1] == mem.subj.len(),
        c.m.x[2] <= c.m.x[1],
        0 <= g,
        V0 + 2 * g + 1 < c.blk.len(),
        V0 + 2 * g + 1 < 0x1000,
        0 <= c.blk[V0 + 2 * g] < m64(),
        0 <= c.blk[V0 + 2 * g + 1] < m64(),
    ensures
        ({
            let b = c.blk[V0 + 2 * g];
            let e = c.blk[V0 + 2 * g + 1];
            let pos = c.m.x[2];
            let none = b == u64::MAX as int || e == u64::MAX as int;
            let bl = l.bail && r.1.m.pc == b3_pc();
            &&& r.0 >= 1
            &&& exec_b(is, c, mem, r.0) == Some(r.1)
            &&& kept_ref(r.1, c)
            &&& unset && none ==> r.1.m.pc == q + refi_len(unset, l.bail) && r.1.m.x[2] == pos
            &&& !(unset && none) && !bl && b <= e <= c.m.x[1] && refi_text(mem.subj, mem.fold, pos, b, e) ==> r.1.m.pc
                == q + refi_len(unset, l.bail) && r.1.m.x[2] == pos + (e - b)
            &&& !(unset && none) && !bl && !(b <= e <= c.m.x[1] && refi_text(mem.subj, mem.fold, pos, b, e)) ==> r.1.m.pc
                == l.back
            &&& !(unset && none) && l.bail && !bl && b <= e <= c.m.x[1] ==> refi_rdf(mem.fold, mem.subj, pos, b, e)
            &&& !(unset && none) && l.bail && !bl && b <= e <= c.m.x[1] && refi_text(mem.subj, mem.fold, pos, b, e)
                ==> ref_ascii(mem.subj, pos, e - b)
        }),
{
    let x = c.m.x;
    let sb = (V0 + 2 * g) as u32;
    let b = c.blk[V0 + 2 * g];
    let e = c.blk[V0 + 2 * g + 1];
    let pos = x[2];
    let u = if unset {
        4int
    } else {
        0int
    };
    let lp = q + 6 + u;
    let end = q + refi_len(unset, l.bail);
    let ld = seq![Insn::LdrBlk { t: 15, k: sb }, Insn::LdrBlk { t: 14, k: (sb + 1) as u32 }];
    let un = if unset {
        seq![
            Insn::AddImm { d: 11, n: 15, imm: 1 },
            cbx(q + 3, 11, false, end),
            Insn::AddImm { d: 11, n: 14, imm: 1 },
            cbx(q + 5, 11, false, end),
        ]
    } else {
        seq![]
    };
    let chk = seq![
        Insn::CmpReg { n: 14, m: 1 },
        bc(q + 3 + u, Cond::Hi, l.back),
        Insn::CmpReg { n: 15, m: 14 },
        bc(q + 5 + u, Cond::Hi, l.back),
    ];
    let lpi = refi_loop_insns(lp, l);
    assert(refi_insns(q, l, g, unset) == ld + un + chk + lpi);
    lemma_at_code_split(is, q, ld + un + chk, lpi);
    lemma_at_code_split(is, q, ld + un, chk);
    lemma_at_code_split(is, q, ld, un);
    assert(ld.len() == 2 && un.len() == u && chk.len() == 4);
    // The span's slots.
    lemma_at(is, q, ld, 0);
    lemma_at(is, q, ld, 1);
    assert(sb as int == V0 + 2 * g && (sb + 1) as u32 as int == V0 + 2 * g + 1);
    lemma_s_ldr(is, c, mem, 15, sb);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_ldr(is, c1, mem, 14, (sb + 1) as u32);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    assert(c2.m.x[15] == b && c2.m.x[14] == e && c2.m.pc == q + 2);
    // An unset slot, under `PCRE2_MATCH_UNSET_BACKREF`.
    let mut k: nat = 2;
    let mut ck = c2;
    if unset {
        lemma_at(is, q + 2, un, 0);
        lemma_at(is, q + 2, un, 1);
        lemma_at(is, q + 2, un, 2);
        lemma_at(is, q + 2, un, 3);
        lemma_wrap1(b);
        lemma_wrap1(e);
        lemma_s_addimm(is, c2, mem, 11, 15, 1);
        let c3 = exec_b(is, c2, mem, 1)->0;
        lemma_s_cbx(is, c3, mem, 11, false, end);
        let c4 = exec_b(is, c3, mem, 1)->0;
        lemma_then(is, c, c2, c3, mem, 2, 1);
        lemma_then(is, c, c3, c4, mem, 3, 1);
        if b == u64::MAX as int {
            return (4, c4);
        }
        lemma_s_addimm(is, c4, mem, 11, 14, 1);
        let c5 = exec_b(is, c4, mem, 1)->0;
        lemma_s_cbx(is, c5, mem, 11, false, end);
        let c6 = exec_b(is, c5, mem, 1)->0;
        lemma_then(is, c, c4, c5, mem, 4, 1);
        lemma_then(is, c, c5, c6, mem, 5, 1);
        if e == u64::MAX as int {
            return (6, c6);
        }
        k = 6;
        ck = c6;
    }
    assert(exec_b(is, c, mem, k) == Some(ck));
    assert(ck.m.pc == q + 2 + u && ck.m.x[15] == b && ck.m.x[14] == e && ck.m.x[2] == pos && ck.m.x[1] == x[1]);
    assert(kept_ref(ck, c));
    // The span inside the window.
    let a = q + 2 + u;
    lemma_at(is, a, chk, 0);
    lemma_at(is, a, chk, 1);
    lemma_at(is, a, chk, 2);
    lemma_at(is, a, chk, 3);
    lemma_s_cmpreg(is, ck, mem, 14, 1);
    let d1 = exec_b(is, ck, mem, 1)->0;
    lemma_s_bc(is, d1, mem, Cond::Hi, l.back);
    let d2 = exec_b(is, d1, mem, 1)->0;
    lemma_then(is, c, ck, d1, mem, k, 1);
    lemma_then(is, c, d1, d2, mem, k + 1, 1);
    if e > x[1] {
        return (k + 2, d2);
    }
    lemma_s_cmpreg(is, d2, mem, 15, 14);
    let d3 = exec_b(is, d2, mem, 1)->0;
    lemma_s_bc(is, d3, mem, Cond::Hi, l.back);
    let d4 = exec_b(is, d3, mem, 1)->0;
    lemma_then(is, c, d2, d3, mem, k + 2, 1);
    lemma_then(is, c, d3, d4, mem, k + 3, 1);
    if b > e {
        return (k + 4, d4);
    }
    // The unit loop.
    assert(d4.m.pc == lp && d4.m.x == ck.m.x);
    let (j, d) = lemma_refi_loop(is, d4, mem, lp, l, b, e, pos);
    lemma_then(is, c, d4, d, mem, k + 4, j);
    assert forall|r: int| 0 <= r < 32 && r != 2 && r != 9 && r != 10 && r != 11 && r != 14 && r != 15 implies #[trigger] d.m.x[r]
        == c.m.x[r] by {
        assert(d.m.x[r] == d4.m.x[r]);
        assert(d4.m.x[r] == ck.m.x[r]);
    }
    (k + 4 + j, d)
}

/// A 64-bit word plus one wraps to 0 exactly when it is `u64::MAX`.
pub(crate) proof fn lemma_wrap1(w: int)
    requires
        0 <= w < m64(),
    ensures
        ((w + 1) % m64() == 0) == (w == u64::MAX as int),
        w < u64::MAX as int ==> (w + 1) % m64() == w + 1,
{
    if w < u64::MAX as int {
        vstd::arithmetic::div_mod::lemma_small_mod((w + 1) as nat, m64() as nat);
    } else {
        vstd::arithmetic::div_mod::lemma_mod_self_0(m64());
    }
}

// ---- The step ----

/// With the span inside the window `s` and the fold table the tables
/// `t`'s lower-case map, the state model's caseless compare of the
/// group's text (`literal_i_spec` of `s[b..e]`) is the unit loop's
/// ([`refi_text`]).
pub(crate) proof fn lemma_refi_literal(t: Seq<u8>, fold: Seq<u8>, s: Seq<u8>, pos: int, b: int, e: int)
    requires
        0 <= b <= e <= s.len(),
        0 <= pos,
        fold.len() == 256,
        forall|u: int| 0 <= u < 256 ==> #[trigger] fold[u] == t[crate::tables::LCC_OFFSET + u],
    ensures
        literal_i_spec(t, s, pos, s.subrange(b, e)) == refi_text(s, fold, pos, b, e),
{
    reveal(literal_i_spec);
    let lit = s.subrange(b, e);
    assert forall|i: int| 0 <= i < e - b && pos + i < s.len() implies (lower_unit_spec(t, #[trigger] lit[i].spec_value())
        == lower_unit_spec(t, s[pos + i].spec_value())) == (fold[s[pos + i] as int] == fold[s[b + i] as int]) by {
        assert(lit[i] == s[b + i]);
        assert(lit[i].spec_value() == s[b + i] as u32);
        assert(s[pos + i].spec_value() == s[pos + i] as u32);
        assert(lower_unit_spec(t, s[b + i] as u32) == fold[s[b + i] as int] as u32);
        assert(lower_unit_spec(t, s[pos + i] as u32) == fold[s[pos + i] as int] as u32);
    }
    if refi_text(s, fold, pos, b, e) {
        assert forall|i: int| 0 <= i < lit.len() implies lower_unit_spec(t, #[trigger] lit[i].spec_value()) == lower_unit_spec(
            t,
            s[pos + i].spec_value(),
        ) by {
            assert(fold[s[pos + i] as int] == fold[s[b + i] as int]);
        }
    }
    if literal_i_spec(t, s, pos, lit) {
        assert forall|i: int| 0 <= i < e - b implies #[trigger] fold[s[pos + i] as int] == fold[s[b + i] as int] by {
            assert(lower_unit_spec(t, lit[i].spec_value()) == lower_unit_spec(t, s[pos + i].spec_value()));
        }
    }
}

/// What the loop read through the fold table ([`refi_rdf`]) is what the
/// state model's compare through the tables reads (`btutf::refi_rd`),
/// the table being the tables' lower-case map.
proof fn lemma_rdf_rd(t: Seq<u8>, fold: Seq<u8>, s: Seq<u8>, pos: int, b: int, e: int)
    requires
        fold.len() == 256,
        forall|u: int| 0 <= u < 256 ==> #[trigger] fold[u] == t[crate::tables::LCC_OFFSET + u],
        fold_apart(fold),
        refi_rdf(fold, s, pos, b, e),
    ensures
        refi_rd(t, s, s, pos, b, e),
    decreases e - b,
{
    if b < e && 0 <= pos < s.len() && 0 <= b < s.len() {
        assert(lower_unit_spec(t, s[pos] as u32) == fold[s[pos] as int] as u32);
        assert(lower_unit_spec(t, s[b] as u32) == fold[s[b] as int] as u32);
        // A subject unit at or above 0x80 against the group's below it:
        // the table keeps their folds apart (#1440).
        assert((fold[s[pos] as int] < 0x80) == (s[pos] < 0x80));
        assert((fold[s[b] as int] < 0x80) == (s[b] < 0x80));
        if fold[s[pos] as int] == fold[s[b] as int] {
            lemma_rdf_rd(t, fold, s, pos + 1, b + 1, e);
        }
    }
}

/// `btsim::body_insns` at a caseless backreference, alone, for
/// [`lemma_body_refi`]: with the recursion condition's and the `\R`'s
/// arms beside it (BT-cond-R, BT-R), unfolding the whole match there took
/// that lemma past its rlimit share.
proof fn lemma_body_eq_refi(p: Program<u8>, l: BtLay, k: int, q: int, g: int)
    requires
        p.insts@[k] matches Inst::Backref { group, caseless } && caseless && g == group,
    ensures
        body_insns(p, l, k, q) == refi_insns(q, l, g, unset_ok(p)),
{
}

/// A caseless backreference's body ([`refi_insns`]): to the next head at
/// `refi_end_c`'s position where the reference goes on, else to the
/// backtrack routine, one `vm_run_c` step either way; with the bail
/// class, possibly to the bail exit instead, and where it does not go
/// there, keeping the read set (BT-ref-iU): the pairs it compared are
/// those `btutf::refi_rd` admits (the group's unit below 0x80, the
/// subject's at or above it only against a group unit outside `K`, `k`,
/// `S` and `s` whose lower case differs) and the copy it took is below
/// 0x80 (`btutf::ref_reads`).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_refi(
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
        p.insts@[cfg.pc] matches Inst::Backref { group, caseless } && caseless && group <= p.captures,
        fold_ok(p, l) || super::btfoldu::foldu_lay(p, l),
        v.whole == v.s,
    ensures
        way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
{
    // BT-prop (#1792): the units' own tests are not needed here; beside
    // BT-cond-R's arms they took this lemma past its rlimit share.
    hide(super::btsim::unit_ok);
    hide(body_insns);
    // BT-napl: a backreference has none of `btnapl`'s templates or frames.
    hide(super::btnapl::own_n);
    hide(super::btnapl::closed_fr);
    hide(super::btnapl::napl_at);
    // BT-vlb: nor `btvlb`'s.
    hide(super::btvlb::retry_enc);
    hide(super::btvlb::own_v);
    hide(super::btvlb::vlb_at);
    hide(super::btvlb::vbody_insns);
    let k = cfg.pc;
    let q = c.m.pc;
    let inst = p.insts@[k];
    let g = match inst {
        Inst::Backref { group, .. } => group as int,
        _ => 0,
    };
    let unset = unset_ok(p);
    let x2 = c.m.x[2];
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    assert(falls(p, k));
    assert(k + 1 < p.insts@.len());
    lemma_charges(p, l, k + 1);
    lemma_body_eq_refi(p, l, k, q, g);
    assert(refi_insns(q, l, g, unset).len() == refi_len(unset, l.bail));
    assert(mem.fold == l.fold);
    // The slots' words.
    let jb = 2 * g;
    assert(l.nslots == 2 * (p.captures + 1));
    assert(0 <= jb && jb + 1 < l.nslots);
    assert(c.blk[V0 + jb] == enc_slot(cfg.slots[jb]));
    assert(c.blk[V0 + (jb + 1)] == enc_slot(cfg.slots[jb + 1]));
    assert(V0 + 2 * g + 1 == V0 + (jb + 1));
    let (j, d) = lemma_refi(is, c, mem, q, l, g, unset);
    // A compared pair `refi_bails` holds of: the bail exit (BT-ref-iU).
    if l.bail && d.m.pc == b3_pc() {
        super::btnative::lemma_heads_ge(is, p, l, k);
        return Way { j, e: d, nx: Nx::B3 };
    }
    // The rest, on a prover of its own (BT-mark part 2 headroom).
    lemma_body_refi_on(is, mem, p, l, v, c, cfg, st, f, g, unset, j, d)
}

/// [`lemma_body_refi`] past the template's run ([`lemma_refi`]'s
/// answer `d`, `j` steps on) when it did not bail: the state model's
/// step, the reads, and on at the next head or to the backtrack routine.
#[verifier::spinoff_prover]
proof fn lemma_body_refi_on(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
    g: int,
    unset: bool,
    j: nat,
    d: Bm,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        at_body(c, mem, p, l, v, cfg, st, f),
        p.insts@[cfg.pc] matches Inst::Backref { group, caseless } && caseless && group <= p.captures
            && g == group as int,
        fold_ok(p, l) || super::btfoldu::foldu_lay(p, l),
        v.whole == v.s,
        unset == unset_ok(p),
        !(l.bail && d.m.pc == b3_pc()),
        ({
            let q = c.m.pc;
            let b = c.blk[V0 + 2 * g];
            let e = c.blk[V0 + 2 * g + 1];
            let pos = c.m.x[2];
            let none = b == u64::MAX as int || e == u64::MAX as int;
            let bl = l.bail && d.m.pc == b3_pc();
            &&& j >= 1
            &&& exec_b(is, c, mem, j) == Some(d)
            &&& kept_ref(d, c)
            &&& unset && none ==> d.m.pc == q + refi_len(unset, l.bail) && d.m.x[2] == pos
            &&& !(unset && none) && !bl && b <= e <= c.m.x[1] && refi_text(mem.subj, mem.fold, pos, b, e) ==> d.m.pc
                == q + refi_len(unset, l.bail) && d.m.x[2] == pos + (e - b)
            &&& !(unset && none) && !bl && !(b <= e <= c.m.x[1] && refi_text(mem.subj, mem.fold, pos, b, e)) ==> d.m.pc
                == l.back
            &&& !(unset && none) && l.bail && !bl && b <= e <= c.m.x[1] ==> refi_rdf(mem.fold, mem.subj, pos, b, e)
            &&& !(unset && none) && l.bail && !bl && b <= e <= c.m.x[1] && refi_text(mem.subj, mem.fold, pos, b, e)
                ==> ref_ascii(mem.subj, pos, e - b)
        }),
    ensures
        way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
{
    hide(super::btsim::unit_ok);
    hide(body_insns);
    hide(super::btnapl::own_n);
    // BT-scs: the entry's stub's cases stay folded.
    hide(super::btsim::stub_len);
    hide(super::btnapl::closed_fr);
    hide(super::btnapl::napl_at);
    hide(super::btvlb::retry_enc);
    hide(super::btvlb::own_v);
    hide(super::btvlb::vlb_at);
    hide(super::btvlb::vbody_insns);
    // N-lb-0 (#2402): a backreference's step reads no non-atomic
    // lookaround (headroom).
    hide(crate::vm::spec_napl::look_n_at);
    let k = cfg.pc;
    let q = c.m.pc;
    let inst = p.insts@[k];
    let x2 = c.m.x[2];
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    assert(falls(p, k));
    assert(k + 1 < p.insts@.len());
    lemma_charges(p, l, k + 1);
    lemma_body_eq_refi(p, l, k, q, g);
    assert(mem.fold == l.fold);
    let jb = 2 * g;
    assert(l.nslots == 2 * (p.captures + 1));
    assert(0 <= jb && jb + 1 < l.nslots);
    assert(c.blk[V0 + jb] == enc_slot(cfg.slots[jb]));
    assert(c.blk[V0 + (jb + 1)] == enc_slot(cfg.slots[jb + 1]));
    assert(V0 + 2 * g + 1 == V0 + (jb + 1));
    let b = c.blk[V0 + 2 * g];
    let e = c.blk[V0 + 2 * g + 1];
    // The state model's step: `bt_code` is of a program outside UTF mode,
    // and under UCP its table is `btfoldu`'s (BT-ref-iu).
    assert(!p.utf);
    let f1 = (f - 1) as nat;
    assert(ref_next_c(p, v, cfg, inst) == Some(crate::vm::spec::ref_end_k(p, v, cfg, g, true)));
    crate::vm::spec_csm::lemma_run_csm_ref(p, l.ctx, v, mem.last, cfg, st, f1);
    lemma_ref_next_c(p, v, cfg, inst);
    super::btutf::lemma_reads_ref(p, v, cfg, st, f);
    assert(f1 + 1 == f);
    assert(cfg.pos == x2 && x2 <= v.s.len());
    super::btfoldu::lemma_refk_text(p, l, v, cfg, g);
    if let (Some(sb), Some(se)) = (cfg.slots[jb], cfg.slots[jb + 1]) {
        assert(ref_span_c(cfg.slots, g) == Some((sb, se)));
        assert(b == sb && e == se && b < u64::MAX as int && e < u64::MAX as int);
        if b <= e <= v.s.len() {
            if l.bail {
                lemma_rdf_rd(p.tables@, l.fold, v.s, x2, b, e);
            }
        }
        assert(l.bail ==> super::btutf::ref_reads(p, v, cfg, inst));
    } else {
        assert(ref_span_c(cfg.slots, g) is None);
        if !unset {
            assert(b == u64::MAX as int || e == u64::MAX as int);
            assert(!(b <= e <= c.m.x[1]));
        }
        assert(super::btutf::ref_reads(p, v, cfg, inst));
    }
    lemma_core_vars(c, d, mem, p, l, v, st);
    match crate::vm::spec::ref_end_k(p, v, cfg, g, true) {
        Some(e2) => {
            let n2 = moved(cfg, k + 1, e2);
            assert(d.m.pc == l.heads[k + 1] && d.m.x[2] == e2);
            // The copy's units: below 0x80, as the group's are and the
            // fold table keeps wide units apart from them.
            if l.bail && e2 > x2 {
                assert(ref_ascii(v.s, x2, e - b));
                assert(e2 == x2 + (e - b));
                assert forall|i: int| x2 <= i < e2 implies #[trigger] super::btutf::ascii_at(v.s, i) by {
                    assert(v.s[x2 + (i - x2)] < 0x80);
                }
            }
            assert(l.bail ==> super::btutf::ascii_span(v.s, x2, e2));
            lemma_moved_vars(c.blk, l, cfg, k + 1, e2);
            assert(d.m.x[8] == c.m.x[8]);
            assert(super::check::w32(d.m.x[8]) + pend(l, k + 1) <= f1);
            assert(at_head(d, mem, p, l, v, n2, st, f1));
            Way { j, e: d, nx: Nx::Head(n2, st, f1) }
        },
        None => {
            assert(d.m.pc == l.back);
            assert(at_back(d, mem, p, l, v, st, f1));
            Way { j, e: d, nx: Nx::Back(st, f1) }
        },
    }
}

} // verus!
