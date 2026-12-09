//! JS3' for the backtracking profile, the backreference template (BT3,
//! docs/jit.md section 3.10): a case-sensitive `Backref`
//! steps as the VM spec's state-model run does (`vm::spec::ref_next_c`,
//! VS-ref).
//!
//! - The template ([`lemma_ref`], `btsim::ref_insns`): the group's span
//!   from its slots; under `PCRE2_MATCH_UNSET_BACKREF` an unset slot
//!   (`u64::MAX`) goes on at once, and in a layout that narrows the view
//!   (BT-scs, #2097) one without the option backtracks there
//!   ([`lemma_ref_un`], `btsim::ref_u`); an end past the window
//!   backtracks, or in such a layout bails (`btsim::ref_x`), a start past
//!   the end backtracks, and so does a span longer than the rest of
//!   the window (`btsim::ref_fit_insns`), which cannot be there; then the
//!   unit loop ([`lemma_ref_loop`])
//!   compares the span with the window at the position, one unit a turn,
//!   to the template's end where the whole span is there
//!   ([`ref_text`]), else to the backtrack routine.
//! - The step ([`lemma_body_ref`]): with the window the whole subject
//!   (`btnative::rel_core`), or in such a layout any prefix of it
//!   (`btnative::prefix_of`), whose text the span inside the window is,
//!   that is `ref_end_c`'s answer: on at the position past the span, or
//!   backtracking; in such a layout, a set group's end past the window
//!   bails and the VM answers (JS8). A reference is one `vm_run_c` step,
//!   paid by its block's charge as a local item is.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btcond::{kept_cond, lemma_cgrp, slots_in};
#[cfg(verus_keep_ghost)]
use super::btenc::V0;
#[cfg(verus_keep_ghost)]
use super::btnative::{
    Nx, Way, at_back, at_body, at_head, lemma_body_code, lemma_charges, lemma_core_vars,
    lemma_moved_vars, pend, way_ok,
};
#[cfg(verus_keep_ghost)]
use super::btrep::{lemma_s_addreg, lemma_s_cbx};
#[cfg(verus_keep_ghost)]
use super::btrun::{
    enc_slot, lemma_at, lemma_s, lemma_s_add2, lemma_s_b, lemma_s_bc, lemma_s_cmp9, lemma_s_cmp21,
    lemma_s_cmpreg, lemma_s_ldr, lemma_s_unit, lemma_then, place, regs_ok, vars_enc,
};
#[cfg(verus_keep_ghost)]
use super::btsim::{
    BMem, Bm, BtLay, b3_pc, bail_pc, bc, body_insns, bt_code, cbx, cgrp_insns, exec_b, falls,
    ref_fit_insns, ref_groups, ref_insns, ref_len, ref_loop_insns, ref_u, ref_ut, ref_x,
    reflist_insns, reflist_len, reflist_ok, rlw, rsel_insns, rsel_len, unset_ok,
};
#[cfg(verus_keep_ghost)]
use super::check::{Cond, Insn, Mach, m64, w32};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
#[cfg(verus_keep_ghost)]
use crate::vm::prog::{Inst, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    AttemptView, ChoiceC, Config, group_set_c, lemma_ref_next_c, lemma_run_cs_ref, literal_spec,
    moved, ref_end_c, ref_first_c, ref_next_c, ref_span_c, vm_run_cs,
};

verus! {

// ---- Steps ----

/// `ldrb wT, [x0, xM]` inside the window: the unit there.
pub(crate) proof fn lemma_s_ldrb(is: Seq<Insn>, c: Bm, mem: BMem, t: u32, m: u32)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == (Insn::LdrbSubject { t, m }),
        0 <= c.m.x[m as int] < mem.subj.len(),
    ensures
        exec_b(is, c, mem, 1) == Some(
            Bm { m: Mach { x: c.m.x.update(t as int, mem.subj[c.m.x[m as int]] as int), pc: c.m.pc + 1, ..c.m }, ..c },
        ),
{
    lemma_s(is, c, mem, Insn::LdrbSubject { t, m });
    vstd::arithmetic::div_mod::lemma_small_mod(mem.subj[c.m.x[m as int]] as nat, 256nat);
}

/// `cmp w10, w11` of two units.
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

/// `add xD, xN, #imm`.
pub(crate) proof fn lemma_s_addimm(is: Seq<Insn>, c: Bm, mem: BMem, d: u32, n: u32, imm: u32)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == (Insn::AddImm { d, n, imm }),
    ensures
        exec_b(is, c, mem, 1) == Some(
            Bm {
                m: Mach { x: c.m.x.update(d as int, (c.m.x[n as int] + imm) % m64()), pc: c.m.pc + 1, ..c.m },
                ..c
            },
        ),
{
    lemma_s(is, c, mem, Insn::AddImm { d, n, imm });
    reveal(super::check::step_bt);
}

/// A 64-bit word plus one wraps to 0 exactly when it is `u64::MAX`.
proof fn lemma_wrap1(w: int)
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

// ---- The template ----

/// What a backreference's template writes: the position, x9 (the bail
/// check's unit), x10, x11, x14, x15 and the flags.
pub(crate) open spec fn kept_ref(d: Bm, c: Bm) -> bool {
    &&& regs_ok(d.m)
    &&& forall|r: int|
        0 <= r < 32 && r != 2 && r != 9 && r != 10 && r != 11 && r != 14 && r != 15 ==> #[trigger] d.m.x[r] == c.m.x[r]
    &&& d.blk == c.blk
    &&& d.fr == c.fr
}

/// The units `b..e` of `s` are there at `pos` too: what the unit loop
/// checks.
pub(crate) open spec fn ref_text(s: Seq<u8>, pos: int, b: int, e: int) -> bool {
    &&& pos + (e - b) <= s.len()
    &&& forall|i: int| 0 <= i < e - b ==> #[trigger] s[pos + i] == s[b + i]
}

/// The units of `s` from `pos` on, `k` of them, are below 0x80: what the
/// bail check reads of a copy (#835).
pub(crate) open spec fn ref_ascii(s: Seq<u8>, pos: int, k: int) -> bool {
    forall|i: int| 0 <= i < k ==> #[trigger] s[pos + i] < 0x80
}

/// One turn of the unit loop at `lp` ([`ref_loop_insns`]) from its head:
/// with the cursor at the end, to the template's end; out of the window,
/// or at a unit that differs, to the backtrack routine; with the bail
/// class, at a unit that matched at or above 0x80, to the bail exit; else
/// back at the head with the position and the cursor one on.
#[verifier::spinoff_prover]
proof fn lemma_ref_turn(is: Seq<Insn>, c: Bm, mem: BMem, lp: int, l: BtLay) -> (r: (nat, Bm))
    requires
        at_code(is, lp, ref_loop_insns(lp, l)),
        c.m.pc == lp,
        regs_ok(c.m),
        place(lp),
        place(lp + 13 + rlw(l.bail)),
        place(l.back),
        c.m.x[1] == mem.subj.len(),
        c.m.x[15] <= c.m.x[14] <= c.m.x[1],
        c.m.x[2] <= c.m.x[1],
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept_ref(r.1, c),
        // x1 is kept up to the landing, for BT-scs (#2097).
        super::btscs::x1_kept(is, c, mem, r.0),
        r.1.m.x[14] == c.m.x[14],
        c.m.x[15] == c.m.x[14] ==> r.1.m.pc == lp + 13 + rlw(l.bail) && r.1.m.x[2] == c.m.x[2],
        c.m.x[15] < c.m.x[14] && c.m.x[2] >= c.m.x[1] ==> r.1.m.pc == l.back,
        c.m.x[15] < c.m.x[14] && c.m.x[2] < c.m.x[1] && mem.subj[c.m.x[2]] != mem.subj[c.m.x[15]] ==> r.1.m.pc == l.back,
        c.m.x[15] < c.m.x[14] && c.m.x[2] < c.m.x[1] && mem.subj[c.m.x[2]] == mem.subj[c.m.x[15]] && l.bail
            && mem.subj[c.m.x[2]] >= 0x80 ==> r.1.m.pc == b3_pc(),
        c.m.x[15] < c.m.x[14] && c.m.x[2] < c.m.x[1] && mem.subj[c.m.x[2]] == mem.subj[c.m.x[15]] && !(l.bail
            && mem.subj[c.m.x[2]] >= 0x80) ==> r.1.m.pc == lp && r.1.m.x[2] == c.m.x[2] + 1 && r.1.m.x[15] == c.m.x[15] + 1,
{
    let t = ref_loop_insns(lp, l);
    let w = rlw(l.bail);
    let x = c.m.x;
    lemma_at(is, lp, t, 0);
    lemma_at(is, lp, t, 1);
    lemma_s_cmpreg(is, c, mem, 15, 14);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_bc(is, c1, mem, Cond::Hs, lp + 13 + w);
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
    lemma_at(is, lp, t, 6);
    lemma_at(is, lp, t, 7);
    lemma_at(is, lp, t, 8);
    lemma_at(is, lp, t, 9);
    lemma_s_ldrb(is, c6, mem, 10, 2);
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_s_ldrb(is, c7, mem, 11, 15);
    let c8 = exec_b(is, c7, mem, 1)->0;
    assert(c8.m.x[10] == mem.subj[x[2]] as int && c8.m.x[11] == mem.subj[x[15]] as int);
    lemma_s_cmpw(is, c8, mem);
    let c9 = exec_b(is, c8, mem, 1)->0;
    lemma_s_bc(is, c9, mem, Cond::Ne, l.back);
    let c10 = exec_b(is, c9, mem, 1)->0;
    lemma_then(is, c, c6, c7, mem, 6, 1);
    lemma_then(is, c, c7, c8, mem, 7, 1);
    lemma_then(is, c, c8, c9, mem, 8, 1);
    lemma_then(is, c, c9, c10, mem, 9, 1);
    if mem.subj[x[2]] != mem.subj[x[15]] {
        return (10, c10);
    }
    // The bail check on the unit that matched (#835).
    let mut k: nat = 10;
    let mut ck = c10;
    if l.bail {
        lemma_at(is, lp, t, 10);
        lemma_at(is, lp, t, 11);
        lemma_at(is, lp, t, 12);
        lemma_s_unit(is, c10, mem);
        let d1 = exec_b(is, c10, mem, 1)->0;
        lemma_s_cmp9(is, d1, mem, 0x80);
        let d2 = exec_b(is, d1, mem, 1)->0;
        lemma_s_bc(is, d2, mem, Cond::Hs, b3_pc());
        let d3 = exec_b(is, d2, mem, 1)->0;
        lemma_then(is, c, c10, d1, mem, 10, 1);
        lemma_then(is, c, d1, d2, mem, 11, 1);
        lemma_then(is, c, d2, d3, mem, 12, 1);
        if mem.subj[x[2]] >= 0x80 {
            return (13, d3);
        }
        k = 13;
        ck = d3;
    }
    assert(exec_b(is, c, mem, k) == Some(ck));
    assert(ck.m.pc == lp + 10 + w && ck.m.x[2] == x[2] && ck.m.x[15] == x[15] && ck.m.x[14] == x[14]);
    assert(kept_ref(ck, c));
    lemma_at(is, lp, t, 10 + w);
    lemma_at(is, lp, t, 11 + w);
    lemma_at(is, lp, t, 12 + w);
    lemma_s_add2(is, ck, mem);
    let c11 = exec_b(is, ck, mem, 1)->0;
    lemma_s_addimm(is, c11, mem, 15, 15, 1);
    let c12 = exec_b(is, c11, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod((x[15] + 1) as nat, m64() as nat);
    lemma_s_b(is, c12, mem, lp);
    let c13 = exec_b(is, c12, mem, 1)->0;
    lemma_then(is, c, ck, c11, mem, k, 1);
    lemma_then(is, c, c11, c12, mem, k + 1, 1);
    lemma_then(is, c, c12, c13, mem, k + 2, 1);
    (k + 3, c13)
}

/// The unit loop at `lp` from its head, with the cursor `x15` in the span
/// `b..e` (its end in x14) and the position as far past `pos` as the
/// cursor is past `b`, every unit so far the same (and, with the bail
/// class, below 0x80): with the bail class, to the bail exit only; else
/// to the template's end at `pos + (e - b)` when the whole span is there
/// at `pos` ([`ref_text`]), its units below 0x80 with the bail class
/// ([`ref_ascii`]), and to the backtrack routine when it is not there.
proof fn lemma_ref_loop(is: Seq<Insn>, c: Bm, mem: BMem, lp: int, l: BtLay, b: int, e: int, pos: int) -> (r: (nat, Bm))
    requires
        at_code(is, lp, ref_loop_insns(lp, l)),
        c.m.pc == lp,
        regs_ok(c.m),
        place(lp),
        place(lp + 13 + rlw(l.bail)),
        place(l.back),
        c.m.x[1] == mem.subj.len(),
        0 <= b <= c.m.x[15] <= e <= c.m.x[1],
        c.m.x[14] == e,
        0 <= pos,
        c.m.x[2] == pos + (c.m.x[15] - b),
        c.m.x[2] <= c.m.x[1],
        forall|i: int| 0 <= i < c.m.x[15] - b ==> #[trigger] mem.subj[pos + i] == mem.subj[b + i],
        l.bail ==> ref_ascii(mem.subj, pos, c.m.x[15] - b),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept_ref(r.1, c),
        // x1 is kept up to the landing, for BT-scs (#2097).
        super::btscs::x1_kept(is, c, mem, r.0),
        !(l.bail && r.1.m.pc == b3_pc()) && ref_text(mem.subj, pos, b, e) ==> r.1.m.pc == lp + 13 + rlw(l.bail) && r.1.m.x[2] == pos + (e - b),
        !(l.bail && r.1.m.pc == b3_pc()) && !ref_text(mem.subj, pos, b, e) ==> r.1.m.pc == l.back,
        l.bail && r.1.m.pc != b3_pc() && ref_text(mem.subj, pos, b, e) ==> ref_ascii(mem.subj, pos, e - b),
    decreases e - c.m.x[15],
{
    let x = c.m.x;
    let (j, d) = lemma_ref_turn(is, c, mem, lp, l);
    if x[15] == e {
        return (j, d);
    }
    let i0 = x[15] - b;
    if x[2] >= x[1] {
        return (j, d);
    }
    if mem.subj[x[2]] != mem.subj[x[15]] {
        assert(mem.subj[pos + i0] != mem.subj[b + i0]);
        return (j, d);
    }
    if l.bail && mem.subj[x[2]] >= 0x80 {
        return (j, d);
    }
    assert forall|i: int| 0 <= i < d.m.x[15] - b implies #[trigger] mem.subj[pos + i] == mem.subj[b + i] by {
        if i == i0 {
            assert(pos + i == x[2] && b + i == x[15]);
        }
    }
    assert(l.bail ==> ref_ascii(mem.subj, pos, d.m.x[15] - b)) by {
        if l.bail {
            assert forall|i: int| 0 <= i < d.m.x[15] - b implies #[trigger] mem.subj[pos + i] < 0x80 by {
                if i == i0 {
                    assert(pos + i == x[2]);
                }
            }
        }
    }
    let (j2, d2) = lemma_ref_loop(is, d, mem, lp, l, b, e, pos);
    lemma_then(is, c, d, d2, mem, j, j2);
    super::btscs::lemma_x1_then(is, c, d, mem, j, j2);
    assert forall|r: int| 0 <= r < 32 && r != 2 && r != 9 && r != 10 && r != 11 && r != 14 && r != 15 implies #[trigger] d2.m.x[r]
        == c.m.x[r] by {
        assert(d2.m.x[r] == d.m.x[r]);
    }
    (j + j2, d2)
}

/// The backreference template to group `g` at `q` ([`ref_insns`]): with
/// `b` and `e` its slots' words and `pos` the position, on to the
/// template's end at `pos` for an unset slot under `unset`; else on at
/// `pos + (e - b)` when `b <= e` is inside the window and the span is there
/// at `pos` ([`ref_text`]), and to the backtrack routine when not: at once
/// when the span is longer than the rest of the window. The two loads,
/// then [`lemma_ref_from`].
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_ref(is: Seq<Insn>, c: Bm, mem: BMem, q: int, l: BtLay, g: int, unset: bool) -> (r: (nat, Bm))
    requires
        at_code(is, q, ref_insns(q, l, g, unset)),
        c.m.pc == q,
        regs_ok(c.m),
        place(q),
        place(q + ref_len(ref_u(l, unset), l.bail)),
        place(l.back),
        c.m.x[1] == mem.subj.len(),
        c.m.x[1] < 0x8000_0000_0000_0000,
        c.m.x[2] <= c.m.x[1],
        0 <= g,
        V0 + 2 * g + 1 < c.blk.len(),
        V0 + 2 * g + 1 < 0x1000,
        0 <= c.blk[V0 + 2 * g] < m64(),
        0 <= c.blk[V0 + 2 * g + 1] < m64(),
    ensures
        // x1 is kept up to the landing, for BT-scs (#2097).
        super::btscs::x1_kept(is, c, mem, r.0),
        ({
            let b = c.blk[V0 + 2 * g];
            let e = c.blk[V0 + 2 * g + 1];
            let pos = c.m.x[2];
            let none = b == u64::MAX as int || e == u64::MAX as int;
            let bl = l.bail && r.1.m.pc == b3_pc();
            &&& r.0 >= 1
            &&& exec_b(is, c, mem, r.0) == Some(r.1)
            &&& kept_ref(r.1, c)
            &&& unset && none ==> r.1.m.pc == q + ref_len(ref_u(l, unset), l.bail) && r.1.m.x[2] == pos
            &&& !(unset && none) && !bl && b <= e <= c.m.x[1] && ref_text(mem.subj, pos, b, e) ==> r.1.m.pc == q + ref_len(
                ref_u(l, unset),
                l.bail,
            ) && r.1.m.x[2] == pos + (e - b)
            &&& !(unset && none) && !bl && !(b <= e <= c.m.x[1] && ref_text(mem.subj, pos, b, e)) && !(l.scs && !none && e > c.m.x[1]) ==> r.1.m.pc == l.back
            &&& !(unset && none) && b <= e <= c.m.x[1] && pos + (e - b) > c.m.x[1] ==> r.0 <= 14 && r.1.m.pc == l.back
            // In a layout that narrows the view, a set group's end past
            // the window bails (`btsim::ref_x`, #2097); an unset one
            // backtracks there (`btsim::ref_u`).
            &&& !none && l.scs && e > c.m.x[1] ==> r.1.m.pc == bail_pc()
            &&& !(unset && none) && l.bail && r.1.m.pc != b3_pc() && b <= e <= c.m.x[1] && ref_text(mem.subj, pos, b, e) ==> ref_ascii(
                mem.subj,
                pos,
                e - b,
            )
        }),
{
    let sb = (V0 + 2 * g) as u32;
    let ld = seq![Insn::LdrBlk { t: 15, k: sb }, Insn::LdrBlk { t: 14, k: (sb + 1) as u32 }];
    let rest = ref_insns(q, l, g, unset).subrange(2, ref_insns(q, l, g, unset).len() as int);
    assert(ref_insns(q, l, g, unset) =~= ld + rest);
    lemma_at_code_split(is, q, ld, rest);
    lemma_at(is, q, ld, 0);
    lemma_at(is, q, ld, 1);
    assert(sb as int == V0 + 2 * g && (sb + 1) as u32 as int == V0 + 2 * g + 1);
    lemma_s_ldr(is, c, mem, 15, sb);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_ldr(is, c1, mem, 14, (sb + 1) as u32);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    assert(c2.m.x[15] == c.blk[V0 + 2 * g] && c2.m.x[14] == c.blk[V0 + 2 * g + 1] && c2.m.pc == q + 2);
    let (j, d) = lemma_ref_from(is, c2, mem, q, l, g, unset);
    lemma_then(is, c, c2, d, mem, 2, j);
    super::btscs::lemma_x1_then(is, c, c2, mem, 2, j);
    assert forall|r: int| 0 <= r < 32 && r != 2 && r != 9 && r != 10 && r != 11 && r != 14 && r != 15 implies #[trigger] d.m.x[r]
        == c.m.x[r] by {
        assert(d.m.x[r] == c2.m.x[r]);
    }
    (2 + j, d)
}

/// The slots' unset tests at `a` ([`ref_insns`] under [`ref_u`]), with
/// `b` and `e` in x15 and x14: an unset slot (`u64::MAX`) to `t`, else on
/// at `a + 4`, x11 alone written. On a prover of its own, so that
/// [`lemma_ref_from`] does not carry its steps (#2097).
#[verifier::spinoff_prover]
proof fn lemma_ref_un(is: Seq<Insn>, c: Bm, mem: BMem, a: int, t: int) -> (r: (nat, Bm))
    requires
        at_code(
            is,
            a,
            seq![
                Insn::AddImm { d: 11, n: 15, imm: 1 },
                cbx(a + 1, 11, false, t),
                Insn::AddImm { d: 11, n: 14, imm: 1 },
                cbx(a + 3, 11, false, t),
            ],
        ),
        c.m.pc == a,
        regs_ok(c.m),
        place(a + 1),
        place(a + 3),
        place(t),
    ensures
        ({
            let b = c.m.x[15];
            let e = c.m.x[14];
            &&& 1 <= r.0 <= 4
            &&& exec_b(is, c, mem, r.0) == Some(r.1)
            &&& super::btscs::x1_kept(is, c, mem, r.0)
            &&& kept_ref(r.1, c)
            &&& r.1.m.x[15] == b && r.1.m.x[14] == e && r.1.m.x[2] == c.m.x[2]
            &&& (b == u64::MAX as int || e == u64::MAX as int) ==> r.1.m.pc == t
            &&& !(b == u64::MAX as int || e == u64::MAX as int) ==> r.0 == 4 && r.1.m.pc == a + 4
        }),
{
    let un = seq![
        Insn::AddImm { d: 11, n: 15, imm: 1 },
        cbx(a + 1, 11, false, t),
        Insn::AddImm { d: 11, n: 14, imm: 1 },
        cbx(a + 3, 11, false, t),
    ];
    let b = c.m.x[15];
    let e = c.m.x[14];
    lemma_at(is, a, un, 0);
    lemma_at(is, a, un, 1);
    lemma_at(is, a, un, 2);
    lemma_at(is, a, un, 3);
    lemma_wrap1(b);
    lemma_wrap1(e);
    lemma_s_addimm(is, c, mem, 11, 15, 1);
    let c3 = exec_b(is, c, mem, 1)->0;
    lemma_s_cbx(is, c3, mem, 11, false, t);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 1, 1);
    if b == u64::MAX as int {
        return (2, c4);
    }
    lemma_s_addimm(is, c4, mem, 11, 14, 1);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_s_cbx(is, c5, mem, 11, false, t);
    let c6 = exec_b(is, c5, mem, 1)->0;
    lemma_then(is, c, c4, c5, mem, 2, 1);
    lemma_then(is, c, c5, c6, mem, 3, 1);
    (4, c6)
}

/// The backreference template at `q` ([`ref_insns`]) past its two loads,
/// at `q + 2`, with `b` and `e` in x15 and x14: what [`lemma_ref`] says
/// of them. A duplicate-name reference's set group comes in here
/// (BT-reflist, `btsim::reflist_insns`).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_ref_from(is: Seq<Insn>, c: Bm, mem: BMem, q: int, l: BtLay, g: int, unset: bool) -> (r: (nat, Bm))
    requires
        at_code(is, q, ref_insns(q, l, g, unset)),
        c.m.pc == q + 2,
        regs_ok(c.m),
        place(q),
        place(q + ref_len(ref_u(l, unset), l.bail)),
        place(l.back),
        c.m.x[1] == mem.subj.len(),
        c.m.x[1] < 0x8000_0000_0000_0000,
        c.m.x[2] <= c.m.x[1],
    ensures
        // x1 is kept up to the landing, for BT-scs (#2097).
        super::btscs::x1_kept(is, c, mem, r.0),
        ({
            let b = c.m.x[15];
            let e = c.m.x[14];
            let pos = c.m.x[2];
            let none = b == u64::MAX as int || e == u64::MAX as int;
            let bl = l.bail && r.1.m.pc == b3_pc();
            &&& r.0 >= 1
            &&& exec_b(is, c, mem, r.0) == Some(r.1)
            &&& kept_ref(r.1, c)
            &&& unset && none ==> r.1.m.pc == q + ref_len(ref_u(l, unset), l.bail) && r.1.m.x[2] == pos
            &&& !(unset && none) && !bl && b <= e <= c.m.x[1] && ref_text(mem.subj, pos, b, e) ==> r.1.m.pc == q + ref_len(
                ref_u(l, unset),
                l.bail,
            ) && r.1.m.x[2] == pos + (e - b)
            &&& !(unset && none) && !bl && !(b <= e <= c.m.x[1] && ref_text(mem.subj, pos, b, e)) && !(l.scs && !none && e > c.m.x[1]) ==> r.1.m.pc == l.back
            &&& !(unset && none) && b <= e <= c.m.x[1] && pos + (e - b) > c.m.x[1] ==> r.0 <= 12 && r.1.m.pc == l.back
            // In a layout that narrows the view, a set group's end past
            // the window bails (`btsim::ref_x`, #2097); an unset one
            // backtracks there (`btsim::ref_u`).
            &&& !none && l.scs && e > c.m.x[1] ==> r.1.m.pc == bail_pc()
            &&& !(unset && none) && l.bail && r.1.m.pc != b3_pc() && b <= e <= c.m.x[1] && ref_text(mem.subj, pos, b, e) ==> ref_ascii(
                mem.subj,
                pos,
                e - b,
            )
        }),
{
    let x = c.m.x;
    let sb = (V0 + 2 * g) as u32;
    let b = x[15];
    let e = x[14];
    let pos = x[2];
    let uu = ref_u(l, unset);
    let u = if uu {
        4int
    } else {
        0int
    };
    let lp = q + 10 + u;
    let end = q + ref_len(uu, l.bail);
    let ut = ref_ut(q, l, unset);
    let ld = seq![Insn::LdrBlk { t: 15, k: sb }, Insn::LdrBlk { t: 14, k: (sb + 1) as u32 }];
    let un = if uu {
        seq![
            Insn::AddImm { d: 11, n: 15, imm: 1 },
            cbx(q + 3, 11, false, ut),
            Insn::AddImm { d: 11, n: 14, imm: 1 },
            cbx(q + 5, 11, false, ut),
        ]
    } else {
        seq![]
    };
    let chk = seq![
        Insn::CmpReg { n: 14, m: 1 },
        bc(q + 3 + u, Cond::Hi, ref_x(l)),
        Insn::CmpReg { n: 15, m: 14 },
        bc(q + 5 + u, Cond::Hi, l.back),
    ];
    let a = q + 6 + u;
    let fit = ref_fit_insns(a, l);
    let lpi = ref_loop_insns(lp, l);
    assert(ref_insns(q, l, g, unset) == ld + un + chk + fit + lpi);
    lemma_at_code_split(is, q, ld + un + chk + fit, lpi);
    lemma_at_code_split(is, q, ld + un + chk, fit);
    lemma_at_code_split(is, q, ld + un, chk);
    lemma_at_code_split(is, q, ld, un);
    assert(ld.len() == 2 && un.len() == u && chk.len() == 4);
    // An unset slot, under `PCRE2_MATCH_UNSET_BACKREF` (on) or in a
    // layout that narrows the view (backtrack, #2097).
    let mut k: nat = 0;
    let mut ck = c;
    if uu {
        let (k1, c1) = lemma_ref_un(is, c, mem, q + 2, ut);
        if b == u64::MAX as int || e == u64::MAX as int {
            return (k1, c1);
        }
        k = k1;
        ck = c1;
    }
    assert(exec_b(is, c, mem, k) == Some(ck));
    assert(ck.m.pc == q + 2 + u && ck.m.x[15] == b && ck.m.x[14] == e && ck.m.x[2] == pos && ck.m.x[1] == x[1]);
    assert(kept_ref(ck, c));
    // The span inside the window.
    let s = q + 2 + u;
    lemma_at(is, s, chk, 0);
    lemma_at(is, s, chk, 1);
    lemma_at(is, s, chk, 2);
    lemma_at(is, s, chk, 3);
    lemma_s_cmpreg(is, ck, mem, 14, 1);
    let d1 = exec_b(is, ck, mem, 1)->0;
    lemma_s_bc(is, d1, mem, Cond::Hi, ref_x(l));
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
    // A span longer than the rest of the window, compared as sums: neither
    // wraps, the window being shorter than 2^63.
    assert(d4.m.pc == a && d4.m.x == ck.m.x);
    lemma_at(is, a, fit, 0);
    lemma_at(is, a, fit, 1);
    lemma_at(is, a, fit, 2);
    lemma_at(is, a, fit, 3);
    lemma_s_addreg(is, d4, mem, 11, 14, 2);
    let e1 = exec_b(is, d4, mem, 1)->0;
    lemma_s_addreg(is, e1, mem, 10, 1, 15);
    let e2 = exec_b(is, e1, mem, 1)->0;
    assert(e2.m.x[11] == e + pos && e2.m.x[10] == x[1] + b);
    lemma_s_cmpreg(is, e2, mem, 11, 10);
    let e3 = exec_b(is, e2, mem, 1)->0;
    lemma_s_bc(is, e3, mem, Cond::Hi, l.back);
    let e4 = exec_b(is, e3, mem, 1)->0;
    lemma_then(is, c, d4, e1, mem, k + 4, 1);
    lemma_then(is, c, e1, e2, mem, k + 5, 1);
    lemma_then(is, c, e2, e3, mem, k + 6, 1);
    lemma_then(is, c, e3, e4, mem, k + 7, 1);
    assert(regs_ok(e4.m)) by {
        assert forall|r: int| 0 <= r < 32 implies 0 <= #[trigger] e4.m.x[r] < m64() by {
            assert(0 <= ck.m.x[r] < m64());
        }
    }
    assert forall|r: int| 0 <= r < 32 && r != 2 && r != 9 && r != 10 && r != 11 && r != 14 && r != 15 implies #[trigger] e4.m.x[r]
        == c.m.x[r] by {
        assert(e4.m.x[r] == ck.m.x[r]);
    }
    if e + pos > x[1] + b {
        assert(!ref_text(mem.subj, pos, b, e));
        return (k + 8, e4);
    }
    // The unit loop.
    assert(e4.m.pc == lp && e4.m.x[15] == b && e4.m.x[14] == e && e4.m.x[2] == pos && e4.m.x[1] == x[1]);
    let (j, d) = lemma_ref_loop(is, e4, mem, lp, l, b, e, pos);
    lemma_then(is, c, e4, d, mem, k + 8, j);
    super::btscs::lemma_x1_then(is, c, e4, mem, k + 8, j);
    assert forall|r: int| 0 <= r < 32 && r != 2 && r != 9 && r != 10 && r != 11 && r != 14 && r != 15 implies #[trigger] d.m.x[r]
        == c.m.x[r] by {
        assert(d.m.x[r] == e4.m.x[r]);
    }
    (k + 8 + j, d)
}

// ---- The step ----

/// With the span inside the window `s`, the state model's compare of the
/// group's text (`literal_spec` of `s[b..e]`) is the unit loop's
/// ([`ref_text`]).
proof fn lemma_ref_literal(s: Seq<u8>, pos: int, b: int, e: int)
    requires
        0 <= b <= e <= s.len(),
        0 <= pos,
    ensures
        literal_spec(s, pos, s.subrange(b, e)) == ref_text(s, pos, b, e),
{
    reveal(literal_spec);
    let lit = s.subrange(b, e);
    if ref_text(s, pos, b, e) {
        assert(s.subrange(pos, pos + lit.len()) =~= lit) by {
            assert forall|i: int| 0 <= i < lit.len() implies s.subrange(pos, pos + lit.len())[i] == lit[i] by {
                assert(s[pos + i] == s[b + i]);
            }
        }
    }
    if literal_spec(s, pos, lit) {
        assert forall|i: int| 0 <= i < e - b implies #[trigger] s[pos + i] == s[b + i] by {
            assert(s.subrange(pos, pos + lit.len())[i] == lit[i]);
        }
    }
}

/// `btsim::body_insns`' arm for a case-sensitive `Backref`, on its own
/// (VS-wany, #1971: headroom only, so that [`lemma_body_ref`] does not
/// carry `body_insns`' whole match).
proof fn lemma_ref_body(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] matches Inst::Backref { caseless, .. } && !caseless,
    ensures
        body_insns(p, l, k, q) == ref_insns(q, l, p.insts@[k]->Backref_group as int, unset_ok(p)),
{
}

/// A case-sensitive backreference's body ([`ref_insns`]): to the next
/// head at `ref_end_c`'s position where the reference goes on, else to
/// the backtrack routine, one `vm_run_c` step either way.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_ref(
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
        p.insts@[cfg.pc] matches Inst::Backref { group, caseless } && !caseless && group <= p.captures,
        // A layout that narrows the view runs it at any view, a prefix of
        // the whole subject (`btnative::rel_core`, #2097).
        !l.scs ==> v.whole == v.s,
        l.scs ==> super::btnative::prefix_of(v.s, v.whole),
    ensures
        way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
        super::btscs::x1_kept(is, c, mem, w.j),
{
    // VS-wany: headroom only; the body's arm through `lemma_ref_body`.
    hide(body_insns);
    // BT-link S2: headroom only; `rel_core`'s recursion flag is carried,
    // not read.
    hide(crate::vm::spec::no_recurse);
    // BT-link S3: headroom only; the recursion's templates are not read,
    // and the next head's state comes from `lemma_ref_head`.
    hide(super::btrecurse::rec_insns);
    // BT-skipname: headroom only; no `(*SKIP:NAME)` frame is read here.
    hide(crate::vm::spec::skip_named);
    let k = cfg.pc;
    let q = c.m.pc;
    let inst = p.insts@[k];
    // VS-nlw: headroom only; the group by its field, not a match.
    let g = inst->Backref_group as int;
    let unset = unset_ok(p);
    lemma_body_code(is, p, l, k);
    assert(falls(p, k));
    assert(k + 1 < p.insts@.len());
    lemma_ref_body(p, l, k, q);
    assert(body_insns(p, l, k, q) == ref_insns(q, l, g, unset));
    assert(ref_insns(q, l, g, unset).len() == ref_len(ref_u(l, unset), l.bail));
    lemma_ref_way(is, mem, p, l, v, c, cfg, st, f)
}

/// [`lemma_body_ref`] past its code (#2231: headroom, the run on a
/// prover of its own): the template's run from the body's words.
#[verifier::spinoff_prover]
proof fn lemma_ref_way(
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
        p.insts@[cfg.pc] matches Inst::Backref { group, caseless } && !caseless && group <= p.captures,
        !l.scs ==> v.whole == v.s,
        l.scs ==> super::btnative::prefix_of(v.s, v.whole),
        cfg.pc + 1 < p.insts@.len(),
        ({
            let q = c.m.pc;
            let r = ref_insns(q, l, p.insts@[cfg.pc]->Backref_group as int, unset_ok(p));
            &&& at_code(is, q, r)
            &&& r.len() == ref_len(ref_u(l, unset_ok(p)), l.bail)
            &&& q + r.len() <= is.len()
            &&& l.heads[cfg.pc + 1] == q + r.len()
        }),
    ensures
        way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
        super::btscs::x1_kept(is, c, mem, w.j),
{
    hide(crate::vm::spec::no_recurse);
    let k = cfg.pc;
    let q = c.m.pc;
    let inst = p.insts@[k];
    let g = inst->Backref_group as int;
    let unset = unset_ok(p);
    let x2 = c.m.x[2];
    lemma_charges(p, l, k);
    lemma_charges(p, l, k + 1);
    // The slots' words.
    let jb = 2 * g;
    assert(l.nslots == 2 * (p.captures + 1));
    assert(0 <= jb && jb + 1 < l.nslots);
    assert(c.blk[V0 + jb] == enc_slot(cfg.slots[jb]));
    assert(c.blk[V0 + (jb + 1)] == enc_slot(cfg.slots[jb + 1]));
    assert(V0 + 2 * g + 1 == V0 + (jb + 1));
    let (j, d) = lemma_ref(is, c, mem, q, l, g, unset);
    let b = c.blk[V0 + 2 * g];
    let e = c.blk[V0 + 2 * g + 1];
    // A unit of the copy at or above 0x80: the bail exit (#835).
    if l.bail && d.m.pc == b3_pc() {
        super::btnative::lemma_heads_ge(is, p, l, k);
        return Way { j, e: d, nx: Nx::B3 };
    }
    // A set group's end past the cut bails (#2097): only at a scanned
    // group's view, where the group's text may lie past the window; at
    // any other view the window holds the whole span. An unset group
    // goes on to the state model's step, which fails it.
    if l.scs && !(b == u64::MAX as int || e == u64::MAX as int) && e > c.m.x[1] {
        assert(d.m.pc == bail_pc());
        return Way { j, e: d, nx: Nx::Bail };
    }
    // The state model's step.
    let f1 = (f - 1) as nat;
    assert(ref_next_c(p, v, cfg, inst) == Some(ref_end_c(p, v, cfg, g)));
    crate::vm::spec_csm::lemma_run_csm_ref(p, l.ctx, v, mem.last, cfg, st, f1);
    lemma_ref_next_c(p, v, cfg, inst);
    super::btutf::lemma_reads_ref(p, v, cfg, st, f);
    assert(f1 + 1 == f);
    if let (Some(sb), Some(se)) = (cfg.slots[jb], cfg.slots[jb + 1]) {
        assert(ref_span_c(cfg.slots, g) == Some((sb, se)));
        assert(b == sb && e == se && b < u64::MAX as int && e < u64::MAX as int);
        if b <= e <= v.s.len() {
            if l.scs {
                reveal(super::btnative::prefix_of);
                assert(v.whole.subrange(b, e) =~= v.s.subrange(b, e));
            }
            lemma_ref_literal(v.s, x2, b, e);
        }
    } else {
        assert(ref_span_c(cfg.slots, g) is None);
        if !unset {
            assert(b == u64::MAX as int || e == u64::MAX as int);
            assert(!(b <= e <= c.m.x[1]));
        }
    }
    lemma_core_vars(c, d, mem, p, l, v, st);
    match ref_end_c(p, v, cfg, g) {
        Some(e2) => {
            let n2 = moved(cfg, k + 1, e2);
            assert(d.m.pc == l.heads[k + 1] && d.m.x[2] == e2);
            // The copy's units, which the bail check read below 0x80.
            if l.bail && e2 > x2 {
                assert(ref_ascii(v.s, x2, e - b));
                assert(e2 == x2 + (e - b));
                assert forall|i: int| x2 <= i < e2 implies #[trigger] super::btutf::ascii_at(v.s, i) by {
                    assert(v.s[x2 + (i - x2)] < 0x80);
                }
            }
            assert(l.bail ==> super::btutf::ascii_span(v.s, x2, e2));
            assert(d.m.x[8] == c.m.x[8]);
            assert(w32(d.m.x[8]) + pend(l, k + 1) <= f1);
            lemma_ref_head(c, d, mem, p, l, v, cfg, st, f1, e2);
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

/// [`lemma_body_ref`]'s next head (BT-link S3: on a prover of its own,
/// for headroom): the reference's end at the next instruction's head.
#[verifier::spinoff_prover]
proof fn lemma_ref_head(
    c: Bm,
    d: Bm,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    cfg: Config,
    st: Seq<ChoiceC>,
    f1: nat,
    e2: int,
)
    requires
        super::btnative::rel_core(d, mem, p, l, v, st),
        vars_enc(c.blk, l, cfg),
        d.blk == c.blk,
        0 <= cfg.pc && cfg.pc + 1 < p.insts@.len(),
        d.m.pc == l.heads[cfg.pc + 1],
        d.m.x[2] == e2,
        0 <= e2 <= v.s.len(),
        w32(d.m.x[8]) + pend(l, cfg.pc + 1) <= f1,
    ensures
        at_head(d, mem, p, l, v, moved(cfg, cfg.pc + 1, e2), st, f1),
{
    lemma_moved_vars(c.blk, l, cfg, cfg.pc + 1, e2);
}

// ---- Duplicate-name references (BT-reflist) ----

/// [`rsel_insns`] is six words a group but the last.
pub(crate) proof fn lemma_rsel_len(a: int, gs: Seq<u32>, i: int, yes: int)
    requires
        0 <= i <= gs.len() - 1,
    ensures
        rsel_insns(a, gs, i, yes).len() == 6 * (gs.len() - 1 - i),
    decreases gs.len() - i,
{
    if i < gs.len() - 1 {
        lemma_rsel_len(a + 6, gs, i + 1, yes);
    }
}

/// [`reflist_insns`] is [`reflist_len`] words.
pub(crate) proof fn lemma_reflist_len(q: int, l: BtLay, gs: Seq<u32>, unset: bool)
    ensures
        reflist_insns(q, l, gs, unset).len() == reflist_len(gs.len() as int, ref_u(l, unset), l.bail),
        rsel_insns(q, gs, 0, q + rsel_len(gs.len() as int) + 2).len() == rsel_len(gs.len() as int),
{
    let r = q + rsel_len(gs.len() as int);
    if gs.len() >= 1 {
        lemma_rsel_len(q, gs, 0, r + 2);
    }
    assert(ref_insns(r, l, gs.last() as int, unset).len() == ref_len(ref_u(l, unset), l.bail));
}

/// The tests of the groups `gs[i..]` but the last from `a`
/// ([`rsel_insns`]): with `g` the group `spec::ref_first_c` picks, to
/// `yes` with its slots' words in x15 and x14 when it is set before the
/// last group; else to the last group's template, `g` the last group.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rsel(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    a: int,
    gs: Seq<u32>,
    i: int,
    yes: int,
    slots: Seq<Option<int>>,
) -> (r: (nat, Bm))
    requires
        at_code(is, a, rsel_insns(a, gs, i, yes)),
        c.m.pc == a,
        regs_ok(c.m),
        0 <= a,
        0 <= i < gs.len(),
        place(yes),
        place(a + 6 * (gs.len() - 1 - i)),
        forall|j: int| 0 <= j < gs.len() ==> 2 * (#[trigger] gs[j]) + 1 < slots.len(),
        V0 + slots.len() <= 0x1000,
        slots_in(c.blk, slots),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept_cond(r.1, c),
        ref_first_c(slots, gs, i) is Some,
        ({
            let g = ref_first_c(slots, gs, i)->0;
            ||| r.1.m.pc == yes && ref_span_c(slots, g) is Some && r.1.m.x[15] == c.blk[V0 + 2 * g] && r.1.m.x[14]
                == c.blk[V0 + 2 * g + 1]
            ||| r.1.m.pc == a + 6 * (gs.len() - 1 - i) && g == gs.last() as int
        }),
    decreases gs.len() - i,
{
    if i == gs.len() - 1 {
        reveal_with_fuel(ref_first_c, 2);
        assert(2 * gs[i] + 1 < slots.len());
        assert(ref_first_c(slots, gs, i) == Some(gs.last() as int));
        return (0, c);
    }
    let g = gs[i] as int;
    let head = cgrp_insns(a, g, false, yes, a + 6);
    let rest = rsel_insns(a + 6, gs, i + 1, yes);
    assert(rsel_insns(a, gs, i, yes) == head + rest);
    lemma_at_code_split(is, a, head, rest);
    assert(head.len() == 6);
    assert(2 * gs[i] + 1 < slots.len());
    let (j, d) = lemma_cgrp(is, c, mem, a, g, false, yes, a + 6, slots);
    if group_set_c(slots, g) == Some(true) {
        assert(ref_span_c(slots, g) is Some);
        assert(ref_first_c(slots, gs, i) == Some(g));
        return (j, d);
    }
    assert(ref_span_c(slots, g) is None);
    assert(ref_first_c(slots, gs, i) == ref_first_c(slots, gs, i + 1));
    assert(d.m.pc == a + 6);
    let (j2, d2) = lemma_rsel(is, d, mem, a + 6, gs, i + 1, yes, slots);
    lemma_then(is, c, d, d2, mem, j, j2);
    assert forall|r: int| 0 <= r < 32 && r != 11 && r != 14 && r != 15 implies #[trigger] d2.m.x[r] == c.m.x[r] by {
        assert(d2.m.x[r] == d.m.x[r]);
    }
    (j + j2, d2)
}

/// A duplicate-name reference's template over the groups `gs` at `q`
/// ([`reflist_insns`]): with `g` the group `spec::ref_first_c` picks and
/// `b` and `e` its slots' words, what [`lemma_ref`] says of a
/// backreference to `g`, at this template's end.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_reflist(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    q: int,
    l: BtLay,
    gs: Seq<u32>,
    unset: bool,
    slots: Seq<Option<int>>,
) -> (r: (nat, Bm))
    requires
        at_code(is, q, reflist_insns(q, l, gs, unset)),
        c.m.pc == q,
        regs_ok(c.m),
        0 <= q,
        place(q + reflist_len(gs.len() as int, ref_u(l, unset), l.bail)),
        place(l.back),
        !l.scs,
        c.m.x[1] == mem.subj.len(),
        c.m.x[1] < 0x8000_0000_0000_0000,
        c.m.x[2] <= c.m.x[1],
        1 <= gs.len(),
        forall|j: int| 0 <= j < gs.len() ==> 2 * (#[trigger] gs[j]) + 1 < slots.len(),
        V0 + slots.len() <= 0x1000,
        slots_in(c.blk, slots),
    ensures
        ref_first_c(slots, gs, 0) is Some,
        ({
            let g = ref_first_c(slots, gs, 0)->0;
            let b = c.blk[V0 + 2 * g];
            let e = c.blk[V0 + 2 * g + 1];
            let pos = c.m.x[2];
            let end = q + reflist_len(gs.len() as int, ref_u(l, unset), l.bail);
            let none = b == u64::MAX as int || e == u64::MAX as int;
            let bl = l.bail && r.1.m.pc == b3_pc();
            &&& 0 <= g && 2 * g + 1 < slots.len()
            &&& r.0 >= 1
            &&& exec_b(is, c, mem, r.0) == Some(r.1)
            &&& kept_ref(r.1, c)
            &&& unset && none ==> r.1.m.pc == end && r.1.m.x[2] == pos
            &&& !(unset && none) && !bl && b <= e <= c.m.x[1] && ref_text(mem.subj, pos, b, e) ==> r.1.m.pc == end
                && r.1.m.x[2] == pos + (e - b)
            &&& !(unset && none) && !bl && !(b <= e <= c.m.x[1] && ref_text(mem.subj, pos, b, e)) ==> r.1.m.pc == l.back
            &&& !(unset && none) && l.bail && r.1.m.pc != b3_pc() && b <= e <= c.m.x[1] && ref_text(mem.subj, pos, b, e)
                ==> ref_ascii(mem.subj, pos, e - b)
        }),
{
    let n = gs.len() as int;
    let r0 = q + 6 * (n - 1);
    let last = gs.last() as int;
    let sel = rsel_insns(q, gs, 0, r0 + 2);
    let rf = ref_insns(r0, l, last, unset);
    lemma_rsel_len(q, gs, 0, r0 + 2);
    assert(reflist_insns(q, l, gs, unset) == sel + rf);
    lemma_at_code_split(is, q, sel, rf);
    assert(r0 + ref_len(ref_u(l, unset), l.bail) == q + reflist_len(n, ref_u(l, unset), l.bail));
    let (j1, d1) = lemma_rsel(is, c, mem, q, gs, 0, r0 + 2, slots);
    let g = ref_first_c(slots, gs, 0)->0;
    assert(2 * gs[n - 1] + 1 < slots.len());
    assert(0 <= g && 2 * g + 1 < slots.len());
    assert(d1.blk == c.blk && d1.m.x[1] == c.m.x[1] && d1.m.x[2] == c.m.x[2]);
    // The slots' words of `g`.
    let j0 = 2 * g;
    let j1s = 2 * g + 1;
    assert(V0 + 2 * g + 1 == V0 + j1s);
    assert(c.blk[V0 + j0] == enc_slot(slots[j0]));
    assert(c.blk[V0 + j1s] == enc_slot(slots[j1s]));
    assert(0 <= c.blk[V0 + 2 * g] < m64() && 0 <= c.blk[V0 + 2 * g + 1] < m64());
    if d1.m.pc == r0 + 2 {
        // A set group before the last: its span, both slots below
        // `u64::MAX`.
        assert(ref_span_c(slots, g) is Some);
        assert(c.blk[V0 + 2 * g] < u64::MAX as int && c.blk[V0 + 2 * g + 1] < u64::MAX as int);
        let (j2, d2) = lemma_ref_from(is, d1, mem, r0, l, last, unset);
        lemma_then(is, c, d1, d2, mem, j1, j2);
        assert forall|r: int| 0 <= r < 32 && r != 2 && r != 9 && r != 10 && r != 11 && r != 14 && r != 15 implies #[trigger] d2.m.x[r]
            == c.m.x[r] by {
            assert(d2.m.x[r] == d1.m.x[r]);
        }
        (j1 + j2, d2)
    } else {
        // None set before the last: the last group's template.
        assert(d1.m.pc == r0 && g == last);
        let (j2, d2) = lemma_ref(is, d1, mem, r0, l, last, unset);
        lemma_then(is, c, d1, d2, mem, j1, j2);
        assert forall|r: int| 0 <= r < 32 && r != 2 && r != 9 && r != 10 && r != 11 && r != 14 && r != 15 implies #[trigger] d2.m.x[r]
            == c.m.x[r] by {
            assert(d2.m.x[r] == d1.m.x[r]);
        }
        (j1 + j2, d2)
    }
}

/// A case-sensitive duplicate-name reference's body ([`reflist_insns`],
/// BT-reflist): to the next head at `ref_end_c`'s position for the group
/// `spec::ref_first_c` picks where the reference goes on, else to the
/// backtrack routine, one `vm_run_c` step either way.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_reflist(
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
        p.insts@[cfg.pc] matches Inst::BackrefList { list, caseless } && !caseless && reflist_ok(p, list),
        v.whole == v.s,
        !l.scs,
    ensures
        way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
{
    let k = cfg.pc;
    let q = c.m.pc;
    let inst = p.insts@[k];
    let list = match inst {
        Inst::BackrefList { list, .. } => list,
        _ => 0,
    };
    let gs = ref_groups(p, list);
    let unset = unset_ok(p);
    let x2 = c.m.x[2];
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    assert(falls(p, k));
    assert(k + 1 < p.insts@.len());
    lemma_charges(p, l, k + 1);
    assert(body_insns(p, l, k, q) == reflist_insns(q, l, gs, unset));
    lemma_reflist_len(q, l, gs, unset);
    assert((list as int) < p.lists@.len() && gs == p.lists@[list as int]@);
    // The slots' words.
    let slots = cfg.slots;
    assert(l.nslots == 2 * (p.captures + 1));
    assert(slots_in(c.blk, slots)) by {
        assert forall|j: int| 0 <= j < slots.len() implies (#[trigger] slots[j] matches Some(x) ==> 0 <= x < u64::MAX as int) by {}
    }
    assert(forall|j: int| 0 <= j < gs.len() ==> 2 * (#[trigger] gs[j]) + 1 < slots.len());
    let (j, d) = lemma_reflist(is, c, mem, q, l, gs, unset, slots);
    let g = ref_first_c(slots, gs, 0)->0;
    let b = c.blk[V0 + 2 * g];
    let e = c.blk[V0 + 2 * g + 1];
    // A unit of the copy at or above 0x80: the bail exit (#835).
    if l.bail && d.m.pc == b3_pc() {
        super::btnative::lemma_heads_ge(is, p, l, k);
        return Way { j, e: d, nx: Nx::B3 };
    }
    // The state model's step.
    let f1 = (f - 1) as nat;
    assert(ref_next_c(p, v, cfg, inst) == Some(ref_end_c(p, v, cfg, g)));
    crate::vm::spec_csm::lemma_run_csm_ref(p, l.ctx, v, mem.last, cfg, st, f1);
    lemma_ref_next_c(p, v, cfg, inst);
    super::btutf::lemma_reads_ref(p, v, cfg, st, f);
    assert(f1 + 1 == f);
    let jb = 2 * g;
    assert(c.blk[V0 + jb] == enc_slot(cfg.slots[jb]));
    assert(c.blk[V0 + (jb + 1)] == enc_slot(cfg.slots[jb + 1]));
    assert(V0 + 2 * g + 1 == V0 + (jb + 1));
    if let (Some(sb), Some(se)) = (cfg.slots[jb], cfg.slots[jb + 1]) {
        assert(ref_span_c(cfg.slots, g) == Some((sb, se)));
        assert(b == sb && e == se && b < u64::MAX as int && e < u64::MAX as int);
        if b <= e <= v.s.len() {
            lemma_ref_literal(v.s, x2, b, e);
        }
    } else {
        assert(ref_span_c(cfg.slots, g) is None);
        if !unset {
            assert(b == u64::MAX as int || e == u64::MAX as int);
            assert(!(b <= e <= c.m.x[1]));
        }
    }
    lemma_core_vars(c, d, mem, p, l, v, st);
    match ref_end_c(p, v, cfg, g) {
        Some(e2) => {
            let n2 = moved(cfg, k + 1, e2);
            assert(d.m.pc == l.heads[k + 1] && d.m.x[2] == e2);
            // The copy's units, which the bail check read below 0x80.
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
            assert(w32(d.m.x[8]) + pend(l, k + 1) <= f1);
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
