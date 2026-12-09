//! JS3' for the backtracking profile, the `RepeatOne` templates
//! (BT1b-ii-c, docs/jit.md section 3.9): each steps as
//! the VM spec's state-model run does, so
//! [`btnative::reps_sim`](super::btnative::reps_sim) holds of every
//! program the code holds the templates of ([`lemma_reps_sim`]).
//!
//! - The run loop ([`lemma_loop`]): from its head with the count `w` in
//!   x15, the code takes the item's run as `take_run` does, to the loop's
//!   end when the run took `w` items, else to the unit test's fail target,
//!   the position at the run's end either way.
//! - The forward templates ([`lemma_rep_go`], [`lemma_rep_lazy`]) step as
//!   `rep_start` and `vm_rep_c` say; the resume templates
//!   ([`lemma_resume_go`], [`lemma_resume_lazy`]) as `rep_back` says, from
//!   the frame the backtrack routine popped.
//! - Widths: where the spec bounds an unbounded repeat by `usize::MAX`,
//!   the code counts to `u64::MAX` (x15) and keeps `u64::MAX` as a lazy
//!   frame's counts left ([`btnative::rep_word`](super::btnative::rep_word)).
//!   The window is shorter than `usize::MAX` (`btnative::rel_core`), so a
//!   run never reaches either bound, and the two agree whatever the
//!   target's `usize`.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btenc::V0;
#[cfg(verus_keep_ghost)]
use super::btnative::{
    Nx, Way, at_body, at_head, at_resume_rep, back_t, bail_high, frame_enc, fw_l, lemma_body_code,
    lemma_charges, lemma_enc_words, lemma_fw, lemma_head_charge, lemma_heads_ge, lemma_push_fr,
    lemma_stack_push, lemma_way_after, rel_core, rep_t, rep_word, reps_sim, run_t, var_word,
    way_ok, way_reads,
};
#[cfg(verus_keep_ghost)]
use super::btrun::{
    kept29, lemma_at, lemma_chain_len, lemma_charge, lemma_item_spec, lemma_push, lemma_s,
    lemma_s_b, lemma_s_bc, lemma_s_cmpreg, lemma_s_ldr, lemma_snap_len, lemma_then, lemma_ut,
    place, regs_ok, ut_mem, ut_pass, vars_enc,
};
#[cfg(verus_keep_ghost)]
use super::btsim::{
    BMem, Bm, BtLay, b_to, b3_pc, bail_pc, bc, bk, body_insns, bt_code, cbx, chg_insns, count_eq,
    d0, data_at, exec_b, goes_to, in_b, inst_ok, item_ok, item_units, nsites, nv, peek_insns,
    peeks, pk_tail, pkw, push_insns, push_len, rep_data, rep_insns, resume_insns, sets_ok, takes,
    unit_ok, ut_insns, ut_len,
};
#[cfg(verus_keep_ghost)]
use super::btutf::{
    ascii_at, item_reads, lemma_reads_back, lemma_reads_rep, lemma_reads_rep_c,
    lemma_reads_shorter, reads_ascii, reads_back, run_reads,
};
#[cfg(verus_keep_ghost)]
use super::check::{Cond, Insn, Mach, m64, w32};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split, lemma_rel19};
#[cfg(verus_keep_ghost)]
use crate::vm::prog::{Inst, Program, RepeatMode};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    AttemptView, ChoiceC, Config, RepNext, lemma_rep_local_is, lemma_rep_local_moves,
    lemma_take_bounds, lemma_take_prefix, local_item_spec, moved, push_lift, rep_back, rep_choice,
    rep_local, rep_max, rep_quick_fail, rep_start, rep_want, take_run, vm_back_cs, vm_rep_cs,
    vm_run_cs,
};

verus! {

broadcast use super::btsim::lemma_bchk_len, super::btsim::lemma_bk, super::btsim::lemma_vs_len;

// ---- Steps ----

/// `mov xD, xS`.
pub(crate) proof fn lemma_s_mov(is: Seq<Insn>, c: Bm, mem: BMem, d: u32, s: u32)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == (Insn::Mov { d, s }),
    ensures
        exec_b(is, c, mem, 1) == Some(Bm { m: Mach { x: c.m.x.update(d as int, c.m.x[s as int]), pc: c.m.pc + 1, ..c.m }, ..c }),
{
    lemma_s(is, c, mem, Insn::Mov { d, s });
    reveal(super::check::step_bt);
}

/// `sub xD, xN, #imm` with no wrap.
pub(crate) proof fn lemma_s_subimm(is: Seq<Insn>, c: Bm, mem: BMem, d: u32, n: u32, imm: u32)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == (Insn::SubImm { d, n, imm }),
        imm <= c.m.x[n as int] < m64(),
    ensures
        exec_b(is, c, mem, 1) == Some(
            Bm { m: Mach { x: c.m.x.update(d as int, c.m.x[n as int] - imm), pc: c.m.pc + 1, ..c.m }, ..c },
        ),
{
    lemma_s(is, c, mem, Insn::SubImm { d, n, imm });
    reveal(super::check::step_bt);
    vstd::arithmetic::div_mod::lemma_small_mod((c.m.x[n as int] - imm) as nat, m64() as nat);
}

/// `add xD, xN, xM` with no wrap.
pub(crate) proof fn lemma_s_addreg(is: Seq<Insn>, c: Bm, mem: BMem, d: u32, n: u32, m: u32)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == (Insn::AddReg { d, n, m }),
        0 <= c.m.x[n as int],
        0 <= c.m.x[m as int],
        c.m.x[n as int] + c.m.x[m as int] < m64(),
    ensures
        exec_b(is, c, mem, 1) == Some(
            Bm {
                m: Mach { x: c.m.x.update(d as int, c.m.x[n as int] + c.m.x[m as int]), pc: c.m.pc + 1, ..c.m },
                ..c
            },
        ),
{
    lemma_s(is, c, mem, Insn::AddReg { d, n, m });
    reveal(super::check::step_bt);
    vstd::arithmetic::div_mod::lemma_small_mod((c.m.x[n as int] + c.m.x[m as int]) as nat, m64() as nat);
}

/// `sub x2, x2, #1` from a position past 0.
pub(crate) proof fn lemma_s_subx2(is: Seq<Insn>, c: Bm, mem: BMem)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == (Insn::SubX2 { t: 2 }),
        1 <= c.m.x[2] < m64(),
    ensures
        exec_b(is, c, mem, 1) == Some(Bm { m: Mach { x: c.m.x.update(2, c.m.x[2] - 1), pc: c.m.pc + 1, ..c.m }, ..c }),
{
    lemma_s(is, c, mem, Insn::SubX2 { t: 2 });
    vstd::arithmetic::div_mod::lemma_small_mod((c.m.x[2] - 1) as nat, m64() as nat);
}

/// `cbz xR, to` / `cbnz xR, to`, in range.
pub(crate) proof fn lemma_s_cbx(is: Seq<Insn>, c: Bm, mem: BMem, r: u32, nz: bool, to: int)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == (Insn::CbX { r, nz, imm: super::sim::rel19(c.m.pc, to) }),
        place(c.m.pc),
        place(to),
    ensures
        exec_b(is, c, mem, 1) == Some(
            Bm {
                m: Mach {
                    pc: if (c.m.x[r as int] != 0) == nz {
                        to
                    } else {
                        c.m.pc + 1
                    },
                    ..c.m
                },
                ..c
            },
        ),
{
    lemma_rel19(c.m.pc, to);
    lemma_s(is, c, mem, Insn::CbX { r, nz, imm: super::sim::rel19(c.m.pc, to) });
    reveal(super::check::step_bt);
}

// ---- The item and its run ----

/// A repeat's arguments.
pub(crate) open spec fn rep_args(inst: Inst) -> (u32, u32, RepeatMode) {
    match inst {
        Inst::RepeatOne { min, max, mode } => (min, max, mode),
        _ => (0, 0, RepeatMode::Greedy),
    }
}

/// What [`bt_code`] says of the `RepeatOne` at `k`: its item after it,
/// one unit test of a class set, which the spec covers (`rep_local`); its
/// data words, the minimum and `rep_data`'s; a site where it pushes,
/// exactly when it is not possessive; and the head after its item charges.
proof fn lemma_rep_facts(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int)
    requires
        bt_code(is, p, l),
        0 <= k < p.insts@.len(),
        p.insts@[k] is RepeatOne,
        rep_args(p.insts@[k]).2 == RepeatMode::Lazy || !(p.insts@[k + 1] is AnyNewline),
        rep_args(p.insts@[k]).2 == RepeatMode::Lazy || !(p.insts@[k + 1] is NlWide),
        !(p.insts@[k + 1] is ExtGrapheme),
        !super::btreplit::rlit_at(p, k),
        !super::btpropwr::pwrep_at(p, k),
    ensures
        ({
            let (min, max, mode) = rep_args(p.insts@[k]);
            let item = p.insts@[k + 1];
            &&& p.insts@[k] == (Inst::RepeatOne { min, max, mode })
            &&& k + 2 < p.insts@.len()
            &&& item_ok(p, item, false)
            &&& item_ok(p, item, true)
            &&& !(item is Literal)
            &&& !(item is ExtGrapheme)
            &&& !p.utf
            &&& sets_ok(p, l, item, l.ins[k + 1])
            &&& l.ins[k + 1].len() == 1
            &&& l.ins[k + 1][0].len() == l.ncl
            &&& rep_local(p, k)
            &&& data_at(l, l.dw[k], min as int)
            &&& data_at(l, l.dw[k] + 1, rep_data(min, max, mode))
            &&& (mode == RepeatMode::Possessive) == (l.site[k] == -1)
            &&& mode != RepeatMode::Possessive ==> 0 <= l.site[k] < nsites(l) && l.sitek[l.site[k]] == k
            &&& l.chg[k + 2] > 0
        }),
{
    reveal(inst_ok);
    assert(inst_ok(p, l, k));
    assert(inst_ok(p, l, k + 1));
    lemma_rep_local_is(p, k);
    lemma_charges(p, l, k);
    assert(goes_to(p.insts@[k], k, k + 2));
}

/// A unit test's words do not depend on where it is or where it fails to.
pub(crate) proof fn lemma_ut_len(q: int, ins: Seq<bool>, n: int, bb: bool, fail: int)
    requires
        0 <= n,
    ensures
        ut_insns(q, ins, n, bb, fail).len() == ut_len(ins, n, bb),
        ut_len(ins, n, bb) == if count_eq(ins, true, 0, n) >= n {
            3int
        } else {
            5 + bk(bb) + 2 * (if takes(ins, n) {
                count_eq(ins, true, 0, n)
            } else {
                n - count_eq(ins, true, 0, n)
            }) + if takes(ins, n) {
                1int
            } else {
                0int
            }
        },
        ut_len(ins, n, bb) >= 3,
{
    reveal(ut_insns);
    super::btrun::lemma_count_split(ins, 0, n);
    let k = count_eq(ins, true, 0, n);
    if k < n {
        let take = takes(ins, n);
        let m = if take {
            k
        } else {
            n - k
        };
        let x = if take {
            1int
        } else {
            0int
        };
        let ok = q + 4 + bk(bb) + 2 * m + x;
        let ok0 = 4 + bk(bb) + 2 * m + x;
        lemma_chain_len(
            q + 4 + bk(bb),
            ins,
            take,
            0,
            n,
            if take {
                ok
            } else {
                fail
            },
        );
        lemma_chain_len(
            4 + bk(bb),
            ins,
            take,
            0,
            n,
            if take {
                ok0
            } else {
                0
            },
        );
    }
}

/// A repeat's item at `pos` of `s`: one unit on where its unit test takes
/// the unit, else nothing; outside the bail class, the test takes it where
/// its set holds the unit's class.
proof fn lemma_unit(p: Program<u8>, l: BtLay, item: Inst, sets: Seq<Seq<bool>>, s: Seq<u8>, pos: int)
    requires
        item_ok(p, item, false),
        !p.utf,
        sets_ok(p, l, item, sets),
        0 <= pos,
    ensures
        sets.len() == 1,
        local_item_spec(p, s, pos, item) == if pos < s.len() && unit_ok(p, item, 0, s[pos] as int) {
            Some(pos + 1)
        } else {
            None::<int>
        },
        pos < s.len() && !in_b(l, s[pos] as int) ==> unit_ok(p, item, 0, s[pos] as int) == sets[0][l.cls[s[pos] as int] as int],
{
    assert(item_ok(p, item, true));
    assert(item_units(p, item) == 1);
    lemma_item_spec(p, item, s, pos);
    if super::btrun::units_hold(p, item, s, pos, 0) {
        assert(0 <= pos + 0 < s.len());
    }
    if pos < s.len() {
        let u = s[pos] as int;
        assert(0 <= u < 256);
        if !in_b(l, u) {
            assert(unit_ok(p, item, 0, u) == sets[0][l.cls[u] as int]);
        }
        assert(pos + 0 == pos);
    }
}

/// A run of a repeat's item from `pos` takes one unit per item, so it
/// ends as many units on as it took, at most the units left.
proof fn lemma_take_unit(p: Program<u8>, l: BtLay, item: Inst, sets: Seq<Seq<bool>>, s: Seq<u8>, pos: int, w: nat)
    requires
        item_ok(p, item, false),
        !p.utf,
        sets_ok(p, l, item, sets),
        0 <= pos <= s.len(),
    ensures
        take_run(p, s, item, pos, w).1 == pos + take_run(p, s, item, pos, w).0,
        take_run(p, s, item, pos, w).0 <= s.len() - pos,
    decreases w,
{
    reveal_with_fuel(take_run, 2);
    if w > 0 {
        lemma_unit(p, l, item, sets, s, pos);
        if pos < s.len() && unit_ok(p, item, 0, s[pos] as int) {
            lemma_take_unit(p, l, item, sets, s, pos + 1, (w - 1) as nat);
        }
    }
}

// ---- The run loop ----

/// The run loop at `lp` of a repeat's template (`btsim::rep_insns`):
/// `cbz x15` to the loop's end, the item's unit test (to `fail`), one
/// count fewer, and back.
pub(crate) open spec fn loop_insns(lp: int, ins: Seq<bool>, n: int, bb: bool, fail: int) -> Seq<Insn> {
    let ln = ut_len(ins, n, bb);
    seq![cbx(lp, 15, false, lp + 3 + ln)] + ut_insns(lp + 1, ins, n, bb, fail) + seq![
        Insn::SubImm { d: 15, n: 15, imm: 1 },
        b_to(lp + 2 + ln, lp),
    ]
}

/// `d` is `c` but for x2, x9, x15 and the flags: what the run loop writes.
pub(crate) open spec fn kept_loop(d: Bm, c: Bm) -> bool {
    &&& regs_ok(d.m)
    &&& forall|r: int| 0 <= r < 32 && r != 2 && r != 9 && r != 15 ==> #[trigger] d.m.x[r] == c.m.x[r]
    &&& d.blk == c.blk
    &&& d.fr == c.fr
}

/// The run loop at `lp` ([`loop_insns`]), the count `w` in x15: the
/// item's run of at most `w` from the position (`take_run`), to the loop's
/// end when it took `w`, else to `fail`, with the position at the run's
/// end; or the bail exit, at a unit of the bail class.
proof fn lemma_loop(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    item: Inst,
    sets: Seq<Seq<bool>>,
    lp: int,
    fail: int,
    w: nat,
) -> (r: (nat, Bm))
    requires
        sets.len() >= 1,
        at_code(is, lp, loop_insns(lp, sets[0], l.ncl, l.bail, fail)),
        c.m.pc == lp,
        c.m.x[15] == w,
        ut_mem(c, mem, l.ncl),
        mem.cls == l.cls,
        1 <= l.ncl <= 256,
        sets[0].len() == l.ncl,
        item_ok(p, item, false),
        !p.utf,
        sets_ok(p, l, item, sets),
        place(lp),
        place(lp + 3 + ut_len(sets[0], l.ncl, l.bail)),
        place(fail),
        bail_high(l),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept_loop(r.1, c),
        r.1.m.pc != b3_pc() ==> r.1.m.x[2] <= mem.subj.len(),
        r.1.m.pc != b3_pc() && l.bail && (take_run(p, mem.subj, item, c.m.x[2], w).0 == w && peeks(item, l.bail)
            ==> ascii_at(mem.subj, take_run(p, mem.subj, item, c.m.x[2], w).1)) ==> run_reads(p, mem.subj, item, c.m.x[2], w),
        r.1.m.pc != b3_pc() && l.bail && w > 0 ==> ascii_at(mem.subj, c.m.x[2]),
        r.1.m.pc == b3_pc() || (r.1.m.x[2] == take_run(p, mem.subj, item, c.m.x[2], w).1 && r.1.m.pc == if take_run(
            p,
            mem.subj,
            item,
            c.m.x[2],
            w,
        ).0 == w {
            lp + 3 + ut_len(sets[0], l.ncl, l.bail)
        } else {
            fail
        }),
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, c, mem, r.0),
    decreases w,
{
    let ins = sets[0];
    let n = l.ncl;
    let bb = l.bail;
    let ln = ut_len(ins, n, bb);
    let x2 = c.m.x[2];
    let s = mem.subj;
    lemma_unit(p, l, item, sets, s, x2);
    lemma_ut_len(lp + 1, ins, n, bb, fail);
    let a = seq![cbx(lp, 15, false, lp + 3 + ln)];
    let u = ut_insns(lp + 1, ins, n, bb, fail);
    let b = seq![Insn::SubImm { d: 15, n: 15, imm: 1 }, b_to(lp + 2 + ln, lp)];
    lemma_at_code_split(is, lp, a + u, b);
    lemma_at_code_split(is, lp, a, u);
    lemma_at(is, lp, a, 0);
    lemma_s_cbx(is, c, mem, 15, false, lp + 3 + ln);
    let c1 = exec_b(is, c, mem, 1)->0;
    reveal_with_fuel(take_run, 2);
    reveal_with_fuel(run_reads, 2);
    if w == 0 {
        return (1, c1);
    }
    assert(ut_mem(c1, mem, n));
    lemma_ut(is, c1, mem, lp + 1, ins, n, bb, fail);
    if super::btrun::ut_bail(c1, mem, n, bb) {
        // BT-scs: the witness with x1 kept (`btscs::reach29x_any`).
        let j = choose|j: nat|
            #[trigger] exec_b(is, c1, mem, j) matches Some(d) && d.m.pc == b3_pc() && kept29(d, c1) && super::btscs::x1_kept(
                is,
                c1,
                mem,
                j,
            );
        let d = exec_b(is, c1, mem, j)->0;
        lemma_then(is, c, c1, d, mem, 1, j);
        super::btscs::lemma_x1_then(is, c, c1, mem, 1, j);
        return ((1 + j) as nat, d);
    }
    if x2 < s.len() {
        assert(!in_b(l, s[x2] as int));
    }
    assert(ut_pass(c1, mem, ins) == (x2 < s.len() && unit_ok(p, item, 0, s[x2] as int)));
    if ut_pass(c1, mem, ins) {
        // BT-scs: the witness with x1 kept (`btscs::reach29x`).
        let j = choose|j: nat|
            #[trigger] exec_b(is, c1, mem, j) matches Some(d) && d.m.pc == lp + 1 + ln && d.m.x[2] == x2 + 1 && kept29(
                d,
                c1,
            ) && super::btscs::x1_kept(is, c1, mem, j);
        let d = exec_b(is, c1, mem, j)->0;
        lemma_then(is, c, c1, d, mem, 1, j);
        lemma_at(is, lp + 1 + ln, b, 0);
        lemma_s_subimm(is, d, mem, 15, 15, 1);
        let d1 = exec_b(is, d, mem, 1)->0;
        lemma_at(is, lp + 1 + ln, b, 1);
        lemma_s_b(is, d1, mem, lp);
        let d2 = exec_b(is, d1, mem, 1)->0;
        lemma_then(is, c, d, d1, mem, 1 + j, 1);
        lemma_then(is, c, d1, d2, mem, (1 + j + 1) as nat, 1);
        assert(kept_loop(d2, c));
        let (j3, e) = lemma_loop(is, d2, mem, p, l, item, sets, lp, fail, (w - 1) as nat);
        lemma_then(is, c, d2, e, mem, (j + 3) as nat, j3);
        super::btscs::lemma_x1_then(is, c, c1, mem, 1, j);
        super::btscs::lemma_x1_more(is, c, mem, (1 + j) as nat, d);
        super::btscs::lemma_x1_more(is, c, mem, (2 + j) as nat, d1);
        super::btscs::lemma_x1_then(is, c, d2, mem, (j + 3) as nat, j3);
        assert(kept_loop(e, c));
        if e.m.pc != b3_pc() && l.bail {
            // The item read its unit below 0x80, and `.` the one after it:
            // the next test with counts left, else the caller's peek.
            assert(ascii_at(s, x2));
            let tr = take_run(p, s, item, x2 + 1, (w - 1) as nat);
            assert(take_run(p, s, item, x2, w) == (tr.0 + 1, tr.1));
            if w == 1 {
                assert(tr.0 == 0 && tr.1 == x2 + 1);
            }
            if take_run(p, s, item, x2, w).0 == w && peeks(item, l.bail) ==> ascii_at(s, take_run(p, s, item, x2, w).1) {
                assert(run_reads(p, s, item, x2 + 1, (w - 1) as nat));
                assert(item_reads(p, s, x2, item));
            }
        }
        ((j + 3 + j3) as nat, e)
    } else {
        // BT-scs: the witness with x1 kept (`btscs::reach29x`).
        let j = choose|j: nat|
            #[trigger] exec_b(is, c1, mem, j) matches Some(d) && d.m.pc == fail && d.m.x[2] == x2 && kept29(d, c1)
                && super::btscs::x1_kept(is, c1, mem, j);
        let d = exec_b(is, c1, mem, j)->0;
        lemma_then(is, c, c1, d, mem, 1, j);
        super::btscs::lemma_x1_then(is, c, c1, mem, 1, j);
        ((1 + j) as nat, d)
    }
}

// ---- The spec's steps ----

/// `vm_run_c`'s step at a `RepeatOne`.
proof fn lemma_vm_rep(p: Program<u8>, l: BtLay, v: AttemptView<u8>, mem: BMem, cfg: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is RepeatOne,
        rep_local(p, cfg.pc),
    ensures
        ({
            let (min, max, mode) = rep_args(p.insts@[cfg.pc]);
            run_t(p, l, v, mem, cfg, st, f) == rep_t(
                p,
                l,
                v,
                mem,
                cfg,
                rep_start(p, v.s, cfg.pc, cfg.pos, min, max, mode),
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

/// [`vm_rep_c`] unfolded.
pub(crate) proof fn lemma_vm_rep_cs(
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    mem: BMem,
    c: Config,
    r: RepNext,
    st: Seq<ChoiceC>,
    f: nat,
)
    ensures
        rep_t(p, l, v, mem, c, r, st, f) == match r {
            RepNext::Go(e, ch) => run_t(p, l, v, mem, moved(c, c.pc + 2, e), push_lift(st, ch, c), f),
            RepNext::Fail => back_t(p, l, v, mem, st, f),
            RepNext::Stuck => None,
        },
{
    reveal_with_fuel(crate::vm::spec_csm::vm_run_csm, 1);
    reveal_with_fuel(crate::vm::spec_csm::vm_back_csm, 1);
    reveal_with_fuel(crate::vm::spec_csm::vm_rep_csm, 1);
}

/// `vm_back_c` onto a repeat's choice point: the repeat's next count, a
/// step of its own.
proof fn lemma_vm_back_rep(
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    mem: BMem,
    st: Seq<ChoiceC>,
    x: Config,
    aux: int,
    f: nat,
)
    requires
        f >= 1,
        rep_local(p, x.pc),
    ensures
        back_t(p, l, v, mem, st.push(ChoiceC::Rep(x, aux)), f) == rep_t(
            p,
            l,
            v,
            mem,
            x,
            rep_back(p, v.s, x.pc, x.pos, aux),
            st,
            (f - 1) as nat,
        ),
{
    crate::vm::nlrep::lemma_local_not_nl(p, x.pc);
    // VS-vlb: no retry (`vm_back_cs`'s retry arm).
    crate::vm::spec_vlb::lemma_rep_not_retry(p, x.pc);
    reveal_with_fuel(crate::vm::spec_csm::vm_run_csm, 1);
    reveal_with_fuel(crate::vm::spec_csm::vm_back_csm, 1);
    reveal_with_fuel(crate::vm::spec_csm::vm_rep_csm, 1);
    let s2 = st.push(ChoiceC::Rep(x, aux));
    assert(s2.drop_last() =~= st);
    assert(s2.last() == ChoiceC::Rep(x, aux));
}

// ---- The templates' tails ----

/// A repeat's frame pushed at `p0` (`push_insns`): the choice point
/// `Rep(y, aux)` on the stack, `y` the repeat's place at the position with
/// the block's variables, the aux word in x14; or the bail exit.
pub(crate) proof fn lemma_rep_push(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    st: Seq<ChoiceC>,
    k: int,
    y: Config,
    aux: int,
    p0: int,
) -> (r: (nat, Bm))
    requires
        bt_code(is, p, l),
        rel_core(c, mem, p, l, v, st),
        0 <= k < p.insts@.len(),
        p.insts@[k] is RepeatOne,
        0 <= l.site[k] < nsites(l),
        l.sitek[l.site[k]] == k,
        at_code(is, p0, push_insns(p0, l.site[k], l)),
        c.m.pc == p0,
        place(p0 + push_len(l)),
        y.pc == k,
        y.pos == c.m.x[2],
        vars_enc(c.blk, l, y),
        rep_word(p.insts@[k], aux, c.m.x[14]),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        regs_ok(r.1.m),
        r.1.m.pc == bail_pc() || ({
            &&& r.1.m.pc == p0 + push_len(l)
            &&& rel_core(r.1, mem, p, l, v, st.push(ChoiceC::Rep(y, aux)))
            &&& r.1.m.x[2] == c.m.x[2]
            &&& r.1.m.x[8] == c.m.x[8]
            &&& r.1.blk == c.blk
        }),
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, c, mem, r.0),
        r.1.m.x[1] == c.m.x[1],
{
    let s = l.site[k];
    let fw = fw_l(l);
    let b = st.len() * fw;
    lemma_fw(l, st.len() as int);
    lemma_snap_len(0, nv(l));
    assert(8 * c.fr.len() >= 8 * b);
    let (j1, d1) = lemma_push(is, c, mem, p0, s, l, b);
    if d1.m.pc == bail_pc() {
        return (j1, d1);
    }
    let fr2 = d1.fr;
    lemma_push_fr(c, fr2, b, s, l);
    lemma_enc_words(c.blk, l, y);
    assert(8 * (b + fw) <= 8 * c.fr.len());
    assert forall|jv: int| 0 <= jv < nv(l) implies #[trigger] fr2[b + 4 + jv] == var_word(l, y, jv) by {
        assert(fr2[b + 4 + jv] == c.blk[V0 + jv]);
    }
    assert(frame_enc(fr2, b, p, l, ChoiceC::Rep(y, aux)));
    lemma_stack_push(c.fr, fr2, p, l, st, ChoiceC::Rep(y, aux));
    super::btlink::lemma_link_push_nr(c.blk[super::btsim::blink(l)], c.fr, fr2, mem.frames, p, l, st, ChoiceC::Rep(y, aux));
    let st2 = st.push(ChoiceC::Rep(y, aux));
    assert(st2.len() * fw == b + fw);
    assert(d1.m.x[1] == c.m.x[1] && d1.m.x[2] == c.m.x[2] && d1.m.x[4] == c.m.x[4] && d1.m.x[7] == c.m.x[7]
        && d1.m.x[8] == c.m.x[8]);
    super::btscs::lemma_rs_inv_push(l, st, v.whole.len() as int, ChoiceC::Rep(y, aux));
    assert(rel_core(d1, mem, p, l, v, st2));
    (j1, d1)
}

/// A repeat's template's last word, `b` to the head after its item: the
/// relation there, at `cfg2`.
pub(crate) proof fn lemma_rep_cont(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    st: Seq<ChoiceC>,
    k: int,
    cfg2: Config,
    f: nat,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        rel_core(c, mem, p, l, v, st),
        0 <= k,
        k + 2 < p.insts@.len(),
        l.chg[k + 2] > 0,
        at_code(is, c.m.pc, seq![b_to(c.m.pc, l.heads[k + 2])]),
        cfg2.pc == k + 2,
        c.m.x[2] == cfg2.pos,
        0 <= cfg2.pos <= v.s.len(),
        vars_enc(c.blk, l, cfg2),
        w32(c.m.x[8]) <= f,
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg2, st, f)),
        w.nx == Nx::Head(cfg2, st, f),
        // BT-scs: one step (main's (A)).
        w.j == 1,
{
    lemma_at(is, c.m.pc, seq![b_to(c.m.pc, l.heads[k + 2])], 0);
    assert(0 <= l.heads[k + 2] < is.len());
    lemma_s_b(is, c, mem, l.heads[k + 2]);
    let e = exec_b(is, c, mem, 1)->0;
    assert(at_head(e, mem, p, l, v, cfg2, st, f));
    Way { j: 1, e, nx: Nx::Head(cfg2, st, f) }
}

// ---- The forward templates ----

/// `d` is `c` but for x2, x9, x14, x15, x17 and the flags: what a repeat's
/// template writes before its frame.
pub(crate) open spec fn kept_rep(d: Bm, c: Bm) -> bool {
    &&& regs_ok(d.m)
    &&& forall|r: int|
        0 <= r < 32 && r != 2 && r != 9 && r != 14 && r != 15 && r != 17 ==> #[trigger] d.m.x[r] == c.m.x[r]
    &&& d.blk == c.blk
    &&& d.fr == c.fr
}

/// A greedy or possessive repeat's forward template, in its parts: the
/// run start and the maximum, the run loop, with `pk` its peek, the floor
/// test, the frame (a greedy repeat's), the branch on.
proof fn lemma_go_split(q: int, l: BtLay, k: int, mode: RepeatMode, pk: bool)
    requires
        mode != RepeatMode::Lazy,
    ensures
        ({
            let d = l.dw[k] as u32;
            let ins = l.ins[k + 1][0];
            let u = ut_len(ins, l.ncl, l.bail);
            let ln = u + pkw(l.ncl, l.bail, pk);
            let greedy = mode == RepeatMode::Greedy;
            let nx = if greedy {
                q + 10 + ln + push_len(l)
            } else {
                q + 9 + ln
            };
            rep_insns(q, l, k, mode, pk) == seq![Insn::Mov { d: 17, s: 2 }, Insn::LdrBlk { t: 15, k: (d + 1) as u32 }]
                + loop_insns(q + 2, ins, l.ncl, l.bail, q + 5 + ln) + pk_tail(q + 5 + u, l.ncl, l.bail, pk) + seq![
                Insn::LdrBlk { t: 15, k: d },
                Insn::AddReg { d: 14, n: 17, m: 15 },
                Insn::CmpReg { n: 2, m: 14 },
                bc(q + 8 + ln, Cond::Lo, l.back),
            ] + (if greedy {
                seq![bc(q + 9 + ln, Cond::Ls, nx)] + push_insns(q + 10 + ln, l.site[k], l)
            } else {
                seq![]
            }) + seq![b_to(nx, l.heads[k + 2])]
        }),
{
    let d = l.dw[k] as u32;
    let ins = l.ins[k + 1][0];
    let u = ut_len(ins, l.ncl, l.bail);
    let ln = u + pkw(l.ncl, l.bail, pk);
    let greedy = mode == RepeatMode::Greedy;
    let nx = if greedy {
        q + 10 + ln + push_len(l)
    } else {
        q + 9 + ln
    };
    let a = seq![Insn::Mov { d: 17, s: 2 }, Insn::LdrBlk { t: 15, k: (d + 1) as u32 }];
    let lp = loop_insns(q + 2, ins, l.ncl, l.bail, q + 5 + ln);
    let pkc = pk_tail(q + 5 + u, l.ncl, l.bail, pk);
    let t = seq![
        Insn::LdrBlk { t: 15, k: d },
        Insn::AddReg { d: 14, n: 17, m: 15 },
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 8 + ln, Cond::Lo, l.back),
    ];
    let g = if greedy {
        seq![bc(q + 9 + ln, Cond::Ls, nx)] + push_insns(q + 10 + ln, l.site[k], l)
    } else {
        seq![]
    };
    let z = seq![b_to(nx, l.heads[k + 2])];
    assert(rep_insns(q, l, k, mode, pk) =~= a + lp + pkc + t + g + z);
}

/// Six parts of code in a row at `q`: each at the words past those before
/// it.
#[verifier::spinoff_prover]
proof fn lemma_at_code_six(
    is: Seq<Insn>,
    q: int,
    a: Seq<Insn>,
    b: Seq<Insn>,
    c: Seq<Insn>,
    d: Seq<Insn>,
    e: Seq<Insn>,
    f: Seq<Insn>,
)
    requires
        at_code(is, q, a + b + c + d + e + f),
    ensures
        at_code(is, q, a),
        at_code(is, q + a.len(), b),
        at_code(is, q + a.len() + b.len(), c),
        at_code(is, q + a.len() + b.len() + c.len(), d),
        at_code(is, q + a.len() + b.len() + c.len() + d.len(), e),
        at_code(is, q + a.len() + b.len() + c.len() + d.len() + e.len(), f),
{
    lemma_at_code_split(is, q, a + b + c + d + e, f);
    lemma_at_code_split(is, q, a + b + c + d, e);
    lemma_at_code_split(is, q, a + b + c, d);
    lemma_at_code_split(is, q, a + b, c);
    lemma_at_code_split(is, q, a, b);
}

/// Where [`lemma_go_split`]'s parts of the template at `q` are.
#[verifier::spinoff_prover]
proof fn lemma_go_layout(is: Seq<Insn>, q: int, l: BtLay, k: int, mode: RepeatMode, pk: bool)
    requires
        mode != RepeatMode::Lazy,
        at_code(is, q, rep_insns(q, l, k, mode, pk)),
        0 <= l.ncl,
        0 <= nv(l),
    ensures
        ({
            let d = l.dw[k] as u32;
            let ins = l.ins[k + 1][0];
            let u = ut_len(ins, l.ncl, l.bail);
            let ln = u + pkw(l.ncl, l.bail, pk);
            let greedy = mode == RepeatMode::Greedy;
            let nx = if greedy {
                q + 10 + ln + push_len(l)
            } else {
                q + 9 + ln
            };
            &&& at_code(is, q, seq![Insn::Mov { d: 17, s: 2 }, Insn::LdrBlk { t: 15, k: (d + 1) as u32 }])
            &&& at_code(is, q + 2, loop_insns(q + 2, ins, l.ncl, l.bail, q + 5 + ln))
            &&& at_code(is, q + 5 + u, pk_tail(q + 5 + u, l.ncl, l.bail, pk))
            &&& at_code(
                is,
                q + 5 + ln,
                seq![
                    Insn::LdrBlk { t: 15, k: d },
                    Insn::AddReg { d: 14, n: 17, m: 15 },
                    Insn::CmpReg { n: 2, m: 14 },
                    bc(q + 8 + ln, Cond::Lo, l.back),
                ],
            )
            &&& greedy ==> at_code(is, q + 9 + ln, seq![bc(q + 9 + ln, Cond::Ls, nx)]) && at_code(
                is,
                q + 10 + ln,
                push_insns(q + 10 + ln, l.site[k], l),
            )
            &&& at_code(is, nx, seq![b_to(nx, l.heads[k + 2])])
        }),
{
    // The parts are placed through `lemma_at_code_six` alone; unfolding
    // the template or `at_code`'s words here only widens the context.
    hide(at_code);
    hide(rep_insns);
    let d = l.dw[k] as u32;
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
    lemma_go_split(q, l, k, mode, pk);
    let a = seq![Insn::Mov { d: 17, s: 2 }, Insn::LdrBlk { t: 15, k: (d + 1) as u32 }];
    let lp = loop_insns(q + 2, ins, n, bb, done);
    let pkc = pk_tail(q + 5 + u, n, bb, pk);
    let t = seq![
        Insn::LdrBlk { t: 15, k: d },
        Insn::AddReg { d: 14, n: 17, m: 15 },
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 8 + ln, Cond::Lo, l.back),
    ];
    let g = if greedy {
        seq![bc(q + 9 + ln, Cond::Ls, nx)] + push_insns(q + 10 + ln, l.site[k], l)
    } else {
        seq![]
    };
    let z = seq![b_to(nx, l.heads[k + 2])];
    super::btcert::lemma_pk_tail_len(q + 5 + u, n, bb, pk);
    lemma_at_code_six(is, q, a, lp, pkc, t, g, z);
    lemma_ut_len(q + 3, ins, n, bb, done);
    lemma_snap_len(0, nv(l));
    assert(lp.len() == 3 + u);
    if greedy {
        lemma_at_code_split(is, q + 9 + ln, seq![bc(q + 9 + ln, Cond::Ls, nx)], push_insns(q + 10 + ln, l.site[k], l));
    }
}

/// Past a repeat's run that took all its counts, at `x`
/// (`btsim::pk_tail`): with `pk`, the peek at the unit at the position, to
/// `done` or the bail exit; else `x` is `done`. The position is kept.
proof fn lemma_run_peek(is: Seq<Insn>, c: Bm, mem: BMem, l: BtLay, x: int, done: int, pk: bool) -> (r: (nat, Bm))
    requires
        at_code(is, x, pk_tail(x, l.ncl, l.bail, pk)),
        done == x + pkw(l.ncl, l.bail, pk),
        c.m.pc == x,
        ut_mem(c, mem, l.ncl),
        mem.cls == l.cls,
        1 <= l.ncl <= 256,
        super::btnative::bail_high(l),
        place(x),
        place(done),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        regs_ok(r.1.m),
        forall|i: int| 0 <= i < 32 && i != 9 ==> #[trigger] r.1.m.x[i] == c.m.x[i],
        r.1.blk == c.blk && r.1.fr == c.fr,
        r.1.m.pc == b3_pc() || r.1.m.pc == done,
        r.1.m.pc != b3_pc() && pk && l.bail ==> ascii_at(mem.subj, c.m.x[2]),
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, c, mem, r.0),
{
    if pk {
        assert(pk_tail(x, l.ncl, l.bail, pk) == peek_insns(x, l.ncl, l.bail));
        super::btrun::lemma_peek_run(is, c, mem, x, l.ncl, l.bail)
    } else {
        assert(exec_b(is, c, mem, 0) == Some(c));
        (0, c)
    }
}

/// [`lemma_go_pre`]'s first part, on its own prover: the run start in x17,
/// the maximum in x15 and the run loop, to the bail exit, to the peek at
/// `q + 5 + u` when the run took all its counts, or else to `done`.
#[verifier::spinoff_prover]
proof fn lemma_go_loop(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    st: Seq<ChoiceC>,
    k: int,
    q: int,
) -> (r: (nat, Bm))
    requires
        bt_code(is, p, l),
        rel_core(c, mem, p, l, v, st),
        0 <= k < p.insts@.len(),
        p.insts@[k] matches Inst::RepeatOne { mode, .. } && mode != RepeatMode::Lazy,
        !(p.insts@[k + 1] is AnyNewline),
        !(p.insts@[k + 1] is NlWide),
        !(p.insts@[k + 1] is ExtGrapheme),
        !super::btreplit::rlit_at(p, k),
        !super::btpropwr::pwrep_at(p, k),
        at_code(is, q, rep_insns(q, l, k, rep_args(p.insts@[k]).2, peeks(p.insts@[k + 1], l.bail))),
        c.m.pc == q,
        c.m.x[2] <= v.s.len(),
    ensures
        r.0 >= 2,
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept_rep(r.1, c),
        r.1.m.x[17] == c.m.x[2],
        r.1.m.pc == b3_pc() || ({
            let (min, max, mode) = rep_args(p.insts@[k]);
            let item = p.insts@[k + 1];
            let w = rep_data(min, max, mode) as nat;
            let run = take_run(p, mem.subj, item, c.m.x[2], w);
            let u = ut_len(l.ins[k + 1][0], l.ncl, l.bail);
            let ln = u + pkw(l.ncl, l.bail, peeks(item, l.bail));
            &&& ut_mem(r.1, mem, l.ncl)
            &&& r.1.m.x[2] == run.1
            &&& r.1.m.pc == if run.0 == w {
                q + 5 + u
            } else {
                q + 5 + ln
            }
            &&& l.bail && (run.0 == w && peeks(item, l.bail) ==> ascii_at(mem.subj, run.1)) ==> run_reads(
                p,
                mem.subj,
                item,
                c.m.x[2],
                w,
            )
        }),
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, c, mem, r.0),
{
    // The forward template never reads the frame stack: keep the frames'
    // encoding (one arm per choice point kind) out of this prover.
    hide(super::btnative::stack_enc);
    // Nor the item's kinds (BT-prop: a property is one more): the item's
    // facts come from `lemma_rep_facts` and `rep_local` as wholes.
    hide(item_ok);
    hide(unit_ok);
    lemma_rep_facts(is, p, l, k);
    let (min, max, mode) = rep_args(p.insts@[k]);
    let item = p.insts@[k + 1];
    let sets = l.ins[k + 1];
    let ins = sets[0];
    let n = l.ncl;
    let bb = l.bail;
    let pk = peeks(item, bb);
    let u = ut_len(ins, n, bb);
    let ln = u + pkw(n, bb, pk);
    let d = l.dw[k] as u32;
    let done = q + 5 + ln;
    lemma_go_layout(is, q, l, k, mode, pk);
    let a = seq![Insn::Mov { d: 17, s: 2 }, Insn::LdrBlk { t: 15, k: (d + 1) as u32 }];
    lemma_ut_len(q + 3, ins, n, bb, done);
    // The data word: the maximum.
    let w = rep_data(min, max, mode);
    let dd = l.dw[k];
    assert(c.blk[d0(l) + (dd + 1 - d0(l))] == l.data[dd + 1 - d0(l)]);
    assert(d as int == dd && (d + 1) as u32 as int == dd + 1);
    lemma_at(is, q, a, 0);
    lemma_s_mov(is, c, mem, 17, 2);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_at(is, q, a, 1);
    lemma_s_ldr(is, c1, mem, 15, (d + 1) as u32);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    assert(c2.m.x[15] == w && c2.m.x[17] == c.m.x[2] && c2.m.x[2] == c.m.x[2]);
    assert(ut_mem(c2, mem, n));
    let (j3, c3) = lemma_loop(is, c2, mem, p, l, item, sets, q + 2, done, w as nat);
    lemma_then(is, c, c2, c3, mem, 2, j3);
    super::btscs::lemma_x1_more(is, c, mem, 1, c1);
    super::btscs::lemma_x1_then(is, c, c2, mem, 2, j3);
    assert(kept_rep(c3, c));
    ((2 + j3) as nat, c3)
}

/// [`lemma_go_pre`]'s run, on its own prover: [`lemma_go_loop`], then the
/// peek of a run that took all its counts (`btsim::pk_tail`), to the bail
/// exit or to `done`, at the run's end.
#[verifier::spinoff_prover]
proof fn lemma_go_run(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    st: Seq<ChoiceC>,
    k: int,
    q: int,
) -> (r: (nat, Bm))
    requires
        bt_code(is, p, l),
        rel_core(c, mem, p, l, v, st),
        0 <= k < p.insts@.len(),
        p.insts@[k] matches Inst::RepeatOne { mode, .. } && mode != RepeatMode::Lazy,
        !(p.insts@[k + 1] is AnyNewline),
        !(p.insts@[k + 1] is NlWide),
        !(p.insts@[k + 1] is ExtGrapheme),
        !super::btreplit::rlit_at(p, k),
        !super::btpropwr::pwrep_at(p, k),
        at_code(is, q, rep_insns(q, l, k, rep_args(p.insts@[k]).2, peeks(p.insts@[k + 1], l.bail))),
        c.m.pc == q,
        c.m.x[2] <= v.s.len(),
    ensures
        r.0 >= 2,
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept_rep(r.1, c),
        r.1.m.x[17] == c.m.x[2],
        r.1.m.pc == b3_pc() || ({
            let (min, max, mode) = rep_args(p.insts@[k]);
            let run = take_run(p, v.s, p.insts@[k + 1], c.m.x[2], rep_data(min, max, mode) as nat);
            let ln = ut_len(l.ins[k + 1][0], l.ncl, l.bail) + pkw(l.ncl, l.bail, peeks(p.insts@[k + 1], l.bail));
            &&& r.1.m.x[2] == run.1
            &&& r.1.m.pc == q + 5 + ln
        }),
        r.1.m.pc != b3_pc() && l.bail ==> ({
            let (min, max, mode) = rep_args(p.insts@[k]);
            run_reads(p, v.s, p.insts@[k + 1], c.m.x[2], rep_data(min, max, mode) as nat)
        }),
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, c, mem, r.0),
{
    hide(super::btnative::stack_enc);
    hide(item_ok);
    hide(unit_ok);
    lemma_rep_facts(is, p, l, k);
    crate::vm::spec::lemma_rep_local_moves(p, k);
    let (min, max, mode) = rep_args(p.insts@[k]);
    let item = p.insts@[k + 1];
    let sets = l.ins[k + 1];
    let ins = sets[0];
    let n = l.ncl;
    let bb = l.bail;
    let pk = peeks(item, bb);
    let u = ut_len(ins, n, bb);
    let ln = u + pkw(n, bb, pk);
    let done = q + 5 + ln;
    lemma_go_layout(is, q, l, k, mode, pk);
    super::btcert::lemma_pk_tail_len(q + 5 + u, n, bb, pk);
    lemma_ut_len(q + 3, ins, n, bb, done);
    let w = rep_data(min, max, mode);
    let (j3, c3) = lemma_go_loop(is, mem, p, l, v, c, st, k, q);
    if c3.m.pc == b3_pc() {
        return (j3, c3);
    }
    lemma_take_bounds(p, v.s, item, c.m.x[2], w as nat);
    // The run that took all its counts peeks at the unit after it
    // (`btsim::pk_tail`); one that stopped short is at `done`.
    let (jq, c3p) = if pk && c3.m.pc == q + 5 + u {
        lemma_run_peek(is, c3, mem, l, q + 5 + u, done, pk)
    } else {
        assert(exec_b(is, c3, mem, 0) == Some(c3));
        (0nat, c3)
    };
    lemma_then(is, c, c3, c3p, mem, j3, jq);
    super::btscs::lemma_x1_then(is, c, c3, mem, j3, jq);
    if c3p.m.pc == b3_pc() {
        assert(kept_rep(c3p, c));
        return ((j3 + jq) as nat, c3p);
    }
    if l.bail && pk && take_run(p, mem.subj, item, c.m.x[2], w as nat).0 == w {
        assert(c3.m.pc == q + 5 + u);
        assert(ascii_at(mem.subj, c3.m.x[2]));
    }
    assert(c3p.m.pc == done);
    assert(kept_rep(c3p, c));
    ((j3 + jq) as nat, c3p)
}

/// A greedy or possessive repeat's forward template at `q` up to its
/// frame: the run start in x17, the run of its item under the data word
/// (its maximum, `u64::MAX` for none), then the floor (the start plus the
/// minimum) in x14, and the backtrack routine when the run ends below it.
/// The run is [`lemma_go_run`]'s, on a prover of its own.
#[verifier::spinoff_prover]
proof fn lemma_go_pre(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    st: Seq<ChoiceC>,
    k: int,
    q: int,
) -> (r: (nat, Bm))
    requires
        bt_code(is, p, l),
        rel_core(c, mem, p, l, v, st),
        0 <= k < p.insts@.len(),
        p.insts@[k] matches Inst::RepeatOne { mode, .. } && mode != RepeatMode::Lazy,
        !(p.insts@[k + 1] is AnyNewline),
        !(p.insts@[k + 1] is NlWide),
        !(p.insts@[k + 1] is ExtGrapheme),
        !super::btreplit::rlit_at(p, k),
        !super::btpropwr::pwrep_at(p, k),
        at_code(is, q, rep_insns(q, l, k, rep_args(p.insts@[k]).2, peeks(p.insts@[k + 1], l.bail))),
        c.m.pc == q,
        c.m.x[2] <= v.s.len(),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept_rep(r.1, c),
        r.1.m.pc == b3_pc() || ({
            let (min, max, mode) = rep_args(p.insts@[k]);
            let run = take_run(p, v.s, p.insts@[k + 1], c.m.x[2], rep_data(min, max, mode) as nat);
            let ln = ut_len(l.ins[k + 1][0], l.ncl, l.bail) + pkw(l.ncl, l.bail, peeks(p.insts@[k + 1], l.bail));
            let nx = if mode == RepeatMode::Greedy {
                q + 10 + ln + push_len(l)
            } else {
                q + 9 + ln
            };
            &&& r.1.m.x[2] == run.1
            &&& r.1.m.x[14] == c.m.x[2] + min
            &&& r.1.m.fa == r.1.m.x[2] && r.1.m.fb == r.1.m.x[14]
            &&& r.1.m.pc == if run.1 < c.m.x[2] + min {
                l.back
            } else {
                q + 9 + ln
            }
            &&& mode == RepeatMode::Greedy ==> at_code(is, q + 9 + ln, seq![bc(q + 9 + ln, Cond::Ls, nx)])
                && at_code(is, q + 10 + ln, push_insns(q + 10 + ln, l.site[k], l))
            &&& at_code(is, nx, seq![b_to(nx, l.heads[k + 2])])
        }),
        r.1.m.pc != b3_pc() && l.bail ==> ({
            let (min, max, mode) = rep_args(p.insts@[k]);
            run_reads(p, v.s, p.insts@[k + 1], c.m.x[2], rep_data(min, max, mode) as nat)
        }),
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, c, mem, r.0),
{
    hide(super::btnative::stack_enc);
    hide(item_ok);
    hide(unit_ok);
    lemma_rep_facts(is, p, l, k);
    let (min, max, mode) = rep_args(p.insts@[k]);
    let item = p.insts@[k + 1];
    let n = l.ncl;
    let bb = l.bail;
    let pk = peeks(item, bb);
    let d = l.dw[k] as u32;
    lemma_go_layout(is, q, l, k, mode, pk);
    // The data word: the minimum.
    let dd = l.dw[k];
    assert(c.blk[d0(l) + (dd - d0(l))] == l.data[dd - d0(l)]);
    assert(d as int == dd);
    let (j3, c3) = lemma_go_run(is, mem, p, l, v, c, st, k, q);
    if c3.m.pc == b3_pc() {
        return (j3, c3);
    }
    let x2 = c3.m.x[2];
    let c7 = lemma_go_floor(is, c3, mem, d, l.back);
    lemma_then(is, c, c3, c7, mem, j3, 4);
    super::btscs::lemma_x1_then(is, c, c3, mem, j3, 4);
    assert(c7.m.x[14] == c.m.x[2] + min && c7.m.x[2] == x2);
    assert(kept_rep(c7, c));
    ((j3 + 4) as nat, c7)
}

/// A greedy or possessive repeat's floor test at the run's end
/// ([`lemma_go_layout`]'s fourth part): the data word `d` (the minimum)
/// and the run start in x17 summed into x14, the position compared with
/// it, and below it to `back`.
#[verifier::spinoff_prover]
proof fn lemma_go_floor(is: Seq<Insn>, c: Bm, mem: BMem, d: u32, back: int) -> (r: Bm)
    requires
        at_code(
            is,
            c.m.pc,
            seq![
                Insn::LdrBlk { t: 15, k: d },
                Insn::AddReg { d: 14, n: 17, m: 15 },
                Insn::CmpReg { n: 2, m: 14 },
                bc(c.m.pc + 3, Cond::Lo, back),
            ],
        ),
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
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, c, mem, 4),
{
    let x = c.m.pc;
    let t = seq![
        Insn::LdrBlk { t: 15, k: d },
        Insn::AddReg { d: 14, n: 17, m: 15 },
        Insn::CmpReg { n: 2, m: 14 },
        bc(x + 3, Cond::Lo, back),
    ];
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
    super::btscs::lemma_x1_more(is, c, mem, 1, c4);
    super::btscs::lemma_x1_more(is, c, mem, 2, c5);
    super::btscs::lemma_x1_more(is, c, mem, 3, c6);
    c7
}

/// A greedy or possessive repeat's forward template at `q` (past its
/// head's charge) steps as `vm_run_c` does: `rep_start`'s run of the item
/// under the maximum, short of the minimum to the backtrack routine; else
/// on after the item, a greedy repeat with the frame of its counts to give
/// back when it took more than the minimum.
proof fn lemma_rep_go(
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
        p.insts@[cfg.pc] matches Inst::RepeatOne { mode, .. } && mode != RepeatMode::Lazy,
        !(p.insts@[cfg.pc + 1] is AnyNewline),
        !(p.insts@[cfg.pc + 1] is NlWide),
        !(p.insts@[cfg.pc + 1] is ExtGrapheme),
        !super::btreplit::rlit_at(p, cfg.pc),
        !super::btpropwr::pwrep_at(p, cfg.pc),
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, c, mem, w.j),
{
    let k = cfg.pc;
    let q = c.m.pc;
    let pos = cfg.pos;
    let s = v.s;
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    lemma_rep_facts(is, p, l, k);
    let (min, max, mode) = rep_args(p.insts@[k]);
    let item = p.insts@[k + 1];
    let sets = l.ins[k + 1];
    let ln = ut_len(sets[0], l.ncl, l.bail) + pkw(l.ncl, l.bail, peeks(item, l.bail));
    let nx = if mode == RepeatMode::Greedy {
        q + 10 + ln + push_len(l)
    } else {
        q + 9 + ln
    };
    assert(body_insns(p, l, k, q) == rep_insns(q, l, k, mode, peeks(item, l.bail)));
    let (j0, c7) = lemma_go_pre(is, mem, p, l, v, c, st, k, q);
    if c7.m.pc == b3_pc() {
        return Way { j: j0, e: c7, nx: Nx::B3 };
    }
    let wd = rep_data(min, max, mode) as nat;
    let run = take_run(p, s, item, pos, wd);
    lemma_take_unit(p, l, item, sets, s, pos, wd);
    // The spec's step: the same run under `rep_want`, which bounds no run
    // short of `usize::MAX`.
    let f1 = (f - 1) as nat;
    let t = run_t(p, l, v, mem, cfg, st, f);
    lemma_vm_rep(p, l, v, mem, cfg, st, f);
    let want = rep_want(min, max, mode);
    if max == u32::MAX {
        lemma_take_prefix(p, s, item, pos, want, wd);
    }
    assert(take_run(p, s, item, pos, want) == run);
    reveal(rep_quick_fail);
    let r = rep_start(p, s, k, pos, min, max, mode);
    lemma_vm_rep_cs(p, l, v, mem, cfg, r, st, f1);
    // The run read below 0x80, so the repeat's step does (`rep_reads`).
    if l.bail && max == u32::MAX {
        lemma_reads_shorter(p, s, item, pos, wd, want);
    }
    lemma_reads_rep(p, v, cfg, st, f, min, max, mode);
    lemma_reads_rep_c(p, v, cfg, r, st, f1);
    if run.1 < pos + min {
        assert(r == RepNext::Fail);
        assert(rel_core(c7, mem, p, l, v, st));
        return Way { j: j0, e: c7, nx: Nx::Back(st, f1) };
    }
    lemma_rep_local_moves(p, k);
    lemma_take_bounds(p, s, item, pos, wd);
    lemma_take_prefix(p, s, item, pos, min as nat, wd);
    lemma_take_unit(p, l, item, sets, s, pos, min as nat);
    let floor = pos + min;
    assert(take_run(p, s, item, pos, min as nat).1 == floor);
    let ch = rep_choice(k, run.1, floor, min, max, mode);
    assert(r == RepNext::Go(run.1, ch));
    let cfg2 = moved(cfg, k + 2, run.1);
    assert(rel_core(c7, mem, p, l, v, st));
    if mode == RepeatMode::Greedy {
        lemma_at(is, q + 9 + ln, seq![bc(q + 9 + ln, Cond::Ls, nx)], 0);
        lemma_s_bc(is, c7, mem, Cond::Ls, nx);
        let c8 = exec_b(is, c7, mem, 1)->0;
        lemma_then(is, c, c7, c8, mem, j0, 1);
        // BT-scs: x1 kept through the run, the floor's branch and the push.
        super::btscs::lemma_x1_more(is, c, mem, j0, c7);
        super::btscs::lemma_x1_more(is, c, mem, j0 + 1, c8);
        if run.1 <= floor {
            assert(ch is None);
            let w2 = lemma_rep_cont(is, mem, p, l, v, c8, st, k, cfg2, f1);
            return lemma_way_after(is, mem, p, l, v, c, c8, j0 + 1, w2, t);
        }
        let y = moved(cfg, k, run.1);
        let (jp, c9) = lemma_rep_push(is, mem, p, l, v, c8, st, k, y, floor, q + 10 + ln);
        lemma_then(is, c, c8, c9, mem, j0 + 1, jp);
        super::btscs::lemma_x1_then(is, c, c8, mem, j0 + 1, jp);
        if c9.m.pc == bail_pc() {
            return Way { j: j0 + 1 + jp, e: c9, nx: Nx::Bail };
        }
        let st2 = st.push(ChoiceC::Rep(y, floor));
        assert(push_lift(st, ch, cfg) == st2);
        let w2 = lemma_rep_cont(is, mem, p, l, v, c9, st2, k, cfg2, f1);
        super::btscs::lemma_x1_more(is, c, mem, j0 + 1 + jp, c9);
        lemma_way_after(is, mem, p, l, v, c, c9, j0 + 1 + jp, w2, t)
    } else {
        assert(ch is None);
        let w2 = lemma_rep_cont(is, mem, p, l, v, c7, st, k, cfg2, f1);
        super::btscs::lemma_x1_more(is, c, mem, j0, c7);
        lemma_way_after(is, mem, p, l, v, c, c7, j0, w2, t)
    }
}

/// A lazy repeat's forward template, in its parts: the minimum, the run
/// loop, the counts past it, the frame, the branch on.
proof fn lemma_lazy_split(q: int, l: BtLay, k: int, pk: bool)
    ensures
        ({
            let d = l.dw[k] as u32;
            let ins = l.ins[k + 1][0];
            let u = ut_len(ins, l.ncl, l.bail);
            let ln = u + pkw(l.ncl, l.bail, pk);
            let nx = q + 6 + ln + push_len(l);
            rep_insns(q, l, k, RepeatMode::Lazy, pk) == seq![Insn::LdrBlk { t: 15, k: d }] + loop_insns(
                q + 1,
                ins,
                l.ncl,
                l.bail,
                l.back,
            ) + pk_tail(q + 4 + u, l.ncl, l.bail, pk) + seq![Insn::LdrBlk { t: 14, k: (d + 1) as u32 }, cbx(q + 5 + ln, 14, false, nx)] + push_insns(
                q + 6 + ln,
                l.site[k],
                l,
            ) + seq![b_to(nx, l.heads[k + 2])]
        }),
{
    let d = l.dw[k] as u32;
    let ins = l.ins[k + 1][0];
    let u = ut_len(ins, l.ncl, l.bail);
    let ln = u + pkw(l.ncl, l.bail, pk);
    let nx = q + 6 + ln + push_len(l);
    let a = seq![Insn::LdrBlk { t: 15, k: d }];
    let lp = loop_insns(q + 1, ins, l.ncl, l.bail, l.back);
    let pkc = pk_tail(q + 4 + u, l.ncl, l.bail, pk);
    let t = seq![Insn::LdrBlk { t: 14, k: (d + 1) as u32 }, cbx(q + 5 + ln, 14, false, nx)];
    let pp = push_insns(q + 6 + ln, l.site[k], l);
    let z = seq![b_to(nx, l.heads[k + 2])];
    assert(rep_insns(q, l, k, RepeatMode::Lazy, pk) =~= a + lp + pkc + t + pp + z);
}

/// Where [`lemma_lazy_split`]'s parts of the template at `q` are.
#[verifier::spinoff_prover]
proof fn lemma_lazy_layout(is: Seq<Insn>, q: int, l: BtLay, k: int, pk: bool)
    requires
        at_code(is, q, rep_insns(q, l, k, RepeatMode::Lazy, pk)),
        0 <= l.ncl,
        0 <= nv(l),
    ensures
        ({
            let d = l.dw[k] as u32;
            let ins = l.ins[k + 1][0];
            let u = ut_len(ins, l.ncl, l.bail);
            let ln = u + pkw(l.ncl, l.bail, pk);
            let nx = q + 6 + ln + push_len(l);
            &&& at_code(is, q, seq![Insn::LdrBlk { t: 15, k: d }])
            &&& at_code(is, q + 1, loop_insns(q + 1, ins, l.ncl, l.bail, l.back))
            &&& loop_insns(q + 1, ins, l.ncl, l.bail, l.back).len() == 3 + u
            &&& at_code(is, q + 4 + u, pk_tail(q + 4 + u, l.ncl, l.bail, pk))
            &&& at_code(is, q + 4 + ln, seq![Insn::LdrBlk { t: 14, k: (d + 1) as u32 }, cbx(q + 5 + ln, 14, false, nx)])
            &&& at_code(is, q + 6 + ln, push_insns(q + 6 + ln, l.site[k], l))
            &&& at_code(is, nx, seq![b_to(nx, l.heads[k + 2])])
        }),
{
    let d = l.dw[k] as u32;
    let ins = l.ins[k + 1][0];
    let n = l.ncl;
    let bb = l.bail;
    let u = ut_len(ins, n, bb);
    let ln = u + pkw(n, bb, pk);
    let nx = q + 6 + ln + push_len(l);
    lemma_lazy_split(q, l, k, pk);
    let a = seq![Insn::LdrBlk { t: 15, k: d }];
    let lp = loop_insns(q + 1, ins, n, bb, l.back);
    let pkc = pk_tail(q + 4 + u, n, bb, pk);
    let t = seq![Insn::LdrBlk { t: 14, k: (d + 1) as u32 }, cbx(q + 5 + ln, 14, false, nx)];
    let pp = push_insns(q + 6 + ln, l.site[k], l);
    let z = seq![b_to(nx, l.heads[k + 2])];
    super::btcert::lemma_pk_tail_len(q + 4 + u, n, bb, pk);
    lemma_at_code_split(is, q, a + lp + pkc + t + pp, z);
    lemma_at_code_split(is, q, a + lp + pkc + t, pp);
    lemma_at_code_split(is, q, a + lp + pkc, t);
    lemma_at_code_split(is, q, a + lp, pkc);
    lemma_at_code_split(is, q, a, lp);
    lemma_ut_len(q + 2, ins, n, bb, l.back);
    lemma_snap_len(0, nv(l));
}

/// A lazy repeat's forward template at `q` up to its frame: the run of
/// its item under its minimum, short of it to the backtrack routine; then
/// its counts past the minimum in x14 (`u64::MAX` for no bound), and past
/// the frame when there are none.
proof fn lemma_lazy_pre(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    st: Seq<ChoiceC>,
    k: int,
    q: int,
) -> (r: (nat, Bm))
    requires
        bt_code(is, p, l),
        rel_core(c, mem, p, l, v, st),
        0 <= k < p.insts@.len(),
        p.insts@[k] matches Inst::RepeatOne { mode, .. } && mode == RepeatMode::Lazy,
        // BT-X-rep part 2: a lazy `\X` repeat is btxgrep's.
        !(p.insts@[k + 1] is ExtGrapheme),
        at_code(is, q, rep_insns(q, l, k, RepeatMode::Lazy, peeks(p.insts@[k + 1], l.bail))),
        c.m.pc == q,
        c.m.x[2] <= v.s.len(),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept_rep(r.1, c),
        r.1.m.pc == b3_pc() || ({
            let (min, max, mode) = rep_args(p.insts@[k]);
            let run = take_run(p, v.s, p.insts@[k + 1], c.m.x[2], min as nat);
            let ln = ut_len(l.ins[k + 1][0], l.ncl, l.bail) + pkw(l.ncl, l.bail, peeks(p.insts@[k + 1], l.bail));
            let nx = q + 6 + ln + push_len(l);
            &&& r.1.m.x[2] == run.1
            &&& run.0 == min ==> r.1.m.x[14] == rep_data(min, max, mode)
            &&& r.1.m.pc == if run.0 < min {
                l.back
            } else if rep_data(min, max, mode) == 0 {
                nx
            } else {
                q + 6 + ln
            }
            &&& at_code(is, q + 6 + ln, push_insns(q + 6 + ln, l.site[k], l))
            &&& at_code(is, nx, seq![b_to(nx, l.heads[k + 2])])
        }),
        r.1.m.pc != b3_pc() && l.bail ==> ({
            let (min, max, mode) = rep_args(p.insts@[k]);
            run_reads(p, v.s, p.insts@[k + 1], c.m.x[2], min as nat)
        }),
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, c, mem, r.0),
{
    lemma_rep_facts(is, p, l, k);
    let (min, max, mode) = rep_args(p.insts@[k]);
    let item = p.insts@[k + 1];
    let sets = l.ins[k + 1];
    let ins = sets[0];
    let n = l.ncl;
    let bb = l.bail;
    let pk = peeks(item, bb);
    let u = ut_len(ins, n, bb);
    let ln = u + pkw(n, bb, pk);
    let d = l.dw[k] as u32;
    let done = q + 4 + ln;
    let nx = q + 6 + ln + push_len(l);
    lemma_lazy_layout(is, q, l, k, pk);
    super::btcert::lemma_pk_tail_len(q + 4 + u, n, bb, pk);
    let a = seq![Insn::LdrBlk { t: 15, k: d }];
    let t = seq![Insn::LdrBlk { t: 14, k: (d + 1) as u32 }, cbx(q + 5 + ln, 14, false, nx)];
    lemma_snap_len(0, nv(l));
    // The data words: the minimum, then the counts past it.
    let dd = l.dw[k];
    assert(c.blk[d0(l) + (dd - d0(l))] == l.data[dd - d0(l)]);
    assert(c.blk[d0(l) + (dd + 1 - d0(l))] == l.data[dd + 1 - d0(l)]);
    assert(d as int == dd && (d + 1) as u32 as int == dd + 1);
    lemma_at(is, q, a, 0);
    lemma_s_ldr(is, c, mem, 15, d);
    let c1 = exec_b(is, c, mem, 1)->0;
    assert(ut_mem(c1, mem, n));
    let (j2, c2) = lemma_loop(is, c1, mem, p, l, item, sets, q + 1, l.back, min as nat);
    lemma_then(is, c, c1, c2, mem, 1, j2);
    super::btscs::lemma_x1_then(is, c, c1, mem, 1, j2);
    if c2.m.pc == b3_pc() {
        assert(kept_rep(c2, c));
        return ((1 + j2) as nat, c2);
    }
    let run = take_run(p, v.s, item, c.m.x[2], min as nat);
    if run.0 != min {
        lemma_take_bounds(p, v.s, item, c.m.x[2], min as nat);
        assert(kept_rep(c2, c));
        return ((1 + j2) as nat, c2);
    }
    lemma_take_bounds(p, v.s, item, c.m.x[2], min as nat);
    // The run took its minimum: with `pk` the peek at the unit after it
    // (`btsim::pk_tail`).
    let (jq, c2p) = lemma_run_peek(is, c2, mem, l, q + 4 + u, done, pk);
    lemma_then(is, c, c2, c2p, mem, (1 + j2) as nat, jq);
    super::btscs::lemma_x1_then(is, c, c2, mem, (1 + j2) as nat, jq);
    if c2p.m.pc == b3_pc() {
        assert(kept_rep(c2p, c));
        return ((1 + j2 + jq) as nat, c2p);
    }
    let c2 = c2p;
    let j2 = (j2 + jq) as nat;
    lemma_at(is, done, t, 0);
    lemma_s_ldr(is, c2, mem, 14, (d + 1) as u32);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_at(is, done, t, 1);
    lemma_s_cbx(is, c3, mem, 14, false, nx);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, (1 + j2) as nat, 1);
    lemma_then(is, c, c3, c4, mem, (2 + j2) as nat, 1);
    super::btscs::lemma_x1_more(is, c, mem, (1 + j2) as nat, c2);
    super::btscs::lemma_x1_more(is, c, mem, (2 + j2) as nat, c3);
    assert(kept_rep(c4, c));
    ((3 + j2) as nat, c4)
}

/// A lazy repeat's forward template at `q` (past its head's charge) steps
/// as `vm_run_c` does: `rep_start`'s run of the item to its minimum, short
/// of it to the backtrack routine; else on after the item, with the frame
/// of its counts left when it has any.
proof fn lemma_rep_lazy(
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
        p.insts@[cfg.pc] matches Inst::RepeatOne { mode, .. } && mode == RepeatMode::Lazy,
        // BT-X-rep part 2: a lazy `\X` repeat is btxgrep's.
        !(p.insts@[cfg.pc + 1] is ExtGrapheme),
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, c, mem, w.j),
{
    let k = cfg.pc;
    let q = c.m.pc;
    let pos = cfg.pos;
    let s = v.s;
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    lemma_rep_facts(is, p, l, k);
    let (min, max, mode) = rep_args(p.insts@[k]);
    let item = p.insts@[k + 1];
    let sets = l.ins[k + 1];
    let ln = ut_len(sets[0], l.ncl, l.bail) + pkw(l.ncl, l.bail, peeks(item, l.bail));
    let nx = q + 6 + ln + push_len(l);
    assert(body_insns(p, l, k, q) == rep_insns(q, l, k, mode, peeks(item, l.bail)));
    let (j0, c4) = lemma_lazy_pre(is, mem, p, l, v, c, st, k, q);
    if c4.m.pc == b3_pc() {
        return Way { j: j0, e: c4, nx: Nx::B3 };
    }
    let run = take_run(p, s, item, pos, min as nat);
    lemma_take_unit(p, l, item, sets, s, pos, min as nat);
    let f1 = (f - 1) as nat;
    let t = run_t(p, l, v, mem, cfg, st, f);
    lemma_vm_rep(p, l, v, mem, cfg, st, f);
    reveal(rep_quick_fail);
    let r = rep_start(p, s, k, pos, min, max, mode);
    lemma_vm_rep_cs(p, l, v, mem, cfg, r, st, f1);
    assert(rel_core(c4, mem, p, l, v, st));
    lemma_reads_rep(p, v, cfg, st, f, min, max, mode);
    lemma_reads_rep_c(p, v, cfg, r, st, f1);
    if run.0 < min {
        assert(r == RepNext::Fail);
        return Way { j: j0, e: c4, nx: Nx::Back(st, f1) };
    }
    lemma_rep_local_moves(p, k);
    lemma_take_bounds(p, s, item, pos, min as nat);
    assert(run.0 == min);
    let ch = rep_choice(k, run.1, run.1, min, max, mode);
    assert(r == RepNext::Go(run.1, ch));
    let cfg2 = moved(cfg, k + 2, run.1);
    // BT-scs: x1 kept through the run, the push and the branch on.
    super::btscs::lemma_x1_more(is, c, mem, j0, c4);
    if rep_data(min, max, mode) == 0 {
        assert(ch is None);
        let w2 = lemma_rep_cont(is, mem, p, l, v, c4, st, k, cfg2, f1);
        return lemma_way_after(is, mem, p, l, v, c, c4, j0, w2, t);
    }
    // Counts are left: `min < usize::MAX`, as the run took `min` units.
    let aux = if rep_max(max) == usize::MAX {
        usize::MAX as int
    } else {
        rep_max(max) - min
    };
    assert(ch == Some(crate::vm::spec::Choice::Rep(k, run.1, aux)));
    let y = moved(cfg, k, run.1);
    let (jp, c5) = lemma_rep_push(is, mem, p, l, v, c4, st, k, y, aux, q + 6 + ln);
    lemma_then(is, c, c4, c5, mem, j0, jp);
    super::btscs::lemma_x1_then(is, c, c4, mem, j0, jp);
    if c5.m.pc == bail_pc() {
        return Way { j: j0 + jp, e: c5, nx: Nx::Bail };
    }
    let st2 = st.push(ChoiceC::Rep(y, aux));
    assert(push_lift(st, ch, cfg) == st2);
    let w2 = lemma_rep_cont(is, mem, p, l, v, c5, st2, k, cfg2, f1);
    super::btscs::lemma_x1_more(is, c, mem, j0 + jp, c5);
    lemma_way_after(is, mem, p, l, v, c, c5, j0 + jp, w2, t)
}

/// A repeat's head steps as `vm_run_c` does: its charge, then its forward
/// template by its mode.
proof fn lemma_rep_head(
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
        at_head(c, mem, p, l, v, cfg, st, f),
        p.insts@[cfg.pc] is RepeatOne,
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
        // BT-scs: x1 is kept up to the landing but in a `\R` repeat or a
        // repeated literal (main's (A)).
        !(p.insts@[cfg.pc + 1] is AnyNewline) && !(p.insts@[cfg.pc + 1] is NlWide) && !(p.insts@[cfg.pc + 1] is ExtGrapheme) && !(p.insts@[cfg.pc + 1] is Literal)
            && !(p.insts@[cfg.pc + 1] is PropWide) ==> super::btscs::x1_kept(is, c, mem, w.j),
{
    let k = cfg.pc;
    lemma_heads_ge(is, p, l, k);
    lemma_charges(p, l, k);
    let (j0, c1) = lemma_head_charge(is, mem, p, l, v, c, cfg, st, f);
    if c1.m.pc == bail_pc() {
        assert(l.chg[k] > 0);
        return Way { j: j0, e: c1, nx: Nx::Bail };
    }
    let w1 = if p.insts@[k + 1] is AnyNewline {
        // A `\R` repeat (BT-R-rep).
        super::btnlrep::lemma_nlrep_code(is, p, l, k);
        super::btnlrep::lemma_nlrep_go(is, mem, p, l, v, c1, cfg, st, f)
    } else if p.insts@[k + 1] is NlWide {
        // A repeat of the view's UTF `\R` (BT-R-rep-utf).
        super::btnlu2::lemma_nlrepw_code(is, p, l, k);
        super::btnlu2::lemma_nlrepw_go(is, mem, p, l, v, c1, cfg, st, f)
    } else if p.insts@[k + 1] is ExtGrapheme {
        // A `\X` repeat (BT-X-rep).
        super::btxgrep::lemma_xgrep_code(is, p, l, k);
        super::btxgrep::lemma_xgrep_go(is, mem, p, l, v, c1, cfg, st, f)
    } else if super::btreplit::rlit_at(p, k) {
        // A repeated literal (BT-rep-lit).
        super::btreplit::lemma_rlit_code(is, p, l, k);
        super::btreplit::lemma_rlit_go(is, mem, p, l, v, c1, cfg, st, f)
    } else if super::btpropwr::pwrep_at(p, k) {
        // A possessive UTF property repeat (BT-propw).
        super::btpropwr::lemma_pwrep_code(is, p, l, k);
        super::btpropwr::lemma_pw_rep_go(is, mem, p, l, v, c1, cfg, st, f)
    } else if rep_args(p.insts@[k]).2 == RepeatMode::Lazy {
        lemma_rep_lazy(is, mem, p, l, v, c1, cfg, st, f)
    } else {
        lemma_rep_go(is, mem, p, l, v, c1, cfg, st, f)
    };
    lemma_then(is, c, c1, w1.e, mem, j0, w1.j);
    if !(p.insts@[k + 1] is AnyNewline) && !(p.insts@[k + 1] is NlWide) && !(p.insts@[k + 1] is ExtGrapheme) && !(p.insts@[k + 1] is Literal) && !(
    p.insts@[k + 1] is PropWide) {
        super::btscs::lemma_x1_then(is, c, c1, mem, j0, w1.j);
    }
    Way { j: j0 + w1.j, ..w1 }
}

// ---- The resume templates ----

/// A greedy repeat's resume template, in its parts: the charge, the give
/// back, the frame, the branch on.
proof fn lemma_resume_go_split(p: Program<u8>, l: BtLay, k: int)
    requires
        p.insts@[k] matches Inst::RepeatOne { mode, .. } && mode != RepeatMode::Lazy,
        !(p.insts@[k + 1] is AnyNewline),
        !(p.insts@[k + 1] is NlWide),
        !(p.insts@[k + 1] is ExtGrapheme),
        !super::btreplit::rlit_at(p, k),
        !super::btpropwr::pwrep_at(p, k),
    ensures
        ({
            let q0 = l.res[l.site[k]];
            let q = q0 + 2;
            let cont = q + 5 + push_len(l);
            resume_insns(p, l, k) == chg_insns(q0, 1) + seq![
                Insn::CmpReg { n: 2, m: 14 },
                bc(q + 1, Cond::Ls, bail_pc()),
                Insn::SubX2 { t: 2 },
                Insn::CmpReg { n: 2, m: 14 },
                bc(q + 4, Cond::Ls, cont),
            ] + push_insns(q + 5, l.site[k], l) + seq![b_to(cont, l.heads[k + 2])]
        }),
{
    reveal(resume_insns);
    let q0 = l.res[l.site[k]];
    let q = q0 + 2;
    let cont = q + 5 + push_len(l);
    let h = seq![
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 1, Cond::Ls, bail_pc()),
        Insn::SubX2 { t: 2 },
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 4, Cond::Ls, cont),
    ];
    let pp = push_insns(q + 5, l.site[k], l);
    let z = seq![b_to(cont, l.heads[k + 2])];
    assert(resume_insns(p, l, k) =~= chg_insns(q0, 1) + h + pp + z);
}

/// A lazy repeat's resume template, in its parts: the charge, the counts
/// left tested, the next item's unit test, a bounded repeat's count, the
/// frame, the branch on.
proof fn lemma_resume_lazy_split(p: Program<u8>, l: BtLay, k: int)
    requires
        p.insts@[k] matches Inst::RepeatOne { mode, .. } && mode == RepeatMode::Lazy,
        !(p.insts@[k + 1] is AnyNewline),
        !(p.insts@[k + 1] is NlWide),
        !(p.insts@[k + 1] is ExtGrapheme),
    ensures
        ({
            let q0 = l.res[l.site[k]];
            let q = q0 + 2;
            let ins = l.ins[k + 1][0];
            let u = ut_len(ins, l.ncl, l.bail);
            let ln = u + pkw(l.ncl, l.bail, peeks(p.insts@[k + 1], l.bail));
            let bounded = rep_args(p.insts@[k]).1 != u32::MAX;
            let p0 = q + 1 + ln + if bounded {
                2int
            } else {
                0int
            };
            let cont = p0 + push_len(l);
            resume_insns(p, l, k) == chg_insns(q0, 1) + seq![cbx(q, 14, false, bail_pc())] + ut_insns(
                q + 1,
                ins,
                l.ncl,
                l.bail,
                l.back,
            ) + pk_tail(q + 1 + u, l.ncl, l.bail, peeks(p.insts@[k + 1], l.bail)) + (if bounded {
                seq![Insn::SubImm { d: 14, n: 14, imm: 1 }, cbx(q + 2 + ln, 14, false, cont)]
            } else {
                seq![]
            }) + push_insns(p0, l.site[k], l) + seq![b_to(cont, l.heads[k + 2])]
        }),
{
    reveal(resume_insns);
    let q0 = l.res[l.site[k]];
    let q = q0 + 2;
    let ins = l.ins[k + 1][0];
    let u0 = ut_len(ins, l.ncl, l.bail);
    let pk = peeks(p.insts@[k + 1], l.bail);
    let ln = u0 + pkw(l.ncl, l.bail, pk);
    let bounded = rep_args(p.insts@[k]).1 != u32::MAX;
    let p0 = q + 1 + ln + if bounded {
        2int
    } else {
        0int
    };
    let cont = p0 + push_len(l);
    let h = seq![cbx(q, 14, false, bail_pc())];
    let u = ut_insns(q + 1, ins, l.ncl, l.bail, l.back);
    let pkc = pk_tail(q + 1 + u0, l.ncl, l.bail, pk);
    let bd = if bounded {
        seq![Insn::SubImm { d: 14, n: 14, imm: 1 }, cbx(q + 2 + ln, 14, false, cont)]
    } else {
        seq![]
    };
    let pp = push_insns(p0, l.site[k], l);
    let z = seq![b_to(cont, l.heads[k + 2])];
    assert(resume_insns(p, l, k) =~= chg_insns(q0, 1) + h + u + pkc + bd + pp + z);
}

/// A greedy repeat's resume template steps as `vm_back_c` does onto its
/// frame: its charge, then `rep_back`'s give back of one item, on there
/// with the frame kept while the run is above its floor.
proof fn lemma_resume_go(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    st: Seq<ChoiceC>,
    x: Config,
    aux: int,
    f: nat,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        at_resume_rep(c, mem, p, l, v, st, x, aux, f),
        rep_args(p.insts@[x.pc]).2 != RepeatMode::Lazy,
        !(p.insts@[x.pc + 1] is AnyNewline),
        !(p.insts@[x.pc + 1] is NlWide),
        !(p.insts@[x.pc + 1] is ExtGrapheme),
        !super::btreplit::rlit_at(p, x.pc),
        !super::btpropwr::pwrep_at(p, x.pc),
    ensures
        way_ok(is, mem, p, l, v, c, w, back_t(p, l, v, mem, st.push(ChoiceC::Rep(x, aux)), f)),
        l.bail ==> way_reads(p, v, w, reads_back(p, v, st.push(ChoiceC::Rep(x, aux)), f)),
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, c, mem, w.j),
{
    let k = x.pc;
    let pos = x.pos;
    lemma_rep_facts(is, p, l, k);
    let (min, max, mode) = rep_args(p.insts@[k]);
    let sidx = l.site[k];
    assert(mode == RepeatMode::Greedy);
    let q0 = l.res[sidx];
    let q = q0 + 2;
    let cont = q + 5 + push_len(l);
    assert(at_code(is, q0, resume_insns(p, l, l.sitek[sidx])));
    lemma_resume_go_split(p, l, k);
    let ch = chg_insns(q0, 1);
    let h = seq![
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 1, Cond::Ls, bail_pc()),
        Insn::SubX2 { t: 2 },
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 4, Cond::Ls, cont),
    ];
    let pp = push_insns(q + 5, sidx, l);
    let z = seq![b_to(cont, l.heads[k + 2])];
    lemma_at_code_split(is, q0, ch + h + pp, z);
    lemma_at_code_split(is, q0, ch + h, pp);
    lemma_at_code_split(is, q0, ch, h);
    lemma_snap_len(0, nv(l));
    let t = back_t(p, l, v, mem, st.push(ChoiceC::Rep(x, aux)), f);
    let (j1, c1) = lemma_charge(is, c, mem, q0, 1);
    if c1.m.pc == bail_pc() {
        return Way { j: j1, e: c1, nx: Nx::Bail };
    }
    let f1 = (f - 1) as nat;
    lemma_vm_back_rep(p, l, v, mem, st, x, aux, f);
    assert(rel_core(c1, mem, p, l, v, st));
    lemma_at(is, q, h, 0);
    lemma_s_cmpreg(is, c1, mem, 2, 14);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_at(is, q, h, 1);
    lemma_s_bc(is, c2, mem, Cond::Ls, bail_pc());
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, j1, 1);
    lemma_then(is, c, c2, c3, mem, j1 + 1, 1);
    // BT-scs: no word of the resume writes x1.
    super::btscs::lemma_x1_more(is, c, mem, j1, c1);
    super::btscs::lemma_x1_more(is, c, mem, j1 + 1, c2);
    if pos <= aux {
        return Way { j: j1 + 2, e: c3, nx: Nx::Bail };
    }
    lemma_at(is, q, h, 2);
    lemma_s_subx2(is, c3, mem);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_at(is, q, h, 3);
    lemma_s_cmpreg(is, c4, mem, 2, 14);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_at(is, q, h, 4);
    lemma_s_bc(is, c5, mem, Cond::Ls, cont);
    let c6 = exec_b(is, c5, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, j1 + 2, 1);
    lemma_then(is, c, c4, c5, mem, j1 + 3, 1);
    lemma_then(is, c, c5, c6, mem, j1 + 4, 1);
    super::btscs::lemma_x1_more(is, c, mem, j1 + 2, c3);
    super::btscs::lemma_x1_more(is, c, mem, j1 + 3, c4);
    super::btscs::lemma_x1_more(is, c, mem, j1 + 4, c5);
    // `rep_back`: one item back, a unit outside UTF mode.
    let b = pos - 1;
    let item = p.insts@[k + 1];
    assert(crate::vm::spec::give_back_spec(p, v.s, item, pos, aux) == Some(b));
    let rb = rep_back(p, v.s, k, pos, aux);
    let chb = if b > aux {
        Some(crate::vm::spec::Choice::Rep(k, b, aux))
    } else {
        None
    };
    assert(rb == RepNext::Go(b, chb));
    lemma_vm_rep_cs(p, l, v, mem, x, rb, st, f1);
    let cfg2 = moved(x, k + 2, b);
    assert(st.push(ChoiceC::Rep(x, aux)).drop_last() =~= st);
    lemma_reads_back(p, v, st.push(ChoiceC::Rep(x, aux)), f);
    lemma_reads_rep_c(p, v, x, rb, st, f1);
    assert(rel_core(c6, mem, p, l, v, st));
    super::btscs::lemma_x1_more(is, c, mem, j1 + 5, c6);
    if b <= aux {
        let w2 = lemma_rep_cont(is, mem, p, l, v, c6, st, k, cfg2, f1);
        return lemma_way_after(is, mem, p, l, v, c, c6, j1 + 5, w2, t);
    }
    let y = moved(x, k, b);
    let (jp, c7) = lemma_rep_push(is, mem, p, l, v, c6, st, k, y, aux, q + 5);
    lemma_then(is, c, c6, c7, mem, j1 + 5, jp);
    super::btscs::lemma_x1_then(is, c, c6, mem, j1 + 5, jp);
    if c7.m.pc == bail_pc() {
        return Way { j: j1 + 5 + jp, e: c7, nx: Nx::Bail };
    }
    let st2 = st.push(ChoiceC::Rep(y, aux));
    assert(push_lift(st, chb, x) == st2);
    let w2 = lemma_rep_cont(is, mem, p, l, v, c7, st2, k, cfg2, f1);
    super::btscs::lemma_x1_more(is, c, mem, j1 + 5 + jp, c7);
    lemma_way_after(is, mem, p, l, v, c, c7, j1 + 5 + jp, w2, t)
}

/// A lazy repeat's resume template steps as `vm_back_c` does onto its
/// frame: its charge, then `rep_back`'s next item, failing on when it does
/// not match, else on after it with the frame of the counts left, if any.
/// On a prover of its own: in the shared one it came near its rlimit
/// (BT-vars).
#[verifier::spinoff_prover]
proof fn lemma_resume_lazy(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    st: Seq<ChoiceC>,
    x: Config,
    aux: int,
    f: nat,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        at_resume_rep(c, mem, p, l, v, st, x, aux, f),
        rep_args(p.insts@[x.pc]).2 == RepeatMode::Lazy,
        // BT-X-rep part 2: a lazy `\X` repeat is btxgrep's.
        !(p.insts@[x.pc + 1] is ExtGrapheme),
    ensures
        way_ok(is, mem, p, l, v, c, w, back_t(p, l, v, mem, st.push(ChoiceC::Rep(x, aux)), f)),
        l.bail ==> way_reads(p, v, w, reads_back(p, v, st.push(ChoiceC::Rep(x, aux)), f)),
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, c, mem, w.j),
{
    // BT-propw: a lazy repeat is no possessive property repeat, which is
    // all this proof reads of `pwrep_at` (headroom).
    hide(super::btpropwr::pwrep_at);
    let k = x.pc;
    let pos = x.pos;
    assert(!super::btpropwr::pwrep_at(p, k)) by {
        reveal(super::btpropwr::pwrep_at);
    }
    lemma_rep_facts(is, p, l, k);
    let (min, max, mode) = rep_args(p.insts@[k]);
    let item = p.insts@[k + 1];
    let sets = l.ins[k + 1];
    let ins = sets[0];
    let n = l.ncl;
    let bb = l.bail;
    let pk = peeks(item, bb);
    let u0 = ut_len(ins, n, bb);
    let ln = u0 + pkw(n, bb, pk);
    let sidx = l.site[k];
    let q0 = l.res[sidx];
    let q = q0 + 2;
    let bounded = max != u32::MAX;
    let p0 = q + 1 + ln + if bounded {
        2int
    } else {
        0int
    };
    let cont = p0 + push_len(l);
    assert(at_code(is, q0, resume_insns(p, l, l.sitek[sidx])));
    lemma_resume_lazy_split(p, l, k);
    let ch = chg_insns(q0, 1);
    let h = seq![cbx(q, 14, false, bail_pc())];
    let u = ut_insns(q + 1, ins, n, bb, l.back);
    let pkc = pk_tail(q + 1 + u0, n, bb, pk);
    let bd = if bounded {
        seq![Insn::SubImm { d: 14, n: 14, imm: 1 }, cbx(q + 2 + ln, 14, false, cont)]
    } else {
        seq![]
    };
    let pp = push_insns(p0, sidx, l);
    let z = seq![b_to(cont, l.heads[k + 2])];
    super::btcert::lemma_pk_tail_len(q + 1 + u0, n, bb, pk);
    lemma_at_code_split(is, q0, ch + h + u + pkc + bd + pp, z);
    lemma_at_code_split(is, q0, ch + h + u + pkc + bd, pp);
    lemma_at_code_split(is, q0, ch + h + u + pkc, bd);
    lemma_at_code_split(is, q0, ch + h + u, pkc);
    lemma_at_code_split(is, q0, ch + h, u);
    lemma_at_code_split(is, q0, ch, h);
    lemma_ut_len(q + 1, ins, n, bb, l.back);
    lemma_snap_len(0, nv(l));
    let t = back_t(p, l, v, mem, st.push(ChoiceC::Rep(x, aux)), f);
    let (j1, c1) = lemma_charge(is, c, mem, q0, 1);
    if c1.m.pc == bail_pc() {
        return Way { j: j1, e: c1, nx: Nx::Bail };
    }
    let f1 = (f - 1) as nat;
    lemma_vm_back_rep(p, l, v, mem, st, x, aux, f);
    assert(rel_core(c1, mem, p, l, v, st));
    lemma_at(is, q, h, 0);
    lemma_s_cbx(is, c1, mem, 14, false, bail_pc());
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, j1, 1);
    // BT-scs: no word of the resume writes x1.
    super::btscs::lemma_x1_more(is, c, mem, j1, c1);
    if c1.m.x[14] == 0 {
        return Way { j: j1 + 1, e: c2, nx: Nx::Bail };
    }
    // `rep_back`: the next item.
    assert(ut_mem(c2, mem, n));
    lemma_ut(is, c2, mem, q + 1, ins, n, bb, l.back);
    if super::btrun::ut_bail(c2, mem, n, bb) {
        // BT-scs: the witness with x1 kept (`btscs::reach29x_any`).
        let j = choose|j: nat|
            #[trigger] exec_b(is, c2, mem, j) matches Some(d) && d.m.pc == b3_pc() && kept29(d, c2) && super::btscs::x1_kept(
                is,
                c2,
                mem,
                j,
            );
        let d = exec_b(is, c2, mem, j)->0;
        lemma_then(is, c, c2, d, mem, j1 + 1, j);
        super::btscs::lemma_x1_then(is, c, c2, mem, j1 + 1, j);
        return Way { j: j1 + 1 + j, e: d, nx: Nx::B3 };
    }
    lemma_unit(p, l, item, sets, v.s, pos);
    if pos < v.s.len() {
        assert(!in_b(l, v.s[pos] as int));
    }
    let rb = rep_back(p, v.s, k, pos, aux);
    lemma_vm_rep_cs(p, l, v, mem, x, rb, st, f1);
    assert(st.push(ChoiceC::Rep(x, aux)).drop_last() =~= st);
    lemma_reads_back(p, v, st.push(ChoiceC::Rep(x, aux)), f);
    lemma_reads_rep_c(p, v, x, rb, st, f1);
    if !ut_pass(c2, mem, ins) {
        assert(l.bail ==> item_reads(p, v.s, pos, item));
        assert(rb == RepNext::Fail);
        // BT-scs: the witness with x1 kept (`btscs::reach29x`).
        let j = choose|j: nat|
            #![trigger exec_b(is, c2, mem, j), super::btscs::x1_kept(is, c2, mem, j)]
            exec_b(is, c2, mem, j) matches Some(d) && d.m.pc == l.back && d.m.x[2] == pos && kept29(d, c2)
                && super::btscs::x1_kept(is, c2, mem, j);
        let d = exec_b(is, c2, mem, j)->0;
        lemma_then(is, c, c2, d, mem, j1 + 1, j);
        super::btscs::lemma_x1_then(is, c, c2, mem, j1 + 1, j);
        assert(rel_core(d, mem, p, l, v, st));
        return Way { j: j1 + 1 + j, e: d, nx: Nx::Back(st, f1) };
    }
    let e = pos + 1;
    // BT-scs: the witness with x1 kept (`btscs::reach29x`).
    let j = choose|j: nat|
        #[trigger] exec_b(is, c2, mem, j) matches Some(d) && d.m.pc == q + 1 + u0 && d.m.x[2] == e && kept29(d, c2)
            && super::btscs::x1_kept(is, c2, mem, j);
    let d = exec_b(is, c2, mem, j)->0;
    lemma_then(is, c, c2, d, mem, j1 + 1, j);
    super::btscs::lemma_x1_then(is, c, c2, mem, j1 + 1, j);
    assert(rel_core(d, mem, p, l, v, st));
    let w2 = lemma_resume_lazy_peek(is, mem, p, l, v, d, st, x, aux, f1);
    lemma_then(is, c, d, w2.e, mem, (j1 + 1 + j) as nat, w2.j);
    super::btscs::lemma_x1_then(is, c, d, mem, (j1 + 1 + j) as nat, w2.j);
    if !(w2.nx is B3) {
        assert(l.bail ==> item_reads(p, v.s, pos, item));
        let chb = lazy_ch(k, e, aux);
        assert(rb == RepNext::Go(e, chb));
    }
    Way { j: (j1 + 1 + j + w2.j) as nat, ..w2 }
}

/// A lazy repeat's resume template past its next item's unit test, at
/// `d`: `.`'s peek at the unit after the item (`btsim::pk_tail`), then on
/// as [`lemma_resume_lazy_on`] says.
#[verifier::spinoff_prover]
proof fn lemma_resume_lazy_peek(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    d: Bm,
    st: Seq<ChoiceC>,
    x: Config,
    aux: int,
    f1: nat,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        rel_core(d, mem, p, l, v, st),
        0 <= x.pc < p.insts@.len(),
        p.insts@[x.pc] is RepeatOne,
        0 <= l.site[x.pc] < nsites(l),
        rep_args(p.insts@[x.pc]).2 == RepeatMode::Lazy,
        // BT-X-rep part 2: a lazy `\X` repeat is btxgrep's.
        !(p.insts@[x.pc + 1] is ExtGrapheme),
        d.m.pc == l.res[l.site[x.pc]] + 3 + ut_len(l.ins[x.pc + 1][0], l.ncl, l.bail),
        0 <= x.pos,
        d.m.x[2] == x.pos + 1,
        x.pos + 1 <= v.s.len(),
        vars_enc(d.blk, l, x),
        rep_word(p.insts@[x.pc], aux, d.m.x[14]),
        d.m.x[14] != 0,
        w32(d.m.x[8]) <= f1,
    ensures
        exec_b(is, d, mem, w.j) == Some(w.e),
        super::btnative::lands(
            is,
            mem,
            p,
            l,
            v,
            w.e,
            w.nx,
            run_t(p, l, v, mem, moved(x, x.pc + 2, x.pos + 1), push_lift(st, lazy_ch(x.pc, x.pos + 1, aux), x), f1),
        ),
        w.nx is B3 || w.nx is Bail || w.nx == Nx::Head(
            moved(x, x.pc + 2, x.pos + 1),
            push_lift(st, lazy_ch(x.pc, x.pos + 1, aux), x),
            f1,
        ),
        !(w.nx is B3) && peeks(p.insts@[x.pc + 1], l.bail) && l.bail ==> ascii_at(mem.subj, x.pos + 1),
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, d, mem, w.j),
{
    let k = x.pc;
    lemma_rep_facts(is, p, l, k);
    let ins = l.ins[k + 1][0];
    let n = l.ncl;
    let bb = l.bail;
    let pk = peeks(p.insts@[k + 1], bb);
    let u0 = ut_len(ins, n, bb);
    let ln = u0 + pkw(n, bb, pk);
    let sidx = l.site[k];
    let q0 = l.res[sidx];
    let q = q0 + 2;
    assert(at_code(is, q0, resume_insns(p, l, l.sitek[sidx])));
    lemma_resume_lazy_split(p, l, k);
    let ch = chg_insns(q0, 1);
    let h = seq![cbx(q, 14, false, bail_pc())];
    let u = ut_insns(q + 1, ins, n, bb, l.back);
    let pkc = pk_tail(q + 1 + u0, n, bb, pk);
    super::btcert::lemma_pk_tail_len(q + 1 + u0, n, bb, pk);
    lemma_at_code_split(is, q0, ch + h + u, pkc);
    lemma_ut_len(q + 1, ins, n, bb, l.back);
    let (jq, dq) = lemma_run_peek(is, d, mem, l, q + 1 + u0, q + 1 + ln, pk);
    if dq.m.pc == b3_pc() {
        return Way { j: jq, e: dq, nx: Nx::B3 };
    }
    super::btnative::lemma_core_vars(d, dq, mem, p, l, v, st);
    let w2 = lemma_resume_lazy_on(is, mem, p, l, v, dq, st, x, aux, f1);
    lemma_then(is, d, dq, w2.e, mem, jq, w2.j);
    super::btscs::lemma_x1_then(is, d, dq, mem, jq, w2.j);
    Way { j: jq + w2.j, ..w2 }
}

/// A lazy repeat's counts left after one more item: `usize::MAX` stays
/// so, else one fewer.
pub(crate) open spec fn lazy_more(aux: int) -> int {
    if aux == usize::MAX as int {
        aux
    } else {
        aux - 1
    }
}

/// The choice point a lazy repeat at `k` keeps after one more item, ending
/// at `e`: while counts are left.
pub(crate) open spec fn lazy_ch(k: int, e: int, aux: int) -> Option<crate::vm::spec::Choice> {
    if lazy_more(aux) > 0 {
        Some(crate::vm::spec::Choice::Rep(k, e, lazy_more(aux)))
    } else {
        None
    }
}

/// A lazy repeat's resume template past its next item's unit test, at
/// `d`: a bounded repeat's count one fewer, then the frame of the counts
/// left when there are any, and on after the item. On a prover of its
/// own (verus/RLIMIT): on a shared one it reached 65.6%.
#[verifier::spinoff_prover]
proof fn lemma_resume_lazy_on(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    d: Bm,
    st: Seq<ChoiceC>,
    x: Config,
    aux: int,
    f1: nat,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        rel_core(d, mem, p, l, v, st),
        0 <= x.pc < p.insts@.len(),
        p.insts@[x.pc] is RepeatOne,
        rep_args(p.insts@[x.pc]).2 == RepeatMode::Lazy,
        // BT-X-rep part 2: a lazy `\X` repeat is btxgrep's.
        !(p.insts@[x.pc + 1] is ExtGrapheme),
        d.m.pc == l.res[l.site[x.pc]] + 3 + ut_len(l.ins[x.pc + 1][0], l.ncl, l.bail) + pkw(
            l.ncl,
            l.bail,
            peeks(p.insts@[x.pc + 1], l.bail),
        ),
        0 <= x.pos,
        d.m.x[2] == x.pos + 1,
        x.pos + 1 <= v.s.len(),
        vars_enc(d.blk, l, x),
        rep_word(p.insts@[x.pc], aux, d.m.x[14]),
        d.m.x[14] != 0,
        w32(d.m.x[8]) <= f1,
    ensures
        way_ok(
            is,
            mem,
            p,
            l,
            v,
            d,
            w,
            run_t(p, l, v, mem, moved(x, x.pc + 2, x.pos + 1), push_lift(st, lazy_ch(x.pc, x.pos + 1, aux), x), f1),
        ),
        w.nx is Bail || w.nx == Nx::Head(moved(x, x.pc + 2, x.pos + 1), push_lift(st, lazy_ch(x.pc, x.pos + 1, aux), x), f1),
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, d, mem, w.j),
{
    let k = x.pc;
    let e = x.pos + 1;
    lemma_rep_facts(is, p, l, k);
    let (min, max, mode) = rep_args(p.insts@[k]);
    let ins = l.ins[k + 1][0];
    let n = l.ncl;
    let bb = l.bail;
    let pk = peeks(p.insts@[k + 1], bb);
    let u0 = ut_len(ins, n, bb);
    let ln = u0 + pkw(n, bb, pk);
    let sidx = l.site[k];
    let q0 = l.res[sidx];
    let q = q0 + 2;
    let bounded = max != u32::MAX;
    let p0 = q + 1 + ln + if bounded {
        2int
    } else {
        0int
    };
    let cont = p0 + push_len(l);
    assert(at_code(is, q0, resume_insns(p, l, l.sitek[sidx])));
    lemma_resume_lazy_split(p, l, k);
    let ch = chg_insns(q0, 1);
    let h = seq![cbx(q, 14, false, bail_pc())];
    let u = ut_insns(q + 1, ins, n, bb, l.back);
    let pkc = pk_tail(q + 1 + u0, n, bb, pk);
    let bd = if bounded {
        seq![Insn::SubImm { d: 14, n: 14, imm: 1 }, cbx(q + 2 + ln, 14, false, cont)]
    } else {
        seq![]
    };
    let pp = push_insns(p0, sidx, l);
    let z = seq![b_to(cont, l.heads[k + 2])];
    super::btcert::lemma_pk_tail_len(q + 1 + u0, n, bb, pk);
    lemma_at_code_split(is, q0, ch + h + u + pkc + bd + pp, z);
    lemma_at_code_split(is, q0, ch + h + u + pkc + bd, pp);
    lemma_at_code_split(is, q0, ch + h + u + pkc, bd);
    lemma_ut_len(q + 1, ins, n, bb, l.back);
    lemma_snap_len(0, nv(l));
    let more = lazy_more(aux);
    let chb = lazy_ch(k, e, aux);
    let t = run_t(p, l, v, mem, moved(x, k + 2, e), push_lift(st, chb, x), f1);
    let cfg2 = moved(x, k + 2, e);
    let y = moved(x, k, e);
    let st2 = st.push(ChoiceC::Rep(y, more));
    if bounded {
        lemma_at(is, q + 1 + ln, bd, 0);
        lemma_s_subimm(is, d, mem, 14, 14, 1);
        let d1 = exec_b(is, d, mem, 1)->0;
        lemma_at(is, q + 1 + ln, bd, 1);
        lemma_s_cbx(is, d1, mem, 14, false, cont);
        let d2 = exec_b(is, d1, mem, 1)->0;
        lemma_then(is, d, d1, d2, mem, 1, 1);
        assert(rel_core(d2, mem, p, l, v, st));
        // BT-scs: no word here writes x1.
        super::btscs::lemma_x1_more(is, d, mem, 1, d1);
        super::btscs::lemma_x1_more(is, d, mem, 2, d2);
        if more == 0 {
            let w2 = lemma_rep_cont(is, mem, p, l, v, d2, st, k, cfg2, f1);
            return lemma_way_after(is, mem, p, l, v, d, d2, 2, w2, t);
        }
        let w3 = lemma_resume_lazy_tail(is, mem, p, l, v, d2, st, x, aux, f1, p0);
        super::btscs::lemma_x1_then(is, d, d2, mem, 2, w3.j);
        lemma_way_after(is, mem, p, l, v, d, d2, 2, w3, t)
    } else {
        lemma_resume_lazy_tail(is, mem, p, l, v, d, st, x, aux, f1, p0)
    }
}

/// [`lemma_resume_lazy_on`] from the frame's push at `p0`, at `d`, with
/// counts left: the frame, then on after the item. On a prover of its own
/// (headroom, BT-link S2).
#[verifier::spinoff_prover]
proof fn lemma_resume_lazy_tail(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    d: Bm,
    st: Seq<ChoiceC>,
    x: Config,
    aux: int,
    f1: nat,
    p0: int,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        rel_core(d, mem, p, l, v, st),
        0 <= x.pc,
        x.pc + 2 < p.insts@.len(),
        p.insts@[x.pc] is RepeatOne,
        l.chg[x.pc + 2] > 0,
        0 <= l.site[x.pc] < nsites(l),
        l.sitek[l.site[x.pc]] == x.pc,
        at_code(is, p0, push_insns(p0, l.site[x.pc], l)),
        at_code(is, p0 + push_len(l), seq![b_to(p0 + push_len(l), l.heads[x.pc + 2])]),
        place(p0 + push_len(l)),
        d.m.pc == p0,
        0 <= x.pos,
        x.pos + 1 <= v.s.len(),
        d.m.x[2] == x.pos + 1,
        vars_enc(d.blk, l, x),
        lazy_more(aux) > 0,
        rep_word(p.insts@[x.pc], lazy_more(aux), d.m.x[14]),
        w32(d.m.x[8]) <= f1,
    ensures
        way_ok(
            is,
            mem,
            p,
            l,
            v,
            d,
            w,
            run_t(p, l, v, mem, moved(x, x.pc + 2, x.pos + 1), push_lift(st, lazy_ch(x.pc, x.pos + 1, aux), x), f1),
        ),
        w.nx is Bail || w.nx == Nx::Head(moved(x, x.pc + 2, x.pos + 1), push_lift(st, lazy_ch(x.pc, x.pos + 1, aux), x), f1),
        super::btscs::x1_kept(is, d, mem, w.j),
{
    let k = x.pc;
    let e = x.pos + 1;
    let more = lazy_more(aux);
    let chb = lazy_ch(k, e, aux);
    let t = run_t(p, l, v, mem, moved(x, k + 2, e), push_lift(st, chb, x), f1);
    let cfg2 = moved(x, k + 2, e);
    let y = moved(x, k, e);
    let st2 = st.push(ChoiceC::Rep(y, more));
    let (jp, d3) = lemma_rep_push(is, mem, p, l, v, d, st, k, y, more, p0);
    if d3.m.pc == bail_pc() {
        return Way { j: jp, e: d3, nx: Nx::Bail };
    }
    assert(push_lift(st, chb, x) == st2);
    let w2 = lemma_rep_cont(is, mem, p, l, v, d3, st2, k, cfg2, f1);
    super::btscs::lemma_x1_more(is, d, mem, jp, d3);
    lemma_way_after(is, mem, p, l, v, d, d3, jp, w2, t)
}

// ---- The premise ----

/// [`reps_sim`] holds of every program the code holds the templates of:
/// each repeat's head ([`lemma_rep_head`]) and resume template
/// ([`lemma_resume_go`], [`lemma_resume_lazy`]) takes a step of the
/// relation standing for the VM's term.
pub(crate) proof fn lemma_reps_sim(is: Seq<Insn>, mem: BMem, p: Program<u8>, l: BtLay, v: AttemptView<u8>)
    requires
        bt_code(is, p, l),
    ensures
        reps_sim(is, mem, p, l, v),
{
    assert forall|c: Bm, cfg: Config, st: Seq<ChoiceC>, f: nat|
        #[trigger] at_head(c, mem, p, l, v, cfg, st, f) && p.insts@[cfg.pc] is RepeatOne implies super::btnative::leads(
            is,
            mem,
            p,
            l,
            v,
            c,
            run_t(p, l, v, mem, cfg, st, f),
            reads_ascii(p, v, cfg, st, f),
        ) by {
        let w = lemma_rep_head(is, mem, p, l, v, c, cfg, st, f);
        assert(way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)));
        assert(l.bail ==> way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)));
    }
    assert forall|c: Bm, st: Seq<ChoiceC>, x: Config, aux: int, f: nat|
        #[trigger] at_resume_rep(c, mem, p, l, v, st, x, aux, f) implies super::btnative::leads(
            is,
            mem,
            p,
            l,
            v,
            c,
            back_t(p, l, v, mem, st.push(ChoiceC::Rep(x, aux)), f),
            reads_back(p, v, st.push(ChoiceC::Rep(x, aux)), f),
        ) by {
        let w = if p.insts@[x.pc + 1] is AnyNewline {
            // A `\R` repeat (BT-R-rep).
            super::btnlrep::lemma_nlrep_code(is, p, l, x.pc);
            super::btnlrep::lemma_nlrep_resume(is, mem, p, l, v, c, st, x, aux, f)
        } else if p.insts@[x.pc + 1] is NlWide {
            // A repeat of the view's UTF `\R` (BT-R-rep-utf).
            super::btnlu2::lemma_nlrepw_code(is, p, l, x.pc);
            super::btnlu2::lemma_nlrepw_resume(is, mem, p, l, v, c, st, x, aux, f)
        } else if p.insts@[x.pc + 1] is ExtGrapheme {
            // A `\X` repeat (BT-X-rep).
            super::btxgrep::lemma_xgrep_code(is, p, l, x.pc);
            super::btxgrep::lemma_xgrep_resume(is, mem, p, l, v, c, st, x, aux, f)
        } else if super::btreplit::rlit_at(p, x.pc) {
            // A repeated literal (BT-rep-lit).
            super::btreplit::lemma_rlit_code(is, p, l, x.pc);
            super::btreplit::lemma_rlit_resume(is, mem, p, l, v, c, st, x, aux, f)
        } else if rep_args(p.insts@[x.pc]).2 == RepeatMode::Lazy {
            lemma_resume_lazy(is, mem, p, l, v, c, st, x, aux, f)
        } else {
            // A possessive UTF property repeat has no site (BT-propw).
            if super::btpropwr::pwrep_at(p, x.pc) {
                super::btpropwr::lemma_pwrep_code(is, p, l, x.pc);
            }
            lemma_resume_go(is, mem, p, l, v, c, st, x, aux, f)
        };
        assert(way_ok(is, mem, p, l, v, c, w, back_t(p, l, v, mem, st.push(ChoiceC::Rep(x, aux)), f)));
        assert(l.bail ==> way_reads(p, v, w, reads_back(p, v, st.push(ChoiceC::Rep(x, aux)), f)));
    }
}

/// [`lemma_reps_sim`]'s ways keep x1 up to their landings, but a `\R`
/// repeat's (`btscs::reps_x1`; BT-scs, main's (A)).
pub(crate) proof fn lemma_reps_x1(is: Seq<Insn>, mem: BMem, p: Program<u8>, l: BtLay, v: AttemptView<u8>)
    requires
        bt_code(is, p, l),
    ensures
        super::btscs::reps_x1(is, mem, p, l, v),
{
    assert forall|c: Bm, cfg: Config, st: Seq<ChoiceC>, f: nat|
        #[trigger] at_head(c, mem, p, l, v, cfg, st, f) && p.insts@[cfg.pc] is RepeatOne && !(
        p.insts@[cfg.pc + 1] is AnyNewline) && !(p.insts@[cfg.pc + 1] is NlWide) && !(p.insts@[cfg.pc + 1] is ExtGrapheme) && !(p.insts@[cfg.pc + 1] is Literal)
        && !(p.insts@[cfg.pc + 1] is PropWide) implies exists|w: Way|
        #[trigger] way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)) && (l.bail ==> way_reads(
            p,
            v,
            w,
            reads_ascii(p, v, cfg, st, f),
        )) && super::btscs::x1_kept(is, c, mem, w.j) by {
        let w = lemma_rep_head(is, mem, p, l, v, c, cfg, st, f);
        assert(way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)));
    }
    assert forall|c: Bm, st: Seq<ChoiceC>, x: Config, aux: int, f: nat|
        #[trigger] at_resume_rep(c, mem, p, l, v, st, x, aux, f) && !(p.insts@[x.pc + 1] is AnyNewline) && !(
        p.insts@[x.pc + 1] is NlWide) && !(p.insts@[x.pc + 1] is ExtGrapheme) && !(p.insts@[x.pc + 1] is Literal) implies exists|w: Way|
        #[trigger] way_ok(is, mem, p, l, v, c, w, back_t(p, l, v, mem, st.push(ChoiceC::Rep(x, aux)), f)) && (l.bail
            ==> way_reads(p, v, w, reads_back(p, v, st.push(ChoiceC::Rep(x, aux)), f))) && super::btscs::x1_kept(
            is,
            c,
            mem,
            w.j,
        ) by {
        let w = if rep_args(p.insts@[x.pc]).2 == RepeatMode::Lazy {
            lemma_resume_lazy(is, mem, p, l, v, c, st, x, aux, f)
        } else {
            // A possessive UTF property repeat has no site (BT-propw).
            if super::btpropwr::pwrep_at(p, x.pc) {
                super::btpropwr::lemma_pwrep_code(is, p, l, x.pc);
            }
            lemma_resume_go(is, mem, p, l, v, c, st, x, aux, f)
        };
        assert(way_ok(is, mem, p, l, v, c, w, back_t(p, l, v, mem, st.push(ChoiceC::Rep(x, aux)), f)));
    }
}

} // verus!
