//! JS3' for the backtracking profile, the one-step lookaround template
//! (BT2a, docs/jit.md section 3.5): a `LookStart` that `spec::look1_at`
//! takes steps as the VM spec's state-model run does (`vm_run_c`'s look1
//! arm, VS-look).
//!
//! - The template's words ([`look_len`], [`lemma_look_len`]), from the
//!   layout's sizes, as the validator lays the heads out.
//! - The run ([`lemma_look_step`]): the cursor x15 is put at the position
//!   (ahead) or `len` units back (behind, to the verdict's no where that is
//!   below the floor word), the body's unit tests read from it
//!   ([`lemma_lunits`], each [`lemma_lut`], btrun's unit test with the
//!   cursor for the position), and the branch on lands at the head past
//!   the `LookEnd` where `spec::look1_holds` says, else at the backtrack
//!   routine, the position as it was: `vm_run_c`'s look1 arm
//!   (`spec::lemma_run_c_look1`). A lookbehind's cursor below the
//!   window's start wraps past its end, which the first unit test (the
//!   body has one, `btsim::item_ok`) turns away. A `LookEnd`'s head is the
//!   bail exit.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btenc::B_FLOOR;
#[cfg(verus_keep_ghost)]
use super::btnative::{
    Nx, Way, at_back, at_body, at_head, lemma_body_code, lemma_charges, lemma_core_vars,
    lemma_moved_vars, way_ok, way_reads,
};
#[cfg(verus_keep_ghost)]
use super::btref::{lemma_s_addimm, lemma_s_ldrb};
#[cfg(verus_keep_ghost)]
use super::btrun::{
    kept29, lemma_at, lemma_bchk, lemma_chain, lemma_chain_len, lemma_count_all, lemma_count_split,
    lemma_exec_b_split, lemma_item_spec, lemma_s, lemma_s_b, lemma_s_bc, lemma_s_class,
    lemma_s_cmpreg, lemma_s_ldr, lemma_then, place, reach29, regs_ok, units_bail, units_hold,
};
#[cfg(verus_keep_ghost)]
use super::btsim::{
    BMem, Bm, b_to, b3_pc, bail_pc, bc, bchk, body_insns, bt_code, chain_insns, exec_b, gset, in_b,
    inst_ok, item_ok, item_units, sets_ok, unit_ok,
};
#[cfg(verus_keep_ghost)]
use super::btsim::{BtLay, bk};
#[cfg(verus_keep_ghost)]
use super::btsim::{count_eq, look_at_insns, look_insns, lunits_insns, lut_insns, takes, ut_len};
#[cfg(verus_keep_ghost)]
use super::btutf::{lemma_reads_look1, look_body_reads, look_reads, reads_ascii};
#[cfg(verus_keep_ghost)]
use super::btvalidate::units_len;
#[cfg(verus_keep_ghost)]
use super::check::{Cond, Insn, Mach, m64};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
#[cfg(verus_keep_ghost)]
use crate::vm::prog::{Inst, Look, LookKind, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    AttemptView, ChoiceC, Config, lemma_run_cs_look1, local_item_spec, look1_at, look1_holds,
    moved, vm_back_cs,
};

verus! {

/// The words of where a one-step lookaround `look` puts the cursor
/// ([`look_at_insns`]), with the bail class `bb` of the map's `n`.
pub(crate) open spec fn look_at_len(look: Look, n: int, bb: bool, w: bool) -> int {
    match look.kind {
        LookKind::Behind { .. } => if bb {
            if w {
                4 + super::btlookn::wguard_len(look.kind->Behind_max as int, n)
            } else {
                6 + ut_len(gset(n), n, bb)
            }
        } else {
            4int
        },
        _ => 1int,
    }
}

/// The words of the one-step lookaround `look`'s template past its head's
/// charge ([`look_insns`]), its body's class sets `sets` of the map's `n`:
/// where the cursor is put, the body's unit tests, and the branch on.
pub(crate) open spec fn look_len(look: Look, sets: Seq<Seq<bool>>, n: int, bb: bool, w: bool) -> int {
    look_at_len(look, n, bb, w) + units_len(sets, 0, n, bb) + 1
}

/// [`lut_insns`]' words are a unit test's ([`ut_len`]): the same
/// operations on the cursor in place of the position.
pub(crate) proof fn lemma_lut_len(q: int, ins: Seq<bool>, n: int, bb: bool, fail: int)
    requires
        0 <= n,
    ensures
        lut_insns(q, ins, n, bb, fail).len() == ut_len(ins, n, bb),
{
    reveal(lut_insns);
    super::btrep::lemma_ut_len(0, ins, n, bb, 0);
    super::btrun::lemma_count_split(ins, 0, n);
    super::btsim::lemma_bchk_len(q + 4, n, bb);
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
        let h = q + 4 + bk(bb);
        super::btrun::lemma_chain_len(h, ins, take, 0, n, if take {
            h + 2 * m + x
        } else {
            fail
        });
    }
}

/// [`lunits_insns`]' words are [`units_len`].
pub(crate) proof fn lemma_lunits_len(q: int, sets: Seq<Seq<bool>>, j: int, n: int, bb: bool, fail: int)
    requires
        0 <= n,
    ensures
        lunits_insns(q, sets, j, n, bb, fail).len() == units_len(sets, j, n, bb),
    decreases sets.len() - j,
{
    if 0 <= j < sets.len() {
        lemma_lut_len(q, sets[j], n, bb, fail);
        let t = lut_insns(q, sets[j], n, bb, fail);
        lemma_lunits_len(q + t.len(), sets, j + 1, n, bb, fail);
    }
}

/// [`look_at_insns`]' words are [`look_at_len`].
pub(crate) proof fn lemma_look_at_len(q: int, look: Look, no: int, n: int, bb: bool, w: bool)
    requires
        0 <= n,
    ensures
        look_at_insns(
            q,
            match look.kind {
                LookKind::Behind { max, .. } => Some(max),
                _ => None,
            },
            no,
            n,
            bb,
            w,
        ).len() == look_at_len(look, n, bb, w),
{
    reveal(super::btsim::look_at_insns);
    if bb {
        lemma_lut_len(q + 5, gset(n), n, bb, no);
        if let LookKind::Behind { max, .. } = look.kind {
            super::btlookn::lemma_wguard(q + 4, max, n, no);
        }
    }
}

/// [`look_insns`]' words at a `LookStart` are [`look_len`], and one at a
/// `LookEnd`.
pub(crate) proof fn lemma_look_len(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is LookStart || p.insts@[k] is LookEnd,
        super::btsim::look1_part(p, k),
        0 <= l.ncl,
    ensures
        look_insns(p, l, k, q).len() == match p.insts@[k] {
            Inst::LookStart { look, .. } => look_len(look, l.ins[k + 1], l.ncl, l.bail, super::btlookn::look1_wide(p, k)),
            _ => 1int,
        },
{
    match p.insts@[k] {
        Inst::LookStart { look, .. } => {
            let behind = match look.kind {
                LookKind::Behind { max, .. } => Some(max),
                _ => None,
            };
            let cont = l.heads[k + 3];
            let no = if look.negated {
                cont
            } else {
                l.back
            };
            let a = look_at_insns(q, behind, no, l.ncl, l.bail, super::btlookn::look1_wide(p, k));
            lemma_look_at_len(q, look, no, l.ncl, l.bail, super::btlookn::look1_wide(p, k));
            lemma_lunits_len(q + a.len(), l.ins[k + 1], 0, l.ncl, l.bail, no);
        },
        _ => {},
    }
}

// ---- The run ----

/// `d` is `c` but for the cursor x15, the unit and its class (x9), the
/// floor word's copy (x11) and the flags: what the template writes.
pub(crate) open spec fn kc(d: Bm, c: Bm) -> bool {
    &&& regs_ok(d.m)
    &&& forall|r: int| 0 <= r < 32 && r != 9 && r != 11 && r != 15 ==> #[trigger] d.m.x[r] == c.m.x[r]
    &&& d.blk == c.blk
    &&& d.fr == c.fr
}

/// From `c` the code reaches `to` with the cursor at `cur`, writing only
/// what [`kc`] allows, x1 kept up to the state reached (BT-scs, #2047:
/// `btscs::x1_kept`).
pub(crate) open spec fn creach(is: Seq<Insn>, c: Bm, mem: BMem, to: int, cur: int) -> bool {
    exists|k: nat| #[trigger] exec_b(is, c, mem, k) matches Some(d) && d.m.pc == to && d.m.x[15] == cur && kc(d, c)
        && super::btscs::x1_kept(is, c, mem, k)
}

/// [`creach`] with the cursor anywhere.
pub(crate) open spec fn creach_any(is: Seq<Insn>, c: Bm, mem: BMem, to: int) -> bool {
    exists|k: nat| #[trigger] exec_b(is, c, mem, k) matches Some(d) && d.m.pc == to && kc(d, c) && super::btscs::x1_kept(
        is, c, mem, k)
}

/// `c` reaches where it is.
pub(crate) proof fn lemma_creach_here(is: Seq<Insn>, c: Bm, mem: BMem)
    requires
        regs_ok(c.m),
    ensures
        creach(is, c, mem, c.m.pc, c.m.x[15]),
        creach_any(is, c, mem, c.m.pc),
{
    assert(exec_b(is, c, mem, 0) == Some(c));
    assert(super::btscs::x1_kept(is, c, mem, 0));
}

/// A reach with the cursor known is one with it anywhere.
proof fn lemma_creach_any_of(is: Seq<Insn>, c: Bm, mem: BMem, to: int, cur: int)
    requires
        creach(is, c, mem, to, cur),
    ensures
        creach_any(is, c, mem, to),
{
    let k = choose|k: nat| #[trigger] exec_b(is, c, mem, k) matches Some(d) && d.m.pc == to && d.m.x[15] == cur && kc(d, c)
        && super::btscs::x1_kept(is, c, mem, k);
    assert(exec_b(is, c, mem, k) matches Some(d) && d.m.pc == to && kc(d, c) && super::btscs::x1_kept(is, c, mem, k));
}

/// `k` steps from `c` to `d`, [`kc`] of `c`, then a reach from `d`, is a
/// reach from `c`.
pub(crate) proof fn lemma_creach_after(is: Seq<Insn>, c: Bm, d: Bm, mem: BMem, k: nat, to: int, cur: int)
    requires
        exec_b(is, c, mem, k) == Some(d),
        kc(d, c),
        super::btscs::x1_kept(is, c, mem, k),
        creach(is, d, mem, to, cur),
    ensures
        creach(is, c, mem, to, cur),
{
    let j = choose|j: nat| #[trigger] exec_b(is, d, mem, j) matches Some(e) && e.m.pc == to && e.m.x[15] == cur && kc(e, d)
        && super::btscs::x1_kept(is, d, mem, j);
    lemma_exec_b_split(is, c, mem, k, j);
    let e = exec_b(is, d, mem, j)->0;
    assert(exec_b(is, c, mem, k + j) == Some(e));
    assert(kc(e, c));
    super::btscs::lemma_x1_then(is, c, d, mem, k, j);
}

/// [`lemma_creach_after`] for [`creach_any`].
pub(crate) proof fn lemma_creach_any_after(is: Seq<Insn>, c: Bm, d: Bm, mem: BMem, k: nat, to: int)
    requires
        exec_b(is, c, mem, k) == Some(d),
        kc(d, c),
        super::btscs::x1_kept(is, c, mem, k),
        creach_any(is, d, mem, to),
    ensures
        creach_any(is, c, mem, to),
{
    let j = choose|j: nat| #[trigger] exec_b(is, d, mem, j) matches Some(e) && e.m.pc == to && kc(e, d)
        && super::btscs::x1_kept(is, d, mem, j);
    lemma_exec_b_split(is, c, mem, k, j);
    let e = exec_b(is, d, mem, j)->0;
    assert(exec_b(is, c, mem, k + j) == Some(e));
    assert(kc(e, c));
    super::btscs::lemma_x1_then(is, c, d, mem, k, j);
}

/// A btrun reach with the position kept writes only x9 and the flags: a
/// reach with the cursor kept.
proof fn lemma_r29(is: Seq<Insn>, c: Bm, mem: BMem, to: int)
    requires
        super::btscs::reach29x(is, c, mem, to, c.m.x[2]),
    ensures
        creach(is, c, mem, to, c.m.x[15]),
{
    let k = choose|k: nat| #[trigger] exec_b(is, c, mem, k) matches Some(d) && d.m.pc == to && d.m.x[2] == c.m.x[2] && kept29(d, c)
        && super::btscs::x1_kept(is, c, mem, k);
    let d = exec_b(is, c, mem, k)->0;
    assert forall|r: int| 0 <= r < 32 && r != 9 && r != 11 && r != 15 implies #[trigger] d.m.x[r] == c.m.x[r] by {
        if r != 2 {
            assert(d.m.x[r] == c.m.x[r]);
        }
    }
    assert(d.m.x[15] == c.m.x[15]);
    assert(kc(d, c));
}

/// Reaching a `b to` at `at`, the code reaches `to`.
proof fn lemma_creach_b(is: Seq<Insn>, c: Bm, mem: BMem, at: int, to: int, cur: int)
    requires
        creach(is, c, mem, at, cur),
        0 <= at < is.len(),
        is[at] == b_to(at, to),
        place(at),
        place(to),
    ensures
        creach(is, c, mem, to, cur),
{
    let k = choose|k: nat| #[trigger] exec_b(is, c, mem, k) matches Some(d) && d.m.pc == at && d.m.x[15] == cur && kc(d, c)
        && super::btscs::x1_kept(is, c, mem, k);
    let d = exec_b(is, c, mem, k)->0;
    lemma_s_b(is, d, mem, to);
    let e = exec_b(is, d, mem, 1)->0;
    lemma_exec_b_split(is, c, mem, k, 1);
    assert(exec_b(is, c, mem, k + 1) == Some(e));
    assert(kc(e, c));
    super::btscs::lemma_x1_more(is, c, mem, k, d);
}

/// Reaching an `add x15, x15, #1` at `at`, the code reaches `at + 1`, the
/// cursor one on.
proof fn lemma_creach_add(is: Seq<Insn>, c: Bm, mem: BMem, at: int, cur: int)
    requires
        creach(is, c, mem, at, cur),
        0 <= at < is.len(),
        is[at] == (Insn::AddImm { d: 15, n: 15, imm: 1 }),
        0 <= cur,
        cur + 1 < m64(),
    ensures
        creach(is, c, mem, at + 1, cur + 1),
{
    let k = choose|k: nat| #[trigger] exec_b(is, c, mem, k) matches Some(d) && d.m.pc == at && d.m.x[15] == cur && kc(d, c)
        && super::btscs::x1_kept(is, c, mem, k);
    let d = exec_b(is, c, mem, k)->0;
    lemma_s_addimm(is, d, mem, 15, 15, 1);
    let e = exec_b(is, d, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod((cur + 1) as nat, m64() as nat);
    assert(e.m.x == d.m.x.update(15, cur + 1));
    lemma_exec_b_split(is, c, mem, k, 1);
    assert(exec_b(is, c, mem, k + 1) == Some(e));
    assert(kc(e, c));
    super::btscs::lemma_x1_more(is, c, mem, k, d);
}

/// The unit test of the class set `ins` passes at the cursor: a unit is
/// left there and its class is in the set.
pub(crate) open spec fn lpass(c: Bm, mem: BMem, ins: Seq<bool>) -> bool {
    c.m.x[15] < c.m.x[1] && ins[mem.cls[mem.subj[c.m.x[15]] as int] as int]
}

/// The unit at the cursor is of the bail class (`n - 1`, with `bb`).
pub(crate) open spec fn lbail(c: Bm, mem: BMem, n: int, bb: bool) -> bool {
    bb && c.m.x[15] < c.m.x[1] && mem.cls[mem.subj[c.m.x[15]] as int] as int == n - 1
}

/// Where [`lut_insns`]' chain goes on a compare that matches: past the
/// tail's `b` when the test takes the classes in, else to `fail`.
spec fn lut_to(q: int, ins: Seq<bool>, n: int, bb: bool, fail: int) -> int {
    if takes(ins, n) {
        q + 4 + bk(bb) + 2 * count_eq(ins, true, 0, n) + 1
    } else {
        fail
    }
}

/// [`lut_insns`]' chain of compares, from `q + 4 + bk(bb)`.
spec fn lut_chain(q: int, ins: Seq<bool>, n: int, bb: bool, fail: int) -> Seq<Insn> {
    chain_insns(q + 4 + bk(bb), ins, takes(ins, n), 0, n, lut_to(q, ins, n, bb, fail))
}

/// Where [`lut_insns`]' chain ends and its tail starts.
spec fn lut_end(q: int, ins: Seq<bool>, n: int, bb: bool, fail: int) -> int {
    q + 4 + bk(bb) + lut_chain(q, ins, n, bb, fail).len()
}

/// [`lut_insns`] of a set with every class in: the bound's two words and
/// the cursor's `add`.
proof fn lemma_lut_at_all(is: Seq<Insn>, q: int, ins: Seq<bool>, n: int, bb: bool, fail: int)
    requires
        at_code(is, q, lut_insns(q, ins, n, bb, fail)),
        count_eq(ins, true, 0, n) >= n,
    ensures
        lut_insns(q, ins, n, bb, fail).len() == 3,
        is[q] == (Insn::CmpReg { n: 15, m: 1 }),
        is[q + 1] == bc(q + 1, Cond::Hs, fail),
        is[q + 2] == (Insn::AddImm { d: 15, n: 15, imm: 1 }),
{
    reveal(lut_insns);
    let t = lut_insns(q, ins, n, bb, fail);
    lemma_at(is, q, t, 0);
    lemma_at(is, q, t, 1);
    lemma_at(is, q, t, 2);
}

/// [`lut_insns`] of a set with a class out: the bound's two words, the
/// unit's and its class's loads, the bail compare, the chain
/// ([`lut_chain`]) and the tail at [`lut_end`].
#[verifier::spinoff_prover]
proof fn lemma_lut_at_some(is: Seq<Insn>, q: int, ins: Seq<bool>, n: int, bb: bool, fail: int)
    requires
        at_code(is, q, lut_insns(q, ins, n, bb, fail)),
        count_eq(ins, true, 0, n) < n,
        1 <= n <= 256,
        ins.len() == n,
    ensures
        is[q] == (Insn::CmpReg { n: 15, m: 1 }),
        is[q + 1] == bc(q + 1, Cond::Hs, fail),
        is[q + 2] == (Insn::LdrbSubject { t: 9, m: 15 }),
        is[q + 3] == (Insn::LdrbTable { t: 9, b: 5 }),
        at_code(is, q + 4, bchk(q + 4, n, bb)),
        0 <= bk(bb) <= 2,
        at_code(is, q + 4 + bk(bb), lut_chain(q, ins, n, bb, fail)),
        takes(ins, n) ==> {
            &&& lut_to(q, ins, n, bb, fail) == lut_end(q, ins, n, bb, fail) + 1
            &&& is[lut_end(q, ins, n, bb, fail)] == b_to(lut_end(q, ins, n, bb, fail), fail)
            &&& is[lut_end(q, ins, n, bb, fail) + 1] == (Insn::AddImm { d: 15, n: 15, imm: 1 })
            &&& lut_insns(q, ins, n, bb, fail).len() == lut_end(q, ins, n, bb, fail) - q + 2
        },
        !takes(ins, n) ==> {
            &&& lut_to(q, ins, n, bb, fail) == fail
            &&& is[lut_end(q, ins, n, bb, fail)] == (Insn::AddImm { d: 15, n: 15, imm: 1 })
            &&& lut_insns(q, ins, n, bb, fail).len() == lut_end(q, ins, n, bb, fail) - q + 1
        },
{
    reveal(lut_insns);
    let t = lut_insns(q, ins, n, bb, fail);
    let k = count_eq(ins, true, 0, n);
    lemma_count_split(ins, 0, n);
    super::btsim::lemma_bchk_len(q + 4, n, bb);
    let take = takes(ins, n);
    let m = if take {
        k
    } else {
        n - k
    };
    let h = q + 4 + bk(bb);
    let to = lut_to(q, ins, n, bb, fail);
    let head = seq![
        Insn::CmpReg { n: 15, m: 1 },
        bc(q + 1, Cond::Hs, fail),
        Insn::LdrbSubject { t: 9, m: 15 },
        Insn::LdrbTable { t: 9, b: 5 },
    ];
    let bc_ = bchk(q + 4, n, bb);
    let ch = chain_insns(h, ins, take, 0, n, to);
    let end = h + ch.len();
    let tl = (if take {
        seq![b_to(end, fail)]
    } else {
        seq![]
    }) + seq![Insn::AddImm { d: 15, n: 15, imm: 1 }];
    lemma_chain_len(h, ins, take, 0, n, to);
    assert(ch.len() == 2 * m);
    assert(t == head + bc_ + ch + tl);
    lemma_at_code_split(is, q, head + bc_ + ch, tl);
    lemma_at_code_split(is, q, head + bc_, ch);
    lemma_at_code_split(is, q, head, bc_);
    lemma_at(is, q, head, 0);
    lemma_at(is, q, head, 1);
    lemma_at(is, q, head, 2);
    lemma_at(is, q, head, 3);
    lemma_at(is, end, tl, 0);
    if take {
        lemma_at(is, end, tl, 1);
    }
}

/// The bound's two words of [`lut_insns`] at `q`: to `fail` at the
/// window's end, else on to `q + 2`; the registers kept.
proof fn lemma_lut_bound(is: Seq<Insn>, c: Bm, mem: BMem, q: int, fail: int) -> (c2: Bm)
    requires
        0 <= q,
        q + 1 < is.len(),
        is[q] == (Insn::CmpReg { n: 15, m: 1 }),
        is[q + 1] == bc(q + 1, Cond::Hs, fail),
        c.m.pc == q,
        regs_ok(c.m),
        place(q + 1),
        place(fail),
    ensures
        exec_b(is, c, mem, 2) == Some(c2),
        kc(c2, c),
        c2.m.x == c.m.x,
        super::btscs::x1_kept(is, c, mem, 2),
        c2.m.pc == if c.m.x[15] >= c.m.x[1] {
            fail
        } else {
            q + 2
        },
{
    lemma_s_cmpreg(is, c, mem, 15, 1);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_bc(is, c1, mem, Cond::Hs, fail);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    assert(kc(c2, c));
    super::btscs::lemma_x1_more(is, c, mem, 1, c1);
    c2
}

/// The unit's and its class's loads of [`lut_insns`] at `q + 2`: on to
/// `q + 4` with the unit's class in x9.
proof fn lemma_lut_load(is: Seq<Insn>, c: Bm, mem: BMem, q: int) -> (c4: Bm)
    requires
        0 <= q,
        q + 3 < is.len(),
        is[q + 2] == (Insn::LdrbSubject { t: 9, m: 15 }),
        is[q + 3] == (Insn::LdrbTable { t: 9, b: 5 }),
        c.m.pc == q + 2,
        regs_ok(c.m),
        c.m.x[15] < c.m.x[1],
        c.m.x[1] == mem.subj.len(),
        mem.cls.len() == 256,
    ensures
        exec_b(is, c, mem, 2) == Some(c4),
        kc(c4, c),
        super::btscs::x1_kept(is, c, mem, 2),
        c4.m.pc == q + 4,
        c4.m.x[15] == c.m.x[15],
        c4.m.x[9] == mem.cls[mem.subj[c.m.x[15]] as int] as int,
{
    lemma_s_ldrb(is, c, mem, 9, 15);
    let c3 = exec_b(is, c, mem, 1)->0;
    lemma_s_class(is, c3, mem);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 1, 1);
    assert(kc(c4, c));
    super::btscs::lemma_x1_more(is, c, mem, 1, c3);
    c4
}

/// [`lut_insns`]' chain from `h` and its tail at `end`, with the unit's
/// class `w` in x9: past the unit to the tail's end when `ins[w]`, else to
/// `fail` with the cursor where it was.
proof fn lemma_lut_tests(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    ins: Seq<bool>,
    n: int,
    take: bool,
    h: int,
    to: int,
    end: int,
    fail: int,
)
    requires
        at_code(is, h, chain_insns(h, ins, take, 0, n, to)),
        end == h + chain_insns(h, ins, take, 0, n, to).len(),
        take ==> to == end + 1 && is[end] == b_to(end, fail) && is[end + 1] == (Insn::AddImm {
            d: 15,
            n: 15,
            imm: 1,
        }) && end + 1 < is.len(),
        !take ==> to == fail && is[end] == (Insn::AddImm { d: 15, n: 15, imm: 1 }) && end < is.len(),
        c.m.pc == h,
        regs_ok(c.m),
        1 <= n <= 256,
        ins.len() == n,
        0 <= c.m.x[9] < n,
        c.m.x[15] < c.m.x[1],
        place(h),
        place(end),
        place(to),
        place(fail),
    ensures
        ins[c.m.x[9]] ==> creach(
            is,
            c,
            mem,
            end + if take {
                2int
            } else {
                1int
            },
            c.m.x[15] + 1,
        ),
        !ins[c.m.x[9]] ==> creach(is, c, mem, fail, c.m.x[15]),
{
    let x15 = c.m.x[15];
    let w = c.m.x[9];
    lemma_chain(is, c, mem, h, ins, take, 0, n, to);
    if take {
        if ins[w] {
            lemma_r29(is, c, mem, to);
            lemma_creach_add(is, c, mem, to, x15);
        } else {
            lemma_r29(is, c, mem, end);
            lemma_creach_b(is, c, mem, end, fail, x15);
        }
    } else {
        if ins[w] {
            lemma_r29(is, c, mem, end);
            lemma_creach_add(is, c, mem, end, x15);
        } else {
            lemma_r29(is, c, mem, fail);
        }
    }
}

/// The cursor's unit test at `q` ([`lut_insns`]) of a set without the
/// bail class: to the bail exit at a unit of it ([`lbail`]); else past the
/// unit to the template's end when it passes ([`lpass`]), else to `fail`
/// with the cursor where it was; the position kept. Each part of the
/// template is a lemma of its own ([`lemma_lut_at_some`],
/// [`lemma_lut_bound`], [`lemma_lut_load`], [`lemma_lut_tests`]), and
/// this runs on a prover of its own (BT-accept: the module's shared
/// query took it past its limit).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_lut(is: Seq<Insn>, c: Bm, mem: BMem, q: int, ins: Seq<bool>, n: int, bb: bool, fail: int)
    requires
        at_code(is, q, lut_insns(q, ins, n, bb, fail)),
        c.m.pc == q,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        mem.cls.len() == 256,
        forall|u: int| 0 <= u < 256 ==> (#[trigger] mem.cls[u] as int) < n,
        1 <= n <= 256,
        ins.len() == n,
        bb ==> !ins[n - 1],
        place(q),
        place(q + lut_insns(q, ins, n, bb, fail).len()),
        place(fail),
    ensures
        lbail(c, mem, n, bb) ==> creach_any(is, c, mem, b3_pc()),
        !lbail(c, mem, n, bb) && lpass(c, mem, ins) ==> creach(
            is,
            c,
            mem,
            q + lut_insns(q, ins, n, bb, fail).len(),
            c.m.x[15] + 1,
        ),
        !lbail(c, mem, n, bb) && !lpass(c, mem, ins) ==> creach(is, c, mem, fail, c.m.x[15]),
{
    let x15 = c.m.x[15];
    let len = lut_insns(q, ins, n, bb, fail).len();
    let k = count_eq(ins, true, 0, n);
    if k >= n {
        lemma_lut_at_all(is, q, ins, n, bb, fail);
    } else {
        lemma_lut_at_some(is, q, ins, n, bb, fail);
    }
    let c2 = lemma_lut_bound(is, c, mem, q, fail);
    if x15 >= c.m.x[1] {
        lemma_creach_here(is, c2, mem);
        lemma_creach_after(is, c, c2, mem, 2, fail, x15);
        return;
    }
    if k >= n {
        if bb {
            lemma_count_all(ins, 0, n, n - 1);
        }
        lemma_creach_here(is, c2, mem);
        lemma_creach_add(is, c2, mem, q + 2, x15);
        lemma_creach_after(is, c, c2, mem, 2, q + 3, x15 + 1);
        let u = mem.subj[x15] as int;
        lemma_count_all(ins, 0, n, mem.cls[u] as int);
        return;
    }
    let c4 = lemma_lut_load(is, c2, mem, q);
    let u = mem.subj[x15] as int;
    let w = mem.cls[u] as int;
    assert(0 <= w < n);
    lemma_then(is, c, c2, c4, mem, 2, 2);
    super::btscs::lemma_x1_then(is, c, c2, mem, 2, 2);
    // The bail class's compare: to the bail exit at a unit of it.
    let (jb, c5) = lemma_bchk(is, c4, mem, n, bb);
    lemma_then(is, c, c4, c5, mem, 4, jb);
    assert(c4.m.x[1] == c.m.x[1]);
    super::btscs::lemma_x1_then(is, c, c4, mem, 4, jb);
    assert(kc(c5, c));
    if bb && w == n - 1 {
        assert(lbail(c, mem, n, bb));
        lemma_creach_here(is, c5, mem);
        lemma_creach_any_after(is, c, c5, mem, 4 + jb, b3_pc());
        return;
    }
    assert(!lbail(c, mem, n, bb));
    let take = takes(ins, n);
    let h = q + 4 + bk(bb);
    let end = lut_end(q, ins, n, bb, fail);
    let to = lut_to(q, ins, n, bb, fail);
    lemma_lut_tests(is, c5, mem, ins, n, take, h, to, end, fail);
    let pass = lpass(c, mem, ins);
    assert(pass == ins[w]);
    let fin = if pass {
        q + len
    } else {
        fail
    };
    let cur = if pass {
        x15 + 1
    } else {
        x15
    };
    lemma_creach_after(is, c, c5, mem, 4 + jb, fin, cur);
}

/// The cursor's unit tests `j..` of the local item `inst` from `q`
/// ([`lunits_insns`], the cursor at `pos + j`): to the bail exit where
/// `btrun::units_bail` says; else to the tests' end `item_units` units on
/// when they all pass, else to `fail`.
pub(crate) proof fn lemma_lunits(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    inst: Inst,
    sets: Seq<Seq<bool>>,
    pos: int,
    j: int,
    q: int,
    fail: int,
)
    requires
        sets_ok(p, l, inst, sets),
        at_code(is, q, lunits_insns(q, sets, j, l.ncl, l.bail, fail)),
        c.m.pc == q,
        c.m.x[15] == pos + j,
        0 <= pos,
        0 <= j <= item_units(p, inst),
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        mem.cls == l.cls,
        l.cls.len() == 256,
        forall|u: int| 0 <= u < 256 ==> (#[trigger] l.cls[u] as int) < l.ncl,
        1 <= l.ncl <= 256,
        place(q),
        place(q + lunits_insns(q, sets, j, l.ncl, l.bail, fail).len()),
        place(fail),
    ensures
        units_bail(p, l, inst, mem.subj, pos, j) ==> creach_any(is, c, mem, b3_pc()),
        !units_bail(p, l, inst, mem.subj, pos, j) && units_hold(p, inst, mem.subj, pos, j) ==> creach(
            is,
            c,
            mem,
            q + lunits_insns(q, sets, j, l.ncl, l.bail, fail).len(),
            pos + item_units(p, inst),
        ),
        !units_bail(p, l, inst, mem.subj, pos, j) && !units_hold(p, inst, mem.subj, pos, j) ==> creach_any(
            is,
            c,
            mem,
            fail,
        ),
    decreases item_units(p, inst) - j,
{
    if j >= sets.len() {
        lemma_creach_here(is, c, mem);
        assert(lunits_insns(q, sets, j, l.ncl, l.bail, fail).len() == 0);
        return;
    }
    let t = lut_insns(q, sets[j], l.ncl, l.bail, fail);
    let rest = lunits_insns(q + t.len(), sets, j + 1, l.ncl, l.bail, fail);
    assert(lunits_insns(q, sets, j, l.ncl, l.bail, fail) == t + rest);
    lemma_at_code_split(is, q, t, rest);
    assert(sets[j].len() == l.ncl);
    lemma_lut(is, c, mem, q, sets[j], l.ncl, l.bail, fail);
    let x15 = c.m.x[15];
    let s = mem.subj;
    // A unit of the bail class: the bail exit.
    if lbail(c, mem, l.ncl, l.bail) {
        assert(in_b(l, s[pos + j] as int));
        assert(units_bail(p, l, inst, s, pos, j));
        return;
    }
    // The test passes exactly when the unit does.
    if x15 < c.m.x[1] {
        let u = s[x15] as int;
        assert(0 <= u < 256);
        assert(!in_b(l, u));
        assert(unit_ok(p, inst, j, u) == sets[j][l.cls[u] as int]);
    }
    let pass = lpass(c, mem, sets[j]);
    assert(pass == (0 <= pos + j < s.len() && unit_ok(p, inst, j, s[pos + j] as int)));
    if pass {
        let jk = choose|k: nat| #[trigger] exec_b(is, c, mem, k) matches Some(d) && d.m.pc == q + t.len() && d.m.x[15] == x15 + 1 && kc(d, c)
            && super::btscs::x1_kept(is, c, mem, k);
        let d = exec_b(is, c, mem, jk)->0;
        lemma_lunits(is, d, mem, p, l, inst, sets, pos, j + 1, q + t.len(), fail);
        assert(units_bail(p, l, inst, s, pos, j) == units_bail(p, l, inst, s, pos, j + 1));
        if units_bail(p, l, inst, s, pos, j) {
            lemma_creach_any_after(is, c, d, mem, jk, b3_pc());
        } else if units_hold(p, inst, s, pos, j) {
            assert(units_hold(p, inst, s, pos, j + 1));
            lemma_creach_after(is, c, d, mem, jk, q + t.len() + rest.len(), pos + item_units(p, inst));
        } else {
            assert(!units_hold(p, inst, s, pos, j + 1));
            lemma_creach_any_after(is, c, d, mem, jk, fail);
        }
    } else {
        assert(!units_hold(p, inst, s, pos, j));
        assert(!units_bail(p, l, inst, s, pos, j));
        lemma_creach_any_of(is, c, mem, fail, x15);
    }
}

/// `sub x15, x2, #imm`.
pub(crate) proof fn lemma_s_sub(is: Seq<Insn>, c: Bm, mem: BMem, imm: u32)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == (Insn::SubImm { d: 15, n: 2, imm }),
    ensures
        exec_b(is, c, mem, 1) == Some(
            Bm { m: Mach { x: c.m.x.update(15, (c.m.x[2] - imm) % m64()), pc: c.m.pc + 1, ..c.m }, ..c },
        ),
{
    lemma_s(is, c, mem, Insn::SubImm { d: 15, n: 2, imm });
    reveal(super::check::step_bt);
}

/// The lookaround at `cfg.pc` run from `c` to `c1`, `k1` steps on, and on
/// to `dest`, the head past its `LookEnd` where it holds, else the
/// backtrack routine: the step `vm_run_c` takes there.
pub(crate) proof fn lemma_look_land(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
    k1: nat,
    c1: Bm,
    dest: int,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        at_body(c, mem, p, l, v, cfg, st, f),
        look1_at(p, cfg.pc),
        cfg.pc + 3 < p.insts@.len(),
        k1 >= 1,
        exec_b(is, c, mem, k1) == Some(c1),
        kc(c1, c),
        creach_any(is, c1, mem, dest),
        dest == if look1_holds(p, v, cfg.pc, cfg.pos) {
            l.heads[cfg.pc + 3]
        } else {
            l.back
        },
    ensures
        way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        !(w.nx is Bail || w.nx is B3),
        f >= 1,
        w.nx == if look1_holds(p, v, cfg.pc, cfg.pos) {
            Nx::Head(moved(cfg, cfg.pc + 3, cfg.pos), st, (f - 1) as nat)
        } else {
            Nx::Back(st, (f - 1) as nat)
        },
        // BT-scs: x1 is kept up to the landing when it is up to `c1`
        // (#2047).
        super::btscs::x1_kept(is, c, mem, k1) ==> super::btscs::x1_kept(is, c, mem, w.j),
{
    let k = cfg.pc;
    let pos = cfg.pos;
    lemma_charges(p, l, k);
    let f1 = (f - 1) as nat;
    crate::vm::spec_csm::lemma_run_csm_look1(p, l.ctx, v, mem.last, cfg, st, f1);
    let jj = choose|jj: nat| #[trigger] exec_b(is, c1, mem, jj) matches Some(d) && d.m.pc == dest && kc(d, c1)
        && super::btscs::x1_kept(is, c1, mem, jj);
    let d = exec_b(is, c1, mem, jj)->0;
    lemma_exec_b_split(is, c, mem, k1, jj);
    assert(exec_b(is, c, mem, k1 + jj) == Some(d));
    assert(kc(d, c));
    if super::btscs::x1_kept(is, c, mem, k1) {
        super::btscs::lemma_x1_then(is, c, c1, mem, k1, jj);
    }
    assert(super::btrun::same_but_vars(d.blk, c.blk, l));
    lemma_core_vars(c, d, mem, p, l, v, st);
    if look1_holds(p, v, k, pos) {
        let n2 = moved(cfg, k + 3, pos);
        lemma_moved_vars(c.blk, l, cfg, k + 3, pos);
        assert(super::btsim::goes_to(p.insts@[k], k, k + 3));
        assert(l.chg[k + 3] > 0);
        assert(at_head(d, mem, p, l, v, n2, st, f1));
        Way { j: k1 + jj, e: d, nx: Nx::Head(n2, st, f1) }
    } else {
        assert(at_back(d, mem, p, l, v, st, f1));
        Way { j: k1 + jj, e: d, nx: Nx::Back(st, f1) }
    }
}

/// `pos - m` as a 64-bit register holds it: wrapped past the window when
/// `pos` is below `m`.
pub(crate) proof fn lemma_wrap(pos: int, m: int)
    requires
        0 <= pos < m64(),
        0 <= m < 0x1000,
    ensures
        (pos - m) % m64() == if pos >= m {
            pos - m
        } else {
            pos - m + m64()
        },
{
    if pos >= m {
        vstd::arithmetic::div_mod::lemma_small_mod((pos - m) as nat, m64() as nat);
    } else {
        vstd::arithmetic::div_mod::lemma_small_mod((pos - m + m64()) as nat, m64() as nat);
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(pos - m, m64());
    }
}

/// A lookbehind's guard at `g` with the bail class (`btsim::look_at_insns`):
/// `sub x15, x2, #1`, the unit test of `btsim::gset`, `sub x15, x2,
/// #len`. At the window's start to `no`; at a unit before the position
/// of the bail class to the bail exit; else past the guard, the cursor
/// `len` units back.
proof fn lemma_look_guard(is: Seq<Insn>, c: Bm, mem: BMem, n: int, len: u32, g: int, no: int) -> (r: (nat, Bm))
    requires
        at_code(
            is,
            g,
            seq![Insn::SubImm { d: 15, n: 2, imm: 1 }] + lut_insns(g + 1, gset(n), n, true, no) + seq![
                Insn::SubImm { d: 15, n: 2, imm: len },
            ],
        ),
        c.m.pc == g,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        c.m.x[2] <= c.m.x[1],
        mem.cls.len() == 256,
        forall|u: int| 0 <= u < 256 ==> (#[trigger] mem.cls[u] as int) < n,
        2 <= n <= 256,
        len < 0x1000,
        place(g),
        place(g + 2 + ut_len(gset(n), n, true)),
        place(no),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        kc(r.1, c),
        c.m.x[2] == 0 ==> r.1.m.pc == no,
        0 < c.m.x[2] && mem.cls[mem.subj[c.m.x[2] - 1] as int] as int == n - 1 ==> r.1.m.pc == b3_pc(),
        0 < c.m.x[2] && mem.cls[mem.subj[c.m.x[2] - 1] as int] as int != n - 1 ==> r.1.m.pc == g + 2 + ut_len(gset(n), n, true)
            && r.1.m.x[15] == (c.m.x[2] - len) % m64(),
        // BT-scs: x1 is kept (#2108).
        super::btscs::x1_kept(is, c, mem, r.0),
{
    let x2 = c.m.x[2];
    let gs = gset(n);
    let gl = lut_insns(g + 1, gs, n, true, no);
    lemma_lut_len(g + 1, gs, n, true, no);
    let L = ut_len(gs, n, true);
    let s1 = seq![Insn::SubImm { d: 15, n: 2, imm: 1 }];
    let s2 = seq![Insn::SubImm { d: 15, n: 2, imm: len }];
    lemma_at_code_split(is, g, s1 + gl, s2);
    lemma_at_code_split(is, g, s1, gl);
    lemma_at(is, g, s1, 0);
    lemma_at(is, g + 1 + L, s2, 0);
    lemma_s_sub(is, c, mem, 1);
    let c1 = exec_b(is, c, mem, 1)->0;
    assert(kc(c1, c));
    assert(c1.m.pc == g + 1);
    assert(super::btscs::x1_kept(is, c, mem, 1));
    lemma_wrap(x2, 1);
    lemma_lut(is, c1, mem, g + 1, gs, n, true, no);
    if x2 == 0 {
        assert(c1.m.x[15] == m64() - 1);
        assert(!lbail(c1, mem, n, true) && !lpass(c1, mem, gs));
        let j = choose|j: nat| #[trigger] exec_b(is, c1, mem, j) matches Some(d) && d.m.pc == no && d.m.x[15] == c1.m.x[15] && kc(d, c1)
            && super::btscs::x1_kept(is, c1, mem, j);
        let d = exec_b(is, c1, mem, j)->0;
        lemma_then(is, c, c1, d, mem, 1, j);
        super::btscs::lemma_x1_then(is, c, c1, mem, 1, j);
        return ((1 + j) as nat, d);
    }
    assert(c1.m.x[15] == x2 - 1);
    let w = mem.cls[mem.subj[x2 - 1] as int] as int;
    if w == n - 1 {
        assert(lbail(c1, mem, n, true));
        let j = choose|j: nat| #[trigger] exec_b(is, c1, mem, j) matches Some(d) && d.m.pc == b3_pc() && kc(d, c1)
            && super::btscs::x1_kept(is, c1, mem, j);
        let d = exec_b(is, c1, mem, j)->0;
        lemma_then(is, c, c1, d, mem, 1, j);
        super::btscs::lemma_x1_then(is, c, c1, mem, 1, j);
        return ((1 + j) as nat, d);
    }
    assert(!lbail(c1, mem, n, true));
    assert(lpass(c1, mem, gs));
    let j = choose|j: nat| #[trigger] exec_b(is, c1, mem, j) matches Some(d) && d.m.pc == g + 1 + L && d.m.x[15] == x2 && kc(d, c1)
        && super::btscs::x1_kept(is, c1, mem, j);
    let d = exec_b(is, c1, mem, j)->0;
    lemma_s_sub(is, d, mem, len);
    let e = exec_b(is, d, mem, 1)->0;
    lemma_then(is, c1, d, e, mem, j, 1);
    lemma_then(is, c, c1, e, mem, 1, j + 1);
    assert(kc(e, c));
    super::btscs::lemma_x1_more(is, c1, mem, j, d);
    super::btscs::lemma_x1_then(is, c, c1, mem, 1, j + 1);
    ((1 + j + 1) as nat, e)
}

/// The lookaround at `k`'s `look`, its branch on the verdict: where it
/// goes when its body does not match (`no`) and when it does (`ok`).
pub(crate) open spec fn look_no(p: Program<u8>, l: BtLay, k: int) -> int {
    if p.insts@[k]->LookStart_look.negated {
        l.heads[k + 3]
    } else {
        l.back
    }
}

/// [`look_no`]'s other way.
pub(crate) open spec fn look_ok(p: Program<u8>, l: BtLay, k: int) -> int {
    if p.insts@[k]->LookStart_look.negated {
        l.back
    } else {
        l.heads[k + 3]
    }
}

/// A lookbehind's length, `None` for a lookahead.
pub(crate) open spec fn look_behind(look: Look) -> Option<u32> {
    match look.kind {
        LookKind::Behind { max, .. } => Some(max),
        _ => None,
    }
}

/// A one-step lookaround's body's unit tests from `c1`, `k1` steps past
/// `c` at its template's start, the cursor at `x0` past
/// [`look_at_insns`]: to the bail exit where they read a unit of the bail
/// class, else the step `vm_run_c` takes there ([`lemma_look_land`]),
/// given that the lookaround holds as its body does at `x0`. With the bail
/// class, the body's reads at `x0` below 0x80 give the lookaround's
/// ([`look_reads`]).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_look_body(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
    k1: nat,
    c1: Bm,
    x0: int,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        at_body(c, mem, p, l, v, cfg, st, f),
        p.insts@[cfg.pc] is LookStart,
        look1_at(p, cfg.pc),
        k1 >= 1,
        exec_b(is, c, mem, k1) == Some(c1),
        kc(c1, c),
        0 <= x0,
        c1.m.x[15] == x0,
        c1.m.pc == c.m.pc + look_at_insns(
            c.m.pc,
            look_behind(p.insts@[cfg.pc]->LookStart_look),
            look_no(p, l, cfg.pc),
            l.ncl,
            l.bail,
            super::btlookn::look1_wide(p, cfg.pc),
        ).len(),
        look1_holds(p, v, cfg.pc, cfg.pos) == ((local_item_spec(p, v.s, x0, p.insts@[cfg.pc + 1]) is Some)
            != p.insts@[cfg.pc]->LookStart_look.negated),
        l.bail && look_body_reads(p, v.s, x0, p.insts@[cfg.pc + 1]) ==> look_reads(p, v, cfg.pc, cfg.pos),
    ensures
        way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
        // BT-scs: x1 is kept up to the landing when it is up to `c1`
        // (#2047).
        super::btscs::x1_kept(is, c, mem, k1) ==> super::btscs::x1_kept(is, c, mem, w.j),
{
    let k = cfg.pc;
    let q = c.m.pc;
    let pos = cfg.pos;
    let n = p.insts@.len() as int;
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    let t = body_insns(p, l, k, q);
    assert(t == look_insns(p, l, k, q));
    assert(t == super::btsim::look1_insns(p, l, k, q));
    assert(inst_ok(p, l, k));
    reveal(inst_ok);
    let look = p.insts@[k]->LookStart_look;
    assert(look1_at(p, k) && k + 3 < n);
    assert(inst_ok(p, l, k + 1));
    let body = p.insts@[k + 1];
    let sets = l.ins[k + 1];
    assert(item_ok(p, body, true) && sets_ok(p, l, body, sets));
    lemma_body_code(is, p, l, k + 3);
    let ok = look_ok(p, l, k);
    let no = look_no(p, l, k);
    let a = look_at_insns(q, look_behind(look), no, l.ncl, l.bail, super::btlookn::look1_wide(p, k));
    let u = lunits_insns(q + a.len(), sets, 0, l.ncl, l.bail, no);
    let bb = seq![b_to(q + a.len() + u.len(), ok)];
    assert(t == a + u + bb);
    lemma_at_code_split(is, q, a + u, bb);
    lemma_at_code_split(is, q, a, u);
    let ue = q + a.len() + u.len();
    lemma_at(is, ue, bb, 0);
    let s = v.s;
    lemma_lunits(is, c1, mem, p, l, body, sets, x0, 0, q + a.len(), no);
    lemma_item_spec(p, body, s, x0);
    if units_bail(p, l, body, s, x0, 0) {
        let j = choose|j: nat| #[trigger] exec_b(is, c1, mem, j) matches Some(d) && d.m.pc == b3_pc() && kc(d, c1)
            && super::btscs::x1_kept(is, c1, mem, j);
        let d = exec_b(is, c1, mem, j)->0;
        lemma_then(is, c, c1, d, mem, k1, j);
        if super::btscs::x1_kept(is, c, mem, k1) {
            super::btscs::lemma_x1_then(is, c, c1, mem, k1, j);
        }
        assert(d.blk == c.blk);
        return Way { j: k1 + j, e: d, nx: Nx::B3 };
    }
    let matched = local_item_spec(p, s, x0, body) is Some;
    let dest = if matched {
        ok
    } else {
        no
    };
    if matched {
        lemma_creach_b(is, c1, mem, ue, ok, x0 + item_units(p, body));
        lemma_creach_any_of(is, c1, mem, ok, x0 + item_units(p, body));
    }
    if l.bail {
        // BT-look1-dot (#2377): a lookahead's `.` reads only its unit,
        // which the unit test above found not of the bail class, so below
        // 0x80 (`btutf::look_body_reads`).
        if !(body is Any || body is AnyNotNewline) {
            super::btnative::lemma_item_reads(p, l, body, s, x0);
        }
        lemma_reads_look1(p, v, cfg, st, f);
    }
    lemma_look_land(is, mem, p, l, v, c, cfg, st, f, k1, c1, dest)
}

/// A one-step lookaround's body at `q` past its head's charge
/// ([`look_insns`]), or its `LookEnd`'s: one `vm_run_c` step, to the head
/// past the `LookEnd` where the lookaround holds, else to the backtrack
/// routine; a `LookEnd`'s to the bail exit.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_look_step(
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
        p.insts@[cfg.pc] is LookStart || p.insts@[cfg.pc] is LookEnd,
        super::btsim::look1_part(p, cfg.pc),
    ensures
        way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
        // BT-scs: a lookahead's template and a `LookEnd`'s keep x1 up to
        // the landing (main's (A); #2047), and so does a lookbehind's but
        // the wide guard's (#2108).
        crate::vm::spec_scs::ahead_inst(p.insts@[cfg.pc]) || p.insts@[cfg.pc] is LookEnd
            || !super::btlookn::look1_wide(p, cfg.pc) ==> super::btscs::x1_kept(is, c, mem, w.j),
{
    reveal(super::btsim::look_at_insns);
    let k = cfg.pc;
    let q = c.m.pc;
    let pos = cfg.pos;
    let n = p.insts@.len() as int;
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    let t = body_insns(p, l, k, q);
    assert(t == look_insns(p, l, k, q));
    assert(t == super::btsim::look1_insns(p, l, k, q));
    assert(inst_ok(p, l, k));
    reveal(inst_ok);
    assert(is.len() <= 0x3_FFFF);
    match p.insts@[k] {
        Inst::LookStart { look, .. } => {
            assert(look1_at(p, k));
            assert(k + 3 < n);
            let body = p.insts@[k + 1];
            let cont = l.heads[k + 3];
            let no = if look.negated {
                cont
            } else {
                l.back
            };
            let behind = match look.kind {
                LookKind::Behind { max, .. } => Some(max),
                _ => None,
            };
            let a = look_at_insns(q, behind, no, l.ncl, l.bail, super::btlookn::look1_wide(p, k));
            lemma_at_code_split(is, q, a, t.subrange(a.len() as int, t.len() as int));
            assert(a + t.subrange(a.len() as int, t.len() as int) =~= t);
            let s = v.s;
            if l.bail {
                lemma_reads_look1(p, v, cfg, st, f);
            }
            // The cursor's place, some steps on; then the body's unit
            // tests ([`lemma_look_body`]).
            match look.kind {
                LookKind::Behind { .. } => lemma_look_behind_step(is, mem, p, l, v, c, cfg, st, f),
                _ => {
                    lemma_at(is, q, a, 0);
                    lemma_s_addimm(is, c, mem, 15, 2, 0);
                    let d1 = exec_b(is, c, mem, 1)->0;
                    vstd::arithmetic::div_mod::lemma_small_mod(pos as nat, m64() as nat);
                    assert(d1.m.x[15] == pos);
                    assert(kc(d1, c));
                    assert(look_behind(look) == behind && look_no(p, l, k) == no);
                    assert(super::btscs::x1_kept(is, c, mem, 1));
                    lemma_look_body(is, mem, p, l, v, c, cfg, st, f, 1, d1, pos)
                },
            }
        },
        _ => {
            lemma_at(is, q, t, 0);
            lemma_s_b(is, c, mem, bail_pc());
            let e = exec_b(is, c, mem, 1)->0;
            assert(super::btscs::x1_kept(is, c, mem, 1));
            Way { j: 1, e, nx: Nx::Bail }
        },
    }
}

/// A one-step lookbehind's floor check at `c.m.pc` (the first four words
/// of `btsim::look_at_insns`): four steps on, with `pos - max` in x15
/// (wrapped below `max`), at `no` when fewer than `max` units are above
/// the floor `floor`, else past the check. On a prover of its own, apart
/// from [`lemma_look_behind_step`] (BT-mark part 2 headroom).
#[verifier::spinoff_prover]
proof fn lemma_look_floor(is: Seq<Insn>, mem: BMem, c: Bm, max: u32, no: int, pos: int, floor: int) -> (d: Bm)
    requires
        at_code(
            is,
            c.m.pc,
            seq![
                Insn::LdrBlk { t: 11, k: B_FLOOR },
                Insn::SubImm { d: 15, n: 2, imm: max },
                Insn::CmpReg { n: 11, m: 15 },
                bc(c.m.pc + 3, Cond::Hi, no),
            ],
        ),
        0 <= c.m.pc,
        c.m.pc + 4 <= is.len() <= 0x3_FFFF,
        0 <= no < is.len(),
        max < 0x1000,
        regs_ok(c.m),
        c.m.x[2] == pos,
        0 <= pos < m64(),
        0 <= B_FLOOR < c.blk.len(),
        c.blk[B_FLOOR as int] == floor,
        0 <= floor < m64(),
    ensures
        exec_b(is, c, mem, 4) == Some(d),
        kc(d, c),
        d.m.x[15] == if pos >= max as int {
            pos - max as int
        } else {
            pos - max as int + m64()
        },
        d.m.pc == if floor > d.m.x[15] {
            no
        } else {
            c.m.pc + 4
        },
        // BT-scs: x1 is kept (#2108).
        super::btscs::x1_kept(is, c, mem, 4),
{
    let q = c.m.pc;
    let m = max as int;
    let a = seq![
        Insn::LdrBlk { t: 11, k: B_FLOOR },
        Insn::SubImm { d: 15, n: 2, imm: max },
        Insn::CmpReg { n: 11, m: 15 },
        bc(q + 3, Cond::Hi, no),
    ];
    lemma_at(is, q, a, 0);
    lemma_at(is, q, a, 1);
    lemma_at(is, q, a, 2);
    lemma_at(is, q, a, 3);
    lemma_s_ldr(is, c, mem, 11, B_FLOOR);
    let d1 = exec_b(is, c, mem, 1)->0;
    lemma_s_sub(is, d1, mem, max);
    let d2 = exec_b(is, d1, mem, 1)->0;
    let x15 = if pos >= m {
        pos - m
    } else {
        pos - m + m64()
    };
    lemma_wrap(pos, m);
    assert(d2.m.x[15] == x15);
    lemma_s_cmpreg(is, d2, mem, 11, 15);
    let d3 = exec_b(is, d2, mem, 1)->0;
    lemma_s_bc(is, d3, mem, Cond::Hi, no);
    let d4 = exec_b(is, d3, mem, 1)->0;
    lemma_then(is, c, d1, d2, mem, 1, 1);
    lemma_then(is, c, d2, d3, mem, 2, 1);
    lemma_then(is, c, d3, d4, mem, 3, 1);
    assert(kc(d4, c));
    assert(super::btscs::x1_kept(is, c, mem, 1));
    super::btscs::lemma_x1_more(is, c, mem, 1, d1);
    super::btscs::lemma_x1_more(is, c, mem, 2, d2);
    super::btscs::lemma_x1_more(is, c, mem, 3, d3);
    d4
}

/// [`lemma_look_step`]'s lookbehind head, in a prover of its own (rlimit
/// headroom): the floor check and the cursor's step back, then the body.
#[verifier::spinoff_prover]
proof fn lemma_look_behind_step(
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
        p.insts@[cfg.pc] is LookStart,
        p.insts@[cfg.pc]->LookStart_look.kind is Behind,
        super::btsim::look1_part(p, cfg.pc),
    ensures
        way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
        // BT-scs: but the wide guard's, the template keeps x1 up to the
        // landing (#2108).
        !super::btlookn::look1_wide(p, cfg.pc) ==> super::btscs::x1_kept(is, c, mem, w.j),
{
    reveal(super::btsim::look_at_insns);
    let k = cfg.pc;
    let q = c.m.pc;
    let pos = cfg.pos;
    let n = p.insts@.len() as int;
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    let t = body_insns(p, l, k, q);
    assert(t == look_insns(p, l, k, q));
    assert(t == super::btsim::look1_insns(p, l, k, q));
    assert(inst_ok(p, l, k));
    reveal(inst_ok);
    assert(is.len() <= 0x3_FFFF);
    let look = p.insts@[k]->LookStart_look;
    assert(look1_at(p, k));
    assert(k + 3 < n);
    let body = p.insts@[k + 1];
    let cont = l.heads[k + 3];
    let no = if look.negated {
        cont
    } else {
        l.back
    };
    let max = look.kind->Behind_max;
    let behind = Some(max);
    let a = look_at_insns(q, behind, no, l.ncl, l.bail, super::btlookn::look1_wide(p, k));
    lemma_at_code_split(is, q, a, t.subrange(a.len() as int, t.len() as int));
    assert(a + t.subrange(a.len() as int, t.len() as int) =~= t);
    let s = v.s;
    if l.bail {
        lemma_reads_look1(p, v, cfg, st, f);
    }
        let m = max as int;
        let a4 = seq![
            Insn::LdrBlk { t: 11, k: B_FLOOR },
            Insn::SubImm { d: 15, n: 2, imm: max },
            Insn::CmpReg { n: 11, m: 15 },
            bc(q + 3, Cond::Hi, no),
        ];
        assert(a4 + a.subrange(4, a.len() as int) =~= a);
        lemma_at_code_split(is, q, a4, a.subrange(4, a.len() as int));
        assert(c.blk[B_FLOOR as int] == v.floor);
        let x15 = if pos >= m {
            pos - m
        } else {
            pos - m + m64()
        };
        // The floor check, on a prover of its own (BT-mark part 2
        // headroom).
        let d4 = lemma_look_floor(is, mem, c, max, no, pos, v.floor);
        assert(kc(d4, c));
        if v.floor > x15 {
            // Fewer than `max` units above the floor.
            assert(d4.m.pc == no);
            assert(!(pos - v.floor >= m));
            lemma_creach_here(is, d4, mem);
            let w = lemma_look_land(is, mem, p, l, v, c, cfg, st, f, 4, d4, no);
            return w;
        }
        assert(d4.m.pc == q + 4);
        assert(inst_ok(p, l, k + 1));
        assert(item_ok(p, body, true));
        lemma_item_spec(p, body, s, x15);
        assert(look_behind(look) == behind && look_no(p, l, k) == no);
        // The lookaround holds as its body does `max` units
        // back; a position below `max` wraps the cursor past the
        // window, where the body does not match.
        if pos >= m {
            assert(x15 == pos - m);
            assert(pos - v.floor >= m);
        } else {
            assert(!(pos - v.floor >= m));
            assert(!units_hold(p, body, s, x15, 0)) by {
                assert(!(0 <= x15 + 0 < s.len()));
            }
            assert(local_item_spec(p, s, x15, body) is None);
        }
        assert(look1_holds(p, v, k, pos) == ((local_item_spec(p, s, x15, body) is Some) != look.negated));
        if !l.bail {
            assert(a.len() == 4);
            return lemma_look_body(is, mem, p, l, v, c, cfg, st, f, 4, d4, x15);
        }
        if super::btlookn::look1_wide(p, k) {
            // The wide guard: every unit of the `max` before the position.
            let a4 = seq![
                Insn::LdrBlk { t: 11, k: B_FLOOR },
                Insn::SubImm { d: 15, n: 2, imm: max },
                Insn::CmpReg { n: 11, m: 15 },
                bc(q + 3, Cond::Hi, no),
            ];
            let wg = super::btlookn::wguard_insns(q + 4, max, l.ncl, no);
            assert(a == a4 + wg);
            lemma_at_code_split(is, q, a4, wg);
            super::btlookn::lemma_wguard(q + 4, max, l.ncl, no);
            assert(no == look_no(p, l, k));
            return super::btlookn::lemma_behind_wide(is, mem, p, l, v, c, cfg, st, f, d4, x15);
        }
        // The guard: the unit before the position.
        let g = q + 4;
        let gl = lut_insns(g + 1, gset(l.ncl), l.ncl, true, no);
        let ga = seq![Insn::SubImm { d: 15, n: 2, imm: 1 }] + gl + seq![Insn::SubImm { d: 15, n: 2, imm: max }];
        let a4 = seq![
            Insn::LdrBlk { t: 11, k: B_FLOOR },
            Insn::SubImm { d: 15, n: 2, imm: max },
            Insn::CmpReg { n: 11, m: 15 },
            bc(q + 3, Cond::Hi, no),
        ];
        assert(a == a4 + ga);
        lemma_at_code_split(is, q, a4, ga);
        lemma_lut_len(g + 1, gset(l.ncl), l.ncl, true, no);
        let (jg, d5) = lemma_look_guard(is, d4, mem, l.ncl, max, g, no);
        lemma_then(is, c, d4, d5, mem, 4, jg);
        super::btscs::lemma_x1_then(is, c, d4, mem, 4, jg);
        if pos == 0 {
            assert(d5.m.pc == no);
            assert(!(pos - v.floor >= m));
            lemma_creach_here(is, d5, mem);
            return lemma_look_land(is, mem, p, l, v, c, cfg, st, f, 4 + jg, d5, no);
        }
        let uu = mem.subj[pos - 1] as int;
        assert(0 <= uu < 256);
        if in_b(l, uu) {
            assert(d5.m.pc == b3_pc());
            assert(d5.blk == c.blk);
            return Way { j: 4 + jg, e: d5, nx: Nx::B3 };
        }
        assert(d5.m.pc == q + a.len());
        assert(uu < 0x80);
        lemma_look_body(is, mem, p, l, v, c, cfg, st, f, 4 + jg, d5, x15)
}

} // verus!
