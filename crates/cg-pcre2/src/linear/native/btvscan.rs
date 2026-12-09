//! The next start's vector skip (`btsim::vscan_insns`, `vscan2_insns`):
//! the linear profile's scan idiom (`vsim`) in the backtracking profile's
//! memory model, for one range of units or two. From the start in x2 it
//! moves on only over units outside the skip's ranges, 16 at a time while
//! 16 are left, and stops at the first unit of a range in the 16 it loaded
//! ([`lemma_vscan`]); the per-unit loop after it then ends where it would
//! have from the start.

// `Bm` and `BMem` are ghost: they exist only in proofs.
#![allow(missing_debug_implementations)]

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btrun::{lemma_at, lemma_exec_b_one, lemma_s_b, lemma_s_bc, lemma_then, place, regs_ok};
#[cfg(verus_keep_ghost)]
use super::btsim::{
    BMem, Bm, BtLay, b_to, bc, cbx, exec_b, step_b, vec_len, vin, vk_of, vregs_b, vs_insns,
    vscan_insns, vscan2_insns,
};
#[cfg(verus_keep_ghost)]
use super::check::{Cond, Insn, Mach, m64, step_bt};
#[cfg(verus_keep_ghost)]
use super::lanes::{clz_from, clz64, cmhs_lanes, le64, orr_lanes, rbit64, shrn_lanes, sub_lanes};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_rel19, rel19};
#[cfg(verus_keep_ghost)]
use super::vsim::{first, lane01, lemma_first, lemma_first_lane, lemma_packed_zero, vset};

verus! {

/// `c` with the registers `x` and the program counter `pc`.
pub(crate) open spec fn mvb(c: Bm, pc: int, x: Seq<int>) -> Bm {
    Bm { m: Mach { x, pc, ..c.m }, ..c }
}

/// A vector form at the program counter: the vector registers it writes,
/// nothing else but the program counter.
proof fn lemma_bs_vec(is: Seq<Insn>, c: Bm, mem: BMem, i: Insn)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == i,
        i is LdrQ || i is LdpQCls || i is VSub || i is VCmhs || i is Shrn || i is VOrr,
    ensures
        exec_b(is, c, mem, 1) == Some(Bm { m: Mach { pc: c.m.pc + 1, ..c.m }, v: vregs_b(c, i, mem), ..c }),
{
    reveal(step_b);
    reveal(step_bt);
    lemma_exec_b_one(is, c, mem);
}

/// A write of x10 at the program counter (`sub x10, x1, x2`, `fmov x10,
/// d5`, `rbit` and `clz`): the value `val` the step makes.
proof fn lemma_bs_x10(is: Seq<Insn>, c: Bm, mem: BMem, i: Insn, val: int)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == i,
        regs_ok(c.m),
        i == Insn::SubLen ==> c.m.x[2] <= c.m.x[1] && val == c.m.x[1] - c.m.x[2],
        i == Insn::FmovX10 ==> val == le64((c.v)(5)) as int,
        i == Insn::Rbit ==> val == rbit64(c.m.x[10] as u64) as int,
        i == Insn::Clz ==> val == clz64(c.m.x[10] as u64) as int,
        i == Insn::SubLen || i == Insn::FmovX10 || i == Insn::Rbit || i == Insn::Clz,
    ensures
        exec_b(is, c, mem, 1) == Some(mvb(c, c.m.pc + 1, c.m.x.update(10, val))),
{
    reveal(step_b);
    lemma_exec_b_one(is, c, mem);
    if i == Insn::SubLen {
        vstd::arithmetic::div_mod::lemma_small_mod(val as nat, m64() as nat);
    } else if i == Insn::FmovX10 {
        vstd::arithmetic::div_mod::lemma_small_mod(val as nat, m64() as nat);
    } else if i == Insn::Rbit {
        vstd::arithmetic::div_mod::lemma_small_mod(val as nat, m64() as nat);
    } else {
        lemma_clz_le(c.m.x[10] as u64, 0);
        vstd::arithmetic::div_mod::lemma_small_mod(val as nat, 65nat);
    }
}

/// `clz` counts at most 64.
proof fn lemma_clz_le(y: u64, k: nat)
    ensures
        clz_from(y, k) <= 64,
    decreases 64 - k,
{
    if k < 64 {
        lemma_clz_le(y, k + 1);
    }
}

/// `cmp x10, #16` at the program counter.
proof fn lemma_bs_cmp16(is: Seq<Insn>, c: Bm, mem: BMem)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == Insn::CmpX10_16,
    ensures
        exec_b(is, c, mem, 1) == Some(Bm { m: Mach { fa: c.m.x[10], fb: 16, pc: c.m.pc + 1, ..c.m }, ..c }),
{
    reveal(step_b);
    lemma_exec_b_one(is, c, mem);
}

/// `add x2, x2, #16` and `add x2, x2, x10, lsr #2` at the program counter,
/// moving the position on by `d` within the range of a 64-bit register.
proof fn lemma_bs_x2(is: Seq<Insn>, c: Bm, mem: BMem, i: Insn, d: int)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == i,
        regs_ok(c.m),
        i == Insn::AddX2By16 ==> d == 16,
        i == Insn::AddX2Lsr ==> d == c.m.x[10] / 4,
        i == Insn::AddX2By16 || i == Insn::AddX2Lsr,
        0 <= c.m.x[2] + d < m64(),
    ensures
        exec_b(is, c, mem, 1) == Some(mvb(c, c.m.pc + 1, c.m.x.update(2, c.m.x[2] + d))),
{
    reveal(step_b);
    lemma_exec_b_one(is, c, mem);
    vstd::arithmetic::div_mod::lemma_small_mod((c.m.x[2] + d) as nat, m64() as nat);
}

/// `cbnz x10, to` at the program counter, in range.
proof fn lemma_bs_cbnz10(is: Seq<Insn>, c: Bm, mem: BMem, to: int)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == (Insn::CbX { r: 10, nz: true, imm: rel19(c.m.pc, to) }),
        place(c.m.pc),
        place(to),
    ensures
        exec_b(is, c, mem, 1) == Some(
            Bm {
                m: Mach {
                    pc: if c.m.x[10] != 0 {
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
    reveal(step_b);
    reveal(step_bt);
    lemma_exec_b_one(is, c, mem);
}

/// The first range's mask of the 16 units `s`: all ones for a unit of it.
pub(crate) open spec fn vmask1(l: BtLay, s: Seq<u8>) -> Seq<u8> {
    cmhs_lanes(vk_of(l).subrange(16, 32), sub_lanes(s, vk_of(l).subrange(0, 16)))
}

/// The second range's mask of the 16 units `s`.
pub(crate) open spec fn vmask2(l: BtLay, s: Seq<u8>) -> Seq<u8> {
    cmhs_lanes(vk_of(l).subrange(48, 64), sub_lanes(s, vk_of(l).subrange(32, 48)))
}

/// A unit `u` of the ranges has a lane all ones in the mask of the 16
/// units it is among, every other unit a lane zero: the first range's
/// mask, or with two ranges the two masks or-ed.
pub(crate) open spec fn vmask(l: BtLay, s: Seq<u8>) -> Seq<u8> {
    if l.vec2 {
        orr_lanes(vmask1(l, s), vmask2(l, s))
    } else {
        vmask1(l, s)
    }
}

/// One range's mask lane: all ones exactly for a unit in the range `lo`,
/// `span` after it.
proof fn lemma_range_lane(u: u8, lo: int, span: int)
    requires
        0 <= lo < 256,
        0 <= span < 256,
    ensures
        (((u - (lo as u8)) % 256) as u8 as int == (u as int - lo) % 256),
{
}

/// The mask's lanes are 0 or all ones, all ones exactly for the units of
/// the ranges.
proof fn lemma_vmask(l: BtLay, s: Seq<u8>)
    requires
        s.len() == 16,
        0 <= l.vlo < 256,
        0 <= l.vspan < 256,
        l.vec2 ==> 0 <= l.vlo2 < 256 && 0 <= l.vspan2 < 256,
    ensures
        vmask(l, s).len() == 16,
        forall|j: int| 0 <= j < 16 ==> lane01(#[trigger] vmask(l, s)[j]),
        forall|j: int| 0 <= j < 16 ==> (#[trigger] vmask(l, s)[j] != 0) == vin(l, s[j] as int),
{
    let k = vk_of(l);
    assert forall|j: int| 0 <= j < 16 implies (#[trigger] vmask1(l, s)[j] != 0) == ((s[j] as int - l.vlo) % 256 <= l.vspan)
        && lane01(vmask1(l, s)[j]) by {
        assert(k.subrange(0, 16)[j] == l.vlo as u8);
        assert(k.subrange(16, 32)[j] == l.vspan as u8);
        lemma_range_lane(s[j], l.vlo, l.vspan);
    }
    if l.vec2 {
        assert forall|j: int| 0 <= j < 16 implies (#[trigger] vmask2(l, s)[j] != 0) == ((s[j] as int - l.vlo2) % 256
            <= l.vspan2) && lane01(vmask2(l, s)[j]) by {
            assert(k.subrange(32, 48)[j] == l.vlo2 as u8);
            assert(k.subrange(48, 64)[j] == l.vspan2 as u8);
            lemma_range_lane(s[j], l.vlo2, l.vspan2);
        }
        assert forall|j: int| 0 <= j < 16 implies lane01(#[trigger] vmask(l, s)[j]) && (vmask(l, s)[j] != 0) == vin(
            l,
            s[j] as int,
        ) by {
            let a = vmask1(l, s)[j];
            let b = vmask2(l, s)[j];
            assert(vmask(l, s)[j] == a | b);
            assert(lane01(a | b) && ((a | b) != 0) == (a != 0 || b != 0)) by (bit_vector)
                requires
                    a == 0 || a == 0xFF,
                    b == 0 || b == 0xFF,
            ;
        }
    }
}

/// The scan's loop with its head at `h` and `w` mask words past the first
/// range's (0, or 3 for the second range's: `sub`, `cmhs` and `orr`): the
/// units left against 16, the load, the masks, their packing and test, the
/// move by 16 back to the head, and the found arm to its end `h + 14 + w`.
pub(crate) open spec fn vloop_code(is: Seq<Insn>, h: int, w: int) -> bool {
    &&& w == 0 || w == 3
    &&& 0 <= h
    &&& h + 13 + w < is.len()
    &&& is[h] == Insn::SubLen
    &&& is[h + 1] == Insn::CmpX10_16
    &&& is[h + 2] == bc(h + 2, Cond::Lo, h + 14 + w)
    &&& is[h + 3] == Insn::LdrQ
    &&& is[h + 4] == (Insn::VSub { m: 16 })
    &&& is[h + 5] == (Insn::VCmhs { i: 4, n: 17 })
    &&& w == 3 ==> is[h + 6] == (Insn::VSub { m: 18 }) && is[h + 7] == (Insn::VCmhs { i: 1, n: 19 }) && is[h + 8]
        == Insn::VOrr
    &&& is[h + 6 + w] == Insn::Shrn
    &&& is[h + 7 + w] == Insn::FmovX10
    &&& is[h + 8 + w] == cbx(h + 8 + w, 10, true, h + 11 + w)
    &&& is[h + 9 + w] == Insn::AddX2By16
    &&& is[h + 10 + w] == b_to(h + 10 + w, h)
    &&& is[h + 11 + w] == Insn::Rbit
    &&& is[h + 12 + w] == Insn::Clz
    &&& is[h + 13 + w] == Insn::AddX2Lsr
}

/// The mask words past the first range's: 3 with a second range.
pub(crate) open spec fn vw(l: BtLay) -> int {
    if l.vec2 {
        3
    } else {
        0
    }
}

/// The scan at `q` ([`vs_insns`]): the constants' loads (one, or two with
/// a second range), then the loop at `q + 1` or `q + 2`, its end at `q +
/// vec_len(l)`.
proof fn lemma_vs_code(is: Seq<Insn>, q: int, l: BtLay)
    requires
        at_code(is, q, vs_insns(q, l)),
        l.vec,
        0 <= q,
    ensures
        is[q] == (Insn::LdpQCls { k: 0 }),
        l.vec2 ==> is[q + 1] == (Insn::LdpQCls { k: 1 }),
        vloop_code(is, q + 1 + vw(l) / 3, vw(l)),
        q + 1 + vw(l) / 3 + 14 + vw(l) == q + vec_len(l),
{
    reveal(vs_insns);
    if l.vec2 {
        let t = vscan2_insns(q);
        assert forall|j: int| 0 <= j < 19 implies is[q + j] == t[j] by {
            lemma_at(is, q, t, j);
        }
        lemma_at(is, q, t, 18);
        assert(is[q + 2 + 2] == t[4]);
        assert(is[q + 2 + 6] == t[8]);
        assert(is[q + 2 + 7] == t[9]);
        assert(is[q + 2 + 8] == t[10]);
        assert(is[q + 2 + 9] == t[11]);
        assert(is[q + 2 + 10] == t[12]);
        assert(is[q + 2 + 11] == t[13]);
        assert(is[q + 2 + 12] == t[14]);
        assert(is[q + 2 + 13] == t[15]);
        assert(is[q + 2 + 14] == t[16]);
        assert(is[q + 2 + 15] == t[17]);
        assert(is[q + 2 + 16] == t[18]);
    } else {
        let t = vscan_insns(q);
        assert forall|j: int| 0 <= j < 15 implies is[q + j] == t[j] by {
            lemma_at(is, q, t, j);
        }
        lemma_at(is, q, t, 14);
        assert(is[q + 1 + 2] == t[3]);
        assert(is[q + 1 + 6] == t[7]);
        assert(is[q + 1 + 7] == t[8]);
        assert(is[q + 1 + 8] == t[9]);
        assert(is[q + 1 + 9] == t[10]);
        assert(is[q + 1 + 10] == t[11]);
        assert(is[q + 1 + 11] == t[12]);
        assert(is[q + 1 + 12] == t[13]);
        assert(is[q + 1 + 13] == t[14]);
    }
}

/// What the scan's loop needs: its code at `h` ([`vloop_code`], `w` the
/// layout's [`vw`]), its end in range, the window at x2 below x1, the
/// constants in v16 and v17 (and v18 and v19 with a second range), and
/// the ranges' bounds.
pub(crate) open spec fn vloop_pre(is: Seq<Insn>, c: Bm, mem: BMem, l: BtLay, h: int, w: int) -> bool {
    &&& vloop_code(is, h, w)
    &&& w == vw(l)
    &&& place(h)
    &&& place(h + 14 + w)
    &&& regs_ok(c.m)
    &&& c.m.x[1] == mem.subj.len()
    &&& c.m.x[2] <= c.m.x[1]
    &&& 0 <= l.vlo < 256
    &&& 0 <= l.vspan < 256
    &&& l.vec2 ==> 0 <= l.vlo2 < 256 && 0 <= l.vspan2 < 256
    &&& (c.v)(16) == vk_of(l).subrange(0, 16)
    &&& (c.v)(17) == vk_of(l).subrange(16, 32)
    &&& l.vec2 ==> (c.v)(18) == vk_of(l).subrange(32, 48) && (c.v)(19) == vk_of(l).subrange(48, 64)
}

/// `d` is `c` but for x2, x10, the flags, the program counter and the
/// vector registers: what the scan writes.
pub(crate) open spec fn vkept(d: Bm, c: Bm) -> bool {
    &&& regs_ok(d.m)
    &&& d.blk == c.blk
    &&& d.fr == c.fr
    &&& forall|i: int| 0 <= i < 32 && i != 2 && i != 10 ==> #[trigger] d.m.x[i] == c.m.x[i]
}

/// [`vkept`] composes.
proof fn lemma_vkept_trans(a: Bm, b: Bm, c: Bm)
    requires
        vkept(a, b),
        vkept(b, c),
    ensures
        vkept(a, c),
{
    assert forall|i: int| 0 <= i < 32 && i != 2 && i != 10 implies #[trigger] a.m.x[i] == c.m.x[i] by {
        assert(b.m.x[i] == c.m.x[i]);
    }
}

/// Where the scan from `c` ends, `d`: at `e`, the per-unit loop's head,
/// the position moved on only over units outside the ranges, the block,
/// the frames and every register but x2 and x10 kept.
pub(crate) open spec fn vscan_post(d: Bm, c: Bm, mem: BMem, l: BtLay, e: int) -> bool {
    &&& d.m.pc == e
    &&& vkept(d, c)
    &&& c.m.x[2] <= d.m.x[2] <= c.m.x[1]
    &&& forall|r: int| #![trigger mem.subj[r]] c.m.x[2] <= r < d.m.x[2] ==> !vin(l, mem.subj[r] as int)
}

/// The scan's 16 units at x2, `j0` the first lane of the ranges (the mask
/// nonzero): the found arm at `f` (`rbit; clz; add x2, x2, x10, lsr #2`)
/// moves the position to it.
#[verifier::spinoff_prover]
proof fn lemma_vfound_b(is: Seq<Insn>, c: Bm, mem: BMem, f: int, mk: Seq<u8>, j0: int) -> (r: (nat, Bm))
    requires
        0 <= f,
        f + 2 < is.len(),
        is[f] == Insn::Rbit,
        is[f + 1] == Insn::Clz,
        is[f + 2] == Insn::AddX2Lsr,
        regs_ok(c.m),
        c.m.pc == f,
        c.m.x[2] + 16 <= c.m.x[1],
        mk.len() == 16,
        forall|j: int| 0 <= j < 16 ==> lane01(#[trigger] mk[j]),
        0 <= j0 < 16,
        mk[j0] != 0,
        forall|j: int| 0 <= j < j0 ==> #[trigger] mk[j] == 0,
        c.m.x[10] == le64(shrn_lanes(mk)) as int,
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.m.pc == f + 3,
        vkept(r.1, c),
        r.1.m.x[2] == c.m.x[2] + j0,
{
    let px = le64(shrn_lanes(mk));
    let rx = rbit64(px);
    assert((c.m.x[10] as u64) == px);
    lemma_bs_x10(is, c, mem, Insn::Rbit, rx as int);
    let c1 = mvb(c, f + 1, c.m.x.update(10, rx as int));
    lemma_first_lane(mk, j0);
    assert((c1.m.x[10] as u64) == rx);
    lemma_bs_x10(is, c1, mem, Insn::Clz, 4 * j0);
    let c2 = mvb(c1, f + 2, c1.m.x.update(10, 4 * j0));
    assert(c2.m.x[10] / 4 == j0);
    lemma_bs_x2(is, c2, mem, Insn::AddX2Lsr, j0);
    let c3 = mvb(c2, f + 3, c2.m.x.update(2, c2.m.x[2] + j0));
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_then(is, c, c2, c3, mem, 2, 1);
    assert forall|i: int| 0 <= i < 32 && i != 2 && i != 10 implies #[trigger] c3.m.x[i] == c.m.x[i] by {}
    (3, c3)
}

/// What the masks' words from `h + 4` leave: the program counter at the
/// packing `h + 6 + w`, the registers, the block and the frames as they
/// were, the mask of the 16 units `s` in v4, and the constants kept.
pub(crate) open spec fn masked(d: Bm, c: Bm, l: BtLay, h: int, w: int, s: Seq<u8>) -> bool {
    &&& d.m == (Mach { pc: h + 6 + w, ..c.m })
    &&& d.blk == c.blk
    &&& d.fr == c.fr
    &&& (d.v)(4) == vmask(l, s)
    &&& (d.v)(16) == (c.v)(16) && (d.v)(17) == (c.v)(17)
    &&& (d.v)(18) == (c.v)(18) && (d.v)(19) == (c.v)(19)
}

/// The first range's mask at `h + 4` (one range): into v4.
#[verifier::spinoff_prover]
proof fn lemma_vmask1_b(is: Seq<Insn>, c: Bm, mem: BMem, l: BtLay, h: int, s: Seq<u8>) -> (r: (nat, Bm))
    requires
        vloop_pre(is, c, mem, l, h, 0),
        c.m.pc == h + 4,
        (c.v)(0) == s,
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        masked(r.1, c, l, h, 0, s),
{
    lemma_bs_vec(is, c, mem, Insn::VSub { m: 16 });
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_bs_vec(is, c1, mem, Insn::VCmhs { i: 4, n: 17 });
    let c2 = exec_b(is, c1, mem, 1)->0;
    assert((c2.v)(4) == vmask1(l, s));
    lemma_then(is, c, c1, c2, mem, 1, 1);
    (2, c2)
}

/// The two ranges' masks at `h + 4`: the first's into v4, the second's
/// into v1, or-ed into v4.
#[verifier::spinoff_prover]
proof fn lemma_vmask2_b(is: Seq<Insn>, c: Bm, mem: BMem, l: BtLay, h: int, s: Seq<u8>) -> (r: (nat, Bm))
    requires
        vloop_pre(is, c, mem, l, h, 3),
        c.m.pc == h + 4,
        (c.v)(0) == s,
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        masked(r.1, c, l, h, 3, s),
{
    lemma_bs_vec(is, c, mem, Insn::VSub { m: 16 });
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_bs_vec(is, c1, mem, Insn::VCmhs { i: 4, n: 17 });
    let c2 = exec_b(is, c1, mem, 1)->0;
    assert((c2.v)(4) == vmask1(l, s));
    lemma_bs_vec(is, c2, mem, Insn::VSub { m: 18 });
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_bs_vec(is, c3, mem, Insn::VCmhs { i: 1, n: 19 });
    let c4 = exec_b(is, c3, mem, 1)->0;
    assert((c4.v)(1) == vmask2(l, s));
    lemma_bs_vec(is, c4, mem, Insn::VOrr);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_then(is, c, c2, c3, mem, 2, 1);
    lemma_then(is, c, c3, c4, mem, 3, 1);
    lemma_then(is, c, c4, c5, mem, 4, 1);
    (5, c5)
}

/// The packing at `h + 6 + w` of the mask `mk` in v4: x10 the packed
/// word, then the `cbnz` to the found arm `h + 11 + w`, else on.
#[verifier::spinoff_prover]
proof fn lemma_vpack_b(is: Seq<Insn>, c: Bm, mem: BMem, l: BtLay, h: int, w: int, mk: Seq<u8>) -> (r: (nat, Bm))
    requires
        vloop_pre(is, c, mem, l, h, w),
        c.m.pc == h + 6 + w,
        (c.v)(4) == mk,
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        ({
            let px = le64(shrn_lanes(mk));
            &&& r.1.m.pc == if px != 0 {
                h + 11 + w
            } else {
                h + 9 + w
            }
            &&& vkept(r.1, c)
            &&& r.1.m.x[2] == c.m.x[2]
            &&& r.1.m.x[10] == px as int
            &&& (r.1.v)(16) == (c.v)(16) && (r.1.v)(17) == (c.v)(17)
            &&& (r.1.v)(18) == (c.v)(18) && (r.1.v)(19) == (c.v)(19)
        }),
{
    let x = c.m.x;
    lemma_bs_vec(is, c, mem, Insn::Shrn);
    let c7 = exec_b(is, c, mem, 1)->0;
    assert((c7.v)(5) == shrn_lanes(mk));
    let px = le64(shrn_lanes(mk));
    lemma_bs_x10(is, c7, mem, Insn::FmovX10, px as int);
    let c8 = mvb(c7, h + 8 + w, c7.m.x.update(10, px as int));
    lemma_then(is, c, c7, c8, mem, 1, 1);
    lemma_bs_cbnz10(is, c8, mem, h + 11 + w);
    let c9 = exec_b(is, c8, mem, 1)->0;
    lemma_then(is, c, c8, c9, mem, 2, 1);
    assert forall|i: int| 0 <= i < 32 && i != 2 && i != 10 implies #[trigger] c9.m.x[i] == x[i] by {}
    (3, c9)
}

/// The scan's 16 units at x2 (16 left), from the load at `h + 3` to its
/// `cbnz` taken or not: x10 holds the packed mask of the ranges' units
/// ([`vmask`]), nonzero exactly when one of them is in a range.
#[verifier::spinoff_prover]
proof fn lemma_vmask_b(is: Seq<Insn>, c: Bm, mem: BMem, l: BtLay, h: int, w: int) -> (r: (nat, Bm))
    requires
        vloop_pre(is, c, mem, l, h, w),
        c.m.pc == h + 3,
        c.m.x[2] + 16 <= c.m.x[1],
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        ({
            let mk = vmask(l, mem.subj.subrange(c.m.x[2], c.m.x[2] + 16));
            let px = le64(shrn_lanes(mk));
            &&& r.1.m.pc == if px != 0 {
                h + 11 + w
            } else {
                h + 9 + w
            }
            &&& vkept(r.1, c)
            &&& r.1.m.x[2] == c.m.x[2]
            &&& r.1.m.x[10] == px as int
            &&& mk.len() == 16
            &&& (forall|j: int| 0 <= j < 16 ==> lane01(#[trigger] mk[j]))
            &&& (forall|j: int| 0 <= j < 16 ==> (#[trigger] mk[j] != 0) == vin(l, mem.subj[c.m.x[2] + j] as int))
            &&& (px == 0) == (forall|j: int| 0 <= j < 16 ==> mk[j] == 0)
            &&& (r.1.v)(16) == (c.v)(16) && (r.1.v)(17) == (c.v)(17)
            &&& (r.1.v)(18) == (c.v)(18) && (r.1.v)(19) == (c.v)(19)
        }),
{
    let x = c.m.x;
    let s = mem.subj.subrange(x[2], x[2] + 16);
    lemma_bs_vec(is, c, mem, Insn::LdrQ);
    let c4 = exec_b(is, c, mem, 1)->0;
    assert((c4.v)(0) == s);
    let mk = vmask(l, s);
    let (k6, c6) = if w == 3 {
        lemma_vmask2_b(is, c4, mem, l, h, s)
    } else {
        lemma_vmask1_b(is, c4, mem, l, h, s)
    };
    lemma_then(is, c, c4, c6, mem, 1, k6);
    let (k9, c9) = lemma_vpack_b(is, c6, mem, l, h, w, mk);
    lemma_then(is, c, c6, c9, mem, 1 + k6, k9);
    lemma_vmask(l, s);
    lemma_packed_zero(mk);
    assert forall|j: int| 0 <= j < 16 implies (#[trigger] mk[j] != 0) == vin(l, mem.subj[x[2] + j] as int) by {
        assert(s[j] == mem.subj[x[2] + j]);
    }
    assert forall|i: int| 0 <= i < 32 && i != 2 && i != 10 implies #[trigger] c9.m.x[i] == x[i] by {
        assert(c6.m.x[i] == x[i]);
    }
    ((1 + k6 + k9) as nat, c9)
}

/// The scan's loop head at `h`: the units left into x10, against 16, on
/// to the per-unit loop at `h + 14 + w` with fewer, else to the load at
/// `h + 3`.
#[verifier::spinoff_prover]
proof fn lemma_vhead_b(is: Seq<Insn>, c: Bm, mem: BMem, l: BtLay, h: int, w: int) -> (r: (nat, Bm))
    requires
        vloop_pre(is, c, mem, l, h, w),
        c.m.pc == h,
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.m.pc == if c.m.x[1] - c.m.x[2] < 16 {
            h + 14 + w
        } else {
            h + 3
        },
        vkept(r.1, c),
        r.1.m.x[2] == c.m.x[2],
        r.1.v == c.v,
{
    let x = c.m.x;
    lemma_bs_x10(is, c, mem, Insn::SubLen, x[1] - x[2]);
    let c1 = mvb(c, h + 1, x.update(10, x[1] - x[2]));
    lemma_bs_cmp16(is, c1, mem);
    let c2 = Bm { m: Mach { fa: x[1] - x[2], fb: 16, pc: h + 2, ..c1.m }, ..c1 };
    lemma_s_bc(is, c2, mem, Cond::Lo, h + 14 + w);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_then(is, c, c2, c3, mem, 2, 1);
    assert forall|i: int| 0 <= i < 32 && i != 2 && i != 10 implies #[trigger] c3.m.x[i] == x[i] by {}
    (3, c3)
}

/// None of the 16 units in the ranges: at `n`, on 16, back to the loop's
/// head `h`.
#[verifier::spinoff_prover]
proof fn lemma_vnone_b(is: Seq<Insn>, c: Bm, mem: BMem, n: int, h: int) -> (r: (nat, Bm))
    requires
        0 <= n,
        n + 1 < is.len(),
        is[n] == Insn::AddX2By16,
        is[n + 1] == b_to(n + 1, h),
        place(n + 1),
        place(h),
        regs_ok(c.m),
        c.m.pc == n,
        c.m.x[2] + 16 <= c.m.x[1],
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.m.pc == h,
        vkept(r.1, c),
        r.1.m.x[2] == c.m.x[2] + 16,
        r.1.v == c.v,
{
    lemma_bs_x2(is, c, mem, Insn::AddX2By16, 16);
    let c1 = mvb(c, n + 1, c.m.x.update(2, c.m.x[2] + 16));
    lemma_s_b(is, c1, mem, h);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    assert forall|i: int| 0 <= i < 32 && i != 2 && i != 10 implies #[trigger] c2.m.x[i] == c.m.x[i] by {}
    (2, c2)
}

/// The scan's loop from its head `h`, the constants loaded: as
/// [`vscan_post`] says, its end `h + 14 + w`.
#[verifier::spinoff_prover]
proof fn lemma_vloop_b(is: Seq<Insn>, c: Bm, mem: BMem, l: BtLay, h: int, w: int) -> (r: (nat, Bm))
    requires
        vloop_pre(is, c, mem, l, h, w),
        c.m.pc == h,
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        vscan_post(r.1, c, mem, l, h + 14 + w),
    decreases c.m.x[1] - c.m.x[2],
{
    let x = c.m.x;
    let (k3, c3) = lemma_vhead_b(is, c, mem, l, h, w);
    if x[1] - x[2] < 16 {
        return (k3, c3);
    }
    let (k9, c9) = lemma_vmask_b(is, c3, mem, l, h, w);
    lemma_then(is, c, c3, c9, mem, k3, k9);
    lemma_vkept_trans(c9, c3, c);
    let mk = vmask(l, mem.subj.subrange(x[2], x[2] + 16));
    let px = le64(shrn_lanes(mk));
    if px != 0 {
        lemma_first(mk, 0);
        let j0 = first(mk, 0);
        let (k10, c10) = lemma_vfound_b(is, c9, mem, h + 11 + w, mk, j0);
        lemma_then(is, c, c9, c10, mem, (k3 + k9) as nat, k10);
        lemma_vkept_trans(c10, c9, c);
        lemma_vrange_none(mem, l, x[2], c10.m.x[2], mk);
        ((k3 + k9 + k10) as nat, c10)
    } else {
        let (k11, c11) = lemma_vnone_b(is, c9, mem, h + 9 + w, h);
        lemma_then(is, c, c9, c11, mem, (k3 + k9) as nat, k11);
        lemma_vkept_trans(c11, c9, c);
        let (k12, c12) = lemma_vloop_b(is, c11, mem, l, h, w);
        lemma_then(is, c, c11, c12, mem, (k3 + k9 + k11) as nat, k12);
        lemma_vkept_trans(c12, c11, c);
        lemma_vrange_none(mem, l, x[2], x[2] + 16, mk);
        lemma_vpost_join(mem, l, x[2], c11.m.x[2], c12.m.x[2]);
        ((k3 + k9 + k11 + k12) as nat, c12)
    }
}

/// The units from `a` to `b`, the first lanes of the mask of the 16 at `a`
/// (all zero up to `b`), are outside the ranges.
proof fn lemma_vrange_none(mem: BMem, l: BtLay, a: int, b: int, mk: Seq<u8>)
    requires
        a <= b <= a + 16,
        forall|j: int| 0 <= j < b - a ==> mk[j] == 0,
        forall|j: int| 0 <= j < 16 ==> (#[trigger] mk[j] != 0) == vin(l, mem.subj[a + j] as int),
    ensures
        forall|r: int| #![trigger mem.subj[r]] a <= r < b ==> !vin(l, mem.subj[r] as int),
{
    assert forall|r: int| #![trigger mem.subj[r]] a <= r < b implies !vin(l, mem.subj[r] as int) by {
        assert(mk[r - a] == 0);
        assert(a + (r - a) == r);
    }
}

/// Two stretches of units outside the ranges make one.
proof fn lemma_vpost_join(mem: BMem, l: BtLay, a: int, b: int, c: int)
    requires
        forall|r: int| #![trigger mem.subj[r]] a <= r < b ==> !vin(l, mem.subj[r] as int),
        forall|r: int| #![trigger mem.subj[r]] b <= r < c ==> !vin(l, mem.subj[r] as int),
    ensures
        forall|r: int| #![trigger mem.subj[r]] a <= r < c ==> !vin(l, mem.subj[r] as int),
{
}

/// The vector scan at `q` ([`vs_insns`]) from `c`: its constants from past
/// the class map ([`vk_of`]), then the loop, as [`vscan_post`] says, its
/// end `q + vec_len(l)`.
pub(crate) proof fn lemma_vscan(is: Seq<Insn>, c: Bm, mem: BMem, l: BtLay, q: int) -> (r: (nat, Bm))
    requires
        l.vec,
        at_code(is, q, vs_insns(q, l)),
        c.m.pc == q,
        place(q),
        place(q + vec_len(l)),
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        c.m.x[2] <= c.m.x[1],
        0 <= l.vlo < 256,
        0 <= l.vspan < 256,
        l.vec2 ==> 0 <= l.vlo2 < 256 && 0 <= l.vspan2 < 256,
        mem.vk == vk_of(l),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        vscan_post(r.1, c, mem, l, q + vec_len(l)),
{
    lemma_vs_code(is, q, l);
    let w = vw(l);
    let h = q + 1 + w / 3;
    lemma_bs_vec(is, c, mem, Insn::LdpQCls { k: 0 });
    let c1 = exec_b(is, c, mem, 1)->0;
    assert((c1.v)(16) == vk_of(l).subrange(0, 16));
    assert((c1.v)(17) == vk_of(l).subrange(16, 32));
    let mut c2 = c1;
    let mut k2: nat = 1;
    if l.vec2 {
        lemma_bs_vec(is, c1, mem, Insn::LdpQCls { k: 1 });
        let d = exec_b(is, c1, mem, 1)->0;
        assert((d.v)(18) == vk_of(l).subrange(32, 48));
        assert((d.v)(19) == vk_of(l).subrange(48, 64));
        assert((d.v)(16) == vk_of(l).subrange(0, 16));
        assert((d.v)(17) == vk_of(l).subrange(16, 32));
        lemma_then(is, c, c1, d, mem, 1, 1);
        c2 = d;
        k2 = 2;
    }
    assert(exec_b(is, c, mem, k2) == Some(c2));
    assert(c2.m.pc == h && c2.m.x == c.m.x);
    assert(place(h));
    let (k, d) = lemma_vloop_b(is, c2, mem, l, h, w);
    lemma_then(is, c, c2, d, mem, k2, k);
    assert forall|i: int| 0 <= i < 32 && i != 2 && i != 10 implies #[trigger] d.m.x[i] == c.m.x[i] by {
        assert(d.m.x[i] == c2.m.x[i]);
    }
    ((k2 + k) as nat, d)
}

} // verus!
