//! S-jit-2's model of the scalar forms ([`check::step`]), computed: one
//! step of the subset on 64-bit registers and the compare's operands,
//! proved equal to the spec. `tests::words_answer_as_the_program` runs
//! the encoder's words on it, and the C API's co-simulation test
//! (`exec::cosim_tests`) runs every scalar form, each register form and
//! condition included, on the hardware over random register states and
//! compares them with this (S-jit-2's row in JIT1.md).

// Register indexes are the subset's (below 32), and branch offsets stay
// within a program's words.
#![allow(
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    clippy::cast_possible_wrap
)]

use vstd::prelude::*;

use super::check::{Cond, Insn};
#[cfg(verus_keep_ghost)]
use super::check::{Mach, bt_form, lemma_pow2, m64, simm, step, step_bt, w32, wf, wf_bt};

verus! {

/// The machine state of 64-bit registers `x`, compare operands `(fa, fb)`
/// and instruction `pc`.
pub open spec fn mach_of(x: Seq<u64>, fa: u64, fb: u64, pc: int) -> Mach {
    Mach { x: x.map_values(|r: u64| r as int), fa: fa as int, fb: fb as int, pc }
}

/// `simm(imm, bits)` for a 19- or 26-bit field.
fn simm_x(imm: u32, bits: u32) -> (r: i64)
    requires
        bits == 19 || bits == 26,
        imm < 0x400_0000,
    ensures
        r as int == simm(imm, bits as nat),
        -0x400_0000 <= r < 0x400_0000,
{
    proof {
        lemma_pow2();
    }
    let full: i64 = if bits == 19 {
        0x8_0000
    } else {
        0x400_0000
    };
    if imm as i64 >= full / 2 {
        imm as i64 - full
    } else {
        imm as i64
    }
}

/// `x` with register `t` set to `v`.
fn set(x: &Vec<u64>, t: u32, v: u64) -> (r: Vec<u64>)
    requires
        t < 32,
        x@.len() == 32,
    ensures
        r@ == x@.update(t as int, v),
        r@.map_values(|q: u64| q as int) == x@.map_values(|q: u64| q as int).update(t as int, v as int),
{
    let mut r = x.clone();
    r.set(t as usize, v);
    assert(r@.map_values(|q: u64| q as int) =~= x@.map_values(|q: u64| q as int).update(t as int, v as int));
    r
}

/// A `w` register's value: the low 32 bits.
fn low32(v: u64) -> (r: u64)
    ensures
        r == v % 0x1_0000_0000,
{
    assert(v & 0xFFFF_FFFF == v % 0x1_0000_0000) by (bit_vector);
    v & 0xFFFF_FFFF
}

/// The condition `c` on the compare's operands.
fn holds(c: Cond, fa: u64, fb: u64) -> (r: bool)
    ensures
        r == match c {
            Cond::Eq => fa == fb,
            Cond::Ne => fa != fb,
            Cond::Hs => fa >= fb,
            Cond::Lo => fa < fb,
            Cond::Hi => fa > fb,
            Cond::Ls => fa <= fb,
        },
{
    match c {
        Cond::Eq => fa == fb,
        Cond::Ne => fa != fb,
        Cond::Hs => fa >= fb,
        Cond::Lo => fa < fb,
        Cond::Hi => fa > fb,
        Cond::Ls => fa <= fb,
    }
}

/// [`bt_form`].
fn is_bt(i: Insn) -> (r: bool)
    ensures
        r == bt_form(i),
{
    matches!(
        i,
        Insn::LdrBlk { .. } | Insn::StrBlk { .. } | Insn::FrStr { .. } | Insn::FrLdr { .. } | Insn::AddImm { .. }
            | Insn::SubImm { .. } | Insn::SubsX13 { .. } | Insn::Mov { .. } | Insn::AddReg { .. } | Insn::CmpReg { .. }
            | Insn::SubsW8 { .. } | Insn::LdpQCls { .. } | Insn::AndX9X16
    )
}

/// [`check::step_bt`]: the registers and flags of the backtracking
/// profile's own forms, from registers `x` and operands `(fa, fb)`, a load
/// reading `v`.
fn step_bt_x(i: Insn, x: &Vec<u64>, fa: u64, fb: u64, v: u64, Ghost(pc): Ghost<int>) -> (r: (Vec<u64>, u64, u64))
    requires
        x@.len() == 32,
        wf_bt(i),
        bt_form(i),
    ensures
        r.0@.len() == 32,
        mach_of(r.0@, r.1, r.2, pc) == step_bt(mach_of(x@, fa, fb, pc), i, v as int),
{
    reveal(step_bt);
    let ghost m = mach_of(x@, fa, fb, pc);
    assert(forall|k: int| 0 <= k < 32 ==> #[trigger] m.x[k] == x@[k] as int);
    let r = match i {
        Insn::LdrBlk { t, .. } => (set(x, t, v), fa, fb),
        Insn::FrLdr { t, .. } => (set(x, t, v), fa, fb),
        Insn::AddImm { d, n, imm } => (set(x, d, x[n as usize].wrapping_add(imm as u64)), fa, fb),
        Insn::SubImm { d, n, imm } => (set(x, d, x[n as usize].wrapping_sub(imm as u64)), fa, fb),
        Insn::SubsX13 { imm } => (set(x, 13, x[13].wrapping_sub(imm as u64)), x[13], imm as u64),
        Insn::Mov { d, s } => (set(x, d, x[s as usize]), fa, fb),
        Insn::AddReg { d, n, m } => (set(x, d, x[n as usize].wrapping_add(x[m as usize])), fa, fb),
        Insn::CmpReg { n, m } => (x.clone(), x[n as usize], x[m as usize]),
        Insn::SubsW8 { imm } => (set(x, 8, low32(x[8]).wrapping_sub(imm as u64) % 0x1_0000_0000), low32(x[8]), imm as u64),
        Insn::AndX9X16 => (set(x, 9, x[16] & 7), fa, fb),
        _ => (x.clone(), fa, fb),
    };
    proof {
        assert((v as int) % m64() == v as int);
        match i {
            Insn::AddImm { n, imm, .. } => {
                assert(x@[n as int].wrapping_add(imm as u64) as int == (x@[n as int] as int + imm as int) % m64());
            },
            Insn::SubImm { n, imm, .. } => {
                assert(x@[n as int].wrapping_sub(imm as u64) as int == (x@[n as int] as int - imm as int) % m64());
            },
            Insn::SubsX13 { imm } => {
                assert(x@[13].wrapping_sub(imm as u64) as int == (x@[13] as int - imm as int) % m64());
            },
            Insn::AddReg { n, m, .. } => {
                assert(x@[n as int].wrapping_add(x@[m as int]) as int == (x@[n as int] as int + x@[m as int] as int)
                    % m64());
            },
            Insn::SubsW8 { imm } => {
                let w = x@[8] % 0x1_0000_0000;
                let k = imm as u64;
                assert(w.wrapping_sub(k) % 0x1_0000_0000 == ((w as int - k as int) % 0x1_0000_0000) as u64)
                    by (bit_vector)
                    requires
                        w < 0x1_0000_0000,
                        k < 0x1000,
                ;
            },
            Insn::AndX9X16 => {
                let a = x@[16];
                assert(a & 7 == a % 8) by (bit_vector);
            },
            _ => {},
        }
        if !(i is LdrBlk || i is FrLdr || i is AddImm || i is SubImm || i is SubsX13 || i is Mov || i is AddReg
            || i is SubsW8 || i is AndX9X16) {
            assert(r.0@ == x@);
        }
    }
    r
}

/// [`check::step`]: `i` from registers `x`, operands `(fa, fb)` at `pc`,
/// a load reading `v`; `None` for `ret`.
pub fn step_x(i: Insn, x: &Vec<u64>, fa: u64, fb: u64, pc: i64, v: u64) -> (r: Option<(Vec<u64>, u64, u64, i64)>)
    requires
        x@.len() == 32,
        wf(i) || wf_bt(i),
        0 <= pc < 0x10_0000,
    ensures
        match step(mach_of(x@, fa, fb, pc as int), i, v as int) {
            None => r is None,
            Some(m) => r matches Some((y, a, b, q)) && y@.len() == 32 && m == mach_of(y@, a, b, q as int),
        },
{
    let ghost m = mach_of(x@, fa, fb, pc as int);
    assert(forall|k: int| 0 <= k < 32 ==> #[trigger] m.x[k] == x@[k] as int);
    // The next instruction.
    let next: i64 = match i {
        Insn::Ret => return None,
        Insn::B { imm } => pc + simm_x(imm, 26),
        Insn::BCond { cond, imm } => if holds(cond, fa, fb) {
            pc + simm_x(imm, 19)
        } else {
            pc + 1
        },
        Insn::CbX2 { nz, imm } => if (x[2] != 0) == nz {
            pc + simm_x(imm, 19)
        } else {
            pc + 1
        },
        Insn::CbW { r, nz, imm } => if (low32(x[r as usize]) != 0) == nz {
            pc + simm_x(imm, 19)
        } else {
            pc + 1
        },
        Insn::CbX { r, nz, imm } => if (x[r as usize] != 0) == nz {
            pc + simm_x(imm, 19)
        } else {
            pc + 1
        },
        _ => pc + 1,
    };
    let (y, a, b) = match i {
        Insn::CmpX2X1 => (x.clone(), x[2], x[1]),
        Insn::CmpImm { n, imm } => (x.clone(), x[n as usize] % 0x1_0000_0000, imm as u64),
        Insn::CmpW10W11 => (x.clone(), x[10] % 0x1_0000_0000, x[11] % 0x1_0000_0000),
        Insn::LdrbSubject { t, .. } => (set(x, t, v % 256), fa, fb),
        Insn::LdrbTable { t, .. } => (set(x, t, v % 256), fa, fb),
        Insn::AddX2 => (set(x, 2, x[2].wrapping_add(1)), fa, fb),
        Insn::SubX2 { t } => (set(x, t, x[2].wrapping_sub(1)), fa, fb),
        Insn::Movz { t, imm } => (set(x, t, imm as u64), fa, fb),
        Insn::MovX0X6 => (set(x, 0, x[6]), fa, fb),
        Insn::MovX6X2 => (set(x, 6, x[2]), fa, fb),
        Insn::LdrSlot { t, .. } => (set(x, t, v), fa, fb),
        Insn::SubLen => (set(x, 10, x[1].wrapping_sub(x[2])), fa, fb),
        Insn::CmpX10_16 => (x.clone(), x[10], 16),
        Insn::FmovW10 => (set(x, 10, v % 0x1_0000_0000), fa, fb),
        Insn::FmovX10 => (set(x, 10, v), fa, fb),
        Insn::Rbit => (set(x, 10, v), fa, fb),
        Insn::Clz => (set(x, 10, v % 65), fa, fb),
        Insn::AddX2By16 => (set(x, 2, x[2].wrapping_add(16)), fa, fb),
        Insn::AddX2Lsr => (set(x, 2, x[2].wrapping_add(x[10] / 4)), fa, fb),
        Insn::CmnX6 => (x.clone(), x[6], u64::MAX),
        Insn::MovX12X2 => (set(x, 12, x[2]), fa, fb),
        Insn::MovX2X12 => (set(x, 2, x[12]), fa, fb),
        Insn::MovzW13 { imm } => (set(x, 13, imm as u64), fa, fb),
        Insn::SubW13 => (set(x, 13, low32(x[13]).wrapping_sub(1) % 0x1_0000_0000), fa, fb),
        _ => if is_bt(i) {
            step_bt_x(i, x, fa, fb, v, Ghost(pc as int))
        } else {
            (x.clone(), fa, fb)
        },
    };
    proof {
        assert(x@[2] as int + 1 < 2 * m64());
        assert((v as int) % m64() == v as int);
        if i is SubLen {
            assert(x@[1].wrapping_sub(x@[2]) as int == (x@[1] as int - x@[2] as int) % m64());
        }
        if i is SubX2 {
            assert(x@[2].wrapping_sub(1) as int == (x@[2] as int - 1) % m64());
        }
        if i is AddX2 {
            assert(x@[2].wrapping_add(1) as int == (x@[2] as int + 1) % m64());
        }
        if i is AddX2By16 {
            assert(x@[2].wrapping_add(16) as int == (x@[2] as int + 16) % m64());
        }
        if i is AddX2Lsr {
            assert(x@[2].wrapping_add(x@[10] / 4) as int == (x@[2] as int + x@[10] as int / 4) % m64());
        }
        if i is SubW13 {
            let w = x@[13] % 0x1_0000_0000;
            assert(w.wrapping_sub(1) % 0x1_0000_0000 == ((w as int - 1) % 0x1_0000_0000) as u64) by (bit_vector)
                requires
                    w < 0x1_0000_0000,
            ;
        }
        assert(y@.map_values(|q: u64| q as int) =~= y@.map_values(|q: u64| q as int));
        if !(i is LdrbSubject || i is LdrbTable || i is AddX2 || i is SubX2 || i is Movz || i is MovX0X6 || i is MovX6X2
            || i is LdrSlot || i is SubLen || i is FmovW10 || i is FmovX10 || i is Rbit || i is Clz || i is AddX2By16
            || i is AddX2Lsr || i is MovX12X2 || i is MovX2X12 || i is MovzW13 || i is SubW13 || bt_form(i)) {
            assert(y@ == x@);
        }
        let _ = w32(0);
    }
    Some((y, a, b, next))
}

} // verus!
