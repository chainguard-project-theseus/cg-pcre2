//! The x86-64 model's meaning, computed: [`xstep_x`] runs one instruction
//! of the subset ([`X64`]) on a state of plain registers, flags and xmm
//! lanes ([`Xs`]), and is proved to reach the state [`xstep`], the trusted
//! meaning (S-jit-2-x64), gives, at the pc it gives, with the word it
//! stores. [`step`] and [`encode`] are its and the encoder's entry points
//! for the C API's co-simulation test (`exec::xcosim_tests`), which runs
//! each form on the processor and compares it with [`step`]: that is how
//! the model's reading of the instructions is checked against the
//! hardware, as `exec::cosim_tests` checks aarch64's against
//! `lanes` and `scalar::step_x`.

// Lanes and fields are bytes; register numbers are below 16.
#![allow(clippy::cast_possible_truncation)]

use vstd::prelude::*;

use crate::budget::try_reserve_exact;

#[cfg(verus_keep_ghost)]
use super::super::super::check::{m64, w32};
#[cfg(verus_keep_ghost)]
use super::super::super::lanes::{and_lanes, bit64, le64, orr_lanes, sub_lanes};
#[cfg(verus_keep_ghost)]
use super::super::super::vsim::vset;
use super::{Bits, Cc, Sse, X64, enc_into};
#[cfg(verus_keep_ghost)]
use super::{
    Xm, lemma_enc_len, m32, packuswb_lanes, pcmpeqb_lanes, pmaxub_lanes, psrlw_lanes, srel, sx8,
    xaddr, xbits, xcond, xlanes, xlen, xmov_mem, xnext, xput, xsat, xsse_len, xsse_wf, xstep,
    xtz_from, xvec, xwf, xword,
};

verus! {

/// A machine state [`xstep_x`] runs on: the 16 general registers, CF and
/// ZF, and the 16 xmm registers, lane `j` of register `k` at
/// `xmm[16k + j]`.
#[derive(Debug)]
pub struct Xs {
    /// The general registers, rax to r15.
    pub r: Vec<u64>,
    /// CF.
    pub cf: bool,
    /// ZF.
    pub zf: bool,
    /// The xmm registers' lanes, 16 a register.
    pub xmm: Vec<u8>,
}

/// The 16 lanes of xmm register `k` in `x`.
pub(crate) open spec fn xs_lanes(x: Seq<u8>, k: int) -> Seq<u8> {
    x.subrange(16 * k, 16 * k + 16)
}

/// `s` holds `m`'s general registers, flags and xmm registers.
pub(crate) open spec fn xs_is(s: Xs, m: Xm) -> bool {
    &&& s.r@.len() == 16
    &&& s.xmm@.len() == 256
    &&& m.r.len() == 16
    &&& forall|k: int| 0 <= k < 16 ==> #[trigger] m.r[k] == s.r@[k] as int
    &&& m.cf == s.cf
    &&& m.zf == s.zf
    &&& forall|k: int| 0 <= k < 16 ==> #[trigger] (m.xmm)(k) == xs_lanes(s.xmm@, k)
}

/// `w` is the word `i` loads from `m`'s memory, where it loads one
/// (`mov` from memory, `pop`).
pub(crate) open spec fn xs_word(m: Xm, i: X64, w: u64) -> bool {
    match i {
        X64::MovLoad { .. } => (m.stk)(xaddr(m, i)) == w as int,
        X64::Pop { .. } => (m.stk)(m.r[4]) == w as int,
        _ => true,
    }
}

/// `n`'s memory is `m`'s with the store `st` (a word's address and value),
/// if any.
pub(crate) open spec fn xs_stored(m: Xm, n: Xm, st: Option<(u64, u64)>) -> bool {
    forall|a: int|
        #[trigger] (n.stk)(a) == match st {
            Some((sa, sv)) => if a == sa as int {
                sv as int
            } else {
                (m.stk)(a)
            },
            None => (m.stk)(a),
        }
}

/// `i` reading `v` from `m` reaches a state `t` holds, with the memory
/// stored as `st` says.
pub(crate) open spec fn xs_after(m: Xm, i: X64, v: int, t: Xs, st: Option<(u64, u64)>) -> bool {
    match xstep(m, i, v) {
        Some(n) => xs_is(t, n) && xs_stored(m, n, st),
        None => false,
    }
}

/// From every state `s` holds that holds `w` where `i` loads a word, and
/// at which `i` does not return, [`xs_after`].
pub(crate) open spec fn xs_steps(s: Xs, i: X64, v: int, w: u64, t: Xs, st: Option<(u64, u64)>) -> bool {
    forall|m: Xm|
        #![trigger xs_after(m, i, v, t, st)]
        xs_is(s, m) && xs_word(m, i, w) && xnext(m, i) is Some ==> xs_after(m, i, v, t, st)
}

// ---------------------------------------------------------------------
// The registers and fields, computed.

/// `x` with register `d` set to `z`.
fn xset(x: &Vec<u64>, d: u8, z: u64) -> (r: Vec<u64>)
    requires
        d < 16,
        x@.len() == 16,
    ensures
        r@ == x@.update(d as int, z),
{
    let mut r = x.clone();
    r.set(d as usize, z);
    r
}

/// `t`, whose registers are `s`'s but for `d`, and whose xmm registers
/// are `s`'s, holds `n`, whose registers are `m`'s with `d` set to `t`'s
/// and whose flags are `t`'s.
proof fn lemma_xs_set(s: Xs, t: Xs, m: Xm, n: Xm, d: int)
    requires
        xs_is(s, m),
        0 <= d < 16,
        t.r@ == s.r@.update(d, t.r@[d]),
        t.xmm@ == s.xmm@,
        n.r == m.r.update(d, t.r@[d] as int),
        n.xmm == m.xmm,
        n.cf == t.cf,
        n.zf == t.zf,
    ensures
        xs_is(t, n),
{
    assert forall|k: int| 0 <= k < 16 implies #[trigger] n.r[k] == t.r@[k] as int by {
        if k != d {
            assert(m.r[k] == s.r@[k] as int);
        }
    }
    assert forall|k: int| 0 <= k < 16 implies #[trigger] (n.xmm)(k) == xs_lanes(t.xmm@, k) by {
        assert((m.xmm)(k) == xs_lanes(s.xmm@, k));
    }
}

/// `t`, whose registers and xmm registers are `s`'s, holds `n`, whose
/// registers and xmm registers are `m`'s and whose flags are `t`'s.
proof fn lemma_xs_flags(s: Xs, t: Xs, m: Xm, n: Xm)
    requires
        xs_is(s, m),
        t.r@ == s.r@,
        t.xmm@ == s.xmm@,
        n.r == m.r,
        n.xmm == m.xmm,
        n.cf == t.cf,
        n.zf == t.zf,
    ensures
        xs_is(t, n),
{
    assert forall|k: int| 0 <= k < 16 implies #[trigger] n.r[k] == t.r@[k] as int by {
        assert(m.r[k] == s.r@[k] as int);
    }
    assert forall|k: int| 0 <= k < 16 implies #[trigger] (n.xmm)(k) == xs_lanes(t.xmm@, k) by {
        assert((m.xmm)(k) == xs_lanes(s.xmm@, k));
    }
}

/// An imm8 sign-extended to 64 bits: [`sx8`] modulo 2^64.
fn sx8_x(imm: u8) -> (r: u64)
    ensures
        r as int == sx8(imm) % m64(),
{
    if imm < 128 {
        imm as u64
    } else {
        imm as u64 + 0xFFFF_FFFF_FFFF_FF00
    }
}

/// An imm8 sign-extended to 32 bits: [`sx8`] modulo 2^32.
fn sx8w_x(imm: u8) -> (r: u64)
    ensures
        r as int == sx8(imm) % m32(),
{
    if imm < 128 {
        imm as u64
    } else {
        imm as u64 + 0xFFFF_FF00
    }
}

/// An imm32 sign-extended to 64 bits: [`srel`] modulo 2^64.
fn sx32_x(imm: u32) -> (r: u64)
    ensures
        r as int == srel(imm) % m64(),
{
    if imm < 0x8000_0000 {
        imm as u64
    } else {
        imm as u64 + 0xFFFF_FFFF_0000_0000
    }
}

/// A register's low 32 bits: [`w32`].
fn w32_x(x: u64) -> (r: u64)
    ensures
        r as int == w32(x as int),
        r < 0x1_0000_0000,
{
    assert(x & 0xFFFF_FFFFu64 == x % 0x1_0000_0000u64) by (bit_vector);
    x & 0xFFFF_FFFF
}

/// `a + b` modulo 2^64, and whether it carries.
fn add64(a: u64, b: u64) -> (r: (u64, bool))
    ensures
        r.0 as int == (a + b) % m64(),
        r.1 == (a + b >= m64()),
{
    (a.wrapping_add(b), a > u64::MAX - b)
}

/// `a - b` modulo `2^n`, `n` 64 or 32, and whether it borrows.
fn sub_x(a: u64, b: u64, wide: bool) -> (r: (u64, bool))
    requires
        wide || (a < 0x1_0000_0000 && b < 0x1_0000_0000),
    ensures
        r.0 as int == (a - b) % (if wide {
            m64()
        } else {
            m32()
        }),
        r.1 == (a < b),
{
    if a >= b {
        (a - b, false)
    } else if wide {
        (a.wrapping_sub(b), true)
    } else {
        (a + 0x1_0000_0000 - b, true)
    }
}

/// `a` plus the sign-extended disp32 `disp`, modulo 2^64: the address
/// [`xaddr`] gives a `mov` to or from memory.
fn xdisp_x(a: u64, disp: u32) -> (r: u64)
    ensures
        r as int == (a + srel(disp)) % m64(),
{
    if disp < 0x8000_0000 {
        a.wrapping_add(disp as u64)
    } else {
        a.wrapping_sub(0x1_0000_0000 - disp as u64)
    }
}

/// [`xlen`], computed.
fn xlen_x(i: X64) -> (r: i64)
    ensures
        r as int == xlen(i),
{
    match i {
        X64::Endbr64 => 4,
        X64::Ret => 1,
        X64::Jmp { .. } => 5,
        X64::Jcc { .. } => 6,
        X64::MovRR { .. } | X64::SubRR { .. } | X64::CmpRR { .. } | X64::CmpRRW { .. } | X64::TestR { .. }
        | X64::TestRW { .. } => 3,
        X64::MovImm32 { .. } => 6,
        X64::MovzxLoad { b, .. } => if b % 8 == 5 {
            6
        } else {
            5
        },
        X64::AddImm8 { .. } | X64::SubImm8 { .. } | X64::SubImm8W { .. } | X64::CmpImm8 { .. } => 4,
        X64::CmpImm32W { .. } | X64::AddImm32 { .. } | X64::SubImm32 { .. } | X64::SubImm32W { .. } => 7,
        X64::Push { .. } | X64::Pop { .. } => 2,
        X64::MovStore { b, disp, .. } | X64::MovLoad { b, disp, .. } => (if disp < 0x80 {
            4
        } else {
            7
        }) + (if b % 8 == 4 {
            1
        } else {
            0
        }),
        X64::Bits { i } => match i {
            Bits::Tzcnt { .. } => 5,
            Bits::ShrImm8 { .. } | Bits::AndImm8 { .. } => 4,
            Bits::AddRR { .. } => 3,
        },
        X64::Sse { i } => match i {
            Sse::Psrlw { .. } | Sse::MovdquBX { .. } => 6,
            Sse::MovdquBD { .. } => 9,
            _ => 5,
        },
    }
}

/// [`srel`], computed.
fn srel_x(rel: u32) -> (r: i64)
    ensures
        r as int == srel(rel),
{
    if rel < 0x8000_0000 {
        rel as i64
    } else {
        rel as i64 - 0x1_0000_0000
    }
}

/// [`xcond`], computed.
fn xcond_x(cc: Cc, cf: bool, zf: bool) -> (r: bool)
    ensures
        r == xcond(cc, cf, zf),
{
    match cc {
        Cc::B => cf,
        Cc::Ae => !cf,
        Cc::E => zf,
        Cc::Ne => !zf,
        Cc::Be => cf || zf,
        Cc::A => !cf && !zf,
    }
}

/// [`xnext`] less the pc, computed: `None` for `ret`, else how far the pc
/// moves.
fn xnext_x(s: &Xs, i: X64) -> (r: Option<i64>)
    ensures
        r is None <==> i is Ret,
        forall|m: Xm|
            #![trigger xnext(m, i)]
            m.cf == s.cf && m.zf == s.zf ==> match xnext(m, i) {
                None => r is None,
                Some(pc) => (r matches Some(d) && pc == m.pc + d),
            },
{
    let l = xlen_x(i);
    match i {
        X64::Ret => None,
        X64::Jmp { rel } => Some(l + srel_x(rel)),
        X64::Jcc { cc, rel } => if xcond_x(cc, s.cf, s.zf) {
            Some(l + srel_x(rel))
        } else {
            Some(l)
        },
        _ => Some(l),
    }
}

/// [`xwf`], computed.
fn xwf_x(i: X64) -> (r: bool)
    ensures
        r == xwf(i),
{
    match i {
        X64::Endbr64 | X64::Ret | X64::Jmp { .. } | X64::Jcc { .. } => true,
        X64::MovRR { d, s } | X64::SubRR { d, s } => d < 16 && s < 16,
        X64::MovImm32 { d, .. }
        | X64::AddImm8 { d, .. }
        | X64::SubImm8 { d, .. }
        | X64::SubImm8W { d, .. }
        | X64::AddImm32 { d, .. }
        | X64::SubImm32 { d, .. }
        | X64::SubImm32W { d, .. } => d < 16,
        X64::MovzxLoad { d, b, x } => d < 16 && b < 16 && x < 16 && x != 4,
        X64::CmpRR { a, b } | X64::CmpRRW { a, b } => a < 16 && b < 16,
        X64::CmpImm8 { a, .. } | X64::CmpImm32W { a, .. } | X64::TestR { a } | X64::TestRW { a } => a < 16,
        X64::Push { s } => s < 16 && s != 4,
        X64::Pop { d } => d < 16 && d != 4,
        X64::MovStore { b, s, .. } => b < 16 && s < 16,
        X64::MovLoad { d, b, .. } => d < 16 && b < 16,
        X64::Bits { i } => match i {
            Bits::ShrImm8 { d, .. } | Bits::AndImm8 { d, .. } => d < 16,
            Bits::Tzcnt { d, s } | Bits::AddRR { d, s } => d < 16 && s < 16,
        },
        X64::Sse { i } => match i {
            Sse::Psrlw { d, .. } => d < 16,
            Sse::MovdquBX { d, b, x } => d < 16 && b < 16 && x < 16 && x != 4 && b % 8 != 5,
            Sse::MovdquBD { d, b, .. } => d < 16 && b < 16 && b % 8 != 4,
            Sse::Movdqa { d, s }
            | Sse::Pand { d, s }
            | Sse::Packuswb { d, s }
            | Sse::Pcmpeqb { d, s }
            | Sse::MovqRX { d, s }
            | Sse::Psubb { d, s }
            | Sse::Pmaxub { d, s }
            | Sse::Por { d, s } => d < 16 && s < 16,
        },
    }
}

// ---------------------------------------------------------------------
// The general forms.

/// The forms that write at most a register and leave the flags: the
/// branches, `endbr64`, the register and immediate `mov`s and `movzx`.
#[verifier::spinoff_prover]
fn xmove_x(s: &Xs, i: X64, v: u128, Ghost(w): Ghost<u64>) -> (t: Xs)
    requires
        s.r@.len() == 16,
        s.xmm@.len() == 256,
        xwf(i),
        i is Endbr64 || i is Jmp || i is Jcc || i is MovRR || i is MovImm32 || i is MovzxLoad,
    ensures
        xs_steps(*s, i, v as int, w, t, None),
{
    match i {
        X64::MovRR { d, s: r } => {
            let t = Xs { r: xset(&s.r, d, s.r[r as usize]), cf: s.cf, zf: s.zf, xmm: s.xmm.clone() };
            assert forall|m: Xm|
                xs_is(*s, m) && xs_word(m, i, w) && xnext(m, i) is Some implies #[trigger] xs_after(m, i, v as int, t, None) by {
                let n = xstep(m, i, v as int)->Some_0;
                assert(m.r[r as int] == s.r@[r as int] as int);
                lemma_xs_set(*s, t, m, n, d as int);
            }
            t
        },
        X64::MovImm32 { d, imm } => {
            let t = Xs { r: xset(&s.r, d, imm as u64), cf: s.cf, zf: s.zf, xmm: s.xmm.clone() };
            assert forall|m: Xm|
                xs_is(*s, m) && xs_word(m, i, w) && xnext(m, i) is Some implies #[trigger] xs_after(m, i, v as int, t, None) by {
                lemma_xs_set(*s, t, m, xstep(m, i, v as int)->Some_0, d as int);
            }
            t
        },
        X64::MovzxLoad { d, .. } => {
            let t = Xs { r: xset(&s.r, d, (v % 256) as u64), cf: s.cf, zf: s.zf, xmm: s.xmm.clone() };
            assert forall|m: Xm|
                xs_is(*s, m) && xs_word(m, i, w) && xnext(m, i) is Some implies #[trigger] xs_after(m, i, v as int, t, None) by {
                lemma_xs_set(*s, t, m, xstep(m, i, v as int)->Some_0, d as int);
            }
            t
        },
        _ => {
            let t = Xs { r: s.r.clone(), cf: s.cf, zf: s.zf, xmm: s.xmm.clone() };
            assert forall|m: Xm|
                xs_is(*s, m) && xs_word(m, i, w) && xnext(m, i) is Some implies #[trigger] xs_after(m, i, v as int, t, None) by {
                lemma_xs_flags(*s, t, m, xstep(m, i, v as int)->Some_0);
            }
            t
        },
    }
}

/// The arithmetic forms: `add` and `sub` of an imm8 or an imm32, the
/// 32-bit `sub`s and `sub` of registers, each writing its register and CF
/// and ZF.
#[verifier::spinoff_prover]
fn xarith_x(s: &Xs, i: X64, Ghost(v): Ghost<int>, Ghost(w): Ghost<u64>) -> (t: Xs)
    requires
        s.r@.len() == 16,
        s.xmm@.len() == 256,
        xwf(i),
        i is AddImm8 || i is SubImm8 || i is SubImm8W || i is SubRR || i is AddImm32 || i is SubImm32 || i is SubImm32W,
    ensures
        xs_steps(*s, i, v as int, w, t, None),
{
    let (d, z, c) = match i {
        X64::AddImm8 { d, imm } => {
            let (z, c) = add64(s.r[d as usize], sx8_x(imm));
            (d, z, c)
        },
        X64::SubImm8 { d, imm } => {
            let (z, c) = sub_x(s.r[d as usize], sx8_x(imm), true);
            (d, z, c)
        },
        X64::SubImm8W { d, imm } => {
            let (z, c) = sub_x(w32_x(s.r[d as usize]), sx8w_x(imm), false);
            (d, z, c)
        },
        X64::SubRR { d, s: r } => {
            let (z, c) = sub_x(s.r[d as usize], s.r[r as usize], true);
            (d, z, c)
        },
        X64::AddImm32 { d, imm } => {
            let (z, c) = add64(s.r[d as usize], sx32_x(imm));
            (d, z, c)
        },
        X64::SubImm32 { d, imm } => {
            let (z, c) = sub_x(s.r[d as usize], sx32_x(imm), true);
            (d, z, c)
        },
        X64::SubImm32W { d, imm } => {
            let (z, c) = sub_x(w32_x(s.r[d as usize]), imm as u64, false);
            (d, z, c)
        },
        _ => {
            assert(false);
            (0, 0, false)
        },
    };
    let t = Xs { r: xset(&s.r, d, z), cf: c, zf: z == 0, xmm: s.xmm.clone() };
    assert forall|m: Xm|
        xs_is(*s, m) && xs_word(m, i, w) && xnext(m, i) is Some implies #[trigger] xs_after(m, i, v as int, t, None) by {
        assert(m.r[d as int] == s.r@[d as int] as int);
        if let X64::SubRR { s: r, .. } = i {
            assert(m.r[r as int] == s.r@[r as int] as int);
        }
        lemma_xs_set(*s, t, m, xstep(m, i, v as int)->Some_0, d as int);
    }
    t
}

/// The compares and tests, each writing CF and ZF only.
#[verifier::spinoff_prover]
fn xcmp_x(s: &Xs, i: X64, Ghost(v): Ghost<int>, Ghost(w): Ghost<u64>) -> (t: Xs)
    requires
        s.r@.len() == 16,
        s.xmm@.len() == 256,
        xwf(i),
        i is CmpRR || i is CmpRRW || i is CmpImm8 || i is CmpImm32W || i is TestR || i is TestRW,
    ensures
        xs_steps(*s, i, v as int, w, t, None),
{
    let (z, c) = match i {
        X64::CmpRR { a, b } => sub_x(s.r[a as usize], s.r[b as usize], true),
        X64::CmpRRW { a, b } => sub_x(w32_x(s.r[a as usize]), w32_x(s.r[b as usize]), false),
        X64::CmpImm8 { a, imm } => sub_x(s.r[a as usize], sx8_x(imm), true),
        X64::CmpImm32W { a, imm } => sub_x(w32_x(s.r[a as usize]), imm as u64, false),
        X64::TestR { a } => (s.r[a as usize], false),
        X64::TestRW { a } => (w32_x(s.r[a as usize]), false),
        _ => {
            assert(false);
            (0, false)
        },
    };
    let t = Xs { r: s.r.clone(), cf: c, zf: z == 0, xmm: s.xmm.clone() };
    assert forall|m: Xm|
        xs_is(*s, m) && xs_word(m, i, w) && xnext(m, i) is Some implies #[trigger] xs_after(m, i, v as int, t, None) by {
        match i {
            X64::CmpRR { a, b } | X64::CmpRRW { a, b } => {
                assert(m.r[a as int] == s.r@[a as int] as int);
                assert(m.r[b as int] == s.r@[b as int] as int);
            },
            X64::CmpImm8 { a, .. } | X64::CmpImm32W { a, .. } | X64::TestR { a } | X64::TestRW { a } => {
                assert(m.r[a as int] == s.r@[a as int] as int);
            },
            _ => {},
        }
        lemma_xs_flags(*s, t, m, xstep(m, i, v as int)->Some_0);
    }
    t
}

/// `push`: rsp 8 lower, and the store of register `q` at it.
#[verifier::spinoff_prover]
fn xpush_x(s: &Xs, q: u8, Ghost(v): Ghost<int>, Ghost(w): Ghost<u64>) -> (r: (Xs, Option<(u64, u64)>))
    requires
        s.r@.len() == 16,
        s.xmm@.len() == 256,
        xwf(X64::Push { s: q }),
    ensures
        xs_steps(*s, X64::Push { s: q }, v as int, w, r.0, r.1),
{
    let ghost i = X64::Push { s: q };
    let (sp, _) = sub_x(s.r[4], 8, true);
    let t = Xs { r: xset(&s.r, 4, sp), cf: s.cf, zf: s.zf, xmm: s.xmm.clone() };
    let st = Some((sp, s.r[q as usize]));
    assert forall|m: Xm|
        xs_is(*s, m) && xs_word(m, i, w) && xnext(m, i) is Some implies #[trigger] xs_after(m, i, v as int, t, st) by {
        assert(m.r[4] == s.r@[4] as int);
        assert(m.r[q as int] == s.r@[q as int] as int);
        assert((m.r[4] - 8) % m64() == sp as int);
        lemma_xs_set(*s, t, m, xstep(m, i, v as int)->Some_0, 4);
    }
    (t, st)
}

/// `pop`: register `d` the word `w` at rsp, then rsp 8 higher.
#[verifier::spinoff_prover]
fn xpop_x(s: &Xs, d: u8, Ghost(v): Ghost<int>, w: u64) -> (t: Xs)
    requires
        s.r@.len() == 16,
        s.xmm@.len() == 256,
        xwf(X64::Pop { d }),
    ensures
        xs_steps(*s, X64::Pop { d }, v as int, w, t, None),
{
    let ghost i = X64::Pop { d };
    let (sp, _) = add64(s.r[4], 8);
    let t = Xs { r: xset(&xset(&s.r, d, w), 4, sp), cf: s.cf, zf: s.zf, xmm: s.xmm.clone() };
    assert forall|m: Xm|
        xs_is(*s, m) && xs_word(m, i, w) && xnext(m, i) is Some implies #[trigger] xs_after(m, i, v as int, t, None) by {
        let n = xstep(m, i, v as int)->Some_0;
        assert(m.r[4] == s.r@[4] as int);
        assert((w as int) % m64() == w as int);
        assert(n.r == m.r.update(d as int, w as int).update(4, sp as int));
        assert forall|k: int| 0 <= k < 16 implies #[trigger] n.r[k] == t.r@[k] as int by {
            if k != d && k != 4 {
                assert(m.r[k] == s.r@[k] as int);
            }
        }
        assert forall|k: int| 0 <= k < 16 implies #[trigger] (n.xmm)(k) == xs_lanes(t.xmm@, k) by {
            assert((m.xmm)(k) == xs_lanes(s.xmm@, k));
        }
    }
    t
}

/// `mov [b + disp32], q`: the store of register `q` at [`xaddr`].
#[verifier::spinoff_prover]
fn xstore_x(s: &Xs, b: u8, disp: u32, q: u8, Ghost(v): Ghost<int>, Ghost(w): Ghost<u64>) -> (r: (
    Xs,
    Option<(u64, u64)>,
))
    requires
        s.r@.len() == 16,
        s.xmm@.len() == 256,
        xwf(X64::MovStore { b, disp, s: q }),
    ensures
        xs_steps(*s, X64::MovStore { b, disp, s: q }, v as int, w, r.0, r.1),
{
    let ghost i = X64::MovStore { b, disp, s: q };
    let a = xdisp_x(s.r[b as usize], disp);
    let t = Xs { r: s.r.clone(), cf: s.cf, zf: s.zf, xmm: s.xmm.clone() };
    let st = Some((a, s.r[q as usize]));
    assert forall|m: Xm|
        xs_is(*s, m) && xs_word(m, i, w) && xnext(m, i) is Some implies #[trigger] xs_after(m, i, v as int, t, st) by {
        reveal(xmov_mem);
        assert(m.r[b as int] == s.r@[b as int] as int);
        assert(m.r[q as int] == s.r@[q as int] as int);
        assert(xaddr(m, i) == a as int);
        lemma_xs_flags(*s, t, m, xstep(m, i, v as int)->Some_0);
    }
    (t, st)
}

/// `mov d, [b + disp32]`: register `d` the word `w` at [`xaddr`].
#[verifier::spinoff_prover]
fn xload_x(s: &Xs, i: X64, Ghost(v): Ghost<int>, w: u64) -> (t: Xs)
    requires
        s.r@.len() == 16,
        s.xmm@.len() == 256,
        xwf(i),
        i is MovLoad,
    ensures
        xs_steps(*s, i, v as int, w, t, None),
{
    let d = match i {
        X64::MovLoad { d, .. } => d,
        _ => {
            assert(false);
            0
        },
    };
    let t = Xs { r: xset(&s.r, d, w), cf: s.cf, zf: s.zf, xmm: s.xmm.clone() };
    assert forall|m: Xm|
        xs_is(*s, m) && xs_word(m, i, w) && xnext(m, i) is Some implies #[trigger] xs_after(m, i, v as int, t, None) by {
        reveal(xmov_mem);
        assert((w as int) % m64() == w as int);
        lemma_xs_set(*s, t, m, xstep(m, i, v as int)->Some_0, d as int);
    }
    t
}

// ---------------------------------------------------------------------
// The bit counts and shifts.

/// [`xtz_from`] from bit 0, computed: `tzcnt`'s count.
fn tzcnt_x(x: u64) -> (r: u64)
    ensures
        r as int == xtz_from(x, 0) as int,
{
    let mut k: u64 = 0;
    while k < 64
        invariant
            k <= 64,
            xtz_from(x, k as nat) == xtz_from(x, 0),
        decreases 64 - k,
    {
        if (x >> k) & 1 == 1 {
            assert(bit64(x, k as int) == 1);
            return k;
        }
        assert(bit64(x, k as int) != 1);
        k += 1;
    }
    64
}

/// The bit-count and shift forms ([`xbits`]).
#[verifier::spinoff_prover]
fn xbits_x(s: &Xs, i: Bits, Ghost(v): Ghost<int>, Ghost(w): Ghost<u64>) -> (t: Xs)
    requires
        s.r@.len() == 16,
        s.xmm@.len() == 256,
        xwf(X64::Bits { i }),
    ensures
        xs_steps(*s, X64::Bits { i }, v as int, w, t, None),
{
    let ghost x = X64::Bits { i };
    match i {
        Bits::Tzcnt { d, s: q } => {
            let a = s.r[q as usize];
            let z = tzcnt_x(a);
            let t = Xs { r: xset(&s.r, d, z), cf: a == 0, zf: z == 0, xmm: s.xmm.clone() };
            assert forall|m: Xm|
                xs_is(*s, m) && xs_word(m, x, w) && xnext(m, x) is Some implies #[trigger] xs_after(m, x, v as int, t, None) by {
                reveal(xbits);
                assert(m.r[q as int] == s.r@[q as int] as int);
                assert(m.r[q as int] as u64 == a);
                lemma_xs_set(*s, t, m, xstep(m, x, v as int)->Some_0, d as int);
            }
            t
        },
        Bits::ShrImm8 { d, imm } => {
            let c = (imm % 64) as u64;
            let a = s.r[d as usize];
            let t = if c == 0 {
                Xs { r: s.r.clone(), cf: s.cf, zf: s.zf, xmm: s.xmm.clone() }
            } else {
                let z = a >> c;
                Xs { r: xset(&s.r, d, z), cf: (a >> (c - 1)) & 1 == 1, zf: z == 0, xmm: s.xmm.clone() }
            };
            assert forall|m: Xm|
                xs_is(*s, m) && xs_word(m, x, w) && xnext(m, x) is Some implies #[trigger] xs_after(m, x, v as int, t, None) by {
                reveal(xbits);
                assert(m.r[d as int] == s.r@[d as int] as int);
                assert(m.r[d as int] as u64 == a);
                if c == 0 {
                    lemma_xs_flags(*s, t, m, xstep(m, x, v as int)->Some_0);
                } else {
                    lemma_xs_set(*s, t, m, xstep(m, x, v as int)->Some_0, d as int);
                }
            }
            t
        },
        Bits::AddRR { d, s: q } => {
            let (z, c) = add64(s.r[d as usize], s.r[q as usize]);
            let t = Xs { r: xset(&s.r, d, z), cf: c, zf: z == 0, xmm: s.xmm.clone() };
            assert forall|m: Xm|
                xs_is(*s, m) && xs_word(m, x, w) && xnext(m, x) is Some implies #[trigger] xs_after(m, x, v as int, t, None) by {
                reveal(xbits);
                assert(m.r[d as int] == s.r@[d as int] as int);
                assert(m.r[q as int] == s.r@[q as int] as int);
                lemma_xs_set(*s, t, m, xstep(m, x, v as int)->Some_0, d as int);
            }
            t
        },
        Bits::AndImm8 { d, imm } => {
            let k: u64 = if imm < 0x80 {
                imm as u64
            } else {
                (imm as u64) | 0xFFFF_FFFF_FFFF_FF00u64
            };
            let z = s.r[d as usize] & k;
            let t = Xs { r: xset(&s.r, d, z), cf: false, zf: z == 0, xmm: s.xmm.clone() };
            assert forall|m: Xm|
                xs_is(*s, m) && xs_word(m, x, w) && xnext(m, x) is Some implies #[trigger] xs_after(m, x, v as int, t, None) by {
                reveal(xbits);
                assert(m.r[d as int] == s.r@[d as int] as int);
                assert(m.r[d as int] as u64 == s.r@[d as int]);
                assert(k == super::xsext8(imm));
                lemma_xs_set(*s, t, m, xstep(m, x, v as int)->Some_0, d as int);
            }
            t
        },
    }
}

// ---------------------------------------------------------------------
// The SSE forms.

/// The lanes an SSE form other than `movq` writes into its destination,
/// from the xmm registers `x` and the value `v` a load reads: [`xvec`]'s,
/// arm for arm.
pub(crate) open spec fn xsse_dst(x: spec_fn(int) -> Seq<u8>, i: Sse, v: int) -> Seq<u8> {
    match i {
        Sse::MovdquBX { .. } | Sse::MovdquBD { .. } => xlanes(v),
        Sse::Psubb { d, s } => sub_lanes(x(d as int), x(s as int)),
        Sse::Pmaxub { d, s } => pmaxub_lanes(x(d as int), x(s as int)),
        Sse::Por { d, s } => orr_lanes(x(d as int), x(s as int)),
        Sse::Movdqa { s, .. } => x(s as int),
        Sse::Psrlw { d, imm } => psrlw_lanes(x(d as int), imm),
        Sse::Pand { d, s } => and_lanes(x(d as int), x(s as int)),
        Sse::Packuswb { d, s } => packuswb_lanes(x(d as int), x(s as int)),
        Sse::Pcmpeqb { d, s } => pcmpeqb_lanes(x(d as int), x(s as int)),
        Sse::MovqRX { .. } => x(0),
    }
}

/// The xmm registers of a state [`Xs::xmm`] holds, by register.
pub(crate) open spec fn xs_regs(x: Seq<u8>) -> spec_fn(int) -> Seq<u8> {
    |k: int| xs_lanes(x, k)
}

/// The 16-bit lane `q` of xmm register `k` in `x`: [`xword`], computed.
fn xword_x(x: &Vec<u8>, k: u8, q: usize) -> (r: u16)
    requires
        x@.len() == 256,
        k < 16,
        q < 8,
    ensures
        r == xword(xs_lanes(x@, k as int), q as int),
{
    let b = 16 * k as usize + 2 * q;
    (x[b] as u16) | ((x[b + 1] as u16) << 8u16)
}

/// A word saturated to an unsigned byte: [`xsat`], computed.
fn xsat_x(w: u16) -> (r: u8)
    ensures
        r == xsat(w),
{
    if w >= 0x8000 {
        0
    } else if w > 0xFF {
        0xFF
    } else {
        w as u8
    }
}

/// Lane `j` of [`xsse_dst`], computed.
// `j % 2` as `psrlw_lanes` writes it.
#[allow(clippy::manual_is_multiple_of)]
#[verifier::spinoff_prover]
fn xsse_lane(x: &Vec<u8>, i: Sse, v: u128, j: usize) -> (r: u8)
    requires
        x@.len() == 256,
        xsse_wf(i),
        j < 16,
    ensures
        r == xsse_dst(xs_regs(x@), i, v as int)[j as int],
{
    let ghost g = xs_regs(x@);
    match i {
        Sse::MovdquBX { .. } | Sse::MovdquBD { .. } => (v >> (8 * j as u128)) as u8,
        Sse::Psubb { d, s } => {
            let (a, b) = (x[16 * d as usize + j], x[16 * s as usize + j]);
            assert(g(d as int)[j as int] == a && g(s as int)[j as int] == b);
            let z = ((a as u32 + 256 - b as u32) % 256) as u8;
            assert(z == ((a - b) % 256) as u8) by {
                if a >= b {
                    assert((a as int + 256 - b as int) % 256 == a - b);
                } else {
                    assert((a - b) % 256 == a as int + 256 - b as int);
                }
            }
            z
        },
        Sse::Pmaxub { d, s } => {
            let (a, b) = (x[16 * d as usize + j], x[16 * s as usize + j]);
            assert(g(d as int)[j as int] == a && g(s as int)[j as int] == b);
            if a > b {
                a
            } else {
                b
            }
        },
        Sse::Por { d, s } => {
            assert(g(d as int)[j as int] == x@[16 * d + j] && g(s as int)[j as int] == x@[16 * s + j]);
            x[16 * d as usize + j] | x[16 * s as usize + j]
        },
        Sse::Pand { d, s } => {
            assert(g(d as int)[j as int] == x@[16 * d + j] && g(s as int)[j as int] == x@[16 * s + j]);
            x[16 * d as usize + j] & x[16 * s as usize + j]
        },
        Sse::Pcmpeqb { d, s } => {
            assert(g(d as int)[j as int] == x@[16 * d + j] && g(s as int)[j as int] == x@[16 * s + j]);
            if x[16 * d as usize + j] == x[16 * s as usize + j] {
                0xFF
            } else {
                0
            }
        },
        Sse::Movdqa { s, .. } => {
            assert(g(s as int)[j as int] == x@[16 * s + j]);
            x[16 * s as usize + j]
        },
        Sse::Psrlw { d, imm } => {
            if imm > 15 {
                0
            } else {
                let h = xword_x(x, d, j / 2) >> (imm as u16);
                if j % 2 == 0 {
                    (h & 0xFF) as u8
                } else {
                    (h >> 8u16) as u8
                }
            }
        },
        Sse::Packuswb { d, s } => {
            if j < 8 {
                xsat_x(xword_x(x, d, j))
            } else {
                xsat_x(xword_x(x, s, j - 8))
            }
        },
        Sse::MovqRX { .. } => {
            assert(g(0)[j as int] == x@[j as int]);
            x[j]
        },
    }
}

/// `x` with xmm register `d` set to the 16 lanes `l`.
fn xset_lanes(x: &Vec<u8>, d: u8, l: &Vec<u8>) -> (r: Vec<u8>)
    requires
        x@.len() == 256,
        l@.len() == 16,
        d < 16,
    ensures
        r@.len() == 256,
        forall|k: int| 0 <= k < 16 ==> #[trigger] xs_lanes(r@, k) == vset(xs_regs(x@), d as int, l@)(k),
{
    let mut r = x.clone();
    let b = 16 * d as usize;
    let mut j: usize = 0;
    while j < 16
        invariant
            j <= 16,
            b == 16 * d,
            d < 16,
            x@.len() == 256,
            l@.len() == 16,
            r@.len() == 256,
            forall|p: int|
                0 <= p < 256 ==> #[trigger] r@[p] == if b <= p < b + j {
                    l@[p - b]
                } else {
                    x@[p]
                },
        decreases 16 - j,
    {
        r.set(b + j, l[j]);
        j += 1;
    }
    assert forall|k: int| 0 <= k < 16 implies #[trigger] xs_lanes(r@, k) == vset(xs_regs(x@), d as int, l@)(k) by {
        if k == d {
            assert(xs_lanes(r@, k) =~= l@);
        } else {
            assert(xs_lanes(r@, k) =~= xs_lanes(x@, k));
        }
    }
    r
}

/// [`le64`] of xmm register `k`'s lanes in `x`, computed: `movq`'s value.
fn xle64_x(x: &Vec<u8>, k: u8) -> (r: u64)
    requires
        x@.len() == 256,
        k < 16,
    ensures
        r == le64(xs_lanes(x@, k as int)),
{
    let b = 16 * k as usize;
    (x[b] as u64) | ((x[b + 1] as u64) << 8u64) | ((x[b + 2] as u64) << 16u64) | ((x[b + 3] as u64) << 24u64) | ((x[b
        + 4] as u64) << 32u64) | ((x[b + 5] as u64) << 40u64) | ((x[b + 6] as u64) << 48u64) | ((x[b + 7] as u64)
        << 56u64)
}

/// The SSE forms ([`xvec`]).
#[verifier::spinoff_prover]
fn xsse_x(s: &Xs, i: Sse, v: u128, Ghost(w): Ghost<u64>) -> (t: Xs)
    requires
        s.r@.len() == 16,
        s.xmm@.len() == 256,
        xwf(X64::Sse { i }),
    ensures
        xs_steps(*s, X64::Sse { i }, v as int, w, t, None),
{
    let ghost x = X64::Sse { i };
    if let Sse::MovqRX { d, s: q } = i {
        let t = Xs { r: xset(&s.r, d, xle64_x(&s.xmm, q)), cf: s.cf, zf: s.zf, xmm: s.xmm.clone() };
        assert forall|m: Xm|
            xs_is(*s, m) && xs_word(m, x, w) && xnext(m, x) is Some implies #[trigger] xs_after(m, x, v as int, t, None) by {
            reveal(xvec);
            assert((m.xmm)(q as int) == xs_lanes(s.xmm@, q as int));
            lemma_xs_set(*s, t, m, xstep(m, x, v as int)->Some_0, d as int);
        }
        return t;
    }
    let d = match i {
        Sse::Movdqa { d, .. } | Sse::Psrlw { d, .. } | Sse::Pand { d, .. } | Sse::Packuswb { d, .. }
        | Sse::Pcmpeqb { d, .. } | Sse::MovdquBX { d, .. } | Sse::MovdquBD { d, .. } | Sse::Psubb { d, .. }
        | Sse::Pmaxub { d, .. } | Sse::Por { d, .. } | Sse::MovqRX { d, .. } => d,
    };
    let mut l: Vec<u8> = Vec::new();
    let mut j: usize = 0;
    while j < 16
        invariant
            j <= 16,
            s.xmm@.len() == 256,
            xsse_wf(i),
            l@.len() == j,
            forall|p: int| 0 <= p < j ==> #[trigger] l@[p] == xsse_dst(xs_regs(s.xmm@), i, v as int)[p],
        decreases 16 - j,
    {
        l.push(xsse_lane(&s.xmm, i, v, j));
        j += 1;
    }
    proof {
        lemma_xsse_dst_len(xs_regs(s.xmm@), i, v as int);
        assert(l@ =~= xsse_dst(xs_regs(s.xmm@), i, v as int));
    }
    let t = Xs { r: s.r.clone(), cf: s.cf, zf: s.zf, xmm: xset_lanes(&s.xmm, d, &l) };
    assert forall|m: Xm|
        xs_is(*s, m) && xs_word(m, x, w) && xnext(m, x) is Some implies #[trigger] xs_after(m, x, v as int, t, None) by {
        reveal(xvec);
        assert forall|k: int| 0 <= k < 16 implies #[trigger] (m.xmm)(k) == xs_regs(s.xmm@)(k) by {
            assert((m.xmm)(k) == xs_lanes(s.xmm@, k));
        }
        lemma_xsse_dst_eq(m.xmm, xs_regs(s.xmm@), i, v as int);
        let n = xstep(m, x, v as int)->Some_0;
        assert(n.xmm == vset(m.xmm, d as int, xsse_dst(m.xmm, i, v as int)));
        assert forall|k: int| 0 <= k < 16 implies #[trigger] n.r[k] == t.r@[k] as int by {
            assert(m.r[k] == s.r@[k] as int);
        }
        assert forall|k: int| 0 <= k < 16 implies #[trigger] (n.xmm)(k) == xs_lanes(t.xmm@, k) by {
            assert(xs_lanes(t.xmm@, k) == vset(xs_regs(s.xmm@), d as int, l@)(k));
        }
    }
    t
}

/// [`xsse_dst`] reads the xmm registers below 16 only: from two register
/// files that agree on those, it is the same.
proof fn lemma_xsse_dst_eq(x: spec_fn(int) -> Seq<u8>, y: spec_fn(int) -> Seq<u8>, i: Sse, v: int)
    requires
        xsse_wf(i),
        forall|k: int| 0 <= k < 16 ==> #[trigger] x(k) == y(k),
    ensures
        xsse_dst(x, i, v) == xsse_dst(y, i, v),
{
    match i {
        Sse::Movdqa { d, s } | Sse::Pand { d, s } | Sse::Packuswb { d, s } | Sse::Pcmpeqb { d, s } | Sse::MovqRX { d, s }
        | Sse::Psubb { d, s } | Sse::Pmaxub { d, s } | Sse::Por { d, s } => {
            assert(x(d as int) == y(d as int));
            assert(x(s as int) == y(s as int));
            assert(x(0) == y(0));
        },
        Sse::Psrlw { d, .. } => {
            assert(x(d as int) == y(d as int));
        },
        Sse::MovdquBX { .. } | Sse::MovdquBD { .. } => {},
    }
}

/// [`xsse_dst`] is 16 lanes.
proof fn lemma_xsse_dst_len(x: spec_fn(int) -> Seq<u8>, i: Sse, v: int)
    requires
        forall|k: int| 0 <= k < 16 ==> (#[trigger] x(k)).len() == 16,
        xsse_wf(i),
    ensures
        xsse_dst(x, i, v).len() == 16,
{
}

// ---------------------------------------------------------------------
// One instruction.

/// [`xstep`], computed: `i` run from any state `s` holds, a byte or
/// `movdqu` load reading `v` and a word load `w` (where the state's
/// memory holds `w`), gives `None` exactly when [`xstep`] does (`ret`),
/// and otherwise a state that holds [`xstep`]'s, how far the pc moved,
/// and the word stored, if any, by address, the rest of the memory as it
/// was.
pub(crate) fn xstep_x(s: &Xs, i: X64, v: u128, w: u64) -> (r: Option<(Xs, i64, Option<(u64, u64)>)>)
    requires
        s.r@.len() == 16,
        s.xmm@.len() == 256,
        xwf(i),
    ensures
        forall|m: Xm|
            #![trigger xstep(m, i, v as int)]
            xs_is(*s, m) && xs_word(m, i, w) ==> match xstep(m, i, v as int) {
                None => r is None,
                Some(n) => (r matches Some((t, d, st)) && xs_is(t, n) && n.pc == m.pc + d && xs_stored(m, n, st)),
            },
{
    hide(xstep);
    let d = match xnext_x(s, i) {
        None => {
            assert forall|m: Xm| xs_is(*s, m) && xs_word(m, i, w) implies #[trigger] xstep(m, i, v as int) is None by {
                assert(xnext(m, i) is None);
                lemma_xstep_next(m, i, v as int);
            }
            return None;
        },
        Some(d) => d,
    };
    let (t, st) = match i {
        X64::Endbr64 | X64::Jmp { .. } | X64::Jcc { .. } | X64::MovRR { .. } | X64::MovImm32 { .. }
        | X64::MovzxLoad { .. } => (xmove_x(s, i, v, Ghost(w)), None),
        X64::AddImm8 { .. }
        | X64::SubImm8 { .. }
        | X64::SubImm8W { .. }
        | X64::SubRR { .. }
        | X64::AddImm32 { .. }
        | X64::SubImm32 { .. }
        | X64::SubImm32W { .. } => (
            xarith_x(s, i, Ghost(v as int), Ghost(w)),
            None,
        ),
        X64::CmpRR { .. } | X64::CmpRRW { .. } | X64::CmpImm8 { .. } | X64::CmpImm32W { .. } | X64::TestR { .. }
        | X64::TestRW { .. } => (xcmp_x(s, i, Ghost(v as int), Ghost(w)), None),
        X64::Push { s: q } => xpush_x(s, q, Ghost(v as int), Ghost(w)),
        X64::Pop { d } => (xpop_x(s, d, Ghost(v as int), w), None),
        X64::MovStore { b, disp, s: q } => xstore_x(s, b, disp, q, Ghost(v as int), Ghost(w)),
        X64::MovLoad { .. } => (xload_x(s, i, Ghost(v as int), w), None),
        X64::Bits { i: b } => (xbits_x(s, b, Ghost(v as int), Ghost(w)), None),
        X64::Sse { i: e } => (xsse_x(s, e, v, Ghost(w)), None),
        X64::Ret => {
            assert(false);
            return None;
        },
    };
    assert forall|m: Xm| xs_is(*s, m) && xs_word(m, i, w) implies match #[trigger] xstep(m, i, v as int) {
        None => false,
        Some(n) => xs_is(t, n) && n.pc == m.pc + d && xs_stored(m, n, st),
    } by {
        assert(xnext(m, i) matches Some(pc) && pc == m.pc + d);
        assert(xs_after(m, i, v as int, t, st));
        lemma_xstep_next(m, i, v as int);
    }
    Some((t, d, st))
}

/// [`xstep`] returns exactly where [`xnext`] does, and otherwise moves the
/// pc to [`xnext`]'s.
proof fn lemma_xstep_next(m: Xm, i: X64, v: int)
    ensures
        xstep(m, i, v) is None <==> xnext(m, i) is None,
        xstep(m, i, v) matches Some(n) ==> xnext(m, i) == Some(n.pc),
{
}

/// [`xstep_x`] for the C API's co-simulation test: `i` run from `s`
/// (registers, flags and xmm lanes), a byte or `movdqu` load reading `v`
/// and a word load `w`, giving the state after it, how far the pc moved
/// and the word it stores, if any, by address. `None` for `ret`, and for
/// a state not of 16 registers and 256 lanes or an instruction outside
/// the model's operands ([`xwf`]).
pub fn step(s: &Xs, i: X64, v: u128, w: u64) -> Option<(Xs, i64, Option<(u64, u64)>)> {
    if s.r.len() != 16 || s.xmm.len() != 256 || !xwf_x(i) {
        return None;
    }
    xstep_x(s, i, v, w)
}

/// [`enc_into`] for the C API's co-simulation test: `i`'s bytes, or
/// `None` if the allocation fails.
pub fn encode(i: X64) -> Option<Vec<u8>> {
    let mut out: Vec<u8> = Vec::new();
    if try_reserve_exact(&mut out, 16).is_err() {
        return None;
    }
    proof {
        lemma_enc_len(i);
        assert(xlen(i) <= 9) by {
            if let X64::Sse { i: e } = i {
                assert(xsse_len(e) <= 9);
            }
        }
    }
    enc_into(&mut out, i);
    Some(out)
}

} // verus!
