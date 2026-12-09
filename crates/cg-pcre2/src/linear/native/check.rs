//! The native code's checker (verus/theorems/JIT1.md statement 2): a
//! verified decoder for the frozen aarch64 subset the encoder emits,
//! and a check that a program in it is memory safe.
//!
//! [`decode`] reads one word as one of the subset's forms ([`Insn`]), and
//! is proved against the subset's encodings ([`enc`]): a word it decodes
//! is the encoding of what it returns. Every other word, and every operand
//! outside the subset's (a register the code may not touch, a slot past
//! [`WIDE`]: the slot field is 5 bits), is refused, so a decoded program never names `sp`, never
//! writes the registers that hold the subject, its length, the slot arrays
//! or the tables, and has no indirect branch but the return.
//!
//! [`check`] then runs a small forward dataflow over facts about the
//! position register (`x2 < x1`, `x2 <= x1`, `x2 > 0`, `x10 == x2 - 1`, a
//! byte in `x9`, ...), and checks the result is a certificate ([`cert`]):
//! entry holds it, every instruction keeps it along every edge, every
//! branch lands inside the code, and every load and store is in bounds
//! under it. [`lemma_cert_safe`] proves that a certificate makes every run
//! of the code from the entry state safe, over [`step`], the subset's
//! meaning (the trusted encoding model, S-jit-2):
//! - every subject unit load is below the subject's length, at `x2` after
//!   `cmp x2, x1; b.hs` or at `x2 - 1` after `cbz x2` not taken;
//! - every 16-unit load (`ldr q0, [x0, x2]`) has 16 units left, after
//!   `sub x10, x1, x2; cmp x10, #16; b.lo`;
//! - every table load is below 256, and every vector constant within the
//!   word table's [`WORD_BYTES`];
//! - every store is into a slot array (`out` or `path`) below the arrays'
//!   width `w`, 16 or 32 ([`within`], which [`cert`] checks of every
//!   instruction);
//! - every jump is inside the code, and the position only moves forward
//!   within the subject (`x2 <= x1` throughout).
//!
//! Nothing here runs machine code.

// Branch offsets are signed word counts within a program of at most
// `MAX_WORDS` words, so the casts between `usize`, `i64` and `u32` below
// are in range (the tests' too).
#![allow(
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    clippy::cast_possible_wrap
)]
// Comparisons, not `RangeInclusive::contains`: vstd states it only through `contains_spec`.
#![allow(clippy::manual_range_contains)]
// `Env` and `Mach` are ghost: they exist only in proofs.
#![allow(missing_debug_implementations)]

use vstd::prelude::*;

verus! {

/// The slots in each of the two slot arrays (`out`, `path`) of a program
/// of at most 8 groups: its code stores below 16 ([`within`]).
pub const SLOTS: u32 = 16;

/// The most slots in each slot array, a program of 9 to 16 groups's: the
/// subset's slot field is 5 bits ([`decode`]), and a certificate bounds
/// the code's slots by its arrays' width ([`cert`]).
pub const WIDE: u32 = 32;

/// A condition `b.cond` tests, after a compare: equal, not equal, unsigned
/// higher or same, unsigned lower, and, in the backtracking profile only
/// (`btcheck`), unsigned higher and lower or same.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Cond {
    /// `EQ` (0).
    Eq,
    /// `NE` (1).
    Ne,
    /// `HS` (2).
    Hs,
    /// `LO` (3).
    Lo,
    /// `HI` (8).
    Hi,
    /// `LS` (9).
    Ls,
}

/// One instruction of the frozen subset, with its operand fields as they
/// sit in the word (a branch's offset is its raw immediate field).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Insn {
    /// `bti c`.
    Bti,
    /// `ret`.
    Ret,
    /// `b label`, `imm` the 26-bit word offset field.
    B { imm: u32 },
    /// `b.cond label`, `imm` the 19-bit word offset field.
    BCond { cond: Cond, imm: u32 },
    /// `cbz x2` (`nz` false) or `cbnz x2` (true).
    CbX2 { nz: bool, imm: u32 },
    /// `cbz wR` or `cbnz wR`, `r` 8 or 10.
    CbW { r: u32, nz: bool, imm: u32 },
    /// `cmp x2, x1`.
    CmpX2X1,
    /// `cmp wN, #imm` with `n` 9 or 10.
    CmpImm { n: u32, imm: u32 },
    /// `cmp w10, w11`.
    CmpW10W11,
    /// `ldrb wT, [x0, xM]`: a subject unit.
    LdrbSubject { t: u32, m: u32 },
    /// `ldrb wT, [xB, xT]`: a table entry, `b` 5 (classes) or 7 (word).
    LdrbTable { t: u32, b: u32 },
    /// `add x2, x2, #1`.
    AddX2,
    /// `sub xT, x2, #1` with `t` 10 or 11.
    SubX2 { t: u32 },
    /// `movz wT, #imm` with `t` 8, 10 or 11 and `imm` 0 or 1.
    Movz { t: u32, imm: u32 },
    /// `mov x0, x6`.
    MovX0X6,
    /// `mov x6, x2`.
    MovX6X2,
    /// `str x2, [xB, #8k]` with `b` 3 (out) or 4 (path).
    StrX2 { b: u32, k: u32 },
    /// `ldr xT, [x4, #8k]` with `t` 9 or 11: a path slot.
    LdrSlot { t: u32, k: u32 },
    /// `str xT, [x3, #8k]` with `t` 9 or 11: an output slot.
    StrSlot { t: u32, k: u32 },
    /// `sub x10, x1, x2`: the units left.
    SubLen,
    /// `cmp x10, #16`.
    CmpX10_16,
    /// `ldr q0, [x0, x2]`: 16 subject units.
    LdrQ,
    /// `ldr qD, [x7, #16imm]` with `d` in 16..=23: a constant from the word table.
    LdrQTable { d: u32, imm: u32 },
    /// `sub v1.16b, v0.16b, vM.16b`, `m` in {16, 18, 20, 22}.
    VSub { m: u32 },
    /// `cmhs vI.16b, vN.16b, v1.16b`, `i` in {1, 4}, `n` in {17, 19, 21, 23}.
    VCmhs { i: u32, n: u32 },
    /// `cmhi vI.16b, v1.16b, vM.16b`, `i` in {1, 4}, `m` in {17, 19, 21, 23}.
    VCmhi { i: u32, m: u32 },
    /// `orr v4.16b, v4.16b, v1.16b`.
    VOrr,
    /// `and v4.16b, v4.16b, v1.16b`.
    VAnd,
    /// `umaxv b5, v4.16b`.
    Umaxv,
    /// `fmov w10, s5`.
    FmovW10,
    /// `shrn v5.8b, v4.8h, #4`.
    Shrn,
    /// `fmov x10, d5`.
    FmovX10,
    /// `rbit x10, x10`.
    Rbit,
    /// `clz x10, x10`.
    Clz,
    /// `add x2, x2, #16`.
    AddX2By16,
    /// `add x2, x2, x10, lsr #2`.
    AddX2Lsr,
    /// `cmn x6, #1`: whether x6 is `usize::MAX` (a find program's try end).
    CmnX6,
    /// `mov x12, x2`: the try's start.
    MovX12X2,
    /// `mov x2, x12`: back to the try's start.
    MovX2X12,
    /// `movz w13, #imm` with `imm` at most [`KMAX`]: the tries left.
    MovzW13 { imm: u32 },
    /// `sub w13, w13, #1`.
    SubW13,
    /// `str xT, [x4, #8k]` with `t` 6 or 12: a path slot.
    StrPath { t: u32, k: u32 },
    // The backtracking profile's forms (`btcheck`, `wf_bt`); the linear
    // profile (`wf`) admits only `cbz`/`cbnz x10` of them.
    /// `ldr xT, [x3, #8k]`: a word of the block.
    LdrBlk { t: u32, k: u32 },
    /// `str xT, [x3, #8k]`: a variable or result word of the block.
    StrBlk { t: u32, k: u32 },
    /// `str xT, [x6, #8k]`: a word of the frame being pushed.
    FrStr { t: u32, k: u32 },
    /// `ldr xT, [x16, #8k]`: a word of the frame being popped.
    FrLdr { t: u32, k: u32 },
    /// `add xD, xN, #imm`.
    AddImm { d: u32, n: u32, imm: u32 },
    /// `sub xD, xN, #imm`.
    SubImm { d: u32, n: u32, imm: u32 },
    /// `subs x13, x13, #imm`: a heap charge.
    SubsX13 { imm: u32 },
    /// `mov xD, xS`.
    Mov { d: u32, s: u32 },
    /// `add xD, xN, xM`.
    AddReg { d: u32, n: u32, m: u32 },
    /// `cmp xN, xM`.
    CmpReg { n: u32, m: u32 },
    /// `cbz xR` (`nz` false) or `cbnz xR` (true); in the linear profile
    /// `r` is 10, the vector scan's packed mask.
    CbX { r: u32, nz: bool, imm: u32 },
    /// `subs w8, w8, #imm`: `imm` match calls charged.
    SubsW8 { imm: u32 },
    /// `ldp q(16 + 2k), q(17 + 2k), [x5, #256 + 32k]` with `k` 0 or 1: the
    /// next start's vector skip's constants for its range `k`, from past
    /// the class map.
    LdpQCls { k: u32 },
    /// `and x9, x16, #7`: the frame pointer's low three bits (no flags),
    /// the call link's alignment test before `cbnz x9`.
    AndX9X16,
}

/// The most tries a find program counts down from (`movz w13`).
pub const KMAX: u32 = 15;

/// The condition's code in a `b.cond` word.
pub open spec fn cond_bits(c: Cond) -> u32 {
    match c {
        Cond::Eq => 0,
        Cond::Ne => 1,
        Cond::Hs => 2,
        Cond::Lo => 3,
        Cond::Hi => 8,
        Cond::Ls => 9,
    }
}

/// The subject loads the subset has: `(t, m)` for `ldrb wT, [x0, xM]`.
pub open spec fn subject_pair(t: u32, m: u32) -> bool {
    (t == 9 && m == 2) || (t == 10 && m == 2) || (t == 11 && m == 2) || (t == 10 && m == 10) || (t == 11 && m == 11)
}

/// The operands the subset allows (the linear profile): none of the
/// backtracking profile's own forms ([`bt_form`]), and only the four
/// conditions below `HI`.
pub open spec fn wf(i: Insn) -> bool {
    !bt_form(i) && match i {
        Insn::B { imm } => imm < 0x400_0000,
        Insn::BCond { cond, imm } => imm < 0x8_0000 && cond_bits(cond) < 4,
        Insn::CbX2 { imm, .. } => imm < 0x8_0000,
        Insn::CbW { r, imm, .. } => (r == 8 || r == 10 || r == 13) && imm < 0x8_0000,
        Insn::CbX { r, imm, .. } => r == 10 && imm < 0x8_0000,
        Insn::CmpImm { n, imm } => (n == 9 || n == 10) && imm < 0x100,
        Insn::LdrbSubject { t, m } => subject_pair(t, m),
        Insn::LdrbTable { t, b } => (b == 5 || b == 7) && 9 <= t <= 11,
        Insn::SubX2 { t } => t == 10 || t == 11,
        Insn::Movz { t, imm } => (t == 8 || t == 10 || t == 11) && imm <= 1,
        Insn::StrX2 { b, k } => (b == 3 || b == 4) && k < WIDE,
        Insn::LdrSlot { t, k } => (t == 9 || t == 11) && k < WIDE,
        Insn::StrSlot { t, k } => (t == 9 || t == 11) && k < WIDE,
        Insn::LdrQTable { d, imm } => 16 <= d <= 23 && imm < 272,
        Insn::VSub { m } => m == 16 || m == 18 || m == 20 || m == 22,
        Insn::VCmhs { i, n } => (i == 1 || i == 4) && (n == 17 || n == 19 || n == 21 || n == 23),
        Insn::VCmhi { i, m } => (i == 1 || i == 4) && (m == 17 || m == 19 || m == 21 || m == 23),
        Insn::MovzW13 { imm } => imm <= KMAX,
        Insn::StrPath { t, k } => (t == 6 || t == 12) && k < WIDE,
        _ => true,
    }
}

/// A slot `i` names is below `w`, its slot arrays' width.
pub open spec fn within(i: Insn, w: u32) -> bool {
    match i {
        Insn::StrX2 { k, .. } => k < w,
        Insn::LdrSlot { k, .. } => k < w,
        Insn::StrSlot { k, .. } => k < w,
        Insn::StrPath { k, .. } => k < w,
        _ => true,
    }
}

/// [`within`], computed.
pub fn within_exec(i: Insn, w: u32) -> (r: bool)
    ensures
        r == within(i, w),
{
    match i {
        Insn::StrX2 { k, .. } => k < w,
        Insn::LdrSlot { k, .. } => k < w,
        Insn::StrSlot { k, .. } => k < w,
        Insn::StrPath { k, .. } => k < w,
        _ => true,
    }
}

/// `i` is one of the backtracking profile's own forms, which only
/// `btcheck` admits. `cbz`/`cbnz xR` ([`Insn::CbX`]) is not one: both
/// profiles admit it, the linear one on x10 only ([`wf`]).
pub open spec fn bt_form(i: Insn) -> bool {
    i is LdrBlk || i is StrBlk || i is FrStr || i is FrLdr || i is AddImm || i is SubImm || i is SubsX13 || i is Mov
        || i is AddReg || i is CmpReg || i is SubsW8 || i is LdpQCls || i is AndX9X16
}

/// The subset's encodings: the word each form is.
pub open spec fn enc(i: Insn) -> u32 {
    match i {
        Insn::Bti => 0xD503245F,
        Insn::Ret => 0xD65F03C0,
        Insn::B { imm } => 0x1400_0000 | imm,
        Insn::BCond { cond, imm } => 0x5400_0000 | (imm << 5) | cond_bits(cond),
        Insn::CbX2 { nz, imm } => (if nz { 0xB500_0000u32 } else { 0xB400_0000u32 }) | (imm << 5) | 2,
        Insn::CbW { r, nz, imm } => (if nz { 0x3500_0000u32 } else { 0x3400_0000u32 }) | (imm << 5) | r,
        Insn::CmpX2X1 => 0xEB01005F,
        Insn::CmpImm { n, imm } => 0x7100_001F | (imm << 10) | (n << 5),
        Insn::CmpW10W11 => 0x6B0B015F,
        Insn::LdrbSubject { t, m } => 0x3860_6800 | (m << 16) | t,
        Insn::LdrbTable { t, b } => 0x3860_6800 | (t << 16) | (b << 5) | t,
        Insn::AddX2 => 0x91000442,
        Insn::SubX2 { t } => 0xD100_0440 | t,
        Insn::Movz { t, imm } => 0x5280_0000 | (imm << 5) | t,
        Insn::MovX0X6 => 0xAA0603E0,
        Insn::MovX6X2 => 0xAA0203E6,
        Insn::StrX2 { b, k } => 0xF900_0002 | (k << 10) | (b << 5),
        Insn::LdrSlot { t, k } => 0xF940_0080 | (k << 10) | t,
        Insn::StrSlot { t, k } => 0xF900_0060 | (k << 10) | t,
        Insn::SubLen => 0xCB02002A,
        Insn::CmpX10_16 => 0xF100415F,
        Insn::LdrQ => 0x3CE26800,
        Insn::LdrQTable { d, imm } => 0x3DC0_00E0 | (imm << 10) | d,
        Insn::VSub { m } => 0x6E20_8401 | (m << 16),
        Insn::VCmhs { i, n } => 0x6E21_3C00 | (n << 5) | i,
        Insn::VCmhi { i, m } => 0x6E20_3420 | (m << 16) | i,
        Insn::VOrr => 0x4EA11C84,
        Insn::VAnd => 0x4E211C84,
        Insn::Umaxv => 0x6E30A885,
        Insn::FmovW10 => 0x1E2600AA,
        Insn::Shrn => 0x0F0C8485,
        Insn::FmovX10 => 0x9E6600AA,
        Insn::Rbit => 0xDAC0014A,
        Insn::Clz => 0xDAC0114A,
        Insn::AddX2By16 => 0x91004042,
        Insn::AddX2Lsr => 0x8B4A0842,
        Insn::CmnX6 => 0xB10004DF,
        Insn::MovX12X2 => 0xAA0203EC,
        Insn::MovX2X12 => 0xAA0C03E2,
        Insn::MovzW13 { imm } => 0x5280_000D | (imm << 5),
        Insn::SubW13 => 0x510005AD,
        Insn::StrPath { t, k } => 0xF900_0080 | (k << 10) | t,
        Insn::LdrBlk { t, k } => 0xF940_0060 | (k << 10) | t,
        Insn::StrBlk { t, k } => 0xF900_0060 | (k << 10) | t,
        Insn::FrStr { t, k } => 0xF900_00C0 | (k << 10) | t,
        Insn::FrLdr { t, k } => 0xF940_0200 | (k << 10) | t,
        Insn::AddImm { d, n, imm } => 0x9100_0000 | (imm << 10) | (n << 5) | d,
        Insn::SubImm { d, n, imm } => 0xD100_0000 | (imm << 10) | (n << 5) | d,
        Insn::SubsX13 { imm } => 0xF100_01AD | (imm << 10),
        Insn::Mov { d, s } => 0xAA00_03E0 | (s << 16) | d,
        Insn::AddReg { d, n, m } => 0x8B00_0000 | (m << 16) | (n << 5) | d,
        Insn::CmpReg { n, m } => 0xEB00_001F | (m << 16) | (n << 5),
        Insn::CbX { r, nz, imm } => (if nz { 0xB500_0000u32 } else { 0xB400_0000u32 }) | (imm << 5) | r,
        Insn::SubsW8 { imm } => 0x7100_0108 | (imm << 10),
        Insn::LdpQCls { k } => if k == 0 {
            0xAD4844B0
        } else {
            0xAD494CB2
        },
        Insn::AndX9X16 => 0x92400A09,
    }
}

/// [`subject_pair`].
fn subject_pair_exec(t: u32, m: u32) -> (r: bool)
    ensures
        r == subject_pair(t, m),
{
    matches!((t, m), (9, 2) | (10, 2) | (11, 2) | (10, 10) | (11, 11))
}

/// Reads `w` as one of the subset's forms; `None` for any other word.
pub fn decode(w: u32) -> (r: Option<Insn>)
    ensures
        r matches Some(i) ==> wf(i) && enc(i) == w,
{
    if w == 0xD503245F {
        return Some(Insn::Bti);
    }
    if w == 0xD65F03C0 {
        return Some(Insn::Ret);
    }
    if w == 0xEB01005F {
        return Some(Insn::CmpX2X1);
    }
    if w == 0x6B0B015F {
        return Some(Insn::CmpW10W11);
    }
    if w == 0x91000442 {
        return Some(Insn::AddX2);
    }
    if w == 0xAA0603E0 {
        return Some(Insn::MovX0X6);
    }
    if w == 0xAA0203E6 {
        return Some(Insn::MovX6X2);
    }
    if w == 0xCB02002A {
        return Some(Insn::SubLen);
    }
    if w == 0xF100415F {
        return Some(Insn::CmpX10_16);
    }
    if w == 0x3CE26800 {
        return Some(Insn::LdrQ);
    }
    if w == 0x4EA11C84 {
        return Some(Insn::VOrr);
    }
    if w == 0x4E211C84 {
        return Some(Insn::VAnd);
    }
    if w == 0x6E30A885 {
        return Some(Insn::Umaxv);
    }
    if w == 0x1E2600AA {
        return Some(Insn::FmovW10);
    }
    if w == 0x0F0C8485 {
        return Some(Insn::Shrn);
    }
    if w == 0x9E6600AA {
        return Some(Insn::FmovX10);
    }
    if w == 0xDAC0014A {
        return Some(Insn::Rbit);
    }
    if w == 0xDAC0114A {
        return Some(Insn::Clz);
    }
    if w == 0x91004042 {
        return Some(Insn::AddX2By16);
    }
    if w == 0x8B4A0842 {
        return Some(Insn::AddX2Lsr);
    }
    if w == 0xB10004DF {
        return Some(Insn::CmnX6);
    }
    if w == 0xAA0203EC {
        return Some(Insn::MovX12X2);
    }
    if w == 0xAA0C03E2 {
        return Some(Insn::MovX2X12);
    }
    if w == 0x510005AD {
        return Some(Insn::SubW13);
    }
    if w & 0xFFFF_FE1F == 0x5280_000D {
        let imm = (w >> 5) & 0xF;
        assert(0x5280_000D | (imm << 5) == w && imm <= 15) by (bit_vector)
            requires
                w & 0xFFFF_FE1F == 0x5280_000D,
                imm == (w >> 5) & 0xF,
        ;
        return Some(Insn::MovzW13 { imm });
    }
    if w & 0xFFFF_83FF == 0xF900_0086 || w & 0xFFFF_83FF == 0xF900_008C {
        let k = (w >> 10) & 0x1F;
        let t = w & 0x1F;
        assert(0xF900_0080 | (k << 10) | t == w && k < 32 && (t == 6 || t == 12)) by (bit_vector)
            requires
                w & 0xFFFF_83FF == 0xF900_0086 || w & 0xFFFF_83FF == 0xF900_008C,
                k == (w >> 10) & 0x1F,
                t == w & 0x1F,
        ;
        return Some(Insn::StrPath { t, k });
    }
    if w & 0xFC00_0000 == 0x1400_0000 {
        let imm = w & 0x03FF_FFFF;
        assert(0x1400_0000 | imm == w && imm < 0x400_0000) by (bit_vector)
            requires
                w & 0xFC00_0000 == 0x1400_0000,
                imm == w & 0x03FF_FFFF,
        ;
        return Some(Insn::B { imm });
    }
    let imm19 = (w >> 5) & 0x7_FFFF;
    assert(imm19 < 0x8_0000) by (bit_vector)
        requires
            imm19 == (w >> 5) & 0x7_FFFF,
    ;
    let low = w & 0x1F;
    let top = w & 0xFF00_0000;
    if top == 0x5400_0000 && low < 4 {
        assert(0x5400_0000 | (imm19 << 5) | low == w) by (bit_vector)
            requires
                w & 0xFF00_0000 == 0x5400_0000,
                low == w & 0x1F,
                low < 4,
                imm19 == (w >> 5) & 0x7_FFFF,
        ;
        let cond = if low == 0 {
            Cond::Eq
        } else if low == 1 {
            Cond::Ne
        } else if low == 2 {
            Cond::Hs
        } else {
            Cond::Lo
        };
        return Some(Insn::BCond { cond, imm: imm19 });
    }
    if (top == 0xB400_0000 || top == 0xB500_0000) && low == 2 {
        assert(top | (imm19 << 5) | 2 == w) by (bit_vector)
            requires
                top == w & 0xFF00_0000,
                w & 0x1F == 2,
                imm19 == (w >> 5) & 0x7_FFFF,
        ;
        return Some(Insn::CbX2 { nz: top == 0xB500_0000, imm: imm19 });
    }
    if (top == 0xB400_0000 || top == 0xB500_0000) && low == 10 {
        assert(top | (imm19 << 5) | 10 == w) by (bit_vector)
            requires
                top == w & 0xFF00_0000,
                w & 0x1F == 10,
                imm19 == (w >> 5) & 0x7_FFFF,
        ;
        return Some(Insn::CbX { r: 10, nz: top == 0xB500_0000, imm: imm19 });
    }
    if (top == 0x3400_0000 || top == 0x3500_0000) && (low == 8 || low == 10 || low == 13) {
        assert(top | (imm19 << 5) | low == w) by (bit_vector)
            requires
                top == w & 0xFF00_0000,
                low == w & 0x1F,
                imm19 == (w >> 5) & 0x7_FFFF,
        ;
        return Some(Insn::CbW { r: low, nz: top == 0x3500_0000, imm: imm19 });
    }
    let rn = (w >> 5) & 0x1F;
    if w & 0xFFE0_FFFF == 0x6E20_8401 {
        let m = (w >> 16) & 0x1F;
        if m == 16 || m == 18 || m == 20 || m == 22 {
            assert(0x6E20_8401 | (m << 16) == w) by (bit_vector)
                requires
                    w & 0xFFE0_FFFF == 0x6E20_8401,
                    m == (w >> 16) & 0x1F,
            ;
            return Some(Insn::VSub { m });
        }
        return None;
    }
    if w & 0xFFFF_FC00 == 0x6E21_3C00 {
        let i = w & 0x1F;
        if (i == 1 || i == 4) && (rn == 17 || rn == 19 || rn == 21 || rn == 23) {
            assert(0x6E21_3C00 | (rn << 5) | i == w) by (bit_vector)
                requires
                    w & 0xFFFF_FC00 == 0x6E21_3C00,
                    rn == (w >> 5) & 0x1F,
                    i == w & 0x1F,
            ;
            return Some(Insn::VCmhs { i, n: rn });
        }
        return None;
    }
    if w & 0xFFE0_FFE0 == 0x6E20_3420 {
        let i = w & 0x1F;
        let m = (w >> 16) & 0x1F;
        if (i == 1 || i == 4) && (m == 17 || m == 19 || m == 21 || m == 23) {
            assert(0x6E20_3420 | (m << 16) | i == w) by (bit_vector)
                requires
                    w & 0xFFE0_FFE0 == 0x6E20_3420,
                    m == (w >> 16) & 0x1F,
                    i == w & 0x1F,
            ;
            return Some(Insn::VCmhi { i, m });
        }
        return None;
    }
    if w & 0xFFC0_03E0 == 0x3DC0_00E0 {
        let d = w & 0x1F;
        let imm = (w >> 10) & 0xFFF;
        if 16 <= d && d <= 23 && imm < 272 {
            assert(0x3DC0_00E0 | (imm << 10) | d == w) by (bit_vector)
                requires
                    w & 0xFFC0_03E0 == 0x3DC0_00E0,
                    d == w & 0x1F,
                    imm == (w >> 10) & 0xFFF,
            ;
            return Some(Insn::LdrQTable { d, imm });
        }
        return None;
    }
    if w & 0xFFFC_001F == 0x7100_001F && (rn == 9 || rn == 10) {
        let imm = (w >> 10) & 0xFF;
        assert(0x7100_001F | (imm << 10) | (rn << 5) == w && imm < 0x100) by (bit_vector)
            requires
                w & 0xFFFC_001F == 0x7100_001F,
                rn == (w >> 5) & 0x1F,
                imm == (w >> 10) & 0xFF,
        ;
        return Some(Insn::CmpImm { n: rn, imm });
    }
    if w & 0xFFE0_FC00 == 0x3860_6800 {
        let m = (w >> 16) & 0x1F;
        let t = w & 0x1F;
        assert(0x3860_6800 | (m << 16) | (rn << 5) | t == w) by (bit_vector)
            requires
                w & 0xFFE0_FC00 == 0x3860_6800,
                m == (w >> 16) & 0x1F,
                rn == (w >> 5) & 0x1F,
                t == w & 0x1F,
        ;
        if rn == 0 && subject_pair_exec(t, m) {
            assert(0x3860_6800 | (m << 16) | t == w) by (bit_vector)
                requires
                    0x3860_6800 | (m << 16) | (rn << 5) | t == w,
                    rn == 0,
            ;
            return Some(Insn::LdrbSubject { t, m });
        }
        if (rn == 5 || rn == 7) && m == t && 9 <= t && t <= 11 {
            return Some(Insn::LdrbTable { t, b: rn });
        }
        return None;
    }
    if w & 0xFFFF_FFE0 == 0xD100_0440 {
        let t = w & 0x1F;
        if t == 10 || t == 11 {
            assert(0xD100_0440 | t == w) by (bit_vector)
                requires
                    w & 0xFFFF_FFE0 == 0xD100_0440,
                    t == w & 0x1F,
            ;
            return Some(Insn::SubX2 { t });
        }
        return None;
    }
    if w & 0xFFFF_FFC0 == 0x5280_0000 {
        let t = w & 0x1F;
        let imm = (w >> 5) & 1;
        if t == 8 || t == 10 || t == 11 {
            assert(0x5280_0000 | (imm << 5) | t == w && imm <= 1) by (bit_vector)
                requires
                    w & 0xFFFF_FFC0 == 0x5280_0000,
                    t == w & 0x1F,
                    imm == (w >> 5) & 1,
            ;
            return Some(Insn::Movz { t, imm });
        }
        return None;
    }
    let k = (w >> 10) & 0x1F;
    if w & 0xFFFF_801F == 0xF900_0002 && (rn == 3 || rn == 4) {
        assert(0xF900_0002 | (k << 10) | (rn << 5) == w && k < 32) by (bit_vector)
            requires
                w & 0xFFFF_801F == 0xF900_0002,
                rn == (w >> 5) & 0x1F,
                k == (w >> 10) & 0x1F,
        ;
        return Some(Insn::StrX2 { b: rn, k });
    }
    let t = w & 0x1F;
    if w & 0xFFFF_83E0 == 0xF940_0080 && (t == 9 || t == 11) {
        assert(0xF940_0080 | (k << 10) | t == w && k < 32) by (bit_vector)
            requires
                w & 0xFFFF_83E0 == 0xF940_0080,
                k == (w >> 10) & 0x1F,
                t == w & 0x1F,
        ;
        return Some(Insn::LdrSlot { t, k });
    }
    if w & 0xFFFF_83E0 == 0xF900_0060 && (t == 9 || t == 11) {
        assert(0xF900_0060 | (k << 10) | t == w && k < 32) by (bit_vector)
            requires
                w & 0xFFFF_83E0 == 0xF900_0060,
                k == (w >> 10) & 0x1F,
                t == w & 0x1F,
        ;
        return Some(Insn::StrSlot { t, k });
    }
    None
}

/// The operands the backtracking profile allows (`btcheck`): the linear
/// profile's scalar forms it shares (with its registers: the class in w9,
/// a unit at x2 only), and its own forms ([`bt_form`]) on the registers
/// its ABI gives them. A memory offset is any 12-bit field here; `btcheck`
/// bounds it by the program's layout.
pub open spec fn wf_bt(i: Insn) -> bool {
    match i {
        Insn::Bti => true,
        Insn::Ret => true,
        Insn::CmpX2X1 => true,
        Insn::AddX2 => true,
        Insn::B { imm } => imm < 0x400_0000,
        Insn::BCond { imm, .. } => imm < 0x8_0000,
        Insn::CbW { r, imm, .. } => (r == 8 || r == 11) && imm < 0x8_0000,
        Insn::CbX { r, imm, .. } => (r == 2 || r == 11 || r == 14 || r == 15 || r == 10 || r == 9) && imm < 0x8_0000,
        // A class index, a constant, or a site id (below 0x400,
        // `btenc::MAX_SITES`).
        Insn::CmpImm { n, imm } => n == 9 && imm < 0x400,
        Insn::LdrbSubject { t, m } => (t == 9 && m == 2) || (t == 10 && m == 2) || (t == 11 && m == 15) || (t == 9 && m
            == 15),
        Insn::CmpW10W11 => true,
        Insn::LdrbTable { t, b } => (t == 9 || t == 10 || t == 11) && b == 5,
        Insn::SubX2 { t } => t == 2,
        Insn::Movz { t, imm } => (t == 0 && imm <= 3) || (t == 11 && imm < 0x400),
        // x16 from and to a block word: the innermost open call's frame
        // end (BT-link).
        Insn::LdrBlk { t, k } => (t == 2 || t == 8 || t == 11 || t == 13 || t == 14 || t == 15 || t == 16) && k
            < 0x1000,
        Insn::StrBlk { t, k } => (t == 2 || t == 11 || t == 16) && k < 0x1000,
        // `str x1, [x6, #16]`: the subject end into a restore frame's word
        // 2 (BT-sx1), that word only.
        Insn::FrStr { t, k } => ((t == 2 || t == 11 || t == 13 || t == 14) && k < 0x1000) || (t == 1 && k == 2),
        Insn::FrLdr { t, k } => (t == 2 || t == 9 || t == 11 || t == 13 || t == 14) && k < 0x1000,
        Insn::AddImm { d, n, imm } => ((d == 16 && n == 6) || (d == 11 && n == 11) || (d == 15 && n == 15) || (
            d == 11 && (n == 14 || n == 15)
        ) || (d == 15 && n == 2) || (d == 10 && n == 10)) && imm < 0x1000,
        // `sub x16, x16, #FS`: from a call's frame end to its start
        // (BT-link).
        Insn::SubImm { d, n, imm } => ((d == 16 && n == 6) || (d == 15 && n == 15) || (d == 14 && n == 14) || (d == 15
            && n == 2) || (d == 16 && n == 16)) && imm < 0x1000,
        Insn::SubsX13 { imm } => imm < 0x1000,
        Insn::SubsW8 { imm } => 1 <= imm < 0x1000,
        Insn::Mov { d, s } => (d == 6 && s == 16) || (d == 17 && s == 2) || (d == 1 && s == 11) || (d == 12 && s
            == 1),
        Insn::AddReg { d, n, m } => add_triple(d, n, m),
        Insn::CmpReg { n, m } => cmp_pair(n, m),
        // The next start's vector skip (the linear profile's scan forms on
        // its registers, and the constants' load).
        Insn::LdpQCls { k } => k < 2,
        // The call link's alignment test (`and x9, x16, #7`, then
        // `cbnz x9`).
        Insn::AndX9X16 => true,
        Insn::VOrr => true,
        Insn::SubLen => true,
        Insn::CmpX10_16 => true,
        Insn::LdrQ => true,
        Insn::VSub { m } => m == 16 || m == 18,
        Insn::VCmhs { i, n } => (i == 4 && n == 17) || (i == 1 && n == 19),
        Insn::Shrn => true,
        Insn::FmovX10 => true,
        Insn::Rbit => true,
        Insn::Clz => true,
        Insn::AddX2By16 => true,
        Insn::AddX2Lsr => true,
        _ => false,
    }
}

/// The register pairs `cmp xN, xM` compares in the backtracking profile:
/// the frame pointer against the region's limit and base, the top against
/// the base, the position against a repeat's floor and the match start,
/// the start against the start offset, and a backreference's span: its end
/// against the window's length, its start and cursor against its end, the
/// cursor against the length, and its end plus the position against the
/// length plus its start (x11 against x10); and a new subject end (x11)
/// against the whole length (x12) or the current end (x1), BT-send; and the
/// whole length (x12) against the current end (x1), BT-scs's guard that
/// the view is whole.
pub open spec fn cmp_pair(n: u32, m: u32) -> bool {
    (n == 16 && m == 7) || (n == 16 && m == 4) || (n == 6 && m == 4) || (n == 2 && m == 14) || (n == 2 && m == 11) || (
    n == 11 && m == 15) || (n == 14 && m == 1) || (n == 15 && m == 14) || (n == 15 && m == 1) || (n == 11 && m == 10)
        || (n == 11 && m == 12) || (n == 11 && m == 1) || (n == 12 && m == 1)
}

/// [`cmp_pair`].
pub(crate) fn cmp_pair_exec(n: u32, m: u32) -> (r: bool)
    ensures
        r == cmp_pair(n, m),
{
    matches!(
        (n, m),
        (16, 7) | (16, 4) | (6, 4) | (2, 14) | (2, 11) | (11, 15) | (14, 1) | (15, 14) | (15, 1) | (11, 10) | (11, 12)
            | (11, 1) | (12, 1)
    )
}

/// The registers `add xD, xN, xM` takes in the backtracking profile: a
/// repeat's floor past its start (x14 = x17 + x15), and a backreference's
/// length check, its end plus the position (x11 = x14 + x2) and the
/// window's length plus its start (x10 = x1 + x15).
pub open spec fn add_triple(d: u32, n: u32, m: u32) -> bool {
    (d == 14 && n == 17 && m == 15) || (d == 11 && n == 14 && m == 2) || (d == 10 && n == 1 && m == 15)
}

/// [`add_triple`].
pub(crate) fn add_triple_exec(d: u32, n: u32, m: u32) -> (r: bool)
    ensures
        r == add_triple(d, n, m),
{
    matches!((d, n, m), (14, 17, 15) | (11, 14, 2) | (10, 1, 15))
}

/// The 12-bit memory form `w` is (`ldr` or `str` of an x register at an
/// unsigned offset of 8 times `k` from base register `n`, into or from
/// `t`): `(k, t)` when the word's fixed bits are `fixed` and its base
/// field is `n`.
fn mem12(w: u32, Ghost(fixed): Ghost<u32>) -> (r: (u32, u32))
    ensures
        r.0 == (w >> 10) & 0xFFF,
        r.1 == w & 0x1F,
        r.0 < 0x1000,
        r.1 < 32,
        w & 0xFFC0_03E0 == fixed ==> fixed | (r.0 << 10) | r.1 == w,
{
    let k = (w >> 10) & 0xFFF;
    let t = w & 0x1F;
    assert(k < 0x1000 && t < 32) by (bit_vector)
        requires
            k == (w >> 10) & 0xFFF,
            t == w & 0x1F,
    ;
    assert(w & 0xFFC0_03E0 == fixed ==> fixed | (k << 10) | t == w) by (bit_vector)
        requires
            k == (w >> 10) & 0xFFF,
            t == w & 0x1F,
    ;
    (k, t)
}

/// Reads `w` as one of the backtracking profile's forms ([`wf_bt`]);
/// `None` for any other word. Its own forms come first, so a word that is
/// also a linear form (`str x11, [x3, #8]`, a slot store there) reads as
/// the backtracking one, which `btcheck` bounds by the layout.
pub fn decode_bt(w: u32) -> (r: Option<Insn>)
    ensures
        r matches Some(i) ==> wf_bt(i) && enc(i) == w,
{
    if w == 0xD100_0442 {
        assert(0xD100_0440u32 | 2u32 == 0xD100_0442u32) by (bit_vector);
        return Some(Insn::SubX2 { t: 2 });
    }
    // The vector skip's forms, each one word.
    if w == 0xAD4844B0 {
        return Some(Insn::LdpQCls { k: 0 });
    }
    if w == 0xAD494CB2 {
        return Some(Insn::LdpQCls { k: 1 });
    }
    if w == 0x92400A09 {
        return Some(Insn::AndX9X16);
    }
    if w == 0x6E328401 {
        assert(0x6E20_8401u32 | (18u32 << 16) == 0x6E32_8401u32) by (bit_vector);
        return Some(Insn::VSub { m: 18 });
    }
    if w == 0x6E213E61 {
        assert(0x6E21_3C00u32 | (19u32 << 5) | 1u32 == 0x6E21_3E61u32) by (bit_vector);
        return Some(Insn::VCmhs { i: 1, n: 19 });
    }
    if w == 0x4EA11C84 {
        return Some(Insn::VOrr);
    }
    if w == 0xCB02002A {
        return Some(Insn::SubLen);
    }
    if w == 0xF100415F {
        return Some(Insn::CmpX10_16);
    }
    if w == 0x3CE26800 {
        return Some(Insn::LdrQ);
    }
    if w == 0x6E308401 {
        assert(0x6E20_8401u32 | (16u32 << 16) == 0x6E30_8401u32) by (bit_vector);
        return Some(Insn::VSub { m: 16 });
    }
    if w == 0x6E213E24 {
        assert(0x6E21_3C00u32 | (17u32 << 5) | 4u32 == 0x6E21_3E24u32) by (bit_vector);
        return Some(Insn::VCmhs { i: 4, n: 17 });
    }
    if w == 0x0F0C8485 {
        return Some(Insn::Shrn);
    }
    if w == 0x9E6600AA {
        return Some(Insn::FmovX10);
    }
    if w == 0xDAC0014A {
        return Some(Insn::Rbit);
    }
    if w == 0xDAC0114A {
        return Some(Insn::Clz);
    }
    if w == 0x91004042 {
        return Some(Insn::AddX2By16);
    }
    if w == 0x8B4A0842 {
        return Some(Insn::AddX2Lsr);
    }
    let (k, t) = mem12(w, Ghost(0xF940_0060u32));
    if w & 0xFFC0_03E0 == 0xF940_0060 {
        return if t == 2 || t == 8 || t == 11 || t == 13 || t == 14 || t == 15 || t == 16 {
            Some(Insn::LdrBlk { t, k })
        } else {
            None
        };
    }
    let (k, t) = mem12(w, Ghost(0xF900_0060u32));
    if w & 0xFFC0_03E0 == 0xF900_0060 {
        return if t == 2 || t == 11 || t == 16 {
            Some(Insn::StrBlk { t, k })
        } else {
            None
        };
    }
    let (k, t) = mem12(w, Ghost(0xF900_00C0u32));
    if w & 0xFFC0_03E0 == 0xF900_00C0 {
        return if t == 2 || t == 11 || t == 13 || t == 14 || (t == 1 && k == 2) {
            Some(Insn::FrStr { t, k })
        } else {
            None
        };
    }
    let (k, t) = mem12(w, Ghost(0xF940_0200u32));
    if w & 0xFFC0_03E0 == 0xF940_0200 {
        return if t == 2 || t == 9 || t == 11 || t == 13 || t == 14 {
            Some(Insn::FrLdr { t, k })
        } else {
            None
        };
    }
    let imm = (w >> 10) & 0xFFF;
    let n = (w >> 5) & 0x1F;
    let d = w & 0x1F;
    assert(imm < 0x1000 && n < 32 && d < 32) by (bit_vector)
        requires
            imm == (w >> 10) & 0xFFF,
            n == (w >> 5) & 0x1F,
            d == w & 0x1F,
    ;
    if w & 0xFFC0_0000 == 0x9100_0000 && ((d == 16 && n == 6) || (d == 11 && n == 11) || (d == 15 && n == 15) || (d
        == 11 && (n == 14 || n == 15)) || (d == 15 && n == 2) || (d == 10 && n == 10)) {
        assert(0x9100_0000 | (imm << 10) | (n << 5) | d == w) by (bit_vector)
            requires
                w & 0xFFC0_0000 == 0x9100_0000,
                imm == (w >> 10) & 0xFFF,
                n == (w >> 5) & 0x1F,
                d == w & 0x1F,
        ;
        return Some(Insn::AddImm { d, n, imm });
    }
    if w & 0xFFC0_0000 == 0xD100_0000 && ((d == 16 && n == 6) || (d == 15 && n == 15) || (d == 14 && n == 14) || (d
        == 15 && n == 2) || (d == 16 && n == 16)) {
        assert(0xD100_0000 | (imm << 10) | (n << 5) | d == w) by (bit_vector)
            requires
                w & 0xFFC0_0000 == 0xD100_0000,
                imm == (w >> 10) & 0xFFF,
                n == (w >> 5) & 0x1F,
                d == w & 0x1F,
        ;
        return Some(Insn::SubImm { d, n, imm });
    }
    if w & 0xFFC0_03FF == 0xF100_01AD {
        assert(0xF100_01AD | (imm << 10) == w) by (bit_vector)
            requires
                w & 0xFFC0_03FF == 0xF100_01AD,
                imm == (w >> 10) & 0xFFF,
        ;
        return Some(Insn::SubsX13 { imm });
    }
    if w & 0xFFC0_03FF == 0x7100_0108 && imm >= 1 {
        assert(0x7100_0108 | (imm << 10) == w) by (bit_vector)
            requires
                w & 0xFFC0_03FF == 0x7100_0108,
                imm == (w >> 10) & 0xFFF,
        ;
        return Some(Insn::SubsW8 { imm });
    }
    let m = (w >> 16) & 0x1F;
    assert(m < 32) by (bit_vector)
        requires
            m == (w >> 16) & 0x1F,
    ;
    if w & 0xFFE0_FFE0 == 0xAA00_03E0 && ((d == 6 && m == 16) || (d == 17 && m == 2) || (d == 1 && m == 11) || (d
        == 12 && m == 1)) {
        assert(0xAA00_03E0 | (m << 16) | d == w) by (bit_vector)
            requires
                w & 0xFFE0_FFE0 == 0xAA00_03E0,
                m == (w >> 16) & 0x1F,
                d == w & 0x1F,
        ;
        return Some(Insn::Mov { d, s: m });
    }
    if w & 0xFFE0_FC00 == 0x8B00_0000 && add_triple_exec(d, n, m) {
        assert(0x8B00_0000 | (m << 16) | (n << 5) | d == w) by (bit_vector)
            requires
                w & 0xFFE0_FC00 == 0x8B00_0000,
                m == (w >> 16) & 0x1F,
                n == (w >> 5) & 0x1F,
                d == w & 0x1F,
        ;
        return Some(Insn::AddReg { d, n, m });
    }
    if w & 0xFFE0_FC1F == 0xEB00_001F && cmp_pair_exec(n, m) {
        assert(0xEB00_001F | (m << 16) | (n << 5) == w) by (bit_vector)
            requires
                w & 0xFFE0_FC1F == 0xEB00_001F,
                m == (w >> 16) & 0x1F,
                n == (w >> 5) & 0x1F,
        ;
        return Some(Insn::CmpReg { n, m });
    }
    let imm19 = (w >> 5) & 0x7_FFFF;
    assert(imm19 < 0x8_0000) by (bit_vector)
        requires
            imm19 == (w >> 5) & 0x7_FFFF,
    ;
    let top = w & 0xFF00_0000;
    if (top == 0xB400_0000 || top == 0xB500_0000) && (d == 2 || d == 11 || d == 14 || d == 15 || d == 10 || d == 9) {
        assert(top | (imm19 << 5) | d == w) by (bit_vector)
            requires
                top == w & 0xFF00_0000,
                d == w & 0x1F,
                imm19 == (w >> 5) & 0x7_FFFF,
        ;
        return Some(Insn::CbX { r: d, nz: top == 0xB500_0000, imm: imm19 });
    }
    if (top == 0x3400_0000 || top == 0x3500_0000) && (d == 8 || d == 11) {
        assert(top | (imm19 << 5) | d == w) by (bit_vector)
            requires
                top == w & 0xFF00_0000,
                d == w & 0x1F,
                imm19 == (w >> 5) & 0x7_FFFF,
        ;
        return Some(Insn::CbW { r: d, nz: top == 0x3500_0000, imm: imm19 });
    }
    if top == 0x5400_0000 && (d < 4 || d == 8 || d == 9) {
        assert(0x5400_0000 | (imm19 << 5) | d == w) by (bit_vector)
            requires
                w & 0xFF00_0000 == 0x5400_0000,
                d == w & 0x1F,
                imm19 == (w >> 5) & 0x7_FFFF,
        ;
        let cond = if d == 0 {
            Cond::Eq
        } else if d == 1 {
            Cond::Ne
        } else if d == 2 {
            Cond::Hs
        } else if d == 3 {
            Cond::Lo
        } else if d == 8 {
            Cond::Hi
        } else {
            Cond::Ls
        };
        return Some(Insn::BCond { cond, imm: imm19 });
    }
    if w & 0xFFE0_0000 == 0x5280_0000 {
        let v = (w >> 5) & 0xFFFF;
        assert(0x5280_0000 | (v << 5) | d == w) by (bit_vector)
            requires
                w & 0xFFE0_0000 == 0x5280_0000,
                v == (w >> 5) & 0xFFFF,
                d == w & 0x1F,
        ;
        return if (d == 0 && v <= 3) || (d == 11 && v < 0x400) {
            Some(Insn::Movz { t: d, imm: v })
        } else {
            None
        };
    }
    // A backreference's unit at its cursor (`ldrb w11, [x0, x15]`), which the
    // linear profile does not have.
    if w == 0x386F_680B {
        assert(0x3860_6800u32 | (15u32 << 16) | 11u32 == 0x386F_680Bu32) by (bit_vector);
        return Some(Insn::LdrbSubject { t: 11, m: 15 });
    }
    // The unit before the position, for an anchor or `\b` (`ldrb w9, [x0,
    // x15]`).
    if w == 0x386F_6809 {
        assert(0x3860_6800u32 | (15u32 << 16) | 9u32 == 0x386F_6809u32) by (bit_vector);
        return Some(Insn::LdrbSubject { t: 9, m: 15 });
    }
    // `cmp w9, #imm` with a 10-bit immediate: a site id up to
    // `btenc::MAX_SITES` (the linear profile's `decode` reads 8 bits).
    if w & 0xFFF0_03FF == 0x7100_013F {
        let imm = (w >> 10) & 0x3FF;
        assert(0x7100_001F | (imm << 10) | (9u32 << 5) == w && imm < 0x400) by (bit_vector)
            requires
                w & 0xFFF0_03FF == 0x7100_013F,
                imm == (w >> 10) & 0x3FF,
        ;
        return Some(Insn::CmpImm { n: 9, imm });
    }
    match decode(w) {
        Some(i) => match i {
            Insn::Bti | Insn::Ret | Insn::B { .. } | Insn::CmpX2X1 | Insn::AddX2 => Some(i),
            Insn::CmpImm { n, .. } => if n == 9 {
                Some(i)
            } else {
                None
            },
            Insn::LdrbSubject { t, m } => if (t == 9 && m == 2) || (t == 10 && m == 2) {
                Some(i)
            } else {
                None
            },
            Insn::CmpW10W11 => Some(i),
            // The class map's load, and a caseless backreference's fold
            // table loads (`ldrb w10, [x5, x10]`, `ldrb w11, [x5, x11]`).
            Insn::LdrbTable { t, b } => if (t == 9 || t == 10 || t == 11) && b == 5 {
                Some(i)
            } else {
                None
            },
            _ => None,
        },
        None => None,
    }
}

/// What the code may assume of the registers it never writes, and where
/// its memory is (the ABI, `Entry`): the subject's base and length, the
/// two slot arrays, the class table and the word table.
pub ghost struct Env {
    /// The slots in each of `out` and `path`.
    pub slots: u32,
    pub base: int,
    pub len: int,
    pub out: int,
    pub path: int,
    pub classes: int,
    pub word: int,
}

/// A machine state the subset's meaning reads: the 32 registers, the two
/// operands of the last compare (the flags, as the four conditions read
/// them), and the program counter, in words.
pub ghost struct Mach {
    pub x: Seq<int>,
    pub fa: int,
    pub fb: int,
    pub pc: int,
}

/// `2^64`.
pub open spec fn m64() -> int {
    0x1_0000_0000_0000_0000
}

/// The low 32 bits of a register, as a `w` register reads them.
pub open spec fn w32(v: int) -> int {
    v % 0x1_0000_0000
}

/// The registers are 64-bit, and those the code never writes hold the
/// ABI's values.
pub open spec fn inv(m: Mach, e: Env) -> bool {
    &&& m.x.len() == 32
    &&& forall|r: int| 0 <= r < 32 ==> 0 <= #[trigger] m.x[r] < m64()
    &&& m.x[1] == e.len
    &&& m.x[3] == e.out
    &&& m.x[4] == e.path
    &&& m.x[5] == e.classes
    &&& m.x[7] == e.word
}

/// The state the code starts in: the entry, with the position at most the
/// subject's length.
pub open spec fn entry(m: Mach, e: Env) -> bool {
    &&& inv(m, e)
    &&& m.pc == 0
    &&& m.x[0] == e.base
    &&& m.x[2] <= m.x[1]
}

/// A branch's offset field read as a signed word offset of `bits` bits.
pub open spec fn simm(imm: u32, bits: nat) -> int {
    let half = pow2(bits) / 2;
    if imm as int >= half {
        imm as int - pow2(bits)
    } else {
        imm as int
    }
}

/// `2^n`.
pub open spec fn pow2(n: nat) -> int
    decreases n,
{
    if n == 0 {
        1
    } else {
        2 * pow2((n - 1) as nat)
    }
}

/// Where a branch at `pc` goes when taken.
pub open spec fn target(pc: int, i: Insn) -> int {
    match i {
        Insn::B { imm } => pc + simm(imm, 26),
        Insn::BCond { imm, .. } => pc + simm(imm, 19),
        Insn::CbX2 { imm, .. } => pc + simm(imm, 19),
        Insn::CbW { imm, .. } => pc + simm(imm, 19),
        Insn::CbX { imm, .. } => pc + simm(imm, 19),
        _ => pc + 1,
    }
}

/// `i` is a conditional branch.
pub open spec fn is_cond(i: Insn) -> bool {
    i is BCond || i is CbX2 || i is CbW || i is CbX
}

/// Whether the conditional branch `i` is taken from `m`.
pub open spec fn taken(m: Mach, i: Insn) -> bool {
    match i {
        Insn::BCond { cond, .. } => match cond {
            Cond::Eq => m.fa == m.fb,
            Cond::Ne => m.fa != m.fb,
            Cond::Hs => m.fa >= m.fb,
            Cond::Lo => m.fa < m.fb,
            Cond::Hi => m.fa > m.fb,
            Cond::Ls => m.fa <= m.fb,
        },
        Insn::CbX2 { nz, .. } => (m.x[2] != 0) == nz,
        Insn::CbW { r, nz, .. } => (w32(m.x[r as int]) != 0) == nz,
        Insn::CbX { r, nz, .. } => (m.x[r as int] != 0) == nz,
        _ => false,
    }
}

/// The next instruction after `i` from `m`: `None` for `ret`.
pub open spec fn next_pc(m: Mach, i: Insn) -> Option<int> {
    match i {
        Insn::Ret => None,
        Insn::B { .. } => Some(target(m.pc, i)),
        _ => if is_cond(i) && taken(m, i) {
            Some(target(m.pc, i))
        } else {
            Some(m.pc + 1)
        },
    }
}

/// The subset's meaning (S-jit-2, the trusted encoding model): `i` run
/// from `m`, a load reading `v` (any value; a byte load keeps its low 8
/// bits). `None` for `ret`.
pub open spec fn step(m: Mach, i: Insn, v: int) -> Option<Mach> {
    match next_pc(m, i) {
        None => None,
        Some(pc) => {
            let x = m.x;
            let n = match i {
                Insn::CmpX2X1 => Mach { fa: x[2], fb: x[1], ..m },
                Insn::CmpImm { n, imm } => Mach { fa: w32(x[n as int]), fb: imm as int, ..m },
                Insn::CmpW10W11 => Mach { fa: w32(x[10]), fb: w32(x[11]), ..m },
                Insn::LdrbSubject { t, .. } => Mach { x: x.update(t as int, v % 256), ..m },
                Insn::LdrbTable { t, .. } => Mach { x: x.update(t as int, v % 256), ..m },
                Insn::AddX2 => Mach { x: x.update(2, (x[2] + 1) % m64()), ..m },
                Insn::SubX2 { t } => Mach { x: x.update(t as int, (x[2] - 1) % m64()), ..m },
                Insn::Movz { t, imm } => Mach { x: x.update(t as int, imm as int), ..m },
                Insn::MovX0X6 => Mach { x: x.update(0, x[6]), ..m },
                Insn::MovX6X2 => Mach { x: x.update(6, x[2]), ..m },
                Insn::LdrSlot { t, .. } => Mach { x: x.update(t as int, v % m64()), ..m },
                Insn::SubLen => Mach { x: x.update(10, (x[1] - x[2]) % m64()), ..m },
                Insn::CmpX10_16 => Mach { fa: x[10], fb: 16, ..m },
                Insn::FmovW10 => Mach { x: x.update(10, v % 0x1_0000_0000), ..m },
                Insn::FmovX10 => Mach { x: x.update(10, v % m64()), ..m },
                Insn::Rbit => Mach { x: x.update(10, v % m64()), ..m },
                Insn::Clz => Mach { x: x.update(10, v % 65), ..m },
                Insn::AddX2By16 => Mach { x: x.update(2, (x[2] + 16) % m64()), ..m },
                Insn::AddX2Lsr => Mach { x: x.update(2, (x[2] + x[10] / 4) % m64()), ..m },
                // `adds xzr, x6, #1`: Z and C are both set exactly when x6
                // is all ones, so the four conditions read it as a compare
                // with `2^64 - 1`.
                Insn::CmnX6 => Mach { fa: x[6], fb: m64() - 1, ..m },
                Insn::MovX12X2 => Mach { x: x.update(12, x[2]), ..m },
                Insn::MovX2X12 => Mach { x: x.update(2, x[12]), ..m },
                Insn::MovzW13 { imm } => Mach { x: x.update(13, imm as int), ..m },
                Insn::SubW13 => Mach { x: x.update(13, (w32(x[13]) - 1) % 0x1_0000_0000), ..m },
                _ => if bt_form(i) {
                    step_bt(m, i, v)
                } else {
                    m
                },
            };
            Some(Mach { pc, ..n })
        },
    }
}

/// [`step`]'s registers and flags for the backtracking profile's own forms
/// ([`bt_form`]); `m` unchanged for every other form. A load reads `v`.
#[verifier::opaque]
pub open spec fn step_bt(m: Mach, i: Insn, v: int) -> Mach {
    let x = m.x;
    match i {
        Insn::LdrBlk { t, .. } => Mach { x: x.update(t as int, v % m64()), ..m },
        Insn::FrLdr { t, .. } => Mach { x: x.update(t as int, v % m64()), ..m },
        Insn::AddImm { d, n, imm } => Mach { x: x.update(d as int, (x[n as int] + imm) % m64()), ..m },
        Insn::SubImm { d, n, imm } => Mach { x: x.update(d as int, (x[n as int] - imm) % m64()), ..m },
        // `subs x13, x13, #imm`: the flags are the compare's of x13 with
        // `imm`.
        Insn::SubsX13 { imm } => Mach { x: x.update(13, (x[13] - imm) % m64()), fa: x[13], fb: imm as int, ..m },
        Insn::Mov { d, s } => Mach { x: x.update(d as int, x[s as int]), ..m },
        Insn::AddReg { d, n, m: r } => Mach { x: x.update(d as int, (x[n as int] + x[r as int]) % m64()), ..m },
        Insn::CmpReg { n, m: r } => Mach { fa: x[n as int], fb: x[r as int], ..m },
        // `subs w8, w8, #imm`: the flags are the compare's of w8 with
        // `imm`.
        Insn::SubsW8 { imm } => Mach {
            x: x.update(8, (w32(x[8]) - imm) % 0x1_0000_0000),
            fa: w32(x[8]),
            fb: imm as int,
            ..m
        },
        // `and x9, x16, #7`: x16's low three bits; the flags are kept.
        Insn::AndX9X16 => Mach { x: x.update(9, x[16] % 8), ..m },
        _ => m,
    }
}

/// Every access `i` makes from `m` is in bounds: a subject load below the
/// subject's length, a table load below 256, and a slot below the slot
/// arrays' width (stores go only to `out` and `path`).
pub open spec fn safe(m: Mach, i: Insn, e: Env) -> bool {
    match i {
        Insn::LdrbSubject { m: r, .. } => m.x[0] == e.base && m.x[r as int] < e.len,
        Insn::LdrbTable { t, .. } => m.x[t as int] < 256,
        Insn::StrX2 { b, k } => (b == 3 || b == 4) && k < e.slots,
        Insn::LdrSlot { k, .. } => k < e.slots,
        Insn::StrSlot { k, .. } => k < e.slots,
        Insn::StrPath { k, .. } => k < e.slots,
        Insn::LdrQ => m.x[0] == e.base && m.x[2] + 16 <= e.len,
        Insn::LdrQTable { imm, .. } => 16 * imm + 16 <= WORD_BYTES,
        _ => true,
    }
}

/// The word table's size: the `\b` flags, then each unit 16 times.
pub const WORD_BYTES: u32 = 256 + 16 * 256;

/// The facts the dataflow tracks at an instruction.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Facts {
    /// `x0` is the subject's base.
    pub base: bool,
    /// `x2 < x1`.
    pub lt: bool,
    /// `x2 <= x1`.
    pub le: bool,
    /// `x2 > 0`.
    pub nz: bool,
    /// `x2 > 0` and `x10 == x2 - 1`.
    pub t10: bool,
    /// `x2 > 0` and `x11 == x2 - 1`.
    pub t11: bool,
    /// `x9 < 256`.
    pub b9: bool,
    /// `x10 < 256`.
    pub b10: bool,
    /// `x11 < 256`.
    pub b11: bool,
    /// The flags are `cmp x2, x1`'s.
    pub fc: bool,
    /// `x2 + 16 <= x1`: 16 units left.
    pub r16: bool,
    /// `x10 == x1 - x2`.
    pub d10: bool,
    /// The flags are `cmp x10, #16`'s.
    pub f16: bool,
    /// `x10 <= 64`.
    pub c64: bool,
    /// Not a fact of the state but of the path (JS2): the position has
    /// moved forward since the last loop head.
    pub inc: bool,
    /// `x12 <= x2`: the try's start is at or before the position.
    pub g12: bool,
    /// `x13 <= KMAX`: the tries left are counted.
    pub k13: bool,
    /// `x13 > 0`.
    pub nz13: bool,
    /// Not a fact of the state but of the path (JS2): a try was paid for
    /// (`sub w13`) since the position was last set back (`mov x2, x12`).
    pub paid: bool,
    /// Not a fact of the state but of the path (JS2): x13 has not been set
    /// since the entry, so the tries are still to be counted.
    pub fresh: bool,
}

/// The facts `f` hold in `m`.
pub open spec fn holds(f: Facts, m: Mach, e: Env) -> bool {
    let x = m.x;
    &&& f.base ==> x[0] == e.base
    &&& f.lt ==> x[2] < x[1]
    &&& f.le ==> x[2] <= x[1]
    &&& f.nz ==> x[2] > 0
    &&& f.t10 ==> x[2] > 0 && x[10] == x[2] - 1
    &&& f.t11 ==> x[2] > 0 && x[11] == x[2] - 1
    &&& f.b9 ==> x[9] < 256
    &&& f.b10 ==> x[10] < 256
    &&& f.b11 ==> x[11] < 256
    &&& f.fc ==> m.fa == x[2] && m.fb == x[1]
    &&& f.r16 ==> x[2] + 16 <= x[1]
    &&& f.d10 ==> x[10] == x[1] - x[2]
    &&& f.f16 ==> m.fa == x[10] && m.fb == 16
    &&& f.c64 ==> x[10] <= 64
    &&& holds_t(f, m)
}

/// The tries' facts `f` hold in `m` (opaque: only a find program's forms
/// change them, [`lemma_holds_t_frame`]).
#[verifier::opaque]
pub open spec fn holds_t(f: Facts, m: Mach) -> bool {
    let x = m.x;
    &&& f.g12 ==> x[12] <= x[2]
    &&& f.k13 ==> x[13] <= KMAX
    &&& f.nz13 ==> x[13] > 0
}

/// The tries' facts hold on in a state with the same x2, x12 and x13, for
/// facts with no more of them.
proof fn lemma_holds_t_frame(f: Facts, g: Facts, m: Mach, n: Mach)
    requires
        holds_t(f, m),
        g.g12 ==> f.g12,
        g.k13 ==> f.k13,
        g.nz13 ==> f.nz13,
        m.x.len() == 32,
        n.x.len() == 32,
        n.x[2] == m.x[2],
        n.x[12] == m.x[12],
        n.x[13] == m.x[13],
    ensures
        holds_t(g, n),
{
    reveal(holds_t);
}

/// Every fact of `g` is one of `f`'s.
pub open spec fn sub(g: Facts, f: Facts) -> bool {
    &&& g.base ==> f.base
    &&& g.lt ==> f.lt
    &&& g.le ==> f.le
    &&& g.nz ==> f.nz
    &&& g.t10 ==> f.t10
    &&& g.t11 ==> f.t11
    &&& g.b9 ==> f.b9
    &&& g.b10 ==> f.b10
    &&& g.b11 ==> f.b11
    &&& g.fc ==> f.fc
    &&& g.r16 ==> f.r16
    &&& g.d10 ==> f.d10
    &&& g.f16 ==> f.f16
    &&& g.c64 ==> f.c64
    &&& g.inc ==> f.inc
    &&& g.g12 ==> f.g12
    &&& g.k13 ==> f.k13
    &&& g.nz13 ==> f.nz13
    &&& g.paid ==> f.paid
    &&& g.fresh ==> f.fresh
}

/// The facts at entry.
pub open spec fn entry_facts() -> Facts {
    Facts {
        base: true,
        lt: false,
        le: true,
        nz: false,
        t10: false,
        t11: false,
        b9: false,
        b10: false,
        b11: false,
        fc: false,
        r16: false,
        d10: false,
        f16: false,
        c64: false,
        inc: false,
        g12: false,
        k13: false,
        nz13: false,
        paid: false,
        fresh: true,
    }
}

/// `f` with every fact about `x10` dropped, as a write to it leaves them.
pub open spec fn lost10(f: Facts) -> Facts {
    Facts { t10: false, b10: false, d10: false, f16: false, c64: false, ..f }
}

/// `f` with every fact about `x2` dropped but `x2 > 0`, as `add` leaves them.
pub open spec fn moved2(f: Facts) -> Facts {
    Facts { lt: false, t10: false, t11: false, fc: false, r16: false, d10: false, ..f }
}

/// `f` with what writing a byte to register `t` (9, 10 or 11) loses and
/// gains.
pub open spec fn wrote_byte(f: Facts, t: u32) -> Facts {
    if t == 9 {
        Facts { b9: true, ..f }
    } else if t == 10 {
        Facts { b10: true, ..lost10(f) }
    } else if t == 11 {
        Facts { b11: true, t11: false, ..f }
    } else {
        f
    }
}

/// The facts after `i` from facts `f`, along the edge `tk` (the branch
/// taken; false for every other instruction), by the kind of `i`.
pub open spec fn transfer(f: Facts, i: Insn, tk: bool) -> Facts {
    if finds(i) {
        t_find(f, i)
    } else if i is CbW {
        Facts { nz13: f.nz13 || cb13(f, i, tk), ..f }
    } else {
        t_core(f, i, tk)
    }
}

/// `i` is a `cbz w13` not taken or a `cbnz w13` taken, under `k13`.
pub open spec fn cb13(f: Facts, i: Insn, tk: bool) -> bool {
    match i {
        Insn::CbW { r, nz, .. } => r == 13 && f.k13 && tk == nz,
        _ => false,
    }
}

/// [`transfer`] for every form but a find program's own, by kind.
pub open spec fn t_core(f: Facts, i: Insn, tk: bool) -> Facts {
    match i {
        Insn::BCond { .. } => t_branch(f, i, tk),
        Insn::CbX2 { .. } => t_branch(f, i, tk),
        Insn::CmpX2X1 => t_cmp(f, i),
        Insn::CmpImm { .. } => t_cmp(f, i),
        Insn::CmpW10W11 => t_cmp(f, i),
        Insn::CmpX10_16 => t_cmp(f, i),
        Insn::CmnX6 => t_cmp(f, i),
        Insn::AddX2 => t_x2(f, i),
        Insn::AddX2By16 => t_x2(f, i),
        Insn::AddX2Lsr => t_x2(f, i),
        Insn::SubLen => t_x10(f, i),
        Insn::FmovW10 => t_x10(f, i),
        Insn::FmovX10 => t_x10(f, i),
        Insn::Rbit => t_x10(f, i),
        Insn::Clz => t_x10(f, i),
        Insn::LdrbSubject { .. } => t_regs(f, i),
        Insn::LdrbTable { .. } => t_regs(f, i),
        Insn::SubX2 { .. } => t_regs(f, i),
        Insn::Movz { .. } => t_regs(f, i),
        Insn::MovX0X6 => t_regs(f, i),
        Insn::LdrSlot { .. } => t_regs(f, i),
        _ => f,
    }
}

/// [`transfer`] for a find program's writes of x12 and x13, and its move
/// of the position back to the try's start.
pub open spec fn t_find(f: Facts, i: Insn) -> Facts {
    match i {
        Insn::MovX12X2 => Facts { g12: true, ..f },
        Insn::MovX2X12 => Facts { le: f.le && f.g12, nz: false, inc: false, paid: false, g12: true, ..moved2(f) },
        Insn::MovzW13 { imm } => Facts { k13: true, nz13: imm > 0, fresh: false, ..f },
        Insn::SubW13 => Facts { nz13: false, paid: true, ..f },
        _ => f,
    }
}

/// [`transfer`] for a conditional branch.
pub open spec fn t_branch(f: Facts, i: Insn, tk: bool) -> Facts {
    match i {
        Insn::BCond { cond, .. } => Facts {
            lt: f.lt || (f.fc && ((tk && cond == Cond::Lo) || (!tk && cond == Cond::Hs))),
            r16: f.r16 || (f.f16 && f.d10 && ((tk && cond == Cond::Hs) || (!tk && cond == Cond::Lo))),
            ..f
        },
        Insn::CbX2 { nz, .. } => Facts { nz: f.nz || tk == nz, ..f },
        _ => f,
    }
}

/// [`transfer`] for a compare.
pub open spec fn t_cmp(f: Facts, i: Insn) -> Facts {
    match i {
        Insn::CmpX2X1 => Facts { fc: true, f16: false, ..f },
        Insn::CmpX10_16 => Facts { fc: false, f16: true, ..f },
        _ => Facts { fc: false, f16: false, ..f },
    }
}

/// [`transfer`] for a move of the position.
pub open spec fn t_x2(f: Facts, i: Insn) -> Facts {
    match i {
        Insn::AddX2 => Facts { le: f.lt, nz: true, inc: true, ..moved2(f) },
        Insn::AddX2By16 => Facts { le: f.r16, nz: true, inc: true, ..moved2(f) },
        _ => Facts { le: f.r16 && f.c64, ..moved2(f) },
    }
}

/// [`transfer`] for the vector run's writes of `x10`.
pub open spec fn t_x10(f: Facts, i: Insn) -> Facts {
    match i {
        Insn::SubLen => Facts { d10: f.le, ..lost10(f) },
        Insn::Clz => Facts { c64: true, ..lost10(f) },
        _ => lost10(f),
    }
}

/// [`transfer`] for the other register writes.
pub open spec fn t_regs(f: Facts, i: Insn) -> Facts {
    match i {
        Insn::LdrbSubject { t, .. } => wrote_byte(f, t),
        Insn::LdrbTable { t, .. } => wrote_byte(f, t),
        Insn::SubX2 { t } => t_sub(f, t),
        Insn::Movz { t, .. } => t_movz(f, t),
        Insn::MovX0X6 => Facts { base: false, ..f },
        Insn::LdrSlot { t, .. } => t_slot(f, t),
        _ => f,
    }
}

/// [`t_regs`] for `sub xT, x2, #1`.
pub open spec fn t_sub(f: Facts, t: u32) -> Facts {
    if t == 10 {
        Facts { t10: f.nz, ..lost10(f) }
    } else {
        Facts { t11: f.nz, b11: false, ..f }
    }
}

/// [`t_regs`] for `movz wT`.
pub open spec fn t_movz(f: Facts, t: u32) -> Facts {
    if t == 8 {
        f
    } else if t == 10 {
        Facts { b10: true, c64: true, ..lost10(f) }
    } else {
        wrote_byte(f, t)
    }
}

/// [`t_regs`] for `ldr xT, [x4, #8k]`.
pub open spec fn t_slot(f: Facts, t: u32) -> Facts {
    if t == 9 {
        Facts { b9: false, ..f }
    } else {
        Facts { b11: false, t11: false, ..f }
    }
}

/// What `i` needs of the facts before it: a subject load's index bound and
/// the base, a table load's byte index, `add`'s room and `sub`'s non-zero.
pub open spec fn ok_insn(f: Facts, i: Insn) -> bool {
    match i {
        Insn::LdrbSubject { m, .. } => f.base && if m == 2 {
            f.lt
        } else if m == 10 {
            f.t10 && f.le
        } else {
            f.t11 && f.le
        },
        Insn::LdrbTable { t, .. } => if t == 9 {
            f.b9
        } else if t == 10 {
            f.b10
        } else {
            f.b11
        },
        Insn::LdrQ => f.base && f.r16,
        Insn::AddX2 => f.lt,
        Insn::AddX2By16 => f.r16,
        Insn::AddX2Lsr => f.r16 && f.c64,
        Insn::SubX2 { .. } => f.nz,
        Insn::MovX2X12 => f.g12 && f.paid,
        Insn::MovzW13 { .. } => f.fresh,
        Insn::SubW13 => f.k13 && f.nz13,
        _ => true,
    }
}

/// The successors of `i` at `pc`: the fall-through (not taken) and the
/// branch target (taken), as the code has them.
pub open spec fn succ_ok(is: Seq<Insn>, fs: Seq<Facts>, pc: int) -> bool {
    let i = is[pc];
    let n = is.len();
    &&& !(i is Ret || i is B) ==> pc + 1 < n && sub(fs[pc + 1], transfer(fs[pc], i, false))
    &&& (i is B || is_cond(i)) ==> 0 <= target(pc, i) < n && sub(fs[target(pc, i)], transfer(fs[pc], i, true))
    &&& (i is B || is_cond(i)) && target(pc, i) <= pc && !exit(is, target(pc, i)) ==> fs[pc].inc && !fs[target(pc, i)].inc
    &&& fs[pc].le
}

/// The code at `t` returns at once: `ret`, or `mov x0, x6; ret`.
pub open spec fn exit(is: Seq<Insn>, t: int) -> bool {
    &&& 0 <= t < is.len()
    &&& (is[t] is Ret || (is[t] is MovX0X6 && t + 1 < is.len() && is[t + 1] is Ret))
}

/// `fs` certifies that `is`, the code `ws` decoded, is safe with slot
/// arrays of `w` slots: every word decodes, every slot is below `w`, entry
/// holds `fs[0]`, and every instruction keeps the facts along each edge,
/// lands inside the code, and is in bounds under them.
pub open spec fn cert(ws: Seq<u32>, is: Seq<Insn>, fs: Seq<Facts>, w: u32) -> bool {
    &&& ws.len() > 0
    &&& is.len() == ws.len() && fs.len() == ws.len()
    &&& sub(fs[0], entry_facts())
    &&& forall|pc: int| 0 <= pc < ws.len() ==> wf(#[trigger] is[pc]) && enc(is[pc]) == ws[pc] && within(is[pc], w)
    &&& forall|pc: int| 0 <= pc < ws.len() ==> ok_insn(#[trigger] fs[pc], is[pc])
    &&& forall|pc: int| 0 <= pc < ws.len() ==> #[trigger] succ_ok(is, fs, pc)
}

/// `k` steps of the code from `m`, the `j`-th load reading `vs[j]`: `None`
/// once it returns.
pub open spec fn run(is: Seq<Insn>, m: Mach, vs: Seq<int>, k: nat) -> Option<Mach>
    decreases k,
{
    if k == 0 {
        Some(m)
    } else {
        match run(is, m, vs, (k - 1) as nat) {
            None => None,
            Some(p) => if 0 <= p.pc < is.len() {
                step(p, is[p.pc], vs[(k - 1) as int])
            } else {
                None
            },
        }
    }
}

/// Facts that hold keep holding under fewer facts.
proof fn lemma_sub_holds(g: Facts, f: Facts, m: Mach, e: Env)
    requires
        sub(g, f),
        holds(f, m, e),
    ensures
        holds(g, m, e),
{
    reveal(holds_t);
}

/// The registers above x13 are as in `m` (x9 to x15 are the ABI's
/// temporaries): the callee-saved x19 to x29,
/// the link register (x30) and `sp` (31 here) among them.
pub open spec fn kept_abi(n: Mach, m: Mach) -> bool {
    forall|q: int| 14 <= q < 32 ==> #[trigger] n.x[q] == m.x[q]
}

/// What [`lemma_step_sound`] proves of `i` from `m`.
pub open spec fn sound(f: Facts, i: Insn, m: Mach, e: Env, v: int) -> bool {
    &&& safe(m, i, e)
    &&& step(m, i, v) matches Some(n) ==> inv(n, e) && holds(transfer(f, i, is_cond(i) && taken(m, i)), n, e) && n.pc
        == next_pc(m, i)->0 && kept_abi(n, m)
}

/// What [`lemma_step_sound`] needs of `i` from `m`.
pub open spec fn sound_pre(f: Facts, i: Insn, m: Mach, e: Env) -> bool {
    &&& inv(m, e)
    &&& holds(f, m, e)
    &&& wf(i)
    &&& within(i, e.slots)
    &&& ok_insn(f, i)
}

/// One instruction keeps the invariant and the facts along the edge it
/// takes, and is in bounds; by the kind of `i`.
proof fn lemma_step_sound(f: Facts, i: Insn, m: Mach, e: Env, v: int)
    requires
        sound_pre(f, i, m, e),
    ensures
        sound(f, i, m, e, v),
{
    match i {
        Insn::AddX2 => lemma_step_x2(f, i, m, e, v),
        Insn::AddX2By16 => lemma_step_x2(f, i, m, e, v),
        Insn::AddX2Lsr => lemma_step_x2(f, i, m, e, v),
        Insn::SubLen => lemma_step_x10(f, i, m, e, v),
        Insn::FmovW10 => lemma_step_x10(f, i, m, e, v),
        Insn::FmovX10 => lemma_step_x10(f, i, m, e, v),
        Insn::Rbit => lemma_step_x10(f, i, m, e, v),
        Insn::Clz => lemma_step_x10(f, i, m, e, v),
        Insn::LdrbSubject { .. } => lemma_step_load(f, i, m, e, v),
        Insn::LdrbTable { .. } => lemma_step_table(f, i, m, e, v),
        Insn::SubX2 { .. } => lemma_step_regs(f, i, m, e, v),
        Insn::Movz { .. } => lemma_step_regs(f, i, m, e, v),
        Insn::MovX0X6 => lemma_step_moves(f, i, m, e, v),
        Insn::MovX6X2 => lemma_step_moves(f, i, m, e, v),
        Insn::LdrSlot { .. } => lemma_step_moves(f, i, m, e, v),
        Insn::BCond { .. } => lemma_step_flow(f, i, m, e, v),
        Insn::CbX2 { .. } => lemma_step_flow(f, i, m, e, v),
        Insn::CbW { .. } => lemma_step_cbw(f, i, m, e, v),
        Insn::B { .. } => lemma_step_flow(f, i, m, e, v),
        Insn::CmpX2X1 => lemma_step_flow(f, i, m, e, v),
        Insn::CmpImm { .. } => lemma_step_flow(f, i, m, e, v),
        Insn::CmpW10W11 => lemma_step_flow(f, i, m, e, v),
        Insn::CmpX10_16 => lemma_step_flow(f, i, m, e, v),
        Insn::CmnX6 => lemma_step_flow(f, i, m, e, v),
        Insn::MovX12X2 => lemma_step_find(f, i, m, e, v),
        Insn::MovX2X12 => lemma_step_find(f, i, m, e, v),
        Insn::MovzW13 { .. } => lemma_step_find(f, i, m, e, v),
        Insn::SubW13 => lemma_step_find(f, i, m, e, v),
        _ => lemma_step_other(f, i, m, e, v),
    }
}

/// [`lemma_step_sound`] for a move of the position.
proof fn lemma_step_x2(f: Facts, i: Insn, m: Mach, e: Env, v: int)
    requires
        sound_pre(f, i, m, e),
        i is AddX2 || i is AddX2By16 || i is AddX2Lsr,
    ensures
        sound(f, i, m, e, v),
{
    let x = m.x;
    assert(0 <= x[2] < m64() && 0 <= x[1] < m64() && 0 <= x[10] < m64());
    if let Some(n) = step(m, i, v) {
        match i {
            Insn::AddX2 => lemma_inv_set(m, n, e, 2, (x[2] + 1) % m64()),
            Insn::AddX2By16 => lemma_inv_set(m, n, e, 2, (x[2] + 16) % m64()),
            _ => lemma_inv_set(m, n, e, 2, (x[2] + x[10] / 4) % m64()),
        }
        reveal(holds_t);
        assert(n.x[2] >= x[2] && n.x[12] == x[12] && n.x[13] == x[13]);
    }
}

/// [`lemma_step_sound`] for the vector run's writes of `x10`.
#[verifier::spinoff_prover]
proof fn lemma_step_x10(f: Facts, i: Insn, m: Mach, e: Env, v: int)
    requires
        sound_pre(f, i, m, e),
        i is SubLen || i is FmovW10 || i is FmovX10 || i is Rbit || i is Clz,
    ensures
        sound(f, i, m, e, v),
{
    let x = m.x;
    assert(0 <= x[2] < m64() && 0 <= x[1] < m64());
    if let Some(n) = step(m, i, v) {
        match i {
            Insn::SubLen => lemma_inv_set(m, n, e, 10, (x[1] - x[2]) % m64()),
            Insn::FmovW10 => lemma_inv_set(m, n, e, 10, v % 0x1_0000_0000),
            Insn::Clz => lemma_inv_set(m, n, e, 10, v % 65),
            _ => lemma_inv_set(m, n, e, 10, v % m64()),
        }
        lemma_holds_t_frame(f, transfer(f, i, false), m, n);
    }
}

/// [`lemma_step_sound`] for the byte loads.
#[verifier::spinoff_prover]
proof fn lemma_step_load(f: Facts, i: Insn, m: Mach, e: Env, v: int)
    requires
        sound_pre(f, i, m, e),
        i is LdrbSubject,
    ensures
        sound(f, i, m, e, v),
{
    if let Some(n) = step(m, i, v) {
        match i {
            Insn::LdrbSubject { t, .. } => lemma_inv_set(m, n, e, t as int, v % 256),
            _ => {},
        }
        lemma_holds_t_frame(f, transfer(f, i, false), m, n);
    }
}

/// [`lemma_step_sound`] for the table loads.
#[verifier::spinoff_prover]
proof fn lemma_step_table(f: Facts, i: Insn, m: Mach, e: Env, v: int)
    requires
        sound_pre(f, i, m, e),
        i is LdrbTable,
    ensures
        sound(f, i, m, e, v),
{
    if let Some(n) = step(m, i, v) {
        if let Insn::LdrbTable { t, .. } = i {
            lemma_inv_set(m, n, e, t as int, v % 256);
        }
        lemma_holds_t_frame(f, transfer(f, i, false), m, n);
    }
}

/// [`lemma_step_sound`] for the other register writes.
#[verifier::spinoff_prover]
proof fn lemma_step_regs(f: Facts, i: Insn, m: Mach, e: Env, v: int)
    requires
        sound_pre(f, i, m, e),
        i is SubX2 || i is Movz,
    ensures
        sound(f, i, m, e, v),
{
    let x = m.x;
    assert(0 <= x[2] < m64() && 0 <= x[1] < m64() && 0 <= x[6] < m64());
    match i {
        Insn::SubX2 { t } => {
            if let Some(n) = step(m, i, v) {
                lemma_inv_set(m, n, e, t as int, (x[2] - 1) % m64());
                assert(n.x[2] == x[2] && n.x[12] == x[12] && n.x[13] == x[13]);
                lemma_holds_t_frame(f, transfer(f, i, false), m, n);
            }
        },
        Insn::Movz { t, imm } => {
            if let Some(n) = step(m, i, v) {
                lemma_inv_set(m, n, e, t as int, imm as int);
                assert(n.x[2] == x[2] && n.x[12] == x[12] && n.x[13] == x[13]);
                lemma_holds_t_frame(f, transfer(f, i, false), m, n);
            }
        },
        _ => {},
    }
}

/// [`lemma_step_sound`] for the moves and the slot load.
#[verifier::spinoff_prover]
proof fn lemma_step_moves(f: Facts, i: Insn, m: Mach, e: Env, v: int)
    requires
        sound_pre(f, i, m, e),
        i is MovX0X6 || i is MovX6X2 || i is LdrSlot,
    ensures
        sound(f, i, m, e, v),
{
    let x = m.x;
    assert(0 <= x[2] < m64() && 0 <= x[6] < m64());
    if let Some(n) = step(m, i, v) {
        match i {
            Insn::MovX0X6 => lemma_inv_set(m, n, e, 0, x[6]),
            Insn::MovX6X2 => lemma_inv_set(m, n, e, 6, x[2]),
            _ => {
                if let Insn::LdrSlot { t, .. } = i {
                    lemma_inv_set(m, n, e, t as int, v % m64());
                }
            },
        }
        lemma_holds_t_frame(f, transfer(f, i, false), m, n);
    }
}

/// [`lemma_step_sound`] for branches and compares.
proof fn lemma_step_flow(f: Facts, i: Insn, m: Mach, e: Env, v: int)
    requires
        sound_pre(f, i, m, e),
        i is BCond || i is CbX2 || i is B || i is CmpX2X1 || i is CmpImm || i is CmpW10W11 || i is CmpX10_16 || i is CmnX6,
    ensures
        sound(f, i, m, e, v),
{
    if i is BCond || i is CbX2 || i is B {
        lemma_step_branch(f, i, m, e, v);
    } else {
        lemma_step_cmp(f, i, m, e, v);
    }
}

/// [`lemma_step_flow`] for the branches.
#[verifier::spinoff_prover]
proof fn lemma_step_branch(f: Facts, i: Insn, m: Mach, e: Env, v: int)
    requires
        sound_pre(f, i, m, e),
        i is BCond || i is CbX2 || i is B,
    ensures
        sound(f, i, m, e, v),
{
    reveal(holds_t);
}

/// [`lemma_step_flow`] for the compares.
#[verifier::spinoff_prover]
proof fn lemma_step_cmp(f: Facts, i: Insn, m: Mach, e: Env, v: int)
    requires
        sound_pre(f, i, m, e),
        i is CmpX2X1 || i is CmpImm || i is CmpW10W11 || i is CmpX10_16 || i is CmnX6,
    ensures
        sound(f, i, m, e, v),
{
    if let Some(n) = step(m, i, v) {
        assert(n.x == m.x);
        lemma_holds_t_frame(f, transfer(f, i, false), m, n);
    }
}

/// [`lemma_step_sound`] for `cbz` and `cbnz` on a `w` register: `cbz w13`
/// not taken, or `cbnz w13` taken, under `k13`, gives `x13 > 0`.
#[verifier::spinoff_prover]
proof fn lemma_step_cbw(f: Facts, i: Insn, m: Mach, e: Env, v: int)
    requires
        sound_pre(f, i, m, e),
        i is CbW,
    ensures
        sound(f, i, m, e, v),
{
    reveal(holds_t);
    if let Some(n) = step(m, i, v) {
        assert(n.x == m.x);
    }
}

/// [`lemma_step_sound`] for a find program's writes of x12, x13 and the
/// position.
proof fn lemma_step_find(f: Facts, i: Insn, m: Mach, e: Env, v: int)
    requires
        sound_pre(f, i, m, e),
        i is MovX12X2 || i is MovX2X12 || i is MovzW13 || i is SubW13,
    ensures
        sound(f, i, m, e, v),
{
    let x = m.x;
    assert(0 <= x[2] < m64() && 0 <= x[12] < m64() && 0 <= x[13] < m64());
    reveal(holds_t);
    if let Some(n) = step(m, i, v) {
        match i {
            Insn::MovX12X2 => lemma_inv_set(m, n, e, 12, x[2]),
            Insn::MovX2X12 => lemma_inv_set(m, n, e, 2, x[12]),
            Insn::MovzW13 { imm } => lemma_inv_set(m, n, e, 13, imm as int),
            _ => {
                assert(w32(x[13]) == x[13]);
                lemma_inv_set(m, n, e, 13, (w32(x[13]) - 1) % 0x1_0000_0000);
            },
        }
        reveal(holds_t);
    }
}

/// [`lemma_step_sound`] for what writes no register the facts read: the
/// stores, the vector loads and operations, `bti` and `ret`.
proof fn lemma_step_other(f: Facts, i: Insn, m: Mach, e: Env, v: int)
    requires
        sound_pre(f, i, m, e),
        !(i is AddX2 || i is AddX2By16 || i is AddX2Lsr || i is SubLen || i is FmovW10 || i is FmovX10 || i is Rbit
            || i is Clz || i is LdrbSubject || i is LdrbTable || i is SubX2 || i is Movz || i is MovX0X6 || i is MovX6X2
            || i is LdrSlot || i is BCond || i is CbX2 || i is CbW || i is B || i is CmpX2X1 || i is CmpImm
            || i is CmpW10W11 || i is CmpX10_16 || i is CmnX6 || i is MovX12X2 || i is MovX2X12 || i is MovzW13 || i is SubW13),
    ensures
        sound(f, i, m, e, v),
{
    if let Some(n) = step(m, i, v) {
        assert(n.x == m.x);
        lemma_holds_t_frame(f, transfer(f, i, false), m, n);
    }
}

/// Writing a 64-bit value to a register the ABI does not fix keeps the
/// invariant.
proof fn lemma_inv_set(m: Mach, n: Mach, e: Env, r: int, v: int)
    requires
        inv(m, e),
        n.x == m.x.update(r, v),
        0 <= r < 14,
        r != 1 && r != 3 && r != 4 && r != 5 && r != 7,
        0 <= v < m64(),
    ensures
        inv(n, e),
        kept_abi(n, m),
{
    assert forall|q: int| 0 <= q < 32 implies 0 <= #[trigger] n.x[q] < m64() by {
        assert(0 <= m.x[q] < m64());
    }
}

/// A certificate makes every run of the code from the entry state safe:
/// each state reached is inside the code, holds its facts, and its
/// instruction is in bounds.
pub proof fn lemma_cert_safe(ws: Seq<u32>, is: Seq<Insn>, fs: Seq<Facts>, e: Env, m0: Mach, vs: Seq<int>, k: nat)
    requires
        cert(ws, is, fs, e.slots),
        entry(m0, e),
    ensures
        run(is, m0, vs, k) matches Some(m) ==> 0 <= m.pc < is.len() && inv(m, e) && holds(fs[m.pc], m, e) && safe(
            m,
            is[m.pc],
            e,
        ) && kept_abi(m, m0),
    decreases k,
{
    if k == 0 {
        lemma_entry_holds(m0, e);
        lemma_sub_holds(fs[0], entry_facts(), m0, e);
        assert(wf(is[0]) && within(is[0], e.slots) && ok_insn(fs[0], is[0]));
        lemma_step_sound(fs[0], is[0], m0, e, 0);
    } else {
        lemma_cert_safe(ws, is, fs, e, m0, vs, (k - 1) as nat);
        if let Some(p) = run(is, m0, vs, (k - 1) as nat) {
            let pc = p.pc;
            let i = is[pc];
            assert(wf(i) && within(i, e.slots) && ok_insn(fs[pc], i));
            assert(succ_ok(is, fs, pc));
            lemma_step_sound(fs[pc], i, p, e, vs[(k - 1) as int]);
            if let Some(n) = step(p, i, vs[(k - 1) as int]) {
                let tk = is_cond(i) && taken(p, i);
                let t = transfer(fs[pc], i, tk);
                lemma_sub_holds(fs[n.pc], t, n, e);
                assert(wf(is[n.pc]) && within(is[n.pc], e.slots) && ok_insn(fs[n.pc], is[n.pc]));
                lemma_step_sound(fs[n.pc], is[n.pc], n, e, 0);
            }
        }
    }
}

/// [`lost10`].
fn lost10_exec(f: Facts) -> (r: Facts)
    ensures
        r == lost10(f),
{
    Facts { t10: false, b10: false, d10: false, f16: false, c64: false, ..f }
}

/// [`moved2`].
fn moved2_exec(f: Facts) -> (r: Facts)
    ensures
        r == moved2(f),
{
    Facts { lt: false, t10: false, t11: false, fc: false, r16: false, d10: false, ..f }
}

/// [`wrote_byte`].
fn wrote_byte_exec(f: Facts, t: u32) -> (r: Facts)
    ensures
        r == wrote_byte(f, t),
{
    if t == 9 {
        Facts { b9: true, ..f }
    } else if t == 10 {
        Facts { b10: true, ..lost10_exec(f) }
    } else if t == 11 {
        Facts { b11: true, t11: false, ..f }
    } else {
        f
    }
}

/// [`transfer`]'s exec form for a conditional branch.
fn t_branch_exec(f: Facts, i: Insn, tk: bool) -> (r: Facts)
    ensures
        r == t_branch(f, i, tk),
{
    match i {
        Insn::BCond { cond, .. } => {
            let lo = matches!(cond, Cond::Lo);
            let hs = matches!(cond, Cond::Hs);
            assert(lo == (cond == Cond::Lo) && hs == (cond == Cond::Hs));
            let below = (tk && lo) || (!tk && hs);
            let room = (tk && hs) || (!tk && lo);
            Facts { lt: f.lt || (f.fc && below), r16: f.r16 || (f.f16 && f.d10 && room), ..f }
        },
        Insn::CbX2 { nz, .. } => Facts { nz: f.nz || tk == nz, ..f },
        _ => f,
    }
}

/// [`t_find`].
fn t_find_exec(f: Facts, i: Insn) -> (r: Facts)
    ensures
        r == t_find(f, i),
{
    match i {
        Insn::MovX12X2 => Facts { g12: true, ..f },
        Insn::MovX2X12 => Facts { le: f.le && f.g12, nz: false, inc: false, paid: false, g12: true, ..moved2_exec(f) },
        Insn::MovzW13 { imm } => Facts { k13: true, nz13: imm > 0, fresh: false, ..f },
        Insn::SubW13 => Facts { nz13: false, paid: true, ..f },
        _ => f,
    }
}

/// [`transfer`]'s exec form for a compare.
fn t_cmp_exec(f: Facts, i: Insn) -> (r: Facts)
    ensures
        r == t_cmp(f, i),
{
    match i {
        Insn::CmpX2X1 => Facts { fc: true, f16: false, ..f },
        Insn::CmpX10_16 => Facts { fc: false, f16: true, ..f },
        _ => Facts { fc: false, f16: false, ..f },
    }
}

/// [`transfer`]'s exec form for a move of the position.
fn t_x2_exec(f: Facts, i: Insn) -> (r: Facts)
    ensures
        r == t_x2(f, i),
{
    match i {
        Insn::AddX2 => Facts { le: f.lt, nz: true, inc: true, ..moved2_exec(f) },
        Insn::AddX2By16 => Facts { le: f.r16, nz: true, inc: true, ..moved2_exec(f) },
        _ => Facts { le: f.r16 && f.c64, ..moved2_exec(f) },
    }
}

/// [`transfer`]'s exec form for the vector run's writes of `x10`.
fn t_x10_exec(f: Facts, i: Insn) -> (r: Facts)
    ensures
        r == t_x10(f, i),
{
    match i {
        Insn::SubLen => Facts { d10: f.le, ..lost10_exec(f) },
        Insn::Clz => Facts { c64: true, ..lost10_exec(f) },
        _ => lost10_exec(f),
    }
}

/// [`transfer`]'s exec form for the other register writes.
fn t_regs_exec(f: Facts, i: Insn) -> (r: Facts)
    ensures
        r == t_regs(f, i),
{
    match i {
        Insn::LdrbSubject { t, .. } => wrote_byte_exec(f, t),
        Insn::LdrbTable { t, .. } => wrote_byte_exec(f, t),
        Insn::SubX2 { t } => t_sub_exec(f, t),
        Insn::Movz { t, .. } => t_movz_exec(f, t),
        Insn::MovX0X6 => Facts { base: false, ..f },
        Insn::LdrSlot { t, .. } => t_slot_exec(f, t),
        _ => f,
    }
}

/// [`t_sub`].
fn t_sub_exec(f: Facts, t: u32) -> (r: Facts)
    ensures
        r == t_sub(f, t),
{
    if t == 10 {
        Facts { t10: f.nz, ..lost10_exec(f) }
    } else {
        Facts { t11: f.nz, b11: false, ..f }
    }
}

/// [`t_movz`].
fn t_movz_exec(f: Facts, t: u32) -> (r: Facts)
    ensures
        r == t_movz(f, t),
{
    if t == 8 {
        f
    } else if t == 10 {
        Facts { b10: true, c64: true, ..lost10_exec(f) }
    } else {
        wrote_byte_exec(f, t)
    }
}

/// [`t_slot`].
fn t_slot_exec(f: Facts, t: u32) -> (r: Facts)
    ensures
        r == t_slot(f, t),
{
    if t == 9 {
        Facts { b9: false, ..f }
    } else {
        Facts { b11: false, t11: false, ..f }
    }
}

/// [`transfer`].
fn transfer_exec(f: Facts, i: Insn, tk: bool) -> (r: Facts)
    ensures
        r == transfer(f, i, tk),
{
    match i {
        Insn::MovX12X2 | Insn::MovX2X12 | Insn::MovzW13 { .. } | Insn::SubW13 => t_find_exec(f, i),
        Insn::CbW { r, nz, .. } => Facts { nz13: f.nz13 || (r == 13 && f.k13 && tk == nz), ..f },
        _ => t_core_exec(f, i, tk),
    }
}

/// [`t_core`].
fn t_core_exec(f: Facts, i: Insn, tk: bool) -> (r: Facts)
    ensures
        r == t_core(f, i, tk),
{
    match i {
        Insn::BCond { .. } => t_branch_exec(f, i, tk),
        Insn::CbX2 { .. } => t_branch_exec(f, i, tk),
        Insn::CmpX2X1 => t_cmp_exec(f, i),
        Insn::CmpImm { .. } => t_cmp_exec(f, i),
        Insn::CmpW10W11 => t_cmp_exec(f, i),
        Insn::CmpX10_16 => t_cmp_exec(f, i),
        Insn::CmnX6 => t_cmp_exec(f, i),
        Insn::AddX2 => t_x2_exec(f, i),
        Insn::AddX2By16 => t_x2_exec(f, i),
        Insn::AddX2Lsr => t_x2_exec(f, i),
        Insn::SubLen => t_x10_exec(f, i),
        Insn::FmovW10 => t_x10_exec(f, i),
        Insn::FmovX10 => t_x10_exec(f, i),
        Insn::Rbit => t_x10_exec(f, i),
        Insn::Clz => t_x10_exec(f, i),
        Insn::LdrbSubject { .. } => t_regs_exec(f, i),
        Insn::LdrbTable { .. } => t_regs_exec(f, i),
        Insn::SubX2 { .. } => t_regs_exec(f, i),
        Insn::Movz { .. } => t_regs_exec(f, i),
        Insn::MovX0X6 => t_regs_exec(f, i),
        Insn::LdrSlot { .. } => t_regs_exec(f, i),
        _ => f,
    }
}

/// [`ok_insn`].
fn ok_insn_exec(f: Facts, i: Insn) -> (r: bool)
    ensures
        r == ok_insn(f, i),
{
    match i {
        Insn::LdrbSubject { m, .. } => f.base && if m == 2 {
            f.lt
        } else if m == 10 {
            f.t10 && f.le
        } else {
            f.t11 && f.le
        },
        Insn::LdrbTable { t, .. } => if t == 9 {
            f.b9
        } else if t == 10 {
            f.b10
        } else {
            f.b11
        },
        Insn::LdrQ => f.base && f.r16,
        Insn::AddX2 => f.lt,
        Insn::AddX2By16 => f.r16,
        Insn::AddX2Lsr => f.r16 && f.c64,
        Insn::SubX2 { .. } => f.nz,
        Insn::MovX2X12 => f.g12 && f.paid,
        Insn::MovzW13 { .. } => f.fresh,
        Insn::SubW13 => f.k13 && f.nz13,
        _ => true,
    }
}

/// [`sub`].
fn sub_exec(g: Facts, f: Facts) -> (r: bool)
    ensures
        r == sub(g, f),
{
    (!g.base || f.base) && (!g.lt || f.lt) && (!g.le || f.le) && (!g.nz || f.nz) && (!g.t10 || f.t10) && (!g.t11
        || f.t11) && (!g.b9 || f.b9) && (!g.b10 || f.b10) && (!g.b11 || f.b11) && (!g.fc || f.fc) && (!g.r16 || f.r16)
        && (!g.d10 || f.d10) && (!g.f16 || f.f16) && (!g.c64 || f.c64) && (!g.inc || f.inc) && (!g.g12 || f.g12)
        && (!g.k13 || f.k13) && (!g.nz13 || f.nz13) && (!g.paid || f.paid) && (!g.fresh || f.fresh)
}

/// The facts both `f` and `g` have.
fn meet(f: Facts, g: Facts) -> (r: Facts)
    ensures
        sub(r, f) && sub(r, g),
{
    Facts {
        base: f.base && g.base,
        lt: f.lt && g.lt,
        le: f.le && g.le,
        nz: f.nz && g.nz,
        t10: f.t10 && g.t10,
        t11: f.t11 && g.t11,
        b9: f.b9 && g.b9,
        b10: f.b10 && g.b10,
        b11: f.b11 && g.b11,
        fc: f.fc && g.fc,
        r16: f.r16 && g.r16,
        d10: f.d10 && g.d10,
        f16: f.f16 && g.f16,
        c64: f.c64 && g.c64,
        inc: f.inc && g.inc,
        g12: f.g12 && g.g12,
        k13: f.k13 && g.k13,
        nz13: f.nz13 && g.nz13,
        paid: f.paid && g.paid,
        fresh: f.fresh && g.fresh,
    }
}

/// Every fact.
fn top() -> Facts {
    Facts {
        base: true,
        lt: true,
        le: true,
        nz: true,
        t10: true,
        t11: true,
        b9: true,
        b10: true,
        b11: true,
        fc: true,
        r16: true,
        d10: true,
        f16: true,
        c64: true,
        inc: true,
        g12: true,
        k13: true,
        nz13: true,
        paid: true,
        fresh: true,
    }
}

/// [`entry_facts`].
fn entry_exec() -> (r: Facts)
    ensures
        r == entry_facts(),
{
    Facts {
        base: true,
        lt: false,
        le: true,
        nz: false,
        t10: false,
        t11: false,
        b9: false,
        b10: false,
        b11: false,
        fc: false,
        r16: false,
        d10: false,
        f16: false,
        c64: false,
        inc: false,
        g12: false,
        k13: false,
        nz13: false,
        paid: false,
        fresh: true,
    }
}

/// The most words a program may have (1 MiB of code, design 2).
pub const MAX_WORDS: usize = 262144;

/// The two offset widths.
pub proof fn lemma_pow2()
    ensures
        pow2(19) == 0x8_0000,
        pow2(26) == 0x400_0000,
{
    reveal_with_fuel(pow2, 27);
    assert(pow2(19) == 0x8_0000) by (compute);
    assert(pow2(26) == 0x400_0000) by (compute);
}

/// [`exit`].
fn exit_exec(is: &Vec<Insn>, t: usize) -> (r: bool)
    ensures
        r == exit(is@, t as int),
{
    t < is.len() && (matches!(is[t], Insn::Ret) || (matches!(is[t], Insn::MovX0X6) && t + 1 < is.len() && matches!(is[t + 1], Insn::Ret)))
}

/// [`target`] at `pc`, as an index into code of `n` words: `None` when it
/// lands outside.
pub(crate) fn target_exec(pc: usize, i: Insn, n: usize) -> (r: Option<usize>)
    requires
        pc < n <= MAX_WORDS,
        wf(i) || wf_bt(i),
    ensures
        r matches Some(t) ==> t as int == target(pc as int, i) && t < n,
        r is None ==> !(0 <= target(pc as int, i) < n),
{
    let (imm, bits): (u32, u32) = match i {
        Insn::B { imm } => (imm, 26),
        Insn::BCond { imm, .. } => (imm, 19),
        Insn::CbX2 { imm, .. } => (imm, 19),
        Insn::CbW { imm, .. } => (imm, 19),
        Insn::CbX { imm, .. } => (imm, 19),
        _ => {
            return if pc + 1 < n {
                Some(pc + 1)
            } else {
                None
            };
        },
    };
    proof {
        lemma_pow2();
    }
    assert(imm < 0x400_0000 && (bits == 19 ==> imm < 0x8_0000));
    let full: i64 = if bits == 26 {
        0x400_0000
    } else {
        0x8_0000
    };
    let off: i64 = if (imm as i64) >= full / 2 {
        imm as i64 - full
    } else {
        imm as i64
    };
    let t = pc as i64 + off;
    if 0 <= t && t < n as i64 {
        Some(t as usize)
    } else {
        None
    }
}

/// Decodes `ws` and certifies it ([`cert`]): `true` only when every word
/// is in the subset and every run of the code is safe
/// ([`lemma_cert_safe`]) with slot arrays of `w` slots.
pub fn check(ws: &[u32], w: u32) -> (r: bool)
    ensures
        r ==> exists|is: Seq<Insn>, fs: Seq<Facts>| cert(ws@, is, fs, w),
{
    let is = match decode_words(ws) {
        Some(is) => is,
        None => return false,
    };
    let r = check_decoded(ws, &is, w);
    proof {
        if r {
            let fs = choose|fs: Seq<Facts>| cert(ws@, is@, fs, w);
            assert(cert(ws@, is@, fs, w));
        }
    }
    r
}

/// Each word of `ws` as one of the subset's forms ([`decode`]); `None`
/// when a word is not one.
pub fn decode_words(ws: &[u32]) -> (r: Option<Vec<Insn>>)
    ensures
        r matches Some(is) ==> is@.len() == ws@.len() && forall|q: int|
            0 <= q < is@.len() ==> wf(#[trigger] is@[q]) && enc(is@[q]) == ws@[q],
{
    let n = ws.len();
    if n > MAX_WORDS {
        return None;
    }
    let mut is: Vec<Insn> = Vec::with_capacity(n);
    let mut i = 0;
    while i < n
        invariant
            n == ws.len(),
            i <= n,
            is@.len() == i,
            forall|q: int| 0 <= q < i ==> wf(#[trigger] is@[q]) && enc(is@[q]) == ws@[q],
        decreases n - i,
    {
        match decode(ws[i]) {
            Some(d) => is.push(d),
            None => return None,
        }
        i += 1;
    }
    Some(is)
}

/// [`check`] for `ws` already decoded as `is`: `true` only when facts
/// certify `is` ([`cert`]).
pub fn check_decoded(ws: &[u32], is: &Vec<Insn>, w: u32) -> (r: bool)
    requires
        is@.len() == ws@.len(),
        forall|q: int| 0 <= q < is@.len() ==> wf(#[trigger] is@[q]) && enc(is@[q]) == ws@[q],
    ensures
        r ==> exists|fs: Seq<Facts>| cert(ws@, is@, fs, w),
{
    let n = ws.len();
    if n == 0 || n > MAX_WORDS {
        return false;
    }
    // The facts: a forward dataflow from the entry's, each instruction's
    // the meet of what its predecessors' edges give, over a worklist. An
    // instruction is queued again only when its facts fall, which happens
    // at most 19 times each, so `20 * n` turns suffice; the check below
    // does not trust this loop.
    let mut fs: Vec<Facts> = Vec::with_capacity(n);
    let mut i = 0;
    while i < n
        invariant
            i <= n,
            fs@.len() == i,
        decreases n - i,
    {
        fs.push(if i == 0 {
            entry_exec()
        } else {
            top()
        });
        i += 1;
    }
    let mut queued: Vec<bool> = Vec::with_capacity(n);
    let mut todo: Vec<usize> = Vec::with_capacity(n);
    let mut i = 0;
    while i < n
        invariant
            i <= n,
            queued@.len() == i,
            todo@.len() == i,
            forall|q: int| 0 <= q < i ==> #[trigger] todo@[q] < n,
        decreases n - i,
    {
        queued.push(true);
        todo.push(n - 1 - i);
        i += 1;
    }
    let mut fuel = 20 * n;
    while todo.len() > 0 && fuel > 0
        invariant
            n == ws.len() == is@.len() == fs@.len() == queued@.len(),
            n <= MAX_WORDS,
            forall|q: int| 0 <= q < n ==> wf(#[trigger] is@[q]),
            forall|q: int| 0 <= q < todo@.len() ==> #[trigger] todo@[q] < n,
        decreases fuel,
    {
        fuel -= 1;
        #[allow(clippy::unwrap_used)]
        let pc = todo.pop().unwrap();
        queued.set(pc, false);
        {
            let ins = is[pc];
            let f = fs[pc];
            if !matches!(ins, Insn::Ret | Insn::B { .. }) && pc + 1 < n {
                let g = meet(fs[pc + 1], transfer_exec(f, ins, false));
                if g != fs[pc + 1] {
                    fs.set(pc + 1, g);
                    if !queued[pc + 1] {
                        queued.set(pc + 1, true);
                        todo.push(pc + 1);
                    }
                }
            }
            if matches!(ins, Insn::B { .. } | Insn::BCond { .. } | Insn::CbX2 { .. } | Insn::CbW { .. } | Insn::CbX { .. }) {
                if let Some(t) = target_exec(pc, ins, n) {
                    let tr = transfer_exec(f, ins, true);
                    // A loop head takes `inc` false (JS2).
                    let tr = if t <= pc && !exit_exec(is, t) {
                        Facts { inc: false, ..tr }
                    } else {
                        tr
                    };
                    let g = meet(fs[t], tr);
                    if g != fs[t] {
                        fs.set(t, g);
                        if !queued[t] {
                            queued.set(t, true);
                            todo.push(t);
                        }
                    }
                }
            }
        }
    }
    if todo.len() > 0 {
        return false;
    }
    cert_local(ws, is, &fs, w)
}

/// The certificate's local conditions for facts `fs` of `is`, the code
/// `ws` decoded: `true` only when `fs` certifies `is` ([`cert`]).
pub(crate) fn cert_local(ws: &[u32], is: &Vec<Insn>, fs: &Vec<Facts>, w: u32) -> (r: bool)
    requires
        is@.len() == ws@.len(),
        forall|q: int| 0 <= q < is@.len() ==> wf(#[trigger] is@[q]) && enc(is@[q]) == ws@[q],
    ensures
        r ==> cert(ws@, is@, fs@, w),
{
    let n = ws.len();
    if n == 0 || n > MAX_WORDS || fs.len() != n {
        return false;
    }
    if !sub_exec(fs[0], entry_exec()) {
        return false;
    }
    let mut pc = 0;
    while pc < n
        invariant
            n == ws.len() == is@.len() == fs@.len(),
            n <= MAX_WORDS,
            pc <= n,
            forall|q: int| 0 <= q < n ==> wf(#[trigger] is@[q]) && enc(is@[q]) == ws@[q],
            forall|q: int| 0 <= q < pc ==> ok_insn(#[trigger] fs@[q], is@[q]),
            forall|q: int| 0 <= q < pc ==> within(#[trigger] is@[q], w),
            forall|q: int| 0 <= q < pc ==> #[trigger] succ_ok(is@, fs@, q),
        decreases n - pc,
    {
        let ins = is[pc];
        let f = fs[pc];
        if !ok_insn_exec(f, ins) || !f.le || !within_exec(ins, w) {
            return false;
        }
        if !matches!(ins, Insn::Ret | Insn::B { .. }) {
            if pc + 1 >= n || !sub_exec(fs[pc + 1], transfer_exec(f, ins, false)) {
                return false;
            }
        }
        if matches!(ins, Insn::B { .. } | Insn::BCond { .. } | Insn::CbX2 { .. } | Insn::CbW { .. } | Insn::CbX { .. }) {
            match target_exec(pc, ins, n) {
                Some(t) => {
                    if !sub_exec(fs[t], transfer_exec(f, ins, true)) {
                        return false;
                    }
                    if t <= pc && !exit_exec(is, t) && (!f.inc || fs[t].inc) {
                        return false;
                    }
                },
                None => return false,
            }
        }
        assert(succ_ok(is@, fs@, pc as int));
        pc += 1;
    }
    assert(cert(ws@, is@, fs@, w));
    true
}


/// [`cond_bits`].
fn cond_bits_exec(c: Cond) -> (r: u32)
    ensures
        r == cond_bits(c),
{
    match c {
        Cond::Eq => 0,
        Cond::Ne => 1,
        Cond::Hs => 2,
        Cond::Lo => 3,
        Cond::Hi => 8,
        Cond::Ls => 9,
    }
}

/// [`enc`], computed: the word `i` is.
// Inlined so that the encode loops fuse this match with the lowering's
// (`op::Ops::words`): one branch on the operation per word.
#[inline(always)]
pub fn enc_exec(i: Insn) -> (r: u32)
    ensures
        r == enc(i),
{
    match i {
        Insn::Bti => 0xD503245F,
        Insn::Ret => 0xD65F03C0,
        Insn::B { imm } => 0x1400_0000 | imm,
        Insn::BCond { cond, imm } => 0x5400_0000 | (imm << 5) | cond_bits_exec(cond),
        Insn::CbX2 { nz, imm } => (if nz {
            0xB500_0000u32
        } else {
            0xB400_0000u32
        }) | (imm << 5) | 2,
        Insn::CbW { r, nz, imm } => (if nz {
            0x3500_0000u32
        } else {
            0x3400_0000u32
        }) | (imm << 5) | r,
        Insn::CmpX2X1 => 0xEB01005F,
        Insn::CmpImm { n, imm } => 0x7100_001F | (imm << 10) | (n << 5),
        Insn::CmpW10W11 => 0x6B0B015F,
        Insn::LdrbSubject { t, m } => 0x3860_6800 | (m << 16) | t,
        Insn::LdrbTable { t, b } => 0x3860_6800 | (t << 16) | (b << 5) | t,
        Insn::AddX2 => 0x91000442,
        Insn::SubX2 { t } => 0xD100_0440 | t,
        Insn::Movz { t, imm } => 0x5280_0000 | (imm << 5) | t,
        Insn::MovX0X6 => 0xAA0603E0,
        Insn::MovX6X2 => 0xAA0203E6,
        Insn::StrX2 { b, k } => 0xF900_0002 | (k << 10) | (b << 5),
        Insn::LdrSlot { t, k } => 0xF940_0080 | (k << 10) | t,
        Insn::StrSlot { t, k } => 0xF900_0060 | (k << 10) | t,
        Insn::SubLen => 0xCB02002A,
        Insn::CmpX10_16 => 0xF100415F,
        Insn::LdrQ => 0x3CE26800,
        Insn::LdrQTable { d, imm } => 0x3DC0_00E0 | (imm << 10) | d,
        Insn::VSub { m } => 0x6E20_8401 | (m << 16),
        Insn::VCmhs { i, n } => 0x6E21_3C00 | (n << 5) | i,
        Insn::VCmhi { i, m } => 0x6E20_3420 | (m << 16) | i,
        Insn::VOrr => 0x4EA11C84,
        Insn::VAnd => 0x4E211C84,
        Insn::Umaxv => 0x6E30A885,
        Insn::FmovW10 => 0x1E2600AA,
        Insn::Shrn => 0x0F0C8485,
        Insn::FmovX10 => 0x9E6600AA,
        Insn::Rbit => 0xDAC0014A,
        Insn::Clz => 0xDAC0114A,
        Insn::AddX2By16 => 0x91004042,
        Insn::AddX2Lsr => 0x8B4A0842,
        Insn::CmnX6 => 0xB10004DF,
        Insn::MovX12X2 => 0xAA0203EC,
        Insn::MovX2X12 => 0xAA0C03E2,
        Insn::MovzW13 { imm } => 0x5280_000D | (imm << 5),
        Insn::SubW13 => 0x510005AD,
        Insn::StrPath { t, k } => 0xF900_0080 | (k << 10) | t,
        Insn::LdrBlk { t, k } => 0xF940_0060 | (k << 10) | t,
        Insn::StrBlk { t, k } => 0xF900_0060 | (k << 10) | t,
        Insn::FrStr { t, k } => 0xF900_00C0 | (k << 10) | t,
        Insn::FrLdr { t, k } => 0xF940_0200 | (k << 10) | t,
        Insn::AddImm { d, n, imm } => 0x9100_0000 | (imm << 10) | (n << 5) | d,
        Insn::SubImm { d, n, imm } => 0xD100_0000 | (imm << 10) | (n << 5) | d,
        Insn::SubsX13 { imm } => 0xF100_01AD | (imm << 10),
        Insn::Mov { d, s } => 0xAA00_03E0 | (s << 16) | d,
        Insn::AddReg { d, n, m } => 0x8B00_0000 | (m << 16) | (n << 5) | d,
        Insn::CmpReg { n, m } => 0xEB00_001F | (m << 16) | (n << 5),
        Insn::CbX { r, nz, imm } => (if nz {
            0xB500_0000u32
        } else {
            0xB400_0000u32
        }) | (imm << 5) | r,
        Insn::SubsW8 { imm } => 0x7100_0108 | (imm << 10),
        Insn::LdpQCls { k } => if k == 0 {
            0xAD4844B0
        } else {
            0xAD494CB2
        },
        Insn::AndX9X16 => 0x92400A09,
    }
}

/// The little-endian words of `code`.
pub open spec fn le_words(code: Seq<u8>) -> Seq<u32> {
    Seq::new(code.len() / 4, |i: int| le_word(code, i))
}

/// The `i`-th little-endian word of `code`.
pub open spec fn le_word(code: Seq<u8>, i: int) -> u32 {
    (code[4 * i] as u32) | ((code[4 * i + 1] as u32) << 8) | ((code[4 * i + 2] as u32) << 16) | ((code[4 * i + 3] as u32) << 24)
}

/// [`check`] over code as bytes (little-endian words), as the C API holds
/// it in the mapping before it becomes executable: `true` only for whole
/// words that [`check`] accepts with slot arrays of `w` slots.
pub fn check_code(code: &[u8], w: u32) -> (r: bool)
    ensures
        r ==> code@.len() % 4 == 0 && exists|is: Seq<Insn>, fs: Seq<Facts>| cert(le_words(code@), is, fs, w),
{
    if !code.len().is_multiple_of(4) || code.len() / 4 > MAX_WORDS {
        return false;
    }
    let n = code.len() / 4;
    let mut ws: Vec<u32> = Vec::with_capacity(n);
    let mut i = 0;
    while i < n
        invariant
            n == code@.len() / 4,
            code@.len() % 4 == 0,
            n <= MAX_WORDS,
            i <= n,
            ws@.len() == i,
            forall|q: int| 0 <= q < i ==> #[trigger] ws@[q] == le_word(code@, q),
        decreases n - i,
    {
        let w = (code[4 * i] as u32) | ((code[4 * i + 1] as u32) << 8) | ((code[4 * i + 2] as u32) << 16) | ((code[4 * i
            + 3] as u32) << 24);
        ws.push(w);
        i += 1;
    }
    assert(ws@ =~= le_words(code@));
    check(&ws, w)
}

/// What one try can still cost, for JS2's potential: `n` for each unit
/// from the try's start (x12, once `mov x12, x2` set it; the position
/// before that), and `3n + 2` more, which is more than a try's own
/// potential from there.
#[verifier::opaque]
pub open spec fn wt(n: int, f: Facts, m: Mach) -> int {
    n * (m.x[1] - if f.g12 {
        m.x[12]
    } else {
        m.x[2]
    }) + 3 * n + 2
}

/// How many tries' [`wt`] the tries' part counts: [`KMAX`] while x13 is
/// still to be counted (`fresh`), x13 once it is (under `k13`), and one
/// more while a try is paid for but the position not yet set back
/// (`paid`). It only falls when a fact is dropped.
#[verifier::opaque]
pub open spec fn coef(f: Facts, m: Mach) -> int {
    (if f.fresh {
        KMAX as int
    } else {
        0
    }) + (if f.k13 {
        m.x[13]
    } else {
        0
    }) + if f.paid {
        1int
    } else {
        0int
    }
}

/// The tries' part of JS2's potential: [`coef`] tries' [`wt`].
#[verifier::opaque]
pub open spec fn tries_pot(n: int, f: Facts, m: Mach) -> int {
    coef(f, m) * wt(n, f, m)
}

/// JS2's potential: what is left of a run from `m`. At a return it is
/// what the return takes; elsewhere, `n` for each unit left after the
/// position, plus the instructions left to the end of the code, plus `n`
/// more while the position has moved since the last loop head (`inc`),
/// plus the tries' part ([`tries_pot`]). Every step lowers it
/// ([`lemma_step_measure`]).
pub open spec fn pot(is: Seq<Insn>, fs: Seq<Facts>, m: Mach) -> int {
    let n = is.len() as int;
    let pc = m.pc;
    if exit(is, pc) {
        if is[pc] is Ret {
            0
        } else {
            1
        }
    } else {
        2 + n * (m.x[1] - m.x[2]) + (n - pc) + (if fs[pc].inc {
            n
        } else {
            0
        }) + tries_pot(n, fs[pc], m)
    }
}

/// `i` moves the position forward.
pub open spec fn moves2(i: Insn) -> bool {
    i is AddX2 || i is AddX2By16 || i is AddX2Lsr
}

/// `i` writes x12 or x13, or sets the position back.
pub open spec fn finds(i: Insn) -> bool {
    i is MovX12X2 || i is MovX2X12 || i is MovzW13 || i is SubW13
}

/// Only the position's moves raise `inc`, and nothing else writes x2.
#[verifier::spinoff_prover]
proof fn lemma_inc_kept(f: Facts, i: Insn, tk: bool)
    requires
        !moves2(i),
        !finds(i),
    ensures
        transfer(f, i, tk).inc == f.inc,
{
    // One form at a time: a disjunction of forms, or a `match` with a
    // catch-all arm, is too costly over `Insn`'s forms.
    if i is BCond {
        assert(t_branch(f, i, tk).inc == f.inc);
    } else if i is CbX2 {
        assert(t_branch(f, i, tk).inc == f.inc);
    } else if i is CbW {
    } else if i is CmpX2X1 {
    } else if i is CmpImm {
    } else if i is CmpW10W11 {
    } else if i is CmpX10_16 {
    } else if i is CmnX6 {
    } else if i is SubLen {
    } else if i is FmovW10 {
    } else if i is FmovX10 {
    } else if i is Rbit {
    } else if i is Clz {
    } else if i is LdrbSubject {
        lemma_regs_inc(f, i);
    } else if i is LdrbTable {
        lemma_regs_inc(f, i);
    } else if i is SubX2 {
        lemma_regs_inc(f, i);
    } else if i is Movz {
        lemma_regs_inc(f, i);
    } else if i is MovX0X6 {
    } else if i is LdrSlot {
        lemma_regs_inc(f, i);
    } else {
        assert(transfer(f, i, tk) == f);
    }
}

/// [`t_regs`] keeps `inc`.
proof fn lemma_regs_inc(f: Facts, i: Insn)
    ensures
        t_regs(f, i).inc == f.inc,
{
    match i {
        Insn::LdrbSubject { t, .. } => assert(wrote_byte(f, t).inc == f.inc),
        Insn::LdrbTable { t, .. } => assert(wrote_byte(f, t).inc == f.inc),
        Insn::SubX2 { t } => assert(t_sub(f, t).inc == f.inc),
        Insn::Movz { t, .. } => assert(t_movz(f, t).inc == f.inc),
        Insn::LdrSlot { t, .. } => assert(t_slot(f, t).inc == f.inc),
        _ => {},
    }
}

/// The entry's facts hold in the entry state.
proof fn lemma_entry_holds(m: Mach, e: Env)
    requires
        entry(m, e),
    ensures
        holds(entry_facts(), m, e),
{
    reveal(holds_t);
}

/// Only a find program's own forms change the tries' facts.
#[verifier::spinoff_prover]
proof fn lemma_find_kept(f: Facts, i: Insn, tk: bool)
    requires
        !finds(i),
    ensures
        transfer(f, i, tk).g12 == f.g12,
        transfer(f, i, tk).k13 == f.k13,
        transfer(f, i, tk).paid == f.paid,
        transfer(f, i, tk).fresh == f.fresh,
{
    match i {
        Insn::BCond { .. } => assert(t_branch(f, i, tk).g12 == f.g12 && t_branch(f, i, tk).k13 == f.k13 && t_branch(f, i, tk).paid == f.paid && t_branch(f, i, tk).fresh == f.fresh),
        Insn::CbX2 { .. } => assert(t_branch(f, i, tk).g12 == f.g12 && t_branch(f, i, tk).k13 == f.k13 && t_branch(f, i, tk).paid == f.paid && t_branch(f, i, tk).fresh == f.fresh),
        Insn::CmpX2X1 | Insn::CmpImm { .. } | Insn::CmpW10W11 | Insn::CmpX10_16 | Insn::CmnX6 => assert(t_cmp(f, i).g12 == f.g12 && t_cmp(f, i).k13 == f.k13 && t_cmp(f, i).paid == f.paid && t_cmp(f, i).fresh == f.fresh),
        Insn::AddX2 | Insn::AddX2By16 | Insn::AddX2Lsr => assert(t_x2(f, i).g12 == f.g12 && t_x2(f, i).k13 == f.k13 && t_x2(f, i).paid == f.paid && t_x2(f, i).fresh == f.fresh),
        Insn::SubLen | Insn::FmovW10 | Insn::FmovX10 | Insn::Rbit | Insn::Clz => assert(t_x10(f, i).g12 == f.g12 && t_x10(f, i).k13 == f.k13 && t_x10(f, i).paid == f.paid && t_x10(f, i).fresh == f.fresh),
        Insn::LdrbSubject { t, .. } => assert(wrote_byte(f, t).g12 == f.g12 && wrote_byte(f, t).k13 == f.k13 && wrote_byte(f, t).paid == f.paid && wrote_byte(f, t).fresh == f.fresh),
        Insn::LdrbTable { t, .. } => assert(wrote_byte(f, t).g12 == f.g12 && wrote_byte(f, t).k13 == f.k13 && wrote_byte(f, t).paid == f.paid && wrote_byte(f, t).fresh == f.fresh),
        Insn::SubX2 { t } => assert(t_sub(f, t).g12 == f.g12 && t_sub(f, t).k13 == f.k13 && t_sub(f, t).paid == f.paid && t_sub(f, t).fresh == f.fresh),
        Insn::Movz { t, .. } => assert(t_movz(f, t).g12 == f.g12 && t_movz(f, t).k13 == f.k13 && t_movz(f, t).paid == f.paid && t_movz(f, t).fresh == f.fresh),
        Insn::LdrSlot { t, .. } => assert(t_slot(f, t).g12 == f.g12 && t_slot(f, t).k13 == f.k13 && t_slot(f, t).paid == f.paid && t_slot(f, t).fresh == f.fresh),
        _ => {},
    }
}

/// Nothing but the position's moves and `mov x2, x12` writes x2, and
/// nothing but a find program's forms writes x12 and x13.
proof fn lemma_x2_kept(i: Insn, m: Mach, v: int)
    requires
        wf(i),
        m.x.len() == 32,
    ensures
        step(m, i, v) matches Some(n) ==> n.x.len() == 32 && (!moves2(i) && !(i is MovX2X12) ==> n.x[2] == m.x[2]) && (
        !finds(i) ==> n.x[12] == m.x[12] && n.x[13] == m.x[13]),
{
}

/// `a * b <= c * d` for `0 <= a <= c` and `0 <= b <= d`.
proof fn lemma_mul_le(a: int, b: int, c: int, d: int)
    requires
        0 <= a <= c,
        0 <= b <= d,
    ensures
        a * b <= c * d,
{
    assert(a * b <= c * d) by (nonlinear_arith)
        requires
            0 <= a <= c,
            0 <= b <= d,
    ;
}

/// The tries' part is at least 0 where the facts hold and the position is
/// within the subject.
proof fn lemma_tries_pot_pos(n: int, f: Facts, m: Mach, e: Env)
    requires
        n >= 0,
        inv(m, e),
        holds(f, m, e),
        m.x[2] <= m.x[1],
    ensures
        wt(n, f, m) >= 3 * n + 2,
        coef(f, m) >= 0,
        tries_pot(n, f, m) >= 0,
{
    reveal(wt);
    reveal(coef);
    reveal(holds_t);
    reveal(tries_pot);
    let base = if f.g12 {
        m.x[12]
    } else {
        m.x[2]
    };
    assert(0 <= m.x[13]);
    lemma_mul_le(0, 0, n, m.x[1] - base);
    lemma_mul_le(0, 0, coef(f, m), wt(n, f, m));
}

/// `tries_pot` with a smaller [`coef`] and [`wt`] is smaller.
proof fn lemma_tries_pot_le(n: int, g: Facts, a: Mach, f: Facts, b: Mach)
    requires
        0 <= coef(g, a) <= coef(f, b),
        0 <= wt(n, g, a) <= wt(n, f, b),
    ensures
        tries_pot(n, g, a) <= tries_pot(n, f, b),
{
    reveal(tries_pot);
    lemma_mul_le(coef(g, a), wt(n, g, a), coef(f, b), wt(n, f, b));
}

/// Fewer facts at a successor do not raise the tries' part.
proof fn lemma_tries_pot_sub(n: int, g: Facts, t: Facts, m: Mach, e: Env)
    requires
        n >= 0,
        sub(g, t),
        inv(m, e),
        holds(t, m, e),
        m.x[2] <= m.x[1],
    ensures
        tries_pot(n, g, m) <= tries_pot(n, t, m),
{
    reveal(wt);
    reveal(coef);
    reveal(holds_t);
    lemma_sub_holds(g, t, m, e);
    lemma_tries_pot_pos(n, g, m, e);
    let bg = if g.g12 {
        m.x[12]
    } else {
        m.x[2]
    };
    let bt = if t.g12 {
        m.x[12]
    } else {
        m.x[2]
    };
    assert(bg >= bt);
    lemma_mul_le(n, m.x[1] - bg, n, m.x[1] - bt);
    assert(0 <= m.x[13]);
    lemma_tries_pot_le(n, g, m, t, m);
}

/// One step of an instruction but `mov x2, x12` does not raise the tries'
/// part: the facts it leaves after it against those before.
proof fn lemma_tries_pot_step(n: int, f: Facts, i: Insn, m: Mach, e: Env, v: int)
    requires
        n >= 0,
        sound_pre(f, i, m, e),
        !(i is MovX2X12),
        m.x[2] <= m.x[1],
        step(m, i, v) is Some,
    ensures
        ({
            let nx = step(m, i, v)->0;
            let t = transfer(f, i, is_cond(i) && taken(m, i));
            tries_pot(n, t, nx) <= tries_pot(n, f, m)
        }),
{
    if finds(i) {
        lemma_tries_pot_find(n, f, i, m, e, v);
    } else {
        lemma_tries_pot_nofind(n, f, i, m, e, v);
    }
}

/// [`lemma_tries_pot_step`] for an instruction that is not a find
/// program's own.
#[verifier::spinoff_prover]
proof fn lemma_tries_pot_nofind(n: int, f: Facts, i: Insn, m: Mach, e: Env, v: int)
    requires
        n >= 0,
        sound_pre(f, i, m, e),
        !(i is MovX2X12),
        !finds(i),
        m.x[2] <= m.x[1],
        step(m, i, v) is Some,
    ensures
        ({
            let nx = step(m, i, v)->0;
            let t = transfer(f, i, is_cond(i) && taken(m, i));
            tries_pot(n, t, nx) <= tries_pot(n, f, m)
        }),
{
    assert(!bt_form(i));
    reveal(wt);
    reveal(coef);
    reveal(holds_t);
    let nx = step(m, i, v)->0;
    let tk = is_cond(i) && taken(m, i);
    let t = transfer(f, i, tk);
    lemma_step_sound(f, i, m, e, v);
    lemma_x2_kept(i, m, v);
    lemma_tries_pot_pos(n, f, m, e);
    assert(nx.x[1] == m.x[1]);
    assert(0 <= m.x[13] && 0 <= nx.x[13]);
    let bt = if t.g12 {
        nx.x[12]
    } else {
        nx.x[2]
    };
    let bf = if f.g12 {
        m.x[12]
    } else {
        m.x[2]
    };
    lemma_find_kept(f, i, tk);
    if moves2(i) {
        assert(nx.x[2] >= m.x[2]);
    } else {
        assert(nx.x[2] == m.x[2]);
    }
    assert(coef(t, nx) == coef(f, m));
    assert(bt >= bf);
    lemma_mul_le(n, m.x[1] - bt, n, m.x[1] - bf);
    lemma_tries_pot_le(n, t, nx, f, m);
}

/// [`lemma_tries_pot_step`] for a find program's own forms.
proof fn lemma_tries_pot_find(n: int, f: Facts, i: Insn, m: Mach, e: Env, v: int)
    requires
        n >= 0,
        sound_pre(f, i, m, e),
        !(i is MovX2X12),
        finds(i),
        m.x[2] <= m.x[1],
        step(m, i, v) is Some,
    ensures
        ({
            let nx = step(m, i, v)->0;
            let t = transfer(f, i, is_cond(i) && taken(m, i));
            tries_pot(n, t, nx) <= tries_pot(n, f, m)
        }),
{
    if i is MovX12X2 {
        lemma_tries_pot_x12(n, f, i, m, e, v);
    } else if i is MovzW13 {
        lemma_tries_pot_w13(n, f, i, m, e, v);
    } else {
        lemma_tries_pot_sub13(n, f, i, m, e, v);
    }
}

/// [`lemma_tries_pot_find`] for `mov x12, x2`.
#[verifier::spinoff_prover]
proof fn lemma_tries_pot_x12(n: int, f: Facts, i: Insn, m: Mach, e: Env, v: int)
    requires
        n >= 0,
        sound_pre(f, i, m, e),
        !(i is MovX2X12),
        i is MovX12X2,
        m.x[2] <= m.x[1],
        step(m, i, v) is Some,
    ensures
        ({
            let nx = step(m, i, v)->0;
            let t = transfer(f, i, is_cond(i) && taken(m, i));
            tries_pot(n, t, nx) <= tries_pot(n, f, m)
        }),
{
    assert(!bt_form(i));
    reveal(wt);
    reveal(coef);
    reveal(holds_t);
    let nx = step(m, i, v)->0;
    let tk = is_cond(i) && taken(m, i);
    let t = transfer(f, i, tk);
    lemma_step_sound(f, i, m, e, v);
    lemma_x2_kept(i, m, v);
    lemma_tries_pot_pos(n, f, m, e);
    assert(nx.x[1] == m.x[1]);
    assert(0 <= m.x[13] && 0 <= nx.x[13]);
    let bt = if t.g12 {
        nx.x[12]
    } else {
        nx.x[2]
    };
    let bf = if f.g12 {
        m.x[12]
    } else {
        m.x[2]
    };
    assert(nx.x[12] == m.x[2] && nx.x[2] == m.x[2] && nx.x[13] == m.x[13]);
    assert(coef(t, nx) == coef(f, m));
    assert(bt >= bf);
    lemma_mul_le(n, m.x[1] - bt, n, m.x[1] - bf);
    lemma_tries_pot_le(n, t, nx, f, m);
}

/// [`lemma_tries_pot_find`] for `movz w13, #imm`.
#[verifier::spinoff_prover]
proof fn lemma_tries_pot_w13(n: int, f: Facts, i: Insn, m: Mach, e: Env, v: int)
    requires
        n >= 0,
        sound_pre(f, i, m, e),
        !(i is MovX2X12),
        i is MovzW13,
        m.x[2] <= m.x[1],
        step(m, i, v) is Some,
    ensures
        ({
            let nx = step(m, i, v)->0;
            let t = transfer(f, i, is_cond(i) && taken(m, i));
            tries_pot(n, t, nx) <= tries_pot(n, f, m)
        }),
{
    assert(!bt_form(i));
    reveal(wt);
    reveal(coef);
    reveal(holds_t);
    let nx = step(m, i, v)->0;
    let tk = is_cond(i) && taken(m, i);
    let t = transfer(f, i, tk);
    lemma_step_sound(f, i, m, e, v);
    lemma_x2_kept(i, m, v);
    lemma_tries_pot_pos(n, f, m, e);
    assert(nx.x[1] == m.x[1]);
    assert(0 <= m.x[13] && 0 <= nx.x[13]);
    let bt = if t.g12 {
        nx.x[12]
    } else {
        nx.x[2]
    };
    let bf = if f.g12 {
        m.x[12]
    } else {
        m.x[2]
    };
    if let Insn::MovzW13 { imm } = i {
        assert(f.fresh && imm <= KMAX);
        assert(nx.x[2] == m.x[2] && nx.x[12] == m.x[12] && nx.x[13] == imm);
        assert(coef(t, nx) <= coef(f, m));
    }
    assert(bt >= bf);
    lemma_mul_le(n, m.x[1] - bt, n, m.x[1] - bf);
    lemma_tries_pot_le(n, t, nx, f, m);
}

/// [`lemma_tries_pot_find`] for `sub w13, w13, #1`.
#[verifier::spinoff_prover]
proof fn lemma_tries_pot_sub13(n: int, f: Facts, i: Insn, m: Mach, e: Env, v: int)
    requires
        n >= 0,
        sound_pre(f, i, m, e),
        !(i is MovX2X12),
        i is SubW13,
        m.x[2] <= m.x[1],
        step(m, i, v) is Some,
    ensures
        ({
            let nx = step(m, i, v)->0;
            let t = transfer(f, i, is_cond(i) && taken(m, i));
            tries_pot(n, t, nx) <= tries_pot(n, f, m)
        }),
{
    assert(!bt_form(i));
    reveal(wt);
    reveal(coef);
    reveal(holds_t);
    let nx = step(m, i, v)->0;
    let tk = is_cond(i) && taken(m, i);
    let t = transfer(f, i, tk);
    lemma_step_sound(f, i, m, e, v);
    lemma_x2_kept(i, m, v);
    lemma_tries_pot_pos(n, f, m, e);
    assert(nx.x[1] == m.x[1]);
    assert(0 <= m.x[13] && 0 <= nx.x[13]);
    let bt = if t.g12 {
        nx.x[12]
    } else {
        nx.x[2]
    };
    let bf = if f.g12 {
        m.x[12]
    } else {
        m.x[2]
    };
    assert(f.k13 && f.nz13 && 0 < m.x[13] <= KMAX);
    assert(w32(m.x[13]) == m.x[13]);
    assert(nx.x[13] == m.x[13] - 1);
    assert(nx.x[2] == m.x[2] && nx.x[12] == m.x[12]);
    assert(coef(t, nx) <= coef(f, m));
    assert(bt >= bf);
    lemma_mul_le(n, m.x[1] - bt, n, m.x[1] - bf);
    lemma_tries_pot_le(n, t, nx, f, m);
}

/// Setting the position back to the try's start spends the paid try's
/// [`wt`], which is `n` for each unit from there and `3n + 2` more.
proof fn lemma_tries_pot_back(n: int, f: Facts, t: Facts, m: Mach, nx: Mach)
    requires
        f.g12 && f.paid,
        t.g12 && !t.paid && t.k13 == f.k13 && t.fresh == f.fresh,
        nx.x[1] == m.x[1] && nx.x[12] == m.x[12] && nx.x[13] == m.x[13],
    ensures
        tries_pot(n, t, nx) + n * (m.x[1] - m.x[12]) + 3 * n + 2 == tries_pot(n, f, m),
{
    reveal(wt);
    reveal(coef);
    reveal(tries_pot);
    let w = wt(n, f, m);
    assert(wt(n, t, nx) == w);
    assert(coef(t, nx) + 1 == coef(f, m));
    assert(coef(t, nx) * w + w == coef(f, m) * w) by (nonlinear_arith)
        requires
            coef(t, nx) + 1 == coef(f, m),
    ;
}

/// The tries' part at the entry: at most [`KMAX`] tries from the start.
proof fn lemma_tries_pot_entry(n: int, f: Facts, m: Mach, u: int)
    requires
        !f.k13 && !f.g12 && !f.paid,
        u == m.x[1] - m.x[2],
        n >= 0,
        u >= 0,
    ensures
        tries_pot(n, f, m) <= 15 * (n * u + 3 * n + 2),
{
    reveal(wt);
    reveal(coef);
    reveal(tries_pot);
    assert(n * u >= 0) by (nonlinear_arith)
        requires
            n >= 0,
            u >= 0,
    ;
    assert(wt(n, f, m) == n * u + 3 * n + 2);
    lemma_mul_le(coef(f, m), wt(n, f, m), 15, n * u + 3 * n + 2);
}

/// The tries' part across one step, at the successor's facts `g` (no more
/// than the step's): it does not rise, and `mov x2, x12` spends the paid
/// try's `n` for each unit from the try's start and `3n + 2` more.
#[verifier::spinoff_prover]
proof fn lemma_tries_succ(n: int, f: Facts, g: Facts, i: Insn, m: Mach, e: Env, v: int)
    requires
        n >= 0,
        sound_pre(f, i, m, e),
        m.x[2] <= m.x[1],
        step(m, i, v) is Some,
        sub(g, transfer(f, i, is_cond(i) && taken(m, i))),
        g.le,
    ensures
        ({
            let nx = step(m, i, v)->0;
            &&& tries_pot(n, f, m) >= 0
            &&& tries_pot(n, g, nx) >= 0
            &&& i is MovX2X12 ==> tries_pot(n, g, nx) + n * (m.x[1] - m.x[12]) + 3 * n + 2 <= tries_pot(n, f, m)
            &&& !(i is MovX2X12) ==> tries_pot(n, g, nx) <= tries_pot(n, f, m)
        }),
{
    let nx = step(m, i, v)->0;
    let tk = is_cond(i) && taken(m, i);
    let t = transfer(f, i, tk);
    lemma_step_sound(f, i, m, e, v);
    lemma_sub_holds(g, t, nx, e);
    lemma_tries_pot_pos(n, f, m, e);
    lemma_tries_pot_pos(n, g, nx, e);
    lemma_tries_pot_sub(n, g, t, nx, e);
    if i is MovX2X12 {
        assert(f.g12 && f.paid);
        assert(nx.x[12] == m.x[12] && nx.x[13] == m.x[13] && nx.x[1] == m.x[1]);
        assert(!t.paid && t.g12 && t.k13 == f.k13 && t.fresh == f.fresh);
        lemma_tries_pot_back(n, f, t, m, nx);
    } else {
        lemma_tries_pot_step(n, f, i, m, e, v);
    }
}

/// `n` per unit left falls by `n` for each unit of `d` the position moved.
proof fn lemma_units_fall(n: int, len: int, a: int, b: int, d: int)
    requires
        n >= 0,
        b >= a + d,
        d >= 0,
    ensures
        n * (len - b) <= n * (len - a) - n * d,
{
    assert(n * (len - b) <= n * (len - a) - n * d) by (nonlinear_arith)
        requires
            n >= 0,
            b >= a + d,
            d >= 0,
    ;
}

/// One step of a certified program from a state that holds its facts
/// lowers the potential.
#[verifier::spinoff_prover]
proof fn lemma_step_measure(ws: Seq<u32>, is: Seq<Insn>, fs: Seq<Facts>, e: Env, m: Mach, v: int)
    requires
        cert(ws, is, fs, e.slots),
        0 <= m.pc < is.len(),
        inv(m, e),
        holds(fs[m.pc], m, e),
    ensures
        pot(is, fs, m) >= 0,
        step(m, is[m.pc], v) matches Some(nx) ==> pot(is, fs, nx) < pot(is, fs, m),
{
    let n = is.len() as int;
    let pc = m.pc;
    let i = is[pc];
    let f = fs[pc];
    assert(wf(i) && ok_insn(f, i));
    assert(succ_ok(is, fs, pc));
    assert(f.le);
    lemma_mul_le(0, 0, n, m.x[1] - m.x[2]);
    lemma_step_sound(f, i, m, e, v);
    if step(m, i, v) is None {
        lemma_tries_pot_pos(n, f, m, e);
    }
    if let Some(nx) = step(m, i, v) {
        let q = nx.pc;
        let tk = is_cond(i) && taken(m, i);
        let t = transfer(f, i, tk);
        lemma_sub_holds(fs[q], t, nx, e);
        assert(succ_ok(is, fs, q) || q >= n);
        assert(0 <= q < n);
        assert(succ_ok(is, fs, q));
        assert(fs[q].le);
        lemma_mul_le(0, 0, n, nx.x[1] - nx.x[2]);
        lemma_tries_pot_pos(n, f, m, e);
        if !exit(is, pc) && !exit(is, q) {
            lemma_measure_go(ws, is, fs, e, m, v);
        }
    }
}

/// [`lemma_step_measure`] for a step that neither starts nor ends at a
/// return, by how it moves the position.
proof fn lemma_measure_go(ws: Seq<u32>, is: Seq<Insn>, fs: Seq<Facts>, e: Env, m: Mach, v: int)
    requires
        cert(ws, is, fs, e.slots),
        0 <= m.pc < is.len(),
        inv(m, e),
        holds(fs[m.pc], m, e),
        !exit(is, m.pc),
        step(m, is[m.pc], v) matches Some(nx) && 0 <= nx.pc < is.len() && !exit(is, nx.pc),
    ensures
        step(m, is[m.pc], v) matches Some(nx) ==> pot(is, fs, nx) < pot(is, fs, m),
{
    if is[m.pc] is MovX2X12 {
        lemma_measure_back(ws, is, fs, e, m, v);
    } else if moves2(is[m.pc]) {
        lemma_measure_move(ws, is, fs, e, m, v);
    } else {
        lemma_measure_still(ws, is, fs, e, m, v);
    }
}

/// [`lemma_measure_go`] for `mov x2, x12`.
#[verifier::spinoff_prover]
proof fn lemma_measure_back(ws: Seq<u32>, is: Seq<Insn>, fs: Seq<Facts>, e: Env, m: Mach, v: int)
    requires
        cert(ws, is, fs, e.slots),
        0 <= m.pc < is.len(),
        inv(m, e),
        holds(fs[m.pc], m, e),
        !exit(is, m.pc),
        step(m, is[m.pc], v) matches Some(nx) && 0 <= nx.pc < is.len() && !exit(is, nx.pc),
        is[m.pc] is MovX2X12,
    ensures
        step(m, is[m.pc], v) matches Some(nx) ==> pot(is, fs, nx) < pot(is, fs, m),
{
    let n = is.len() as int;
    let pc = m.pc;
    let i = is[pc];
    let f = fs[pc];
    assert(wf(i) && ok_insn(f, i));
    assert(!bt_form(i));
    assert(succ_ok(is, fs, pc));
    assert(f.le);
    lemma_mul_le(0, 0, n, m.x[1] - m.x[2]);
    lemma_step_sound(f, i, m, e, v);
    if step(m, i, v) is None {
        lemma_tries_pot_pos(n, f, m, e);
    }
    if let Some(nx) = step(m, i, v) {
        let q = nx.pc;
        let tk = is_cond(i) && taken(m, i);
        let t = transfer(f, i, tk);
        assert(q == next_pc(m, i)->0);
        if i is B {
            assert(q == target(pc, i));
            assert(t == transfer(f, i, true));
        } else if is_cond(i) && taken(m, i) {
            assert(q == target(pc, i));
        } else {
            assert(!(i is Ret));
            assert(q == pc + 1);
        }
        lemma_sub_holds(fs[q], t, nx, e);
        assert(succ_ok(is, fs, q) || q >= n);
        assert(0 <= q < n);
        assert(succ_ok(is, fs, q));
        assert(fs[q].le);
        lemma_mul_le(0, 0, n, nx.x[1] - nx.x[2]);
        lemma_tries_succ(n, f, fs[q], i, m, e, v);
        lemma_x2_kept(i, m, v);
        // The position goes back to the try's start: the paid try's
        // `wt` covers what the units from there add.
        assert(q == pc + 1);
        assert(f.g12 && f.paid);
        assert(nx.x[2] == m.x[12] && nx.x[12] == m.x[12] && nx.x[13] == m.x[13] && nx.x[1] == m.x[1]);
        assert(!t.inc);
        assert(!fs[q].inc);
    }
}

/// [`lemma_measure_go`] for a move of the position forward.
#[verifier::spinoff_prover]
proof fn lemma_measure_move(ws: Seq<u32>, is: Seq<Insn>, fs: Seq<Facts>, e: Env, m: Mach, v: int)
    requires
        cert(ws, is, fs, e.slots),
        0 <= m.pc < is.len(),
        inv(m, e),
        holds(fs[m.pc], m, e),
        !exit(is, m.pc),
        step(m, is[m.pc], v) matches Some(nx) && 0 <= nx.pc < is.len() && !exit(is, nx.pc),
        !(is[m.pc] is MovX2X12) && moves2(is[m.pc]),
    ensures
        step(m, is[m.pc], v) matches Some(nx) ==> pot(is, fs, nx) < pot(is, fs, m),
{
    let n = is.len() as int;
    let pc = m.pc;
    let i = is[pc];
    let f = fs[pc];
    assert(wf(i) && ok_insn(f, i));
    assert(!bt_form(i));
    assert(succ_ok(is, fs, pc));
    assert(f.le);
    lemma_mul_le(0, 0, n, m.x[1] - m.x[2]);
    lemma_step_sound(f, i, m, e, v);
    if step(m, i, v) is None {
        lemma_tries_pot_pos(n, f, m, e);
    }
    if let Some(nx) = step(m, i, v) {
        let q = nx.pc;
        let tk = is_cond(i) && taken(m, i);
        let t = transfer(f, i, tk);
        assert(q == next_pc(m, i)->0);
        if i is B {
            assert(q == target(pc, i));
            assert(t == transfer(f, i, true));
        } else if is_cond(i) && taken(m, i) {
            assert(q == target(pc, i));
        } else {
            assert(!(i is Ret));
            assert(q == pc + 1);
        }
        lemma_sub_holds(fs[q], t, nx, e);
        assert(succ_ok(is, fs, q) || q >= n);
        assert(0 <= q < n);
        assert(succ_ok(is, fs, q));
        assert(fs[q].le);
        lemma_mul_le(0, 0, n, nx.x[1] - nx.x[2]);
        lemma_tries_succ(n, f, fs[q], i, m, e, v);
        lemma_x2_kept(i, m, v);
        assert(q == pc + 1);
        assert(nx.x[2] >= m.x[2]);
        if i is AddX2 || i is AddX2By16 {
            assert(nx.x[2] >= m.x[2] + 1);
            lemma_units_fall(n, m.x[1], m.x[2], nx.x[2], 1);
        } else {
            assert(fs[q].inc ==> f.inc);
            lemma_units_fall(n, m.x[1], m.x[2], nx.x[2], 0);
        }
    }
}

/// [`lemma_measure_go`] for a step that does not move the position.
#[verifier::spinoff_prover]
proof fn lemma_measure_still(ws: Seq<u32>, is: Seq<Insn>, fs: Seq<Facts>, e: Env, m: Mach, v: int)
    requires
        cert(ws, is, fs, e.slots),
        0 <= m.pc < is.len(),
        inv(m, e),
        holds(fs[m.pc], m, e),
        !exit(is, m.pc),
        step(m, is[m.pc], v) matches Some(nx) && 0 <= nx.pc < is.len() && !exit(is, nx.pc),
        !(is[m.pc] is MovX2X12) && !moves2(is[m.pc]),
    ensures
        step(m, is[m.pc], v) matches Some(nx) ==> pot(is, fs, nx) < pot(is, fs, m),
{
    let n = is.len() as int;
    let pc = m.pc;
    let i = is[pc];
    let f = fs[pc];
    assert(wf(i) && ok_insn(f, i));
    assert(!bt_form(i));
    assert(succ_ok(is, fs, pc));
    assert(f.le);
    lemma_mul_le(0, 0, n, m.x[1] - m.x[2]);
    lemma_step_sound(f, i, m, e, v);
    if step(m, i, v) is None {
        lemma_tries_pot_pos(n, f, m, e);
    }
    if let Some(nx) = step(m, i, v) {
        let q = nx.pc;
        let tk = is_cond(i) && taken(m, i);
        let t = transfer(f, i, tk);
        assert(q == next_pc(m, i)->0);
        if i is B {
            assert(q == target(pc, i));
            assert(t == transfer(f, i, true));
        } else if is_cond(i) && taken(m, i) {
            assert(q == target(pc, i));
        } else {
            assert(!(i is Ret));
            assert(q == pc + 1);
        }
        lemma_sub_holds(fs[q], t, nx, e);
        assert(succ_ok(is, fs, q) || q >= n);
        assert(0 <= q < n);
        assert(succ_ok(is, fs, q));
        assert(fs[q].le);
        lemma_mul_le(0, 0, n, nx.x[1] - nx.x[2]);
        lemma_tries_succ(n, f, fs[q], i, m, e, v);
        lemma_x2_kept(i, m, v);
        if finds(i) {
            assert(t.inc == f.inc);
        } else {
            lemma_inc_kept(f, i, tk);
        }
        assert(nx.x[2] == m.x[2] && nx.x[1] == m.x[1]);
        if q <= pc {
            assert(i is B || is_cond(i));
            assert(q == target(pc, i));
            assert(f.inc && !fs[q].inc);
        } else {
            assert(fs[q].inc ==> f.inc);
        }
    }
}

/// JS2: a certified program's run from the entry state returns within
/// `(KMAX + 1) * (n * (len - start) + 3n + 2)` steps, `n` the code's
/// words: after `k` steps the potential has fallen by `k`.
pub proof fn lemma_cert_steps(ws: Seq<u32>, is: Seq<Insn>, fs: Seq<Facts>, e: Env, m0: Mach, vs: Seq<int>, k: nat)
    requires
        cert(ws, is, fs, e.slots),
        entry(m0, e),
    ensures
        run(is, m0, vs, k) matches Some(m) ==> pot(is, fs, m) + k <= pot(is, fs, m0),
        pot(is, fs, m0) <= (KMAX + 1) * (is.len() * (e.len - m0.x[2]) + 3 * is.len() + 2),
        run(is, m0, vs, k) is Some ==> k <= (KMAX + 1) * (is.len() * (e.len - m0.x[2]) + 3 * is.len() + 2),
    decreases k,
{
    lemma_entry_holds(m0, e);
    lemma_sub_holds(fs[0], entry_facts(), m0, e);
    lemma_step_measure(ws, is, fs, e, m0, 0);
    let n = is.len() as int;
    let u = e.len - m0.x[2];
    assert(!fs[0].k13 && !fs[0].g12 && !fs[0].paid && !fs[0].inc);
    lemma_tries_pot_entry(n, fs[0], m0, u);
    assert(n * u >= 0) by (nonlinear_arith)
        requires
            n >= 0,
            u >= 0,
    ;
    assert(pot(is, fs, m0) <= (KMAX + 1) * (n * u + 3 * n + 2)) by (nonlinear_arith)
        requires
            pot(is, fs, m0) <= 2 + n * u + n + 15 * (n * u + 3 * n + 2),
            KMAX == 15,
            n >= 0,
    {
    }
    if k > 0 {
        lemma_cert_steps(ws, is, fs, e, m0, vs, (k - 1) as nat);
        lemma_cert_safe(ws, is, fs, e, m0, vs, (k - 1) as nat);
        if let Some(p) = run(is, m0, vs, (k - 1) as nat) {
            lemma_step_measure(ws, is, fs, e, p, vs[(k - 1) as int]);
            if let Some(nx) = step(p, is[p.pc], vs[(k - 1) as int]) {
                lemma_cert_safe(ws, is, fs, e, m0, vs, k);
                lemma_step_measure(ws, is, fs, e, nx, 0);
            }
        }
    } else {
        lemma_cert_safe(ws, is, fs, e, m0, vs, 0);
    }
}
} // verus!

/// For tests: the first instruction [`check`] refuses `ws` at, and why,
/// by the same dataflow.
#[cfg(test)]
pub(crate) fn refused_at(ws: &[u32]) -> Option<(usize, &'static str)> {
    let is: Vec<Insn> = ws.iter().map(|&w| decode(w)).collect::<Option<_>>()?;
    let n = is.len();
    let mut fs: Vec<Facts> = (0..n)
        .map(|i| if i == 0 { entry_exec() } else { top() })
        .collect();
    let mut todo: Vec<usize> = (0..n).rev().collect();
    let mut queued = vec![true; n];
    while let Some(pc) = todo.pop() {
        queued[pc] = false;
        let (ins, f) = (is[pc], fs[pc]);
        let mut go = |t: usize, tr: Facts, fs: &mut Vec<Facts>, todo: &mut Vec<usize>| {
            let g = meet(fs[t], tr);
            if g != fs[t] {
                fs[t] = g;
                if !queued[t] {
                    queued[t] = true;
                    todo.push(t);
                }
            }
        };
        if !matches!(ins, Insn::Ret | Insn::B { .. }) && pc + 1 < n {
            go(pc + 1, transfer_exec(f, ins, false), &mut fs, &mut todo);
        }
        if matches!(
            ins,
            Insn::B { .. }
                | Insn::BCond { .. }
                | Insn::CbX2 { .. }
                | Insn::CbW { .. }
                | Insn::CbX { .. }
        ) {
            if let Some(t) = target_exec(pc, ins, n) {
                let tr = transfer_exec(f, ins, true);
                let tr = if t <= pc && !exit_exec(&is, t) {
                    Facts { inc: false, ..tr }
                } else {
                    tr
                };
                go(t, tr, &mut fs, &mut todo);
            }
        }
    }
    for pc in 0..n {
        let (ins, f) = (is[pc], fs[pc]);
        if !ok_insn_exec(f, ins) {
            return Some((pc, "ok_insn"));
        }
        if !f.le {
            return Some((pc, "le"));
        }
        if !matches!(ins, Insn::Ret | Insn::B { .. }) {
            let t = transfer_exec(f, ins, false);
            if pc + 1 >= n || !sub_exec(fs[pc + 1], t) {
                return Some((pc, "fall-through"));
            }
        }
        if matches!(
            ins,
            Insn::B { .. }
                | Insn::BCond { .. }
                | Insn::CbX2 { .. }
                | Insn::CbW { .. }
                | Insn::CbX { .. }
        ) {
            let Some(t) = target_exec(pc, ins, n) else {
                return Some((pc, "target"));
            };
            let tr = transfer_exec(f, ins, true);
            if !sub_exec(fs[t], tr) {
                return Some((pc, "branch facts"));
            }
            if t <= pc && !exit_exec(&is, t) && (!f.inc || fs[t].inc) {
                return Some((pc, "back-edge"));
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    const BTI: u32 = 0xD503_245F;
    const RET: u32 = 0xD65F_03C0;
    const CMP_AT_LEN: u32 = 0xEB01_005F;
    const ADD: u32 = 0x9100_0442;
    const MOV_X0_X6: u32 = 0xAA06_03E0;
    const MOV_X6_X2: u32 = 0xAA02_03E6;

    /// The words reachable from the entry.
    fn reachable(w: &[u32]) -> Vec<bool> {
        let mut live = vec![false; w.len()];
        let mut todo = vec![0usize];
        while let Some(at) = todo.pop() {
            if at >= w.len() || live[at] {
                continue;
            }
            live[at] = true;
            let i = decode(w[at]).unwrap();
            let off = |imm: u32, bits: u32| -> i64 {
                let full = 1i64 << bits;
                if i64::from(imm) >= full / 2 {
                    i64::from(imm) - full
                } else {
                    i64::from(imm)
                }
            };
            let to = match i {
                Insn::B { imm } => Some(off(imm, 26)),
                Insn::BCond { imm, .. }
                | Insn::CbX2 { imm, .. }
                | Insn::CbW { imm, .. }
                | Insn::CbX { imm, .. } => Some(off(imm, 19)),
                _ => None,
            };
            if let Some(o) = to {
                todo.push((at as i64 + o) as usize);
            }
            if !matches!(i, Insn::B { .. } | Insn::Ret) {
                todo.push(at + 1);
            }
        }
        live
    }

    fn b(from: usize, to: usize) -> u32 {
        0x1400_0000 | ((to as i64 - from as i64) as u32 & 0x03FF_FFFF)
    }

    fn b_cond(c: u32, from: usize, to: usize) -> u32 {
        0x5400_0000 | (((to as i64 - from as i64) as u32 & 0x7_FFFF) << 5) | c
    }

    fn cb_x2(nz: bool, from: usize, to: usize) -> u32 {
        (if nz { 0xB500_0002 } else { 0xB400_0002 })
            | (((to as i64 - from as i64) as u32 & 0x7_FFFF) << 5)
    }

    fn ldrb(t: u32, n: u32, m: u32) -> u32 {
        0x3860_6800 | m << 16 | n << 5 | t
    }

    fn cmp_imm(n: u32, imm: u32) -> u32 {
        0x7100_001F | imm << 10 | n << 5
    }

    /// One block as the encoder lays it out: entry, return, and a state
    /// with a run on class 1, a record, a `^`-line look on its edge, and
    /// the end record.
    fn program() -> Vec<u32> {
        let mut w = vec![BTI, 0, MOV_X0_X6, RET];
        let head = w.len(); // 4
        w.push(CMP_AT_LEN); // 4
        w.push(0); // 5: b.hs end
        w.push(ldrb(9, 0, 2)); // 6
        w.push(ldrb(9, 5, 9)); // 7
        w.push(cmp_imm(9, 1)); // 8
        w.push(0); // 9: b.ne step
        w.push(ADD); // 10
        w.push(b(11, head)); // 11
        let step = w.len(); // 12
        w.push(0xF900_0062); // str x2, [x3, #0]
        w.push(0xF940_008B | 1 << 10); // ldr x11, [x4, #8]
        w.push(0xF900_006B | 1 << 10); // str x11, [x3, #8]
        w.push(MOV_X6_X2);
        // the edge: ^ looks (cbz x2 ok; sub x10; ldrb w10,[x0,x10]; cmp w10,#10; b.ne ret)
        let cbz = w.len();
        w.push(0);
        w.push(0xD100_044A);
        w.push(ldrb(10, 0, 10));
        w.push(cmp_imm(10, 10));
        let bne = w.len();
        w.push(b_cond(1, bne, 2));
        let ok = w.len();
        w[cbz] = cb_x2(false, cbz, ok);
        w.push(0xF900_0082); // str x2, [x4, #0]
        w.push(ADD);
        let back = w.len();
        w.push(b(back, head));
        let end = w.len();
        w.push(0xF900_0062);
        w.push(MOV_X6_X2);
        let last = w.len();
        w.push(b(last, 2));
        w[1] = b(1, head);
        w[5] = b_cond(2, 5, end);
        w[9] = b_cond(1, 9, step);
        w
    }

    /// In the encoder's code for the corpus, every bound check before a
    /// load is inverted, which leaves the load unguarded on the path that
    /// falls through: `cmp x2, x1; b.hs` before the step's, `$`'s and the
    /// word looks' unit loads at x2 (to `b.lo`), `cmp x10, #16; b.lo` before
    /// the vector run's 16-unit load (to `b.hs`), and `cbz x2` before
    /// `sub x10, x2, #1`, `^`'s and the word looks' unit before x2 (to
    /// `cbnz`). Each mutant is refused, unless the guard is redundant: what
    /// holds on every path to it already bounds the load (a look on an edge,
    /// after the step's `cmp x2, x1; b.hs` or its `add x2`). Then the code
    /// with the guard removed outright is accepted too, so the load is in
    /// bounds without it (JS1). Every kind has refused mutants.
    #[test]
    fn refuses_the_encoder_s_code_unguarded() {
        // Per guard kind (before loads by w9, w10 and w11 at x2, the vector
        // run's, the `cbz x2`s): the mutants refused, and the guards found
        // redundant.
        let (mut refused, mut redundant) = ([0usize; 5], [0usize; 5]);
        let mut each = |re: &crate::Regex, name: &str| {
            let Some(lin) = re.program().linear() else {
                return;
            };
            let Some(op) = lin.onepass_table() else {
                return;
            };
            let p = super::super::lower(op).unwrap();
            let w = super::super::a64::encode(&p).unwrap().0;
            let live = reachable(&w);
            for (at, &word) in w.iter().enumerate() {
                if !live[at] || at == 0 || at + 1 >= w.len() {
                    continue;
                }
                let at_len = (9..12).find(|&t| {
                    w[at - 1] == CMP_AT_LEN
                        && word & 0xFF00_001F == 0x5400_0002
                        && w[at + 1] == ldrb(t, 0, 2)
                });
                let vector = w[at - 1] == 0xF100_415F
                    && word & 0xFF00_001F == 0x5400_0003
                    && w[at + 1] == 0x3CE2_6800;
                let before = word & 0xFF00_001F == 0xB400_0002 && w[at + 1] == 0xD100_044A;
                let (kind, mutated) = match at_len {
                    Some(t) => (t as usize - 9, word ^ 1),
                    None if vector => (3, word ^ 1),
                    None if before => (4, word | 0x0100_0000),
                    None => continue,
                };
                let mut q = w.clone();
                q[at] = mutated;
                if !check(&q, p.width() as u32) {
                    refused[kind] += 1;
                    continue;
                }
                // `b .+4`: the guard gone, its load always reached.
                q[at] = 0x1400_0001;
                assert!(
                    check(&q, p.width() as u32),
                    "{name}: word {at} {word:#010x} -> {mutated:#010x} accepted, but needed"
                );
                redundant[kind] += 1;
            }
        };
        super::super::tests::corpus(|re, _, name| each(re, name));
        // The corpus has word looks only on edges, after the step's bound;
        // these have them where the position may be the length too.
        for p in [&br"(a)\b"[..], br"(a)\B", br"^(a|b)\b", br"(a)(?:\b|c)"] {
            let re =
                crate::Regex::new_tiered_up(p, &crate::options::CompileOptions::with_options(0))
                    .unwrap();
            each(&re, &String::from_utf8_lossy(p));
        }
        eprintln!(
            "guards (w9, w10, w11, vector, cbz): refused {refused:?}, redundant {redundant:?}"
        );
        assert!(
            refused.iter().all(|&k| k > 0) && refused[0] > 100,
            "{refused:?} refused"
        );
    }

    /// In the encoder's code for the corpus, each linear vector loop's
    /// tail (`shrn v5.8b, v4.8h, #4; fmov x10, d5; cbnz x10, found; add x2,
    /// x2, #16; b top`) and its loop head's guard (`cmp x10, #16; b.lo`)
    /// are mutated one at a time, and `check_program` refuses every
    /// mutant. The certificate alone (JS1, JS2) refuses those that are
    /// unsafe; the rest are safe code that answers wrongly (a mask tested
    /// on 32 bits misses units 8 to 15), which only the templates (JS3)
    /// refuse.
    #[test]
    fn refuses_the_vector_tail_mutated() {
        const SHRN: u32 = 0x0F0C_8485;
        const FMOV_X10: u32 = 0x9E66_00AA;
        const ADD16: u32 = 0x9100_4042;
        const SUB_LEN: u32 = 0xCB02_002A;
        const CMP16: u32 = 0xF100_415F;
        const RBIT: u32 = 0xDAC0_014A;
        // `b .+4`: the word gone, the next one always reached.
        const SKIP: u32 = 0x1400_0001;
        let kinds = [
            "cbnz x10 to top",
            "cbnz w10",
            "cbz x10",
            "cbnz x11",
            "cmp x10, #16; b.lo dropped",
            "b.lo dropped",
            "fmov dropped",
            "fmov w10, s5",
            "shrn #3",
        ];
        let (mut refused, mut by_cert, mut loops) = ([0usize; 9], [0usize; 9], 0);
        let bytes = |q: &[u32]| q.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>();
        super::super::tests::corpus(|re, _, name| {
            let Some(lin) = re.program().linear() else {
                return;
            };
            let Some(op) = lin.onepass_table() else {
                return;
            };
            let p = super::super::lower(op).unwrap();
            let (w, heads) = super::super::a64::encode(&p).unwrap();
            let program = |q: &[u32]| super::super::validate::check_program(&bytes(q), &p, &heads);
            assert!(program(&w), "{name}: refused");
            for at in 0..w.len().saturating_sub(5) {
                if !(w[at] == SHRN
                    && w[at + 1] == FMOV_X10
                    && w[at + 2] & 0xFF00_001F == 0xB500_000A
                    && w[at + 3] == ADD16)
                {
                    continue;
                }
                let cb = at + 2;
                let top = (0..at)
                    .rev()
                    .find(|&t| w[t] == SUB_LEN && w[t + 1] == CMP16)
                    .unwrap();
                assert_eq!(w[at + 4], b(at + 4, top), "{name}: word {at}'s loop");
                assert_eq!(w[at + 5], RBIT, "{name}: word {at}'s found");
                let to_top = (((top as i64 - cb as i64) as u32) & 0x7_FFFF) << 5;
                let mutants: [&[(usize, u32)]; 9] = [
                    &[(cb, (w[cb] & 0xFF00_001F) | to_top)],
                    &[(cb, w[cb] & !0x8000_0000)],
                    &[(cb, w[cb] ^ 0x0100_0000)],
                    &[(cb, (w[cb] & !0x1F) | 11)],
                    &[(top + 1, SKIP), (top + 2, SKIP)],
                    &[(top + 2, SKIP)],
                    &[(at + 1, SKIP)],
                    &[(at + 1, 0x1E26_00AA)],
                    &[(at, 0x0F0D_8485)],
                ];
                for (k, m) in mutants.iter().enumerate() {
                    let mut q = w.clone();
                    for &(i, x) in m.iter() {
                        q[i] = x;
                    }
                    assert!(
                        !program(&q),
                        "{name}: word {at}'s tail, {}: accepted",
                        kinds[k]
                    );
                    refused[k] += 1;
                    by_cert[k] += usize::from(!check(&q, p.width() as u32));
                }
                loops += 1;
            }
        });
        for (k, kind) in kinds.iter().enumerate() {
            eprintln!(
                "{kind}: {} refused, {} by the certificate",
                refused[k], by_cert[k]
            );
        }
        assert!(
            loops > 40 && refused.iter().all(|&k| k == loops),
            "{loops} loops, {refused:?} refused"
        );
    }

    /// What the check adds to a compile: its time against lowering and
    /// encoding, per corpus program.
    #[test]
    #[ignore = "a measurement: run with --release --ignored --nocapture"]
    fn check_cost() {
        use std::time::Instant;
        let mut rows: Vec<(f64, f64, usize)> = Vec::new();
        super::super::tests::corpus(|re, _, _| {
            let Some(lin) = re.program().linear() else {
                return;
            };
            let Some(op) = lin.onepass_table() else {
                return;
            };
            let reps = 200;
            let t0 = Instant::now();
            let mut w = Vec::new();
            for _ in 0..reps {
                let p = super::super::lower(op).unwrap();
                w = super::super::a64::encode(&p).unwrap().0;
            }
            let make = t0.elapsed().as_secs_f64() / f64::from(reps);
            let t1 = Instant::now();
            for _ in 0..reps {
                assert!(check(std::hint::black_box(&w), SLOTS));
            }
            let chk = t1.elapsed().as_secs_f64() / f64::from(reps);
            rows.push((chk, make, w.len()));
        });
        rows.sort_by(|a, b| (a.0 / a.1).total_cmp(&(b.0 / b.1)));
        let n = rows.len();
        let total: (f64, f64) = rows.iter().fold((0.0, 0.0), |s, r| (s.0 + r.0, s.1 + r.1));
        let med = rows[n / 2];
        let max = rows.iter().fold(
            (0.0f64, 0usize),
            |m, r| if r.0 > m.0 { (r.0, r.2) } else { m },
        );
        eprintln!(
            "{n} programs: check {:.1} us total-mean, lower+encode {:.1} us; ratio median {:.2}, max {:.2}; slowest check {:.1} us ({} words)",
            total.0 / n as f64 * 1e6,
            total.1 / n as f64 * 1e6,
            med.0 / med.1,
            rows[n - 1].0 / rows[n - 1].1,
            max.0 * 1e6,
            max.1
        );
    }

    /// The encoder's code for every one-pass table in the corpus checks.
    #[test]
    fn accepts_the_encoder_s_code() {
        let mut n = 0;
        let mut vector = 0;
        super::super::tests::corpus(|re, _, name| {
            let Some(lin) = re.program().linear() else {
                return;
            };
            let Some(op) = lin.onepass_table() else {
                return;
            };
            let p = super::super::lower(op).unwrap();
            let w = super::super::a64::encode(&p).unwrap().0;
            for (at, &word) in w.iter().enumerate() {
                assert!(
                    decode(word).is_some(),
                    "{name}: word {at} {word:#010x} not in the subset"
                );
            }
            assert!(
                check(&w, p.width() as u32),
                "{name}: refused at {:?}: {:?}",
                refused_at(&w),
                w.iter().map(|&x| decode(x)).collect::<Vec<_>>()
            );
            n += 1;
            if w.contains(&0x3CE2_6800) {
                vector += 1;
            }
        });
        eprintln!("checked {n} programs, {vector} with vector runs");
        assert!(
            n > 50 && vector > 0,
            "{n} programs, {vector} with vector runs"
        );
    }

    #[test]
    fn accepts_the_block() {
        assert!(check(&program(), SLOTS));
    }

    #[test]
    fn decodes_each_form() {
        for w in program() {
            assert!(decode(w).is_some(), "{w:#010x}");
        }
        assert!(decode(0xD61F_0200).is_none(), "br x16");
        assert!(decode(0x9100_03FF).is_none(), "add sp, sp, #0");
        assert!(
            decode(0xF900_0062 | 31 << 10).is_some(),
            "str x2, [x3, #248]"
        );
        assert!(
            decode(0xF900_0062 | 32 << 10).is_none(),
            "str x2, [x3, #256]"
        );
        assert!(decode(0xF900_00A2).is_none(), "str x2, [x5]");
        assert!(decode(0x3860_6809).is_none(), "ldrb w9, [x0, x0]");
        assert!(decode(0x9400_0000).is_none(), "bl");
        assert!(
            decode(0x7100_001F | 0xFF << 10 | 9 << 5).is_some(),
            "cmp w9, #255"
        );
        assert!(
            decode(0x7100_001F | 0x100 << 10 | 9 << 5).is_none(),
            "cmp w9, #256: wider than the encoder's u8"
        );
    }

    #[test]
    fn rejects_mutations() {
        let p = program();
        // Each mutation breaks one rule: an unbounded subject load, an
        // unbounded table index, a store past the slots, a branch outside
        // the code, a loop that does not advance (JS2), an add with no
        // room, a sub with x2 maybe 0, and a fall-through past the end.
        let cases: Vec<(usize, u32)> = vec![
            (4, MOV_X6_X2),      // drop the bound before the subject load
            (6, ldrb(10, 0, 2)), // the class load's index is no longer a byte
            (12, 0xF900_0062 | 16 << 10),
            (11, b(11, 1000)),
            (10, MOV_X6_X2),    // the run loop's back edge with no `add x2`
            (p.len() - 3, ADD), // an add where x2 may be the length (the end code)
            (16, 0xD503_201F),  // nop: not in the subset
        ];
        for (at, w) in cases {
            let mut q = p.clone();
            q[at] = w;
            assert!(!check(&q, SLOTS), "mutation at {at}: {w:#010x}");
        }
        let mut q = p.clone();
        q.pop();
        assert!(!check(&q, SLOTS), "falls off the end");
        let mut q = p.clone();
        let cbz = q
            .iter()
            .position(|&w| w & 0xFF00_001F == 0xB400_0002)
            .unwrap();
        q[cbz] = MOV_X6_X2;
        assert!(!check(&q, SLOTS), "sub without cbz");
    }
}
