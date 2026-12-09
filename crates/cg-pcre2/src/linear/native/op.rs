//! The native code's neutral layer: the operations the encoders' proofs
//! are about, with a meaning of their own ([`nstep`]), and each
//! architecture's lowering of them into its machine instructions, proved a
//! refinement of that meaning one operation at a time (docs/jit.md
//! section 2.5).
//!
//! An operation ([`Op`]) is a straight-line template with no internal back
//! edge. Its register fields name virtual registers: the neutral machine's
//! register file, numbered as the aarch64 registers the lowering gives
//! them. Its branch fields are offsets in operations.
//!
//! The aarch64 lowering ([`a64s`]) is the identity for every operation of
//! one word: one instruction of the frozen subset (`check::Insn`), whose
//! inverse is [`lift`]. Three vector operations ([`multi`]: a range's test,
//! the mask narrowed to scratch, the first marked lane) lower to two or
//! three words; none branches. Placed in code ([`a64_placed`]), an operation
//! starts at the word [`pos`] gives, the words of the operations before it
//! ([`alen`]), and a branch's field is the distance in words to its target
//! operation's word. The aarch64 machine model is unchanged: S-jit-2 is
//! `check::step`, one row per machine instruction. [`lemma_a64_step`] and
//! [`lemma_a64_steps`] prove the lowering refines the neutral meaning,
//! which is written from its own body and names no architecture's model,
//! so that another architecture's lowering is proved against the same
//! meaning.
//!
//! [`lin`] and [`bt`] give the neutral meaning the profiles' memory (the
//! slot arrays, the block and the frame region) and state the JIT's
//! theorems (JS1, JS2, JS3, JF1, JS3') over the neutral run, derived from
//! the aarch64 ones through the refinement: after each operation's words
//! the placed code's run is the neutral run's state, at its operation's
//! word ([`lemma_a64_run`]).
//!
//! The emitters, linear and backtracking, build their code a slot a word
//! ([`Ops`]), a vector operation of more than one word in its words' slots
//! ([`Ops::push_v`]), which their proofs read as its aarch64 lowering;
//! [`Ops::words`] lowers and encodes each slot in the pass that makes the
//! words. Read back as operations ([`Ops::ops`]) with their branches
//! relinked from words to operations ([`link`]), the operations they built
//! are [`nwf_code`], keep the flags rule, and placed are the code
//! ([`link::lemma_relink`]).
//!
//! [`regs`] gives each profile its register file (14 virtual registers
//! linear, 18 backtracking, with the ones that must stay in machine
//! registers named) and each architecture its map from virtual registers
//! to machine registers or spill slots. The neutral meaning reads only the
//! registers an operation names ([`regs::lemma_nstep_agree`]), so a
//! lowering is proved against the registers its map keeps;
//! [`regs::lemma_a64_step_map`] proves aarch64's that way, its map the
//! identity with no spill slot.
//!
//! Nothing here is trusted but [`x64`]'s instruction model (`X64`, `Xm`,
//! `xstep`, `xaddr`, `xrun` and `enc`; S-jit-2-x64 in verus/theorems/JIT1.md's
//! Seams table), and nothing here maps code.

pub(crate) mod bt;
pub(crate) mod lin;
pub(crate) mod link;
pub(crate) mod regs;
pub mod x64;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::budget::spec_capacity;
use crate::budget::{push_within, try_reserve_exact};

use super::check::{Cond, Insn};
#[cfg(verus_keep_ghost)]
use super::check::{Mach, enc, m64, next_pc, pow2, run, simm, step, step_bt, w32};

verus! {

/// A virtual register: an index into the neutral machine's register file
/// (`check::Mach`'s `x`). Each profile uses the first [`regs::nregs`] of
/// them, and each architecture keeps each one in a machine register or a
/// spill slot ([`regs::Loc`]); aarch64's map is the identity.
pub type VReg = u32;

/// A virtual vector register, numbered as the aarch64 vector register the
/// lowering gives it.
pub type VecReg = u32;

/// A neutral operation. Each one's doc names its aarch64 lowering
/// ([`a64`]); the [`VReg`] fields are virtual registers and the
/// [`VecReg`] fields vector registers, `imm` on a branch is its offset
/// field in operations, and `k` is a word or slot index.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Op {
    /// The entry's landing pad (`bti c`).
    Entry,
    /// The return (`ret`).
    Ret,
    /// An unconditional branch, a 26-bit offset field (`b`).
    Jump { imm: u32 },
    /// A branch on the last compare, a 19-bit offset field (`b.cond`).
    Br { cond: Cond, imm: u32 },
    /// A branch on whether the position is zero (`cbz`/`cbnz x2`).
    BrPos { nz: bool, imm: u32 },
    /// A branch on whether `r`'s low 32 bits are zero (`cbz`/`cbnz wR`).
    BrW { r: VReg, nz: bool, imm: u32 },
    /// A branch on whether `r` is zero (`cbz`/`cbnz xR`).
    BrX { r: VReg, nz: bool, imm: u32 },
    /// The position against the length (`cmp x2, x1`).
    CmpPosLen,
    /// `n`'s low 32 bits against `imm` (`cmp wN, #imm`).
    CmpWImm { n: VReg, imm: u32 },
    /// The two scratch registers' low 32 bits (`cmp w10, w11`).
    CmpTemps,
    /// `n` against `m` (`cmp xN, xM`).
    CmpReg { n: VReg, m: VReg },
    /// `t` := the subject's unit at `m` (`ldrb wT, [x0, xM]`).
    LoadUnit { t: VReg, m: VReg },
    /// `t` := table `b`'s entry at `t` (`ldrb wT, [xB, xT]`).
    LoadTable { t: VReg, b: VReg },
    /// The position plus one (`add x2, x2, #1`).
    IncPos,
    /// `t` := the position minus one (`sub xT, x2, #1`).
    PrevPos { t: VReg },
    /// `t`'s low 32 bits := `imm` (`movz wT, #imm`).
    SetW { t: VReg, imm: u32 },
    /// The answer := the last match's end (`mov x0, x6`).
    Answer,
    /// The last match's end := the position (`mov x6, x2`).
    MarkEnd,
    /// Slot `k` of array `b` (out or path) := the position (`str x2, [xB, #8k]`).
    StorePos { b: VReg, k: u32 },
    /// `t` := path slot `k` (`ldr xT, [x4, #8k]`).
    LoadPath { t: VReg, k: u32 },
    /// Output slot `k` := `t` (`str xT, [x3, #8k]`).
    StoreOut { t: VReg, k: u32 },
    /// Path slot `k` := `t` (`str xT, [x4, #8k]`).
    StorePath { t: VReg, k: u32 },
    /// The units left after the position (`sub x10, x1, x2`).
    UnitsLeft,
    /// The units left against 16 (`cmp x10, #16`).
    CmpLeft16,
    /// 16 subject units at the position (`ldr q0, [x0, x2]`).
    VLoad,
    /// Vector `d` := word table constant `imm` (`ldr qD, [x7, #16imm]`).
    VConst { d: VecReg, imm: u32 },
    /// The next start's skip constants for range `k` (`ldp q(16 + 2k),
    /// q(17 + 2k), [x5, #256 + 32k]`).
    VConstPair { k: u32 },
    /// Lanes minus a range's low bound (`sub v1.16b, v0.16b, vM.16b`).
    VSub { m: VecReg },
    /// Lanes at or above (`cmhs vI.16b, vN.16b, v1.16b`).
    VAtLeast { i: VecReg, n: VecReg },
    /// Lanes above (`cmhi vI.16b, v1.16b, vM.16b`).
    VAbove { i: VecReg, m: VecReg },
    /// Lane-wise or (`orr v4.16b, v4.16b, v1.16b`).
    VOr,
    /// Lane-wise and (`and v4.16b, v4.16b, v1.16b`).
    VAnd,
    /// The lanes' maximum (`umaxv b5, v4.16b`).
    VMax,
    /// The maximum to scratch (`fmov w10, s5`).
    VMaxToW,
    /// Four bits a lane (`shrn v5.8b, v4.8h, #4`).
    VNarrow,
    /// The narrowed mask to scratch (`fmov x10, d5`).
    VMaskToX,
    /// Scratch's bits reversed (`rbit x10, x10`).
    RevBits,
    /// Scratch's leading zeros (`clz x10, x10`).
    LeadZeros,
    /// The position plus 16 (`add x2, x2, #16`).
    AddPos16,
    /// The position plus scratch over 4 (`add x2, x2, x10, lsr #2`).
    AddPosQuarter,
    /// Whether the last match's end is none (`cmn x6, #1`).
    CmpEndNone,
    /// The try's start := the position (`mov x12, x2`).
    MarkTry,
    /// The position := the try's start (`mov x2, x12`).
    BackToTry,
    /// The tries left := `imm` (`movz w13, #imm`).
    SetTries { imm: u32 },
    /// The tries left minus one (`sub w13, w13, #1`).
    DecTries,
    /// `t` := block word `k` (`ldr xT, [x3, #8k]`).
    LoadBlk { t: VReg, k: u32 },
    /// Block word `k` := `t` (`str xT, [x3, #8k]`).
    StoreBlk { t: VReg, k: u32 },
    /// Word `k` of the frame being pushed := `t` (`str xT, [x6, #8k]`).
    StoreFrame { t: VReg, k: u32 },
    /// `t` := word `k` of the frame being popped (`ldr xT, [x16, #8k]`).
    LoadFrame { t: VReg, k: u32 },
    /// `d` := `n` + `imm` (`add xD, xN, #imm`).
    AddImm { d: VReg, n: VReg, imm: u32 },
    /// `d` := `n` - `imm` (`sub xD, xN, #imm`).
    SubImm { d: VReg, n: VReg, imm: u32 },
    /// `d` := `n` + `m` (`add xD, xN, xM`).
    AddReg { d: VReg, n: VReg, m: VReg },
    /// `d` := `s` (`mov xD, xS`).
    Mov { d: VReg, s: VReg },
    /// The heap bytes left minus `imm`, compared with `imm` (`subs x13,
    /// x13, #imm`).
    ChargeHeap { imm: u32 },
    /// The match calls left minus `imm`, compared with `imm` (`subs w8, w8,
    /// #imm`).
    ChargeCalls { imm: u32 },
    /// Range `k`'s test of the loaded lanes, into the mask: the lanes minus
    /// its first unit, then those within its width (`exit`) or above it,
    /// and past the first range or-ed (`exit`) or and-ed into the mask
    /// (`sub v1.16b, v0.16b, v(16 + 2k).16b`; `cmhs vI.16b, v(17 + 2k).16b,
    /// v1.16b` or `cmhi vI.16b, v1.16b, v(17 + 2k).16b`, I 4 for the first
    /// range, else 1; then `orr` or `and v4.16b, v4.16b, v1.16b`).
    VRange { k: u32, exit: bool },
    /// Scratch := the mask, four bits a lane, zero exactly when no lane is
    /// marked (`shrn v5.8b, v4.8h, #4; fmov x10, d5`): the any test's and
    /// [`Op::VFirst`]'s one mask operation.
    VMaskNarrow,
    /// The position plus the first marked lane of the mask in scratch, as
    /// [`Op::VMaskNarrow`] left it (`rbit x10, x10; clz x10, x10; add x2,
    /// x2, x10, lsr #2`).
    VFirst,
    /// x9 := the popped frame pointer's low three bits, the call link's
    /// alignment test (`and x9, x16, #7`).
    FrameAlign,
}

/// The aarch64 lowering of `o`'s first word: for an operation of one word
/// ([`multi`] not), its instruction, the identity on operands; [`a64s`]
/// is the whole lowering.
pub open spec fn a64(o: Op) -> Insn {
    match o {
        Op::Entry => Insn::Bti,
        Op::Ret => Insn::Ret,
        Op::Jump { imm } => Insn::B { imm },
        Op::Br { cond, imm } => Insn::BCond { cond, imm },
        Op::BrPos { nz, imm } => Insn::CbX2 { nz, imm },
        Op::BrW { r, nz, imm } => Insn::CbW { r, nz, imm },
        Op::BrX { r, nz, imm } => Insn::CbX { r, nz, imm },
        Op::CmpPosLen => Insn::CmpX2X1,
        Op::CmpWImm { n, imm } => Insn::CmpImm { n, imm },
        Op::CmpTemps => Insn::CmpW10W11,
        Op::CmpReg { n, m } => Insn::CmpReg { n, m },
        Op::LoadUnit { t, m } => Insn::LdrbSubject { t, m },
        Op::LoadTable { t, b } => Insn::LdrbTable { t, b },
        Op::IncPos => Insn::AddX2,
        Op::PrevPos { t } => Insn::SubX2 { t },
        Op::SetW { t, imm } => Insn::Movz { t, imm },
        Op::Answer => Insn::MovX0X6,
        Op::MarkEnd => Insn::MovX6X2,
        Op::StorePos { b, k } => Insn::StrX2 { b, k },
        Op::LoadPath { t, k } => Insn::LdrSlot { t, k },
        Op::StoreOut { t, k } => Insn::StrSlot { t, k },
        Op::StorePath { t, k } => Insn::StrPath { t, k },
        Op::UnitsLeft => Insn::SubLen,
        Op::CmpLeft16 => Insn::CmpX10_16,
        Op::VLoad => Insn::LdrQ,
        Op::VConst { d, imm } => Insn::LdrQTable { d, imm },
        Op::VConstPair { k } => Insn::LdpQCls { k },
        Op::VSub { m } => Insn::VSub { m },
        Op::VAtLeast { i, n } => Insn::VCmhs { i, n },
        Op::VAbove { i, m } => Insn::VCmhi { i, m },
        Op::VOr => Insn::VOrr,
        Op::VAnd => Insn::VAnd,
        Op::VMax => Insn::Umaxv,
        Op::VMaxToW => Insn::FmovW10,
        Op::VNarrow => Insn::Shrn,
        Op::VMaskToX => Insn::FmovX10,
        Op::RevBits => Insn::Rbit,
        Op::LeadZeros => Insn::Clz,
        Op::AddPos16 => Insn::AddX2By16,
        Op::AddPosQuarter => Insn::AddX2Lsr,
        Op::CmpEndNone => Insn::CmnX6,
        Op::MarkTry => Insn::MovX12X2,
        Op::BackToTry => Insn::MovX2X12,
        Op::SetTries { imm } => Insn::MovzW13 { imm },
        Op::DecTries => Insn::SubW13,
        Op::LoadBlk { t, k } => Insn::LdrBlk { t, k },
        Op::StoreBlk { t, k } => Insn::StrBlk { t, k },
        Op::StoreFrame { t, k } => Insn::FrStr { t, k },
        Op::LoadFrame { t, k } => Insn::FrLdr { t, k },
        Op::AddImm { d, n, imm } => Insn::AddImm { d, n, imm },
        Op::SubImm { d, n, imm } => Insn::SubImm { d, n, imm },
        Op::AddReg { d, n, m } => Insn::AddReg { d, n, m },
        Op::Mov { d, s } => Insn::Mov { d, s },
        Op::ChargeHeap { imm } => Insn::SubsX13 { imm },
        Op::ChargeCalls { imm } => Insn::SubsW8 { imm },
        Op::VRange { k, .. } => Insn::VSub { m: (16 + 2 * k) as u32 },
        Op::VMaskNarrow => Insn::Shrn,
        Op::VFirst => Insn::Rbit,
        Op::FrameAlign => Insn::AndX9X16,
    }
}

/// The operation an aarch64 instruction of the subset lowers from.
pub open spec fn lift(i: Insn) -> Op {
    match i {
        Insn::Bti => Op::Entry,
        Insn::Ret => Op::Ret,
        Insn::B { imm } => Op::Jump { imm },
        Insn::BCond { cond, imm } => Op::Br { cond, imm },
        Insn::CbX2 { nz, imm } => Op::BrPos { nz, imm },
        Insn::CbW { r, nz, imm } => Op::BrW { r, nz, imm },
        Insn::CbX { r, nz, imm } => Op::BrX { r, nz, imm },
        Insn::CmpX2X1 => Op::CmpPosLen,
        Insn::CmpImm { n, imm } => Op::CmpWImm { n, imm },
        Insn::CmpW10W11 => Op::CmpTemps,
        Insn::CmpReg { n, m } => Op::CmpReg { n, m },
        Insn::LdrbSubject { t, m } => Op::LoadUnit { t, m },
        Insn::LdrbTable { t, b } => Op::LoadTable { t, b },
        Insn::AddX2 => Op::IncPos,
        Insn::SubX2 { t } => Op::PrevPos { t },
        Insn::Movz { t, imm } => Op::SetW { t, imm },
        Insn::MovX0X6 => Op::Answer,
        Insn::MovX6X2 => Op::MarkEnd,
        Insn::StrX2 { b, k } => Op::StorePos { b, k },
        Insn::LdrSlot { t, k } => Op::LoadPath { t, k },
        Insn::StrSlot { t, k } => Op::StoreOut { t, k },
        Insn::StrPath { t, k } => Op::StorePath { t, k },
        Insn::SubLen => Op::UnitsLeft,
        Insn::CmpX10_16 => Op::CmpLeft16,
        Insn::LdrQ => Op::VLoad,
        Insn::LdrQTable { d, imm } => Op::VConst { d, imm },
        Insn::LdpQCls { k } => Op::VConstPair { k },
        Insn::VSub { m } => Op::VSub { m },
        Insn::VCmhs { i, n } => Op::VAtLeast { i, n },
        Insn::VCmhi { i, m } => Op::VAbove { i, m },
        Insn::VOrr => Op::VOr,
        Insn::VAnd => Op::VAnd,
        Insn::Umaxv => Op::VMax,
        Insn::FmovW10 => Op::VMaxToW,
        Insn::Shrn => Op::VNarrow,
        Insn::FmovX10 => Op::VMaskToX,
        Insn::Rbit => Op::RevBits,
        Insn::Clz => Op::LeadZeros,
        Insn::AddX2By16 => Op::AddPos16,
        Insn::AddX2Lsr => Op::AddPosQuarter,
        Insn::CmnX6 => Op::CmpEndNone,
        Insn::MovX12X2 => Op::MarkTry,
        Insn::MovX2X12 => Op::BackToTry,
        Insn::MovzW13 { imm } => Op::SetTries { imm },
        Insn::SubW13 => Op::DecTries,
        Insn::LdrBlk { t, k } => Op::LoadBlk { t, k },
        Insn::StrBlk { t, k } => Op::StoreBlk { t, k },
        Insn::FrStr { t, k } => Op::StoreFrame { t, k },
        Insn::FrLdr { t, k } => Op::LoadFrame { t, k },
        Insn::AddImm { d, n, imm } => Op::AddImm { d, n, imm },
        Insn::SubImm { d, n, imm } => Op::SubImm { d, n, imm },
        Insn::AddReg { d, n, m } => Op::AddReg { d, n, m },
        Insn::Mov { d, s } => Op::Mov { d, s },
        Insn::SubsX13 { imm } => Op::ChargeHeap { imm },
        Insn::SubsW8 { imm } => Op::ChargeCalls { imm },
        Insn::AndX9X16 => Op::FrameAlign,
    }
}

/// The lowering undoes the lift: every instruction of the subset is some
/// operation's lowering.
pub proof fn lemma_a64_lift(i: Insn)
    ensures
        a64(lift(i)) == i,
{
}

/// The lift undoes the lowering: no two operations of one word lower
/// alike.
pub proof fn lemma_lift_a64(o: Op)
    requires
        !multi(o),
    ensures
        lift(a64(o)) == o,
{
}

/// A lift is an operation of one word.
pub proof fn lemma_lift_one(i: Insn)
    ensures
        !multi(lift(i)),
{
}

/// The operations whose lowering is more than one word: the vector
/// operations' templates ([`a64s`]). None of them branches, loads or
/// stores, or writes the flags.
pub open spec fn multi(o: Op) -> bool {
    o is VRange || o is VMaskNarrow || o is VFirst
}

/// No operation of `os` is [`multi`].
pub open spec fn no_multi(os: Seq<Op>) -> bool {
    forall|q: int| 0 <= q < os.len() ==> !multi(#[trigger] os[q])
}

/// Range `k`'s compare in [`Op::VRange`]'s lowering: `cmhs` (`exit`) or
/// `cmhi` of its width, into v4 for the first range, else v1.
pub open spec fn vcmh(k: u32, exit: bool) -> Insn {
    let into: u32 = if k == 0 {
        4
    } else {
        1
    };
    if exit {
        Insn::VCmhs { i: into, n: (17 + 2 * k) as u32 }
    } else {
        Insn::VCmhi { i: into, m: (17 + 2 * k) as u32 }
    }
}

/// The aarch64 lowering of `o`: its [`alen`] words, [`a64`] alone for an
/// operation of one word.
pub open spec fn a64s(o: Op) -> Seq<Insn> {
    match o {
        Op::VRange { k, exit } => if k == 0 {
            seq![Insn::VSub { m: 16 }, vcmh(0, exit)]
        } else {
            seq![
                Insn::VSub { m: (16 + 2 * k) as u32 },
                vcmh(k, exit),
                if exit {
                    Insn::VOrr
                } else {
                    Insn::VAnd
                },
            ]
        },
        Op::VMaskNarrow => seq![Insn::Shrn, Insn::FmovX10],
        Op::VFirst => seq![Insn::Rbit, Insn::Clz, Insn::AddX2Lsr],
        _ => seq![a64(o)],
    }
}

/// [`a64s`] has [`alen`] words, the first [`a64`].
pub proof fn lemma_a64s(o: Op)
    ensures
        a64s(o).len() == alen(o),
        a64s(o)[0] == a64(o),
        !multi(o) ==> a64s(o) == seq![a64(o)],
{
}

/// [`a64`], computed.
// Inlined so that `Ops::words` fuses this match with the encoding's
// (`check::enc_exec`): one branch on the operation per word.
#[inline(always)]
pub fn a64_exec(o: Op) -> (r: Insn)
    ensures
        r == a64(o),
{
    match o {
        Op::Entry => Insn::Bti,
        Op::Ret => Insn::Ret,
        Op::Jump { imm } => Insn::B { imm },
        Op::Br { cond, imm } => Insn::BCond { cond, imm },
        Op::BrPos { nz, imm } => Insn::CbX2 { nz, imm },
        Op::BrW { r, nz, imm } => Insn::CbW { r, nz, imm },
        Op::BrX { r, nz, imm } => Insn::CbX { r, nz, imm },
        Op::CmpPosLen => Insn::CmpX2X1,
        Op::CmpWImm { n, imm } => Insn::CmpImm { n, imm },
        Op::CmpTemps => Insn::CmpW10W11,
        Op::CmpReg { n, m } => Insn::CmpReg { n, m },
        Op::LoadUnit { t, m } => Insn::LdrbSubject { t, m },
        Op::LoadTable { t, b } => Insn::LdrbTable { t, b },
        Op::IncPos => Insn::AddX2,
        Op::PrevPos { t } => Insn::SubX2 { t },
        Op::SetW { t, imm } => Insn::Movz { t, imm },
        Op::Answer => Insn::MovX0X6,
        Op::MarkEnd => Insn::MovX6X2,
        Op::StorePos { b, k } => Insn::StrX2 { b, k },
        Op::LoadPath { t, k } => Insn::LdrSlot { t, k },
        Op::StoreOut { t, k } => Insn::StrSlot { t, k },
        Op::StorePath { t, k } => Insn::StrPath { t, k },
        Op::UnitsLeft => Insn::SubLen,
        Op::CmpLeft16 => Insn::CmpX10_16,
        Op::VLoad => Insn::LdrQ,
        Op::VConst { d, imm } => Insn::LdrQTable { d, imm },
        Op::VConstPair { k } => Insn::LdpQCls { k },
        Op::VSub { m } => Insn::VSub { m },
        Op::VAtLeast { i, n } => Insn::VCmhs { i, n },
        Op::VAbove { i, m } => Insn::VCmhi { i, m },
        Op::VOr => Insn::VOrr,
        Op::VAnd => Insn::VAnd,
        Op::VMax => Insn::Umaxv,
        Op::VMaxToW => Insn::FmovW10,
        Op::VNarrow => Insn::Shrn,
        Op::VMaskToX => Insn::FmovX10,
        Op::RevBits => Insn::Rbit,
        Op::LeadZeros => Insn::Clz,
        Op::AddPos16 => Insn::AddX2By16,
        Op::AddPosQuarter => Insn::AddX2Lsr,
        Op::CmpEndNone => Insn::CmnX6,
        Op::MarkTry => Insn::MovX12X2,
        Op::BackToTry => Insn::MovX2X12,
        Op::SetTries { imm } => Insn::MovzW13 { imm },
        Op::DecTries => Insn::SubW13,
        Op::LoadBlk { t, k } => Insn::LdrBlk { t, k },
        Op::StoreBlk { t, k } => Insn::StrBlk { t, k },
        Op::StoreFrame { t, k } => Insn::FrStr { t, k },
        Op::LoadFrame { t, k } => Insn::FrLdr { t, k },
        Op::AddImm { d, n, imm } => Insn::AddImm { d, n, imm },
        Op::SubImm { d, n, imm } => Insn::SubImm { d, n, imm },
        Op::AddReg { d, n, m } => Insn::AddReg { d, n, m },
        Op::Mov { d, s } => Insn::Mov { d, s },
        Op::ChargeHeap { imm } => Insn::SubsX13 { imm },
        Op::ChargeCalls { imm } => Insn::SubsW8 { imm },
        Op::VRange { k, .. } => Insn::VSub { m: (16u64 + 2 * (k as u64)) as u32 },
        Op::VMaskNarrow => Insn::Shrn,
        Op::VFirst => Insn::Rbit,
        Op::FrameAlign => Insn::AndX9X16,
    }
}

/// [`lift`], computed.
pub fn lift_exec(i: Insn) -> (r: Op)
    ensures
        r == lift(i),
{
    match i {
        Insn::Bti => Op::Entry,
        Insn::Ret => Op::Ret,
        Insn::B { imm } => Op::Jump { imm },
        Insn::BCond { cond, imm } => Op::Br { cond, imm },
        Insn::CbX2 { nz, imm } => Op::BrPos { nz, imm },
        Insn::CbW { r, nz, imm } => Op::BrW { r, nz, imm },
        Insn::CbX { r, nz, imm } => Op::BrX { r, nz, imm },
        Insn::CmpX2X1 => Op::CmpPosLen,
        Insn::CmpImm { n, imm } => Op::CmpWImm { n, imm },
        Insn::CmpW10W11 => Op::CmpTemps,
        Insn::CmpReg { n, m } => Op::CmpReg { n, m },
        Insn::LdrbSubject { t, m } => Op::LoadUnit { t, m },
        Insn::LdrbTable { t, b } => Op::LoadTable { t, b },
        Insn::AddX2 => Op::IncPos,
        Insn::SubX2 { t } => Op::PrevPos { t },
        Insn::Movz { t, imm } => Op::SetW { t, imm },
        Insn::MovX0X6 => Op::Answer,
        Insn::MovX6X2 => Op::MarkEnd,
        Insn::StrX2 { b, k } => Op::StorePos { b, k },
        Insn::LdrSlot { t, k } => Op::LoadPath { t, k },
        Insn::StrSlot { t, k } => Op::StoreOut { t, k },
        Insn::StrPath { t, k } => Op::StorePath { t, k },
        Insn::SubLen => Op::UnitsLeft,
        Insn::CmpX10_16 => Op::CmpLeft16,
        Insn::LdrQ => Op::VLoad,
        Insn::LdrQTable { d, imm } => Op::VConst { d, imm },
        Insn::LdpQCls { k } => Op::VConstPair { k },
        Insn::VSub { m } => Op::VSub { m },
        Insn::VCmhs { i, n } => Op::VAtLeast { i, n },
        Insn::VCmhi { i, m } => Op::VAbove { i, m },
        Insn::VOrr => Op::VOr,
        Insn::VAnd => Op::VAnd,
        Insn::Umaxv => Op::VMax,
        Insn::FmovW10 => Op::VMaxToW,
        Insn::Shrn => Op::VNarrow,
        Insn::FmovX10 => Op::VMaskToX,
        Insn::Rbit => Op::RevBits,
        Insn::Clz => Op::LeadZeros,
        Insn::AddX2By16 => Op::AddPos16,
        Insn::AddX2Lsr => Op::AddPosQuarter,
        Insn::CmnX6 => Op::CmpEndNone,
        Insn::MovX12X2 => Op::MarkTry,
        Insn::MovX2X12 => Op::BackToTry,
        Insn::MovzW13 { imm } => Op::SetTries { imm },
        Insn::SubW13 => Op::DecTries,
        Insn::LdrBlk { t, k } => Op::LoadBlk { t, k },
        Insn::StrBlk { t, k } => Op::StoreBlk { t, k },
        Insn::FrStr { t, k } => Op::StoreFrame { t, k },
        Insn::FrLdr { t, k } => Op::LoadFrame { t, k },
        Insn::AddImm { d, n, imm } => Op::AddImm { d, n, imm },
        Insn::SubImm { d, n, imm } => Op::SubImm { d, n, imm },
        Insn::AddReg { d, n, m } => Op::AddReg { d, n, m },
        Insn::Mov { d, s } => Op::Mov { d, s },
        Insn::SubsX13 { imm } => Op::ChargeHeap { imm },
        Insn::SubsW8 { imm } => Op::ChargeCalls { imm },
        Insn::AndX9X16 => Op::FrameAlign,
    }
}

// ---------------------------------------------------------------------
// The slots read back, computed: the x86-64 placement's operations
// (`x64::xemit`), which nothing outside the tests calls.

/// [`alen`], computed.
#[allow(dead_code)]
pub fn alen_exec(o: Op) -> (r: usize)
    ensures
        r == alen(o),
{
    match o {
        Op::VRange { k, .. } => if k == 0 {
            2
        } else {
            3
        },
        Op::VMaskNarrow => 2,
        Op::VFirst => 3,
        _ => 1,
    }
}

/// Whether `a` is word `j` of vector operation `o`'s lowering
/// ([`a64s`]), a later word than the first, computed by its fields.
// (`match`, not `matches!`: the forms Verus specifies.)
#[allow(dead_code, clippy::match_like_matches_macro)]
fn later_word(o: Op, j: usize, a: Insn) -> (r: bool)
    requires
        multi(o),
        1 <= j < alen(o),
    ensures
        r == (a == a64s(o)[j as int]),
{
    match o {
        Op::VRange { k, exit } => if j == 1 {
            let into: u32 = if k == 0 {
                4
            } else {
                1
            };
            let w = (17u64 + 2 * (k as u64)) as u32;
            if exit {
                match a {
                    Insn::VCmhs { i, n } => i == into && n == w,
                    _ => false,
                }
            } else {
                match a {
                    Insn::VCmhi { i, m } => i == into && m == w,
                    _ => false,
                }
            }
        } else if exit {
            match a {
                Insn::VOrr => true,
                _ => false,
            }
        } else {
            match a {
                Insn::VAnd => true,
                _ => false,
            }
        },
        Op::VMaskNarrow => match a {
            Insn::FmovX10 => true,
            _ => false,
        },
        _ => if j == 1 {
            match a {
                Insn::Clz => true,
                _ => false,
            }
        } else {
            match a {
                Insn::AddX2Lsr => true,
                _ => false,
            }
        },
    }
}

/// [`link::grp`], computed: slot `i` of `s` starts a vector operation's
/// words.
#[allow(dead_code)]
fn grp_exec(s: &Vec<Op>, i: usize) -> (r: bool)
    requires
        i < s@.len(),
    ensures
        r == link::grp(s@, i as int),
{
    let o = s[i];
    match o {
        Op::VRange { .. } | Op::VMaskNarrow | Op::VFirst => {},
        _ => return false,
    }
    let l = alen_exec(o);
    if s.len() - i < l {
        return false;
    }
    if !later_word(o, 1, a64_exec(s[i + 1])) {
        return false;
    }
    if l == 3 && !later_word(o, 2, a64_exec(s[i + 2])) {
        return false;
    }
    assert forall|j: int| 1 <= j < alen(s@[i as int]) implies a64(#[trigger] s@[i as int + j]) == a64s(s@[i as int])[j] by {
        if j == 2 {
            assert(l == 3);
        }
    }
    true
}

/// [`link::glast`], computed.
#[allow(dead_code)]
fn glast_exec(s: &Vec<Op>, n: usize) -> (r: usize)
    requires
        1 <= n <= s@.len(),
    ensures
        r == link::glast(s@, n as int),
        1 <= r <= n,
{
    if n >= 3 && grp_exec(s, n - 3) && alen_exec(s[n - 3]) == 3 {
        3
    } else if n >= 2 && grp_exec(s, n - 2) && alen_exec(s[n - 2]) == 2 {
        2
    } else {
        1
    }
}

/// [`link::gops`] of all of `s`, computed from the last slot back, as
/// [`link::gops`] reads it, then turned around; `None` only when memory
/// for the operations cannot be had.
#[allow(dead_code)]
fn gops_exec(s: &Vec<Op>) -> (r: Option<Vec<Op>>)
    ensures
        r matches Some(v) ==> v@ == link::gops(s@, s@.len() as int),
{
    let ghost g = link::gops(s@, s@.len() as int);
    let mut back: Vec<Op> = Vec::new();
    if try_reserve_exact(&mut back, s.len()).is_err() {
        return None;
    }
    let mut n = s.len();
    while n > 0
        invariant
            n <= s@.len(),
            back@.len() + n <= s@.len(),
            s@.len() <= spec_capacity(&back),
            back@.len() <= g.len(),
            link::gops(s@, n as int) == g.subrange(0, g.len() - back@.len()),
            forall|i: int| 0 <= i < back@.len() ==> #[trigger] back@[i] == g[g.len() - 1 - i],
        decreases n,
    {
        let l = glast_exec(s, n);
        let o = if l > 1 {
            s[n - l]
        } else {
            lift_exec(a64_exec(s[n - 1]))
        };
        let ghost h = g.subrange(0, g.len() - back@.len());
        assert(o == link::gop(s@, n as int));
        assert(h == link::gops(s@, n - l).push(o));
        assert(h.len() >= 1);
        assert(link::gops(s@, n - l) =~= g.subrange(0, g.len() - back@.len() - 1));
        assert(g[g.len() - 1 - back@.len()] == h[h.len() - 1]);
        push_within(&mut back, o);
        n -= l;
    }
    assert(link::gops(s@, 0) == Seq::<Op>::empty());
    let mut r: Vec<Op> = Vec::new();
    if try_reserve_exact(&mut r, back.len()).is_err() {
        return None;
    }
    let mut i = 0;
    while i < back.len()
        invariant
            i <= back@.len(),
            back@.len() == g.len(),
            r@.len() == i,
            back@.len() <= spec_capacity(&r),
            forall|i: int| 0 <= i < back@.len() ==> #[trigger] back@[i] == g[g.len() - 1 - i],
            forall|j: int| 0 <= j < i ==> #[trigger] r@[j] == g[j],
        decreases back@.len() - i,
    {
        let o = back[back.len() - 1 - i];
        push_within(&mut r, o);
        i += 1;
    }
    assert(r@ =~= g);
    Some(r)
}

/// The aarch64 words of `os`: each operation's lowering, encoded.
pub fn words(os: &Vec<Op>) -> (r: Vec<u32>)
    ensures
        r@.len() == os@.len(),
        forall|q: int| 0 <= q < os@.len() ==> #[trigger] r@[q] == enc(a64(os@[q])),
{
    let mut ws: Vec<u32> = Vec::with_capacity(os.len());
    let mut i: usize = 0;
    while i < os.len()
        invariant
            i <= os@.len(),
            ws@.len() == i,
            forall|q: int| 0 <= q < i ==> #[trigger] ws@[q] == enc(a64(os@[q])),
        decreases os@.len() - i,
    {
        ws.push(super::check::enc_exec(a64_exec(os[i])));
        i += 1;
    }
    ws
}

/// The aarch64 code of `os`: each operation's lowering ([`a64s`]), one
/// after another, its branch fields as they are.
pub open spec fn a64_code(os: Seq<Op>) -> Seq<Insn>
    decreases os.len(),
{
    if os.len() == 0 {
        Seq::empty()
    } else {
        a64_code(os.drop_last()) + a64s(os.last())
    }
}

/// The code of operations of one word each is each one's [`a64`].
pub proof fn lemma_code_unit(os: Seq<Op>)
    requires
        no_multi(os),
    ensures
        a64_code(os) == os.map_values(|o: Op| a64(o)),
    decreases os.len(),
{
    if os.len() > 0 {
        let d = os.drop_last();
        assert(no_multi(d)) by {
            assert forall|q: int| 0 <= q < d.len() implies !multi(#[trigger] d[q]) by {
                assert(d[q] == os[q]);
            }
        }
        lemma_code_unit(d);
        assert(!multi(os[os.len() - 1]));
        lemma_a64s(os.last());
        assert(a64_code(os) =~= os.map_values(|o: Op| a64(o)));
    } else {
        assert(a64_code(os) =~= os.map_values(|o: Op| a64(o)));
    }
}

/// The operations of the code `is`: each instruction's lift.
pub open spec fn lift_code(is: Seq<Insn>) -> Seq<Op> {
    is.map_values(|i: Insn| lift(i))
}

/// A lift's operations are each one word.
pub proof fn lemma_lift_code_one(is: Seq<Insn>)
    ensures
        no_multi(lift_code(is)),
{
    assert forall|q: int| 0 <= q < lift_code(is).len() implies !multi(#[trigger] lift_code(is)[q]) by {
        lemma_lift_one(is[q]);
    }
}

/// Every code of the subset is the lowering of its lift.
pub proof fn lemma_a64_code_lift(is: Seq<Insn>)
    ensures
        a64_code(lift_code(is)) == is,
{
    let os = lift_code(is);
    lemma_lift_code_one(is);
    lemma_code_unit(os);
    assert forall|q: int| 0 <= q < is.len() implies #[trigger] a64_code(os)[q] == is[q] by {
        lemma_a64_lift(is[q]);
    }
    assert(a64_code(os) =~= is);
}

// ---------------------------------------------------------------------
// The neutral meaning: registers, the last compare's operands and the pc,
// in operations. Loads read an arbitrary value, as `check::step`'s do.

/// Where a branch at `pc` goes when taken.
pub open spec fn ntarget(pc: int, o: Op) -> int {
    match o {
        Op::Jump { imm } => pc + simm(imm, 26),
        Op::Br { imm, .. } => pc + simm(imm, 19),
        Op::BrPos { imm, .. } => pc + simm(imm, 19),
        Op::BrW { imm, .. } => pc + simm(imm, 19),
        Op::BrX { imm, .. } => pc + simm(imm, 19),
        _ => pc + 1,
    }
}

/// `o` is a conditional branch.
pub open spec fn nis_cond(o: Op) -> bool {
    o is Br || o is BrPos || o is BrW || o is BrX
}

/// Whether the conditional branch `o` is taken from `m`.
pub open spec fn ntaken(m: Mach, o: Op) -> bool {
    match o {
        Op::Br { cond, .. } => match cond {
            Cond::Eq => m.fa == m.fb,
            Cond::Ne => m.fa != m.fb,
            Cond::Hs => m.fa >= m.fb,
            Cond::Lo => m.fa < m.fb,
            Cond::Hi => m.fa > m.fb,
            Cond::Ls => m.fa <= m.fb,
        },
        Op::BrPos { nz, .. } => (m.x[2] != 0) == nz,
        Op::BrW { r, nz, .. } => (w32(m.x[r as int]) != 0) == nz,
        Op::BrX { r, nz, .. } => (m.x[r as int] != 0) == nz,
        _ => false,
    }
}

/// The next operation after `o` from `m`: `None` for the return.
pub open spec fn nnext_pc(m: Mach, o: Op) -> Option<int> {
    match o {
        Op::Ret => None,
        Op::Jump { .. } => Some(ntarget(m.pc, o)),
        _ => if nis_cond(o) && ntaken(m, o) {
            Some(ntarget(m.pc, o))
        } else {
            Some(m.pc + 1)
        },
    }
}

/// The neutral meaning of `o` from `m`, a load reading `v` (a byte load
/// keeps its low 8 bits). `None` for the return.
pub open spec fn nstep(m: Mach, o: Op, v: int) -> Option<Mach> {
    match nnext_pc(m, o) {
        None => None,
        Some(pc) => {
            let x = m.x;
            let n = match o {
                Op::CmpPosLen => Mach { fa: x[2], fb: x[1], ..m },
                Op::CmpWImm { n, imm } => Mach { fa: w32(x[n as int]), fb: imm as int, ..m },
                Op::CmpTemps => Mach { fa: w32(x[10]), fb: w32(x[11]), ..m },
                Op::LoadUnit { t, .. } => Mach { x: x.update(t as int, v % 256), ..m },
                Op::LoadTable { t, .. } => Mach { x: x.update(t as int, v % 256), ..m },
                Op::IncPos => Mach { x: x.update(2, (x[2] + 1) % m64()), ..m },
                Op::PrevPos { t } => Mach { x: x.update(t as int, (x[2] - 1) % m64()), ..m },
                Op::SetW { t, imm } => Mach { x: x.update(t as int, imm as int), ..m },
                Op::Answer => Mach { x: x.update(0, x[6]), ..m },
                Op::MarkEnd => Mach { x: x.update(6, x[2]), ..m },
                Op::LoadPath { t, .. } => Mach { x: x.update(t as int, v % m64()), ..m },
                Op::UnitsLeft => Mach { x: x.update(10, (x[1] - x[2]) % m64()), ..m },
                Op::CmpLeft16 => Mach { fa: x[10], fb: 16, ..m },
                Op::VMaxToW => Mach { x: x.update(10, v % 0x1_0000_0000), ..m },
                Op::VMaskToX => Mach { x: x.update(10, v % m64()), ..m },
                Op::RevBits => Mach { x: x.update(10, v % m64()), ..m },
                Op::LeadZeros => Mach { x: x.update(10, v % 65), ..m },
                Op::AddPos16 => Mach { x: x.update(2, (x[2] + 16) % m64()), ..m },
                Op::AddPosQuarter => Mach { x: x.update(2, (x[2] + x[10] / 4) % m64()), ..m },
                Op::CmpEndNone => Mach { fa: x[6], fb: m64() - 1, ..m },
                Op::MarkTry => Mach { x: x.update(12, x[2]), ..m },
                Op::BackToTry => Mach { x: x.update(2, x[12]), ..m },
                Op::SetTries { imm } => Mach { x: x.update(13, imm as int), ..m },
                Op::DecTries => Mach { x: x.update(13, (w32(x[13]) - 1) % 0x1_0000_0000), ..m },
                Op::VMaskNarrow => Mach { x: x.update(10, v % m64()), ..m },
                Op::VFirst => Mach { x: x.update(10, v % 65).update(2, (x[2] + (v % 65) / 4) % m64()), ..m },
                _ => nstep_bt(m, o, v),
            };
            Some(Mach { pc, ..n })
        },
    }
}

/// [`nstep`]'s registers and flags for the backtracking profile's own
/// operations; `m` unchanged for every other operation. A load reads `v`.
#[verifier::opaque]
pub open spec fn nstep_bt(m: Mach, o: Op, v: int) -> Mach {
    let x = m.x;
    match o {
        Op::LoadBlk { t, .. } => Mach { x: x.update(t as int, v % m64()), ..m },
        Op::LoadFrame { t, .. } => Mach { x: x.update(t as int, v % m64()), ..m },
        Op::AddImm { d, n, imm } => Mach { x: x.update(d as int, (x[n as int] + imm) % m64()), ..m },
        Op::SubImm { d, n, imm } => Mach { x: x.update(d as int, (x[n as int] - imm) % m64()), ..m },
        Op::ChargeHeap { imm } => Mach { x: x.update(13, (x[13] - imm) % m64()), fa: x[13], fb: imm as int, ..m },
        Op::Mov { d, s } => Mach { x: x.update(d as int, x[s as int]), ..m },
        Op::AddReg { d, n, m: r } => Mach { x: x.update(d as int, (x[n as int] + x[r as int]) % m64()), ..m },
        Op::CmpReg { n, m: r } => Mach { fa: x[n as int], fb: x[r as int], ..m },
        Op::ChargeCalls { imm } => Mach {
            x: x.update(8, (w32(x[8]) - imm) % 0x1_0000_0000),
            fa: w32(x[8]),
            fb: imm as int,
            ..m
        },
        Op::FrameAlign => Mach { x: x.update(9, x[16] % 8), ..m },
        _ => m,
    }
}

/// The lowering branches as the operation does: the same next pc from
/// every state.
pub proof fn lemma_a64_next_pc(m: Mach, o: Op)
    ensures
        next_pc(m, a64(o)) == nnext_pc(m, o),
{
    match o {
        Op::Entry => {},
        Op::Ret => {},
        Op::Jump { .. } => {},
        Op::Br { .. } => {},
        Op::BrPos { .. } => {},
        Op::BrW { .. } => {},
        Op::BrX { .. } => {},
        Op::CmpPosLen => {},
        Op::CmpWImm { .. } => {},
        Op::CmpTemps => {},
        Op::CmpReg { .. } => {},
        Op::LoadUnit { .. } => {},
        Op::LoadTable { .. } => {},
        Op::IncPos => {},
        Op::PrevPos { .. } => {},
        Op::SetW { .. } => {},
        Op::Answer => {},
        Op::MarkEnd => {},
        Op::StorePos { .. } => {},
        Op::LoadPath { .. } => {},
        Op::StoreOut { .. } => {},
        Op::StorePath { .. } => {},
        Op::UnitsLeft => {},
        Op::CmpLeft16 => {},
        Op::VLoad => {},
        Op::VConst { .. } => {},
        Op::VConstPair { .. } => {},
        Op::VSub { .. } => {},
        Op::VAtLeast { .. } => {},
        Op::VAbove { .. } => {},
        Op::VOr => {},
        Op::VAnd => {},
        Op::VMax => {},
        Op::VMaxToW => {},
        Op::VNarrow => {},
        Op::VMaskToX => {},
        Op::RevBits => {},
        Op::LeadZeros => {},
        Op::AddPos16 => {},
        Op::AddPosQuarter => {},
        Op::CmpEndNone => {},
        Op::MarkTry => {},
        Op::BackToTry => {},
        Op::SetTries { .. } => {},
        Op::DecTries => {},
        Op::LoadBlk { .. } => {},
        Op::StoreBlk { .. } => {},
        Op::StoreFrame { .. } => {},
        Op::LoadFrame { .. } => {},
        Op::AddImm { .. } => {},
        Op::SubImm { .. } => {},
        Op::AddReg { .. } => {},
        Op::Mov { .. } => {},
        Op::ChargeHeap { .. } => {},
        Op::ChargeCalls { .. } => {},
        Op::VRange { .. } => {},
        Op::VMaskNarrow => {},
        Op::VFirst => {},
        Op::FrameAlign => {},
    }
}

/// The aarch64 lowering refines the neutral meaning, operation by
/// operation: the instruction `a64(o)` run from `m` (S-jit-2) is `o` run
/// from `m`, every register, both compare operands and the pc alike.
pub proof fn lemma_a64_step(m: Mach, o: Op, v: int)
    requires
        !multi(o),
    ensures
        step(m, a64(o), v) == nstep(m, o, v),
{
    lemma_a64_next_pc(m, o);
    reveal(step_bt);
    reveal(nstep_bt);
    match o {
        Op::Entry => {},
        Op::Ret => {},
        Op::Jump { .. } => {},
        Op::Br { .. } => {},
        Op::BrPos { .. } => {},
        Op::BrW { .. } => {},
        Op::BrX { .. } => {},
        Op::CmpPosLen => {},
        Op::CmpWImm { .. } => {},
        Op::CmpTemps => {},
        Op::CmpReg { .. } => {},
        Op::LoadUnit { .. } => {},
        Op::LoadTable { .. } => {},
        Op::IncPos => {},
        Op::PrevPos { .. } => {},
        Op::SetW { .. } => {},
        Op::Answer => {},
        Op::MarkEnd => {},
        Op::StorePos { .. } => {},
        Op::LoadPath { .. } => {},
        Op::StoreOut { .. } => {},
        Op::StorePath { .. } => {},
        Op::UnitsLeft => {},
        Op::CmpLeft16 => {},
        Op::VLoad => {},
        Op::VConst { .. } => {},
        Op::VConstPair { .. } => {},
        Op::VSub { .. } => {},
        Op::VAtLeast { .. } => {},
        Op::VAbove { .. } => {},
        Op::VOr => {},
        Op::VAnd => {},
        Op::VMax => {},
        Op::VMaxToW => {},
        Op::VNarrow => {},
        Op::VMaskToX => {},
        Op::RevBits => {},
        Op::LeadZeros => {},
        Op::AddPos16 => {},
        Op::AddPosQuarter => {},
        Op::CmpEndNone => {},
        Op::MarkTry => {},
        Op::BackToTry => {},
        Op::SetTries { .. } => {},
        Op::DecTries => {},
        Op::LoadBlk { .. } => {},
        Op::StoreBlk { .. } => {},
        Op::StoreFrame { .. } => {},
        Op::LoadFrame { .. } => {},
        Op::AddImm { .. } => {},
        Op::SubImm { .. } => {},
        Op::AddReg { .. } => {},
        Op::Mov { .. } => {},
        Op::ChargeHeap { .. } => {},
        Op::ChargeCalls { .. } => {},
        Op::VRange { .. } => {},
        Op::VMaskNarrow => {},
        Op::VFirst => {},
        Op::FrameAlign => {},
    }
}

/// `k` operations of `os` from `m`, the `j`-th load reading `vs[j]`:
/// `None` once it returns or leaves the code.
pub open spec fn nrun(os: Seq<Op>, m: Mach, vs: Seq<int>, k: nat) -> Option<Mach>
    decreases k,
{
    if k == 0 {
        Some(m)
    } else {
        match nrun(os, m, vs, (k - 1) as nat) {
            None => None,
            Some(p) => if 0 <= p.pc < os.len() {
                nstep(p, os[p.pc], vs[(k - 1) as int])
            } else {
                None
            },
        }
    }
}

/// `n` copies of `v`: the values the words of an operation's lowering
/// read, all its own.
pub open spec fn vrep(v: int, n: int) -> Seq<int> {
    Seq::new(n as nat, |j: int| v)
}

/// A vector form of a vector operation's lowering moves only the pc.
proof fn lemma_word_vec(m: Mach, i: Insn, v: int)
    requires
        i is VSub || i is VCmhs || i is VCmhi || i is VOrr || i is VAnd || i is Umaxv || i is Shrn,
    ensures
        step(m, i, v) == Some(Mach { pc: m.pc + 1, ..m }),
{
}

/// [`lemma_a64_steps`] for a range: the vector forms move only the pc.
#[verifier::spinoff_prover]
proof fn lemma_steps_range(is: Seq<Insn>, m: Mach, k: u32, exit: bool, v: int)
    requires
        0 <= m.pc,
        m.pc + alen(Op::VRange { k, exit }) <= is.len(),
        forall|i: int| 0 <= i < alen(Op::VRange { k, exit }) ==> is[m.pc + i] == #[trigger] a64s(Op::VRange { k, exit })[i],
    ensures
        run(is, m, vrep(v, alen(Op::VRange { k, exit })), alen(Op::VRange { k, exit }) as nat) == Some(
            Mach { pc: m.pc + alen(Op::VRange { k, exit }), ..m },
        ),
{
    let o = Op::VRange { k, exit };
    let a = alen(o);
    let vs = vrep(v, a);
    let w = a64s(o);
    assert(is[m.pc + 0] == w[0]);
    assert(is[m.pc + 1] == w[1]);
    assert(vs[0] == v && vs[1] == v);
    lemma_word_vec(m, w[0], v);
    let m1 = Mach { pc: m.pc + 1, ..m };
    lemma_word_vec(m1, w[1], v);
    let m2 = Mach { pc: m.pc + 2, ..m };
    assert(run(is, m, vs, 0) == Some(m));
    assert(run(is, m, vs, 1) == Some(m1));
    assert(run(is, m, vs, 2) == Some(m2));
    if k != 0 {
        assert(is[m.pc + 2] == w[2]);
        assert(vs[2] == v);
        lemma_word_vec(m2, w[2], v);
        assert(run(is, m, vs, 3) == Some(Mach { pc: m.pc + 3, ..m }));
    }
}

/// [`lemma_a64_steps`] for the narrowed mask: `shrn` moves only the pc,
/// and `fmov` writes x10 with `v`.
#[verifier::spinoff_prover]
proof fn lemma_steps_mnarrow(is: Seq<Insn>, m: Mach, v: int)
    requires
        0 <= m.pc,
        m.pc + 2 <= is.len(),
        is[m.pc] == Insn::Shrn,
        is[m.pc + 1] == Insn::FmovX10,
    ensures
        run(is, m, vrep(v, 2), 2) == Some(Mach { pc: m.pc + 2, ..nstep(m, Op::VMaskNarrow, v)->0 }),
{
    let vs = vrep(v, 2);
    assert(vs[0] == v && vs[1] == v);
    let m1 = Mach { pc: m.pc + 1, ..m };
    assert(step(m, Insn::Shrn, v) == Some(m1));
    assert(run(is, m, vs, 0) == Some(m));
    assert(run(is, m, vs, 1) == Some(m1));
    let m2 = Mach { x: m.x.update(10, v % m64()), pc: m.pc + 2, ..m };
    assert(step(m1, Insn::FmovX10, v) == Some(m2));
    assert(run(is, m, vs, 2) == Some(m2));
}

/// [`lemma_a64_steps`] for the first lane: `rbit` and `clz` write x10,
/// the last with `v`, and the add moves the position by a quarter of it.
#[verifier::spinoff_prover]
proof fn lemma_steps_first(is: Seq<Insn>, m: Mach, v: int)
    requires
        m.x.len() == 32,
        0 <= m.pc,
        m.pc + 3 <= is.len(),
        is[m.pc] == Insn::Rbit,
        is[m.pc + 1] == Insn::Clz,
        is[m.pc + 2] == Insn::AddX2Lsr,
    ensures
        run(is, m, vrep(v, 3), 3) == Some(Mach { pc: m.pc + 3, ..nstep(m, Op::VFirst, v)->0 }),
{
    let vs = vrep(v, 3);
    assert(vs[0] == v && vs[1] == v && vs[2] == v);
    let x = m.x;
    let x1 = x.update(10, v % m64());
    let x2 = x1.update(10, v % 65);
    let m1 = Mach { x: x1, pc: m.pc + 1, ..m };
    let m2 = Mach { x: x2, pc: m.pc + 2, ..m };
    assert(step(m, Insn::Rbit, v) == Some(m1));
    assert(run(is, m, vs, 0) == Some(m));
    assert(run(is, m, vs, 1) == Some(m1));
    assert(step(m1, Insn::Clz, v) == Some(m2));
    assert(run(is, m, vs, 2) == Some(m2));
    assert(x2[2] == x[2] && x2[10] == v % 65);
    let x3 = x2.update(2, (x[2] + (v % 65) / 4) % m64());
    let m3 = Mach { x: x3, pc: m.pc + 3, ..m };
    assert(step(m2, Insn::AddX2Lsr, v) == Some(m3));
    assert(run(is, m, vs, 3) == Some(m3));
    assert(x3 =~= x.update(10, v % 65).update(2, (x[2] + (v % 65) / 4) % m64()));
}

/// The aarch64 lowering of a vector operation of more than one word
/// ([`multi`]) refines its meaning: its words ([`a64s`]), run from `m` at
/// the first, each reading `v`, are `o` run from `m`, at the word past
/// them.
pub proof fn lemma_a64_steps(is: Seq<Insn>, m: Mach, o: Op, v: int)
    requires
        multi(o),
        m.x.len() == 32,
        0 <= m.pc,
        m.pc + alen(o) <= is.len(),
        forall|i: int| 0 <= i < alen(o) ==> is[m.pc + i] == #[trigger] a64s(o)[i],
    ensures
        run(is, m, vrep(v, alen(o)), alen(o) as nat) == Some(Mach { pc: m.pc + alen(o), ..nstep(m, o, v)->0 }),
{
    assert(is[m.pc + 0] == a64s(o)[0]);
    assert(is[m.pc + 1] == a64s(o)[1]);
    match o {
        Op::VRange { k, exit } => {
            lemma_steps_range(is, m, k, exit, v);
            reveal(nstep_bt);
        },
        Op::VFirst => {
            assert(is[m.pc + 2] == a64s(o)[2]);
            lemma_steps_first(is, m, v);
        },
        _ => lemma_steps_mnarrow(is, m, v),
    }
}

/// [`nstep`] keeps the register file's size.
#[verifier::spinoff_prover]
pub proof fn lemma_nstep_len(m: Mach, o: Op, v: int)
    ensures
        nstep(m, o, v) matches Some(n) ==> n.x.len() == m.x.len(),
{
    reveal(nstep_bt);
}

/// [`nrun`] keeps the register file's size.
pub proof fn lemma_nrun_len(os: Seq<Op>, m: Mach, vs: Seq<int>, k: nat)
    ensures
        nrun(os, m, vs, k) matches Some(n) ==> n.x.len() == m.x.len(),
    decreases k,
{
    if k > 0 {
        lemma_nrun_len(os, m, vs, (k - 1) as nat);
        if let Some(p) = nrun(os, m, vs, (k - 1) as nat) {
            if 0 <= p.pc < os.len() {
                lemma_nstep_len(p, os[p.pc], vs[(k - 1) as int]);
            }
        }
    }
}

/// The operations' code, each operation of one word lowered on its own
/// ([`a64_code`]), runs as the operations do (S-jit-2's `check::run`): the
/// same state after every step.
pub proof fn lemma_code_run(os: Seq<Op>, m: Mach, vs: Seq<int>, k: nat)
    requires
        no_multi(os),
    ensures
        run(a64_code(os), m, vs, k) == nrun(os, m, vs, k),
    decreases k,
{
    lemma_code_unit(os);
    if k > 0 {
        lemma_code_run(os, m, vs, (k - 1) as nat);
        if let Some(p) = nrun(os, m, vs, (k - 1) as nat) {
            if 0 <= p.pc < os.len() {
                assert(a64_code(os)[p.pc] == a64(os[p.pc]));
                lemma_a64_step(p, os[p.pc], vs[(k - 1) as int]);
            }
        }
    }
}

// ---------------------------------------------------------------------
// Positions: a branch's offset field counts operations, and the
// lowering places each operation at its first word.

/// The aarch64 words `o` lowers to (the per-operation length table): two
/// or three for a vector operation of more than one ([`multi`]), one for
/// every other.
pub open spec fn alen(o: Op) -> int {
    match o {
        Op::VRange { k, .. } => if k == 0 {
            2
        } else {
            3
        },
        Op::VMaskNarrow => 2,
        Op::VFirst => 3,
        _ => 1,
    }
}

/// [`alen`]'s range: one word exactly for an operation that is not
/// [`multi`].
pub proof fn lemma_alen(o: Op)
    ensures
        1 <= alen(o) <= 3,
        (alen(o) == 1) == !multi(o),
{
}

/// The word operation `q` of `os` starts at: the words of the operations
/// before it ([`alen`]). Past either end of the code, a word an operation:
/// a branch's target there is placed too.
pub open spec fn pos(os: Seq<Op>, q: int) -> int
    decreases (if q > 0 {
        q
    } else {
        0
    }),
{
    if q <= 0 {
        q
    } else if q > os.len() {
        pos(os, os.len() as int) + (q - os.len())
    } else {
        pos(os, q - 1) + alen(os[q - 1])
    }
}

/// The words of the code `os` lowers to: [`pos`] at its end.
pub open spec fn wlen(os: Seq<Op>) -> int {
    pos(os, os.len() as int)
}

/// [`pos`] a step at a time: a word an operation before the code and past
/// it, and an operation's words within it.
pub proof fn lemma_pos(os: Seq<Op>, q: int)
    ensures
        q <= 0 ==> pos(os, q) == q,
        0 <= q < os.len() ==> pos(os, q + 1) == pos(os, q) + alen(os[q]),
        q >= os.len() ==> pos(os, q + 1) == pos(os, q) + 1,
        q >= os.len() ==> pos(os, q) == wlen(os) + (q - os.len()),
{
    if q >= os.len() && q > os.len() {
        assert(pos(os, q) == wlen(os) + (q - os.len()));
    }
}

/// [`pos`] rises by at least a word an operation.
pub proof fn lemma_pos_mono(os: Seq<Op>, a: int, b: int)
    requires
        a <= b,
    ensures
        pos(os, a) + (b - a) <= pos(os, b),
    decreases b - a,
{
    if a < b {
        lemma_pos_mono(os, a, b - 1);
        lemma_pos(os, b - 1);
        lemma_pos(os, b);
        if 0 <= b - 1 < os.len() {
            lemma_alen(os[b - 1]);
        }
    }
}

/// An operation's word is in the code exactly when the operation is.
pub proof fn lemma_pos_in(os: Seq<Op>, q: int)
    ensures
        (0 <= pos(os, q) < wlen(os)) == (0 <= q < os.len()),
        0 <= q <= os.len() ==> 0 <= pos(os, q) <= wlen(os),
{
    lemma_pos(os, q);
    lemma_pos(os, 0);
    if q >= 0 {
        lemma_pos_mono(os, 0, q);
    }
    if q <= os.len() {
        lemma_pos_mono(os, q, os.len() as int);
    } else {
        lemma_pos_mono(os, os.len() as int, q);
    }
}

/// With every operation one word, an operation's position is its index.
pub proof fn lemma_pos_unit(os: Seq<Op>, q: int)
    requires
        no_multi(os),
    ensures
        pos(os, q) == q,
    decreases (if q > 0 {
        q
    } else {
        0
    }),
{
    if q > os.len() {
        lemma_pos_unit(os, os.len() as int);
    } else if q > 0 {
        lemma_pos_unit(os, q - 1);
        lemma_alen(os[q - 1]);
    }
}

/// `m` with its pc, an operation's index in `os`, at that operation's
/// word.
pub open spec fn at_word(os: Seq<Op>, m: Mach) -> Mach {
    Mach { pc: pos(os, m.pc), ..m }
}

/// `o`'s branch offset fits its field, as `check::wf` and `check::wf_bt`
/// ask of the branch it lowers to.
pub open spec fn nwf(o: Op) -> bool {
    match o {
        Op::Jump { imm } => imm < 0x400_0000,
        Op::Br { imm, .. } => imm < 0x8_0000,
        Op::BrPos { imm, .. } => imm < 0x8_0000,
        Op::BrW { imm, .. } => imm < 0x8_0000,
        Op::BrX { imm, .. } => imm < 0x8_0000,
        _ => true,
    }
}

/// The signed word distance `d` fits a `bits`-bit offset field.
pub open spec fn dfits(d: int, bits: nat) -> bool {
    -(pow2(bits) / 2) <= d < pow2(bits) / 2
}

/// Operation `q` of `os` placed: a branch's distance in words, from its
/// word to its target operation's, fits its field.
pub open spec fn nfits(os: Seq<Op>, q: int) -> bool {
    match os[q] {
        Op::Jump { imm } => dfits(pos(os, q + simm(imm, 26)) - pos(os, q), 26),
        Op::Br { imm, .. } => dfits(pos(os, q + simm(imm, 19)) - pos(os, q), 19),
        Op::BrPos { imm, .. } => dfits(pos(os, q + simm(imm, 19)) - pos(os, q), 19),
        Op::BrW { imm, .. } => dfits(pos(os, q + simm(imm, 19)) - pos(os, q), 19),
        Op::BrX { imm, .. } => dfits(pos(os, q + simm(imm, 19)) - pos(os, q), 19),
        _ => true,
    }
}

/// Every operation of `os` is [`nwf`], and its branch placed fits
/// ([`nfits`]).
pub open spec fn nwf_code(os: Seq<Op>) -> bool {
    forall|q: int| 0 <= q < os.len() ==> nwf(#[trigger] os[q]) && nfits(os, q)
}

/// An operation whose lowering is well formed is [`nwf`].
pub proof fn lemma_nwf(o: Op)
    requires
        super::check::wf(a64(o)) || super::check::wf_bt(a64(o)),
    ensures
        nwf(o),
{
}

/// The `bits`-bit offset field of the signed word distance `d`.
pub open spec fn fld(d: int, bits: nat) -> u32 {
    (d % pow2(bits)) as u32
}

/// A field read as a distance and written back is itself.
pub proof fn lemma_fld_simm(imm: u32, bits: nat)
    requires
        bits == 19 || bits == 26,
        imm < pow2(bits),
    ensures
        fld(simm(imm, bits), bits) == imm,
{
    super::check::lemma_pow2();
    let p = pow2(bits);
    if imm as int >= p / 2 {
        assert((imm as int - p) % p == imm as int);
    } else {
        assert((imm as int) % p == imm as int);
    }
}

/// A field read as a distance fits the field.
pub proof fn lemma_simm_fits(imm: u32, bits: nat)
    requires
        bits == 19 || bits == 26,
        imm < pow2(bits),
    ensures
        dfits(simm(imm, bits), bits),
{
    super::check::lemma_pow2();
}

/// A distance that fits, written as a field and read back, is itself.
pub proof fn lemma_simm_fld(d: int, bits: nat)
    requires
        bits == 19 || bits == 26,
        dfits(d, bits),
    ensures
        simm(fld(d, bits), bits) == d,
{
    super::check::lemma_pow2();
    let p = pow2(bits);
    if d >= 0 {
        assert(d % p == d);
    } else {
        assert(d % p == d + p);
    }
}

/// Operation `q` of `os` lowered at its word ([`pos`]): [`a64`], with a
/// branch's offset field the words from its own word to its target
/// operation's.
pub open spec fn a64_at(os: Seq<Op>, q: int) -> Insn {
    let w = pos(os, q);
    match os[q] {
        Op::Jump { imm } => Insn::B { imm: fld(pos(os, q + simm(imm, 26)) - w, 26) },
        Op::Br { cond, imm } => Insn::BCond { cond, imm: fld(pos(os, q + simm(imm, 19)) - w, 19) },
        Op::BrPos { nz, imm } => Insn::CbX2 { nz, imm: fld(pos(os, q + simm(imm, 19)) - w, 19) },
        Op::BrW { r, nz, imm } => Insn::CbW { r, nz, imm: fld(pos(os, q + simm(imm, 19)) - w, 19) },
        Op::BrX { r, nz, imm } => Insn::CbX { r, nz, imm: fld(pos(os, q + simm(imm, 19)) - w, 19) },
        o => a64(o),
    }
}

/// Operation `q` of `os` lowered at its word, every word: [`a64_at`] for
/// an operation of one word, its [`a64s`] for a vector operation of more
/// (which has no branch field).
pub open spec fn a64_ats(os: Seq<Op>, q: int) -> Seq<Insn> {
    if multi(os[q]) {
        a64s(os[q])
    } else {
        seq![a64_at(os, q)]
    }
}

/// The first `n` operations of `os`, placed ([`a64_ats`]).
pub open spec fn placed_to(os: Seq<Op>, n: int) -> Seq<Insn>
    decreases (if n > 0 {
        n
    } else {
        0
    }),
{
    if n <= 0 {
        Seq::empty()
    } else {
        placed_to(os, n - 1) + a64_ats(os, n - 1)
    }
}

/// The aarch64 code of `os`, placed: each operation lowered at its word
/// ([`a64_ats`]), its [`alen`] words.
pub open spec fn a64_placed(os: Seq<Op>) -> Seq<Insn> {
    placed_to(os, os.len() as int)
}

/// An operation placed is its [`alen`] words, the first [`a64_at`].
pub proof fn lemma_a64_ats(os: Seq<Op>, q: int)
    requires
        0 <= q < os.len(),
    ensures
        a64_ats(os, q).len() == alen(os[q]),
        a64_ats(os, q)[0] == a64_at(os, q),
        multi(os[q]) ==> a64_ats(os, q) == a64s(os[q]),
{
    lemma_a64s(os[q]);
}

/// The first `n` operations placed hold each one's words at its word.
pub proof fn lemma_placed_to(os: Seq<Op>, n: int)
    requires
        0 <= n <= os.len(),
    ensures
        placed_to(os, n).len() == pos(os, n),
        forall|q: int, j: int|
            0 <= q < n && 0 <= j < alen(os[q]) ==> #[trigger] placed_to(os, n)[pos(os, q) + j] == #[trigger] a64_ats(os, q)[j],
    decreases n,
{
    lemma_pos(os, 0);
    if n > 0 {
        lemma_placed_to(os, n - 1);
        lemma_pos(os, n - 1);
        lemma_a64_ats(os, n - 1);
        let a = placed_to(os, n - 1);
        let b = a64_ats(os, n - 1);
        assert forall|q: int, j: int| 0 <= q < n && 0 <= j < alen(os[q]) implies #[trigger] placed_to(os, n)[pos(os, q) + j]
            == #[trigger] a64_ats(os, q)[j] by {
            if q < n - 1 {
                lemma_pos(os, q);
                lemma_pos_mono(os, q + 1, n - 1);
                lemma_pos_in(os, q);
                assert(placed_to(os, n)[pos(os, q) + j] == a[pos(os, q) + j]);
            } else {
                assert(placed_to(os, n)[pos(os, q) + j] == b[j]);
            }
        }
    }
}

/// The placed code is [`wlen`] words.
pub proof fn lemma_placed_len(os: Seq<Op>)
    ensures
        a64_placed(os).len() == wlen(os),
{
    lemma_placed_to(os, os.len() as int);
}

/// The placed code is [`wlen`] words, each operation's at its word.
pub proof fn lemma_placed_word(os: Seq<Op>, q: int, j: int)
    requires
        0 <= q < os.len(),
        0 <= j < alen(os[q]),
    ensures
        a64_placed(os).len() == wlen(os),
        0 <= pos(os, q) + j < wlen(os),
        a64_placed(os)[pos(os, q) + j] == a64_ats(os, q)[j],
{
    lemma_placed_to(os, os.len() as int);
    lemma_pos(os, q);
    lemma_pos_in(os, q);
    lemma_pos_in(os, q + 1);
}

/// Placed, the lowering of [`nwf`] operations of one word each is each
/// one's own: a branch's distance in words is its distance in operations.
pub proof fn lemma_a64_placed(os: Seq<Op>)
    requires
        nwf_code(os),
        no_multi(os),
    ensures
        a64_placed(os) == a64_code(os),
        forall|q: int| 0 <= q < os.len() ==> #[trigger] a64_at(os, q) == a64(os[q]),
{
    super::check::lemma_pow2();
    lemma_code_unit(os);
    lemma_placed_to(os, os.len() as int);
    lemma_pos_unit(os, os.len() as int);
    assert forall|q: int| 0 <= q < os.len() implies #[trigger] a64_at(os, q) == a64(os[q]) by {
        assert(nwf(os[q]));
        lemma_pos_unit(os, q);
        match os[q] {
            Op::Jump { imm } => {
                lemma_pos_unit(os, q + simm(imm, 26));
                lemma_fld_simm(imm, 26);
            },
            Op::Br { imm, .. } => {
                lemma_pos_unit(os, q + simm(imm, 19));
                lemma_fld_simm(imm, 19);
            },
            Op::BrPos { imm, .. } => {
                lemma_pos_unit(os, q + simm(imm, 19));
                lemma_fld_simm(imm, 19);
            },
            Op::BrW { imm, .. } => {
                lemma_pos_unit(os, q + simm(imm, 19));
                lemma_fld_simm(imm, 19);
            },
            Op::BrX { imm, .. } => {
                lemma_pos_unit(os, q + simm(imm, 19));
                lemma_fld_simm(imm, 19);
            },
            _ => {},
        }
    }
    assert forall|q: int| 0 <= q < os.len() implies #[trigger] a64_placed(os)[q] == a64_code(os)[q] by {
        lemma_pos_unit(os, q);
        lemma_a64_ats(os, q);
        assert(a64_placed(os)[pos(os, q) + 0] == a64_ats(os, q)[0]);
    }
    assert(a64_placed(os) =~= a64_code(os));
}

/// Operations of one word each are [`nwf_code`] when each is [`nwf`]:
/// placed, a branch's distance in words is its field's.
pub proof fn lemma_nwf_unit(os: Seq<Op>)
    requires
        no_multi(os),
        forall|q: int| 0 <= q < os.len() ==> nwf(#[trigger] os[q]),
    ensures
        nwf_code(os),
{
    super::check::lemma_pow2();
    assert forall|q: int| 0 <= q < os.len() implies nwf(#[trigger] os[q]) && nfits(os, q) by {
        lemma_pos_unit(os, q);
        match os[q] {
            Op::Jump { imm } => {
                lemma_pos_unit(os, q + simm(imm, 26));
                lemma_simm_fits(imm, 26);
            },
            Op::Br { imm, .. } => {
                lemma_pos_unit(os, q + simm(imm, 19));
                lemma_simm_fits(imm, 19);
            },
            Op::BrPos { imm, .. } => {
                lemma_pos_unit(os, q + simm(imm, 19));
                lemma_simm_fits(imm, 19);
            },
            Op::BrW { imm, .. } => {
                lemma_pos_unit(os, q + simm(imm, 19));
                lemma_simm_fits(imm, 19);
            },
            Op::BrX { imm, .. } => {
                lemma_pos_unit(os, q + simm(imm, 19));
                lemma_simm_fits(imm, 19);
            },
            _ => {},
        }
    }
}

/// An operation of one word, placed, runs as the operation: the
/// instruction at its word ([`a64_at`]) run from the operation's state
/// there is the operation run, at the next operation's word.
#[verifier::spinoff_prover]
pub proof fn lemma_placed_step(os: Seq<Op>, p: Mach, v: int)
    requires
        nwf_code(os),
        0 <= p.pc < os.len(),
        !multi(os[p.pc]),
    ensures
        step(at_word(os, p), a64_at(os, p.pc), v) == match nstep(p, os[p.pc], v) {
            None => None::<Mach>,
            Some(n) => Some(at_word(os, n)),
        },
{
    let q = p.pc;
    let o = os[q];
    lemma_a64_step(p, o, v);
    lemma_pos(os, q);
    lemma_alen(o);
    assert(nfits(os, q));
    reveal(step_bt);
    reveal(nstep_bt);
    match o {
        Op::Jump { imm } => lemma_simm_fld(pos(os, q + simm(imm, 26)) - pos(os, q), 26),
        Op::Br { imm, .. } => lemma_simm_fld(pos(os, q + simm(imm, 19)) - pos(os, q), 19),
        Op::BrPos { imm, .. } => lemma_simm_fld(pos(os, q + simm(imm, 19)) - pos(os, q), 19),
        Op::BrW { imm, .. } => lemma_simm_fld(pos(os, q + simm(imm, 19)) - pos(os, q), 19),
        Op::BrX { imm, .. } => lemma_simm_fld(pos(os, q + simm(imm, 19)) - pos(os, q), 19),
        _ => {},
    }
}

/// One operation of `os`, placed: its words, run from its word each
/// reading `v`, are the operation run, at the next operation's word.
pub proof fn lemma_placed_op(os: Seq<Op>, p: Mach, v: int)
    requires
        nwf_code(os),
        0 <= p.pc < os.len(),
        p.x.len() == 32,
    ensures
        run(a64_placed(os), at_word(os, p), vrep(v, alen(os[p.pc])), alen(os[p.pc]) as nat) == match nstep(
            p,
            os[p.pc],
            v,
        ) {
            None => None::<Mach>,
            Some(n) => Some(at_word(os, n)),
        },
{
    let q = p.pc;
    let o = os[q];
    let is = a64_placed(os);
    lemma_a64_ats(os, q);
    lemma_placed_word(os, q, 0);
    lemma_pos(os, q);
    lemma_alen(o);
    if multi(o) {
        assert forall|i: int| 0 <= i < alen(o) implies is[pos(os, q) + i] == #[trigger] a64s(o)[i] by {
            lemma_placed_word(os, q, i);
        }
        lemma_placed_word(os, q, alen(o) - 1);
        lemma_a64_steps(is, at_word(os, p), o, v);
        match o {
            Op::VRange { .. } => reveal(nstep_bt),
            _ => {},
        }
    } else {
        lemma_placed_step(os, p, v);
        let vs = vrep(v, 1);
        assert(vs[0] == v);
        assert(run(is, at_word(os, p), vs, 0) == Some(at_word(os, p)));
        assert(is[pos(os, q)] == a64_at(os, q));
    }
}

/// [`check::run`](super::check::run) reads only its first `k` values.
pub proof fn lemma_run_prefix(is: Seq<Insn>, m: Mach, a: Seq<int>, b: Seq<int>, k: nat)
    requires
        forall|i: int| 0 <= i < k ==> a[i] == b[i],
    ensures
        run(is, m, a, k) == run(is, m, b, k),
    decreases k,
{
    if k > 0 {
        lemma_run_prefix(is, m, a, b, (k - 1) as nat);
        assert(a[(k - 1) as int] == b[(k - 1) as int]);
    }
}

/// Running `j` steps, then `k` with the values after the first `j`, is
/// running `j + k`.
pub proof fn lemma_run_split(is: Seq<Insn>, m: Mach, vs: Seq<int>, j: nat, k: nat)
    requires
        j + k <= vs.len(),
    ensures
        run(is, m, vs, j + k) == match run(is, m, vs, j) {
            None => None::<Mach>,
            Some(p) => run(is, p, vs.subrange(j as int, vs.len() as int), k),
        },
    decreases k,
{
    if k > 0 {
        lemma_run_split(is, m, vs, j, (k - 1) as nat);
        assert((j + k - 1) as nat == j + (k - 1) as nat);
        assert(vs.subrange(j as int, vs.len() as int)[(k - 1) as int] == vs[(j + k - 1) as int]);
    }
}

/// The values the words of the first `k` operations [`nrun`] runs read:
/// each operation's words all read its value.
pub open spec fn wvs(os: Seq<Op>, m: Mach, vs: Seq<int>, k: nat) -> Seq<int>
    decreases k,
{
    if k == 0 {
        Seq::empty()
    } else {
        match nrun(os, m, vs, (k - 1) as nat) {
            Some(p) => if 0 <= p.pc < os.len() {
                wvs(os, m, vs, (k - 1) as nat) + vrep(vs[(k - 1) as int], alen(os[p.pc]))
            } else {
                wvs(os, m, vs, (k - 1) as nat)
            },
            None => wvs(os, m, vs, (k - 1) as nat),
        }
    }
}

/// The placed code runs as the operations do (S-jit-2's `check::run`):
/// from an operation's word, through the words of the first `k`
/// operations the run reaches, each reading its operation's value
/// ([`wvs`]), at least a word an operation, the state is the operations'
/// at its operation's word. A state of 32 registers, as every run starts
/// from: `VFirst`'s words write x10 twice.
pub proof fn lemma_a64_run(os: Seq<Op>, m: Mach, vs: Seq<int>, k: nat)
    requires
        nwf_code(os),
        m.x.len() == 32,
    ensures
        nrun(os, m, vs, k) matches Some(n) ==> k <= wvs(os, m, vs, k).len() && run(
            a64_placed(os),
            at_word(os, m),
            wvs(os, m, vs, k),
            wvs(os, m, vs, k).len() as nat,
        ) == Some(at_word(os, n)),
    decreases k,
{
    if k > 0 {
        lemma_a64_run(os, m, vs, (k - 1) as nat);
        lemma_nrun_len(os, m, vs, (k - 1) as nat);
        if let Some(p) = nrun(os, m, vs, (k - 1) as nat) {
            if 0 <= p.pc < os.len() {
                let is = a64_placed(os);
                let o = os[p.pc];
                let v = vs[(k - 1) as int];
                let w1 = wvs(os, m, vs, (k - 1) as nat);
                let w2 = wvs(os, m, vs, k);
                let a = alen(o);
                lemma_alen(o);
                assert(w2 == w1 + vrep(v, a));
                lemma_run_prefix(is, at_word(os, m), w1, w2, w1.len() as nat);
                lemma_run_split(is, at_word(os, m), w2, w1.len() as nat, a as nat);
                assert(w2.subrange(w1.len() as int, w2.len() as int) =~= vrep(v, a));
                assert(w1.len() as nat + a as nat == w2.len() as nat);
                lemma_placed_op(os, p, v);
            }
        }
    }
}

// ---------------------------------------------------------------------
// The flags rule: a `Br` reads the last compare's operands (the flags).
// The compares and the charges write them; every other operation may
// clobber them on some architecture (x86's `test`, `add`, `sub`, `shr`,
// `bsf` and `lzcnt` do), so the flags are live only from a writer through
// `Br`s alone. aarch64 clobbers none, so its lowering keeps the flags
// whether live or not; another architecture's need only agree while live.

/// `o` writes the flags: the operations whose [`nstep`] sets the compare
/// operands ([`lemma_nsets`]).
pub open spec fn nsets(o: Op) -> bool {
    o is CmpPosLen || o is CmpWImm || o is CmpTemps || o is CmpReg || o is CmpLeft16 || o is CmpEndNone
        || o is ChargeHeap || o is ChargeCalls
}

/// Whether the flags are live after `o`, `live` before it: `o` wrote them,
/// or they were live and `o` is a `Br`, the one operation that keeps them.
pub open spec fn nlive_after(live: bool, o: Op) -> bool {
    nsets(o) || (o is Br && live)
}

/// [`nsets`] names every writer: any other operation leaves the compare
/// operands as they were.
pub proof fn lemma_nsets(m: Mach, o: Op, v: int)
    requires
        !nsets(o),
        nstep(m, o, v) is Some,
    ensures
        nstep(m, o, v)->0.fa == m.fa,
        nstep(m, o, v)->0.fb == m.fb,
{
    reveal(nstep_bt);
}

/// `o` is a branch: [`ntarget`] is where it goes when taken.
pub open spec fn nbranch(o: Op) -> bool {
    o is Jump || nis_cond(o)
}

/// The flags rule of `os` (rule 5): each `Br` comes after a writer of the
/// flags with only `Br`s between, and no branch goes to a `Br`, so every
/// way into a `Br` is from the operation before it.
pub open spec fn nflags_ok(os: Seq<Op>) -> bool {
    &&& forall|q: int| 0 <= q < os.len() && #[trigger] os[q] is Br ==> 1 <= q && (nsets(os[q - 1]) || os[q - 1] is Br)
    &&& forall|p: int|
        0 <= p < os.len() && nbranch(#[trigger] os[p]) ==> !(0 <= ntarget(p, os[p]) < os.len() && os[ntarget(p, os[p])] is Br)
}

/// One operation under the flags rule: from `m` at operation `m.pc`, with
/// the flags live if a `Br` is there, the next operation is a `Br` only
/// with the flags live after `m.pc`'s.
pub proof fn lemma_flags_next(os: Seq<Op>, m: Mach, live: bool, q: int)
    requires
        nflags_ok(os),
        0 <= m.pc < os.len(),
        os[m.pc] is Br ==> live,
        nnext_pc(m, os[m.pc]) == Some(q),
    ensures
        0 <= q < os.len() && os[q] is Br ==> nlive_after(live, os[m.pc]),
{
    let o = os[m.pc];
    if 0 <= q < os.len() && os[q] is Br {
        if q != m.pc + 1 {
            assert(nbranch(o) && q == ntarget(m.pc, o));
        }
        assert(os[q - 1] == o);
    }
}

/// Whether the flags are live after `k` operations of `os` from `m`: not
/// at the entry.
pub open spec fn nlive(os: Seq<Op>, m: Mach, vs: Seq<int>, k: nat) -> bool
    decreases k,
{
    if k == 0 {
        false
    } else {
        match nrun(os, m, vs, (k - 1) as nat) {
            Some(p) => 0 <= p.pc < os.len() && nlive_after(nlive(os, m, vs, (k - 1) as nat), os[p.pc]),
            None => false,
        }
    }
}

/// Under the flags rule, every `Br` the operations' run reaches from an
/// operation that is not one reads live flags.
pub proof fn lemma_flags_live(os: Seq<Op>, m: Mach, vs: Seq<int>, k: nat)
    requires
        nflags_ok(os),
        !(0 <= m.pc < os.len() && os[m.pc] is Br),
    ensures
        nrun(os, m, vs, k) matches Some(n) && 0 <= n.pc < os.len() && os[n.pc] is Br ==> nlive(os, m, vs, k),
    decreases k,
{
    if k > 0 {
        lemma_flags_live(os, m, vs, (k - 1) as nat);
        if let Some(p) = nrun(os, m, vs, (k - 1) as nat) {
            if 0 <= p.pc < os.len() {
                let o = os[p.pc];
                let v = vs[(k - 1) as int];
                if let Some(q) = nnext_pc(p, o) {
                    lemma_flags_next(os, p, nlive(os, m, vs, (k - 1) as nat), q);
                    assert(nstep(p, o, v) is Some ==> nstep(p, o, v)->0.pc == q);
                }
            }
        }
    }
}

// The flags rule read on the aarch64 lowering, one instruction at a time:
// what the emitters' proofs show of their code, which is the lowering of
// the operations they built.

/// The instructions [`a64`] lowers a writer of the flags ([`nsets`]) to.
pub open spec fn a64_sets(i: Insn) -> bool {
    i is CmpX2X1 || i is CmpImm || i is CmpW10W11 || i is CmpReg || i is CmpX10_16 || i is CmnX6 || i is SubsX13
        || i is SubsW8
}

/// The instructions a vector operation of more than one word ([`multi`])
/// lowers its later words to ([`lemma_a64s_inner`]). Its first word is
/// none of them.
pub open spec fn a64_inner(i: Insn) -> bool {
    i is VCmhs || i is VCmhi || i is VOrr || i is VAnd || i is FmovX10 || i is Clz || i is AddX2Lsr
}

/// A branch may go to `i`: no `b.cond` (the flags rule), none of a
/// vector operation's later words ([`a64_inner`]), so a branch goes to an
/// operation's first word, and not the landing pad, so no branch runs
/// the prologue again.
pub open spec fn land(i: Insn) -> bool {
    !(i is BCond) && !a64_inner(i) && !(i is Bti)
}

/// A branch may go to `t` of `is`: outside the code, or an instruction
/// that is a [`land`].
pub open spec fn lands(is: Seq<Insn>, t: int) -> bool {
    !(0 <= t < is.len() && !land(is[t]))
}

/// A vector operation's words after its first are each [`a64_inner`],
/// and its first is not.
pub proof fn lemma_a64s_inner(o: Op, j: int)
    requires
        multi(o),
        0 <= j < alen(o),
    ensures
        a64_inner(a64s(o)[j]) == (j > 0),
{
    if j == 0 {
        assert(a64_inner(a64s(o)[0]) == false);
    } else if j == 1 {
        assert(a64_inner(a64s(o)[1]));
    } else {
        assert(a64_inner(a64s(o)[2]));
    }
}

/// The flags rule at instruction `pc` of `is`: a `b.cond` comes after a
/// writer or a `b.cond`, and a branch goes to a [`land`], so not to a
/// `b.cond`.
pub open spec fn aflag_at(is: Seq<Insn>, pc: int) -> bool {
    &&& is[pc] is BCond ==> 1 <= pc && (a64_sets(is[pc - 1]) || is[pc - 1] is BCond)
    &&& (is[pc] is B || super::check::is_cond(is[pc])) ==> lands(is, super::check::target(pc, is[pc]))
}

/// The flags rule at every instruction of `is` from `q` up to `e`.
pub open spec fn aflags_in(is: Seq<Insn>, q: int, e: int) -> bool {
    forall|pc: int| q <= pc < e ==> #[trigger] aflag_at(is, pc)
}

/// The flags rule at every instruction of `is`. Opaque, so the emitters carry it
/// without its quantifier.
#[verifier::opaque]
pub open spec fn aflags_ok(is: Seq<Insn>) -> bool {
    aflags_in(is, 0, is.len() as int)
}

// ---------------------------------------------------------------------
// The emitters' code: operations, a slot a word, read by the proofs as
// their aarch64 lowering.

/// Operations an emitter builds, a slot a word, which its proofs read as
/// their aarch64 lowering (the view, each slot's [`a64`]). A vector
/// operation of more than one word ([`Ops::push_v`]) takes the first of its
/// words' slots, and each later word's slot holds that word's [`lift`], so
/// the view, the length and the words ([`Ops::words`], each slot's lowering
/// encoded in one pass) count words. The operations are the slots read
/// back, each vector operation's words one operation ([`Ops::ops`]), and
/// the code is theirs ([`Ops::lemma_ops`]).
pub(crate) struct Ops {
    os: Vec<Op>,
}

/// The slots [`Ops::push_v`] appends for `o`: `o`, then each later word's
/// [`lift`].
pub open spec fn vslots(o: Op) -> Seq<Op> {
    Seq::new(
        alen(o) as nat,
        |j: int|
            if j == 0 {
                o
            } else {
                lift(a64s(o)[j])
            },
    )
}

/// The slots `s` read back ([`link::gops`]) are operations each of a kind
/// x86-64 lowers ([`x64::xkind`]), and no vector operation's words run
/// past the last slot ([`link::gend`]).
pub(crate) open spec fn xslots_ok(s: Seq<Op>) -> bool {
    &&& link::gend(s)
    &&& forall|q: int| 0 <= q < link::gops(s, s.len() as int).len() ==> x64::xkind(#[trigger] link::gops(s, s.len() as int)[q])
}

/// No slot of `s` from `k` on is the landing pad.
pub(crate) open spec fn no_entry(s: Seq<Op>, k: int) -> bool {
    forall|q: int| k <= q < s.len() ==> !(#[trigger] s[q] is Entry)
}

/// [`no_entry`] from `k` of slots then slots of which none is the
/// landing pad.
proof fn lemma_no_entry_cat(s: Seq<Op>, t: Seq<Op>, k: int)
    requires
        0 <= k,
        no_entry(s, k),
        no_entry(t, 0),
    ensures
        no_entry(s + t, k),
{
    assert forall|q: int| k <= q < (s + t).len() implies !(#[trigger] (s + t)[q] is Entry) by {
        if q < s.len() {
            assert((s + t)[q] == s[q]);
        } else {
            assert((s + t)[q] == t[q - s.len()]);
        }
    }
}

/// [`no_entry`] from `k` of slots and one more, the landing pad only
/// before `k`.
proof fn lemma_no_entry_push(s: Seq<Op>, o: Op, k: int)
    requires
        0 <= k,
        no_entry(s, k),
        o is Entry ==> s.len() < k,
    ensures
        no_entry(s.push(o), k),
{
    assert forall|q: int| k <= q < s.push(o).len() implies !(#[trigger] s.push(o)[q] is Entry) by {
        if q < s.len() {
            assert(s.push(o)[q] == s[q]);
        }
    }
}

/// An operation's first word is `bti` only for the landing pad.
pub proof fn lemma_a64_bti(o: Op)
    ensures
        (a64(o) is Bti) == (o is Entry),
{
}

/// None of the slots [`Ops::push_v`] appends for an operation that is
/// not the landing pad is: each later word's is no `bti`'s lift.
proof fn lemma_vslots_no_entry(o: Op)
    requires
        !(o is Entry),
    ensures
        no_entry(vslots(o), 0),
{
    assert forall|j: int| 0 <= j < vslots(o).len() implies !(#[trigger] vslots(o)[j] is Entry) by {
        if j > 0 {
            lemma_alen(o);
            lemma_a64s_inner(o, j);
        }
    }
}

/// [`xslots_ok`] of slots then more slots.
proof fn lemma_xslots_cat(s: Seq<Op>, t: Seq<Op>)
    requires
        xslots_ok(s),
        xslots_ok(t),
    ensures
        xslots_ok(s + t),
{
    let n = s.len() as int;
    link::lemma_gops_cat(s, t, t.len() as int);
    link::lemma_gend_cat(s, t);
    let g = link::gops(s, n) + link::gops(t, t.len() as int);
    assert((s + t).len() == n + t.len());
    assert forall|q: int| 0 <= q < g.len() implies x64::xkind(#[trigger] g[q]) by {
        if q < link::gops(s, n).len() {
            assert(g[q] == link::gops(s, n)[q]);
        } else {
            assert(g[q] == link::gops(t, t.len() as int)[q - link::gops(s, n).len()]);
        }
    }
}

/// [`xslots_ok`] of no slots.
proof fn lemma_xslots_empty()
    ensures
        xslots_ok(Seq::<Op>::empty()),
{
    assert(link::gops(Seq::<Op>::empty(), 0) == Seq::<Op>::empty());
}

impl View for Ops {
    type V = Seq<Insn>;

    closed spec fn view(&self) -> Seq<Insn> {
        self.os@.map_values(|o: Op| a64(o))
    }
}

impl Ops {
    /// The slots.
    pub(crate) closed spec fn slots(&self) -> Seq<Op> {
        self.os@
    }

    /// The operations: the slots read back ([`link::gops`]).
    pub(crate) closed spec fn ops(&self) -> Seq<Op> {
        link::gops(self.os@, self.os@.len() as int)
    }

    /// The slots are [`xslots_ok`] (every operation is of a kind x86-64
    /// lowers) and none after the first is the landing pad. No operations
    /// are; [`Ops::push`] and [`Ops::append`] keep it when what they append
    /// is of such a kind and the landing pad comes only first, so an
    /// emitter keeps it by pushing only such operations.
    pub(crate) closed spec fn low(&self) -> bool {
        xslots_ok(self.os@) && no_entry(self.os@, 1)
    }

    /// [`Ops::low`] with no landing pad at all: what a builder of part of
    /// the code returns, which [`Ops::append`] keeps [`Ops::low`] slots
    /// so after.
    pub(crate) closed spec fn body(&self) -> bool {
        xslots_ok(self.os@) && no_entry(self.os@, 0)
    }

    /// Every operation of slots that are [`Ops::low`] is of a kind x86-64
    /// lowers, and none after the first is the landing pad: each starts at
    /// a slot at or after its own index, whose word is its first.
    pub(crate) proof fn lemma_low(&self)
        requires
            self.low(),
        ensures
            forall|q: int| 0 <= q < self.ops().len() ==> x64::xkind(#[trigger] self.ops()[q]),
            forall|q: int| 1 <= q < self.ops().len() ==> !(#[trigger] self.ops()[q] is Entry),
    {
        let s = self.os@;
        let g = self.ops();
        link::lemma_gops(s, s.len() as int);
        assert forall|q: int| 1 <= q < g.len() implies !(#[trigger] g[q] is Entry) by {
            lemma_pos(g, 0);
            lemma_pos_mono(g, 0, q);
            lemma_alen(g[q]);
            lemma_a64s(g[q]);
            assert(a64(s[pos(g, q) + 0]) == a64s(g[q])[0]);
            lemma_a64_bti(g[q]);
            lemma_a64_bti(s[pos(g, q)]);
        }
    }

    /// The code is the operations' ([`link::codes`]).
    pub(crate) proof fn lemma_ops(&self)
        ensures
            link::codes(self.ops(), self@),
    {
        let s = self.os@;
        link::lemma_gops(s, s.len() as int);
        let g = self.ops();
        assert forall|q: int, j: int| 0 <= q < g.len() && 0 <= j < alen(g[q]) implies #[trigger] self@[pos(g, q) + j]
            == #[trigger] a64s(g[q])[j] by {
            assert(a64(s[pos(g, q) + j]) == a64s(g[q])[j]);
        }
    }

    /// No operations, room for `n` words.
    #[inline]
    pub(crate) fn with_capacity(n: usize) -> (r: Ops)
        ensures
            r@ == Seq::<Insn>::empty(),
            r.slots() == Seq::<Op>::empty(),
            r.low(),
            r.body(),
    {
        proof {
            lemma_xslots_empty();
        }
        let r = Ops { os: Vec::with_capacity(n) };
        assert(r@ =~= Seq::<Insn>::empty());
        r
    }

    /// No operations.
    #[inline]
    pub(crate) fn new() -> (r: Ops)
        ensures
            r@ == Seq::<Insn>::empty(),
            r.slots() == Seq::<Op>::empty(),
            r.low(),
            r.body(),
    {
        proof {
            lemma_xslots_empty();
        }
        let r = Ops { os: Vec::new() };
        assert(r@ =~= Seq::<Insn>::empty());
        r
    }

    /// Appends `o`'s first word, its slot `o`: the whole of an operation
    /// of one word; [`Ops::push_v`] appends a vector operation's. The
    /// slots stay [`Ops::low`] when `o` is of a kind x86-64 lowers and the
    /// landing pad only as the first, and [`Ops::body`] when it is of such
    /// a kind and not the landing pad.
    #[inline]
    pub(crate) fn push(&mut self, o: Op)
        ensures
            final(self)@ == old(self)@.push(a64(o)),
            final(self).slots() == old(self).slots().push(o),
            old(self).low() && x64::xkind(o) && !multi(o) && (o is Entry ==> old(self)@.len() == 0) ==> final(self).low(),
            old(self).body() && x64::xkind(o) && !multi(o) && !(o is Entry) ==> final(self).body(),
    {
        proof {
            if xslots_ok(self.os@) && x64::xkind(o) && !multi(o) {
                link::lemma_gops_one(o);
                assert(xslots_ok(seq![o]));
                lemma_xslots_cat(self.os@, seq![o]);
                assert(self.os@ + seq![o] =~= self.os@.push(o));
            }
            if self.low() && (o is Entry ==> self.os@.len() == 0) {
                lemma_no_entry_push(self.os@, o, 1);
            }
            if self.body() && !(o is Entry) {
                lemma_no_entry_push(self.os@, o, 0);
            }
        }
        self.os.push(o);
        assert(self@ =~= old(self)@.push(a64(o)));
    }

    /// Appends all of `o`'s words ([`a64s`]): its first word's slot `o`,
    /// each later word's that word's [`lift`] ([`vslots`]). The slots stay
    /// [`Ops::body`] when `o` is of a kind x86-64 lowers and not the
    /// landing pad.
    #[inline]
    pub(crate) fn push_v(&mut self, o: Op)
        ensures
            final(self)@ == old(self)@ + a64s(o),
            final(self).slots() == old(self).slots() + vslots(o),
            old(self).body() && x64::xkind(o) && !(o is Entry) ==> final(self).body(),
    {
        proof {
            if self.body() && x64::xkind(o) && !(o is Entry) {
                lemma_vslots_no_entry(o);
                lemma_no_entry_cat(self.os@, vslots(o), 0);
                if multi(o) {
                    link::lemma_gops_v(o);
                    assert(xslots_ok(vslots(o)));
                } else {
                    link::lemma_gops_one(o);
                    lemma_alen(o);
                    assert(vslots(o) =~= seq![o]);
                    assert(xslots_ok(vslots(o)));
                }
                lemma_xslots_cat(self.os@, vslots(o));
            }
        }
        let ghost s0 = self.os@;
        self.os.push(o);
        match o {
            Op::VRange { k, exit } => {
                let into: u32 = if k == 0 {
                    4
                } else {
                    1
                };
                let n = (17u64 + 2 * (k as u64)) as u32;
                if exit {
                    self.os.push(Op::VAtLeast { i: into, n });
                } else {
                    self.os.push(Op::VAbove { i: into, m: n });
                }
                if k != 0 {
                    self.os.push(
                        if exit {
                            Op::VOr
                        } else {
                            Op::VAnd
                        },
                    );
                }
            },
            Op::VMaskNarrow => self.os.push(Op::VMaskToX),
            Op::VFirst => {
                self.os.push(Op::LeadZeros);
                self.os.push(Op::AddPosQuarter);
            },
            _ => {},
        }
        assert(self.os@ =~= s0 + vslots(o));
        assert(self@ =~= old(self)@ + a64s(o));
    }

    /// [`Ops::push_v`] onto [`Ops::low`] slots, which stay so: `o` is of a
    /// kind x86-64 lowers and not the landing pad. The backtracking
    /// builders' form, whose slots hold the landing pad first.
    #[inline]
    pub(crate) fn push_vl(&mut self, o: Op)
        requires
            old(self).low(),
            x64::xkind(o),
            !(o is Entry),
        ensures
            final(self)@ == old(self)@ + a64s(o),
            final(self).slots() == old(self).slots() + vslots(o),
            final(self).low(),
    {
        proof {
            lemma_vslots_no_entry(o);
            lemma_no_entry_cat(self.os@, vslots(o), 1);
            if multi(o) {
                link::lemma_gops_v(o);
            } else {
                link::lemma_gops_one(o);
                lemma_alen(o);
                assert(vslots(o) =~= seq![o]);
            }
            assert(xslots_ok(vslots(o)));
            lemma_xslots_cat(self.os@, vslots(o));
        }
        self.push_v(o);
    }

    /// [`Ops::low`] slots whose first word is not `bti` are [`Ops::body`]:
    /// the first slot is not the landing pad either.
    pub(crate) proof fn lemma_body(&self)
        requires
            self.low(),
            self@.len() == 0 || !(self@[0] is Bti),
        ensures
            self.body(),
    {
        if self.os@.len() > 0 {
            assert(self@[0] == a64(self.os@[0]));
            lemma_a64_bti(self.os@[0]);
        }
        assert forall|q: int| 0 <= q < self.os@.len() implies !(#[trigger] self.os@[q] is Entry) by {
            if q == 0 {
                assert(self@[0] == a64(self.os@[0]));
                lemma_a64_bti(self.os@[0]);
            }
        }
    }

    /// Appends `t`; [`Ops::low`] or [`Ops::body`] slots and a
    /// [`Ops::body`] stay so.
    #[inline]
    pub(crate) fn append(&mut self, t: Ops)
        ensures
            final(self)@ == old(self)@ + t@,
            final(self).slots() == old(self).slots() + t.slots(),
            old(self).low() && t.body() ==> final(self).low(),
            old(self).body() && t.body() ==> final(self).body(),
    {
        proof {
            if xslots_ok(self.os@) && t.body() {
                lemma_xslots_cat(self.os@, t.os@);
                if self.low() {
                    lemma_no_entry_cat(self.os@, t.os@, 1);
                }
                if self.body() {
                    lemma_no_entry_cat(self.os@, t.os@, 0);
                }
            }
        }
        let ghost t0 = t;
        let mut t = t;
        self.os.append(&mut t.os);
        assert(self@ =~= old(self)@ + t0@);
    }

    /// Room for `n` more words.
    #[inline]
    pub(crate) fn reserve(&mut self, n: usize)
        ensures
            final(self)@ == old(self)@,
            final(self).slots() == old(self).slots(),
            final(self).low() == old(self).low(),
            final(self).body() == old(self).body(),
    {
        self.os.reserve(n);
    }

    /// How many words.
    #[inline]
    pub(crate) fn len(&self) -> (r: usize)
        ensures
            r == self@.len(),
            r == self.slots().len(),
    {
        self.os.len()
    }

    /// Word `q`'s slot, whose lowering is the code's instruction `q`.
    #[inline]
    pub(crate) fn get(&self, q: usize) -> (r: Op)
        requires
            q < self@.len(),
        ensures
            a64(r) == self@[q as int],
            r == self.slots()[q as int],
    {
        self.os[q]
    }

    /// The operations ([`Ops::ops`]), computed; `None` only when memory
    /// for them cannot be had.
    #[allow(dead_code)]
    pub(crate) fn ops_exec(&self) -> (r: Option<Vec<Op>>)
        ensures
            r matches Some(v) ==> v@ == self.ops(),
    {
        gops_exec(&self.os)
    }

    /// The aarch64 words: each slot's lowering, encoded.
    pub(crate) fn words(&self) -> (r: Vec<u32>)
        ensures
            r@.len() == self@.len(),
            forall|q: int| 0 <= q < self@.len() ==> #[trigger] r@[q] == enc(self@[q]),
    {
        words(&self.os)
    }
}

} // verus!

/// An [`Ops`] of the operations listed, in order, allocated once (the
/// emitters' `vec!`). The caller imports `ops` and `Ops`.
macro_rules! ops {
    (@one $o:expr) => {
        1usize
    };
    ($($o:expr),* $(,)?) => {{
        let mut v = Ops::with_capacity(0usize $(+ ops!(@one $o))*);
        $(v.push($o);)*
        v
    }};
}
pub(crate) use ops;
