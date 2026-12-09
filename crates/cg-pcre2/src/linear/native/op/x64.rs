//! x86-64's lowering of the linear profile's scalar operations, proved a
//! refinement of their neutral meaning through a register map (docs/jit.md
//! section 2.5; verus/theorems/JIT1.md statement 21, "What another
//! architecture proves").
//!
//! The instruction model ([`X64`], [`xstep`], and [`xrun`], its run over
//! code by byte) is a small subset of x86-64,
//! each form's meaning written from the Intel SDM Vol. 2 instruction pages
//! and its bytes ([`enc`]) from the same pages' opcode tables, cited form
//! by form. Like `check::step`, it is the trusted base of what is proved
//! here: an x86-64 counterpart of S-jit-2 (S-jit-2-x64 in
//! verus/theorems/JIT1.md's Seams table). The machine ([`Xm`]) has the 16
//! general registers, the two flags the subset's conditions read (CF and
//! ZF; no form here reads SF, OF, PF or AF, so they are not modelled), the
//! pc in bytes, the 64-bit words `push`, `pop` and the `mov`s to and from
//! memory reach, and the 16 xmm registers by byte lane, which the SSE
//! forms ([`Sse`], their meaning [`xvec`]) read and write. A byte load
//! and a 16-byte `movdqu` read a value the caller supplies, as
//! `check::step`'s loads do; [`xaddr`] is the address each reads. A word
//! load reads the model's own words.
//!
//! The operations lowered ([`x64_low`]) are the anchored linear code's
//! scalar ones ([`x64_op`]: the landing pad, the return, the branches, the
//! compares, the subject and table loads and the position and scratch
//! arithmetic), its slot stores and load ([`xslot_op`]: `mov` to or from
//! `[rcx + 8k]` for `out`, `[r8 + 8k]` for `path`), the narrowed mask
//! ([`xvmask`]: `movdqa`, `psrlw`, `pand`, `packuswb`, `movq`), the
//! first set lane ([`xvfirst`]: `tzcnt`, `mov`, `shr`, `add`, rbp its
//! scratch), and the other vector operations of the linear profile
//! ([`xvops`]: the subject's 16 units and a word-table row by `movdqu`,
//! a range's subtraction by `psubb`, its unsigned compares by `pmaxub`
//! and `pcmpeqb`, the or and the and by `por` and `pand`, and a range's
//! test as those in turn). The backtracking profile's scalar operations
//! ([`x64_op_bt`]) lower through the same [`x64s`], their own adds and
//! subtracts by `add`/`sub` of an imm8 below 0x80, else of an imm32
//! ([`xaddi`], [`xsubi`], [`xsubiw`]), their spilled registers through
//! rsp-based words; [`xbt`] proves them. Its vector skip's operations
//! ([`xvec_op_bt`]) are the linear profile's but for its ranges'
//! constants, two `movdqu` from r9 plus a disp32 ([`xvpair`]); [`xbtv`]
//! proves them. The landing
//! pad lowers to `endbr64`, the System V prologue ([`xpro`]: the
//! callee-saved registers the lowerings write, rbp, rbx and r12-r15,
//! pushed, and rsp three words lower: two spill words and one for
//! alignment), the mask's two
//! constants (xmm2 the `0x00FF` words, xmm6 zero), and x6 and x7, which a
//! System V call passes in the two words above the return address,
//! loaded into rax and r10; the return to the epilogue ([`xepi`]: x0 into
//! rax, the three words dropped, the pops, `ret`). Both files' code
//! has this one frame; the backtracking file's spill slots are the two
//! spill words and the two stack arguments ([`xbt::xspa`]).
//!
//! What is proved:
//! - [`lemma_x64_map`]: [`x64_map`] is a register map for the linear file
//!   on 16 registers with no spill slot (`regs::map_ok`), never rsp or
//!   rbp; [`lemma_x64_vmap`]: [`x64_vmap`] is a vector map for
//!   `regs::vfile` on the 16 xmm registers (`regs::vmap_ok`), v4 and v5 in
//!   xmm4 and xmm5, xmm2, xmm3, xmm6 and xmm7 free.
//! - [`lemma_xvmask_lanes`]: `psrlw` by 4, `pand` with the `0x00FF` words
//!   and `packuswb` with zeros is aarch64's `shrn #4`
//!   (`lanes::shrn_lanes`), all 16 lanes; [`lemma_x64_vmask`]: the narrowed
//!   mask's lowering refines `op::lin::nstep_c` with x10 (r12) equal to
//!   `le64(shrn_lanes(v4))`, the vector registers related through the
//!   vector map ([`xvec_rel`], v5 in xmm5 `shrn_lanes(v4)` lane for lane),
//!   and the flags, which no SSE form writes, as they were.
//! - [`lemma_xtz`]: `tzcnt`'s count is aarch64's `clz(rbit(x))`, 64 for
//!   zero; [`lemma_x64_vfirst`]: the first set lane's lowering refines
//!   `op::lin::nstep_c` with x10 (r12) the count and x2 (rdx) plus a
//!   quarter of it, by equality; it writes rbp and the flags (dead after
//!   it).
//! - [`lemma_x64_vop`]: each other vector operation's lowering refines
//!   `op::lin::nstep_c` through the vector map ([`xvop_post`]), writing
//!   no general register, word or flag: `movdqu` loads the 16 bytes
//!   [`xloaded`] supplies ([`lemma_xlanes`]: [`xle128`]'s value read back
//!   lane for lane), from the address [`lemma_x64_vload_addr`] gives
//!   (x0 plus x2, x7 plus `16 * imm`); `cmhs` is `pmaxub` then `pcmpeqb`
//!   (a lane at least another exactly where their maximum is it), `cmhi`
//!   that mask of the swapped operands compared with xmm6's zeros; a
//!   range's test is its pieces in turn, as `op::lin::nrange_lanes`
//!   composes them. The relation ([`xvec_rel`]) is by the 16 lanes of each
//!   vector register ([`xv16`]).
//! - [`lemma_x64s_wf`]: every lowered instruction's operands are of the
//!   model's operand table ([`xwf`]), which the encoding is written for.
//! - [`lemma_x64_step`]: from an x86-64 state whose registers hold the
//!   neutral ones through the map (`regs::regs_rel`), with the flags
//!   related while live, the operation's instructions ([`x64s`]) run in
//!   turn stop exactly when [`nstep`] does, and otherwise reach a state
//!   related to `nstep`'s, at the byte the placement gives `nstep`'s pc,
//!   with the flags related if live after the operation
//!   (`op::nlive_after`), and rbp unchanged; rsp and the memory unchanged
//!   but at the landing pad, whose prologue leaves its frame
//!   ([`xframe`]). x86-64's `add`, `sub` and `test` write the flags where
//!   aarch64's lowering writes none, which the flags rule allows
//!   (`op::lemma_flags_live`).
//! - [`lemma_x64_load_addr`]: a load's address is the neutral base plus
//!   index: the subject's base (x0) plus `m` for a unit, the table's base
//!   plus `t` for a table entry.
//! - [`lemma_x64_place`]: placed at the bytes [`xpos`] gives each
//!   operation, a branch's rel32 field ([`xrel`]) meets the refinement's
//!   placement premises, so a run over placed code lands each branch on
//!   its target operation's first byte; [`lemma_x64_placed_op`] is the
//!   refinement of an operation so placed.
//! - [`enc_into`] computes [`enc`], and [`lemma_enc_len`] gives each form's
//!   length ([`xlen`]), the pc the meaning steps by.
//! - [`lemma_x64_slot`]: a slot store or load, with x3 and x4 the arrays'
//!   bases and the slot words holding the arrays ([`xslot_pre`]), refines
//!   `op::lin::nstep_c`: the store writes slot `k`'s word and no other,
//!   the load reads it ([`xslot_post`]).
//! - [`lemma_x64_run`], the run-level transport (the counterpart of
//!   `op::lemma_a64_run`, by relation rather than equality): for scalar
//!   operations ([`x64_scalar`]) all of the linear file, the landing pad first and
//!   nowhere else, each branching to an operation after it or the end, in
//!   code under 2^31 bytes ([`x64_code`]), the placed code ([`xcode`]:
//!   each instruction at its first byte) run by the model's fetch at the
//!   pc's byte ([`xrun`]) from the first byte of an operation after the
//!   landing pad that is not a `Br`, through the instructions of the first
//!   `k` operations `op::nrun` takes ([`xvs`]: each reading its
//!   operation's value), reaches a state whose registers hold `nrun`'s
//!   through the map, at the first byte of its operation, with the flags
//!   related wherever `op::nlive` says they are live and rsp, rbp and the
//!   memory unchanged.
//! - [`lemma_x64_abi`], the System V frame: called at the first byte by a
//!   System V call passing the neutral registers as its arguments
//!   ([`xcall`]: x0-x5 in rdi, rsi, rdx, rcx, r8 and r9, x6 and x7 in the
//!   two words above the return address, rsp 8 past a multiple of 16), the
//!   prologue saves rbp, rbx and r12-r15 below the return address, loads
//!   x6 and x7 into rax and r10, and leaves rsp 16-byte aligned through
//!   the body;
//!   at every `Ret` the run reaches, its epilogue reaches the `ret` with
//!   rax the neutral answer x0, rbx, r12-r15, rsp and rbp equal to their
//!   values at entry, and the return address's word as at entry. The
//!   prologue's and epilogue's placed bytes are their encodings, which
//!   [`lemma_xframe_bytes`] computes to the strings the tests write by hand
//!   from the SDM.
//! - [`lemma_x64_exec_c`], the transport over the linear profile's
//!   meaning with memory (`op::lin::nexec_c`, the counterpart of
//!   `op::lin::lemma_a64_exec_c`): as [`lemma_x64_run`] over the scalar and
//!   slot operations, the narrowed mask, the first set lane and the other
//!   vector operations, every operation of [`x64_low`] (rsp kept, rbp not:
//!   it is the scratch the epilogue restores), the xmm registers holding
//!   the vector registers and the prologue's constants ([`xvec_rel`])
//!   throughout, each operation's instructions reading the value it
//!   loads ([`xvs_c`]), under [`xmem_pre`]: the code writes neither x3 nor
//!   x4 (`op::regs::bases_code`) and names slots below `s` only
//!   (`op::regs::within_code`), both of which the linear emitters'
//!   operations meet (`op::regs::lemma_placed_bases`,
//!   `lemma_placed_within`); the slot arrays sit in the words at x3's and
//!   x4's values, 8 bytes a slot ([`xslots_rel`]); and the arrays and the
//!   frame lie in pairwise disjoint byte ranges ([`xsep`]). The premise
//!   holds again after every operation, and the run writes only slot words
//!   ([`xkeeps_slots`]). [`lemma_x64_abi_c`] runs it from the entry through
//!   the frame. JS1's clause for x86-64: the placed code writes only slot
//!   words below `s` and the frame's six saved words, the spill area
//!   ([`xwrites`]); its word loads read slot words of `path` below `s`
//!   ([`xslot_post`]) and, in the prologue, before any store, the two
//!   words above the return address ([`lemma_xpro_args`]), and the pops
//!   the frame's words; at every operation
//!   and at each `ret` the slot words hold the operations' slot arrays.
//!   Every two words it touches but the two stack arguments are the same
//!   or 8 bytes apart ([`lemma_xsep_exact`]), so the model's words keyed
//!   by address are exact for them; the stack arguments are read before
//!   any store, so they read the caller's words as at the call.
//! - [`lemma_x64_fits`]: in such code every branch's distance fits a rel32
//!   field, so [`lemma_x64_place`]'s premise holds for each operation.
//! - [`lemma_x64_code_of`]: code within the emitters' bound of words is
//!   under 2^31 bytes, so [`x64_code`] holds of it given its operations
//!   are of [`x64_low`] and the linear file, the landing pad only first,
//!   and no branch to it.
//! - [`lemma_x64_fetch_bytes`]: the placed code's bytes ([`xbytes`]) hold
//!   each instruction's encoding at the byte [`xcode`] fetches it from,
//!   for every instruction the placed code holds, the prologue's and the
//!   epilogue's among them; [`lemma_x64_bytes`] states it for an
//!   operation's first and second instruction. That the processor decodes
//!   those bytes as that instruction is the model's, trusted with it: no
//!   decoder is written or proved here.
//!
//! - [`xload::lemma_x64_loads_c`]: the aarch64 certificate's load bounds
//!   hold of the x86-64 run: at every operation the certified neutral run
//!   with memory reaches, each load's address (a unit, a class or
//!   word-table byte, the 16 units of a `movdqu`, a word-table row) is
//!   inside its buffer.
//! - [`xbt::lemma_x64_abi_b`] and [`xbtm::lemma_x64_abi_bm`]: the same
//!   frame around backtracking code, called as `BtEntry` is
//!   ([`xbt::xcall_bt`]), over `op::nrun` and over `op::bt::nexec_b` with
//!   the block's and the frame region's words, each access at its
//!   certified bound, and JS1's write clause ([`xbtm::xwrites_bt`]); the
//!   latter with the vector skip's operations too
//!   ([`xbtv::lemma_x64_vop_b`]: the xmm registers holding the vector
//!   registers through [`x64_vmap`], its 16-unit load inside the window
//!   and its constants' loads inside the class map's 320 bytes).
//!
//! - [`xemit::emit_x64`] computes [`xbytes`] of the emitters' operations
//!   relinked: the bytes those theorems are about, by verified code that
//!   fails only for want of memory.
//!
//! The tests check the encoder's bytes against encodings written by hand
//! from the SDM and against an assembler's
//! (`tests::encodings_are_the_assembler_s`), and the placement's against
//! each operation's lowering encoded. [`xexec`] computes [`xstep`], proved
//! equal to it, for the C API's co-simulation test (`exec::xcosim_tests`),
//! which runs every form on x86-64 hardware against it. The placed bytes
//! run only where the C API maps them: in its
//! x86-64 tests, and on x86-64 Linux with the `x86-jit` feature (the C
//! API's default; S-jit-3-x64).

// `enc_into` truncates register and immediate fields to bytes on purpose;
// `xpro_exec` and `xepi_exec` push one instruction at a time, which Verus
// follows where it does not follow `vec!`.
#![allow(clippy::cast_possible_truncation, clippy::vec_init_then_push)]

pub(crate) mod xbt;
pub(crate) mod xbtm;
pub mod xbtn;
pub(crate) mod xbtv;
pub(crate) mod xemit;
pub mod xexec;
pub(crate) mod xload;

use vstd::prelude::*;

use crate::budget::push_within;
#[cfg(verus_keep_ghost)]
use crate::budget::spec_capacity;

#[cfg(verus_keep_ghost)]
use super::super::check::{Cond, Insn, Mach, WIDE, add_triple, cmp_pair, m64, w32, wf};
#[cfg(verus_keep_ghost)]
use super::super::fsim::{FindLay, find_answer, native_find_code, unset_path};
#[cfg(verus_keep_ghost)]
use super::super::lanes::{
    and_lanes, bit64, clz_from, clz64, cmhi_lanes, cmhs_lanes, le64, orr_lanes, rbit64, shrn_lanes,
    sub_lanes, tbit,
};
#[cfg(verus_keep_ghost)]
use super::super::sim::{Cm, Mem, enc as nenc, mem_ok, native_code, sane};
#[cfg(verus_keep_ghost)]
use super::super::spec::ir_search;
#[cfg(verus_keep_ghost)]
use super::super::vsim::{lemma_rbit, vset};
#[cfg(verus_keep_ghost)]
use super::super::{Find, Program};
use super::Op;
#[cfg(verus_keep_ghost)]
use super::lin::{
    lemma_native, lemma_native_find, nexec_c, nis_vec, nlive_c, nloaded, nrange_lanes, nstep_c,
    nvregs,
};
#[cfg(verus_keep_ghost)]
use super::regs::{File, Loc, map_ok, nregs, regs_rel, spills, vfile, vmap_ok, vregs_rel};
#[cfg(verus_keep_ghost)]
use super::regs::{bases_code, file_code, in_file, lemma_nstep_bases, nwithin, within_code};
#[cfg(verus_keep_ghost)]
use super::{
    a64_placed, lemma_a64_ats, lemma_a64_bti, lemma_alen, lemma_flags_live, lemma_flags_next,
    lemma_placed_len, lemma_placed_word, lemma_pos, lemma_pos_mono, nbranch, nflags_ok, nlive,
    nlive_after, nrun, nsets, nstep, nstep_bt, ntarget, nwf_code, vrep,
};

verus! {

// ---------------------------------------------------------------------
// The instruction model.

/// A condition `jcc` tests, by its `tttn` field (SDM Vol. 2A, Jcc; Vol. 2D,
/// B.1.4.7): the unsigned conditions, which read CF and ZF only.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
// Constructed only by tests and proofs.
#[allow(dead_code)]
pub enum Cc {
    /// `B`, CF = 1 (2).
    B,
    /// `AE`, CF = 0 (3).
    Ae,
    /// `E`, ZF = 1 (4).
    E,
    /// `NE`, ZF = 0 (5).
    Ne,
    /// `BE`, CF = 1 or ZF = 1 (6).
    Be,
    /// `A`, CF = 0 and ZF = 0 (7).
    A,
}

/// One x86-64 instruction of the subset. Register fields are the machine
/// register numbers 0-15 (rax, rcx, rdx, rbx, rsp, rbp, rsi, rdi, r8-r15);
/// `rel` is a rel32 field, the signed byte distance from the end of the
/// instruction.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
// Constructed only by tests and proofs.
#[allow(dead_code)]
pub enum X64 {
    /// `endbr64`, the indirect branch landing pad (a no-op without CET).
    Endbr64,
    /// `ret` (near).
    Ret,
    /// `jmp rel32`.
    Jmp { rel: u32 },
    /// `jcc rel32`.
    Jcc { cc: Cc, rel: u32 },
    /// `mov d, s` (64-bit).
    MovRR { d: u8, s: u8 },
    /// `mov d32, imm32`, zero-extended into `d`.
    MovImm32 { d: u8, imm: u32 },
    /// `movzx d32, byte [b + x]`, zero-extended into `d`.
    MovzxLoad { d: u8, b: u8, x: u8 },
    /// `add d, imm8` (64-bit, the immediate sign-extended).
    AddImm8 { d: u8, imm: u8 },
    /// `sub d, imm8` (64-bit, the immediate sign-extended).
    SubImm8 { d: u8, imm: u8 },
    /// `sub d32, imm8` (the immediate sign-extended to 32 bits), zero-extended
    /// into `d`.
    SubImm8W { d: u8, imm: u8 },
    /// `add d, imm32` (64-bit, the immediate sign-extended).
    AddImm32 { d: u8, imm: u32 },
    /// `sub d, imm32` (64-bit, the immediate sign-extended).
    SubImm32 { d: u8, imm: u32 },
    /// `sub d32, imm32`, zero-extended into `d`.
    SubImm32W { d: u8, imm: u32 },
    /// `sub d, s` (64-bit).
    SubRR { d: u8, s: u8 },
    /// `cmp a, b` (64-bit).
    CmpRR { a: u8, b: u8 },
    /// `cmp a32, b32`.
    CmpRRW { a: u8, b: u8 },
    /// `cmp a, imm8` (64-bit, the immediate sign-extended).
    CmpImm8 { a: u8, imm: u8 },
    /// `cmp a32, imm32`.
    CmpImm32W { a: u8, imm: u32 },
    /// `test a, a` (64-bit).
    TestR { a: u8 },
    /// `test a32, a32`.
    TestRW { a: u8 },
    /// `push s` (64-bit): rsp less 8, then `s` stored at rsp.
    Push { s: u8 },
    /// `pop d` (64-bit): `d` loaded from rsp, then rsp plus 8.
    Pop { d: u8 },
    /// `mov [b + disp], s` (64-bit): `s` stored in the word at `b` plus
    /// `disp`, sign-extended; encoded with a disp8 below 0x80, else a
    /// disp32; `b` may be rsp (a spill slot's store).
    MovStore { b: u8, disp: u32, s: u8 },
    /// `mov d, [b + disp]` (64-bit): `d` loaded from the word at `b` plus
    /// `disp`, sign-extended, encoded as the store; `b` may be rsp (the
    /// prologue's loads of the arguments the call passes on the stack).
    MovLoad { d: u8, b: u8, disp: u32 },
    /// A bit-count or shift form ([`Bits`]), on the general registers.
    Bits { i: Bits },
    /// An SSE form ([`Sse`]), on the xmm registers.
    Sse { i: Sse },
}

/// The general-register forms the first set lane's lowering uses, one
/// [`X64`] variant between them for the reason [`Sse`] is. Register fields
/// are the machine register numbers 0-15.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
// Constructed only by tests and proofs.
#[allow(dead_code)]
pub enum Bits {
    /// `tzcnt d, s` (64-bit): the trailing zero bits of `s`, 64 for zero.
    Tzcnt { d: u8, s: u8 },
    /// `shr d, imm8` (64-bit): `d` shifted right by `imm`, the count taken
    /// modulo 64.
    ShrImm8 { d: u8, imm: u8 },
    /// `add d, s` (64-bit).
    AddRR { d: u8, s: u8 },
    /// `and d, imm8` (64-bit, the immediate sign-extended): the call
    /// link's alignment test (`and rbx, 7`).
    AndImm8 { d: u8, imm: u8 },
}

/// The SSE forms of the subset, one [`X64`] variant between them so that
/// the proofs about the general forms case-split over one more case, not
/// eleven. Register fields are xmm numbers 0-15, but `movq`'s destination
/// and the `movdqu` loads' base and index, general registers.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
// Constructed only by tests and proofs.
#[allow(dead_code)]
pub enum Sse {
    /// `movdqa xmm_d, xmm_s`: the 16 bytes of `xmm_s` into `xmm_d`.
    Movdqa { d: u8, s: u8 },
    /// `psrlw xmm_d, imm8`: each 16-bit lane shifted right by `imm`.
    Psrlw { d: u8, imm: u8 },
    /// `pand xmm_d, xmm_s`: the AND of the two, bit for bit.
    Pand { d: u8, s: u8 },
    /// `packuswb xmm_d, xmm_s`: the 16-bit lanes of `xmm_d`, then of
    /// `xmm_s`, each saturated to an unsigned byte.
    Packuswb { d: u8, s: u8 },
    /// `pcmpeqb xmm_d, xmm_s`: all ones in each byte lane where the two
    /// are equal, zero elsewhere.
    Pcmpeqb { d: u8, s: u8 },
    /// `movq d, xmm_s` (64-bit): the low 8 bytes of `xmm_s` into general
    /// register `d`.
    MovqRX { d: u8, s: u8 },
    /// `movdqu xmm_d, [b + x]`: the 16 bytes at general register `b`
    /// plus `x`, any alignment.
    MovdquBX { d: u8, b: u8, x: u8 },
    /// `movdqu xmm_d, [b + disp32]`: the 16 bytes at general register `b`
    /// plus `disp`, sign-extended, any alignment.
    MovdquBD { d: u8, b: u8, disp: u32 },
    /// `psubb xmm_d, xmm_s`: each byte lane less the source's, modulo 256.
    Psubb { d: u8, s: u8 },
    /// `pmaxub xmm_d, xmm_s`: each byte lane the larger of the two,
    /// unsigned.
    Pmaxub { d: u8, s: u8 },
    /// `por xmm_d, xmm_s`: the OR of the two, bit for bit.
    Por { d: u8, s: u8 },
}

/// An x86-64 machine state the subset's meaning reads: the 16 general
/// registers, CF and ZF, the pc in bytes, the memory `push` and `pop`
/// reach, as the 64-bit word at each address (`stk`), and the 16 xmm
/// registers (`xmm`), each as its 16 byte lanes, lane 0 the low byte, as
/// the neutral vector registers are (`sim::Cm::v`). Words keyed by
/// address are exact for accesses whose addresses are equal or at least 8
/// apart, as `push` and `pop` are: they access memory only at rsp, which
/// they move by 8.
// Ghost: only proofs construct it.
#[allow(dead_code)]
pub(crate) ghost struct Xm {
    pub r: Seq<int>,
    pub cf: bool,
    pub zf: bool,
    pub pc: int,
    pub stk: spec_fn(int) -> int,
    pub xmm: spec_fn(int) -> Seq<u8>,
}

/// The registers are 16 of 64 bits.
pub(crate) open spec fn xregs_ok(r: Seq<int>) -> bool {
    &&& r.len() == 16
    &&& forall|p: int| 0 <= p < 16 ==> 0 <= #[trigger] r[p] < m64()
}

/// The operands the encoding is written for: registers below 16, no load
/// indexed by rsp (SIB index 100 with REX.X clear means no index), and no
/// `push` or `pop` of rsp (whose meaning the SDM gives apart).
pub(crate) open spec fn xwf(i: X64) -> bool {
    match i {
        X64::Endbr64 | X64::Ret | X64::Jmp { .. } | X64::Jcc { .. } => true,
        X64::MovRR { d, s } => d < 16 && s < 16,
        X64::MovImm32 { d, .. } => d < 16,
        X64::MovzxLoad { d, b, x } => d < 16 && b < 16 && x < 16 && x != 4,
        X64::AddImm8 { d, .. } => d < 16,
        X64::SubImm8 { d, .. } => d < 16,
        X64::SubImm8W { d, .. } => d < 16,
        X64::AddImm32 { d, .. } => d < 16,
        X64::SubImm32 { d, .. } => d < 16,
        X64::SubImm32W { d, .. } => d < 16,
        X64::SubRR { d, s } => d < 16 && s < 16,
        X64::CmpRR { a, b } => a < 16 && b < 16,
        X64::CmpRRW { a, b } => a < 16 && b < 16,
        X64::CmpImm8 { a, .. } => a < 16,
        X64::CmpImm32W { a, .. } => a < 16,
        X64::TestR { a } => a < 16,
        X64::TestRW { a } => a < 16,
        X64::Push { s } => s < 16 && s != 4,
        X64::Pop { d } => d < 16 && d != 4,
        X64::MovStore { b, s, .. } => b < 16 && s < 16,
        X64::MovLoad { d, b, .. } => d < 16 && b < 16,
        X64::Bits { i } => match i {
            Bits::ShrImm8 { d, .. } | Bits::AndImm8 { d, .. } => d < 16,
            Bits::Tzcnt { d, s } | Bits::AddRR { d, s } => d < 16 && s < 16,
        },
        X64::Sse { i } => xsse_wf(i),
    }
}

/// [`xwf`] of an SSE form: registers below 16, a `movdqu` load indexed by
/// neither rsp nor based on rbp or r13 (whose SIB base 101 means another
/// form), and one with a disp32 based on neither rsp nor r12 (whose
/// ModRM.rm 100 means a SIB).
pub(crate) open spec fn xsse_wf(i: Sse) -> bool {
    match i {
        Sse::Psrlw { d, .. } => d < 16,
        Sse::MovdquBX { d, b, x } => d < 16 && b < 16 && x < 16 && x != 4 && b % 8 != 5,
        Sse::MovdquBD { d, b, .. } => d < 16 && b < 16 && b % 8 != 4,
        Sse::Movdqa { d, s } | Sse::Pand { d, s } | Sse::Packuswb { d, s } | Sse::Pcmpeqb { d, s } | Sse::MovqRX { d, s }
        | Sse::Psubb { d, s } | Sse::Pmaxub { d, s } | Sse::Por { d, s } => d < 16 && s < 16,
    }
}

/// `2^32`.
pub(crate) open spec fn m32() -> int {
    0x1_0000_0000
}

/// An imm8 sign-extended.
pub(crate) open spec fn sx8(imm: u8) -> int {
    if imm < 128 {
        imm as int
    } else {
        imm as int - 256
    }
}

/// A rel32 field read as a signed byte distance.
pub(crate) open spec fn srel(rel: u32) -> int {
    if rel < 0x8000_0000 {
        rel as int
    } else {
        rel as int - m32()
    }
}

/// The bytes `i` takes ([`lemma_enc_len`]: its encoding's length).
pub(crate) open spec fn xlen(i: X64) -> int {
    match i {
        X64::Endbr64 => 4,
        X64::Ret => 1,
        X64::Jmp { .. } => 5,
        X64::Jcc { .. } => 6,
        X64::MovRR { .. } => 3,
        X64::MovImm32 { .. } => 6,
        X64::MovzxLoad { b, .. } => if b % 8 == 5 {
            6
        } else {
            5
        },
        X64::AddImm8 { .. } => 4,
        X64::SubImm8 { .. } => 4,
        X64::SubImm8W { .. } => 4,
        X64::AddImm32 { .. } => 7,
        X64::SubImm32 { .. } => 7,
        X64::SubImm32W { .. } => 7,
        X64::SubRR { .. } => 3,
        X64::CmpRR { .. } => 3,
        X64::CmpRRW { .. } => 3,
        X64::CmpImm8 { .. } => 4,
        X64::CmpImm32W { .. } => 7,
        X64::TestR { .. } => 3,
        X64::TestRW { .. } => 3,
        X64::Push { .. } => 2,
        X64::Pop { .. } => 2,
        X64::MovStore { b, disp, .. } => if disp < 0x80 {
            if b % 8 == 4 {
                5
            } else {
                4
            }
        } else if b % 8 == 4 {
            8
        } else {
            7
        },
        X64::MovLoad { b, disp, .. } => if disp < 0x80 {
            if b % 8 == 4 {
                5
            } else {
                4
            }
        } else if b % 8 == 4 {
            8
        } else {
            7
        },
        X64::Bits { i } => match i {
            Bits::Tzcnt { .. } => 5,
            Bits::ShrImm8 { .. } => 4,
            Bits::AddRR { .. } => 3,
            Bits::AndImm8 { .. } => 4,
        },
        X64::Sse { i } => xsse_len(i),
    }
}

/// The bytes a word `mov` to or from `[b + disp]` takes: a disp8 below
/// 0x80, else a disp32, and a SIB for an rsp or r12 base.
pub(crate) open spec fn xmem_len(b: u8, disp: u32) -> int {
    (if disp < 0x80 {
        4int
    } else {
        7int
    }) + (if b % 8 == 4 {
        1int
    } else {
        0int
    })
}

/// The bytes an SSE form takes: 5, `psrlw` and the indexed `movdqu` 6 (an
/// imm8, a SIB), the `movdqu` with a disp32 9.
pub(crate) open spec fn xsse_len(i: Sse) -> int {
    match i {
        Sse::Psrlw { .. } => 6,
        Sse::MovdquBX { .. } => 6,
        Sse::MovdquBD { .. } => 9,
        _ => 5,
    }
}

/// Whether `jcc` with `cc` is taken (SDM Vol. 2A, Jcc: "Jump short if
/// below (CF=1)", ...).
pub(crate) open spec fn xcond(cc: Cc, cf: bool, zf: bool) -> bool {
    match cc {
        Cc::B => cf,
        Cc::Ae => !cf,
        Cc::E => zf,
        Cc::Ne => !zf,
        Cc::Be => cf || zf,
        Cc::A => !cf && !zf,
    }
}

/// The next pc after `i` from `m`, in bytes: `None` for `ret`. A branch's
/// distance is from the end of the instruction.
pub(crate) open spec fn xnext(m: Xm, i: X64) -> Option<int> {
    match i {
        X64::Ret => None,
        X64::Jmp { rel } => Some(m.pc + xlen(i) + srel(rel)),
        X64::Jcc { cc, rel } => if xcond(cc, m.cf, m.zf) {
            Some(m.pc + xlen(i) + srel(rel))
        } else {
            Some(m.pc + xlen(i))
        },
        _ => Some(m.pc + xlen(i)),
    }
}

/// The subset's meaning (the trusted x86-64 model, from the SDM Vol. 2
/// instruction pages): `i` run from `m`, a load reading `v` (any value; a
/// byte load keeps its low 8 bits). `None` for `ret`. A 32-bit form reads
/// a register's low 32 bits and writes its result zero-extended (SDM Vol.
/// 1, 3.4.1.1). `mov`, `movzx`, `endbr64`, `jmp` and `jcc` leave the flags;
/// `add`, `sub`, `cmp` set CF to the carry or borrow and ZF to whether the
/// result is zero; an imm8 or imm32 is sign-extended to a 64-bit form's
/// width, and a 32-bit form's imm32 is the whole operand (SDM Vol. 2A,
/// ADD: "REX.W + 81 /0 id: Add imm32 sign-extended to 64-bits to r/m64";
/// Vol. 2B, SUB: "81 /5 id: Subtract imm32 from r/m32", "REX.W + 81 /5
/// id: Subtract imm32 sign-extended to 64-bits from r/m64"); `test`
/// clears CF and sets ZF to whether the AND, here a
/// register with itself, is zero. `push` and `pop` leave the flags (SDM
/// Vol. 2B, PUSH: "RSP := RSP - 8; Memory[SS:RSP] := SRC"; POP: "DEST :=
/// Memory[SS:RSP]; RSP := RSP + 8"), a word read keeping its low 64 bits.
/// The `mov`s to and from memory leave the flags and address the word at
/// the base plus the sign-extended disp32, wrapping at 2^64 (SDM Vol. 2B,
/// MOV: "DEST := SRC"). Only `push`, `pop` and those `mov`s touch `stk`.
/// The SSE forms ([`xvec`]) leave the flags (none of their pages lists a
/// flag affected) and write one xmm register, `movq` one general register;
/// a `movdqu` load reads its 16 bytes from `v` ([`xlanes`]).
pub(crate) open spec fn xstep(m: Xm, i: X64, v: int) -> Option<Xm> {
    match xnext(m, i) {
        None => None,
        Some(pc) => {
            let r = m.r;
            let n = match i {
                X64::MovRR { d, s } => Xm { r: r.update(d as int, r[s as int]), ..m },
                X64::MovImm32 { d, imm } => Xm { r: r.update(d as int, imm as int), ..m },
                X64::MovzxLoad { d, .. } => Xm { r: r.update(d as int, v % 256), ..m },
                X64::AddImm8 { d, imm } => {
                    let (a, u) = (r[d as int], sx8(imm) % m64());
                    let z = (a + u) % m64();
                    Xm { r: r.update(d as int, z), cf: a + u >= m64(), zf: z == 0, ..m }
                },
                X64::SubImm8 { d, imm } => {
                    let (a, u) = (r[d as int], sx8(imm) % m64());
                    let z = (a - u) % m64();
                    Xm { r: r.update(d as int, z), cf: a < u, zf: z == 0, ..m }
                },
                X64::SubImm8W { d, imm } => {
                    let (a, u) = (w32(r[d as int]), sx8(imm) % m32());
                    let z = (a - u) % m32();
                    Xm { r: r.update(d as int, z), cf: a < u, zf: z == 0, ..m }
                },
                X64::AddImm32 { d, imm } => {
                    let (a, u) = (r[d as int], srel(imm) % m64());
                    let z = (a + u) % m64();
                    Xm { r: r.update(d as int, z), cf: a + u >= m64(), zf: z == 0, ..m }
                },
                X64::SubImm32 { d, imm } => {
                    let (a, u) = (r[d as int], srel(imm) % m64());
                    let z = (a - u) % m64();
                    Xm { r: r.update(d as int, z), cf: a < u, zf: z == 0, ..m }
                },
                X64::SubImm32W { d, imm } => {
                    let (a, u) = (w32(r[d as int]), imm as int);
                    let z = (a - u) % m32();
                    Xm { r: r.update(d as int, z), cf: a < u, zf: z == 0, ..m }
                },
                X64::SubRR { d, s } => {
                    let (a, b) = (r[d as int], r[s as int]);
                    let z = (a - b) % m64();
                    Xm { r: r.update(d as int, z), cf: a < b, zf: z == 0, ..m }
                },
                X64::CmpRR { a, b } => {
                    let (a, b) = (r[a as int], r[b as int]);
                    Xm { cf: a < b, zf: (a - b) % m64() == 0, ..m }
                },
                X64::CmpRRW { a, b } => {
                    let (a, b) = (w32(r[a as int]), w32(r[b as int]));
                    Xm { cf: a < b, zf: (a - b) % m32() == 0, ..m }
                },
                X64::CmpImm8 { a, imm } => {
                    let (a, u) = (r[a as int], sx8(imm) % m64());
                    Xm { cf: a < u, zf: (a - u) % m64() == 0, ..m }
                },
                X64::CmpImm32W { a, imm } => {
                    let a = w32(r[a as int]);
                    Xm { cf: a < imm, zf: (a - imm) % m32() == 0, ..m }
                },
                X64::TestR { a } => Xm { cf: false, zf: r[a as int] == 0, ..m },
                X64::TestRW { a } => Xm { cf: false, zf: w32(r[a as int]) == 0, ..m },
                X64::Push { s } => {
                    let sp = (r[4] - 8) % m64();
                    Xm {
                        r: r.update(4, sp),
                        stk: |a: int|
                            if a == sp {
                                r[s as int]
                            } else {
                                (m.stk)(a)
                            },
                        ..m
                    }
                },
                X64::Pop { d } => Xm { r: r.update(d as int, (m.stk)(r[4]) % m64()).update(4, (r[4] + 8) % m64()), ..m },
                X64::MovStore { .. } => xmov_mem(m, i),
                X64::MovLoad { .. } => xmov_mem(m, i),
                X64::Bits { i } => xbits(m, i),
                X64::Sse { i } => xvec(m, i, v),
                _ => m,
            };
            Some(Xm { pc, ..n })
        },
    }
}

/// The trailing zero bits of `x` from bit `k` up: `tzcnt`'s count (SDM
/// Vol. 2B, TZCNT: "temp := 0; WHILE (temp < OperandSize) and (SRC[temp]
/// = 0) DO temp := temp + 1; DEST := temp").
pub(crate) open spec fn xtz_from(x: u64, k: nat) -> nat
    decreases 64 - k,
{
    if k >= 64 {
        64
    } else if bit64(x, k as int) == 1 {
        k
    } else {
        xtz_from(x, k + 1)
    }
}

/// `tzcnt`, part of [`xstep`] (the trusted model), with `shr` by an imm8
/// and `add` of registers, the 64-bit forms the lowering of the first
/// set lane uses, and `and` of an imm8, the call link's alignment test
/// (SDM Vol. 2B, TZCNT: DEST the count, "CF is set to 1 if
/// the source operand is zero", "ZF is set to 1 in case of zero output";
/// SHR: the count masked to 6 bits, flags unaffected for a count of 0,
/// otherwise CF the last bit shifted out and ZF whether the result is
/// zero; ADD: CF the carry, ZF whether the result is zero; Vol. 2A, AND:
/// "The OF and CF flags are cleared", ZF whether the result is zero, the
/// imm8 sign-extended, [`xsext8`]). Opaque so that
/// the proofs about the other forms do not unfold it.
#[verifier::opaque]
pub(crate) open spec fn xbits(m: Xm, i: Bits) -> Xm {
    let r = m.r;
    match i {
        Bits::Tzcnt { d, s } => {
            let a = r[s as int];
            let z = xtz_from(a as u64, 0) as int;
            Xm { r: r.update(d as int, z), cf: a == 0, zf: z == 0, ..m }
        },
        Bits::ShrImm8 { d, imm } => {
            let c = (imm % 64) as u64;
            let a = r[d as int] as u64;
            if c == 0 {
                m
            } else {
                let z = (a >> c) as int;
                Xm { r: r.update(d as int, z), cf: (a >> ((c - 1) as u64)) & 1u64 == 1u64, zf: z == 0, ..m }
            }
        },
        Bits::AddRR { d, s } => {
            let (a, b) = (r[d as int], r[s as int]);
            let z = (a + b) % m64();
            Xm { r: r.update(d as int, z), cf: a + b >= m64(), zf: z == 0, ..m }
        },
        Bits::AndImm8 { d, imm } => {
            let k = xsext8(imm);
            let z = (r[d as int] as u64 & k) as int;
            Xm { r: r.update(d as int, z), cf: false, zf: z == 0, ..m }
        },
    }
}

/// An imm8 sign-extended to 64 bits (SDM Vol. 2A, 2.2.1.5: `and r/m64,
/// imm8` sign-extends its immediate).
pub(crate) open spec fn xsext8(imm: u8) -> u64 {
    if imm < 0x80 {
        imm as u64
    } else {
        (imm as u64) | 0xFFFF_FFFF_FFFF_FF00u64
    }
}

/// [`xtz_from`] counts as `clz` of the reversed bits does from the same
/// place: `tzcnt` is `rbit; clz` (`lanes::clz64` of `lanes::rbit64`), 64
/// for zero, as aarch64's.
pub(crate) proof fn lemma_xtz(x: u64, k: nat)
    requires
        k <= 64,
    ensures
        xtz_from(x, k) == clz_from(rbit64(x), k),
        xtz_from(x, k) <= 64,
    decreases 64 - k,
{
    if k < 64 {
        lemma_rbit(x, k as int);
        assert(tbit(rbit64(x), k as int) == bit64(x, k as int));
        lemma_xtz(x, k + 1);
    }
}

/// The SSE forms, part of [`xstep`] (the trusted model), on the xmm
/// registers by byte lane (SDM Vol. 2B, MOVDQA: "DEST := SRC"; PSRLW: each
/// word shifted right, "IF (COUNT > 15) THEN DEST := 0"; PAND: "DEST :=
/// DEST AND SRC"; PACKUSWB: the destination's eight signed words, then the
/// source's, each through "SaturateSignedWordToUnsignedByte"; PCMPEQB:
/// "IF DEST[7:0] = SRC[7:0] THEN DEST[7:0] := FFH; ELSE DEST[7:0] := 0";
/// MOVQ r/m64, xmm: "DEST := SRC[63:0]"; MOVDQU xmm1, m128: "DEST :=
/// SRC", the 16 bytes at the address, which a load reads as the value `v`
/// the caller supplies, as the byte loads do; PSUBB: "DEST[7:0] :=
/// DEST[7:0] - SRC[7:0]" a lane, wrapping; PMAXUB: "IF DEST[7:0] >
/// SRC[7:0] THEN DEST[7:0] := DEST[7:0] ELSE DEST[7:0] := SRC[7:0]", the
/// bytes unsigned; POR: "DEST := DEST OR SRC"). Opaque so that the proofs
/// about the other forms do not unfold it.
#[verifier::opaque]
pub(crate) open spec fn xvec(m: Xm, i: Sse, v: int) -> Xm {
    let w = m.xmm;
    match i {
        Sse::MovdquBX { d, .. } => Xm { xmm: vset(w, d as int, xlanes(v)), ..m },
        Sse::MovdquBD { d, .. } => Xm { xmm: vset(w, d as int, xlanes(v)), ..m },
        Sse::Psubb { d, s } => Xm { xmm: vset(w, d as int, sub_lanes(w(d as int), w(s as int))), ..m },
        Sse::Pmaxub { d, s } => Xm { xmm: vset(w, d as int, pmaxub_lanes(w(d as int), w(s as int))), ..m },
        Sse::Por { d, s } => Xm { xmm: vset(w, d as int, orr_lanes(w(d as int), w(s as int))), ..m },
        Sse::Movdqa { d, s } => Xm { xmm: vset(w, d as int, w(s as int)), ..m },
        Sse::Psrlw { d, imm } => Xm { xmm: vset(w, d as int, psrlw_lanes(w(d as int), imm)), ..m },
        Sse::Pand { d, s } => Xm { xmm: vset(w, d as int, and_lanes(w(d as int), w(s as int))), ..m },
        Sse::Packuswb { d, s } => Xm { xmm: vset(w, d as int, packuswb_lanes(w(d as int), w(s as int))), ..m },
        Sse::Pcmpeqb { d, s } => Xm { xmm: vset(w, d as int, pcmpeqb_lanes(w(d as int), w(s as int))), ..m },
        Sse::MovqRX { d, s } => Xm { r: m.r.update(d as int, le64(w(s as int)) as int), ..m },
    }
}

/// The 16-bit lane `j` of `s`: its bytes `2j` and `2j + 1`, little-endian.
pub(crate) open spec fn xword(s: Seq<u8>, j: int) -> u16 {
    (s[2 * j] as u16) | ((s[2 * j + 1] as u16) << 8u16)
}

/// `psrlw`'s lanes: each 16-bit lane of `s` shifted right by `c`, all zero
/// for a count above 15.
pub(crate) open spec fn psrlw_lanes(s: Seq<u8>, c: u8) -> Seq<u8> {
    Seq::new(
        16,
        |i: int|
            if c > 15 {
                0u8
            } else if i % 2 == 0 {
                ((xword(s, i / 2) >> (c as u16)) & 0xFFu16) as u8
            } else {
                ((xword(s, i / 2) >> (c as u16)) >> 8u16) as u8
            },
    )
}

/// A 16-bit lane read as signed and saturated to an unsigned byte: 0 below
/// 0, 255 above 255.
pub(crate) open spec fn xsat(w: u16) -> u8 {
    if w >= 0x8000 {
        0u8
    } else if w > 0xFF {
        0xFFu8
    } else {
        w as u8
    }
}

/// `packuswb`'s lanes: lanes 0-7 the saturated 16-bit lanes of `d`, lanes
/// 8-15 those of `s`.
pub(crate) open spec fn packuswb_lanes(d: Seq<u8>, s: Seq<u8>) -> Seq<u8> {
    Seq::new(
        16,
        |i: int|
            if i < 8 {
                xsat(xword(d, i))
            } else {
                xsat(xword(s, i - 8))
            },
    )
}

/// `pcmpeqb`'s lanes: all ones where `a` and `b` are equal.
pub(crate) open spec fn pcmpeqb_lanes(a: Seq<u8>, b: Seq<u8>) -> Seq<u8> {
    Seq::new(
        16,
        |i: int|
            if a[i] == b[i] {
                0xFFu8
            } else {
                0u8
            },
    )
}

/// `pmaxub`'s lanes: the larger of `a`'s and `b`'s, unsigned, `a`'s
/// where `a` is the larger.
pub(crate) open spec fn pmaxub_lanes(a: Seq<u8>, b: Seq<u8>) -> Seq<u8> {
    Seq::new(
        16,
        |i: int|
            if a[i] > b[i] {
                a[i]
            } else {
                b[i]
            },
    )
}

/// The 16 bytes a `movdqu` load reads, from the value `v` the caller
/// supplies: byte `j` bits `8j` to `8j + 7` of `v`'s low 128 bits, so
/// lane 0 the byte at the address (little-endian, SDM Vol. 1, 1.3.1).
pub(crate) open spec fn xlanes(v: int) -> Seq<u8> {
    Seq::new(16, |j: int| ((v as u128) >> ((8 * j) as u128)) as u8)
}

/// The `mov`s to and from memory, part of [`xstep`] (the trusted model):
/// the store writes `s` into the word at [`xaddr`], the load writes that
/// word, its low 64 bits, into `d`. Opaque so that the proofs about the
/// other forms do not unfold it.
#[verifier::opaque]
pub(crate) open spec fn xmov_mem(m: Xm, i: X64) -> Xm {
    match i {
        X64::MovStore { s, .. } => Xm { stk: xput(m.stk, xaddr(m, i), m.r[s as int]), ..m },
        X64::MovLoad { d, .. } => Xm { r: m.r.update(d as int, (m.stk)(xaddr(m, i)) % m64()), ..m },
        _ => m,
    }
}

/// The memory `stk` with the word at `a` set to `v`.
pub(crate) open spec fn xput(stk: spec_fn(int) -> int, a: int, v: int) -> spec_fn(int) -> int {
    |w: int|
        if w == a {
            v
        } else {
            stk(w)
        }
}

/// The address a load or store reaches: base plus index, or base plus the
/// sign-extended disp32, wrapping at 2^64 (a `movdqu`'s the first of its
/// 16 bytes).
pub(crate) open spec fn xaddr(m: Xm, i: X64) -> int {
    match i {
        X64::MovzxLoad { b, x, .. } => (m.r[b as int] + m.r[x as int]) % m64(),
        X64::MovStore { b, disp, .. } => (m.r[b as int] + srel(disp)) % m64(),
        X64::MovLoad { b, disp, .. } => (m.r[b as int] + srel(disp)) % m64(),
        X64::Sse { i: Sse::MovdquBX { b, x, .. } } => (m.r[b as int] + m.r[x as int]) % m64(),
        X64::Sse { i: Sse::MovdquBD { b, disp, .. } } => (m.r[b as int] + srel(disp)) % m64(),
        _ => 0,
    }
}

/// The instructions of `is` run in turn from `m`, each load reading `v`:
/// `None` once one returns.
pub(crate) open spec fn xsteps(m: Xm, is: Seq<X64>, v: int) -> Option<Xm>
    decreases is.len(),
{
    if is.len() == 0 {
        Some(m)
    } else {
        match xstep(m, is[0], v) {
            None => None,
            Some(n) => xsteps(n, is.subrange(1, is.len() as int), v),
        }
    }
}

/// The meaning keeps a well-formed instruction's registers 16 of 64 bits.
pub(crate) proof fn lemma_xstep_ok(m: Xm, i: X64, v: int)
    requires
        xregs_ok(m.r),
        xwf(i),
    ensures
        xstep(m, i, v) matches Some(n) ==> xregs_ok(n.r),
{
    if i is MovStore || i is MovLoad {
        reveal(xmov_mem);
    }
    if xsse(i) {
        reveal(xvec);
    }
    if let X64::Bits { i: b } = i {
        reveal(xbits);
        if let Bits::Tzcnt { s, .. } = b {
            lemma_xtz(m.r[s as int] as u64, 0);
        }
    }
    if let Some(n) = xstep(m, i, v) {
        assert forall|p: int| 0 <= p < 16 implies 0 <= #[trigger] n.r[p] < m64() by {
            assert(0 <= m.r[p] < m64());
        }
    }
}

/// The SSE forms, [`xvec`]'s: the only ones that read or write an xmm
/// register.
pub(crate) open spec fn xsse(i: X64) -> bool {
    i is Sse
}

/// A form other than the SSE ones leaves the xmm registers.
proof fn lemma_xstep_xmm(m: Xm, i: X64, v: int)
    requires
        !xsse(i),
    ensures
        xstep(m, i, v) matches Some(n) ==> n.xmm == m.xmm,
{
    if i is MovStore || i is MovLoad {
        reveal(xmov_mem);
    }
    if i is Bits {
        reveal(xbits);
    }
}

/// Instructions none of which is an SSE form leave the xmm registers.
proof fn lemma_xsteps_xmm(m: Xm, is: Seq<X64>, v: int)
    requires
        forall|j: int| 0 <= j < is.len() ==> !xsse(#[trigger] is[j]),
    ensures
        xsteps(m, is, v) matches Some(b) ==> b.xmm == m.xmm,
    decreases is.len(),
{
    if is.len() > 0 {
        assert(!xsse(is[0]));
        lemma_xstep_xmm(m, is[0], v);
        if let Some(n) = xstep(m, is[0], v) {
            let rest = is.subrange(1, is.len() as int);
            assert forall|j: int| 0 <= j < rest.len() implies !xsse(#[trigger] rest[j]) by {
                assert(rest[j] == is[j + 1]);
            }
            lemma_xsteps_xmm(n, rest, v);
        }
    }
}

// ---------------------------------------------------------------------
// The encoding (SDM Vol. 2A, 2.1-2.2: REX, opcode, ModRM, SIB, then the
// displacement and immediate, little-endian).

/// A REX prefix, `0100WRXB`: W a 64-bit operand, R, X and B the fourth
/// bit of ModRM.reg, SIB.index and ModRM.rm or SIB.base (SDM Vol. 2A,
/// 2.2.1.2). Every form here but `endbr64`, `ret`, `jmp` and `jcc`, which
/// name no register, carries one, set or not, so each form has one
/// length: first, or for the SSE forms and `tzcnt` right after their
/// mandatory 66 or F3 prefix (Vol. 2A, 2.2.1). A REX with no bit set
/// changes nothing for these forms, which have no byte register operand.
/// (`endbr64`'s F3 is part of its opcode, not a REX.)
pub(crate) open spec fn rex(w: bool, r: u8, x: u8, b: u8) -> u8 {
    0x40u8 | (if w {
        8u8
    } else {
        0u8
    }) | (((r >> 3u8) & 1u8) << 2u8) | (((x >> 3u8) & 1u8) << 1u8) | ((b >> 3u8) & 1u8)
}

/// A ModRM byte, mod 11 (register direct): `reg` and `rm`'s low 3 bits.
pub(crate) open spec fn modrm(reg: u8, rm: u8) -> u8 {
    0xC0u8 | ((reg & 7u8) << 3u8) | (rm & 7u8)
}

/// A SIB byte, scale 1: `x` and `b`'s low 3 bits.
pub(crate) open spec fn sib(x: u8, b: u8) -> u8 {
    ((x & 7u8) << 3u8) | (b & 7u8)
}

/// A 32-bit field, little-endian.
pub(crate) open spec fn le32(v: u32) -> Seq<u8> {
    seq![(v & 0xFF) as u8, ((v >> 8u32) & 0xFF) as u8, ((v >> 16u32) & 0xFF) as u8, (v >> 24u32) as u8]
}

/// A condition's `tttn` field.
pub(crate) open spec fn cc_bits(cc: Cc) -> u8 {
    match cc {
        Cc::B => 2,
        Cc::Ae => 3,
        Cc::E => 4,
        Cc::Ne => 5,
        Cc::Be => 6,
        Cc::A => 7,
    }
}

/// The bytes of `i`, each form from its opcode table row in the SDM Vol.
/// 2.
pub(crate) open spec fn enc(i: X64) -> Seq<u8> {
    match i {
        // ENDBR64: F3 0F 1E FA.
        X64::Endbr64 => seq![0xF3u8, 0x0Fu8, 0x1Eu8, 0xFAu8],
        // RET: C3 (near return).
        X64::Ret => seq![0xC3u8],
        // JMP rel32: E9 cd.
        X64::Jmp { rel } => seq![0xE9u8] + le32(rel),
        // Jcc rel32: 0F 80+tttn cd.
        X64::Jcc { cc, rel } => seq![0x0Fu8, 0x80u8 | cc_bits(cc)] + le32(rel),
        // MOV r/m64, r64: REX.W + 89 /r.
        X64::MovRR { d, s } => seq![rex(true, s, 0, d), 0x89u8, modrm(s, d)],
        // MOV r32, imm32: B8+rd id.
        X64::MovImm32 { d, imm } => seq![rex(false, 0, 0, d), 0xB8u8 | (d & 7u8)] + le32(imm),
        // MOVZX r32, r/m8: 0F B6 /r, r/m8 [base + index] through a SIB
        // (ModRM.rm 100): mod 00, or for an rbp or r13 base (SIB.base 101,
        // which with mod 00 means no base) mod 01 with a zero disp8.
        X64::MovzxLoad { d, b, x } => if b % 8 == 5 {
            seq![rex(false, d, x, b), 0x0Fu8, 0xB6u8, 0x44u8 | ((d & 7u8) << 3u8), sib(x, b), 0x00u8]
        } else {
            seq![rex(false, d, x, b), 0x0Fu8, 0xB6u8, 0x04u8 | ((d & 7u8) << 3u8), sib(x, b)]
        },
        // ADD r/m64, imm8: REX.W + 83 /0 ib.
        X64::AddImm8 { d, imm } => seq![rex(true, 0, 0, d), 0x83u8, modrm(0, d), imm],
        // SUB r/m64, imm8: REX.W + 83 /5 ib.
        X64::SubImm8 { d, imm } => seq![rex(true, 0, 0, d), 0x83u8, modrm(5, d), imm],
        // SUB r/m32, imm8: 83 /5 ib.
        X64::SubImm8W { d, imm } => seq![rex(false, 0, 0, d), 0x83u8, modrm(5, d), imm],
        // ADD r/m64, imm32: REX.W + 81 /0 id.
        X64::AddImm32 { d, imm } => seq![rex(true, 0, 0, d), 0x81u8, modrm(0, d)] + le32(imm),
        // SUB r/m64, imm32: REX.W + 81 /5 id.
        X64::SubImm32 { d, imm } => seq![rex(true, 0, 0, d), 0x81u8, modrm(5, d)] + le32(imm),
        // SUB r/m32, imm32: 81 /5 id.
        X64::SubImm32W { d, imm } => seq![rex(false, 0, 0, d), 0x81u8, modrm(5, d)] + le32(imm),
        // SUB r/m64, r64: REX.W + 29 /r (r/m64 minus r64).
        X64::SubRR { d, s } => seq![rex(true, s, 0, d), 0x29u8, modrm(s, d)],
        // CMP r/m64, r64: REX.W + 39 /r (r/m64 minus r64).
        X64::CmpRR { a, b } => seq![rex(true, b, 0, a), 0x39u8, modrm(b, a)],
        // CMP r/m32, r32: 39 /r.
        X64::CmpRRW { a, b } => seq![rex(false, b, 0, a), 0x39u8, modrm(b, a)],
        // CMP r/m64, imm8: REX.W + 83 /7 ib.
        X64::CmpImm8 { a, imm } => seq![rex(true, 0, 0, a), 0x83u8, modrm(7, a), imm],
        // CMP r/m32, imm32: 81 /7 id.
        X64::CmpImm32W { a, imm } => seq![rex(false, 0, 0, a), 0x81u8, modrm(7, a)] + le32(imm),
        // TEST r/m64, r64: REX.W + 85 /r.
        X64::TestR { a } => seq![rex(true, a, 0, a), 0x85u8, modrm(a, a)],
        // TEST r/m32, r32: 85 /r.
        X64::TestRW { a } => seq![rex(false, a, 0, a), 0x85u8, modrm(a, a)],
        // PUSH r64: 50+rd, REX.B the register's fourth bit (Vol. 2A, 3.1.1.1,
        // Table 3-1; 64-bit in 64-bit mode without REX.W).
        X64::Push { s } => seq![rex(false, 0, 0, s), 0x50u8 | (s & 7u8)],
        // POP r64: 58+rd, as PUSH.
        X64::Pop { d } => seq![rex(false, 0, 0, d), 0x58u8 | (d & 7u8)],
        // MOV r/m64, r64: REX.W + 89 /r, r/m64 [base + disp8] for a disp
        // below 0x80 (mod 01, the disp8 sign-extended, so the same
        // address) or [base + disp32] (mod 10; Vol. 2A, Table 2-2), or for
        // an rsp or r12 base ModRM.rm 100 and a SIB whose index 100 with
        // REX.X clear is none and whose base is the register (Vol. 2A,
        // Table 2-3), as MOV r64, r/m64's below.
        X64::MovStore { b, disp, s } => xmem_enc(0x89u8, s, b, disp),
        // MOV r64, r/m64: REX.W + 8B /r, r/m64 as the store's.
        X64::MovLoad { d, b, disp } => xmem_enc(0x8Bu8, d, b, disp),
        X64::Bits { i } => xbits_enc(i),
        X64::Sse { i } => xsse_enc(i),
    }
}

/// The bytes of a word `mov` with opcode `op`, register `r` and memory
/// operand `[b + disp]` (the store's and the load's layouts, above).
pub(crate) open spec fn xmem_enc(op: u8, r: u8, b: u8, disp: u32) -> Seq<u8> {
    let md: u8 = if disp < 0x80 {
        0x40u8
    } else {
        0x80u8
    };
    let head = if b % 8 == 4 {
        seq![rex(true, r, 0, b), op, md | 0x04u8 | ((r & 7u8) << 3u8), sib(4, b)]
    } else {
        seq![rex(true, r, 0, b), op, md | ((r & 7u8) << 3u8) | (b & 7u8)]
    };
    if disp < 0x80 {
        head.push(disp as u8)
    } else {
        head + le32(disp)
    }
}

/// The bytes of a bit-count or shift form.
pub(crate) open spec fn xbits_enc(i: Bits) -> Seq<u8> {
    match i {
        // TZCNT r64, r/m64: F3 REX.W 0F BC /r (the mandatory F3, then the
        // REX).
        Bits::Tzcnt { d, s } => seq![0xF3u8, rex(true, d, 0, s), 0x0Fu8, 0xBCu8, modrm(d, s)],
        // SHR r/m64, imm8: REX.W + C1 /5 ib.
        Bits::ShrImm8 { d, imm } => seq![rex(true, 0, 0, d), 0xC1u8, modrm(5, d), imm],
        // ADD r/m64, r64: REX.W + 01 /r.
        Bits::AddRR { d, s } => seq![rex(true, s, 0, d), 0x01u8, modrm(s, d)],
        // AND r/m64, imm8: REX.W + 83 /4 ib.
        Bits::AndImm8 { d, imm } => seq![rex(true, 0, 0, d), 0x83u8, modrm(4, d), imm],
    }
}

/// The bytes of an SSE form: the mandatory 66 prefix, then the REX (Vol.
/// 2A, 2.2.1: a REX follows any mandatory prefix), then 0F and the opcode;
/// ModRM mod 11, reg the destination xmm and rm the source.
pub(crate) open spec fn xsse_enc(i: Sse) -> Seq<u8> {
    match i {
        // MOVDQA xmm1, xmm2/m128: 66 0F 6F /r.
        Sse::Movdqa { d, s } => seq![0x66u8, rex(false, d, 0, s), 0x0Fu8, 0x6Fu8, modrm(d, s)],
        // PSRLW xmm1, imm8: 66 0F 71 /2 ib.
        Sse::Psrlw { d, imm } => seq![0x66u8, rex(false, 0, 0, d), 0x0Fu8, 0x71u8, modrm(2, d), imm],
        // PAND xmm1, xmm2/m128: 66 0F DB /r.
        Sse::Pand { d, s } => seq![0x66u8, rex(false, d, 0, s), 0x0Fu8, 0xDBu8, modrm(d, s)],
        // PACKUSWB xmm1, xmm2/m128: 66 0F 67 /r.
        Sse::Packuswb { d, s } => seq![0x66u8, rex(false, d, 0, s), 0x0Fu8, 0x67u8, modrm(d, s)],
        // PCMPEQB xmm1, xmm2/m128: 66 0F 74 /r.
        Sse::Pcmpeqb { d, s } => seq![0x66u8, rex(false, d, 0, s), 0x0Fu8, 0x74u8, modrm(d, s)],
        // MOVQ r/m64, xmm1: 66 REX.W 0F 7E /r, reg the xmm and rm the
        // general register.
        Sse::MovqRX { d, s } => seq![0x66u8, rex(true, s, 0, d), 0x0Fu8, 0x7Eu8, modrm(s, d)],
        // MOVDQU xmm1, xmm2/m128: F3 0F 6F /r (the mandatory F3, then the
        // REX); m128 [base + index] through a SIB (ModRM mod 00, rm 100).
        Sse::MovdquBX { d, b, x } => seq![0xF3u8, rex(false, d, x, b), 0x0Fu8, 0x6Fu8, 0x04u8 | ((d & 7u8) << 3u8), sib(x, b)],
        // MOVDQU, m128 [base + disp32]: mod 10 (Vol. 2A, Table 2-2).
        Sse::MovdquBD { d, b, disp } => seq![0xF3u8, rex(false, d, 0, b), 0x0Fu8, 0x6Fu8, 0x80u8 | ((d & 7u8) << 3u8) | (b & 7u8)]
            + le32(disp),
        // PSUBB xmm1, xmm2/m128: 66 0F F8 /r.
        Sse::Psubb { d, s } => seq![0x66u8, rex(false, d, 0, s), 0x0Fu8, 0xF8u8, modrm(d, s)],
        // PMAXUB xmm1, xmm2/m128: 66 0F DE /r.
        Sse::Pmaxub { d, s } => seq![0x66u8, rex(false, d, 0, s), 0x0Fu8, 0xDEu8, modrm(d, s)],
        // POR xmm1, xmm2/m128: 66 0F EB /r.
        Sse::Por { d, s } => seq![0x66u8, rex(false, d, 0, s), 0x0Fu8, 0xEBu8, modrm(d, s)],
    }
}

/// Each form's encoding is [`xlen`] bytes, the pc its meaning steps by.
pub(crate) proof fn lemma_enc_len(i: X64)
    ensures
        enc(i).len() == xlen(i),
{
    match i {
        X64::Sse { i } => lemma_xsse_enc_len(i),
        X64::Bits { i } => lemma_xbits_enc_len(i),
        _ => lemma_xgp_enc_len(i),
    }
}

/// A general form's encoding is [`xlen`] bytes.
#[verifier::spinoff_prover]
proof fn lemma_xgp_enc_len(i: X64)
    requires
        !(i is Sse || i is Bits),
    ensures
        enc(i).len() == xlen(i),
{
    match i {
        X64::MovStore { b, disp, s } => lemma_xmem_enc_len(b, disp, s, true),
        X64::MovLoad { d, b, disp } => lemma_xmem_enc_len(b, disp, d, false),
        X64::MovzxLoad { .. } => {},
        X64::AddImm32 { .. } | X64::SubImm32 { .. } | X64::SubImm32W { .. } => lemma_ximm32_enc_len(i),
        _ => {},
    }
}

/// The word `mov`s' encodings are [`xlen`] bytes, by their base's form.
proof fn lemma_xmem_enc_len(b: u8, disp: u32, r: u8, store: bool)
    ensures
        store ==> enc(X64::MovStore { b, disp, s: r }).len() == xlen(X64::MovStore { b, disp, s: r }),
        !store ==> enc(X64::MovLoad { d: r, b, disp }).len() == xlen(X64::MovLoad { d: r, b, disp }),
{
}

/// The imm32 `add` and `sub` encodings are 7 bytes.
proof fn lemma_ximm32_enc_len(i: X64)
    requires
        i is AddImm32 || i is SubImm32 || i is SubImm32W,
    ensures
        enc(i).len() == xlen(i),
{
}

/// A bit-count or shift form's encoding is [`xlen`]'s.
proof fn lemma_xbits_enc_len(i: Bits)
    ensures
        xbits_enc(i).len() == xlen(X64::Bits { i }),
{
}

/// An SSE form's encoding is [`xsse_len`] bytes.
proof fn lemma_xsse_enc_len(i: Sse)
    ensures
        xsse_enc(i).len() == xsse_len(i),
{
}

/// [`rex`], computed.
fn rex_exec(w: bool, r: u8, x: u8, b: u8) -> (o: u8)
    ensures
        o == rex(w, r, x, b),
{
    0x40u8 | (if w {
        8u8
    } else {
        0u8
    }) | (((r >> 3u8) & 1u8) << 2u8) | (((x >> 3u8) & 1u8) << 1u8) | ((b >> 3u8) & 1u8)
}

/// [`modrm`], computed.
fn modrm_exec(reg: u8, rm: u8) -> (o: u8)
    ensures
        o == modrm(reg, rm),
{
    0xC0u8 | ((reg & 7u8) << 3u8) | (rm & 7u8)
}

/// [`sib`], computed.
fn sib_exec(x: u8, b: u8) -> (o: u8)
    ensures
        o == sib(x, b),
{
    ((x & 7u8) << 3u8) | (b & 7u8)
}

/// [`cc_bits`], computed.
fn cc_bits_exec(cc: Cc) -> (o: u8)
    ensures
        o == cc_bits(cc),
{
    match cc {
        Cc::B => 2,
        Cc::Ae => 3,
        Cc::E => 4,
        Cc::Ne => 5,
        Cc::Be => 6,
        Cc::A => 7,
    }
}

/// Appends [`le32`] of `v` to `out`, within its capacity.
fn push_le32(out: &mut Vec<u8>, v: u32)
    requires
        old(out)@.len() + 4 <= spec_capacity(old(out)),
    ensures
        final(out)@ == old(out)@ + le32(v),
        spec_capacity(final(out)) == spec_capacity(old(out)),
{
    push_within(out, (v & 0xFF) as u8);
    push_within(out, ((v >> 8u32) & 0xFF) as u8);
    push_within(out, ((v >> 16u32) & 0xFF) as u8);
    push_within(out, (v >> 24u32) as u8);
    assert(out@ =~= old(out)@ + le32(v));
}

/// Appends `bytes` to `out`, within its capacity.
fn push_all(out: &mut Vec<u8>, bytes: &[u8])
    requires
        old(out)@.len() + bytes@.len() <= spec_capacity(old(out)),
    ensures
        final(out)@ == old(out)@ + bytes@,
        spec_capacity(final(out)) == spec_capacity(old(out)),
{
    let mut k = 0;
    while k < bytes.len()
        invariant
            k <= bytes.len(),
            out@ == old(out)@ + bytes@.subrange(0, k as int),
            spec_capacity(out) == spec_capacity(old(out)),
            old(out)@.len() + bytes@.len() <= spec_capacity(old(out)),
        decreases bytes.len() - k,
    {
        push_within(out, bytes[k]);
        k += 1;
        assert(out@ =~= old(out)@ + bytes@.subrange(0, k as int));
    }
    assert(bytes@.subrange(0, bytes.len() as int) =~= bytes@);
}

/// [`enc`], computed: the bytes of `i` appended to `out`, within its
/// capacity, so that nothing allocates.
// Called only by the x86-64 placement (`xemit`) and the tests: nothing
// emits x86-64 code.
#[allow(dead_code)]
pub(crate) fn enc_into(out: &mut Vec<u8>, i: X64)
    requires
        old(out)@.len() + xlen(i) <= spec_capacity(old(out)),
    ensures
        final(out)@ == old(out)@ + enc(i),
        spec_capacity(final(out)) == spec_capacity(old(out)),
{
    match i {
        X64::Bits { i } => enc_bits_into(out, i),
        X64::Sse { i } => enc_sse_into(out, i),
        _ => enc_gp_into(out, i),
    }
}

/// [`enc_into`] of a bit-count or shift form.
fn enc_bits_into(out: &mut Vec<u8>, i: Bits)
    requires
        old(out)@.len() + xlen(X64::Bits { i }) <= spec_capacity(old(out)),
    ensures
        final(out)@ == old(out)@ + xbits_enc(i),
        spec_capacity(final(out)) == spec_capacity(old(out)),
{
    let ghost o0 = out@;
    match i {
        Bits::Tzcnt { d, s } => push_all(out, &[0xF3u8, rex_exec(true, d, 0, s), 0x0Fu8, 0xBCu8, modrm_exec(d, s)]),
        Bits::ShrImm8 { d, imm } => push_all(out, &[rex_exec(true, 0, 0, d), 0xC1u8, modrm_exec(5, d), imm]),
        Bits::AddRR { d, s } => push_all(out, &[rex_exec(true, s, 0, d), 0x01u8, modrm_exec(s, d)]),
        Bits::AndImm8 { d, imm } => push_all(out, &[rex_exec(true, 0, 0, d), 0x83u8, modrm_exec(4, d), imm]),
    }
    assert(out@ =~= o0 + xbits_enc(i));
}

/// [`enc_into`] of an SSE form.
fn enc_sse_into(out: &mut Vec<u8>, i: Sse)
    requires
        old(out)@.len() + xsse_len(i) <= spec_capacity(old(out)),
    ensures
        final(out)@ == old(out)@ + xsse_enc(i),
        spec_capacity(final(out)) == spec_capacity(old(out)),
{
    let ghost o0 = out@;
    match i {
        Sse::Movdqa { d, s } => push_all(out, &[0x66u8, rex_exec(false, d, 0, s), 0x0Fu8, 0x6Fu8, modrm_exec(d, s)]),
        Sse::Psrlw { d, imm } => push_all(out, &[0x66u8, rex_exec(false, 0, 0, d), 0x0Fu8, 0x71u8, modrm_exec(2, d), imm]),
        Sse::Pand { d, s } => push_all(out, &[0x66u8, rex_exec(false, d, 0, s), 0x0Fu8, 0xDBu8, modrm_exec(d, s)]),
        Sse::Packuswb { d, s } => push_all(out, &[0x66u8, rex_exec(false, d, 0, s), 0x0Fu8, 0x67u8, modrm_exec(d, s)]),
        Sse::Pcmpeqb { d, s } => push_all(out, &[0x66u8, rex_exec(false, d, 0, s), 0x0Fu8, 0x74u8, modrm_exec(d, s)]),
        Sse::MovqRX { d, s } => push_all(out, &[0x66u8, rex_exec(true, s, 0, d), 0x0Fu8, 0x7Eu8, modrm_exec(s, d)]),
        Sse::MovdquBX { d, b, x } => push_all(
            out,
            &[0xF3u8, rex_exec(false, d, x, b), 0x0Fu8, 0x6Fu8, 0x04u8 | ((d & 7u8) << 3u8), sib_exec(x, b)],
        ),
        Sse::MovdquBD { d, b, disp } => push_d32(
            out,
            &[0xF3u8, rex_exec(false, d, 0, b), 0x0Fu8, 0x6Fu8, 0x80u8 | ((d & 7u8) << 3u8) | (b & 7u8)],
            disp,
        ),
        Sse::Psubb { d, s } => push_all(out, &[0x66u8, rex_exec(false, d, 0, s), 0x0Fu8, 0xF8u8, modrm_exec(d, s)]),
        Sse::Pmaxub { d, s } => push_all(out, &[0x66u8, rex_exec(false, d, 0, s), 0x0Fu8, 0xDEu8, modrm_exec(d, s)]),
        Sse::Por { d, s } => push_all(out, &[0x66u8, rex_exec(false, d, 0, s), 0x0Fu8, 0xEBu8, modrm_exec(d, s)]),
    }
    assert(out@ =~= o0 + xsse_enc(i));
}

/// [`enc_into`] of a general form: neither SSE nor a bit count or shift.
#[verifier::spinoff_prover]
fn enc_gp_into(out: &mut Vec<u8>, i: X64)
    requires
        !(i is Sse || i is Bits),
        old(out)@.len() + xlen(i) <= spec_capacity(old(out)),
    ensures
        final(out)@ == old(out)@ + enc(i),
        spec_capacity(final(out)) == spec_capacity(old(out)),
{
    let ghost o0 = out@;
    match i {
        X64::Endbr64 => push_all(out, &[0xF3u8, 0x0Fu8, 0x1Eu8, 0xFAu8]),
        X64::Ret => push_all(out, &[0xC3u8]),
        X64::Jmp { rel } => push_d32(out, &[0xE9u8], rel),
        X64::Jcc { cc, rel } => push_d32(out, &[0x0Fu8, 0x80u8 | cc_bits_exec(cc)], rel),
        X64::MovRR { d, s } => push_all(out, &[rex_exec(true, s, 0, d), 0x89u8, modrm_exec(s, d)]),
        X64::MovImm32 { d, imm } => push_d32(out, &[rex_exec(false, 0, 0, d), 0xB8u8 | (d & 7u8)], imm),
        X64::MovzxLoad { d, b, x } => if b % 8 == 5 {
            push_all(
                out,
                &[rex_exec(false, d, x, b), 0x0Fu8, 0xB6u8, 0x44u8 | ((d & 7u8) << 3u8), sib_exec(x, b), 0x00u8],
            );
        } else {
            push_all(out, &[rex_exec(false, d, x, b), 0x0Fu8, 0xB6u8, 0x04u8 | ((d & 7u8) << 3u8), sib_exec(x, b)]);
        },
        X64::AddImm8 { d, imm } => push_all(out, &[rex_exec(true, 0, 0, d), 0x83u8, modrm_exec(0, d), imm]),
        X64::SubImm8 { d, imm } => push_all(out, &[rex_exec(true, 0, 0, d), 0x83u8, modrm_exec(5, d), imm]),
        X64::SubImm8W { d, imm } => push_all(out, &[rex_exec(false, 0, 0, d), 0x83u8, modrm_exec(5, d), imm]),
        X64::AddImm32 { .. } | X64::SubImm32 { .. } | X64::SubImm32W { .. } | X64::MovStore { .. }
        | X64::MovLoad { .. } => enc_d32_into(out, i),
        X64::SubRR { d, s } => push_all(out, &[rex_exec(true, s, 0, d), 0x29u8, modrm_exec(s, d)]),
        X64::CmpRR { a, b } => push_all(out, &[rex_exec(true, b, 0, a), 0x39u8, modrm_exec(b, a)]),
        X64::CmpRRW { a, b } => push_all(out, &[rex_exec(false, b, 0, a), 0x39u8, modrm_exec(b, a)]),
        X64::CmpImm8 { a, imm } => push_all(out, &[rex_exec(true, 0, 0, a), 0x83u8, modrm_exec(7, a), imm]),
        X64::CmpImm32W { a, imm } => push_d32(out, &[rex_exec(false, 0, 0, a), 0x81u8, modrm_exec(7, a)], imm),
        X64::TestR { a } => push_all(out, &[rex_exec(true, a, 0, a), 0x85u8, modrm_exec(a, a)]),
        X64::TestRW { a } => push_all(out, &[rex_exec(false, a, 0, a), 0x85u8, modrm_exec(a, a)]),
        X64::Push { s } => push_all(out, &[rex_exec(false, 0, 0, s), 0x50u8 | (s & 7u8)]),
        X64::Pop { d } => push_all(out, &[rex_exec(false, 0, 0, d), 0x58u8 | (d & 7u8)]),
        _ => {},
    }
    assert(out@ =~= o0 + enc(i));
}

/// [`enc_into`] of the general forms that end in a 32-bit field after a
/// register or memory operand: the imm32 `add`s and `sub`s and the word
/// `mov`s to and from memory.
#[verifier::spinoff_prover]
fn enc_d32_into(out: &mut Vec<u8>, i: X64)
    requires
        i is AddImm32 || i is SubImm32 || i is SubImm32W || i is MovStore || i is MovLoad,
        old(out)@.len() + xlen(i) <= spec_capacity(old(out)),
    ensures
        final(out)@ == old(out)@ + enc(i),
        spec_capacity(final(out)) == spec_capacity(old(out)),
{
    let ghost o0 = out@;
    match i {
        X64::AddImm32 { d, imm } => push_d32(out, &[rex_exec(true, 0, 0, d), 0x81u8, modrm_exec(0, d)], imm),
        X64::SubImm32 { d, imm } => push_d32(out, &[rex_exec(true, 0, 0, d), 0x81u8, modrm_exec(5, d)], imm),
        X64::SubImm32W { d, imm } => push_d32(out, &[rex_exec(false, 0, 0, d), 0x81u8, modrm_exec(5, d)], imm),
        X64::MovStore { b, disp, s } => enc_mem_into(out, 0x89u8, s, b, disp),
        X64::MovLoad { d, b, disp } => enc_mem_into(out, 0x8Bu8, d, b, disp),
        _ => {},
    }
    assert(out@ =~= o0 + enc(i));
}

/// [`xmem_enc`], appended to `out` within its capacity.
fn enc_mem_into(out: &mut Vec<u8>, op: u8, r: u8, b: u8, disp: u32)
    requires
        old(out)@.len() + xmem_len(b, disp) <= spec_capacity(old(out)),
    ensures
        final(out)@ == old(out)@ + xmem_enc(op, r, b, disp),
        spec_capacity(final(out)) == spec_capacity(old(out)),
{
    let ghost o0 = out@;
    let md: u8 = if disp < 0x80 {
        0x40u8
    } else {
        0x80u8
    };
    if b % 8 == 4 {
        push_all(out, &[rex_exec(true, r, 0, b), op, md | 0x04u8 | ((r & 7u8) << 3u8), sib_exec(4, b)]);
    } else {
        push_all(out, &[rex_exec(true, r, 0, b), op, md | ((r & 7u8) << 3u8) | (b & 7u8)]);
    }
    if disp < 0x80 {
        push_within(out, disp as u8);
    } else {
        push_le32(out, disp);
    }
    assert(out@ =~= o0 + xmem_enc(op, r, b, disp));
}

/// Appends `head` then [`le32`] of `v` to `out`, within its capacity: a
/// form whose last field is 32 bits.
fn push_d32(out: &mut Vec<u8>, head: &[u8], v: u32)
    requires
        old(out)@.len() + head@.len() + 4 <= spec_capacity(old(out)),
    ensures
        final(out)@ == old(out)@ + (head@ + le32(v)),
        spec_capacity(final(out)) == spec_capacity(old(out)),
{
    push_all(out, head);
    push_le32(out, v);
    assert(out@ =~= old(out)@ + (head@ + le32(v)));
}

// ---------------------------------------------------------------------
// The register map.

/// The machine register x86-64 keeps the linear file's virtual register
/// `v` in: x0-x5 in the SysV argument registers in order (rdi, rsi, rdx,
/// rcx, r8, r9), x6 in rax, x7 r10, x8 r11, x9 rbx, x10-x13 r12-r15. rsp
/// and rbp hold none. Past the linear file, which names none of them, x14,
/// x15 and x16 are where the backtracking map keeps them ([`xp_bt`]: r8,
/// r14, r10), so that [`x64s`] lowers the operations both files share for
/// either; the backtracking file's spilled registers are never read
/// through `xp`.
pub(crate) open spec fn xp(v: int) -> u8 {
    if v == 0 {
        7
    } else if v == 1 {
        6
    } else if v == 2 {
        2
    } else if v == 3 {
        1
    } else if v == 4 {
        8
    } else if v == 5 {
        9
    } else if v == 6 {
        0
    } else if v == 7 {
        10
    } else if v == 8 {
        11
    } else if v == 9 {
        3
    } else if v == 10 {
        12
    } else if v == 11 {
        13
    } else if v == 12 {
        14
    } else if v == 14 {
        8
    } else if v == 15 {
        14
    } else if v == 16 {
        10
    } else {
        15
    }
}

/// The virtual register machine register `p` holds, [`xp`]'s inverse: 14
/// (none of the file's) for rsp and rbp.
pub(crate) open spec fn xv(p: int) -> int {
    if p == 7 {
        0
    } else if p == 6 {
        1
    } else if p == 2 {
        2
    } else if p == 1 {
        3
    } else if p == 8 {
        4
    } else if p == 9 {
        5
    } else if p == 0 {
        6
    } else if p == 10 {
        7
    } else if p == 11 {
        8
    } else if p == 3 {
        9
    } else if p == 12 {
        10
    } else if p == 13 {
        11
    } else if p == 14 {
        12
    } else if p == 15 {
        13
    } else {
        14
    }
}

/// x86-64's register map for the linear file: [`xp`], no spill slot.
pub(crate) open spec fn x64_map() -> spec_fn(int) -> Loc {
    |v: int| Loc::Reg(xp(v) as int)
}

/// [`xp`] of a register of the file is a machine register other than rsp
/// and rbp, and [`xv`] undoes it.
pub(crate) proof fn lemma_xp(v: int)
    requires
        0 <= v < 14,
    ensures
        0 <= xp(v) < 16,
        xp(v) != 4 && xp(v) != 5,
        xv(xp(v) as int) == v,
{
}

/// x86-64's vector map: v0, v1, v4 and v5 in xmm0, xmm1, xmm4 and xmm5,
/// v16-v23 in xmm8-xmm15. xmm2, xmm3, xmm6 and xmm7 hold none of
/// `regs::vfile`'s, free for the vector lowerings' own values (the nibble
/// mask's `0x00FF` word constant among them, REFACTOR-PLAN 17b-vec).
pub(crate) open spec fn x64_vmap() -> spec_fn(int) -> int {
    |r: int|
        if r >= 16 {
            r - 8
        } else {
            r
        }
}

/// x86-64's vector map is a vector map on its 16 xmm registers
/// (`regs::vmap_ok`), keeps the narrowed mask's registers v4 and v5 in
/// xmm4 and xmm5, and leaves xmm2, xmm3, xmm6 and xmm7 free.
pub(crate) proof fn lemma_x64_vmap()
    ensures
        vmap_ok(x64_vmap(), 16),
        x64_vmap()(4) == 4 && x64_vmap()(5) == 5,
        forall|r: int| #[trigger] vfile(r) ==> { let p = x64_vmap()(r); p != 2 && p != 3 && p != 6 && p != 7 },
{
}

/// x86-64's map is a register map for the linear file on its 16
/// registers, with no spill slot, and holds nothing in rsp or rbp.
pub(crate) proof fn lemma_x64_map()
    ensures
        map_ok(x64_map(), File::Lin, 16),
        forall|k: int| !spills(x64_map(), File::Lin, k),
        forall|v: int| 0 <= v < nregs(File::Lin) ==> #[trigger] x64_map()(v) != Loc::Reg(4) && x64_map()(v) != Loc::Reg(5),
{
    assert forall|v: int| 0 <= v < nregs(File::Lin) implies match #[trigger] x64_map()(v) {
        Loc::Reg(p) => 0 <= p < 16,
        Loc::Spill(k) => 0 <= k && !super::regs::hot(File::Lin, v),
    } && x64_map()(v) != Loc::Reg(4) && x64_map()(v) != Loc::Reg(5) by {
        lemma_xp(v);
    }
    assert forall|a: int, b: int| 0 <= a < nregs(File::Lin) && 0 <= b < nregs(File::Lin) && a != b implies #[trigger] x64_map()(
        a,
    ) != #[trigger] x64_map()(b) by {
        lemma_xp(a);
        lemma_xp(b);
    }
}

/// Where x86-64 keeps the backtracking file's virtual register `v`: x0-x3,
/// x5, x9 and x10 where the linear map keeps them (rdi, rsi, rdx, rcx, r9,
/// rbx, r12), so the vector lowerings serve both files; x6 (the frame
/// pointer) in rax, x8 (the calls left) r11, x11 r13, x13 (the heap bytes
/// left) r15, x14 r8, x15 r14, x16 (the frame being built) r10. Four of the
/// cold registers spill: x4 (the frame region's base) to slot 0, x7 (its
/// limit) 1, x12 (the whole length, BT-send) 2 and x17 (a repeat's start) 3. rsp and rbp hold
/// none.
pub(crate) open spec fn xp_bt(v: int) -> Loc {
    if v == 0 {
        Loc::Reg(7)
    } else if v == 1 {
        Loc::Reg(6)
    } else if v == 2 {
        Loc::Reg(2)
    } else if v == 3 {
        Loc::Reg(1)
    } else if v == 4 {
        Loc::Spill(0)
    } else if v == 5 {
        Loc::Reg(9)
    } else if v == 6 {
        Loc::Reg(0)
    } else if v == 7 {
        Loc::Spill(1)
    } else if v == 8 {
        Loc::Reg(11)
    } else if v == 9 {
        Loc::Reg(3)
    } else if v == 10 {
        Loc::Reg(12)
    } else if v == 11 {
        Loc::Reg(13)
    } else if v == 12 {
        Loc::Spill(2)
    } else if v == 13 {
        Loc::Reg(15)
    } else if v == 14 {
        Loc::Reg(8)
    } else if v == 15 {
        Loc::Reg(14)
    } else if v == 16 {
        Loc::Reg(10)
    } else {
        Loc::Spill(3)
    }
}

/// The virtual register a location holds under [`xp_bt`], its inverse: 18
/// (none of the file's) for rsp, rbp and spill slots from 4.
pub(crate) open spec fn xv_bt(l: Loc) -> int {
    match l {
        Loc::Reg(p) => if p == 7 {
            0
        } else if p == 6 {
            1
        } else if p == 2 {
            2
        } else if p == 1 {
            3
        } else if p == 9 {
            5
        } else if p == 0 {
            6
        } else if p == 11 {
            8
        } else if p == 3 {
            9
        } else if p == 12 {
            10
        } else if p == 13 {
            11
        } else if p == 15 {
            13
        } else if p == 8 {
            14
        } else if p == 14 {
            15
        } else if p == 10 {
            16
        } else {
            18
        },
        Loc::Spill(k) => if k == 0 {
            4
        } else if k == 1 {
            7
        } else if k == 2 {
            12
        } else if k == 3 {
            17
        } else {
            18
        },
    }
}

/// x86-64's register map for the backtracking file: [`xp_bt`].
pub(crate) open spec fn x64_map_bt() -> spec_fn(int) -> Loc {
    |v: int| xp_bt(v)
}

/// The backtracking file's registers [`xp_bt`] keeps in a spill slot: x4,
/// x7, x12 and x17.
pub(crate) open spec fn xspilled(v: int) -> bool {
    v == 4 || v == 7 || v == 12 || v == 17
}

/// The spill slot [`xp_bt`] keeps a spilled register in.
pub(crate) open spec fn xslot_bt(v: int) -> int {
    if v == 4 {
        0
    } else if v == 7 {
        1
    } else if v == 12 {
        2
    } else {
        3
    }
}

/// Spill slot `k`'s word, as a disp from rsp in the body of the frame
/// [`xpro`] leaves: slots 0 and 1 (x4, the frame region's base, and x7, its
/// limit, which no operation writes) the call's two stack arguments, `top`
/// and `limit`, read where the caller put them (80 and 88: `top` is the
/// region's base at the entry, `btcheck::entry_bt`); slot 3 (x17) the word
/// at rsp and slot 2 (x12, the whole length once copied by `mov x12, x1`,
/// BT-send; no shipped program names it yet) the one above it, the
/// prologue's two spill words below the saved registers.
pub(crate) open spec fn xspd(k: int) -> u32 {
    if k == 0 {
        80
    } else if k == 1 {
        88
    } else if k == 2 {
        8
    } else {
        0
    }
}

/// Machine register `d` := the backtracking file's register `v`: a `mov`
/// from its machine register, or from its spill slot's word.
pub(crate) open spec fn xget(d: u8, v: int) -> X64 {
    if xspilled(v) {
        X64::MovLoad { d, b: 4, disp: xspd(xslot_bt(v)) }
    } else {
        X64::MovRR { d, s: xp(v) }
    }
}

/// [`xp_bt`] of a register of the backtracking file is a machine register
/// other than rsp and rbp or one of four spill slots, a spill only for a
/// cold register, and [`xv_bt`] undoes it.
pub(crate) proof fn lemma_xp_bt(v: int)
    requires
        0 <= v < 18,
    ensures
        match xp_bt(v) {
            Loc::Reg(p) => 0 <= p < 16 && p != 4 && p != 5,
            Loc::Spill(k) => 0 <= k < 4 && !super::regs::hot(File::Bt, v),
        },
        xv_bt(xp_bt(v)) == v,
{
}

/// x86-64's backtracking map is a register map for the backtracking file
/// on its 16 registers, spilling to slots 0-3 only and to each of them,
/// holding nothing in rsp or rbp, and keeping the registers the vector
/// lowerings read (x0-x3, x5, x9, x10) where the linear map does.
pub(crate) proof fn lemma_x64_map_bt()
    ensures
        map_ok(x64_map_bt(), File::Bt, 16),
        forall|k: int| spills(x64_map_bt(), File::Bt, k) <==> 0 <= k < 4,
        forall|v: int| 0 <= v < nregs(File::Bt) ==> #[trigger] x64_map_bt()(v) != Loc::Reg(4) && x64_map_bt()(v) != Loc::Reg(5),
        forall|v: int|
            v == 0 || v == 1 || v == 2 || v == 3 || v == 5 || v == 9 || v == 10 ==> #[trigger] x64_map_bt()(v) == x64_map()(v),
{
    assert forall|v: int| 0 <= v < nregs(File::Bt) implies match #[trigger] x64_map_bt()(v) {
        Loc::Reg(p) => 0 <= p < 16,
        Loc::Spill(k) => 0 <= k && !super::regs::hot(File::Bt, v),
    } && x64_map_bt()(v) != Loc::Reg(4) && x64_map_bt()(v) != Loc::Reg(5) by {
        lemma_xp_bt(v);
    }
    assert forall|a: int, b: int| 0 <= a < nregs(File::Bt) && 0 <= b < nregs(File::Bt) && a != b implies #[trigger] x64_map_bt()(
        a,
    ) != #[trigger] x64_map_bt()(b) by {
        lemma_xp_bt(a);
        lemma_xp_bt(b);
    }
    assert forall|k: int| spills(x64_map_bt(), File::Bt, k) <==> 0 <= k < 4 by {
        if spills(x64_map_bt(), File::Bt, k) {
            let v = choose|v: int| 0 <= v < nregs(File::Bt) && #[trigger] x64_map_bt()(v) == Loc::Spill(k);
            lemma_xp_bt(v);
        }
        if k == 0 {
            assert(x64_map_bt()(4) == Loc::Spill(0));
        } else if k == 1 {
            assert(x64_map_bt()(7) == Loc::Spill(1));
        } else if k == 2 {
            assert(x64_map_bt()(12) == Loc::Spill(2));
        } else if k == 3 {
            assert(x64_map_bt()(17) == Loc::Spill(3));
        }
    }
}

/// The operations of the backtracking code x86-64's lowering will be
/// proved for, as far as their kinds and branches go: each of a kind
/// x86-64 lowers ([`xkind`]), the landing pad first and nowhere else, and
/// each branch to an operation after the first and inside the code.
/// `btemit::emit` ensures it of the operations it placed.
pub(crate) open spec fn xkinds_bt(os: Seq<Op>) -> bool {
    &&& forall|q: int| 0 <= q < os.len() ==> xkind(#[trigger] os[q])
    &&& forall|q: int| 1 <= q < os.len() ==> !(#[trigger] os[q] is Entry)
    &&& forall|q: int| 0 <= q < os.len() && nbranch(#[trigger] os[q]) ==> 1 <= ntarget(q, os[q]) < os.len()
}

/// The emitters' operations, each of a kind x86-64 lowers, relinked, are
/// still: the relink changes only a branch's field.
pub(crate) proof fn lemma_relink_kinds(os: Seq<Op>)
    requires
        forall|q: int| 0 <= q < os.len() ==> xkind(#[trigger] os[q]),
    ensures
        forall|q: int| 0 <= q < super::link::relink(os).len() ==> xkind(#[trigger] super::link::relink(os)[q]),
{
    let r = super::link::relink(os);
    assert forall|q: int| 0 <= q < r.len() implies xkind(#[trigger] r[q]) by {
        assert(r[q] == super::link::relink_op(os, q));
        assert(xkind(os[q]));
    }
}

/// The machine registers `r` hold the neutral registers `nx` of the linear
/// file through [`x64_map`], 16 of 64 bits.
pub(crate) open spec fn x64_regs(nx: Seq<int>, r: Seq<int>) -> bool {
    &&& regs_rel(x64_map(), File::Lin, nx, r, Seq::empty())
    &&& xregs_ok(r)
}

/// [`x64_regs`] at virtual register `v`: its machine register holds it,
/// a value of 64 bits.
proof fn lemma_x64_at(nx: Seq<int>, r: Seq<int>, v: int)
    requires
        x64_regs(nx, r),
        0 <= v < 14,
    ensures
        v < nx.len(),
        r.len() == 16,
        r[xp(v) as int] == nx[v],
        0 <= nx[v] < m64(),
        0 <= xp(v) < 16,
        xp(v) != 4 && xp(v) != 5,
        xv(xp(v) as int) == v,
{
    lemma_xp(v);
    assert(x64_map()(v) == Loc::Reg(xp(v) as int));
    assert(0 <= r[xp(v) as int] < m64());
}

/// [`x64_regs`] at every register of the file, each machine register
/// named.
proof fn lemma_x64_regs(nx: Seq<int>, r: Seq<int>)
    requires
        x64_regs(nx, r),
    ensures
        xregs_ok(r),
        14 <= nx.len(),
        r[7] == nx[0] && r[6] == nx[1] && r[2] == nx[2] && r[1] == nx[3] && r[8] == nx[4] && r[9] == nx[5],
        r[0] == nx[6] && r[10] == nx[7] && r[11] == nx[8] && r[3] == nx[9],
        r[12] == nx[10] && r[13] == nx[11] && r[14] == nx[12] && r[15] == nx[13],
{
    lemma_x64_at(nx, r, 0);
    lemma_x64_at(nx, r, 1);
    lemma_x64_at(nx, r, 2);
    lemma_x64_at(nx, r, 3);
    lemma_x64_at(nx, r, 4);
    lemma_x64_at(nx, r, 5);
    lemma_x64_at(nx, r, 6);
    lemma_x64_at(nx, r, 7);
    lemma_x64_at(nx, r, 8);
    lemma_x64_at(nx, r, 9);
    lemma_x64_at(nx, r, 10);
    lemma_x64_at(nx, r, 11);
    lemma_x64_at(nx, r, 12);
    lemma_x64_at(nx, r, 13);
}

/// Writing virtual register `t` and its machine register alike keeps the
/// relation.
proof fn lemma_x64_write(nx: Seq<int>, r: Seq<int>, t: int, z: int)
    requires
        x64_regs(nx, r),
        0 <= t < 14,
        0 <= z < m64(),
    ensures
        x64_regs(nx.update(t, z), r.update(xp(t) as int, z)),
{
    lemma_x64_at(nx, r, t);
    let (ny, s) = (nx.update(t, z), r.update(xp(t) as int, z));
    assert forall|p: int| 0 <= p < 16 implies 0 <= #[trigger] s[p] < m64() by {
        assert(0 <= r[p] < m64());
    }
    assert forall|v: int| 0 <= v < nregs(File::Lin) implies v < ny.len() && match #[trigger] x64_map()(v) {
        Loc::Reg(p) => 0 <= p < s.len() && s[p] == ny[v],
        Loc::Spill(k) => 0 <= k < Seq::<int>::empty().len() && Seq::<int>::empty()[k] == ny[v],
    } by {
        lemma_x64_at(nx, r, v);
    }
}

/// The neutral flags `n.fa`, `n.fb` read through CF and ZF: CF the
/// unsigned below, ZF the equal, as the conditions the lowering's `jcc`s
/// test read them.
pub(crate) open spec fn xflags(n: Mach, m: Xm) -> bool {
    m.cf == (n.fa < n.fb) && m.zf == (n.fa == n.fb)
}

// ---------------------------------------------------------------------
// The lowering.

/// The operations lowered: the anchored linear code's scalar operations.
pub(crate) open spec fn x64_op(o: Op) -> bool {
    o is Entry || o is Ret || o is Jump || o is Br || o is BrPos || o is BrW || o is BrX || o is CmpPosLen || o is CmpWImm
        || o is CmpTemps || o is CmpLeft16 || o is CmpEndNone || o is LoadUnit || o is LoadTable || o is IncPos
        || o is AddPos16 || o is PrevPos || o is SetW || o is Answer || o is MarkEnd || o is UnitsLeft || o is MarkTry
        || o is BackToTry || o is SetTries || o is DecTries
}

/// The slot operations lowered: the three stores and the load of a slot,
/// each naming a slot below `check::WIDE`, a store of the position into
/// `out` (x3) or `path` (x4), as `check::wf`'s operands do.
pub(crate) open spec fn xslot_op(o: Op) -> bool {
    match o {
        Op::StorePos { b, k } => (b == 3 || b == 4) && k < WIDE,
        Op::StoreOut { k, .. } => k < WIDE,
        Op::StorePath { k, .. } => k < WIDE,
        Op::LoadPath { k, .. } => k < WIDE,
        _ => false,
    }
}

/// The slot a slot operation names.
pub(crate) open spec fn xslot_of(o: Op) -> int {
    match o {
        Op::StorePos { k, .. } => k as int,
        Op::StoreOut { k, .. } => k as int,
        Op::StorePath { k, .. } => k as int,
        Op::LoadPath { k, .. } => k as int,
        _ => 0,
    }
}

/// The operations x86-64 lowers: the scalar ones ([`x64_op`]), the slot
/// ones ([`xslot_op`]), the narrowed mask ([`xvmask`]), the first set
/// lane ([`xvfirst`]) and the other vector operations ([`xvec_op`]).
pub(crate) open spec fn x64_low(o: Op) -> bool {
    x64_op(o) || xslot_op(o) || o is VMaskNarrow || o is VFirst || xvec_op(o)
}

/// The backtracking profile's scalar operations x86-64 lowers, with the
/// operands `check::wf_bt` admits: the branches, the compares, the subject
/// and class-map loads and the position and scratch arithmetic it shares
/// with the linear profile, and its own adds, subtracts, moves, register
/// compares, charges and the call link's alignment test. Not the landing pad or the return, which lower to
/// the frame both files share and are proved by the backtracking ABI's
/// lemmas (`xbt::lemma_x64_abi_b_pro`, `xbt::lemma_x64_abi_ret_b`), nor the
/// block and frame operations (`xbtm`) or the vector ones ([`xvec_op_bt`],
/// `xbtv`).
pub(crate) open spec fn x64_op_bt(o: Op) -> bool {
    match o {
        Op::Jump { .. } | Op::Br { .. } | Op::CmpPosLen | Op::IncPos | Op::CmpTemps | Op::UnitsLeft
        | Op::CmpLeft16 | Op::AddPos16 => true,
        Op::BrW { r, .. } => r == 8 || r == 11,
        Op::BrX { r, .. } => r == 2 || r == 10 || r == 11 || r == 14 || r == 15 || r == 9,
        Op::CmpWImm { n, .. } => n == 9,
        Op::LoadUnit { t, m } => (t == 9 && m == 2) || (t == 10 && m == 2) || (t == 11 && m == 15) || (t == 9 && m
            == 15),
        Op::LoadTable { t, b } => (t == 9 || t == 10 || t == 11) && b == 5,
        Op::PrevPos { t } => t == 2,
        Op::SetW { t, .. } => t == 0 || t == 11,
        Op::AddImm { d, n, imm } => ((d == 16 && n == 6) || (d == 11 && n == 11) || (d == 15 && n == 15) || (d == 11
            && (n == 14 || n == 15)) || (d == 15 && n == 2) || (d == 10 && n == 10)) && imm < 0x1000,
        // `sub r10, imm32`: x16 from a call's frame end to its start (BT-link).
        Op::SubImm { d, n, imm } => ((d == 16 && n == 6) || (d == 15 && n == 15) || (d == 14 && n == 14) || (d == 15
            && n == 2) || (d == 16 && n == 16)) && imm < 0x1000,
        Op::ChargeHeap { imm } => imm < 0x1000,
        Op::ChargeCalls { imm } => imm < 0x1000,
        Op::Mov { d, s } => (d == 6 && s == 16) || (d == 17 && s == 2) || (d == 1 && s == 11) || (d == 12 && s == 1),
        Op::AddReg { d, n, m } => add_triple(d, n, m),
        Op::CmpReg { n, m } => cmp_pair(n, m),
        Op::FrameAlign => true,
        _ => false,
    }
}

/// The backtracking profile's memory operations x86-64 lowers, with the
/// operands `check::wf_bt` admits: a block word's load and store (`mov`
/// from or to `[rcx + 8k]`, x3 the block's base) and a frame word's store
/// and load (`mov` to `[rax + 8k]`, x6 the frame being pushed, and from
/// `[r10 + 8k]`, x16 the frame being popped), `k` below 0x1000.
pub(crate) open spec fn xmem_op_bt(o: Op) -> bool {
    match o {
        // x16 (r10) from and to the call link's word (BT-link).
        Op::LoadBlk { t, k } => (t == 2 || t == 8 || t == 11 || t == 13 || t == 14 || t == 15 || t == 16) && k
            < 0x1000,
        Op::StoreBlk { t, k } => (t == 2 || t == 11 || t == 16) && k < 0x1000,
        // `mov [rax + 16], rsi`: x1 into frame word 2 (BT-sx1).
        Op::StoreFrame { t, k } => ((t == 2 || t == 11 || t == 13 || t == 14) && k < 0x1000) || (t == 1 && k == 2),
        Op::LoadFrame { t, k } => (t == 2 || t == 9 || t == 11 || t == 13 || t == 14) && k < 0x1000,
        _ => false,
    }
}

/// The backtracking profile's vector operations x86-64 lowers, with the
/// operands `check::wf_bt` admits: the vector skip's constants
/// (`VConstPair`, [`xvpair`]) of its two ranges, the subject's 16 units,
/// the two exit ranges' tests, the narrowed mask and the first set lane;
/// and a range test's words alone (a subtraction from v16 or v18, a
/// compare with v17 or v19, the `orr`), which `check::wf_bt` admits and
/// no emitter builds. All but the constants are the linear profile's
/// ([`x64_low`]), lowered alike.
pub(crate) open spec fn xvec_op_bt(o: Op) -> bool {
    match o {
        Op::VConstPair { k } => k < 2,
        Op::VLoad | Op::VMaskNarrow | Op::VFirst | Op::VOr => true,
        Op::VSub { m } => m == 16 || m == 18,
        Op::VAtLeast { i, n } => (i == 4 && n == 17) || (i == 1 && n == 19),
        Op::VRange { k, exit } => k < 2 && exit,
        _ => false,
    }
}

/// The lowering of the constants of the backtracking vector skip's range
/// `k` (`Op::VConstPair`, aarch64's `ldp q(16+2k), q(17+2k), [x5, #256 +
/// 32k]`): two `movdqu` loads from r9 (x5, the class map) plus a disp32,
/// the 16 bytes at `256 + 32k` into v(16+2k)'s xmm register and those at
/// `272 + 32k` into v(17+2k)'s. r9 is neither rsp nor r12, which the form
/// with a disp32 asks ([`xsse_wf`]).
pub(crate) open spec fn xvpair(k: u32) -> Seq<X64> {
    seq![
        X64::Sse { i: Sse::MovdquBD { d: xq(16 + 2 * k), b: xp(5), disp: (256 + 32 * k) as u32 } },
        X64::Sse { i: Sse::MovdquBD { d: xq(17 + 2 * k), b: xp(5), disp: (272 + 32 * k) as u32 } },
    ]
}

/// The operations [`x64s`] lowers, of either file: [`x64_low`]'s,
/// [`x64_op_bt`]'s, [`xmem_op_bt`]'s and [`xvec_op_bt`]'s. The placement
/// ([`xpos`], [`xcode`], [`xbytes`]) is proved for code of these.
pub(crate) open spec fn xlowers(o: Op) -> bool {
    x64_low(o) || x64_op_bt(o) || xmem_op_bt(o) || xvec_op_bt(o)
}

/// Every operation of `os` is one [`x64s`] lowers.
pub(crate) open spec fn xplaced(os: Seq<Op>) -> bool {
    forall|q: int| 0 <= q < os.len() ==> xlowers(#[trigger] os[q])
}

/// An operation of a kind x86-64 lowers, whatever its operands: none that
/// is only a word of a vector operation's lowering read alone (`umaxv`,
/// `fmov w10`, a lone `shrn`, `fmov x10`, `rbit`, `clz`, `add x2, x2, x10,
/// lsr #2`), and a vector range of the four v16-v23 hold. Every operation
/// an emitter builds is one (`op::Ops::low`, kept by `op::Ops::push`);
/// with its word's `check::wf` operands and the linear file it is of
/// [`x64_low`] ([`lemma_placed_low`]).
pub(crate) open spec fn xkind(o: Op) -> bool {
    match o {
        Op::VMax | Op::VMaxToW | Op::VNarrow | Op::VMaskToX | Op::RevBits | Op::LeadZeros | Op::AddPosQuarter => false,
        Op::VRange { k, .. } => k < 4,
        _ => true,
    }
}

/// The vector operations lowered by [`xvops`], with the operands
/// `check::wf` admits: a word-table load into one of v16-v23 at a
/// 16-byte row below 272, a range's bound in one of v16-v23, a compare
/// into v1 or v4, and one of the four ranges v16-v23 hold.
pub(crate) open spec fn xvec_op(o: Op) -> bool {
    match o {
        Op::VLoad => true,
        Op::VConst { d, imm } => 16 <= d <= 23 && imm < 272,
        Op::VSub { m } => 16 <= m <= 23,
        Op::VAtLeast { i, n } => (i == 1 || i == 4) && 16 <= n <= 23,
        Op::VAbove { i, m } => (i == 1 || i == 4) && 16 <= m <= 23,
        Op::VOr => true,
        Op::VAnd => true,
        Op::VRange { k, .. } => k < 4,
        _ => false,
    }
}

/// The `jcc` condition a `Br`'s neutral condition reads as.
pub(crate) open spec fn xcc(c: Cond) -> Cc {
    match c {
        Cond::Eq => Cc::E,
        Cond::Ne => Cc::Ne,
        Cond::Hs => Cc::Ae,
        Cond::Lo => Cc::B,
        Cond::Hi => Cc::A,
        Cond::Ls => Cc::Be,
    }
}

/// The `jcc` condition a zero test's branch reads: taken on nonzero
/// (`nz`) or on zero.
pub(crate) open spec fn xccz(nz: bool) -> Cc {
    if nz {
        Cc::Ne
    } else {
        Cc::E
    }
}

/// The System V prologue the landing pad lowers to: `endbr64`, then the
/// callee-saved registers the lowerings write pushed, rbp (the first set
/// lane's scratch), rbx (x9) and r12-r15 (x10-x13), rsp three words lower
/// again, two words for the backtracking file's spills (x17 at rsp, x12
/// above it, [`xbt::xspa`]; the linear file's code never reaches them) and
/// one so that it is 16-byte aligned (six pushes after the call's return
/// address leave it 8 past), then the narrowed mask's two constants
/// ([`xvconst`]): xmm2 all ones (`pcmpeqb` of itself), each 16-bit lane
/// shifted right 8 to `0x00FF`, and xmm6 a copy shifted right 8 again, to
/// zero ([`lemma_x64_abi`]); the xmm registers are all the caller's to
/// lose (System V AMD64 psABI 3.2.1). Last, the call's seventh and eighth
/// arguments, `found` and `word` (x6 and x7; the backtracking entry's
/// `top` and `limit`), which System V passes in the two words above the
/// return address, ten and eleven words above rsp by then, loaded into
/// rax and r10 ([`xcall`]). One prologue for both files' code: its saved
/// registers are every callee-saved register either map holds.
pub(crate) open spec fn xpro() -> Seq<X64> {
    seq![
        X64::Endbr64,
        X64::Push { s: 5 },
        X64::Push { s: 3 },
        X64::Push { s: 12 },
        X64::Push { s: 13 },
        X64::Push { s: 14 },
        X64::Push { s: 15 },
        X64::SubImm8 { d: 4, imm: 24 },
        X64::Sse { i: Sse::Pcmpeqb { d: 2, s: 2 } },
        X64::Sse { i: Sse::Psrlw { d: 2, imm: 8 } },
        X64::Sse { i: Sse::Movdqa { d: 6, s: 2 } },
        X64::Sse { i: Sse::Psrlw { d: 6, imm: 8 } },
        X64::MovLoad { d: 0, b: 4, disp: 80 },
        X64::MovLoad { d: 10, b: 4, disp: 88 },
    ]
}

/// The lowering of the first set lane's position (`Op::VFirst`, aarch64's
/// `rbit x10, x10; clz x10, x10; add x2, x2, x10, lsr #2`): x10 (r12) its
/// trailing zero bits, then x2 (rdx) plus a quarter of them, through rbp.
pub(crate) open spec fn xvfirst() -> Seq<X64> {
    seq![
        X64::Bits { i: Bits::Tzcnt { d: 12, s: 12 } },
        X64::MovRR { d: 5, s: 12 },
        X64::Bits { i: Bits::ShrImm8 { d: 5, imm: 2 } },
        X64::Bits { i: Bits::AddRR { d: 2, s: 5 } },
    ]
}

/// The narrowed mask's lowering (`Op::VMaskNarrow`, aarch64's `shrn
/// v5.8b, v4.8h, #4; fmov x10, d5`): v4 (xmm4) copied into v5 (xmm5), each
/// 16-bit lane shifted right 4, its high byte cleared by the `0x00FF`
/// words in xmm2, the lanes packed to bytes with xmm6's zeros above them,
/// and the low 8 bytes moved into x10 (r12). Lane for lane `shrn`'s
/// ([`lemma_xvmask_lanes`]).
pub(crate) open spec fn xvmask() -> Seq<X64> {
    seq![
        X64::Sse { i: Sse::Movdqa { d: 5, s: 4 } },
        X64::Sse { i: Sse::Psrlw { d: 5, imm: 4 } },
        X64::Sse { i: Sse::Pand { d: 5, s: 2 } },
        X64::Sse { i: Sse::Packuswb { d: 5, s: 6 } },
        X64::Sse { i: Sse::MovqRX { d: 12, s: 5 } },
    ]
}

/// The xmm register [`x64_vmap`] keeps vector register `r` in, as an
/// operand field.
pub(crate) open spec fn xq(r: int) -> u8 {
    x64_vmap()(r) as u8
}

/// A range's low bound subtracted (`Op::VSub`, aarch64's `sub v1.16b,
/// v0.16b, vM.16b`, vM in `xmm_x`): v0 (xmm0) copied into v1 (xmm1), then
/// `xmm_x` taken from it lane by lane.
pub(crate) open spec fn xvsub(x: u8) -> Seq<X64> {
    seq![X64::Sse { i: Sse::Movdqa { d: 1, s: 0 } }, X64::Sse { i: Sse::Psubb { d: 1, s: x } }]
}

/// The lanes at or above (`Op::VAtLeast`, aarch64's `cmhs vD.16b, vN.16b,
/// v1.16b`, vD in `xmm_d`, vN in `xmm_x`): SSE2 has no unsigned byte
/// compare, so v1 is copied into `xmm_d` (unless that is xmm1), its lanes
/// raised to `xmm_x`'s where those are larger (`pmaxub`), then compared
/// with `xmm_x`'s: equal exactly where `xmm_x`'s lane is at least v1's.
pub(crate) open spec fn xvge(d: u8, x: u8) -> Seq<X64> {
    if d == 1 {
        seq![X64::Sse { i: Sse::Pmaxub { d, s: x } }, X64::Sse { i: Sse::Pcmpeqb { d, s: x } }]
    } else {
        seq![
            X64::Sse { i: Sse::Movdqa { d, s: 1 } },
            X64::Sse { i: Sse::Pmaxub { d, s: x } },
            X64::Sse { i: Sse::Pcmpeqb { d, s: x } },
        ]
    }
}

/// The lanes above (`Op::VAbove`, aarch64's `cmhi vD.16b, v1.16b, vM.16b`,
/// vM in `xmm_x`): as [`xvge`] with the operands' roles swapped, which
/// marks where v1's lane is at most `xmm_x`'s, then compared with xmm6's
/// zeros, which inverts a mask: all ones exactly where v1's lane is
/// above.
pub(crate) open spec fn xvgt(d: u8, x: u8) -> Seq<X64> {
    if d == 1 {
        seq![
            X64::Sse { i: Sse::Pmaxub { d, s: x } },
            X64::Sse { i: Sse::Pcmpeqb { d, s: x } },
            X64::Sse { i: Sse::Pcmpeqb { d, s: 6 } },
        ]
    } else {
        seq![
            X64::Sse { i: Sse::Movdqa { d, s: 1 } },
            X64::Sse { i: Sse::Pmaxub { d, s: x } },
            X64::Sse { i: Sse::Pcmpeqb { d, s: x } },
            X64::Sse { i: Sse::Pcmpeqb { d, s: 6 } },
        ]
    }
}

/// Range `k`'s test (`Op::VRange`): the bound's subtraction ([`xvsub`]),
/// the width's compare into v4 (the first range) or v1 ([`xvge`] for an
/// `exit` range, [`xvgt`] otherwise), and past the first range v1 or-ed
/// (`exit`) or and-ed into v4, as `op::lin::nrange_lanes` composes them.
pub(crate) open spec fn xvrange(k: u32, exit: bool) -> Seq<X64> {
    let lo = xq(((16 + 2 * k) as u32) as int);
    let w = xq(((17 + 2 * k) as u32) as int);
    let into: u8 = if k == 0 {
        4
    } else {
        1
    };
    let c = if exit {
        xvge(into, w)
    } else {
        xvgt(into, w)
    };
    let t = if k == 0 {
        Seq::empty()
    } else if exit {
        seq![X64::Sse { i: Sse::Por { d: 4, s: 1 } }]
    } else {
        seq![X64::Sse { i: Sse::Pand { d: 4, s: 1 } }]
    };
    xvsub(lo) + c + t
}

/// The lowering of the vector operations of [`xvec_op`]: the subject's 16
/// units at x0 plus x2 (`movdqu xmm0, [rdi + rdx]`), a word-table row at
/// x7 plus `16 * imm` (`movdqu`, r10 plus a disp32), the subtraction, the
/// two compares, the or and the and (`por`, `pand xmm4, xmm1`), and a
/// range's test. Opaque so that the proofs over all operations do not
/// unfold it.
#[verifier::opaque]
pub(crate) open spec fn xvops(o: Op) -> Seq<X64> {
    match o {
        Op::VLoad => seq![X64::Sse { i: Sse::MovdquBX { d: 0, b: xp(0), x: xp(2) } }],
        Op::VConst { d, imm } => seq![X64::Sse { i: Sse::MovdquBD { d: xq(d as int), b: xp(7), disp: (16 * imm) as u32 } }],
        Op::VSub { m } => xvsub(xq(m as int)),
        Op::VAtLeast { i, n } => xvge(xq(i as int), xq(n as int)),
        Op::VAbove { i, m } => xvgt(xq(i as int), xq(m as int)),
        Op::VOr => seq![X64::Sse { i: Sse::Por { d: 4, s: 1 } }],
        Op::VAnd => seq![X64::Sse { i: Sse::Pand { d: 4, s: 1 } }],
        Op::VRange { k, exit } => xvrange(k, exit),
        _ => Seq::empty(),
    }
}

/// [`xq`], computed, for a vector register of `regs::vfile`'s range.
// Called only by the tests: nothing emits x86-64 code.
#[allow(dead_code)]
fn xq_exec(r: u32) -> (o: u8)
    requires
        r <= 23,
    ensures
        o == xq(r as int),
{
    if r >= 16 {
        (r - 8) as u8
    } else {
        r as u8
    }
}

/// Appends [`xvsub`] of `x` to `out`.
// Called only by the tests: nothing emits x86-64 code.
#[allow(dead_code)]
fn xvsub_push(out: &mut Vec<X64>, x: u8)
    ensures
        final(out)@ == old(out)@ + xvsub(x),
{
    out.push(X64::Sse { i: Sse::Movdqa { d: 1, s: 0 } });
    out.push(X64::Sse { i: Sse::Psubb { d: 1, s: x } });
    assert(out@ =~= old(out)@ + xvsub(x));
}

/// Appends [`xvge`] of `d` and `x` to `out`.
// Called only by the tests: nothing emits x86-64 code.
#[allow(dead_code)]
fn xvge_push(out: &mut Vec<X64>, d: u8, x: u8)
    ensures
        final(out)@ == old(out)@ + xvge(d, x),
{
    if d != 1 {
        out.push(X64::Sse { i: Sse::Movdqa { d, s: 1 } });
    }
    out.push(X64::Sse { i: Sse::Pmaxub { d, s: x } });
    out.push(X64::Sse { i: Sse::Pcmpeqb { d, s: x } });
    assert(out@ =~= old(out)@ + xvge(d, x));
}

/// Appends [`xvgt`] of `d` and `x` to `out`.
// Called only by the tests: nothing emits x86-64 code.
#[allow(dead_code)]
fn xvgt_push(out: &mut Vec<X64>, d: u8, x: u8)
    ensures
        final(out)@ == old(out)@ + xvgt(d, x),
{
    if d != 1 {
        out.push(X64::Sse { i: Sse::Movdqa { d, s: 1 } });
    }
    out.push(X64::Sse { i: Sse::Pmaxub { d, s: x } });
    out.push(X64::Sse { i: Sse::Pcmpeqb { d, s: x } });
    out.push(X64::Sse { i: Sse::Pcmpeqb { d, s: 6 } });
    assert(out@ =~= old(out)@ + xvgt(d, x));
}

/// [`xvops`], computed.
// Called only by the tests: nothing emits x86-64 code.
#[allow(dead_code)]
pub(crate) fn xvops_exec(o: Op) -> (r: Vec<X64>)
    requires
        xvec_op(o),
    ensures
        r@ == xvops(o),
{
    proof {
        reveal(xvops);
    }
    let mut r: Vec<X64> = Vec::new();
    match o {
        Op::VLoad => r.push(X64::Sse { i: Sse::MovdquBX { d: 0, b: 7, x: 2 } }),
        Op::VConst { d, imm } => r.push(X64::Sse { i: Sse::MovdquBD { d: xq_exec(d), b: 10, disp: 16 * imm } }),
        Op::VSub { m } => xvsub_push(&mut r, xq_exec(m)),
        Op::VAtLeast { i, n } => xvge_push(&mut r, xq_exec(i), xq_exec(n)),
        Op::VAbove { i, m } => xvgt_push(&mut r, xq_exec(i), xq_exec(m)),
        Op::VOr => r.push(X64::Sse { i: Sse::Por { d: 4, s: 1 } }),
        Op::VAnd => r.push(X64::Sse { i: Sse::Pand { d: 4, s: 1 } }),
        Op::VRange { k, exit } => {
            let into: u8 = if k == 0 {
                4
            } else {
                1
            };
            xvsub_push(&mut r, xq_exec(16 + 2 * k));
            if exit {
                xvge_push(&mut r, into, xq_exec(17 + 2 * k));
            } else {
                xvgt_push(&mut r, into, xq_exec(17 + 2 * k));
            }
            if k != 0 {
                if exit {
                    r.push(X64::Sse { i: Sse::Por { d: 4, s: 1 } });
                } else {
                    r.push(X64::Sse { i: Sse::Pand { d: 4, s: 1 } });
                }
            }
        },
        _ => {},
    }
    assert(r@ =~= xvops(o));
    r
}

/// [`xvpair`], computed.
// Called only by the tests: nothing emits x86-64 backtracking code.
#[allow(dead_code)]
pub(crate) fn xvpair_exec(k: u32) -> (r: Vec<X64>)
    requires
        k < 2,
    ensures
        r@ == xvpair(k),
{
    let mut r: Vec<X64> = Vec::new();
    r.push(X64::Sse { i: Sse::MovdquBD { d: xq_exec(16 + 2 * k), b: 9, disp: 256 + 32 * k } });
    r.push(X64::Sse { i: Sse::MovdquBD { d: xq_exec(17 + 2 * k), b: 9, disp: 272 + 32 * k } });
    assert(r@ =~= xvpair(k));
    r
}

/// The bytes of [`xvops`]' lowering ([`lemma_xvops_wf`]).
pub(crate) open spec fn xvslen(o: Op) -> int {
    match o {
        Op::VLoad => 6,
        Op::VConst { .. } => 9,
        Op::VSub { .. } => 10,
        Op::VAtLeast { i, .. } => if i == 1 {
            10
        } else {
            15
        },
        Op::VAbove { i, .. } => if i == 1 {
            15
        } else {
            20
        },
        Op::VOr => 5,
        Op::VAnd => 5,
        Op::VRange { exit, .. } => if exit {
            25
        } else {
            30
        },
        _ => 0,
    }
}

/// The epilogue the return lowers to: the neutral answer x0 (rdi) into
/// rax, the System V return register, rsp three words higher past the
/// spill and alignment words, the saved registers popped in the reverse
/// order, and `ret`.
pub(crate) open spec fn xepi() -> Seq<X64> {
    seq![
        X64::MovRR { d: 0, s: 7 },
        X64::AddImm8 { d: 4, imm: 24 },
        X64::Pop { d: 15 },
        X64::Pop { d: 14 },
        X64::Pop { d: 13 },
        X64::Pop { d: 12 },
        X64::Pop { d: 3 },
        X64::Pop { d: 5 },
        X64::Ret,
    ]
}

/// [`xpro`], computed.
// Called only by the tests: nothing emits x86-64 code.
#[allow(dead_code)]
pub(crate) fn xpro_exec() -> (r: Vec<X64>)
    ensures
        r@ == xpro(),
{
    let mut r: Vec<X64> = Vec::new();
    r.push(X64::Endbr64);
    r.push(X64::Push { s: 5 });
    r.push(X64::Push { s: 3 });
    r.push(X64::Push { s: 12 });
    r.push(X64::Push { s: 13 });
    r.push(X64::Push { s: 14 });
    r.push(X64::Push { s: 15 });
    r.push(X64::SubImm8 { d: 4, imm: 24 });
    r.push(X64::Sse { i: Sse::Pcmpeqb { d: 2, s: 2 } });
    r.push(X64::Sse { i: Sse::Psrlw { d: 2, imm: 8 } });
    r.push(X64::Sse { i: Sse::Movdqa { d: 6, s: 2 } });
    r.push(X64::Sse { i: Sse::Psrlw { d: 6, imm: 8 } });
    r.push(X64::MovLoad { d: 0, b: 4, disp: 80 });
    r.push(X64::MovLoad { d: 10, b: 4, disp: 88 });
    assert(r@ =~= xpro());
    r
}

/// [`xvmask`], computed.
// Called only by the tests: nothing emits x86-64 code.
#[allow(dead_code)]
pub(crate) fn xvmask_exec() -> (r: Vec<X64>)
    ensures
        r@ == xvmask(),
{
    let mut r: Vec<X64> = Vec::new();
    r.push(X64::Sse { i: Sse::Movdqa { d: 5, s: 4 } });
    r.push(X64::Sse { i: Sse::Psrlw { d: 5, imm: 4 } });
    r.push(X64::Sse { i: Sse::Pand { d: 5, s: 2 } });
    r.push(X64::Sse { i: Sse::Packuswb { d: 5, s: 6 } });
    r.push(X64::Sse { i: Sse::MovqRX { d: 12, s: 5 } });
    assert(r@ =~= xvmask());
    r
}

/// [`xepi`], computed.
// Called only by the tests: nothing emits x86-64 code.
#[allow(dead_code)]
pub(crate) fn xepi_exec() -> (r: Vec<X64>)
    ensures
        r@ == xepi(),
{
    let mut r: Vec<X64> = Vec::new();
    r.push(X64::MovRR { d: 0, s: 7 });
    r.push(X64::AddImm8 { d: 4, imm: 24 });
    r.push(X64::Pop { d: 15 });
    r.push(X64::Pop { d: 14 });
    r.push(X64::Pop { d: 13 });
    r.push(X64::Pop { d: 12 });
    r.push(X64::Pop { d: 3 });
    r.push(X64::Pop { d: 5 });
    r.push(X64::Ret);
    assert(r@ =~= xepi());
    r
}

/// [`xvfirst`], computed.
// Called only by the tests: nothing emits x86-64 code.
#[allow(dead_code)]
pub(crate) fn xvfirst_exec() -> (r: Vec<X64>)
    ensures
        r@ == xvfirst(),
{
    let mut r: Vec<X64> = Vec::new();
    r.push(X64::Bits { i: Bits::Tzcnt { d: 12, s: 12 } });
    r.push(X64::MovRR { d: 5, s: 12 });
    r.push(X64::Bits { i: Bits::ShrImm8 { d: 5, imm: 2 } });
    r.push(X64::Bits { i: Bits::AddRR { d: 2, s: 5 } });
    assert(r@ =~= xvfirst());
    r
}

/// The prologue's bytes as the tests write them by hand from the SDM's
/// opcode rows (`frame_encodings`): `endbr64`, then `push` of rbp, rbx,
/// r12, r13, r14 and r15, `sub rsp, 24`, then `pcmpeqb xmm2, xmm2`, `psrlw
/// xmm2, 8`, `movdqa xmm6, xmm2`, `psrlw xmm6, 8`, `mov rax, [rsp + 80]`
/// and `mov r10, [rsp + 88]`.
pub(crate) open spec fn xpro_bytes() -> Seq<u8> {
    seq![
        0xF3u8, 0x0Fu8, 0x1Eu8, 0xFAu8,
        0x40u8, 0x55u8,
        0x40u8, 0x53u8,
        0x41u8, 0x54u8,
        0x41u8, 0x55u8,
        0x41u8, 0x56u8,
        0x41u8, 0x57u8,
        0x48u8, 0x83u8, 0xECu8, 0x18u8,
        0x66u8, 0x40u8, 0x0Fu8, 0x74u8, 0xD2u8,
        0x66u8, 0x40u8, 0x0Fu8, 0x71u8, 0xD2u8, 0x08u8,
        0x66u8, 0x40u8, 0x0Fu8, 0x6Fu8, 0xF2u8,
        0x66u8, 0x40u8, 0x0Fu8, 0x71u8, 0xD6u8, 0x08u8,
        0x48u8, 0x8Bu8, 0x44u8, 0x24u8, 0x50u8,
        0x4Cu8, 0x8Bu8, 0x54u8, 0x24u8, 0x58u8,
    ]
}

/// The narrowed mask's bytes as the tests write them (`vmask_encodings`):
/// `movdqa xmm5, xmm4`, `psrlw xmm5, 4`, `pand xmm5, xmm2`, `packuswb
/// xmm5, xmm6`, `movq r12, xmm5`.
pub(crate) open spec fn xvmask_bytes() -> Seq<u8> {
    seq![
        0x66u8, 0x40u8, 0x0Fu8, 0x6Fu8, 0xECu8,
        0x66u8, 0x40u8, 0x0Fu8, 0x71u8, 0xD5u8, 0x04u8,
        0x66u8, 0x40u8, 0x0Fu8, 0xDBu8, 0xEAu8,
        0x66u8, 0x40u8, 0x0Fu8, 0x67u8, 0xEEu8,
        0x66u8, 0x49u8, 0x0Fu8, 0x7Eu8, 0xECu8,
    ]
}

/// The epilogue's bytes as the tests write them: `mov rax, rdi`, `add
/// rsp, 24`, `pop` of r15, r14, r13, r12, rbx and rbp, then `ret`.
pub(crate) open spec fn xepi_bytes() -> Seq<u8> {
    seq![
        0x48u8, 0x89u8, 0xF8u8,
        0x48u8, 0x83u8, 0xC4u8, 0x18u8,
        0x41u8, 0x5Fu8,
        0x41u8, 0x5Eu8,
        0x41u8, 0x5Du8,
        0x41u8, 0x5Cu8,
        0x40u8, 0x5Bu8,
        0x40u8, 0x5Du8,
        0xC3u8,
    ]
}

/// The first set lane's bytes as the tests write them
/// (`vfirst_encodings`): `tzcnt r12, r12`, `mov rbp, r12`, `shr rbp, 2`,
/// `add rdx, rbp`.
pub(crate) open spec fn xvfirst_bytes() -> Seq<u8> {
    seq![
        0xF3u8, 0x4Du8, 0x0Fu8, 0xBCu8, 0xE4u8,
        0x4Cu8, 0x89u8, 0xE5u8,
        0x48u8, 0xC1u8, 0xEDu8, 0x02u8,
        0x48u8, 0x01u8, 0xEAu8,
    ]
}

/// The prologue's, the epilogue's, the narrowed mask's and the first set
/// lane's bytes, each instruction's encoding in turn, are the strings
/// written by hand from the SDM.
pub(crate) proof fn lemma_xframe_bytes()
    ensures
        xencs(xpro()) == xpro_bytes(),
        xencs(xepi()) == xepi_bytes(),
        xencs(xvmask()) == xvmask_bytes(),
        xencs(xvfirst()) == xvfirst_bytes(),
{
    assert(xencs(xpro()) == xpro_bytes()) by (compute);
    assert(xencs(xepi()) == xepi_bytes()) by (compute);
    assert(xencs(xvmask()) == xvmask_bytes()) by (compute);
    assert(xencs(xvfirst()) == xvfirst_bytes()) by (compute);
}

/// `add d, imm`: the imm8 form for an immediate below 0x80 (sign-extended,
/// the same value), else the imm32 form.
pub(crate) open spec fn xaddi(d: u8, imm: u32) -> X64 {
    if imm < 0x80 {
        X64::AddImm8 { d, imm: imm as u8 }
    } else {
        X64::AddImm32 { d, imm }
    }
}

/// `sub d, imm`, as [`xaddi`] chooses.
pub(crate) open spec fn xsubi(d: u8, imm: u32) -> X64 {
    if imm < 0x80 {
        X64::SubImm8 { d, imm: imm as u8 }
    } else {
        X64::SubImm32 { d, imm }
    }
}

/// `sub d32, imm`, as [`xaddi`] chooses.
pub(crate) open spec fn xsubiw(d: u8, imm: u32) -> X64 {
    if imm < 0x80 {
        X64::SubImm8W { d, imm: imm as u8 }
    } else {
        X64::SubImm32W { d, imm }
    }
}

/// The bytes of [`xaddi`], [`xsubi`] and [`xsubiw`]: 4 or 7.
pub(crate) open spec fn ximm_len(imm: u32) -> int {
    if imm < 0x80 {
        4
    } else {
        7
    }
}

/// x86-64's lowering of `o`, a branch's rel32 field `rel` (the placement
/// gives it, [`xrel`]); empty for an operation outside [`xlowers`]. One
/// lowering for both files: the backtracking file's operations name its
/// registers through [`xp`] where it keeps them in machine registers, and
/// its spilled ones through their slot's word ([`xget`], or a store for
/// `Mov`'s); a spilled compare operand is loaded into rbp first.
pub(crate) open spec fn x64s(o: Op, rel: u32) -> Seq<X64> {
    match o {
        Op::Entry => xpro(),
        Op::Ret => xepi(),
        Op::Jump { .. } => seq![X64::Jmp { rel }],
        Op::Br { cond, .. } => seq![X64::Jcc { cc: xcc(cond), rel }],
        Op::BrPos { nz, .. } => seq![X64::TestR { a: xp(2) }, X64::Jcc { cc: xccz(nz), rel }],
        Op::BrW { r, nz, .. } => seq![X64::TestRW { a: xp(r as int) }, X64::Jcc { cc: xccz(nz), rel }],
        Op::BrX { r, nz, .. } => seq![X64::TestR { a: xp(r as int) }, X64::Jcc { cc: xccz(nz), rel }],
        Op::CmpPosLen => seq![X64::CmpRR { a: xp(2), b: xp(1) }],
        Op::CmpWImm { n, imm } => seq![X64::CmpImm32W { a: xp(n as int), imm }],
        Op::CmpTemps => seq![X64::CmpRRW { a: xp(10), b: xp(11) }],
        Op::CmpLeft16 => seq![X64::CmpImm8 { a: xp(10), imm: 16 }],
        Op::CmpEndNone => seq![X64::CmpImm8 { a: xp(6), imm: 0xFF }],
        Op::LoadUnit { t, m } => seq![X64::MovzxLoad { d: xp(t as int), b: xp(0), x: xp(m as int) }],
        Op::LoadTable { t, b } => seq![X64::MovzxLoad { d: xp(t as int), b: xp(b as int), x: xp(t as int) }],
        Op::IncPos => seq![X64::AddImm8 { d: xp(2), imm: 1 }],
        Op::AddPos16 => seq![X64::AddImm8 { d: xp(2), imm: 16 }],
        Op::PrevPos { t } => seq![X64::MovRR { d: xp(t as int), s: xp(2) }, X64::SubImm8 { d: xp(t as int), imm: 1 }],
        Op::SetW { t, imm } => seq![X64::MovImm32 { d: xp(t as int), imm }],
        Op::Answer => seq![X64::MovRR { d: xp(0), s: xp(6) }],
        Op::MarkEnd => seq![X64::MovRR { d: xp(6), s: xp(2) }],
        Op::UnitsLeft => seq![X64::MovRR { d: xp(10), s: xp(1) }, X64::SubRR { d: xp(10), s: xp(2) }],
        Op::MarkTry => seq![X64::MovRR { d: xp(12), s: xp(2) }],
        Op::BackToTry => seq![X64::MovRR { d: xp(2), s: xp(12) }],
        Op::SetTries { imm } => seq![X64::MovImm32 { d: xp(13), imm }],
        Op::DecTries => seq![X64::SubImm8W { d: xp(13), imm: 1 }],
        Op::StorePos { b, k } => seq![X64::MovStore { b: xp(b as int), disp: (8 * k) as u32, s: xp(2) }],
        Op::StoreOut { t, k } => seq![X64::MovStore { b: xp(3), disp: (8 * k) as u32, s: xp(t as int) }],
        Op::StorePath { t, k } => seq![X64::MovStore { b: xp(4), disp: (8 * k) as u32, s: xp(t as int) }],
        Op::LoadPath { t, k } => seq![X64::MovLoad { d: xp(t as int), b: xp(4), disp: (8 * k) as u32 }],
        Op::AddImm { d, n, imm } => if d == n {
            seq![xaddi(xp(d as int), imm)]
        } else {
            seq![xget(xp(d as int), n as int), xaddi(xp(d as int), imm)]
        },
        Op::SubImm { d, n, imm } => if d == n {
            seq![xsubi(xp(d as int), imm)]
        } else {
            seq![xget(xp(d as int), n as int), xsubi(xp(d as int), imm)]
        },
        Op::AddReg { d, n, m } => seq![
            xget(xp(d as int), n as int),
            X64::Bits { i: Bits::AddRR { d: xp(d as int), s: xp(m as int) } },
        ],
        Op::Mov { d, s } => if xspilled(d as int) {
            seq![X64::MovStore { b: 4, disp: xspd(xslot_bt(d as int)), s: xp(s as int) }]
        } else {
            seq![xget(xp(d as int), s as int)]
        },
        Op::CmpReg { n, m } => if xspilled(m as int) {
            seq![xget(5, m as int), X64::CmpRR { a: xp(n as int), b: 5 }]
        } else if xspilled(n as int) {
            // `cmp x12, x1` (BT-scs): x12's slot word into rbp first.
            seq![xget(5, n as int), X64::CmpRR { a: 5, b: xp(m as int) }]
        } else {
            seq![X64::CmpRR { a: xp(n as int), b: xp(m as int) }]
        },
        Op::ChargeHeap { imm } => seq![xsubi(xp(13), imm)],
        Op::ChargeCalls { imm } => seq![xsubiw(xp(8), imm)],
        Op::LoadBlk { t, k } => seq![X64::MovLoad { d: xp(t as int), b: xp(3), disp: (8 * k) as u32 }],
        Op::StoreBlk { t, k } => seq![X64::MovStore { b: xp(3), disp: (8 * k) as u32, s: xp(t as int) }],
        Op::StoreFrame { t, k } => seq![X64::MovStore { b: xp(6), disp: (8 * k) as u32, s: xp(t as int) }],
        Op::LoadFrame { t, k } => seq![X64::MovLoad { d: xp(t as int), b: xp(16), disp: (8 * k) as u32 }],
        Op::VConstPair { k } => xvpair(k),
        Op::VMaskNarrow => xvmask(),
        Op::VFirst => xvfirst(),
        // `mov rbx, r10; and rbx, 7`: x9 := x16's low three bits.
        Op::FrameAlign => seq![
            X64::MovRR { d: xp(9), s: xp(16) },
            X64::Bits { i: Bits::AndImm8 { d: xp(9), imm: 7 } },
        ],
        Op::VLoad | Op::VConst { .. } | Op::VSub { .. } | Op::VAtLeast { .. } | Op::VAbove { .. } | Op::VOr | Op::VAnd
        | Op::VRange { .. } => xvops(o),
        _ => Seq::empty(),
    }
}

/// The bytes of `o`'s lowering ([`lemma_x64s_len`]), whatever its rel32
/// field.
pub(crate) open spec fn xslen(o: Op) -> int {
    match o {
        Op::Entry => 52,
        Op::Ret => 20,
        Op::Jump { .. } => 5,
        Op::Br { .. } => 6,
        Op::BrPos { .. } => 9,
        Op::BrW { .. } => 9,
        Op::BrX { .. } => 9,
        Op::CmpPosLen => 3,
        Op::CmpWImm { .. } => 7,
        Op::CmpTemps => 3,
        Op::CmpLeft16 => 4,
        Op::CmpEndNone => 4,
        Op::LoadUnit { .. } => 5,
        Op::LoadTable { b, .. } => if xp(b as int) % 8 == 5 {
            6
        } else {
            5
        },
        Op::IncPos => 4,
        Op::AddPos16 => 4,
        Op::PrevPos { .. } => 7,
        Op::SetW { .. } => 6,
        Op::Answer => 3,
        Op::MarkEnd => 3,
        Op::UnitsLeft => 6,
        Op::MarkTry => 3,
        Op::BackToTry => 3,
        Op::SetTries { .. } => 6,
        Op::DecTries => 4,
        Op::StorePos { b, k } => xmem_len(xp(b as int), (8 * k) as u32),
        Op::StoreOut { k, .. } => xmem_len(xp(3), (8 * k) as u32),
        Op::StorePath { k, .. } => xmem_len(xp(4), (8 * k) as u32),
        Op::LoadPath { k, .. } => xmem_len(xp(4), (8 * k) as u32),
        Op::AddImm { d, n, imm } | Op::SubImm { d, n, imm } => if d == n {
            ximm_len(imm)
        } else if xspilled(n as int) {
            5 + ximm_len(imm)
        } else {
            3 + ximm_len(imm)
        },
        Op::AddReg { n, .. } => if xspilled(n as int) {
            8
        } else {
            6
        },
        Op::Mov { d, s } => if xspilled(d as int) || xspilled(s as int) {
            5
        } else {
            3
        },
        Op::CmpReg { n, m } => if xspilled(m as int) || xspilled(n as int) {
            8
        } else {
            3
        },
        Op::ChargeHeap { imm } => ximm_len(imm),
        Op::ChargeCalls { imm } => ximm_len(imm),
        Op::LoadBlk { k, .. } => xmem_len(xp(3), (8 * k) as u32),
        Op::StoreBlk { k, .. } => xmem_len(xp(3), (8 * k) as u32),
        Op::StoreFrame { k, .. } => xmem_len(xp(6), (8 * k) as u32),
        Op::LoadFrame { k, .. } => xmem_len(xp(16), (8 * k) as u32),
        Op::VConstPair { .. } => 18,
        Op::VMaskNarrow => 26,
        Op::VFirst => 15,
        Op::FrameAlign => 7,
        Op::VLoad | Op::VConst { .. } | Op::VSub { .. } | Op::VAtLeast { .. } | Op::VAbove { .. } | Op::VOr | Op::VAnd
        | Op::VRange { .. } => xvslen(o),
        _ => 0,
    }
}

/// The bytes of `is`, each its [`xlen`].
pub(crate) open spec fn xlens(is: Seq<X64>) -> int
    decreases is.len(),
{
    if is.len() == 0 {
        0
    } else {
        xlen(is[0]) + xlens(is.subrange(1, is.len() as int))
    }
}

/// The bytes of the instructions of `is` from the `j`-th: the `j`-th's,
/// then the rest's.
proof fn lemma_xlens_drop(is: Seq<X64>, j: int)
    requires
        0 <= j < is.len(),
    ensures
        xlens(is.subrange(j, is.len() as int)) == xlen(is[j]) + xlens(is.subrange(j + 1, is.len() as int)),
{
    let t = is.subrange(j, is.len() as int);
    assert(t.subrange(1, t.len() as int) =~= is.subrange(j + 1, is.len() as int));
}

/// The prologue takes 52 bytes, the epilogue 20, the narrowed mask's
/// lowering 26 and the first set lane's 15: their encodings', which
/// [`lemma_xframe_bytes`] computes.
proof fn lemma_xframe_lens()
    ensures
        xlens(xpro()) == 52,
        xlens(xepi()) == 20,
        xlens(xvmask()) == 26,
        xlens(xvfirst()) == 15,
{
    lemma_xframe_bytes();
    lemma_xslots_len(xpro());
    lemma_xslots_len(xepi());
    lemma_xslots_len(xvmask());
    lemma_xslots_len(xvfirst());
}

/// `is` by byte and its bytes are [`xlens`] of it long, which is at least
/// its first instruction's.
proof fn lemma_xslots_len(is: Seq<X64>)
    ensures
        xslots(is).len() == xlens(is),
        xencs(is).len() == xlens(is),
        0 <= xlens(is),
        is.len() > 0 ==> xlen(is[0]) <= xlens(is),
    decreases is.len(),
{
    if is.len() > 0 {
        lemma_xslots_len(is.subrange(1, is.len() as int));
        lemma_enc_len(is[0]);
        lemma_xlen_pos(is[0]);
    }
}

/// [`xslen`] is the bytes of the lowering, which encodes to as many; only
/// the landing pad's, the return's, the narrowed mask's, the first set
/// lane's and the vector operations' are more than two instructions.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_x64s_len(o: Op, rel: u32)
    requires
        xlowers(o),
    ensures
        xlens(x64s(o, rel)) == xslen(o),
        1 <= x64s(o, rel).len(),
        !(o is Entry || o is Ret || o is VMaskNarrow || o is VFirst || xvec_op(o)) ==> x64s(o, rel).len() <= 2,
{
    let is = x64s(o, rel);
    reveal_with_fuel(xlens, 3);
    if xvec_op(o) {
        lemma_xvops_wf(o);
    } else if xmem_kind(o) {
        lemma_x64s_len_mem(o, rel);
    } else {
        assert(is.subrange(1, is.len() as int).len() == is.len() - 1);
        if o is Entry || o is Ret || o is VMaskNarrow || o is VFirst {
            lemma_xframe_lens();
        } else if is.len() == 2 {
            assert(is.subrange(1, 2) =~= seq![is[1]]);
            assert(seq![is[1]].subrange(1, 1) =~= Seq::<X64>::empty());
        } else {
            assert(is.subrange(1, 1) =~= Seq::<X64>::empty());
        }
    }
}

/// The operations whose lowering's bytes hang on a disp or an immediate:
/// the word `mov`s and the immediate adds, subtracts and charges.
pub(crate) open spec fn xmem_kind(o: Op) -> bool {
    o is StorePos || o is StoreOut || o is StorePath || o is LoadPath || o is LoadBlk || o is StoreBlk || o is StoreFrame
        || o is LoadFrame || o is AddImm || o is SubImm || o is ChargeHeap || o is ChargeCalls || o is Mov || o is CmpReg
        || o is AddReg
}

/// [`lemma_x64s_len`] for [`xmem_kind`]'s operations: one instruction, or
/// a spilled register's load first.
#[verifier::spinoff_prover]
proof fn lemma_x64s_len_mem(o: Op, rel: u32)
    requires
        xlowers(o),
        xmem_kind(o),
    ensures
        xlens(x64s(o, rel)) == xslen(o),
        1 <= x64s(o, rel).len() <= 2,
{
    let is = x64s(o, rel);
    reveal_with_fuel(xlens, 3);
    assert(is.subrange(1, is.len() as int).len() == is.len() - 1);
    if is.len() == 2 {
        assert(is.subrange(1, 2) =~= seq![is[1]]);
        assert(seq![is[1]].subrange(1, 1) =~= Seq::<X64>::empty());
    } else {
        assert(is.subrange(1, 1) =~= Seq::<X64>::empty());
    }
}

/// Every instruction of an operation's lowering is of the encoding's
/// operand table ([`xwf`]) when the operation names only the linear file's
/// registers, and only its last can branch or return.
pub(crate) proof fn lemma_x64s_wf(o: Op, rel: u32)
    requires
        x64_low(o),
        in_file(o, File::Lin),
    ensures
        forall|j: int| 0 <= j < x64s(o, rel).len() ==> xwf(#[trigger] x64s(o, rel)[j]),
        forall|j: int|
            0 <= j < x64s(o, rel).len() - 1 ==> !(#[trigger] x64s(o, rel)[j] is Jmp || x64s(o, rel)[j] is Jcc
                || x64s(o, rel)[j] is Ret),
{
    lemma_x64_ops_regs(o);
    if xvec_op(o) {
        lemma_xvops_wf(o);
    }
}

/// `i` is an SSE form of two xmm registers below 16 other than `psrlw`
/// and `movq`: 5 bytes, of the operand table, neither a branch nor a
/// return.
pub(crate) open spec fn xrr(i: X64) -> bool {
    match i {
        X64::Sse { i } => match i {
            Sse::Movdqa { d, s } | Sse::Pand { d, s } | Sse::Pcmpeqb { d, s } | Sse::Psubb { d, s } | Sse::Pmaxub { d, s }
            | Sse::Por { d, s } => d < 16 && s < 16,
            _ => false,
        },
        _ => false,
    }
}

/// Instructions each of [`xrr`] take 5 bytes apiece.
proof fn lemma_xlens_rr(is: Seq<X64>)
    requires
        forall|j: int| 0 <= j < is.len() ==> xrr(#[trigger] is[j]),
    ensures
        xlens(is) == 5 * is.len(),
    decreases is.len(),
{
    if is.len() > 0 {
        let rest = is.subrange(1, is.len() as int);
        assert forall|j: int| 0 <= j < rest.len() implies xrr(#[trigger] rest[j]) by {
            assert(rest[j] == is[j + 1]);
        }
        assert(xrr(is[0]));
        lemma_xlens_rr(rest);
    }
}

/// The vector operations' lowerings ([`xvops`]): each instruction of the
/// operand table, an SSE form, neither a branch nor a return; [`xvslen`]
/// bytes, one instruction or more. Every instruction but the two loads'
/// is of [`xrr`].
proof fn lemma_xvops_wf(o: Op)
    requires
        xvec_op(o),
    ensures
        forall|j: int| 0 <= j < xvops(o).len() ==> xwf(#[trigger] xvops(o)[j]) && xsse(xvops(o)[j]) && xstraight(xvops(o)[j]),
        xlens(xvops(o)) == xvslen(o),
        1 <= xvops(o).len(),
        x64s(o, 0) == xvops(o),
        forall|rel: u32| #[trigger] x64s(o, rel) == xvops(o),
        xslen(o) == xvslen(o),
{
    reveal(xvops);
    let is = xvops(o);
    if o is VLoad || o is VConst {
        reveal_with_fuel(xlens, 2);
        assert(is.subrange(1, 1) =~= Seq::<X64>::empty());
    } else {
        assert forall|j: int| 0 <= j < is.len() implies xrr(#[trigger] is[j]) by {
            match o {
                Op::VRange { k, exit } => {
                    let lo = ((16 + 2 * k) as u32) as int;
                    let w = ((17 + 2 * k) as u32) as int;
                    assert(xq(lo) < 16 && xq(w) < 16);
                },
                _ => {},
            }
        }
        lemma_xlens_rr(is);
        assert forall|j: int| 0 <= j < is.len() implies xwf(#[trigger] is[j]) && xsse(is[j]) && xstraight(is[j]) by {
            assert(xrr(is[j]));
        }
    }
}

/// The register fields of an operation of the file map to registers of
/// the file: below 14 each, so through [`lemma_xp`] none is rsp or rbp.
proof fn lemma_x64_ops_regs(o: Op)
    requires
        x64_low(o),
        in_file(o, File::Lin),
    ensures
        o matches Op::BrW { r, .. } ==> 0 <= r < 14 && xp(r as int) < 16,
        o matches Op::BrX { r, .. } ==> 0 <= r < 14 && xp(r as int) < 16,
        o matches Op::CmpWImm { n, .. } ==> 0 <= n < 14 && xp(n as int) < 16,
        o matches Op::LoadUnit { t, m } ==> 0 <= t < 14 && 0 <= m < 14 && xp(t as int) < 16 && xp(m as int) < 16 && xp(
            m as int,
        ) != 4,
        o matches Op::LoadTable { t, b } ==> 0 <= t < 14 && 0 <= b < 14 && xp(t as int) < 16 && xp(b as int) < 16 && xp(
            t as int,
        ) != 4,
        o matches Op::PrevPos { t } ==> 0 <= t < 14 && xp(t as int) < 16,
        o matches Op::SetW { t, .. } ==> 0 <= t < 14 && xp(t as int) < 16,
        o matches Op::StoreOut { t, .. } ==> 0 <= t < 14 && xp(t as int) < 16,
        o matches Op::StorePath { t, .. } ==> 0 <= t < 14 && xp(t as int) < 16,
        o matches Op::LoadPath { t, .. } ==> 0 <= t < 14 && xp(t as int) < 16,
        o matches Op::StorePos { b, .. } ==> xp(b as int) == 1 || xp(b as int) == 8,
{
    match o {
        Op::BrW { r, .. } => lemma_xp(r as int),
        Op::BrX { r, .. } => lemma_xp(r as int),
        Op::CmpWImm { n, .. } => lemma_xp(n as int),
        Op::LoadUnit { t, m } => {
            lemma_xp(t as int);
            lemma_xp(m as int);
        },
        Op::LoadTable { t, b } => {
            lemma_xp(t as int);
            lemma_xp(b as int);
        },
        Op::PrevPos { t } => lemma_xp(t as int),
        Op::SetW { t, .. } => lemma_xp(t as int),
        Op::StoreOut { t, .. } => lemma_xp(t as int),
        Op::StorePath { t, .. } => lemma_xp(t as int),
        Op::LoadPath { t, .. } => lemma_xp(t as int),
        _ => {},
    }
}

// ---------------------------------------------------------------------
// The refinement.

/// The premises of the refinement of `o` from neutral state `n` and x86
/// state `m`: the registers related through the map, the flags related
/// when `live` and live at a `Br`, and the placement `at` (operation to
/// byte) putting the operation at `m.pc`, the next one past its bytes and
/// a branch's target at its rel32 field's distance past them.
pub(crate) open spec fn xpre(n: Mach, m: Xm, o: Op, rel: u32, at: spec_fn(int) -> int, live: bool) -> bool {
    &&& x64_op(o)
    &&& in_file(o, File::Lin)
    &&& x64_regs(n.x, m.r)
    &&& live ==> xflags(n, m)
    &&& o is Br ==> live
    &&& m.pc == at(n.pc)
    &&& at(n.pc + 1) == m.pc + xslen(o)
    &&& nbranch(o) ==> at(ntarget(n.pc, o)) == m.pc + xslen(o) + srel(rel)
}

/// The address `k` words below `sp`, wrapping at 2^64.
pub(crate) open spec fn xsp(sp: int, k: int) -> int {
    (sp - 8 * k) % m64()
}

/// The state `e` at the first instruction of a System V call (System V
/// AMD64 psABI 3.2.2 and 3.2.3) of `native::Entry` passing the neutral
/// registers `nx` as its arguments: the six it passes in registers, x0-x5
/// (`subject`, `len`, `at`, `out`, `path`, `classes`), in rdi, rsi, rdx,
/// rcx, r8 and r9; the seventh and eighth, x6 and x7 (`found`, `word`), in
/// the two words above the return address at rsp, each a 64-bit value;
/// rsp + 8 a multiple of 16. `nx` names what the caller left in the
/// registers the lowerings use as temporaries, x8-x13 in r11, rbx and
/// r12-r15; the neutral entry asks nothing of them. rax and r10 are
/// nothing at entry: the prologue loads x6 and x7 into them ([`xpro`]).
pub(crate) open spec fn xcall(nx: Seq<int>, e: Xm) -> bool {
    let sp = e.r[4];
    &&& xregs_ok(e.r)
    &&& 14 <= nx.len()
    &&& e.r[7] == nx[0] && e.r[6] == nx[1] && e.r[2] == nx[2] && e.r[1] == nx[3] && e.r[8] == nx[4] && e.r[9] == nx[5]
    &&& (e.stk)(xsp(sp, -1)) == nx[6] && (e.stk)(xsp(sp, -2)) == nx[7]
    &&& 0 <= nx[6] < m64() && 0 <= nx[7] < m64()
    &&& e.r[11] == nx[8] && e.r[3] == nx[9] && e.r[12] == nx[10] && e.r[13] == nx[11] && e.r[14] == nx[12] && e.r[15]
        == nx[13]
    &&& sp % 16 == 8
}

/// The registers after the prologue from a System V call ([`xcall`]) hold
/// the neutral ones through the map: rax and r10 the two words the call
/// passes on the stack, the others the call's.
proof fn lemma_xcall_regs(nx: Seq<int>, e: Xm, z: int)
    requires
        xcall(nx, e),
        0 <= z < m64(),
    ensures
        x64_regs(
            nx,
            e.r.update(4, z).update(0, (e.stk)(xsp(e.r[4], -1)) % m64()).update(10, (e.stk)(xsp(e.r[4], -2)) % m64()),
        ),
{
    let sp = e.r[4];
    let r = e.r.update(4, z).update(0, (e.stk)(xsp(sp, -1)) % m64()).update(10, (e.stk)(xsp(sp, -2)) % m64());
    lemma_mod64(nx[6]);
    lemma_mod64(nx[7]);
    assert(r[0] == nx[6] && r[10] == nx[7]);
    assert forall|p: int| 0 <= p < 16 implies 0 <= #[trigger] r[p] < m64() by {
        assert(0 <= e.r[p] < m64());
    }
    assert forall|v: int| 0 <= v < nregs(File::Lin) implies v < nx.len() && match #[trigger] x64_map()(v) {
        Loc::Reg(p) => 0 <= p < r.len() && r[p] == nx[v],
        Loc::Spill(k) => 0 <= k < Seq::<int>::empty().len() && Seq::<int>::empty()[k] == nx[v],
    } by {
        lemma_xp(v);
    }
}

/// The frame [`xpro`] leaves in `m` from entry state `e`: rsp nine words
/// below the entry's (the six saved, the two spill words and the alignment
/// word), rbp in the
/// word below the return address, rbx in the next and r12 to r15 in the
/// four below it, and the return address's word as at entry. rbp itself
/// is free in the body (the first set lane's scratch); the epilogue pops
/// it back.
pub(crate) open spec fn xframe(e: Xm, m: Xm) -> bool {
    let sp = e.r[4];
    &&& m.r[4] == xsp(sp, 9)
    &&& (m.stk)(xsp(sp, 1)) == e.r[5]
    &&& (m.stk)(xsp(sp, 2)) == e.r[3]
    &&& (m.stk)(xsp(sp, 3)) == e.r[12]
    &&& (m.stk)(xsp(sp, 4)) == e.r[13]
    &&& (m.stk)(xsp(sp, 5)) == e.r[14]
    &&& (m.stk)(xsp(sp, 6)) == e.r[15]
    &&& (m.stk)(sp) == (e.stk)(sp)
}

/// What the refinement of `o` concludes: the lowering stops exactly when
/// [`nstep`] does, and otherwise reaches a state whose registers hold
/// `nstep`'s through the map, at the byte the placement gives `nstep`'s
/// pc, with the flags related when live after `o` and rbp as it was; the
/// landing pad leaves its frame ([`xframe`]), its registers related when
/// x6 and x7 were in the words above the return address
/// ([`xstk_args`], which it loads), and every other operation leaves rsp
/// and the memory as they were.
pub(crate) open spec fn xpost(n: Mach, m: Xm, o: Op, v: int, rel: u32, at: spec_fn(int) -> int, live: bool) -> bool {
    &&& xsteps(m, x64s(o, rel), v) is Some == nstep(n, o, v) is Some
    &&& nstep(n, o, v) matches Some(a) ==> xsteps(m, x64s(o, rel), v) matches Some(b) && b.pc == at(a.pc) && (nlive_after(
        live,
        o,
    ) ==> xflags(a, b)) && b.r[5] == m.r[5] && if o is Entry {
        xframe(m, b) && (xstk_args(n.x, m) ==> x64_regs(a.x, b.r))
    } else {
        x64_regs(a.x, b.r) && b.r[4] == m.r[4] && b.stk == m.stk
    }
}

/// The two words above the return address at `m`'s rsp hold x6 and x7 of
/// `nx`, as a System V call passes them ([`xcall`]).
pub(crate) open spec fn xstk_args(nx: Seq<int>, m: Xm) -> bool {
    (m.stk)(xsp(m.r[4], -1)) == nx[6] && (m.stk)(xsp(m.r[4], -2)) == nx[7]
}

/// `xsteps` of one instruction is its step.
proof fn lemma_xsteps1(m: Xm, i: X64, v: int)
    ensures
        xsteps(m, seq![i], v) == xstep(m, i, v),
{
    reveal_with_fuel(xsteps, 2);
    assert(seq![i].subrange(1, 1) =~= Seq::<X64>::empty());
}

/// `xsteps` of two instructions is their steps in turn.
proof fn lemma_xsteps2(m: Xm, i: X64, j: X64, v: int)
    ensures
        xsteps(m, seq![i, j], v) == match xstep(m, i, v) {
            None => None,
            Some(n) => xstep(n, j, v),
        },
{
    reveal_with_fuel(xsteps, 3);
    assert(seq![i, j].subrange(1, 2) =~= seq![j]);
    assert(seq![j].subrange(1, 1) =~= Seq::<X64>::empty());
}

/// A subtraction of two values below `k` is 0 modulo `k` exactly when
/// they are equal.
proof fn lemma_zero_mod(a: int, b: int, k: int)
    requires
        0 <= a < k,
        0 <= b < k,
    ensures
        ((a - b) % k == 0) == (a == b),
{
    if a != b {
        if a > b {
            assert((a - b) % k == a - b) by (nonlinear_arith)
                requires
                    0 < a - b < k,
            ;
        } else {
            assert((a - b) % k == a - b + k) by (nonlinear_arith)
                requires
                    -k < a - b < 0,
            ;
        }
    } else {
        assert((a - b) % k == 0) by (nonlinear_arith)
            requires
                a - b == 0,
                k > 0,
        ;
    }
}

/// The branches: no register moves.
#[verifier::spinoff_prover]
proof fn lemma_x64_ctl(n: Mach, m: Xm, o: Op, v: int, rel: u32, at: spec_fn(int) -> int, live: bool)
    requires
        xpre(n, m, o, rel, at, live),
        o is Jump || o is Br,
    ensures
        xpost(n, m, o, v, rel, at, live),
{
    reveal(nstep_bt);
    lemma_xsteps1(m, x64s(o, rel)[0], v);
    assert(x64s(o, rel) =~= seq![x64s(o, rel)[0]]);
}

/// `xsteps` of the instructions of `is` from the `j`-th is the `j`-th's
/// step, then the rest's.
proof fn lemma_xsteps_drop(m: Xm, is: Seq<X64>, j: int, v: int)
    requires
        0 <= j < is.len(),
    ensures
        xsteps(m, is.subrange(j, is.len() as int), v) == match xstep(m, is[j], v) {
            None => None,
            Some(n) => xsteps(n, is.subrange(j + 1, is.len() as int), v),
        },
{
    let t = is.subrange(j, is.len() as int);
    assert(t.subrange(1, t.len() as int) =~= is.subrange(j + 1, is.len() as int));
}

/// [`lemma_xsp`]'s words upward, which is all the epilogue's pops need:
/// each word 8 bytes above the one below it, up to `sp`, and the frame's
/// lowest three words below the sixth. Without the
/// eight words' distinctness, whose two-term trigger fires on every pair of
/// words a proof names.
proof fn lemma_xsp_up(sp: int)
    requires
        0 <= sp < m64(),
    ensures
        xsp(sp, 0) == sp,
        (xsp(sp, 9) + 24) % m64() == xsp(sp, 6),
        (xsp(sp, 6) + 8) % m64() == xsp(sp, 5),
        (xsp(sp, 5) + 8) % m64() == xsp(sp, 4),
        (xsp(sp, 4) + 8) % m64() == xsp(sp, 3),
        (xsp(sp, 3) + 8) % m64() == xsp(sp, 2),
        (xsp(sp, 2) + 8) % m64() == xsp(sp, 1),
        (xsp(sp, 1) + 8) % m64() == xsp(sp, 0),
{
    lemma_xsp(sp);
}

/// The words below an address `sp` of 64 bits: each a word below the one
/// above it and back, the frame's lowest three words below the sixth, the
/// first eight (`sp` itself, then seven) different, and nine words below
/// `sp` 16-byte aligned when `sp` is 8 past a multiple of 16.
proof fn lemma_xsp(sp: int)
    requires
        0 <= sp < m64(),
    ensures
        forall|k: int| 0 <= k <= 9 ==> #[trigger] xsp(sp, k) == if sp >= 8 * k { sp - 8 * k } else { sp - 8 * k + m64() },
        xsp(sp, 0) == sp,
        (xsp(sp, 0) - 8) % m64() == xsp(sp, 1),
        (xsp(sp, 1) - 8) % m64() == xsp(sp, 2),
        (xsp(sp, 2) - 8) % m64() == xsp(sp, 3),
        (xsp(sp, 3) - 8) % m64() == xsp(sp, 4),
        (xsp(sp, 4) - 8) % m64() == xsp(sp, 5),
        (xsp(sp, 5) - 8) % m64() == xsp(sp, 6),
        (xsp(sp, 6) - 24) % m64() == xsp(sp, 9),
        (xsp(sp, 9) + 24) % m64() == xsp(sp, 6),
        (xsp(sp, 6) + 8) % m64() == xsp(sp, 5),
        (xsp(sp, 5) + 8) % m64() == xsp(sp, 4),
        (xsp(sp, 4) + 8) % m64() == xsp(sp, 3),
        (xsp(sp, 3) + 8) % m64() == xsp(sp, 2),
        (xsp(sp, 2) + 8) % m64() == xsp(sp, 1),
        (xsp(sp, 1) + 8) % m64() == xsp(sp, 0),
        forall|i: int, j: int| 0 <= i < j <= 7 ==> #[trigger] xsp(sp, i) != #[trigger] xsp(sp, j),
        forall|k: int| 0 <= k <= 9 ==> 0 <= #[trigger] xsp(sp, k) < m64(),
        sp % 16 == 8 ==> xsp(sp, 9) % 16 == 0,
{
    assert forall|k: int| 0 <= k <= 9 implies #[trigger] xsp(sp, k) == if sp >= 8 * k {
        sp - 8 * k
    } else {
        sp - 8 * k + m64()
    } by {
        lemma_mod64(sp - 8 * k);
    }
    let (s0, s1, s2, s3, s4, s5) = (xsp(sp, 0), xsp(sp, 1), xsp(sp, 2), xsp(sp, 3), xsp(sp, 4), xsp(sp, 5));
    let (s6, s9) = (xsp(sp, 6), xsp(sp, 9));
    lemma_mod64(s0 - 8);
    lemma_mod64(s1 - 8);
    lemma_mod64(s2 - 8);
    lemma_mod64(s3 - 8);
    lemma_mod64(s4 - 8);
    lemma_mod64(s5 - 8);
    lemma_mod64(s6 - 24);
    lemma_mod64(s9 + 24);
    lemma_mod64(s6 + 8);
    lemma_mod64(s5 + 8);
    lemma_mod64(s4 + 8);
    lemma_mod64(s3 + 8);
    lemma_mod64(s2 + 8);
    lemma_mod64(s1 + 8);
    if sp % 16 == 8 {
        assert(s9 % 16 == 0) by (nonlinear_arith)
            requires
                sp % 16 == 8,
                s9 == if sp >= 72 { sp - 72 } else { sp - 72 + m64() },
                m64() == 0x1_0000_0000_0000_0000,
        ;
    }
}

/// A value from -2^64 to 2^65 modulo 2^64.
proof fn lemma_mod64(x: int)
    requires
        -m64() <= x < 2 * m64(),
    ensures
        x % m64() == if x < 0 {
            x + m64()
        } else if x < m64() {
            x
        } else {
            x - m64()
        },
{
    let k = m64();
    if x < 0 {
        assert(x % k == x + k) by (nonlinear_arith)
            requires
                -k <= x < 0,
        ;
    } else if x < k {
        assert(x % k == x) by (nonlinear_arith)
            requires
                0 <= x < k,
        ;
    } else {
        assert(x % k == x - k) by (nonlinear_arith)
            requires
                k <= x < 2 * k,
        ;
    }
}

/// A `push` of `s` from `m`: rsp a word lower, `s` stored at it, no other
/// register, word or flag moved.
proof fn lemma_xpush(m: Xm, s: u8, v: int)
    requires
        xregs_ok(m.r),
        s < 16,
        s != 4,
    ensures
        xstep(m, X64::Push { s }, v) matches Some(p) && xregs_ok(p.r) && p.r[4] == (m.r[4] - 8) % m64() && (forall|q: int|
            0 <= q < 16 && q != 4 ==> #[trigger] p.r[q] == m.r[q]) && (p.stk)(p.r[4]) == m.r[s as int] && (forall|a: int|
            a != p.r[4] ==> #[trigger] (p.stk)(a) == (m.stk)(a)) && p.pc == m.pc + 2 && p.cf == m.cf && p.zf == m.zf,
{
    lemma_xstep_ok(m, X64::Push { s }, v);
}

/// A `pop` into `d` from `m`: `d` the word at rsp, rsp a word higher, no
/// other register, word or flag moved.
proof fn lemma_xpop(m: Xm, d: u8, v: int)
    requires
        xregs_ok(m.r),
        d < 16,
        d != 4,
    ensures
        xstep(m, X64::Pop { d }, v) matches Some(p) && xregs_ok(p.r) && p.r[d as int] == (m.stk)(m.r[4]) % m64() && p.r[4]
            == (m.r[4] + 8) % m64() && (forall|q: int| 0 <= q < 16 && q != 4 && q != d ==> #[trigger] p.r[q] == m.r[q])
            && p.stk == m.stk && p.pc == m.pc + 2 && p.cf == m.cf && p.zf == m.zf,
{
    lemma_xstep_ok(m, X64::Pop { d }, v);
}

/// The narrowed mask's mask constant: each 16-bit lane `0x00FF`, its low
/// byte all ones and its high byte zero.
pub(crate) open spec fn xvconst() -> Seq<u8> {
    Seq::new(
        16,
        |i: int|
            if i % 2 == 0 {
                0xFFu8
            } else {
                0u8
            },
    )
}

/// Sixteen zero lanes.
pub(crate) open spec fn xvzero() -> Seq<u8> {
    Seq::new(16, |i: int| 0u8)
}

/// The prologue's constants: any register compared with itself is all
/// ones, which shifted right 8 a lane is [`xvconst`], which shifted right 8
/// again is zero.
proof fn lemma_xvconst_lanes(s: Seq<u8>)
    ensures
        psrlw_lanes(pcmpeqb_lanes(s, s), 8) == xvconst(),
        psrlw_lanes(xvconst(), 8) == xvzero(),
{
    let a = pcmpeqb_lanes(s, s);
    let b = psrlw_lanes(a, 8);
    assert forall|i: int| 0 <= i < 16 implies #[trigger] b[i] == xvconst()[i] by {
        let j = i / 2;
        assert(0 <= j < 8 && 0 <= 2 * j && 2 * j + 1 < 16);
        assert(a[2 * j] == 0xFFu8 && a[2 * j + 1] == 0xFFu8);
        assert((((0xFFu8 as u16) | ((0xFFu8 as u16) << 8u16)) >> 8u16) & 0xFFu16 == 0xFFu16) by (bit_vector);
        assert((((0xFFu8 as u16) | ((0xFFu8 as u16) << 8u16)) >> 8u16) >> 8u16 == 0u16) by (bit_vector);
    }
    assert(b =~= xvconst());
    let c = psrlw_lanes(xvconst(), 8);
    assert forall|i: int| 0 <= i < 16 implies #[trigger] c[i] == xvzero()[i] by {
        let j = i / 2;
        assert(0 <= j < 8 && (2 * j) % 2 == 0 && (2 * j + 1) % 2 == 1);
        assert(xvconst()[2 * j] == 0xFFu8 && xvconst()[2 * j + 1] == 0u8);
        assert((((0xFFu8 as u16) | ((0u8 as u16) << 8u16)) >> 8u16) & 0xFFu16 == 0u16) by (bit_vector);
        assert((((0xFFu8 as u16) | ((0u8 as u16) << 8u16)) >> 8u16) >> 8u16 == 0u16) by (bit_vector);
    }
    assert(c =~= xvzero());
}

/// A byte with a zero byte above it, as a 16-bit lane, saturates to
/// itself.
proof fn lemma_xsat_byte(lo: u8, hi: u8)
    ensures
        xsat(((lo & 0xFFu8) as u16) | (((hi & 0u8) as u16) << 8u16)) == lo,
{
    let w = ((lo & 0xFFu8) as u16) | (((hi & 0u8) as u16) << 8u16);
    assert(w == lo as u16) by (bit_vector)
        requires
            w == ((lo & 0xFFu8) as u16) | (((hi & 0u8) as u16) << 8u16),
    ;
}

/// The narrowed mask's lanes: `psrlw` by 4, `pand` with [`xvconst`] and
/// `packuswb` with zeros is `shrn #4` (`lanes::shrn_lanes`), every lane of
/// the 16: lane `j` below 8 the 16-bit lane `j` shifted right 4, its low
/// byte (which the cleared high byte leaves in 0-255, so the saturation
/// keeps it), and the lanes above zero.
pub(crate) proof fn lemma_xvmask_lanes(s: Seq<u8>)
    ensures
        packuswb_lanes(and_lanes(psrlw_lanes(s, 4), xvconst()), xvzero()) == shrn_lanes(s),
{
    let a = psrlw_lanes(s, 4);
    let b = and_lanes(a, xvconst());
    let p = packuswb_lanes(b, xvzero());
    assert forall|j: int| 0 <= j < 16 implies #[trigger] p[j] == shrn_lanes(s)[j] by {
        if j < 8 {
            assert((2 * j) / 2 == j && (2 * j) % 2 == 0 && (2 * j + 1) / 2 == j && (2 * j + 1) % 2 == 1);
            let w = xword(s, j);
            let lo = ((w >> 4u16) & 0xFFu16) as u8;
            let hi = ((w >> 4u16) >> 8u16) as u8;
            assert(a[2 * j] == lo && a[2 * j + 1] == hi);
            assert(b[2 * j] == lo & 0xFFu8 && b[2 * j + 1] == hi & 0u8);
            lemma_xsat_byte(lo, hi);
            assert(p[j] == lo);
        } else {
            assert(xvzero()[2 * (j - 8)] == 0u8 && xvzero()[2 * (j - 8) + 1] == 0u8);
            assert((0u8 as u16) | ((0u8 as u16) << 8u16) == 0u16) by (bit_vector);
        }
    }
    assert(p =~= shrn_lanes(s));
}

/// Running `a` then `b` is running `a + b`.
proof fn lemma_xsteps_cat(m: Xm, a: Seq<X64>, b: Seq<X64>, v: int)
    ensures
        xsteps(m, a + b, v) == match xsteps(m, a, v) {
            None => None::<Xm>,
            Some(p) => xsteps(p, b, v),
        },
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
    } else {
        let ab = a + b;
        assert(ab[0] == a[0]);
        assert(ab.subrange(1, ab.len() as int) =~= a.subrange(1, a.len() as int) + b);
        if let Some(n) = xstep(m, a[0], v) {
            lemma_xsteps_cat(n, a.subrange(1, a.len() as int), b, v);
        }
    }
}

/// The prologue from `m`: rsp nine words lower with rbp, rbx and r12-r15
/// in the six words below the return address ([`xframe`]), rax and r10
/// the two words above it, no other register or word moved, xmm2 the mask
/// constant ([`xvconst`]) and xmm6 zero, no other xmm register moved, the
/// pc past its 52 bytes. The `sub` writes the flags, which are dead at the
/// landing pad. In four pieces: the landing pad and the first three
/// pushes ([`lemma_xpro_a`]), the last three and the `sub`
/// ([`lemma_xpro_b`]), the constants ([`lemma_xvinit`]), the loads of the
/// stack arguments ([`lemma_xpro_args`]).
#[verifier::spinoff_prover]
proof fn lemma_xpro(m: Xm, v: int)
    requires
        xregs_ok(m.r),
    ensures
        xsteps(m, xpro(), v) matches Some(b) && b.r == m.r.update(4, xsp(m.r[4], 9)).update(
            0,
            (m.stk)(xsp(m.r[4], -1)) % m64(),
        ).update(10, (m.stk)(xsp(m.r[4], -2)) % m64()) && b.pc == m.pc + 52 && xframe(m, b) && xkeeps_frame(
            m.r[4],
            m.stk,
            b.stk,
        ) && (b.xmm)(2) == xvconst() && (b.xmm)(6) == xvzero() && forall|p: int|
            p != 2 && p != 6 ==> #[trigger] (b.xmm)(p) == (m.xmm)(p),
{
    let sp = m.r[4];
    lemma_xsp(sp);
    lemma_xsp_args(sp);
    let is = xpro();
    let (a, b, c, d) = (is.subrange(0, 4), is.subrange(4, 8), is.subrange(8, 12), is.subrange(12, 14));
    assert(is =~= ((a + b) + c) + d);
    lemma_xsteps_cat(m, (a + b) + c, d, v);
    lemma_xsteps_cat(m, a + b, c, v);
    lemma_xsteps_cat(m, a, b, v);
    lemma_xpro_a(m, v);
    let p = xsteps(m, a, v)->0;
    lemma_xpro_b(p, sp, v);
    let q = xsteps(p, b, v)->0;
    lemma_xvinit(q, v);
    assert(q.r =~= m.r.update(4, xsp(sp, 9)));
    assert((q.stk)(xsp(sp, 1)) == m.r[5] && (q.stk)(xsp(sp, 2)) == m.r[3] && (q.stk)(xsp(sp, 3)) == m.r[12]) by {
        assert(xsp(sp, 1) != xsp(sp, 4) && xsp(sp, 1) != xsp(sp, 5) && xsp(sp, 1) != xsp(sp, 6));
        assert(xsp(sp, 2) != xsp(sp, 4) && xsp(sp, 2) != xsp(sp, 5) && xsp(sp, 2) != xsp(sp, 6));
        assert(xsp(sp, 3) != xsp(sp, 4) && xsp(sp, 3) != xsp(sp, 5) && xsp(sp, 3) != xsp(sp, 6));
    }
    assert((q.stk)(sp) == (m.stk)(sp)) by {
        assert(xsp(sp, 0) != xsp(sp, 1) && xsp(sp, 0) != xsp(sp, 2) && xsp(sp, 0) != xsp(sp, 3) && xsp(sp, 0) != xsp(sp, 4)
            && xsp(sp, 0) != xsp(sp, 5) && xsp(sp, 0) != xsp(sp, 6));
    }
    assert((q.stk)(xsp(sp, -1)) == (m.stk)(xsp(sp, -1)) && (q.stk)(xsp(sp, -2)) == (m.stk)(xsp(sp, -2))) by {
        assert(xsp(sp, -1) != xsp(sp, 1) && xsp(sp, -1) != xsp(sp, 2) && xsp(sp, -1) != xsp(sp, 3));
        assert(xsp(sp, -1) != xsp(sp, 4) && xsp(sp, -1) != xsp(sp, 5) && xsp(sp, -1) != xsp(sp, 6));
        assert(xsp(sp, -2) != xsp(sp, 1) && xsp(sp, -2) != xsp(sp, 2) && xsp(sp, -2) != xsp(sp, 3));
        assert(xsp(sp, -2) != xsp(sp, 4) && xsp(sp, -2) != xsp(sp, 5) && xsp(sp, -2) != xsp(sp, 6));
    }
    let r = xsteps(q, c, v)->0;
    lemma_xpro_args(r, sp, v);
    reveal(xkeeps_frame);
}

/// The two words above an address `sp` of 64 bits, where a System V call
/// passes its seventh and eighth arguments: apart from each other, from
/// `sp` and from the nine words below it, and ten and eleven words above
/// the ninth below `sp`.
proof fn lemma_xsp_args(sp: int)
    requires
        0 <= sp < m64(),
    ensures
        xsp(sp, -1) == if sp + 8 < m64() { sp + 8 } else { sp + 8 - m64() },
        xsp(sp, -2) == if sp + 16 < m64() { sp + 16 } else { sp + 16 - m64() },
        (xsp(sp, 9) + 80) % m64() == xsp(sp, -1),
        (xsp(sp, 9) + 88) % m64() == xsp(sp, -2),
        xsp(sp, -1) != xsp(sp, -2),
        forall|k: int| 0 <= k <= 9 ==> xsp(sp, -1) != #[trigger] xsp(sp, k) && xsp(sp, -2) != xsp(sp, k),
{
    lemma_xsp(sp);
    lemma_mod64(sp + 8);
    lemma_mod64(sp + 16);
    lemma_mod64(xsp(sp, 9) + 80);
    lemma_mod64(xsp(sp, 9) + 88);
}

/// The prologue's loads of the call's stack arguments, from `m` with rsp
/// nine words below `sp`: rax the word above the return address at `sp`
/// and r10 the one above that, no other register, word or xmm register
/// moved, 10 bytes on.
#[verifier::spinoff_prover]
proof fn lemma_xpro_args(m: Xm, sp: int, v: int)
    requires
        0 <= sp < m64(),
        m.r.len() == 16,
        m.r[4] == xsp(sp, 9),
    ensures
        xsteps(m, xpro().subrange(12, 14), v) matches Some(b) && b.r == m.r.update(0, (m.stk)(xsp(sp, -1)) % m64()).update(
            10,
            (m.stk)(xsp(sp, -2)) % m64(),
        ) && b.stk == m.stk && b.xmm == m.xmm && b.pc == m.pc + 10,
{
    reveal(xmov_mem);
    lemma_xsp_args(sp);
    let (i, j) = (X64::MovLoad { d: 0, b: 4, disp: 80 }, X64::MovLoad { d: 10, b: 4, disp: 88 });
    assert(xpro().subrange(12, 14) =~= seq![i, j]);
    lemma_xsteps2(m, i, j, v);
    assert(xaddr(m, i) == xsp(sp, -1));
    let m1 = xstep(m, i, v)->0;
    assert(m1.r[4] == m.r[4]);
    assert(xaddr(m1, j) == xsp(sp, -2));
}

/// The landing pad and the pushes of rbp, rbx and r12, from `m`: rsp three
/// words lower, the three in the words below `m`'s rsp, every other word,
/// the xmm registers and the other registers as they were, 10 bytes on.
#[verifier::spinoff_prover]
proof fn lemma_xpro_a(m: Xm, v: int)
    requires
        xregs_ok(m.r),
    ensures
        ({
            let sp = m.r[4];
            xsteps(m, xpro().subrange(0, 4), v) matches Some(p) && xregs_ok(p.r) && p.r == m.r.update(4, xsp(sp, 3)) && p.pc
                == m.pc + 10 && p.xmm == m.xmm && (p.stk)(xsp(sp, 1)) == m.r[5] && (p.stk)(xsp(sp, 2)) == m.r[3] && (p.stk)(
                xsp(sp, 3),
            ) == m.r[12] && forall|a: int|
                a != xsp(sp, 1) && a != xsp(sp, 2) && a != xsp(sp, 3) ==> #[trigger] (p.stk)(a) == (m.stk)(a)
        }),
{
    let sp = m.r[4];
    lemma_xsp(sp);
    let is = xpro().subrange(0, 4);
    assert(is.subrange(0, 4) =~= is);
    assert(is.subrange(4, 4) =~= Seq::<X64>::empty());
    lemma_xsteps_drop(m, is, 0, v);
    let m1 = xstep(m, X64::Endbr64, v)->0;
    lemma_xsteps_drop(m1, is, 1, v);
    lemma_xpush(m1, 5, v);
    let m2 = xstep(m1, X64::Push { s: 5 }, v)->0;
    lemma_xsteps_drop(m2, is, 2, v);
    lemma_xpush(m2, 3, v);
    let m3 = xstep(m2, X64::Push { s: 3 }, v)->0;
    lemma_xsteps_drop(m3, is, 3, v);
    lemma_xpush(m3, 12, v);
    let m4 = xstep(m3, X64::Push { s: 12 }, v)->0;
    assert(m1.r == m.r && m1.stk == m.stk);
    assert(m2.r[4] == xsp(sp, 1) && m3.r[4] == xsp(sp, 2) && m4.r[4] == xsp(sp, 3));
    assert(m4.r =~= m.r.update(4, xsp(sp, 3)));
    assert((m4.stk)(xsp(sp, 1)) == m.r[5]) by {
        assert(xsp(sp, 1) != xsp(sp, 2) && xsp(sp, 1) != xsp(sp, 3));
    }
    assert((m4.stk)(xsp(sp, 2)) == m.r[3]) by {
        assert(xsp(sp, 2) != xsp(sp, 3));
    }
}

/// The pushes of r13, r14 and r15 and the `sub`, from `m` with rsp three
/// words below `sp`: rsp nine words below it, the three in the next three
/// words down, every other word, the xmm registers and the other
/// registers as they were, 10 bytes on.
#[verifier::spinoff_prover]
proof fn lemma_xpro_b(m: Xm, sp: int, v: int)
    requires
        xregs_ok(m.r),
        0 <= sp < m64(),
        m.r[4] == xsp(sp, 3),
    ensures
        xsteps(m, xpro().subrange(4, 8), v) matches Some(p) && p.r == m.r.update(4, xsp(sp, 9)) && p.pc == m.pc + 10 && p.xmm
            == m.xmm && (p.stk)(xsp(sp, 4)) == m.r[13] && (p.stk)(xsp(sp, 5)) == m.r[14] && (p.stk)(xsp(sp, 6)) == m.r[15]
            && forall|a: int| a != xsp(sp, 4) && a != xsp(sp, 5) && a != xsp(sp, 6) ==> #[trigger] (p.stk)(a) == (m.stk)(a),
{
    // Each step by its own lemma: the meaning's other forms stay folded.
    hide(xstep);
    lemma_xsp(sp);
    let is = xpro().subrange(4, 8);
    assert(is.subrange(0, 4) =~= is);
    assert(is.subrange(4, 4) =~= Seq::<X64>::empty());
    lemma_xsteps_drop(m, is, 0, v);
    lemma_xpush(m, 13, v);
    lemma_xstep_xmm(m, X64::Push { s: 13 }, v);
    let m1 = xstep(m, X64::Push { s: 13 }, v)->0;
    lemma_xsteps_drop(m1, is, 1, v);
    lemma_xpush(m1, 14, v);
    lemma_xstep_xmm(m1, X64::Push { s: 14 }, v);
    let m2 = xstep(m1, X64::Push { s: 14 }, v)->0;
    lemma_xsteps_drop(m2, is, 2, v);
    lemma_xpush(m2, 15, v);
    lemma_xstep_xmm(m2, X64::Push { s: 15 }, v);
    let m3 = xstep(m2, X64::Push { s: 15 }, v)->0;
    lemma_xsteps_drop(m3, is, 3, v);
    lemma_xsub_rsp(m3, sp, v);
    let m4 = xstep(m3, X64::SubImm8 { d: 4, imm: 24 }, v)->0;
    assert(m1.r[4] == xsp(sp, 4) && m2.r[4] == xsp(sp, 5) && m3.r[4] == xsp(sp, 6));
    assert(m4.r[4] == xsp(sp, 9) && m4.stk == m3.stk && m4.pc == m3.pc + 4 && m4.xmm == m.xmm);
    assert(m4.r =~= m.r.update(4, xsp(sp, 9)));
    assert((m3.stk)(xsp(sp, 4)) == m.r[13]) by {
        assert(xsp(sp, 4) != xsp(sp, 5) && xsp(sp, 4) != xsp(sp, 6));
    }
    assert((m3.stk)(xsp(sp, 5)) == m.r[14]) by {
        assert(xsp(sp, 5) != xsp(sp, 6));
    }
}

/// The prologue's last four instructions, from `m`: xmm2 the mask
/// constant ([`xvconst`]) and xmm6 zero, no other xmm register, general
/// register, word or flag moved (SSE forms write no flag), the pc 22 bytes
/// on.
#[verifier::spinoff_prover]
proof fn lemma_xvinit(m: Xm, v: int)
    ensures
        xsteps(m, xpro().subrange(8, 12), v) matches Some(b) && b.r == m.r && b.stk == m.stk && b.cf == m.cf && b.zf
            == m.zf && b.pc == m.pc + 22 && (b.xmm)(2) == xvconst() && (b.xmm)(6) == xvzero() && forall|p: int|
            p != 2 && p != 6 ==> #[trigger] (b.xmm)(p) == (m.xmm)(p),
{
    reveal(xvec);
    let is = xpro().subrange(0, 12);
    assert(is.subrange(8, 12) =~= xpro().subrange(8, 12));
    assert(is.subrange(12, 12) =~= Seq::<X64>::empty());
    lemma_xsteps_drop(m, is, 8, v);
    let m9 = xstep(m, is[8], v)->0;
    lemma_xsteps_drop(m9, is, 9, v);
    let m10 = xstep(m9, is[9], v)->0;
    lemma_xsteps_drop(m10, is, 10, v);
    let m11 = xstep(m10, is[10], v)->0;
    lemma_xsteps_drop(m11, is, 11, v);
    let m12 = xstep(m11, is[11], v)->0;
    lemma_xvconst_lanes((m.xmm)(2));
    assert((m10.xmm)(2) == xvconst());
    assert((m12.xmm)(6) == xvzero());
}

/// `t` is `s` but at the six words below `sp`, the frame's saved
/// registers.
#[verifier::opaque]
pub(crate) open spec fn xkeeps_frame(sp: int, s: spec_fn(int) -> int, t: spec_fn(int) -> int) -> bool {
    forall|a: int|
        a != xsp(sp, 1) && a != xsp(sp, 2) && a != xsp(sp, 3) && a != xsp(sp, 4) && a != xsp(sp, 5) && a != xsp(sp, 6)
            ==> #[trigger] t(a) == s(a)
}

/// The epilogue's move, `add` and pops from a state holding [`xframe`] of
/// entry state `e` reach its `ret`, 19 bytes on, with rax holding rdi,
/// rbx, r12-r15, rsp and rbp as at entry, and the memory as it was.
#[verifier::spinoff_prover]
proof fn lemma_xepi(m: Xm, e: Xm, v: int)
    requires
        xregs_ok(e.r),
        xregs_ok(m.r),
        xframe(e, m),
    ensures
        xsteps(m, xepi().subrange(0, 8), v) matches Some(c) && c.pc == m.pc + 19 && c.r[0] == m.r[7] && c.r[3] == e.r[3]
            && c.r[12] == e.r[12] && c.r[13] == e.r[13] && c.r[14] == e.r[14] && c.r[15] == e.r[15] && c.r[4] == e.r[4]
            && c.r[5] == e.r[5] && c.stk == m.stk,
{
    let sp = e.r[4];
    let is = xepi().subrange(0, 8);
    let (a, b) = (xepi().subrange(0, 4), xepi().subrange(4, 8));
    assert(is =~= a + b);
    lemma_xsteps_cat(m, a, b, v);
    lemma_xepi_a(m, e, v);
    let p = xsteps(m, a, v)->0;
    lemma_xepi_b(p, e, v);
}

/// The epilogue's move, `add` and first two pops, from a state holding
/// [`xframe`]: rax holding rdi, rsp four words below the entry's, r15 and
/// r14 as at entry, every other register and the memory as they were, 11
/// bytes on.
#[verifier::spinoff_prover]
proof fn lemma_xepi_a(m: Xm, e: Xm, v: int)
    requires
        xregs_ok(e.r),
        xregs_ok(m.r),
        xframe(e, m),
    ensures
        xsteps(m, xepi().subrange(0, 4), v) matches Some(c) && xregs_ok(c.r) && c.pc == m.pc + 11 && c.r[0] == m.r[7]
            && c.r[4] == xsp(e.r[4], 4) && c.r[14] == e.r[14] && c.r[15] == e.r[15] && c.stk == m.stk,
{
    // Each step by its own lemma: the meaning's other forms stay folded.
    hide(xstep);
    let sp = e.r[4];
    lemma_xsp_up(sp);
    let (i0, i1, i2, i3) = (X64::MovRR { d: 0, s: 7 }, X64::AddImm8 { d: 4, imm: 24 }, X64::Pop { d: 15 }, X64::Pop { d: 14 });
    assert(seq![i0, i1, i2, i3] =~= xepi().subrange(0, 4));
    assert(0 <= e.r[14] < m64() && 0 <= e.r[15] < m64());
    lemma_mod64(e.r[14]);
    lemma_mod64(e.r[15]);
    lemma_xsteps4(m, i0, i1, i2, i3, v);
    let m1 = xstep(m, i0, v)->0;
    lemma_xmovrr(m, 0, 7, v);
    assert(m1.r[0] == m.r[7] && m1.r[4] == xsp(sp, 9) && m1.stk == m.stk && m1.pc == m.pc + 3);
    lemma_xsteps3(m1, i1, i2, i3, v);
    lemma_xadd_rsp(m1, sp, v);
    let m2 = xstep(m1, i1, v)->0;
    assert(m2.r[0] == m.r[7] && m2.r[4] == xsp(sp, 6) && m2.stk == m.stk && m2.pc == m.pc + 7);
    lemma_xsteps2(m2, i2, i3, v);
    lemma_xpop(m2, 15, v);
    let m3 = xstep(m2, i2, v)->0;
    assert(m3.r[15] == e.r[15] && m3.r[4] == xsp(sp, 5));
    lemma_xpop(m3, 14, v);
    let m4 = xstep(m3, i3, v)->0;
    assert(m4.r[14] == e.r[14] && m4.r[4] == xsp(sp, 4));
}

/// The epilogue's `add rsp, 24` from rsp nine words below `sp`: rsp six
/// words below it, no other register, word or xmm register moved.
#[verifier::spinoff_prover]
proof fn lemma_xadd_rsp(m: Xm, sp: int, v: int)
    requires
        xregs_ok(m.r),
        0 <= sp < m64(),
        m.r[4] == xsp(sp, 9),
    ensures
        xstep(m, X64::AddImm8 { d: 4, imm: 24 }, v) matches Some(p) && xregs_ok(p.r) && p.r == m.r.update(4, xsp(sp, 6))
            && p.stk == m.stk && p.xmm == m.xmm && p.pc == m.pc + 4,
{
    lemma_xsp_up(sp);
    assert(sx8(24) % m64() == 24);
    lemma_xstep_ok(m, X64::AddImm8 { d: 4, imm: 24 }, v);
}

/// The prologue's `sub rsp, 24` from rsp six words below `sp`: rsp nine
/// words below it, no other register, word or xmm register moved.
#[verifier::spinoff_prover]
proof fn lemma_xsub_rsp(m: Xm, sp: int, v: int)
    requires
        xregs_ok(m.r),
        0 <= sp < m64(),
        m.r[4] == xsp(sp, 6),
    ensures
        xstep(m, X64::SubImm8 { d: 4, imm: 24 }, v) matches Some(p) && xregs_ok(p.r) && p.r == m.r.update(4, xsp(sp, 9))
            && p.stk == m.stk && p.xmm == m.xmm && p.pc == m.pc + 4,
{
    lemma_xsp(sp);
    assert(sx8(24) % m64() == 24);
    lemma_xstep_ok(m, X64::SubImm8 { d: 4, imm: 24 }, v);
}

/// `mov d, s` from `m`: `d` holding `s`, no other register, word, xmm
/// register or flag moved, 3 bytes on.
#[verifier::spinoff_prover]
proof fn lemma_xmovrr(m: Xm, d: u8, s: u8, v: int)
    requires
        xregs_ok(m.r),
        d < 16,
        s < 16,
    ensures
        xstep(m, X64::MovRR { d, s }, v) matches Some(p) && xregs_ok(p.r) && p.r == m.r.update(d as int, m.r[s as int])
            && p.stk == m.stk && p.xmm == m.xmm && p.pc == m.pc + 3 && p.cf == m.cf && p.zf == m.zf,
{
    lemma_xstep_ok(m, X64::MovRR { d, s }, v);
}

/// `tzcnt d, s` from `m`: `d` the trailing zero bits of `s`, no other
/// register, word or xmm register moved.
#[verifier::spinoff_prover]
proof fn lemma_xtzcnt(m: Xm, d: u8, s: u8, v: int)
    requires
        xregs_ok(m.r),
        d < 16,
        s < 16,
    ensures
        xstep(m, X64::Bits { i: Bits::Tzcnt { d, s } }, v) matches Some(p) && xregs_ok(p.r) && p.r == m.r.update(
            d as int,
            xtz_from(m.r[s as int] as u64, 0) as int,
        ) && p.stk == m.stk && p.xmm == m.xmm && p.pc == m.pc + 5,
{
    reveal(xbits);
    lemma_xstep_ok(m, X64::Bits { i: Bits::Tzcnt { d, s } }, v);
}

/// `shr d, imm` for a count of 1-63 from `m`: `d` shifted right, no other
/// register, word or xmm register moved.
#[verifier::spinoff_prover]
proof fn lemma_xshr(m: Xm, d: u8, imm: u8, v: int)
    requires
        xregs_ok(m.r),
        d < 16,
        0 < imm < 64,
    ensures
        xstep(m, X64::Bits { i: Bits::ShrImm8 { d, imm } }, v) matches Some(p) && xregs_ok(p.r) && p.r == m.r.update(
            d as int,
            (m.r[d as int] as u64 >> imm as u64) as int,
        ) && p.stk == m.stk && p.xmm == m.xmm && p.pc == m.pc + 4,
{
    reveal(xbits);
    lemma_xstep_ok(m, X64::Bits { i: Bits::ShrImm8 { d, imm } }, v);
    assert((imm % 64) as u64 == imm as u64);
}

/// `add d, s` from `m`: `d` the sum modulo 2^64, no other register, word
/// or xmm register moved.
#[verifier::spinoff_prover]
proof fn lemma_xaddrr(m: Xm, d: u8, s: u8, v: int)
    requires
        xregs_ok(m.r),
        d < 16,
        s < 16,
    ensures
        xstep(m, X64::Bits { i: Bits::AddRR { d, s } }, v) matches Some(p) && xregs_ok(p.r) && p.r == m.r.update(
            d as int,
            (m.r[d as int] + m.r[s as int]) % m64(),
        ) && p.stk == m.stk && p.xmm == m.xmm && p.pc == m.pc + 3,
{
    reveal(xbits);
    lemma_xstep_ok(m, X64::Bits { i: Bits::AddRR { d, s } }, v);
}

/// `and d, 7` from `m`: `d` its low three bits (its value modulo 8), no
/// other register, word or xmm register moved.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_xand7(m: Xm, d: u8, v: int)
    requires
        xregs_ok(m.r),
        d < 16,
    ensures
        xstep(m, X64::Bits { i: Bits::AndImm8 { d, imm: 7 } }, v) matches Some(p) && xregs_ok(p.r) && p.r
            == m.r.update(d as int, m.r[d as int] % 8) && p.stk == m.stk && p.xmm == m.xmm && p.pc == m.pc + 4,
{
    reveal(xbits);
    lemma_xstep_ok(m, X64::Bits { i: Bits::AndImm8 { d, imm: 7 } }, v);
    let a = m.r[d as int] as u64;
    assert(a & 7u64 == a % 8) by (bit_vector);
    assert(xsext8(7) == 7u64);
}

/// The epilogue's last four pops, from rsp four words below the entry's
/// and the frame's words: r13, r12, rbx and rbp as at entry, rsp the
/// entry's, rax, r14 and r15 and the memory as they were, 8 bytes on.
#[verifier::spinoff_prover]
proof fn lemma_xepi_b(m: Xm, e: Xm, v: int)
    requires
        xregs_ok(e.r),
        xregs_ok(m.r),
        m.r[4] == xsp(e.r[4], 4),
        (m.stk)(xsp(e.r[4], 4)) == e.r[13],
        (m.stk)(xsp(e.r[4], 3)) == e.r[12],
        (m.stk)(xsp(e.r[4], 2)) == e.r[3],
        (m.stk)(xsp(e.r[4], 1)) == e.r[5],
    ensures
        xsteps(m, xepi().subrange(4, 8), v) matches Some(c) && c.pc == m.pc + 8 && c.r[0] == m.r[0] && c.r[3] == e.r[3]
            && c.r[12] == e.r[12] && c.r[13] == e.r[13] && c.r[14] == m.r[14] && c.r[15] == m.r[15] && c.r[4] == e.r[4]
            && c.r[5] == e.r[5] && c.stk == m.stk,
{
    let sp = e.r[4];
    lemma_xsp_up(sp);
    let is = xepi().subrange(4, 8);
    assert(is.subrange(0, 4) =~= is);
    assert(is.subrange(4, 4) =~= Seq::<X64>::empty());
    assert(0 <= e.r[3] < m64() && 0 <= e.r[12] < m64() && 0 <= e.r[13] < m64() && 0 <= e.r[5] < m64());
    lemma_mod64(e.r[3]);
    lemma_mod64(e.r[5]);
    lemma_mod64(e.r[12]);
    lemma_mod64(e.r[13]);
    lemma_xsteps_drop(m, is, 0, v);
    lemma_xpop(m, 13, v);
    let m1 = xstep(m, X64::Pop { d: 13 }, v)->0;
    assert(m1.r[13] == e.r[13] && m1.r[4] == xsp(sp, 3));
    lemma_xsteps_drop(m1, is, 1, v);
    lemma_xpop(m1, 12, v);
    let m2 = xstep(m1, X64::Pop { d: 12 }, v)->0;
    assert(m2.r[12] == e.r[12] && m2.r[4] == xsp(sp, 2));
    lemma_xsteps_drop(m2, is, 2, v);
    lemma_xpop(m2, 3, v);
    let m3 = xstep(m2, X64::Pop { d: 3 }, v)->0;
    assert(m3.r[3] == e.r[3] && m3.r[4] == xsp(sp, 1));
    lemma_xsteps_drop(m3, is, 3, v);
    lemma_xpop(m3, 5, v);
    let m4 = xstep(m3, X64::Pop { d: 5 }, v)->0;
    assert(m4.r[5] == e.r[5] && m4.r[4] == sp);
}

/// The epilogue returns from any state: its move, `add` and pops step on,
/// and its `ret` stops.
proof fn lemma_xepi_ret(m: Xm, v: int)
    ensures
        xsteps(m, xepi(), v) is None,
{
    let is = xepi();
    assert(is.subrange(0, 9) =~= is);
    lemma_xsteps_drop(m, is, 0, v);
    let m1 = xstep(m, is[0], v)->0;
    lemma_xsteps_drop(m1, is, 1, v);
    let m2 = xstep(m1, is[1], v)->0;
    lemma_xsteps_drop(m2, is, 2, v);
    let m3 = xstep(m2, is[2], v)->0;
    lemma_xsteps_drop(m3, is, 3, v);
    let m4 = xstep(m3, is[3], v)->0;
    lemma_xsteps_drop(m4, is, 4, v);
    let m5 = xstep(m4, is[4], v)->0;
    lemma_xsteps_drop(m5, is, 5, v);
    let m6 = xstep(m5, is[5], v)->0;
    lemma_xsteps_drop(m6, is, 6, v);
    let m7 = xstep(m6, is[6], v)->0;
    lemma_xsteps_drop(m7, is, 7, v);
    let m8 = xstep(m7, is[7], v)->0;
    lemma_xsteps_drop(m8, is, 8, v);
}

/// Writing rbp keeps [`x64_regs`]: the map holds no register there.
proof fn lemma_x64_rbp(nx: Seq<int>, r: Seq<int>, z: int)
    requires
        x64_regs(nx, r),
        0 <= z < m64(),
    ensures
        x64_regs(nx, r.update(5, z)),
{
    let s = r.update(5, z);
    lemma_x64_regs(nx, r);
    assert forall|p: int| 0 <= p < 16 implies 0 <= #[trigger] s[p] < m64() by {
        assert(0 <= r[p] < m64());
    }
    assert forall|v: int| 0 <= v < nregs(File::Lin) implies v < nx.len() && match #[trigger] x64_map()(v) {
        Loc::Reg(p) => 0 <= p < s.len() && s[p] == nx[v],
        Loc::Spill(k) => 0 <= k < Seq::<int>::empty().len() && Seq::<int>::empty()[k] == nx[v],
    } by {
        lemma_x64_at(nx, r, v);
    }
}

/// Writing rsp keeps [`x64_regs`]: the map holds no register there.
proof fn lemma_x64_sp(nx: Seq<int>, r: Seq<int>, z: int)
    requires
        x64_regs(nx, r),
        0 <= z < m64(),
    ensures
        x64_regs(nx, r.update(4, z)),
{
    let s = r.update(4, z);
    lemma_x64_regs(nx, r);
    assert forall|p: int| 0 <= p < 16 implies 0 <= #[trigger] s[p] < m64() by {
        assert(0 <= r[p] < m64());
    }
    assert forall|v: int| 0 <= v < nregs(File::Lin) implies v < nx.len() && match #[trigger] x64_map()(v) {
        Loc::Reg(p) => 0 <= p < s.len() && s[p] == nx[v],
        Loc::Spill(k) => 0 <= k < Seq::<int>::empty().len() && Seq::<int>::empty()[k] == nx[v],
    } by {
        lemma_x64_at(nx, r, v);
    }
}

/// The landing pad: the prologue, which moves no register of the file
/// when the words it loads into rax and r10 hold x6 and x7 already.
#[verifier::spinoff_prover]
proof fn lemma_x64_entry(n: Mach, m: Xm, v: int, rel: u32, at: spec_fn(int) -> int, live: bool)
    requires
        xpre(n, m, Op::Entry, rel, at, live),
    ensures
        xpost(n, m, Op::Entry, v, rel, at, live),
{
    reveal(nstep_bt);
    lemma_x64_regs(n.x, m.r);
    lemma_xpro(m, v);
    lemma_xsp(m.r[4]);
    lemma_x64_sp(n.x, m.r, xsp(m.r[4], 9));
    assert(nstep(n, Op::Entry, v) == Some(Mach { pc: n.pc + 1, ..n }));
    if xstk_args(n.x, m) {
        let b = xsteps(m, xpro(), v)->0;
        lemma_mod64(n.x[6]);
        lemma_mod64(n.x[7]);
        assert(b.r =~= m.r.update(4, xsp(m.r[4], 9)));
    }
}

/// The return: the epilogue, which returns as the operation does.
#[verifier::spinoff_prover]
proof fn lemma_x64_ret(n: Mach, m: Xm, v: int, rel: u32, at: spec_fn(int) -> int, live: bool)
    requires
        xpre(n, m, Op::Ret, rel, at, live),
    ensures
        xpost(n, m, Op::Ret, v, rel, at, live),
{
    lemma_xepi_ret(m, v);
}

/// `BrPos`: `test` of the position and `jcc`.
#[verifier::spinoff_prover]
proof fn lemma_x64_brpos(n: Mach, m: Xm, nz: bool, imm: u32, v: int, rel: u32, at: spec_fn(int) -> int, live: bool)
    requires
        xpre(n, m, Op::BrPos { nz, imm }, rel, at, live),
    ensures
        xpost(n, m, Op::BrPos { nz, imm }, v, rel, at, live),
{
    reveal(nstep_bt);
    lemma_x64_regs(n.x, m.r);
    lemma_xp(2);
    let (i, j) = (X64::TestR { a: 2 }, X64::Jcc { cc: xccz(nz), rel });
    lemma_xsteps2(m, i, j, v);
    assert(x64s(Op::BrPos { nz, imm }, rel) == seq![i, j]);
    assert(m.r[2] == n.x[2]);
}

/// `BrW`: `test` of a register's low 32 bits and `jcc`.
#[verifier::spinoff_prover]
proof fn lemma_x64_brw(n: Mach, m: Xm, r: u32, nz: bool, imm: u32, v: int, rel: u32, at: spec_fn(int) -> int, live: bool)
    requires
        xpre(n, m, Op::BrW { r, nz, imm }, rel, at, live),
    ensures
        xpost(n, m, Op::BrW { r, nz, imm }, v, rel, at, live),
{
    reveal(nstep_bt);
    lemma_x64_regs(n.x, m.r);
    lemma_x64_at(n.x, m.r, r as int);
    let (i, j) = (X64::TestRW { a: xp(r as int) }, X64::Jcc { cc: xccz(nz), rel });
    lemma_xsteps2(m, i, j, v);
    assert(x64s(Op::BrW { r, nz, imm }, rel) == seq![i, j]);
}

/// `BrX`: `test` of a register, all 64 bits, and `jcc`.
#[verifier::spinoff_prover]
proof fn lemma_x64_brx(n: Mach, m: Xm, r: u32, nz: bool, imm: u32, v: int, rel: u32, at: spec_fn(int) -> int, live: bool)
    requires
        xpre(n, m, Op::BrX { r, nz, imm }, rel, at, live),
    ensures
        xpost(n, m, Op::BrX { r, nz, imm }, v, rel, at, live),
{
    reveal(nstep_bt);
    lemma_x64_regs(n.x, m.r);
    lemma_x64_at(n.x, m.r, r as int);
    let (i, j) = (X64::TestR { a: xp(r as int) }, X64::Jcc { cc: xccz(nz), rel });
    lemma_xsteps2(m, i, j, v);
    assert(x64s(Op::BrX { r, nz, imm }, rel) == seq![i, j]);
}

/// `CmpPosLen`: `cmp` of the position with the length.
#[verifier::spinoff_prover]
proof fn lemma_x64_cmp_poslen(n: Mach, m: Xm, v: int, rel: u32, at: spec_fn(int) -> int, live: bool)
    requires
        xpre(n, m, Op::CmpPosLen, rel, at, live),
    ensures
        xpost(n, m, Op::CmpPosLen, v, rel, at, live),
{
    lemma_x64_regs(n.x, m.r);
    lemma_xp(2);
    lemma_xp(1);
    lemma_xsteps1(m, X64::CmpRR { a: 2, b: 6 }, v);
    assert(m.r[2] == n.x[2] && m.r[6] == n.x[1]);
    lemma_zero_mod(m.r[2], m.r[6], m64());
}

/// `CmpWImm`: `cmp` of a register's low 32 bits with a 32-bit immediate.
#[verifier::spinoff_prover]
proof fn lemma_x64_cmp_wimm(n: Mach, m: Xm, r: u32, imm: u32, v: int, rel: u32, at: spec_fn(int) -> int, live: bool)
    requires
        xpre(n, m, Op::CmpWImm { n: r, imm }, rel, at, live),
    ensures
        xpost(n, m, Op::CmpWImm { n: r, imm }, v, rel, at, live),
{
    lemma_x64_regs(n.x, m.r);
    lemma_x64_at(n.x, m.r, r as int);
    lemma_xsteps1(m, X64::CmpImm32W { a: xp(r as int), imm }, v);
    lemma_zero_mod(w32(n.x[r as int]), imm as int, m32());
}

/// `CmpTemps`: `cmp` of the scratch registers' low 32 bits.
#[verifier::spinoff_prover]
proof fn lemma_x64_cmp_temps(n: Mach, m: Xm, v: int, rel: u32, at: spec_fn(int) -> int, live: bool)
    requires
        xpre(n, m, Op::CmpTemps, rel, at, live),
    ensures
        xpost(n, m, Op::CmpTemps, v, rel, at, live),
{
    lemma_x64_regs(n.x, m.r);
    lemma_xp(10);
    lemma_xp(11);
    lemma_xsteps1(m, X64::CmpRRW { a: 12, b: 13 }, v);
    assert(m.r[12] == n.x[10] && m.r[13] == n.x[11]);
    lemma_zero_mod(w32(m.r[12]), w32(m.r[13]), m32());
}

/// `CmpLeft16`: `cmp` of the units left with 16.
#[verifier::spinoff_prover]
proof fn lemma_x64_cmp_left16(n: Mach, m: Xm, v: int, rel: u32, at: spec_fn(int) -> int, live: bool)
    requires
        xpre(n, m, Op::CmpLeft16, rel, at, live),
    ensures
        xpost(n, m, Op::CmpLeft16, v, rel, at, live),
{
    lemma_x64_regs(n.x, m.r);
    lemma_xp(10);
    lemma_xsteps1(m, X64::CmpImm8 { a: 12, imm: 16 }, v);
    assert(m.r[12] == n.x[10]);
    assert(sx8(16) % m64() == 16);
    lemma_zero_mod(m.r[12], 16, m64());
}

/// `CmpEndNone`: `cmp` of the last match's end with -1, all ones.
#[verifier::spinoff_prover]
proof fn lemma_x64_cmp_none(n: Mach, m: Xm, v: int, rel: u32, at: spec_fn(int) -> int, live: bool)
    requires
        xpre(n, m, Op::CmpEndNone, rel, at, live),
    ensures
        xpost(n, m, Op::CmpEndNone, v, rel, at, live),
{
    lemma_x64_regs(n.x, m.r);
    lemma_xp(6);
    lemma_xsteps1(m, X64::CmpImm8 { a: 0, imm: 0xFF }, v);
    assert(m.r[0] == n.x[6]);
    assert(sx8(0xFF) % m64() == m64() - 1);
    lemma_zero_mod(m.r[0], m64() - 1, m64());
}

/// The loads: `movzx` of the byte the transport supplies.
#[verifier::spinoff_prover]
proof fn lemma_x64_load(n: Mach, m: Xm, o: Op, v: int, rel: u32, at: spec_fn(int) -> int, live: bool)
    requires
        xpre(n, m, o, rel, at, live),
        o is LoadUnit || o is LoadTable,
    ensures
        xpost(n, m, o, v, rel, at, live),
{
    lemma_x64_ops_regs(o);
    let i = x64s(o, rel)[0];
    lemma_xsteps1(m, i, v);
    assert(x64s(o, rel) =~= seq![i]);
    match o {
        Op::LoadUnit { t, .. } => {
            lemma_xp(t as int);
            lemma_x64_write(n.x, m.r, t as int, v % 256);
        },
        Op::LoadTable { t, .. } => {
            lemma_xp(t as int);
            lemma_x64_write(n.x, m.r, t as int, v % 256);
        },
        _ => {},
    }
}

/// The moves: `mov` between registers and of a 32-bit immediate.
#[verifier::spinoff_prover]
proof fn lemma_x64_mov(n: Mach, m: Xm, o: Op, v: int, rel: u32, at: spec_fn(int) -> int, live: bool)
    requires
        xpre(n, m, o, rel, at, live),
        o is SetW || o is SetTries || o is Answer || o is MarkEnd || o is MarkTry || o is BackToTry,
    ensures
        xpost(n, m, o, v, rel, at, live),
{
    lemma_x64_ops_regs(o);
    lemma_x64_regs(n.x, m.r);
    let i = x64s(o, rel)[0];
    lemma_xsteps1(m, i, v);
    assert(x64s(o, rel) =~= seq![i]);
    match o {
        Op::SetW { t, imm } => {
            lemma_xp(t as int);
            lemma_x64_write(n.x, m.r, t as int, imm as int);
        },
        Op::SetTries { imm } => {
            lemma_xp(13);
            lemma_x64_write(n.x, m.r, 13, imm as int);
        },
        Op::Answer => {
            lemma_xp(0);
            lemma_xp(6);
            lemma_x64_write(n.x, m.r, 0, n.x[6]);
        },
        Op::MarkEnd => {
            lemma_xp(6);
            lemma_xp(2);
            lemma_x64_write(n.x, m.r, 6, n.x[2]);
        },
        Op::MarkTry => {
            lemma_xp(12);
            lemma_xp(2);
            lemma_x64_write(n.x, m.r, 12, n.x[2]);
        },
        _ => {
            lemma_xp(2);
            lemma_xp(12);
            lemma_x64_write(n.x, m.r, 2, n.x[12]);
        },
    }
}

/// `IncPos` and `AddPos16`: `add` of an immediate to the position.
#[verifier::spinoff_prover]
proof fn lemma_x64_addpos(n: Mach, m: Xm, o: Op, k: u8, v: int, rel: u32, at: spec_fn(int) -> int, live: bool)
    requires
        xpre(n, m, o, rel, at, live),
        (o is IncPos && k == 1) || (o is AddPos16 && k == 16),
    ensures
        xpost(n, m, o, v, rel, at, live),
{
    lemma_x64_at(n.x, m.r, 2);
    let i = X64::AddImm8 { d: 2, imm: k };
    lemma_xsteps1(m, i, v);
    let z = (n.x[2] + k) % m64();
    // One operation at a time: the disjunction costs the prover more.
    if o is IncPos {
        assert(o == Op::IncPos);
        assert(x64s(o, rel) == seq![i]);
        assert(nstep(n, o, v) == Some(Mach { x: n.x.update(2, z), pc: n.pc + 1, ..n }));
    } else {
        assert(o == Op::AddPos16);
        assert(x64s(o, rel) == seq![i]);
        assert(nstep(n, o, v) == Some(Mach { x: n.x.update(2, z), pc: n.pc + 1, ..n }));
    }
    assert(sx8(k) % m64() == k);
    lemma_x64_write(n.x, m.r, 2, z);
    let b = xstep(m, i, v)->0;
    assert(b.r == m.r.update(2, z));
    assert(b.r[4] == m.r[4] && b.r[5] == m.r[5] && b.stk == m.stk);
    assert(!(o is Entry));
}

/// `DecTries`: `sub` of 1 from the tries left's low 32 bits.
#[verifier::spinoff_prover]
proof fn lemma_x64_dectries(n: Mach, m: Xm, v: int, rel: u32, at: spec_fn(int) -> int, live: bool)
    requires
        xpre(n, m, Op::DecTries, rel, at, live),
    ensures
        xpost(n, m, Op::DecTries, v, rel, at, live),
{
    lemma_x64_at(n.x, m.r, 13);
    let i = X64::SubImm8W { d: 15, imm: 1 };
    lemma_xsteps1(m, i, v);
    assert(sx8(1) % m32() == 1);
    let z = (w32(n.x[13]) - 1) % m32();
    lemma_x64_write(n.x, m.r, 13, z);
    assert(nstep(n, Op::DecTries, v) == Some(Mach { x: n.x.update(13, z), pc: n.pc + 1, ..n }));
    assert(xstep(m, i, v)->0.r == m.r.update(15, z));
}

/// `PrevPos`: a `mov` of the position, then a `sub` of 1.
#[verifier::spinoff_prover]
proof fn lemma_x64_prevpos(n: Mach, m: Xm, t: u32, v: int, rel: u32, at: spec_fn(int) -> int, live: bool)
    requires
        xpre(n, m, Op::PrevPos { t }, rel, at, live),
    ensures
        xpost(n, m, Op::PrevPos { t }, v, rel, at, live),
{
    lemma_x64_regs(n.x, m.r);
    lemma_xp(2);
    lemma_xp(t as int);
    let d = xp(t as int);
    let (i, j) = (X64::MovRR { d, s: 2 }, X64::SubImm8 { d, imm: 1 });
    lemma_xsteps2(m, i, j, v);
    assert(x64s(Op::PrevPos { t }, rel) == seq![i, j]);
    assert(m.r[2] == n.x[2]);
    assert(sx8(1) % m64() == 1);
    let r1 = m.r.update(d as int, n.x[2]);
    lemma_x64_write(n.x, m.r, t as int, n.x[2]);
    lemma_x64_write(n.x.update(t as int, n.x[2]), r1, t as int, (n.x[2] - 1) % m64());
    assert(n.x.update(t as int, n.x[2]).update(t as int, (n.x[2] - 1) % m64()) =~= n.x.update(
        t as int,
        (n.x[2] - 1) % m64(),
    ));
    assert(r1.update(d as int, (n.x[2] - 1) % m64()) =~= m.r.update(d as int, (n.x[2] - 1) % m64()));
}

/// `UnitsLeft`: a `mov` of the length, then a `sub` of the position.
#[verifier::spinoff_prover]
proof fn lemma_x64_left(n: Mach, m: Xm, v: int, rel: u32, at: spec_fn(int) -> int, live: bool)
    requires
        xpre(n, m, Op::UnitsLeft, rel, at, live),
    ensures
        xpost(n, m, Op::UnitsLeft, v, rel, at, live),
{
    lemma_x64_regs(n.x, m.r);
    lemma_xp(1);
    lemma_xp(2);
    lemma_xp(10);
    let (i, j) = (X64::MovRR { d: 12, s: 6 }, X64::SubRR { d: 12, s: 2 });
    lemma_xsteps2(m, i, j, v);
    assert(x64s(Op::UnitsLeft, rel) == seq![i, j]);
    assert(m.r[2] == n.x[2] && m.r[6] == n.x[1]);
    let r1 = m.r.update(12, n.x[1]);
    lemma_x64_write(n.x, m.r, 10, n.x[1]);
    lemma_x64_write(n.x.update(10, n.x[1]), r1, 10, (n.x[1] - n.x[2]) % m64());
    assert(n.x.update(10, n.x[1]).update(10, (n.x[1] - n.x[2]) % m64()) =~= n.x.update(
        10,
        (n.x[1] - n.x[2]) % m64(),
    ));
    assert(r1.update(12, (n.x[1] - n.x[2]) % m64()) =~= m.r.update(12, (n.x[1] - n.x[2]) % m64()));
}

/// x86-64's lowering refines the neutral meaning through its map, one
/// operation at a time: from an x86-64 state whose registers hold the
/// linear file's through [`x64_map`] (`regs::regs_rel`), the flags related
/// while live, the operation's instructions run in turn stop exactly when
/// [`nstep`] does, and otherwise reach a state related to `nstep`'s at the
/// byte the placement gives its pc ([`xpost`]).
pub(crate) proof fn lemma_x64_step(n: Mach, m: Xm, o: Op, v: int, rel: u32, at: spec_fn(int) -> int, live: bool)
    requires
        xpre(n, m, o, rel, at, live),
    ensures
        xpost(n, m, o, v, rel, at, live),
{
    match o {
        Op::BrPos { nz, imm } => lemma_x64_brpos(n, m, nz, imm, v, rel, at, live),
        Op::BrW { r, nz, imm } => lemma_x64_brw(n, m, r, nz, imm, v, rel, at, live),
        Op::BrX { r, nz, imm } => lemma_x64_brx(n, m, r, nz, imm, v, rel, at, live),
        Op::CmpPosLen => lemma_x64_cmp_poslen(n, m, v, rel, at, live),
        Op::CmpWImm { n: r, imm } => lemma_x64_cmp_wimm(n, m, r, imm, v, rel, at, live),
        Op::CmpTemps => lemma_x64_cmp_temps(n, m, v, rel, at, live),
        Op::CmpLeft16 => lemma_x64_cmp_left16(n, m, v, rel, at, live),
        Op::CmpEndNone => lemma_x64_cmp_none(n, m, v, rel, at, live),
        Op::PrevPos { t } => lemma_x64_prevpos(n, m, t, v, rel, at, live),
        Op::UnitsLeft => lemma_x64_left(n, m, v, rel, at, live),
        Op::IncPos => lemma_x64_addpos(n, m, o, 1, v, rel, at, live),
        Op::AddPos16 => lemma_x64_addpos(n, m, o, 16, v, rel, at, live),
        Op::DecTries => lemma_x64_dectries(n, m, v, rel, at, live),
        Op::Entry => lemma_x64_entry(n, m, v, rel, at, live),
        Op::Ret => lemma_x64_ret(n, m, v, rel, at, live),
        _ => if o is Jump || o is Br {
            lemma_x64_ctl(n, m, o, v, rel, at, live);
        } else if o is LoadUnit || o is LoadTable {
            lemma_x64_load(n, m, o, v, rel, at, live);
        } else {
            lemma_x64_mov(n, m, o, v, rel, at, live);
        },
    }
}

/// A load's address in neutral terms: a subject unit's is the subject's
/// base (x0) plus `m`, a table entry's the table's base (`b`) plus `t`,
/// each wrapping at 2^64; `op::lin::nloaded` reads the byte there as
/// `mem.subj[x[m]]` or the table's `[x[t]]`.
pub(crate) proof fn lemma_x64_load_addr(n: Mach, m: Xm, o: Op, rel: u32)
    requires
        x64_regs(n.x, m.r),
        in_file(o, File::Lin),
        o is LoadUnit || o is LoadTable,
    ensures
        o matches Op::LoadUnit { m: r, .. } ==> xaddr(m, x64s(o, rel)[0]) == (n.x[0] + n.x[r as int]) % m64(),
        o matches Op::LoadTable { t, b } ==> xaddr(m, x64s(o, rel)[0]) == (n.x[b as int] + n.x[t as int]) % m64(),
{
    match o {
        Op::LoadUnit { m: r, .. } => {
            lemma_x64_at(n.x, m.r, 0);
            lemma_x64_at(n.x, m.r, r as int);
        },
        Op::LoadTable { t, b } => {
            lemma_x64_at(n.x, m.r, b as int);
            lemma_x64_at(n.x, m.r, t as int);
        },
        _ => {},
    }
}

/// A vector load's address in neutral terms: `VLoad`'s 16 units start at
/// the subject's base (x0) plus the position (x2), `VConst`'s row at the
/// word table's base (x7) plus `16 * imm`, each wrapping at 2^64;
/// `op::lin::nvregs` reads the 16 bytes there, and [`xloaded`] supplies
/// them to the `movdqu`.
pub(crate) proof fn lemma_x64_vload_addr(n: Mach, m: Xm, o: Op, rel: u32)
    requires
        x64_regs(n.x, m.r),
        xvec_op(o),
        o is VLoad || o is VConst,
    ensures
        o is VLoad ==> xaddr(m, x64s(o, rel)[0]) == (n.x[0] + n.x[2]) % m64(),
        o matches Op::VConst { imm, .. } ==> xaddr(m, x64s(o, rel)[0]) == (n.x[7] + 16 * imm) % m64(),
{
    lemma_xvops_wf(o);
    reveal(xvops);
    lemma_x64_regs(n.x, m.r);
    if let Op::VConst { imm, .. } = o {
        assert(srel((16 * imm) as u32) == 16 * imm);
    }
}

// ---------------------------------------------------------------------
// The placement: each operation at the bytes of the operations before it.

/// The first byte of operation `q` of `os`: the bytes of the operations
/// before it.
pub(crate) open spec fn xpos(os: Seq<Op>, q: int) -> int
    decreases q,
{
    if q <= 0 {
        0
    } else {
        xpos(os, q - 1) + xslen(os[q - 1])
    }
}

/// A distance in bytes as a rel32 field, two's complement.
pub(crate) open spec fn rel32(d: int) -> u32 {
    if d >= 0 {
        d as u32
    } else {
        (d + m32()) as u32
    }
}

/// The rel32 field of operation `q` of `os` placed by [`xpos`]: the bytes
/// from the end of its lowering to its target operation's first byte; 0
/// for an operation that does not branch.
pub(crate) open spec fn xrel(os: Seq<Op>, q: int) -> u32 {
    if nbranch(os[q]) {
        rel32(xpos(os, ntarget(q, os[q])) - xpos(os, q + 1))
    } else {
        0
    }
}

/// A distance fits a rel32 field.
pub(crate) open spec fn rfits(d: int) -> bool {
    -0x8000_0000 <= d < 0x8000_0000
}

/// The rel32 field reads back as the distance it was made from.
proof fn lemma_rel32(d: int)
    requires
        rfits(d),
    ensures
        srel(rel32(d)) == d,
{
}

/// Placed by [`xpos`], operation `q`'s lowering with its rel32 field
/// [`xrel`] meets the refinement's placement premises ([`xpre`]): it
/// starts at its operation's byte, the next operation starts past it, and
/// a branch whose distance fits lands on its target operation's first
/// byte.
pub(crate) proof fn lemma_x64_place(os: Seq<Op>, q: int)
    requires
        0 <= q < os.len(),
        nbranch(os[q]) ==> rfits(xpos(os, ntarget(q, os[q])) - xpos(os, q + 1)),
    ensures
        xpos(os, q + 1) == xpos(os, q) + xslen(os[q]),
        nbranch(os[q]) ==> xpos(os, ntarget(q, os[q])) == xpos(os, q) + xslen(os[q]) + srel(xrel(os, q)),
{
    if nbranch(os[q]) {
        lemma_rel32(xpos(os, ntarget(q, os[q])) - xpos(os, q + 1));
    }
}

/// Operation `q` of `os`, placed by [`xpos`], refines its meaning: from an
/// x86-64 state at its first byte related to the neutral state at `q`,
/// its lowering reaches a state related to [`nstep`]'s at the first byte
/// of the operation `nstep` goes to.
pub(crate) proof fn lemma_x64_placed_op(os: Seq<Op>, n: Mach, m: Xm, v: int, live: bool)
    requires
        0 <= n.pc < os.len(),
        nbranch(os[n.pc]) ==> rfits(xpos(os, ntarget(n.pc, os[n.pc])) - xpos(os, n.pc + 1)),
        x64_op(os[n.pc]),
        in_file(os[n.pc], File::Lin),
        x64_regs(n.x, m.r),
        live ==> xflags(n, m),
        os[n.pc] is Br ==> live,
        m.pc == xpos(os, n.pc),
    ensures
        xpost(n, m, os[n.pc], v, xrel(os, n.pc), |q: int| xpos(os, q), live),
{
    lemma_x64_place(os, n.pc);
    let at = |q: int| xpos(os, q);
    assert(xpre(n, m, os[n.pc], xrel(os, n.pc), at, live));
    lemma_x64_step(n, m, os[n.pc], v, xrel(os, n.pc), at, live);
}

// ---------------------------------------------------------------------
// The placed code and its run: the machine fetches the instruction whose
// first byte is at its pc.

/// The operations the placed code is proved for: each of the lowered
/// subset ([`x64_low`]) and of the linear file, the landing pad at none but
/// the first, each branch to an operation after it or to the end (so the
/// prologue runs once), and the code under 2^31 bytes, so every branch's
/// distance fits a rel32 field ([`lemma_x64_fits`]).
pub(crate) open spec fn x64_code(os: Seq<Op>) -> bool {
    &&& forall|q: int| 0 <= q < os.len() ==> x64_low(#[trigger] os[q]) && in_file(os[q], File::Lin)
    &&& forall|q: int| 1 <= q < os.len() ==> !(#[trigger] os[q] is Entry)
    &&& forall|q: int| 0 <= q < os.len() && nbranch(#[trigger] os[q]) ==> 1 <= ntarget(q, os[q]) <= os.len()
    &&& xpos(os, os.len() as int) < 0x8000_0000
}

/// What the placement computed (`xemit::emit_x64_ops`) needs of either
/// file's operations: each one [`x64s`] lowers, each branch to an
/// operation after the first or to the end, and the code under 2^31
/// bytes. [`x64_code`] and the backtracking `xbt::x64_code_bt` give it.
pub(crate) open spec fn xplace_ok(os: Seq<Op>) -> bool {
    &&& xplaced(os)
    &&& forall|q: int| 0 <= q < os.len() && nbranch(#[trigger] os[q]) ==> 1 <= ntarget(q, os[q]) <= os.len()
    &&& xpos(os, os.len() as int) < 0x8000_0000
}

/// [`x64_code`] gives [`xplace_ok`].
pub(crate) proof fn lemma_x64_code_place_ok(os: Seq<Op>)
    requires
        x64_code(os),
    ensures
        xplace_ok(os),
{
    assert forall|q: int| 0 <= q < os.len() implies xlowers(#[trigger] os[q]) by {
        assert(x64_low(os[q]));
    }
}

/// No operation of `os` is a slot operation: the scalar code
/// [`lemma_x64_run`] and [`lemma_x64_abi`] are proved for, over `op::nrun`,
/// which has no slot arrays to store into.
pub(crate) open spec fn x64_scalar(os: Seq<Op>) -> bool {
    forall|q: int| 0 <= q < os.len() ==> x64_op(#[trigger] os[q])
}

/// Operation `q` of `os` lowered, with its placed rel32 field.
pub(crate) open spec fn xop(os: Seq<Op>, q: int) -> Seq<X64> {
    x64s(os[q], xrel(os, q))
}

/// `is` by byte: `Some(i)` at the first byte of each instruction `i`,
/// `None` at its others.
pub(crate) open spec fn xslots(is: Seq<X64>) -> Seq<Option<X64>>
    decreases is.len(),
{
    if is.len() == 0 {
        Seq::empty()
    } else {
        seq![Some(is[0])] + Seq::new((xlen(is[0]) - 1) as nat, |j: int| None::<X64>) + xslots(
            is.subrange(1, is.len() as int),
        )
    }
}

/// The bytes of `is`: each instruction's encoding in turn.
pub(crate) open spec fn xencs(is: Seq<X64>) -> Seq<u8>
    decreases is.len(),
{
    if is.len() == 0 {
        Seq::empty()
    } else {
        enc(is[0]) + xencs(is.subrange(1, is.len() as int))
    }
}

/// The first `q` operations of `os` placed, by byte.
pub(crate) open spec fn xcode_to(os: Seq<Op>, q: int) -> Seq<Option<X64>>
    decreases q,
{
    if q <= 0 {
        Seq::empty()
    } else {
        xcode_to(os, q - 1) + xslots(xop(os, q - 1))
    }
}

/// The bytes of the first `q` operations of `os`.
pub(crate) open spec fn xbytes_to(os: Seq<Op>, q: int) -> Seq<u8>
    decreases q,
{
    if q <= 0 {
        Seq::empty()
    } else {
        xbytes_to(os, q - 1) + xencs(xop(os, q - 1))
    }
}

/// The placed code of `os`, by byte.
pub(crate) open spec fn xcode(os: Seq<Op>) -> Seq<Option<X64>> {
    xcode_to(os, os.len() as int)
}

/// The bytes of `os`'s placed code.
pub(crate) open spec fn xbytes(os: Seq<Op>) -> Seq<u8> {
    xbytes_to(os, os.len() as int)
}

/// `k` instructions of `code` run from `m` (the trusted model's run,
/// with [`xstep`]): each fetched at the pc's byte, the `j`-th reading
/// `vs[j]`; `None` once one returns or the pc is at no instruction's
/// first byte. The fetch is the model's: the instruction at a byte is the
/// one whose encoding starts there ([`lemma_x64_fetch_bytes`]).
pub(crate) open spec fn xrun(code: Seq<Option<X64>>, m: Xm, vs: Seq<int>, k: nat) -> Option<Xm>
    decreases k,
{
    if k == 0 {
        Some(m)
    } else {
        match xrun(code, m, vs, (k - 1) as nat) {
            None => None,
            Some(p) => if 0 <= p.pc < code.len() && code[p.pc] is Some {
                xstep(p, code[p.pc]->0, vs[(k - 1) as int])
            } else {
                None
            },
        }
    }
}

/// The values the instructions of the first `k` operations of [`nrun`]
/// read: each operation's instructions all read its value.
pub(crate) open spec fn xvs(os: Seq<Op>, m: Mach, vs: Seq<int>, k: nat) -> Seq<int>
    decreases k,
{
    if k == 0 {
        Seq::empty()
    } else {
        match nrun(os, m, vs, (k - 1) as nat) {
            Some(p) => if 0 <= p.pc < os.len() {
                xvs(os, m, vs, (k - 1) as nat) + vrep(vs[(k - 1) as int], xop(os, p.pc).len() as int)
            } else {
                xvs(os, m, vs, (k - 1) as nat)
            },
            None => xvs(os, m, vs, (k - 1) as nat),
        }
    }
}

/// Every form takes a byte at least.
proof fn lemma_xlen_pos(i: X64)
    ensures
        xlen(i) >= 1,
{
}

/// An operation's lowering by byte and its bytes: as long as its
/// [`xslen`], its first instruction at its first byte, a second right
/// after it, and each instruction's encoding at its byte.
proof fn lemma_xslots(o: Op, rel: u32)
    requires
        xlowers(o),
    ensures
        ({
            let is = x64s(o, rel);
            &&& xslots(is).len() == xslen(o)
            &&& xencs(is).len() == xslen(o)
            &&& xslots(is)[0] == Some(is[0])
            &&& forall|j: int| 0 < j < xlen(is[0]) ==> xslots(is)[j] is None
            &&& xencs(is).subrange(0, xlen(is[0])) == enc(is[0])
            &&& is.len() == 1 ==> xlen(is[0]) == xslen(o)
            &&& is.len() == 2 ==> {
                &&& xlen(is[0]) + xlen(is[1]) == xslen(o)
                &&& xslots(is)[xlen(is[0])] == Some(is[1])
                &&& xencs(is).subrange(xlen(is[0]), xslen(o)) == enc(is[1])
            }
        }),
{
    let is = x64s(o, rel);
    lemma_x64s_len(o, rel);
    lemma_xslots_len(is);
    reveal_with_fuel(xslots, 3);
    reveal_with_fuel(xencs, 3);
    reveal_with_fuel(xlens, 3);
    lemma_enc_len(is[0]);
    lemma_xlen_pos(is[0]);
    let rest = is.subrange(1, is.len() as int);
    lemma_xslots_len(rest);
    if is.len() == 1 {
        assert(rest =~= Seq::<X64>::empty());
    } else if is.len() == 2 {
        assert(rest =~= seq![is[1]]);
        assert(rest.subrange(1, 1) =~= Seq::<X64>::empty());
        lemma_enc_len(is[1]);
        lemma_xlen_pos(is[1]);
        assert(xencs(is).subrange(xlen(is[0]), xslen(o)) =~= enc(is[1]));
    }
    assert(xencs(is).subrange(0, xlen(is[0])) =~= enc(is[0]));
}

/// [`xpos`] grows with the operation.
proof fn lemma_xpos_mono(os: Seq<Op>, a: int, b: int)
    requires
        0 <= a <= b <= os.len(),
    ensures
        0 <= xpos(os, a) <= xpos(os, b),
    decreases b - a,
{
    if a < b {
        lemma_xpos_mono(os, a, b - 1);
        assert(xpos(os, b) == xpos(os, b - 1) + xslen(os[b - 1]));
    } else {
        lemma_xpos_nonneg(os, a);
    }
}

/// [`xpos`] is never negative.
proof fn lemma_xpos_nonneg(os: Seq<Op>, a: int)
    requires
        0 <= a <= os.len(),
    ensures
        xpos(os, a) >= 0,
    decreases a,
{
    if a > 0 {
        lemma_xpos_nonneg(os, a - 1);
    }
}

/// Every branch of code under 2^31 bytes to an operation or the end of
/// the code fits a rel32 field.
pub(crate) proof fn lemma_x64_fits(os: Seq<Op>, q: int)
    requires
        0 <= q < os.len(),
        nbranch(os[q]) ==> 0 <= ntarget(q, os[q]) <= os.len(),
        xpos(os, os.len() as int) < 0x8000_0000,
    ensures
        nbranch(os[q]) ==> rfits(xpos(os, ntarget(q, os[q])) - xpos(os, q + 1)),
{
    if nbranch(os[q]) {
        lemma_xpos_mono(os, ntarget(q, os[q]), os.len() as int);
        lemma_xpos_mono(os, q + 1, os.len() as int);
        lemma_xpos_nonneg(os, ntarget(q, os[q]));
        lemma_xpos_nonneg(os, q + 1);
    }
}

/// No operation's lowering takes more than 58 bytes.
proof fn lemma_xslen_le(o: Op)
    ensures
        0 <= xslen(o) <= 58,
{
}

/// The first `q` operations placed take at most 58 bytes apiece.
proof fn lemma_xpos_le(os: Seq<Op>, q: int)
    requires
        0 <= q <= os.len(),
    ensures
        xpos(os, q) <= 58 * q,
    decreases q,
{
    if q > 0 {
        lemma_xpos_le(os, q - 1);
        lemma_xslen_le(os[q - 1]);
    }
}

/// [`x64_code`] of operations whose aarch64 placement is at most `n`
/// words, `n` within the emitters' bound (`emit::EMIT_MAX`, 0x7C00): its
/// size clause holds (an operation is a word at least and 58 bytes at
/// most, so the code is under 2^31 bytes), and the rest is what the
/// emitters' operations must be shown to meet: each of [`x64_low`] and the
/// linear file, the landing pad first and nowhere else, and each branch
/// to an operation after the first or to the end.
pub(crate) proof fn lemma_x64_code_of(os: Seq<Op>, n: int)
    requires
        forall|q: int| 0 <= q < os.len() ==> x64_low(#[trigger] os[q]),
        file_code(os, File::Lin),
        forall|q: int| 1 <= q < os.len() ==> !(#[trigger] os[q] is Entry),
        forall|q: int| 0 <= q < os.len() && nbranch(#[trigger] os[q]) ==> 1 <= ntarget(q, os[q]) <= os.len(),
        a64_placed(os).len() <= n <= 0x7C00,
    ensures
        x64_code(os),
{
    lemma_placed_len(os);
    lemma_pos(os, 0);
    lemma_pos_mono(os, 0, os.len() as int);
    lemma_xpos_le(os, os.len() as int);
    assert forall|q: int| 0 <= q < os.len() implies x64_low(#[trigger] os[q]) && in_file(os[q], File::Lin) by {
        assert(x64_low(os[q]));
    }
}

/// An operation of a kind x86-64 lowers, of the linear file, whose first
/// word is well formed, or a branch, is of the lowered subset: `check::wf`
/// gives the vector and slot operands [`x64_low`] asks for.
proof fn lemma_xkind_low(o: Op)
    requires
        xkind(o),
        in_file(o, File::Lin),
        nbranch(o) || wf(super::a64(o)),
    ensures
        x64_low(o),
{
}

/// Operations whose placed code is well formed, of the linear file, each
/// of a kind x86-64 lowers ([`xkind`]), are each of [`x64_low`].
pub(crate) proof fn lemma_placed_low(os: Seq<Op>, is: Seq<Insn>)
    requires
        is == a64_placed(os),
        forall|w: int| 0 <= w < is.len() ==> wf(#[trigger] is[w]),
        file_code(os, File::Lin),
        forall|q: int| 0 <= q < os.len() ==> xkind(#[trigger] os[q]),
    ensures
        forall|q: int| 0 <= q < os.len() ==> x64_low(#[trigger] os[q]),
{
    assert forall|q: int| 0 <= q < os.len() implies x64_low(#[trigger] os[q]) by {
        super::lemma_a64_ats(os, q);
        super::lemma_alen(os[q]);
        super::lemma_placed_word(os, q, 0);
        super::lemma_a64s(os[q]);
        assert(in_file(os[q], File::Lin));
        lemma_xkind_low(os[q]);
    }
}

/// The emitters' operations `os` (each of [`xkind`]: `op::Ops::low`),
/// relinked (`op::link::relink`), whose placed code `is` is well formed and
/// of the linear file, are each of [`x64_low`]: the relink changes only a
/// branch's field.
pub(crate) proof fn lemma_relink_low(os: Seq<Op>, is: Seq<Insn>)
    requires
        is == a64_placed(super::link::relink(os)),
        forall|w: int| 0 <= w < is.len() ==> wf(#[trigger] is[w]),
        file_code(super::link::relink(os), File::Lin),
        forall|q: int| 0 <= q < os.len() ==> xkind(#[trigger] os[q]),
    ensures
        forall|q: int| 0 <= q < super::link::relink(os).len() ==> x64_low(#[trigger] super::link::relink(os)[q]),
{
    let r = super::link::relink(os);
    assert forall|q: int| 0 <= q < r.len() implies xkind(#[trigger] r[q]) by {
        assert(r[q] == super::link::relink_op(os, q));
        assert(xkind(os[q]));
    }
    lemma_placed_low(r, is);
}

/// The emitters' operations `os`, the landing pad at none but the first
/// (`op::Ops::low`), relinked, likewise: the relink changes only a
/// branch's field.
pub(crate) proof fn lemma_relink_entry(os: Seq<Op>)
    requires
        forall|q: int| 1 <= q < os.len() ==> !(#[trigger] os[q] is Entry),
    ensures
        forall|q: int| 1 <= q < super::link::relink(os).len() ==> !(#[trigger] super::link::relink(os)[q] is Entry),
{
    let r = super::link::relink(os);
    assert forall|q: int| 1 <= q < r.len() implies !(#[trigger] r[q] is Entry) by {
        assert(r[q] == super::link::relink_op(os, q));
        assert(!(os[q] is Entry));
    }
}

/// The first `q` operations placed take [`xpos`] bytes, by byte and in
/// bytes.
proof fn lemma_xcode_len(os: Seq<Op>, q: int)
    requires
        xplaced(os),
        0 <= q <= os.len(),
    ensures
        xcode_to(os, q).len() == xpos(os, q),
        xbytes_to(os, q).len() == xpos(os, q),
    decreases q,
{
    if q > 0 {
        lemma_xcode_len(os, q - 1);
        lemma_xslots(os[q - 1], xrel(os, q - 1));
    }
}

/// Operation `q` of `os` stands at its [`xpos`] in the placed code, by
/// byte and in bytes, in every prefix of the code that holds it.
proof fn lemma_xcode_at(os: Seq<Op>, q: int, r: int)
    requires
        xplaced(os),
        0 <= q < r <= os.len(),
    ensures
        xpos(os, q + 1) <= xcode_to(os, r).len(),
        xcode_to(os, r).subrange(xpos(os, q), xpos(os, q + 1)) == xslots(xop(os, q)),
        xbytes_to(os, r).subrange(xpos(os, q), xpos(os, q + 1)) == xencs(xop(os, q)),
    decreases r,
{
    lemma_xcode_len(os, r);
    lemma_xcode_len(os, r - 1);
    lemma_xslots(os[r - 1], xrel(os, r - 1));
    lemma_xpos_nonneg(os, q);
    if r == q + 1 {
        assert(xcode_to(os, r).subrange(xpos(os, q), xpos(os, q + 1)) =~= xslots(xop(os, q)));
        assert(xbytes_to(os, r).subrange(xpos(os, q), xpos(os, q + 1)) =~= xencs(xop(os, q)));
    } else {
        lemma_xcode_at(os, q, r - 1);
        lemma_xpos_mono(os, q + 1, r - 1);
        assert(xcode_to(os, r).subrange(xpos(os, q), xpos(os, q + 1)) =~= xcode_to(os, r - 1).subrange(
            xpos(os, q),
            xpos(os, q + 1),
        ));
        assert(xbytes_to(os, r).subrange(xpos(os, q), xpos(os, q + 1)) =~= xbytes_to(os, r - 1).subrange(
            xpos(os, q),
            xpos(os, q + 1),
        ));
    }
}

/// The placed code's bytes are its instructions' encodings: each
/// operation's bytes at its [`xpos`] are its lowering's encodings in turn,
/// the first instruction's at the operation's first byte and a second's
/// right after it, where the placed code by byte holds them.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_x64_bytes(os: Seq<Op>, q: int)
    requires
        x64_code(os),
        0 <= q < os.len(),
    ensures
        xcode(os).len() == xbytes(os).len() == xpos(os, os.len() as int),
        xpos(os, q) + xslen(os[q]) == xpos(os, q + 1) <= xcode(os).len(),
        xcode(os)[xpos(os, q)] == Some(xop(os, q)[0]),
        xbytes(os).subrange(xpos(os, q), xpos(os, q) + xlen(xop(os, q)[0])) == enc(xop(os, q)[0]),
        xop(os, q).len() == 2 ==> xcode(os)[xpos(os, q) + xlen(xop(os, q)[0])] == Some(xop(os, q)[1]),
        xop(os, q).len() == 2 ==> xbytes(os).subrange(
            xpos(os, q) + xlen(xop(os, q)[0]),
            xpos(os, q + 1),
        ) == enc(xop(os, q)[1]),
{
    let b = xpos(os, q);
    let e = xpos(os, q + 1);
    let is = xop(os, q);
    let n = os.len() as int;
    lemma_xcode_len(os, n);
    lemma_xcode_at(os, q, n);
    lemma_xslots(os[q], xrel(os, q));
    lemma_xpos_nonneg(os, q);
    lemma_x64s_len(os[q], xrel(os, q));
    let a = xlen(is[0]);
    assert(a <= xslen(os[q])) by {
        lemma_xslots_len(is);
    }
    let code = xcode(os);
    let bytes = xbytes(os);
    let cs = code.subrange(b, e);
    let bs = bytes.subrange(b, e);
    assert(code[b] == cs[0]);
    assert(bs.subrange(0, a) =~= bytes.subrange(b, b + a));
    if is.len() == 2 {
        assert(code[b + a] == cs[a]);
        assert(bs.subrange(a, xslen(os[q])) =~= bytes.subrange(b + a, e));
    }
}

/// The placed code's bytes hold `enc(i)` wherever the placed code by byte
/// holds `i`, the byte [`xrun`] fetches `i` at: every instruction of every
/// operation's lowering, the prologue's and the epilogue's among them.
pub(crate) proof fn lemma_x64_fetch_bytes(os: Seq<Op>, b: int, i: X64)
    requires
        xplaced(os),
        0 <= b < xcode(os).len(),
        xcode(os)[b] == Some(i),
    ensures
        xcode(os).len() == xbytes(os).len(),
        b + xlen(i) <= xbytes(os).len(),
        xbytes(os).subrange(b, b + xlen(i)) == enc(i),
{
    lemma_xcode_len(os, os.len() as int);
    lemma_xcode_fetch(os, os.len() as int, b, i);
}

/// [`lemma_x64_fetch_bytes`] for the first `q` operations placed.
proof fn lemma_xcode_fetch(os: Seq<Op>, q: int, b: int, i: X64)
    requires
        xplaced(os),
        0 <= q <= os.len(),
        0 <= b < xcode_to(os, q).len(),
        xcode_to(os, q)[b] == Some(i),
    ensures
        b + xlen(i) <= xbytes_to(os, q).len(),
        xbytes_to(os, q).subrange(b, b + xlen(i)) == enc(i),
    decreases q,
{
    lemma_xcode_len(os, q);
    if q > 0 {
        lemma_xcode_len(os, q - 1);
        let (c, d) = (xcode_to(os, q - 1), xbytes_to(os, q - 1));
        let is = xop(os, q - 1);
        lemma_xslots_len(is);
        assert(xcode_to(os, q) == c + xslots(is));
        assert(xbytes_to(os, q) == d + xencs(is));
        if b < c.len() {
            assert(c[b] == xcode_to(os, q)[b]);
            lemma_xcode_fetch(os, q - 1, b, i);
            assert(xbytes_to(os, q).subrange(b, b + xlen(i)) =~= d.subrange(b, b + xlen(i)));
        } else {
            let j = b - c.len();
            assert(xslots(is)[j] == xcode_to(os, q)[b]);
            lemma_xslots_fetch(is, j, i);
            assert(xbytes_to(os, q).subrange(b, b + xlen(i)) =~= xencs(is).subrange(j, j + xlen(i)));
        }
    }
}

/// An instruction `is` holds by byte at `j` ([`xslots`]) has its encoding
/// at `j` in the bytes of `is` ([`xencs`]).
proof fn lemma_xslots_fetch(is: Seq<X64>, j: int, i: X64)
    requires
        0 <= j < xslots(is).len(),
        xslots(is)[j] == Some(i),
    ensures
        j + xlen(i) <= xencs(is).len(),
        xencs(is).subrange(j, j + xlen(i)) == enc(i),
    decreases is.len(),
{
    assert(is.len() > 0);
    let rest = is.subrange(1, is.len() as int);
    lemma_xslots_len(is);
    lemma_xslots_len(rest);
    lemma_enc_len(is[0]);
    lemma_xlen_pos(is[0]);
    let a = xlen(is[0]);
    let pad = Seq::new((a - 1) as nat, |k: int| None::<X64>);
    let head = seq![Some(is[0])] + pad;
    assert(xslots(is) == head + xslots(rest));
    assert(xencs(is) == enc(is[0]) + xencs(rest));
    if j == 0 {
        assert(xencs(is).subrange(0, a) =~= enc(is[0]));
    } else if j < a {
        assert(xslots(is)[j] == pad[j - 1]);
    } else {
        assert(xslots(is)[j] == xslots(rest)[j - a]);
        lemma_xslots_fetch(rest, j - a, i);
        assert(xencs(is).subrange(j, j + xlen(i)) =~= xencs(rest).subrange(j - a, j - a + xlen(i)));
    }
}

/// Every instruction the placed code holds is an instruction of some
/// operation's lowering ([`xop`]): the placed code holds nothing else.
pub(crate) proof fn lemma_x64_placed_from(os: Seq<Op>, b: int, i: X64)
    requires
        xplaced(os),
        0 <= b < xcode(os).len(),
        xcode(os)[b] == Some(i),
    ensures
        exists|q: int, j: int| 0 <= q < os.len() && 0 <= j < xop(os, q).len() && #[trigger] xop(os, q)[j] == i,
{
    lemma_xcode_from(os, os.len() as int, b, i);
}

/// [`lemma_x64_placed_from`] for the first `q` operations placed.
proof fn lemma_xcode_from(os: Seq<Op>, q: int, b: int, i: X64)
    requires
        xplaced(os),
        0 <= q <= os.len(),
        0 <= b < xcode_to(os, q).len(),
        xcode_to(os, q)[b] == Some(i),
    ensures
        exists|r: int, j: int| 0 <= r < q && 0 <= j < xop(os, r).len() && #[trigger] xop(os, r)[j] == i,
    decreases q,
{
    lemma_xcode_len(os, q);
    if q > 0 {
        lemma_xcode_len(os, q - 1);
        let c = xcode_to(os, q - 1);
        let is = xop(os, q - 1);
        lemma_xslots_len(is);
        assert(xcode_to(os, q) == c + xslots(is));
        if b < c.len() {
            assert(c[b] == xcode_to(os, q)[b]);
            lemma_xcode_from(os, q - 1, b, i);
        } else {
            assert(xslots(is)[b - c.len()] == xcode_to(os, q)[b]);
            lemma_xslots_from(is, b - c.len(), i);
            let k = choose|k: int| 0 <= k < is.len() && #[trigger] is[k] == i;
            assert(xop(os, q - 1)[k] == i);
        }
    }
}

/// An instruction `is` holds by byte ([`xslots`]) is one of `is`.
proof fn lemma_xslots_from(is: Seq<X64>, j: int, i: X64)
    requires
        0 <= j < xslots(is).len(),
        xslots(is)[j] == Some(i),
    ensures
        exists|k: int| 0 <= k < is.len() && #[trigger] is[k] == i,
    decreases is.len(),
{
    assert(is.len() > 0);
    let rest = is.subrange(1, is.len() as int);
    lemma_xslots_len(rest);
    lemma_xlen_pos(is[0]);
    let a = xlen(is[0]);
    let pad = Seq::new((a - 1) as nat, |k: int| None::<X64>);
    let head = seq![Some(is[0])] + pad;
    assert(xslots(is) == head + xslots(rest));
    if j == 0 {
        assert(is[0] == i);
    } else if j < a {
        assert(xslots(is)[j] == pad[j - 1]);
    } else {
        assert(xslots(is)[j] == xslots(rest)[j - a]);
        lemma_xslots_from(rest, j - a, i);
        let k = choose|k: int| 0 <= k < rest.len() && #[trigger] rest[k] == i;
        assert(is[k + 1] == i);
    }
}

/// Running more values than `k` steps read changes nothing.
proof fn lemma_xrun_prefix(code: Seq<Option<X64>>, m: Xm, a: Seq<int>, b: Seq<int>, k: nat)
    requires
        forall|i: int| 0 <= i < k ==> a[i] == b[i],
    ensures
        xrun(code, m, a, k) == xrun(code, m, b, k),
    decreases k,
{
    if k > 0 {
        lemma_xrun_prefix(code, m, a, b, (k - 1) as nat);
        assert(a[(k - 1) as int] == b[(k - 1) as int]);
    }
}

/// Running `j` steps, then `k` with the values after the first `j`, is
/// running `j + k`.
proof fn lemma_xrun_split(code: Seq<Option<X64>>, m: Xm, vs: Seq<int>, j: nat, k: nat)
    requires
        j + k <= vs.len(),
    ensures
        xrun(code, m, vs, j + k) == match xrun(code, m, vs, j) {
            None => None::<Xm>,
            Some(p) => xrun(code, p, vs.subrange(j as int, vs.len() as int), k),
        },
    decreases k,
{
    if k > 0 {
        lemma_xrun_split(code, m, vs, j, (k - 1) as nat);
        assert((j + k - 1) as nat == j + (k - 1) as nat);
        assert(vs.subrange(j as int, vs.len() as int)[(k - 1) as int] == vs[(j + k - 1) as int]);
    }
}

/// `i` neither branches nor returns: its next pc is its end.
pub(crate) open spec fn xstraight(i: X64) -> bool {
    !(i is Jmp || i is Jcc || i is Ret)
}

/// A form that neither branches nor returns steps to its end.
proof fn lemma_xstep_pc(m: Xm, i: X64, v: int)
    requires
        xstraight(i),
    ensures
        xstep(m, i, v) matches Some(n) && n.pc == m.pc + xlen(i),
{
}

/// From the first byte of `is` placed in `code` by byte, `c` steps of
/// [`xrun`] are [`xsteps`] of the first `c` instructions, when all but the
/// `c`-th neither branch nor return; and when the `c`-th does not either,
/// they stop at the next one's byte. The step itself stays folded: only
/// where a straight form ends is read ([`lemma_xstep_pc`]).
#[verifier::spinoff_prover]
proof fn lemma_xrun_seq(code: Seq<Option<X64>>, m: Xm, is: Seq<X64>, v: int, c: nat)
    requires
        0 <= m.pc,
        c <= is.len(),
        m.pc + xslots(is).len() <= code.len(),
        code.subrange(m.pc, m.pc + xslots(is).len()) == xslots(is),
        forall|j: int| 0 <= j < c - 1 ==> xstraight(#[trigger] is[j]),
    ensures
        xrun(code, m, vrep(v, c as int), c) == xsteps(m, is.subrange(0, c as int), v),
        c < is.len() && (c == 0 || xstraight(is[c - 1])) ==> (xsteps(m, is.subrange(0, c as int), v) matches Some(p) && 0
            <= p.pc < code.len() && code[p.pc] == Some(is[c as int])),
    decreases c,
{
    hide(xstep);
    reveal_with_fuel(xrun, 2);
    let n = xslots(is).len() as int;
    if is.len() > 0 {
        lemma_xslots_len(is);
        lemma_xlen_pos(is[0]);
        assert(code[m.pc] == code.subrange(m.pc, m.pc + n)[0]);
    }
    if c == 0 {
        assert(is.subrange(0, 0) =~= Seq::<X64>::empty());
    } else {
        let vs = vrep(v, c as int);
        let rest = is.subrange(1, is.len() as int);
        lemma_xrun_split(code, m, vs, 1, (c - 1) as nat);
        assert(vs.subrange(1, vs.len() as int) =~= vrep(v, c - 1));
        assert(is.subrange(0, c as int).subrange(1, c as int) =~= rest.subrange(0, c - 1));
        if c > 1 || xstraight(is[0]) {
            assert(xstraight(is[0]));
            lemma_xstep_pc(m, is[0], v);
            let m1 = xstep(m, is[0], v)->0;
            let a = xlen(is[0]);
            assert(xslots(is).subrange(a, n) =~= xslots(rest));
            assert(code.subrange(m1.pc, m1.pc + xslots(rest).len()) =~= xslots(rest)) by {
                assert forall|j: int| 0 <= j < xslots(rest).len() implies code.subrange(m1.pc, m1.pc + xslots(rest).len())[j]
                    == xslots(rest)[j] by {
                    assert(code[m.pc + a + j] == code.subrange(m.pc, m.pc + n)[a + j]);
                    assert(xslots(is)[a + j] == xslots(is).subrange(a, n)[j]);
                }
            }
            lemma_xrun_seq(code, m1, rest, v, (c - 1) as nat);
        } else {
            assert(rest.subrange(0, 0) =~= Seq::<X64>::empty());
        }
    }
}

/// From operation `q`'s first byte, the placed code runs its lowering's
/// instructions in turn: as many steps as it has instructions, each
/// reading `v`, are [`xsteps`] of them.
#[verifier::spinoff_prover]
proof fn lemma_x64_op_run(os: Seq<Op>, q: int, m: Xm, v: int)
    requires
        x64_code(os),
        0 <= q < os.len(),
        m.pc == xpos(os, q),
    ensures
        1 <= xop(os, q).len(),
        xrun(xcode(os), m, vrep(v, xop(os, q).len() as int), xop(os, q).len() as nat) == xsteps(m, xop(os, q), v),
{
    let is = xop(os, q);
    lemma_x64_place_code(os, q);
    lemma_x64s_len(os[q], xrel(os, q));
    lemma_x64s_wf(os[q], xrel(os, q));
    lemma_xrun_seq(xcode(os), m, is, v, is.len() as nat);
    assert(is.subrange(0, is.len() as int) =~= is);
}

/// Operation `q`'s lowering by byte and its bytes are the placed code's
/// from its [`xpos`] to the next operation's, and the code is long enough
/// to hold them.
proof fn lemma_x64_place_code(os: Seq<Op>, q: int)
    requires
        xplaced(os),
        0 <= q < os.len(),
    ensures
        0 <= xpos(os, q),
        xpos(os, q) + xslots(xop(os, q)).len() == xpos(os, q + 1) <= xcode(os).len(),
        xcode(os).subrange(xpos(os, q), xpos(os, q) + xslots(xop(os, q)).len()) == xslots(xop(os, q)),
        xbytes(os).subrange(xpos(os, q), xpos(os, q + 1)) == xencs(xop(os, q)),
{
    let n = os.len() as int;
    lemma_xcode_len(os, n);
    lemma_xcode_at(os, q, n);
    lemma_xslots(os[q], xrel(os, q));
    lemma_xpos_nonneg(os, q);
}

/// An operation's next one is the one after it or its branch target.
proof fn lemma_nstep_pc(m: Mach, o: Op, v: int)
    ensures
        nstep(m, o, v) matches Some(a) ==> a.pc == m.pc + 1 || (nbranch(o) && a.pc == ntarget(m.pc, o)),
{
}

/// The placed x86-64 code runs as the operations do, through the
/// register map: from the first byte of an operation after the landing pad
/// that is not a `Br` (or from the end), with the registers related
/// ([`x64_regs`]), through the instructions of the first `k` operations
/// [`nrun`] reaches, each reading its operation's value ([`xvs`]), the
/// state's registers hold the operations' through the map, its pc is the
/// first byte of the operation the run is at, the flags are related
/// wherever the operations' are live (`op::nlive`), and rsp, rbp and the
/// memory are as they were. The x86-64 counterpart of `op::lemma_a64_run`,
/// by relation rather than equality.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_x64_run(os: Seq<Op>, n: Mach, m: Xm, vs: Seq<int>, k: nat)
    requires
        x64_code(os),
        x64_scalar(os),
        nflags_ok(os),
        1 <= n.pc <= os.len(),
        n.pc < os.len() ==> !(os[n.pc] is Br),
        x64_regs(n.x, m.r),
        m.pc == xpos(os, n.pc),
    ensures
        nrun(os, n, vs, k) matches Some(a) ==> {
            let w = xvs(os, n, vs, k);
            &&& k <= w.len()
            &&& 1 <= a.pc
            &&& xrun(xcode(os), m, w, w.len() as nat) matches Some(b) && x64_regs(a.x, b.r) && b.pc == xpos(os, a.pc)
                && (nlive(os, n, vs, k) ==> xflags(a, b)) && b.r[4] == m.r[4] && b.r[5] == m.r[5] && b.stk == m.stk
        },
    decreases k,
{
    if k > 0 {
        lemma_x64_run(os, n, m, vs, (k - 1) as nat);
        lemma_flags_live(os, n, vs, (k - 1) as nat);
        if let Some(p) = nrun(os, n, vs, (k - 1) as nat) {
            if 0 <= p.pc < os.len() {
                lemma_nstep_pc(p, os[p.pc], vs[(k - 1) as int]);
                let code = xcode(os);
                let o = os[p.pc];
                let v = vs[(k - 1) as int];
                let w1 = xvs(os, n, vs, (k - 1) as nat);
                let w2 = xvs(os, n, vs, k);
                let c = xop(os, p.pc).len();
                let live = nlive(os, n, vs, (k - 1) as nat);
                let b = xrun(code, m, w1, w1.len() as nat)->0;
                lemma_x64_op_run(os, p.pc, b, v);
                assert(w2 == w1 + vrep(v, c as int));
                lemma_xrun_prefix(code, m, w1, w2, w1.len() as nat);
                lemma_xrun_split(code, m, w2, w1.len() as nat, c as nat);
                assert(w2.subrange(w1.len() as int, w2.len() as int) =~= vrep(v, c as int));
                assert(w1.len() as nat + c as nat == w2.len() as nat);
                lemma_x64_fits(os, p.pc);
                lemma_x64_placed_op(os, p, b, v, live);
            }
        }
    }
}

/// The System V frame around the placed code (System V AMD64 psABI 3.2:
/// rbx, rbp, rsp and r12-r15 are the caller's, the return value is in
/// rax, and rsp + 8 is a multiple of 16 at the callee's first
/// instruction; the first six integer arguments in rdi, rsi, rdx, rcx, r8
/// and r9, the seventh and eighth in the words at rsp + 8 and rsp + 16).
/// Called at its first byte by a System V call passing the neutral
/// registers as its arguments ([`xcall`]), with the landing pad there:
/// - the prologue (14 instructions, the landing pad's) leaves the
///   registers of the file related, x6 and x7 loaded from the stack into
///   rax and r10, its frame ([`xframe`]) saved, and rsp 16-byte aligned,
///   at operation 1's first byte; the neutral landing pad moves only the
///   pc;
/// - through the prologue and then the instructions of the first `k`
///   operations [`nrun`] reaches from operation 1 ([`xvs`]), the registers
///   hold `nrun`'s through the map at the first byte of its operation,
///   with the frame intact and rsp 16-byte aligned;
/// - when that operation is a `Ret`, the epilogue's 8 instructions before
///   its `ret` reach the `ret` with rax holding the neutral x0, rbx,
///   r12-r15, rsp and rbp as at entry, and the word at rsp, the return
///   address, as at entry;
/// - the placed bytes of the prologue and of each epilogue are the strings
///   written by hand from the SDM ([`xpro_bytes`], [`xepi_bytes`]).
///
/// Every `ret` of the placed code is the last instruction of a `Ret`'s
/// lowering, and the run enters a lowering only at its first byte, so the
/// last clause covers every return the run makes.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_x64_abi(os: Seq<Op>, n: Mach, e: Xm, vs: Seq<int>, k: nat)
    requires
        x64_code(os),
        x64_scalar(os),
        nflags_ok(os),
        os.len() >= 1,
        os[0] is Entry,
        n.pc == 0,
        e.pc == 0,
        xcall(n.x, e),
    ensures
        ({
            let n1 = Mach { pc: 1, ..n };
            let code = xcode(os);
            let w = vrep(0, 14) + xvs(os, n1, vs, k);
            &&& nstep(n, os[0], 0) == Some(n1)
            &&& xbytes(os).subrange(0, xpos(os, 1)) == xpro_bytes()
            &&& xrun(code, e, vrep(0, 14), 14) matches Some(p) && x64_regs(n.x, p.r) && p.pc == xpos(os, 1) && xframe(e, p)
                && p.r[4] % 16 == 0
            &&& nrun(os, n1, vs, k) matches Some(a) ==> {
                &&& xrun(code, e, w, w.len() as nat) matches Some(b) && x64_regs(a.x, b.r) && b.pc == xpos(os, a.pc)
                    && xframe(e, b) && b.r[4] % 16 == 0
                &&& 0 <= a.pc < os.len() && os[a.pc] is Ret ==> (xrun(code, e, w + vrep(0, 8), w.len() + 8) matches Some(
                    c,
                ) && xbytes(os).subrange(xpos(os, a.pc), xpos(os, a.pc + 1)) == xepi_bytes() && 0 <= c.pc < code.len()
                    && code[c.pc] == Some(X64::Ret) && c.r[0] == a.x[0] && c.r[3] == e.r[3]
                    && c.r[12] == e.r[12] && c.r[13] == e.r[13] && c.r[14] == e.r[14] && c.r[15] == e.r[15] && c.r[4]
                    == e.r[4] && c.r[5] == e.r[5] && (c.stk)(e.r[4]) == (e.stk)(e.r[4]))
            }
        }),
{
    let n1 = Mach { pc: 1, ..n };
    let code = xcode(os);
    let len = os.len() as int;
    reveal(nstep_bt);
    assert(nstep(n, os[0], 0) == Some(n1));
    lemma_xframe_bytes();
    lemma_x64_abi_pro(os, n, e);
    let p = xrun(code, e, vrep(0, 14), 14)->0;
    lemma_xsp(e.r[4]);
    lemma_x64_run(os, n1, p, vs, k);
    if let Some(a) = nrun(os, n1, vs, k) {
        let w1 = xvs(os, n1, vs, k);
        let w = vrep(0, 14) + w1;
        lemma_xrun_split(code, e, w, 14, w1.len() as nat);
        lemma_xrun_prefix(code, e, w, vrep(0, 14), 14);
        assert(w.subrange(14, w.len() as int) =~= w1);
        assert((14 + w1.len()) as nat == w.len() as nat);
        let b = xrun(code, p, w1, w1.len() as nat)->0;
        if 0 <= a.pc < len && os[a.pc] is Ret {
            lemma_x64_regs(a.x, b.r);
            lemma_x64_abi_ret(os, a.pc, e, b, w);
        }
    }
}

/// [`lemma_x64_abi`]'s prologue: from the first byte of a System V call
/// ([`xcall`]), its 14 instructions leave the registers of the file
/// related, the stack arguments loaded, the frame saved and rsp 16-byte
/// aligned, at operation 1's first byte.
#[verifier::spinoff_prover]
proof fn lemma_x64_abi_pro(os: Seq<Op>, n: Mach, e: Xm)
    requires
        x64_code(os),
        os.len() >= 1,
        os[0] is Entry,
        e.pc == 0,
        xcall(n.x, e),
    ensures
        xbytes(os).subrange(0, xpos(os, 1)) == xencs(xpro()),
        xrun(xcode(os), e, vrep(0, 14), 14) matches Some(p) && x64_regs(n.x, p.r) && p.pc == xpos(os, 1) && xframe(e, p)
            && p.r[4] % 16 == 0,
{
    lemma_xsp(e.r[4]);
    assert(xpos(os, 0) == 0);
    assert(xop(os, 0) == xpro());
    lemma_x64_place_code(os, 0);
    lemma_x64_op_run(os, 0, e, 0);
    lemma_xpro(e, 0);
    lemma_xcall_regs(n.x, e, xsp(e.r[4], 9));
    assert(xpos(os, 1) == 52);
}

/// [`lemma_x64_abi`]'s return: from a `Ret`'s first byte, reached by `w`
/// from entry state `e` with the frame intact, 8 more steps reach its
/// `ret` with rax holding rdi, rbx, r12-r15, rsp and rbp as at entry, and
/// the return address's word as at entry.
#[verifier::spinoff_prover]
proof fn lemma_x64_abi_ret(os: Seq<Op>, q: int, e: Xm, b: Xm, w: Seq<int>)
    requires
        x64_code(os),
        0 <= q < os.len(),
        os[q] is Ret,
        xregs_ok(e.r),
        xregs_ok(b.r),
        xframe(e, b),
        b.pc == xpos(os, q),
        xrun(xcode(os), e, w, w.len() as nat) == Some(b),
    ensures
        xbytes(os).subrange(xpos(os, q), xpos(os, q + 1)) == xencs(xepi()),
        xrun(xcode(os), e, w + vrep(0, 8), w.len() + 8) matches Some(c) && 0 <= c.pc < xcode(os).len() && xcode(os)[c.pc]
            == Some(X64::Ret) && c.r[0] == b.r[7] && c.r[3] == e.r[3] && c.r[12] == e.r[12] && c.r[13] == e.r[13] && c.r[14]
            == e.r[14] && c.r[15] == e.r[15] && c.r[4] == e.r[4] && c.r[5] == e.r[5] && (c.stk)(e.r[4]) == (e.stk)(e.r[4])
            && c.stk == b.stk,
{
    let code = xcode(os);
    assert(xop(os, q) == xepi());
    lemma_x64_place_code(os, q);
    lemma_xrun_seq(code, b, xepi(), 0, 8);
    lemma_xepi(b, e, 0);
    let w2 = w + vrep(0, 8);
    lemma_xrun_split(code, e, w2, w.len() as nat, 8);
    lemma_xrun_prefix(code, e, w2, w, w.len() as nat);
    assert(w2.subrange(w.len() as int, w2.len() as int) =~= vrep(0, 8));
    assert((w.len() + 8) as nat == w.len() as nat + 8);
}

// ---------------------------------------------------------------------
// The linear profile's memory: the slot arrays as the words the placed
// code reaches, and the run over `op::lin::nexec_c`.

/// The address of slot `k` of a slot array at `base`: its 64-bit word, a
/// slot every 8 bytes, wrapping at 2^64.
pub(crate) open spec fn xslot(base: int, k: int) -> int {
    (base + 8 * k) % m64()
}

/// The memory `stk` holds `c`'s slot arrays below slot `s`: slot `k` of
/// `out` in the word at `b3 + 8k`, of `path` at `b4 + 8k` ([`xslot`]),
/// `b3` and `b4` the arrays' bases (x3 and x4 at the entry).
pub(crate) open spec fn xslots_rel(c: Cm, stk: spec_fn(int) -> int, b3: int, b4: int, s: nat) -> bool {
    &&& forall|k: int| 0 <= k < s ==> stk(#[trigger] xslot(b3, k)) == c.out[k] as int
    &&& forall|k: int| 0 <= k < s ==> stk(#[trigger] xslot(b4, k)) == c.path[k] as int
}

/// The memory the placed code reaches lies in three byte ranges, each
/// inside the address space and the three pairwise disjoint: the two slot
/// arrays of `s` slots at `b3` and `b4`, and the frame at the entry rsp
/// `sp` (the return address's word and the six below it, [`xframe`]; the
/// alignment word below those is never read or written). The arrays are
/// two separate allocations of the caller's (S-jit-5), and no live object
/// of the caller's lies in the six words below its rsp at the call.
pub(crate) open spec fn xsep(b3: int, b4: int, sp: int, s: nat) -> bool {
    &&& 0 <= b3 && b3 + 8 * s <= m64()
    &&& 0 <= b4 && b4 + 8 * s <= m64()
    &&& 48 <= sp && sp + 8 <= m64()
    &&& b3 + 8 * s <= b4 || b4 + 8 * s <= b3
    &&& b3 + 8 * s <= sp - 48 || sp + 8 <= b3
    &&& b4 + 8 * s <= sp - 48 || sp + 8 <= b4
}

/// Under [`xsep`], slot `k` of either array is its base plus 8 per slot,
/// and no word of the frame.
proof fn lemma_xsep_frame(b3: int, b4: int, sp: int, s: nat, k: int)
    requires
        xsep(b3, b4, sp, s),
        0 <= k < s,
    ensures
        xslot(b3, k) == b3 + 8 * k,
        xslot(b4, k) == b4 + 8 * k,
        forall|j: int| 0 <= j <= 6 ==> xslot(b3, k) != #[trigger] xsp(sp, j) && xslot(b4, k) != xsp(sp, j),
{
    lemma_mod64(b3 + 8 * k);
    lemma_mod64(b4 + 8 * k);
    lemma_xsp(sp);
}

/// An operation of the lowered subset moves only the registers, the flags
/// and the pc: `op::lin::nstep_c` is [`nstep`] with the value it loads, the
/// slot arrays and the vector registers as they were.
proof fn lemma_nstep_c_scalar(c: Cm, o: Op, mem: Mem)
    requires
        x64_op(o),
    ensures
        nstep_c(c, o, mem) == match nstep(c.m, o, nloaded(c, o, mem)) {
            None => None::<Cm>,
            Some(a) => Some(Cm { m: a, ..c }),
        },
{
    reveal(nstep_c);
    assert(!nis_vec(o));
}

/// 16 bytes as one 128-bit value, byte `j` at bits `8j` to `8j + 7`: what
/// a `movdqu` load reads them as ([`xlanes`], [`lemma_xlanes`]).
pub(crate) open spec fn xle128(s: Seq<u8>) -> int {
    ((s[0] as u128) | ((s[1] as u128) << 8u128) | ((s[2] as u128) << 16u128) | ((s[3] as u128) << 24u128) | ((
    s[4] as u128) << 32u128) | ((s[5] as u128) << 40u128) | ((s[6] as u128) << 48u128) | ((s[7] as u128) << 56u128) | ((
    s[8] as u128) << 64u128) | ((s[9] as u128) << 72u128) | ((s[10] as u128) << 80u128) | ((s[11] as u128) << 88u128)
        | ((s[12] as u128) << 96u128) | ((s[13] as u128) << 104u128) | ((s[14] as u128) << 112u128) | ((s[15] as u128)
        << 120u128)) as int
}

/// The value the instructions of `o`'s lowering read from `c`: a vector
/// load's 16 bytes as one value ([`xle128`]), the subject's at x2 for
/// `VLoad` and the word table's row `imm` for `VConst`, the bytes
/// `op::lin::nvregs` loads; for any other operation the value it loads
/// (`op::lin::nloaded`).
pub(crate) open spec fn xloaded(c: Cm, o: Op, mem: Mem) -> int {
    match o {
        Op::VLoad => xle128(mem.subj.subrange(c.m.x[2], c.m.x[2] + 16)),
        Op::VConst { imm, .. } => xle128(mem.wtab.subrange(16 * imm, 16 * imm + 16)),
        _ => nloaded(c, o, mem),
    }
}

/// A `movdqu` load of [`xle128`] of `s` reads `s`'s first 16 bytes, lane
/// for lane.
proof fn lemma_xlanes(s: Seq<u8>)
    ensures
        xlanes(xle128(s)) == xv16(s),
{
    let (b0, b1, b2, b3, b4, b5, b6, b7) = (s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]);
    let (b8, b9, b10, b11, b12, b13, b14, b15) = (s[8], s[9], s[10], s[11], s[12], s[13], s[14], s[15]);
    let x: u128 = (b0 as u128) | ((b1 as u128) << 8u128) | ((b2 as u128) << 16u128) | ((b3 as u128) << 24u128) | ((
    b4 as u128) << 32u128) | ((b5 as u128) << 40u128) | ((b6 as u128) << 48u128) | ((b7 as u128) << 56u128) | ((
    b8 as u128) << 64u128) | ((b9 as u128) << 72u128) | ((b10 as u128) << 80u128) | ((b11 as u128) << 88u128) | ((
    b12 as u128) << 96u128) | ((b13 as u128) << 104u128) | ((b14 as u128) << 112u128) | ((b15 as u128) << 120u128);
    assert(xle128(s) as u128 == x);
    assert((x >> 0u128) as u8 == b0 && (x >> 8u128) as u8 == b1 && (x >> 16u128) as u8 == b2 && (x >> 24u128) as u8
        == b3 && (x >> 32u128) as u8 == b4 && (x >> 40u128) as u8 == b5 && (x >> 48u128) as u8 == b6 && (x >> 56u128) as u8
        == b7 && (x >> 64u128) as u8 == b8 && (x >> 72u128) as u8 == b9 && (x >> 80u128) as u8 == b10 && (x >> 88u128) as u8
        == b11 && (x >> 96u128) as u8 == b12 && (x >> 104u128) as u8 == b13 && (x >> 112u128) as u8 == b14 && (x
        >> 120u128) as u8 == b15) by (bit_vector)
        requires
            x == (b0 as u128) | ((b1 as u128) << 8u128) | ((b2 as u128) << 16u128) | ((b3 as u128) << 24u128) | ((
            b4 as u128) << 32u128) | ((b5 as u128) << 40u128) | ((b6 as u128) << 48u128) | ((b7 as u128) << 56u128) | ((
            b8 as u128) << 64u128) | ((b9 as u128) << 72u128) | ((b10 as u128) << 80u128) | ((b11 as u128) << 88u128)
                | ((b12 as u128) << 96u128) | ((b13 as u128) << 104u128) | ((b14 as u128) << 112u128) | ((b15 as u128)
                << 120u128),
    ;
    let l = xlanes(xle128(s));
    assert forall|j: int| 0 <= j < 16 implies #[trigger] l[j] == xv16(s)[j] by {
        if j == 0 {
        } else if j == 1 {
        } else if j == 2 {
        } else if j == 3 {
        } else if j == 4 {
        } else if j == 5 {
        } else if j == 6 {
        } else if j == 7 {
        } else if j == 8 {
        } else if j == 9 {
        } else if j == 10 {
        } else if j == 11 {
        } else if j == 12 {
        } else if j == 13 {
        } else if j == 14 {
        } else {
        }
    }
    assert(l =~= xv16(s));
}

/// The values the instructions of the first `k` operations
/// `op::lin::nexec_c` runs from `c` read: each operation's instructions all
/// read the value it loads ([`xloaded`]).
pub(crate) open spec fn xvs_c(os: Seq<Op>, c: Cm, mem: Mem, k: nat) -> Seq<int>
    decreases k,
{
    if k > 0 && 0 <= c.m.pc < os.len() {
        let w = vrep(xloaded(c, os[c.m.pc], mem), xop(os, c.m.pc).len() as int);
        match nstep_c(c, os[c.m.pc], mem) {
            Some(n) => w + xvs_c(os, n, mem, (k - 1) as nat),
            None => w,
        }
    } else {
        Seq::empty()
    }
}

/// [`x64_code`] and the flags rule (`op::nflags_ok`), opaque for the run
/// over `op::lin::nexec_c`, whose recursion needs neither: their
/// quantifiers feed each other (an operation's branch target is an
/// operation of the code), which within the run's context exhausts the
/// prover.
#[verifier::opaque]
pub(crate) open spec fn xcode_ok(os: Seq<Op>) -> bool {
    x64_code(os) && nflags_ok(os)
}

/// Running all of `a`, then all of `b`, is running all of `a + b`.
proof fn lemma_xrun_then(code: Seq<Option<X64>>, m: Xm, a: Seq<int>, b: Seq<int>)
    ensures
        xrun(code, m, a + b, (a + b).len() as nat) == match xrun(code, m, a, a.len() as nat) {
            None => None::<Xm>,
            Some(p) => xrun(code, p, b, b.len() as nat),
        },
{
    let w = a + b;
    lemma_xrun_split(code, m, w, a.len() as nat, b.len() as nat);
    lemma_xrun_prefix(code, m, w, a, a.len() as nat);
    assert(w.subrange(a.len() as int, w.len() as int) =~= b);
    assert(a.len() as nat + b.len() as nat == w.len() as nat);
}

/// The memory premises of the run from `c` with memory `stk`: the code
/// keeps x3 and x4 (`op::regs::bases_code`) and names only slots below `s`
/// (`op::regs::within_code`), x3 and x4 are the arrays' bases `b3` and
/// `b4`, the arrays and the frame at `sp` lie apart ([`xsep`]), the slot
/// words hold the arrays ([`xslots_rel`]), which are `s` slots long, on a
/// 64-bit target.
#[verifier::opaque]
pub(crate) open spec fn xmem_pre(os: Seq<Op>, c: Cm, stk: spec_fn(int) -> int, b3: int, b4: int, sp: int, s: nat) -> bool {
    &&& bases_code(os)
    &&& within_code(os, s as int)
    &&& c.m.x[3] == b3 && c.m.x[4] == b4
    &&& xsep(b3, b4, sp, s)
    &&& xslots_rel(c, stk, b3, b4, s)
    &&& c.out.len() == s && c.path.len() == s
    &&& usize::MAX as int == m64() - 1
}

/// One operation of the run: placed at its first byte after the landing
/// pad, its lowering steps as `op::lin::nstep_c` does, through the
/// register map, the vector map and the slot words: a scalar operation by
/// [`lemma_x64_placed_op`], a slot operation by [`lemma_x64_slot`], the
/// narrowed mask by [`lemma_x64_vmask`], the first set lane by
/// [`lemma_x64_vfirst`], the other vector operations by
/// [`lemma_x64_vop`]. All but the vector ones have no SSE form, so they
/// leave the xmm registers as the neutral ones leave the vector
/// registers. rbp is the first set lane's scratch, so it is not kept.
#[verifier::spinoff_prover]
proof fn lemma_x64_op_c(os: Seq<Op>, c: Cm, m: Xm, mem: Mem, live: bool, b3: int, b4: int, sp: int, s: nat)
    requires
        xcode_ok(os),
        1 <= c.m.pc < os.len(),
        os[c.m.pc] is Br ==> live,
        live ==> xflags(c.m, m),
        x64_regs(c.m.x, m.r),
        xvec_rel(c.v, m.xmm),
        m.pc == xpos(os, c.m.pc),
        xmem_pre(os, c, m.stk, b3, b4, sp, s),
    ensures
        ({
            let (q, o) = (c.m.pc, os[c.m.pc]);
            let l = xop(os, q).len();
            nstep_c(c, o, mem) matches Some(n) ==> xrun(xcode(os), m, vrep(xloaded(c, o, mem), l as int), l as nat) matches Some(
                b,
            ) && x64_regs(n.m.x, b.r) && b.pc == xpos(os, n.m.pc) && (nlive_after(live, o) ==> xflags(n.m, b)) && b.r[4] == m.r[4]
                && xvec_rel(n.v, b.xmm) && xmem_pre(os, n, b.stk, b3, b4, sp, s) && xkeeps_slots(b3, b4, s, m.stk, b.stk)
                && 1 <= n.m.pc <= os.len() && (n.m.pc < os.len() && os[n.m.pc] is Br ==> nlive_after(live, o))
        }),
{
    let q = c.m.pc;
    let o = os[q];
    let v = xloaded(c, o, mem);
    let u = nloaded(c, o, mem);
    reveal(xmem_pre);
    reveal(xcode_ok);
    lemma_x64_op_run(os, q, m, v);
    lemma_x64_fits(os, q);
    lemma_x64_place(os, q);
    lemma_x64_regs(c.m.x, m.r);
    lemma_xkeeps_slots(b3, b4, s, m.stk, m.stk, m.stk);
    reveal(nstep_c);
    if let Some(n) = nstep_c(c, o, mem) {
        lemma_nstep_bases(c.m, o, u);
        lemma_nstep_pc(c.m, o, u);
        lemma_flags_next(os, c.m, live, n.m.pc);
        if !xvec_op(o) {
            assert(v == u);
        }
        if o is VMaskNarrow {
            lemma_x64_vmask(c, m, mem, xrel(os, q));
        } else if xvec_op(o) {
            lemma_x64_vop(c, m, o, mem, xrel(os, q));
        } else if o is VFirst {
            lemma_x64s_nosse(o, xrel(os, q));
            lemma_xsteps_xmm(m, xop(os, q), v);
            lemma_x64_vfirst(c, m, mem, xrel(os, q));
        } else {
            lemma_x64s_nosse(o, xrel(os, q));
            lemma_xsteps_xmm(m, xop(os, q), v);
            if x64_op(o) {
                lemma_nstep_c_scalar(c, o, mem);
                lemma_x64_placed_op(os, c.m, m, v, live);
            } else {
                assert(nwithin(o, s as int));
                lemma_x64_slot(c, m, o, mem, xrel(os, q), b3, b4, sp, s);
            }
        }
    }
}

/// The placed x86-64 code runs as the operations do with the linear
/// profile's memory (`op::lin::nexec_c`), the counterpart of
/// `op::lin::lemma_a64_exec_c` through the register map: from the first
/// byte of an operation after the landing pad (or from the end), with the
/// registers related and the flags related when `live` (live at a `Br`),
/// through the instructions of the first `k` operations `nexec_c` takes,
/// each reading the value its operation loads ([`xvs_c`]), the state's
/// registers hold the operations' through the map at the first byte of
/// their operation, the flags are related wherever the operations' are
/// live (`op::lin::nlive_c`), rsp is as it was, the xmm
/// registers hold the operations' vector registers through the vector map
/// with the prologue's constants kept ([`xvec_rel`]), x3 and x4 still the
/// arrays' bases, and the slot words hold the operations' slot arrays,
/// every other word as it was ([`xkeeps_slots`]): the code's stores write
/// only slot words below `s`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_x64_exec_c(
    os: Seq<Op>,
    c: Cm,
    m: Xm,
    mem: Mem,
    live: bool,
    k: nat,
    b3: int,
    b4: int,
    sp: int,
    s: nat,
)
    requires
        xcode_ok(os),
        1 <= c.m.pc <= os.len(),
        c.m.pc < os.len() && os[c.m.pc] is Br ==> live,
        live ==> xflags(c.m, m),
        x64_regs(c.m.x, m.r),
        xvec_rel(c.v, m.xmm),
        m.pc == xpos(os, c.m.pc),
        xmem_pre(os, c, m.stk, b3, b4, sp, s),
    ensures
        nexec_c(os, c, mem, k) matches Some(d) ==> {
            let w = xvs_c(os, c, mem, k);
            &&& 1 <= d.m.pc
            &&& xrun(xcode(os), m, w, w.len() as nat) matches Some(b) && x64_regs(d.m.x, b.r) && b.pc == xpos(os, d.m.pc)
                && (nlive_c(os, c, mem, live, k) ==> xflags(d.m, b)) && b.r[4] == m.r[4] && xvec_rel(
                d.v,
                b.xmm,
            ) && xmem_pre(os, d, b.stk, b3, b4, sp, s) && xkeeps_slots(b3, b4, s, m.stk, b.stk)
        },
    decreases k,
{
    lemma_xkeeps_slots(b3, b4, s, m.stk, m.stk, m.stk);
    if k > 0 && 0 <= c.m.pc < os.len() {
        let q = c.m.pc;
        let o = os[q];
        let v = xloaded(c, o, mem);
        if let Some(n) = nstep_c(c, o, mem) {
            let code = xcode(os);
            lemma_x64_op_c(os, c, m, mem, live, b3, b4, sp, s);
            let c1 = xop(os, q).len();
            let w1 = vrep(v, c1 as int);
            let b1 = xrun(code, m, w1, c1 as nat)->0;
            lemma_x64_exec_c(os, n, b1, mem, nlive_after(live, o), (k - 1) as nat, b3, b4, sp, s);
            let w2 = xvs_c(os, n, mem, (k - 1) as nat);
            assert(xvs_c(os, c, mem, k) == w1 + w2);
            lemma_xrun_then(code, m, w1, w2);
            if let Some(d) = nexec_c(os, n, mem, (k - 1) as nat) {
                let b = xrun(code, b1, w2, w2.len() as nat)->0;
                lemma_xkeeps_slots(b3, b4, s, m.stk, b1.stk, b.stk);
            }
        }
    }
}

/// [`lemma_x64_abi`] with the linear profile's memory: called at the first
/// byte by a System V call passing the neutral entry's registers
/// ([`xcall`]), the slot arrays in their words
/// at x3's and x4's values (rcx, r8; [`xslots_rel`]) and the arrays and the
/// frame apart ([`xsep`]), after the instructions of the first `k >= 1`
/// operations `op::lin::nexec_c` takes from the entry ([`xvs_c`]), the
/// xmm registers at entry holding the vector registers' 16 lanes through
/// the vector map ([`xvnorm`]):
/// - the registers hold the operations' through the map at the first byte
///   of their operation, the frame is intact and rsp 16-byte aligned, the
///   xmm registers hold the operations' vector registers and the
///   prologue's constants ([`xvec_rel`]: the constants are set before any
///   operation reads them, and nothing after the prologue writes xmm2 or
///   xmm6), and the slot words hold the operations' slot arrays (the
///   prologue's pushes miss them);
/// - at a `Ret`, its epilogue reaches the `ret` with rax holding the
///   neutral x0, rbx, r12-r15, rsp, rbp and the return address's word as at
///   entry, and the slot words still holding the slot arrays.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_x64_abi_c(os: Seq<Op>, c0: Cm, e: Xm, mem: Mem, s: nat, k: nat)
    requires
        x64_code(os),
        nflags_ok(os),
        os.len() >= 1,
        os[0] is Entry,
        c0.m.pc == 0,
        e.pc == 0,
        xcall(c0.m.x, e),
        vregs_rel(x64_vmap(), xvnorm(c0.v), e.xmm),
        xmem_pre(os, c0, e.stk, e.r[1], e.r[8], e.r[4], s),
    ensures
        1 <= k ==> (nexec_c(os, c0, mem, k) matches Some(d) ==> {
            let code = xcode(os);
            let w = xvs_c(os, c0, mem, k);
            let (b3, b4, sp) = (e.r[1], e.r[8], e.r[4]);
            &&& xrun(code, e, w, w.len() as nat) matches Some(b) && x64_regs(d.m.x, b.r) && b.pc == xpos(os, d.m.pc)
                && xframe(e, b) && b.r[4] % 16 == 0 && xvec_rel(d.v, b.xmm) && xmem_pre(os, d, b.stk, b3, b4, sp, s) && xwrites(
                b3,
                b4,
                sp,
                s,
                e.stk,
                b.stk,
            )
            &&& 0 <= d.m.pc < os.len() && os[d.m.pc] is Ret ==> (xrun(code, e, w + vrep(0, 8), w.len() + 8) matches Some(
                c,
            ) && 0 <= c.pc < code.len() && code[c.pc] == Some(X64::Ret) && c.r[0] == d.m.x[0] && c.r[3] == e.r[3]
                && c.r[12] == e.r[12] && c.r[13] == e.r[13] && c.r[14] == e.r[14] && c.r[15] == e.r[15] && c.r[4]
                == e.r[4] && c.r[5] == e.r[5] && (c.stk)(e.r[4]) == (e.stk)(e.r[4]) && xslots_rel(d, c.stk, b3, b4, s)
                && xwrites(b3, b4, sp, s, e.stk, c.stk))
        }),
{
    // Unfolded, nflags_ok's quantifiers walk every operation (`os[q]` to
    // `os[q - 1]`): lemma_x64_abi_c_second takes the one fact used here.
    hide(nflags_ok);
    if k >= 1 {
        if let Some(d) = nexec_c(os, c0, mem, k) {
            let code = xcode(os);
            let (b3, b4, sp) = (e.r[1], e.r[8], e.r[4]);
            reveal(xmem_pre);
            lemma_x64_abi_c_pro(os, c0, e, mem, s);
            let c1 = Cm { m: Mach { pc: 1, ..c0.m }, ..c0 };
            assert(c1.m.x[3] == e.r[1] && c1.m.x[4] == e.r[8]);
            assert(nexec_c(os, c0, mem, k) == nexec_c(os, c1, mem, (k - 1) as nat));
            let w1 = xvs_c(os, c1, mem, (k - 1) as nat);
            let w = vrep(0, 14) + w1;
            assert(xvs_c(os, c0, mem, k) == w);
            let p = xrun(code, e, vrep(0, 14), 14)->0;
            lemma_x64_abi_c_second(os);
            reveal(xcode_ok);
            lemma_x64_exec_c(os, c1, p, mem, false, (k - 1) as nat, b3, b4, sp, s);
            lemma_xrun_split(code, e, w, 14, w1.len() as nat);
            lemma_xrun_prefix(code, e, w, vrep(0, 14), 14);
            assert(w.subrange(14, w.len() as int) =~= w1);
            assert((14 + w1.len()) as nat == w.len() as nat);
            let b = xrun(code, p, w1, w1.len() as nat)->0;
            lemma_xwrites(b3, b4, sp, s, e, p, b);
            if 0 <= d.m.pc < os.len() && os[d.m.pc] is Ret {
                lemma_x64_regs(d.m.x, b.r);
                lemma_x64_abi_ret(os, d.m.pc, e, b, w);
            }
        }
    }
}

/// [`lemma_x64_abi_c`]'s second operation: not a `Br`, since the first
/// is the `Entry`, which neither sets the flags nor is a `Br`.
proof fn lemma_x64_abi_c_second(os: Seq<Op>)
    requires
        nflags_ok(os),
        os.len() >= 1,
        os[0] is Entry,
    ensures
        os.len() > 1 ==> !(os[1] is Br),
{
    if os.len() > 1 && os[1] is Br {
        assert(nsets(os[0]) || os[0] is Br);
    }
}

/// [`lemma_x64_abi_c`]'s entry: the landing pad moves only the pc and
/// loads nothing of the neutral memory, and the prologue loads the stack
/// arguments, leaves the frame, keeps the slot words, which lie outside
/// it, and sets the constants in xmm2 and xmm6, which hold none of the
/// vector registers.
#[verifier::spinoff_prover]
proof fn lemma_x64_abi_c_pro(os: Seq<Op>, c0: Cm, e: Xm, mem: Mem, s: nat)
    requires
        x64_code(os),
        os.len() >= 1,
        os[0] is Entry,
        c0.m.pc == 0,
        e.pc == 0,
        xcall(c0.m.x, e),
        vregs_rel(x64_vmap(), xvnorm(c0.v), e.xmm),
        xsep(e.r[1], e.r[8], e.r[4], s),
        xslots_rel(c0, e.stk, e.r[1], e.r[8], s),
    ensures
        nstep_c(c0, os[0], mem) == Some(Cm { m: Mach { pc: 1, ..c0.m }, ..c0 }),
        xloaded(c0, os[0], mem) == 0,
        xop(os, 0).len() == 14,
        xrun(xcode(os), e, vrep(0, 14), 14) matches Some(p) && x64_regs(c0.m.x, p.r) && p.pc == xpos(os, 1) && xframe(e, p)
            && p.r[4] % 16 == 0 && xslots_rel(c0, p.stk, e.r[1], e.r[8], s) && xkeeps_frame(e.r[4], e.stk, p.stk) && xvec_rel(
            c0.v,
            p.xmm,
        ),
{
    let (b3, b4, sp) = (e.r[1], e.r[8], e.r[4]);
    reveal(nstep_bt);
    lemma_nstep_c_scalar(c0, os[0], mem);
    assert(xop(os, 0) == xpro());
    lemma_x64_abi_pro(os, c0.m, e);
    assert(xpos(os, 0) == 0);
    lemma_x64_op_run(os, 0, e, 0);
    lemma_xpro(e, 0);
    let p = xrun(xcode(os), e, vrep(0, 14), 14)->0;
    lemma_xslots_frame(c0, e.stk, p.stk, b3, b4, sp, s);
    lemma_x64_vmap();
    reveal(xvec_rel);
    assert forall|r: int| #[trigger] vfile(r) implies (p.xmm)(x64_vmap()(r)) == xvnorm(c0.v)(r) by {
        assert((e.xmm)(x64_vmap()(r)) == xvnorm(c0.v)(r));
        assert((p.xmm)(x64_vmap()(r)) == (e.xmm)(x64_vmap()(r)));
    }
}

/// The slot words outside the frame: memory `t` that is `s` but at the
/// frame's saved words ([`xkeeps_frame`]) holds the slot arrays where `s`
/// does, under [`xsep`].
proof fn lemma_xslots_frame(c: Cm, s: spec_fn(int) -> int, t: spec_fn(int) -> int, b3: int, b4: int, sp: int, n: nat)
    requires
        xsep(b3, b4, sp, n),
        xslots_rel(c, s, b3, b4, n),
        xkeeps_frame(sp, s, t),
    ensures
        xslots_rel(c, t, b3, b4, n),
{
    reveal(xkeeps_frame);
    assert forall|j: int| 0 <= j < n implies t(#[trigger] xslot(b3, j)) == c.out[j] as int by {
        lemma_xsep_frame(b3, b4, sp, n, j);
        assert(xslot(b3, j) != xsp(sp, 1) && xslot(b3, j) != xsp(sp, 2) && xslot(b3, j) != xsp(sp, 3) && xslot(b3, j)
            != xsp(sp, 4) && xslot(b3, j) != xsp(sp, 5) && xslot(b3, j) != xsp(sp, 6));
    }
    assert forall|j: int| 0 <= j < n implies t(#[trigger] xslot(b4, j)) == c.path[j] as int by {
        lemma_xsep_frame(b3, b4, sp, n, j);
        assert(xslot(b4, j) != xsp(sp, 1) && xslot(b4, j) != xsp(sp, 2) && xslot(b4, j) != xsp(sp, 3) && xslot(b4, j)
            != xsp(sp, 4) && xslot(b4, j) != xsp(sp, 5) && xslot(b4, j) != xsp(sp, 6));
    }
}

// ---------------------------------------------------------------------
// The slot stores and loads, and the words the placed code writes.

/// `a` is a slot word below `s` of either array ([`xslot`]).
pub(crate) open spec fn xin_slots(b3: int, b4: int, s: nat, a: int) -> bool {
    exists|k: int| #[trigger] xslot_hit(b3, b4, s, a, k)
}

/// `a` is slot `k`'s word of either array, `k` below `s`.
pub(crate) open spec fn xslot_hit(b3: int, b4: int, s: nat, a: int, k: int) -> bool {
    0 <= k < s && (a == xslot(b3, k) || a == xslot(b4, k))
}

/// `t` is `u` but at slot words below `s`: what the slot stores may write.
#[verifier::opaque]
pub(crate) open spec fn xkeeps_slots(b3: int, b4: int, s: nat, u: spec_fn(int) -> int, t: spec_fn(int) -> int) -> bool {
    forall|a: int| !xin_slots(b3, b4, s, a) ==> #[trigger] t(a) == u(a)
}

/// The words the placed code writes (JS1's write clause for x86-64): `t`
/// is `u` but at slot words below `s` of either array and at the six
/// words of the frame below the entry rsp `sp`, the spill area the
/// prologue saves the callee-saved registers in.
#[verifier::opaque]
pub(crate) open spec fn xwrites(b3: int, b4: int, sp: int, s: nat, u: spec_fn(int) -> int, t: spec_fn(int) -> int) -> bool {
    forall|a: int|
        !xin_slots(b3, b4, s, a) && a != xsp(sp, 1) && a != xsp(sp, 2) && a != xsp(sp, 3) && a != xsp(sp, 4) && a != xsp(
            sp,
            5,
        ) && a != xsp(sp, 6) ==> #[trigger] t(a) == u(a)
}

/// [`xkeeps_slots`] holds of unchanged memory and composes.
proof fn lemma_xkeeps_slots(b3: int, b4: int, s: nat, u: spec_fn(int) -> int, t: spec_fn(int) -> int, w: spec_fn(int) -> int)
    ensures
        xkeeps_slots(b3, b4, s, u, u),
        xkeeps_slots(b3, b4, s, u, t) && xkeeps_slots(b3, b4, s, t, w) ==> xkeeps_slots(b3, b4, s, u, w),
{
    reveal(xkeeps_slots);
}

/// The body's stores after the prologue's pushes: from the entry `e`
/// through the prologue's state `p` to `b`, the frame stays intact (its
/// words are no slot words) and only slot words and the frame's six are
/// written ([`xwrites`]).
proof fn lemma_xwrites(b3: int, b4: int, sp: int, s: nat, e: Xm, p: Xm, b: Xm)
    requires
        xsep(b3, b4, sp, s),
        sp == e.r[4],
        xframe(e, p),
        xkeeps_frame(sp, e.stk, p.stk),
        xkeeps_slots(b3, b4, s, p.stk, b.stk),
        b.r[4] == p.r[4],
    ensures
        xframe(e, b),
        xwrites(b3, b4, sp, s, e.stk, b.stk),
{
    reveal(xkeeps_frame);
    reveal(xkeeps_slots);
    reveal(xwrites);
    lemma_xsp(sp);
    lemma_xsep_frame_out(b3, b4, sp, s, 0);
    lemma_xsep_frame_out(b3, b4, sp, s, 1);
    lemma_xsep_frame_out(b3, b4, sp, s, 2);
    lemma_xsep_frame_out(b3, b4, sp, s, 3);
    lemma_xsep_frame_out(b3, b4, sp, s, 4);
    lemma_xsep_frame_out(b3, b4, sp, s, 5);
    lemma_xsep_frame_out(b3, b4, sp, s, 6);
}

/// Under [`xsep`], two slot words below `s` are the same word only for the
/// same array and slot.
proof fn lemma_xsep_slots(b3: int, b4: int, sp: int, s: nat, j: int, k: int)
    requires
        xsep(b3, b4, sp, s),
        0 <= j < s,
        0 <= k < s,
    ensures
        xslot(b3, j) != xslot(b4, k),
        j != k ==> xslot(b3, j) != xslot(b3, k) && xslot(b4, j) != xslot(b4, k),
{
    lemma_xsep_frame(b3, b4, sp, s, j);
    lemma_xsep_frame(b3, b4, sp, s, k);
}

/// Under [`xsep`], no word of the frame is a slot word.
proof fn lemma_xsep_frame_out(b3: int, b4: int, sp: int, s: nat, j: int)
    requires
        xsep(b3, b4, sp, s),
        0 <= j <= 6,
    ensures
        !xin_slots(b3, b4, s, xsp(sp, j)),
{
    if xin_slots(b3, b4, s, xsp(sp, j)) {
        let k = choose|k: int| #[trigger] xslot_hit(b3, b4, s, xsp(sp, j), k);
        lemma_xsep_frame(b3, b4, sp, s, k);
    }
}

/// A word the placed code touches: a slot word below `s` of either array,
/// or a word of the frame (the return address's at `sp` or one of the six
/// below it).
pub(crate) open spec fn xtouched(b3: int, b4: int, sp: int, s: nat, a: int) -> bool {
    xin_slots(b3, b4, s, a) || exists|j: int| 0 <= j <= 6 && a == #[trigger] xsp(sp, j)
}

/// The model's words keyed by address are exact for the placed code:
/// under [`xsep`], any two words it touches are the same word or at least
/// 8 bytes apart, so no two of them overlap in part (S-jit-2-x64's
/// exactness condition for `Xm::stk`).
pub(crate) proof fn lemma_xsep_exact(b3: int, b4: int, sp: int, s: nat, a: int, c: int)
    requires
        xsep(b3, b4, sp, s),
        xtouched(b3, b4, sp, s, a),
        xtouched(b3, b4, sp, s, c),
    ensures
        a == c || a + 8 <= c || c + 8 <= a,
{
    lemma_xtouched_at(b3, b4, sp, s, a);
    lemma_xtouched_at(b3, b4, sp, s, c);
    let i = choose|i: int| #[trigger] xword_at(b3, b4, sp, s, a, i);
    let j = choose|j: int| #[trigger] xword_at(b3, b4, sp, s, c, j);
    assert(xword_at(b3, b4, sp, s, a, i) && xword_at(b3, b4, sp, s, c, j));
}

/// A touched word is a base plus 8 per word in its range: an array's
/// [b, b + 8s) or the frame's [sp - 48, sp + 8).
proof fn lemma_xtouched_at(b3: int, b4: int, sp: int, s: nat, a: int)
    requires
        xsep(b3, b4, sp, s),
        xtouched(b3, b4, sp, s, a),
    ensures
        exists|i: int| #[trigger] xword_at(b3, b4, sp, s, a, i),
{
    lemma_xsp(sp);
    if xin_slots(b3, b4, s, a) {
        let k = choose|k: int| #[trigger] xslot_hit(b3, b4, s, a, k);
        lemma_xsep_frame(b3, b4, sp, s, k);
        assert(xword_at(b3, b4, sp, s, a, k));
    } else {
        let j = choose|j: int| 0 <= j <= 6 && a == #[trigger] xsp(sp, j);
        assert(xword_at(b3, b4, sp, s, a, j));
    }
}

/// `a` is word `i` of an array's range or of the frame's.
pub(crate) open spec fn xword_at(b3: int, b4: int, sp: int, s: nat, a: int, i: int) -> bool {
    (0 <= i < s && (a == b3 + 8 * i || a == b4 + 8 * i)) || (0 <= i <= 6 && a == sp - 8 * i)
}

/// The premises of a slot operation's refinement from `c` and x86 state
/// `m`: the registers related, x3 and x4 the arrays' bases `b3` and `b4`,
/// the arrays and the frame at `sp` apart ([`xsep`]), the operation's slot
/// below `s` (`check::within` of its aarch64 form), the arrays in their
/// words ([`xslots_rel`]) and `s` slots long, on a 64-bit target.
pub(crate) open spec fn xslot_pre(c: Cm, m: Xm, o: Op, b3: int, b4: int, sp: int, s: nat) -> bool {
    &&& xslot_op(o)
    &&& in_file(o, File::Lin)
    &&& x64_regs(c.m.x, m.r)
    &&& c.m.x[3] == b3 && c.m.x[4] == b4
    &&& xsep(b3, b4, sp, s)
    &&& xslot_of(o) < s
    &&& xslots_rel(c, m.stk, b3, b4, s)
    &&& c.out.len() == s && c.path.len() == s
    &&& usize::MAX as int == m64() - 1
}

/// What a slot operation's refinement concludes: its `mov` steps over its
/// bytes as `op::lin::nstep_c` steps to the next operation, the registers
/// related, rsp, rbp, the flags and the vector registers as they were, the
/// slot words holding the new arrays and every other word as it was
/// ([`xkeeps_slots`]); a load reads the slot word of `path` it names.
pub(crate) open spec fn xslot_post(c: Cm, m: Xm, o: Op, mem: Mem, rel: u32, b3: int, b4: int, s: nat) -> bool {
    nstep_c(c, o, mem) matches Some(d) && xsteps(m, x64s(o, rel), nloaded(c, o, mem)) matches Some(b) && d.m.pc == c.m.pc
        + 1 && b.pc == m.pc + xslen(o) && x64_regs(d.m.x, b.r) && d.m.fa == c.m.fa && d.m.fb == c.m.fb && b.cf == m.cf && b.zf
        == m.zf && b.r[4] == m.r[4] && b.r[5] == m.r[5] && d.v == c.v && d.out.len() == s && d.path.len() == s
        && xslots_rel(d, b.stk, b3, b4, s) && xkeeps_slots(b3, b4, s, m.stk, b.stk) && (o is LoadPath ==> xaddr(
        m,
        x64s(o, rel)[0],
    ) == xslot(b4, xslot_of(o)))
}

/// A word written into slot `k` of one array (`out` when `lo`, else
/// `path`) keeps [`xslots_rel`] with that slot updated, and writes no word
/// but a slot word.
proof fn lemma_xstore_rel(
    c: Cm,
    d: Cm,
    u: spec_fn(int) -> int,
    t: spec_fn(int) -> int,
    b3: int,
    b4: int,
    sp: int,
    s: nat,
    k: int,
    z: int,
    lo: bool,
)
    requires
        xsep(b3, b4, sp, s),
        xslots_rel(c, u, b3, b4, s),
        0 <= k < s,
        0 <= z < m64(),
        usize::MAX as int == m64() - 1,
        c.out.len() == s && c.path.len() == s,
        d.out == if lo {
            c.out.update(k, z as usize)
        } else {
            c.out
        },
        d.path == if lo {
            c.path
        } else {
            c.path.update(k, z as usize)
        },
        t(xslot(if lo { b3 } else { b4 }, k)) == z,
        forall|a: int| a != xslot(if lo { b3 } else { b4 }, k) ==> #[trigger] t(a) == u(a),
    ensures
        xslots_rel(d, t, b3, b4, s),
        xkeeps_slots(b3, b4, s, u, t),
        d.out.len() == s && d.path.len() == s,
{
    let w = xslot(if lo { b3 } else { b4 }, k);
    assert forall|j: int| 0 <= j < s implies t(#[trigger] xslot(b3, j)) == d.out[j] as int by {
        lemma_xsep_slots(b3, b4, sp, s, j, k);
        lemma_xsep_slots(b3, b4, sp, s, k, j);
    }
    assert forall|j: int| 0 <= j < s implies t(#[trigger] xslot(b4, j)) == d.path[j] as int by {
        lemma_xsep_slots(b3, b4, sp, s, j, k);
        lemma_xsep_slots(b3, b4, sp, s, k, j);
    }
    reveal(xkeeps_slots);
    assert forall|a: int| !xin_slots(b3, b4, s, a) implies #[trigger] t(a) == u(a) by {
        if a == w {
            assert(xslot_hit(b3, b4, s, a, k));
        }
    }
}

/// The stores: `mov [b + 8k], s`, b the array's base register (rcx for
/// `out`, r8 for `path`).
#[verifier::spinoff_prover]
proof fn lemma_x64_store(c: Cm, m: Xm, o: Op, mem: Mem, rel: u32, b3: int, b4: int, sp: int, s: nat)
    requires
        xslot_pre(c, m, o, b3, b4, sp, s),
        !(o is LoadPath),
    ensures
        xslot_post(c, m, o, mem, rel, b3, b4, s),
{
    reveal(nstep_c);
    reveal(nstep_bt);
    reveal(xmov_mem);
    lemma_x64_regs(c.m.x, m.r);
    lemma_x64_ops_regs(o);
    let k = xslot_of(o);
    let v = nloaded(c, o, mem);
    let i = x64s(o, rel)[0];
    lemma_xsteps1(m, i, v);
    assert(x64s(o, rel) =~= seq![i]);
    lemma_xsep_frame(b3, b4, sp, s, k);
    assert(srel((8 * k) as u32) == 8 * k);
    let d = nstep_c(c, o, mem)->0;
    let b = xstep(m, i, v)->0;
    assert(d.m.x == c.m.x && d.m.fa == c.m.fa && d.m.fb == c.m.fb && d.m.pc == c.m.pc + 1 && d.v == c.v);
    assert(b.r == m.r && b.pc == m.pc + xslen(o) && b.cf == m.cf && b.zf == m.zf);
    match o {
        Op::StorePos { b: r, .. } => {
            lemma_xstore_rel(c, d, m.stk, b.stk, b3, b4, sp, s, k, c.m.x[2], r == 3);
        },
        Op::StoreOut { t, .. } => {
            lemma_x64_at(c.m.x, m.r, t as int);
            lemma_xstore_rel(c, d, m.stk, b.stk, b3, b4, sp, s, k, c.m.x[t as int], true);
        },
        Op::StorePath { t, .. } => {
            lemma_x64_at(c.m.x, m.r, t as int);
            lemma_xstore_rel(c, d, m.stk, b.stk, b3, b4, sp, s, k, c.m.x[t as int], false);
        },
        _ => {},
    }
}

/// The load of a slot of `path`: `mov d, [r8 + 8k]`, reading the slot
/// word itself, not a supplied value.
#[verifier::spinoff_prover]
proof fn lemma_x64_loadpath(c: Cm, m: Xm, t: u32, k: u32, mem: Mem, rel: u32, b3: int, b4: int, sp: int, s: nat)
    requires
        xslot_pre(c, m, Op::LoadPath { t, k }, b3, b4, sp, s),
    ensures
        xslot_post(c, m, Op::LoadPath { t, k }, mem, rel, b3, b4, s),
{
    reveal(nstep_c);
    reveal(xmov_mem);
    let o = Op::LoadPath { t, k };
    lemma_x64_regs(c.m.x, m.r);
    lemma_xp(t as int);
    let v = nloaded(c, o, mem);
    let i = x64s(o, rel)[0];
    lemma_xsteps1(m, i, v);
    assert(x64s(o, rel) =~= seq![i]);
    lemma_xsep_frame(b3, b4, sp, s, k as int);
    assert(srel((8 * k) as u32) == 8 * k);
    assert(xaddr(m, i) == xslot(b4, k as int));
    let z = c.path[k as int] as int;
    assert((m.stk)(xslot(b4, k as int)) == z);
    lemma_mod64(z);
    lemma_x64_write(c.m.x, m.r, t as int, z);
    lemma_xkeeps_slots(b3, b4, s, m.stk, m.stk, m.stk);
}

/// A slot operation's lowering refines `op::lin::nstep_c` through the map
/// and the slot words ([`xslot_pre`], [`xslot_post`]).
pub(crate) proof fn lemma_x64_slot(c: Cm, m: Xm, o: Op, mem: Mem, rel: u32, b3: int, b4: int, sp: int, s: nat)
    requires
        xslot_pre(c, m, o, b3, b4, sp, s),
    ensures
        xslot_post(c, m, o, mem, rel, b3, b4, s),
{
    match o {
        Op::LoadPath { t, k } => lemma_x64_loadpath(c, m, t, k, mem, rel, b3, b4, sp, s),
        _ => lemma_x64_store(c, m, o, mem, rel, b3, b4, sp, s),
    }
}

// ---------------------------------------------------------------------
// The vector registers: the narrowed mask.

/// The 16 lanes of `s`, lane `j` its `j`-th byte: `s` itself when it is 16
/// long, as every lane function's result is.
pub(crate) open spec fn xv16(s: Seq<u8>) -> Seq<u8> {
    Seq::new(16, |j: int| s[j])
}

/// The neutral vector registers `v`, each as its 16 lanes ([`xv16`]).
pub(crate) open spec fn xvnorm(v: spec_fn(int) -> Seq<u8>) -> spec_fn(int) -> Seq<u8> {
    |r: int| xv16(v(r))
}

/// The xmm registers `w` hold the neutral vector registers `v` through
/// [`x64_vmap`] (`regs::vregs_rel`), each as its 16 lanes ([`xvnorm`]), and
/// the prologue's constants: xmm2 the mask constant ([`xvconst`]), xmm6
/// zero. By lane, since the neutral vector loads read 16 units with
/// `Seq::subrange`, which has 16 elements only within the buffer; the
/// lanes are its first 16 either way, and every lane function reads no
/// others. Opaque for the run, whose other operations carry it unopened.
#[verifier::opaque]
pub(crate) open spec fn xvec_rel(v: spec_fn(int) -> Seq<u8>, w: spec_fn(int) -> Seq<u8>) -> bool {
    &&& vregs_rel(x64_vmap(), xvnorm(v), w)
    &&& w(2) == xvconst()
    &&& w(6) == xvzero()
}

/// One vector register written, `r` with `a`, keeps [`xvec_rel`] when its
/// xmm register is written with `a`'s lanes and no other xmm register is.
proof fn lemma_xvrel_put(v: spec_fn(int) -> Seq<u8>, w: spec_fn(int) -> Seq<u8>, w2: spec_fn(int) -> Seq<u8>, r: int, a: Seq<u8>)
    requires
        xvec_rel(v, w),
        vfile(r),
        w2(x64_vmap()(r)) == xv16(a),
        forall|p: int| p != x64_vmap()(r) ==> #[trigger] w2(p) == w(p),
    ensures
        xvec_rel(vset(v, r, a), w2),
{
    reveal(xvec_rel);
    lemma_x64_vmap();
    assert(x64_vmap()(r) != 2 && x64_vmap()(r) != 6);
    assert forall|q: int| #[trigger] vfile(q) implies w2(x64_vmap()(q)) == xvnorm(vset(v, r, a))(q) by {
        if q != r {
            assert(x64_vmap()(q) != x64_vmap()(r));
            assert(w(x64_vmap()(q)) == xvnorm(v)(q));
        }
    }
}

/// The general registers, the memory and the flags as they were: what
/// the SSE forms but `movq` keep.
pub(crate) open spec fn xkeeps_gp(m: Xm, b: Xm) -> bool {
    b.r == m.r && b.stk == m.stk && b.cf == m.cf && b.zf == m.zf
}

/// No lowering but the landing pad's, the narrowed mask's and the vector
/// operations' has an SSE form.
proof fn lemma_x64s_nosse(o: Op, rel: u32)
    requires
        x64_low(o),
        !(o is Entry || o is VMaskNarrow || xvec_op(o)),
    ensures
        forall|j: int| 0 <= j < x64s(o, rel).len() ==> !xsse(#[trigger] x64s(o, rel)[j]),
{
    let is = x64s(o, rel);
    if o is Ret {
        assert forall|j: int| 0 <= j < is.len() implies !xsse(#[trigger] is[j]) by {
            assert(is == xepi());
        }
    }
}

/// The narrowed mask (`Op::VMaskNarrow`): from x86-64 registers holding
/// the neutral ones through the map and xmm registers holding the vector
/// registers and the prologue's constants ([`xvec_rel`]), its five
/// instructions step over its 26 bytes as `op::lin::nstep_c` steps to the
/// next operation: r12 (x10's) is `lanes::le64` of `shrn_lanes(v4)`,
/// exactly the neutral x10; xmm5 (v5's) is `shrn_lanes(v4)`, lane for
/// lane, so the vector registers stay related; the flags (no SSE form
/// writes them), rsp, rbp, the memory and the slot arrays as they were.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_x64_vmask(c: Cm, m: Xm, mem: Mem, rel: u32)
    requires
        x64_regs(c.m.x, m.r),
        xvec_rel(c.v, m.xmm),
    ensures
        nstep_c(c, Op::VMaskNarrow, mem) matches Some(d) && xsteps(
            m,
            x64s(Op::VMaskNarrow, rel),
            nloaded(c, Op::VMaskNarrow, mem),
        ) matches Some(b) && d.m.pc == c.m.pc + 1 && b.pc == m.pc + 26 && x64_regs(d.m.x, b.r) && b.r[12] == le64(
            shrn_lanes((c.v)(4)),
        ) as int && d.m.x[10] == b.r[12] && d.m.fa == c.m.fa && d.m.fb == c.m.fb && b.cf == m.cf && b.zf == m.zf
            && b.r[4] == m.r[4] && b.r[5] == m.r[5] && b.stk == m.stk && d.out == c.out && d.path == c.path && xvec_rel(
            d.v,
            b.xmm,
        ),
{
    // The x86-64 run and the neutral step on provers of their own (rlimit
    // headroom, #2321).
    let o = Op::VMaskNarrow;
    let v = nloaded(c, o, mem);
    let k = shrn_lanes((c.v)(4));
    let z = le64(k) as int;
    lemma_x64_regs(c.m.x, m.r);
    lemma_xvec_rel_mask(c.v, m.xmm);
    lemma_x64_vmask_run(m, (c.v)(4), rel, v);
    let b = xsteps(m, x64s(o, rel), v)->0;
    lemma_x64_vmap();
    lemma_xvrel_put(c.v, m.xmm, b.xmm, 5, k);
    lemma_x64_vmask_step(c, mem);
    lemma_x64_write(c.m.x, m.r, 10, z);
}

/// What the narrowed mask reads of [`xvec_rel`]: xmm4 v4's lanes, xmm2
/// the mask constant, xmm6 zero.
#[verifier::spinoff_prover]
proof fn lemma_xvec_rel_mask(nv: spec_fn(int) -> Seq<u8>, w: spec_fn(int) -> Seq<u8>)
    requires
        xvec_rel(nv, w),
    ensures
        w(4) == xv16(nv(4)),
        w(2) == xvconst(),
        w(6) == xvzero(),
{
    reveal(xvec_rel);
    lemma_x64_vmap();
    assert(vfile(4));
}

/// [`xvmask`]'s run from `m`, xmm4 holding the lanes of `s4`, xmm2 the
/// mask constant and xmm6 zero: r12 `lanes::le64` of `shrn_lanes(s4)`,
/// xmm5 its lanes and no other xmm register moved, the flags, the stack
/// and the other general registers as they were, 26 bytes on.
#[verifier::spinoff_prover]
proof fn lemma_x64_vmask_run(m: Xm, s4: Seq<u8>, rel: u32, v: int)
    requires
        (m.xmm)(4) == xv16(s4),
        (m.xmm)(2) == xvconst(),
        (m.xmm)(6) == xvzero(),
    ensures
        xsteps(m, x64s(Op::VMaskNarrow, rel), v) matches Some(b) && b.pc == m.pc + 26 && b.r == m.r.update(
            12,
            le64(shrn_lanes(s4)) as int,
        ) && b.cf == m.cf && b.zf == m.zf && b.stk == m.stk && (b.xmm)(5) == xv16(shrn_lanes(s4)) && forall|p: int|
            p != 5 ==> #[trigger] (b.xmm)(p) == (m.xmm)(p),
{
    reveal(xvec);
    let o = Op::VMaskNarrow;
    let is = xvmask();
    assert(x64s(o, rel) == is);
    assert(shrn_lanes(xv16(s4)) =~= shrn_lanes(s4));
    assert(is.subrange(0, 5) =~= is);
    assert(is.subrange(5, 5) =~= Seq::<X64>::empty());
    lemma_xsteps_drop(m, is, 0, v);
    let m1 = xstep(m, is[0], v)->0;
    lemma_xsteps_drop(m1, is, 1, v);
    let m2 = xstep(m1, is[1], v)->0;
    lemma_xsteps_drop(m2, is, 2, v);
    let m3 = xstep(m2, is[2], v)->0;
    lemma_xsteps_drop(m3, is, 3, v);
    let m4 = xstep(m3, is[3], v)->0;
    lemma_xsteps_drop(m4, is, 4, v);
    let m5 = xstep(m4, is[4], v)->0;
    lemma_xvmask_lanes(xv16(s4));
    let k = shrn_lanes(s4);
    assert((m4.xmm)(5) == k);
    let z = le64(k) as int;
    assert(m5.r == m.r.update(12, z));
    assert(m5.stk == m.stk && m5.cf == m.cf && m5.zf == m.zf && m5.pc == m.pc + 26);
    assert(xv16(k) =~= k);
    assert(forall|p: int| p != 5 ==> #[trigger] (m5.xmm)(p) == (m.xmm)(p));
}

/// The narrowed mask's neutral step (`op::lin::nstep_c`): x10 and its
/// loaded value `lanes::le64` of `shrn_lanes(v4)`, v5 `shrn_lanes(v4)`,
/// the pc one on, the flags, the output and the path as they were.
#[verifier::spinoff_prover]
proof fn lemma_x64_vmask_step(c: Cm, mem: Mem)
    ensures
        nstep_c(c, Op::VMaskNarrow, mem) matches Some(d) && d.m.pc == c.m.pc + 1 && d.m.x == c.m.x.update(
            10,
            le64(shrn_lanes((c.v)(4))) as int,
        ) && d.v == vset(c.v, 5, shrn_lanes((c.v)(4))) && d.m.fa == c.m.fa && d.m.fb == c.m.fb && d.out == c.out
            && d.path == c.path,
        nloaded(c, Op::VMaskNarrow, mem) == le64(shrn_lanes((c.v)(4))) as int,
{
    reveal(nstep_c);
    reveal(nvregs);
    let z = le64(shrn_lanes((c.v)(4))) as int;
    lemma_mod64(z);
}

// ---------------------------------------------------------------------
// The vector registers: the loads, the range tests and their pieces.

/// `xsteps` of three instructions is the first's step, then the other
/// two's.
proof fn lemma_xsteps3(m: Xm, i: X64, j: X64, k: X64, v: int)
    ensures
        xsteps(m, seq![i, j, k], v) == match xstep(m, i, v) {
            None => None,
            Some(n) => xsteps(n, seq![j, k], v),
        },
{
    reveal_with_fuel(xsteps, 2);
    assert(seq![i, j, k].subrange(1, 3) =~= seq![j, k]);
}

/// `xsteps` of four instructions is the first's step, then the other
/// three's.
proof fn lemma_xsteps4(m: Xm, i: X64, j: X64, k: X64, l: X64, v: int)
    ensures
        xsteps(m, seq![i, j, k, l], v) == match xstep(m, i, v) {
            None => None,
            Some(n) => xsteps(n, seq![j, k, l], v),
        },
{
    reveal_with_fuel(xsteps, 2);
    assert(seq![i, j, k, l].subrange(1, 4) =~= seq![j, k, l]);
}

/// A vector operation of [`xvec_op`] moves only the pc and the vector
/// registers: `op::lin::nstep_c` is the next operation with
/// `op::lin::nvregs`' registers.
proof fn lemma_nstep_c_vec(c: Cm, o: Op, mem: Mem)
    requires
        xvec_op(o),
    ensures
        nstep_c(c, o, mem) == Some(Cm { m: Mach { pc: c.m.pc + 1, ..c.m }, v: nvregs(c, o, mem), ..c }),
{
    reveal(nstep_c);
    reveal(nstep_bt);
    assert(nis_vec(o));
}

/// [`xvsub`] from `m`: xmm1 xmm0 less `xmm_x` lane by lane, no other xmm
/// register, general register, word or flag moved, 10 bytes on.
#[verifier::spinoff_prover]
proof fn lemma_xvsub_run(m: Xm, x: u8, v: int)
    requires
        x < 16,
        x != 1,
    ensures
        xsteps(m, xvsub(x), v) matches Some(b) && xkeeps_gp(m, b) && b.pc == m.pc + 10 && (b.xmm)(1) == sub_lanes(
            (m.xmm)(0),
            (m.xmm)(x as int),
        ) && forall|p: int| p != 1 ==> #[trigger] (b.xmm)(p) == (m.xmm)(p),
{
    reveal(xvec);
    let (i, j) = (X64::Sse { i: Sse::Movdqa { d: 1, s: 0 } }, X64::Sse { i: Sse::Psubb { d: 1, s: x } });
    lemma_xsteps2(m, i, j, v);
    assert(xvsub(x) == seq![i, j]);
}

/// [`xvge`] from `m`, `xmm_d` xmm1 or xmm4 and `xmm_x` another: `xmm_d`
/// all ones where `xmm_x`'s lane is v1's (xmm1's) or above, no other xmm
/// register, general register, word or flag moved, 10 or 15 bytes on.
#[verifier::spinoff_prover]
proof fn lemma_xvge_run(m: Xm, d: u8, x: u8, v: int)
    requires
        d == 1 || d == 4,
        x < 16,
        x != 1,
        x != d,
    ensures
        xsteps(m, xvge(d, x), v) matches Some(b) && xkeeps_gp(m, b) && b.pc == m.pc + (if d == 1 {
            10int
        } else {
            15int
        }) && (b.xmm)(d as int) == pcmpeqb_lanes(pmaxub_lanes((m.xmm)(1), (m.xmm)(x as int)), (m.xmm)(x as int))
            && forall|p: int| p != d ==> #[trigger] (b.xmm)(p) == (m.xmm)(p),
{
    reveal(xvec);
    let (i, j) = (X64::Sse { i: Sse::Pmaxub { d, s: x } }, X64::Sse { i: Sse::Pcmpeqb { d, s: x } });
    if d == 1 {
        assert(xvge(d, x) == seq![i, j]);
        lemma_xsteps2(m, i, j, v);
    } else {
        let h = X64::Sse { i: Sse::Movdqa { d, s: 1 } };
        assert(xvge(d, x) == seq![h, i, j]);
        lemma_xsteps3(m, h, i, j, v);
        let m1 = xstep(m, h, v)->0;
        lemma_xsteps2(m1, i, j, v);
    }
}

/// [`xvgt`] from `m`, `xmm_d` xmm1 or xmm4 and `xmm_x` another but xmm6:
/// `xmm_d` the [`xvge`] mask of v1 (xmm1) at or above `xmm_x`, compared
/// with xmm6, no other xmm register, general register, word or flag
/// moved, 15 or 20 bytes on.
#[verifier::spinoff_prover]
proof fn lemma_xvgt_run(m: Xm, d: u8, x: u8, v: int)
    requires
        d == 1 || d == 4,
        x < 16,
        x != 1,
        x != d,
        x != 6,
    ensures
        xsteps(m, xvgt(d, x), v) matches Some(b) && xkeeps_gp(m, b) && b.pc == m.pc + (if d == 1 {
            15int
        } else {
            20int
        }) && (b.xmm)(d as int) == pcmpeqb_lanes(
            pcmpeqb_lanes(pmaxub_lanes((m.xmm)(1), (m.xmm)(x as int)), (m.xmm)(x as int)),
            (m.xmm)(6),
        ) && forall|p: int| p != d ==> #[trigger] (b.xmm)(p) == (m.xmm)(p),
{
    // One destination a prover: the two together cost the prover more.
    if d == 1 {
        lemma_xvgt_run1(m, x, v);
    } else {
        lemma_xvgt_run4(m, x, v);
    }
}

/// [`lemma_xvgt_run`] into xmm1.
#[verifier::spinoff_prover]
proof fn lemma_xvgt_run1(m: Xm, x: u8, v: int)
    requires
        x < 16,
        x != 1,
        x != 6,
    ensures
        xsteps(m, xvgt(1, x), v) matches Some(b) && xkeeps_gp(m, b) && b.pc == m.pc + 15 && (b.xmm)(1)
            == pcmpeqb_lanes(pcmpeqb_lanes(pmaxub_lanes((m.xmm)(1), (m.xmm)(x as int)), (m.xmm)(x as int)), (m.xmm)(6))
            && forall|p: int| p != 1 ==> #[trigger] (b.xmm)(p) == (m.xmm)(p),
{
    reveal(xvec);
    let d = 1u8;
    let (i, j, l) = (
        X64::Sse { i: Sse::Pmaxub { d, s: x } },
        X64::Sse { i: Sse::Pcmpeqb { d, s: x } },
        X64::Sse { i: Sse::Pcmpeqb { d, s: 6 } },
    );
    assert(xvgt(d, x) == seq![i, j, l]);
    lemma_xsteps3(m, i, j, l, v);
    let m1 = xstep(m, i, v)->0;
    lemma_xsteps2(m1, j, l, v);
}

/// [`lemma_xvgt_run`] into xmm4, through a copy of xmm1.
#[verifier::spinoff_prover]
proof fn lemma_xvgt_run4(m: Xm, x: u8, v: int)
    requires
        x < 16,
        x != 1,
        x != 4,
        x != 6,
    ensures
        xsteps(m, xvgt(4, x), v) matches Some(b) && xkeeps_gp(m, b) && b.pc == m.pc + 20 && (b.xmm)(4)
            == pcmpeqb_lanes(pcmpeqb_lanes(pmaxub_lanes((m.xmm)(1), (m.xmm)(x as int)), (m.xmm)(x as int)), (m.xmm)(6))
            && forall|p: int| p != 4 ==> #[trigger] (b.xmm)(p) == (m.xmm)(p),
{
    reveal(xvec);
    let d = 4u8;
    let (i, j, l) = (
        X64::Sse { i: Sse::Pmaxub { d, s: x } },
        X64::Sse { i: Sse::Pcmpeqb { d, s: x } },
        X64::Sse { i: Sse::Pcmpeqb { d, s: 6 } },
    );
    let h = X64::Sse { i: Sse::Movdqa { d, s: 1 } };
    assert(xvgt(d, x) == seq![h, i, j, l]);
    lemma_xsteps4(m, h, i, j, l, v);
    let m1 = xstep(m, h, v)->0;
    lemma_xsteps3(m1, i, j, l, v);
    let m2 = xstep(m1, i, v)->0;
    lemma_xsteps2(m2, j, l, v);
}

/// [`xvsub`] of range bound `r` (one of v16-v23) from `m` holding `v`
/// ([`xvec_rel`]): `m` then holds `v` with v1 the lanes (v0) less the
/// bound's (`op::lin::nvregs` of `Op::VSub`).
#[verifier::spinoff_prover]
proof fn lemma_xr_sub(v: spec_fn(int) -> Seq<u8>, m: Xm, r: int, val: int)
    requires
        xvec_rel(v, m.xmm),
        16 <= r <= 23,
    ensures
        xsteps(m, xvsub(xq(r)), val) matches Some(b) && xkeeps_gp(m, b) && b.pc == m.pc + 10 && xvec_rel(
            vset(v, 1, sub_lanes(v(0), v(r))),
            b.xmm,
        ),
{
    reveal(xvec_rel);
    let x = xq(r);
    assert(vfile(0) && vfile(1) && vfile(r));
    assert(x as int == x64_vmap()(r) && x as int == r - 8);
    lemma_xvsub_run(m, x, val);
    let b = xsteps(m, xvsub(x), val)->0;
    let a = sub_lanes(v(0), v(r));
    assert((m.xmm)(0) == xv16(v(0)) && (m.xmm)(x as int) == xv16(v(r)));
    assert(sub_lanes(xv16(v(0)), xv16(v(r))) =~= xv16(a));
    lemma_xvrel_put(v, m.xmm, b.xmm, 1, a);
}

/// [`xvge`] into v1 or v4 (`i`) of range width `n` (one of v16-v23)
/// from `m` holding `v`: `m` then holds `v` with v`i` `cmhs` of v`n` and
/// v1 (`op::lin::nvregs` of `Op::VAtLeast`).
#[verifier::spinoff_prover]
proof fn lemma_xr_ge(v: spec_fn(int) -> Seq<u8>, m: Xm, i: int, n: int, val: int)
    requires
        xvec_rel(v, m.xmm),
        i == 1 || i == 4,
        16 <= n <= 23,
    ensures
        xsteps(m, xvge(xq(i), xq(n)), val) matches Some(b) && xkeeps_gp(m, b) && b.pc == m.pc + (if i == 1 {
            10int
        } else {
            15int
        }) && xvec_rel(vset(v, i, cmhs_lanes(v(n), v(1))), b.xmm),
{
    reveal(xvec_rel);
    let (d, x) = (xq(i), xq(n));
    assert(vfile(1) && vfile(i) && vfile(n));
    assert(d as int == i && x as int == x64_vmap()(n) && x as int == n - 8);
    lemma_xvge_run(m, d, x, val);
    let b = xsteps(m, xvge(d, x), val)->0;
    let a = cmhs_lanes(v(n), v(1));
    assert((m.xmm)(1) == xv16(v(1)) && (m.xmm)(x as int) == xv16(v(n)));
    assert(pcmpeqb_lanes(pmaxub_lanes(xv16(v(1)), xv16(v(n))), xv16(v(n))) =~= xv16(a));
    lemma_xvrel_put(v, m.xmm, b.xmm, i, a);
}

/// [`xvgt`] into v1 or v4 (`i`) of range width `n` (one of v16-v23)
/// from `m` holding `v`: `m` then holds `v` with v`i` `cmhi` of v1 and
/// v`n` (`op::lin::nvregs` of `Op::VAbove`); xmm6's zeros invert the
/// at-most mask.
#[verifier::spinoff_prover]
proof fn lemma_xr_gt(v: spec_fn(int) -> Seq<u8>, m: Xm, i: int, n: int, val: int)
    requires
        xvec_rel(v, m.xmm),
        i == 1 || i == 4,
        16 <= n <= 23,
    ensures
        xsteps(m, xvgt(xq(i), xq(n)), val) matches Some(b) && xkeeps_gp(m, b) && b.pc == m.pc + (if i == 1 {
            15int
        } else {
            20int
        }) && xvec_rel(vset(v, i, cmhi_lanes(v(1), v(n))), b.xmm),
{
    reveal(xvec_rel);
    let (d, x) = (xq(i), xq(n));
    assert(vfile(1) && vfile(i) && vfile(n));
    assert(d as int == i && x as int == x64_vmap()(n) && x as int == n - 8);
    lemma_xvgt_run(m, d, x, val);
    let b = xsteps(m, xvgt(d, x), val)->0;
    let a = cmhi_lanes(v(1), v(n));
    assert((m.xmm)(1) == xv16(v(1)) && (m.xmm)(x as int) == xv16(v(n)) && (m.xmm)(6) == xvzero());
    assert(pcmpeqb_lanes(pcmpeqb_lanes(pmaxub_lanes(xv16(v(1)), xv16(v(n))), xv16(v(n))), xvzero()) =~= xv16(a));
    lemma_xvrel_put(v, m.xmm, b.xmm, i, a);
}

/// `por` (`exit`) or `pand xmm4, xmm1` from `m` holding `v`: `m` then
/// holds `v` with v4 or-ed or and-ed with v1 (`op::lin::nvregs` of
/// `Op::VOr`, `Op::VAnd`), 5 bytes on.
#[verifier::spinoff_prover]
proof fn lemma_xr_log(v: spec_fn(int) -> Seq<u8>, m: Xm, exit: bool, val: int)
    requires
        xvec_rel(v, m.xmm),
    ensures
        ({
            let i = if exit {
                X64::Sse { i: Sse::Por { d: 4, s: 1 } }
            } else {
                X64::Sse { i: Sse::Pand { d: 4, s: 1 } }
            };
            let a = if exit {
                orr_lanes(v(4), v(1))
            } else {
                and_lanes(v(4), v(1))
            };
            xsteps(m, seq![i], val) matches Some(b) && xkeeps_gp(m, b) && b.pc == m.pc + 5 && xvec_rel(vset(v, 4, a), b.xmm)
        }),
{
    reveal(xvec_rel);
    reveal(xvec);
    let i = if exit {
        X64::Sse { i: Sse::Por { d: 4, s: 1 } }
    } else {
        X64::Sse { i: Sse::Pand { d: 4, s: 1 } }
    };
    let a = if exit {
        orr_lanes(v(4), v(1))
    } else {
        and_lanes(v(4), v(1))
    };
    lemma_xsteps1(m, i, val);
    let b = xstep(m, i, val)->0;
    assert(vfile(1) && vfile(4));
    assert((m.xmm)(1) == xv16(v(1)) && (m.xmm)(4) == xv16(v(4)));
    if exit {
        assert(orr_lanes(xv16(v(4)), xv16(v(1))) =~= xv16(a));
    } else {
        assert(and_lanes(xv16(v(4)), xv16(v(1))) =~= xv16(a));
    }
    lemma_xvrel_put(v, m.xmm, b.xmm, 4, a);
}

/// What a vector operation's refinement concludes: its lowering, each
/// instruction reading the value [`xloaded`] gives, steps over its
/// [`xslen`] bytes as `op::lin::nstep_c` steps to the next operation,
/// moving only the vector registers, which stay related ([`xvec_rel`]);
/// the general registers, the memory and the flags (no SSE form writes
/// them) as they were.
pub(crate) open spec fn xvop_post(c: Cm, m: Xm, o: Op, mem: Mem, rel: u32) -> bool {
    nstep_c(c, o, mem) matches Some(d) && xsteps(m, x64s(o, rel), xloaded(c, o, mem)) matches Some(b) && d.m == Mach {
        pc: c.m.pc + 1,
        ..c.m
    } && d.out == c.out && d.path == c.path && xkeeps_gp(m, b) && b.pc == m.pc + xslen(o) && xvec_rel(d.v, b.xmm)
}

/// The subject's 16 units at the position (`Op::VLoad`, aarch64's `ldr q0,
/// [x0, x2]`): `movdqu xmm0, [rdi + rdx]` reads them as one 128-bit value
/// ([`xloaded`]), which [`lemma_xlanes`] takes apart into v0's lanes.
#[verifier::spinoff_prover]
proof fn lemma_x64_vload(c: Cm, m: Xm, mem: Mem, rel: u32)
    requires
        xvec_rel(c.v, m.xmm),
    ensures
        xvop_post(c, m, Op::VLoad, mem, rel),
{
    let o = Op::VLoad;
    lemma_nstep_c_vec(c, o, mem);
    lemma_xvops_wf(o);
    reveal(xvops);
    reveal(nvregs);
    reveal(xvec);
    let s = mem.subj.subrange(c.m.x[2], c.m.x[2] + 16);
    let val = xloaded(c, o, mem);
    let i = X64::Sse { i: Sse::MovdquBX { d: 0, b: 7, x: 2 } };
    assert(x64s(o, rel) == seq![i]);
    lemma_xsteps1(m, i, val);
    lemma_xlanes(s);
    let b = xstep(m, i, val)->0;
    assert((b.xmm)(0) == xv16(s));
    lemma_x64_vmap();
    lemma_xvrel_put(c.v, m.xmm, b.xmm, 0, s);
}

/// A word-table row into one of v16-v23 (`Op::VConst`, aarch64's `ldr qD,
/// [x7, #16imm]`): `movdqu` from r10 plus `16 * imm` (a disp32) reads the
/// row as one 128-bit value ([`xloaded`]), taken apart into the
/// register's lanes.
#[verifier::spinoff_prover]
proof fn lemma_x64_vconst(c: Cm, m: Xm, d: u32, imm: u32, mem: Mem, rel: u32)
    requires
        xvec_rel(c.v, m.xmm),
        xvec_op(Op::VConst { d, imm }),
    ensures
        xvop_post(c, m, Op::VConst { d, imm }, mem, rel),
{
    let o = Op::VConst { d, imm };
    lemma_nstep_c_vec(c, o, mem);
    lemma_xvops_wf(o);
    reveal(xvops);
    reveal(nvregs);
    reveal(xvec);
    let s = mem.wtab.subrange(16 * imm, 16 * imm + 16);
    let val = xloaded(c, o, mem);
    let i = X64::Sse { i: Sse::MovdquBD { d: xq(d as int), b: 10, disp: (16 * imm) as u32 } };
    assert(x64s(o, rel) == seq![i]);
    lemma_xsteps1(m, i, val);
    lemma_xlanes(s);
    let b = xstep(m, i, val)->0;
    lemma_x64_vmap();
    assert(xq(d as int) as int == x64_vmap()(d as int));
    assert((b.xmm)(x64_vmap()(d as int)) == xv16(s));
    lemma_xvrel_put(c.v, m.xmm, b.xmm, d as int, s);
}

/// Range `k`'s test (`Op::VRange`): its three pieces in turn
/// ([`xvrange`]), each keeping the relation with the vector registers
/// `op::lin::nrange_lanes` composes ([`lemma_xr_sub`], [`lemma_xr_ge`] or
/// [`lemma_xr_gt`], [`lemma_xr_log`]).
#[verifier::spinoff_prover]
proof fn lemma_x64_vrange(c: Cm, m: Xm, k: u32, exit: bool, mem: Mem, rel: u32)
    requires
        xvec_rel(c.v, m.xmm),
        k < 4,
    ensures
        xvop_post(c, m, Op::VRange { k, exit }, mem, rel),
{
    let o = Op::VRange { k, exit };
    lemma_nstep_c_vec(c, o, mem);
    lemma_xvops_wf(o);
    reveal(xvops);
    reveal(nvregs);
    let val = xloaded(c, o, mem);
    let v = c.v;
    let lo = ((16 + 2 * k) as u32) as int;
    let w = ((17 + 2 * k) as u32) as int;
    let into: int = if k == 0 {
        4
    } else {
        1
    };
    assert(xq(into) == into as u8);
    let a = xvsub(xq(lo));
    let b = if exit {
        xvge(xq(into), xq(w))
    } else {
        xvgt(xq(into), xq(w))
    };
    let t = if k == 0 {
        Seq::<X64>::empty()
    } else if exit {
        seq![X64::Sse { i: Sse::Por { d: 4, s: 1 } }]
    } else {
        seq![X64::Sse { i: Sse::Pand { d: 4, s: 1 } }]
    };
    assert(x64s(o, rel) == a + b + t);
    lemma_xsteps_cat(m, a + b, t, val);
    lemma_xsteps_cat(m, a, b, val);
    lemma_xr_sub(v, m, lo, val);
    let m1 = xsteps(m, a, val)->0;
    let v1 = vset(v, 1, sub_lanes(v(0), v(lo)));
    let v2 = if exit {
        vset(v1, into, cmhs_lanes(v1(w), v1(1)))
    } else {
        vset(v1, into, cmhi_lanes(v1(1), v1(w)))
    };
    if exit {
        lemma_xr_ge(v1, m1, into, w, val);
    } else {
        lemma_xr_gt(v1, m1, into, w, val);
    }
    let m2 = xsteps(m1, b, val)->0;
    assert(nrange_lanes(v, k, exit) == if k == 0 {
        v2
    } else if exit {
        vset(v2, 4, orr_lanes(v2(4), v2(1)))
    } else {
        vset(v2, 4, and_lanes(v2(4), v2(1)))
    });
    if k != 0 {
        lemma_xr_log(v2, m2, exit, val);
    }
}

/// The vector operations of [`xvec_op`] refine `op::lin::nstep_c` through
/// the vector map ([`xvop_post`]): from xmm registers holding the vector
/// registers and the prologue's constants ([`xvec_rel`]), each lowering
/// leaves them holding the operation's, writing no general register, word
/// or flag.
pub(crate) proof fn lemma_x64_vop(c: Cm, m: Xm, o: Op, mem: Mem, rel: u32)
    requires
        xvec_rel(c.v, m.xmm),
        xvec_op(o),
    ensures
        xvop_post(c, m, o, mem, rel),
{
    match o {
        Op::VLoad => lemma_x64_vload(c, m, mem, rel),
        Op::VConst { d, imm } => lemma_x64_vconst(c, m, d, imm, mem, rel),
        Op::VRange { k, exit } => lemma_x64_vrange(c, m, k, exit, mem, rel),
        _ => lemma_x64_vlane(c, m, o, mem, rel),
    }
}

/// [`lemma_x64_vop`] for the subtraction, the compares, the or and the
/// and: one piece each.
#[verifier::spinoff_prover]
proof fn lemma_x64_vlane(c: Cm, m: Xm, o: Op, mem: Mem, rel: u32)
    requires
        xvec_rel(c.v, m.xmm),
        xvec_op(o),
        !(o is VLoad || o is VConst || o is VRange),
    ensures
        xvop_post(c, m, o, mem, rel),
{
    lemma_nstep_c_vec(c, o, mem);
    lemma_xvops_wf(o);
    reveal(xvops);
    reveal(nvregs);
    let val = xloaded(c, o, mem);
    match o {
        Op::VSub { m: r } => lemma_xr_sub(c.v, m, r as int, val),
        Op::VAtLeast { i, n } => lemma_xr_ge(c.v, m, i as int, n as int, val),
        Op::VAbove { i, m: r } => lemma_xr_gt(c.v, m, i as int, r as int, val),
        Op::VOr => lemma_xr_log(c.v, m, true, val),
        _ => lemma_xr_log(c.v, m, false, val),
    }
}

/// The first set lane (`Op::VFirst`): from x86-64 registers holding the
/// neutral ones through the map, its four instructions step over its 15
/// bytes as `op::lin::nstep_c` steps to the next operation: r12 (x10's)
/// is `tzcnt` of x10, which is aarch64's `clz(rbit(x10))` ([`lemma_xtz`],
/// 64 for zero), and rdx (x2's) is x2 plus a quarter of it, through rbp,
/// so the registers stay related, x10 and x2 by equality. The flags are
/// written, and dead after it (`VFirst` neither sets nor keeps them); rsp,
/// the memory, the xmm registers and the slot arrays are as they were.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_x64_vfirst(c: Cm, m: Xm, mem: Mem, rel: u32)
    requires
        x64_regs(c.m.x, m.r),
    ensures
        nstep_c(c, Op::VFirst, mem) matches Some(d) && xsteps(m, x64s(Op::VFirst, rel), nloaded(c, Op::VFirst, mem)) matches Some(
            b,
        ) && d.m.pc == c.m.pc + 1 && b.pc == m.pc + 15 && x64_regs(d.m.x, b.r) && b.r[12] == clz64(
            rbit64(c.m.x[10] as u64),
        ) as int && d.m.fa == c.m.fa && d.m.fb == c.m.fb && b.r[4] == m.r[4] && b.stk == m.stk && b.xmm == m.xmm
            && d.out == c.out && d.path == c.path && d.v == c.v,
{
    reveal(nstep_c);
    let o = Op::VFirst;
    let v = nloaded(c, o, mem);
    lemma_x64_regs(c.m.x, m.r);
    let x = c.m.x;
    lemma_xtz(x[10] as u64, 0);
    let t = xtz_from(x[10] as u64, 0) as int;
    assert(t == v && 0 <= t <= 64);
    assert(x64s(o, rel) == xvfirst());
    lemma_xvfirst(m, v);
    let z = (x[2] + t / 4) % m64();
    assert(v % 65 == t);
    let d = nstep_c(c, o, mem)->0;
    assert(d.m.x == x.update(10, t).update(2, z));
    lemma_x64_vfirst_regs(x, m.r, t);
}

/// [`lemma_x64_vfirst`]'s registers: x10 the count `t` and x2 plus a
/// quarter of it, and r12, rbp and rdx as the lowering leaves them, stay
/// related.
#[verifier::spinoff_prover]
proof fn lemma_x64_vfirst_regs(x: Seq<int>, r: Seq<int>, t: int)
    requires
        x64_regs(x, r),
        0 <= t <= 64,
    ensures
        x64_regs(
            x.update(10, t).update(2, (x[2] + t / 4) % m64()),
            r.update(12, t).update(5, t).update(5, t / 4).update(2, (r[2] + t / 4) % m64()),
        ),
{
    lemma_x64_regs(x, r);
    let q = t / 4;
    let z = (x[2] + q) % m64();
    let r1 = r.update(12, t);
    let r2 = r1.update(5, t);
    let r3 = r2.update(5, q);
    lemma_x64_write(x, r, 10, t);
    lemma_x64_rbp(x.update(10, t), r1, t);
    lemma_x64_rbp(x.update(10, t), r2, q);
    lemma_mod64(x[2] + q);
    lemma_x64_write(x.update(10, t), r3, 2, z);
}

/// The first set lane's four instructions from `m`, r12 holding `y`:
/// r12 then rbp `tzcnt` of `y`, rbp a quarter of it, rdx plus that, no
/// other register, word or xmm register moved, 15 bytes on.
#[verifier::spinoff_prover]
proof fn lemma_xvfirst(m: Xm, v: int)
    requires
        xregs_ok(m.r),
    ensures
        ({
            let t = xtz_from(m.r[12] as u64, 0) as int;
            xsteps(m, xvfirst(), v) matches Some(b) && b.r == m.r.update(12, t).update(5, t).update(5, t / 4).update(
                2,
                (m.r[2] + t / 4) % m64(),
            ) && b.stk == m.stk && b.xmm == m.xmm && b.pc == m.pc + 15
        }),
{
    let is = xvfirst();
    lemma_xtz(m.r[12] as u64, 0);
    let t = xtz_from(m.r[12] as u64, 0) as int;
    assert(is.subrange(0, 4) =~= is);
    assert(is.subrange(4, 4) =~= Seq::<X64>::empty());
    lemma_xsteps_drop(m, is, 0, v);
    lemma_xtzcnt(m, 12, 12, v);
    let m1 = xstep(m, is[0], v)->0;
    lemma_xsteps_drop(m1, is, 1, v);
    lemma_xstep_ok(m1, is[1], v);
    let m2 = xstep(m1, is[1], v)->0;
    lemma_xsteps_drop(m2, is, 2, v);
    lemma_xshr(m2, 5, 2, v);
    let m3 = xstep(m2, is[2], v)->0;
    lemma_xsteps_drop(m3, is, 3, v);
    lemma_xaddrr(m3, 2, 5, v);
    let m4 = xstep(m3, is[3], v)->0;
    let tu = t as u64;
    assert(tu >> 2u64 == tu / 4u64) by (bit_vector);
    assert(m1.r == m.r.update(12, t));
    assert(m2.r == m1.r.update(5, t));
    assert(m3.r == m2.r.update(5, t / 4));
    assert(m4.r == m3.r.update(2, (m.r[2] + t / 4) % m64()));
}

/// The linear vector loop's tail, `VMaskNarrow; BrX x10; AddPos16; Jump;
/// VFirst` (the any test, the step to the next 16 units, the found lane),
/// lowers whole: each operation is of [`x64_low`] and the linear file, so
/// [`lemma_x64_exec_c`] covers code holding it. `BrX x10` is `test r12,
/// r12; jcc`, 9 bytes, and the tail 59.
pub(crate) proof fn lemma_x64_tail(nz: bool, imm: u32, j: u32)
    ensures
        ({
            let (b, u) = (Op::BrX { r: 10, nz, imm }, Op::Jump { imm: j });
            &&& x64_low(Op::VMaskNarrow) && x64_low(b) && x64_low(Op::AddPos16) && x64_low(u) && x64_low(Op::VFirst)
            &&& in_file(Op::VMaskNarrow, File::Lin) && in_file(b, File::Lin) && in_file(Op::AddPos16, File::Lin) && in_file(
                u,
                File::Lin,
            ) && in_file(Op::VFirst, File::Lin)
            &&& x64s(b, 0) == seq![X64::TestR { a: 12 }, X64::Jcc { cc: xccz(nz), rel: 0 }]
            &&& xslen(Op::VMaskNarrow) + xslen(b) + xslen(Op::AddPos16) + xslen(u) + xslen(Op::VFirst) == 59
        }),
{
}

// ---------------------------------------------------------------------
// The linear programs end to end: JS3 and JF1 over the placed bytes.

/// The `s` words at `base` read back as a slot array ([`xslot`]).
pub(crate) open spec fn xarray(stk: spec_fn(int) -> int, base: int, s: nat) -> Seq<usize> {
    Seq::new(s, |k: int| stk(xslot(base, k)) as usize)
}

/// The entry the C wiring calls the placed code at, standing for the
/// neutral entry state `c0` with slot arrays of `s` slots: at the first
/// byte, a System V call of `native::Entry` passing `c0`'s x0-x7 as its
/// eight arguments ([`xcall`]: rdi, rsi, rdx, rcx, r8 and r9, then the
/// words at rsp + 8 and rsp + 16; rsp + 8 a multiple of 16), the slot
/// arrays in the words at rcx and r8 ([`xslots_rel`]), and the two arrays
/// and the frame in pairwise disjoint byte ranges ([`xsep`]). `c0` names
/// what the caller left in the registers the call passes nothing in (the
/// temporaries, through the map, and the xmm registers, through the
/// vector map); the neutral entry asks nothing of those.
pub(crate) open spec fn xentry(c0: Cm, e: Xm, s: nat) -> bool {
    &&& e.pc == 0
    &&& xcall(c0.m.x, e)
    &&& vregs_rel(x64_vmap(), xvnorm(c0.v), e.xmm)
    &&& xsep(e.r[1], e.r[8], e.r[4], s)
    &&& xslots_rel(c0, e.stk, e.r[1], e.r[8], s)
}

/// The placed code's run from entry state `e`, each instruction reading
/// the value its operation loads in the first `k` operations
/// `op::lin::nexec_c` runs from `c0` ([`xvs_c`]) and the epilogue's
/// reading none: the state it reaches, when that is a `ret` of the code
/// with rbx, rbp, r12-r15, rsp and the return address's word as at entry
/// (System V's callee-saved state) and every word written a slot word
/// below `s` or one of the six the prologue saves registers in
/// ([`xwrites`]).
pub(crate) open spec fn xret(os: Seq<Op>, c0: Cm, mem: Mem, e: Xm, s: nat, k: nat) -> Option<Xm> {
    let code = xcode(os);
    let w = xvs_c(os, c0, mem, k) + vrep(0, 8);
    match xrun(code, e, w, w.len() as nat) {
        Some(c) => if 0 <= c.pc < code.len() && code[c.pc] == Some(X64::Ret) && c.r[3] == e.r[3] && c.r[5] == e.r[5]
            && c.r[12] == e.r[12] && c.r[13] == e.r[13] && c.r[14] == e.r[14] && c.r[15] == e.r[15] && c.r[4] == e.r[4]
            && (c.stk)(e.r[4]) == (e.stk)(e.r[4]) && xwrites(e.r[1], e.r[8], e.r[4], s, e.stk, c.stk) {
            Some(c)
        } else {
            None
        },
        None => None,
    }
}

/// Code whose aarch64 placement starts with `bti` starts with the
/// landing pad.
pub(crate) proof fn lemma_x64_first(os: Seq<Op>)
    requires
        a64_placed(os).len() >= 1,
        a64_placed(os)[0] == Insn::Bti,
    ensures
        os.len() >= 1,
        os[0] is Entry,
{
    lemma_placed_len(os);
    lemma_pos(os, 0);
    lemma_alen(os[0]);
    lemma_placed_word(os, 0, 0);
    lemma_a64_ats(os, 0);
    lemma_a64_bti(os[0]);
}

/// A return the operations reach is a `ret` the placed code reaches
/// ([`xret`]), with rax holding the neutral x0 and the slot words the
/// slot arrays: [`lemma_x64_abi_c`] at the return.
proof fn lemma_x64_returns(os: Seq<Op>, c0: Cm, mem: Mem, e: Xm, s: nat, k: nat)
    requires
        x64_code(os),
        nflags_ok(os),
        bases_code(os),
        within_code(os, s as int),
        os.len() >= 1,
        os[0] is Entry,
        c0.m.pc == 0,
        c0.out.len() == s && c0.path.len() == s,
        usize::MAX as int == m64() - 1,
        xentry(c0, e, s),
        nexec_c(os, c0, mem, k) matches Some(d) && 0 <= d.m.pc < os.len() && os[d.m.pc] == Op::Ret,
    ensures
        ({
            let d = nexec_c(os, c0, mem, k)->0;
            xret(os, c0, mem, e, s, k) matches Some(c) && c.r[0] == d.m.x[0] && xarray(c.stk, e.r[1], s) == d.out
                && xarray(c.stk, e.r[8], s) == d.path
        }),
{
    let d = nexec_c(os, c0, mem, k)->0;
    let (b3, b4, sp) = (e.r[1], e.r[8], e.r[4]);
    if k == 0 {
        assert(d == c0);
        assert(false);
    }
    assert(xmem_pre(os, c0, e.stk, b3, b4, sp, s)) by {
        reveal(xmem_pre);
    }
    lemma_x64_abi_c(os, c0, e, mem, s, k);
    let w = xvs_c(os, c0, mem, k);
    let b = xrun(xcode(os), e, w, w.len() as nat)->0;
    let c = xrun(xcode(os), e, w + vrep(0, 8), w.len() + 8)->0;
    assert((w + vrep(0, 8)).len() == w.len() + 8);
    reveal(xmem_pre);
    assert(d.out.len() == s && d.path.len() == s);
    assert(xarray(c.stk, b3, s) =~= d.out);
    assert(xarray(c.stk, b4, s) =~= d.path);
}

/// JS3 on x86-64: operations every linear program `emit::encode` returns
/// is (its ensures give each code premise: `x64_code`, the flags rule,
/// `nwf_code`, x3 and x4 kept, slots below the width, and its aarch64
/// placement `sim::native_code` for `p`), placed as x86-64 bytes and
/// called at [`xentry`] on memory `mem` of `p` (`sim::mem_ok`) with the
/// subject, a start and fresh path slots, as `op::lin::lemma_native` asks
/// of the neutral entry, reach a `ret` ([`xret`]: System V's callee-saved
/// state restored, only the slot words and the frame's written) with rax
/// holding `ir_search`'s match (`usize::MAX` for none) and the words at
/// rcx its output slots. The loads read the values the neutral meaning
/// loads from `mem` ([`xvs_c`]); that these are the bytes at the
/// addresses the loads compute, so that the subject and the tables lie
/// apart from the slot arrays and the frame, and that the processor has
/// BMI1 (`tzcnt`) are what the C wiring owes beside [`xentry`], which a
/// plain System V call of `native::Entry` with the neutral entry's
/// arguments and two separate slot arrays establishes (S-jit-2-x64).
/// Every load the run makes reads inside its buffer
/// ([`xload::xload_at`]: a unit inside the subject, the 16 units of a
/// `movdqu` too, a class or word-table byte, a word-table row): the
/// aarch64 placement's certificate (`check::cert` with facts `fs`) of a
/// call at the certificate's entry `en` (`check::entry`) whose buffers
/// lie in the address space ([`xload::xspace`]), carried to the x86-64
/// run ([`xload::lemma_x64_loads_all`]).
pub(crate) proof fn lemma_x64_native(
    os: Seq<Op>,
    p: Program,
    mem: Mem,
    heads: Seq<int>,
    lay: Seq<(int, int, int)>,
    c0: Cm,
    e: Xm,
    ws: Seq<u32>,
    fs: Seq<super::super::check::Facts>,
    en: super::super::check::Env,
)
    requires
        super::super::check::cert(ws, a64_placed(os), fs, en.slots),
        super::super::check::entry(c0.m, en),
        xload::xspace(en),
        x64_code(os),
        nflags_ok(os),
        nwf_code(os),
        bases_code(os),
        within_code(os, p.width_spec() as int),
        native_code(a64_placed(os), p, heads, lay),
        mem_ok(mem, p),
        usize::MAX as int == m64() - 1,
        sane(c0, mem),
        c0.m.pc == 0,
        c0.m.x[6] == usize::MAX as int,
        c0.path == unset_path(mem.slots),
        ir_search(p, mem.subj, c0.m.x[2], c0.out) is Some,
        xentry(c0, e, mem.slots),
    ensures
        ({
            let (f, o) = ir_search(p, mem.subj, c0.m.x[2], c0.out)->0;
            exists|k: nat| #[trigger] xret(os, c0, mem, e, mem.slots, k) matches Some(c) && c.r[0] == nenc(f) && xarray(
                c.stk,
                e.r[1],
                mem.slots,
            ) == o
        }),
        forall|k: nat| 1 <= k ==> #[trigger] xload::xload_at(os, c0, mem, e, en, k),
{
    lemma_x64_first(os);
    lemma_native(os, p, mem, heads, lay, c0);
    lemma_x64_native_loads(os, c0, mem, e, ws, fs, en);
    let (f, o) = ir_search(p, mem.subj, c0.m.x[2], c0.out)->0;
    let k = choose|k: nat| #[trigger] nexec_c(os, c0, mem, k) matches Some(d) && 0 <= d.m.pc < os.len() && os[d.m.pc]
        == Op::Ret && d.m.x[0] == nenc(f) && d.out == o;
    lemma_x64_returns(os, c0, mem, e, mem.slots, k);
    assert(xret(os, c0, mem, e, mem.slots, k) matches Some(c) && c.r[0] == nenc(f) && xarray(c.stk, e.r[1], mem.slots)
        == o);
}

/// The two end-to-end theorems' load bounds: at the certificate's entry,
/// every load the x86-64 run makes reads inside its buffer
/// ([`xload::lemma_x64_loads_all`]).
#[verifier::spinoff_prover]
proof fn lemma_x64_native_loads(
    os: Seq<Op>,
    c0: Cm,
    mem: Mem,
    e: Xm,
    ws: Seq<u32>,
    fs: Seq<super::super::check::Facts>,
    en: super::super::check::Env,
)
    requires
        super::super::check::cert(ws, a64_placed(os), fs, en.slots),
        super::super::check::entry(c0.m, en),
        xload::xspace(en),
        x64_code(os),
        nflags_ok(os),
        nwf_code(os),
        os.len() >= 1,
        os[0] is Entry,
        bases_code(os),
        within_code(os, mem.slots as int),
        c0.out.len() == mem.slots && c0.path.len() == mem.slots,
        usize::MAX as int == m64() - 1,
        xentry(c0, e, mem.slots),
    ensures
        forall|k: nat| 1 <= k ==> #[trigger] xload::xload_at(os, c0, mem, e, en, k),
{
    assert(xmem_pre(os, c0, e.stk, e.r[1], e.r[8], e.r[4], mem.slots)) by {
        reveal(xmem_pre);
    }
    xload::lemma_x64_loads_all(ws, os, fs, en, c0, e, mem, mem.slots);
}

/// JF1 on x86-64: operations every find program `emit::find::encode_find`
/// returns is (its ensures give each code premise, the aarch64 placement
/// `fsim::native_find_code`), placed as x86-64 bytes and called at
/// [`xentry`] as [`lemma_x64_native`] says, reach a `ret` ([`xret`]) with
/// rax, the word of path slot 0 at r8 and the words at rcx the leftmost
/// match by tries (`fsim::find_answer`), on a subject shorter than
/// `usize::MAX`; every load the run makes reads inside its buffer, as
/// [`lemma_x64_native`] states. The C wiring owes what
/// [`lemma_x64_native`] names.
pub(crate) proof fn lemma_x64_native_find(
    os: Seq<Op>,
    p: Program,
    f: Find,
    tries: u32,
    heads: Seq<int>,
    lay: Seq<(int, int, int)>,
    fl: FindLay,
    mem: Mem,
    c0: Cm,
    e: Xm,
    ws: Seq<u32>,
    fs: Seq<super::super::check::Facts>,
    en: super::super::check::Env,
)
    requires
        super::super::check::cert(ws, a64_placed(os), fs, en.slots),
        super::super::check::entry(c0.m, en),
        xload::xspace(en),
        x64_code(os),
        nflags_ok(os),
        nwf_code(os),
        bases_code(os),
        within_code(os, p.width_spec() as int),
        native_find_code(a64_placed(os), p, f, tries, heads, lay, fl),
        mem_ok(mem, p),
        mem.subj.len() < usize::MAX,
        usize::MAX as int == m64() - 1,
        sane(c0, mem),
        c0.m.pc == 0,
        c0.m.x[6] == usize::MAX as int,
        c0.path == unset_path(mem.slots),
        xentry(c0, e, mem.slots),
    ensures
        exists|k: nat| #[trigger] xret(os, c0, mem, e, mem.slots, k) matches Some(c) && find_answer(
            p,
            mem.subj,
            c0.m.x[2],
            c0.out,
            c.r[0],
            xarray(c.stk, e.r[8], mem.slots)[0],
            xarray(c.stk, e.r[1], mem.slots),
        ),
        forall|k: nat| 1 <= k ==> #[trigger] xload::xload_at(os, c0, mem, e, en, k),
{
    lemma_x64_first(os);
    lemma_native_find(os, p, f, tries, heads, lay, fl, mem, c0);
    lemma_x64_native_loads(os, c0, mem, e, ws, fs, en);
    let k = choose|k: nat| #[trigger] nexec_c(os, c0, mem, k) matches Some(d) && 0 <= d.m.pc < os.len() && os[d.m.pc]
        == Op::Ret && find_answer(p, mem.subj, c0.m.x[2], c0.out, d.m.x[0], d.path[0], d.out);
    lemma_x64_returns(os, c0, mem, e, mem.slots, k);
    let d = nexec_c(os, c0, mem, k)->0;
    let c = xret(os, c0, mem, e, mem.slots, k)->0;
    assert(xarray(c.stk, e.r[8], mem.slots)[0] == d.path[0]);
    assert(xret(os, c0, mem, e, mem.slots, k) matches Some(c) && find_answer(
        p,
        mem.subj,
        c0.m.x[2],
        c0.out,
        c.r[0],
        xarray(c.stk, e.r[8], mem.slots)[0],
        xarray(c.stk, e.r[1], mem.slots),
    ));
}

} // verus!

#[cfg(test)]
mod tests {
    use super::{
        Bits, Cc, Op, Sse, X64, enc_into, xepi_exec, xpro_exec, xvfirst_exec, xvmask_exec,
        xvops_exec,
    };

    /// `i`'s bytes, by [`enc_into`] into a buffer with room for every
    /// form's (at most 9 bytes).
    pub(crate) fn enc_exec(i: X64) -> Vec<u8> {
        let mut out = Vec::with_capacity(16);
        enc_into(&mut out, i);
        out
    }

    /// Each form's bytes, written by hand from its row in the Intel SDM
    /// Vol. 2 opcode tables (cited per case) and the REX, ModRM and SIB
    /// layouts of Vol. 2A, 2.1-2.2. Registers: rax 0, rcx 1, rdx 2, rbx 3,
    /// rsi 6, rdi 7, r8-r15 8-15.
    #[test]
    fn encodings() {
        let cases: &[(X64, &[u8])] = &[
            // SDM Vol. 2A, ENDBR64: F3 0F 1E FA.
            (X64::Endbr64, &[0xF3, 0x0F, 0x1E, 0xFA]),
            // SDM Vol. 2B, RET: C3 (near return).
            (X64::Ret, &[0xC3]),
            // SDM Vol. 2A, JMP: E9 cd; rel32 -5, to itself.
            (
                X64::Jmp { rel: 0xFFFF_FFFB },
                &[0xE9, 0xFB, 0xFF, 0xFF, 0xFF],
            ),
            // SDM Vol. 2A, Jcc: 0F 84 cd (JE rel32), rel32 0x10.
            (
                X64::Jcc {
                    cc: Cc::E,
                    rel: 0x10,
                },
                &[0x0F, 0x84, 0x10, 0x00, 0x00, 0x00],
            ),
            // 0F 85 cd (JNE rel32), rel32 0x0102_0304.
            (
                X64::Jcc {
                    cc: Cc::Ne,
                    rel: 0x0102_0304,
                },
                &[0x0F, 0x85, 0x04, 0x03, 0x02, 0x01],
            ),
            // 0F 82 cd (JB), 0F 83 cd (JAE), 0F 86 cd (JBE), 0F 87 cd (JA).
            (X64::Jcc { cc: Cc::B, rel: 0 }, &[0x0F, 0x82, 0, 0, 0, 0]),
            (X64::Jcc { cc: Cc::Ae, rel: 0 }, &[0x0F, 0x83, 0, 0, 0, 0]),
            (X64::Jcc { cc: Cc::Be, rel: 0 }, &[0x0F, 0x86, 0, 0, 0, 0]),
            (
                X64::Jcc {
                    cc: Cc::A,
                    rel: 0xFFFF_FFFF,
                },
                &[0x0F, 0x87, 0xFF, 0xFF, 0xFF, 0xFF],
            ),
            // SDM Vol. 2B, MOV: REX.W + 89 /r (MOV r/m64, r64). mov rdi, rax:
            // REX.W 48, ModRM 11 000 111.
            (X64::MovRR { d: 7, s: 0 }, &[0x48, 0x89, 0xC7]),
            // mov r14, rdx: REX.W.B 49, ModRM 11 010 110.
            (X64::MovRR { d: 14, s: 2 }, &[0x49, 0x89, 0xD6]),
            // mov rdx, r14: REX.W.R 4C, ModRM 11 110 010.
            (X64::MovRR { d: 2, s: 14 }, &[0x4C, 0x89, 0xF2]),
            // SDM Vol. 2B, MOV: B8+rd id (MOV r32, imm32). mov r12d, 1: REX.B 41,
            // B8+4.
            (
                X64::MovImm32 { d: 12, imm: 1 },
                &[0x41, 0xBC, 0x01, 0x00, 0x00, 0x00],
            ),
            // mov ebx, 0x8000_0000: REX 40 (no bit set), B8+3.
            (
                X64::MovImm32 {
                    d: 3,
                    imm: 0x8000_0000,
                },
                &[0x40, 0xBB, 0x00, 0x00, 0x00, 0x80],
            ),
            // SDM Vol. 2B, MOVZX: 0F B6 /r (MOVZX r32, r/m8). movzx ebx, byte
            // [rdi + rdx]: REX 40, ModRM 00 011 100, SIB 00 010 111.
            (
                X64::MovzxLoad { d: 3, b: 7, x: 2 },
                &[0x40, 0x0F, 0xB6, 0x1C, 0x17],
            ),
            // movzx r12d, byte [r9 + r12]: REX.RXB 47, ModRM 00 100 100, SIB
            // 00 100 001.
            (
                X64::MovzxLoad { d: 12, b: 9, x: 12 },
                &[0x47, 0x0F, 0xB6, 0x24, 0x21],
            ),
            // movzx ebx, byte [r13 + rdx + 0]: a base of SIB.base 101 takes
            // mod 01 and a zero disp8 (Vol. 2A, Table 2-3, note 1): REX.B 41,
            // ModRM 01 011 100, SIB 00 010 101, disp8 00.
            (
                X64::MovzxLoad { d: 3, b: 13, x: 2 },
                &[0x41, 0x0F, 0xB6, 0x5C, 0x15, 0x00],
            ),
            // SDM Vol. 2A, ADD: REX.W + 83 /0 ib. add rdx, 1; add rdx, 16.
            (X64::AddImm8 { d: 2, imm: 1 }, &[0x48, 0x83, 0xC2, 0x01]),
            (X64::AddImm8 { d: 2, imm: 16 }, &[0x48, 0x83, 0xC2, 0x10]),
            // SDM Vol. 2B, SUB: REX.W + 83 /5 ib. sub r12, 1: REX.W.B 49, ModRM
            // 11 101 100.
            (X64::SubImm8 { d: 12, imm: 1 }, &[0x49, 0x83, 0xEC, 0x01]),
            // SUB: 83 /5 ib (SUB r/m32, imm8). sub r15d, 1: REX.B 41, ModRM
            // 11 101 111.
            (X64::SubImm8W { d: 15, imm: 1 }, &[0x41, 0x83, 0xEF, 0x01]),
            // SDM Vol. 2A, ADD: REX.W + 81 /0 id (ADD r/m64, imm32). add r10,
            // 0xFFF: REX.W.B 49, ModRM 11 000 010, id FF 0F 00 00.
            (
                X64::AddImm32 { d: 10, imm: 0xFFF },
                &[0x49, 0x81, 0xC2, 0xFF, 0x0F, 0x00, 0x00],
            ),
            // SDM Vol. 2B, SUB: REX.W + 81 /5 id (SUB r/m64, imm32). sub r15,
            // 0xFFF: REX.W.B 49, ModRM 11 101 111.
            (
                X64::SubImm32 { d: 15, imm: 0xFFF },
                &[0x49, 0x81, 0xEF, 0xFF, 0x0F, 0x00, 0x00],
            ),
            // SUB: 81 /5 id (SUB r/m32, imm32). sub r11d, 0xFFF: REX.B 41,
            // ModRM 11 101 011.
            (
                X64::SubImm32W { d: 11, imm: 0xFFF },
                &[0x41, 0x81, 0xEB, 0xFF, 0x0F, 0x00, 0x00],
            ),
            // SUB: REX.W + 29 /r (SUB r/m64, r64). sub r12, rdx: REX.W.B 49,
            // ModRM 11 010 100.
            (X64::SubRR { d: 12, s: 2 }, &[0x49, 0x29, 0xD4]),
            // SDM Vol. 2A, CMP: REX.W + 39 /r (CMP r/m64, r64). cmp rdx, rsi:
            // REX.W 48, ModRM 11 110 010.
            (X64::CmpRR { a: 2, b: 6 }, &[0x48, 0x39, 0xF2]),
            // CMP: 39 /r (CMP r/m32, r32). cmp r12d, r13d: REX.RB 45, ModRM 11
            // 101 100.
            (X64::CmpRRW { a: 12, b: 13 }, &[0x45, 0x39, 0xEC]),
            // CMP: REX.W + 83 /7 ib. cmp r12, 16: REX.W.B 49, ModRM 11 111 100;
            // cmp rax, -1: REX.W 48, ModRM 11 111 000, ib FF.
            (X64::CmpImm8 { a: 12, imm: 16 }, &[0x49, 0x83, 0xFC, 0x10]),
            (X64::CmpImm8 { a: 0, imm: 0xFF }, &[0x48, 0x83, 0xF8, 0xFF]),
            // CMP: 81 /7 id (CMP r/m32, imm32). cmp ebx, 0x7F: REX 40, ModRM 11
            // 111 011.
            (
                X64::CmpImm32W { a: 3, imm: 0x7F },
                &[0x40, 0x81, 0xFB, 0x7F, 0x00, 0x00, 0x00],
            ),
            // SDM Vol. 2B, TEST: REX.W + 85 /r (TEST r/m64, r64). test rdx,
            // rdx: REX.W 48, ModRM 11 010 010.
            (X64::TestR { a: 2 }, &[0x48, 0x85, 0xD2]),
            // test r12, r12 (`BrX` of x10): REX.W.R.B 4D, ModRM 11 100 100.
            (X64::TestR { a: 12 }, &[0x4D, 0x85, 0xE4]),
            // TEST: 85 /r (TEST r/m32, r32). test r11d, r11d: REX.RB 45, ModRM
            // 11 011 011.
            (X64::TestRW { a: 11 }, &[0x45, 0x85, 0xDB]),
            // SDM Vol. 2B, PUSH: 50+rd (PUSH r64), REX.B the register's fourth
            // bit (Vol. 2A, Table 3-1). push rbx: REX 40, 50+3; push r12:
            // REX.B 41, 50+4.
            (X64::Push { s: 3 }, &[0x40, 0x53]),
            (X64::Push { s: 12 }, &[0x41, 0x54]),
            // SDM Vol. 2B, POP: 58+rd (POP r64). pop r15: REX.B 41, 58+7; pop
            // rdi: REX 40, 58+7.
            (X64::Pop { d: 15 }, &[0x41, 0x5F]),
            (X64::Pop { d: 7 }, &[0x40, 0x5F]),
            // SDM Vol. 2B, MOV: REX.W + 89 /r (MOV r/m64, r64), r/m64 [base +
            // disp8] by mod 01 for a disp below 0x80, else [base + disp32] by
            // mod 10 (Vol. 2A, Table 2-2). mov [rcx + 8], rdx: REX.W 48,
            // ModRM 01 010 001, disp8 08.
            (
                X64::MovStore {
                    b: 1,
                    disp: 8,
                    s: 2,
                },
                &[0x48, 0x89, 0x51, 0x08],
            ),
            // mov [r8 + 0xF8], r12 (slot 31 of path): REX.W.R.B 4D, ModRM 10
            // 100 000, disp32 F8 00 00 00.
            (
                X64::MovStore {
                    b: 8,
                    disp: 0xF8,
                    s: 12,
                },
                &[0x4D, 0x89, 0xA0, 0xF8, 0x00, 0x00, 0x00],
            ),
            // mov [rsp + 24], rdx (x17's spill slot): REX.W 48, ModRM 01 010
            // 100 (a SIB), SIB 00 100 100 (no index, base rsp; Vol. 2A, Table
            // 2-3), disp8 18.
            (
                X64::MovStore {
                    b: 4,
                    disp: 24,
                    s: 2,
                },
                &[0x48, 0x89, 0x54, 0x24, 0x18],
            ),
            // mov [rsp + 0x80], rdx: the first disp32, ModRM 10 010 100, SIB
            // 24, disp32 80 00 00 00.
            (
                X64::MovStore {
                    b: 4,
                    disp: 0x80,
                    s: 2,
                },
                &[0x48, 0x89, 0x94, 0x24, 0x80, 0x00, 0x00, 0x00],
            ),
            // MOV: REX.W + 8B /r (MOV r64, r/m64). mov rbx, [r8 + 16]: REX.W.B
            // 49, ModRM 01 011 000, disp8 10.
            (
                X64::MovLoad {
                    d: 3,
                    b: 8,
                    disp: 16,
                },
                &[0x49, 0x8B, 0x58, 0x10],
            ),
            // mov r13, [r8 + 0]: REX.W.R.B 4D, ModRM 01 101 000, a zero disp8.
            (
                X64::MovLoad {
                    d: 13,
                    b: 8,
                    disp: 0,
                },
                &[0x4D, 0x8B, 0x68, 0x00],
            ),
            // mov rbp, [r13 + 0x7F]: the last disp8, ModRM 01 101 101 (with
            // mod 01, rm 101 is the base, not rip; Table 2-2).
            (
                X64::MovLoad {
                    d: 5,
                    b: 13,
                    disp: 0x7F,
                },
                &[0x49, 0x8B, 0x6D, 0x7F],
            ),
            // mov rax, [rdx + 0x1000]: ModRM 10 000 010, disp32.
            (
                X64::MovLoad {
                    d: 0,
                    b: 2,
                    disp: 0x1000,
                },
                &[0x48, 0x8B, 0x82, 0x00, 0x10, 0x00, 0x00],
            ),
            // An rsp or r12 base: ModRM.rm 100 means a SIB (Vol. 2A, Table
            // 2-2); SIB scale 00, index 100 with REX.X clear (none) and base
            // 100 (Table 2-3), 24. mov r15, [rsp + 16]: REX.W.R 4C, ModRM 01
            // 111 100, SIB 24, disp8 10.
            (
                X64::MovLoad {
                    d: 15,
                    b: 4,
                    disp: 16,
                },
                &[0x4C, 0x8B, 0x7C, 0x24, 0x10],
            ),
            // mov rcx, [r12 + 8]: REX.W.B 49, ModRM 01 001 100, SIB 24 (base
            // 100 and REX.B, r12), disp8 08.
            (
                X64::MovLoad {
                    d: 1,
                    b: 12,
                    disp: 8,
                },
                &[0x49, 0x8B, 0x4C, 0x24, 0x08],
            ),
        ];
        for (i, want) in cases {
            assert_eq!(enc_exec(*i), *want, "{i:?}");
        }
    }

    /// `i`'s layout, one name for each way [`enc`](super::enc) lays a form
    /// out (a `jcc` by its condition, a byte or word load by its addressing
    /// form), with its register fields. The match is exhaustive, so a form
    /// added to the model does not build here until it is named; named and
    /// listed in [`encodings_are_the_assembler_s`]'s layouts, that test
    /// fails until it has a case.
    fn layout(i: X64) -> (&'static str, Vec<u8>) {
        match i {
            X64::Endbr64 => ("endbr64", vec![]),
            X64::Ret => ("ret", vec![]),
            X64::Jmp { .. } => ("jmp rel32", vec![]),
            X64::Jcc { cc, .. } => (
                match cc {
                    Cc::B => "jb rel32",
                    Cc::Ae => "jae rel32",
                    Cc::E => "je rel32",
                    Cc::Ne => "jne rel32",
                    Cc::Be => "jbe rel32",
                    Cc::A => "ja rel32",
                },
                vec![],
            ),
            X64::MovRR { d, s } => ("mov r64, r64", vec![d, s]),
            X64::MovImm32 { d, .. } => ("mov r32, imm32", vec![d]),
            X64::MovzxLoad { d, b, x } => (
                if b % 8 == 5 {
                    "movzx r32, [b + x + disp8 0]"
                } else {
                    "movzx r32, [b + x]"
                },
                vec![d, b, x],
            ),
            X64::AddImm8 { d, .. } => ("add r64, imm8", vec![d]),
            X64::SubImm8 { d, .. } => ("sub r64, imm8", vec![d]),
            X64::SubImm8W { d, .. } => ("sub r32, imm8", vec![d]),
            X64::AddImm32 { d, .. } => ("add r64, imm32", vec![d]),
            X64::SubImm32 { d, .. } => ("sub r64, imm32", vec![d]),
            X64::SubImm32W { d, .. } => ("sub r32, imm32", vec![d]),
            X64::SubRR { d, s } => ("sub r64, r64", vec![d, s]),
            X64::CmpRR { a, b } => ("cmp r64, r64", vec![a, b]),
            X64::CmpRRW { a, b } => ("cmp r32, r32", vec![a, b]),
            X64::CmpImm8 { a, .. } => ("cmp r64, imm8", vec![a]),
            X64::CmpImm32W { a, .. } => ("cmp r32, imm32", vec![a]),
            X64::TestR { a } => ("test r64, r64", vec![a]),
            X64::TestRW { a } => ("test r32, r32", vec![a]),
            X64::Push { s } => ("push r64", vec![s]),
            X64::Pop { d } => ("pop r64", vec![d]),
            X64::MovStore { b, s, disp } => (
                match (b % 8 == 4, disp < 0x80) {
                    (true, true) => "mov [sib b + disp8], r64",
                    (true, false) => "mov [sib b + disp32], r64",
                    (false, true) => "mov [b + disp8], r64",
                    (false, false) => "mov [b + disp32], r64",
                },
                vec![b, s],
            ),
            X64::MovLoad { d, b, disp } => (
                match (b % 8 == 4, disp < 0x80) {
                    (true, true) => "mov r64, [sib b + disp8]",
                    (true, false) => "mov r64, [sib b + disp32]",
                    (false, true) => "mov r64, [b + disp8]",
                    (false, false) => "mov r64, [b + disp32]",
                },
                vec![d, b],
            ),
            X64::Bits { i } => match i {
                Bits::Tzcnt { d, s } => ("tzcnt r64, r64", vec![d, s]),
                Bits::ShrImm8 { d, .. } => ("shr r64, imm8", vec![d]),
                Bits::AddRR { d, s } => ("add r64, r64", vec![d, s]),
                Bits::AndImm8 { d, .. } => ("and r64, imm8", vec![d]),
            },
            X64::Sse { i } => match i {
                Sse::Movdqa { d, s } => ("movdqa", vec![d, s]),
                Sse::Psrlw { d, .. } => ("psrlw", vec![d]),
                Sse::Pand { d, s } => ("pand", vec![d, s]),
                Sse::Packuswb { d, s } => ("packuswb", vec![d, s]),
                Sse::Pcmpeqb { d, s } => ("pcmpeqb", vec![d, s]),
                Sse::MovqRX { d, s } => ("movq r64, xmm", vec![d, s]),
                Sse::MovdquBX { d, b, x } => ("movdqu xmm, [b + x]", vec![d, b, x]),
                Sse::MovdquBD { d, b, .. } => ("movdqu xmm, [b + disp32]", vec![d, b]),
                Sse::Psubb { d, s } => ("psubb", vec![d, s]),
                Sse::Pmaxub { d, s } => ("pmaxub", vec![d, s]),
                Sse::Por { d, s } => ("por", vec![d, s]),
            },
        }
    }

    /// Each form's bytes against an assembler's: every case below was
    /// assembled by Apple clang 17.0.0 (clang-1700.6.4.2, LLVM's integrated
    /// assembler) with `clang -target x86_64-unknown-linux-gnu -c`, Intel
    /// syntax, and its bytes recorded from `llvm-objdump -d` (2026-11-06;
    /// the imm32 `add`/`sub` and rsp- and r12-based store cases 2026-11-07).
    /// The word `mov` cases were assembled again by GNU as 2.47 (`as
    /// --64`, Intel syntax) and recorded from GNU objdump (2026-11-18),
    /// when the model took a disp8 below 0x80 (#1265): `{disp8}` keeps a
    /// zero disp8 the assembler would drop.
    /// The source is the comment above each case. `{rex}` makes the
    /// assembler keep a REX with no bit set, which the model always writes
    /// (`rex`), and `{disp32}` a 32-bit displacement or rel32 where it
    /// would pick a shorter one; `.` is the instruction's own address (a
    /// label on its line in the source). Every layout of [`layout`] has a
    /// case, and every register field of each a case with a register below
    /// 8 and one at 8 or above (REX.R, REX.X and REX.B clear and set),
    /// which takes in rsp and r12 as a SIB base, rbp and r13 as the base of
    /// the mod 01 form, and the 66 and F3 prefixes before the REX. The
    /// assembler encodes `cmp eax, imm32` by its short form (3D) and an
    /// immediate that fits a byte by 83, so the 81 /7, /0 and /5 cases name
    /// another register and a wider immediate; the model's other encodings of the
    /// same layout differ from these only in those fields.
    #[test]
    fn encodings_are_the_assembler_s() {
        // One case a line, as the assembler's listing has them.
        #[rustfmt::skip]
        let cases: &[(X64, &str)] = &[
            // endbr64
            (X64::Endbr64, "f3 0f 1e fa"),
            // ret
            (X64::Ret, "c3"),
            // {disp32} jmp .+0
            (X64::Jmp { rel: 0xFFFF_FFFB }, "e9 fb ff ff ff"),
            // {disp32} jmp .+0x10208
            (X64::Jmp { rel: 0x0001_0203 }, "e9 03 02 01 00"),
            // {disp32} jb .+6
            (X64::Jcc { cc: Cc::B, rel: 0 }, "0f 82 00 00 00 00"),
            // {disp32} jae .+0x16
            (X64::Jcc { cc: Cc::Ae, rel: 0x10 }, "0f 83 10 00 00 00"),
            // {disp32} je .-0x100
            (X64::Jcc { cc: Cc::E, rel: 0xFFFF_FEFA }, "0f 84 fa fe ff ff"),
            // {disp32} jne .+0x0102030A
            (X64::Jcc { cc: Cc::Ne, rel: 0x0102_0304 }, "0f 85 04 03 02 01"),
            // {disp32} jbe .+5
            (X64::Jcc { cc: Cc::Be, rel: 0xFFFF_FFFF }, "0f 86 ff ff ff ff"),
            // {disp32} ja .+0x86
            (X64::Jcc { cc: Cc::A, rel: 0x80 }, "0f 87 80 00 00 00"),
            // mov rdi, rax
            (X64::MovRR { d: 7, s: 0 }, "48 89 c7"),
            // mov r14, rdx
            (X64::MovRR { d: 14, s: 2 }, "49 89 d6"),
            // mov rdx, r14
            (X64::MovRR { d: 2, s: 14 }, "4c 89 f2"),
            // mov r9, r12
            (X64::MovRR { d: 9, s: 12 }, "4d 89 e1"),
            // mov rbp, rsp
            (X64::MovRR { d: 5, s: 4 }, "48 89 e5"),
            // mov r12d, 1
            (X64::MovImm32 { d: 12, imm: 1 }, "41 bc 01 00 00 00"),
            // {rex} mov ebx, 0x80000000
            (X64::MovImm32 { d: 3, imm: 0x8000_0000 }, "40 bb 00 00 00 80"),
            // {rex} mov eax, 0xffffffff
            (X64::MovImm32 { d: 0, imm: 0xFFFF_FFFF }, "40 b8 ff ff ff ff"),
            // mov r15d, 0x12345678
            (X64::MovImm32 { d: 15, imm: 0x1234_5678 }, "41 bf 78 56 34 12"),
            // {rex} movzx ebx, byte ptr [rdi + rdx]
            (X64::MovzxLoad { d: 3, b: 7, x: 2 }, "40 0f b6 1c 17"),
            // movzx r12d, byte ptr [r9 + r12]
            (X64::MovzxLoad { d: 12, b: 9, x: 12 }, "47 0f b6 24 21"),
            // movzx ebx, byte ptr [r13 + rdx]
            (X64::MovzxLoad { d: 3, b: 13, x: 2 }, "41 0f b6 5c 15 00"),
            // {rex} movzx eax, byte ptr [rbp + rcx]
            (X64::MovzxLoad { d: 0, b: 5, x: 1 }, "40 0f b6 44 0d 00"),
            // movzx r10d, byte ptr [rbp + r9]
            (X64::MovzxLoad { d: 10, b: 5, x: 9 }, "46 0f b6 54 0d 00"),
            // movzx r9d, byte ptr [rsp + rdx]
            (X64::MovzxLoad { d: 9, b: 4, x: 2 }, "44 0f b6 0c 14"),
            // movzx ecx, byte ptr [r12 + r8]
            (X64::MovzxLoad { d: 1, b: 12, x: 8 }, "43 0f b6 0c 04"),
            // movzx esi, byte ptr [rax + r15]
            (X64::MovzxLoad { d: 6, b: 0, x: 15 }, "42 0f b6 34 38"),
            // add rdx, 1
            (X64::AddImm8 { d: 2, imm: 1 }, "48 83 c2 01"),
            // add rdx, 16
            (X64::AddImm8 { d: 2, imm: 16 }, "48 83 c2 10"),
            // add r13, -1
            (X64::AddImm8 { d: 13, imm: 0xFF }, "49 83 c5 ff"),
            // add rsp, 8
            (X64::AddImm8 { d: 4, imm: 8 }, "48 83 c4 08"),
            // add rax, 0x7f
            (X64::AddImm8 { d: 0, imm: 0x7F }, "48 83 c0 7f"),
            // sub r12, 1
            (X64::SubImm8 { d: 12, imm: 1 }, "49 83 ec 01"),
            // sub rsp, 8
            (X64::SubImm8 { d: 4, imm: 8 }, "48 83 ec 08"),
            // sub rax, -128
            (X64::SubImm8 { d: 0, imm: 0x80 }, "48 83 e8 80"),
            // sub rdi, 0x10
            (X64::SubImm8 { d: 7, imm: 0x10 }, "48 83 ef 10"),
            // sub r15d, 1
            (X64::SubImm8W { d: 15, imm: 1 }, "41 83 ef 01"),
            // {rex} sub ebx, -1
            (X64::SubImm8W { d: 3, imm: 0xFF }, "40 83 eb ff"),
            // {rex} sub eax, 0x30
            (X64::SubImm8W { d: 0, imm: 0x30 }, "40 83 e8 30"),
            // add r10, 0xfff
            (X64::AddImm32 { d: 10, imm: 0xFFF }, "49 81 c2 ff 0f 00 00"),
            // add rdx, 0x80
            (X64::AddImm32 { d: 2, imm: 0x80 }, "48 81 c2 80 00 00 00"),
            // add rbx, 0x7fffffff
            (X64::AddImm32 { d: 3, imm: 0x7FFF_FFFF }, "48 81 c3 ff ff ff 7f"),
            // add r13, -0x1000
            (X64::AddImm32 { d: 13, imm: 0xFFFF_F000 }, "49 81 c5 00 f0 ff ff"),
            // sub r15, 0xfff
            (X64::SubImm32 { d: 15, imm: 0xFFF }, "49 81 ef ff 0f 00 00"),
            // sub rbx, 0x80
            (X64::SubImm32 { d: 3, imm: 0x80 }, "48 81 eb 80 00 00 00"),
            // sub r14, -0x80000000
            (X64::SubImm32 { d: 14, imm: 0x8000_0000 }, "49 81 ee 00 00 00 80"),
            // sub rcx, 0x100
            (X64::SubImm32 { d: 1, imm: 0x100 }, "48 81 e9 00 01 00 00"),
            // sub r11d, 0xfff
            (X64::SubImm32W { d: 11, imm: 0xFFF }, "41 81 eb ff 0f 00 00"),
            // {rex} sub esi, 0x80
            (X64::SubImm32W { d: 6, imm: 0x80 }, "40 81 ee 80 00 00 00"),
            // {rex} sub edx, 0x80000001
            (X64::SubImm32W { d: 2, imm: 0x8000_0001 }, "40 81 ea 01 00 00 80"),
            // sub r12d, 0x200
            (X64::SubImm32W { d: 12, imm: 0x200 }, "41 81 ec 00 02 00 00"),
            // sub r12, rdx
            (X64::SubRR { d: 12, s: 2 }, "49 29 d4"),
            // sub rdx, r12
            (X64::SubRR { d: 2, s: 12 }, "4c 29 e2"),
            // sub r9, r10
            (X64::SubRR { d: 9, s: 10 }, "4d 29 d1"),
            // sub rax, rdi
            (X64::SubRR { d: 0, s: 7 }, "48 29 f8"),
            // cmp rdx, rsi
            (X64::CmpRR { a: 2, b: 6 }, "48 39 f2"),
            // cmp r12, r8
            (X64::CmpRR { a: 12, b: 8 }, "4d 39 c4"),
            // cmp rcx, r15
            (X64::CmpRR { a: 1, b: 15 }, "4c 39 f9"),
            // cmp rsp, rax
            (X64::CmpRR { a: 4, b: 0 }, "48 39 c4"),
            // cmp r12d, r13d
            (X64::CmpRRW { a: 12, b: 13 }, "45 39 ec"),
            // {rex} cmp ebx, edx
            (X64::CmpRRW { a: 3, b: 2 }, "40 39 d3"),
            // cmp eax, r9d
            (X64::CmpRRW { a: 0, b: 9 }, "44 39 c8"),
            // cmp r10d, ecx
            (X64::CmpRRW { a: 10, b: 1 }, "41 39 ca"),
            // cmp r12, 16
            (X64::CmpImm8 { a: 12, imm: 16 }, "49 83 fc 10"),
            // cmp rax, -1
            (X64::CmpImm8 { a: 0, imm: 0xFF }, "48 83 f8 ff"),
            // cmp rbp, 1
            (X64::CmpImm8 { a: 5, imm: 1 }, "48 83 fd 01"),
            // cmp r11, 0x7f
            (X64::CmpImm8 { a: 11, imm: 0x7F }, "49 83 fb 7f"),
            // {rex} cmp ebx, 0x1234
            (X64::CmpImm32W { a: 3, imm: 0x1234 }, "40 81 fb 34 12 00 00"),
            // cmp r12d, 0x80000000
            (X64::CmpImm32W { a: 12, imm: 0x8000_0000 }, "41 81 fc 00 00 00 80"),
            // cmp r9d, 0x100
            (X64::CmpImm32W { a: 9, imm: 0x100 }, "41 81 f9 00 01 00 00"),
            // test rdx, rdx
            (X64::TestR { a: 2 }, "48 85 d2"),
            // test r12, r12
            (X64::TestR { a: 12 }, "4d 85 e4"),
            // test rax, rax
            (X64::TestR { a: 0 }, "48 85 c0"),
            // test rbp, rbp
            (X64::TestR { a: 5 }, "48 85 ed"),
            // test r11d, r11d
            (X64::TestRW { a: 11 }, "45 85 db"),
            // {rex} test ebx, ebx
            (X64::TestRW { a: 3 }, "40 85 db"),
            // test r8d, r8d
            (X64::TestRW { a: 8 }, "45 85 c0"),
            // {rex} test esp, esp
            (X64::TestRW { a: 4 }, "40 85 e4"),
            // {rex} push rbx
            (X64::Push { s: 3 }, "40 53"),
            // push r12
            (X64::Push { s: 12 }, "41 54"),
            // {rex} push rbp
            (X64::Push { s: 5 }, "40 55"),
            // push r15
            (X64::Push { s: 15 }, "41 57"),
            // {rex} push rax
            (X64::Push { s: 0 }, "40 50"),
            // pop r15
            (X64::Pop { d: 15 }, "41 5f"),
            // {rex} pop rdi
            (X64::Pop { d: 7 }, "40 5f"),
            // pop r13
            (X64::Pop { d: 13 }, "41 5d"),
            // {rex} pop rbx
            (X64::Pop { d: 3 }, "40 5b"),
            // {disp8} mov qword ptr [rcx + 8], rdx
            (X64::MovStore { b: 1, disp: 8, s: 2 }, "48 89 51 08"),
            // {disp32} mov qword ptr [r8 + 0xf8], r12
            (X64::MovStore { b: 8, disp: 0xF8, s: 12 }, "4d 89 a0 f8 00 00 00"),
            // {disp8} mov qword ptr [rbp + 0], rax
            (X64::MovStore { b: 5, disp: 0, s: 0 }, "48 89 45 00"),
            // {disp32} mov qword ptr [r13 - 8], r15
            (X64::MovStore { b: 13, disp: 0xFFFF_FFF8, s: 15 }, "4d 89 bd f8 ff ff ff"),
            // {disp8} mov qword ptr [rax + 0x10], rsp
            (X64::MovStore { b: 0, disp: 0x10, s: 4 }, "48 89 60 10"),
            // {disp8} mov qword ptr [r9 + 0x7f], r11
            (X64::MovStore { b: 9, disp: 0x7F, s: 11 }, "4d 89 59 7f"),
            // {disp8} mov qword ptr [rsp + 0x18], rdx
            (X64::MovStore { b: 4, disp: 0x18, s: 2 }, "48 89 54 24 18"),
            // {disp8} mov qword ptr [rsp + 0], r10
            (X64::MovStore { b: 4, disp: 0, s: 10 }, "4c 89 54 24 00"),
            // {disp8} mov qword ptr [r12 + 8], rbx
            (X64::MovStore { b: 12, disp: 8, s: 3 }, "49 89 5c 24 08"),
            // {disp32} mov qword ptr [r12 - 0x10], r15
            (X64::MovStore { b: 12, disp: 0xFFFF_FFF0, s: 15 }, "4d 89 bc 24 f0 ff ff ff"),
            // {disp32} mov qword ptr [rsp + 0x100], rdi
            (X64::MovStore { b: 4, disp: 0x100, s: 7 }, "48 89 bc 24 00 01 00 00"),
            // {disp32} mov qword ptr [rsp + 0x80], rdx
            (X64::MovStore { b: 4, disp: 0x80, s: 2 }, "48 89 94 24 80 00 00 00"),
            // {disp8} mov rbx, qword ptr [r8 + 0x10]
            (X64::MovLoad { d: 3, b: 8, disp: 0x10 }, "49 8b 58 10"),
            // {disp8} mov r13, qword ptr [r8 + 0]
            (X64::MovLoad { d: 13, b: 8, disp: 0 }, "4d 8b 68 00"),
            // {disp8} mov r15, qword ptr [rsp + 0x10]
            (X64::MovLoad { d: 15, b: 4, disp: 0x10 }, "4c 8b 7c 24 10"),
            // {disp8} mov rcx, qword ptr [r12 + 8]
            (X64::MovLoad { d: 1, b: 12, disp: 8 }, "49 8b 4c 24 08"),
            // {disp32} mov rax, qword ptr [rbp + 0x100]
            (X64::MovLoad { d: 0, b: 5, disp: 0x100 }, "48 8b 85 00 01 00 00"),
            // {disp32} mov rsi, qword ptr [r13 - 0x10]
            (X64::MovLoad { d: 6, b: 13, disp: 0xFFFF_FFF0 }, "49 8b b5 f0 ff ff ff"),
            // {disp8} mov rdx, qword ptr [rsp + 0x38]
            (X64::MovLoad { d: 2, b: 4, disp: 0x38 }, "48 8b 54 24 38"),
            // {disp8} mov rbp, qword ptr [r13 + 0x7f]
            (X64::MovLoad { d: 5, b: 13, disp: 0x7F }, "49 8b 6d 7f"),
            // {disp32} mov r10, qword ptr [rcx + 0x80]
            (X64::MovLoad { d: 10, b: 1, disp: 0x80 }, "4c 8b 91 80 00 00 00"),
            // {disp32} mov qword ptr [rdx + 0x200], rcx
            (X64::MovStore { b: 2, disp: 0x200, s: 1 }, "48 89 8a 00 02 00 00"),
            // {disp8} mov rdi, qword ptr [rsi + 0x20]
            (X64::MovLoad { d: 7, b: 6, disp: 0x20 }, "48 8b 7e 20"),
            // {disp32} mov r9, qword ptr [rsp + 0x88]
            (X64::MovLoad { d: 9, b: 4, disp: 0x88 }, "4c 8b 8c 24 88 00 00 00"),
            // {disp32} mov rax, qword ptr [r12 + 0x400]
            (X64::MovLoad { d: 0, b: 12, disp: 0x400 }, "49 8b 84 24 00 04 00 00"),
            // tzcnt r12, rbx
            (X64::Bits { i: Bits::Tzcnt { d: 12, s: 3 } }, "f3 4c 0f bc e3"),
            // tzcnt rax, r15
            (X64::Bits { i: Bits::Tzcnt { d: 0, s: 15 } }, "f3 49 0f bc c7"),
            // tzcnt rbp, r10
            (X64::Bits { i: Bits::Tzcnt { d: 5, s: 10 } }, "f3 49 0f bc ea"),
            // tzcnt r9, rsp
            (X64::Bits { i: Bits::Tzcnt { d: 9, s: 4 } }, "f3 4c 0f bc cc"),
            // shr rbp, 2
            (X64::Bits { i: Bits::ShrImm8 { d: 5, imm: 2 } }, "48 c1 ed 02"),
            // shr r12, 63
            (X64::Bits { i: Bits::ShrImm8 { d: 12, imm: 63 } }, "49 c1 ec 3f"),
            // shr rax, 4
            (X64::Bits { i: Bits::ShrImm8 { d: 0, imm: 4 } }, "48 c1 e8 04"),
            // shr r14, 0x40
            (X64::Bits { i: Bits::ShrImm8 { d: 14, imm: 0x40 } }, "49 c1 ee 40"),
            // add rdx, rbp
            (X64::Bits { i: Bits::AddRR { d: 2, s: 5 } }, "48 01 ea"),
            // add r12, r9
            (X64::Bits { i: Bits::AddRR { d: 12, s: 9 } }, "4d 01 cc"),
            // add rax, r12
            (X64::Bits { i: Bits::AddRR { d: 0, s: 12 } }, "4c 01 e0"),
            // add r10, rcx
            (X64::Bits { i: Bits::AddRR { d: 10, s: 1 } }, "49 01 ca"),
            // The `and` cases were assembled by GNU as 2.47 (`as --64`,
            // Intel syntax) and recorded from GNU objdump (2026-12-03,
            // BT-link S0, #2185).
            // and rbx, 7
            (X64::Bits { i: Bits::AndImm8 { d: 3, imm: 7 } }, "48 83 e3 07"),
            // and r10, 7
            (X64::Bits { i: Bits::AndImm8 { d: 10, imm: 7 } }, "49 83 e2 07"),
            // and rax, 0x7f
            (X64::Bits { i: Bits::AndImm8 { d: 0, imm: 0x7F } }, "48 83 e0 7f"),
            // and r15, -1
            (X64::Bits { i: Bits::AndImm8 { d: 15, imm: 0xFF } }, "49 83 e7 ff"),
            // {rex} movdqa xmm5, xmm4
            (X64::Sse { i: Sse::Movdqa { d: 5, s: 4 } }, "66 40 0f 6f ec"),
            // movdqa xmm9, xmm2
            (X64::Sse { i: Sse::Movdqa { d: 9, s: 2 } }, "66 44 0f 6f ca"),
            // movdqa xmm2, xmm14
            (X64::Sse { i: Sse::Movdqa { d: 2, s: 14 } }, "66 41 0f 6f d6"),
            // movdqa xmm15, xmm11
            (X64::Sse { i: Sse::Movdqa { d: 15, s: 11 } }, "66 45 0f 6f fb"),
            // {rex} psrlw xmm5, 4
            (X64::Sse { i: Sse::Psrlw { d: 5, imm: 4 } }, "66 40 0f 71 d5 04"),
            // psrlw xmm13, 3
            (X64::Sse { i: Sse::Psrlw { d: 13, imm: 3 } }, "66 41 0f 71 d5 03"),
            // {rex} psrlw xmm2, 0xff
            (X64::Sse { i: Sse::Psrlw { d: 2, imm: 0xFF } }, "66 40 0f 71 d2 ff"),
            // {rex} pand xmm5, xmm2
            (X64::Sse { i: Sse::Pand { d: 5, s: 2 } }, "66 40 0f db ea"),
            // pand xmm12, xmm6
            (X64::Sse { i: Sse::Pand { d: 12, s: 6 } }, "66 44 0f db e6"),
            // pand xmm3, xmm13
            (X64::Sse { i: Sse::Pand { d: 3, s: 13 } }, "66 41 0f db dd"),
            // {rex} packuswb xmm5, xmm6
            (X64::Sse { i: Sse::Packuswb { d: 5, s: 6 } }, "66 40 0f 67 ee"),
            // packuswb xmm8, xmm9
            (X64::Sse { i: Sse::Packuswb { d: 8, s: 9 } }, "66 45 0f 67 c1"),
            // {rex} pcmpeqb xmm4, xmm6
            (X64::Sse { i: Sse::Pcmpeqb { d: 4, s: 6 } }, "66 40 0f 74 e6"),
            // pcmpeqb xmm11, xmm0
            (X64::Sse { i: Sse::Pcmpeqb { d: 11, s: 0 } }, "66 44 0f 74 d8"),
            // pcmpeqb xmm1, xmm10
            (X64::Sse { i: Sse::Pcmpeqb { d: 1, s: 10 } }, "66 41 0f 74 ca"),
            // movq r12, xmm5
            (X64::Sse { i: Sse::MovqRX { d: 12, s: 5 } }, "66 49 0f 7e ec"),
            // movq rax, xmm10
            (X64::Sse { i: Sse::MovqRX { d: 0, s: 10 } }, "66 4c 0f 7e d0"),
            // movq r9, xmm14
            (X64::Sse { i: Sse::MovqRX { d: 9, s: 14 } }, "66 4d 0f 7e f1"),
            // movq rbx, xmm1
            (X64::Sse { i: Sse::MovqRX { d: 3, s: 1 } }, "66 48 0f 7e cb"),
            // {rex} movdqu xmm0, xmmword ptr [rax + rdx]
            (X64::Sse { i: Sse::MovdquBX { d: 0, b: 0, x: 2 } }, "f3 40 0f 6f 04 10"),
            // movdqu xmm9, xmmword ptr [r8 + r10]
            (X64::Sse { i: Sse::MovdquBX { d: 9, b: 8, x: 10 } }, "f3 47 0f 6f 0c 10"),
            // movdqu xmm3, xmmword ptr [r12 + rcx]
            (X64::Sse { i: Sse::MovdquBX { d: 3, b: 12, x: 1 } }, "f3 41 0f 6f 1c 0c"),
            // movdqu xmm15, xmmword ptr [rsp + r13]
            (X64::Sse { i: Sse::MovdquBX { d: 15, b: 4, x: 13 } }, "f3 46 0f 6f 3c 2c"),
            // movdqu xmm1, xmmword ptr [rdi + r15]
            (X64::Sse { i: Sse::MovdquBX { d: 1, b: 7, x: 15 } }, "f3 42 0f 6f 0c 3f"),
            // {rex} {disp32} movdqu xmm0, xmmword ptr [rdi + 0x10]
            (X64::Sse { i: Sse::MovdquBD { d: 0, b: 7, disp: 0x10 } }, "f3 40 0f 6f 87 10 00 00 00"),
            // {disp32} movdqu xmm12, xmmword ptr [r10 + 0x100]
            (X64::Sse { i: Sse::MovdquBD { d: 12, b: 10, disp: 0x100 } }, "f3 45 0f 6f a2 00 01 00 00"),
            // {disp32} movdqu xmm5, xmmword ptr [r13 - 16]
            (X64::Sse { i: Sse::MovdquBD { d: 5, b: 13, disp: 0xFFFF_FFF0 } }, "f3 41 0f 6f ad f0 ff ff ff"),
            // {rex} {disp32} movdqu xmm2, xmmword ptr [rbp + 0]
            (X64::Sse { i: Sse::MovdquBD { d: 2, b: 5, disp: 0 } }, "f3 40 0f 6f 95 00 00 00 00"),
            // {rex} psubb xmm1, xmm0
            (X64::Sse { i: Sse::Psubb { d: 1, s: 0 } }, "66 40 0f f8 c8"),
            // psubb xmm10, xmm3
            (X64::Sse { i: Sse::Psubb { d: 10, s: 3 } }, "66 44 0f f8 d3"),
            // psubb xmm4, xmm15
            (X64::Sse { i: Sse::Psubb { d: 4, s: 15 } }, "66 41 0f f8 e7"),
            // {rex} pmaxub xmm1, xmm7
            (X64::Sse { i: Sse::Pmaxub { d: 1, s: 7 } }, "66 40 0f de cf"),
            // pmaxub xmm14, xmm2
            (X64::Sse { i: Sse::Pmaxub { d: 14, s: 2 } }, "66 44 0f de f2"),
            // pmaxub xmm6, xmm8
            (X64::Sse { i: Sse::Pmaxub { d: 6, s: 8 } }, "66 41 0f de f0"),
            // {rex} por xmm4, xmm1
            (X64::Sse { i: Sse::Por { d: 4, s: 1 } }, "66 40 0f eb e1"),
            // por xmm13, xmm12
            (X64::Sse { i: Sse::Por { d: 13, s: 12 } }, "66 45 0f eb ec"),
            // por xmm7, xmm9
            (X64::Sse { i: Sse::Por { d: 7, s: 9 } }, "66 41 0f eb f9"),
        ];
        // Each layout's register fields seen below 8 and at 8 or above.
        let mut seen: std::collections::BTreeMap<&str, Vec<[bool; 2]>> =
            std::collections::BTreeMap::new();
        for (i, want) in cases {
            let want: Vec<u8> = want
                .split(' ')
                .map(|b| u8::from_str_radix(b, 16).unwrap())
                .collect();
            assert_eq!(enc_exec(*i), want, "{i:?}");
            let (name, regs) = layout(*i);
            let fields = seen
                .entry(name)
                .or_insert_with(|| vec![[false; 2]; regs.len()]);
            for (f, r) in fields.iter_mut().zip(regs) {
                f[usize::from(r >= 8)] = true;
            }
        }
        // The layouts, each named once by an instance of it, one a line.
        #[rustfmt::skip]
        let layouts = [
            X64::Endbr64,
            X64::Ret,
            X64::Jmp { rel: 0 },
            X64::Jcc { cc: Cc::B, rel: 0 },
            X64::Jcc { cc: Cc::Ae, rel: 0 },
            X64::Jcc { cc: Cc::E, rel: 0 },
            X64::Jcc { cc: Cc::Ne, rel: 0 },
            X64::Jcc { cc: Cc::Be, rel: 0 },
            X64::Jcc { cc: Cc::A, rel: 0 },
            X64::MovRR { d: 0, s: 0 },
            X64::MovImm32 { d: 0, imm: 0 },
            X64::MovzxLoad { d: 0, b: 0, x: 0 },
            X64::MovzxLoad { d: 0, b: 5, x: 0 },
            X64::AddImm8 { d: 0, imm: 0 },
            X64::SubImm8 { d: 0, imm: 0 },
            X64::SubImm8W { d: 0, imm: 0 },
            X64::AddImm32 { d: 0, imm: 0 },
            X64::SubImm32 { d: 0, imm: 0 },
            X64::SubImm32W { d: 0, imm: 0 },
            X64::SubRR { d: 0, s: 0 },
            X64::CmpRR { a: 0, b: 0 },
            X64::CmpRRW { a: 0, b: 0 },
            X64::CmpImm8 { a: 0, imm: 0 },
            X64::CmpImm32W { a: 0, imm: 0 },
            X64::TestR { a: 0 },
            X64::TestRW { a: 0 },
            X64::Push { s: 0 },
            X64::Pop { d: 0 },
            X64::MovStore { b: 0, disp: 0, s: 0 },
            X64::MovStore { b: 0, disp: 0x80, s: 0 },
            X64::MovStore { b: 4, disp: 0, s: 0 },
            X64::MovStore { b: 4, disp: 0x80, s: 0 },
            X64::MovLoad { d: 0, b: 0, disp: 0 },
            X64::MovLoad { d: 0, b: 0, disp: 0x80 },
            X64::MovLoad { d: 0, b: 4, disp: 0 },
            X64::MovLoad { d: 0, b: 4, disp: 0x80 },
            X64::Bits { i: Bits::Tzcnt { d: 0, s: 0 } },
            X64::Bits { i: Bits::ShrImm8 { d: 0, imm: 0 } },
            X64::Bits { i: Bits::AddRR { d: 0, s: 0 } },
            X64::Bits { i: Bits::AndImm8 { d: 0, imm: 0 } },
            X64::Sse { i: Sse::Movdqa { d: 0, s: 0 } },
            X64::Sse { i: Sse::Psrlw { d: 0, imm: 0 } },
            X64::Sse { i: Sse::Pand { d: 0, s: 0 } },
            X64::Sse { i: Sse::Packuswb { d: 0, s: 0 } },
            X64::Sse { i: Sse::Pcmpeqb { d: 0, s: 0 } },
            X64::Sse { i: Sse::MovqRX { d: 0, s: 0 } },
            X64::Sse { i: Sse::MovdquBX { d: 0, b: 0, x: 0 } },
            X64::Sse { i: Sse::MovdquBD { d: 0, b: 0, disp: 0 } },
            X64::Sse { i: Sse::Psubb { d: 0, s: 0 } },
            X64::Sse { i: Sse::Pmaxub { d: 0, s: 0 } },
            X64::Sse { i: Sse::Por { d: 0, s: 0 } },
        ];
        assert_eq!(seen.len(), layouts.len(), "{:?}", seen.keys());
        for i in layouts {
            let name = layout(i).0;
            let fields = seen
                .get(name)
                .unwrap_or_else(|| panic!("no case of {name}"));
            for (k, f) in fields.iter().enumerate() {
                assert_eq!(
                    *f, [true; 2],
                    "{name}: field {k}, registers below 8 and at 8 or above"
                );
            }
        }
    }

    /// Each SSE form's bytes, written by hand from its row in the SDM Vol.
    /// 2B opcode tables: the mandatory 66, then the REX (Vol. 2A, 2.2.1),
    /// then 0F and the opcode; ModRM 11, reg the destination xmm.
    #[test]
    fn sse_encodings() {
        let cases: &[(Sse, &[u8])] = &[
            // MOVDQA: 66 0F 6F /r (MOVDQA xmm1, xmm2/m128). movdqa xmm5, xmm4:
            // REX 40, ModRM 11 101 100.
            (Sse::Movdqa { d: 5, s: 4 }, &[0x66, 0x40, 0x0F, 0x6F, 0xEC]),
            // movdqa xmm9, xmm2: REX.R 44, ModRM 11 001 010.
            (Sse::Movdqa { d: 9, s: 2 }, &[0x66, 0x44, 0x0F, 0x6F, 0xCA]),
            // PSRLW: 66 0F 71 /2 ib (PSRLW xmm1, imm8). psrlw xmm5, 4: ModRM
            // 11 010 101.
            (
                Sse::Psrlw { d: 5, imm: 4 },
                &[0x66, 0x40, 0x0F, 0x71, 0xD5, 0x04],
            ),
            // psrlw xmm13, 3: REX.B 41, ModRM 11 010 101.
            (
                Sse::Psrlw { d: 13, imm: 3 },
                &[0x66, 0x41, 0x0F, 0x71, 0xD5, 0x03],
            ),
            // PAND: 66 0F DB /r (PAND xmm1, xmm2/m128). pand xmm5, xmm2: ModRM
            // 11 101 010.
            (Sse::Pand { d: 5, s: 2 }, &[0x66, 0x40, 0x0F, 0xDB, 0xEA]),
            // pand xmm5, xmm12: REX.B 41, ModRM 11 101 100.
            (Sse::Pand { d: 5, s: 12 }, &[0x66, 0x41, 0x0F, 0xDB, 0xEC]),
            // PACKUSWB: 66 0F 67 /r (PACKUSWB xmm1, xmm2/m128). packuswb xmm5,
            // xmm6: ModRM 11 101 110.
            (
                Sse::Packuswb { d: 5, s: 6 },
                &[0x66, 0x40, 0x0F, 0x67, 0xEE],
            ),
            // PCMPEQB: 66 0F 74 /r (PCMPEQB xmm1, xmm2/m128). pcmpeqb xmm2,
            // xmm2: ModRM 11 010 010.
            (Sse::Pcmpeqb { d: 2, s: 2 }, &[0x66, 0x40, 0x0F, 0x74, 0xD2]),
            // pcmpeqb xmm10, xmm15: REX.R.B 45, ModRM 11 010 111.
            (
                Sse::Pcmpeqb { d: 10, s: 15 },
                &[0x66, 0x45, 0x0F, 0x74, 0xD7],
            ),
            // MOVD/MOVQ: 66 REX.W 0F 7E /r (MOVQ r/m64, xmm), reg the xmm.
            // movq r12, xmm5: REX.W.B 49, ModRM 11 101 100.
            (Sse::MovqRX { d: 12, s: 5 }, &[0x66, 0x49, 0x0F, 0x7E, 0xEC]),
            // movq rax, xmm9: REX.W.R 4C, ModRM 11 001 000.
            (Sse::MovqRX { d: 0, s: 9 }, &[0x66, 0x4C, 0x0F, 0x7E, 0xC8]),
            // MOVDQU: F3 0F 6F /r (MOVDQU xmm1, xmm2/m128), the F3 before
            // the REX. movdqu xmm0, [rdi + rdx]: REX 40, ModRM 00 000 100,
            // SIB 00 010 111.
            (
                Sse::MovdquBX { d: 0, b: 7, x: 2 },
                &[0xF3, 0x40, 0x0F, 0x6F, 0x04, 0x17],
            ),
            // movdqu xmm10, [r9 + r12]: REX.RXB 47, ModRM 00 010 100, SIB 00
            // 100 001.
            (
                Sse::MovdquBX { d: 10, b: 9, x: 12 },
                &[0xF3, 0x47, 0x0F, 0x6F, 0x14, 0x21],
            ),
            // movdqu xmm8, [r10 + 0x10]: REX.RB 45, ModRM 10 000 010 (Vol. 2A,
            // Table 2-2), disp32 10 00 00 00.
            (
                Sse::MovdquBD {
                    d: 8,
                    b: 10,
                    disp: 0x10,
                },
                &[0xF3, 0x45, 0x0F, 0x6F, 0x82, 0x10, 0x00, 0x00, 0x00],
            ),
            // movdqu xmm15, [r10 + 0x10F0] (word-table row 271): REX.RB 45,
            // ModRM 10 111 010, disp32 F0 10 00 00.
            (
                Sse::MovdquBD {
                    d: 15,
                    b: 10,
                    disp: 0x10F0,
                },
                &[0xF3, 0x45, 0x0F, 0x6F, 0xBA, 0xF0, 0x10, 0x00, 0x00],
            ),
            // PSUBB: 66 0F F8 /r (PSUBB xmm1, xmm2/m128). psubb xmm1, xmm8:
            // REX.B 41, ModRM 11 001 000.
            (Sse::Psubb { d: 1, s: 8 }, &[0x66, 0x41, 0x0F, 0xF8, 0xC8]),
            // psubb xmm1, xmm14: REX.B 41, ModRM 11 001 110.
            (Sse::Psubb { d: 1, s: 14 }, &[0x66, 0x41, 0x0F, 0xF8, 0xCE]),
            // PMAXUB: 66 0F DE /r (PMAXUB xmm1, xmm2/m128). pmaxub xmm4,
            // xmm9: REX.B 41, ModRM 11 100 001.
            (Sse::Pmaxub { d: 4, s: 9 }, &[0x66, 0x41, 0x0F, 0xDE, 0xE1]),
            // pmaxub xmm1, xmm15: REX.B 41, ModRM 11 001 111.
            (Sse::Pmaxub { d: 1, s: 15 }, &[0x66, 0x41, 0x0F, 0xDE, 0xCF]),
            // POR: 66 0F EB /r (POR xmm1, xmm2/m128). por xmm4, xmm1: REX 40,
            // ModRM 11 100 001.
            (Sse::Por { d: 4, s: 1 }, &[0x66, 0x40, 0x0F, 0xEB, 0xE1]),
            // por xmm12, xmm3: REX.R 44, ModRM 11 100 011.
            (Sse::Por { d: 12, s: 3 }, &[0x66, 0x44, 0x0F, 0xEB, 0xE3]),
        ];
        for (i, want) in cases {
            assert_eq!(enc_exec(X64::Sse { i: *i }), *want, "{i:?}");
        }
    }

    /// The vector operations' lowerings as bytes, written by hand from the
    /// SDM Vol. 2B opcode rows (`movdqu` F3 0F 6F, `movdqa` 66 0F 6F,
    /// `psubb` 66 0F F8, `pmaxub` 66 0F DE, `pcmpeqb` 66 0F 74, `por` 66 0F
    /// EB, `pand` 66 0F DB, each with its REX): v0, v1, v4 in xmm0, xmm1,
    /// xmm4, v16-v23 in xmm8-xmm15, xmm6 zero.
    #[test]
    fn vops_encodings() {
        let cases: &[(Op, &[&[u8]])] = &[
            // movdqu xmm0, [rdi + rdx].
            (Op::VLoad, &[&[0xF3, 0x40, 0x0F, 0x6F, 0x04, 0x17]]),
            // movdqu xmm9, [r10 + 0x20]: REX.RB 45, ModRM 10 001 010.
            (
                Op::VConst { d: 17, imm: 2 },
                &[&[0xF3, 0x45, 0x0F, 0x6F, 0x8A, 0x20, 0x00, 0x00, 0x00]],
            ),
            // movdqa xmm1, xmm0 (ModRM 11 001 000); psubb xmm1, xmm10 (REX.B
            // 41, ModRM 11 001 010).
            (
                Op::VSub { m: 18 },
                &[
                    &[0x66, 0x40, 0x0F, 0x6F, 0xC8],
                    &[0x66, 0x41, 0x0F, 0xF8, 0xCA],
                ],
            ),
            // movdqa xmm4, xmm1; pmaxub xmm4, xmm9; pcmpeqb xmm4, xmm9.
            (
                Op::VAtLeast { i: 4, n: 17 },
                &[
                    &[0x66, 0x40, 0x0F, 0x6F, 0xE1],
                    &[0x66, 0x41, 0x0F, 0xDE, 0xE1],
                    &[0x66, 0x41, 0x0F, 0x74, 0xE1],
                ],
            ),
            // Into v1, no copy: pmaxub xmm1, xmm11; pcmpeqb xmm1, xmm11 (ModRM
            // 11 001 011).
            (
                Op::VAtLeast { i: 1, n: 19 },
                &[
                    &[0x66, 0x41, 0x0F, 0xDE, 0xCB],
                    &[0x66, 0x41, 0x0F, 0x74, 0xCB],
                ],
            ),
            // pmaxub xmm1, xmm13; pcmpeqb xmm1, xmm13; pcmpeqb xmm1, xmm6
            // (REX 40, ModRM 11 001 110).
            (
                Op::VAbove { i: 1, m: 21 },
                &[
                    &[0x66, 0x41, 0x0F, 0xDE, 0xCD],
                    &[0x66, 0x41, 0x0F, 0x74, 0xCD],
                    &[0x66, 0x40, 0x0F, 0x74, 0xCE],
                ],
            ),
            // movdqa xmm4, xmm1; pmaxub xmm4, xmm15 (ModRM 11 100 111);
            // pcmpeqb xmm4, xmm15; pcmpeqb xmm4, xmm6 (ModRM 11 100 110).
            (
                Op::VAbove { i: 4, m: 23 },
                &[
                    &[0x66, 0x40, 0x0F, 0x6F, 0xE1],
                    &[0x66, 0x41, 0x0F, 0xDE, 0xE7],
                    &[0x66, 0x41, 0x0F, 0x74, 0xE7],
                    &[0x66, 0x40, 0x0F, 0x74, 0xE6],
                ],
            ),
            // por xmm4, xmm1; pand xmm4, xmm1.
            (Op::VOr, &[&[0x66, 0x40, 0x0F, 0xEB, 0xE1]]),
            (Op::VAnd, &[&[0x66, 0x40, 0x0F, 0xDB, 0xE1]]),
            // The first range, an exit one: movdqa xmm1, xmm0; psubb xmm1,
            // xmm8; movdqa xmm4, xmm1; pmaxub xmm4, xmm9; pcmpeqb xmm4,
            // xmm9.
            (
                Op::VRange { k: 0, exit: true },
                &[
                    &[0x66, 0x40, 0x0F, 0x6F, 0xC8],
                    &[0x66, 0x41, 0x0F, 0xF8, 0xC8],
                    &[0x66, 0x40, 0x0F, 0x6F, 0xE1],
                    &[0x66, 0x41, 0x0F, 0xDE, 0xE1],
                    &[0x66, 0x41, 0x0F, 0x74, 0xE1],
                ],
            ),
            // The fourth range, not an exit one: movdqa xmm1, xmm0; psubb
            // xmm1, xmm14; pmaxub xmm1, xmm15; pcmpeqb xmm1, xmm15; pcmpeqb
            // xmm1, xmm6; pand xmm4, xmm1.
            (
                Op::VRange { k: 3, exit: false },
                &[
                    &[0x66, 0x40, 0x0F, 0x6F, 0xC8],
                    &[0x66, 0x41, 0x0F, 0xF8, 0xCE],
                    &[0x66, 0x41, 0x0F, 0xDE, 0xCF],
                    &[0x66, 0x41, 0x0F, 0x74, 0xCF],
                    &[0x66, 0x40, 0x0F, 0x74, 0xCE],
                    &[0x66, 0x40, 0x0F, 0xDB, 0xE1],
                ],
            ),
        ];
        for (o, want) in cases {
            let bytes = xvops_exec(*o)
                .into_iter()
                .flat_map(enc_exec)
                .collect::<Vec<u8>>();
            assert_eq!(bytes, want.concat(), "{o:?}");
        }
    }

    /// The System V prologue and epilogue the landing pad and the return
    /// lower to, as bytes, written by hand from the SDM Vol. 2 opcode rows:
    /// each instruction's encoding in turn, as the placed code holds them.
    #[test]
    fn frame_encodings() {
        let bytes = |is: Vec<X64>| is.into_iter().flat_map(enc_exec).collect::<Vec<u8>>();
        let prologue: &[&[u8]] = &[
            // ENDBR64: F3 0F 1E FA (Vol. 2A, ENDBR64).
            &[0xF3, 0x0F, 0x1E, 0xFA],
            // PUSH r64: 50+rd (Vol. 2B, PUSH). push rbp: REX 40, 50+5; push
            // rbx: REX 40, 50+3.
            &[0x40, 0x55],
            &[0x40, 0x53],
            // push r12, r13, r14, r15: REX.B 41, 50+4 to 50+7.
            &[0x41, 0x54],
            &[0x41, 0x55],
            &[0x41, 0x56],
            &[0x41, 0x57],
            // SUB r/m64, imm8: REX.W + 83 /5 ib (Vol. 2B, SUB). sub rsp, 24:
            // REX.W 48, ModRM 11 101 100.
            &[0x48, 0x83, 0xEC, 0x18],
            // PCMPEQB xmm1, xmm2/m128: 66 0F 74 /r (Vol. 2B, PCMPEQB).
            // pcmpeqb xmm2, xmm2: REX 40, ModRM 11 010 010.
            &[0x66, 0x40, 0x0F, 0x74, 0xD2],
            // PSRLW xmm1, imm8: 66 0F 71 /2 ib (Vol. 2B, PSRLW). psrlw xmm2,
            // 8: ModRM 11 010 010.
            &[0x66, 0x40, 0x0F, 0x71, 0xD2, 0x08],
            // MOVDQA xmm1, xmm2/m128: 66 0F 6F /r (Vol. 2B, MOVDQA). movdqa
            // xmm6, xmm2: ModRM 11 110 010.
            &[0x66, 0x40, 0x0F, 0x6F, 0xF2],
            // psrlw xmm6, 8: ModRM 11 010 110.
            &[0x66, 0x40, 0x0F, 0x71, 0xD6, 0x08],
            // MOV r64, r/m64: REX.W + 8B /r (Vol. 2B, MOV); r/m64 [rsp +
            // disp8]: ModRM mod 01, rm 100 (a SIB follows, Vol. 2A, Table
            // 2-2), SIB scale 00, index 100 (none, REX.X clear), base 100
            // (rsp) (Table 2-3), then the disp8. mov rax, [rsp + 0x50]:
            // REX.W 48, ModRM 01 000 100.
            &[0x48, 0x8B, 0x44, 0x24, 0x50],
            // mov r10, [rsp + 0x58]: REX.W and REX.R 4C, ModRM 01 010 100.
            &[0x4C, 0x8B, 0x54, 0x24, 0x58],
        ];
        let epilogue: &[&[u8]] = &[
            // MOV r/m64, r64: REX.W + 89 /r (Vol. 2B, MOV). mov rax, rdi:
            // REX.W 48, ModRM 11 111 000.
            &[0x48, 0x89, 0xF8],
            // ADD r/m64, imm8: REX.W + 83 /0 ib (Vol. 2A, ADD). add rsp, 24:
            // REX.W 48, ModRM 11 000 100.
            &[0x48, 0x83, 0xC4, 0x18],
            // POP r64: 58+rd (Vol. 2B, POP). pop r15, r14, r13, r12: REX.B 41,
            // 58+7 to 58+4.
            &[0x41, 0x5F],
            &[0x41, 0x5E],
            &[0x41, 0x5D],
            &[0x41, 0x5C],
            // pop rbx, rbp: REX 40, 58+3 and 58+5.
            &[0x40, 0x5B],
            &[0x40, 0x5D],
            // RET: C3 (Vol. 2B, RET, near return).
            &[0xC3],
        ];
        assert_eq!(bytes(xpro_exec()), prologue.concat());
        assert_eq!(bytes(xepi_exec()), epilogue.concat());
    }

    /// The first set lane's lowering as bytes, and the three general forms
    /// it uses at other registers, written by hand from the SDM Vol. 2
    /// opcode rows.
    #[test]
    fn vfirst_encodings() {
        let bytes = xvfirst_exec()
            .into_iter()
            .flat_map(enc_exec)
            .collect::<Vec<u8>>();
        let want: &[&[u8]] = &[
            // TZCNT r64, r/m64: F3 REX.W 0F BC /r (Vol. 2B, TZCNT). tzcnt
            // r12, r12: REX.W.R.B 4D, ModRM 11 100 100.
            &[0xF3, 0x4D, 0x0F, 0xBC, 0xE4],
            // MOV r/m64, r64: REX.W + 89 /r. mov rbp, r12: REX.W.R 4C, ModRM
            // 11 100 101.
            &[0x4C, 0x89, 0xE5],
            // SHR r/m64, imm8: REX.W + C1 /5 ib (Vol. 2B, SAL/SAR/SHL/SHR).
            // shr rbp, 2: REX.W 48, ModRM 11 101 101.
            &[0x48, 0xC1, 0xED, 0x02],
            // ADD r/m64, r64: REX.W + 01 /r (Vol. 2A, ADD). add rdx, rbp:
            // REX.W 48, ModRM 11 101 010.
            &[0x48, 0x01, 0xEA],
        ];
        assert_eq!(bytes, want.concat());
        let cases: &[(Bits, &[u8])] = &[
            // tzcnt rax, r9: REX.W.B 49, ModRM 11 000 001.
            (Bits::Tzcnt { d: 0, s: 9 }, &[0xF3, 0x49, 0x0F, 0xBC, 0xC1]),
            // shr r13, 63: REX.W.B 49, ModRM 11 101 101.
            (Bits::ShrImm8 { d: 13, imm: 63 }, &[0x49, 0xC1, 0xED, 0x3F]),
            // add r8, r15: REX.W.R.B 4D, ModRM 11 111 000.
            (Bits::AddRR { d: 8, s: 15 }, &[0x4D, 0x01, 0xF8]),
            // AND r/m64, imm8: REX.W + 83 /4 ib (Vol. 2A, AND). and rbx, 7:
            // REX.W 48, ModRM 11 100 011.
            (Bits::AndImm8 { d: 3, imm: 7 }, &[0x48, 0x83, 0xE3, 0x07]),
        ];
        for (i, want) in cases {
            assert_eq!(enc_exec(X64::Bits { i: *i }), *want, "{i:?}");
        }
    }

    /// The narrowed mask's lowering as bytes, written by hand from the SDM
    /// Vol. 2B opcode rows.
    #[test]
    fn vmask_encodings() {
        let bytes = xvmask_exec()
            .into_iter()
            .flat_map(enc_exec)
            .collect::<Vec<u8>>();
        let want: &[&[u8]] = &[
            // MOVDQA xmm1, xmm2/m128: 66 0F 6F /r. movdqa xmm5, xmm4: REX 40,
            // ModRM 11 101 100.
            &[0x66, 0x40, 0x0F, 0x6F, 0xEC],
            // PSRLW xmm1, imm8: 66 0F 71 /2 ib. psrlw xmm5, 4: ModRM 11 010
            // 101.
            &[0x66, 0x40, 0x0F, 0x71, 0xD5, 0x04],
            // PAND xmm1, xmm2/m128: 66 0F DB /r. pand xmm5, xmm2: ModRM 11
            // 101 010.
            &[0x66, 0x40, 0x0F, 0xDB, 0xEA],
            // PACKUSWB xmm1, xmm2/m128: 66 0F 67 /r. packuswb xmm5, xmm6:
            // ModRM 11 101 110.
            &[0x66, 0x40, 0x0F, 0x67, 0xEE],
            // MOVQ r/m64, xmm: 66 REX.W 0F 7E /r. movq r12, xmm5: REX.W.B 49,
            // ModRM 11 101 100.
            &[0x66, 0x49, 0x0F, 0x7E, 0xEC],
        ];
        assert_eq!(bytes, want.concat());
    }
}
