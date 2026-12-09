//! The backtracking profile of the native code's checker (docs/jit.md
//! section 3.8): the code `btenc` emits for a VM program,
//! decoded with `check::decode_bt` into `check::Insn` and certified over
//! `check::step`, the one trusted model (S-jit-2) both profiles share.
//!
//! The ABI ([`BtEnv`]): x0 the subject, x1 the current end (its length
//! at the entry; only `mov x1, x11` moves it, to at most the length,
//! BT-send), x12 the length once copied ([`Shape::x12`]), x3 the block of
//! [`Shape::bw`] words, x4 the frame region's base and x7 its limit, x5
//! the class map (576 bytes, the fold table at [`FOLD`]), x6 the frame top; x2 the position, w8 the
//! match calls left, x16 the frame being pushed or popped. [`check_bt`]
//! runs a forward dataflow over [`Facts`] and checks the result is a
//! certificate ([`cert_bt`]); two theorems read it:
//!
//! - [`lemma_cert_bt_safe`] (JS1): every run from the entry is in bounds.
//!   A subject unit load is below the length, a class load below 256, a fold table
//!   load (BT-ref-i) at [`FOLD`] to `FOLD + 256` past the class map; a
//!   block load below [`Shape::bw`] words and a block store in the
//!   variable and result words (`slo..shi`); a frame store inside the
//!   region at the top, after the push guard (`add x16, x6, #FS; cmp x16,
//!   x7; b.hi`), and a frame load inside it, after the pop guard (`sub
//!   x16, x6, #FS; cmp x16, x4; b.lo`). Every branch lands in the code,
//!   and x18 to x30 and sp are never written. Every loaded value is any
//!   value: a loaded position is bounded again (`cmp x2, x1; b.hi`) before
//!   the position is used, a site is only compared.
//! - [`lemma_cert_bt_steps`] (JS2): every run returns within `(2W + 1) *
//!   A` steps, `A = n (len + 1) + 3n + 2` for code of `n` words and `W` the
//!   most a 32-bit count of match calls holds; from a state with `L` calls
//!   left and `d` frames, within `(2L + d + 3) * A` more
//!   ([`lemma_potb_credit`]). The position moves back (a pop's `ldr x2`, a
//!   greedy give-back's `sub x2, x2, #1`), and a back edge is taken
//!   without the position having advanced, only once the credit `2 w8 +
//!   frames` fell since the last such move: calls charged (`subs w8, w8,
//!   #k` with `k` at least 1, then its `b.lo` to an exit not taken) or a
//!   frame popped (`mov x6, x16` after the pop guard). A push adds a frame
//!   and takes one call charged before it that no other push took. This
//!   is the VM's own bound (T5) in native code: not linear in the subject,
//!   but no run outlasts its match limit.
//!
//! Nothing here runs machine code.

// Branch offsets are signed word counts within `MAX_WORDS`, so the casts
// below are in range.
#![allow(
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    clippy::cast_possible_wrap
)]
// `BtEnv` is ghost: it exists only in proofs.
#![allow(missing_debug_implementations)]

use vstd::prelude::*;

use super::check::{Cond, Insn, MAX_WORDS, decode_bt, target_exec};
#[cfg(verus_keep_ghost)]
use super::check::{
    Mach, enc, is_cond, m64, next_pc, run, step, step_bt, taken, target, w32, wf_bt,
};

verus! {

/// The layout the memory forms are bounded by: a frame's words, the
/// block's words, and the block words stores may write (`slo..shi`: the
/// result and the variables).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Shape {
    /// The words of a frame.
    pub fw: u32,
    /// The words of the block.
    pub bw: u32,
    /// The first block word a store may write.
    pub slo: u32,
    /// The block word past the last a store may write.
    pub shi: u32,
    /// x12 holds the whole length once the calls are loaded into w8
    /// (BT-send): the code copies it (`mov x12, x1`) before that load,
    /// which [`x12_ok`] checks.
    pub x12: bool,
}

/// A frame is at least its four fixed words, its bytes fit a 12-bit
/// immediate, and the store words are inside the block.
pub open spec fn shape_ok(sh: Shape) -> bool {
    &&& 4 <= sh.fw
    &&& 8 * sh.fw < 0x1000
    &&& sh.bw <= 0x1000
    &&& sh.slo <= sh.shi <= sh.bw
}

/// A frame's bytes.
pub open spec fn fsb(sh: Shape) -> int {
    8 * sh.fw as int
}

/// Where the code's memory is (the ABI): the subject's base and length,
/// the block, the frame region's base and limit, and the class map.
pub ghost struct BtEnv {
    pub base: int,
    pub len: int,
    pub block: int,
    pub frames: int,
    pub limit: int,
    pub classes: int,
}

/// The registers are 64-bit, those the code never writes hold the ABI's
/// values, and x1, the current end, is at most the whole length (BT-send:
/// only `mov x1, x11` writes it, under a fact that x11 is at most the
/// whole length).
pub open spec fn inv_bt(m: Mach, e: BtEnv) -> bool {
    &&& m.x.len() == 32
    &&& forall|r: int| 0 <= r < 32 ==> 0 <= #[trigger] m.x[r] < m64()
    &&& m.x[1] <= e.len
    &&& m.x[3] == e.block
    &&& m.x[4] == e.frames
    &&& m.x[5] == e.classes
    &&& m.x[7] == e.limit
}

/// What the caller's memory premise gives of the frame region's place
/// (S-jit-5): its base is past the first 64 KiB, so popping a frame from
/// the base cannot wrap, and its limit is 64 KiB short of the address
/// space's end, so pushing one cannot; and its base is 8-aligned (the C
/// API allocates the region as `u64`s), so a frame pointer's low three
/// bits (`and x9, x16, #7`, the call link's test) are its offset's from
/// the base.
pub open spec fn premise(e: BtEnv) -> bool {
    0x10000 <= e.frames <= e.limit && e.limit + 0x10000 < m64() && e.frames % 8 == 0
}

/// The state the code starts in: the entry, with the position at most the
/// window's length and the frame top at the region's base (no frames).
pub open spec fn entry_bt(m: Mach, e: BtEnv) -> bool {
    &&& inv_bt(m, e)
    &&& premise(e)
    &&& m.pc == 0
    &&& m.x[0] == e.base
    &&& m.x[1] == e.len
    &&& m.x[2] <= m.x[1]
    &&& m.x[6] == e.frames
}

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
    /// `x9 < 256`.
    pub b9: bool,
    /// The flags are `cmp x2, x1`'s.
    pub fc: bool,
    /// The flags compare x2 with a register (not negative).
    pub fx2: bool,
    /// The frame top is in the region: `x4 <= x6 <= x7`.
    pub fr: bool,
    /// `x16 == x6 + FS`.
    pub ad: bool,
    /// `x16 + FS == x6`.
    pub sd: bool,
    /// The flags are `cmp x16, x7`'s.
    pub f167: bool,
    /// The flags are `cmp x16, x4`'s.
    pub f164: bool,
    /// A frame fits at the top: `x16 == x6 + FS` and `x16 <= x7`.
    pub room: bool,
    /// The top frame is at x16: `x16 + FS == x6` and `x4 <= x16`.
    pub pop: bool,
    /// The frame at x16 is in the region: `x4 <= x16` and `x16 + FS <= x7`.
    pub fx: bool,
    /// `x16 > x4` (BT-link: a call's frame end loaded from the block, not
    /// 0, and so at least a frame above the region's base).
    pub g4: bool,
    /// `x16 <= x7` (BT-link).
    pub le7: bool,
    /// `x16 + FS <= x7` (BT-link: `sub x16, x16, #FS` from a frame end
    /// above the base and at most the limit, so the frame below it is
    /// in the region once `x4 <= x16`).
    pub lk: bool,
    /// `x9 == x16 % 8` (BT-link: `and x9, x16, #7`).
    pub a9: bool,
    /// x16 is word-aligned from the region's base ([`al8`]; BT-link:
    /// `cbnz x9` not taken after `and x9, x16, #7`).
    pub al16: bool,
    /// `x15 < x1`: a backreference's cursor is in the window.
    pub l15: bool,
    /// The flags are `cmp x15, x1`'s.
    pub f151: bool,
    /// The flags are a charge's, `subs w8, w8, #k` (`k` at least 1) from
    /// the count `fa`: w8 is `fa - k` when `fa >= k`. Only that charge's
    /// `b.lo` to an exit may follow.
    pub s8: bool,
    /// Not a fact of the state but of the path (JS2): w8 has not been
    /// loaded since the entry, so the calls are still to be counted.
    pub fresh8: bool,
    /// Of the path (JS2): a call was charged that no frame has taken yet.
    pub ch: bool,
    /// Of the path (JS2): the credit fell since the last backward move of
    /// the position or back edge.
    pub paid: bool,
    /// Of the path (JS2): the position moved forward since the last loop
    /// head.
    pub inc: bool,
    /// `x10 == x1 - x2`: the units left (the vector skip).
    pub d10: bool,
    /// The flags are `cmp x10, #16`'s.
    pub f16: bool,
    /// `x2 + 16 <= x1`: 16 units left.
    pub r16: bool,
    /// `x10 <= 64`: a bit count.
    pub c64: bool,
    /// `x10 < 256`: a unit (a caseless backreference's, BT-ref-i).
    pub u10: bool,
    /// `x11 < 256`: a unit.
    pub u11: bool,
    /// `FOLD <= x10 < FOLD + 256`: a unit's index into the fold table.
    pub k10: bool,
    /// `FOLD <= x11 < FOLD + 256`.
    pub k11: bool,
    /// `x1` is the whole length: no `mov x1, x11` since the entry
    /// (BT-send).
    pub w1: bool,
    /// `x12` is the whole length.
    pub w12: bool,
    /// `x11 <= len`: a subject end `mov x1, x11` may set.
    pub e11: bool,
    /// The flags compare x11 with a bound at most the whole length (`cmp
    /// x11, x1`, or `cmp x11, x12` with x12 the length).
    pub f11: bool,
}

/// Where the fold table starts past the class map, in bytes (BT-ref-i):
/// the tables' lower-case map, 256 bytes after the class map's 256 and the
/// vector skip's 64, so the class map's buffer is [`CLS_BYTES`] long.
pub const FOLD: u32 = 320;

/// The class map's buffer's bytes: the class map, the vector skip's
/// constants and the fold table.
pub const CLS_BYTES: usize = 576;

/// `a` is word-aligned from the frame region's base (BT-link). Opaque:
/// only the rules that set or keep [`Facts::al16`] and [`fp16`] read it.
#[verifier::opaque]
pub open spec fn al8(a: int, e: BtEnv) -> bool {
    (a - e.frames) % 8 == 0
}

/// x16 is a frame pointer, which a frame load at x16 ([`Facts::fx`])
/// needs beside its bounds: word-aligned from the region's base
/// ([`al8`], the call link's test), the frame top x6, or a frame below
/// it. The x86-64 relation carries x6's alignment
/// (`op::x64::xbtm::xbt_al`), so each makes x16 word-aligned there.
/// Opaque, read only by the rules that set [`Facts::fx`] or move x6.
#[verifier::opaque]
pub open spec fn fp16(x6: int, x16: int, e: BtEnv, fs: int) -> bool {
    al8(x16, e) || x16 == x6 || x16 + fs == x6
}

/// The facts `f` hold in `m`, for the layout `sh`.
pub open spec fn holds_bt(f: Facts, m: Mach, e: BtEnv, sh: Shape) -> bool {
    let x = m.x;
    let fs = fsb(sh);
    &&& f.base ==> x[0] == e.base
    &&& f.lt ==> x[2] < x[1]
    &&& f.le ==> x[2] <= x[1]
    &&& f.nz ==> x[2] > 0
    &&& f.b9 ==> x[9] < 256
    &&& f.fc ==> m.fa == x[2] && m.fb == x[1]
    &&& f.fx2 ==> m.fa == x[2] && m.fb >= 0
    &&& f.fr ==> e.frames <= x[6] <= e.limit
    &&& f.ad ==> x[16] == x[6] + fs
    &&& f.sd ==> x[16] + fs == x[6]
    &&& f.f167 ==> m.fa == x[16] && m.fb == x[7]
    &&& f.f164 ==> m.fa == x[16] && m.fb == x[4]
    &&& f.room ==> x[16] == x[6] + fs && x[16] <= e.limit
    &&& f.pop ==> x[16] + fs == x[6] && e.frames <= x[16]
    &&& f.fx ==> e.frames <= x[16] && x[16] + fs <= e.limit && fp16(x[6], x[16], e, fs)
    &&& f.g4 ==> e.frames < x[16]
    &&& f.le7 ==> x[16] <= e.limit
    &&& f.lk ==> x[16] + fs <= e.limit
    &&& f.a9 ==> x[9] == x[16] % 8
    &&& f.al16 ==> al8(x[16], e)
    &&& f.l15 ==> x[15] < x[1]
    &&& f.f151 ==> m.fa == x[15] && m.fb == x[1]
    &&& f.s8 ==> 0 <= m.fa <= wmax() && 1 <= m.fb && (m.fa >= m.fb ==> x[8] == m.fa - m.fb)
    &&& f.d10 ==> x[10] == x[1] - x[2]
    &&& f.f16 ==> m.fa == x[10] && m.fb == 16
    &&& f.r16 ==> x[2] + 16 <= x[1]
    &&& f.c64 ==> x[10] <= 64
    &&& f.u10 ==> x[10] < 256
    &&& f.u11 ==> x[11] < 256
    &&& f.k10 ==> FOLD <= x[10] && x[10] < FOLD + 256
    &&& f.k11 ==> FOLD <= x[11] && x[11] < FOLD + 256
    &&& f.w1 ==> x[1] == e.len
    &&& f.w12 ==> x[12] == e.len
    &&& f.e11 ==> x[11] <= e.len
    &&& f.f11 ==> m.fa == x[11] && m.fb <= e.len
    &&& sh.x12 && !f.fresh8 ==> x[12] == e.len
}

/// Every fact of `g` is one of `f`'s.
pub open spec fn sub(g: Facts, f: Facts) -> bool {
    &&& g.base ==> f.base
    &&& g.lt ==> f.lt
    &&& g.le ==> f.le
    &&& g.nz ==> f.nz
    &&& g.b9 ==> f.b9
    &&& g.fc ==> f.fc
    &&& g.fx2 ==> f.fx2
    &&& g.fr ==> f.fr
    &&& g.ad ==> f.ad
    &&& g.sd ==> f.sd
    &&& g.f167 ==> f.f167
    &&& g.f164 ==> f.f164
    &&& g.room ==> f.room
    &&& g.pop ==> f.pop
    &&& g.fx ==> f.fx
    &&& g.g4 ==> f.g4
    &&& g.le7 ==> f.le7
    &&& g.lk ==> f.lk
    &&& g.a9 ==> f.a9
    &&& g.al16 ==> f.al16
    &&& g.l15 ==> f.l15
    &&& g.f151 ==> f.f151
    &&& g.s8 == f.s8
    &&& g.fresh8 ==> f.fresh8
    &&& g.ch ==> f.ch
    &&& g.paid ==> f.paid
    &&& g.inc ==> f.inc
    &&& g.d10 ==> f.d10
    &&& g.f16 ==> f.f16
    &&& g.r16 ==> f.r16
    &&& g.c64 ==> f.c64
    &&& g.u10 ==> f.u10
    &&& g.u11 ==> f.u11
    &&& g.k10 ==> f.k10
    &&& g.k11 ==> f.k11
    &&& g.w1 ==> f.w1
    &&& g.w12 ==> f.w12
    &&& g.e11 ==> f.e11
    &&& g.f11 ==> f.f11
}

/// The facts at entry.
pub open spec fn entry_facts() -> Facts {
    Facts {
        base: true,
        lt: false,
        le: true,
        nz: false,
        b9: false,
        fc: false,
        fx2: false,
        fr: true,
        ad: false,
        sd: false,
        f167: false,
        f164: false,
        room: false,
        pop: false,
        fx: false,
        g4: false,
        le7: false,
        lk: false,
        a9: false,
        al16: false,
        l15: false,
        f151: false,
        s8: false,
        fresh8: true,
        ch: false,
        paid: false,
        inc: false,
        d10: false,
        f16: false,
        r16: false,
        c64: false,
        u10: false,
        u11: false,
        k10: false,
        k11: false,
        w1: true,
        w12: false,
        e11: false,
        f11: false,
    }
}

/// `f` with the flags' facts dropped.
pub open spec fn noflags(f: Facts) -> Facts {
    Facts { fc: false, fx2: false, f167: false, f164: false, f151: false, f16: false, f11: false, ..f }
}

/// `f` with every fact about x16 dropped.
pub open spec fn no16(f: Facts) -> Facts {
    Facts {
        ad: false,
        sd: false,
        f167: false,
        f164: false,
        room: false,
        pop: false,
        fx: false,
        g4: false,
        le7: false,
        lk: false,
        a9: false,
        al16: false,
        ..f
    }
}

/// `f` after any value into x15: what it held is gone.
pub open spec fn no15(f: Facts) -> Facts {
    Facts { l15: false, f151: false, ..f }
}

/// `f` after a byte into w9.
pub open spec fn byte9(f: Facts) -> Facts {
    Facts { b9: true, ..f }
}

/// `f` after any value into x9.
pub open spec fn lost9(f: Facts) -> Facts {
    Facts { b9: false, a9: false, ..f }
}

/// `f` after the calls are loaded into x8.
pub open spec fn loaded8(f: Facts) -> Facts {
    Facts { fresh8: false, ..f }
}

/// `f` after a status into w0.
pub open spec fn lost0(f: Facts) -> Facts {
    Facts { base: false, ..f }
}

/// `f` after `add x16, x6, #imm` (`b`: the immediate is a frame's bytes).
pub open spec fn set16a(f: Facts, b: bool) -> Facts {
    Facts { ad: b, ..no16(f) }
}

/// `f` after `sub x16, x6, #imm` (`b`: the immediate is a frame's bytes).
pub open spec fn set16s(f: Facts, b: bool) -> Facts {
    Facts { sd: b, ..no16(f) }
}

/// `f` after `sub x16, x16, #imm` (`b`: the immediate is a frame's bytes;
/// BT-link): from a frame end above the region's base and at most its
/// limit, the frame below it ends at most at the limit. It cannot wrap:
/// the base is at least 64 KiB, a frame under 4 KiB. A frame's bytes are
/// a multiple of 8, so a word-aligned x16 stays so.
pub open spec fn set16k(f: Facts, b: bool) -> Facts {
    Facts { lk: b && f.g4 && f.le7, al16: b && f.al16, ..no16(f) }
}

/// `f` after `subs w8, w8, #k`: the flags are the charge's.
pub open spec fn charged8(f: Facts) -> Facts {
    Facts { s8: true, fc: false, fx2: false, f167: false, f164: false, f151: false, f16: false, f11: false, ..f }
}

/// `f` after `add x2, x2, #1`.
pub open spec fn fwd2(f: Facts) -> Facts {
    Facts { le: f.lt, nz: true, inc: true, lt: false, fc: false, fx2: false, d10: false, r16: false, ..f }
}

/// `f` after `sub x2, x2, #1` (from `x2 > 0`).
pub open spec fn giveback2(f: Facts) -> Facts {
    Facts { lt: f.le, nz: false, inc: false, fc: false, fx2: false, d10: false, r16: false, ..f }
}

/// `f` after the position moved back to any value: what x2 held is gone.
pub open spec fn back2(f: Facts) -> Facts {
    Facts { lt: false, le: false, nz: false, fc: false, fx2: false, inc: false, d10: false, r16: false, ..f }
}

/// The facts after `i` from `f` along the edge `tk` (the branch taken;
/// false for every other instruction), for the layout `sh`.
pub open spec fn transfer(f: Facts, i: Insn, tk: bool, sh: Shape) -> Facts {
    match i {
        Insn::BCond { cond, .. } => t_cond(f, cond, tk),
        Insn::CbW { .. } => f,
        Insn::CmpX2X1 => Facts { fc: true, fx2: true, f167: false, f164: false, f151: false, f16: false, f11: false, ..f },
        Insn::CmpImm { .. } => noflags(f),
        Insn::CmpW10W11 => noflags(f),
        Insn::CmpReg { n, m } => Facts {
            fc: false,
            fx2: n == 2,
            f167: n == 16 && m == 7,
            f164: n == 16 && m == 4,
            f151: n == 15 && m == 1,
            f16: false,
            f11: n == 11 && (m == 1 || (m == 12 && (f.w12 || (sh.x12 && !f.fresh8)))),
            ..f
        },
        Insn::SubsX13 { .. } => noflags(f),
        Insn::LdrBlk { .. } => t_frame(f, i, sh),
        Insn::Movz { .. } => t_frame(f, i, sh),
        Insn::AddImm { .. } => t_frame(f, i, sh),
        Insn::SubImm { .. } => t_frame(f, i, sh),
        Insn::Mov { .. } => t_frame(f, i, sh),
        Insn::SubsW8 { .. } => t_frame(f, i, sh),
        Insn::CbX { r, nz, .. } => if r == 9 {
            t_cbx9(f, nz, tk)
        } else {
            f
        },
        _ => t_regs(f, i),
    }
}

/// [`transfer`] for `cbz` and `cbnz x9` (BT-link): `cbnz x9` not taken
/// after `and x9, x16, #7` ([`Facts::a9`]) leaves x16's low three bits
/// zero, so x16 is word-aligned from the region's base, itself 8-aligned
/// ([`premise`]; [`Facts::al16`]). `cbz x9` tells nothing on its
/// fall-through. Opaque, so that the proofs over the other registers'
/// `cbz` and `cbnz` see only `f`; [`lemma_step_cb`],
/// [`lemma_transfer_credit`] and [`t_cbx9_exec`] reveal it.
#[verifier::opaque]
pub open spec fn t_cbx9(f: Facts, nz: bool, tk: bool) -> Facts {
    Facts { al16: f.al16 || (f.a9 && nz && !tk), ..f }
}

/// [`transfer`] for a conditional branch: what the branch, taken or not,
/// tells of the compare before it.
pub open spec fn t_cond(f: Facts, c: Cond, tk: bool) -> Facts {
    let lo = (tk && c == Cond::Lo) || (!tk && c == Cond::Hs);
    let hs = (tk && c == Cond::Hs) || (!tk && c == Cond::Lo);
    let ls = (tk && c == Cond::Ls) || (!tk && c == Cond::Hi);
    let hi = (tk && c == Cond::Hi) || (!tk && c == Cond::Ls);
    let k = t_link(f, hi, ls, hs);
    Facts {
        lt: f.lt || (f.fc && lo),
        le: f.le || (f.fc && ls),
        nz: f.nz || (f.fx2 && hi),
        room: f.room || (f.ad && f.f167 && ls),
        pop: f.pop || (f.sd && f.f164 && hs),
        fx: f.fx || (f.sd && f.f164 && f.fr && hs) || k.2,
        g4: k.0,
        le7: k.1,
        l15: f.l15 || (f.f151 && lo),
        r16: f.r16 || (f.f16 && f.d10 && hs),
        e11: f.e11 || (f.f11 && ls),
        s8: false,
        ch: f.ch || (f.s8 && !tk && c == Cond::Lo),
        paid: f.paid || (f.s8 && !tk && c == Cond::Lo),
        ..f
    }
}

/// [`t_cond`]'s rules for the call link (BT-link), from the branch's
/// outcome on the compare before it (`hi`, `ls`, `hs`): `x16 > x4` after
/// `cmp x16, x4` and `hi` ([`Facts::g4`]), `x16 <= x7` after `cmp x16,
/// x7` and `ls` ([`Facts::le7`]), and the frame at x16 in the region
/// after `cmp x16, x4` and `hs` when `x16 + FS <= x7` ([`Facts::lk`])
/// and x16 is word-aligned ([`Facts::al16`]), beside the pop guard's
/// rule. Opaque, so that the proofs that unfold `t_cond` over facts
/// without the link's see none of it; only [`lemma_step_bcond`] and
/// [`t_cond_exec`] reveal it.
#[verifier::opaque]
pub open spec fn t_link(f: Facts, hi: bool, ls: bool, hs: bool) -> (bool, bool, bool) {
    (f.g4 || (f.f164 && hi), f.le7 || (f.f167 && ls), f.lk && f.al16 && f.f164 && f.fr && hs)
}

/// [`transfer`] for the position's moves and the unit, class and frame
/// loads.
pub open spec fn t_regs(f: Facts, i: Insn) -> Facts {
    match i {
        Insn::LdrbSubject { t, .. } => loadb(f, t),
        Insn::LdrbTable { t, .. } => loadb(f, t),
        Insn::AddX2 => fwd2(f),
        Insn::SubX2 { .. } => giveback2(f),
        Insn::FrLdr { t, .. } => if t == 2 {
            back2(f)
        } else if t == 9 {
            lost9(f)
        } else {
            set_r(f, t as int)
        },
        Insn::SubLen => t_vec(f, i),
        Insn::CmpX10_16 => t_vec(f, i),
        Insn::FmovX10 => t_vec(f, i),
        Insn::Rbit => t_vec(f, i),
        Insn::Clz => t_vec(f, i),
        Insn::AddX2By16 => t_vec(f, i),
        Insn::AddX2Lsr => t_vec(f, i),
        Insn::AddReg { d, .. } => add_r(f, d),
        Insn::AndX9X16 => Facts { a9: true, ..f },
        _ => f,
    }
}

/// `f` after `add xD, xN, xM` into `d` (10, 11 or 14): what x10, x11 or
/// x15 held is gone when it is the one written. One constructor, not a
/// choice of [`lost10`] or [`set_r`] (the prover's cost).
pub open spec fn add_r(f: Facts, d: u32) -> Facts {
    let ten = d == 10;
    Facts {
        d10: !ten && f.d10,
        f16: !ten && f.f16,
        c64: !ten && f.c64,
        u10: !ten && f.u10,
        k10: !ten && f.k10,
        l15: d != 15 && f.l15,
        f151: d != 15 && f.f151,
        u11: d != 11 && f.u11,
        k11: d != 11 && f.k11,
        e11: d != 11 && f.e11,
        f11: d != 11 && f.f11,
        ..f
    }
}

/// `f` after any value into x10: what it held is gone.
pub open spec fn lost10(f: Facts) -> Facts {
    Facts { d10: false, f16: false, c64: false, u10: false, k10: false, ..f }
}

/// `f` after any value into x11: what it held is gone.
pub open spec fn no11(f: Facts) -> Facts {
    Facts { u11: false, k11: false, e11: false, f11: false, ..f }
}

/// `f` after a byte into `wT` (`t` 9, 10 or 11): a unit, a class or a
/// fold table's entry. One constructor, not a choice of three (the
/// prover's cost).
pub open spec fn loadb(f: Facts, t: u32) -> Facts {
    let ten = t == 10;
    let elv = t == 11;
    Facts {
        b9: t == 9 || f.b9,
        a9: t != 9 && f.a9,
        d10: !ten && f.d10,
        f16: !ten && f.f16,
        c64: !ten && f.c64,
        u10: ten || f.u10,
        k10: !ten && f.k10,
        u11: elv || f.u11,
        k11: !elv && f.k11,
        e11: !elv && f.e11,
        f11: !elv && f.f11,
        ..f
    }
}

/// `f` after `add x10, x10, #imm` (or `add x11, x11, #imm`, `r` 11) from
/// `xN`: the unit's index into the fold table when it was a unit and the
/// immediate is [`FOLD`] (BT-ref-i).
pub open spec fn fold_add(f: Facts, r: u32, n: u32, imm: u32) -> Facts {
    let ten = r == 10;
    Facts {
        d10: !ten && f.d10,
        f16: !ten && f.f16,
        c64: !ten && f.c64,
        u10: !ten && f.u10,
        k10: if ten { f.u10 && n == 10 && imm == FOLD } else { f.k10 },
        u11: ten && f.u11,
        k11: if ten { f.k11 } else { f.u11 && n == 11 && imm == FOLD },
        e11: ten && f.e11,
        f11: ten && f.f11,
        ..f
    }
}

/// [`transfer`] for the vector skip's scalar forms: the units left into x10,
/// its compare with 16, the mask's move and bit counts into x10, and the
/// position's moves by 16 and to the first lane found.
pub open spec fn t_vec(f: Facts, i: Insn) -> Facts {
    match i {
        Insn::SubLen => Facts { d10: f.le, f16: false, c64: false, u10: false, k10: false, ..f },
        Insn::CmpX10_16 => Facts { fc: false, fx2: false, f167: false, f164: false, f151: false, f16: true, f11: false, ..f },
        Insn::Clz => Facts { d10: false, f16: false, c64: true, u10: false, k10: false, ..f },
        Insn::AddX2By16 => Facts { le: f.r16, nz: true, inc: true, lt: false, fc: false, fx2: false, d10: false, r16: false, ..f },
        Insn::AddX2Lsr => Facts { le: f.r16 && f.c64, lt: false, fc: false, fx2: false, d10: false, r16: false, ..f },
        _ => Facts { d10: false, f16: false, c64: false, u10: false, k10: false, ..f },
    }
}

/// [`transfer`] for the block loads, `movz`, the frame pointer and the
/// frame top's moves, and a call's charge.
pub open spec fn t_frame(f: Facts, i: Insn, sh: Shape) -> Facts {
    match i {
        Insn::LdrBlk { t, .. } => if t == 8 {
            loaded8(f)
        } else if t == 2 {
            back2(f)
        } else if t == 16 {
            no16(f)
        } else {
            set_r(f, t as int)
        },
        Insn::Movz { t, .. } => if t == 0 {
            lost0(f)
        } else {
            set_r(f, 11)
        },
        Insn::AddImm { d, n, imm } => if d == 16 {
            set16a(f, imm as int == fsb(sh))
        } else if d == 15 {
            set_r(f, 15)
        } else {
            fold_add(f, d, n, imm)
        },
        Insn::SubImm { d, n, imm } => if d == 16 && n == 16 {
            set16k(f, imm as int == fsb(sh))
        } else if d == 16 {
            set16s(f, imm as int == fsb(sh))
        } else {
            set_r(f, d as int)
        },
        Insn::Mov { d, .. } => if d == 6 {
            moved6(f)
        } else if d == 1 {
            moved1(f)
        } else if d == 12 {
            Facts { w12: f.w1, ..f }
        } else {
            f
        },
        Insn::SubsW8 { .. } => charged8(f),
        _ => f,
    }
}

/// `f` after `mov x6, x16`: a push (under `room`) takes the charged call,
/// a pop (under `pop`) lowers the credit; the frame top is in the region
/// after either, and nothing of the old top or x16's relation to it is
/// left.
pub open spec fn moved6(f: Facts) -> Facts {
    Facts {
        fr: f.fr && (f.room || f.pop),
        ch: f.ch && !f.room,
        paid: f.paid || f.pop,
        ad: false,
        sd: false,
        room: false,
        pop: false,
        f167: false,
        f164: false,
        ..f
    }
}

/// `f` after `mov x1, x11` (BT-send): every fact that read the old end
/// is gone, and x1 is no longer known to be the whole length.
pub open spec fn moved1(f: Facts) -> Facts {
    Facts { lt: false, le: false, fc: false, l15: false, f151: false, d10: false, r16: false, w1: false, ..f }
}

/// What `i` needs of the facts before it (and of the layout): the base and
/// the bound of a subject load, a byte for a class load, room for `add
/// x2`, a frame's bytes in the frame pointer's immediate, the guards of
/// the frame accesses and of the frame top's moves, and the credit's
/// rules for the position's backward moves and for a call's charge. A
/// charge's flags (`s8`) are read only by its `b.lo`.
pub open spec fn ok_bt(f: Facts, i: Insn, sh: Shape) -> bool {
    &&& f.s8 ==> !f.fresh8 && (i matches Insn::BCond { cond, .. } && cond == Cond::Lo)
    &&& match i {
        Insn::LdrbSubject { m, .. } => f.base && (m == 2 ==> f.lt) && (m != 2 ==> f.l15),
        Insn::LdrQ => f.base && f.r16,
        Insn::AddX2By16 => f.r16,
        Insn::AddX2Lsr => f.r16 && f.c64,
        Insn::LdrbTable { t, .. } => if t == 9 {
            f.b9
        } else if t == 10 {
            f.k10
        } else {
            f.k11
        },
        Insn::AddX2 => f.lt,
        Insn::SubX2 { .. } => f.nz && f.paid,
        Insn::FrLdr { t, k } => f.fx && k < sh.fw && (t == 2 ==> f.paid),
        Insn::FrStr { k, .. } => f.room && k < sh.fw,
        Insn::LdrBlk { t, k } => k < sh.bw && (t == 8 ==> f.fresh8) && (t == 2 ==> f.paid),
        Insn::StrBlk { k, .. } => sh.slo <= k < sh.shi,
        Insn::AddImm { d, imm, .. } => d == 16 ==> imm as int == fsb(sh),
        Insn::SubImm { d, imm, .. } => d == 16 ==> imm as int == fsb(sh),
        Insn::Mov { d, .. } => (d == 6 ==> (f.room && f.ch) || f.pop) && (d == 1 ==> f.e11) && (d == 12 ==> f.w1),
        Insn::SubsW8 { .. } => !f.fresh8,
        _ => true,
    }
}

/// Every access `i` makes from `m` is in bounds.
pub open spec fn safe_bt(m: Mach, i: Insn, e: BtEnv, sh: Shape) -> bool {
    let x = m.x;
    match i {
        Insn::LdrbSubject { m, .. } => x[0] == e.base && x[m as int] < e.len && x[m as int] < x[1],
        Insn::LdrQ => x[0] == e.base && x[2] + 16 <= e.len && x[2] + 16 <= x[1],
        Insn::LdrbTable { t, .. } => if t == 9 {
            x[9] < 256
        } else {
            FOLD <= x[t as int] && x[t as int] < FOLD + 256
        },
        Insn::LdrBlk { k, .. } => k < sh.bw,
        Insn::StrBlk { k, .. } => sh.slo <= k < sh.shi,
        Insn::FrStr { k, .. } => k < sh.fw && e.frames <= x[6] && x[6] + fsb(sh) <= e.limit,
        Insn::FrLdr { k, .. } => k < sh.fw && e.frames <= x[16] && x[16] + fsb(sh) <= e.limit,
        _ => true,
    }
}

/// The code at `t` returns at once: `ret`, or `movz w0, #s; ret`.
pub open spec fn exit_bt(is: Seq<Insn>, t: int) -> bool {
    &&& 0 <= t < is.len()
    &&& (is[t] is Ret || (is[t] matches Insn::Movz { t: r, .. } && r == 0 && t + 1 < is.len() && is[t + 1] is Ret))
}

/// The successors of the instruction at `pc` keep the facts, land in the
/// code, and a back edge (but to an exit) is taken only after the position
/// advanced or the credit fell, to a head that has neither. Every
/// instruction has the frame top in the region, and but at an exit the
/// position within the window or the credit fallen.
pub open spec fn succ_bt(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, pc: int) -> bool {
    let i = is[pc];
    let n = is.len();
    let f = fs[pc];
    &&& !(i is Ret || i is B) ==> pc + 1 < n && sub(fs[pc + 1], transfer(f, i, false, sh))
    &&& (i is B || is_cond(i)) ==> 0 <= target(pc, i) < n && sub(fs[target(pc, i)], transfer(f, i, true, sh))
    &&& (i is B || is_cond(i)) && target(pc, i) <= pc && !exit_bt(is, target(pc, i)) ==> (f.inc || f.paid)
        && !fs[target(pc, i)].inc && !fs[target(pc, i)].paid
    &&& f.fr
    &&& !exit_bt(is, pc) ==> f.le || f.paid
    &&& f.s8 && is_cond(i) ==> exit_bt(is, target(pc, i))
}

/// `fs` certifies that `is`, the code `ws` decoded, is safe and returns:
/// every word decodes, entry holds `fs[0]`, every instruction is in
/// bounds under its facts and keeps them along each edge.
pub open spec fn cert_bt(ws: Seq<u32>, is: Seq<Insn>, fs: Seq<Facts>, sh: Shape) -> bool {
    &&& shape_ok(sh)
    &&& ws.len() > 0
    &&& is.len() == ws.len() && fs.len() == ws.len()
    &&& sub(fs[0], entry_facts())
    &&& forall|pc: int| 0 <= pc < ws.len() ==> wf_bt(#[trigger] is[pc]) && enc(is[pc]) == ws[pc]
    &&& forall|pc: int| 0 <= pc < ws.len() ==> ok_bt(#[trigger] fs[pc], is[pc], sh)
    &&& forall|pc: int| 0 <= pc < ws.len() ==> #[trigger] succ_bt(is, fs, sh, pc)
    &&& sh.x12 ==> x12_ok(is, fs, sh)
}

/// For a layout whose x12 holds the whole length (BT-send): the calls'
/// load at `pc` has x12 the length, and no edge from `pc` drops "w8 not
/// loaded" ([`Facts::fresh8`]) but by the load, so x12's clause in
/// [`holds_bt`] holds wherever the facts say the calls are loaded.
pub open spec fn x12_edge(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, pc: int) -> bool {
    let i = is[pc];
    let f = fs[pc];
    &&& (i matches Insn::LdrBlk { t, .. } && t == 8) ==> f.w12
    &&& !(i is Ret || i is B) ==> (transfer(f, i, false, sh).fresh8 ==> fs[pc + 1].fresh8)
    &&& (i is B || is_cond(i)) ==> (transfer(f, i, true, sh).fresh8 ==> fs[target(pc, i)].fresh8)
}

/// [`x12_edge`] at every instruction, and the calls not loaded at the
/// entry.
pub open spec fn x12_ok(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape) -> bool {
    &&& fs[0].fresh8
    &&& forall|pc: int| 0 <= pc < is.len() ==> #[trigger] x12_edge(is, fs, sh, pc)
}

/// The registers above x17 are as in `m`: x18 (the platform register),
/// the callee-saved x19 to x29, the link register and `sp` (31 here).
pub open spec fn kept_bt(n: Mach, m: Mach) -> bool {
    forall|q: int| 18 <= q < 32 ==> #[trigger] n.x[q] == m.x[q]
}

/// What [`lemma_step_bt`] needs of `i` from `m`.
pub open spec fn pre_bt(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape) -> bool {
    &&& inv_bt(m, e)
    &&& premise(e)
    &&& shape_ok(sh)
    &&& holds_bt(f, m, e, sh)
    &&& wf_bt(i)
    &&& ok_bt(f, i, sh)
    &&& f.fr
    &&& sh.x12 && (i matches Insn::LdrBlk { t, .. } && t == 8) ==> f.w12
}

/// What [`lemma_step_bt`] proves of `i` from `m`.
pub open spec fn sound_bt(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int) -> bool {
    &&& safe_bt(m, i, e, sh)
    &&& step(m, i, v) matches Some(n) ==> inv_bt(n, e) && holds_bt(transfer(f, i, is_cond(i) && taken(m, i), sh), n, e, sh)
        && n.pc == next_pc(m, i)->0 && kept_bt(n, m)
}

/// Writing a 64-bit value to a register the ABI does not fix, below x18,
/// keeps the invariant and the registers above x17.
proof fn lemma_inv_set(m: Mach, n: Mach, e: BtEnv, r: int, v: int)
    requires
        inv_bt(m, e),
        n.x == m.x.update(r, v),
        0 <= r < 18,
        r != 1 && r != 3 && r != 4 && r != 5 && r != 7,
        0 <= v < m64(),
    ensures
        inv_bt(n, e),
        kept_bt(n, m),
{
    assert forall|q: int| 0 <= q < 32 implies 0 <= #[trigger] n.x[q] < m64() by {
        assert(0 <= m.x[q] < m64());
    }
}

/// One instruction keeps the invariant and the facts along the edge it
/// takes, and is in bounds; by the kind of `i`.
proof fn lemma_step_bt(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    match i {
        Insn::BCond { .. } => lemma_step_bcond(f, i, m, e, sh, v),
        Insn::CbW { .. } => lemma_step_cb(f, i, m, e, sh, v),
        Insn::CbX { .. } => lemma_step_cb(f, i, m, e, sh, v),
        Insn::B { .. } => lemma_step_cb(f, i, m, e, sh, v),
        Insn::CmpX2X1 => lemma_step_cmp(f, i, m, e, sh, v),
        Insn::CmpImm { .. } => lemma_step_cmp(f, i, m, e, sh, v),
        Insn::CmpW10W11 => lemma_step_cmp(f, i, m, e, sh, v),
        Insn::CmpReg { .. } => lemma_step_cmp(f, i, m, e, sh, v),
        Insn::SubsX13 { .. } => lemma_step_subs(f, i, m, e, sh, v),
        Insn::AddX2 => lemma_step_add2(f, i, m, e, sh, v),
        Insn::SubX2 { .. } => lemma_step_sub2(f, i, m, e, sh, v),
        Insn::LdrbSubject { t, m: r } => if t == 10 && r == 2 {
            lemma_step_byte10(f, i, m, e, sh, v)
        } else {
            lemma_step_byte(f, i, m, e, sh, v)
        },
        Insn::LdrbTable { .. } => lemma_step_byte(f, i, m, e, sh, v),
        Insn::FrLdr { .. } => lemma_step_frload(f, i, m, e, sh, v),
        Insn::LdrBlk { .. } => lemma_step_blkload(f, i, m, e, sh, v),
        Insn::AddImm { .. } => lemma_step_addimm(f, i, m, e, sh, v),
        Insn::SubImm { .. } => lemma_step_subimm(f, i, m, e, sh, v),
        Insn::Mov { d, .. } => if d == 1 || d == 12 {
            lemma_step_mov_end(f, i, m, e, sh, v)
        } else {
            lemma_step_mov(f, i, m, e, sh, v)
        },
        Insn::AddReg { .. } => lemma_step_addreg(f, i, m, e, sh, v),
        Insn::SubsW8 { .. } => lemma_step_subsw8(f, i, m, e, sh, v),
        Insn::Movz { .. } => lemma_step_movz(f, i, m, e, sh, v),
        Insn::SubLen => lemma_step_sublen(f, i, m, e, sh, v),
        Insn::FmovX10 => lemma_step_x10(f, i, m, e, sh, v),
        Insn::Rbit => lemma_step_x10(f, i, m, e, sh, v),
        Insn::Clz => lemma_step_clz(f, i, m, e, sh, v),
        Insn::CmpX10_16 => lemma_step_cmp16(f, i, m, e, sh, v),
        Insn::AddX2By16 => lemma_step_by16(f, i, m, e, sh, v),
        Insn::AddX2Lsr => lemma_step_addlsr(f, i, m, e, sh, v),
        Insn::AndX9X16 => lemma_step_and9(f, i, m, e, sh, v),
        _ => lemma_step_other(f, i, m, e, sh, v),
    }
}

/// [`lemma_step_bt`] for `b.cond`.
#[verifier::spinoff_prover]
proof fn lemma_step_bcond(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i is BCond,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    reveal(t_link);
    if f.sd || f.al16 {
        // The pop guard's frame is below the top; the link's is aligned.
        assert(fp16(m.x[6], m.x[16], e, fsb(sh))) by {
            reveal(fp16);
        }
    }
    if let Some(n) = step(m, i, v) {
        assert(n.x == m.x && n.fa == m.fa && n.fb == m.fb);
    }
}

/// [`lemma_step_bt`] for `cbz`, `cbnz` and `b`: `cbnz x9` not taken
/// under [`Facts::a9`] leaves x16's low three bits zero ([`t_cbx9`]).
#[verifier::spinoff_prover]
proof fn lemma_step_cb(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i is CbW || i is CbX || i is B,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    reveal(step_bt);
    reveal(t_cbx9);
    if let Some(n) = step(m, i, v) {
        assert(n.x == m.x && n.fa == m.fa && n.fb == m.fb);
        if let Insn::CbX { r, nz, .. } = i {
            if r == 9 && nz && !taken(m, i) && f.a9 {
                assert(m.x[9] == 0);
                lemma_al8_zero(m.x[16], e);
            }
        }
    }
}

/// A word-aligned address is word-aligned from the 8-aligned region base
/// ([`al8`]).
proof fn lemma_al8_zero(a: int, e: BtEnv)
    requires
        a % 8 == 0,
        e.frames % 8 == 0,
    ensures
        al8(a, e),
{
    reveal(al8);
    assert((a - e.frames) % 8 == 0) by (nonlinear_arith)
        requires
            a % 8 == 0,
            e.frames % 8 == 0,
    ;
}

/// `a - k`, wrapped to 64 bits, stays word-aligned from the region's
/// base when `a` is and `k` is a multiple of 8 ([`al8`]).
proof fn lemma_al8_sub(a: int, k: int, e: BtEnv)
    requires
        al8(a, e),
        0 <= a < m64(),
        0 <= k < m64(),
        k % 8 == 0,
    ensures
        al8((a - k) % m64(), e),
{
    reveal(al8);
    let z = (a - k) % m64();
    assert(z == a - k || z == a - k + m64());
    assert((z - e.frames) % 8 == 0) by (nonlinear_arith)
        requires
            (a - e.frames) % 8 == 0,
            k % 8 == 0,
            z == a - k || z == a - k + 0x1_0000_0000_0000_0000,
    ;
}

/// [`lemma_step_bt`] for the compares.
#[verifier::spinoff_prover]
proof fn lemma_step_cmp(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i is CmpX2X1 || i is CmpImm || i is CmpReg || i is CmpW10W11,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    reveal(step_bt);
    if let Some(n) = step(m, i, v) {
        assert(n.x == m.x);
    }
}

/// [`lemma_step_bt`] for a heap charge.
#[verifier::spinoff_prover]
proof fn lemma_step_subs(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i is SubsX13,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    reveal(step_bt);
    if let Insn::SubsX13 { imm } = i {
        if let Some(n) = step(m, i, v) {
            assert(0 <= m.x[13] < m64());
            lemma_inv_set(m, n, e, 13, (m.x[13] - imm) % m64());
        }
    }
}

/// [`lemma_step_bt`] for `add x2, x2, #1`.
#[verifier::spinoff_prover]
proof fn lemma_step_add2(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i is AddX2,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    let x = m.x;
    assert(0 <= x[2] < m64() && 0 <= x[1] < m64());
    if let Some(n) = step(m, i, v) {
        lemma_inv_set(m, n, e, 2, (x[2] + 1) % m64());
    }
}

/// [`lemma_step_bt`] for `sub x2, x2, #1`.
#[verifier::spinoff_prover]
proof fn lemma_step_sub2(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i is SubX2,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    let x = m.x;
    assert(0 <= x[2] < m64() && 0 <= x[1] < m64());
    if let Some(n) = step(m, i, v) {
        lemma_inv_set(m, n, e, 2, (x[2] - 1) % m64());
    }
}

/// [`lemma_step_bt`] for the byte loads.
#[verifier::spinoff_prover]
proof fn lemma_step_byte(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i is LdrbSubject || i is LdrbTable,
        i != (Insn::LdrbSubject { t: 10, m: 2 }),
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    if let Some(n) = step(m, i, v) {
        let t = match i {
            Insn::LdrbSubject { t, .. } => t,
            Insn::LdrbTable { t, .. } => t,
            _ => 9,
        };
        lemma_inv_set(m, n, e, t as int, v % 256);
        assert(n.x == m.x.update(t as int, v % 256));
        lemma_loadb(f, m, n, e, sh, t, v % 256);
        assert(transfer(f, i, false, sh) == loadb(f, t));
    }
}

/// A byte into `wT` (`t` 9, 10 or 11): [`loadb`]'s facts hold after it.
proof fn lemma_loadb(f: Facts, m: Mach, n: Mach, e: BtEnv, sh: Shape, t: u32, val: int)
    requires
        holds_bt(f, m, e, sh),
        m.x.len() == 32,
        t == 9 || t == 10 || t == 11,
        n.x == m.x.update(t as int, val),
        0 <= val < 256,
        n.fa == m.fa && n.fb == m.fb,
    ensures
        holds_bt(loadb(f, t), n, e, sh),
{
    if t == 9 {
        lemma_holds_x9(f, m, n, e, sh, val);
        lemma_loadb_from(lost9(f), f, n, e, sh, t);
    } else if t == 10 {
        lemma_holds_x10(f, m, n, e, sh, val);
        lemma_loadb_from(lost10(f), f, n, e, sh, t);
    } else {
        lemma_holds_set(f, m, n, e, sh, 11, val);
        lemma_loadb_from(set_r(f, 11), f, n, e, sh, t);
    }
}

/// [`loadb`]'s facts from those without the register's, and the byte.
proof fn lemma_loadb_from(g: Facts, f: Facts, n: Mach, e: BtEnv, sh: Shape, t: u32)
    requires
        holds_bt(g, n, e, sh),
        t == 9 ==> g == lost9(f),
        t == 10 ==> g == lost10(f),
        t == 11 ==> g == set_r(f, 11),
        t == 9 || t == 10 || t == 11,
        0 <= n.x[t as int] < 256,
    ensures
        holds_bt(loadb(f, t), n, e, sh),
{
}

/// Writing any value to x10 keeps the facts [`lost10`] leaves.
proof fn lemma_holds_x10(f: Facts, m: Mach, n: Mach, e: BtEnv, sh: Shape, val: int)
    requires
        holds_bt(f, m, e, sh),
        m.x.len() == 32,
        n.x == m.x.update(10, val),
        n.fa == m.fa && n.fb == m.fb,
    ensures
        holds_bt(lost10(f), n, e, sh),
{
    let g = lost10(f);
    lemma_lost10_holds(f, m, e, sh);
    assert forall|r: int| 0 <= r < 32 && r != 10 implies #[trigger] n.x[r] == m.x[r] by {}
    lemma_holds_moved10(g, m, n, e, sh);
}

/// [`lost10`] of facts that hold.
proof fn lemma_lost10_holds(f: Facts, m: Mach, e: BtEnv, sh: Shape)
    requires
        holds_bt(f, m, e, sh),
    ensures
        holds_bt(lost10(f), m, e, sh),
{
}

/// Facts with none of x10's hold whatever x10 holds.
proof fn lemma_holds_moved10(g: Facts, m: Mach, n: Mach, e: BtEnv, sh: Shape)
    requires
        holds_bt(g, m, e, sh),
        !g.d10 && !g.f16 && !g.c64 && !g.u10 && !g.k10,
        m.x.len() == 32,
        n.x.len() == 32,
        forall|r: int| 0 <= r < 32 && r != 10 ==> #[trigger] n.x[r] == m.x[r],
        n.fa == m.fa && n.fb == m.fb,
    ensures
        holds_bt(g, n, e, sh),
{
    assert(n.x[0] == m.x[0] && n.x[1] == m.x[1] && n.x[2] == m.x[2] && n.x[6] == m.x[6] && n.x[7] == m.x[7]
        && n.x[4] == m.x[4] && n.x[8] == m.x[8] && n.x[9] == m.x[9] && n.x[15] == m.x[15] && n.x[16] == m.x[16]
        && n.x[11] == m.x[11]);
}

/// [`lemma_step_bt`] for a frame load.
#[verifier::spinoff_prover]
proof fn lemma_step_frload(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i is FrLdr,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    reveal(step_bt);
    if let Insn::FrLdr { t, .. } = i {
        if let Some(n) = step(m, i, v) {
            lemma_inv_set(m, n, e, t as int, v % m64());
            if t == 2 {
                lemma_holds_x2(f, m, n, e, sh, v % m64());
                assert(transfer(f, i, false, sh) == back2(f));
            } else if t == 9 {
                lemma_holds_x9(f, m, n, e, sh, v % m64());
                assert(transfer(f, i, false, sh) == lost9(f));
            } else {
                lemma_holds_set(f, m, n, e, sh, t as int, v % m64());
                assert(transfer(f, i, false, sh) == set_r(f, t as int));
            }
        }
    }
}

/// [`lemma_step_bt`] for `and x9, x16, #7`: x9 is written, below 8, so
/// the other fact of x9 (`x9 < 256`, [`Facts::b9`]) still holds, and x9
/// is x16's low three bits ([`Facts::a9`]); nothing is accessed.
#[verifier::spinoff_prover]
proof fn lemma_step_and9(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i == Insn::AndX9X16,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    reveal(step_bt);
    if let Some(n) = step(m, i, v) {
        assert(0 <= m.x[16] < m64());
        lemma_inv_set(m, n, e, 9, m.x[16] % 8);
        assert(transfer(f, i, false, sh) == (Facts { a9: true, ..f }));
        assert(n.x[0] == m.x[0] && n.x[1] == m.x[1] && n.x[2] == m.x[2] && n.x[6] == m.x[6] && n.x[7] == m.x[7]
            && n.x[4] == m.x[4] && n.x[8] == m.x[8] && n.x[15] == m.x[15] && n.x[16] == m.x[16] && n.x[10]
            == m.x[10] && n.x[11] == m.x[11] && n.x[12] == m.x[12]);
        assert(n.x[9] < 256);
    }
}

/// Writing any value to x2 keeps the facts [`back2`] leaves.
proof fn lemma_holds_x2(f: Facts, m: Mach, n: Mach, e: BtEnv, sh: Shape, val: int)
    requires
        holds_bt(f, m, e, sh),
        m.x.len() == 32,
        n.x == m.x.update(2, val),
        n.fa == m.fa && n.fb == m.fb,
    ensures
        holds_bt(back2(f), n, e, sh),
{
    assert(n.x[0] == m.x[0] && n.x[1] == m.x[1] && n.x[6] == m.x[6] && n.x[7] == m.x[7] && n.x[4] == m.x[4]
        && n.x[8] == m.x[8] && n.x[9] == m.x[9] && n.x[15] == m.x[15] && n.x[16] == m.x[16] && n.x[10] == m.x[10]
        && n.x[11] == m.x[11]);
}

/// Writing any value to x9 keeps the facts [`lost9`] leaves.
proof fn lemma_holds_x9(f: Facts, m: Mach, n: Mach, e: BtEnv, sh: Shape, val: int)
    requires
        holds_bt(f, m, e, sh),
        m.x.len() == 32,
        n.x == m.x.update(9, val),
        n.fa == m.fa && n.fb == m.fb,
    ensures
        holds_bt(lost9(f), n, e, sh),
{
    assert(n.x[0] == m.x[0] && n.x[1] == m.x[1] && n.x[2] == m.x[2] && n.x[6] == m.x[6] && n.x[7] == m.x[7]
        && n.x[4] == m.x[4] && n.x[8] == m.x[8] && n.x[15] == m.x[15] && n.x[16] == m.x[16] && n.x[10] == m.x[10]
        && n.x[11] == m.x[11]);
}

/// `f` after a scratch register `r` (x11, x13, x14, x15 or x17) is
/// written: the facts of x15 or x11 are gone when it is the one written.
pub open spec fn set_r(f: Facts, r: int) -> Facts {
    Facts {
        l15: r != 15 && f.l15,
        f151: r != 15 && f.f151,
        u11: r != 11 && f.u11,
        k11: r != 11 && f.k11,
        e11: r != 11 && f.e11,
        f11: r != 11 && f.f11,
        ..f
    }
}

/// Writing a scratch register (x11, x13, x14, x15 or x17) keeps the facts,
/// but those of x15 or x11 when it is the one written ([`set_r`]): the
/// facts dropped first, then the register moved (one prover query each).
proof fn lemma_holds_set(f: Facts, m: Mach, n: Mach, e: BtEnv, sh: Shape, r: int, val: int)
    requires
        holds_bt(f, m, e, sh),
        m.x.len() == 32,
        n.x == m.x.update(r, val),
        n.fa == m.fa && n.fb == m.fb,
        r == 11 || r == 13 || r == 14 || r == 15 || r == 17,
    ensures
        holds_bt(set_r(f, r), n, e, sh),
{
    lemma_set_r_holds(f, m, e, sh, r);
    lemma_holds_moved(set_r(f, r), m, n, e, sh, r);
}

/// [`set_r`] of facts that hold.
proof fn lemma_set_r_holds(f: Facts, m: Mach, e: BtEnv, sh: Shape, r: int)
    requires
        holds_bt(f, m, e, sh),
    ensures
        holds_bt(set_r(f, r), m, e, sh),
{
}

/// Facts with none of a scratch register's (x11, x13, x14, x15 or x17)
/// hold whatever it holds.
proof fn lemma_holds_moved(g: Facts, m: Mach, n: Mach, e: BtEnv, sh: Shape, r: int)
    requires
        holds_bt(g, m, e, sh),
        r == 11 || r == 13 || r == 14 || r == 15 || r == 17,
        r == 15 ==> !g.l15 && !g.f151,
        r == 11 ==> !g.u11 && !g.k11 && !g.e11 && !g.f11,
        m.x.len() == 32,
        n.x == m.x.update(r, n.x[r]),
        n.fa == m.fa && n.fb == m.fb,
    ensures
        holds_bt(g, n, e, sh),
{
    assert(n.x[0] == m.x[0] && n.x[1] == m.x[1] && n.x[2] == m.x[2] && n.x[6] == m.x[6] && n.x[7] == m.x[7]
        && n.x[4] == m.x[4] && n.x[8] == m.x[8] && n.x[9] == m.x[9] && n.x[16] == m.x[16] && n.x[10] == m.x[10]
        && n.x[12] == m.x[12]);
    if r != 15 {
        assert(n.x[15] == m.x[15]);
    }
    if r != 11 {
        assert(n.x[11] == m.x[11]);
    }
}

/// [`lemma_step_bt`] for a block load.
#[verifier::spinoff_prover]
proof fn lemma_step_blkload(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i is LdrBlk,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    if let Insn::LdrBlk { t, .. } = i {
        if t == 2 || t == 8 {
            lemma_step_blk28(f, i, m, e, sh, v);
        } else if t == 16 {
            lemma_step_blk16(f, i, m, e, sh, v);
        } else {
            lemma_step_blkr(f, i, m, e, sh, v);
        }
    }
}

/// [`lemma_step_blkload`] into x2 or w8.
#[verifier::spinoff_prover]
proof fn lemma_step_blk28(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i matches Insn::LdrBlk { t, .. } && (t == 2 || t == 8),
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    reveal(step_bt);
    if let Insn::LdrBlk { t, .. } = i {
        if let Some(n) = step(m, i, v) {
            lemma_inv_set(m, n, e, t as int, v % m64());
            assert(n.x[12] == m.x[12] && n.x[1] == m.x[1]);
            if t == 2 {
                assert(n.x[15] == m.x[15] && n.x[16] == m.x[16] && n.x[8] == m.x[8] && n.x[11] == m.x[11]);
                assert(transfer(f, i, false, sh) == back2(f));
            } else {
                assert(n.x[11] == m.x[11]);
            }
        }
    }
}

/// [`lemma_step_blkload`] into a scratch register.
#[verifier::spinoff_prover]
proof fn lemma_step_blkr(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i matches Insn::LdrBlk { t, .. } && t != 2 && t != 8 && t != 16,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    hide(holds_bt);
    reveal(step_bt);
    if let Insn::LdrBlk { t, .. } = i {
        if let Some(n) = step(m, i, v) {
            lemma_inv_set(m, n, e, t as int, v % m64());
            assert(n.x == m.x.update(t as int, v % m64()));
            lemma_holds_set(f, m, n, e, sh, t as int, v % m64());
            assert(transfer(f, i, false, sh) == set_r(f, t as int));
        }
    }
}

/// [`lemma_step_blkload`] into x16 (BT-link): every fact of x16 is gone
/// ([`no16`]).
#[verifier::spinoff_prover]
proof fn lemma_step_blk16(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i matches Insn::LdrBlk { t, .. } && t == 16,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    reveal(step_bt);
    if let Some(n) = step(m, i, v) {
        assert(n.x == m.x.update(16, v % m64()));
        lemma_inv_set(m, n, e, 16, v % m64());
        assert(transfer(f, i, false, sh) == no16(f));
    }
}

/// A value in range is its own residue.
proof fn lemma_small(a: int)
    requires
        0 <= a < m64(),
    ensures
        a % m64() == a,
{
    vstd::arithmetic::div_mod::lemma_small_mod(a as nat, m64() as nat);
}

/// [`lemma_step_bt`] for `add x16, x6, #FS` (it cannot wrap: the top is at
/// most the limit, 64 KiB short of the end) and `add x11, x11, #1`.
proof fn lemma_step_addimm(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i is AddImm,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    if let Insn::AddImm { d, .. } = i {
        if d == 16 {
            lemma_step_add16(f, i, m, e, sh, v);
        } else {
            lemma_step_add11(f, i, m, e, sh, v);
        }
    }
}

/// [`lemma_step_addimm`] for `add x16, x6, #FS`.
#[verifier::spinoff_prover]
proof fn lemma_step_add16(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i matches Insn::AddImm { d, .. } && d == 16,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    reveal(step_bt);
    let x = m.x;
    if let Insn::AddImm { imm, .. } = i {
        assert(0 <= x[6] && x[6] + imm < m64());
        lemma_small(x[6] + imm);
        if let Some(n) = step(m, i, v) {
            assert(n.x == x.update(16, x[6] + imm));
            lemma_inv_set(m, n, e, 16, x[6] + imm);
            assert(transfer(f, i, false, sh) == set16a(f, imm as int == fsb(sh)));
        }
    }
}

/// [`lemma_step_addimm`] for `add x11, x11, #1`, a backreference's
/// `add x15, x15, #1` (its cursor's facts are gone) and its unset tests
/// (`add x11, x15, #1`, `add x11, x14, #1`).
#[verifier::spinoff_prover]
proof fn lemma_step_add11(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i matches Insn::AddImm { d, .. } && d != 16,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    if let Insn::AddImm { d, .. } = i {
        if d == 10 {
            lemma_step_add10(f, i, m, e, sh, v);
        } else {
            lemma_step_addr(f, i, m, e, sh, v);
        }
    }
}

/// A unit plus [`FOLD`] is an index into the fold table.
proof fn lemma_add_fold(u: int, val: int)
    requires
        0 <= u < 256,
        val == (u + FOLD) % m64(),
    ensures
        FOLD <= val < FOLD + 256,
{
    lemma_small(u + FOLD);
}

/// What the unit facts say of x10 and x11 (for a proof that hides
/// [`holds_bt`]).
proof fn lemma_holds_units(f: Facts, m: Mach, e: BtEnv, sh: Shape)
    requires
        holds_bt(f, m, e, sh),
    ensures
        f.u10 ==> m.x[10] < 256,
        f.u11 ==> m.x[11] < 256,
{
}

/// [`lemma_step_add11`] for `add x10, x10, #imm`: the fold table's index.
#[verifier::spinoff_prover]
proof fn lemma_step_add10(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i matches Insn::AddImm { d, .. } && d == 10,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    hide(holds_bt);
    reveal(step_bt);
    let x = m.x;
    if let Insn::AddImm { d, n: a, imm } = i {
        assert(a == 10);
        if let Some(n) = step(m, i, v) {
            let val = (x[10] + imm) % m64();
            lemma_inv_set(m, n, e, 10, val);
            assert(n.x == x.update(10, val));
            lemma_holds_x10(f, m, n, e, sh, val);
            if f.u10 && imm == FOLD {
                lemma_holds_units(f, m, e, sh);
                lemma_add_fold(x[10], val);
                assert(n.x[10] == val);
            }
            lemma_fold_from(lost10(f), f, n, e, sh, d, a, imm);
            assert(transfer(f, i, false, sh) == fold_add(f, d, a, imm));
        }
    }
}

/// [`lemma_step_add11`] for `add x11, xN, #imm` and `add x15, xN, #imm`.
#[verifier::spinoff_prover]
proof fn lemma_step_addr(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i matches Insn::AddImm { d, .. } && d != 16 && d != 10,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    if let Insn::AddImm { d, .. } = i {
        if d == 15 {
            lemma_step_addr15(f, i, m, e, sh, v);
        } else {
            lemma_step_addr11(f, i, m, e, sh, v);
        }
    }
}

/// [`lemma_step_addr`] for `add x15, xN, #imm`.
#[verifier::spinoff_prover]
proof fn lemma_step_addr15(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i matches Insn::AddImm { d, .. } && d == 15,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    hide(holds_bt);
    reveal(step_bt);
    let x = m.x;
    if let Insn::AddImm { d, n: a, imm } = i {
        assert(0 <= x[a as int] < m64());
        if let Some(n) = step(m, i, v) {
            let val = (x[a as int] + imm) % m64();
            lemma_inv_set(m, n, e, d as int, val);
            assert(n.x == x.update(d as int, val));
            lemma_holds_set(f, m, n, e, sh, d as int, val);
            assert(transfer(f, i, false, sh) == set_r(f, 15));
        }
    }
}

/// [`lemma_step_addr`] for `add x11, xN, #imm`.
#[verifier::spinoff_prover]
proof fn lemma_step_addr11(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i matches Insn::AddImm { d, .. } && d == 11,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    hide(holds_bt);
    reveal(step_bt);
    let x = m.x;
    if let Insn::AddImm { d, n: a, imm } = i {
        assert(0 <= x[a as int] < m64());
        if let Some(n) = step(m, i, v) {
            let val = (x[a as int] + imm) % m64();
            lemma_inv_set(m, n, e, d as int, val);
            assert(n.x == x.update(d as int, val));
            lemma_holds_set(f, m, n, e, sh, d as int, val);
            if f.u11 && a == 11 && imm == FOLD {
                reveal(holds_bt);
                assert(x[11] < 256);
                lemma_small(x[11] + imm);
                assert(FOLD <= n.x[11] < FOLD + 256);
            }
            lemma_fold_from(set_r(f, 11), f, n, e, sh, d, a, imm);
            assert(transfer(f, i, false, sh) == fold_add(f, d, a, imm));
        }
    }
}

/// [`fold_add`]'s facts from those without the register's, and its value.
proof fn lemma_fold_from(g: Facts, f: Facts, n: Mach, e: BtEnv, sh: Shape, d: u32, a: u32, imm: u32)
    requires
        holds_bt(g, n, e, sh),
        d == 10 || d == 11,
        d == 10 ==> g == lost10(f),
        d == 11 ==> g == set_r(f, 11),
        d == 10 && f.u10 && a == 10 && imm == FOLD ==> FOLD <= n.x[10] < FOLD + 256,
        d == 11 && f.u11 && a == 11 && imm == FOLD ==> FOLD <= n.x[11] < FOLD + 256,
    ensures
        holds_bt(fold_add(f, d, a, imm), n, e, sh),
{
}

/// [`lemma_step_bt`] for `sub x16, x6, #FS` (it cannot wrap: the top is at
/// least the base, past 64 KiB) and the counters' `sub`.
proof fn lemma_step_subimm(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i is SubImm,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    if let Insn::SubImm { d, n, .. } = i {
        if d == 16 && n == 16 {
            lemma_step_subk(f, i, m, e, sh, v);
        } else if d == 16 {
            lemma_step_sub16(f, i, m, e, sh, v);
        } else {
            lemma_step_subn(f, i, m, e, sh, v);
        }
    }
}

/// [`lemma_step_subimm`] for `sub x16, x6, #FS`.
#[verifier::spinoff_prover]
proof fn lemma_step_sub16(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i matches Insn::SubImm { d, n, .. } && d == 16 && n != 16,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    reveal(step_bt);
    let x = m.x;
    if let Insn::SubImm { imm, .. } = i {
        assert(x[6] < m64() && x[6] - imm >= 0);
        lemma_small(x[6] - imm);
        if let Some(n) = step(m, i, v) {
            assert(n.x == x.update(16, x[6] - imm));
            lemma_inv_set(m, n, e, 16, x[6] - imm);
            assert(transfer(f, i, false, sh) == set16s(f, imm as int == fsb(sh)));
        }
    }
}

/// [`lemma_step_subimm`] for `sub x16, x16, #FS` (BT-link): from `x4 <
/// x16 <= x7` it cannot wrap (the base is at least 64 KiB, the immediate
/// under 4 KiB), so the frame below the old x16 ends at most at the limit
/// ([`set16k`]).
#[verifier::spinoff_prover]
proof fn lemma_step_subk(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i matches Insn::SubImm { d, n, .. } && d == 16 && n == 16,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    reveal(step_bt);
    let x = m.x;
    if let Insn::SubImm { imm, .. } = i {
        assert(0 <= x[16] < m64());
        let z = (x[16] - imm) % m64();
        if f.g4 && f.le7 {
            lemma_small(x[16] - imm);
        }
        if f.al16 && imm as int == fsb(sh) {
            lemma_al8_sub(x[16], imm as int, e);
        }
        if let Some(n) = step(m, i, v) {
            assert(n.x == x.update(16, z));
            lemma_inv_set(m, n, e, 16, z);
            assert(transfer(f, i, false, sh) == set16k(f, imm as int == fsb(sh)));
        }
    }
}

/// [`lemma_step_subimm`] for the counters' `sub x15` and `sub x14`, and an
/// anchor's or `\b`'s `sub x15, x2, #1` (x15's facts are gone).
#[verifier::spinoff_prover]
proof fn lemma_step_subn(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i matches Insn::SubImm { d, .. } && d != 16,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    let x = m.x;
    if let Insn::SubImm { d, n: a, imm } = i {
        assert(0 <= x[a as int] < m64());
        if let Some(n) = step(m, i, v) {
            // `step_bt` revealed only here: its other forms' updates cost
            // the prover more than the rest of the proof.
            assert(n.x == x.update(d as int, (x[a as int] - imm) % m64()) && n.fa == m.fa && n.fb == m.fb) by {
                reveal(step_bt);
            }
            lemma_inv_set(m, n, e, d as int, (x[a as int] - imm) % m64());
            lemma_holds_set(f, m, n, e, sh, d as int, (x[a as int] - imm) % m64());
            assert(transfer(f, i, false, sh) == set_r(f, d as int));
        }
    }
}

/// [`lemma_step_bt`] for the moves: the frame top's push or pop, a
/// repeat's start.
#[verifier::spinoff_prover]
proof fn lemma_step_mov(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i matches Insn::Mov { d, .. } && d != 1 && d != 12,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    if let Insn::Mov { d, s } = i {
        if let Some(n) = step(m, i, v) {
            // `step_bt` revealed only here, as in `lemma_step_subn`.
            assert(n.x == m.x.update(d as int, m.x[s as int]) && n.fa == m.fa && n.fb == m.fb) by {
                reveal(step_bt);
            }
            assert(d == 6 || d == 17);
            lemma_inv_set(m, n, e, d as int, m.x[s as int]);
            if d == 6 {
                assert(transfer(f, i, false, sh) == moved6(f));
                lemma_holds_mov6(f, m, n, e, sh);
            } else {
                assert(n.x == m.x.update(17, m.x[2]));
                lemma_holds_set(f, m, n, e, sh, 17, m.x[2]);
                assert(transfer(f, i, false, sh) == f);
            }
        }
    }
}

/// [`lemma_step_bt`] for the subject end's moves (BT-send): `mov x1,
/// x11` under `x11 <= len` ([`moved1`]), and `mov x12, x1` while x1 is the
/// whole length.
#[verifier::spinoff_prover]
proof fn lemma_step_mov_end(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i matches Insn::Mov { d, .. } && (d == 1 || d == 12),
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    reveal(step_bt);
    if let Insn::Mov { d, s } = i {
        if let Some(n) = step(m, i, v) {
            assert(n.x == m.x.update(d as int, m.x[s as int]));
            assert(n.fa == m.fa && n.fb == m.fb);
            assert(0 <= m.x[s as int] < m64());
            assert forall|q: int| 0 <= q < 32 implies 0 <= #[trigger] n.x[q] < m64() by {
                assert(0 <= m.x[q] < m64());
            }
            assert(n.x[0] == m.x[0] && n.x[2] == m.x[2] && n.x[3] == m.x[3] && n.x[4] == m.x[4] && n.x[5] == m.x[5]
                && n.x[6] == m.x[6] && n.x[7] == m.x[7] && n.x[8] == m.x[8] && n.x[9] == m.x[9] && n.x[10] == m.x[10]
                && n.x[11] == m.x[11] && n.x[15] == m.x[15] && n.x[16] == m.x[16]);
            if d == 1 {
                assert(s == 11);
                assert(n.x[12] == m.x[12]);
                assert(transfer(f, i, false, sh) == moved1(f));
            } else {
                assert(s == 1);
                assert(n.x[1] == m.x[1]);
                assert(transfer(f, i, false, sh) == (Facts { w12: f.w1, ..f }));
            }
        }
    }
}

/// `mov x6, x16`: [`moved6`]'s facts hold after it.
proof fn lemma_holds_mov6(f: Facts, m: Mach, n: Mach, e: BtEnv, sh: Shape)
    requires
        holds_bt(f, m, e, sh),
        m.x.len() == 32,
        n.x == m.x.update(6, m.x[16]),
        n.fa == m.fa && n.fb == m.fb,
    ensures
        holds_bt(moved6(f), n, e, sh),
{
    assert(n.x[0] == m.x[0] && n.x[1] == m.x[1] && n.x[2] == m.x[2] && n.x[16] == m.x[16] && n.x[7] == m.x[7]
        && n.x[4] == m.x[4] && n.x[8] == m.x[8] && n.x[9] == m.x[9] && n.x[15] == m.x[15] && n.x[10] == m.x[10]
        && n.x[11] == m.x[11]);
    // x16 is the frame top now, so it is a frame pointer (BT-link).
    assert(fp16(n.x[6], n.x[16], e, fsb(sh))) by {
        reveal(fp16);
    }
}

/// [`lemma_step_bt`] for `add x14, x17, x15`, `add x11, x14, x2` and
/// `add x10, x1, x15`: the facts of the register written are dropped
/// ([`add_r`]).
#[verifier::spinoff_prover]
proof fn lemma_step_addreg(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i is AddReg,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    reveal(step_bt);
    let x = m.x;
    if let Insn::AddReg { d, n: a, m: b } = i {
        if let Some(n) = step(m, i, v) {
            assert(0 <= x[a as int] < m64() && 0 <= x[b as int] < m64());
            let z = (x[a as int] + x[b as int]) % m64();
            lemma_inv_set(m, n, e, d as int, z);
            assert(n.x == m.x.update(d as int, z) && n.fa == m.fa && n.fb == m.fb);
            lemma_holds_add_r(f, m, n, e, sh, d, z);
            assert(transfer(f, i, false, sh) == add_r(f, d));
        }
    }
}

/// [`add_r`]'s facts hold after `add xD, xN, xM` writes `z` into `d`
/// (10, 11 or 14), on a prover of its own.
#[verifier::spinoff_prover]
proof fn lemma_holds_add_r(f: Facts, m: Mach, n: Mach, e: BtEnv, sh: Shape, d: u32, z: int)
    requires
        holds_bt(f, m, e, sh),
        m.x.len() == 32,
        n.x == m.x.update(d as int, z),
        n.fa == m.fa && n.fb == m.fb,
        d == 10 || d == 11 || d == 14,
    ensures
        holds_bt(add_r(f, d), n, e, sh),
{
    if d == 10 {
        lemma_holds_x10(f, m, n, e, sh, z);
        assert(add_r(f, d) == lost10(f));
    } else {
        lemma_holds_set(f, m, n, e, sh, d as int, z);
        assert(add_r(f, d) == set_r(f, d as int));
    }
}

/// [`lemma_step_bt`] for `subs w8, w8, #k`: the flags compare the count
/// with `k`, and what is left is the count less `k` when it is at least
/// `k`.
#[verifier::spinoff_prover]
proof fn lemma_step_subsw8(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i is SubsW8,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    reveal(step_bt);
    let x = m.x;
    if let Insn::SubsW8 { imm } = i {
        if let Some(n) = step(m, i, v) {
            let a = w32(x[8]);
            assert(0 <= a < 0x1_0000_0000);
            let r = (a - imm) % 0x1_0000_0000;
            assert(0 <= r < 0x1_0000_0000);
            if a >= imm {
                vstd::arithmetic::div_mod::lemma_small_mod((a - imm) as nat, 0x1_0000_0000nat);
                assert(r == a - imm);
            }
            lemma_inv_set(m, n, e, 8, r);
            assert(n.fa == a && n.fb == imm as int);
            assert(transfer(f, i, false, sh) == charged8(f));
        }
    }
}

/// [`lemma_step_bt`] for `movz`: a status into w0 (the base is gone) or a
/// site into w11.
proof fn lemma_step_movz(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i is Movz,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    if let Insn::Movz { t, .. } = i {
        if t == 0 {
            lemma_step_movz0(f, i, m, e, sh, v);
        } else {
            lemma_step_movz11(f, i, m, e, sh, v);
        }
    }
}

/// [`lemma_step_movz`] for w0.
#[verifier::spinoff_prover]
proof fn lemma_step_movz0(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i matches Insn::Movz { t, .. } && t == 0,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    if let Insn::Movz { imm, .. } = i {
        if let Some(n) = step(m, i, v) {
            assert(n.x == m.x.update(0, imm as int));
            lemma_inv_set(m, n, e, 0, imm as int);
            assert(transfer(f, i, false, sh) == lost0(f));
        }
    }
}

/// [`lemma_step_movz`] for w11.
#[verifier::spinoff_prover]
proof fn lemma_step_movz11(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i matches Insn::Movz { t, .. } && t != 0,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    if let Insn::Movz { imm, .. } = i {
        if let Some(n) = step(m, i, v) {
            assert(n.x == m.x.update(11, imm as int));
            lemma_inv_set(m, n, e, 11, imm as int);
            lemma_holds_set(f, m, n, e, sh, 11, imm as int);
            assert(transfer(f, i, false, sh) == set_r(f, 11));
        }
    }
}

/// [`lemma_step_bt`] for the rest: the stores, `bti` and `ret`, which
/// write no register.
#[verifier::spinoff_prover]
proof fn lemma_step_other(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i is StrBlk || i is FrStr || i is Bti || i is Ret || i is LdrQ || i is VSub || i is VCmhs || i is Shrn
            || i is LdpQCls || i is VOrr,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    reveal(step_bt);
    if let Some(n) = step(m, i, v) {
        assert(n.x == m.x);
    }
}

/// [`lemma_step_bt`] for `sub x10, x1, x2`: the units left, exactly when
/// the position is within the window.
#[verifier::spinoff_prover]
proof fn lemma_step_sublen(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i == Insn::SubLen,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    let x = m.x;
    assert(0 <= x[2] < m64() && 0 <= x[1] < m64());
    if let Some(n) = step(m, i, v) {
        lemma_inv_set(m, n, e, 10, (x[1] - x[2]) % m64());
        if f.le {
            lemma_small(x[1] - x[2]);
        }
    }
}

/// [`lemma_step_bt`] for `fmov x10, d5` and `rbit x10, x10`.
#[verifier::spinoff_prover]
proof fn lemma_step_x10(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i is FmovX10 || i is Rbit,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    assert(!is_cond(i));
    assert(transfer(f, i, false, sh) == lost10(f));
    if let Some(n) = step(m, i, v) {
        lemma_inv_set(m, n, e, 10, v % m64());
        assert(n.x == m.x.update(10, v % m64()));
        lemma_holds_x10(f, m, n, e, sh, v % m64());
    }
}

/// [`lemma_step_bt`] for `clz x10, x10`: at most 64.
#[verifier::spinoff_prover]
proof fn lemma_step_clz(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i == Insn::Clz,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    if let Some(n) = step(m, i, v) {
        lemma_inv_set(m, n, e, 10, v % 65);
    }
}

/// [`lemma_step_bt`] for `cmp x10, #16`.
#[verifier::spinoff_prover]
proof fn lemma_step_cmp16(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i == Insn::CmpX10_16,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    if let Some(n) = step(m, i, v) {
        assert(n.x == m.x);
    }
}

/// [`lemma_step_bt`] for `add x2, x2, #16`, with 16 units left.
#[verifier::spinoff_prover]
proof fn lemma_step_by16(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i == Insn::AddX2By16,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    let x = m.x;
    assert(0 <= x[2] < m64() && 0 <= x[1] < m64());
    if let Some(n) = step(m, i, v) {
        lemma_small(x[2] + 16);
        lemma_inv_set(m, n, e, 2, x[2] + 16);
        assert(n.x[16] == x[16] && n.x[6] == x[6] && n.x[10] == x[10]);
    }
}

/// [`lemma_step_bt`] for `add x2, x2, x10, lsr #2`: at most 16 on, with
/// 16 units left and x10 a bit count.
#[verifier::spinoff_prover]
proof fn lemma_step_addlsr(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i == Insn::AddX2Lsr,
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    let x = m.x;
    assert(0 <= x[2] < m64() && 0 <= x[1] < m64() && 0 <= x[10] < m64());
    if let Some(n) = step(m, i, v) {
        assert(x[10] / 4 <= 16);
        lemma_small(x[2] + x[10] / 4);
        lemma_inv_set(m, n, e, 2, x[2] + x[10] / 4);
        assert(n.x[16] == x[16] && n.x[6] == x[6] && n.x[10] == x[10]);
    }
}

/// [`lemma_step_bt`] for `ldrb w10, [x0, x2]`.
#[verifier::spinoff_prover]
proof fn lemma_step_byte10(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        i == (Insn::LdrbSubject { t: 10, m: 2 }),
    ensures
        sound_bt(f, i, m, e, sh, v),
{
    if let Some(n) = step(m, i, v) {
        lemma_inv_set(m, n, e, 10, v % 256);
        assert(n.x == m.x.update(10, v % 256));
        lemma_loadb(f, m, n, e, sh, 10, v % 256);
        assert(transfer(f, i, false, sh) == loadb(f, 10));
    }
}

/// `k` steps of the code from the entry keep every state inside the code,
/// holding its facts and in bounds (JS1).
pub proof fn lemma_cert_bt_safe(
    ws: Seq<u32>,
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    e: BtEnv,
    m0: Mach,
    vs: Seq<int>,
    k: nat,
)
    requires
        cert_bt(ws, is, fs, sh),
        entry_bt(m0, e),
    ensures
        run(is, m0, vs, k) matches Some(m) ==> 0 <= m.pc < is.len() && inv_bt(m, e) && holds_bt(fs[m.pc], m, e, sh)
            && safe_bt(m, is[m.pc], e, sh) && kept_bt(m, m0),
    decreases k,
{
    if k == 0 {
        lemma_sub_holds(fs[0], entry_facts(), m0, e, sh);
        assert(wf_bt(is[0]) && ok_bt(fs[0], is[0], sh));
        assert(succ_bt(is, fs, sh, 0));
        lemma_x12_at(ws, is, fs, sh, 0);
        lemma_step_bt(fs[0], is[0], m0, e, sh, 0);
    } else {
        lemma_cert_bt_safe(ws, is, fs, sh, e, m0, vs, (k - 1) as nat);
        if let Some(p) = run(is, m0, vs, (k - 1) as nat) {
            let pc = p.pc;
            let i = is[pc];
            assert(wf_bt(i) && ok_bt(fs[pc], i, sh));
            assert(succ_bt(is, fs, sh, pc));
            lemma_x12_at(ws, is, fs, sh, pc);
            lemma_step_bt(fs[pc], i, p, e, sh, vs[(k - 1) as int]);
            if let Some(n) = step(p, i, vs[(k - 1) as int]) {
                let tk = is_cond(i) && taken(p, i);
                lemma_next(is, fs, sh, p, vs[(k - 1) as int]);
                lemma_x12_next(ws, is, fs, sh, p, vs[(k - 1) as int]);
                lemma_sub_holds(fs[n.pc], transfer(fs[pc], i, tk, sh), n, e, sh);
                assert(wf_bt(is[n.pc]) && ok_bt(fs[n.pc], is[n.pc], sh));
                assert(succ_bt(is, fs, sh, n.pc));
                lemma_x12_at(ws, is, fs, sh, n.pc);
                lemma_step_bt(fs[n.pc], is[n.pc], n, e, sh, 0);
            }
        }
    }
}

/// Facts that hold keep holding under fewer facts.
proof fn lemma_sub_holds(g: Facts, f: Facts, m: Mach, e: BtEnv, sh: Shape)
    requires
        sub(g, f),
        holds_bt(f, m, e, sh),
        sh.x12 && !g.fresh8 ==> !f.fresh8,
    ensures
        holds_bt(g, m, e, sh),
{
}

/// The calls' load in a certified program has x12 the length, for a
/// layout whose x12 holds it.
proof fn lemma_x12_at(ws: Seq<u32>, is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, pc: int)
    requires
        cert_bt(ws, is, fs, sh),
        0 <= pc < is.len(),
    ensures
        sh.x12 && (is[pc] matches Insn::LdrBlk { t, .. } && t == 8) ==> fs[pc].w12,
{
    if sh.x12 {
        assert(x12_edge(is, fs, sh, pc));
    }
}

/// A step of a certified program drops "w8 not loaded" only where its
/// edge's facts did ([`x12_edge`]), for a layout whose x12 holds the
/// length.
proof fn lemma_x12_next(ws: Seq<u32>, is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, p: Mach, v: int)
    requires
        cert_bt(ws, is, fs, sh),
        0 <= p.pc < is.len(),
        step(p, is[p.pc], v) is Some,
    ensures
        ({
            let n = step(p, is[p.pc], v)->0;
            let i = is[p.pc];
            sh.x12 && !fs[n.pc].fresh8 ==> !transfer(fs[p.pc], i, is_cond(i) && taken(p, i), sh).fresh8
        }),
{
    assert(succ_bt(is, fs, sh, p.pc));
    lemma_next(is, fs, sh, p, v);
    if sh.x12 {
        assert(x12_edge(is, fs, sh, p.pc));
        let i = is[p.pc];
        if i is B {
            assert(transfer(fs[p.pc], i, is_cond(i) && taken(p, i), sh) == transfer(fs[p.pc], i, true, sh));
        }
    }
}

/// The instruction after a step from `p` is in the code, and its facts are
/// no more than the step's edge gives.
pub(crate) proof fn lemma_next(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, p: Mach, v: int)
    requires
        0 <= p.pc < is.len(),
        succ_bt(is, fs, sh, p.pc),
        step(p, is[p.pc], v) is Some,
    ensures
        ({
            let n = step(p, is[p.pc], v)->0;
            let i = is[p.pc];
            &&& n.pc == next_pc(p, i)->0
            &&& 0 <= n.pc < is.len()
            &&& sub(fs[n.pc], transfer(fs[p.pc], i, is_cond(i) && taken(p, i), sh))
            &&& (i is B || (is_cond(i) && taken(p, i))) ==> n.pc == target(p.pc, i)
            &&& !(i is B || (is_cond(i) && taken(p, i))) ==> n.pc == p.pc + 1
        }),
{
    let i = is[p.pc];
    let n = step(p, i, v)->0;
    if i is B {
        assert(transfer(fs[p.pc], i, is_cond(i) && taken(p, i), sh) == transfer(fs[p.pc], i, true, sh));
    }
}

// ---- JS2 ----

/// The most a 32-bit count of match calls holds.
pub open spec fn wmax() -> int {
    0xFFFF_FFFF
}

/// What one unit of credit pays for: `n` for each unit of the window and
/// one more, and `3n + 2` beside.
pub open spec fn unit_a(n: int, e: BtEnv) -> int {
    n * (e.len + 1) + 3 * n + 2
}

/// The frames on the stack: `(x6 - x4) / FS`.
pub open spec fn depth(m: Mach, e: BtEnv, sh: Shape) -> int {
    (m.x[6] - e.frames) / fsb(sh)
}

/// The credit (T5's `Machine::credit` in registers): twice the calls left
/// (the most a count holds while it is still to be loaded; between a
/// charge and its `b.lo`, twice what is left after it and 2, or nothing
/// when it would bail), plus the frames, plus a call charged that no frame
/// took yet.
pub open spec fn credit(f: Facts, m: Mach, e: BtEnv, sh: Shape) -> int {
    (if f.fresh8 {
        2 * wmax()
    } else if f.s8 {
        if m.fa >= m.fb {
            2 * (m.fa - m.fb) + 2
        } else {
            0
        }
    } else {
        2 * w32(m.x[8])
    }) + depth(m, e, sh) + (if f.ch {
        1int
    } else {
        0int
    })
}

/// What a run from `m` has left past its credit: with the credit fallen
/// (`paid`), one unit and the instructions to the end; else `n` per unit
/// left after the position, the instructions to the end, and `n` more
/// while the position moved since the loop head (`inc`).
pub open spec fn rest(n: int, f: Facts, m: Mach, e: BtEnv) -> int {
    if f.paid {
        unit_a(n, e) + (n - m.pc)
    } else {
        n * (e.len - m.x[2]) + (n - m.pc) + (if f.inc {
            n
        } else {
            0
        })
    }
}

/// JS2's potential: at a return, what the return takes; elsewhere a unit
/// per credit, plus [`rest`], plus 2. Every step lowers it
/// ([`lemma_step_measure`]).
pub open spec fn potb(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, e: BtEnv, m: Mach) -> int {
    let n = is.len() as int;
    if exit_bt(is, m.pc) {
        if is[m.pc] is Ret {
            0
        } else {
            1
        }
    } else {
        unit_a(n, e) * credit(fs[m.pc], m, e, sh) + rest(n, fs[m.pc], m, e) + 2
    }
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

/// `a * (c + 1) == a * c + a`.
proof fn lemma_mul_succ(a: int, c: int)
    ensures
        a * (c + 1) == a * c + a,
{
    assert(a * (c + 1) == a * c + a) by (nonlinear_arith);
}

/// The frames are counted exactly: one frame's bytes more is one frame
/// more.
proof fn lemma_depth_step(a: int, s: int)
    requires
        a >= 0,
        s > 0,
    ensures
        (a + s) / s == a / s + 1,
        a / s >= 0,
{
    assert((a + s) / s == a / s + 1) by (nonlinear_arith)
        requires
            a >= 0,
            s > 0,
    ;
    assert(a / s >= 0) by (nonlinear_arith)
        requires
            a >= 0,
            s > 0,
    ;
}

/// The credit and the rest are not negative where the facts hold.
proof fn lemma_parts_pos(n: int, f: Facts, m: Mach, e: BtEnv, sh: Shape)
    requires
        n > 0,
        0 <= m.pc < n,
        inv_bt(m, e),
        shape_ok(sh),
        holds_bt(f, m, e, sh),
        f.fr,
        f.le || f.paid,
    ensures
        credit(f, m, e, sh) >= 0,
        unit_a(n, e) >= 3 * n + 2,
        n - m.pc <= rest(n, f, m, e) <= unit_a(n, e) + (n - m.pc),
{
    lemma_depth_step(m.x[6] - e.frames, fsb(sh));
    assert(0 <= w32(m.x[8]));
    assert(e.len >= 0) by {
        assert(0 <= m.x[1]);
    }
    lemma_mul_le(0, 0, n, e.len + 1);
    if !f.paid {
        lemma_mul_le(0, 0, n, e.len - m.x[2]);
        lemma_mul_le(n, e.len - m.x[2], n, e.len);
        assert(n * (e.len + 1) == n * e.len + n) by (nonlinear_arith);
    }
}

/// A step from a state that holds its facts, to one that holds the edge's,
/// whose credit fell by at least one, lowers the potential: the unit it
/// frees pays for any rest.
proof fn lemma_measure_dec(n: int, a: int, c0: int, c1: int, r0: int, r1: int, pc: int)
    requires
        a >= 0,
        c1 >= 0,
        c1 + 1 <= c0,
        0 <= pc < n,
        r0 >= n - pc,
        r1 <= a + (n - pc - 1),
    ensures
        a * c1 + r1 + 2 < a * c0 + r0 + 2,
{
    lemma_mul_le(a, c1 + 1, a, c0);
    lemma_mul_succ(a, c1);
}

/// A step whose credit did not rise lowers the potential when the rest
/// fell.
proof fn lemma_measure_same(a: int, c0: int, c1: int, r0: int, r1: int)
    requires
        a >= 0,
        0 <= c1 <= c0,
        r1 < r0,
    ensures
        a * c1 + r1 + 2 < a * c0 + r0 + 2,
{
    lemma_mul_le(a, c1, a, c0);
}

/// Fewer facts give no more credit: a count still to be loaded counts the
/// most, and a charged call one.
proof fn lemma_credit_sub(g: Facts, t: Facts, m: Mach, e: BtEnv, sh: Shape)
    requires
        sub(g, t),
        0 <= w32(m.x[8]) <= wmax(),
        holds_bt(t, m, e, sh),
    ensures
        credit(g, m, e, sh) <= credit(t, m, e, sh),
{
}

/// Only `mov x6, x16` writes x6, and only `ldr x8` and `subs w8` write x8.
proof fn lemma_kept68(i: Insn, m: Mach, v: int)
    requires
        wf_bt(i),
        m.x.len() == 32,
        step(m, i, v) is Some,
    ensures
        !(i is Mov) ==> step(m, i, v)->0.x[6] == m.x[6],
        !(i is LdrBlk || i is SubsW8) ==> step(m, i, v)->0.x[8] == m.x[8],
        i matches Insn::Mov { d, .. } && d != 6 ==> step(m, i, v)->0.x[6] == m.x[6],
        i matches Insn::LdrBlk { t, .. } && t != 8 ==> step(m, i, v)->0.x[8] == m.x[8],
{
    reveal(step_bt);
}

/// The frame top's push adds a frame and a pop takes one.
proof fn lemma_depth_moves(m: Mach, nx: Mach, e: BtEnv, sh: Shape, push: bool)
    requires
        shape_ok(sh),
        e.frames <= m.x[6],
        e.frames <= nx.x[6],
        push ==> nx.x[6] == m.x[6] + fsb(sh),
        !push ==> nx.x[6] + fsb(sh) == m.x[6],
    ensures
        push ==> depth(nx, e, sh) == depth(m, e, sh) + 1,
        !push ==> depth(nx, e, sh) + 1 == depth(m, e, sh),
{
    if push {
        lemma_depth_step(m.x[6] - e.frames, fsb(sh));
    } else {
        lemma_depth_step(nx.x[6] - e.frames, fsb(sh));
    }
}

/// `i` pops a frame: `mov x6, x16` under `pop`.
pub open spec fn pops(f: Facts, i: Insn) -> bool {
    (i matches Insn::Mov { d, .. } && d == 6) && f.pop && !f.room
}

/// `i` changes what the credit reads: `ldr x8`, `subs w8` or `mov x6,
/// x16` (and, with a charge's flags, its `b.lo`).
pub open spec fn charges(i: Insn) -> bool {
    (i matches Insn::LdrBlk { t, .. } && t == 8) || i is SubsW8 || (i matches Insn::Mov { d, .. } && d == 6)
}

/// `i` is a charge's `b.lo`, read with its flags: on, it took the calls.
pub open spec fn settles(f: Facts, i: Insn) -> bool {
    i is BCond && f.s8
}

/// [`t_regs`] keeps the facts the credit reads.
#[verifier::spinoff_prover]
proof fn lemma_regs_credit(f: Facts, i: Insn)
    requires
        !vec_bt(i),
    ensures
        t_regs(f, i).fresh8 == f.fresh8 && t_regs(f, i).ch == f.ch && t_regs(f, i).paid == f.paid && t_regs(f, i).s8
            == f.s8,
{
    if let Insn::FrLdr { t, .. } = i {
        assert(back2(f).ch == f.ch);
    }
}

/// [`t_frame`] keeps the facts the credit reads but for what [`charges`].
#[verifier::spinoff_prover]
proof fn lemma_frame_credit(f: Facts, i: Insn, sh: Shape)
    requires
        !charges(i),
    ensures
        t_frame(f, i, sh).fresh8 == f.fresh8 && t_frame(f, i, sh).ch == f.ch && t_frame(f, i, sh).paid == f.paid
            && t_frame(f, i, sh).s8 == f.s8,
{
    if i is LdrBlk {
        lemma_frame_credit_ldr(f, i, sh);
    } else if i is SubImm {
        lemma_frame_credit_sub(f, i, sh);
    } else if i is AddImm {
        lemma_frame_credit_add(f, i, sh);
    } else {
        lemma_frame_credit_rest(f, i, sh);
    }
}

/// [`lemma_frame_credit`] for a block load (not the calls'), each on a
/// prover of its own.
#[verifier::spinoff_prover]
proof fn lemma_frame_credit_ldr(f: Facts, i: Insn, sh: Shape)
    requires
        !charges(i),
        i is LdrBlk,
    ensures
        t_frame(f, i, sh).fresh8 == f.fresh8 && t_frame(f, i, sh).ch == f.ch && t_frame(f, i, sh).paid == f.paid
            && t_frame(f, i, sh).s8 == f.s8,
{
    if let Insn::LdrBlk { t, .. } = i {
        if t == 2 {
            assert(t_frame(f, i, sh) == back2(f));
        } else if t == 16 {
            assert(t_frame(f, i, sh) == no16(f));
        } else {
            assert(t_frame(f, i, sh) == set_r(f, t as int));
        }
    }
}

/// [`lemma_frame_credit`] for `sub xD, xN, #imm`.
#[verifier::spinoff_prover]
proof fn lemma_frame_credit_sub(f: Facts, i: Insn, sh: Shape)
    requires
        i is SubImm,
    ensures
        t_frame(f, i, sh).fresh8 == f.fresh8 && t_frame(f, i, sh).ch == f.ch && t_frame(f, i, sh).paid == f.paid
            && t_frame(f, i, sh).s8 == f.s8,
{
    if let Insn::SubImm { d, n, imm } = i {
        if d == 16 && n == 16 {
            assert(t_frame(f, i, sh) == set16k(f, imm as int == fsb(sh)));
        } else if d == 16 {
            assert(t_frame(f, i, sh) == set16s(f, imm as int == fsb(sh)));
        } else {
            assert(t_frame(f, i, sh) == set_r(f, d as int));
        }
    }
}

/// [`lemma_frame_credit`] for `add xD, xN, #imm`.
#[verifier::spinoff_prover]
proof fn lemma_frame_credit_add(f: Facts, i: Insn, sh: Shape)
    requires
        i is AddImm,
    ensures
        t_frame(f, i, sh).fresh8 == f.fresh8 && t_frame(f, i, sh).ch == f.ch && t_frame(f, i, sh).paid == f.paid
            && t_frame(f, i, sh).s8 == f.s8,
{
    if let Insn::AddImm { d, n, imm } = i {
        if d == 16 {
            assert(t_frame(f, i, sh) == set16a(f, imm as int == fsb(sh)));
        } else if d == 15 {
            assert(t_frame(f, i, sh) == set_r(f, 15));
        } else {
            assert(t_frame(f, i, sh) == fold_add(f, d, n, imm));
        }
    }
}

/// [`lemma_frame_credit`] for the other forms.
#[verifier::spinoff_prover]
proof fn lemma_frame_credit_rest(f: Facts, i: Insn, sh: Shape)
    requires
        !charges(i),
        !(i is LdrBlk),
        !(i is SubImm),
        !(i is AddImm),
    ensures
        t_frame(f, i, sh).fresh8 == f.fresh8 && t_frame(f, i, sh).ch == f.ch && t_frame(f, i, sh).paid == f.paid
            && t_frame(f, i, sh).s8 == f.s8,
{
    if let Insn::Mov { d, .. } = i {
        if d == 1 {
            assert(t_frame(f, i, sh) == moved1(f));
        } else if d == 12 {
            assert(t_frame(f, i, sh) == (Facts { w12: f.w1, ..f }));
        } else {
            assert(t_frame(f, i, sh) == f);
        }
    } else if let Insn::Movz { t, .. } = i {
        if t == 0 {
            assert(t_frame(f, i, sh) == lost0(f));
        } else {
            assert(t_frame(f, i, sh) == set_r(f, 11));
        }
    } else {
        assert(t_frame(f, i, sh) == f);
    }
}

/// The vector skip's forms.
pub open spec fn vec_bt(i: Insn) -> bool {
    i is SubLen || i is CmpX10_16 || i is FmovX10 || i is Rbit || i is Clz || i is AddX2By16 || i is AddX2Lsr || i is LdrQ
        || i is VSub || i is VCmhs || i is Shrn || i is LdpQCls || i is VOrr
}

/// What [`transfer`] does to the facts the credit reads: it keeps them,
/// but for what [`charges`], away from a charge's flags, for every form
/// but the vector skip's ([`lemma_vec_credit`]).
#[verifier::spinoff_prover]
proof fn lemma_transfer_credit(f: Facts, i: Insn, tk: bool, sh: Shape)
    requires
        wf_bt(i),
        !charges(i),
        !f.s8,
        !vec_bt(i),
    ensures
        kept_credit(f, transfer(f, i, tk, sh)),
{
    // One form at a time, each in its own query: a disjunction of forms is
    // too costly here.
    let t = transfer(f, i, tk, sh);
    if let Insn::BCond { cond, .. } = i {
        assert(kept_credit(f, t)) by {
            assert(t_cond(f, cond, tk).ch == f.ch);
        }
    } else if i is CbW {
        assert(kept_credit(f, t)) by {}
    } else if i is CmpX2X1 {
        assert(kept_credit(f, t)) by {}
    } else if i is CmpImm {
        assert(kept_credit(f, t)) by {}
    } else if i is CmpW10W11 {
        assert(kept_credit(f, t)) by {}
    } else if i is CmpReg {
        assert(kept_credit(f, t)) by {}
    } else if i is SubsX13 {
        assert(kept_credit(f, t)) by {}
    } else if i is LdrBlk {
        assert(kept_credit(f, t)) by {
            lemma_frame_credit(f, i, sh);
        }
    } else if i is Movz {
        assert(kept_credit(f, t)) by {
            lemma_frame_credit(f, i, sh);
        }
    } else if i is AddImm {
        assert(kept_credit(f, t)) by {
            lemma_frame_credit(f, i, sh);
        }
    } else if i is SubImm {
        assert(kept_credit(f, t)) by {
            lemma_frame_credit(f, i, sh);
        }
    } else if i is Mov {
        assert(kept_credit(f, t)) by {
            lemma_frame_credit(f, i, sh);
        }
    } else if i is SubsW8 {
        assert(kept_credit(f, t)) by {}
    } else if i is LdrbSubject {
        assert(kept_credit(f, t)) by {
            lemma_regs_credit(f, i);
        }
    } else if i is LdrbTable {
        assert(kept_credit(f, t)) by {
            lemma_regs_credit(f, i);
        }
    } else if i is AddX2 {
        assert(kept_credit(f, t)) by {
            lemma_regs_credit(f, i);
        }
    } else if i is SubX2 {
        assert(kept_credit(f, t)) by {
            lemma_regs_credit(f, i);
        }
    } else if i is FrLdr {
        assert(kept_credit(f, t)) by {
            lemma_regs_credit(f, i);
        }
    } else if i is StrBlk {
        assert(kept_credit(f, t)) by {}
    } else if i is FrStr {
        assert(kept_credit(f, t)) by {}
    } else if i is AddReg {
        assert(kept_credit(f, t)) by {}
    } else if i is AndX9X16 {
        assert(kept_credit(f, t)) by {}
    } else if i is B {
        assert(kept_credit(f, t)) by {}
    } else if i is CbX {
        assert(kept_credit(f, t)) by {
            reveal(t_cbx9);
        }
    } else if i is Bti {
        assert(kept_credit(f, t)) by {}
    } else {
        assert(i is Ret);
        assert(kept_credit(f, t)) by {}
    }
}

/// The facts the credit reads, kept from `f` to `t`, away from a charge's
/// flags.
pub open spec fn kept_credit(f: Facts, t: Facts) -> bool {
    t.fresh8 == f.fresh8 && t.ch == f.ch && t.paid == f.paid && !t.s8
}

/// [`lemma_transfer_credit`] for the vector skip's forms: none touches what
/// the credit reads.
#[verifier::spinoff_prover]
proof fn lemma_vec_credit(f: Facts, i: Insn, tk: bool, sh: Shape)
    requires
        vec_bt(i),
    ensures
        ({
            let t = transfer(f, i, tk, sh);
            t.fresh8 == f.fresh8 && t.ch == f.ch && t.paid == f.paid && t.s8 == f.s8
        }),
{
    if i is SubLen || i is CmpX10_16 || i is FmovX10 || i is Rbit || i is Clz || i is AddX2By16 || i is AddX2Lsr {
        assert(transfer(f, i, tk, sh) == t_vec(f, i));
        lemma_t_vec_credit(f, i);
    } else {
        assert(transfer(f, i, tk, sh) == f);
    }
}

/// [`t_vec`] keeps the facts the credit reads.
#[verifier::spinoff_prover]
proof fn lemma_t_vec_credit(f: Facts, i: Insn)
    ensures
        t_vec(f, i).fresh8 == f.fresh8 && t_vec(f, i).ch == f.ch && t_vec(f, i).paid == f.paid && t_vec(f, i).s8 == f.s8,
{
}

/// [`lemma_credit_t`] for an instruction that changes none of what the
/// credit reads: the credit is the same.
#[verifier::spinoff_prover]
proof fn lemma_credit_same(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        step(m, i, v) is Some,
        !charges(i),
        !settles(f, i),
    ensures
        ({
            let nx = step(m, i, v)->0;
            let t = transfer(f, i, is_cond(i) && taken(m, i), sh);
            credit(t, nx, e, sh) == credit(f, m, e, sh) && t.paid == f.paid
        }),
{
    let nx = step(m, i, v)->0;
    let tk = is_cond(i) && taken(m, i);
    assert(!f.s8);
    lemma_kept68(i, m, v);
    if vec_bt(i) {
        lemma_vec_credit(f, i, tk, sh);
    } else {
        lemma_transfer_credit(f, i, tk, sh);
    }
    assert(nx.x[6] == m.x[6] && nx.x[8] == m.x[8]);
}

/// [`lemma_credit_t`] for `ldr x8`: the count, still to be loaded, counted
/// the most.
#[verifier::spinoff_prover]
proof fn lemma_credit_ldr8(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        step(m, i, v) is Some,
        i matches Insn::LdrBlk { t, .. } && t == 8,
    ensures
        ({
            let nx = step(m, i, v)->0;
            let t = transfer(f, i, is_cond(i) && taken(m, i), sh);
            credit(t, nx, e, sh) <= credit(f, m, e, sh) && t.paid == f.paid
        }),
{
    reveal(step_bt);
    let nx = step(m, i, v)->0;
    assert(nx.x[6] == m.x[6]);
    assert(f.fresh8 && !f.s8);
    assert(0 <= w32(nx.x[8]) <= wmax());
}

/// [`lemma_credit_t`] for `subs w8, w8, #k`: the count is read from the
/// flags, `k` (at least 1) less and 2 more, or nothing when it would bail.
#[verifier::spinoff_prover]
proof fn lemma_credit_subs8(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        step(m, i, v) is Some,
        i is SubsW8,
    ensures
        ({
            let nx = step(m, i, v)->0;
            let t = transfer(f, i, is_cond(i) && taken(m, i), sh);
            credit(t, nx, e, sh) <= credit(f, m, e, sh) && t.paid == f.paid
        }),
{
    reveal(step_bt);
    let nx = step(m, i, v)->0;
    assert(!f.s8 && !f.fresh8);
    assert(transfer(f, i, false, sh) == charged8(f));
    assert(nx.x[6] == m.x[6]);
    assert(nx.fa == w32(m.x[8]) && nx.fb >= 1);
}

/// [`lemma_credit_t`] for a charge's `b.lo` not taken: the count left is
/// in w8, and the charge's call is held for a frame.
#[verifier::spinoff_prover]
proof fn lemma_credit_settle(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        step(m, i, v) is Some,
        settles(f, i),
        !taken(m, i),
    ensures
        ({
            let nx = step(m, i, v)->0;
            let t = transfer(f, i, is_cond(i) && taken(m, i), sh);
            credit(t, nx, e, sh) + 1 <= credit(f, m, e, sh) && t.paid
        }),
{
    let nx = step(m, i, v)->0;
    assert(nx.x == m.x && nx.fa == m.fa && nx.fb == m.fb);
    assert(!f.fresh8);
    assert(m.fa >= m.fb);
    assert(m.x[8] == m.fa - m.fb);
    assert(w32(m.x[8]) == m.x[8]);
}

/// [`lemma_credit_t`] for `mov x6, x16`: a push takes the call held, a pop
/// a frame.
#[verifier::spinoff_prover]
proof fn lemma_credit_mov6(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        step(m, i, v) is Some,
        i matches Insn::Mov { d, .. } && d == 6,
    ensures
        ({
            let nx = step(m, i, v)->0;
            let t = transfer(f, i, is_cond(i) && taken(m, i), sh);
            let dec = f.pop && !f.room;
            &&& dec ==> credit(t, nx, e, sh) + 1 <= credit(f, m, e, sh) && t.paid
            &&& !dec ==> credit(t, nx, e, sh) <= credit(f, m, e, sh) && t.paid == f.paid
        }),
{
    reveal(step_bt);
    let nx = step(m, i, v)->0;
    let x = m.x;
    let y = nx.x;
    assert(y[6] == x[16] && y[8] == x[8]);
    assert(!f.s8);
    assert(transfer(f, i, false, sh) == moved6(f));
    if f.pop && !f.room {
        lemma_depth_moves(m, nx, e, sh, false);
    } else {
        assert(f.room && f.ch);
        assert(!f.pop);
        lemma_depth_moves(m, nx, e, sh, true);
    }
}

/// The credit the step's edge leaves against the one before: one less
/// after a charge settles (its `b.lo` not taken) or a pop, no more after
/// anything else.
proof fn lemma_credit_t(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        step(m, i, v) is Some,
        settles(f, i) ==> !taken(m, i),
    ensures
        ({
            let nx = step(m, i, v)->0;
            let t = transfer(f, i, is_cond(i) && taken(m, i), sh);
            let dec = settles(f, i) || pops(f, i);
            &&& dec ==> credit(t, nx, e, sh) + 1 <= credit(f, m, e, sh) && t.paid
            &&& !dec ==> credit(t, nx, e, sh) <= credit(f, m, e, sh) && t.paid == f.paid
        }),
{
    if settles(f, i) {
        lemma_credit_settle(f, i, m, e, sh, v);
    } else if i is SubsW8 {
        lemma_credit_subs8(f, i, m, e, sh, v);
    } else if i matches Insn::Mov { d, .. } && d == 6 {
        lemma_credit_mov6(f, i, m, e, sh, v);
    } else if i matches Insn::LdrBlk { t, .. } && t == 8 {
        lemma_credit_ldr8(f, i, m, e, sh, v);
    } else {
        lemma_credit_same(f, i, m, e, sh, v);
    }
}

/// The credit across one step: what the step's edge leaves (and any fewer
/// facts, `g`) is no more than before; one less after a charge settles (its
/// `b.lo` not taken) or a pop (`mov x6, x16` under `pop`), which also set
/// `paid`.
proof fn lemma_credit_step(f: Facts, g: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        step(m, i, v) is Some,
        sub(g, transfer(f, i, is_cond(i) && taken(m, i), sh)),
        sh.x12 && !g.fresh8 ==> !transfer(f, i, is_cond(i) && taken(m, i), sh).fresh8,
        g.fr,
        settles(f, i) ==> !taken(m, i),
    ensures
        ({
            let nx = step(m, i, v)->0;
            let dec = settles(f, i) || pops(f, i);
            &&& credit(g, nx, e, sh) >= 0
            &&& dec ==> credit(g, nx, e, sh) + 1 <= credit(f, m, e, sh)
            &&& !dec ==> credit(g, nx, e, sh) <= credit(f, m, e, sh)
            &&& !dec ==> transfer(f, i, is_cond(i) && taken(m, i), sh).paid == f.paid
            &&& dec ==> transfer(f, i, is_cond(i) && taken(m, i), sh).paid
        }),
{
    let nx = step(m, i, v)->0;
    let t = transfer(f, i, is_cond(i) && taken(m, i), sh);
    lemma_step_bt(f, i, m, e, sh, v);
    lemma_sub_holds(g, t, nx, e, sh);
    lemma_credit_t(f, i, m, e, sh, v);
    assert(0 <= w32(nx.x[8]) <= wmax());
    lemma_credit_sub(g, t, nx, e, sh);
    lemma_depth_step(nx.x[6] - e.frames, fsb(sh));
}

/// One step of a certified program from a state that holds its facts
/// lowers the potential.
#[verifier::spinoff_prover]
proof fn lemma_step_measure(ws: Seq<u32>, is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, e: BtEnv, m: Mach, v: int)
    requires
        cert_bt(ws, is, fs, sh),
        0 <= m.pc < is.len(),
        inv_bt(m, e),
        premise(e),
        holds_bt(fs[m.pc], m, e, sh),
    ensures
        potb(is, fs, sh, e, m) >= 0,
        step(m, is[m.pc], v) matches Some(nx) ==> potb(is, fs, sh, e, nx) < potb(is, fs, sh, e, m),
{
    let n = is.len() as int;
    let pc = m.pc;
    let i = is[pc];
    let f = fs[pc];
    assert(wf_bt(i) && ok_bt(f, i, sh));
    assert(succ_bt(is, fs, sh, pc));
    let a = unit_a(n, e);
    if !exit_bt(is, pc) {
        lemma_parts_pos(n, f, m, e, sh);
        lemma_mul_le(0, 0, a, credit(f, m, e, sh));
    }
    lemma_x12_at(ws, is, fs, sh, pc);
    lemma_step_bt(f, i, m, e, sh, v);
    if let Some(nx) = step(m, i, v) {
        lemma_next(is, fs, sh, m, v);
        lemma_x12_next(ws, is, fs, sh, m, v);
        let q = nx.pc;
        let g = fs[q];
        assert(succ_bt(is, fs, sh, q));
        lemma_sub_holds(g, transfer(f, i, is_cond(i) && taken(m, i), sh), nx, e, sh);
        if exit_bt(is, pc) {
            // A return takes no step; from `movz w0, #s` the next is its
            // `ret`.
            assert(is[pc] is Movz);
            assert(q == pc + 1);
            assert(exit_bt(is, q) && is[q] is Ret);
        } else if !exit_bt(is, q) {
            lemma_parts_pos(n, g, nx, e, sh);
            lemma_mul_le(0, 0, a, credit(g, nx, e, sh));
            lemma_measure_go(ws, is, fs, sh, e, m, v);
        }
    }
}

/// With the credit not fallen, the position moves only forward: `add x2`
/// and `add x2, x2, #16` by at least one, raising `inc`, the vector skip's
/// move to the lane found by any amount, raising nothing.
proof fn lemma_x2_moves(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        !f.paid,
        step(m, i, v) is Some,
    ensures
        ({
            let nx = step(m, i, v)->0;
            let t = transfer(f, i, is_cond(i) && taken(m, i), sh);
            &&& nx.x[2] >= m.x[2]
            &&& (i is AddX2 || i is AddX2By16) ==> nx.x[2] >= m.x[2] + 1 && t.inc
            &&& !(i is AddX2 || i is AddX2By16) ==> (t.inc ==> f.inc)
        }),
{
    if vec_bt(i) {
        if i == Insn::AddX2By16 {
            lemma_moves_by16(f, i, m, e, sh, v);
        } else if i == Insn::AddX2Lsr {
            lemma_moves_lsr(f, i, m, e, sh, v);
        } else {
            lemma_moves_vec(f, i, m, e, sh, v);
        }
    } else {
        lemma_moves_scalar(f, i, m, e, sh, v);
    }
}

/// [`lemma_x2_moves`] for `add x2, x2, #16`: 16 on, raising `inc`.
#[verifier::spinoff_prover]
proof fn lemma_moves_by16(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        step(m, i, v) is Some,
        i == Insn::AddX2By16,
    ensures
        step(m, i, v)->0.x[2] == m.x[2] + 16,
        transfer(f, i, false, sh).inc,
{
    let x = m.x;
    assert(0 <= x[2] < m64() && 0 <= x[1] < m64());
    lemma_small(x[2] + 16);
}

/// [`lemma_x2_moves`] for `add x2, x2, x10, lsr #2`: forward, `inc` kept.
#[verifier::spinoff_prover]
proof fn lemma_moves_lsr(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        step(m, i, v) is Some,
        i == Insn::AddX2Lsr,
    ensures
        step(m, i, v)->0.x[2] >= m.x[2],
        transfer(f, i, false, sh).inc == f.inc,
{
    let x = m.x;
    assert(0 <= x[2] < m64() && 0 <= x[1] < m64() && 0 <= x[10] < m64());
    assert(x[10] / 4 <= 16);
    lemma_small(x[2] + x[10] / 4);
}

/// [`lemma_x2_moves`] for the vector skip's forms but its two moves: the
/// position kept, `inc` kept. One form at a time, each its own lemma: the
/// forms together are too costly.
proof fn lemma_moves_vec(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        step(m, i, v) is Some,
        vec_bt(i),
        i != Insn::AddX2By16 && i != Insn::AddX2Lsr,
    ensures
        step(m, i, v)->0.x[2] == m.x[2],
        transfer(f, i, false, sh).inc == f.inc,
{
    if i == Insn::SubLen {
        lemma_keep_sublen(f, i, m, e, sh, v);
    } else if i == Insn::CmpX10_16 {
        lemma_keep_cmpx10_16(f, i, m, e, sh, v);
    } else if i == Insn::FmovX10 {
        lemma_keep_fmovx10(f, i, m, e, sh, v);
    } else if i == Insn::Rbit {
        lemma_keep_rbit(f, i, m, e, sh, v);
    } else if i == Insn::Clz {
        lemma_keep_clz(f, i, m, e, sh, v);
    } else if i == Insn::LdrQ {
        lemma_keep_ldrq(f, i, m, e, sh, v);
    } else if i == Insn::Shrn {
        lemma_keep_shrn(f, i, m, e, sh, v);
    } else if i is LdpQCls || i == Insn::VOrr {
        lemma_keep_ldpqcls(f, i, m, e, sh, v);
    } else if i is VSub {
        lemma_keep_vsub(f, i, m, e, sh, v);
    } else {
        lemma_keep_vcmhs(f, i, m, e, sh, v);
    }
}

/// [`lemma_moves_vec`] for `SubLen`.
#[verifier::spinoff_prover]
proof fn lemma_keep_sublen(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        step(m, i, v) is Some,
        i == Insn::SubLen,
    ensures
        step(m, i, v)->0.x[2] == m.x[2],
        transfer(f, i, false, sh).inc == f.inc,
{
}

/// [`lemma_moves_vec`] for `CmpX10_16`.
#[verifier::spinoff_prover]
proof fn lemma_keep_cmpx10_16(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        step(m, i, v) is Some,
        i == Insn::CmpX10_16,
    ensures
        step(m, i, v)->0.x[2] == m.x[2],
        transfer(f, i, false, sh).inc == f.inc,
{
}

/// [`lemma_moves_vec`] for `FmovX10`.
#[verifier::spinoff_prover]
proof fn lemma_keep_fmovx10(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        step(m, i, v) is Some,
        i == Insn::FmovX10,
    ensures
        step(m, i, v)->0.x[2] == m.x[2],
        transfer(f, i, false, sh).inc == f.inc,
{
}

/// [`lemma_moves_vec`] for `Rbit`.
#[verifier::spinoff_prover]
proof fn lemma_keep_rbit(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        step(m, i, v) is Some,
        i == Insn::Rbit,
    ensures
        step(m, i, v)->0.x[2] == m.x[2],
        transfer(f, i, false, sh).inc == f.inc,
{
}

/// [`lemma_moves_vec`] for `Clz`.
#[verifier::spinoff_prover]
proof fn lemma_keep_clz(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        step(m, i, v) is Some,
        i == Insn::Clz,
    ensures
        step(m, i, v)->0.x[2] == m.x[2],
        transfer(f, i, false, sh).inc == f.inc,
{
}

/// [`lemma_moves_vec`] for `LdrQ`.
#[verifier::spinoff_prover]
proof fn lemma_keep_ldrq(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        step(m, i, v) is Some,
        i == Insn::LdrQ,
    ensures
        step(m, i, v)->0.x[2] == m.x[2],
        transfer(f, i, false, sh).inc == f.inc,
{
}

/// [`lemma_moves_vec`] for `Shrn`.
#[verifier::spinoff_prover]
proof fn lemma_keep_shrn(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        step(m, i, v) is Some,
        i == Insn::Shrn,
    ensures
        step(m, i, v)->0.x[2] == m.x[2],
        transfer(f, i, false, sh).inc == f.inc,
{
}

/// [`lemma_moves_vec`] for `LdpQCls` and `VOrr`.
#[verifier::spinoff_prover]
proof fn lemma_keep_ldpqcls(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        step(m, i, v) is Some,
        i is LdpQCls || i == Insn::VOrr,
    ensures
        step(m, i, v)->0.x[2] == m.x[2],
        transfer(f, i, false, sh).inc == f.inc,
{
    reveal(step_bt);
}

/// [`lemma_moves_vec`] for `VSub`.
#[verifier::spinoff_prover]
proof fn lemma_keep_vsub(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        step(m, i, v) is Some,
        i is VSub,
    ensures
        step(m, i, v)->0.x[2] == m.x[2],
        transfer(f, i, false, sh).inc == f.inc,
{
}

/// [`lemma_moves_vec`] for `VCmhs`.
#[verifier::spinoff_prover]
proof fn lemma_keep_vcmhs(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        step(m, i, v) is Some,
        i is VCmhs,
    ensures
        step(m, i, v)->0.x[2] == m.x[2],
        transfer(f, i, false, sh).inc == f.inc,
{
}

/// [`lemma_x2_moves`] for every form but the vector skip's: only
/// `add x2` moves the position, forward by one, and only it raises `inc`.
#[verifier::spinoff_prover]
proof fn lemma_moves_scalar(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        !f.paid,
        step(m, i, v) is Some,
        !vec_bt(i),
    ensures
        ({
            let nx = step(m, i, v)->0;
            let t = transfer(f, i, is_cond(i) && taken(m, i), sh);
            &&& i is AddX2 ==> nx.x[2] == m.x[2] + 1 && t.inc
            &&& !(i is AddX2) ==> nx.x[2] == m.x[2] && (t.inc ==> f.inc)
        }),
{
    assert(0 <= m.x[2] < m64() && 0 <= m.x[1] < m64());
    if super::check::bt_form(i) {
        lemma_moves_bt(f, i, m, e, sh, v);
    } else if let Insn::CbX { nz, .. } = i {
        let tk = is_cond(i) && taken(m, i);
        assert(t_cbx9(f, nz, tk).inc == f.inc) by {
            reveal(t_cbx9);
        }
    }
}

/// [`lemma_moves_scalar`] for the backtracking profile's own forms, the
/// only ones whose meaning is `step_bt`'s: none moves the position or
/// raises `inc`. On a prover of its own, `step_bt` revealed only here.
#[verifier::spinoff_prover]
proof fn lemma_moves_bt(f: Facts, i: Insn, m: Mach, e: BtEnv, sh: Shape, v: int)
    requires
        pre_bt(f, i, m, e, sh),
        !f.paid,
        step(m, i, v) is Some,
        !vec_bt(i),
        super::check::bt_form(i),
    ensures
        ({
            let nx = step(m, i, v)->0;
            let t = transfer(f, i, is_cond(i) && taken(m, i), sh);
            &&& !(i is AddX2) ==> nx.x[2] == m.x[2] && (t.inc ==> f.inc)
        }),
{
    reveal(step_bt);
    assert(0 <= m.x[2] < m64() && 0 <= m.x[1] < m64());
}

/// [`lemma_step_measure`] for a step from and to a state that is not a
/// return.
#[verifier::spinoff_prover]
proof fn lemma_measure_go(ws: Seq<u32>, is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, e: BtEnv, m: Mach, v: int)
    requires
        cert_bt(ws, is, fs, sh),
        0 <= m.pc < is.len(),
        inv_bt(m, e),
        premise(e),
        holds_bt(fs[m.pc], m, e, sh),
        !exit_bt(is, m.pc),
        step(m, is[m.pc], v) matches Some(nx) && 0 <= nx.pc < is.len() && !exit_bt(is, nx.pc),
    ensures
        step(m, is[m.pc], v) matches Some(nx) ==> potb(is, fs, sh, e, nx) < potb(is, fs, sh, e, m),
{
    let n = is.len() as int;
    let pc = m.pc;
    let i = is[pc];
    let f = fs[pc];
    assert(wf_bt(i) && ok_bt(f, i, sh));
    assert(succ_bt(is, fs, sh, pc));
    let a = unit_a(n, e);
    let nx = step(m, i, v)->0;
    lemma_x12_at(ws, is, fs, sh, pc);
    lemma_step_bt(f, i, m, e, sh, v);
    lemma_next(is, fs, sh, m, v);
    lemma_x12_next(ws, is, fs, sh, m, v);
    let q = nx.pc;
    let g = fs[q];
    let tk = is_cond(i) && taken(m, i);
    let t = transfer(f, i, tk, sh);
    assert(succ_bt(is, fs, sh, q));
    lemma_sub_holds(g, t, nx, e, sh);
    lemma_parts_pos(n, f, m, e, sh);
    lemma_parts_pos(n, g, nx, e, sh);
    if settles(f, i) && taken(m, i) {
        // A charge's `b.lo` taken goes to an exit.
        assert(q == target(pc, i));
        assert(exit_bt(is, q));
    }
    lemma_credit_step(f, g, i, m, e, sh, v);
    let c0 = credit(f, m, e, sh);
    let c1 = credit(g, nx, e, sh);
    let r0 = rest(n, f, m, e);
    let r1 = rest(n, g, nx, e);
    let dec = settles(f, i) || pops(f, i);
    let back = (i is B || (is_cond(i) && tk)) && q <= pc;
    if dec {
        assert(q == pc + 1);
        lemma_measure_dec(n, a, c0, c1, r0, r1, pc);
    } else {
        assert(t.paid == f.paid);
        if !f.paid {
            lemma_x2_moves(f, i, m, e, sh, v);
        }
        lemma_rest_step(n, f, g, t, i, m, nx, e, sh, back);
        lemma_measure_same(a, c0, c1, r0, r1);
    }
}

/// The rest across a step that leaves the credit's regime as it was
/// (`paid` kept or dropped): it falls.
#[verifier::spinoff_prover]
proof fn lemma_rest_step(n: int, f: Facts, g: Facts, t: Facts, i: Insn, m: Mach, nx: Mach, e: BtEnv, sh: Shape, back: bool)
    requires
        n > 0,
        0 <= m.pc < n,
        0 <= nx.pc < n,
        inv_bt(m, e),
        inv_bt(nx, e),
        shape_ok(sh),
        holds_bt(f, m, e, sh),
        holds_bt(g, nx, e, sh),
        f.fr && g.fr,
        f.le || f.paid,
        g.le || g.paid,
        sub(g, t),
        t.paid == f.paid,
        ok_bt(f, i, sh),
        back ==> nx.pc <= m.pc && (f.inc || f.paid) && !g.inc && !g.paid,
        !back ==> nx.pc > m.pc,
        // How the position and `inc` move: only forward, and only a move of at
        // least one raises `inc`; a move back needs `paid`.
        !f.paid ==> nx.x[2] >= m.x[2] && ((i is AddX2 || i is AddX2By16) ==> nx.x[2] >= m.x[2] + 1 && t.inc) && (!(i
            is AddX2 || i is AddX2By16) ==> (t.inc ==> f.inc)),
    ensures
        rest(n, g, nx, e) < rest(n, f, m, e),
{
    let a = unit_a(n, e);
    lemma_parts_pos(n, g, nx, e, sh);
    lemma_parts_pos(n, f, m, e, sh);
    if f.paid {
        if back {
            assert(!g.paid && g.le);
            lemma_mul_le(n, e.len - nx.x[2], n, e.len);
            assert(n * (e.len + 1) == n * e.len + n) by (nonlinear_arith);
        } else if !g.paid {
            lemma_mul_le(n, e.len - nx.x[2], n, e.len);
            assert(n * (e.len + 1) == n * e.len + n) by (nonlinear_arith);
        }
    } else {
        assert(!g.paid);
        if i is AddX2 || i is AddX2By16 {
            assert(n * (e.len - nx.x[2]) <= n * (e.len - m.x[2]) - n) by (nonlinear_arith)
                requires
                    nx.x[2] >= m.x[2] + 1,
                    n > 0,
            ;
        } else {
            assert(n * (e.len - nx.x[2]) <= n * (e.len - m.x[2])) by (nonlinear_arith)
                requires
                    nx.x[2] >= m.x[2],
                    n > 0,
            ;
        }
    }
}

/// JS2: a certified program's run from the entry returns within `(2W + 1)
/// * A` steps, `A = n (len + 1) + 3n + 2` ([`unit_a`]) for code of `n`
/// words: after `k` steps the potential has fallen by `k`.
pub proof fn lemma_cert_bt_steps(
    ws: Seq<u32>,
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    e: BtEnv,
    m0: Mach,
    vs: Seq<int>,
    k: nat,
)
    requires
        cert_bt(ws, is, fs, sh),
        entry_bt(m0, e),
    ensures
        run(is, m0, vs, k) matches Some(m) ==> potb(is, fs, sh, e, m) + k <= potb(is, fs, sh, e, m0),
        potb(is, fs, sh, e, m0) <= (2 * wmax() + 1) * unit_a(is.len() as int, e),
        run(is, m0, vs, k) is Some ==> k <= (2 * wmax() + 1) * unit_a(is.len() as int, e),
    decreases k,
{
    lemma_entry(ws, is, fs, sh, e, m0);
    lemma_step_measure(ws, is, fs, sh, e, m0, 0);
    if k > 0 {
        lemma_cert_bt_steps(ws, is, fs, sh, e, m0, vs, (k - 1) as nat);
        lemma_cert_bt_safe(ws, is, fs, sh, e, m0, vs, (k - 1) as nat);
        if let Some(p) = run(is, m0, vs, (k - 1) as nat) {
            lemma_step_measure(ws, is, fs, sh, e, p, vs[(k - 1) as int]);
            if let Some(nx) = step(p, is[p.pc], vs[(k - 1) as int]) {
                lemma_cert_bt_safe(ws, is, fs, sh, e, m0, vs, k);
                lemma_step_measure(ws, is, fs, sh, e, nx, 0);
            }
        }
    } else {
        lemma_cert_bt_safe(ws, is, fs, sh, e, m0, vs, 0);
    }
}

/// The potential at the entry: the calls still to be counted, no frame,
/// and the window from the start.
proof fn lemma_entry(ws: Seq<u32>, is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, e: BtEnv, m0: Mach)
    requires
        cert_bt(ws, is, fs, sh),
        entry_bt(m0, e),
    ensures
        holds_bt(fs[0], m0, e, sh),
        potb(is, fs, sh, e, m0) <= (2 * wmax() + 1) * unit_a(is.len() as int, e),
{
    lemma_sub_holds(fs[0], entry_facts(), m0, e, sh);
    let n = is.len() as int;
    let f = fs[0];
    let a = unit_a(n, e);
    assert(succ_bt(is, fs, sh, 0));
    assert(!f.paid && !f.ch && !f.inc);
    assert(depth(m0, e, sh) == 0) by {
        assert(m0.x[6] - e.frames == 0);
        let s = fsb(sh);
        assert(0int / s == 0) by (nonlinear_arith)
            requires
                s > 0,
        ;
    }
    assert(credit(f, m0, e, sh) <= 2 * wmax()) by {
        assert(0 <= w32(m0.x[8]) <= wmax());
    }
    lemma_mul_le(0, 0, n, e.len + 1);
    if !exit_bt(is, 0) {
        lemma_parts_pos(n, f, m0, e, sh);
        lemma_mul_le(a, credit(f, m0, e, sh), a, 2 * wmax());
        assert(rest(n, f, m0, e) == n * (e.len - m0.x[2]) + n);
        lemma_mul_le(n, e.len - m0.x[2], n, e.len);
        assert(n * (e.len + 1) == n * e.len + n) by (nonlinear_arith);
        assert(a * (2 * wmax() + 1) == a * (2 * wmax()) + a) by (nonlinear_arith);
        assert((2 * wmax() + 1) * a == a * (2 * wmax() + 1)) by (nonlinear_arith);
        assert(n * (e.len - m0.x[2]) + n + 2 <= a);
        assert(potb(is, fs, sh, e, m0) == a * credit(f, m0, e, sh) + n * (e.len - m0.x[2]) + n + 2);
    } else {
        assert(a >= 0);
        lemma_mul_le(1, 1, 2 * wmax() + 1, a);
    }
}

/// JS2 from any state a run reaches once its calls are loaded: with `L`
/// calls left and `d` frames, the potential, which bounds the steps left
/// ([`lemma_step_measure`]), is at most `(2L + d + 3) * A`.
pub proof fn lemma_potb_credit(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, e: BtEnv, m: Mach)
    requires
        0 <= m.pc < is.len(),
        inv_bt(m, e),
        shape_ok(sh),
        holds_bt(fs[m.pc], m, e, sh),
        fs[m.pc].fr,
        fs[m.pc].le || fs[m.pc].paid,
        !fs[m.pc].fresh8,
        !fs[m.pc].s8,
    ensures
        potb(is, fs, sh, e, m) <= (2 * w32(m.x[8]) + depth(m, e, sh) + 3) * unit_a(is.len() as int, e),
{
    let n = is.len() as int;
    let f = fs[m.pc];
    let a = unit_a(n, e);
    lemma_parts_pos(n, f, m, e, sh);
    let c = credit(f, m, e, sh);
    assert(c <= 2 * w32(m.x[8]) + depth(m, e, sh) + 1);
    lemma_mul_le(a, c, a, 2 * w32(m.x[8]) + depth(m, e, sh) + 1);
    assert(a * (2 * w32(m.x[8]) + depth(m, e, sh) + 3) == a * (2 * w32(m.x[8]) + depth(m, e, sh) + 1) + 2 * a)
        by (nonlinear_arith);
    assert((2 * w32(m.x[8]) + depth(m, e, sh) + 3) * a == a * (2 * w32(m.x[8]) + depth(m, e, sh) + 3))
        by (nonlinear_arith);
    assert(0 <= c);
    lemma_mul_le(0, 0, a, c);
    lemma_mul_le(1, 1, a, 2 * w32(m.x[8]) + depth(m, e, sh) + 3);
}

// ---- The check ----

/// [`t_cond`].
fn t_cond_exec(f: Facts, c: Cond, tk: bool) -> (r: Facts)
    ensures
        r == t_cond(f, c, tk),
{
    let (eq_lo, eq_hs, eq_hi, eq_ls) = (
        matches!(c, Cond::Lo),
        matches!(c, Cond::Hs),
        matches!(c, Cond::Hi),
        matches!(c, Cond::Ls),
    );
    assert(eq_lo == (c == Cond::Lo) && eq_hs == (c == Cond::Hs) && eq_hi == (c == Cond::Hi) && eq_ls == (c == Cond::Ls));
    let lo = (tk && eq_lo) || (!tk && eq_hs);
    let hs = (tk && eq_hs) || (!tk && eq_lo);
    let ls = (tk && eq_ls) || (!tk && eq_hi);
    let hi = (tk && eq_hi) || (!tk && eq_ls);
    proof {
        reveal(t_link);
    }
    Facts {
        lt: f.lt || (f.fc && lo),
        le: f.le || (f.fc && ls),
        nz: f.nz || (f.fx2 && hi),
        room: f.room || (f.ad && f.f167 && ls),
        pop: f.pop || (f.sd && f.f164 && hs),
        fx: f.fx || (f.sd && f.f164 && f.fr && hs) || (f.lk && f.al16 && f.f164 && f.fr && hs),
        g4: f.g4 || (f.f164 && hi),
        le7: f.le7 || (f.f167 && ls),
        l15: f.l15 || (f.f151 && lo),
        r16: f.r16 || (f.f16 && f.d10 && hs),
        e11: f.e11 || (f.f11 && ls),
        s8: false,
        ch: f.ch || (f.s8 && !tk && eq_lo),
        paid: f.paid || (f.s8 && !tk && eq_lo),
        ..f
    }
}

/// [`noflags`].
fn noflags_exec(f: Facts) -> (r: Facts)
    ensures
        r == noflags(f),
{
    Facts { fc: false, fx2: false, f167: false, f164: false, f151: false, f16: false, f11: false, ..f }
}

/// [`no16`].
fn no16_exec(f: Facts) -> (r: Facts)
    ensures
        r == no16(f),
{
    Facts {
        ad: false,
        sd: false,
        f167: false,
        f164: false,
        room: false,
        pop: false,
        fx: false,
        g4: false,
        le7: false,
        lk: false,
        a9: false,
        al16: false,
        ..f
    }
}

/// [`t_regs`].
fn t_regs_exec(f: Facts, i: Insn) -> (r: Facts)
    ensures
        r == t_regs(f, i),
{
    // `if let`, not `match`: a `match` with a catch-all arm over `Insn`'s
    // forms is too costly to verify.
    if let Insn::AddX2 = i {
        return fwd2_exec(f);
    }
    if let Insn::SubX2 { .. } = i {
        return giveback2_exec(f);
    }
    if let Insn::LdrbSubject { t, .. } = i {
        return loadb_exec(f, t);
    }
    if let Insn::LdrbTable { t, .. } = i {
        return loadb_exec(f, t);
    }
    if let Insn::SubLen | Insn::CmpX10_16 | Insn::FmovX10 | Insn::Rbit | Insn::Clz | Insn::AddX2By16 | Insn::AddX2Lsr = i {
        return t_vec_exec(f, i);
    }
    if let Insn::FrLdr { t, .. } = i {
        return if t == 2 {
            back2_exec(f)
        } else if t == 9 {
            lost9_exec(f)
        } else {
            set_r_exec(f, t)
        };
    }
    if let Insn::AddReg { d, .. } = i {
        return add_r_exec(f, d);
    }
    if let Insn::AndX9X16 = i {
        return Facts { a9: true, ..f };
    }
    proof {
        assert(t_regs(f, i) == f);
    }
    f
}

/// [`add_r`].
fn add_r_exec(f: Facts, d: u32) -> (o: Facts)
    ensures
        o == add_r(f, d),
{
    let ten = d == 10;
    Facts {
        d10: !ten && f.d10,
        f16: !ten && f.f16,
        c64: !ten && f.c64,
        u10: !ten && f.u10,
        k10: !ten && f.k10,
        l15: d != 15 && f.l15,
        f151: d != 15 && f.f151,
        u11: d != 11 && f.u11,
        k11: d != 11 && f.k11,
        e11: d != 11 && f.e11,
        f11: d != 11 && f.f11,
        ..f
    }
}

/// [`loadb`].
fn loadb_exec(f: Facts, t: u32) -> (r: Facts)
    ensures
        r == loadb(f, t),
{
    let ten = t == 10;
    let elv = t == 11;
    Facts {
        b9: t == 9 || f.b9,
        a9: t != 9 && f.a9,
        d10: !ten && f.d10,
        f16: !ten && f.f16,
        c64: !ten && f.c64,
        u10: ten || f.u10,
        k10: !ten && f.k10,
        u11: elv || f.u11,
        k11: !elv && f.k11,
        e11: !elv && f.e11,
        f11: !elv && f.f11,
        ..f
    }
}

/// [`set_r`].
fn set_r_exec(f: Facts, r: u32) -> (o: Facts)
    ensures
        o == set_r(f, r as int),
{
    Facts {
        l15: r != 15 && f.l15,
        f151: r != 15 && f.f151,
        u11: r != 11 && f.u11,
        k11: r != 11 && f.k11,
        e11: r != 11 && f.e11,
        f11: r != 11 && f.f11,
        ..f
    }
}

/// [`fold_add`].
fn fold_add_exec(f: Facts, r: u32, n: u32, imm: u32) -> (o: Facts)
    ensures
        o == fold_add(f, r, n, imm),
{
    let ten = r == 10;
    Facts {
        d10: !ten && f.d10,
        f16: !ten && f.f16,
        c64: !ten && f.c64,
        u10: !ten && f.u10,
        k10: if ten { f.u10 && n == 10 && imm == FOLD } else { f.k10 },
        u11: ten && f.u11,
        k11: if ten { f.k11 } else { f.u11 && n == 11 && imm == FOLD },
        e11: ten && f.e11,
        f11: ten && f.f11,
        ..f
    }
}

/// [`t_vec`].
fn t_vec_exec(f: Facts, i: Insn) -> (r: Facts)
    ensures
        r == t_vec(f, i),
{
    match i {
        Insn::SubLen => Facts { d10: f.le, f16: false, c64: false, u10: false, k10: false, ..f },
        Insn::CmpX10_16 => Facts { fc: false, fx2: false, f167: false, f164: false, f151: false, f16: true, f11: false, ..f },
        Insn::Clz => Facts { d10: false, f16: false, c64: true, u10: false, k10: false, ..f },
        Insn::AddX2By16 => Facts { le: f.r16, nz: true, inc: true, lt: false, fc: false, fx2: false, d10: false, r16: false, ..f },
        Insn::AddX2Lsr => Facts { le: f.r16 && f.c64, lt: false, fc: false, fx2: false, d10: false, r16: false, ..f },
        _ => Facts { d10: false, f16: false, c64: false, u10: false, k10: false, ..f },
    }
}

/// [`lost9`].
fn lost9_exec(f: Facts) -> (r: Facts)
    ensures
        r == lost9(f),
{
    Facts { b9: false, a9: false, ..f }
}

/// [`loaded8`].
fn loaded8_exec(f: Facts) -> (r: Facts)
    ensures
        r == loaded8(f),
{
    Facts { fresh8: false, ..f }
}

/// [`lost0`].
fn lost0_exec(f: Facts) -> (r: Facts)
    ensures
        r == lost0(f),
{
    Facts { base: false, ..f }
}

/// [`set16a`].
fn set16a_exec(f: Facts, b: bool) -> (r: Facts)
    ensures
        r == set16a(f, b),
{
    Facts { ad: b, ..no16_exec(f) }
}

/// [`set16s`].
fn set16s_exec(f: Facts, b: bool) -> (r: Facts)
    ensures
        r == set16s(f, b),
{
    Facts { sd: b, ..no16_exec(f) }
}

/// [`charged8`].
fn charged8_exec(f: Facts) -> (r: Facts)
    ensures
        r == charged8(f),
{
    Facts { s8: true, fc: false, fx2: false, f167: false, f164: false, f151: false, f16: false, f11: false, ..f }
}

/// [`fwd2`].
fn fwd2_exec(f: Facts) -> (r: Facts)
    ensures
        r == fwd2(f),
{
    Facts { le: f.lt, nz: true, inc: true, lt: false, fc: false, fx2: false, d10: false, r16: false, ..f }
}

/// [`giveback2`].
fn giveback2_exec(f: Facts) -> (r: Facts)
    ensures
        r == giveback2(f),
{
    Facts { lt: f.le, nz: false, inc: false, fc: false, fx2: false, d10: false, r16: false, ..f }
}

/// [`back2`].
fn back2_exec(f: Facts) -> (r: Facts)
    ensures
        r == back2(f),
{
    Facts { lt: false, le: false, nz: false, fc: false, fx2: false, inc: false, d10: false, r16: false, ..f }
}

/// [`moved6`].
fn moved6_exec(f: Facts) -> (r: Facts)
    ensures
        r == moved6(f),
{
    Facts {
        fr: f.fr && (f.room || f.pop),
        ch: f.ch && !f.room,
        paid: f.paid || f.pop,
        ad: false,
        sd: false,
        room: false,
        pop: false,
        f167: false,
        f164: false,
        ..f
    }
}

/// [`t_frame`].
fn t_frame_exec(f: Facts, i: Insn, sh: Shape) -> (r: Facts)
    requires
        shape_ok(sh),
    ensures
        r == t_frame(f, i, sh),
{
    let fs = 8 * sh.fw;
    if let Insn::LdrBlk { t, .. } = i {
        return if t == 8 {
            loaded8_exec(f)
        } else if t == 2 {
            back2_exec(f)
        } else if t == 16 {
            no16_exec(f)
        } else {
            set_r_exec(f, t)
        };
    }
    if let Insn::Movz { t, .. } = i {
        return if t == 0 {
            lost0_exec(f)
        } else {
            set_r_exec(f, 11)
        };
    }
    if let Insn::AddImm { d, n, imm } = i {
        return if d == 16 {
            set16a_exec(f, imm == fs)
        } else if d == 15 {
            set_r_exec(f, 15)
        } else {
            fold_add_exec(f, d, n, imm)
        };
    }
    if let Insn::SubImm { d, n, imm } = i {
        return if d == 16 && n == 16 {
            Facts { lk: imm == fs && f.g4 && f.le7, al16: imm == fs && f.al16, ..no16_exec(f) }
        } else if d == 16 {
            set16s_exec(f, imm == fs)
        } else {
            set_r_exec(f, d)
        };
    }
    if let Insn::Mov { d, .. } = i {
        return if d == 6 {
            moved6_exec(f)
        } else if d == 1 {
            Facts { lt: false, le: false, fc: false, l15: false, f151: false, d10: false, r16: false, w1: false, ..f }
        } else if d == 12 {
            Facts { w12: f.w1, ..f }
        } else {
            f
        };
    }
    if let Insn::SubsW8 { .. } = i {
        return charged8_exec(f);
    }
    proof {
        assert(t_frame(f, i, sh) == f);
    }
    f
}

/// [`t_cbx9`].
fn t_cbx9_exec(f: Facts, nz: bool, tk: bool) -> (r: Facts)
    ensures
        r == t_cbx9(f, nz, tk),
{
    proof {
        reveal(t_cbx9);
    }
    Facts { al16: f.al16 || (f.a9 && nz && !tk), ..f }
}

/// [`transfer`].
fn transfer_exec(f: Facts, i: Insn, tk: bool, sh: Shape) -> (r: Facts)
    requires
        shape_ok(sh),
    ensures
        r == transfer(f, i, tk, sh),
{
    match i {
        Insn::BCond { cond, .. } => t_cond_exec(f, cond, tk),
        Insn::CbW { .. } => f,
        Insn::CmpX2X1 => Facts { fc: true, fx2: true, f167: false, f164: false, f151: false, f16: false, f11: false, ..f },
        Insn::CmpImm { .. } => noflags_exec(f),
        Insn::CmpW10W11 => noflags_exec(f),
        Insn::CmpReg { n, m } => Facts {
            fc: false,
            fx2: n == 2,
            f167: n == 16 && m == 7,
            f164: n == 16 && m == 4,
            f151: n == 15 && m == 1,
            f16: false,
            f11: n == 11 && (m == 1 || (m == 12 && (f.w12 || (sh.x12 && !f.fresh8)))),
            ..f
        },
        Insn::SubsX13 { .. } => noflags_exec(f),
        Insn::LdrBlk { .. } | Insn::Movz { .. } | Insn::AddImm { .. } | Insn::SubImm { .. } | Insn::Mov { .. }
        | Insn::SubsW8 { .. } => t_frame_exec(f, i, sh),
        Insn::CbX { r, nz, .. } => if r == 9 {
            t_cbx9_exec(f, nz, tk)
        } else {
            f
        },
        _ => t_regs_exec(f, i),
    }
}

/// [`ok_bt`].
fn ok_bt_exec(f: Facts, i: Insn, sh: Shape) -> (r: bool)
    requires
        shape_ok(sh),
    ensures
        r == ok_bt(f, i, sh),
{
    if f.s8 {
        let lo = if let Insn::BCond { cond, .. } = i {
            matches!(cond, Cond::Lo)
        } else {
            false
        };
        if f.fresh8 || !lo {
            return false;
        }
    }
    match i {
        Insn::LdrbSubject { m, .. } => f.base && if m == 2 {
            f.lt
        } else {
            f.l15
        },
        Insn::LdrQ => f.base && f.r16,
        Insn::AddX2By16 => f.r16,
        Insn::AddX2Lsr => f.r16 && f.c64,
        Insn::LdrbTable { t, .. } => if t == 9 {
            f.b9
        } else if t == 10 {
            f.k10
        } else {
            f.k11
        },
        Insn::AddX2 => f.lt,
        Insn::SubX2 { .. } => f.nz && f.paid,
        Insn::FrLdr { t, k } => f.fx && k < sh.fw && (t != 2 || f.paid),
        Insn::FrStr { k, .. } => f.room && k < sh.fw,
        Insn::LdrBlk { t, k } => k < sh.bw && (t != 8 || f.fresh8) && (t != 2 || f.paid),
        Insn::StrBlk { k, .. } => sh.slo <= k && k < sh.shi,
        Insn::AddImm { d, imm, .. } => d != 16 || imm == 8 * sh.fw,
        Insn::SubImm { d, imm, .. } => d != 16 || imm == 8 * sh.fw,
        Insn::Mov { d, .. } => (d != 6 || (f.room && f.ch) || f.pop) && (d != 1 || f.e11) && (d != 12 || f.w1),
        Insn::SubsW8 { .. } => !f.fresh8,
        _ => true,
    }
}

/// [`sub`].
fn sub_exec(g: Facts, f: Facts) -> (r: bool)
    ensures
        r == sub(g, f),
{
    (!g.base || f.base) && (!g.lt || f.lt) && (!g.le || f.le) && (!g.nz || f.nz) && (!g.b9 || f.b9) && (!g.fc || f.fc)
        && (!g.fx2 || f.fx2) && (!g.fr || f.fr) && (!g.ad || f.ad) && (!g.sd || f.sd) && (!g.f167 || f.f167) && (!g.f164
        || f.f164) && (!g.room || f.room) && (!g.pop || f.pop) && (!g.fx || f.fx) && (!g.g4 || f.g4) && (!g.le7 || f.le7) && (!g.lk || f.lk) && (!g.a9 || f.a9) && (!g.al16 || f.al16) && (!g.l15 || f.l15) && (!g.f151 || f.f151) && (g.s8 == f.s8) && (!g.fresh8
        || f.fresh8) && (!g.ch || f.ch) && (!g.paid || f.paid) && (!g.inc || f.inc) && (!g.d10 || f.d10) && (!g.f16 || f.f16) && (!g.r16 || f.r16) && (!g.c64 || f.c64)
        && (!g.u10 || f.u10) && (!g.u11 || f.u11) && (!g.k10 || f.k10) && (!g.k11 || f.k11) && (!g.w1 || f.w1)
        && (!g.w12 || f.w12) && (!g.e11 || f.e11) && (!g.f11 || f.f11)
}

/// The facts both `f` and `g` have.
fn meet(f: Facts, g: Facts) -> Facts {
    Facts {
        base: f.base && g.base,
        lt: f.lt && g.lt,
        le: f.le && g.le,
        nz: f.nz && g.nz,
        b9: f.b9 && g.b9,
        fc: f.fc && g.fc,
        fx2: f.fx2 && g.fx2,
        fr: f.fr && g.fr,
        ad: f.ad && g.ad,
        sd: f.sd && g.sd,
        f167: f.f167 && g.f167,
        f164: f.f164 && g.f164,
        room: f.room && g.room,
        pop: f.pop && g.pop,
        fx: f.fx && g.fx,
        g4: f.g4 && g.g4,
        le7: f.le7 && g.le7,
        lk: f.lk && g.lk,
        a9: f.a9 && g.a9,
        al16: f.al16 && g.al16,
        l15: f.l15 && g.l15,
        f151: f.f151 && g.f151,
        s8: f.s8 && g.s8,
        fresh8: f.fresh8 && g.fresh8,
        ch: f.ch && g.ch,
        paid: f.paid && g.paid,
        inc: f.inc && g.inc,
        d10: f.d10 && g.d10,
        f16: f.f16 && g.f16,
        r16: f.r16 && g.r16,
        c64: f.c64 && g.c64,
        u10: f.u10 && g.u10,
        u11: f.u11 && g.u11,
        k10: f.k10 && g.k10,
        k11: f.k11 && g.k11,
        w1: f.w1 && g.w1,
        w12: f.w12 && g.w12,
        e11: f.e11 && g.e11,
        f11: f.f11 && g.f11,
    }
}

/// Every fact but a charge's flags and the calls still to be loaded,
/// which only the code from the entry has.
fn top() -> Facts {
    Facts {
        base: true,
        lt: true,
        le: true,
        nz: true,
        b9: true,
        fc: true,
        fx2: true,
        fr: true,
        ad: true,
        sd: true,
        f167: true,
        f164: true,
        room: true,
        pop: true,
        fx: true,
        g4: true,
        le7: true,
        lk: true,
        a9: true,
        al16: true,
        l15: true,
        f151: true,
        s8: false,
        fresh8: false,
        ch: true,
        paid: true,
        inc: true,
        d10: true,
        f16: true,
        r16: true,
        c64: true,
        u10: true,
        u11: true,
        k10: true,
        k11: true,
        w1: true,
        w12: true,
        e11: true,
        f11: true,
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
        b9: false,
        fc: false,
        fx2: false,
        fr: true,
        ad: false,
        sd: false,
        f167: false,
        f164: false,
        room: false,
        pop: false,
        fx: false,
        g4: false,
        le7: false,
        lk: false,
        a9: false,
        al16: false,
        l15: false,
        f151: false,
        s8: false,
        fresh8: true,
        ch: false,
        paid: false,
        inc: false,
        d10: false,
        f16: false,
        r16: false,
        c64: false,
        u10: false,
        u11: false,
        k10: false,
        k11: false,
        w1: true,
        w12: false,
        e11: false,
        f11: false,
    }
}

/// [`exit_bt`].
fn exit_exec(is: &Vec<Insn>, t: usize) -> (r: bool)
    ensures
        r == exit_bt(is@, t as int),
{
    t < is.len() && (matches!(is[t], Insn::Ret) || (matches!(is[t], Insn::Movz { t: 0, .. }) && t + 1 < is.len()
        && matches!(is[t + 1], Insn::Ret)))
}

/// [`shape_ok`].
pub(crate) fn shape_ok_exec(sh: Shape) -> (r: bool)
    ensures
        r == shape_ok(sh),
{
    4 <= sh.fw && sh.fw < 0x200 && sh.bw <= 0x1000 && sh.slo <= sh.shi && sh.shi <= sh.bw
}

/// Each word of `ws` as one of the backtracking profile's forms
/// ([`decode_bt`]); `None` when a word is not one.
pub fn decode_words_bt(ws: &[u32]) -> (r: Option<Vec<Insn>>)
    ensures
        r matches Some(is) ==> is@.len() == ws@.len() && forall|q: int|
            0 <= q < is@.len() ==> wf_bt(#[trigger] is@[q]) && enc(is@[q]) == ws@[q],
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
            forall|q: int| 0 <= q < i ==> wf_bt(#[trigger] is@[q]) && enc(is@[q]) == ws@[q],
        decreases n - i,
    {
        match decode_bt(ws[i]) {
            Some(d) => is.push(d),
            None => return None,
        }
        i += 1;
    }
    Some(is)
}

/// Decodes `ws` and certifies it for the layout `sh` ([`cert_bt`]): `true`
/// only when every word is in the backtracking profile and every run of
/// the code is safe ([`lemma_cert_bt_safe`]) and returns within the steps
/// [`lemma_cert_bt_steps`] bounds.
pub fn check_bt(ws: &[u32], sh: Shape) -> (r: bool)
    ensures
        r ==> exists|is: Seq<Insn>, fs: Seq<Facts>| cert_bt(ws@, is, fs, sh),
{
    let is = match decode_words_bt(ws) {
        Some(is) => is,
        None => return false,
    };
    let r = check_decoded_bt(ws, &is, sh);
    proof {
        if r {
            let fs = choose|fs: Seq<Facts>| cert_bt(ws@, is@, fs, sh);
            assert(cert_bt(ws@, is@, fs, sh));
        }
    }
    r
}

/// The facts the dataflow gives each instruction of `is`: a forward pass
/// from the entry's, each instruction's the meet of what its predecessors'
/// edges give (a back edge's target without `inc` and `paid`, JS2), over a
/// worklist. The check below does not trust it.
fn flow(is: &Vec<Insn>, sh: Shape) -> (r: Vec<Facts>)
    requires
        shape_ok(sh),
        is@.len() <= MAX_WORDS,
        forall|q: int| 0 <= q < is@.len() ==> wf_bt(#[trigger] is@[q]),
    ensures
        r@.len() == is@.len(),
{
    let n = is.len();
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
    // An instruction's first edge in sets its facts; later ones meet them.
    // (Unreached code keeps every fact but a charge's flags.)
    let mut seen: Vec<bool> = Vec::with_capacity(n);
    let mut queued: Vec<bool> = Vec::with_capacity(n);
    let mut todo: Vec<usize> = Vec::with_capacity(n);
    let mut i = 0;
    while i < n
        invariant
            i <= n,
            seen@.len() == i,
            queued@.len() == i,
            todo@.len() == i,
            forall|q: int| 0 <= q < i ==> #[trigger] todo@[q] < n,
        decreases n - i,
    {
        seen.push(i == 0);
        queued.push(true);
        todo.push(n - 1 - i);
        i += 1;
    }
    // Each instruction's facts fall at most 20 times.
    let mut fuel = 21 * n;
    while todo.len() > 0 && fuel > 0
        invariant
            n == is@.len() == fs@.len() == queued@.len() == seen@.len(),
            n <= MAX_WORDS,
            shape_ok(sh),
            forall|q: int| 0 <= q < n ==> wf_bt(#[trigger] is@[q]),
            forall|q: int| 0 <= q < todo@.len() ==> #[trigger] todo@[q] < n,
        decreases fuel,
    {
        fuel -= 1;
        #[allow(clippy::unwrap_used)]
        let pc = todo.pop().unwrap();
        queued.set(pc, false);
        let ins = is[pc];
        let f = fs[pc];
        if !matches!(ins, Insn::Ret | Insn::B { .. }) && pc + 1 < n {
            let tr = transfer_exec(f, ins, false, sh);
            let g = if seen[pc + 1] {
                meet(fs[pc + 1], tr)
            } else {
                tr
            };
            seen.set(pc + 1, true);
            if g != fs[pc + 1] {
                fs.set(pc + 1, g);
                if !queued[pc + 1] {
                    queued.set(pc + 1, true);
                    todo.push(pc + 1);
                }
            }
        }
        if matches!(ins, Insn::B { .. } | Insn::BCond { .. } | Insn::CbW { .. } | Insn::CbX { .. }) {
            if let Some(t) = target_exec(pc, ins, n) {
                let tr = transfer_exec(f, ins, true, sh);
                let tr = if t <= pc && !exit_exec(is, t) {
                    Facts { inc: false, paid: false, ..tr }
                } else {
                    tr
                };
                let g = if seen[t] {
                    meet(fs[t], tr)
                } else {
                    tr
                };
                seen.set(t, true);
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
    fs
}

/// The certificate's local conditions at `pc` ([`ok_bt`], [`succ_bt`]),
/// checked: `true` only when they hold.
fn local_ok(is: &Vec<Insn>, fs: &Vec<Facts>, sh: Shape, pc: usize) -> (r: bool)
    requires
        shape_ok(sh),
        is@.len() == fs@.len(),
        is@.len() <= MAX_WORDS,
        pc < is@.len(),
        forall|q: int| 0 <= q < is@.len() ==> wf_bt(#[trigger] is@[q]),
    ensures
        r ==> ok_bt(fs@[pc as int], is@[pc as int], sh) && succ_bt(is@, fs@, sh, pc as int),
{
    let n = is.len();
    let ins = is[pc];
    let f = fs[pc];
    if !ok_bt_exec(f, ins, sh) || !f.fr || (!exit_exec(is, pc) && !f.le && !f.paid) {
        return false;
    }
    if !matches!(ins, Insn::Ret | Insn::B { .. }) {
        if pc + 1 >= n || !sub_exec(fs[pc + 1], transfer_exec(f, ins, false, sh)) {
            return false;
        }
    }
    if matches!(ins, Insn::B { .. } | Insn::BCond { .. } | Insn::CbW { .. } | Insn::CbX { .. }) {
        match target_exec(pc, ins, n) {
            Some(t) => {
                if !sub_exec(fs[t], transfer_exec(f, ins, true, sh)) {
                    return false;
                }
                if t <= pc && !exit_exec(is, t) && (!(f.inc || f.paid) || fs[t].inc || fs[t].paid) {
                    return false;
                }
                if f.s8 && !exit_exec(is, t) {
                    return false;
                }
            },
            None => return false,
        }
    }
    true
}

/// [`check_bt`] for `ws` already decoded as `is`.
pub fn check_decoded_bt(ws: &[u32], is: &Vec<Insn>, sh: Shape) -> (r: bool)
    requires
        is@.len() == ws@.len(),
        forall|q: int| 0 <= q < is@.len() ==> wf_bt(#[trigger] is@[q]) && enc(is@[q]) == ws@[q],
    ensures
        r ==> exists|fs: Seq<Facts>| cert_bt(ws@, is@, fs, sh),
{
    let n = ws.len();
    if n == 0 || n > MAX_WORDS || !shape_ok_exec(sh) {
        return false;
    }
    let fs = flow(is, sh);
    cert_local_bt(ws, is, &fs, sh)
}

/// The certificate's conditions for facts `fs` of `is`, the code `ws`
/// decoded: `true` only when `fs` certifies `is` ([`cert_bt`]).
pub(crate) fn cert_local_bt(ws: &[u32], is: &Vec<Insn>, fs: &Vec<Facts>, sh: Shape) -> (r: bool)
    requires
        is@.len() == ws@.len(),
        forall|q: int| 0 <= q < is@.len() ==> wf_bt(#[trigger] is@[q]) && enc(is@[q]) == ws@[q],
    ensures
        r ==> cert_bt(ws@, is@, fs@, sh),
{
    let n = ws.len();
    if n == 0 || n > MAX_WORDS || !shape_ok_exec(sh) || fs.len() != n {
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
            shape_ok(sh),
            pc <= n,
            forall|q: int| 0 <= q < n ==> wf_bt(#[trigger] is@[q]) && enc(is@[q]) == ws@[q],
            forall|q: int| 0 <= q < pc ==> ok_bt(#[trigger] fs@[q], is@[q], sh),
            forall|q: int| 0 <= q < pc ==> #[trigger] succ_bt(is@, fs@, sh, q),
        decreases n - pc,
    {
        if !local_ok(is, fs, sh, pc) {
            return false;
        }
        pc += 1;
    }
    if sh.x12 && !x12_ok_exec(is, fs, sh) {
        return false;
    }
    assert(cert_bt(ws@, is@, fs@, sh));
    true
}

/// [`x12_edge`] at `pc`: `true` only when it holds.
fn x12_edge_exec(is: &Vec<Insn>, fs: &Vec<Facts>, sh: Shape, pc: usize) -> (r: bool)
    requires
        shape_ok(sh),
        is@.len() == fs@.len(),
        is@.len() <= MAX_WORDS,
        pc < is@.len(),
        forall|q: int| 0 <= q < is@.len() ==> wf_bt(#[trigger] is@[q]),
    ensures
        r ==> x12_edge(is@, fs@, sh, pc as int),
{
    let n = is.len();
    let ins = is[pc];
    let f = fs[pc];
    if let Insn::LdrBlk { t, .. } = ins {
        if t == 8 && !f.w12 {
            return false;
        }
    }
    if !matches!(ins, Insn::Ret | Insn::B { .. }) {
        if pc + 1 >= n || (transfer_exec(f, ins, false, sh).fresh8 && !fs[pc + 1].fresh8) {
            return false;
        }
    }
    if matches!(ins, Insn::B { .. } | Insn::BCond { .. } | Insn::CbW { .. } | Insn::CbX { .. }) {
        match target_exec(pc, ins, n) {
            Some(t) => {
                if transfer_exec(f, ins, true, sh).fresh8 && !fs[t].fresh8 {
                    return false;
                }
            },
            None => return false,
        }
    }
    true
}

/// [`x12_ok`]: `true` only when it holds.
fn x12_ok_exec(is: &Vec<Insn>, fs: &Vec<Facts>, sh: Shape) -> (r: bool)
    requires
        shape_ok(sh),
        is@.len() == fs@.len(),
        0 < is@.len() <= MAX_WORDS,
        forall|q: int| 0 <= q < is@.len() ==> wf_bt(#[trigger] is@[q]),
    ensures
        r ==> x12_ok(is@, fs@, sh),
{
    if !fs[0].fresh8 {
        return false;
    }
    let n = is.len();
    let mut pc = 0;
    while pc < n
        invariant
            n == is@.len() == fs@.len(),
            n <= MAX_WORDS,
            shape_ok(sh),
            pc <= n,
            forall|q: int| 0 <= q < n ==> wf_bt(#[trigger] is@[q]),
            forall|q: int| 0 <= q < pc ==> #[trigger] x12_edge(is@, fs@, sh, q),
        decreases n - pc,
    {
        if !x12_edge_exec(is, fs, sh, pc) {
            return false;
        }
        pc += 1;
    }
    true
}

/// For tests: the facts of code the emitter laid out (`btemit`), in one forward pass
/// with no fixpoint: the entry's at 0, and elsewhere the meet of what the
/// edges from earlier instructions give, of which a block's head in
/// `heads` keeps only the base, the position within the window and the
/// frame top, and any other target of a branch back (a loop head, but an
/// exit) those, the frame at x16 and a call charged; an exit no edge
/// forward reaches has only the frame top's fact. [`cert_local_bt`]
/// checks the result; nothing trusts it.
#[cfg(test)]
pub(crate) fn pinned_facts_bt(is: &Vec<Insn>, sh: Shape, heads: &Vec<usize>) -> (r: Vec<Facts>)
    requires
        shape_ok(sh),
        is@.len() <= MAX_WORDS,
        forall|q: int| 0 <= q < is@.len() ==> wf_bt(#[trigger] is@[q]),
    ensures
        r@.len() == is@.len(),
{
    let n = is.len();
    let mut fs: Vec<Facts> = Vec::with_capacity(n);
    let mut seen: Vec<bool> = Vec::with_capacity(n);
    let mut head: Vec<u8> = Vec::with_capacity(n);
    let mut i = 0;
    while i < n
        invariant
            i <= n,
            fs@.len() == i,
            seen@.len() == i,
            head@.len() == i,
        decreases n - i,
    {
        fs.push(if i == 0 {
            entry_exec()
        } else {
            top()
        });
        seen.push(i == 0);
        head.push(0);
        i += 1;
    }
    let mut pc = 0;
    while pc < n
        invariant
            n == is@.len() == head@.len(),
            n <= MAX_WORDS,
            pc <= n,
            forall|q: int| 0 <= q < is@.len() ==> wf_bt(#[trigger] is@[q]),
        decreases n - pc,
    {
        let ins = is[pc];
        if matches!(ins, Insn::B { .. } | Insn::BCond { .. } | Insn::CbW { .. } | Insn::CbX { .. }) {
            if let Some(t) = target_exec(pc, ins, n) {
                if t <= pc && !exit_exec(is, t) && head[t] == 0 {
                    head.set(t, 1);
                }
            }
        }
        pc += 1;
    }
    let mut j = 0;
    while j < heads.len()
        invariant
            n == head@.len(),
        decreases heads@.len() - j,
    {
        if heads[j] < n {
            head.set(heads[j], 2);
        }
        j += 1;
    }
    let exit = Facts {
        base: false,
        lt: false,
        le: false,
        nz: false,
        b9: false,
        fc: false,
        fx2: false,
        fr: true,
        ad: false,
        sd: false,
        f167: false,
        f164: false,
        room: false,
        pop: false,
        fx: false,
        g4: false,
        le7: false,
        lk: false,
        a9: false,
        al16: false,
        l15: false,
        f151: false,
        s8: false,
        fresh8: false,
        ch: false,
        paid: false,
        inc: false,
        d10: false,
        f16: false,
        r16: false,
        c64: false,
        u10: false,
        u11: false,
        k10: false,
        k11: false,
        w1: false,
        w12: false,
        e11: false,
        f11: false,
    };
    let mut pc = 0;
    while pc < n
        invariant
            n == is@.len() == fs@.len() == seen@.len() == head@.len(),
            n <= MAX_WORDS,
            pc <= n,
            shape_ok(sh),
            forall|q: int| 0 <= q < is@.len() ==> wf_bt(#[trigger] is@[q]),
        decreases n - pc,
    {
        if !seen[pc] && exit_exec(is, pc) {
            fs.set(pc, exit);
        }
        if head[pc] != 0 {
            let f = fs[pc];
            fs.set(pc, Facts { base: f.base, le: f.le, fr: f.fr, fx: f.fx && head[pc] == 1, ch: f.ch && head[pc] == 1, ..exit });
        }
        let ins = is[pc];
        let f = fs[pc];
        if !matches!(ins, Insn::Ret | Insn::B { .. }) && pc + 1 < n {
            let tr = transfer_exec(f, ins, false, sh);
            let g = if seen[pc + 1] {
                meet(fs[pc + 1], tr)
            } else {
                tr
            };
            fs.set(pc + 1, g);
            seen.set(pc + 1, true);
        }
        if matches!(ins, Insn::B { .. } | Insn::BCond { .. } | Insn::CbW { .. } | Insn::CbX { .. }) {
            if let Some(t) = target_exec(pc, ins, n) {
                if t > pc {
                    let tr = transfer_exec(f, ins, true, sh);
                    let g = if seen[t] {
                        meet(fs[t], tr)
                    } else {
                        tr
                    };
                    fs.set(t, g);
                    seen.set(t, true);
                }
            }
        }
        pc += 1;
    }
    fs
}

} // verus!

/// For tests: the first instruction [`check_bt`] refuses `ws` at, by the
/// same dataflow.
#[cfg(test)]
pub(crate) fn refused_at(ws: &[u32], sh: Shape) -> Option<usize> {
    let is = decode_words_bt(ws)?;
    let fs = flow(&is, sh);
    (0..is.len()).find(|&pc| !local_ok(&is, &fs, sh, pc))
}
