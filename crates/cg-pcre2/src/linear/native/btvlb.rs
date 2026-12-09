//! BT-vlb (#1927, verus/theorems/JIT-LOOK-vlb-bt.md): variable-length
//! lookbehinds outside UTF mode (`spec_vlb::look_v_at`, `Behind { min,
//! max }` with `min < max`) in native backtracking code, on the state
//! model VS-vlb (#1872) gave them (`spec_vlb::vlb_step`,
//! `spec_vlb::retry_step`).
//!
//! - **Frames.** The lookbehind's mark is an ordinary lookaround mark (its
//!   `LookStart`'s site, at or above `l0`). The retry choice point
//!   (`spec_vlb::retry_c`, a `ChoiceC::Rep` whose `pc` is `-2 - pc` of the
//!   `LookStart`) is a frame of the retry site, its `LookEnd`'s, an
//!   ordinary site below `m0`, so that every scan for a mark passes over it
//!   as `spec::top_mark` passes over a `Rep`. Its position word is the
//!   try's start, its third word the last start (`orig - min`): the start
//!   plus the lengths left, the same in every retry frame of one try, so
//!   that no register subtraction is needed.
//! - **Templates**, each within the backtracking profile's operand table
//!   (`check::wf_bt`; register copies the table has no `mov` for go
//!   through the result word `B_END`, as `btsim::gmove_insns` does):
//!   the `LookStart`'s ([`vstart_insns`]), the `LookEnd`'s
//!   ([`vend_insns`]) and the retry's resume ([`vres_insns`]).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btcert::{at_f, bd, gf, hd, lctx, lemma_at_f_split, lemma_br, lok, push_f, rs, same};
#[cfg(verus_keep_ghost)]
use super::btcheck::{Facts, Shape, fsb};
use super::btenc::{B_END, B_FLOOR, B_UNSET, B_ZERO};
#[cfg(verus_keep_ghost)]
use super::btrecurse::repush_loop;
#[cfg(verus_keep_ghost)]
use super::btsim::nsites;
#[cfg(verus_keep_ghost)]
use super::btsim::{BtLay, b_to, bail_pc, bc, fsb_l, nv, push_insns, push_len};
use super::btvalidate::{BtLayout, b_to_x, bc_x, nv_x, push_b};
use super::check::Cond;
#[cfg(verus_keep_ghost)]
use super::check::Insn;
#[cfg(verus_keep_ghost)]
use super::emit::flags::lab;
use super::op::{Op, Ops};
#[cfg(verus_keep_ghost)]
use super::op::{aflag_at, aflags_in};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
use crate::vm::prog::{Inst, LookKind, Program};

verus! {

// ---- The templates ----

/// The `LookStart` of a variable-length lookbehind at `q`, past its head's
/// charge (`spec_vlb::vlb_step`, `vlb_cost` 2), `ms` its mark's site, `rs`
/// its retry site, `no` where a body too short goes (past the `LookEnd`
/// for a negative one, the backtrack routine for a positive one), `next`
/// the body's head:
///
/// - x11 the floor; x15 the walk's end, `spec_vlb::vlb_chars`: the
///   position when the floor is above it, else `max` back, clamped to the
///   floor (a position below `max` wraps x15 past the subject's end);
/// - x14 the last start, `pos - min` (wrapping past the subject's end when
///   the position is below `min`); the body too short (`chars < min`):
///   x14 wrapped or x15 above it, to `short`;
/// - the mark pushed (its site, the position), a call charged, x2 moved to
///   x15 ([`btsim::gmove_insns`]); with a shorter length left (x2 below
///   x14) the retry frame pushed (its site, the start, x14); on at `next`;
/// - `short`: a call charged (the step takes two), on at `no`.
#[verifier::opaque]
pub(crate) open spec fn vstart_insns(q: int, l: BtLay, ms: int, rs: int, min: u32, max: u32, no: int, next: int) -> Seq<
    Insn,
> {
    let pl = push_len(l);
    let p = q + 19 + pl;
    let sh = p + 10 + pl;
    vs_head(q, min, max, sh) + push_insns(q + 19, ms, l) + vs_mid(p, next) + push_insns(p + 9, rs, l) + vs_tail(
        p + 9 + pl,
        next,
        no,
    )
}

/// [`vstart_insns`]' first 19 words at `q`: x11 the floor, x15 the walk's
/// end, x14 the last start, to `sh` with the body too short.
pub(crate) open spec fn vs_head(q: int, min: u32, max: u32, sh: int) -> Seq<Insn> {
    seq![
        Insn::LdrBlk { t: 11, k: B_FLOOR },
        Insn::CmpReg { n: 2, m: 11 },
        bc(q + 2, Cond::Lo, q + 11),
        Insn::SubImm { d: 15, n: 2, imm: max },
        Insn::CmpReg { n: 15, m: 1 },
        bc(q + 5, Cond::Hi, q + 8),
        Insn::CmpReg { n: 11, m: 15 },
        bc(q + 7, Cond::Ls, q + 12),
        Insn::StrBlk { t: 11, k: B_END },
        Insn::LdrBlk { t: 15, k: B_END },
        b_to(q + 10, q + 12),
        Insn::AddImm { d: 15, n: 2, imm: 0 },
        Insn::StrBlk { t: 2, k: B_END },
        Insn::LdrBlk { t: 14, k: B_END },
        Insn::SubImm { d: 14, n: 14, imm: min },
        Insn::CmpReg { n: 14, m: 1 },
        bc(q + 16, Cond::Hi, sh),
        Insn::CmpReg { n: 15, m: 14 },
        bc(q + 18, Cond::Hi, sh),
    ]
}

/// [`vstart_insns`]' 9 words at `p`, between the two pushes: a call
/// charged, x2 moved to x15, and on at `next` with no shorter length left.
pub(crate) open spec fn vs_mid(p: int, next: int) -> Seq<Insn> {
    seq![
        Insn::SubsW8 { imm: 1 },
        bc(p + 1, Cond::Lo, bail_pc()),
        Insn::AddImm { d: 11, n: 15, imm: 0 },
        Insn::StrBlk { t: 11, k: B_END },
        Insn::LdrBlk { t: 2, k: B_END },
        Insn::CmpX2X1,
        bc(p + 6, Cond::Hi, bail_pc()),
        Insn::CmpReg { n: 2, m: 14 },
        bc(p + 8, Cond::Hs, next),
    ]
}

/// [`vstart_insns`]' last 4 words at `t`: on at `next` past the retry's
/// push; `short` (at `t + 1`): a call charged, on at `no`.
pub(crate) open spec fn vs_tail(t: int, next: int, no: int) -> Seq<Insn> {
    seq![
        b_to(t, next),
        Insn::SubsW8 { imm: 1 },
        bc(t + 2, Cond::Lo, bail_pc()),
        b_to(t + 3, no),
    ]
}

/// [`vstart_insns`]' words.
pub(crate) open spec fn vstart_len(l: BtLay) -> int {
    32 + 2 * push_len(l)
}

pub(crate) proof fn lemma_vstart_len(q: int, l: BtLay, ms: int, rs: int, min: u32, max: u32, no: int, next: int)
    requires
        0 <= nv(l),
    ensures
        vstart_insns(q, l, ms, rs, min, max, no, next).len() == vstart_len(l),
{
    reveal(vstart_insns);
    super::btrun::lemma_snap_len(0, nv(l));
}

/// The `LookEnd` of a variable-length lookbehind at `q`, past its head's
/// charge (`spec_vlb::vlb_step`'s `LookEnd` arm), `ms` its `LookStart`'s
/// mark site, `ok` where it goes on with the body ended where the
/// assertion started (the next head for a positive one, the backtrack
/// routine for a negative one), `back` the backtrack routine:
///
/// - the scan pops each frame (to the bail exit with none left: `Stuck`),
///   counting it in x14 (negated), and goes on while its site is below
///   `l0` (no lookaround's mark); a lookaround's mark other than its own is
///   `Stuck`;
/// - at its own mark, x11 its position; equal to x2: the stack is cut
///   below it, on at `ok`;
/// - else every popped frame is pushed back, a call each, and it
///   backtracks with the stack as it was: the mark straight on
///   ([`vend_peel`], #1958), then the frames above it, if any
///   (`btrecurse::repush_loop`, x15 from the unset word, -1, down to x14,
///   which goes to `back` at once when the body left no frame above the
///   mark).
#[verifier::opaque]
pub(crate) open spec fn vend_insns(q: int, l: BtLay, ms: int, ok: int, back: int) -> Seq<Insn> {
    vend_head(q, l, ms, ok) + vend_peel(q + 16, l) + repush_loop(q + 22, l, back)
}

/// [`vend_insns`]' 6 words at `t`, past the charge that ends
/// [`vend_head`] (#1958): the mark pushed back, and x15 the unset word's
/// -1, for the frames above it.
pub(crate) open spec fn vend_peel(t: int, l: BtLay) -> Seq<Insn> {
    seq![
        bc(t, Cond::Lo, bail_pc()),
        Insn::AddImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 7 },
        bc(t + 3, Cond::Hi, bail_pc()),
        Insn::Mov { d: 6, s: 16 },
        Insn::LdrBlk { t: 15, k: B_UNSET },
    ]
}

/// [`vend_insns`]' words.
pub(crate) open spec fn vend_len() -> int {
    32
}

pub(crate) proof fn lemma_vend_len(q: int, l: BtLay, ms: int, ok: int, back: int)
    ensures
        vend_insns(q, l, ms, ok, back).len() == vend_len(),
{
    reveal(vend_insns);
}

/// The retry's resume at `q` (`spec_vlb::retry_step`), the backtrack
/// routine having popped the retry frame (x2 its start, x14 the last
/// start, the state restored), `ms` the lookbehind's mark site, `rs` its
/// retry site, `next` the body's head:
///
/// - a call charged (the step's);
/// - the frame below read under the pop guard: none, or not the
///   lookbehind's mark, is `Stuck` (the bail exit); x11 its position, the
///   assertion's start;
/// - at the subject's end, with no length left (x2 + 1 above x14) or past
///   the assertion's start, backtracking goes on;
/// - else x2 one on; with a length left after this one (x2 below x14) the
///   next retry frame pushed (its site, x2, x14); on at `next`.
#[verifier::opaque]
pub(crate) open spec fn vres_insns(q: int, l: BtLay, ms: int, rs: int, next: int, back: int) -> Seq<Insn> {
    seq![
        Insn::SubsW8 { imm: 1 },
        bc(q + 1, Cond::Lo, bail_pc()),
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 4, Cond::Lo, bail_pc()),
        Insn::FrLdr { t: 9, k: 0 },
        Insn::CmpImm { n: 9, imm: ms as u32 },
        bc(q + 7, Cond::Ne, bail_pc()),
        Insn::FrLdr { t: 11, k: 1 },
        Insn::CmpX2X1,
        bc(q + 10, Cond::Hs, back),
        Insn::AddX2,
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 13, Cond::Hi, back),
        Insn::CmpReg { n: 2, m: 11 },
        bc(q + 15, Cond::Hi, back),
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 17, Cond::Hs, next),
    ] + push_insns(q + 18, rs, l) + seq![b_to(q + 18 + push_len(l), next)]
}

/// [`vres_insns`]' words.
pub(crate) open spec fn vres_len(l: BtLay) -> int {
    19 + push_len(l)
}

pub(crate) proof fn lemma_vres_len(q: int, l: BtLay, ms: int, rs: int, next: int, back: int)
    requires
        0 <= nv(l),
    ensures
        vres_insns(q, l, ms, rs, next, back).len() == vres_len(l),
{
    reveal(vres_insns);
    super::btrun::lemma_snap_len(0, nv(l));
}

// ---- The builders ----

/// What the builders ask of the layout.
pub(crate) open spec fn bld_pre(l: &BtLayout) -> bool {
    &&& l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS
    &&& l.fb < 0x1000
    &&& l.l0 < 0x100
}

/// Appends [`vstart_insns`] at `q` to `out`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn vstart_b(out: &mut Ops, q: usize, l: &BtLayout, ms: u32, rs: u32, min: u32, max: u32, no: usize, next: usize)
    requires
        q < 0x0800_1000,
        no < 0x1000_0000,
        next < 0x1000_0000,
        min < 0x1000,
        max < 0x1000,
        bld_pre(l),
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + vstart_insns(q as int, l.lay(), ms as int, rs as int, min, max, no as int, next as int),
{
    let ghost start = old(out)@;
    let pl = 11 + 2 * (nv_x(l) as usize);
    proof {
        super::btrun::lemma_snap_len(0, nv(l.lay()));
    }
    let p = q + 19 + pl;
    let sh = p + 10 + pl;
    vs_head_b(out, q, min, max, sh);
    let ghost a = out@;
    push_b(out, q + 19, ms, l);
    let ghost b = out@;
    vs_mid_b(out, p, next);
    let ghost c = out@;
    push_b(out, p + 9, rs, l);
    let ghost d = out@;
    vs_tail_b(out, p + 9 + pl, next, no);
    proof {
        reveal(vstart_insns);
    }
    assert(out@ =~= start + vstart_insns(q as int, l.lay(), ms as int, rs as int, min, max, no as int, next as int));
}

/// Appends [`vs_head`] at `q` to `out`.
fn vs_head_b(out: &mut Ops, q: usize, min: u32, max: u32, sh: usize)
    requires
        q < 0x0800_1000,
        sh < 0x0900_0000,
        min < 0x1000,
        max < 0x1000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + vs_head(q as int, min, max, sh as int),
{
    let ghost start = old(out)@;
    out.push(Op::LoadBlk { t: 11, k: B_FLOOR });
    out.push(Op::CmpReg { n: 2, m: 11 });
    out.push(bc_x(q + 2, Cond::Lo, q + 11));
    out.push(Op::SubImm { d: 15, n: 2, imm: max });
    out.push(Op::CmpReg { n: 15, m: 1 });
    out.push(bc_x(q + 5, Cond::Hi, q + 8));
    out.push(Op::CmpReg { n: 11, m: 15 });
    out.push(bc_x(q + 7, Cond::Ls, q + 12));
    out.push(Op::StoreBlk { t: 11, k: B_END });
    out.push(Op::LoadBlk { t: 15, k: B_END });
    out.push(b_to_x(q + 10, q + 12));
    out.push(Op::AddImm { d: 15, n: 2, imm: 0 });
    out.push(Op::StoreBlk { t: 2, k: B_END });
    out.push(Op::LoadBlk { t: 14, k: B_END });
    out.push(Op::SubImm { d: 14, n: 14, imm: min });
    out.push(Op::CmpReg { n: 14, m: 1 });
    out.push(bc_x(q + 16, Cond::Hi, sh));
    out.push(Op::CmpReg { n: 15, m: 14 });
    out.push(bc_x(q + 18, Cond::Hi, sh));
    assert(out@ =~= start + vs_head(q as int, min, max, sh as int));
}

/// Appends [`vs_mid`] at `p` to `out`.
fn vs_mid_b(out: &mut Ops, p: usize, next: usize)
    requires
        p < 0x0900_0000,
        next < 0x1000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + vs_mid(p as int, next as int),
{
    let ghost start = old(out)@;
    out.push(Op::ChargeCalls { imm: 1 });
    out.push(bc_x(p + 1, Cond::Lo, 4));
    out.push(Op::AddImm { d: 11, n: 15, imm: 0 });
    out.push(Op::StoreBlk { t: 11, k: B_END });
    out.push(Op::LoadBlk { t: 2, k: B_END });
    out.push(Op::CmpPosLen);
    out.push(bc_x(p + 6, Cond::Hi, 4));
    out.push(Op::CmpReg { n: 2, m: 14 });
    out.push(bc_x(p + 8, Cond::Hs, next));
    assert(out@ =~= start + vs_mid(p as int, next as int));
}

/// Appends [`vs_tail`] at `t` to `out`.
fn vs_tail_b(out: &mut Ops, t: usize, next: usize, no: usize)
    requires
        t < 0x0900_0000,
        next < 0x1000_0000,
        no < 0x1000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + vs_tail(t as int, next as int, no as int),
{
    let ghost start = old(out)@;
    out.push(b_to_x(t, next));
    out.push(Op::ChargeCalls { imm: 1 });
    out.push(bc_x(t + 2, Cond::Lo, 4));
    out.push(b_to_x(t + 3, no));
    assert(out@ =~= start + vs_tail(t as int, next as int, no as int));
}

/// Appends [`vend_insns`] at `q` to `out`.
pub(crate) fn vend_b(out: &mut Ops, q: usize, l: &BtLayout, ms: u32, ok: usize, back: usize)
    requires
        q < 0x0800_0010,
        ok < 0x1000_0000,
        back < 0x1000_0000,
        ms < 0x100,
        bld_pre(l),
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + vend_insns(q as int, l.lay(), ms as int, ok as int, back as int),
{
    let ghost start = old(out)@;
    let fs = 8 * (4 + nv_x(l));
    out.push(Op::LoadBlk { t: 14, k: B_ZERO });
    out.push(Op::SubImm { d: 16, n: 6, imm: fs });
    out.push(Op::CmpReg { n: 16, m: 4 });
    out.push(bc_x(q + 3, Cond::Lo, 4));
    out.push(Op::Mov { d: 6, s: 16 });
    out.push(Op::SubImm { d: 14, n: 14, imm: 1 });
    out.push(Op::LoadFrame { t: 9, k: 0 });
    out.push(Op::CmpWImm { n: 9, imm: l.l0 });
    out.push(bc_x(q + 8, Cond::Lo, q + 1));
    out.push(Op::CmpWImm { n: 9, imm: ms });
    out.push(bc_x(q + 10, Cond::Ne, 4));
    out.push(Op::LoadFrame { t: 11, k: 1 });
    out.push(Op::CmpReg { n: 2, m: 11 });
    out.push(bc_x(q + 13, Cond::Ne, q + 15));
    out.push(b_to_x(q + 14, ok));
    out.push(Op::ChargeCalls { imm: 1 });
    out.push(bc_x(q + 16, Cond::Lo, 4));
    out.push(Op::AddImm { d: 16, n: 6, imm: fs });
    out.push(Op::CmpReg { n: 16, m: 7 });
    out.push(bc_x(q + 19, Cond::Hi, 4));
    out.push(Op::Mov { d: 6, s: 16 });
    out.push(Op::LoadBlk { t: 15, k: B_UNSET });
    super::btrecurse::repush_loop_b(out, q + 22, l, back);
    proof {
        reveal(vend_insns);
    }
    assert(out@ =~= start + vend_insns(q as int, l.lay(), ms as int, ok as int, back as int));
}

/// Appends [`vres_insns`] at `q` to `out`.
pub(crate) fn vres_b(out: &mut Ops, q: usize, l: &BtLayout, ms: u32, rs: u32, next: usize, back: usize)
    requires
        q < 0x0800_0010,
        next < 0x1000_0000,
        back < 0x1000_0000,
        ms < 0x100,
        bld_pre(l),
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + vres_insns(q as int, l.lay(), ms as int, rs as int, next as int, back as int),
{
    let ghost start = old(out)@;
    let fs = 8 * (4 + nv_x(l));
    let pl = 11 + 2 * (nv_x(l) as usize);
    out.push(Op::ChargeCalls { imm: 1 });
    out.push(bc_x(q + 1, Cond::Lo, 4));
    out.push(Op::SubImm { d: 16, n: 6, imm: fs });
    out.push(Op::CmpReg { n: 16, m: 4 });
    out.push(bc_x(q + 4, Cond::Lo, 4));
    out.push(Op::LoadFrame { t: 9, k: 0 });
    out.push(Op::CmpWImm { n: 9, imm: ms });
    out.push(bc_x(q + 7, Cond::Ne, 4));
    out.push(Op::LoadFrame { t: 11, k: 1 });
    out.push(Op::CmpPosLen);
    out.push(bc_x(q + 10, Cond::Hs, back));
    out.push(Op::IncPos);
    out.push(Op::CmpReg { n: 2, m: 14 });
    out.push(bc_x(q + 13, Cond::Hi, back));
    out.push(Op::CmpReg { n: 2, m: 11 });
    out.push(bc_x(q + 15, Cond::Hi, back));
    out.push(Op::CmpReg { n: 2, m: 14 });
    out.push(bc_x(q + 17, Cond::Hs, next));
    push_b(out, q + 18, rs, l);
    out.push(b_to_x(q + 18 + pl, next));
    proof {
        reveal(vres_insns);
        super::btrun::lemma_snap_len(0, nv(l.lay()));
    }
    assert(out@ =~= start + vres_insns(q as int, l.lay(), ms as int, rs as int, next as int, back as int));
}


// ---- JS1 and JS2: the certificate's facts ----

/// `btcert::bd` with the frame below the top readable (the pop guard
/// passed without a pop): the retry's resume reads the lookbehind's mark.
pub(crate) open spec fn bdx() -> Facts {
    Facts { fx: true, ..bd() }
}

/// [`vs_head`]'s facts: `btcert::bd` throughout (nothing it reads is a
/// fact).
pub(crate) open spec fn vs_head_f() -> Seq<Facts> {
    same(19, bd())
}

/// [`vs_mid`]'s facts: the charge from `btcert::rs` (past the mark's
/// push), then `bd`; the position moved through `B_END` and bounded again.
pub(crate) open spec fn vs_mid_f() -> Seq<Facts> {
    let m = Facts { le: false, ..bd() };
    seq![rs(), Facts { s8: true, ..rs() }, bd(), bd(), bd(), m, Facts { fc: true, fx2: true, ..m }, bd(), bd()]
}

/// [`vs_tail`]'s facts: the branch past the retry's push, then the short
/// exit's charge from `bd`.
pub(crate) open spec fn vs_tail_f() -> Seq<Facts> {
    seq![rs(), bd(), Facts { s8: true, ..bd() }, bd()]
}

/// [`vstart_insns`]' facts.
pub(crate) open spec fn vstart_f(l: BtLay) -> Seq<Facts> {
    vs_head_f() + push_f(l, bd()) + vs_mid_f() + push_f(l, bd()) + vs_tail_f()
}

/// [`vend_insns`]' facts: `hd` at its start and at the scan's loop head,
/// the pop guard's, `btcert::gf` past the pop, `rs` at the branch on, the
/// mark's push back ([`vend_peel_f`]), the repush loop's
/// (`btreccert::rloop_f`).
pub(crate) open spec fn vend_f() -> Seq<Facts> {
    vend_head_f() + vend_peel_f() + super::btreccert::rloop_f()
}

/// [`vend_peel`]'s facts: the charge's, then `bd` through the push, `rs`
/// past it.
pub(crate) open spec fn vend_peel_f() -> Seq<Facts> {
    seq![
        Facts { s8: true, ..gf() },
        bd(),
        Facts { ad: true, ..bd() },
        Facts { ad: true, f167: true, ..bd() },
        Facts { ad: true, room: true, ..bd() },
        rs(),
    ]
}

/// [`vres_insns`]' facts: the charge from `rs`, the pop guard's, [`bdx`]
/// through the tests (with the compare's flags and `lt` for `add x2`), the
/// retry's push from `bd`, `rs` at the branch on.
pub(crate) open spec fn vres_f(l: BtLay) -> Seq<Facts> {
    let f = bdx();
    seq![
        rs(),
        Facts { s8: true, ..rs() },
        bd(),
        Facts { sd: true, ..bd() },
        Facts { sd: true, f164: true, ..bd() },
        f,
        f,
        f,
        f,
        f,
        Facts { fc: true, fx2: true, ..f },
        Facts { lt: true, ..f },
        f,
        f,
        f,
        f,
        f,
        f,
    ] + push_f(l, bd()) + seq![rs()]
}

pub(crate) proof fn lemma_vstart_f_len(l: BtLay)
    requires
        0 <= nv(l),
    ensures
        vstart_f(l).len() == vstart_len(l),
{
    assert(push_f(l, bd()).len() == push_len(l));
}

pub(crate) proof fn lemma_vres_f_len(l: BtLay)
    requires
        0 <= nv(l),
    ensures
        vres_f(l).len() == vres_len(l),
{
    assert(push_f(l, bd()).len() == push_len(l));
}

/// [`vs_head`] at `q` is certified from [`vs_head_f`], given `bd` after it
/// and at the short exit `t`.
#[verifier::spinoff_prover]
proof fn lemma_vs_head_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, min: u32, max: u32, t: int)
    requires
        lctx(is, fs, sh, l),
        8 <= q,
        q + 19 < t < is.len(),
        min < 0x1000,
        max < 0x1000,
        at_code(is, q, vs_head(q, min, max, t)),
        at_f(fs, q, vs_head_f()),
        fs[q + 19] == bd(),
        fs[t] == bd(),
    ensures
        forall|x: int| q <= x < q + 19 ==> #[trigger] lok(is, fs, sh, x),
{
    let ts = vs_head(q, min, max, t);
    lemma_br(q + 2, q + 11);
    lemma_br(q + 5, q + 8);
    lemma_br(q + 7, q + 12);
    lemma_br(q + 10, q + 12);
    lemma_br(q + 16, t);
    lemma_br(q + 18, t);
    assert(B_END < super::btsim::d0(l));
    assert forall|j: int| 0 <= j < 19 implies fs[q + j] == bd() && is[q + j] == #[trigger] ts[j] by {
        super::btrun::lemma_at(is, q, ts, j);
        assert(fs[q + j] == vs_head_f()[j]);
    }
    assert forall|x: int| q <= x < q + 19 implies #[trigger] lok(is, fs, sh, x) by {
        let j = x - q;
        assert(is[q + j] == ts[j]);
        assert(fs[x + 1] == bd());
    }
}

/// [`vs_mid`] at `p` is certified from [`vs_mid_f`], given `bd` after it
/// and `hd` at `next`.
#[verifier::spinoff_prover]
proof fn lemma_vs_mid_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: int, next: int)
    requires
        lctx(is, fs, sh, l),
        8 <= p,
        p + 9 < is.len(),
        0 <= next < is.len(),
        at_code(is, p, vs_mid(p, next)),
        at_f(fs, p, vs_mid_f()),
        fs[p + 9] == bd(),
        fs[next] == hd(),
    ensures
        forall|x: int| p <= x < p + 9 ==> #[trigger] lok(is, fs, sh, x),
{
    let ts = vs_mid(p, next);
    let ft = vs_mid_f();
    lemma_br(p + 1, bail_pc());
    lemma_br(p + 6, bail_pc());
    lemma_br(p + 8, next);
    assert(B_END < super::btsim::d0(l));
    assert forall|j: int| 0 <= j < 9 implies fs[p + j] == #[trigger] ft[j] && is[p + j] == ts[j] by {
        super::btrun::lemma_at(is, p, ts, j);
    }
    assert(lok(is, fs, sh, p + 0)) by {
        assert(fs[p + 1] == ft[1]);
    }
    assert(lok(is, fs, sh, p + 1)) by {
        assert(fs[p + 2] == ft[2]);
    }
    assert(lok(is, fs, sh, p + 2)) by {
        assert(fs[p + 3] == ft[3]);
    }
    assert(lok(is, fs, sh, p + 3)) by {
        assert(fs[p + 4] == ft[4]);
    }
    assert(lok(is, fs, sh, p + 4)) by {
        assert(fs[p + 5] == ft[5]);
    }
    assert(lok(is, fs, sh, p + 5)) by {
        assert(fs[p + 6] == ft[6]);
    }
    assert(lok(is, fs, sh, p + 6)) by {
        assert(fs[p + 7] == ft[7]);
    }
    assert(lok(is, fs, sh, p + 7)) by {
        assert(fs[p + 8] == ft[8]);
    }
    assert(lok(is, fs, sh, p + 8));
    assert forall|x: int| p <= x < p + 9 implies #[trigger] lok(is, fs, sh, x) by {
        assert(lok(is, fs, sh, p + (x - p)));
    }
}

/// [`vs_tail`] at `t` is certified from [`vs_tail_f`], given `hd` at
/// `next` and `no`.
#[verifier::spinoff_prover]
proof fn lemma_vs_tail_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, t: int, next: int, no: int)
    requires
        lctx(is, fs, sh, l),
        8 <= t,
        t + 4 <= is.len(),
        0 <= next < is.len(),
        0 <= no < is.len(),
        at_code(is, t, vs_tail(t, next, no)),
        at_f(fs, t, vs_tail_f()),
        fs[next] == hd(),
        fs[no] == hd(),
    ensures
        forall|x: int| t <= x < t + 4 ==> #[trigger] lok(is, fs, sh, x),
{
    let ts = vs_tail(t, next, no);
    let ft = vs_tail_f();
    lemma_br(t, next);
    lemma_br(t + 2, bail_pc());
    lemma_br(t + 3, no);
    assert forall|j: int| 0 <= j < 4 implies fs[t + j] == #[trigger] ft[j] && is[t + j] == ts[j] by {
        super::btrun::lemma_at(is, t, ts, j);
    }
    assert(lok(is, fs, sh, t + 0));
    assert(lok(is, fs, sh, t + 1)) by {
        assert(fs[t + 2] == ft[2]);
    }
    assert(lok(is, fs, sh, t + 2)) by {
        assert(fs[t + 3] == ft[3]);
    }
    assert(lok(is, fs, sh, t + 3));
    assert forall|x: int| t <= x < t + 4 implies #[trigger] lok(is, fs, sh, x) by {
        assert(lok(is, fs, sh, t + (x - t)));
    }
}

/// [`vstart_insns`] at `q` is certified from [`vstart_f`], given `hd` at
/// `next` and `no`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_vstart_cert(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    q: int,
    ms: int,
    rs_: int,
    min: u32,
    max: u32,
    no: int,
    next: int,
)
    requires
        lctx(is, fs, sh, l),
        8 <= q,
        q + vstart_len(l) <= is.len(),
        0 <= ms < 0x100,
        0 <= rs_ < 0x100,
        min < 0x1000,
        max < 0x1000,
        0 <= next < is.len(),
        0 <= no < is.len(),
        fs[next] == hd(),
        fs[no] == hd(),
        at_code(is, q, vstart_insns(q, l, ms, rs_, min, max, no, next)),
        at_f(fs, q, vstart_f(l)),
    ensures
        forall|x: int| q <= x < q + vstart_len(l) ==> #[trigger] lok(is, fs, sh, x),
{
    // The parts' code and facts, and the words before and from the mid
    // part, each on a prover of its own (rlimit headroom, #2308).
    let pl = push_len(l);
    let p = q + 19 + pl;
    let t = p + 9 + pl;
    lemma_vstart_parts(is, q, l, ms, rs_, min, max, no, next);
    lemma_vstart_f_parts(fs, l, q);
    lemma_vstart_cert_lo(is, fs, sh, l, q, ms, min, max, t);
    lemma_vstart_cert_hi(is, fs, sh, l, p, rs_, no, next);
}

/// [`vstart_f`] at `q` in its parts: [`vs_head_f`], the two pushes',
/// [`vs_mid_f`] at `p` and [`vs_tail_f`] at `t`.
#[verifier::spinoff_prover]
proof fn lemma_vstart_f_parts(fs: Seq<Facts>, l: BtLay, q: int)
    requires
        0 <= nv(l),
        at_f(fs, q, vstart_f(l)),
    ensures
        ({
            let pl = push_len(l);
            let p = q + 19 + pl;
            let t = p + 9 + pl;
            &&& push_f(l, bd()).len() == pl
            &&& at_f(fs, q, vs_head_f())
            &&& at_f(fs, q + 19, push_f(l, bd()))
            &&& at_f(fs, p, vs_mid_f())
            &&& at_f(fs, p + 9, push_f(l, bd()))
            &&& at_f(fs, t, vs_tail_f())
        }),
{
    let pf = push_f(l, bd());
    assert(pf.len() == push_len(l));
    lemma_at_f_split(fs, q, vs_head_f() + pf + vs_mid_f() + pf, vs_tail_f());
    lemma_at_f_split(fs, q, vs_head_f() + pf + vs_mid_f(), pf);
    lemma_at_f_split(fs, q, vs_head_f() + pf, vs_mid_f());
    lemma_at_f_split(fs, q, vs_head_f(), pf);
}

/// [`lemma_vstart_cert`]'s words before the mid part: the head and the
/// mark's push, given the facts at the mid part and the tail at `t`.
#[verifier::spinoff_prover]
proof fn lemma_vstart_cert_lo(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    q: int,
    ms: int,
    min: u32,
    max: u32,
    t: int,
)
    requires
        lctx(is, fs, sh, l),
        8 <= q,
        t == q + 28 + 2 * push_len(l),
        t + 4 <= is.len(),
        0 <= ms < 0x100,
        min < 0x1000,
        max < 0x1000,
        push_f(l, bd()).len() == push_len(l),
        at_code(is, q, vs_head(q, min, max, t + 1)),
        at_code(is, q + 19, push_insns(q + 19, ms, l)),
        at_f(fs, q, vs_head_f()),
        at_f(fs, q + 19, push_f(l, bd())),
        at_f(fs, q + 19 + push_len(l), vs_mid_f()),
        at_f(fs, t, vs_tail_f()),
    ensures
        forall|x: int| q <= x < q + 19 + push_len(l) ==> #[trigger] lok(is, fs, sh, x),
{
    let pl = push_len(l);
    let p = q + 19 + pl;
    let pf = push_f(l, bd());
    assert(fs[q + 19] == bd()) by {
        assert(fs[q + 19 + 0] == pf[0]);
    }
    assert(fs[t + 1] == bd()) by {
        assert(fs[t + 1] == vs_tail_f()[1]);
    }
    lemma_vs_head_cert(is, fs, sh, l, q, min, max, t + 1);
    assert(fs[p] == rs()) by {
        assert(fs[p + 0] == vs_mid_f()[0]);
    }
    super::btcert::lemma_push(is, fs, sh, l, q + 19, ms, bd());
}

/// [`lemma_vstart_cert`]'s words from the mid part at `p`: the mid part,
/// the retry's push and the tail.
#[verifier::spinoff_prover]
proof fn lemma_vstart_cert_hi(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: int, rs_: int, no: int, next: int)
    requires
        lctx(is, fs, sh, l),
        8 <= p,
        p + 13 + push_len(l) <= is.len(),
        0 <= rs_ < 0x100,
        0 <= next < is.len(),
        0 <= no < is.len(),
        fs[next] == hd(),
        fs[no] == hd(),
        push_f(l, bd()).len() == push_len(l),
        at_code(is, p, vs_mid(p, next)),
        at_code(is, p + 9, push_insns(p + 9, rs_, l)),
        at_code(is, p + 9 + push_len(l), vs_tail(p + 9 + push_len(l), next, no)),
        at_f(fs, p, vs_mid_f()),
        at_f(fs, p + 9, push_f(l, bd())),
        at_f(fs, p + 9 + push_len(l), vs_tail_f()),
    ensures
        forall|x: int| p <= x < p + 13 + push_len(l) ==> #[trigger] lok(is, fs, sh, x),
{
    let pl = push_len(l);
    let t = p + 9 + pl;
    let pf = push_f(l, bd());
    assert(fs[p + 9] == bd()) by {
        assert(fs[p + 9 + 0] == pf[0]);
    }
    lemma_vs_mid_cert(is, fs, sh, l, p, next);
    assert(fs[t] == rs()) by {
        assert(fs[t + 0] == vs_tail_f()[0]);
    }
    super::btcert::lemma_push(is, fs, sh, l, p + 9, rs_, bd());
    lemma_vs_tail_cert(is, fs, sh, l, t, next, no);
}

/// [`vend_insns`]' first 16 words at `q`: the scan, the mark's checks
/// and the position's compare; elsewhere, the charge of the mark's push
/// back.
pub(crate) open spec fn vend_head(q: int, l: BtLay, ms: int, ok: int) -> Seq<Insn> {
    seq![
        Insn::LdrBlk { t: 14, k: B_ZERO },
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 3, Cond::Lo, bail_pc()),
        Insn::Mov { d: 6, s: 16 },
        Insn::SubImm { d: 14, n: 14, imm: 1 },
        Insn::FrLdr { t: 9, k: 0 },
        Insn::CmpImm { n: 9, imm: l.l0 as u32 },
        bc(q + 8, Cond::Lo, q + 1),
        Insn::CmpImm { n: 9, imm: ms as u32 },
        bc(q + 10, Cond::Ne, bail_pc()),
        Insn::FrLdr { t: 11, k: 1 },
        Insn::CmpReg { n: 2, m: 11 },
        bc(q + 13, Cond::Ne, q + 15),
        b_to(q + 14, ok),
        Insn::SubsW8 { imm: 1 },
    ]
}

/// [`vend_f`]'s first 16.
pub(crate) open spec fn vend_head_f() -> Seq<Facts> {
    let s1 = Facts { sd: true, ..hd() };
    let s2 = Facts { sd: true, f164: true, ..hd() };
    let s3 = Facts { sd: true, f164: true, pop: true, fx: true, ..hd() };
    seq![hd(), hd(), s1, s2, s3] + same(9, gf()) + seq![rs(), gf()]
}

/// [`vend_insns`] at `q` is certified from [`vend_f`], given `hd` at `ok`
/// and at `back`, which is past it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_vend_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, ms: int, ok: int, back: int)
    requires
        lctx(is, fs, sh, l),
        8 <= q,
        q + vend_len() <= back < is.len(),
        0 <= ok < is.len(),
        0 <= l.l0 < 0x100,
        0 <= ms < 0x100,
        fs[ok] == hd(),
        fs[back] == hd(),
        at_code(is, q, vend_insns(q, l, ms, ok, back)),
        at_f(fs, q, vend_f()),
        B_ZERO < sh.bw,
    ensures
        forall|x: int| q <= x < q + vend_len() ==> #[trigger] lok(is, fs, sh, x),
{
    reveal(vend_insns);
    let head = vend_head(q, l, ms, ok);
    let pl = vend_peel(q + 16, l);
    let rl = repush_loop(q + 22, l, back);
    let fh = vend_head_f();
    let fp = vend_peel_f();
    let frl = super::btreccert::rloop_f();
    assert(vend_insns(q, l, ms, ok, back) == head + pl + rl);
    assert(vend_f() == fh + fp + frl);
    lemma_at_code_split(is, q, head + pl, rl);
    lemma_at_code_split(is, q, head, pl);
    lemma_at_f_split(fs, q, fh + fp, frl);
    lemma_at_f_split(fs, q, fh, fp);
    assert(fs[q + 16] == fp[0]) by {
        assert(fs[q + 16 + 0] == fp[0]);
    }
    assert(fs[q + 22] == hd()) by {
        assert(fs[q + 22 + 0] == frl[0]);
    }
    lemma_vend_head_cert(is, fs, sh, l, q, ms, ok);
    lemma_vpeel_cert(is, fs, sh, l, q + 16);
    super::btreccert::lemma_rloop_cert(is, fs, sh, l, q + 22, back);
}

/// [`vend_peel`] at `t` is certified from [`vend_peel_f`], given `hd`
/// past it (#1958).
#[verifier::spinoff_prover]
proof fn lemma_vpeel_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, t: int)
    requires
        lctx(is, fs, sh, l),
        8 <= t,
        t + 6 < is.len(),
        fs[t + 6] == hd(),
        at_code(is, t, vend_peel(t, l)),
        at_f(fs, t, vend_peel_f()),
    ensures
        forall|x: int| t <= x < t + 6 ==> #[trigger] lok(is, fs, sh, x),
{
    let ts = vend_peel(t, l);
    let ft = vend_peel_f();
    lemma_br(t, bail_pc());
    lemma_br(t + 3, bail_pc());
    assert(fsb(sh) == fsb_l(l));
    assert(fsb_l(l) < 0x1000);
    assert((fsb_l(l) as u32) as int == fsb_l(l));
    assert forall|j: int| 0 <= j < 6 implies fs[t + j] == #[trigger] ft[j] && is[t + j] == ts[j] by {
        super::btrun::lemma_at(is, t, ts, j);
    }
    assert(lok(is, fs, sh, t + 0)) by {
        assert(fs[t + 1] == ft[1]);
    }
    assert(lok(is, fs, sh, t + 1)) by {
        assert(fs[t + 2] == ft[2]);
    }
    assert(lok(is, fs, sh, t + 2)) by {
        assert(fs[t + 3] == ft[3]);
    }
    assert(lok(is, fs, sh, t + 3)) by {
        assert(fs[t + 4] == ft[4]);
    }
    assert(lok(is, fs, sh, t + 4)) by {
        assert(fs[t + 5] == ft[5]);
    }
    assert(lok(is, fs, sh, t + 5));
    assert forall|x: int| t <= x < t + 6 implies #[trigger] lok(is, fs, sh, x) by {
        assert(lok(is, fs, sh, t + (x - t)));
    }
}

/// [`vend_head`] at `q` is certified from [`vend_head_f`], given `hd` at
/// `ok` and past it.
#[verifier::spinoff_prover]
proof fn lemma_vend_head_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, ms: int, ok: int)
    requires
        lctx(is, fs, sh, l),
        8 <= q,
        q + 16 < is.len(),
        0 <= ok < is.len(),
        0 <= l.l0 < 0x100,
        0 <= ms < 0x100,
        fs[ok] == hd(),
        fs[q + 16] == (Facts { s8: true, ..gf() }),
        at_code(is, q, vend_head(q, l, ms, ok)),
        at_f(fs, q, vend_head_f()),
        B_ZERO < sh.bw,
    ensures
        forall|x: int| q <= x < q + 16 ==> #[trigger] lok(is, fs, sh, x),
{
    let head = vend_head(q, l, ms, ok);
    let fh = vend_head_f();
    let s1 = Facts { sd: true, ..hd() };
    let s2 = Facts { sd: true, f164: true, ..hd() };
    let s3 = Facts { sd: true, f164: true, pop: true, fx: true, ..hd() };
    assert(fh == seq![hd(), hd(), s1, s2, s3] + same(9, gf()) + seq![rs(), gf()]);
    assert(fsb(sh) == fsb_l(l));
    assert(fsb_l(l) < 0x1000);
    assert((fsb_l(l) as u32) as int == fsb_l(l));
    lemma_br(q + 3, bail_pc());
    assert forall|j: int| 0 <= j < 16 implies fs[q + j] == #[trigger] fh[j] && is[q + j] == head[j] by {
        super::btrun::lemma_at(is, q, head, j);
    }
    assert(lok(is, fs, sh, q + 0)) by {
        assert(fs[q + 1] == fh[1]);
    }
    assert(lok(is, fs, sh, q + 1)) by {
        assert(fs[q + 2] == fh[2]);
    }
    assert(lok(is, fs, sh, q + 2)) by {
        assert(fs[q + 3] == fh[3]);
    }
    assert(lok(is, fs, sh, q + 3)) by {
        assert(fs[q + 4] == fh[4]);
    }
    assert(lok(is, fs, sh, q + 4)) by {
        assert(fs[q + 5] == fh[5]);
    }
    assert(lok(is, fs, sh, q + 5)) by {
        assert(fs[q + 6] == fh[6]);
    }
    assert(lok(is, fs, sh, q + 6)) by {
        assert(fs[q + 7] == fh[7]);
    }
    assert(lok(is, fs, sh, q + 7)) by {
        assert(fs[q + 8] == fh[8]);
    }
    lemma_vend_head_hi(is, fs, sh, l, q, ms, ok);
    assert forall|x: int| q <= x < q + 16 implies #[trigger] lok(is, fs, sh, x) by {
        assert(lok(is, fs, sh, q + (x - q)));
    }
}

/// [`lemma_vend_head_cert`]'s words 8 to 15.
#[verifier::spinoff_prover]
proof fn lemma_vend_head_hi(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, ms: int, ok: int)
    requires
        lctx(is, fs, sh, l),
        8 <= q,
        q + 16 < is.len(),
        0 <= ok < is.len(),
        0 <= l.l0 < 0x100,
        0 <= ms < 0x100,
        fs[ok] == hd(),
        fs[q + 16] == (Facts { s8: true, ..gf() }),
        at_code(is, q, vend_head(q, l, ms, ok)),
        at_f(fs, q, vend_head_f()),
        B_ZERO < sh.bw,
    ensures
        forall|x: int| q + 8 <= x < q + 16 ==> #[trigger] lok(is, fs, sh, x),
{
    let head = vend_head(q, l, ms, ok);
    let fh = vend_head_f();
    lemma_br(q + 8, q + 1);
    lemma_br(q + 10, bail_pc());
    lemma_br(q + 13, q + 15);
    assert forall|j: int| 0 <= j < 16 implies fs[q + j] == #[trigger] fh[j] && is[q + j] == head[j] by {
        super::btrun::lemma_at(is, q, head, j);
    }
    assert(lok(is, fs, sh, q + 8)) by {
        assert(fs[q + 9] == fh[9]);
        assert(fs[q + 1] == fh[1]);
    }
    assert(lok(is, fs, sh, q + 9)) by {
        assert(fs[q + 10] == fh[10]);
    }
    assert(lok(is, fs, sh, q + 10)) by {
        assert(fs[q + 11] == fh[11]);
    }
    assert(lok(is, fs, sh, q + 11)) by {
        assert(fs[q + 12] == fh[12]);
    }
    assert(lok(is, fs, sh, q + 12)) by {
        assert(fs[q + 13] == fh[13]);
    }
    assert(lok(is, fs, sh, q + 13)) by {
        assert(fs[q + 14] == fh[14]);
        assert(fs[q + 15] == fh[15]);
    }
    super::btcert::lemma_b_hd(is, fs, sh, l, q + 14, ok, rs());
    assert(lok(is, fs, sh, q + 15));
    assert forall|x: int| q + 8 <= x < q + 16 implies #[trigger] lok(is, fs, sh, x) by {
        assert(lok(is, fs, sh, q + (x - q)));
    }
}

/// [`vres_insns`] at `q` is certified from [`vres_f`], given `hd` at
/// `next` and `back`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_vres_cert(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    q: int,
    ms: int,
    rs_: int,
    next: int,
    back: int,
)
    requires
        lctx(is, fs, sh, l),
        8 <= q,
        q + vres_len(l) <= is.len(),
        0 <= ms < 0x100,
        0 <= rs_ < 0x100,
        0 <= next < is.len(),
        0 <= back < is.len(),
        fs[next] == hd(),
        fs[back] == hd(),
        at_code(is, q, vres_insns(q, l, ms, rs_, next, back)),
        at_f(fs, q, vres_f(l)),
    ensures
        forall|x: int| q <= x < q + vres_len(l) ==> #[trigger] lok(is, fs, sh, x),
{
    reveal(vres_insns);
    let pl = push_len(l);
    super::btrun::lemma_snap_len(0, nv(l));
    let head = vres_insns(q, l, ms, rs_, next, back).subrange(0, 18);
    let ps = push_insns(q + 18, rs_, l);
    let tl = seq![b_to(q + 18 + pl, next)];
    let fh = vres_f(l).subrange(0, 18);
    let pf = push_f(l, bd());
    assert(pf.len() == pl);
    assert(vres_insns(q, l, ms, rs_, next, back) =~= head + ps + tl);
    assert(vres_f(l) =~= fh + pf + seq![rs()]);
    lemma_at_code_split(is, q, head + ps, tl);
    lemma_at_code_split(is, q, head, ps);
    lemma_at_f_split(fs, q, fh + pf, seq![rs()]);
    lemma_at_f_split(fs, q, fh, pf);
    assert(fs[q + 18] == bd()) by {
        assert(fs[q + 18 + 0] == pf[0]);
    }
    lemma_vres_head_cert(is, fs, sh, l, q, ms, rs_, next, back);
    assert(fs[q + 18 + pl] == rs());
    super::btcert::lemma_push(is, fs, sh, l, q + 18, rs_, bd());
    super::btrun::lemma_at(is, q + 18 + pl, tl, 0);
    super::btcert::lemma_b_hd(is, fs, sh, l, q + 18 + pl, next, rs());
}

/// [`vres_insns`]' first 18 words at `q` are certified from [`vres_f`]'s,
/// given `bd` past them.
#[verifier::spinoff_prover]
proof fn lemma_vres_head_cert(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    q: int,
    ms: int,
    rs_: int,
    next: int,
    back: int,
)
    requires
        lctx(is, fs, sh, l),
        8 <= q,
        q + 18 < is.len(),
        0 <= ms < 0x100,
        0 <= next < is.len(),
        0 <= back < is.len(),
        fs[next] == hd(),
        fs[back] == hd(),
        fs[q + 18] == bd(),
        at_code(is, q, vres_insns(q, l, ms, rs_, next, back).subrange(0, 18)),
        at_f(fs, q, vres_f(l).subrange(0, 18)),
    ensures
        forall|x: int| q <= x < q + 18 ==> #[trigger] lok(is, fs, sh, x),
{
    // The words' code and facts, then words 0 to 8 and 9 to 17, each on
    // a prover of its own (rlimit headroom, #2308).
    reveal(vres_insns);
    let head0 = vres_insns(q, l, ms, rs_, next, back).subrange(0, 18);
    let fh0 = vres_f(l).subrange(0, 18);
    assert(head0 =~= vres_head(q, l, ms, next, back));
    assert(fh0 =~= vres_head_f());
    lemma_vres_head_lo(is, fs, sh, l, q, ms, next, back);
    lemma_vres_head_hi(is, fs, sh, l, q, ms, next, back);
}

/// [`vres_insns`]' first 18 words at `q`.
pub(crate) open spec fn vres_head(q: int, l: BtLay, ms: int, next: int, back: int) -> Seq<Insn> {
    seq![
        Insn::SubsW8 { imm: 1 },
        bc(q + 1, Cond::Lo, bail_pc()),
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 4, Cond::Lo, bail_pc()),
        Insn::FrLdr { t: 9, k: 0 },
        Insn::CmpImm { n: 9, imm: ms as u32 },
        bc(q + 7, Cond::Ne, bail_pc()),
        Insn::FrLdr { t: 11, k: 1 },
        Insn::CmpX2X1,
        bc(q + 10, Cond::Hs, back),
        Insn::AddX2,
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 13, Cond::Hi, back),
        Insn::CmpReg { n: 2, m: 11 },
        bc(q + 15, Cond::Hi, back),
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 17, Cond::Hs, next),
    ]
}

/// [`vres_f`]'s first 18.
pub(crate) open spec fn vres_head_f() -> Seq<Facts> {
    let f = bdx();
    seq![
        rs(),
        Facts { s8: true, ..rs() },
        bd(),
        Facts { sd: true, ..bd() },
        Facts { sd: true, f164: true, ..bd() },
        f,
        f,
        f,
        f,
        f,
        Facts { fc: true, fx2: true, ..f },
        Facts { lt: true, ..f },
        f,
        f,
        f,
        f,
        f,
        f,
    ]
}

/// [`lemma_vres_head_cert`]'s words 0 to 8: the charge, the pop guard
/// and the mark's checks.
#[verifier::spinoff_prover]
proof fn lemma_vres_head_lo(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, ms: int, next: int, back: int)
    requires
        lctx(is, fs, sh, l),
        8 <= q,
        q + 18 < is.len(),
        0 <= ms < 0x100,
        at_code(is, q, vres_head(q, l, ms, next, back)),
        at_f(fs, q, vres_head_f()),
    ensures
        forall|x: int| q <= x < q + 9 ==> #[trigger] lok(is, fs, sh, x),
{
    let head = vres_head(q, l, ms, next, back);
    let fh = vres_head_f();
    assert(fsb(sh) == fsb_l(l));
    assert(fsb_l(l) < 0x1000);
    assert((fsb_l(l) as u32) as int == fsb_l(l));
    lemma_br(q + 1, bail_pc());
    lemma_br(q + 4, bail_pc());
    lemma_br(q + 7, bail_pc());
    assert forall|j: int| 0 <= j < 10 implies fs[q + j] == #[trigger] fh[j] && is[q + j] == head[j] by {
        super::btrun::lemma_at(is, q, head, j);
    }
    assert(lok(is, fs, sh, q + 0)) by {
        assert(fs[q + 1] == fh[1]);
    }
    assert(lok(is, fs, sh, q + 1)) by {
        assert(fs[q + 2] == fh[2]);
    }
    assert(lok(is, fs, sh, q + 2)) by {
        assert(fs[q + 3] == fh[3]);
    }
    assert(lok(is, fs, sh, q + 3)) by {
        assert(fs[q + 4] == fh[4]);
    }
    assert(lok(is, fs, sh, q + 4)) by {
        assert(fs[q + 5] == fh[5]);
    }
    assert(lok(is, fs, sh, q + 5)) by {
        assert(fs[q + 6] == fh[6]);
    }
    assert(lok(is, fs, sh, q + 6)) by {
        assert(fs[q + 7] == fh[7]);
    }
    assert(lok(is, fs, sh, q + 7)) by {
        assert(fs[q + 8] == fh[8]);
    }
    assert(lok(is, fs, sh, q + 8)) by {
        assert(fs[q + 9] == fh[9]);
    }
    assert forall|x: int| q <= x < q + 9 implies #[trigger] lok(is, fs, sh, x) by {
        assert(lok(is, fs, sh, q + (x - q)));
    }
}

/// [`lemma_vres_head_cert`]'s words 9 to 17: the length's compares and
/// the branches back and on.
#[verifier::spinoff_prover]
proof fn lemma_vres_head_hi(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, ms: int, next: int, back: int)
    requires
        lctx(is, fs, sh, l),
        8 <= q,
        q + 18 < is.len(),
        0 <= ms < 0x100,
        0 <= next < is.len(),
        0 <= back < is.len(),
        fs[next] == hd(),
        fs[back] == hd(),
        fs[q + 18] == bd(),
        at_code(is, q, vres_head(q, l, ms, next, back)),
        at_f(fs, q, vres_head_f()),
    ensures
        forall|x: int| q + 9 <= x < q + 18 ==> #[trigger] lok(is, fs, sh, x),
{
    let head = vres_head(q, l, ms, next, back);
    let fh = vres_head_f();
    lemma_br(q + 10, back);
    lemma_br(q + 13, back);
    lemma_br(q + 15, back);
    lemma_br(q + 17, next);
    assert forall|j: int| 9 <= j < 18 implies fs[q + j] == #[trigger] fh[j] && is[q + j] == head[j] by {
        super::btrun::lemma_at(is, q, head, j);
    }
    assert(lok(is, fs, sh, q + 9)) by {
        assert(fs[q + 10] == fh[10]);
    }
    assert(lok(is, fs, sh, q + 10)) by {
        assert(fs[q + 11] == fh[11]);
    }
    assert(lok(is, fs, sh, q + 11)) by {
        assert(fs[q + 12] == fh[12]);
    }
    assert(lok(is, fs, sh, q + 12)) by {
        assert(fs[q + 13] == fh[13]);
    }
    assert(lok(is, fs, sh, q + 13)) by {
        assert(fs[q + 14] == fh[14]);
    }
    assert(lok(is, fs, sh, q + 14)) by {
        assert(fs[q + 15] == fh[15]);
    }
    assert(lok(is, fs, sh, q + 15)) by {
        assert(fs[q + 16] == fh[16]);
    }
    assert(lok(is, fs, sh, q + 16)) by {
        assert(fs[q + 17] == fh[17]);
    }
    assert(lok(is, fs, sh, q + 17));
    assert forall|x: int| q + 9 <= x < q + 18 implies #[trigger] lok(is, fs, sh, x) by {
        assert(lok(is, fs, sh, q + (x - q)));
    }
}


// ---- The flags rule ----

/// [`vs_head`] at `q` keeps the flags rule: each `b.cond` follows its
/// compare, and it branches within itself (to an `add`, an `str` or the
/// short exit's charge `t`, a [`lab`]).
proof fn lemma_vs_head_flags(is: Seq<Insn>, q: int, min: u32, max: u32, t: int)
    requires
        super::btemit::flags::bx(is),
        at_code(is, q, vs_head(q, min, max, t)),
        lab(is, t),
        0 <= q,
    ensures
        aflags_in(is, q, q + 19),
        lab(is, q),
{
    let ts = vs_head(q, min, max, t);
    super::emit::flags::lemma_at(is, q, ts, q);
    super::emit::flags::lemma_at(is, q, ts, q + 8);
    super::emit::flags::lemma_at(is, q, ts, q + 11);
    super::emit::flags::lemma_at(is, q, ts, q + 12);
    assert forall|x: int| q <= x < q + 19 implies #[trigger] aflag_at(is, x) by {
        super::emit::flags::lemma_at(is, q, ts, x);
        lemma_br(x, q + 8);
        lemma_br(x, q + 11);
        lemma_br(x, q + 12);
        lemma_br(x, t);
    }
}

/// [`vs_mid`] at `p` keeps the flags rule, `next` a [`lab`].
proof fn lemma_vs_mid_flags(is: Seq<Insn>, p: int, next: int)
    requires
        super::btemit::flags::bx(is),
        at_code(is, p, vs_mid(p, next)),
        lab(is, next),
        0 <= p,
    ensures
        aflags_in(is, p, p + 9),
{
    let ts = vs_mid(p, next);
    assert forall|x: int| p <= x < p + 9 implies #[trigger] aflag_at(is, x) by {
        super::emit::flags::lemma_at(is, p, ts, x);
        lemma_br(x, bail_pc());
        lemma_br(x, next);
    }
}

/// [`vs_tail`] at `t` keeps the flags rule, `next` and `no` [`lab`]s;
/// its second word, the short exit, is one.
proof fn lemma_vs_tail_flags(is: Seq<Insn>, t: int, next: int, no: int)
    requires
        super::btemit::flags::bx(is),
        at_code(is, t, vs_tail(t, next, no)),
        lab(is, next),
        lab(is, no),
        0 <= t,
    ensures
        aflags_in(is, t, t + 4),
        lab(is, t + 1),
{
    let ts = vs_tail(t, next, no);
    super::emit::flags::lemma_at(is, t, ts, t + 1);
    assert forall|x: int| t <= x < t + 4 implies #[trigger] aflag_at(is, x) by {
        super::emit::flags::lemma_at(is, t, ts, x);
        lemma_br(x, bail_pc());
        lemma_br(x, next);
        lemma_br(x, no);
    }
}

/// [`vstart_insns`] at `q` keeps the flags rule, `next` and `no`
/// [`lab`]s.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_vstart_flags(
    is: Seq<Insn>,
    l: BtLay,
    q: int,
    ms: int,
    rs_: int,
    min: u32,
    max: u32,
    no: int,
    next: int,
)
    requires
        super::btemit::flags::bx(is),
        1 <= nv(l),
        at_code(is, q, vstart_insns(q, l, ms, rs_, min, max, no, next)),
        lab(is, next),
        lab(is, no),
        0 <= q,
    ensures
        aflags_in(is, q, q + vstart_len(l)),
        lab(is, q),
{
    reveal(vstart_insns);
    let pl = push_len(l);
    super::btrun::lemma_snap_len(0, nv(l));
    let p = q + 19 + pl;
    let t = p + 9 + pl;
    let a = vs_head(q, min, max, t + 1);
    let b = push_insns(q + 19, ms, l);
    let c = vs_mid(p, next);
    let d = push_insns(p + 9, rs_, l);
    let e = vs_tail(t, next, no);
    assert(vstart_insns(q, l, ms, rs_, min, max, no, next) == a + b + c + d + e);
    lemma_at_code_split(is, q, a + b + c + d, e);
    lemma_at_code_split(is, q, a + b + c, d);
    lemma_at_code_split(is, q, a + b, c);
    lemma_at_code_split(is, q, a, b);
    lemma_vs_tail_flags(is, t, next, no);
    lemma_vs_head_flags(is, q, min, max, t + 1);
    super::btemit::flags::lemma_push(is, q + 19, ms, l);
    lemma_vs_mid_flags(is, p, next);
    super::btemit::flags::lemma_push(is, p + 9, rs_, l);
    super::emit::flags::lemma_in_cat(is, q, q + 19, p);
    super::emit::flags::lemma_in_cat(is, q, p, p + 9);
    super::emit::flags::lemma_in_cat(is, q, p + 9, t);
    super::emit::flags::lemma_in_cat(is, q, t, t + 4);
}

/// [`vend_insns`] at `q` keeps the flags rule, `ok` and `back` [`lab`]s.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_vend_flags(is: Seq<Insn>, l: BtLay, q: int, ms: int, ok: int, back: int)
    requires
        super::btemit::flags::bx(is),
        at_code(is, q, vend_insns(q, l, ms, ok, back)),
        lab(is, ok),
        lab(is, back),
        0 <= q,
    ensures
        aflags_in(is, q, q + vend_len()),
        lab(is, q),
{
    reveal(vend_insns);
    let head = seq![
        Insn::LdrBlk { t: 14, k: B_ZERO },
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 3, Cond::Lo, bail_pc()),
        Insn::Mov { d: 6, s: 16 },
        Insn::SubImm { d: 14, n: 14, imm: 1 },
        Insn::FrLdr { t: 9, k: 0 },
        Insn::CmpImm { n: 9, imm: l.l0 as u32 },
        bc(q + 8, Cond::Lo, q + 1),
        Insn::CmpImm { n: 9, imm: ms as u32 },
        bc(q + 10, Cond::Ne, bail_pc()),
        Insn::FrLdr { t: 11, k: 1 },
        Insn::CmpReg { n: 2, m: 11 },
        bc(q + 13, Cond::Ne, q + 15),
        b_to(q + 14, ok),
        Insn::SubsW8 { imm: 1 },
    ];
    let hp = head + vend_peel(q + 16, l);
    let rl = repush_loop(q + 22, l, back);
    assert(head == vend_head(q, l, ms, ok));
    assert(vend_insns(q, l, ms, ok, back) == hp + rl);
    lemma_at_code_split(is, q, hp, rl);
    super::emit::flags::lemma_at(is, q, hp, q);
    super::emit::flags::lemma_at(is, q, hp, q + 1);
    super::emit::flags::lemma_at(is, q, hp, q + 15);
    assert forall|x: int| q <= x < q + 22 implies #[trigger] aflag_at(is, x) by {
        super::emit::flags::lemma_at(is, q, hp, x);
        lemma_br(x, q + 1);
        lemma_br(x, q + 15);
        lemma_br(x, bail_pc());
        lemma_br(x, ok);
    }
    super::btemit::flags::lemma_rloop(is, l, q + 22, back);
    super::emit::flags::lemma_in_cat(is, q, q + 22, q + 32);
}

/// [`vres_insns`] at `q` keeps the flags rule, `next` and `back` [`lab`]s.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_vres_flags(is: Seq<Insn>, l: BtLay, q: int, ms: int, rs_: int, next: int, back: int)
    requires
        super::btemit::flags::bx(is),
        1 <= nv(l),
        at_code(is, q, vres_insns(q, l, ms, rs_, next, back)),
        lab(is, next),
        lab(is, back),
        0 <= q,
    ensures
        aflags_in(is, q, q + vres_len(l)),
        lab(is, q),
{
    reveal(vres_insns);
    let pl = push_len(l);
    super::btrun::lemma_snap_len(0, nv(l));
    let head = seq![
        Insn::SubsW8 { imm: 1 },
        bc(q + 1, Cond::Lo, bail_pc()),
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 4, Cond::Lo, bail_pc()),
        Insn::FrLdr { t: 9, k: 0 },
        Insn::CmpImm { n: 9, imm: ms as u32 },
        bc(q + 7, Cond::Ne, bail_pc()),
        Insn::FrLdr { t: 11, k: 1 },
        Insn::CmpX2X1,
        bc(q + 10, Cond::Hs, back),
        Insn::AddX2,
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 13, Cond::Hi, back),
        Insn::CmpReg { n: 2, m: 11 },
        bc(q + 15, Cond::Hi, back),
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 17, Cond::Hs, next),
    ];
    let ps = push_insns(q + 18, rs_, l);
    let tl = seq![b_to(q + 18 + pl, next)];
    assert(vres_insns(q, l, ms, rs_, next, back) == head + ps + tl);
    lemma_at_code_split(is, q, head + ps, tl);
    lemma_at_code_split(is, q, head, ps);
    super::emit::flags::lemma_at(is, q, head, q);
    assert forall|x: int| q <= x < q + 18 implies #[trigger] aflag_at(is, x) by {
        super::emit::flags::lemma_at(is, q, head, x);
        lemma_br(x, bail_pc());
        lemma_br(x, back);
        lemma_br(x, next);
    }
    super::btemit::flags::lemma_push(is, q + 18, rs_, l);
    super::emit::flags::lemma_at(is, q + 18 + pl, tl, q + 18 + pl);
    lemma_br(q + 18 + pl, next);
    assert(aflag_at(is, q + 18 + pl));
    super::emit::flags::lemma_in_cat(is, q, q + 18, q + 18 + pl);
    super::emit::flags::lemma_in_cat(is, q, q + 18 + pl, q + 19 + pl);
}

// ---- JS7: what a pattern puts in the words ----

/// The body of a lookaround's or an atomic group's start or end is
/// `btlowered::lowered`: `btlowered::lemma_tmpl`'s arm for these four
/// instructions, on a prover of its own (BT-vlb, #1927: with
/// `btnapl::own_n`'s vlb disjunct inline, `lemma_tmpl` ran out of rlimit
/// on arm64).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_look_body_lowered(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        super::btsim::inst_ok(p, l, k),
        1 <= l.ncl <= 256,
        nsites(l) <= 1023,
        p.insts@[k] is LookStart || p.insts@[k] is LookEnd || p.insts@[k] is AtomicStart
            || p.insts@[k] is AtomicEnd,
    ensures
        super::btlowered::lowered(super::btsim::body_insns(p, l, k, q), super::btlowered::cx(l)),
{
    reveal(super::btsim::inst_ok);
    if (p.insts@[k] is LookStart || p.insts@[k] is LookEnd) && super::btsim::look1_part(p, k) {
        super::btlowered::lemma_look1(p, l, k, q);
    } else if super::btnapl::own_n(p, l, k) {
        super::btnapl::lemma_end_lowered(p, l, k, q);
    } else {
        super::btlowered::lemma_group(p, l, k, q);
    }
}

/// [`vstart_insns`] is `btlowered::lowered`: its only compares with an
/// immediate are none, its pushes' `movz` write the sites `ms` and `rs_`;
/// the lengths are `sub` immediates, which JS7 does not restrict.
pub(crate) proof fn lemma_vstart_lowered(q: int, l: BtLay, ms: int, rs_: int, min: u32, max: u32, no: int, next: int)
    requires
        0 <= ms < nsites(l),
        0 <= rs_ < nsites(l),
        nsites(l) <= 1023,
    ensures
        super::btlowered::lowered(vstart_insns(q, l, ms, rs_, min, max, no, next), super::btlowered::cx(l)),
{
    reveal(vstart_insns);
    let c = super::btlowered::cx(l);
    let pl = push_len(l);
    let p = q + 19 + pl;
    let t = p + 9 + pl;
    let a = vs_head(q, min, max, t + 1);
    let b = push_insns(q + 19, ms, l);
    let cc = vs_mid(p, next);
    let d = push_insns(p + 9, rs_, l);
    let e = vs_tail(t, next, no);
    assert(super::btlowered::lowered(a, c));
    super::btlowered::lemma_push(q + 19, ms, l);
    assert(super::btlowered::lowered(cc, c));
    super::btlowered::lemma_push(p + 9, rs_, l);
    assert(super::btlowered::lowered(e, c));
    super::btlowered::lemma_cat(a, b, c);
    super::btlowered::lemma_cat(a + b, cc, c);
    super::btlowered::lemma_cat(a + b + cc, d, c);
    super::btlowered::lemma_cat(a + b + cc + d, e, c);
}

/// [`vend_insns`] is `btlowered::lowered`: its compares are with site
/// ids (`l0` and `ms`, below the site count).
pub(crate) proof fn lemma_vend_lowered(q: int, l: BtLay, ms: int, ok: int, back: int)
    requires
        0 <= ms < nsites(l),
        0 <= l.l0 < nsites(l),
        nsites(l) <= 1023,
    ensures
        super::btlowered::lowered(vend_insns(q, l, ms, ok, back), super::btlowered::cx(l)),
{
    reveal(vend_insns);
}

/// [`vres_insns`] is `btlowered::lowered`: its compare is with the site
/// id `ms`, its push's `movz` writes `rs_`.
pub(crate) proof fn lemma_vres_lowered(q: int, l: BtLay, ms: int, rs_: int, next: int, back: int)
    requires
        0 <= ms < nsites(l),
        0 <= rs_ < nsites(l),
        nsites(l) <= 1023,
    ensures
        super::btlowered::lowered(vres_insns(q, l, ms, rs_, next, back), super::btlowered::cx(l)),
{
    reveal(vres_insns);
    let c = super::btlowered::cx(l);
    let pl = push_len(l);
    let head = seq![
        Insn::SubsW8 { imm: 1 },
        bc(q + 1, Cond::Lo, bail_pc()),
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 4, Cond::Lo, bail_pc()),
        Insn::FrLdr { t: 9, k: 0 },
        Insn::CmpImm { n: 9, imm: ms as u32 },
        bc(q + 7, Cond::Ne, bail_pc()),
        Insn::FrLdr { t: 11, k: 1 },
        Insn::CmpX2X1,
        bc(q + 10, Cond::Hs, back),
        Insn::AddX2,
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 13, Cond::Hi, back),
        Insn::CmpReg { n: 2, m: 11 },
        bc(q + 15, Cond::Hi, back),
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 17, Cond::Hs, next),
    ];
    let ps = push_insns(q + 18, rs_, l);
    let tl = seq![b_to(q + 18 + pl, next)];
    assert(vres_insns(q, l, ms, rs_, next, back) == head + ps + tl);
    assert(super::btlowered::lowered(head, c));
    super::btlowered::lemma_push(q + 18, rs_, l);
    assert(super::btlowered::lowered(tl, c));
    super::btlowered::lemma_cat(head, ps, c);
    super::btlowered::lemma_cat(head + ps, tl, c);
}


// ---- The dispatch (through `btnapl`'s, whose `own_n` and `napl_at` name these) ----

/// The lookbehind at `pc` is one this module's templates run
/// (`spec_vlb::look_v_at`): `btnapl::napl_at`'s second disjunct, so that
/// its mark is a frame `btnative::frame_enc` admits and its `LookStart`'s
/// template is `btnapl::end_insns`' (this module's).
pub(crate) open spec fn vlb_at(p: Program<u8>, pc: int) -> bool {
    crate::vm::spec_vlb::look_v_at(super::btsim::nonutf(p), pc)
}

/// [`vlb_at`] outside UTF mode is `spec_vlb::look_v_at`; it does not read the
/// mode, so that a program's code is its `btsim::nonutf` one's
/// (`btsim::lemma_tmpl_nonutf`). [`v_ok`] does not read the mode either
/// ([`lemma_v_ok_nonutf`]): in UTF mode it asks the bail class's guard,
/// and `vm::bt::utf_looks` admits a UTF one only in a program with no
/// verb of any kind and no recursion (BT-vlb-u part e, #2005).
pub(crate) proof fn lemma_vlb_at(p: Program<u8>, pc: int)
    ensures
        vlb_at(p, pc) && !p.utf ==> crate::vm::spec_vlb::look_v_at(p, pc),
        vlb_at(super::btsim::nonutf(p), pc) == vlb_at(p, pc),
        vlb_at(p, pc) ==> 0 <= pc < p.insts@.len() && p.insts@[pc] is LookStart,
{
    assert(super::btsim::nonutf(super::btsim::nonutf(p)) == super::btsim::nonutf(p));
    if !p.utf {
        assert(super::btsim::nonutf(p) == p);
    }
}

/// The instruction at `k` has this module's template: a [`vlb_at`]
/// `LookStart`, or the `LookEnd` whose data word names one
/// (`btnapl::own_n`'s second disjunct).
pub(crate) open spec fn own_v(p: Program<u8>, l: BtLay, k: int) -> bool {
    match p.insts@[k] {
        Inst::LookStart { .. } => vlb_at(p, k),
        Inst::LookEnd => !(k >= 2 && crate::vm::spec::look1_at(p, k - 2)) && 0 <= l.dw[k] < k && vlb_at(p, l.dw[k])
            && p.insts@[l.dw[k]]->LookStart_end as int == k,
        _ => false,
    }
}

/// Where a variable-length lookbehind's body too short goes: past its
/// `LookEnd` for a negative one, the backtrack routine for a positive one.
pub(crate) open spec fn vno(p: Program<u8>, l: BtLay, k: int) -> int {
    match p.insts@[k] {
        Inst::LookStart { look, end, .. } => if look.negated {
            l.heads[end as int + 1]
        } else {
            l.back
        },
        _ => l.back,
    }
}

/// Where a `LookEnd` at `k` goes on with its lookbehind's body ended where
/// it started: past it for a positive one, the backtrack routine for a
/// negative one.
pub(crate) open spec fn vok(p: Program<u8>, l: BtLay, k: int) -> int {
    match p.insts@[l.dw[k]] {
        Inst::LookStart { look, .. } => if look.negated {
            l.back
        } else {
            l.heads[k + 1]
        },
        _ => l.back,
    }
}

/// The body template of the instruction at `k` ([`own_v`]) at `q`.
pub(crate) open spec fn vbody_insns(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    match p.insts@[k] {
        Inst::LookStart { look, end, .. } => match look.kind {
            // BT-vlb-u: with the bail class, behind its guard.
            LookKind::Behind { min, max } => if l.bail {
                super::btvlbu::vstartu_insns(q, l, l.site[k], l.site[end as int], min, max, vno(p, l, k), l.heads[k + 1])
            } else {
                vstart_insns(q, l, l.site[k], l.site[end as int], min, max, vno(p, l, k), l.heads[k + 1])
            },
            _ => seq![],
        },
        _ => vend_insns(q, l, l.site[l.dw[k]], vok(p, l, k), l.back),
    }
}

/// [`vbody_insns`]' words.
pub(crate) open spec fn vbody_len(p: Program<u8>, l: BtLay, k: int) -> int {
    match p.insts@[k] {
        Inst::LookStart { look, .. } => if l.bail {
            super::btvlbu::vstartu_len(l, look.kind->Behind_max)
        } else {
            vstart_len(l)
        },
        _ => vend_len(),
    }
}

pub(crate) proof fn lemma_vbody_len(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        own_v(p, l, k),
        0 <= nv(l),
        1 <= l.ncl,
    ensures
        vbody_insns(p, l, k, q).len() == vbody_len(p, l, k),
{
    if let Inst::LookStart { look, end, .. } = p.insts@[k] {
        if let LookKind::Behind { min, max } = look.kind {
            lemma_vstart_len(q, l, l.site[k], l.site[end as int], min, max, vno(p, l, k), l.heads[k + 1]);
            super::btvlbu::lemma_vstartu_len(q, l, l.site[k], l.site[end as int], min, max, vno(p, l, k), l.heads[k + 1]);
        }
    } else {
        lemma_vend_len(q, l, l.site[l.dw[k]], vok(p, l, k), l.back);
    }
}

/// The retry's resume template at `q` of the retry site at the `LookEnd`
/// `k` ([`own_v`]): `btnapl::lres_insns`' arm.
pub(crate) open spec fn vres_at(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    vres_insns(q, l, l.site[l.dw[k]], l.site[k], l.heads[l.dw[k] + 1], l.back)
}

/// `spec::rv_verbs`: `spec::vm_run_cs` and `spec::vm_back_cs` step a
/// variable-length lookbehind and its retry only in such a program (a
/// [`vlb_prog`](crate::vm::spec_vlb::vlb_prog) one has no verb). Opaque,
/// so that the proofs that unfold [`v_ok`] do not carry its quantifier.
#[verifier::opaque]
pub(crate) open spec fn v_verbs(p: Program<u8>) -> bool {
    crate::vm::spec::rv_verbs(p)
}

/// With the bail class (BT-vlb-u), a `LookStart`'s length bounds for its
/// guard (`btvlbu::vguard_insns`): at most `btlookn::LOOKN_MAX`, and at
/// most 0x800 words, of `ncl` classes (the layout's `ncl`, so that two
/// layouts with the same one agree, `btvalidate::lemma_inst_ok_places`).
/// Opaque, so that the proofs that unfold `btsim::inst_ok` do not carry
/// the guard's length (headroom); [`v_ok`] states `max`'s bound beside
/// it (`btvalidate::group_len_x` reads it at a `btnapl::start_ok`).
#[verifier::opaque]
pub(crate) open spec fn vguard_ok(ncl: int, max: u32) -> bool {
    max <= super::btlookn::LOOKN_MAX && super::btvlbu::vguard_len(max as int, ncl) <= 0x800
}

/// What the instruction at `k` with this module's template needs
/// (`btsim::inst_ok`'s arm through `btnapl::start_ok`/`end_ok`): something
/// after it and after its `LookEnd`, the mark sites' bounds; a
/// `LookStart` its mark site (at or above `l0`), its lengths 12-bit
/// immediates (with the bail class, BT-vlb-u, [`vguard_ok`]), its
/// `LookEnd` the retry site (below `m0`) whose data word names it; a
/// `LookEnd` its retry site and its `LookStart`'s mark site; the
/// program's verbs ones the state model's steps of the lookbehind and its
/// retry are gated on ([`v_verbs`]).
pub(crate) open spec fn v_ok(p: Program<u8>, l: BtLay, k: int) -> bool {
    let n = p.insts@.len() as int;
    &&& k + 1 < n
    &&& v_verbs(p)
    // No closed marker (BT-napl's flag off), so that the `LookEnd`'s scan
    // by site is `spec::top_mark`'s.
    &&& !l.napl
    &&& 0 <= l.m0 <= l.l0 < nsites(l)
    &&& nsites(l) <= 255
    &&& match p.insts@[k] {
        Inst::LookStart { look, end, .. } => {
            &&& (end as int) + 1 < n
            &&& l.l0 <= l.site[k] < nsites(l)
            &&& 0 <= l.site[end as int] < l.m0
            &&& l.sitek[l.site[end as int]] == end as int
            &&& l.dw[end as int] == k
            // BT-vlb-u: with the bail class (a UTF program's code), the
            // guard's (`btvlbu::vguard_insns`) unrolled unit tests.
            &&& look.kind matches LookKind::Behind { max, .. } && max < 0x1000 && (l.bail ==> max <= super::btlookn::LOOKN_MAX
                && vguard_ok(l.ncl, max))
            // Its `LookEnd` has this module's template, so that the retry
            // frame's resume is [`vres_insns`].
            &&& own_v(p, l, end as int)
        },
        Inst::LookEnd => {
            &&& 0 <= l.dw[k] < n
            &&& 0 <= l.site[k] < l.m0
            &&& l.sitek[l.site[k]] == k
            &&& l.l0 <= l.site[l.dw[k]] < nsites(l)
            &&& l.sitek[l.site[l.dw[k]]] == l.dw[k]
        },
        _ => false,
    }
}

// ---- Computed ----

/// `spec_vlb::look_v_at`, computed.
pub(crate) fn look_v_x<U>(p: &Program<U>, pc: usize) -> (r: bool)
    ensures
        r == crate::vm::spec_vlb::look_v_at(*p, pc as int),
{
    let n = p.insts.len();
    if pc >= n {
        return false;
    }
    match p.insts[pc] {
        Inst::LookStart { look, end, cond_no } => cond_no.is_none() && look.atomic && pc < end as usize && (end as usize)
            < n && matches!(p.insts[end as usize], Inst::LookEnd) && match look.kind {
            LookKind::Behind { min, max } => min < max && (!p.utf || max <= crate::linear::native::btlookn::LOOKN_MAX),
            _ => false,
        },
        _ => false,
    }
}

/// `spec_vlb::vlb_hid` (opaque), computed: [`look_v_x`], for
/// `vm::bt::bt_scan`'s branch, so that the scan's loop does not unfold
/// `look_v_at`.
pub(crate) fn vlb_hid_x<U>(p: &Program<U>, pc: usize) -> (r: bool)
    ensures
        r == crate::vm::spec_vlb::vlb_hid(*p, pc as int),
{
    let r = look_v_x(p, pc);
    proof {
        reveal(crate::vm::spec_vlb::vlb_hid);
    }
    r
}

/// Whether `p` has a `spec_vlb::vlb_hid` lookbehind; false only when it
/// has none (`vm::bt::bt_scan`, past its loop).
pub(crate) fn any_vlb_x<U>(p: &Program<U>) -> (r: bool)
    ensures
        !r ==> forall|k: int| 0 <= k < p.insts@.len() ==> !#[trigger] crate::vm::spec_vlb::vlb_hid(*p, k),
{
    let n = p.insts.len();
    let mut k = 0;
    while k < n
        invariant
            n == p.insts@.len(),
            k <= n,
            forall|j: int| 0 <= j < k ==> !#[trigger] crate::vm::spec_vlb::vlb_hid(*p, j),
        decreases n - k,
    {
        if vlb_hid_x(p, k) {
            return true;
        }
        k += 1;
    }
    false
}

/// [`vlb_at`], computed: [`look_v_x`] but for the mode.
pub(crate) fn vlb_at_x(p: &Program<u8>, pc: usize) -> (r: bool)
    ensures
        r == vlb_at(*p, pc as int),
{
    let n = p.insts.len();
    if pc >= n {
        return false;
    }
    match p.insts[pc] {
        Inst::LookStart { look, end, cond_no } => cond_no.is_none() && look.atomic && pc < end as usize && (end as usize)
            < n && matches!(p.insts[end as usize], Inst::LookEnd) && match look.kind {
            LookKind::Behind { min, max } => min < max,
            _ => false,
        },
        _ => false,
    }
}

/// [`own_v`], computed.
pub(crate) fn own_v_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
    ensures
        r == own_v(*p, l.lay(), k as int),
{
    let ghost lay = l.lay();
    match p.insts[k] {
        Inst::LookStart { .. } => vlb_at_x(p, k),
        Inst::LookEnd => {
            let j = l.dw[k] as usize;
            assert(lay.dw[k as int] == j as int);
            !(k >= 2 && super::btenc::look1_x(p, k - 2)) && j < k && vlb_at_x(p, j) && match p.insts[j] {
                Inst::LookStart { end, .. } => end as usize == k,
                _ => false,
            }
        },
        _ => false,
    }
}

/// [`v_ok`], computed.
pub(crate) fn v_ok_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
    ensures
        r == v_ok(*p, l.lay(), k as int),
{
    proof {
        reveal(vguard_ok);
    }
    let ghost lay = l.lay();
    let n = p.insts.len();
    let ns = l.sitek.len();
    if k + 1 >= n || l.napl || l.m0 > l.l0 || l.l0 as usize >= ns || ns > 255 {
        return false;
    }
    let vb = super::btnapl::napl_verbs_x(p);
    proof {
        reveal(v_verbs);
    }
    if !vb {
        return false;
    }
    match p.insts[k] {
        Inst::LookStart { look, end, .. } => {
            let e = end as usize;
            if e >= n - 1 {
                return false;
            }
            let s = l.site[k];
            let rs = l.site[e];
            assert(lay.site[k as int] == if s == u32::MAX { -1int } else { s as int });
            assert(lay.site[e as int] == if rs == u32::MAX { -1int } else { rs as int });
            assert(lay.dw[e as int] == l.dw@[e as int] as int);
            if s == u32::MAX || s < l.l0 || s as usize >= ns || rs == u32::MAX || rs >= l.m0 {
                return false;
            }
            assert(lay.sitek[rs as int] == l.sitek@[rs as int] as int);
            l.sitek[rs as usize] == e && l.dw[e] as usize == k && match look.kind {
                LookKind::Behind { max, .. } => max < 0x1000 && (!l.bail || (max <= super::btlookn::LOOKN_MAX
                    && super::btvlbu::vguard_len_x(max, l.ncl) <= 0x800)),
                _ => false,
            } && own_v_x(p, l, e)
        },
        Inst::LookEnd => {
            let s = l.site[k];
            assert(lay.site[k as int] == if s == u32::MAX { -1int } else { s as int });
            if s == u32::MAX || s >= l.m0 {
                return false;
            }
            assert(lay.sitek[s as int] == l.sitek@[s as int] as int);
            if l.sitek[s as usize] != k {
                return false;
            }
            let j = l.dw[k] as usize;
            assert(lay.dw[k as int] == j as int);
            if j >= n {
                return false;
            }
            let sj = l.site[j];
            assert(lay.site[j as int] == if sj == u32::MAX { -1int } else { sj as int });
            if sj == u32::MAX || sj < l.l0 || sj as usize >= ns {
                return false;
            }
            assert(lay.sitek[sj as int] == l.sitek@[sj as int] as int);
            l.sitek[sj as usize] == j
        },
        _ => false,
    }
}

/// [`vbody_len`], computed.
pub(crate) fn vbody_len_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        own_v(*p, l.lay(), k as int),
        v_ok(*p, l.lay(), k as int),
    ensures
        r as int == vbody_len(*p, l.lay(), k as int),
        r <= 0x1000,
{
    match p.insts[k] {
        Inst::LookStart { look, .. } => {
            let v = 32 + 2 * (11 + 2 * (nv_x(l) as usize));
            if l.bail {
                // BT-vlb-u: the guard, at most 0x800 words (`v_ok`).
                let max = match look.kind {
                    LookKind::Behind { max, .. } => max,
                    _ => 0,
                };
                assert(l.lay().ncl == l.ncl as int);
                proof {
                    reveal(vguard_ok);
                }
                super::btvlbu::vguard_len_x(max, l.ncl) + v
            } else {
                v
            }
        },
        _ => 32,
    }
}

/// Appends [`vbody_insns`] for the instruction at `k` ([`own_v`]) at `q`
/// to `out`.
pub(crate) fn vbody_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        own_v(*p, l.lay(), k as int),
        v_ok(*p, l.lay(), k as int),
        q < 0x0800_0008,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + vbody_insns(*p, l.lay(), k as int, q as int),
{
    let ghost lay = l.lay();
    assert(l.heads@.len() == p.insts@.len());
    match p.insts[k] {
        Inst::LookStart { look, end, .. } => {
            let e = end as usize;
            let no = if look.negated {
                assert(lay.heads[e + 1] == l.heads@[e as int + 1] as int);
                l.heads[e + 1]
            } else {
                l.back
            };
            assert(lay.heads[k + 1] == l.heads@[k as int + 1] as int);
            assert(lay.site[k as int] == if l.site@[k as int] == u32::MAX { -1int } else { l.site@[k as int] as int });
            assert(lay.site[e as int] == if l.site@[e as int] == u32::MAX { -1int } else { l.site@[e as int] as int });
            if let LookKind::Behind { min, max } = look.kind {
                if l.bail {
                    // BT-vlb-u: behind its guard.
                    assert(lay.ncl == l.ncl as int);
                    proof {
                        reveal(vguard_ok);
                    }
                    super::btvlbu::vstartu_b(out, q, l, l.site[k], l.site[e], min, max, no, l.heads[k + 1]);
                } else {
                    vstart_b(out, q, l, l.site[k], l.site[e], min, max, no, l.heads[k + 1]);
                }
            }
        },
        _ => {
            let j = l.dw[k] as usize;
            assert(lay.dw[k as int] == j as int);
            assert(lay.site[j as int] == if l.site@[j as int] == u32::MAX { -1int } else { l.site@[j as int] as int });
            let ok = match p.insts[j] {
                Inst::LookStart { look, .. } => if look.negated {
                    l.back
                } else {
                    assert(lay.heads[k + 1] == l.heads@[k as int + 1] as int);
                    l.heads[k + 1]
                },
                _ => l.back,
            };
            vend_b(out, q, l, l.site[j], ok, l.back);
        },
    }
}

/// Appends [`vres_at`] for the retry site at the `LookEnd` `k` at `q` to
/// `out`.
pub(crate) fn vres_at_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is LookEnd,
        own_v(*p, l.lay(), k as int),
        v_ok(*p, l.lay(), k as int),
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + vres_at(*p, l.lay(), k as int, q as int),
{
    let _ = p.insts.len();
    let ghost lay = l.lay();
    let j = l.dw[k] as usize;
    assert(lay.dw[k as int] == j as int);
    assert(lay.site[j as int] == if l.site@[j as int] == u32::MAX { -1int } else { l.site@[j as int] as int });
    assert(lay.site[k as int] == if l.site@[k as int] == u32::MAX { -1int } else { l.site@[k as int] as int });
    assert(lay.heads[j + 1] == l.heads@[j as int + 1] as int);
    vres_b(out, q, l, l.site[j], l.site[k], l.heads[j + 1], l.back);
}

/// Gives each variable-length lookbehind's `LookEnd` (its `LookStart`
/// [`look_v_x`]) a site of its own, the retry site, after the ordinary
/// ones (`btvalidate::layout_base`, before the calls' and the marks'), as
/// `btnapl::closed_site` gives the closed site; `false` past 255 sites.
pub(crate) fn retry_sites(p: &Program<u8>, site: &mut Vec<u32>, sitek: &mut Vec<usize>) -> (r: bool)
    requires
        old(site)@.len() == p.insts@.len(),
        p.insts@.len() <= 4096,
        old(sitek)@.len() <= 1023,
        forall|k: int| 0 <= k < p.insts@.len() ==> #[trigger] old(site)@[k] == u32::MAX || old(site)@[k] < 1023,
        super::btvalidate::sites_agree(old(site)@, old(sitek)@, p.insts@.len() as int),
        super::btvalidate::marks_order(*p, old(sitek)@, old(sitek)@.len() as int, old(sitek)@.len() as int),
        forall|s: int|
            0 <= s < old(sitek)@.len() ==> !(p.insts@[#[trigger] old(sitek)@[s] as int] is Recurse) && !(
            p.insts@[old(sitek)@[s] as int] is GroupEnd),
    ensures
        final(site)@.len() == p.insts@.len(),
        final(sitek)@.len() <= 1023,
        forall|k: int| 0 <= k < p.insts@.len() ==> #[trigger] final(site)@[k] == u32::MAX || final(site)@[k] < 1023,
        super::btvalidate::sites_agree(final(site)@, final(sitek)@, p.insts@.len() as int),
        super::btvalidate::marks_order(*p, final(sitek)@, final(sitek)@.len() as int, final(sitek)@.len() as int),
        forall|s: int|
            0 <= s < final(sitek)@.len() ==> !(p.insts@[#[trigger] final(sitek)@[s] as int] is Recurse) && !(
            p.insts@[final(sitek)@[s] as int] is GroupEnd),
{
    let n = p.insts.len();
    let mut j = 0;
    while j < n
        invariant
            n == p.insts@.len() <= 4096,
            j <= n,
            site@.len() == n,
            sitek@.len() <= 1023,
            forall|q: int| 0 <= q < n ==> #[trigger] site@[q] == u32::MAX || site@[q] < 1023,
            super::btvalidate::sites_agree(site@, sitek@, n as int),
            super::btvalidate::marks_order(*p, sitek@, sitek@.len() as int, sitek@.len() as int),
            forall|s: int|
                0 <= s < sitek@.len() ==> !(p.insts@[#[trigger] sitek@[s] as int] is Recurse) && !(
                p.insts@[sitek@[s] as int] is GroupEnd),
        decreases n - j,
    {
        if look_v_x(p, j) {
            if let Inst::LookStart { end, .. } = p.insts[j] {
                let k = end as usize;
                if site[k] == u32::MAX {
                    if sitek.len() >= 255 {
                        return false;
                    }
                    let s = sitek.len() as u32;
                    let ghost site0 = site@;
                    let ghost sitek0 = sitek@;
                    site.set(k, s);
                    sitek.push(k);
                    proof {
                        assert(p.insts@[k as int] is LookEnd);
                        assert(sitek@ == sitek0.push(k));
                        assert forall|t: int| 0 <= t < sitek@.len() implies (#[trigger] sitek@[t] as int) < n
                            && site@[sitek@[t] as int] == t as u32 by {
                            if t < sitek0.len() {
                                assert(sitek@[t] == sitek0[t]);
                                assert(sitek0[t] as int != k as int);
                            }
                        }
                        assert forall|q: int| 0 <= q < n implies #[trigger] site@[q] == u32::MAX || ((site@[q] as int)
                            < sitek@.len() && sitek@[site@[q] as int] == q as usize) by {
                            if q != k as int {
                                assert(site@[q] == site0[q]);
                            }
                        }
                        assert forall|q: int| 0 <= q < n implies #[trigger] site@[q] == u32::MAX || site@[q] < 1023 by {
                            if q != k as int {
                                assert(site@[q] == site0[q]);
                            }
                        }
                        assert forall|t: int| 0 <= t < sitek@.len() implies ((t >= sitek@.len()) == (
                        p.insts@[#[trigger] sitek@[t] as int] is AtomicStart || p.insts@[sitek@[t] as int] is LookStart))
                            && ((t >= sitek@.len()) == (p.insts@[sitek@[t] as int] is LookStart)) by {
                            if t < sitek0.len() {
                                assert(sitek@[t] == sitek0[t]);
                            }
                        }
                        assert forall|t: int| 0 <= t < sitek@.len() implies !(p.insts@[#[trigger] sitek@[t] as int] is Recurse)
                            && !(p.insts@[sitek@[t] as int] is GroupEnd) by {
                            if t < sitek0.len() {
                                assert(sitek@[t] == sitek0[t]);
                            }
                        }
                    }
                }
            }
        }
        j += 1;
    }
    true
}

/// `spec_vlb::vlb_prog`, computed where it holds: a program with a
/// [`look_v_x`] lookbehind, `witness::wt_prog` (`btnapl::wt_prog_x`), no
/// recursion's instruction, no verb of any kind and no non-atomic
/// lookaround.
pub(crate) fn vlb_prog_x<U>(p: &Program<U>) -> (r: bool)
    ensures
        r ==> crate::vm::spec_vlb::vlb_prog(*p),
{
    let n = p.insts.len();
    let mut any = false;
    let mut k = 0;
    while k < n
        invariant
            n == p.insts@.len(),
            k <= n,
            any ==> exists|j: int| 0 <= j < k && #[trigger] crate::vm::spec_vlb::look_v_at(*p, j),
            forall|j: int|
                0 <= j < k ==> !(#[trigger] p.insts@[j] is Verb) && !(p.insts@[j] is Recurse) && !(p.insts@[j] is GroupEnd)
                    && !crate::vm::spec_napl::look_n_at(*p, j),
        decreases n - k,
    {
        if matches!(p.insts[k], Inst::Verb { .. } | Inst::Recurse { .. } | Inst::GroupEnd { .. })
            || super::btnapl::look_n_x(p, k) {
            return false;
        }
        let v = look_v_x(p, k);
        any = any || v;
        k += 1;
    }
    if !any {
        return false;
    }
    let w = super::btnapl::wt_prog_x(p);
    proof {
        reveal(crate::vm::spec_vlb::vlb_prog);
        if w {
            let j = choose|j: int| 0 <= j < n && #[trigger] crate::vm::spec_vlb::look_v_at(*p, j);
            assert(!crate::vm::spec_vlb::no_vlb(*p));
            assert forall|k: int| 0 <= k < n implies #[trigger] crate::vm::spec::verb_kind(*p, k) is None by {}
            assert forall|k: int| 0 <= k < n implies !#[trigger] crate::vm::spec::accept_at(*p, k) by {}
            assert forall|k: int| 0 <= k < n implies !crate::vm::spec::recurse_inst(#[trigger] p.insts@[k]) by {}
        }
    }
    w
}


// ---- The dispatch's certificate, flags rule and JS7 ----

/// The facts of [`vbody_insns`].
pub(crate) open spec fn vbody_f(p: Program<u8>, l: BtLay, k: int) -> Seq<Facts> {
    match p.insts@[k] {
        // BT-vlb-u: with the bail class, the guard's first.
        Inst::LookStart { look, .. } => if l.bail {
            super::btvlbu::vstartu_f(l, look.kind->Behind_max)
        } else {
            vstart_f(l)
        },
        _ => vend_f(),
    }
}

/// [`vbody_f`]'s length is the template's, and it starts with `bd` at a
/// `LookStart`, `hd` at a `LookEnd`.
pub(crate) proof fn lemma_vbody_f_len(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        own_v(p, l, k),
        1 <= nv(l),
        1 <= l.ncl,
    ensures
        vbody_f(p, l, k).len() == vbody_insns(p, l, k, q).len(),
        vbody_f(p, l, k).len() > 0,
        vbody_f(p, l, k)[0] == (if p.insts@[k] is LookStart {
            bd()
        } else {
            hd()
        }),
{
    lemma_vbody_len(p, l, k, q);
    lemma_vstart_f_len(l);
    if let Inst::LookStart { look, .. } = p.insts@[k] {
        super::btvlbu::lemma_vstartu_f_len(l, look.kind->Behind_max);
    }
}

/// The template at `q` of the instruction at `k` ([`own_v`]) is certified
/// from [`vbody_f`]: `btnapl::lemma_body_end_cert`'s arm for it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_vbody_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int, e: int)
    requires
        lctx(is, fs, sh, l),
        0 <= k < p.insts@.len(),
        own_v(p, l, k),
        v_ok(p, l, k),
        8 <= q,
        at_code(is, q, vbody_insns(p, l, k, q)),
        at_f(fs, q, vbody_f(p, l, k)),
        e == q + vbody_insns(p, l, k, q).len(),
        e <= l.back,
        fs[e] == hd(),
        l.heads[k + 1] == e,
        p.insts@[k] matches Inst::LookStart { end, .. } ==> super::btcert::hd_at(fs, l, end as int + 1),
        B_ZERO < sh.bw,
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_vbody_len(p, l, k, q);
    lemma_vstart_f_len(l);
    assert(fs[l.back] == hd());
    match p.insts@[k] {
        Inst::LookStart { look, end, .. } => {
            if let LookKind::Behind { min, max } = look.kind {
                let no = vno(p, l, k);
                assert(fs[no] == hd());
                if l.bail {
                    super::btvlbu::lemma_vstartu_f_len(l, max);
                    super::btvlbu::lemma_vstartu_cert(is, fs, sh, l, q, l.site[k], l.site[end as int], min, max, no, l.heads[k + 1]);
                } else {
                    lemma_vstart_cert(is, fs, sh, l, q, l.site[k], l.site[end as int], min, max, no, l.heads[k + 1]);
                }
            }
        },
        _ => {
            let ok = vok(p, l, k);
            assert(fs[ok] == hd());
            lemma_vend_cert(is, fs, sh, l, q, l.site[l.dw[k]], ok, l.back);
        },
    }
}

/// The template of the instruction at `k` ([`own_v`]) keeps the flags
/// rule: `btnapl::lemma_end_flags`' arm for it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_vbody_flags(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        super::btemit::flags::bctx(is, l),
        1 <= nv(l),
        1 <= l.ncl <= 256,
        0 <= k < p.insts@.len() == l.heads.len(),
        own_v(p, l, k),
        v_ok(p, l, k),
        at_code(is, q, vbody_insns(p, l, k, q)),
        lab(is, l.heads[k + 1]),
        p.insts@[k] matches Inst::LookStart { end, .. } ==> lab(is, l.heads[end as int + 1]),
        0 <= q,
    ensures
        aflags_in(is, q, q + vbody_insns(p, l, k, q).len()),
        lab(is, q),
{
    lemma_vbody_len(p, l, k, q);
    match p.insts@[k] {
        Inst::LookStart { look, end, .. } => {
            if let LookKind::Behind { min, max } = look.kind {
                if l.bail {
                    super::btvlbu::lemma_vstartu_flags(is, l, q, l.site[k], l.site[end as int], min, max, vno(p, l, k), l.heads[k + 1]);
                } else {
                    lemma_vstart_flags(is, l, q, l.site[k], l.site[end as int], min, max, vno(p, l, k), l.heads[k + 1]);
                }
            }
        },
        _ => {
            lemma_vend_flags(is, l, q, l.site[l.dw[k]], vok(p, l, k), l.back);
        },
    }
}

/// The template of the instruction at `k` ([`own_v`]) is
/// `btlowered::lowered`: `btnapl::lemma_end_lowered`'s arm for it.
pub(crate) proof fn lemma_vbody_lowered(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        own_v(p, l, k),
        v_ok(p, l, k),
        1 <= l.ncl <= 256,
    ensures
        super::btlowered::lowered(vbody_insns(p, l, k, q), super::btlowered::cx(l)),
{
    match p.insts@[k] {
        Inst::LookStart { look, end, .. } => {
            if let LookKind::Behind { min, max } = look.kind {
                if l.bail {
                    super::btvlbu::lemma_vstartu_lowered(q, l, l.site[k], l.site[end as int], min, max, vno(p, l, k), l.heads[k + 1]);
                } else {
                    lemma_vstart_lowered(q, l, l.site[k], l.site[end as int], min, max, vno(p, l, k), l.heads[k + 1]);
                }
            }
        },
        _ => {
            lemma_vend_lowered(q, l, l.site[l.dw[k]], vok(p, l, k), l.back);
        },
    }
}


// ---- JS3': the retry frame ----

/// The retry choice point `Rep(y, aux)` (`spec_vlb::retry_c`, `y.pc`
/// below 0) as a frame at word `b` (`btnative::frame_enc`'s `Rep` arm):
/// its site the retry site, a `LookEnd` with this module's template whose
/// `LookStart` `y.pc` names (`-2 - pc`), a shorter length left, and its
/// third word the last start (the try's start plus the lengths left).
pub(crate) open spec fn retry_enc(fr: Seq<int>, b: int, p: Program<u8>, l: BtLay, y: crate::vm::spec::Config, aux: int) -> bool {
    let k = l.sitek[fr[b]];
    &&& 0 <= k < p.insts@.len()
    &&& p.insts@[k] is LookEnd
    &&& own_v(p, l, k)
    &&& y.pc == -2 - l.dw[k]
    &&& 1 <= aux
    &&& fr[b + 2] == y.pos + aux
    // No closed marker beside it ([`v_ok`]).
    &&& !l.napl
}

/// The retry frame for `y` (`y.pc` below 0) and `aux` pushed at `q`
/// ([`push_insns`] of the retry site of the `LookEnd` `k`): x2 the try's
/// start, x14 the last start.
pub(crate) proof fn lemma_push_retry(
    is: Seq<Insn>,
    mem: super::btsim::BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    c: super::btsim::Bm,
    y: crate::vm::spec::Config,
    aux: int,
    st: Seq<crate::vm::spec::ChoiceC>,
    k: int,
    q: int,
) -> (r: (nat, super::btsim::Bm))
    requires
        super::btsim::bt_code(is, p, l),
        super::btnative::rel_core(c, mem, p, l, v, st),
        c.m.pc == q,
        at_code(is, q, push_insns(q, l.site[k], l)),
        super::btrun::place(q),
        super::btrun::place(q + push_len(l)),
        0 <= k < p.insts@.len(),
        p.insts@[k] is LookEnd,
        own_v(p, l, k),
        0 <= l.site[k] < nsites(l),
        nsites(l) <= 255,
        l.sitek[l.site[k]] == k,
        y.pc == -2 - l.dw[k],
        1 <= aux,
        !l.napl,
        c.m.x[2] == y.pos,
        c.m.x[14] == y.pos + aux,
        0 <= y.pos,
        super::btrun::vars_enc(c.blk, l, y),
    ensures
        super::btsim::exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        super::btrun::regs_ok(r.1.m),
        r.1.blk == c.blk,
        r.1.m.pc == bail_pc() || ({
            &&& r.1.m.pc == q + push_len(l)
            &&& super::btnative::rel_core(r.1, mem, p, l, v, st.push(crate::vm::spec::ChoiceC::Rep(y, aux)))
            &&& forall|x: int| 0 <= x < 32 && x != 6 && x != 11 && x != 13 && x != 16 ==> #[trigger] r.1.m.x[x] == c.m.x[x]
        }),
{
    let s = l.site[k];
    let fw = super::btnative::fw_l(l);
    let b = st.len() * fw;
    super::btnative::lemma_fw(l, st.len() as int);
    super::btrun::lemma_snap_len(0, nv(l));
    assert(8 * c.fr.len() >= 8 * b);
    let (j1, d1) = super::btrun::lemma_push(is, c, mem, q, s, l, b);
    if d1.m.pc == bail_pc() {
        return (j1, d1);
    }
    let fr2 = d1.fr;
    super::btnative::lemma_push_fr(c, fr2, b, s, l);
    super::btnative::lemma_enc_words(c.blk, l, y);
    assert(8 * (b + fw) <= 8 * c.fr.len());
    assert forall|jv: int| 0 <= jv < nv(l) implies #[trigger] fr2[b + 4 + jv] == super::btnative::var_word(l, y, jv) by {
        assert(fr2[b + 4 + jv] == c.blk[super::btenc::V0 + jv]);
    }
    let ch = crate::vm::spec::ChoiceC::Rep(y, aux);
    assert(crate::vm::spec::snap(ch) == y);
    assert(!super::btnapl::closed_fr(l, ch));
    assert(retry_enc(fr2, b, p, l, y, aux));
    assert(super::btnative::frame_enc(fr2, b, p, l, ch));
    super::btnative::lemma_stack_push(c.fr, fr2, p, l, st, ch);
    // BT-link S2: a retry is no recursion's or group's mark.
    super::btlink::lemma_link_push_nr(c.blk[super::btsim::blink(l)], c.fr, fr2, mem.frames, p, l, st, ch);
    let st2 = st.push(ch);
    assert(st2.len() * fw == b + fw);
    super::btscs::lemma_rs_inv_push(l, st, v.whole.len() as int, ch);
    assert(super::btnative::rel_core(d1, mem, p, l, v, st2));
    (j1, d1)
}

/// The frame at word `b` of a stack's top `ch` whose site is the mark
/// site of the variable-length lookbehind at `j0` ([`v_ok`]): its mark.
proof fn lemma_vmark_frame(fr: Seq<int>, b: int, p: Program<u8>, l: BtLay, ch: crate::vm::spec::ChoiceC, j0: int)
    requires
        super::btnative::frame_enc(fr, b, p, l, ch),
        0 <= j0 < p.insts@.len(),
        p.insts@[j0] is LookStart,
        fr[b] == l.site[j0],
        l.sitek[l.site[j0]] == j0,
    ensures
        ch matches crate::vm::spec::ChoiceC::Mark(o, kind) && kind is Look && o.pc == j0,
        !super::btnapl::closed_fr(l, ch),
        fr[b + 1] == crate::vm::spec::snap(ch).pos,
        0 <= crate::vm::spec::snap(ch).pos,
{
    match ch {
        crate::vm::spec::ChoiceC::Rep(y, aux) => {
            if y.pc < 0 {
                assert(retry_enc(fr, b, p, l, y, aux));
            }
        },
        crate::vm::spec::ChoiceC::Mark(y, kind) => {
            if super::btnapl::closed_fr(l, ch) {
                assert(super::btnapl::closed_enc(fr, b, p, l, y));
            }
        },
        _ => {},
    }
}

/// Backtracking onto a retry frame (`spec_vlb::retry_c`, `btnative::frame_enc`'s
/// retry arm), the backtrack routine having popped it, at `d`: the
/// retry's resume ([`vres_insns`]) runs `spec_vlb::retry_step`, a call's
/// step (`spec::vm_back_cs`'s retry arm). `btnative::lemma_back_step`'s
/// `Rep` arm for a retry.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_back_retry(
    is: Seq<Insn>,
    mem: super::btsim::BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    c: super::btsim::Bm,
    d: super::btsim::Bm,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
) -> (w: super::btnative::Way)
    requires
        super::btsim::bt_code(is, p, l),
        // BT-scs: a layout that narrows the view has no retry frame
        // (`btnative::lemma_back_step` takes only `btscs::ord_top` there).
        !l.scs,
        super::btnative::rel_core(c, mem, p, l, v, st),
        super::btnative::rel_core(d, mem, p, l, v, st.drop_last()),
        st.len() >= 1,
        st.last() matches crate::vm::spec::ChoiceC::Rep(y, _) && y.pc < 0,
        super::check::w32(c.m.x[8]) <= f,
        super::btnative::frame_enc(c.fr, (st.len() - 1) * super::btnative::fw_l(l), p, l, st.last()),
        ({
            let t = (st.len() - 1) * super::btnative::fw_l(l);
            &&& d.m.pc == l.res[c.fr[t]]
            &&& c.fr[t + 1] <= c.m.x[1]
            &&& d.m.x[2] == c.fr[t + 1]
            &&& d.m.x[14] == c.fr[t + 2]
            &&& d.m.x[8] == c.m.x[8]
            &&& forall|j: int| 0 <= j < nv(l) ==> #[trigger] d.blk[super::btenc::V0 + j] == c.fr[t + 4 + j]
        }),
    ensures
        super::btnative::way_ok(is, mem, p, l, v, d, w, super::btnative::back_t(p, l, v, mem, st, f)),
        // BT-vlb-u: the retry reads no unit; the reads of where it lands
        // give backtracking's (`btvlbu::lemma_retry_reads`, part c).
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_back(p, v, st, f)),
{
    use super::btnative::{Nx, Way, at_back, at_head, frame_enc, fw_l, rel_core};
    use super::btrun::{lemma_at, lemma_s_b, lemma_s_bc, lemma_s_cmpreg, lemma_then};
    use super::btsim::exec_b;
    use crate::vm::spec::{ChoiceC, moved, snap};
    // BT-scs: its templates, the entry's stub and a repeated literal's
    // stay folded (headroom).
    hide(super::btscs::own_s);
    hide(super::btreplit::rlit_at);
    // Nor a possessive UTF property repeat's (BT-propw), nor a UTF `\R`
    // repeat's (BT-R-rep-utf; headroom with both).
    hide(super::btpropwr::pwrep_at);
    hide(super::btpropwr::pwrep_ok);
    hide(super::btnlu2::nlrepw_ok);
    hide(super::btsim::stub_len);
    // Nor the prologue, a mark's layout (BT-mark part 3) or a restore
    // marker's frame (headroom).
    hide(super::btsim::prologue_insns);
    hide(super::btsim::mark_lay);
    hide(super::btscs::rs_enc);
    // (BT-skipname: the steps' x1 and load facts, BT-scs's from
    // `btrun::lemma_charge`, are now [`lemma_back_retry_go`]'s.)
    let fw = fw_l(l);
    let t = (st.len() - 1) * fw;
    let s = c.fr[t];
    let rest = st.drop_last();
    let y = st.last()->Rep_0;
    let aux = st.last()->Rep_1;
    assert(st.last() == ChoiceC::Rep(y, aux));
    assert(retry_enc(c.fr, t, p, l, y, aux));
    let k = l.sitek[s];
    assert(0 <= s < nsites(l));
    assert(0 <= k < p.insts@.len() && l.site[k] == s && at_code(is, l.res[s], super::btsim::resume_insns(p, l, k)));
    assert(super::btsim::inst_ok(p, l, k));
    // `inst_ok` revealed only for its two facts (headroom, BT-wany).
    assert(super::btnapl::end_ok(p, l, k) && v_ok(p, l, k)) by {
        reveal(super::btsim::inst_ok);
    }
    let j0 = l.dw[k];
    let ms = l.site[j0];
    let next = l.heads[j0 + 1];
    let q = l.res[s];
    lemma_vlb_at(p, j0);
    reveal(v_verbs);
    assert(crate::vm::spec_vlb::retry_x(p, y));
    let r = vres_insns(q, l, ms, s, next, l.back);
    assert(super::btsim::resume_insns(p, l, k) == r) by {
        reveal(super::btsim::resume_insns);
        reveal(super::btnapl::lres_insns);
    }
    reveal(vres_insns);
    lemma_vres_len(q, l, ms, s, next, l.back);
    assert(super::btsim::bt_code_u(is, p, l));
    assert(super::btrun::place(q));
    assert(super::btrun::place(next));
    assert(super::btrun::place(l.back));
    assert(super::btrun::place(bail_pc()));
    // `pend` is 0 at the body's head: a `LookStart` is not straight-line.
    super::btnapl::lemma_next_chg(p, l, j0);
    // The state: `vm_back_cs`'s retry arm.
    crate::vm::spec_csm::lemma_back_csm_unfold(p, l.ctx, v, mem.last, st, f);
    assert(st.drop_last() =~= rest);
    // The frame's words.
    assert(d.m.x[2] == y.pos);
    assert(d.m.x[14] == y.pos + aux);
    assert forall|jv: int| 0 <= jv < nv(l) implies #[trigger] d.blk[super::btenc::V0 + jv] == super::btnative::var_word(l, y, jv) by {
        assert(d.blk[super::btenc::V0 + jv] == c.fr[t + 4 + jv]);
    }
    assert(super::btnative::vars_fit(l, y));
    super::btnative::lemma_words_enc(d.blk, l, y);
    assert(0 <= y.pos <= v.s.len());
    // The call charged.
    let ch = super::btsim::chg_insns(q, 1);
    assert(at_code(is, q, ch)) by {
        assert forall|i: int| 0 <= i < ch.len() implies #[trigger] is[q + i] == ch[i] by {
            lemma_at(is, q, r, i);
        }
    }
    // Headroom (BT-skipname): the charge, the frame below's check and the
    // retry's step on a prover of their own, over the facts they read.
    lemma_back_retry_go(is, mem, p, l, v, d, st, f, k)
}

/// [`lemma_back_retry`] from the retry's resume at `d`, the frame popped
/// and its words put back: the call charged, the frame below under the
/// pop guard and checked as the lookbehind's mark, then
/// [`lemma_retry_on`]; or the bail exit.
#[verifier::spinoff_prover]
proof fn lemma_back_retry_go(
    is: Seq<Insn>,
    mem: super::btsim::BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    d: super::btsim::Bm,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
    k: int,
) -> (w: super::btnative::Way)
    requires
        super::btsim::bt_code(is, p, l),
        st.len() >= 1,
        st.last() is Rep,
        ({
            let rest = st.drop_last();
            let y = st.last()->Rep_0;
            let aux = st.last()->Rep_1;
            let j0 = l.dw[k];
            let s = l.site[k];
            let q = l.res[s];
            let next = l.heads[j0 + 1];
            let r = vres_insns(q, l, l.site[j0], s, next, l.back);
            &&& 0 <= k < p.insts@.len()
            &&& p.insts@[k] is LookEnd
            &&& own_v(p, l, k)
            &&& v_ok(p, l, k)
            &&& 0 <= j0 < k
            &&& p.insts@[j0] is LookStart
            &&& l.sitek[l.site[j0]] == j0
            &&& l.chg[j0 + 1] > 0
            &&& 0 <= s < nsites(l)
            &&& l.sitek[s] == k
            &&& y.pc == -2 - j0
            &&& 1 <= aux
            &&& crate::vm::spec::rv_verbs(p)
            &&& crate::vm::spec_vlb::retry_x(p, y)
            &&& super::btnative::rel_core(d, mem, p, l, v, rest)
            &&& d.m.pc == q
            &&& at_code(is, q, r)
            &&& r.len() == vres_len(l)
            &&& at_code(is, q, super::btsim::chg_insns(q, 1))
            &&& super::btrun::place(q)
            &&& super::btrun::place(q + 2)
            &&& super::btrun::place(next)
            &&& super::btrun::place(l.back)
            &&& d.m.x[2] == y.pos
            &&& d.m.x[14] == y.pos + aux
            &&& 0 <= y.pos <= v.s.len()
            &&& super::btrun::vars_enc(d.blk, l, y)
            &&& super::check::w32(d.m.x[8]) <= f
        }),
    ensures
        super::btnative::way_ok(is, mem, p, l, v, d, w, super::btnative::back_t(p, l, v, mem, st, f)),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_back(p, v, st, f)),
{
    use super::btnative::{Nx, Way, frame_enc, fw_l, rel_core};
    use super::btrun::{lemma_at, lemma_s_bc, lemma_s_cmpreg, lemma_then};
    use super::btsim::exec_b;
    let fw = fw_l(l);
    let rest = st.drop_last();
    let s = l.site[k];
    let j0 = l.dw[k];
    let ms = l.site[j0];
    let next = l.heads[j0 + 1];
    let q = l.res[s];
    let r = vres_insns(q, l, ms, s, next, l.back);
    reveal(vres_insns);
    let (j1, d1) = super::btrun::lemma_charge(is, d, mem, q, 1);
    if d1.m.pc == bail_pc() {
        return Way { j: j1, e: d1, nx: Nx::Bail };
    }
    assert(f >= 1);
    vstd::arithmetic::div_mod::lemma_small_mod(d1.m.x[8] as nat, 0x1_0000_0000nat);
    let f1 = (f - 1) as nat;
    // The frame below, under the pop guard.
    let fs = fsb_l(l);
    lemma_at(is, q, r, 2);
    super::btrecrun::lemma_s_subw(is, d1, mem, 16, 6, fs as u32);
    let d2 = exec_b(is, d1, mem, 1)->0;
    lemma_at(is, q, r, 3);
    lemma_s_cmpreg(is, d2, mem, 16, 4);
    let d3 = exec_b(is, d2, mem, 1)->0;
    lemma_at(is, q, r, 4);
    lemma_s_bc(is, d3, mem, Cond::Lo, bail_pc());
    let d4 = exec_b(is, d3, mem, 1)->0;
    lemma_then(is, d, d1, d2, mem, j1, 1);
    lemma_then(is, d, d2, d3, mem, j1 + 1, 1);
    lemma_then(is, d, d3, d4, mem, j1 + 2, 1);
    let n = rest.len() as int;
    super::btnative::lemma_fw(l, n);
    let x6 = d.m.x[6];
    assert(x6 == mem.frames + 8 * (n * fw));
    assert(fs < 0x10000);
    vstd::arithmetic::div_mod::lemma_small_mod((x6 - fs) as nat, 0x1_0000_0000_0000_0000nat);
    if n == 0 {
        assert(d4.m.pc == bail_pc());
        return Way { j: j1 + 3, e: d4, nx: Nx::Bail };
    }
    let b2 = (n - 1) * fw;
    assert(x6 - fs == mem.frames + 8 * b2);
    assert(d4.m.pc == q + 5);
    assert(frame_enc(d.fr, b2, p, l, rest[n - 1]));
    assert(rest.last() == rest[n - 1]);
    lemma_at(is, q, r, 5);
    super::btrun::lemma_s_frldr(is, d4, mem, 9, 0, b2);
    let d5 = exec_b(is, d4, mem, 1)->0;
    lemma_at(is, q, r, 6);
    super::btrun::lemma_s_cmp9(is, d5, mem, ms as u32);
    let d6 = exec_b(is, d5, mem, 1)->0;
    lemma_at(is, q, r, 7);
    lemma_s_bc(is, d6, mem, Cond::Ne, bail_pc());
    let d7 = exec_b(is, d6, mem, 1)->0;
    lemma_then(is, d, d4, d5, mem, j1 + 3, 1);
    lemma_then(is, d, d5, d6, mem, j1 + 4, 1);
    lemma_then(is, d, d6, d7, mem, j1 + 5, 1);
    if d.fr[b2] != ms {
        assert(d7.m.pc == bail_pc());
        return Way { j: j1 + 6, e: d7, nx: Nx::Bail };
    }
    // The lookbehind's mark: on in `lemma_retry_on`.
    lemma_vmark_frame(d.fr, b2, p, l, rest.last(), j0);
    assert(d7.m.pc == q + 8);
    assert(d7.fr == d.fr && d7.blk == d.blk);
    assert(rel_core(d7, mem, p, l, v, rest));
    let w2 = lemma_retry_on(is, mem, p, l, v, d7, st, f, k, b2);
    if !(w2.nx is Bail) && super::btnative::nx_reads(p, v, w2.nx) {
        super::btvlbu::lemma_retry_reads(p, v, st, f);
    }
    super::btnative::lemma_way_after(is, mem, p, l, v, d, d7, j1 + 6, w2, super::btnative::back_t(p, l, v, mem, st, f))
}

/// `spec_vlb::retry_step` over a stack whose top is a lookaround's mark
/// `o`, with a length left.
proof fn lemma_retry_eq(
    p: Program<u8>,
    v: crate::vm::spec::AttemptView<u8>,
    y: crate::vm::spec::Config,
    aux: int,
    rest: Seq<crate::vm::spec::ChoiceC>,
)
    requires
        rest.len() > 0,
        rest.last() is Mark,
        rest.last()->Mark_1 is Look,
        1 <= aux,
        !p.utf,
    ensures
        crate::vm::spec_vlb::retry_step(p, v, y, aux, rest) == if y.pos >= v.s.len() || y.pos + 1 > crate::vm::spec::snap(
            rest.last(),
        ).pos {
            crate::vm::spec::GroupNext::Back(rest)
        } else {
            crate::vm::spec::GroupNext::Go(
                crate::vm::spec::moved(y, -1 - y.pc, y.pos + 1),
                crate::vm::spec_vlb::push_retry(rest, crate::vm::spec::moved(y, -2 - y.pc, y.pos), y.pos + 1, aux - 1),
            )
        },
{
    reveal(crate::vm::spec_vlb::retry_step);
}

/// Backtracking onto a retry frame (BT-mark part 3): the code's program
/// sets no mark, so `vm_back_csm` takes `spec_vlb::retry_step`'s step.
/// Only that arm of `spec_csm::lemma_back_csm_unfold`, so that
/// [`lemma_retry_on`] does not weigh the others.
proof fn lemma_back_retry_t(
    is: Seq<Insn>,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    mem: super::btsim::BMem,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
)
    requires
        super::btsim::bt_code(is, p, l),
        crate::vm::spec::rv_verbs(p),
        st.len() > 0,
        st.last() is Rep,
        f >= 1,
        crate::vm::spec_vlb::retry_x(p, st.last()->Rep_0),
    ensures
        super::btnative::back_t(p, l, v, mem, st, f) == match crate::vm::spec_vlb::retry_step(
            p,
            v,
            st.last()->Rep_0,
            st.last()->Rep_1,
            st.drop_last(),
        ) {
            crate::vm::spec::GroupNext::Go(n, s2) => super::btnative::run_t(p, l, v, mem, n, s2, (f - 1) as nat),
            crate::vm::spec::GroupNext::Back(s2) => super::btnative::back_t(p, l, v, mem, s2, (f - 1) as nat),
            crate::vm::spec::GroupNext::Stuck => None,
        },
{
    super::btsim::lemma_code_no_mark(is, p, l);
    crate::vm::spec_csm::lemma_back_csm_unfold(p, l.ctx, v, mem.last, st, f);
}

/// [`lemma_back_retry`] past the check of the frame below, at `d7`: it is
/// the lookbehind's mark (x16 its frame); from x11's load on.
#[verifier::spinoff_prover]
proof fn lemma_retry_on(
    is: Seq<Insn>,
    mem: super::btsim::BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    d7: super::btsim::Bm,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
    k: int,
    b2: int,
) -> (w: super::btnative::Way)
    requires
        super::btsim::bt_code(is, p, l),
        st.len() >= 2,
        st.last() is Rep,
        ({
            let rest = st.drop_last();
            let y = st.last()->Rep_0;
            let aux = st.last()->Rep_1;
            let j0 = l.dw[k];
            let s = l.site[k];
            let q = l.res[s];
            let next = l.heads[j0 + 1];
            &&& 0 <= k < p.insts@.len()
            &&& p.insts@[k] is LookEnd
            &&& own_v(p, l, k)
            &&& v_ok(p, l, k)
            &&& 0 <= j0 < k
            &&& l.chg[j0 + 1] > 0
            &&& 0 <= s < nsites(l)
            &&& l.sitek[s] == k
            &&& y.pc == -2 - j0
            &&& 1 <= aux
            &&& f >= 1
            &&& crate::vm::spec::rv_verbs(p)
            &&& crate::vm::spec_vlb::retry_x(p, y)
            &&& super::btnative::rel_core(d7, mem, p, l, v, rest)
            &&& d7.m.pc == q + 8
            &&& at_code(is, q, vres_insns(q, l, l.site[j0], s, next, l.back))
            &&& vres_insns(q, l, l.site[j0], s, next, l.back).len() == vres_len(l)
            &&& super::btrun::place(q)
            &&& super::btrun::place(next)
            &&& super::btrun::place(l.back)
            &&& b2 == (rest.len() - 1) * super::btnative::fw_l(l)
            &&& 0 <= b2
            &&& b2 + 2 <= d7.fr.len()
            &&& d7.m.x[16] == mem.frames + 8 * b2
            &&& rest.last() is Mark
            &&& rest.last()->Mark_1 is Look
            &&& d7.fr[b2 + 1] == crate::vm::spec::snap(rest.last()).pos
            &&& d7.m.x[2] == y.pos
            &&& d7.m.x[14] == y.pos + aux
            &&& 0 <= y.pos <= v.s.len()
            &&& super::btrun::vars_enc(d7.blk, l, y)
            &&& d7.m.x[8] < 0x1_0000_0000
            &&& d7.m.x[8] <= f - 1
        }),
    ensures
        super::btnative::way_ok(is, mem, p, l, v, d7, w, super::btnative::back_t(p, l, v, mem, st, f)),
        // BT-vlb-u: where it lands (`btvlbu::retry_nx`).
        !(w.nx is Bail) ==> w.nx == super::btvlbu::retry_nx(p, v, st, f),
{
    use super::btnative::{Nx, Way, at_back, rel_core};
    use super::btrun::{lemma_at, lemma_s_bc, lemma_s_cmpreg, lemma_then};
    use super::btsim::exec_b;
    use crate::vm::spec::{ChoiceC, snap};
    let rest = st.drop_last();
    let y = st.last()->Rep_0;
    let aux = st.last()->Rep_1;
    let j0 = l.dw[k];
    let s = l.site[k];
    let q = l.res[s];
    let next = l.heads[j0 + 1];
    let r = vres_insns(q, l, l.site[j0], s, next, l.back);
    reveal(vres_insns);
    let f1 = (f - 1) as nat;
    let o = snap(rest.last());
    assert(st.last() == ChoiceC::Rep(y, aux));
    assert(st =~= rest.push(ChoiceC::Rep(y, aux)));
    // BT-mark part 3: no mark-setting verb, so `vm_back_csm` takes the
    // retry's step.
    lemma_back_retry_t(is, p, l, v, mem, st, f);
    lemma_retry_eq(p, v, y, aux, rest);
    vstd::arithmetic::div_mod::lemma_small_mod(d7.m.x[8] as nat, 0x1_0000_0000nat);
    assert(super::btrun::place(bail_pc()));
    lemma_at(is, q, r, 8);
    super::btrun::lemma_s_frldr(is, d7, mem, 11, 1, b2);
    let d8 = exec_b(is, d7, mem, 1)->0;
    lemma_at(is, q, r, 9);
    super::btrun::lemma_s_cmp21(is, d8, mem);
    let d9 = exec_b(is, d8, mem, 1)->0;
    lemma_at(is, q, r, 10);
    lemma_s_bc(is, d9, mem, Cond::Hs, l.back);
    let d10 = exec_b(is, d9, mem, 1)->0;
    lemma_then(is, d7, d8, d9, mem, 1, 1);
    lemma_then(is, d7, d9, d10, mem, 2, 1);
    assert(d10.m.x[11] == o.pos);
    if y.pos >= v.s.len() {
        // At the subject's end: on backtracking.
        assert(d10.m.pc == l.back);
        assert(rel_core(d10, mem, p, l, v, rest));
        assert(at_back(d10, mem, p, l, v, rest, f1));
        return Way { j: 3, e: d10, nx: Nx::Back(rest, f1) };
    }
    assert(d10.m.pc == q + 11);
    lemma_at(is, q, r, 11);
    super::btrun::lemma_s_add2(is, d10, mem);
    let d11 = exec_b(is, d10, mem, 1)->0;
    lemma_at(is, q, r, 12);
    lemma_s_cmpreg(is, d11, mem, 2, 14);
    let d12 = exec_b(is, d11, mem, 1)->0;
    lemma_at(is, q, r, 13);
    lemma_s_bc(is, d12, mem, Cond::Hi, l.back);
    let d13 = exec_b(is, d12, mem, 1)->0;
    lemma_at(is, q, r, 14);
    lemma_s_cmpreg(is, d13, mem, 2, 11);
    let d14 = exec_b(is, d13, mem, 1)->0;
    lemma_at(is, q, r, 15);
    lemma_s_bc(is, d14, mem, Cond::Hi, l.back);
    let d15 = exec_b(is, d14, mem, 1)->0;
    lemma_then(is, d7, d10, d11, mem, 3, 1);
    lemma_then(is, d7, d11, d12, mem, 4, 1);
    lemma_then(is, d7, d12, d13, mem, 5, 1);
    lemma_then(is, d7, d13, d14, mem, 6, 1);
    lemma_then(is, d7, d14, d15, mem, 7, 1);
    let nxt = y.pos + 1;
    assert(d11.m.x[2] == nxt);
    assert(d13.m.pc == q + 14);
    if nxt > o.pos {
        // Past the assertion's start: on backtracking.
        assert(d15.m.pc == l.back);
        assert(rel_core(d15, mem, p, l, v, rest));
        assert(at_back(d15, mem, p, l, v, rest, f1));
        return Way { j: 8, e: d15, nx: Nx::Back(rest, f1) };
    }
    assert(d15.m.pc == q + 16);
    // The retry's step from `q + 16` on a prover of its own (rlimit
    // headroom, #2300).
    assert(d15.m.x[2] == nxt && d15.m.x[14] == y.pos + aux && d15.m.x[8] == d7.m.x[8] && d15.blk == d7.blk);
    assert(rel_core(d15, mem, p, l, v, rest));
    let w2 = lemma_retry_last(is, mem, p, l, v, d7, d15, st, f, k, b2);
    super::btnative::lemma_way_after(is, mem, p, l, v, d7, d15, 8, w2, super::btnative::back_t(p, l, v, mem, st, f))
}

/// [`lemma_retry_on`] from `q + 16` at `d15`, past the end and start
/// checks: on at the body's head, with the next retry frame pushed when a
/// shorter length is left; or the bail exit.
#[verifier::spinoff_prover]
proof fn lemma_retry_last(
    is: Seq<Insn>,
    mem: super::btsim::BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    d7: super::btsim::Bm,
    d15: super::btsim::Bm,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
    k: int,
    b2: int,
) -> (w: super::btnative::Way)
    requires
        super::btsim::bt_code(is, p, l),
        st.len() >= 2,
        st.last() is Rep,
        ({
            let rest = st.drop_last();
            let y = st.last()->Rep_0;
            let aux = st.last()->Rep_1;
            let j0 = l.dw[k];
            let s = l.site[k];
            let q = l.res[s];
            let next = l.heads[j0 + 1];
            &&& 0 <= k < p.insts@.len()
            &&& p.insts@[k] is LookEnd
            &&& own_v(p, l, k)
            &&& v_ok(p, l, k)
            &&& 0 <= j0 < k
            &&& l.chg[j0 + 1] > 0
            &&& 0 <= s < nsites(l)
            &&& l.sitek[s] == k
            &&& y.pc == -2 - j0
            &&& 1 <= aux
            &&& f >= 1
            &&& crate::vm::spec::rv_verbs(p)
            &&& crate::vm::spec_vlb::retry_x(p, y)
            &&& super::btnative::rel_core(d7, mem, p, l, v, rest)
            &&& d7.m.pc == q + 8
            &&& at_code(is, q, vres_insns(q, l, l.site[j0], s, next, l.back))
            &&& vres_insns(q, l, l.site[j0], s, next, l.back).len() == vres_len(l)
            &&& super::btrun::place(q)
            &&& super::btrun::place(next)
            &&& super::btrun::place(l.back)
            &&& b2 == (rest.len() - 1) * super::btnative::fw_l(l)
            &&& 0 <= b2
            &&& b2 + 2 <= d7.fr.len()
            &&& d7.m.x[16] == mem.frames + 8 * b2
            &&& rest.last() is Mark
            &&& rest.last()->Mark_1 is Look
            &&& d7.fr[b2 + 1] == crate::vm::spec::snap(rest.last()).pos
            &&& d7.m.x[2] == y.pos
            &&& d7.m.x[14] == y.pos + aux
            &&& 0 <= y.pos <= v.s.len()
            &&& super::btrun::vars_enc(d7.blk, l, y)
            &&& d7.m.x[8] < 0x1_0000_0000
            &&& d7.m.x[8] <= f - 1
            // Past the end and start checks, at `q + 16`.
            &&& y.pos < v.s.len()
            &&& y.pos + 1 <= crate::vm::spec::snap(rest.last()).pos
            &&& super::btnative::rel_core(d15, mem, p, l, v, rest)
            &&& d15.m.pc == q + 16
            &&& d15.m.x[2] == y.pos + 1
            &&& d15.m.x[14] == y.pos + aux
            &&& d15.m.x[8] == d7.m.x[8]
            &&& d15.blk == d7.blk
        }),
    ensures
        super::btnative::way_ok(is, mem, p, l, v, d15, w, super::btnative::back_t(p, l, v, mem, st, f)),
        !(w.nx is Bail) ==> w.nx == super::btvlbu::retry_nx(p, v, st, f),
{
    use super::btnative::{Nx, Way, at_head, rel_core};
    use super::btrun::{lemma_at, lemma_s_bc, lemma_s_cmpreg, lemma_then};
    use super::btsim::exec_b;
    use crate::vm::spec::{ChoiceC, moved};
    let rest = st.drop_last();
    let y = st.last()->Rep_0;
    let aux = st.last()->Rep_1;
    let j0 = l.dw[k];
    let s = l.site[k];
    let q = l.res[s];
    let next = l.heads[j0 + 1];
    let r = vres_insns(q, l, l.site[j0], s, next, l.back);
    reveal(vres_insns);
    let f1 = (f - 1) as nat;
    assert(st.last() == ChoiceC::Rep(y, aux));
    assert(st =~= rest.push(ChoiceC::Rep(y, aux)));
    lemma_back_retry_t(is, p, l, v, mem, st, f);
    lemma_retry_eq(p, v, y, aux, rest);
    vstd::arithmetic::div_mod::lemma_small_mod(d7.m.x[8] as nat, 0x1_0000_0000nat);
    assert(super::btrun::place(bail_pc()));
    let nxt = y.pos + 1;
    lemma_at(is, q, r, 16);
    lemma_s_cmpreg(is, d15, mem, 2, 14);
    let d16 = exec_b(is, d15, mem, 1)->0;
    lemma_at(is, q, r, 17);
    lemma_s_bc(is, d16, mem, Cond::Hs, next);
    let d17 = exec_b(is, d16, mem, 1)->0;
    lemma_then(is, d15, d16, d17, mem, 1, 1);
    let n2 = moved(y, j0 + 1, nxt);
    let z = moved(y, j0, y.pos);
    super::btnative::lemma_moved_vars(d7.blk, l, y, j0 + 1, nxt);
    super::btnative::lemma_moved_vars(d7.blk, l, y, j0, y.pos);
    assert(d17.blk == d7.blk);
    assert(rel_core(d17, mem, p, l, v, rest));
    if aux <= 1 {
        // No shorter length left: on at the body's head.
        assert(d17.m.pc == next);
        assert(crate::vm::spec_vlb::push_retry(rest, z, nxt, aux - 1) == rest);
        assert(at_head(d17, mem, p, l, v, n2, rest, f1));
        return Way { j: 2, e: d17, nx: Nx::Head(n2, rest, f1) };
    }
    // The next retry frame's push on a prover of its own (rlimit
    // headroom, #2300).
    assert(d17.m.pc == q + 18);
    assert(d17.m.x[2] == nxt && d17.m.x[14] == y.pos + aux && d17.m.x[8] == d7.m.x[8]);
    let w3 = lemma_retry_push(is, mem, p, l, v, d7, d17, st, f, k, b2);
    super::btnative::lemma_way_after(is, mem, p, l, v, d15, d17, 2, w3, super::btnative::back_t(p, l, v, mem, st, f))
}

/// [`lemma_retry_last`] from `q + 18` at `d17`, a shorter length left:
/// the next retry frame pushed, its start x2, the last start x14, and on
/// at the body's head; or the bail exit.
#[verifier::spinoff_prover]
proof fn lemma_retry_push(
    is: Seq<Insn>,
    mem: super::btsim::BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    d7: super::btsim::Bm,
    d17: super::btsim::Bm,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
    k: int,
    b2: int,
) -> (w: super::btnative::Way)
    requires
        super::btsim::bt_code(is, p, l),
        st.len() >= 2,
        st.last() is Rep,
        ({
            let rest = st.drop_last();
            let y = st.last()->Rep_0;
            let aux = st.last()->Rep_1;
            let j0 = l.dw[k];
            let s = l.site[k];
            let q = l.res[s];
            let next = l.heads[j0 + 1];
            &&& 0 <= k < p.insts@.len()
            &&& p.insts@[k] is LookEnd
            &&& own_v(p, l, k)
            &&& v_ok(p, l, k)
            &&& 0 <= j0 < k
            &&& l.chg[j0 + 1] > 0
            &&& 0 <= s < nsites(l)
            &&& l.sitek[s] == k
            &&& y.pc == -2 - j0
            &&& 1 <= aux
            &&& f >= 1
            &&& crate::vm::spec::rv_verbs(p)
            &&& crate::vm::spec_vlb::retry_x(p, y)
            &&& super::btnative::rel_core(d7, mem, p, l, v, rest)
            &&& d7.m.pc == q + 8
            &&& at_code(is, q, vres_insns(q, l, l.site[j0], s, next, l.back))
            &&& vres_insns(q, l, l.site[j0], s, next, l.back).len() == vres_len(l)
            &&& super::btrun::place(q)
            &&& super::btrun::place(next)
            &&& super::btrun::place(l.back)
            &&& b2 == (rest.len() - 1) * super::btnative::fw_l(l)
            &&& 0 <= b2
            &&& b2 + 2 <= d7.fr.len()
            &&& d7.m.x[16] == mem.frames + 8 * b2
            &&& rest.last() is Mark
            &&& rest.last()->Mark_1 is Look
            &&& d7.fr[b2 + 1] == crate::vm::spec::snap(rest.last()).pos
            &&& d7.m.x[2] == y.pos
            &&& d7.m.x[14] == y.pos + aux
            &&& 0 <= y.pos <= v.s.len()
            &&& super::btrun::vars_enc(d7.blk, l, y)
            &&& d7.m.x[8] < 0x1_0000_0000
            &&& d7.m.x[8] <= f - 1
            // Past the end and start checks and the last start's, at
            // `q + 18`.
            &&& 1 < aux
            &&& y.pos < v.s.len()
            &&& y.pos + 1 <= crate::vm::spec::snap(rest.last()).pos
            &&& super::btnative::rel_core(d17, mem, p, l, v, rest)
            &&& d17.m.pc == q + 18
            &&& d17.m.x[2] == y.pos + 1
            &&& d17.m.x[14] == y.pos + aux
            &&& d17.m.x[8] == d7.m.x[8]
            &&& d17.blk == d7.blk
        }),
    ensures
        super::btnative::way_ok(is, mem, p, l, v, d17, w, super::btnative::back_t(p, l, v, mem, st, f)),
        !(w.nx is Bail) ==> w.nx == super::btvlbu::retry_nx(p, v, st, f),
{
    use super::btnative::{Nx, Way, at_head};
    use super::btrun::{lemma_at, lemma_s_b, lemma_then};
    use super::btsim::exec_b;
    use crate::vm::spec::{ChoiceC, moved};
    let rest = st.drop_last();
    let y = st.last()->Rep_0;
    let aux = st.last()->Rep_1;
    let j0 = l.dw[k];
    let s = l.site[k];
    let q = l.res[s];
    let next = l.heads[j0 + 1];
    let r = vres_insns(q, l, l.site[j0], s, next, l.back);
    reveal(vres_insns);
    let f1 = (f - 1) as nat;
    assert(st.last() == ChoiceC::Rep(y, aux));
    assert(st =~= rest.push(ChoiceC::Rep(y, aux)));
    lemma_back_retry_t(is, p, l, v, mem, st, f);
    lemma_retry_eq(p, v, y, aux, rest);
    vstd::arithmetic::div_mod::lemma_small_mod(d7.m.x[8] as nat, 0x1_0000_0000nat);
    assert(super::btrun::place(bail_pc()));
    let nxt = y.pos + 1;
    let n2 = moved(y, j0 + 1, nxt);
    let z = moved(y, j0, y.pos);
    super::btnative::lemma_moved_vars(d7.blk, l, y, j0 + 1, nxt);
    let pl = push_len(l);
    let ps = push_insns(q + 18, s, l);
    let pre = r.subrange(0, 18);
    let tl = seq![b_to(q + 18 + pl, next)];
    assert(r =~= pre + ps + tl);
    lemma_at_code_split(is, q, pre + ps, tl);
    lemma_at_code_split(is, q, pre, ps);
    let y2 = moved(z, -2 - j0, nxt);
    assert(y2 == moved(y, y.pc, nxt));
    super::btnative::lemma_moved_vars(d7.blk, l, y, y.pc, nxt);
    assert(super::btrun::place(q + 18 + pl));
    let (j2, d18) = lemma_push_retry(is, mem, p, l, v, d17, y2, aux - 1, rest, k, q + 18);
    if d18.m.pc == bail_pc() {
        return Way { j: j2, e: d18, nx: Nx::Bail };
    }
    let st2 = rest.push(ChoiceC::Rep(y2, aux - 1));
    assert(crate::vm::spec_vlb::push_retry(rest, z, nxt, aux - 1) == st2);
    lemma_at(is, q + 18 + pl, tl, 0);
    lemma_s_b(is, d18, mem, next);
    let d19 = exec_b(is, d18, mem, 1)->0;
    lemma_then(is, d17, d18, d19, mem, j2, 1);
    assert(at_head(d19, mem, p, l, v, n2, st2, f1));
    Way { j: j2 + 1, e: d19, nx: Nx::Head(n2, st2, f1) }
}

// ---- JS3': the `LookStart` ----

/// `(x - imm) % 2^64` of `0 <= x < 2^63`: `x - imm`, or past `2^63` when
/// `x < imm` (no subject is that long).
proof fn lemma_sub_wrap(x: int, imm: int)
    requires
        0 <= x < 0x8000_0000_0000_0000,
        0 <= imm < 0x1000,
    ensures
        x >= imm ==> (x - imm) % super::check::m64() == x - imm,
        x < imm ==> (x - imm) % super::check::m64() == x - imm + super::check::m64(),
        x < imm ==> (x - imm) % super::check::m64() >= 0x8000_0000_0000_0000,
{
    let m = super::check::m64();
    if x >= imm {
        vstd::arithmetic::div_mod::lemma_small_mod((x - imm) as nat, m as nat);
    } else {
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(x - imm, m);
        vstd::arithmetic::div_mod::lemma_small_mod((x - imm + m) as nat, m as nat);
    }
}

/// [`vs_head`]'s words 8 to 10 at `q`: x15 the floor (x11), through the
/// result word, on at `q + 12`.
proof fn lemma_vs_floor(is: Seq<Insn>, mem: super::btsim::BMem, c: super::btsim::Bm, q: int, min: u32, max: u32, sh: int)
    -> (r: (nat, super::btsim::Bm))
    requires
        at_code(is, q, vs_head(q, min, max, sh)),
        c.m.pc == q + 8,
        0 <= q,
        q + 19 <= is.len() <= 0x3_FFFF,
        super::btrun::regs_ok(c.m),
        B_END < c.blk.len(),
    ensures
        super::btsim::exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 == 3,
        r.1.fr == c.fr,
        r.1.blk == c.blk.update(B_END as int, c.m.x[11]),
        r.1.m.pc == q + 12,
        r.1.m.x == c.m.x.update(15, c.m.x[11]),
{
    let h = vs_head(q, min, max, sh);
    super::btrun::lemma_at(is, q, h, 8);
    super::btrun::lemma_s_str(is, c, mem, 11, B_END);
    let e1 = super::btsim::exec_b(is, c, mem, 1)->0;
    super::btrun::lemma_at(is, q, h, 9);
    super::btrun::lemma_s_ldr(is, e1, mem, 15, B_END);
    let e2 = super::btsim::exec_b(is, e1, mem, 1)->0;
    super::btrun::lemma_at(is, q, h, 10);
    super::btrun::lemma_s_b(is, e2, mem, q + 12);
    let e3 = super::btsim::exec_b(is, e2, mem, 1)->0;
    super::btrun::lemma_then(is, c, e1, e2, mem, 1, 1);
    super::btrun::lemma_then(is, c, e2, e3, mem, 2, 1);
    (3, e3)
}

/// [`vs_head`]'s words 12 to 18 at `q`, x15 the body's start: x14 the last
/// start (`pos - min`, wrapped past `2^63` below `min`); on at `sh` when
/// x14 wrapped or the start is above it, else at `q + 19`.
proof fn lemma_vs_last(is: Seq<Insn>, mem: super::btsim::BMem, c: super::btsim::Bm, q: int, min: u32, max: u32, sh: int)
    -> (r: (nat, super::btsim::Bm))
    requires
        at_code(is, q, vs_head(q, min, max, sh)),
        c.m.pc == q + 12,
        0 <= q,
        q + 19 <= is.len() <= 0x3_FFFF,
        0 <= sh < 0x4_0000,
        super::btrun::regs_ok(c.m),
        B_END < c.blk.len(),
        c.m.x[2] < 0x8000_0000_0000_0000,
        c.m.x[1] < 0x8000_0000_0000_0000,
        c.m.x[2] <= c.m.x[1],
        min < 0x1000,
    ensures
        super::btsim::exec_b(is, c, mem, r.0) == Some(r.1),
        1 <= r.0 <= 7,
        r.1.fr == c.fr,
        r.1.blk == c.blk.update(B_END as int, c.m.x[2]),
        super::btrun::regs_ok(r.1.m),
        forall|x: int| 0 <= x < 32 && x != 14 ==> #[trigger] r.1.m.x[x] == c.m.x[x],
        if c.m.x[2] < min as int || c.m.x[15] > c.m.x[2] - min as int {
            r.1.m.pc == sh
        } else {
            r.1.m.pc == q + 19 && r.1.m.x[14] == c.m.x[2] - min as int
        },
{
    let h = vs_head(q, min, max, sh);
    let pos = c.m.x[2];
    super::btrun::lemma_at(is, q, h, 12);
    super::btrun::lemma_s_str(is, c, mem, 2, B_END);
    let e1 = super::btsim::exec_b(is, c, mem, 1)->0;
    super::btrun::lemma_at(is, q, h, 13);
    super::btrun::lemma_s_ldr(is, e1, mem, 14, B_END);
    let e2 = super::btsim::exec_b(is, e1, mem, 1)->0;
    super::btrun::lemma_at(is, q, h, 14);
    super::btrecrun::lemma_s_subw(is, e2, mem, 14, 14, min);
    let e3 = super::btsim::exec_b(is, e2, mem, 1)->0;
    lemma_sub_wrap(pos, min as int);
    super::btrun::lemma_at(is, q, h, 15);
    super::btrun::lemma_s_cmpreg(is, e3, mem, 14, 1);
    let e4 = super::btsim::exec_b(is, e3, mem, 1)->0;
    super::btrun::lemma_at(is, q, h, 16);
    super::btrun::lemma_s_bc(is, e4, mem, Cond::Hi, sh);
    let e5 = super::btsim::exec_b(is, e4, mem, 1)->0;
    super::btrun::lemma_then(is, c, e1, e2, mem, 1, 1);
    super::btrun::lemma_then(is, c, e2, e3, mem, 2, 1);
    super::btrun::lemma_then(is, c, e3, e4, mem, 3, 1);
    super::btrun::lemma_then(is, c, e4, e5, mem, 4, 1);
    if pos < min as int {
        assert(e5.m.pc == sh);
        return (5, e5);
    }
    assert(e5.m.pc == q + 17);
    super::btrun::lemma_at(is, q, h, 17);
    super::btrun::lemma_s_cmpreg(is, e5, mem, 15, 14);
    let e6 = super::btsim::exec_b(is, e5, mem, 1)->0;
    super::btrun::lemma_at(is, q, h, 18);
    super::btrun::lemma_s_bc(is, e6, mem, Cond::Hi, sh);
    let e7 = super::btsim::exec_b(is, e6, mem, 1)->0;
    super::btrun::lemma_then(is, c, e5, e6, mem, 5, 1);
    super::btrun::lemma_then(is, c, e6, e7, mem, 6, 1);
    (7, e7)
}

/// [`vs_head`] at `q` run from `c`, x2 the position `cfg.pos` and the
/// floor word `v.floor`: with the body too short
/// (`spec_vlb::vlb_chars` below `min`), at `sh`; else at `q + 19`, x15
/// the body's start and x14 the last start. The result word holds the
/// position.
#[verifier::spinoff_prover]
proof fn lemma_vs_head_run(
    is: Seq<Insn>,
    mem: super::btsim::BMem,
    c: super::btsim::Bm,
    q: int,
    min: u32,
    max: u32,
    sh: int,
    v: crate::vm::spec::AttemptView<u8>,
    cfg: crate::vm::spec::Config,
) -> (r: (nat, super::btsim::Bm))
    requires
        at_code(is, q, vs_head(q, min, max, sh)),
        c.m.pc == q,
        0 <= q,
        q + 19 <= is.len() <= 0x3_FFFF,
        0 <= sh < 0x4_0000,
        super::btrun::regs_ok(c.m),
        c.m.x[1] == v.s.len(),
        v.s.len() < 0x8000_0000_0000_0000,
        c.m.x[2] == cfg.pos,
        0 <= cfg.pos <= v.s.len(),
        B_END < c.blk.len(),
        B_FLOOR < c.blk.len(),
        c.blk[B_FLOOR as int] == v.floor,
        0 <= v.floor < super::check::m64(),
        min < max < 0x1000,
    ensures
        super::btsim::exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        r.1.fr == c.fr,
        r.1.blk == c.blk.update(B_END as int, cfg.pos),
        super::btrun::regs_ok(r.1.m),
        forall|x: int| 0 <= x < 32 && x != 11 && x != 14 && x != 15 ==> #[trigger] r.1.m.x[x] == c.m.x[x],
        ({
            let chars = crate::vm::spec_vlb::vlb_chars(v, cfg, max as int);
            if chars < min as int {
                r.1.m.pc == sh
            } else {
                &&& r.1.m.pc == q + 19
                &&& r.1.m.x[15] == cfg.pos - chars
                &&& r.1.m.x[14] == cfg.pos - min as int
            }
        }),
{
    let h = vs_head(q, min, max, sh);
    let pos = cfg.pos;
    let fl = v.floor;
    let mx = max as int;
    let chars = crate::vm::spec_vlb::vlb_chars(v, cfg, mx);
    super::btrun::lemma_at(is, q, h, 0);
    super::btrun::lemma_s_ldr(is, c, mem, 11, B_FLOOR);
    let e1 = super::btsim::exec_b(is, c, mem, 1)->0;
    super::btrun::lemma_at(is, q, h, 1);
    super::btrun::lemma_s_cmpreg(is, e1, mem, 2, 11);
    let e2 = super::btsim::exec_b(is, e1, mem, 1)->0;
    super::btrun::lemma_at(is, q, h, 2);
    super::btrun::lemma_s_bc(is, e2, mem, Cond::Lo, q + 11);
    let e3 = super::btsim::exec_b(is, e2, mem, 1)->0;
    super::btrun::lemma_then(is, c, e1, e2, mem, 1, 1);
    super::btrun::lemma_then(is, c, e2, e3, mem, 2, 1);
    // At `q + 12`, x15 the body's start, x11 the floor.
    let (j12, e12) = if pos < fl {
        // Below the floor: no room, the start is the position.
        assert(e3.m.pc == q + 11);
        super::btrun::lemma_at(is, q, h, 11);
        super::btref::lemma_s_addimm(is, e3, mem, 15, 2, 0);
        let e4 = super::btsim::exec_b(is, e3, mem, 1)->0;
        vstd::arithmetic::div_mod::lemma_small_mod(pos as nat, super::check::m64() as nat);
        super::btrun::lemma_then(is, c, e3, e4, mem, 3, 1);
        assert(chars == 0);
        assert(e4.blk == c.blk);
        (4nat, e4)
    } else {
        assert(e3.m.pc == q + 3);
        super::btrun::lemma_at(is, q, h, 3);
        super::btrecrun::lemma_s_subw(is, e3, mem, 15, 2, max);
        let e4 = super::btsim::exec_b(is, e3, mem, 1)->0;
        lemma_sub_wrap(pos, mx);
        super::btrun::lemma_at(is, q, h, 4);
        super::btrun::lemma_s_cmpreg(is, e4, mem, 15, 1);
        let e5 = super::btsim::exec_b(is, e4, mem, 1)->0;
        super::btrun::lemma_at(is, q, h, 5);
        super::btrun::lemma_s_bc(is, e5, mem, Cond::Hi, q + 8);
        let e6 = super::btsim::exec_b(is, e5, mem, 1)->0;
        super::btrun::lemma_then(is, c, e3, e4, mem, 3, 1);
        super::btrun::lemma_then(is, c, e4, e5, mem, 4, 1);
        super::btrun::lemma_then(is, c, e5, e6, mem, 5, 1);
        if pos < mx {
            // The position below `max`: the start is the floor.
            assert(e6.m.pc == q + 8);
            let (j3, e9) = lemma_vs_floor(is, mem, e6, q, min, max, sh);
            super::btrun::lemma_then(is, c, e6, e9, mem, 6, j3);
            assert(chars == pos - fl);
            (9nat, e9)
        } else {
            assert(e6.m.pc == q + 6);
            super::btrun::lemma_at(is, q, h, 6);
            super::btrun::lemma_s_cmpreg(is, e6, mem, 11, 15);
            let e7 = super::btsim::exec_b(is, e6, mem, 1)->0;
            super::btrun::lemma_at(is, q, h, 7);
            super::btrun::lemma_s_bc(is, e7, mem, Cond::Ls, q + 12);
            let e8 = super::btsim::exec_b(is, e7, mem, 1)->0;
            super::btrun::lemma_then(is, c, e6, e7, mem, 6, 1);
            super::btrun::lemma_then(is, c, e7, e8, mem, 7, 1);
            if fl <= pos - mx {
                // `max` back is at or above the floor.
                assert(e8.m.pc == q + 12);
                assert(chars == mx);
                assert(e8.blk == c.blk);
                (8nat, e8)
            } else {
                // The floor is above `max` back: the start is the floor.
                assert(e8.m.pc == q + 8);
                let (j3, e11) = lemma_vs_floor(is, mem, e8, q, min, max, sh);
                super::btrun::lemma_then(is, c, e8, e11, mem, 8, j3);
                assert(chars == pos - fl);
                (11nat, e11)
            }
        }
    };
    assert(e12.m.pc == q + 12);
    assert(e12.m.x[15] == pos - chars);
    assert(e12.m.x[2] == pos && e12.m.x[1] == c.m.x[1]);
    assert(super::btrun::regs_ok(e12.m));
    let (j7, e) = lemma_vs_last(is, mem, e12, q, min, max, sh);
    super::btrun::lemma_then(is, c, e12, e, mem, j12, j7);
    assert(e.blk =~= c.blk.update(B_END as int, pos));
    (j12 + j7, e)
}

/// `spec::vm_run_cs` at a variable-length lookbehind's `LookStart` in a
/// program whose verbs are `spec::rv_verbs`': `spec_vlb::vlb_step`'s,
/// for its two steps' fuel (`spec_vlb::lemma_run_cv_vlb_start`'s `cs`
/// twin).
pub(crate) proof fn lemma_run_cs_vlb_start(
    p: Program<u8>,
    l: super::btsim::BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    mem: super::btsim::BMem,
    c: crate::vm::spec::Config,
    stack: Seq<crate::vm::spec::ChoiceC>,
    k: nat,
)
    requires
        crate::vm::spec_vlb::look_v_at(p, c.pc),
        crate::vm::spec::rv_verbs(p),
        crate::vm::spec::no_mark(p),
    ensures
        super::btnative::run_t(p, l, v, mem, c, stack, k + 2) == match crate::vm::spec_vlb::vlb_step(p, v, c, stack) {
            crate::vm::spec::GroupNext::Go(n, st) => super::btnative::run_t(p, l, v, mem, n, st, k),
            crate::vm::spec::GroupNext::Back(st) => super::btnative::back_t(p, l, v, mem, st, k),
            crate::vm::spec::GroupNext::Stuck => None,
        },
{
    crate::vm::spec_vlb::lemma_look_v_apart(p, c.pc);
    reveal(crate::vm::spec_vlb::vlb_extra);
    reveal(crate::vm::spec_napl::napl_step);
    assert(crate::vm::spec::group_step(p, v, c, stack) is Stuck);
    assert(crate::vm::spec::cond_step(p, v, c, stack) is Stuck);
    assert(crate::vm::spec_napl::napl_step(p, v, c, stack) is Stuck);
    assert(crate::vm::spec_vlb::vlb_cost(p, c, stack) == 2);
    // BT-scs: a lookbehind's start steps no scan_substring.
    crate::vm::spec_scs::lemma_scs_other(p, v, c, stack);
    crate::vm::spec_scs::lemma_scs_run_csm_stuck(p, l.ctx, v, mem.last, c, stack);
    crate::vm::spec_csm::lemma_run_csm_napl(p, l.ctx, v, mem.last, c, stack, k);
}

/// `spec_vlb::vlb_step` at a variable-length lookbehind's `LookStart`.
pub(crate) proof fn lemma_vlb_step_start(
    p: Program<u8>,
    v: crate::vm::spec::AttemptView<u8>,
    c: crate::vm::spec::Config,
    stack: Seq<crate::vm::spec::ChoiceC>,
)
    requires
        crate::vm::spec_vlb::look_v_at(p, c.pc),
        !p.utf,
    ensures
        ({
            let chars = crate::vm::spec_vlb::vlb_chars(v, c, crate::vm::spec_vlb::behind_max(p, c.pc));
            let min = crate::vm::spec_vlb::behind_min(p, c.pc);
            crate::vm::spec_vlb::vlb_step(p, v, c, stack) == if chars < min {
                if p.insts@[c.pc]->LookStart_look.negated {
                    crate::vm::spec::GroupNext::Go(
                        crate::vm::spec::moved(c, p.insts@[c.pc]->LookStart_end as int + 1, c.pos),
                        stack,
                    )
                } else {
                    crate::vm::spec::GroupNext::Back(stack)
                }
            } else {
                crate::vm::spec::GroupNext::Go(
                    crate::vm::spec::moved(c, c.pc + 1, c.pos - chars),
                    crate::vm::spec_vlb::push_retry(
                        stack.push(crate::vm::spec::ChoiceC::Mark(c, crate::vm::spec::MarkKind::Look)),
                        c,
                        c.pos - chars,
                        chars - min,
                    ),
                )
            }
        }),
{
    reveal(crate::vm::spec_vlb::vlb_step);
    crate::vm::spec_vlbu::lemma_vlb_walk_def(p, v, c, crate::vm::spec_vlb::behind_max(p, c.pc));
}

/// A variable-length lookbehind's `LookStart` ([`own_v`]) has its layout
/// facts: [`lemma_vstart_step`]'s use of `btsim::inst_ok`, on a prover of
/// its own (headroom).
#[verifier::spinoff_prover]
proof fn lemma_vstart_ok(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        super::btsim::inst_ok(p, l, k),
        own_v(p, l, k),
        p.insts@[k] is LookStart,
    ensures
        // `btnapl::start_ok`'s arm (BT-vlb-u).
        v_ok(p, l, k),
{
    reveal(super::btsim::inst_ok);
    assert(super::btnapl::start_ok(p, l, k));
}

/// [`vstart_insns`] of the `LookStart` at `k` at `q`, its operands
/// [`vbody_insns`]' (without the bail class its template, with it past
/// the guard, BT-vlb-u).
pub(crate) open spec fn vstart_k(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    match p.insts@[k] {
        Inst::LookStart { look, end, .. } => match look.kind {
            LookKind::Behind { min, max } => vstart_insns(
                q,
                l,
                l.site[k],
                l.site[end as int],
                min,
                max,
                vno(p, l, k),
                l.heads[k + 1],
            ),
            _ => seq![],
        },
        _ => seq![],
    }
}

/// A variable-length lookbehind's `LookStart` ([`own_v`]) past its head's
/// charge: a step of the relation standing for its run
/// (`spec::vm_run_cs`, through `spec_vlb::vlb_step`). With the bail class
/// (BT-vlb-u) its guard runs first (`btvlbu::lemma_vguard_run`): it bails,
/// or the step's window is below 0x80 (`spec_vlbu::vlb_window`), which
/// with the reads of where it lands keeps the read set
/// (`btvlbu::lemma_vstart_reads`).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_vstart_step(
    is: Seq<Insn>,
    mem: super::btsim::BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    c: super::btsim::Bm,
    cfg: crate::vm::spec::Config,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
) -> (w: super::btnative::Way)
    requires
        super::btsim::bt_code(is, p, l),
        super::btnative::at_body(c, mem, p, l, v, cfg, st, f),
        own_v(p, l, cfg.pc),
        p.insts@[cfg.pc] is LookStart,
    ensures
        super::btnative::way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
{
    use super::btnative::{Nx, Way};
    let k = cfg.pc;
    let q0 = c.m.pc;
    super::btnative::lemma_body_code(is, p, l, k);
    assert(super::btsim::inst_ok(p, l, k));
    lemma_vstart_ok(p, l, k);
    lemma_vlb_at(p, k);
    assert(super::btsim::body_insns(p, l, k, q0) == vbody_insns(p, l, k, q0));
    assert(is.len() <= 0x3_FFFF);
    super::btrun::lemma_snap_len(0, nv(l));
    if !l.bail {
        assert(vbody_insns(p, l, k, q0) == vstart_k(p, l, k, q0));
        return lemma_vstart_at(is, mem, p, l, v, c, cfg, st, f);
    }
    if let Inst::LookStart { look, end, .. } = p.insts@[k] {
        if let LookKind::Behind { min, max } = look.kind {
            let n = l.ncl;
            let e = end as int;
            let gl = super::btvlbu::vguard_len(max as int, n);
            let no = vno(p, l, k);
            let next = l.heads[k + 1];
            let g = super::btvlbu::vguard_insns(q0, max, n);
            let vs = vstart_insns(q0 + gl, l, l.site[k], l.site[e], min, max, no, next);
            reveal(super::btvlbu::vstartu_insns);
            assert(vbody_insns(p, l, k, q0) == g + vs);
            assert(vs == vstart_k(p, l, k, q0 + gl));
            super::btvlbu::lemma_vguard(q0, max, n);
            lemma_vstart_len(q0 + gl, l, l.site[k], l.site[e], min, max, no, next);
            lemma_at_code_split(is, q0, g, vs);
            assert(super::btsim::bt_code_u(is, p, l));
            assert(c.blk[B_FLOOR as int] == v.floor);
            let (jg, c0) = super::btvlbu::lemma_vguard_run(is, c, mem, n, max, q0);
            if c0.m.pc == super::btsim::b3_pc() {
                assert(c0.blk == c.blk);
                return Way { j: jg, e: c0, nx: Nx::B3 };
            }
            // Past the guard: the unit at the position and the `max`
            // before it below 0x80.
            let pos = cfg.pos;
            assert forall|i: int| pos - max <= i <= pos implies 0 <= i < v.s.len() && (#[trigger] v.s[i]) < 0x80 by {
                let uu = mem.subj[i] as int;
                assert(0 <= uu < 256);
                assert(!super::btsim::in_b(l, uu));
            }
            assert(forall|i: int| pos - max <= i < pos ==> (#[trigger] v.s[i]) < 0x80);
            assert(v.s[pos] < 0x80);
            super::btvlbu::lemma_vguard_window(p, v, cfg);
            super::btvlbu::lemma_kc_body(c0, c, mem, p, l, v, cfg, st, f);
            let w2 = lemma_vstart_at(is, mem, p, l, v, c0, cfg, st, f);
            // The reads of where it lands give the step's (BT-vlb-u part c).
            if !(w2.nx is Bail || w2.nx is B3) && super::btnative::nx_reads(p, v, w2.nx) {
                super::btvlbu::lemma_vstart_reads(p, v, cfg, st, f);
            }
            return super::btnative::lemma_way_after(
                is,
                mem,
                p,
                l,
                v,
                c,
                c0,
                jg,
                w2,
                super::btnative::run_t(p, l, v, mem, cfg, st, f),
            );
        }
    }
    Way { j: 0, e: c, nx: Nx::Bail }
}

/// [`vstart_insns`] at `q` in its parts ([`vs_head`], the two pushes,
/// [`vs_mid`], [`vs_tail`] and its branch on), for [`lemma_vstart_at`]
/// on a prover of its own (headroom, BT-vlb-u).
#[verifier::spinoff_prover]
proof fn lemma_vstart_parts(is: Seq<Insn>, q: int, l: BtLay, ms: int, rs_: int, min: u32, max: u32, no: int, next: int)
    requires
        0 <= nv(l),
        at_code(is, q, vstart_insns(q, l, ms, rs_, min, max, no, next)),
    ensures
        ({
            let pl = push_len(l);
            let p0 = q + 19 + pl;
            let t = p0 + 9 + pl;
            let sh = p0 + 10 + pl;
            &&& q + vstart_len(l) <= is.len()
            &&& at_code(is, q, vs_head(q, min, max, sh))
            &&& at_code(is, q + 19, push_insns(q + 19, ms, l))
            &&& at_code(is, p0, vs_mid(p0, next))
            &&& at_code(is, p0 + 9, push_insns(p0 + 9, rs_, l))
            &&& at_code(is, t, vs_tail(t, next, no))
            &&& at_code(is, t, seq![b_to(t, next)])
        }),
{
    let pl = push_len(l);
    let p0 = q + 19 + pl;
    let t = p0 + 9 + pl;
    let sh = p0 + 10 + pl;
    let body = vstart_insns(q, l, ms, rs_, min, max, no, next);
    reveal(vstart_insns);
    lemma_vstart_len(q, l, ms, rs_, min, max, no, next);
    let a = vs_head(q, min, max, sh);
    let b = push_insns(q + 19, ms, l);
    let m = vs_mid(p0, next);
    let d = push_insns(p0 + 9, rs_, l);
    let tl = vs_tail(t, next, no);
    assert(body == a + b + m + d + tl);
    lemma_at_code_split(is, q, a + b + m + d, tl);
    lemma_at_code_split(is, q, a + b + m, d);
    lemma_at_code_split(is, q, a + b, m);
    lemma_at_code_split(is, q, a, b);
    super::btrun::lemma_at(is, t, tl, 0);
}

/// [`lemma_vstart_step`] from `c` at [`vstart_k`]'s words (at the
/// head's charge's end without the bail class, past the guard with it):
/// `c` meets `btnative::at_body` but for its place
/// (`btvlbu::lemma_kc_body` past the guard). The premises name only
/// what the proof reads, for headroom (BT-vlb-u).
#[verifier::spinoff_prover]
proof fn lemma_vstart_at(
    is: Seq<Insn>,
    mem: super::btsim::BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    c: super::btsim::Bm,
    cfg: crate::vm::spec::Config,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
) -> (w: super::btnative::Way)
    requires
        super::btsim::bt_code(is, p, l),
        super::btnative::rel_core(c, mem, p, l, v, st),
        0 <= cfg.pc < p.insts@.len(),
        c.m.x[2] == cfg.pos,
        0 <= cfg.pos <= v.s.len(),
        super::btrun::vars_enc(c.blk, l, cfg),
        super::check::w32(c.m.x[8]) + l.pre[cfg.pc] <= f,
        own_v(p, l, cfg.pc),
        p.insts@[cfg.pc] is LookStart,
        0 <= c.m.pc,
        at_code(is, c.m.pc, vstart_k(p, l, cfg.pc, c.m.pc)),
    ensures
        super::btnative::way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        // BT-vlb-u: where it lands, for the read set.
        !(w.nx is Bail) ==> w.nx == super::btvlbu::vlb_nx(p, v, cfg, st, f),
{
    use super::btnative::{Nx, Way, rel_core};
    // BT-mark part 3: no mark-setting verb (`spec_csm::csm_nv`).
    super::btsim::lemma_code_no_mark(is, p, l);
    let k = cfg.pc;
    let q = c.m.pc;
    super::btnative::lemma_body_code(is, p, l, k);
    super::btnative::lemma_charges(p, l, k);
    assert(super::btsim::inst_ok(p, l, k));
    lemma_vstart_ok(p, l, k);
    lemma_vlb_at(p, k);
    reveal(v_verbs);
    crate::vm::spec_vlb::lemma_look_v_apart(p, k);
    super::btnapl::lemma_next_chg(p, l, k);
    super::btrun::lemma_snap_len(0, nv(l));
    assert(is.len() <= 0x3_FFFF);
    if let Inst::LookStart { look, end, .. } = p.insts@[k] {
        if let LookKind::Behind { min, max } = look.kind {
            let e = end as int;
            let ms = l.site[k];
            let rs_ = l.site[e];
            let no = vno(p, l, k);
            let next = l.heads[k + 1];
            let pl = push_len(l);
            let p0 = q + 19 + pl;
            let t = p0 + 9 + pl;
            let sh = p0 + 10 + pl;
            let body = vstart_insns(q, l, ms, rs_, min, max, no, next);
            assert(vstart_k(p, l, k, q) == body);
            lemma_vstart_parts(is, q, l, ms, rs_, min, max, no, next);
            assert(super::btsim::bt_code_u(is, p, l));
            assert(super::btrun::place(no)) by {
                if look.negated {
                    assert(0 <= e + 1 < p.insts@.len());
                }
            }
            assert(c.blk[B_FLOOR as int] == v.floor);
            let (j1, d1) = lemma_vs_head_run(is, mem, c, q, min, max, sh, v, cfg);
            let chars = crate::vm::spec_vlb::vlb_chars(v, cfg, max as int);
            assert(d1.blk == c.blk.update(B_END as int, cfg.pos));
            assert(rel_core(d1, mem, p, l, v, st));
            assert(super::btrun::vars_enc(d1.blk, l, cfg));
            // The state model, past the second charge.
            if f >= 2 {
                lemma_run_cs_vlb_start(p, l, v, mem, cfg, st, (f - 2) as nat);
                lemma_vlb_step_start(p, v, cfg, st);
                assert((f - 2) as nat + 2 == f);
                super::btvlbu::lemma_vstart_nx(p, v, cfg, st, f);
            }
            if chars < min as int {
                // Too short: a call charged, on at `no`.
                assert(d1.m.pc == sh);
                if look.negated {
                    super::btnapl::lemma_next_chg(p, l, e);
                }
                let w2 = lemma_vs_short(is, mem, p, l, v, d1, cfg, st, f, t, no);
                return super::btnative::lemma_way_after(
                    is,
                    mem,
                    p,
                    l,
                    v,
                    c,
                    d1,
                    j1,
                    w2,
                    super::btnative::run_t(p, l, v, mem, cfg, st, f),
                );
            }
            assert(d1.m.pc == q + 19);
            let w2 = lemma_vs_on(is, mem, p, l, v, d1, cfg, st, f);
            return super::btnative::lemma_way_after(
                is,
                mem,
                p,
                l,
                v,
                c,
                d1,
                j1,
                w2,
                super::btnative::run_t(p, l, v, mem, cfg, st, f),
            );
        }
    }
    Way { j: 0, e: c, nx: Nx::Bail }
}

/// [`lemma_vstart_step`] past [`vs_head`] with the body too short, at `d`
/// (`sh`, [`vs_tail`] at `t`): a call charged, then on at `no`, past the
/// `LookEnd` for a negative lookbehind, backtracking for a positive one.
#[verifier::spinoff_prover]
proof fn lemma_vs_short(
    is: Seq<Insn>,
    mem: super::btsim::BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    d: super::btsim::Bm,
    cfg: crate::vm::spec::Config,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
    t: int,
    no: int,
) -> (w: super::btnative::Way)
    requires
        super::btsim::bt_code(is, p, l),
        p.insts@[cfg.pc] is LookStart,
        no == vno(p, l, cfg.pc),
        ({
            let k = cfg.pc;
            let e = p.insts@[k]->LookStart_end as int;
            let neg = p.insts@[k]->LookStart_look.negated;
            &&& d.m.pc == t + 1
            &&& 0 <= t
            &&& t + 4 <= is.len() <= 0x3_FFFF
            &&& at_code(is, t, vs_tail(t, l.heads[k + 1], no))
            &&& super::btrun::place(no)
            &&& super::btnative::rel_core(d, mem, p, l, v, st)
            &&& d.m.x[2] == cfg.pos
            &&& 0 <= cfg.pos <= v.s.len()
            &&& super::btrun::vars_enc(d.blk, l, cfg)
            &&& super::check::w32(d.m.x[8]) + 1 <= f
            &&& neg ==> 0 <= e + 1 < p.insts@.len() && l.chg[e + 1] > 0
            &&& f >= 2 ==> super::btnative::run_t(p, l, v, mem, cfg, st, f) == if neg {
                super::btnative::run_t(p, l, v, mem, crate::vm::spec::moved(cfg, e + 1, cfg.pos), st, (f - 2) as nat)
            } else {
                super::btnative::back_t(p, l, v, mem, st, (f - 2) as nat)
            }
        }),
    ensures
        super::btnative::way_ok(is, mem, p, l, v, d, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        // BT-vlb-u: where it lands (`btvlbu::vlb_nx`).
        !(w.nx is Bail) ==> f >= 2 && w.nx == if p.insts@[cfg.pc]->LookStart_look.negated {
            super::btnative::Nx::Head(
                crate::vm::spec::moved(cfg, p.insts@[cfg.pc]->LookStart_end as int + 1, cfg.pos),
                st,
                (f - 2) as nat,
            )
        } else {
            super::btnative::Nx::Back(st, (f - 2) as nat)
        },
{
    use super::btnative::{Nx, Way, at_back, at_head, rel_core};
    let k = cfg.pc;
    let e = p.insts@[k]->LookStart_end as int;
    let sh = t + 1;
    let tl = vs_tail(t, l.heads[k + 1], no);
    assert(super::btsim::bt_code_u(is, p, l));
    assert(super::btrun::place(bail_pc()));
    super::btrun::lemma_at(is, t, tl, 1);
    super::btrun::lemma_at(is, t, tl, 2);
    super::btrun::lemma_at(is, t, tl, 3);
    let ch = super::btsim::chg_insns(sh, 1);
    assert(at_code(is, sh, ch)) by {
        assert forall|i: int| 0 <= i < ch.len() implies #[trigger] is[sh + i] == ch[i] by {
            assert(is[sh + i] == tl[1 + i]);
        }
    }
    let (j2, d2) = super::btrun::lemma_charge(is, d, mem, sh, 1);
    if d2.m.pc == bail_pc() {
        return Way { j: j2, e: d2, nx: Nx::Bail };
    }
    super::btrun::lemma_s_b(is, d2, mem, no);
    let d3 = super::btsim::exec_b(is, d2, mem, 1)->0;
    super::btrun::lemma_then(is, d, d2, d3, mem, j2, 1);
    assert(f >= 2);
    vstd::arithmetic::div_mod::lemma_small_mod(d2.m.x[8] as nat, 0x1_0000_0000nat);
    let f2 = (f - 2) as nat;
    assert(rel_core(d3, mem, p, l, v, st));
    if p.insts@[k]->LookStart_look.negated {
        let n2 = crate::vm::spec::moved(cfg, e + 1, cfg.pos);
        super::btnative::lemma_moved_vars(d3.blk, l, cfg, e + 1, cfg.pos);
        assert(at_head(d3, mem, p, l, v, n2, st, f2));
        Way { j: j2 + 1, e: d3, nx: Nx::Head(n2, st, f2) }
    } else {
        assert(at_back(d3, mem, p, l, v, st, f2));
        Way { j: j2 + 1, e: d3, nx: Nx::Back(st, f2) }
    }
}

/// [`vs_mid`]'s move of x2 to the body's start `start` (x15) through the
/// result word, from its third word at `p0 + 2`: seven steps on, at `next`
/// when `start` is at or above x14, else at `p0 + 9`. On a prover of its
/// own, apart from [`lemma_vs_on`] (BT-mark part 2 headroom).
#[verifier::spinoff_prover]
proof fn lemma_vs_move(
    is: Seq<Insn>,
    mem: super::btsim::BMem,
    c: super::btsim::Bm,
    p0: int,
    next: int,
    start: int,
) -> (d: super::btsim::Bm)
    requires
        at_code(is, p0, vs_mid(p0, next)),
        c.m.pc == p0 + 2,
        0 <= p0,
        p0 + 9 <= is.len() <= 0x3_FFFF,
        super::btrun::place(next),
        super::btrun::regs_ok(c.m),
        c.m.x[15] == start,
        0 <= start <= c.m.x[1],
        0 <= B_END < c.blk.len(),
    ensures
        super::btsim::exec_b(is, c, mem, 7) == Some(d),
        super::btrun::regs_ok(d.m),
        d.m.x[2] == start,
        forall|r: int| 0 <= r < 32 && r != 2 && r != 11 ==> #[trigger] d.m.x[r] == c.m.x[r],
        d.blk == c.blk.update(B_END as int, start),
        d.fr == c.fr,
        d.m.pc == if start >= c.m.x[14] {
            next
        } else {
            p0 + 9
        },
{
    use super::btrun::{lemma_at, lemma_s_bc, lemma_then};
    use super::btsim::exec_b;
    let mid = vs_mid(p0, next);
    assert(super::btrun::place(bail_pc()));
    lemma_at(is, p0, mid, 2);
    super::btref::lemma_s_addimm(is, c, mem, 11, 15, 0);
    let d3 = exec_b(is, c, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod(start as nat, super::check::m64() as nat);
    lemma_at(is, p0, mid, 3);
    super::btrun::lemma_s_str(is, d3, mem, 11, B_END);
    let d4 = exec_b(is, d3, mem, 1)->0;
    lemma_at(is, p0, mid, 4);
    super::btrun::lemma_s_ldr(is, d4, mem, 2, B_END);
    let d5 = exec_b(is, d4, mem, 1)->0;
    lemma_at(is, p0, mid, 5);
    super::btrun::lemma_s_cmp21(is, d5, mem);
    let d6 = exec_b(is, d5, mem, 1)->0;
    lemma_at(is, p0, mid, 6);
    lemma_s_bc(is, d6, mem, Cond::Hi, bail_pc());
    let d7 = exec_b(is, d6, mem, 1)->0;
    lemma_at(is, p0, mid, 7);
    super::btrun::lemma_s_cmpreg(is, d7, mem, 2, 14);
    let d8 = exec_b(is, d7, mem, 1)->0;
    lemma_at(is, p0, mid, 8);
    lemma_s_bc(is, d8, mem, Cond::Hs, next);
    let d9 = exec_b(is, d8, mem, 1)->0;
    lemma_then(is, c, d3, d4, mem, 1, 1);
    lemma_then(is, c, d4, d5, mem, 2, 1);
    lemma_then(is, c, d5, d6, mem, 3, 1);
    lemma_then(is, c, d6, d7, mem, 4, 1);
    lemma_then(is, c, d7, d8, mem, 5, 1);
    lemma_then(is, c, d8, d9, mem, 6, 1);
    d9
}

/// [`lemma_vstart_step`] past [`vs_head`] with the body long enough, at
/// `d` (x15 the body's start, x14 the last start): the mark pushed, the
/// second call charged, x2 moved to the start, the retry frame pushed with
/// a shorter length left, then on into the body.
#[verifier::spinoff_prover]
proof fn lemma_vs_on(
    is: Seq<Insn>,
    mem: super::btsim::BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    d: super::btsim::Bm,
    cfg: crate::vm::spec::Config,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
) -> (w: super::btnative::Way)
    requires
        super::btsim::bt_code(is, p, l),
        p.insts@[cfg.pc] is LookStart,
        v_ok(p, l, cfg.pc),
        vlb_at(p, cfg.pc),
        crate::vm::spec_vlb::look_v_at(p, cfg.pc),
        crate::vm::spec::rv_verbs(p),
        l.chg[cfg.pc + 1] > 0,
        ({
            let k = cfg.pc;
            let e = p.insts@[k]->LookStart_end as int;
            let min = crate::vm::spec_vlb::behind_min(p, k);
            let max = crate::vm::spec_vlb::behind_max(p, k);
            let chars = crate::vm::spec_vlb::vlb_chars(v, cfg, max);
            let q = d.m.pc - 19;
            let pl = push_len(l);
            let p0 = q + 19 + pl;
            let next = l.heads[k + 1];
            &&& 0 <= q
            &&& p0 + 13 + pl <= is.len() <= 0x3_FFFF
            &&& at_code(is, q + 19, push_insns(q + 19, l.site[k], l))
            &&& at_code(is, p0, vs_mid(p0, next))
            &&& at_code(is, p0 + 9, push_insns(p0 + 9, l.site[e], l))
            &&& at_code(is, p0 + 9 + pl, seq![b_to(p0 + 9 + pl, next)])
            &&& super::btrun::place(next)
            &&& super::btnative::rel_core(d, mem, p, l, v, st)
            &&& d.m.x[2] == cfg.pos
            &&& 0 <= cfg.pos <= v.s.len()
            &&& super::btrun::vars_enc(d.blk, l, cfg)
            &&& min <= chars
            &&& d.m.x[15] == cfg.pos - chars
            &&& d.m.x[14] == cfg.pos - min
            &&& super::check::w32(d.m.x[8]) + 1 <= f
            &&& f >= 2 ==> super::btnative::run_t(p, l, v, mem, cfg, st, f) == super::btnative::run_t(
                p,
                l,
                v,
                mem,
                crate::vm::spec::moved(cfg, k + 1, cfg.pos - chars),
                crate::vm::spec_vlb::push_retry(
                    st.push(crate::vm::spec::ChoiceC::Mark(cfg, crate::vm::spec::MarkKind::Look)),
                    cfg,
                    cfg.pos - chars,
                    chars - min,
                ),
                (f - 2) as nat,
            )
        }),
    ensures
        super::btnative::way_ok(is, mem, p, l, v, d, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        // BT-vlb-u: where it lands (`btvlbu::vlb_nx`).
        !(w.nx is Bail) ==> f >= 2 && ({
            let chars = crate::vm::spec_vlb::vlb_chars(v, cfg, crate::vm::spec_vlb::behind_max(p, cfg.pc));
            w.nx == super::btnative::Nx::Head(
                crate::vm::spec::moved(cfg, cfg.pc + 1, cfg.pos - chars),
                crate::vm::spec_vlb::push_retry(
                    st.push(crate::vm::spec::ChoiceC::Mark(cfg, crate::vm::spec::MarkKind::Look)),
                    cfg,
                    cfg.pos - chars,
                    chars - crate::vm::spec_vlb::behind_min(p, cfg.pc),
                ),
                (f - 2) as nat,
            )
        }),
{
    use super::btnative::{Nx, Way, at_head, rel_core};
    use super::btrun::{lemma_at, lemma_s_bc, lemma_then};
    use super::btsim::exec_b;
    use crate::vm::spec::{ChoiceC, MarkKind, moved};
    let k = cfg.pc;
    let e = p.insts@[k]->LookStart_end as int;
    let min = crate::vm::spec_vlb::behind_min(p, k);
    let max = crate::vm::spec_vlb::behind_max(p, k);
    let chars = crate::vm::spec_vlb::vlb_chars(v, cfg, max);
    let q = d.m.pc - 19;
    let pl = push_len(l);
    let p0 = q + 19 + pl;
    let next = l.heads[k + 1];
    let start = cfg.pos - chars;
    let left = chars - min;
    let mid = vs_mid(p0, next);
    assert(super::btsim::bt_code_u(is, p, l));
    assert(super::btrun::place(bail_pc()));
    assert(0 <= start <= cfg.pos);
    // The mark (BT-link S2: no variable-length lookbehind beside
    // recursion).
    if l.rec {
        super::btrecurse::lemma_rec_vfree(is, p, l, cfg.pc);
    }
    let (j1, d1) = super::btgroup::lemma_push_mark(is, mem, p, l, v, d, cfg, st, MarkKind::Look, q + 19);
    if d1.m.pc == bail_pc() {
        return Way { j: j1, e: d1, nx: Nx::Bail };
    }
    let st1 = st.push(ChoiceC::Mark(cfg, MarkKind::Look));
    // The second call.
    let ch = super::btsim::chg_insns(p0, 1);
    assert(at_code(is, p0, ch)) by {
        assert forall|i: int| 0 <= i < ch.len() implies #[trigger] is[p0 + i] == ch[i] by {
            lemma_at(is, p0, mid, i);
        }
    }
    let (j2, d2) = super::btrun::lemma_charge(is, d1, mem, p0, 1);
    lemma_then(is, d, d1, d2, mem, j1, j2);
    if d2.m.pc == bail_pc() {
        return Way { j: j1 + j2, e: d2, nx: Nx::Bail };
    }
    assert(f >= 2);
    vstd::arithmetic::div_mod::lemma_small_mod(d2.m.x[8] as nat, 0x1_0000_0000nat);
    let f2 = (f - 2) as nat;
    // x2 to the start, through the result word (on a prover of its own,
    // BT-mark part 2 headroom).
    let j0 = j1 + j2;
    let d9 = lemma_vs_move(is, mem, d2, p0, next, start);
    lemma_then(is, d, d2, d9, mem, j0, 7);
    assert(d9.m.x[2] == start);
    assert(d9.blk == d.blk.update(B_END as int, start));
    let n2 = moved(cfg, k + 1, start);
    super::btnative::lemma_moved_vars(d9.blk, l, cfg, k + 1, start);
    assert(super::btrun::vars_enc(d9.blk, l, cfg));
    assert(rel_core(d9, mem, p, l, v, st1));
    if left <= 0 {
        // No shorter length: on into the body.
        assert(d9.m.pc == next);
        assert(crate::vm::spec_vlb::push_retry(st1, cfg, start, left) == st1);
        assert(at_head(d9, mem, p, l, v, n2, st1, f2));
        return Way { j: j0 + 7, e: d9, nx: Nx::Head(n2, st1, f2) };
    }
    // The retry frame.
    assert(d9.m.pc == p0 + 9);
    assert(own_v(p, l, e));
    let y = moved(cfg, -2 - k, start);
    super::btnative::lemma_moved_vars(d9.blk, l, cfg, -2 - k, start);
    let (j3, d10) = lemma_push_retry(is, mem, p, l, v, d9, y, left, st1, e, p0 + 9);
    lemma_then(is, d, d9, d10, mem, j0 + 7, j3);
    if d10.m.pc == bail_pc() {
        return Way { j: j0 + 7 + j3, e: d10, nx: Nx::Bail };
    }
    let st2 = st1.push(ChoiceC::Rep(y, left));
    assert(crate::vm::spec_vlb::push_retry(st1, cfg, start, left) == st2);
    lemma_at(is, p0 + 9 + pl, seq![b_to(p0 + 9 + pl, next)], 0);
    super::btrun::lemma_s_b(is, d10, mem, next);
    let d11 = exec_b(is, d10, mem, 1)->0;
    lemma_then(is, d, d10, d11, mem, j0 + 7 + j3, 1);
    assert(at_head(d11, mem, p, l, v, n2, st2, f2));
    Way { j: j0 + 7 + j3 + 1, e: d11, nx: Nx::Head(n2, st2, f2) }
}

// ---- JS3': the `LookEnd` ----

/// A frame of a layout with no closed marker: its site is at or above
/// `l0` exactly when it is a choice point `spec::top_mark` stops at (a
/// lookaround's mark, `btsim::marks_ok`).
proof fn lemma_vframe_kind(fr: Seq<int>, b: int, p: Program<u8>, l: BtLay, ch: crate::vm::spec::ChoiceC)
    requires
        super::btnative::frame_enc(fr, b, p, l, ch),
        super::btsim::marks_ok(p, l),
        !l.napl,
        forall|s: int| 0 <= s < nsites(l) ==> 0 <= #[trigger] l.sitek[s] < p.insts@.len(),
    ensures
        fr[b] < l.l0 ==> crate::vm::spec::passed(ch, true),
        fr[b] >= l.l0 ==> ch is Mark && !crate::vm::spec::passed(ch, true),
{
    // BT-scs: no scan_substring's mark without the flags.
    reveal(super::btscs::scs_mark);
    let s = fr[b];
    assert(0 <= s < nsites(l));
    assert(0 <= l.sitek[s] < p.insts@.len());
    match ch {
        crate::vm::spec::ChoiceC::Mark(y, kind) => {
            assert(!super::btnapl::closed_fr(l, ch));
            assert(y.pc == l.sitek[s]);
            if kind is Look {
                assert(crate::vm::spec::look_gc_at(p, y.pc) || super::btnapl::napl_at(p, l, y.pc));
                if super::btnapl::napl_at(p, l, y.pc) {
                    lemma_vlb_at(p, y.pc);
                }
                assert(p.insts@[y.pc] is LookStart);
            }
        },
        crate::vm::spec::ChoiceC::Rep(y, aux) => {
            if y.pc < 0 {
                assert(retry_enc(fr, b, p, l, y, aux));
            }
        },
        _ => {},
    }
}

/// [`vend_insns`]' scan over the frames `0..i` of `st` from its loop head
/// at `q + 1`: `spec::top_mark(.., true)`'s search. At the bail exit when
/// it finds no mark or one whose site is not `ms`; else at `q + 11`
/// popped down to that mark, x16 its frame.
#[verifier::spinoff_prover]
proof fn lemma_vscan(
    is: Seq<Insn>,
    c: super::btsim::Bm,
    mem: super::btsim::BMem,
    p: Program<u8>,
    l: BtLay,
    st: Seq<crate::vm::spec::ChoiceC>,
    q: int,
    i: int,
    ms: int,
    ok: int,
    back: int,
) -> (r: (nat, super::btsim::Bm, int))
    requires
        at_code(is, q, vend_head(q, l, ms, ok)),
        8 <= q,
        q + 16 <= is.len() <= 0x3_FFFF,
        st.len() < 0x1000_0000_0000_0000,
        c.m.pc == q + 1,
        super::btrun::regs_ok(c.m),
        super::btnative::stack_enc(c.fr, p, l, st),
        forall|w: int| 0 <= w < c.fr.len() ==> 0 <= #[trigger] c.fr[w] < super::check::m64(),
        super::btsim::marks_ok(p, l),
        !l.napl,
        forall|s: int| 0 <= s < nsites(l) ==> 0 <= #[trigger] l.sitek[s] < p.insts@.len(),
        nsites(l) <= 255,
        1 <= nv(l) <= super::btenc::MAX_VARS,
        0 <= l.l0 < 0x100,
        0 <= ms < 0x100,
        0 <= i <= st.len(),
        c.m.x[6] == mem.frames + 8 * (i * super::btnative::fw_l(l)),
        c.m.x[4] == mem.frames,
        0x10000 <= mem.frames,
        mem.frames + 8 * (st.len() * super::btnative::fw_l(l)) < super::check::m64(),
        c.m.x[14] == super::btnapl::negw(st.len() - i),
    ensures
        super::btsim::exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        r.1.blk == c.blk && r.1.fr == c.fr,
        super::btrun::regs_ok(r.1.m),
        forall|x: int|
            0 <= x < 32 && x != 6 && x != 9 && x != 14 && x != 16 ==> #[trigger] r.1.m.x[x] == c.m.x[x],
        ({
            let t = crate::vm::spec::top_mark(st.subrange(0, i), true);
            &&& r.1.m.pc == bail_pc() ==> t == -1 || c.fr[t * super::btnative::fw_l(l)] != ms
            &&& r.1.m.pc != bail_pc() ==> {
                &&& r.1.m.pc == q + 11
                &&& r.2 == t
                &&& 0 <= t < i
                &&& c.fr[t * super::btnative::fw_l(l)] == ms
                &&& r.1.m.x[6] == mem.frames + 8 * (t * super::btnative::fw_l(l))
                &&& r.1.m.x[16] == r.1.m.x[6]
                &&& r.1.m.x[14] == super::btnapl::negw(st.len() - t)
            }
        }),
    decreases i,
{
    let fw = super::btnative::fw_l(l);
    let sub = st.subrange(0, i);
    let (j1, c1, s) = lemma_vround(is, c, mem, p, l, st, q, i, ms, ok);
    if i == 0 {
        assert(sub.len() == 0);
        return (j1, c1, -1);
    }
    let b = (i - 1) * fw;
    assert(super::btnative::frame_enc(c.fr, b, p, l, st[i - 1]));
    lemma_vframe_kind(c.fr, b, p, l, st[i - 1]);
    assert(sub.last() == st[i - 1]);
    assert(sub.drop_last() =~= st.subrange(0, i - 1));
    if s < l.l0 {
        // Passed over: on below it.
        assert(crate::vm::spec::top_mark(sub, true) == crate::vm::spec::top_mark(st.subrange(0, i - 1), true));
        let r = lemma_vscan(is, c1, mem, p, l, st, q, i - 1, ms, ok, back);
        super::btrun::lemma_then(is, c, c1, r.1, mem, j1, r.0);
        return (j1 + r.0, r.1, r.2);
    }
    // A lookaround's mark: `top_mark` stops here.
    assert(crate::vm::spec::top_mark(sub, true) == i - 1);
    (j1, c1, i - 1)
}

/// One round of [`lemma_vscan`] from the loop head at `q + 1`: the bail
/// exit with no frame left or a frame whose site is at or above `l0` and
/// not `ms`; the loop head with the frame popped and its site below `l0`;
/// `q + 11` with it popped and its site `ms`. `r.2` the frame's site.
#[verifier::spinoff_prover]
proof fn lemma_vround(
    is: Seq<Insn>,
    c: super::btsim::Bm,
    mem: super::btsim::BMem,
    p: Program<u8>,
    l: BtLay,
    st: Seq<crate::vm::spec::ChoiceC>,
    q: int,
    i: int,
    ms: int,
    ok: int,
) -> (r: (nat, super::btsim::Bm, int))
    requires
        at_code(is, q, vend_head(q, l, ms, ok)),
        8 <= q,
        q + 16 <= is.len() <= 0x3_FFFF,
        c.m.pc == q + 1,
        super::btrun::regs_ok(c.m),
        super::btnative::stack_enc(c.fr, p, l, st),
        forall|w: int| 0 <= w < c.fr.len() ==> 0 <= #[trigger] c.fr[w] < super::check::m64(),
        nsites(l) <= 255,
        1 <= nv(l) <= super::btenc::MAX_VARS,
        0 <= l.l0 < 0x100,
        0 <= ms < 0x100,
        0 <= i <= st.len(),
        c.m.x[6] == mem.frames + 8 * (i * super::btnative::fw_l(l)),
        c.m.x[4] == mem.frames,
        0x10000 <= mem.frames,
        mem.frames + 8 * (st.len() * super::btnative::fw_l(l)) < super::check::m64(),
        st.len() < 0x1000_0000_0000_0000,
        c.m.x[14] == super::btnapl::negw(st.len() - i),
    ensures
        super::btsim::exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        r.1.blk == c.blk && r.1.fr == c.fr,
        super::btrun::regs_ok(r.1.m),
        forall|x: int|
            0 <= x < 32 && x != 6 && x != 9 && x != 14 && x != 16 ==> #[trigger] r.1.m.x[x] == c.m.x[x],
        i == 0 ==> r.1.m.pc == bail_pc(),
        i >= 1 ==> {
            let b = (i - 1) * super::btnative::fw_l(l);
            &&& r.2 == c.fr[b]
            &&& r.1.m.pc == bail_pc() ==> l.l0 <= r.2 && r.2 != ms
            &&& r.1.m.pc != bail_pc() ==> {
                &&& r.1.m.pc == if r.2 < l.l0 {
                    q + 1
                } else {
                    q + 11
                }
                &&& r.2 >= l.l0 ==> r.2 == ms
                &&& r.1.m.x[6] == mem.frames + 8 * b
                &&& r.1.m.x[16] == r.1.m.x[6]
                &&& r.1.m.x[14] == super::btnapl::negw(st.len() - (i - 1))
            }
        },
{
    use super::btrun::{lemma_at, lemma_s_bc, lemma_then};
    use super::btsim::exec_b;
    let h = vend_head(q, l, ms, ok);
    let fw = super::btnative::fw_l(l);
    let fs = fsb_l(l);
    let n = st.len() as int;
    super::btnative::lemma_fw(l, i);
    super::btnative::lemma_fw(l, n);
    let x6 = c.m.x[6];
    lemma_at(is, q, h, 1);
    super::btrecrun::lemma_s_subw(is, c, mem, 16, 6, fs as u32);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_at(is, q, h, 2);
    super::btrun::lemma_s_cmpreg(is, c1, mem, 16, 4);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_at(is, q, h, 3);
    lemma_s_bc(is, c2, mem, Cond::Lo, bail_pc());
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_then(is, c, c2, c3, mem, 2, 1);
    assert(fs < 0x10000);
    vstd::arithmetic::div_mod::lemma_small_mod((x6 - fs) as nat, super::check::m64() as nat);
    if i == 0 {
        assert(c3.m.pc == bail_pc());
        return (3, c3, -1);
    }
    let b = (i - 1) * fw;
    assert(x6 - fs == mem.frames + 8 * b);
    assert(c3.m.pc == q + 4);
    assert(super::btnative::frame_enc(c.fr, b, p, l, st[i - 1]));
    lemma_at(is, q, h, 4);
    super::btgroup::lemma_s_mov616(is, c3, mem);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_at(is, q, h, 5);
    super::btrecrun::lemma_s_subw(is, c4, mem, 14, 14, 1);
    let c5 = exec_b(is, c4, mem, 1)->0;
    super::btnapl::lemma_negw_step(n - i);
    lemma_at(is, q, h, 6);
    super::btrun::lemma_s_frldr(is, c5, mem, 9, 0, b);
    let c6 = exec_b(is, c5, mem, 1)->0;
    let s = c.fr[b];
    assert(0 <= s < nsites(l));
    lemma_at(is, q, h, 7);
    super::btrun::lemma_s_cmp9(is, c6, mem, l.l0 as u32);
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_at(is, q, h, 8);
    lemma_s_bc(is, c7, mem, Cond::Lo, q + 1);
    let c8 = exec_b(is, c7, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    lemma_then(is, c, c4, c5, mem, 4, 1);
    lemma_then(is, c, c5, c6, mem, 5, 1);
    lemma_then(is, c, c6, c7, mem, 6, 1);
    lemma_then(is, c, c7, c8, mem, 7, 1);
    if s < l.l0 {
        // Below `l0`: back to the loop head.
        assert(c8.m.pc == q + 1);
        return (8, c8, s);
    }
    // At or above `l0`: its site checked.
    assert(c8.m.pc == q + 9);
    lemma_at(is, q, h, 9);
    super::btrun::lemma_s_cmp9(is, c8, mem, ms as u32);
    let c9 = exec_b(is, c8, mem, 1)->0;
    lemma_at(is, q, h, 10);
    lemma_s_bc(is, c9, mem, Cond::Ne, bail_pc());
    let c10 = exec_b(is, c9, mem, 1)->0;
    lemma_then(is, c, c8, c9, mem, 8, 1);
    lemma_then(is, c, c9, c10, mem, 9, 1);
    (10, c10, s)
}

/// `walked_c` counts at most the choice points above `i`.
proof fn lemma_walked_le(p: Program<u8>, st: Seq<crate::vm::spec::ChoiceC>, i: int)
    requires
        0 <= i < st.len(),
    ensures
        crate::vm::spec_vlb::walked_c(p, st, i) <= st.len() - 1 - i,
    decreases st.len(),
{
    if st.len() > i + 1 {
        lemma_walked_le(p, st.drop_last(), i);
    }
}

/// `spec::vm_run_cs` at a `LookEnd` whose topmost mark `i` is a
/// variable-length lookbehind's it ends, in a program whose verbs are
/// `spec::rv_verbs`': `spec_vlb::vlb_step`'s, for `spec_vlb::vlb_cost`'s
/// fuel (`spec_vlb::lemma_run_cv_vlb_end`'s `cs` twin).
pub(crate) proof fn lemma_run_cs_vlb_end(
    p: Program<u8>,
    l: super::btsim::BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    mem: super::btsim::BMem,
    c: crate::vm::spec::Config,
    stack: Seq<crate::vm::spec::ChoiceC>,
    i: int,
    k: nat,
)
    requires
        0 <= c.pc < p.insts@.len(),
        p.insts@[c.pc] is LookEnd,
        0 <= i < stack.len(),
        crate::vm::spec::top_mark(stack, true) == i,
        crate::vm::spec_napl::top_open(stack, true) == i,
        stack[i] matches crate::vm::spec::ChoiceC::Mark(m, _) && crate::vm::spec_vlb::look_v_at(p, m.pc)
            && p.insts@[m.pc]->LookStart_end as int == c.pc,
        crate::vm::spec::rv_verbs(p),
        crate::vm::spec::no_mark(p),
    ensures
        ({
            let m = crate::vm::spec::snap(stack[i]);
            let cost = crate::vm::spec_vlb::vlb_cost(p, c, stack);
            &&& cost == 1 + if c.pos != m.pos {
                crate::vm::spec_vlb::walked_c(p, stack, i)
            } else {
                0
            }
            &&& super::btnative::run_t(p, l, v, mem, c, stack, k + cost) == if c.pos != m.pos {
                super::btnative::back_t(p, l, v, mem, stack, k)
            } else if crate::vm::spec::mark_neg(p, m, crate::vm::spec::MarkKind::Look) {
                super::btnative::back_t(p, l, v, mem, stack.subrange(0, i), k)
            } else {
                super::btnative::run_t(p, l, v, mem, crate::vm::spec::moved(c, c.pc + 1, m.pos), stack.subrange(0, i), k)
            }
        }),
{
    reveal(crate::vm::spec_vlb::vlb_extra);
    reveal(crate::vm::spec_vlb::vlb_step);
    reveal(crate::vm::spec_napl::napl_step);
    let m = crate::vm::spec::snap(stack[i]);
    crate::vm::spec_vlb::lemma_look_v_apart(p, m.pc);
    assert(crate::vm::spec::group_step(p, v, c, stack) is Stuck);
    assert(crate::vm::spec::cond_step(p, v, c, stack) is Stuck);
    assert(crate::vm::spec_napl::napl_step(p, v, c, stack) is Stuck);
    let cost = crate::vm::spec_vlb::vlb_cost(p, c, stack);
    assert(!crate::vm::spec::look1_at(p, c.pc));
    crate::vm::spec_csm::lemma_run_csm_napl(p, l.ctx, v, mem.last, c, stack, (k + cost - 1) as nat);
}

/// A variable-length lookbehind's `LookEnd` ([`own_v`]) past its head's
/// charge: a step of the relation standing for its run
/// (`spec::vm_run_cs`, through `spec_vlb::vlb_step`). Where the body
/// ended elsewhere than the assertion's start, the frames popped are
/// pushed back, a call each: at least the walk's count
/// (`spec_vlb::walked_c`) and the step's own.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_vend_step(
    is: Seq<Insn>,
    mem: super::btsim::BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    c: super::btsim::Bm,
    cfg: crate::vm::spec::Config,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
) -> (w: super::btnative::Way)
    requires
        super::btsim::bt_code(is, p, l),
        super::btnative::at_body(c, mem, p, l, v, cfg, st, f),
        own_v(p, l, cfg.pc),
        p.insts@[cfg.pc] is LookEnd,
    ensures
        super::btnative::way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
{
    use super::btnative::{Nx, Way, rel_core};
    use super::btrun::{lemma_at, lemma_then};
    use super::btsim::exec_b;
    let k = cfg.pc;
    let q = c.m.pc;
    super::btnative::lemma_body_code(is, p, l, k);
    super::btnative::lemma_charges(p, l, k);
    assert(super::btsim::inst_ok(p, l, k));
    reveal(super::btsim::inst_ok);
    assert(super::btnapl::end_ok(p, l, k));
    assert(v_ok(p, l, k));
    let j0 = l.dw[k];
    let ms = l.site[j0];
    let ok = vok(p, l, k);
    lemma_vlb_at(p, j0);
    reveal(v_verbs);
    super::btnapl::lemma_next_chg(p, l, k);
    assert(is.len() <= 0x3_FFFF);
    super::btnative::lemma_heads_ge(is, p, l, k);
    assert(8 <= q);
    let body = vend_insns(q, l, ms, ok, l.back);
    assert(super::btsim::body_insns(p, l, k, q) == body);
    reveal(vend_insns);
    let head = vend_head(q, l, ms, ok);
    let pl = vend_peel(q + 16, l);
    let rl = repush_loop(q + 22, l, l.back);
    assert(body == head + pl + rl);
    lemma_at_code_split(is, q, head + pl, rl);
    lemma_at_code_split(is, q, head, pl);
    assert(super::btsim::bt_code_u(is, p, l));
    assert(super::btrun::place(ok));
    let fw = super::btnative::fw_l(l);
    let n = st.len() as int;
    super::btnative::lemma_fw(l, n);
    // x14 counts the frames popped (negated).
    lemma_at(is, q, head, 0);
    super::btrun::lemma_s_ldr(is, c, mem, 14, B_ZERO);
    let c1 = exec_b(is, c, mem, 1)->0;
    assert(st.subrange(0, n) =~= st);
    assert(n < 0x1000_0000_0000_0000) by (nonlinear_arith)
        requires
            8 * (n * fw) < 0x1_0000_0000_0000_0000,
            fw >= 5,
            n >= 0,
    ;
    let (j2, c2, t) = lemma_vscan(is, c1, mem, p, l, st, q, n, ms, ok, l.back);
    lemma_then(is, c, c1, c2, mem, 1, j2);
    if c2.m.pc == bail_pc() {
        return Way { j: 1 + j2, e: c2, nx: Nx::Bail };
    }
    // The lookbehind's mark at `t`.
    let b = t * fw;
    assert(super::btnative::frame_enc(c.fr, b, p, l, st[t]));
    lemma_vmark_frame(c.fr, b, p, l, st[t], j0);
    let o = crate::vm::spec::snap(st[t]);
    crate::vm::spec::lemma_top_mark(st, true);
    crate::vm::spec_napl::lemma_top_open_mark(st, true);
    assert(f >= 1);
    // BT-vlb-u: where the step lands (`btvlbu::vlb_nx`).
    assert(crate::vm::spec_vlb::look_v_at(p, j0));
    super::btvlbu::lemma_vend_nx(p, v, cfg, st, f, t);
    super::btnative::lemma_fw(l, t);
    lemma_at(is, q, head, 11);
    super::btrun::lemma_s_frldr(is, c2, mem, 11, 1, b);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_at(is, q, head, 12);
    super::btrun::lemma_s_cmpreg(is, c3, mem, 2, 11);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_at(is, q, head, 13);
    super::btrun::lemma_s_bc(is, c4, mem, Cond::Ne, q + 15);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 1 + j2, 1);
    lemma_then(is, c, c3, c4, mem, 2 + j2, 1);
    lemma_then(is, c, c4, c5, mem, 3 + j2, 1);
    assert(vend_at(is, mem, p, l, v, c, cfg, st, f, c5, (4 + j2) as nat, t));
    let w = if cfg.pos == o.pos {
        assert(at_code(is, q + 14, seq![b_to(q + 14, ok)])) by {
            lemma_at(is, q, head, 14);
        }
        // Ended where it started: the stack cut below the mark.
        assert(c5.m.pc == q + 14);
        lemma_vend_cut(is, mem, p, l, v, c, cfg, st, f, c5, (4 + j2) as nat, t)
    } else {
        // Elsewhere: every popped frame pushed back, then backtrack.
        assert(c5.m.pc == q + 15);
        lemma_walked_le(p, st, t);
        lemma_vend_back(is, mem, p, l, v, c, cfg, st, f, c5, (4 + j2) as nat, t)
    };
    // BT-vlb-u: the `LookEnd` reads no unit; the reads of where it lands
    // give the step's (part c).
    if !(w.nx is Bail) && super::btnative::nx_reads(p, v, w.nx) {
        assert(w.nx == super::btvlbu::vlb_nx(p, v, cfg, st, f));
        super::btvlbu::lemma_vend_reads(p, v, cfg, st, f, t);
    }
    w
}

/// What [`lemma_vend_cut`] and [`lemma_vend_back`] ask: the `LookEnd` at
/// `cfg.pc` ([`own_v`]) from `c` at its body, its scan having stopped at
/// `c5` (`j5` steps on) on its lookbehind's mark `t`, x11 compared.
pub(crate) open spec fn vend_at(
    is: Seq<Insn>,
    mem: super::btsim::BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    c: super::btsim::Bm,
    cfg: crate::vm::spec::Config,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
    c5: super::btsim::Bm,
    j5: nat,
    t: int,
) -> bool {
    &&& super::btsim::bt_code(is, p, l)
    &&& super::btnative::at_body(c, mem, p, l, v, cfg, st, f)
    &&& own_v(p, l, cfg.pc)
    &&& p.insts@[cfg.pc] is LookEnd
    &&& v_ok(p, l, cfg.pc)
    &&& crate::vm::spec::rv_verbs(p)
    &&& l.chg[cfg.pc + 1] > 0
    &&& 1 <= l.pre[cfg.pc]
    &&& 0 <= t < st.len()
    &&& crate::vm::spec::top_mark(st, true) == t
    &&& crate::vm::spec_napl::top_open(st, true) == t
    &&& st[t] is Mark
    &&& st[t]->Mark_1 is Look
    &&& st[t]->Mark_0.pc == l.dw[cfg.pc]
    &&& crate::vm::spec_vlb::look_v_at(p, l.dw[cfg.pc])
    &&& p.insts@[l.dw[cfg.pc]]->LookStart_end as int == cfg.pc
    &&& super::btsim::exec_b(is, c, mem, j5) == Some(c5)
    &&& j5 >= 1
    &&& c5.blk == c.blk
    &&& c5.fr == c.fr
    &&& super::btrun::regs_ok(c5.m)
    &&& forall|x: int|
        0 <= x < 32 && x != 6 && x != 9 && x != 11 && x != 14 && x != 16 ==> #[trigger] c5.m.x[x] == c.m.x[x]
    &&& c5.m.x[6] == mem.frames + 8 * (t * super::btnative::fw_l(l))
    &&& c5.m.x[14] == super::btnapl::negw(st.len() - t)
    &&& c.m.pc + 32 <= is.len() <= 0x3_FFFF
    &&& st.len() < 0x1000_0000_0000_0000
}

/// [`lemma_vend_step`] with the body ended where the assertion started:
/// the stack cut below the mark; a positive lookbehind on past its
/// `LookEnd` at the mark's position, a negative one backtracks.
#[verifier::spinoff_prover]
proof fn lemma_vend_cut(
    is: Seq<Insn>,
    mem: super::btsim::BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    c: super::btsim::Bm,
    cfg: crate::vm::spec::Config,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
    c5: super::btsim::Bm,
    j5: nat,
    t: int,
) -> (w: super::btnative::Way)
    requires
        vend_at(is, mem, p, l, v, c, cfg, st, f, c5, j5, t),
        c5.m.pc == c.m.pc + 14,
        cfg.pos == crate::vm::spec::snap(st[t]).pos,
        at_code(is, c.m.pc + 14, seq![b_to(c.m.pc + 14, vok(p, l, cfg.pc))]),
        super::btrun::place(vok(p, l, cfg.pc)),
    ensures
        super::btnative::way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        // BT-vlb-u: where it lands (`btvlbu::lemma_vend_nx`).
        f >= 1 && w.nx == if crate::vm::spec::mark_neg(p, st[t]->Mark_0, crate::vm::spec::MarkKind::Look) {
            super::btnative::Nx::Back(st.subrange(0, t), (f - 1) as nat)
        } else {
            super::btnative::Nx::Head(
                crate::vm::spec::moved(cfg, cfg.pc + 1, st[t]->Mark_0.pos),
                st.subrange(0, t),
                (f - 1) as nat,
            )
        },
{
    use super::btnative::{Nx, Way, at_back, at_head, frame_enc, fw_l, rel_core};
    let k = cfg.pc;
    let q = c.m.pc;
    let o = crate::vm::spec::snap(st[t]);
    let rest = st.subrange(0, t);
    let ok = vok(p, l, k);
    assert(f >= 1);
    let f1 = (f - 1) as nat;
    super::btsim::lemma_code_no_mark(is, p, l);
    lemma_run_cs_vlb_end(p, l, v, mem, cfg, st, t, f1);
    assert(f1 + 1 == f);
    super::btrun::lemma_at(is, q + 14, seq![b_to(q + 14, ok)], 0);
    super::btrun::lemma_s_b(is, c5, mem, ok);
    let e = super::btsim::exec_b(is, c5, mem, 1)->0;
    super::btrun::lemma_then(is, c, c5, e, mem, j5, 1);
    let fw = fw_l(l);
    super::btnative::lemma_fw(l, t);
    assert(t * fw <= st.len() * fw) by (nonlinear_arith)
        requires
            0 <= t < st.len(),
            fw >= 0,
    ;
    assert forall|i: int| 0 <= i < rest.len() implies #[trigger] frame_enc(e.fr, i * fw, p, l, rest[i]) by {
        assert(rest[i] == st[i]);
        assert(frame_enc(c.fr, i * fw, p, l, st[i]));
    }
    super::btscs::lemma_rs_inv_prefix(l, st, v.whole.len() as int, t);
    // BT-link S2: no variable-length lookbehind beside recursion.
    if l.rec {
        assert(0 <= l.dw[cfg.pc] < p.insts@.len());
        super::btrecurse::lemma_rec_vfree(is, p, l, l.dw[cfg.pc]);
    }
    assert(rel_core(e, mem, p, l, v, rest));
    if crate::vm::spec::mark_neg(p, o, crate::vm::spec::MarkKind::Look) {
        assert(ok == l.back);
        assert(at_back(e, mem, p, l, v, rest, f1));
        Way { j: j5 + 1, e, nx: Nx::Back(rest, f1) }
    } else {
        assert(ok == l.heads[k + 1]);
        let n2 = crate::vm::spec::moved(cfg, k + 1, o.pos);
        super::btnative::lemma_moved_vars(e.blk, l, cfg, k + 1, o.pos);
        assert(at_head(e, mem, p, l, v, n2, rest, f1));
        Way { j: j5 + 1, e, nx: Nx::Head(n2, rest, f1) }
    }
}

/// [`lemma_vend_step`] with the body ended elsewhere: every frame popped
/// pushed back (`btrecrun::lemma_repush`, a call each, at least
/// `spec_vlb::walked_c` and the step's own), then backtrack with the
/// stack as it was.
#[verifier::spinoff_prover]
proof fn lemma_vend_back(
    is: Seq<Insn>,
    mem: super::btsim::BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    c: super::btsim::Bm,
    cfg: crate::vm::spec::Config,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
    c5: super::btsim::Bm,
    j5: nat,
    t: int,
) -> (w: super::btnative::Way)
    requires
        vend_at(is, mem, p, l, v, c, cfg, st, f, c5, j5, t),
        c5.m.pc == c.m.pc + 15,
        cfg.pos != crate::vm::spec::snap(st[t]).pos,
        at_code(is, c.m.pc, vend_head(c.m.pc, l, l.site[l.dw[cfg.pc]], vok(p, l, cfg.pc))),
        at_code(is, c.m.pc + 16, vend_peel(c.m.pc + 16, l)),
        at_code(is, c.m.pc + 22, repush_loop(c.m.pc + 22, l, l.back)),
        super::btrun::place(l.back),
        crate::vm::spec_vlb::walked_c(p, st, t) <= st.len() - 1 - t,
    ensures
        super::btnative::way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        // BT-vlb-u: where it lands (`btvlbu::lemma_vend_nx`).
        !(w.nx is Bail) ==> f >= 1 + crate::vm::spec_vlb::walked_c(p, st, t) && w.nx == super::btnative::Nx::Back(
            st,
            (f - 1 - crate::vm::spec_vlb::walked_c(p, st, t)) as nat,
        ),
{
    use super::btnative::{Nx, Way, at_back, fw_l, rel_core};
    let k = cfg.pc;
    let q = c.m.pc;
    let n = st.len() as int;
    let fw = fw_l(l);
    let fs = fsb_l(l);
    let rd = n - t;
    let head = vend_head(q, l, l.site[l.dw[k]], vok(p, l, k));
    let pl = vend_peel(q + 16, l);
    let m = super::check::m64();
    super::btnative::lemma_fw(l, t);
    super::btnative::lemma_fw(l, n);
    assert(8 * (t * fw) + rd * fs == 8 * (n * fw)) by (nonlinear_arith)
        requires
            rd == n - t,
            fs == 8 * fw,
    ;
    // The mark's push back (#1958): its charge, the bound, the move.
    assert(at_code(is, q + 15, super::btsim::chg_insns(q + 15, 1))) by {
        super::btrun::lemma_at(is, q, head, 15);
        super::btrun::lemma_at(is, q + 16, pl, 0);
    }
    let (jc, c6) = super::btrun::lemma_charge(is, c5, mem, q + 15, 1);
    super::btrun::lemma_then(is, c, c5, c6, mem, j5, jc);
    if c6.m.pc == bail_pc() {
        return Way { j: j5 + jc, e: c6, nx: Nx::Bail };
    }
    assert(c6.m.x[6] == c5.m.x[6]);
    super::btrun::lemma_at(is, q + 16, pl, 1);
    super::btref::lemma_s_addimm(is, c6, mem, 16, 6, fs as u32);
    let c7 = super::btsim::exec_b(is, c6, mem, 1)->0;
    assert((fs as u32) as int == fs);
    vstd::arithmetic::div_mod::lemma_small_mod((c5.m.x[6] + fs) as nat, m as nat);
    super::btrun::lemma_at(is, q + 16, pl, 2);
    super::btrun::lemma_s_cmpreg(is, c7, mem, 16, 7);
    let c8 = super::btsim::exec_b(is, c7, mem, 1)->0;
    super::btrun::lemma_at(is, q + 16, pl, 3);
    super::btrun::lemma_s_bc(is, c8, mem, Cond::Hi, bail_pc());
    let c9 = super::btsim::exec_b(is, c8, mem, 1)->0;
    super::btrun::lemma_then(is, c, c6, c7, mem, j5 + jc, 1);
    super::btrun::lemma_then(is, c, c7, c8, mem, j5 + jc + 1, 1);
    super::btrun::lemma_then(is, c, c8, c9, mem, j5 + jc + 2, 1);
    if c5.m.x[6] + fs > c5.m.x[7] {
        assert(c9.m.pc == bail_pc());
        return Way { j: j5 + jc + 3, e: c9, nx: Nx::Bail };
    }
    super::btrun::lemma_at(is, q + 16, pl, 4);
    super::btgroup::lemma_s_mov616(is, c9, mem);
    let c10 = super::btsim::exec_b(is, c9, mem, 1)->0;
    super::btrun::lemma_at(is, q + 16, pl, 5);
    super::btrun::lemma_s_ldr(is, c10, mem, 15, B_UNSET);
    let c11 = super::btsim::exec_b(is, c10, mem, 1)->0;
    super::btrun::lemma_then(is, c, c9, c10, mem, j5 + jc + 3, 1);
    super::btrun::lemma_then(is, c, c10, c11, mem, j5 + jc + 4, 1);
    let j11 = j5 + jc + 5;
    // The frames above it, x15 from -1 down to x14.
    assert(c11.m.x[15] == m - 1);
    assert(c11.m.x[14] == m - rd);
    vstd::arithmetic::div_mod::lemma_small_mod((m - 1) as nat, m as nat);
    assert(c11.m.x[15] == (c11.m.x[14] + (rd - 1)) % m);
    assert(c11.m.x[6] + (rd - 1) * fs == c.m.x[6]) by (nonlinear_arith)
        requires
            c11.m.x[6] == c5.m.x[6] + fs,
            c5.m.x[6] == mem.frames + 8 * (t * fw),
            c.m.x[6] == mem.frames + 8 * (n * fw),
            8 * (t * fw) + rd * fs == 8 * (n * fw),
    ;
    vstd::arithmetic::div_mod::lemma_small_mod(c6.m.x[8] as nat, 0x1_0000_0000nat);
    let (jr, e) = super::btrecrun::lemma_repush(is, c11, mem, l, q + 22, l.back, rd - 1);
    super::btrun::lemma_then(is, c, c11, e, mem, j11, jr);
    if e.m.pc == bail_pc() {
        return Way { j: j11 + jr, e, nx: Nx::Bail };
    }
    // The fuel: the frames pushed back are at least the walk and the step.
    let walked = crate::vm::spec_vlb::walked_c(p, st, t);
    let x8 = super::check::w32(c.m.x[8]);
    assert(x8 >= rd);
    assert(x8 + 1 <= f);
    let cost = 1 + walked;
    let fk = (f - cost) as nat;
    super::btsim::lemma_code_no_mark(is, p, l);
    lemma_run_cs_vlb_end(p, l, v, mem, cfg, st, t, fk);
    assert(fk + crate::vm::spec_vlb::vlb_cost(p, cfg, st) == f);
    vstd::arithmetic::div_mod::lemma_small_mod(e.m.x[8] as nat, 0x1_0000_0000nat);
    assert(e.m.x[6] == c.m.x[6]);
    assert(rel_core(e, mem, p, l, v, st));
    assert(at_back(e, mem, p, l, v, st, fk));
    Way { j: j11 + jr, e, nx: Nx::Back(st, fk) }
}

// ---- JS3': backtracking onto the lookbehind's mark ----

/// Backtracking onto a variable-length lookbehind's mark (`btsim::mark_res_insns`
/// at its `LookStart`'s site, as a group lookaround's): a negative one
/// holds, on past its `LookEnd` from the restored snapshot; a positive
/// one failed, a step of its own, then on backtracking
/// (`spec::vm_back_cs`'s `Mark` arm). `btgroup::lemma_mark_resume` over
/// [`v_ok`].
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_vmark_resume(
    is: Seq<Insn>,
    mem: super::btsim::BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    d: super::btsim::Bm,
    rest: Seq<crate::vm::spec::ChoiceC>,
    y: crate::vm::spec::Config,
    kind: crate::vm::spec::MarkKind,
    f: nat,
) -> (w: super::btnative::Way)
    requires
        super::btsim::bt_code(is, p, l),
        super::btnative::rel_core(d, mem, p, l, v, rest),
        super::btrun::regs_ok(d.m),
        0 <= y.pc < p.insts@.len(),
        vlb_at(p, y.pc),
        kind is Look,
        0 <= l.site[y.pc] < nsites(l),
        d.m.pc == l.res[l.site[y.pc]],
        at_code(is, l.res[l.site[y.pc]], super::btsim::resume_insns(p, l, y.pc)),
        d.m.x[2] == y.pos,
        0 <= y.pos <= v.s.len(),
        super::btrun::vars_enc(d.blk, l, y),
        super::check::w32(d.m.x[8]) <= f,
    ensures
        super::btnative::way_ok(
            is,
            mem,
            p,
            l,
            v,
            d,
            w,
            super::btnative::back_t(p, l, v, mem, rest.push(crate::vm::spec::ChoiceC::Mark(y, kind)), f),
        ),
        // BT-vlb-u: the mark's resume reads no unit; the reads of where it
        // lands give backtracking's (`btvlbu::lemma_vmark_reads`, part c).
        l.bail ==> super::btnative::way_reads(
            p,
            v,
            w,
            super::btutf::reads_back(p, v, rest.push(crate::vm::spec::ChoiceC::Mark(y, kind)), f),
        ),
{
    use super::btnative::{Nx, Way, at_back, at_head};
    use crate::vm::spec::{ChoiceC, mark_neg, moved};
    let k = y.pc;
    let q = l.res[l.site[k]];
    let st = rest.push(ChoiceC::Mark(y, kind));
    crate::vm::spec_csm::lemma_back_csm_unfold(p, l.ctx, v, mem.last, st, f);
    assert(st.drop_last() =~= rest);
    assert(st.last() == ChoiceC::Mark(y, kind));
    // BT-scs: a lookbehind's mark is no restore marker.
    crate::vm::spec_scs::lemma_cs_view(p, v, st.last());
    reveal(super::btsim::resume_insns);
    assert(super::btsim::inst_ok(p, l, k));
    reveal(super::btsim::inst_ok);
    assert(v_ok(p, l, k));
    lemma_vlb_at(p, k);
    crate::vm::spec_vlb::lemma_look_v_apart(p, k);
    assert(!crate::vm::spec::mark_cond(p, y, kind));
    super::btvlbu::lemma_vmark_reads(p, v, rest, y, kind, f);
    let r = super::btsim::resume_insns(p, l, k);
    assert(r == super::btsim::mark_res_insns(p, l, k, q));
    assert(super::btsim::bt_code_u(is, p, l));
    assert(super::btrun::place(q));
    if mark_neg(p, y, kind) {
        // A negative lookbehind holds: on past its `LookEnd`.
        if let Inst::LookStart { end, .. } = p.insts@[k] {
            let e1 = end as int + 1;
            assert(super::btsim::inst_ok(p, l, k));
            reveal(super::btsim::inst_ok);
            assert(v_ok(p, l, k));
            assert(p.insts@[end as int] is LookEnd);
            assert(super::btsim::charges_ok(p, l));
            reveal(super::btsim::charges_ok);
            assert(0 <= l.chg[e1]);
            assert(l.chg[e1] > 0);
            super::btrun::lemma_at(is, q, r, 0);
            super::btrun::lemma_s_b(is, d, mem, l.heads[e1]);
            let e = super::btsim::exec_b(is, d, mem, 1)->0;
            let n2 = moved(y, e1, y.pos);
            super::btnative::lemma_moved_vars(d.blk, l, y, e1, y.pos);
            assert(at_head(e, mem, p, l, v, n2, rest, f));
            return Way { j: 1, e, nx: Nx::Head(n2, rest, f) };
        }
        Way { j: 0, e: d, nx: Nx::Bail }
    } else {
        // It failed: a step of its own, then on backtracking.
        let ch = super::btsim::chg_insns(q, 1);
        let tl = seq![b_to(q + 2, l.back)];
        assert(r == ch + tl);
        lemma_at_code_split(is, q, ch, tl);
        let (j1, d1) = super::btrun::lemma_charge(is, d, mem, q, 1);
        if d1.m.pc == bail_pc() {
            return Way { j: j1, e: d1, nx: Nx::Bail };
        }
        super::btrun::lemma_at(is, q + 2, tl, 0);
        super::btrun::lemma_s_b(is, d1, mem, l.back);
        let e = super::btsim::exec_b(is, d1, mem, 1)->0;
        super::btrun::lemma_then(is, d, d1, e, mem, j1, 1);
        let f1 = (f - 1) as nat;
        assert(f >= 1);
        vstd::arithmetic::div_mod::lemma_small_mod(d1.m.x[8] as nat, 0x1_0000_0000nat);
        assert(at_back(e, mem, p, l, v, rest, f1));
        Way { j: j1 + 1, e, nx: Nx::Back(rest, f1) }
    }
}


// ---- The mode (`btsim::nonutf`) ----

/// A program has the same `LookEnd` resumes as its `btsim::nonutf` one
/// (`btsim::lemma_code_nonutf_v`, `_nv`): the closed site's, which reads
/// no instruction, or (BT-vlb-u) a [`vlb_at`] lookbehind's retry resume,
/// which reads the instructions only ([`own_v`], [`vres_at`]).
pub(crate) proof fn lemma_no_v_lres(p: Program<u8>, l: BtLay, k: int, x: int)
    ensures
        super::btnapl::lres_insns(super::btsim::nonutf(p), l, k, x) == super::btnapl::lres_insns(p, l, k, x),
{
    reveal(super::btnapl::lres_insns);
    let q = super::btsim::nonutf(p);
    lemma_vlb_at(p, k);
    lemma_vlb_at(p, l.dw[k]);
    assert(q.insts == p.insts);
    assert(own_v(q, l, k) == own_v(p, l, k));
}

/// [`own_v`] and [`v_ok`] read no mode (BT-vlb-u): a UTF program's
/// variable-length lookbehind has the layout facts of its
/// `btsim::nonutf` one's (`btsim::lemma_inst_nonutf_g`).
pub(crate) proof fn lemma_v_ok_nonutf(p: Program<u8>, l: BtLay, k: int)
    ensures
        own_v(super::btsim::nonutf(p), l, k) == own_v(p, l, k),
        v_ok(super::btsim::nonutf(p), l, k) == v_ok(p, l, k),
{
    let q = super::btsim::nonutf(p);
    assert(q.insts == p.insts);
    lemma_vlb_at(p, k);
    if 0 <= k < l.dw.len() {
        lemma_vlb_at(p, l.dw[k]);
    }
    reveal(v_verbs);
    if crate::vm::spec::rv_verbs(p) {
        super::btutf_rec::lemma_rv_insts(p, q);
    }
    if crate::vm::spec::rv_verbs(q) {
        super::btutf_rec::lemma_rv_insts(q, p);
    }
    if 0 <= k < p.insts@.len() {
        if let Inst::LookStart { end, .. } = p.insts@[k] {
            lemma_vlb_at(p, end as int);
            if 0 <= end < l.dw.len() {
                lemma_vlb_at(p, l.dw[end as int]);
            }
            assert(own_v(q, l, end as int) == own_v(p, l, end as int));
        }
    }
}

/// With the bail class (BT-vlb-u) a [`vlb_at`] lookbehind of a program
/// whose instruction's layout facts hold (`btsim::inst_ok`, [`v_ok`]'s
/// `vguard_ok`) is at most `btlookn::LOOKN_MAX` characters long, so it is
/// a `spec_vlb::look_v_at` one in either mode: no group lookaround, no
/// assertion condition, no one-step lookaround in either
/// (`btsim::lemma_looks_same`).
pub(crate) proof fn lemma_bail_v1(p: Program<u8>, l: BtLay, j: int)
    requires
        l.bail,
        0 <= j < p.insts@.len() ==> super::btsim::inst_ok(p, l, j),
    ensures
        vlb_at(p, j) ==> {
            let q = super::btsim::nonutf(p);
            &&& crate::vm::spec_vlb::look_v_at(p, j)
            &&& !crate::vm::spec::look_g_at(p, j) && !crate::vm::spec::look_g_at(q, j)
            &&& !crate::vm::spec::look_c_at(p, j) && !crate::vm::spec::look_c_at(q, j)
            &&& !crate::vm::spec::look1_at(p, j) && !crate::vm::spec::look1_at(q, j)
        },
{
    if vlb_at(p, j) {
        let q = super::btsim::nonutf(p);
        lemma_vlb_at(p, j);
        crate::vm::spec_vlb::lemma_look_v_apart(q, j);
        assert(q.insts == p.insts);
        assert(!crate::vm::spec::look1_at(p, j));
        reveal(super::btsim::inst_ok);
        assert(super::btnapl::napl_at(p, l, j));
        assert(super::btnapl::start_ok(p, l, j));
        assert(v_ok(p, l, j));
        reveal(vguard_ok);
        assert(crate::vm::spec_vlb::behind_max(p, j) <= super::btlookn::LOOKN_MAX);
        assert(crate::vm::spec_vlb::look_v_at(p, j));
        crate::vm::spec_vlb::lemma_look_v_apart(p, j);
    }
}

/// A program with no `spec_napl::na_inst` lookaround (`spec::plain`,
/// `btsim::lay_nc`) has no [`vlb_at`] lookbehind (`spec_napl::vlb_inst`).
pub(crate) proof fn lemma_no_na_no_v(p: Program<u8>)
    requires
        crate::vm::spec_napl::no_na(p),
    ensures
        forall|j: int| 0 <= j < p.insts@.len() ==> !#[trigger] vlb_at(p, j),
{
    assert forall|j: int| 0 <= j < p.insts@.len() implies !#[trigger] vlb_at(p, j) by {
        if vlb_at(p, j) {
            assert(crate::vm::spec_napl::vlb_inst(p.insts@[j]));
            assert(crate::vm::spec_napl::na_inst(p.insts@[j]));
        }
    }
}

} // verus!
