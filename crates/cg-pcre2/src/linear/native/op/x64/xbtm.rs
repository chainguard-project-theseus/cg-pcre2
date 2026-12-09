//! x86-64's lowering of the backtracking profile with its memory: the
//! block and the frame region as the words the placed code reaches, their
//! loads and stores ([`xmem_op_bt`]: `mov` from or to `[rcx + 8k]`, to
//! `[rax + 8k]`, from `[r10 + 8k]`), and the transport over the profile's
//! meaning with memory (`op::bt::nexec_b`).
//!
//! The run is the certified one: `op::bt::lemma_cert_bt_safe_b` gives,
//! at every operation the neutral run reaches from the entry, the
//! invariant, the operation's facts and its accesses' bounds
//! (`btcheck::safe_bt`), and the transport reads each access's bound
//! there. So the block's words, the frame region's words and the spill
//! words stay apart and exact, and the theorem states, at every operation,
//! where its access lands ([`xaccess_ok`]): the subject's unit inside the
//! window (the vector skip's 16 units too), the class map's entry inside
//! its 256 bytes (the vector skip's constants inside its 320), a block
//! word below the block's words (a store inside the store range), a frame
//! word inside the region. The vector skip's operations run inside the
//! same relation, the xmm registers holding the vector registers through
//! the vector map (`xbtv`). JS1's write clause for x86-64
//! ([`xwrites_b`]): the run
//! writes only block words in the store range, frame region words and
//! the frame's own words (the six saved and the two spill words).
//!
//! The frame region's words are 8 bytes apart from its base, as the
//! neutral meaning's (`btsim::fr_word`) index them; x86-64 addresses bytes,
//! so the frame top's alignment from the base ([`xbt_al`]) is part of the
//! relation, proved along the run from the certificate's facts: x6 is
//! only set to x16 under the push or pop guard, a frame from x6. A frame
//! load at x16 takes x16's alignment from its facts (`btcheck::fp16`
//! under `btcheck::Facts::fx`): x16 is x6, a frame below it, or tested
//! word-aligned (the call link's `and x9, x16, #7; cbnz x9`, BT-link).
//!
//! Nothing here is executable or trusted: the instruction model is
//! S-jit-2-x64's.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::btcheck::{
    BtEnv, Facts, Shape, al8, cert_bt, entry_bt, fp16, fsb, holds_bt, inv_bt, ok_bt, premise,
    safe_bt, shape_ok,
};
#[cfg(verus_keep_ghost)]
use super::super::super::btsim::{BMem, Bm, fr_word};
#[cfg(verus_keep_ghost)]
use super::super::super::check::{Mach, m64};
#[cfg(verus_keep_ghost)]
use super::super::bt::{
    lemma_cert_bt_op, lemma_cert_bt_safe_b, nbt, nbt_code, nexec_b, nloaded_b, nstep_b,
};
#[cfg(verus_keep_ghost)]
use super::super::regs::{vfile, vregs_rel};
#[cfg(verus_keep_ghost)]
use super::super::{
    Op, a64, a64_at, a64_placed, lemma_flags_next, nflags_ok, nlive_after, nsets, nstep, nstep_bt,
    nwf_code, pos, vrep,
};
#[cfg(verus_keep_ghost)]
use super::xbt::{
    lemma_x64_op_run_b, lemma_x64_step_b, lemma_x64s_nosse_bt, lemma_xbt_at, lemma_xbt_slots,
    lemma_xbt_write, x64_code_bt, x64_regs_bt, xkeeps_spills, xpre_b, xspa, xspills,
};
#[cfg(verus_keep_ghost)]
use super::xbtv::{lemma_x64_op_vrun, lemma_x64_vop_b, xvals_b};
#[cfg(verus_keep_ghost)]
use super::{
    X64, Xm, lemma_x64_fits, lemma_x64_place, lemma_x64_vmap, lemma_xrun_then, lemma_xstep_ok,
    lemma_xsteps_xmm, lemma_xsteps1, x64_op_bt, x64_vmap, x64s, xaddr, xcode, xflags, xframe, xlen,
    xmem_op_bt, xmov_mem, xop, xp, xpos, xput, xregs_ok, xrel, xrun, xslen, xslot, xsp, xstep,
    xsteps, xvec_op_bt, xvec_rel, xvnorm, xwf,
};

verus! {

// ---------------------------------------------------------------------
// The block, the frame region and the frame, as words.

/// The frame region's words the placed code may reach: those wholly below
/// its limit, from its base.
pub(crate) open spec fn xnf(e: BtEnv) -> int {
    (e.limit - e.frames) / 8
}

/// The memory `stk` holds `c`'s block and frame region: block word `k`
/// below the block's length in the word at the block's base plus `8k`,
/// frame region word `i` below [`xnf`] at the region's base plus `8i`
/// ([`xslot`]).
pub(crate) open spec fn xbt_mem(c: Bm, stk: spec_fn(int) -> int, e: BtEnv) -> bool {
    &&& forall|k: int| 0 <= k < c.blk.len() ==> stk(#[trigger] xslot(e.block, k)) == c.blk[k]
    &&& forall|i: int| 0 <= i < xnf(e) ==> stk(#[trigger] xslot(e.frames, i)) == c.fr[i]
}

/// The memory the placed code reaches lies in three byte ranges, each
/// inside the address space and the three pairwise disjoint: the block's
/// `bw` words at its base, the frame region from its base to its limit,
/// and the call's frame at the entry rsp `sp` (the two stack arguments
/// above the return address, its word and the nine words below it:
/// `[sp - 72, sp + 24)`). The block and the region are the caller's
/// allocations (S-jit-5), and no live object of the caller's lies in the
/// nine words below its rsp at the call. The subject and the class map
/// (576 bytes: the map, the vector skip's constants and the fold table,
/// BT-ref-i), which the code only reads, lie inside the address space
/// too.
pub(crate) open spec fn xbt_sep(e: BtEnv, sp: int, bw: int) -> bool {
    &&& 0 <= e.base && e.base + e.len <= m64()
    &&& 0 <= e.classes && e.classes + 576 <= m64()
    &&& 0 <= e.block && e.block + 8 * bw <= m64()
    &&& 0 <= e.frames <= e.limit <= m64()
    &&& 72 <= sp && sp + 24 <= m64()
    &&& e.block + 8 * bw <= e.frames || e.limit <= e.block
    &&& e.block + 8 * bw <= sp - 72 || sp + 24 <= e.block
    &&& e.limit <= sp - 72 || sp + 24 <= e.frames
}

/// The frame top is word-aligned from the region's base. x16's alignment
/// is not part of the relation: x16 may hold a block word's value (the
/// call link, BT-link), and a frame load at x16 takes it from the
/// certificate's facts (`btcheck::fp16` under `btcheck::Facts::fx`).
pub(crate) open spec fn xbt_al(x: Seq<int>, e: BtEnv) -> bool {
    (x[6] - e.frames) % 8 == 0
}

/// The relation of neutral state `c` with x86-64 state `m` in the body of
/// the frame at the entry rsp `sp`: the registers and spill words
/// ([`x64_regs_bt`]), rsp nine words below `sp`, the block and the frame
/// region in their words ([`xbt_mem`]) and apart from each other and the
/// frame ([`xbt_sep`]), the sizes the caller allocated, the frame
/// pointers aligned ([`xbt_al`]), and the xmm registers holding the
/// vector registers through the vector map with the prologue's constants
/// ([`xvec_rel`]).
pub(crate) open spec fn xbm_pre(c: Bm, m: Xm, e: BtEnv, sh: Shape, mem: BMem, sp: int) -> bool {
    &&& x64_regs_bt(c.m.x, m)
    &&& xvec_rel(c.v, m.xmm)
    &&& 0 <= sp < m64()
    &&& m.r[4] == xsp(sp, 9)
    &&& xbt_sep(e, sp, sh.bw as int)
    &&& xbt_mem(c, m.stk, e)
    &&& c.blk.len() == sh.bw
    &&& 8 * c.fr.len() >= e.limit - e.frames
    &&& mem.frames == e.frames
    &&& xbt_al(c.m.x, e)
}

/// What the certificate gives of the run at `c`, about to run `o` under
/// facts `f` (`op::bt::lemma_cert_bt_safe_b`, `lemma_cert_bt_op`): the
/// invariant and the place of memory, the facts, `o`'s word of the
/// operand table and in bounds, and the frame top in the region.
pub(crate) open spec fn xbm_js1(c: Bm, o: Op, e: BtEnv, sh: Shape, f: Facts) -> bool {
    &&& inv_bt(c.m, e)
    &&& premise(e)
    &&& shape_ok(sh)
    &&& holds_bt(f, c.m, e, sh)
    &&& ok_bt(f, a64(o), sh)
    &&& f.fr
    &&& safe_bt(c.m, a64(o), e, sh)
    &&& nbt(o)
}

/// Under [`xbt_sep`], block word `k` is the block's base plus `8k`, and
/// neither a frame region word nor a word of the frame.
proof fn lemma_xbt_blk_word(e: BtEnv, sp: int, bw: int, k: int)
    requires
        xbt_sep(e, sp, bw),
        0 <= k < bw,
    ensures
        xslot(e.block, k) == e.block + 8 * k,
        e.block <= xslot(e.block, k) && xslot(e.block, k) + 8 <= e.block + 8 * bw,
        xslot(e.block, k) + 8 <= e.frames || e.limit <= xslot(e.block, k),
        xslot(e.block, k) + 8 <= sp - 72 || sp + 24 <= xslot(e.block, k),
{
    assert(0 <= e.block + 8 * k < m64());
}

/// Under [`xbt_sep`], frame region word `i` below [`xnf`] is the region's
/// base plus `8i`, below its limit, and neither a block word nor a word
/// of the frame.
proof fn lemma_xbt_fr_word(e: BtEnv, sp: int, bw: int, i: int)
    requires
        xbt_sep(e, sp, bw),
        0 <= i < xnf(e),
    ensures
        xslot(e.frames, i) == e.frames + 8 * i,
        e.frames <= xslot(e.frames, i) && xslot(e.frames, i) + 8 <= e.limit,
        xslot(e.frames, i) + 8 <= e.block || e.block + 8 * bw <= xslot(e.frames, i),
        xslot(e.frames, i) + 8 <= sp - 72 || sp + 24 <= xslot(e.frames, i),
{
    let d = e.limit - e.frames;
    assert(8 * i + 8 <= d) by (nonlinear_arith)
        requires
            0 <= i < d / 8,
            d >= 0,
    ;
    assert(0 <= e.frames + 8 * i < m64());
}

/// The spill words from the body's rsp lie in the frame's range,
/// `[sp - 72, sp + 24)`.
proof fn lemma_xbt_spill_range(sp: int, j: int)
    requires
        72 <= sp && sp + 24 <= m64(),
        0 <= j < 4,
    ensures
        sp - 72 <= xspa(xsp(sp, 9), j) && xspa(xsp(sp, 9), j) + 8 <= sp + 24,
{
    lemma_xbt_slots(sp);
    super::lemma_xsp(sp);
    super::lemma_xsp_args(sp);
}

/// A word written outside the four spill words keeps [`x64_regs_bt`].
proof fn lemma_xbt_put_regs(nx: Seq<int>, m: Xm, b: Xm, a: int, z: int)
    requires
        x64_regs_bt(nx, m),
        b.r == m.r,
        b.stk == xput(m.stk, a, z),
        forall|j: int| 0 <= j < 4 ==> a != #[trigger] xspa(m.r[4], j),
    ensures
        x64_regs_bt(nx, b),
{
    assert(a != xspa(m.r[4], 0) && a != xspa(m.r[4], 1) && a != xspa(m.r[4], 2) && a != xspa(m.r[4], 3));
    assert(xspills(b) =~= xspills(m));
}

/// `mov` to or from the word at a base register other than rsp and r12
/// plus a disp below 2^31, from `m`: the load writes into `d` the word
/// there, the store writes `s` into it; [`xlen`] bytes on (4 for a disp8,
/// 7 for a disp32), the flags and the xmm registers as they were.
proof fn lemma_xstep_mem(m: Xm, i: X64, v: int)
    requires
        xregs_ok(m.r),
        xwf(i),
        i matches X64::MovLoad { b, disp, .. } ==> b % 8 != 4 && disp < 0x8000_0000,
        i matches X64::MovStore { b, disp, .. } ==> b % 8 != 4 && disp < 0x8000_0000,
        i is MovLoad || i is MovStore,
    ensures
        xstep(m, i, v) matches Some(p) && xregs_ok(p.r) && p.pc == m.pc + xlen(i) && p.cf == m.cf && p.zf == m.zf && p.xmm
            == m.xmm && match i {
            X64::MovLoad { d, b, disp } => p.r == m.r.update(d as int, (m.stk)((m.r[b as int] + disp) % m64()) % m64())
                && p.stk == m.stk,
            X64::MovStore { b, disp, s } => p.r == m.r && p.stk == xput(m.stk, (m.r[b as int] + disp) % m64(), m.r[s as int]),
            _ => true,
        },
{
    reveal(xmov_mem);
    lemma_xstep_ok(m, i, v);
}

/// A frame word `k` of a frame at `x`, word-aligned from the region's
/// base, inside the region with the frame's bytes `8 fw` above it: the
/// region word it is (`btsim::fr_word`'s index) is below [`xnf`], and its
/// address is the region's base plus 8 per word.
proof fn lemma_xbt_fr_index(e: BtEnv, x: int, k: int, fw: int)
    requires
        (x - e.frames) % 8 == 0,
        e.frames <= x,
        x + 8 * fw <= e.limit,
        0 <= k < fw,
    ensures
        0 <= (x - e.frames) / 8 + k < xnf(e),
        x + 8 * k == e.frames + 8 * ((x - e.frames) / 8 + k),
{
    let a = x - e.frames;
    let d = e.limit - e.frames;
    assert(a == 8 * (a / 8)) by (nonlinear_arith)
        requires
            a % 8 == 0,
            a >= 0,
    ;
    assert(8 * (a / 8 + k) + 8 <= d);
    assert(a / 8 + k < d / 8) by (nonlinear_arith)
        requires
            8 * (a / 8 + k) + 8 <= d,
            a / 8 + k >= 0,
    ;
}

// ---------------------------------------------------------------------
// The words an access reaches, and those the run writes.

/// Where `o`'s access from `m` lands, its first instruction's address
/// ([`xaddr`]): a subject unit inside the window, the 16 units of the
/// vector skip's load inside it too, a class map entry inside its 256
/// bytes, the vector skip's constants' two 16-byte loads one after the
/// other at `256 + 32k` past the class map, inside its 320 bytes (the map
/// and the 64 bytes of constants after it), a block word below the
/// block's words (a store's in the store range), a frame word inside the
/// region, at a word from its base. What the certificate's bound
/// (`btcheck::safe_bt`) of the same operation in the neutral run gives,
/// at the x86-64 address; the constants' bound is their operand's
/// (`check::wf_bt`'s `k < 2`).
pub(crate) open spec fn xaccess_ok(o: Op, m: Xm, rel: u32, e: BtEnv, sh: Shape) -> bool {
    let a = xaddr(m, x64s(o, rel)[0]);
    match o {
        Op::LoadUnit { .. } => e.base <= a < e.base + e.len,
        Op::VLoad => e.base <= a && a + 16 <= e.base + e.len,
        Op::LoadTable { t, .. } => if t == 9 {
            e.classes <= a < e.classes + 256
        } else {
            e.classes + 320 <= a < e.classes + 576
        },
        Op::VConstPair { k } => a == e.classes + 256 + 32 * k && xaddr(m, x64s(o, rel)[1]) == a + 16 && a + 32
            <= e.classes + 320,
        Op::LoadBlk { k, .. } => a == e.block + 8 * k && k < sh.bw,
        Op::StoreBlk { k, .. } => a == e.block + 8 * k && sh.slo <= k < sh.shi,
        Op::StoreFrame { .. } => e.frames <= a && a + 8 <= e.limit && (a - e.frames) % 8 == 0,
        Op::LoadFrame { .. } => e.frames <= a && a + 8 <= e.limit && (a - e.frames) % 8 == 0,
        _ => true,
    }
}

/// A word the operations' lowerings may write, from the entry rsp `sp`: a
/// block word in the store range (`Shape::slo..shi`), a word of the frame
/// region, or one of the frame's two spill words (x12's and x17's).
pub(crate) open spec fn xwritable_b(e: BtEnv, sh: Shape, sp: int, a: int) -> bool {
    ||| e.block + 8 * sh.slo <= a < e.block + 8 * sh.shi
    ||| e.frames <= a < e.limit
    ||| a == xsp(sp, 8) || a == xsp(sp, 9)
}

/// `t` is `u` but at the words the operations' lowerings may write
/// ([`xwritable_b`]).
#[verifier::opaque]
pub(crate) open spec fn xwrites_b(e: BtEnv, sh: Shape, sp: int, u: spec_fn(int) -> int, t: spec_fn(int) -> int) -> bool {
    forall|a: int| !xwritable_b(e, sh, sp, a) ==> #[trigger] t(a) == u(a)
}

/// JS1's write clause for x86-64 backtracking code: `t` is `u` but at the
/// words its lowerings may write ([`xwritable_b`]) and the six words the
/// prologue saves the callee-saved registers in, the frame's own words
/// and the block and frame region words the certificate bounds.
#[verifier::opaque]
pub(crate) open spec fn xwrites_bt(e: BtEnv, sh: Shape, sp: int, u: spec_fn(int) -> int, t: spec_fn(int) -> int) -> bool {
    forall|a: int|
        !xwritable_b(e, sh, sp, a) && a != xsp(sp, 1) && a != xsp(sp, 2) && a != xsp(sp, 3) && a != xsp(sp, 4) && a
            != xsp(sp, 5) && a != xsp(sp, 6) ==> #[trigger] t(a) == u(a)
}

/// [`xwrites_b`] holds of unchanged memory and composes.
proof fn lemma_xwrites_b(
    e: BtEnv,
    sh: Shape,
    sp: int,
    u: spec_fn(int) -> int,
    t: spec_fn(int) -> int,
    w: spec_fn(int) -> int,
)
    ensures
        xwrites_b(e, sh, sp, u, u),
        xwrites_b(e, sh, sp, u, t) && xwrites_b(e, sh, sp, t, w) ==> xwrites_b(e, sh, sp, u, w),
{
    reveal(xwrites_b);
}

/// What a memory operation's refinement concludes, from `c` and `m`: its
/// `mov` steps over its bytes as `op::bt::nstep_b` steps to the next
/// operation, the relation holds again ([`xbm_pre`]), the flags and
/// vector registers are as they were, only a word it may write is
/// written ([`xwrites_b`]), and its access lands where [`xaccess_ok`]
/// says.
pub(crate) open spec fn xbm_post(c: Bm, m: Xm, o: Op, e: BtEnv, sh: Shape, mem: BMem, sp: int, rel: u32) -> bool {
    &&& nstep_b(c, o, mem) matches Some(d) && xsteps(m, x64s(o, rel), nloaded_b(c, o, mem)) matches Some(b) && d.m.pc
        == c.m.pc + 1 && b.pc == m.pc + xslen(o) && xbm_pre(d, b, e, sh, mem, sp) && d.m.fa == c.m.fa && d.m.fb == c.m.fb
        && b.cf == m.cf && b.zf == m.zf && d.v == c.v && b.xmm == m.xmm && b.r[4] == m.r[4] && xwrites_b(
        e,
        sh,
        sp,
        m.stk,
        b.stk,
    )
    &&& xaccess_ok(o, m, rel, e, sh)
}

// ---------------------------------------------------------------------
// The memory operations, one at a time.

/// `LoadBlk`: `mov` into `t`'s register from block word `k`, which holds
/// the operation's loaded value.
#[verifier::spinoff_prover]
proof fn lemma_x64_bt_ldblk(c: Bm, m: Xm, t: u32, k: u32, e: BtEnv, sh: Shape, mem: BMem, sp: int, rel: u32, f: Facts)
    requires
        xmem_op_bt(Op::LoadBlk { t, k }),
        xbm_pre(c, m, e, sh, mem, sp),
        xbm_js1(c, Op::LoadBlk { t, k }, e, sh, f),
    ensures
        xbm_post(c, m, Op::LoadBlk { t, k }, e, sh, mem, sp, rel),
{
    hide(xstep);
    reveal(nstep_b);
    reveal(nstep_bt);
    reveal(xwrites_b);
    let o = Op::LoadBlk { t, k };
    let z = c.blk[k as int];
    lemma_xbt_at(c.m.x, m, 3);
    lemma_xbt_at(c.m.x, m, t as int);
    let i = X64::MovLoad { d: xp(t as int), b: 1, disp: (8 * k) as u32 };
    assert(x64s(o, rel) == seq![i]);
    lemma_xsteps1(m, i, z);
    lemma_xstep_mem(m, i, z);
    lemma_xbt_blk_word(e, sp, sh.bw as int, k as int);
    assert(xaddr(m, i) == xslot(e.block, k as int));
    let b = xstep(m, i, z)->0;
    assert(b.r == m.r.update(xp(t as int) as int, z % m64()));
    lemma_xbt_write(c.m.x, m, b, t as int, z % m64());
    let d = nstep_b(c, o, mem)->0;
    assert(d.m.x == c.m.x.update(t as int, z % m64()));
}

/// `StoreBlk`: `mov` of `t`'s register into block word `k`, in the store
/// range, which no other block word, frame region word or spill word is.
#[verifier::spinoff_prover]
proof fn lemma_x64_bt_stblk(c: Bm, m: Xm, t: u32, k: u32, e: BtEnv, sh: Shape, mem: BMem, sp: int, rel: u32, f: Facts)
    requires
        xmem_op_bt(Op::StoreBlk { t, k }),
        xbm_pre(c, m, e, sh, mem, sp),
        xbm_js1(c, Op::StoreBlk { t, k }, e, sh, f),
    ensures
        xbm_post(c, m, Op::StoreBlk { t, k }, e, sh, mem, sp, rel),
{
    hide(xstep);
    reveal(nstep_b);
    reveal(nstep_bt);
    let o = Op::StoreBlk { t, k };
    let bw = sh.bw as int;
    lemma_xbt_at(c.m.x, m, 3);
    lemma_xbt_at(c.m.x, m, t as int);
    let z = c.m.x[t as int];
    let i = X64::MovStore { b: 1, disp: (8 * k) as u32, s: xp(t as int) };
    assert(x64s(o, rel) == seq![i]);
    lemma_xsteps1(m, i, 0);
    lemma_xstep_mem(m, i, 0);
    lemma_xbt_blk_word(e, sp, bw, k as int);
    let a = xslot(e.block, k as int);
    assert(xaddr(m, i) == a);
    let b = xstep(m, i, 0)->0;
    assert(b.stk == xput(m.stk, a, z));
    assert forall|j: int| 0 <= j < 4 implies a != #[trigger] xspa(m.r[4], j) by {
        lemma_xbt_spill_range(sp, j);
    }
    lemma_xbt_put_regs(c.m.x, m, b, a, z);
    let d = nstep_b(c, o, mem)->0;
    assert(d.blk == c.blk.update(k as int, z));
    assert forall|j: int| 0 <= j < d.blk.len() implies (b.stk)(#[trigger] xslot(e.block, j)) == d.blk[j] by {
        lemma_xbt_blk_word(e, sp, bw, j);
    }
    assert forall|j: int| 0 <= j < xnf(e) implies (b.stk)(#[trigger] xslot(e.frames, j)) == d.fr[j] by {
        lemma_xbt_fr_word(e, sp, bw, j);
    }
    reveal(xwrites_b);
}

/// `StoreFrame`: `mov` of `t`'s register into word `k` of the frame at
/// x6 (rax), a word of the region: x6 is word-aligned from its base and
/// the push guard put the frame inside it.
#[verifier::spinoff_prover]
proof fn lemma_x64_bt_stfr(c: Bm, m: Xm, t: u32, k: u32, e: BtEnv, sh: Shape, mem: BMem, sp: int, rel: u32, f: Facts)
    requires
        xmem_op_bt(Op::StoreFrame { t, k }),
        xbm_pre(c, m, e, sh, mem, sp),
        xbm_js1(c, Op::StoreFrame { t, k }, e, sh, f),
    ensures
        xbm_post(c, m, Op::StoreFrame { t, k }, e, sh, mem, sp, rel),
{
    hide(xstep);
    reveal(nstep_b);
    reveal(nstep_bt);
    let o = Op::StoreFrame { t, k };
    let bw = sh.bw as int;
    let x6 = c.m.x[6];
    lemma_xbt_at(c.m.x, m, 6);
    lemma_xbt_at(c.m.x, m, t as int);
    let z = c.m.x[t as int];
    let i = X64::MovStore { b: 0, disp: (8 * k) as u32, s: xp(t as int) };
    assert(x64s(o, rel) == seq![i]);
    lemma_xsteps1(m, i, 0);
    lemma_xstep_mem(m, i, 0);
    lemma_xbt_fr_index(e, x6, k as int, sh.fw as int);
    let w = fr_word(mem, x6, k);
    assert(w == (x6 - e.frames) / 8 + k);
    lemma_xbt_fr_word(e, sp, bw, w);
    let a = xslot(e.frames, w);
    assert(xaddr(m, i) == a);
    let b = xstep(m, i, 0)->0;
    assert(b.stk == xput(m.stk, a, z));
    assert forall|j: int| 0 <= j < 4 implies a != #[trigger] xspa(m.r[4], j) by {
        lemma_xbt_spill_range(sp, j);
    }
    lemma_xbt_put_regs(c.m.x, m, b, a, z);
    let d = nstep_b(c, o, mem)->0;
    assert(d.fr == c.fr.update(w, z));
    assert(w < c.fr.len()) by {
        assert(xnf(e) <= c.fr.len()) by (nonlinear_arith)
            requires
                8 * c.fr.len() >= e.limit - e.frames,
                xnf(e) == (e.limit - e.frames) / 8,
        ;
    }
    assert forall|j: int| 0 <= j < d.blk.len() implies (b.stk)(#[trigger] xslot(e.block, j)) == d.blk[j] by {
        lemma_xbt_blk_word(e, sp, bw, j);
    }
    assert forall|j: int| 0 <= j < xnf(e) implies (b.stk)(#[trigger] xslot(e.frames, j)) == d.fr[j] by {
        lemma_xbt_fr_word(e, sp, bw, j);
    }
    reveal(xwrites_b);
}

/// A frame pointer ([`fp16`]) is word-aligned from the region's base when
/// the frame top is ([`xbt_al`]).
proof fn lemma_xbt_fp16(x6: int, x16: int, e: BtEnv, fs: int)
    requires
        fp16(x6, x16, e, fs),
        (x6 - e.frames) % 8 == 0,
        fs % 8 == 0,
    ensures
        (x16 - e.frames) % 8 == 0,
{
    reveal(fp16);
    reveal(al8);
    assert((x16 - e.frames) % 8 == 0) by (nonlinear_arith)
        requires
            (x16 - e.frames) % 8 == 0 || x16 == x6 || x16 + fs == x6,
            (x6 - e.frames) % 8 == 0,
            fs % 8 == 0,
    ;
}

/// `LoadFrame`: `mov` into `t`'s register from word `k` of the frame at
/// x16 (r10), a word of the region: the guard put the frame inside it and
/// made x16 a frame pointer ([`fp16`], `btcheck::Facts::fx`), so x16 is
/// word-aligned from the base.
#[verifier::spinoff_prover]
proof fn lemma_x64_bt_ldfr(c: Bm, m: Xm, t: u32, k: u32, e: BtEnv, sh: Shape, mem: BMem, sp: int, rel: u32, f: Facts)
    requires
        xmem_op_bt(Op::LoadFrame { t, k }),
        xbm_pre(c, m, e, sh, mem, sp),
        xbm_js1(c, Op::LoadFrame { t, k }, e, sh, f),
    ensures
        xbm_post(c, m, Op::LoadFrame { t, k }, e, sh, mem, sp, rel),
{
    hide(xstep);
    reveal(nstep_b);
    reveal(nstep_bt);
    reveal(xwrites_b);
    let o = Op::LoadFrame { t, k };
    let bw = sh.bw as int;
    let x16 = c.m.x[16];
    lemma_xbt_at(c.m.x, m, 16);
    lemma_xbt_at(c.m.x, m, t as int);
    let i = X64::MovLoad { d: xp(t as int), b: 10, disp: (8 * k) as u32 };
    assert(x64s(o, rel) == seq![i]);
    lemma_xbt_fp16(c.m.x[6], x16, e, fsb(sh));
    lemma_xbt_fr_index(e, x16, k as int, sh.fw as int);
    let w = fr_word(mem, x16, k);
    let z = c.fr[w];
    assert(z == nloaded_b(c, o, mem));
    lemma_xsteps1(m, i, z);
    lemma_xstep_mem(m, i, z);
    lemma_xbt_fr_word(e, sp, bw, w);
    assert(xaddr(m, i) == xslot(e.frames, w));
    let b = xstep(m, i, z)->0;
    assert(b.r == m.r.update(xp(t as int) as int, z % m64()));
    lemma_xbt_write(c.m.x, m, b, t as int, z % m64());
    let d = nstep_b(c, o, mem)->0;
    assert(d.m.x == c.m.x.update(t as int, z % m64()));
}

// ---------------------------------------------------------------------
// The scalar operations with memory.

/// The words of the block and the frame region are not the frame's spill
/// words, so a state whose memory is `s` but at those holds them as `s`
/// does.
proof fn lemma_xbt_mem_keep(c: Bm, d: Bm, s: spec_fn(int) -> int, t: spec_fn(int) -> int, e: BtEnv, sp: int, bw: int)
    requires
        xbt_mem(c, s, e),
        d.blk == c.blk,
        d.fr == c.fr,
        c.blk.len() == bw,
        xkeeps_spills(xsp(sp, 9), s, t),
        xbt_sep(e, sp, bw),
    ensures
        xbt_mem(d, t, e),
{
    reveal(xkeeps_spills);
    lemma_xbt_spill_range(sp, 2);
    lemma_xbt_spill_range(sp, 3);
    assert forall|j: int| 0 <= j < d.blk.len() implies t(#[trigger] xslot(e.block, j)) == d.blk[j] by {
        lemma_xbt_blk_word(e, sp, bw, j);
    }
    assert forall|j: int| 0 <= j < xnf(e) implies t(#[trigger] xslot(e.frames, j)) == d.fr[j] by {
        lemma_xbt_fr_word(e, sp, bw, j);
    }
}

/// A scalar operation keeps the frame top aligned ([`xbt_al`]): x6 is
/// set only to x16 under the push guard (x16 a frame above x6) or the pop
/// guard (a frame below), and a frame's bytes are a multiple of 8.
proof fn lemma_xbt_al_step(n: Mach, o: Op, v: int, e: BtEnv, sh: Shape, f: Facts)
    requires
        x64_op_bt(o),
        nstep(n, o, v) is Some,
        inv_bt(n, e),
        premise(e),
        shape_ok(sh),
        holds_bt(f, n, e, sh),
        ok_bt(f, a64(o), sh),
        f.fr,
        xbt_al(n.x, e),
    ensures
        xbt_al(nstep(n, o, v)->0.x, e),
{
    reveal(nstep_bt);
    let a = nstep(n, o, v)->0;
    let (x6, x16) = (n.x[6], n.x[16]);
    let fs = fsb(sh);
    assert(fs % 8 == 0);
    match o {
        Op::Mov { d, s } => {
            if d == 6 {
                assert(x16 == x6 + fs || x16 + fs == x6);
                assert((x16 - e.frames) % 8 == 0) by (nonlinear_arith)
                    requires
                        (x6 - e.frames) % 8 == 0,
                        fs % 8 == 0,
                        x16 == x6 + fs || x16 + fs == x6,
                ;
            }
        },
        _ => {},
    }
}

/// A scalar operation's access lands where [`xaccess_ok`] says: a unit
/// load's at the subject's base plus a position below the window's
/// length, a class load's at the class map plus a byte below 256 (the
/// certificate's bounds, `btcheck::safe_bt`, of the neutral state the
/// registers hold).
proof fn lemma_xbt_access_scalar(c: Bm, m: Xm, o: Op, rel: u32, e: BtEnv, sh: Shape, f: Facts, sp: int)
    requires
        x64_op_bt(o),
        x64_regs_bt(c.m.x, m),
        xbm_js1(c, o, e, sh, f),
        xbt_sep(e, sp, sh.bw as int),
    ensures
        xaccess_ok(o, m, rel, e, sh),
{
    match o {
        Op::LoadUnit { t, m: r } => {
            lemma_xbt_at(c.m.x, m, 0);
            lemma_xbt_at(c.m.x, m, r as int);
            assert(x64s(o, rel)[0] == X64::MovzxLoad { d: xp(t as int), b: 7, x: xp(r as int) });
        },
        Op::LoadTable { t, b } => {
            lemma_xbt_at(c.m.x, m, 5);
            lemma_xbt_at(c.m.x, m, t as int);
            assert(x64s(o, rel)[0] == X64::MovzxLoad { d: xp(t as int), b: 9, x: xp(t as int) });
        },
        _ => {},
    }
}

/// What a scalar operation's refinement concludes with memory: as
/// [`xpost_b`], and the block and the frame region in their words
/// ([`xbm_pre`]), only spill words written ([`xwrites_b`]), and its
/// access where [`xaccess_ok`] says.
pub(crate) open spec fn xbs_post(
    c: Bm,
    m: Xm,
    o: Op,
    e: BtEnv,
    sh: Shape,
    mem: BMem,
    sp: int,
    rel: u32,
    at: spec_fn(int) -> int,
    live: bool,
) -> bool {
    &&& nstep_b(c, o, mem) matches Some(d) ==> xsteps(m, x64s(o, rel), nloaded_b(c, o, mem)) matches Some(b) && b.pc
        == at(d.m.pc) && (nlive_after(live, o) ==> xflags(d.m, b)) && xbm_pre(d, b, e, sh, mem, sp) && b.r[4] == m.r[4]
        && xwrites_b(e, sh, sp, m.stk, b.stk)
    &&& xaccess_ok(o, m, rel, e, sh)
}

/// A scalar operation of the backtracking file with memory: the register
/// refinement ([`lemma_x64_step_b`]), the memory kept but at the spill
/// words, the xmm registers kept (no SSE form), the alignment
/// ([`lemma_xbt_al_step`]) and the access ([`lemma_xbt_access_scalar`]).
#[verifier::spinoff_prover]
proof fn lemma_x64_bt_scalar_b(
    c: Bm,
    m: Xm,
    o: Op,
    e: BtEnv,
    sh: Shape,
    mem: BMem,
    sp: int,
    rel: u32,
    at: spec_fn(int) -> int,
    live: bool,
    f: Facts,
)
    requires
        x64_op_bt(o),
        xbm_pre(c, m, e, sh, mem, sp),
        xbm_js1(c, o, e, sh, f),
        xpre_b(c.m, m, o, rel, at, live),
    ensures
        xbs_post(c, m, o, e, sh, mem, sp, rel, at, live),
{
    reveal(nstep_b);
    let v = nloaded_b(c, o, mem);
    lemma_x64_step_b(c.m, m, o, v, rel, at, live);
    lemma_xbt_access_scalar(c, m, o, rel, e, sh, f, sp);
    lemma_x64s_nosse_bt(o, rel);
    lemma_xsteps_xmm(m, x64s(o, rel), v);
    if let Some(d) = nstep_b(c, o, mem) {
        let b = xsteps(m, x64s(o, rel), v)->0;
        assert(d == Bm { m: nstep(c.m, o, v)->0, ..c });
        assert(b.xmm == m.xmm);
        lemma_xbt_mem_keep(c, d, m.stk, b.stk, e, sp, sh.bw as int);
        lemma_xbt_al_step(c.m, o, v, e, sh, f);
        lemma_xbt_slots(sp);
        reveal(xkeeps_spills);
        reveal(xwrites_b);
    }
}

// ---------------------------------------------------------------------
// The run.

/// The code the run with memory is proved for: operations x86-64 lowers
/// ([`x64_code_bt`]) under the flags rule, of the backtracking profile
/// (`op::bt::nbt_code`), whose placed aarch64 code is certified
/// (`btcheck::cert_bt` with facts `fs` for the layout `sh`), the
/// certificate the backtracking emitter's code carries.
pub(crate) open spec fn xbm_code(ws: Seq<u32>, os: Seq<Op>, fs: Seq<Facts>, sh: Shape) -> bool {
    &&& x64_code_bt(os)
    &&& nflags_ok(os)
    &&& nwf_code(os)
    &&& nbt_code(os)
    &&& cert_bt(ws, a64_placed(os), fs, sh)
}

/// Operation `q`'s word: its aarch64 lowering's first word at the run's
/// state is what the certificate bounds (`op::a64_at`): the operation's
/// own lowering ([`a64`]) but for a branch, whose offset the placement
/// sets, and whose bounds and operand rules read no offset.
proof fn lemma_xbm_js1_at(c: Bm, os: Seq<Op>, q: int, e: BtEnv, sh: Shape, f: Facts)
    requires
        0 <= q < os.len(),
        inv_bt(c.m, e),
        premise(e),
        shape_ok(sh),
        holds_bt(f, c.m, e, sh),
        ok_bt(f, a64_at(os, q), sh),
        f.fr,
        safe_bt(c.m, a64_at(os, q), e, sh),
        nbt(os[q]),
    ensures
        xbm_js1(c, os[q], e, sh, f),
{
    match os[q] {
        Op::Jump { .. } => {},
        Op::Br { .. } => {},
        Op::BrPos { .. } => {},
        Op::BrW { .. } => {},
        Op::BrX { .. } => {},
        _ => {},
    }
}

/// What one operation of the run with memory concludes, from `c` at
/// operation `c.m.pc` and `m` at its first byte: its instructions, each
/// reading its value of [`xvals_b`], step as `op::bt::nstep_b` does to
/// the next operation's first byte, the relation with memory kept
/// ([`xbm_pre`]), the flags related when live after it, rsp as it was and
/// only words the lowerings may write written ([`xwrites_b`]); and its
/// access lands where [`xaccess_ok`] says.
pub(crate) open spec fn xop_post_b(os: Seq<Op>, c: Bm, m: Xm, e: BtEnv, sh: Shape, mem: BMem, sp: int, live: bool) -> bool {
    let (q, o) = (c.m.pc, os[c.m.pc]);
    let l = xop(os, q).len();
    &&& xvals_b(c, o, mem, l as int).len() == l
    &&& nstep_b(c, o, mem) matches Some(n) ==> xrun(xcode(os), m, xvals_b(c, o, mem, l as int), l as nat) matches Some(b)
        && b.pc == xpos(os, n.m.pc) && (nlive_after(live, o) ==> xflags(n.m, b)) && xbm_pre(n, b, e, sh, mem, sp) && b.r[4]
        == m.r[4] && xwrites_b(e, sh, sp, m.stk, b.stk) && 1 <= n.m.pc <= os.len() && (n.m.pc < os.len() && os[n.m.pc] is Br
        ==> nlive_after(live, o))
    &&& xaccess_ok(o, m, xrel(os, q), e, sh)
}

/// One operation of the run with memory ([`xop_post_b`]): placed at its
/// first byte after the landing pad, its lowering steps as
/// `op::bt::nstep_b` does, through the register map, the spill words, the
/// block's and the frame region's words and the vector map ([`xbm_pre`]):
/// a vector operation by [`lemma_x64_op_bv`], any other by
/// [`lemma_x64_op_bs`].
proof fn lemma_x64_op_b(os: Seq<Op>, c: Bm, m: Xm, e: BtEnv, sh: Shape, mem: BMem, sp: int, live: bool, f: Facts)
    requires
        x64_code_bt(os),
        nflags_ok(os),
        1 <= c.m.pc < os.len(),
        os[c.m.pc] is Br ==> live,
        live ==> xflags(c.m, m),
        m.pc == xpos(os, c.m.pc),
        xbm_pre(c, m, e, sh, mem, sp),
        xbm_js1(c, os[c.m.pc], e, sh, f),
    ensures
        xop_post_b(os, c, m, e, sh, mem, sp, live),
{
    if xvec_op_bt(os[c.m.pc]) {
        lemma_x64_op_bv(os, c, m, e, sh, mem, sp, live, f);
    } else {
        lemma_x64_op_bs(os, c, m, e, sh, mem, sp, live, f);
    }
}

/// [`lemma_x64_op_b`] for a vector operation ([`lemma_x64_vop_b`]): the
/// constants' two loads each read their own value, any other's
/// instructions all one ([`lemma_x64_op_vrun`]); it writes no word and
/// neither sets nor reads the flags.
#[verifier::spinoff_prover]
proof fn lemma_x64_op_bv(os: Seq<Op>, c: Bm, m: Xm, e: BtEnv, sh: Shape, mem: BMem, sp: int, live: bool, f: Facts)
    requires
        x64_code_bt(os),
        nflags_ok(os),
        1 <= c.m.pc < os.len(),
        os[c.m.pc] is Br ==> live,
        xvec_op_bt(os[c.m.pc]),
        m.pc == xpos(os, c.m.pc),
        xbm_pre(c, m, e, sh, mem, sp),
        xbm_js1(c, os[c.m.pc], e, sh, f),
    ensures
        xop_post_b(os, c, m, e, sh, mem, sp, live),
{
    hide(xstep);
    hide(xsteps);
    hide(x64s);
    hide(xbm_pre);
    let q = c.m.pc;
    let o = os[q];
    let rel = xrel(os, q);
    lemma_x64_place(os, q);
    lemma_x64_op_vrun(os, q, c, m, mem);
    lemma_x64_vop_b(c, m, o, e, sh, mem, sp, rel, f);
    lemma_xwrites_b(e, sh, sp, m.stk, m.stk, m.stk);
    assert(!nsets(o) && !(o is Br));
    reveal(nstep_b);
    if let Some(n) = nstep_b(c, o, mem) {
        lemma_nstep_pc_bm(c.m, o, nloaded_b(c, o, mem));
        lemma_flags_next(os, c.m, live, n.m.pc);
    }
}

/// [`lemma_x64_op_b`] for a scalar operation, a memory operation and the
/// return: a memory operation by its own lemma, a scalar one by
/// [`lemma_x64_bt_scalar_b`]; their instructions all read the value the
/// operation loads (`op::bt::nloaded_b`).
#[verifier::spinoff_prover]
proof fn lemma_x64_op_bs(os: Seq<Op>, c: Bm, m: Xm, e: BtEnv, sh: Shape, mem: BMem, sp: int, live: bool, f: Facts)
    requires
        x64_code_bt(os),
        nflags_ok(os),
        1 <= c.m.pc < os.len(),
        os[c.m.pc] is Br ==> live,
        !xvec_op_bt(os[c.m.pc]),
        live ==> xflags(c.m, m),
        m.pc == xpos(os, c.m.pc),
        xbm_pre(c, m, e, sh, mem, sp),
        xbm_js1(c, os[c.m.pc], e, sh, f),
    ensures
        xop_post_b(os, c, m, e, sh, mem, sp, live),
{
    let q = c.m.pc;
    let o = os[q];
    let v = nloaded_b(c, o, mem);
    let rel = xrel(os, q);
    lemma_x64_op_run_b(os, q, m, v);
    lemma_x64_fits(os, q);
    lemma_x64_place(os, q);
    assert(x64_op_bt(o) || xmem_op_bt(o) || o is Ret);
    assert(xvals_b(c, o, mem, xop(os, q).len() as int) == vrep(v, xop(os, q).len() as int));
    if o is Ret {
        // The run stops here: the epilogue is the frame's
        // (`lemma_x64_abi_bm`).
        reveal(nstep_b);
    } else if xmem_op_bt(o) {
        match o {
            Op::LoadBlk { t, k } => lemma_x64_bt_ldblk(c, m, t, k, e, sh, mem, sp, rel, f),
            Op::StoreBlk { t, k } => lemma_x64_bt_stblk(c, m, t, k, e, sh, mem, sp, rel, f),
            Op::StoreFrame { t, k } => lemma_x64_bt_stfr(c, m, t, k, e, sh, mem, sp, rel, f),
            Op::LoadFrame { t, k } => lemma_x64_bt_ldfr(c, m, t, k, e, sh, mem, sp, rel, f),
            _ => {},
        }
        assert(!nsets(o) && !(o is Br));
    } else {
        let at = |p: int| xpos(os, p);
        assert(xpre_b(c.m, m, o, rel, at, live));
        lemma_x64_bt_scalar_b(c, m, o, e, sh, mem, sp, rel, at, live, f);
    }
    reveal(nstep_b);
    if let Some(n) = nstep_b(c, o, mem) {
        lemma_nstep_pc_bm(c.m, o, v);
        lemma_flags_next(os, c.m, live, n.m.pc);
    }
}

/// An operation's next one is the one after it or its branch target.
proof fn lemma_nstep_pc_bm(m: Mach, o: Op, v: int)
    ensures
        nstep(m, o, v) matches Some(a) ==> a.pc == m.pc + 1 || (super::super::nbranch(o) && a.pc == super::super::ntarget(
            m.pc,
            o,
        )),
        nstep(m, o, v) matches Some(a) ==> super::super::nnext_pc(m, o) == Some(a.pc),
{
}

/// Running `j` operations, then `k`, is running `j + k`.
proof fn lemma_nexec_b_split(os: Seq<Op>, c: Bm, mem: BMem, j: nat, k: nat)
    ensures
        nexec_b(os, c, mem, j + k) == match nexec_b(os, c, mem, j) {
            None => None,
            Some(d) => nexec_b(os, d, mem, k),
        },
    decreases j,
{
    if j > 0 && 0 <= c.m.pc < os.len() {
        if let Some(n) = nstep_b(c, os[c.m.pc], mem) {
            lemma_nexec_b_split(os, n, mem, (j - 1) as nat, k);
            assert((j - 1) as nat + k == (j + k - 1) as nat);
        }
    }
}

/// The values each instruction of the first `k` operations [`nexec_b`]
/// takes from `c` reads: each operation's instructions theirs of
/// [`xvals_b`] (the value it loads, `op::bt::nloaded_b`, but for the
/// vector skip's loads, which read their bytes as 128-bit values).
pub(crate) open spec fn xvs_b(os: Seq<Op>, c: Bm, mem: BMem, k: nat) -> Seq<int>
    decreases k,
{
    if k > 0 && 0 <= c.m.pc < os.len() {
        let w = xvals_b(c, os[c.m.pc], mem, xop(os, c.m.pc).len() as int);
        match nstep_b(c, os[c.m.pc], mem) {
            Some(n) => w + xvs_b(os, n, mem, (k - 1) as nat),
            None => w,
        }
    } else {
        Seq::empty()
    }
}

/// The certificate at the run's `j`-th state `c` from the entry `c0`:
/// [`xbm_js1`] of its operation under its word's facts.
proof fn lemma_xbm_js1_run(
    ws: Seq<u32>,
    os: Seq<Op>,
    fs: Seq<Facts>,
    sh: Shape,
    e: BtEnv,
    c0: Bm,
    mem: BMem,
    j: nat,
    c: Bm,
)
    requires
        xbm_code(ws, os, fs, sh),
        entry_bt(c0.m, e),
        nexec_b(os, c0, mem, j) == Some(c),
    ensures
        0 <= c.m.pc < os.len(),
        0 <= pos(os, c.m.pc) < fs.len(),
        xbm_js1(c, os[c.m.pc], e, sh, fs[pos(os, c.m.pc)]),
{
    lemma_cert_bt_safe_b(ws, os, fs, sh, e, c0, mem, j);
    lemma_cert_bt_op(ws, os, fs, sh, c.m.pc);
    lemma_xbm_js1_at(c, os, c.m.pc, e, sh, fs[pos(os, c.m.pc)]);
}

/// The placed x86-64 code runs as the operations do with the backtracking
/// profile's memory (`op::bt::nexec_b`), through the register map, the
/// spill words, the block's and the frame region's words ([`xbm_pre`]):
/// from the first byte of an operation after the landing pad that the
/// certified run reaches from the entry `c0` in `j` operations, with the
/// flags related when `live` (live at a `Br`), through the instructions of
/// the first `k` operations `nexec_b` takes, each reading its value
/// ([`xvs_b`]), the state is related to the operations'
/// at the first byte of their operation, rsp is as it was, only words the
/// lowerings may write are written ([`xwrites_b`]), and the access of the
/// operation it is at lands where [`xaccess_ok`] says: the certificate's
/// bound of the neutral state, carried to the x86-64 address.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_x64_exec_b(
    ws: Seq<u32>,
    os: Seq<Op>,
    fs: Seq<Facts>,
    sh: Shape,
    e: BtEnv,
    c0: Bm,
    mem: BMem,
    j: nat,
    c: Bm,
    m: Xm,
    live: bool,
    sp: int,
    k: nat,
)
    requires
        xbm_code(ws, os, fs, sh),
        entry_bt(c0.m, e),
        nexec_b(os, c0, mem, j) == Some(c),
        1 <= c.m.pc,
        c.m.pc < os.len() && os[c.m.pc] is Br ==> live,
        live ==> xflags(c.m, m),
        m.pc == xpos(os, c.m.pc),
        xbm_pre(c, m, e, sh, mem, sp),
    ensures
        nexec_b(os, c, mem, k) matches Some(d) ==> {
            let w = xvs_b(os, c, mem, k);
            &&& 1 <= d.m.pc < os.len()
            &&& xrun(xcode(os), m, w, w.len() as nat) matches Some(b) && b.pc == xpos(os, d.m.pc) && xbm_pre(d, b, e, sh, mem, sp)
                && b.r[4] == m.r[4] && xwrites_b(e, sh, sp, m.stk, b.stk) && xaccess_ok(os[d.m.pc], b, xrel(os, d.m.pc), e, sh)
        },
    decreases k,
{
    lemma_xwrites_b(e, sh, sp, m.stk, m.stk, m.stk);
    lemma_xbm_js1_run(ws, os, fs, sh, e, c0, mem, j, c);
    let q = c.m.pc;
    let o = os[q];
    let f = fs[pos(os, q)];
    lemma_x64_op_b(os, c, m, e, sh, mem, sp, live, f);
    if k > 0 {
        if let Some(n) = nstep_b(c, o, mem) {
            let code = xcode(os);
            let c1 = xop(os, q).len();
            let w1 = xvals_b(c, o, mem, c1 as int);
            let b1 = xrun(code, m, w1, c1 as nat)->0;
            lemma_nexec_b_split(os, c0, mem, j, 1);
            reveal_with_fuel(nexec_b, 2);
            assert(nexec_b(os, c0, mem, j + 1) == Some(n));
            lemma_x64_exec_b(ws, os, fs, sh, e, c0, mem, j + 1, n, b1, nlive_after(live, o), sp, (k - 1) as nat);
            let w2 = xvs_b(os, n, mem, (k - 1) as nat);
            assert(xvs_b(os, c, mem, k) == w1 + w2);
            lemma_xrun_then(code, m, w1, w2);
            if let Some(d) = nexec_b(os, n, mem, (k - 1) as nat) {
                let b = xrun(code, b1, w2, w2.len() as nat)->0;
                lemma_xwrites_b(e, sh, sp, m.stk, b1.stk, b.stk);
            }
        }
    }
}

// ---------------------------------------------------------------------
// The frame around the run.

/// The x86-64 state `x` at the first instruction of a System V call of
/// the backtracking entry with the neutral entry `c0`'s registers
/// ([`xcall_bt`](super::xbt::xcall_bt)), the block and the frame region
/// in their words ([`xbt_mem`]) and apart from each other and the frame
/// ([`xbt_sep`]), of the sizes the caller allocated, and the xmm
/// registers holding the entry's vector registers' 16 lanes through the
/// vector map ([`xvnorm`]), as `lemma_x64_abi_c`'s entry does.
pub(crate) open spec fn xentry_b(c0: Bm, x: Xm, e: BtEnv, sh: Shape, mem: BMem) -> bool {
    &&& x.pc == 0
    &&& super::xbt::xcall_bt(c0.m.x, x)
    &&& vregs_rel(x64_vmap(), xvnorm(c0.v), x.xmm)
    &&& xbt_sep(e, x.r[4], sh.bw as int)
    &&& xbt_mem(c0, x.stk, e)
    &&& c0.blk.len() == sh.bw
    &&& 8 * c0.fr.len() >= e.limit - e.frames
    &&& mem.frames == e.frames
}

/// The words the prologue saves the registers in are none of the block's
/// or the frame region's.
proof fn lemma_xbt_mem_frame(c: Bm, s: spec_fn(int) -> int, t: spec_fn(int) -> int, e: BtEnv, sp: int, bw: int)
    requires
        xbt_mem(c, s, e),
        c.blk.len() == bw,
        super::xkeeps_frame(sp, s, t),
        xbt_sep(e, sp, bw),
    ensures
        xbt_mem(c, t, e),
{
    reveal(super::xkeeps_frame);
    super::lemma_xsp(sp);
    assert forall|j: int| 0 <= j < c.blk.len() implies t(#[trigger] xslot(e.block, j)) == c.blk[j] by {
        lemma_xbt_blk_word(e, sp, bw, j);
    }
    assert forall|j: int| 0 <= j < xnf(e) implies t(#[trigger] xslot(e.frames, j)) == c.fr[j] by {
        lemma_xbt_fr_word(e, sp, bw, j);
    }
}

/// The lowerings' writes ([`xwrites_b`]) miss the frame's saved words and
/// the return address's, so the frame stays intact; with the prologue's
/// they are JS1's ([`xwrites_bt`]).
proof fn lemma_xbt_frame_body(x: Xm, p: Xm, b: Xm, e: BtEnv, sh: Shape)
    requires
        0 <= x.r[4] < m64(),
        shape_ok(sh),
        xbt_sep(e, x.r[4], sh.bw as int),
        xframe(x, p),
        super::xkeeps_frame(x.r[4], x.stk, p.stk),
        b.r[4] == p.r[4],
        xwrites_b(e, sh, x.r[4], p.stk, b.stk),
    ensures
        xframe(x, b),
        xwrites_bt(e, sh, x.r[4], x.stk, b.stk),
{
    let sp = x.r[4];
    reveal(xwrites_b);
    reveal(xwrites_bt);
    reveal(super::xkeeps_frame);
    super::lemma_xsp(sp);
    lemma_xbt_slots(sp);
    assert forall|j: int| 0 <= j <= 6 implies !xwritable_b(e, sh, sp, #[trigger] xsp(sp, j)) by {
        assert(xsp(sp, j) == sp - 8 * j);
    }
    assert(!xwritable_b(e, sh, sp, xsp(sp, 0)));
    assert(!xwritable_b(e, sh, sp, xsp(sp, 1)) && !xwritable_b(e, sh, sp, xsp(sp, 2)) && !xwritable_b(e, sh, sp, xsp(sp, 3)));
    assert(!xwritable_b(e, sh, sp, xsp(sp, 4)) && !xwritable_b(e, sh, sp, xsp(sp, 5)) && !xwritable_b(e, sh, sp, xsp(sp, 6)));
}

/// JS3''s run and JS1 for x86-64 backtracking code, the System V frame
/// around the run with memory: called at its first byte by a System V
/// call of the backtracking entry ([`xentry_b`]), with the landing pad
/// there, after the instructions of the first `k >= 1` operations
/// `op::bt::nexec_b` takes from the certified entry `c0` ([`xvs_b`]):
/// - the state is related to the operations' ([`xbm_pre`]: registers,
///   spill words, block and frame region words, the frame pointers
///   aligned, the xmm registers holding the vector registers) at the
///   first byte of their operation, the frame intact
///   ([`xframe`]) with rsp 16-byte aligned, the access of the operation it
///   is at lands where [`xaccess_ok`] says (the certificate's bound of
///   the neutral state at that operation, at the x86-64 address), and only
///   block words in the store range, frame region words and the frame's
///   own words are written ([`xwrites_bt`]);
/// - at a `Ret`, its epilogue reaches the `ret` with rax holding the
///   neutral x0 (the status), rbx, r12-r15, rsp, rbp and the return
///   address's word as at entry, the block's words holding the operations'
///   block, and still only those words written.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_x64_abi_bm(
    ws: Seq<u32>,
    os: Seq<Op>,
    fs: Seq<Facts>,
    sh: Shape,
    e: BtEnv,
    c0: Bm,
    mem: BMem,
    x: Xm,
    k: nat,
)
    requires
        xbm_code(ws, os, fs, sh),
        os.len() >= 1,
        os[0] is Entry,
        entry_bt(c0.m, e),
        xentry_b(c0, x, e, sh, mem),
    ensures
        1 <= k ==> (nexec_b(os, c0, mem, k) matches Some(d) ==> {
            let code = xcode(os);
            let w = xvs_b(os, c0, mem, k);
            let sp = x.r[4];
            &&& 0 <= d.m.pc < os.len()
            &&& xrun(code, x, w, w.len() as nat) matches Some(b) && b.pc == xpos(os, d.m.pc) && xbm_pre(d, b, e, sh, mem, sp)
                && xframe(x, b) && b.r[4] % 16 == 0 && xaccess_ok(os[d.m.pc], b, xrel(os, d.m.pc), e, sh) && xwrites_bt(
                e,
                sh,
                sp,
                x.stk,
                b.stk,
            )
            &&& os[d.m.pc] is Ret ==> (xrun(code, x, w + vrep(0, 8), w.len() + 8) matches Some(c) && 0 <= c.pc < code.len()
                && code[c.pc] == Some(X64::Ret) && c.r[0] == d.m.x[0] && c.r[3] == x.r[3] && c.r[12] == x.r[12] && c.r[13]
                == x.r[13] && c.r[14] == x.r[14] && c.r[15] == x.r[15] && c.r[4] == x.r[4] && c.r[5] == x.r[5] && (c.stk)(
                sp,
            ) == (x.stk)(sp) && xbt_mem(d, c.stk, e) && xwrites_bt(e, sh, sp, x.stk, c.stk))
        }),
{
    if k >= 1 {
        if let Some(d) = nexec_b(os, c0, mem, k) {
            let code = xcode(os);
            let sp = x.r[4];
            let c1 = Bm { m: Mach { pc: 1, ..c0.m }, ..c0 };
            lemma_xbm_entry(ws, os, fs, sh, e, c0, mem, x);
            let p = xrun(code, x, vrep(0, 14), 14)->0;
            lemma_nexec_b_split(os, c0, mem, 1, (k - 1) as nat);
            assert(1 + (k - 1) as nat == k);
            let w1 = xvs_b(os, c1, mem, (k - 1) as nat);
            let w = vrep(0, 14) + w1;
            assert(xvs_b(os, c0, mem, k) == w);
            lemma_x64_exec_b(ws, os, fs, sh, e, c0, mem, 1, c1, p, false, sp, (k - 1) as nat);
            lemma_xrun_then(code, x, vrep(0, 14), w1);
            let b = xrun(code, p, w1, w1.len() as nat)->0;
            lemma_xbt_frame_body(x, p, b, e, sh);
            if os[d.m.pc] is Ret {
                lemma_xbt_at(d.m.x, b, 0);
                super::xbt::lemma_x64_abi_ret_b(os, d.m.pc, x, b, w);
            }
        }
    }
}

/// [`lemma_x64_abi_bm`]'s entry: the neutral landing pad moves only the
/// pc and loads nothing; the prologue leaves the relation with memory
/// ([`xbm_pre`]: the pushes miss the block and the frame region, x6 is the
/// region's base, aligned as [`xbt_al`] asks), the
/// frame saved and rsp 16-byte aligned, at operation 1's first byte; no
/// `Br` is first after the landing pad (the flags rule: nothing before it
/// sets the flags).
#[verifier::spinoff_prover]
proof fn lemma_xbm_entry(ws: Seq<u32>, os: Seq<Op>, fs: Seq<Facts>, sh: Shape, e: BtEnv, c0: Bm, mem: BMem, x: Xm)
    requires
        xbm_code(ws, os, fs, sh),
        os.len() >= 1,
        os[0] is Entry,
        entry_bt(c0.m, e),
        xentry_b(c0, x, e, sh, mem),
    ensures
        ({
            let c1 = Bm { m: Mach { pc: 1, ..c0.m }, ..c0 };
            let sp = x.r[4];
            &&& nexec_b(os, c0, mem, 1) == Some(c1)
            &&& nstep_b(c0, os[0], mem) == Some(c1)
            &&& nloaded_b(c0, os[0], mem) == 0
            &&& xop(os, 0).len() == 14
            &&& xrun(xcode(os), x, vrep(0, 14), 14) matches Some(p) && p.pc == xpos(os, 1) && xbm_pre(c1, p, e, sh, mem, sp)
                && xframe(x, p) && p.r[4] % 16 == 0 && p.r[4] == xsp(sp, 9) && super::xkeeps_frame(sp, x.stk, p.stk)
            &&& shape_ok(sh)
            &&& os.len() > 1 ==> !(os[1] is Br)
        }),
{
    lemma_xbm_entry_n(os, c0, mem);
    lemma_xbm_entry_x(os, c0, e, sh, mem, x);
    lemma_cert_bt_op(ws, os, fs, sh, 0);
    assert(os.len() > 1 ==> !(os[1] is Br)) by {
        if os.len() > 1 && os[1] is Br {
            assert(nsets(os[0]) || os[0] is Br);
        }
    }
}

/// The neutral landing pad: one step to operation 1, loading nothing.
proof fn lemma_xbm_entry_n(os: Seq<Op>, c0: Bm, mem: BMem)
    requires
        nbt_code(os),
        os.len() >= 1,
        os[0] is Entry,
        c0.m.pc == 0,
    ensures
        ({
            let c1 = Bm { m: Mach { pc: 1, ..c0.m }, ..c0 };
            &&& nexec_b(os, c0, mem, 1) == Some(c1)
            &&& nstep_b(c0, os[0], mem) == Some(c1)
            &&& nloaded_b(c0, os[0], mem) == 0
        }),
{
    reveal(nstep_b);
    reveal(nstep_bt);
    assert(nbt(os[0]));
    let c1 = Bm { m: Mach { pc: 1, ..c0.m }, ..c0 };
    assert(nstep_b(c0, os[0], mem) == Some(c1));
    reveal_with_fuel(nexec_b, 2);
}

/// The prologue from the call: the relation with memory at operation 1
/// ([`xbm_pre`]), the frame saved, rsp 16-byte aligned.
#[verifier::spinoff_prover]
proof fn lemma_xbm_entry_x(os: Seq<Op>, c0: Bm, e: BtEnv, sh: Shape, mem: BMem, x: Xm)
    requires
        x64_code_bt(os),
        os.len() >= 1,
        os[0] is Entry,
        entry_bt(c0.m, e),
        xentry_b(c0, x, e, sh, mem),
    ensures
        ({
            let c1 = Bm { m: Mach { pc: 1, ..c0.m }, ..c0 };
            let sp = x.r[4];
            &&& xop(os, 0).len() == 14
            &&& xrun(xcode(os), x, vrep(0, 14), 14) matches Some(p) && p.pc == xpos(os, 1) && xbm_pre(c1, p, e, sh, mem, sp)
                && xframe(x, p) && p.r[4] % 16 == 0 && p.r[4] == xsp(sp, 9) && super::xkeeps_frame(sp, x.stk, p.stk)
        }),
{
    let sp = x.r[4];
    assert(xop(os, 0) == super::xpro());
    super::xbt::lemma_x64_abi_b_pro(os, c0.m, x);
    let p = xrun(xcode(os), x, vrep(0, 14), 14)->0;
    lemma_xbt_mem_frame(c0, x.stk, p.stk, e, sp, sh.bw as int);
    let c1 = Bm { m: Mach { pc: 1, ..c0.m }, ..c0 };
    assert(xbt_al(c1.m.x, e));
    lemma_x64_op_run_b(os, 0, x, 0);
    super::lemma_xpro(x, 0);
    lemma_x64_vmap();
    reveal(xvec_rel);
    assert forall|r: int| #[trigger] vfile(r) implies (p.xmm)(x64_vmap()(r)) == xvnorm(c0.v)(r) by {
        assert((x.xmm)(x64_vmap()(r)) == xvnorm(c0.v)(r));
        assert((p.xmm)(x64_vmap()(r)) == (x.xmm)(x64_vmap()(r)));
    }
}

} // verus!
