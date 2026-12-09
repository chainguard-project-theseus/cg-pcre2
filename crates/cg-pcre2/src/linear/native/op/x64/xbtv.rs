//! x86-64's lowering of the backtracking profile's vector operations
//! ([`xvec_op_bt`]: the vector skip's constants, the subject's 16 units,
//! its two exit ranges' tests, the narrowed mask and the first set lane),
//! proved a refinement of their meaning with memory (`op::bt::nstep_b`)
//! through the backtracking register map and the vector map
//! ([`x64_vmap`]), inside the relation of the run with memory
//! ([`xbm_pre`], which holds the vector registers as [`xvec_rel`]).
//!
//! The constants (`Op::VConstPair`) are the one vector operation the
//! linear profile lacks: two `movdqu` loads from r9 (x5, the class map)
//! plus `256 + 32k` and `272 + 32k` ([`xvpair`]). A `movdqu` reads the
//! value the run supplies, and each of the two reads its own 16 bytes, so
//! the values the run supplies are one per instruction ([`xvals_b`]).
//! The other four are the linear profile's, lowered alike, and their
//! refinement is the linear one (`lemma_x64_vop`, `lemma_x64_vmask`,
//! `lemma_x64_vfirst`) of the same state seen as the linear profile's
//! ([`xcm_b`]; the narrowed mask and the first set lane, which write x10
//! and x2, through the renaming [`xren_m`]).
//!
//! What is proved:
//! - [`lemma_x64_vop_b`]: each steps over its bytes as `nstep_b` steps to
//!   the next operation, the relation kept, no word written, and its
//!   loads where [`xaccess_ok`] says: the 16 units inside the window (the
//!   certificate's `x2 + 16 <= len`), the constants' 32 bytes inside the
//!   class map's 320 at `256 + 32k`, the second load 16 bytes past the
//!   first.
//! - [`lemma_x64_op_run_pair`]: the placed code runs the constants' two
//!   loads in turn, each reading its own value.
//!
//! Nothing here is executable or trusted: the instruction model is
//! S-jit-2-x64's.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::btcheck::{BtEnv, Facts, Shape};
#[cfg(verus_keep_ghost)]
use super::super::super::btsim::{BMem, Bm};
#[cfg(verus_keep_ghost)]
use super::super::super::check::{Mach, m64};
#[cfg(verus_keep_ghost)]
use super::super::super::sim::{Cm, Mem};
#[cfg(verus_keep_ghost)]
use super::super::super::vsim::vset;
#[cfg(verus_keep_ghost)]
use super::super::bt::{nloaded_b, nstep_b};
#[cfg(verus_keep_ghost)]
use super::super::lin::{nstep_c, nvregs};
#[cfg(verus_keep_ghost)]
use super::super::{Op, nstep_bt, vrep};
#[cfg(verus_keep_ghost)]
use super::xbt::{
    lemma_x64_code_bt_placed, lemma_x64_op_run_b, lemma_x64s_wf_vec, lemma_xbt_at, lemma_xbt_len,
    lemma_xbt_lin, lemma_xbt_unlin, lemma_xren_upd, x64_code_bt, x64_regs_bt, xren_m, xren_x,
    xspills,
};
#[cfg(verus_keep_ghost)]
use super::xbtm::{xaccess_ok, xbm_js1, xbm_pre};
#[cfg(verus_keep_ghost)]
use super::{
    Sse, X64, Xm, lemma_mod64, lemma_x64_place_code, lemma_x64_vfirst, lemma_x64_vmap,
    lemma_x64_vmask, lemma_x64_vop, lemma_xlanes, lemma_xrun_seq, lemma_xrun_then, lemma_xsteps1,
    lemma_xvrel_put, x64_vmap, x64s, xaddr, xcode, xle128, xop, xpos, xrel, xrun, xslen, xstep,
    xsteps, xvec, xvec_op, xvec_op_bt, xvec_rel, xvops,
};

verus! {

// ---------------------------------------------------------------------
// The values the loads read.

/// The value the instructions of `o`'s lowering read from `c`: the
/// subject's 16 units at x2 as one 128-bit value ([`xle128`]) for the
/// subject's load, the bytes `op::bt::nvregs_b` loads, as the linear
/// profile's `xloaded`; for any other operation the value it loads
/// (`op::bt::nloaded_b`).
pub(crate) open spec fn xloaded_b(c: Bm, o: Op, mem: BMem) -> int {
    match o {
        Op::VLoad => xle128(mem.subj.subrange(c.m.x[2], c.m.x[2] + 16)),
        _ => nloaded_b(c, o, mem),
    }
}

/// The values the `l` instructions of `o`'s lowering read from `c`, one
/// each: the constants' two loads the two 16-byte halves of range `k`'s
/// 32 bytes past the class map (`BMem::vk`, the bytes `op::bt::nvregs_b`
/// loads), every other operation's instructions [`xloaded_b`].
pub(crate) open spec fn xvals_b(c: Bm, o: Op, mem: BMem, l: int) -> Seq<int> {
    match o {
        Op::VConstPair { k } => seq![
            xle128(mem.vk.subrange(32 * k, 32 * k + 16)),
            xle128(mem.vk.subrange(32 * k + 16, 32 * k + 32)),
        ],
        _ => vrep(xloaded_b(c, o, mem), l),
    }
}

/// `o`'s lowering run from `m`, each instruction reading its value of
/// [`xvals_b`]: the constants' two loads in turn, any other lowering's
/// instructions all reading [`xloaded_b`].
pub(crate) open spec fn xvsteps_b(m: Xm, o: Op, rel: u32, c: Bm, mem: BMem) -> Option<Xm> {
    match o {
        Op::VConstPair { .. } => {
            let vs = xvals_b(c, o, mem, 2);
            match xstep(m, x64s(o, rel)[0], vs[0]) {
                None => None,
                Some(p) => xstep(p, x64s(o, rel)[1], vs[1]),
            }
        },
        _ => xsteps(m, x64s(o, rel), xloaded_b(c, o, mem)),
    }
}

/// From the constants' first byte, the placed code runs their two loads
/// in turn, the first reading `a`, the second `b`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_x64_op_run_pair(os: Seq<Op>, q: int, m: Xm, a: int, b: int)
    requires
        x64_code_bt(os),
        0 <= q < os.len(),
        os[q] is VConstPair,
        m.pc == xpos(os, q),
    ensures
        xop(os, q).len() == 2,
        xrun(xcode(os), m, seq![a, b], 2) == match xstep(m, xop(os, q)[0], a) {
            None => None,
            Some(p) => xstep(p, xop(os, q)[1], b),
        },
{
    hide(xstep);
    let code = xcode(os);
    let is = xop(os, q);
    assert(xvec_op_bt(os[q]) && is.len() == 2) by {
        lemma_x64_code_bt_placed(os);
    }
    lemma_x64_code_bt_placed(os);
    lemma_x64_place_code(os, q);
    lemma_x64s_wf_vec(os[q], xrel(os, q));
    lemma_xrun_seq(code, m, is, a, 1);
    assert(is.subrange(0, 1) =~= seq![is[0]]);
    lemma_xsteps1(m, is[0], a);
    reveal_with_fuel(xrun, 2);
    lemma_xrun_then(code, m, vrep(a, 1), vrep(b, 1));
    assert(vrep(a, 1) + vrep(b, 1) =~= seq![a, b]);
}

/// From a vector operation's first byte, the placed code runs its
/// lowering ([`xvsteps_b`]), each instruction reading its value of
/// [`xvals_b`], one per instruction.
pub(crate) proof fn lemma_x64_op_vrun(os: Seq<Op>, q: int, c: Bm, m: Xm, mem: BMem)
    requires
        x64_code_bt(os),
        0 <= q < os.len(),
        xvec_op_bt(os[q]),
        m.pc == xpos(os, q),
    ensures
        ({
            let l = xop(os, q).len();
            &&& xvals_b(c, os[q], mem, l as int).len() == l
            &&& xrun(xcode(os), m, xvals_b(c, os[q], mem, l as int), l as nat) == xvsteps_b(m, os[q], xrel(os, q), c, mem)
        }),
{
    let o = os[q];
    if o is VConstPair {
        let vs = xvals_b(c, o, mem, 2);
        lemma_x64_op_run_pair(os, q, m, vs[0], vs[1]);
        assert(vs =~= seq![vs[0], vs[1]]);
    } else {
        lemma_x64_op_run_b(os, q, m, xloaded_b(c, o, mem));
    }
}

// ---------------------------------------------------------------------
// The refinement.

/// What a vector operation's refinement concludes, from `c` and `m`: its
/// lowering ([`xvsteps_b`]) steps over its bytes as `op::bt::nstep_b`
/// steps to the next operation, the relation holds again ([`xbm_pre`]),
/// with rsp and every word as they were, and its loads land where
/// [`xaccess_ok`] says.
pub(crate) open spec fn xbv_post(c: Bm, m: Xm, o: Op, e: BtEnv, sh: Shape, mem: BMem, sp: int, rel: u32) -> bool {
    &&& nstep_b(c, o, mem) matches Some(d) && xvsteps_b(m, o, rel, c, mem) matches Some(b) && d.m.pc == c.m.pc + 1
        && b.pc == m.pc + xslen(o) && xbm_pre(d, b, e, sh, mem, sp) && b.r[4] == m.r[4] && b.stk == m.stk
    &&& xaccess_ok(o, m, rel, e, sh)
}

/// The backtracking state `c` with machine `n`, seen as the linear
/// profile's: its vector registers, no slot array.
pub(crate) open spec fn xcm_b(n: Mach, c: Bm) -> Cm {
    Cm { m: n, out: Seq::empty(), path: Seq::empty(), v: c.v }
}

/// The backtracking memory seen as the linear profile's: its subject and
/// class map, no word table.
pub(crate) open spec fn xmem_b(mem: BMem) -> Mem {
    Mem { slots: 0, subj: mem.subj, cls: mem.cls, wtab: Seq::empty() }
}

/// A vector operation keeps the relation with memory: from `c` and `m`
/// related ([`xbm_pre`]), a state `d` that is `c` but at the pc, the
/// registers past x6 and x16 and the vector registers, and a state `b`
/// with `m`'s rsp and words, holding `d`'s registers and vector registers.
proof fn lemma_xbv_keep(c: Bm, d: Bm, m: Xm, b: Xm, e: BtEnv, sh: Shape, mem: BMem, sp: int)
    requires
        xbm_pre(c, m, e, sh, mem, sp),
        d.blk == c.blk && d.fr == c.fr,
        d.m.x[6] == c.m.x[6] && d.m.x[16] == c.m.x[16],
        x64_regs_bt(d.m.x, b),
        b.r[4] == m.r[4],
        b.stk == m.stk,
        xvec_rel(d.v, b.xmm),
    ensures
        xbm_pre(d, b, e, sh, mem, sp),
{
}

/// A state with `m`'s general registers and words holds the registers `m`
/// does.
proof fn lemma_xbt_same_gp(nx: Seq<int>, m: Xm, b: Xm)
    requires
        x64_regs_bt(nx, m),
        b.r == m.r,
        b.stk == m.stk,
    ensures
        x64_regs_bt(nx, b),
{
    assert(xspills(b) =~= xspills(m));
}

/// The constants of the vector skip's range `k` (`Op::VConstPair`,
/// aarch64's `ldp q(16+2k), q(17+2k), [x5, #256 + 32k]`): the two
/// `movdqu` from r9 read range `k`'s 32 bytes past the class map as two
/// 128-bit values ([`xvals_b`]), taken apart into v(16+2k)'s and
/// v(17+2k)'s lanes ([`lemma_xlanes`]) in xmm(8+2k) and xmm(9+2k); the
/// first at the class map plus `256 + 32k`, the second 16 bytes on, both
/// inside its 320 bytes.
#[verifier::spinoff_prover]
proof fn lemma_x64_bt_vpair(c: Bm, m: Xm, k: u32, e: BtEnv, sh: Shape, mem: BMem, sp: int, rel: u32, f: Facts)
    requires
        k < 2,
        xbm_pre(c, m, e, sh, mem, sp),
        xbm_js1(c, Op::VConstPair { k }, e, sh, f),
    ensures
        xbv_post(c, m, Op::VConstPair { k }, e, sh, mem, sp, rel),
{
    let o = Op::VConstPair { k };
    reveal(nstep_b);
    reveal(nstep_bt);
    reveal(xvec);
    lemma_x64_vmap();
    let (r0, r1) = (16 + 2 * k, 17 + 2 * k);
    let lo = mem.vk.subrange(32 * k, 32 * k + 16);
    let hi = mem.vk.subrange(32 * k + 16, 32 * k + 32);
    let i0 = X64::Sse { i: Sse::MovdquBD { d: (8 + 2 * k) as u8, b: 9, disp: (256 + 32 * k) as u32 } };
    let i1 = X64::Sse { i: Sse::MovdquBD { d: (9 + 2 * k) as u8, b: 9, disp: (272 + 32 * k) as u32 } };
    assert(x64s(o, rel) == seq![i0, i1]);
    assert(x64_vmap()(r0) == 8 + 2 * k && x64_vmap()(r1) == 9 + 2 * k);
    let b1 = xstep(m, i0, xle128(lo))->0;
    let b2 = xstep(b1, i1, xle128(hi))->0;
    lemma_xlanes(lo);
    lemma_xlanes(hi);
    let v1 = vset(c.v, r0, lo);
    let d = nstep_b(c, o, mem)->0;
    assert(d.v == vset(v1, r1, hi));
    assert(d.m == Mach { pc: c.m.pc + 1, ..c.m });
    lemma_xvrel_put(c.v, m.xmm, b1.xmm, r0, lo);
    lemma_xvrel_put(v1, b1.xmm, b2.xmm, r1, hi);
    assert(b2.r == m.r && b2.stk == m.stk && b2.pc == m.pc + 18);
    lemma_xbt_same_gp(c.m.x, m, b2);
    lemma_xbv_keep(c, d, m, b2, e, sh, mem, sp);
    lemma_xbt_at(c.m.x, m, 5);
    lemma_mod64(e.classes + 256 + 32 * k);
    lemma_mod64(e.classes + 272 + 32 * k);
    assert(xaddr(m, i0) == e.classes + 256 + 32 * k);
    assert(xaddr(m, i1) == e.classes + 272 + 32 * k);
}

/// The subject's 16 units and a range's test or one of its words, the linear profile's
/// operations of the same lowering: `lemma_x64_vop` of the state seen as
/// the linear profile's ([`xcm_b`]), whose loads and lanes are
/// `op::bt::nstep_b`'s. The 16 units' `movdqu` reads at the subject's
/// base plus x2, inside the window by the certificate's bound.
#[verifier::spinoff_prover]
proof fn lemma_x64_bt_vlane(c: Bm, m: Xm, o: Op, e: BtEnv, sh: Shape, mem: BMem, sp: int, rel: u32, f: Facts)
    requires
        xvec_op_bt(o),
        o is VLoad || o is VRange || o is VSub || o is VAtLeast || o is VOr,
        xbm_pre(c, m, e, sh, mem, sp),
        xbm_js1(c, o, e, sh, f),
    ensures
        xbv_post(c, m, o, e, sh, mem, sp, rel),
{
    let (cl, lm) = (xcm_b(c.m, c), xmem_b(mem));
    assert(xvec_op(o));
    lemma_x64_vop(cl, m, o, lm, rel);
    reveal(nstep_c);
    reveal(nvregs);
    reveal(nstep_b);
    reveal(nstep_bt);
    let dl = nstep_c(cl, o, lm)->0;
    let d = nstep_b(c, o, mem)->0;
    let b = xsteps(m, x64s(o, rel), xloaded_b(c, o, mem))->0;
    assert(d.m == Mach { pc: c.m.pc + 1, ..c.m });
    assert(d.v == dl.v);
    lemma_xbt_same_gp(c.m.x, m, b);
    lemma_xbv_keep(c, d, m, b, e, sh, mem, sp);
    if o is VLoad {
        reveal(xvops);
        lemma_xbt_at(c.m.x, m, 0);
        lemma_xbt_at(c.m.x, m, 2);
        lemma_mod64(e.base + c.m.x[2]);
        assert(x64s(o, rel)[0] == X64::Sse { i: Sse::MovdquBX { d: 0, b: 7, x: 2 } });
    }
}

/// The narrowed mask: `lemma_x64_vmask` of the state seen as the linear
/// profile's through the renaming ([`xren_m`]), which keeps x10 where both
/// maps have it (r12), back to the backtracking map.
#[verifier::spinoff_prover]
proof fn lemma_x64_bt_vmask(c: Bm, m: Xm, e: BtEnv, sh: Shape, mem: BMem, sp: int, rel: u32, f: Facts)
    requires
        xbm_pre(c, m, e, sh, mem, sp),
        xbm_js1(c, Op::VMaskNarrow, e, sh, f),
    ensures
        xbv_post(c, m, Op::VMaskNarrow, e, sh, mem, sp, rel),
{
    let o = Op::VMaskNarrow;
    let x = c.m.x;
    let (cl, lm) = (xcm_b(xren_m(c.m), c), xmem_b(mem));
    lemma_xbt_len(x, m);
    lemma_xbt_lin(x, m);
    lemma_x64_vmask(cl, m, lm, rel);
    reveal(nstep_c);
    reveal(nvregs);
    reveal(nstep_b);
    let v = nloaded_b(c, o, mem);
    let z = v % m64();
    let d = nstep_b(c, o, mem)->0;
    let b = xsteps(m, x64s(o, rel), v)->0;
    assert(d.m.x == x.update(10, z));
    lemma_xren_upd(x, 10, z);
    lemma_xbt_unlin(x, m, x.update(10, z), b);
    lemma_xbv_keep(c, d, m, b, e, sh, mem, sp);
}

/// The first set lane: `lemma_x64_vfirst` of the state seen as the linear
/// profile's through the renaming, which keeps x10 and x2 where both maps
/// have them (r12, rdx); rbp, its scratch, holds no register of either
/// file.
#[verifier::spinoff_prover]
proof fn lemma_x64_bt_vfirst(c: Bm, m: Xm, e: BtEnv, sh: Shape, mem: BMem, sp: int, rel: u32, f: Facts)
    requires
        xbm_pre(c, m, e, sh, mem, sp),
        xbm_js1(c, Op::VFirst, e, sh, f),
    ensures
        xbv_post(c, m, Op::VFirst, e, sh, mem, sp, rel),
{
    let o = Op::VFirst;
    let x = c.m.x;
    let (cl, lm) = (xcm_b(xren_m(c.m), c), xmem_b(mem));
    lemma_xbt_len(x, m);
    lemma_xbt_lin(x, m);
    lemma_x64_vfirst(cl, m, lm, rel);
    reveal(nstep_c);
    reveal(nstep_b);
    let v = nloaded_b(c, o, mem);
    let t = v % 65;
    let z = (x[2] + t / 4) % m64();
    let d = nstep_b(c, o, mem)->0;
    let b = xsteps(m, x64s(o, rel), v)->0;
    assert(xren_x(x)[2] == x[2]);
    assert(d.m.x == x.update(10, t).update(2, z));
    lemma_xren_upd(x, 10, t);
    lemma_xren_upd(x.update(10, t), 2, z);
    lemma_xbt_unlin(x, m, x.update(10, t).update(2, z), b);
    lemma_xbv_keep(c, d, m, b, e, sh, mem, sp);
}

/// x86-64's lowering of the backtracking profile's vector operations
/// refines `op::bt::nstep_b` with memory: from `c` and `m` related
/// ([`xbm_pre`], the vector registers through the vector map with the
/// prologue's constants), at an operation the certificate's run reaches
/// ([`xbm_js1`]), its lowering steps over its bytes to the next
/// operation's state, related again, writing no word; and its loads land
/// where [`xaccess_ok`] says.
pub(crate) proof fn lemma_x64_vop_b(c: Bm, m: Xm, o: Op, e: BtEnv, sh: Shape, mem: BMem, sp: int, rel: u32, f: Facts)
    requires
        xvec_op_bt(o),
        xbm_pre(c, m, e, sh, mem, sp),
        xbm_js1(c, o, e, sh, f),
    ensures
        xbv_post(c, m, o, e, sh, mem, sp, rel),
{
    match o {
        Op::VConstPair { k } => lemma_x64_bt_vpair(c, m, k, e, sh, mem, sp, rel, f),
        Op::VMaskNarrow => lemma_x64_bt_vmask(c, m, e, sh, mem, sp, rel, f),
        Op::VFirst => lemma_x64_bt_vfirst(c, m, e, sh, mem, sp, rel, f),
        _ => lemma_x64_bt_vlane(c, m, o, e, sh, mem, sp, rel, f),
    }
}

} // verus!
