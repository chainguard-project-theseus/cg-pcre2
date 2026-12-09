//! x86-64's lowering of the backtracking profile's scalar operations
//! ([`x64_op_bt`]), proved a refinement of their neutral meaning
//! (`op::nstep`) through the backtracking register map
//! ([`x64_map_bt`]), and the transport of that refinement over a run of
//! them (`op::nrun`).
//!
//! The lowering is [`x64s`], the linear file's: its arms for the
//! operations both files have name their registers through [`xp`], which
//! keeps the backtracking file's x14, x15 and x16 where [`x64_map_bt`]
//! does (r8, r14 and r10), and its arms for the backtracking file's own
//! operations read a spilled register (x4, x7 or x17) from its slot's word
//! ([`xspa`], at [`xspd`] above rsp) and store x17 in its. x17 and x12 are
//! the frame's two spill words, at rsp and rsp + 8; x4 and x7 are read in
//! place from the call's stack arguments `top` and `limit`, at rsp + 80
//! and rsp + 88, which no operation writes. The relation
//! ([`x64_regs_bt`]) is `regs::regs_rel` through [`x64_map_bt`], the
//! spill slots those four words.
//!
//! What is proved:
//! - [`lemma_x64_step_b`]: from a state whose registers and spill words
//!   hold the backtracking file's, with the flags related while live, an
//!   operation's instructions run in turn stop exactly when `op::nstep`
//!   does, and otherwise reach a state related to `nstep`'s at the byte
//!   the placement gives its pc, with rsp as it was, no word but a spill
//!   slot's written ([`xkeeps_spills`]), and the flags related if live
//!   after it. For the operations both files have, it is the linear
//!   file's `lemma_x64_step` read through a renaming of the registers
//!   ([`xren`]: x14, x15 and x16 as x4, x12 and x7, which [`xp`] keeps in
//!   the same machine registers), under which `nstep` commutes
//!   ([`lemma_xren_nstep`]); the backtracking operations' own are proved
//!   one by one. `subs`' carry, which `b.lo` reads, is x86-64's `sub`
//!   borrow, so the `jb` a `Br` with `Lo` lowers to reads the charges'
//!   compare as aarch64's `b.lo` does, and the 32-bit `sub` zero-extends
//!   into r11 as `subs w8` does into x8.
//! - [`lemma_x64_run_b`]: the counterpart of `lemma_x64_run` for code of
//!   these operations ([`x64_code_bt`], the landing pad first), over the
//!   shared placement ([`xpos`], [`xcode`]).
//!
//! Nothing here is executable or trusted: the instruction model is
//! S-jit-2-x64's.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::check::{Mach, m64, w32, wf_bt};
#[cfg(verus_keep_ghost)]
use super::super::bt::{lemma_nbt_one, nbt};
#[cfg(verus_keep_ghost)]
use super::super::regs::{File, Loc, in_file, nregs, regs_rel};
#[cfg(verus_keep_ghost)]
use super::super::{
    Op, a64, a64s, alen, lemma_alen, lemma_flags_live, multi, nbranch, nflags_ok, nlive,
    nlive_after, nrun, nsets, nstep, nstep_bt, ntarget, vrep,
};
#[cfg(verus_keep_ghost)]
use super::{
    Bits, X64, Xm, lemma_mod64, lemma_x64_at, lemma_x64_fits, lemma_x64_place,
    lemma_x64_place_code, lemma_x64_step, lemma_x64s_len, lemma_x64s_nosse, lemma_x64s_wf,
    lemma_xaddrr, lemma_xand7, lemma_xepi, lemma_xframe_bytes, lemma_xmovrr, lemma_xp_bt,
    lemma_xpro, lemma_xrun_prefix, lemma_xrun_seq, lemma_xrun_split, lemma_xsp, lemma_xsp_args,
    lemma_xstep_ok, lemma_xsteps1, lemma_xsteps2, lemma_xvops_wf, lemma_zero_mod, m32, srel, sx8,
    x64_map, x64_map_bt, x64_op, x64_op_bt, x64_regs, x64s, xaddi, xaddr, xbytes, xcode, xencs,
    xepi, xepi_bytes, xflags, xframe, xget, ximm_len, xkeeps_frame, xkind, xlowers, xmem_op_bt,
    xmov_mem, xop, xp, xp_bt, xplaced, xpos, xpre, xpro, xpro_bytes, xput, xregs_ok, xrel, xrun,
    xslen, xslot_bt, xsp, xspd, xspilled, xsse, xstep, xsteps, xsubi, xsubiw, xvec_op, xvec_op_bt,
    xvs, xwf,
};

verus! {

// ---------------------------------------------------------------------
// The spill slots and the relation.

/// The address of spill slot `k`'s word, [`xspd`]'s displacement above
/// `sp`, wrapping at 2^64.
pub(crate) open spec fn xspa(sp: int, k: int) -> int {
    (sp + xspd(k)) % m64()
}

/// The words of the four spill slots, from `m`'s rsp: the frame's two
/// spill words and the call's two stack arguments ([`xspd`]).
pub(crate) open spec fn xspills(m: Xm) -> Seq<int> {
    Seq::new(4, |k: int| (m.stk)(xspa(m.r[4], k)))
}

/// `a` is one of the two spill slots' words in the frame from `sp`, slots
/// 2 and 3 (x12 and x17): the only spill words a lowering may write, the
/// other two being the call's stack arguments, which x4 and x7 are read
/// from and which no operation writes.
pub(crate) open spec fn xspill_at(sp: int, a: int) -> bool {
    a == xspa(sp, 2) || a == xspa(sp, 3)
}

/// `t` is `s` but at the frame's spill slots' words from `sp`. Opaque, so
/// that its quantifier fires only where a proof reveals it.
#[verifier::opaque]
pub(crate) open spec fn xkeeps_spills(sp: int, s: spec_fn(int) -> int, t: spec_fn(int) -> int) -> bool {
    forall|a: int| !xspill_at(sp, a) ==> #[trigger] t(a) == s(a)
}

/// The x86-64 state `m` holds the backtracking file's registers `nx`
/// through [`x64_map_bt`]: the machine registers and the spill slots'
/// words ([`xspills`]) hold them, each of 64 bits.
pub(crate) open spec fn x64_regs_bt(nx: Seq<int>, m: Xm) -> bool {
    &&& regs_rel(x64_map_bt(), File::Bt, nx, m.r, xspills(m))
    &&& xregs_ok(m.r)
    &&& 0 <= nx[4] < m64() && 0 <= nx[7] < m64() && 0 <= nx[12] < m64() && 0 <= nx[17] < m64()
}

/// The spill slots' words are pairwise distinct: no two slots share a
/// word.
proof fn lemma_xspa_ne(sp: int, i: int, j: int)
    requires
        0 <= sp < m64(),
        0 <= i < 4,
        0 <= j < 4,
        i != j,
    ensures
        xspa(sp, i) != xspa(sp, j),
{
}

/// [`xkeeps_spills`] holds of a memory and itself.
pub(crate) proof fn lemma_xkeeps_spills_refl(sp: int, s: spec_fn(int) -> int)
    ensures
        xkeeps_spills(sp, s, s),
{
    reveal(xkeeps_spills);
}

/// [`xkeeps_spills`] composes.
pub(crate) proof fn lemma_xkeeps_spills_trans(sp: int, s: spec_fn(int) -> int, t: spec_fn(int) -> int, u: spec_fn(int) -> int)
    requires
        xkeeps_spills(sp, s, t),
        xkeeps_spills(sp, t, u),
    ensures
        xkeeps_spills(sp, s, u),
{
    reveal(xkeeps_spills);
}

/// [`x64_regs_bt`] names the file's 18 registers.
pub(crate) proof fn lemma_xbt_len(nx: Seq<int>, m: Xm)
    requires
        x64_regs_bt(nx, m),
    ensures
        nx.len() >= 18,
        m.r.len() == 16,
{
    assert(match x64_map_bt()(17) {
        Loc::Reg(p) => 0 <= p < m.r.len() && m.r[p] == nx[17],
        Loc::Spill(k) => 0 <= k < xspills(m).len() && xspills(m)[k] == nx[17],
    });
}

/// A register the backtracking map keeps in a machine register is in
/// [`xp`]'s, neither rsp nor rbp, with a 64-bit value.
pub(crate) proof fn lemma_xbt_at(nx: Seq<int>, m: Xm, v: int)
    requires
        x64_regs_bt(nx, m),
        0 <= v < 18,
        !xspilled(v),
    ensures
        nx.len() >= 18,
        m.r[xp(v) as int] == nx[v],
        0 <= nx[v] < m64(),
        0 <= xp(v) < 16,
        xp(v) != 4 && xp(v) != 5,
        xp_bt(v) == Loc::Reg(xp(v) as int),
{
    lemma_xbt_len(nx, m);
    lemma_xp_bt(v);
    lemma_xp_ren(v);
    assert(x64_map_bt()(v) == xp_bt(v));
    assert(0 <= m.r[xp(v) as int] < m64());
}

/// A spilled register is in its slot's word, a 64-bit value.
proof fn lemma_xbt_slot(nx: Seq<int>, m: Xm, v: int)
    requires
        x64_regs_bt(nx, m),
        xspilled(v),
    ensures
        (m.stk)(xspa(m.r[4], xslot_bt(v))) == nx[v],
        0 <= nx[v] < m64(),
        0 <= xslot_bt(v) < 4,
        xp_bt(v) == Loc::Spill(xslot_bt(v)),
        nx.len() >= 18,
{
    lemma_xbt_len(nx, m);
    lemma_xp_bt(v);
    assert(x64_map_bt()(v) == xp_bt(v));
    assert(xp_bt(v) == Loc::Spill(xslot_bt(v)));
}

/// Writing a register the map keeps in a machine register, and that
/// machine register alike, keeps the relation.
pub(crate) proof fn lemma_xbt_write(nx: Seq<int>, m: Xm, b: Xm, t: int, z: int)
    requires
        x64_regs_bt(nx, m),
        0 <= t < 18,
        !xspilled(t),
        0 <= z < m64(),
        b.r == m.r.update(xp(t) as int, z),
        b.stk == m.stk,
    ensures
        x64_regs_bt(nx.update(t, z), b),
{
    lemma_xbt_at(nx, m, t);
    let ny = nx.update(t, z);
    assert(xspills(b) =~= xspills(m));
    assert forall|p: int| 0 <= p < 16 implies 0 <= #[trigger] b.r[p] < m64() by {
        assert(0 <= m.r[p] < m64());
    }
    assert forall|v: int| 0 <= v < nregs(File::Bt) implies v < ny.len() && match #[trigger] x64_map_bt()(v) {
        Loc::Reg(p) => 0 <= p < b.r.len() && b.r[p] == ny[v],
        Loc::Spill(k) => 0 <= k < xspills(b).len() && xspills(b)[k] == ny[v],
    } by {
        lemma_xp_bt(v);
        lemma_xp_bt(t);
        assert(x64_map_bt()(v) == xp_bt(v));
    }
}

/// rbp holds no register of the file: a state that differs from `m` only
/// in rbp is related as `m` is.
proof fn lemma_xbt_rbp(nx: Seq<int>, m: Xm, b: Xm)
    requires
        x64_regs_bt(nx, m),
        xregs_ok(b.r),
        b.r == m.r.update(5, b.r[5]),
        b.stk == m.stk,
    ensures
        x64_regs_bt(nx, b),
{
    lemma_xbt_len(nx, m);
    assert(xspills(b) =~= xspills(m));
    assert forall|v: int| 0 <= v < nregs(File::Bt) implies v < nx.len() && match #[trigger] x64_map_bt()(v) {
        Loc::Reg(p) => 0 <= p < b.r.len() && b.r[p] == nx[v],
        Loc::Spill(k) => 0 <= k < xspills(b).len() && xspills(b)[k] == nx[v],
    } by {
        lemma_xp_bt(v);
        assert(x64_map_bt()(v) == xp_bt(v));
    }
}

/// Storing into a spilled register's slot word, and the register alike,
/// keeps the relation, and writes no word but that spill slot's.
proof fn lemma_xbt_store(nx: Seq<int>, m: Xm, b: Xm, d: int, z: int)
    requires
        x64_regs_bt(nx, m),
        d == 12 || d == 17,
        0 <= z < m64(),
        b.r == m.r,
        b.stk == xput(m.stk, xspa(m.r[4], xslot_bt(d)), z),
    ensures
        x64_regs_bt(nx.update(d, z), b),
        xkeeps_spills(m.r[4], m.stk, b.stk),
{
    lemma_xbt_slot(nx, m, d);
    let ny = nx.update(d, z);
    let sp = m.r[4];
    assert(0 <= sp < m64());
    assert forall|k: int| 0 <= k < 4 implies #[trigger] xspills(b)[k] == if k == xslot_bt(d) {
        z
    } else {
        xspills(m)[k]
    } by {
        if k != xslot_bt(d) {
            lemma_xspa_ne(sp, k, xslot_bt(d));
        }
    }
    assert forall|v: int| 0 <= v < nregs(File::Bt) implies v < ny.len() && match #[trigger] x64_map_bt()(v) {
        Loc::Reg(p) => 0 <= p < b.r.len() && b.r[p] == ny[v],
        Loc::Spill(k) => 0 <= k < xspills(b).len() && xspills(b)[k] == ny[v],
    } by {
        lemma_xp_bt(v);
        lemma_xp_bt(d);
        assert(x64_map_bt()(v) == xp_bt(v));
        if let Loc::Spill(k) = xp_bt(v) {
            assert(xspills(b)[k] == if k == xslot_bt(d) {
                z
            } else {
                xspills(m)[k]
            });
        }
    }
    assert(regs_rel(x64_map_bt(), File::Bt, ny, b.r, xspills(b)));
    assert(xregs_ok(b.r));
    assert(0 <= ny[4] < m64() && 0 <= ny[7] < m64() && 0 <= ny[12] < m64() && 0 <= ny[17] < m64());
    reveal(xkeeps_spills);
}

// ---------------------------------------------------------------------
// The renaming: the operations both files have, read as the linear
// file's.

/// The linear file's register whose machine register [`xp`] gives the
/// backtracking file's `v`: x14, x15 and x16 as x4, x12 and x7 (r8, r14
/// and r10), any other as itself.
pub(crate) open spec fn xren(v: int) -> int {
    if v == 14 {
        4
    } else if v == 15 {
        12
    } else if v == 16 {
        7
    } else {
        v
    }
}

/// [`xren`]'s inverse on the linear file's registers.
pub(crate) open spec fn xunren(u: int) -> int {
    if u == 4 {
        14
    } else if u == 12 {
        15
    } else if u == 7 {
        16
    } else {
        u
    }
}

/// The backtracking file's registers `x` as the linear file's 14: the
/// linear register `u` holds the backtracking [`xunren`] of it.
pub(crate) open spec fn xren_x(x: Seq<int>) -> Seq<int> {
    Seq::new(14, |u: int| x[xunren(u)])
}

/// A backtracking state as a linear one, its registers renamed.
pub(crate) open spec fn xren_m(n: Mach) -> Mach {
    Mach { x: xren_x(n.x), ..n }
}

/// An operation both files have with its register fields renamed
/// ([`xren`]); its other fields as they were.
pub(crate) open spec fn xren_op(o: Op) -> Op {
    match o {
        Op::BrW { r, nz, imm } => Op::BrW { r: xren(r as int) as u32, nz, imm },
        Op::BrX { r, nz, imm } => Op::BrX { r: xren(r as int) as u32, nz, imm },
        Op::CmpWImm { n, imm } => Op::CmpWImm { n: xren(n as int) as u32, imm },
        Op::LoadUnit { t, m } => Op::LoadUnit { t: xren(t as int) as u32, m: xren(m as int) as u32 },
        Op::LoadTable { t, b } => Op::LoadTable { t: xren(t as int) as u32, b: xren(b as int) as u32 },
        Op::PrevPos { t } => Op::PrevPos { t: xren(t as int) as u32 },
        Op::SetW { t, imm } => Op::SetW { t: xren(t as int) as u32, imm },
        _ => o,
    }
}

/// A linear register's backtracking one is not spilled, is kept in the
/// machine register the linear map keeps it in, and renames back to it.
proof fn lemma_xp_unren(u: int)
    requires
        0 <= u < 14,
    ensures
        0 <= xunren(u) < 18,
        !xspilled(xunren(u)),
        xren(xunren(u)) == u,
        xp_bt(xunren(u)) == Loc::Reg(xp(u) as int),
        xp(xunren(u)) == xp(u),
{
}

/// A backtracking register kept in a machine register renames to a linear
/// register kept in the same one, and back.
proof fn lemma_xp_ren(v: int)
    requires
        0 <= v < 18,
        !xspilled(v),
    ensures
        0 <= xren(v) < 14,
        xunren(xren(v)) == v,
        xp(xren(v)) == xp(v),
        xp_bt(v) == Loc::Reg(xp(v) as int),
{
}

/// Reading a register kept in a machine register through the renaming.
proof fn lemma_xren_at(x: Seq<int>, v: int)
    requires
        x.len() >= 18,
        0 <= v < 18,
        !xspilled(v),
    ensures
        0 <= xren(v) < 14,
        xren_x(x)[xren(v)] == x[v],
{
    lemma_xp_ren(v);
}

/// Writing a register kept in a machine register commutes with the
/// renaming.
pub(crate) proof fn lemma_xren_upd(x: Seq<int>, t: int, z: int)
    requires
        x.len() >= 18,
        0 <= t < 18,
        !xspilled(t),
    ensures
        xren_x(x.update(t, z)) == xren_x(x).update(xren(t), z),
{
    lemma_xp_ren(t);
    assert forall|u: int| 0 <= u < 14 implies #[trigger] xren_x(x.update(t, z))[u] == xren_x(x).update(xren(t), z)[u] by {
        lemma_xp_unren(u);
    }
    assert(xren_x(x.update(t, z)) =~= xren_x(x).update(xren(t), z));
}

/// The backtracking file's relation gives the linear file's of the renamed
/// registers, through the linear map.
pub(crate) proof fn lemma_xbt_lin(nx: Seq<int>, m: Xm)
    requires
        x64_regs_bt(nx, m),
    ensures
        x64_regs(xren_x(nx), m.r),
{
    lemma_xbt_len(nx, m);
    let ny = xren_x(nx);
    assert forall|u: int| 0 <= u < nregs(File::Lin) implies u < ny.len() && match #[trigger] x64_map()(u) {
        Loc::Reg(p) => 0 <= p < m.r.len() && m.r[p] == ny[u],
        Loc::Spill(k) => 0 <= k < Seq::<int>::empty().len() && Seq::<int>::empty()[k] == ny[u],
    } by {
        lemma_xp_unren(u);
        lemma_xbt_at(nx, m, xunren(u));
    }
}

/// Back from the linear relation of the renamed registers: with the
/// spilled registers as they were, their slot words and rsp unmoved, the
/// backtracking relation holds.
pub(crate) proof fn lemma_xbt_unlin(nx: Seq<int>, m: Xm, ax: Seq<int>, b: Xm)
    requires
        x64_regs_bt(nx, m),
        x64_regs(xren_x(ax), b.r),
        ax.len() == nx.len(),
        ax[4] == nx[4] && ax[7] == nx[7] && ax[12] == nx[12] && ax[17] == nx[17],
        b.r[4] == m.r[4],
        b.stk == m.stk,
    ensures
        x64_regs_bt(ax, b),
{
    lemma_xbt_len(nx, m);
    assert(xspills(b) =~= xspills(m));
    assert forall|v: int| 0 <= v < nregs(File::Bt) implies v < ax.len() && match #[trigger] x64_map_bt()(v) {
        Loc::Reg(p) => 0 <= p < b.r.len() && b.r[p] == ax[v],
        Loc::Spill(k) => 0 <= k < xspills(b).len() && xspills(b)[k] == ax[v],
    } by {
        lemma_xp_bt(v);
        assert(x64_map_bt()(v) == xp_bt(v));
        if xspilled(v) {
            lemma_xbt_slot(nx, m, v);
        } else {
            lemma_xp_ren(v);
            lemma_x64_at(xren_x(ax), b.r, xren(v));
        }
    }
}

/// The operations both files have, with the backtracking operands, renamed
/// are the linear file's, lowered to the same instructions and the same
/// bytes, and branch, write the flags and are a `Br` as before.
proof fn lemma_xren_op(o: Op, rel: u32)
    requires
        x64_op_bt(o),
        x64_op(o),
    ensures
        x64_op(xren_op(o)),
        in_file(xren_op(o), File::Lin),
        x64s(xren_op(o), rel) == x64s(o, rel),
        xslen(xren_op(o)) == xslen(o),
        nbranch(xren_op(o)) == nbranch(o),
        forall|pc: int| ntarget(pc, xren_op(o)) == ntarget(pc, o),
        (xren_op(o) is Br) == (o is Br),
        (xren_op(o) is Entry) == (o is Entry),
        nsets(xren_op(o)) == nsets(o),
{
    assert forall|pc: int| ntarget(pc, xren_op(o)) == ntarget(pc, o) by {
        match o {
            Op::BrW { .. } => {},
            Op::BrX { .. } => {},
            _ => {},
        }
    }
}

/// The neutral meaning commutes with the renaming on the operations both
/// files have, with the backtracking operands: the renamed operation from
/// the renamed state stops exactly when the operation does, and otherwise
/// reaches the renamed state of the operation's, which keeps the spilled
/// registers and the file's length.
#[verifier::spinoff_prover]
proof fn lemma_xren_nstep(n: Mach, o: Op, v: int)
    requires
        x64_op_bt(o),
        x64_op(o),
        n.x.len() >= 18,
    ensures
        nstep(xren_m(n), xren_op(o), v) is Some == nstep(n, o, v) is Some,
        nstep(n, o, v) matches Some(a) ==> nstep(xren_m(n), xren_op(o), v) == Some(xren_m(a)) && a.x.len() == n.x.len()
            && a.x[4] == n.x[4] && a.x[7] == n.x[7] && a.x[12] == n.x[12] && a.x[17] == n.x[17],
{
    reveal(nstep_bt);
    let x = n.x;
    match o {
        Op::BrW { r, .. } => lemma_xren_at(x, r as int),
        Op::BrX { r, .. } => lemma_xren_at(x, r as int),
        Op::CmpWImm { n: r, .. } => lemma_xren_at(x, r as int),
        Op::LoadUnit { t, .. } => lemma_xren_upd(x, t as int, v % 256),
        Op::LoadTable { t, .. } => lemma_xren_upd(x, t as int, v % 256),
        Op::PrevPos { t } => {
            lemma_xren_at(x, 2);
            lemma_xren_upd(x, t as int, (x[2] - 1) % m64());
        },
        Op::SetW { t, imm } => lemma_xren_upd(x, t as int, imm as int),
        Op::IncPos => {
            lemma_xren_at(x, 2);
            lemma_xren_upd(x, 2, (x[2] + 1) % m64());
        },
        Op::AddPos16 => {
            lemma_xren_at(x, 2);
            lemma_xren_upd(x, 2, (x[2] + 16) % m64());
        },
        Op::UnitsLeft => {
            lemma_xren_at(x, 1);
            lemma_xren_at(x, 2);
            lemma_xren_upd(x, 10, (x[1] - x[2]) % m64());
        },
        Op::CmpPosLen => {
            lemma_xren_at(x, 1);
            lemma_xren_at(x, 2);
        },
        Op::CmpTemps => {
            lemma_xren_at(x, 10);
            lemma_xren_at(x, 11);
        },
        Op::CmpLeft16 => lemma_xren_at(x, 10),
        _ => {},
    }
    if let Some(a) = nstep(n, o, v) {
        assert(nstep(xren_m(n), xren_op(o), v) == Some(xren_m(a)));
    }
}

// ---------------------------------------------------------------------
// The refinement, one operation at a time.

/// The premises of the refinement of `o` from neutral state `n` and x86
/// state `m`, as [`xpre`]'s: the registers and spill words related
/// through the backtracking map ([`x64_regs_bt`]), the flags while live,
/// and the placement `at`.
pub(crate) open spec fn xpre_b(n: Mach, m: Xm, o: Op, rel: u32, at: spec_fn(int) -> int, live: bool) -> bool {
    &&& x64_op_bt(o)
    &&& x64_regs_bt(n.x, m)
    &&& live ==> xflags(n, m)
    &&& o is Br ==> live
    &&& m.pc == at(n.pc)
    &&& at(n.pc + 1) == m.pc + xslen(o)
    &&& nbranch(o) ==> at(ntarget(n.pc, o)) == m.pc + xslen(o) + srel(rel)
}

/// What the refinement of `o` concludes, as [`xpost`]'s: the lowering
/// stops exactly when [`nstep`] does, and otherwise reaches a state whose
/// registers and spill words hold `nstep`'s, at the byte the placement
/// gives its pc, with the flags related when live after `o`, rsp as it
/// was, and no word written but a spill slot's.
pub(crate) open spec fn xpost_b(n: Mach, m: Xm, o: Op, v: int, rel: u32, at: spec_fn(int) -> int, live: bool) -> bool {
    &&& xsteps(m, x64s(o, rel), v) is Some == nstep(n, o, v) is Some
    &&& nstep(n, o, v) matches Some(a) ==> xsteps(m, x64s(o, rel), v) matches Some(b) && b.pc == at(a.pc) && (nlive_after(
        live,
        o,
    ) ==> xflags(a, b)) && x64_regs_bt(a.x, b) && b.r[4] == m.r[4] && xkeeps_spills(m.r[4], m.stk, b.stk)
}

/// The operations both files have: the linear file's refinement of the
/// renamed operation from the renamed state.
#[verifier::spinoff_prover]
proof fn lemma_x64_bt_shared(n: Mach, m: Xm, o: Op, v: int, rel: u32, at: spec_fn(int) -> int, live: bool)
    requires
        xpre_b(n, m, o, rel, at, live),
        x64_op(o),
    ensures
        xpost_b(n, m, o, v, rel, at, live),
{
    let (n2, o2) = (xren_m(n), xren_op(o));
    lemma_xbt_len(n.x, m);
    lemma_xbt_lin(n.x, m);
    lemma_xren_op(o, rel);
    lemma_xren_nstep(n, o, v);
    assert(xpre(n2, m, o2, rel, at, live));
    lemma_x64_step(n2, m, o2, v, rel, at, live);
    if let Some(a) = nstep(n, o, v) {
        let b = xsteps(m, x64s(o, rel), v)->0;
        lemma_xbt_unlin(n.x, m, a.x, b);
        lemma_xkeeps_spills_refl(m.r[4], m.stk);
    }
}

/// `add d, imm` ([`xaddi`]) of an immediate below 2^31 from `m`: its
/// register, no word or other register moved, [`ximm_len`] bytes on.
proof fn lemma_xstep_addi(m: Xm, d: u8, imm: u32, v: int)
    requires
        xregs_ok(m.r),
        d < 16,
        imm < 0x8000_0000,
    ensures
        xstep(m, xaddi(d, imm), v) matches Some(p) && xregs_ok(p.r) && p.stk == m.stk && p.pc == m.pc + ximm_len(imm)
            && p.r == m.r.update(d as int, (m.r[d as int] + imm) % m64()),
{
    let i = xaddi(d, imm);
    lemma_xstep_ok(m, i, v);
    if imm < 0x80 {
        assert(sx8(imm as u8) % m64() == imm);
    } else {
        assert(srel(imm) % m64() == imm);
    }
}

/// `sub d, imm` ([`xsubi`]) of an immediate below 2^31 from `m`: its
/// register, CF and ZF, no word or other register moved, [`ximm_len`]
/// bytes on.
proof fn lemma_xstep_subi(m: Xm, d: u8, imm: u32, v: int)
    requires
        xregs_ok(m.r),
        d < 16,
        imm < 0x8000_0000,
    ensures
        xstep(m, xsubi(d, imm), v) matches Some(p) && xregs_ok(p.r) && p.stk == m.stk && p.pc == m.pc + ximm_len(imm)
            && p.r == m.r.update(d as int, (m.r[d as int] - imm) % m64()) && p.cf == (m.r[d as int] < imm) && p.zf == ((
        m.r[d as int] - imm) % m64() == 0),
{
    let i = xsubi(d, imm);
    lemma_xstep_ok(m, i, v);
    if imm < 0x80 {
        assert(sx8(imm as u8) % m64() == imm);
    } else {
        assert(srel(imm) % m64() == imm);
    }
}

/// `sub d32, imm` ([`xsubiw`]) from `m`: its register, CF and ZF, no word
/// or other register moved, [`ximm_len`] bytes on.
proof fn lemma_xstep_subiw(m: Xm, d: u8, imm: u32, v: int)
    requires
        xregs_ok(m.r),
        d < 16,
    ensures
        xstep(m, xsubiw(d, imm), v) matches Some(p) && xregs_ok(p.r) && p.stk == m.stk && p.pc == m.pc + ximm_len(imm)
            && p.r == m.r.update(d as int, (w32(m.r[d as int]) - imm) % m32()) && p.cf == (w32(m.r[d as int]) < imm)
            && p.zf == ((w32(m.r[d as int]) - imm) % m32() == 0),
{
    let i = xsubiw(d, imm);
    lemma_xstep_ok(m, i, v);
    if imm < 0x80 {
        assert(sx8(imm as u8) % m32() == imm);
    }
}

/// `mov` of rsp plus a disp8 below 0x80 (a spill word's): the load into
/// `d` of the word there, or the store of `s` into it; 5 bytes on.
proof fn lemma_xstep_sp(m: Xm, i: X64, v: int)
    requires
        xregs_ok(m.r),
        xwf(i),
        i matches X64::MovLoad { b, disp, .. } ==> b == 4 && disp < 0x80,
        i matches X64::MovStore { b, disp, .. } ==> b == 4 && disp < 0x80,
        i is MovLoad || i is MovStore,
    ensures
        xstep(m, i, v) matches Some(p) && xregs_ok(p.r) && p.pc == m.pc + 5 && match i {
            X64::MovLoad { d, disp, .. } => p.r == m.r.update(d as int, (m.stk)((m.r[4] + disp) % m64()) % m64())
                && p.stk == m.stk,
            X64::MovStore { s, disp, .. } => p.r == m.r && p.stk == xput(m.stk, (m.r[4] + disp) % m64(), m.r[s as int]),
            _ => true,
        },
{
    reveal(xmov_mem);
    lemma_xstep_ok(m, i, v);
}

/// `cmp` of two registers, 64-bit, from `m`: CF the unsigned below, ZF
/// the equal, nothing else moved but the pc, 3 bytes on.
proof fn lemma_xstep_cmp(m: Xm, a: u8, b: u8, v: int)
    requires
        xregs_ok(m.r),
        a < 16,
        b < 16,
    ensures
        xstep(m, X64::CmpRR { a, b }, v) matches Some(p) && p.r == m.r && p.stk == m.stk && p.pc == m.pc + 3 && p.cf == (
        m.r[a as int] < m.r[b as int]) && p.zf == (m.r[a as int] == m.r[b as int]),
{
    lemma_zero_mod(m.r[a as int], m.r[b as int], m64());
}

/// `AddImm`: `add` of the immediate ([`xaddi`]), after a `mov` when the
/// destination is not the source.
#[verifier::spinoff_prover]
proof fn lemma_x64_bt_addimm(n: Mach, m: Xm, d: u32, s: u32, imm: u32, v: int, rel: u32, at: spec_fn(int) -> int, live: bool)
    requires
        xpre_b(n, m, Op::AddImm { d, n: s, imm }, rel, at, live),
    ensures
        xpost_b(n, m, Op::AddImm { d, n: s, imm }, v, rel, at, live),
{
    hide(xstep);
    reveal(nstep_bt);
    let o = Op::AddImm { d, n: s, imm };
    lemma_xbt_at(n.x, m, d as int);
    lemma_xbt_at(n.x, m, s as int);
    let (pd, ps) = (xp(d as int), xp(s as int));
    let z = (n.x[s as int] + imm) % m64();
    let j = xaddi(pd, imm);
    assert(nstep(n, o, v) == Some(Mach { x: n.x.update(d as int, z), pc: n.pc + 1, ..n }));
    if d == s {
        lemma_xsteps1(m, j, v);
        assert(x64s(o, rel) == seq![j]);
        lemma_xstep_addi(m, pd, imm, v);
        let b = xstep(m, j, v)->0;
        lemma_xbt_write(n.x, m, b, d as int, z);
    } else {
        let i = X64::MovRR { d: pd, s: ps };
        assert(xget(pd, s as int) == i);
        lemma_xsteps2(m, i, j, v);
        assert(x64s(o, rel) == seq![i, j]);
        lemma_xmovrr(m, pd, ps, v);
        let m1 = xstep(m, i, v)->0;
        lemma_xstep_addi(m1, pd, imm, v);
        let b = xstep(m1, j, v)->0;
        assert(b.r =~= m.r.update(pd as int, z));
        lemma_xbt_write(n.x, m, b, d as int, z);
    }
    lemma_xkeeps_spills_refl(m.r[4], m.stk);
}

/// `SubImm`: `sub` of the immediate ([`xsubi`]), after a `mov` when the
/// destination is not the source.
#[verifier::spinoff_prover]
proof fn lemma_x64_bt_subimm(n: Mach, m: Xm, d: u32, s: u32, imm: u32, v: int, rel: u32, at: spec_fn(int) -> int, live: bool)
    requires
        xpre_b(n, m, Op::SubImm { d, n: s, imm }, rel, at, live),
    ensures
        xpost_b(n, m, Op::SubImm { d, n: s, imm }, v, rel, at, live),
{
    hide(xstep);
    reveal(nstep_bt);
    let o = Op::SubImm { d, n: s, imm };
    lemma_xbt_at(n.x, m, d as int);
    lemma_xbt_at(n.x, m, s as int);
    let (pd, ps) = (xp(d as int), xp(s as int));
    let z = (n.x[s as int] - imm) % m64();
    let j = xsubi(pd, imm);
    assert(nstep(n, o, v) == Some(Mach { x: n.x.update(d as int, z), pc: n.pc + 1, ..n }));
    if d == s {
        lemma_xsteps1(m, j, v);
        assert(x64s(o, rel) == seq![j]);
        lemma_xstep_subi(m, pd, imm, v);
        let b = xstep(m, j, v)->0;
        lemma_xbt_write(n.x, m, b, d as int, z);
    } else {
        let i = X64::MovRR { d: pd, s: ps };
        assert(xget(pd, s as int) == i);
        lemma_xsteps2(m, i, j, v);
        assert(x64s(o, rel) == seq![i, j]);
        lemma_xmovrr(m, pd, ps, v);
        let m1 = xstep(m, i, v)->0;
        lemma_xstep_subi(m1, pd, imm, v);
        let b = xstep(m1, j, v)->0;
        assert(b.r =~= m.r.update(pd as int, z));
        lemma_xbt_write(n.x, m, b, d as int, z);
    }
    lemma_xkeeps_spills_refl(m.r[4], m.stk);
}

/// `AddReg`: x14 := x17 + x15 by x17's slot word loaded into r8, then
/// `add r8, r14`; x11 := x14 + x2 and x10 := x1 + x15 by a `mov` of the
/// first into the destination, then `add` of the second.
#[verifier::spinoff_prover]
proof fn lemma_x64_bt_addreg(n: Mach, m: Xm, o: Op, v: int, rel: u32, at: spec_fn(int) -> int, live: bool)
    requires
        xpre_b(n, m, o, rel, at, live),
        o is AddReg,
    ensures
        xpost_b(n, m, o, v, rel, at, live),
{
    if o == (Op::AddReg { d: 14, n: 17, m: 15 }) {
        lemma_x64_bt_addreg17(n, m, v, rel, at, live);
    } else if let Op::AddReg { d, n: a, m: c } = o {
        lemma_x64_bt_addreg_rr(n, m, d, a, c, v, rel, at, live);
    }
}

/// `AddReg` x14 := x17 + x15: x17's slot word loaded into r8, then `add
/// r8, r14`.
#[verifier::spinoff_prover]
proof fn lemma_x64_bt_addreg17(n: Mach, m: Xm, v: int, rel: u32, at: spec_fn(int) -> int, live: bool)
    requires
        xpre_b(n, m, Op::AddReg { d: 14, n: 17, m: 15 }, rel, at, live),
    ensures
        xpost_b(n, m, Op::AddReg { d: 14, n: 17, m: 15 }, v, rel, at, live),
{
    hide(xstep);
    reveal(nstep_bt);
    let o = Op::AddReg { d: 14, n: 17, m: 15 };
    lemma_xbt_at(n.x, m, 14);
    lemma_xbt_at(n.x, m, 15);
    lemma_xbt_slot(n.x, m, 17);
    let (i, j) = (X64::MovLoad { d: 8, b: 4, disp: 0 }, X64::Bits { i: Bits::AddRR { d: 8, s: 14 } });
    assert(xget(8, 17) == i);
    assert(x64s(o, rel) == seq![i, j]);
    lemma_xsteps2(m, i, j, v);
    lemma_xstep_sp(m, i, v);
    let m1 = xstep(m, i, v)->0;
    assert(m1.r == m.r.update(8, n.x[17]));
    lemma_xaddrr(m1, 8, 14, v);
    let z = (n.x[17] + n.x[15]) % m64();
    let b = xstep(m1, j, v)->0;
    assert(b.r =~= m.r.update(8, z));
    assert(nstep(n, o, v) == Some(Mach { x: n.x.update(14, z), pc: n.pc + 1, ..n }));
    lemma_xbt_write(n.x, m, b, 14, z);
    lemma_xkeeps_spills_refl(m.r[4], m.stk);
}

/// `AddReg` of registers the map keeps in machine registers, the
/// destination neither source: `mov` of the first into it, then `add` of
/// the second.
#[verifier::spinoff_prover]
proof fn lemma_x64_bt_addreg_rr(
    n: Mach,
    m: Xm,
    d: u32,
    a: u32,
    c: u32,
    v: int,
    rel: u32,
    at: spec_fn(int) -> int,
    live: bool,
)
    requires
        xpre_b(n, m, Op::AddReg { d, n: a, m: c }, rel, at, live),
        (d == 11 && a == 14 && c == 2) || (d == 10 && a == 1 && c == 15),
    ensures
        xpost_b(n, m, Op::AddReg { d, n: a, m: c }, v, rel, at, live),
{
    hide(xstep);
    reveal(nstep_bt);
    let o = Op::AddReg { d, n: a, m: c };
    lemma_xbt_at(n.x, m, d as int);
    lemma_xbt_at(n.x, m, a as int);
    lemma_xbt_at(n.x, m, c as int);
    let (pd, pa, pc) = (xp(d as int), xp(a as int), xp(c as int));
    assert(pd != pc);
    let (i, j) = (X64::MovRR { d: pd, s: pa }, X64::Bits { i: Bits::AddRR { d: pd, s: pc } });
    assert(xget(pd, a as int) == i);
    assert(x64s(o, rel) == seq![i, j]);
    lemma_xsteps2(m, i, j, v);
    lemma_xmovrr(m, pd, pa, v);
    let m1 = xstep(m, i, v)->0;
    assert(m1.r == m.r.update(pd as int, n.x[a as int]));
    lemma_xaddrr(m1, pd, pc, v);
    let z = (n.x[a as int] + n.x[c as int]) % m64();
    let b = xstep(m1, j, v)->0;
    assert(b.r =~= m.r.update(pd as int, z));
    assert(nstep(n, o, v) == Some(Mach { x: n.x.update(d as int, z), pc: n.pc + 1, ..n }));
    lemma_xbt_write(n.x, m, b, d as int, z);
    lemma_xkeeps_spills_refl(m.r[4], m.stk);
}

/// `FrameAlign`: x9 := x16's low three bits by `mov rbx, r10`, then `and
/// rbx, 7`; its flag writes are dead, as `add`'s and `sub`'s are (the
/// operation writes no compare operand, [`nsets`]).
#[verifier::spinoff_prover]
proof fn lemma_x64_bt_align(n: Mach, m: Xm, v: int, rel: u32, at: spec_fn(int) -> int, live: bool)
    requires
        xpre_b(n, m, Op::FrameAlign, rel, at, live),
    ensures
        xpost_b(n, m, Op::FrameAlign, v, rel, at, live),
{
    hide(xstep);
    reveal(nstep_bt);
    let o = Op::FrameAlign;
    lemma_xbt_at(n.x, m, 9);
    lemma_xbt_at(n.x, m, 16);
    let (pd, ps) = (xp(9), xp(16));
    let (i, j) = (X64::MovRR { d: pd, s: ps }, X64::Bits { i: Bits::AndImm8 { d: pd, imm: 7 } });
    assert(x64s(o, rel) == seq![i, j]);
    lemma_xsteps2(m, i, j, v);
    lemma_xmovrr(m, pd, ps, v);
    let m1 = xstep(m, i, v)->0;
    assert(m1.r == m.r.update(pd as int, n.x[16]));
    lemma_xand7(m1, pd, v);
    let z = n.x[16] % 8;
    let b = xstep(m1, j, v)->0;
    assert(b.r =~= m.r.update(pd as int, z));
    assert(nstep(n, o, v) == Some(Mach { x: n.x.update(9, z), pc: n.pc + 1, ..n }));
    lemma_xbt_write(n.x, m, b, 9, z);
    lemma_xkeeps_spills_refl(m.r[4], m.stk);
}

/// `Mov`: x6 := x16 by `mov rax, r10`; x17 := x2 by the store of rdx into
/// x17's slot word.
#[verifier::spinoff_prover]
proof fn lemma_x64_bt_mov(n: Mach, m: Xm, o: Op, v: int, rel: u32, at: spec_fn(int) -> int, live: bool)
    requires
        xpre_b(n, m, o, rel, at, live),
        o is Mov,
    ensures
        xpost_b(n, m, o, v, rel, at, live),
{
    reveal(nstep_bt);
    if o == (Op::Mov { d: 6, s: 16 }) {
        lemma_xbt_at(n.x, m, 6);
        lemma_xbt_at(n.x, m, 16);
        let i = X64::MovRR { d: 0, s: 10 };
        assert(x64s(o, rel) == seq![i]);
        lemma_xsteps1(m, i, v);
        lemma_xmovrr(m, 0, 10, v);
        let b = xstep(m, i, v)->0;
        assert(nstep(n, o, v) == Some(Mach { x: n.x.update(6, n.x[16]), pc: n.pc + 1, ..n }));
        lemma_xbt_write(n.x, m, b, 6, n.x[16]);
        lemma_xkeeps_spills_refl(m.r[4], m.stk);
    } else if o == (Op::Mov { d: 1, s: 11 }) {
        // BT-send: the subject end from x11, `mov rsi, r13`.
        lemma_xbt_at(n.x, m, 1);
        lemma_xbt_at(n.x, m, 11);
        let i = X64::MovRR { d: 6, s: 13 };
        assert(x64s(o, rel) == seq![i]);
        lemma_xsteps1(m, i, v);
        lemma_xmovrr(m, 6, 13, v);
        let b = xstep(m, i, v)->0;
        assert(nstep(n, o, v) == Some(Mach { x: n.x.update(1, n.x[11]), pc: n.pc + 1, ..n }));
        lemma_xbt_write(n.x, m, b, 1, n.x[11]);
        lemma_xkeeps_spills_refl(m.r[4], m.stk);
    } else if o == (Op::Mov { d: 12, s: 1 }) {
        // BT-send: the whole length into x12's slot word, `mov [rsp+8], rsi`.
        reveal(xmov_mem);
        lemma_xbt_at(n.x, m, 1);
        let i = X64::MovStore { b: 4, disp: 8, s: 6 };
        assert(x64s(o, rel) == seq![i]);
        lemma_xsteps1(m, i, v);
        assert(xaddr(m, i) == xspa(m.r[4], 2));
        let b = xstep(m, i, v)->0;
        assert(nstep(n, o, v) == Some(Mach { x: n.x.update(12, n.x[1]), pc: n.pc + 1, ..n }));
        lemma_xbt_store(n.x, m, b, 12, n.x[1]);
    } else {
        assert(o == Op::Mov { d: 17, s: 2 });
        reveal(xmov_mem);
        lemma_xbt_at(n.x, m, 2);
        let i = X64::MovStore { b: 4, disp: 0, s: 2 };
        assert(x64s(o, rel) == seq![i]);
        lemma_xsteps1(m, i, v);
        assert(xaddr(m, i) == xspa(m.r[4], 3));
        let b = xstep(m, i, v)->0;
        assert(nstep(n, o, v) == Some(Mach { x: n.x.update(17, n.x[2]), pc: n.pc + 1, ..n }));
        lemma_xbt_store(n.x, m, b, 17, n.x[2]);
    }
}

/// `CmpReg`: `cmp` of the two machine registers, or for a spilled second
/// operand (x4, x7) of its slot word loaded into rbp.
#[verifier::spinoff_prover]
proof fn lemma_x64_bt_cmp(n: Mach, m: Xm, o: Op, v: int, rel: u32, at: spec_fn(int) -> int, live: bool)
    requires
        xpre_b(n, m, o, rel, at, live),
        o is CmpReg,
    ensures
        xpost_b(n, m, o, v, rel, at, live),
{
    if let Op::CmpReg { n: a, m: c } = o {
        if xspilled(c as int) {
            lemma_x64_bt_cmp_spill(n, m, a, c, v, rel, at, live);
        } else if xspilled(a as int) {
            lemma_x64_bt_cmp_spill_n(n, m, a, c, v, rel, at, live);
        } else {
            lemma_x64_bt_cmp_rr(n, m, a, c, v, rel, at, live);
        }
    }
}

/// `CmpReg` of two registers the map keeps in machine registers.
#[verifier::spinoff_prover]
proof fn lemma_x64_bt_cmp_rr(n: Mach, m: Xm, a: u32, c: u32, v: int, rel: u32, at: spec_fn(int) -> int, live: bool)
    requires
        xpre_b(n, m, Op::CmpReg { n: a, m: c }, rel, at, live),
        !xspilled(c as int),
        !xspilled(a as int),
    ensures
        xpost_b(n, m, Op::CmpReg { n: a, m: c }, v, rel, at, live),
{
    hide(xstep);
    reveal(nstep_bt);
    let o = Op::CmpReg { n: a, m: c };
    lemma_xbt_at(n.x, m, a as int);
    lemma_xbt_at(n.x, m, c as int);
    assert(nstep(n, o, v) == Some(Mach { fa: n.x[a as int], fb: n.x[c as int], pc: n.pc + 1, ..n }));
    let i = X64::CmpRR { a: xp(a as int), b: xp(c as int) };
    assert(x64s(o, rel) == seq![i]);
    lemma_xsteps1(m, i, v);
    lemma_xstep_cmp(m, xp(a as int), xp(c as int), v);
    let b = xstep(m, i, v)->0;
    assert(b.r =~= m.r.update(5, b.r[5]));
    lemma_xbt_rbp(n.x, m, b);
    lemma_xkeeps_spills_refl(m.r[4], m.stk);
}

/// `CmpReg` of a register with a spilled one (x4, x7): its slot word
/// loaded into rbp, then `cmp` with rbp.
#[verifier::spinoff_prover]
proof fn lemma_x64_bt_cmp_spill(n: Mach, m: Xm, a: u32, c: u32, v: int, rel: u32, at: spec_fn(int) -> int, live: bool)
    requires
        xpre_b(n, m, Op::CmpReg { n: a, m: c }, rel, at, live),
        xspilled(c as int),
    ensures
        xpost_b(n, m, Op::CmpReg { n: a, m: c }, v, rel, at, live),
{
    hide(xstep);
    reveal(nstep_bt);
    let o = Op::CmpReg { n: a, m: c };
    lemma_xbt_at(n.x, m, a as int);
    lemma_xbt_slot(n.x, m, c as int);
    let pa = xp(a as int);
    assert(nstep(n, o, v) == Some(Mach { fa: n.x[a as int], fb: n.x[c as int], pc: n.pc + 1, ..n }));
    let k = xslot_bt(c as int);
    let (i, j) = (X64::MovLoad { d: 5, b: 4, disp: xspd(k) }, X64::CmpRR { a: pa, b: 5 });
    assert(xget(5, c as int) == i);
    assert(x64s(o, rel) == seq![i, j]);
    lemma_xsteps2(m, i, j, v);
    assert(xspd(k) < 0x80);
    lemma_xstep_sp(m, i, v);
    let m1 = xstep(m, i, v)->0;
    assert(m1.r == m.r.update(5, n.x[c as int]));
    lemma_xstep_cmp(m1, pa, 5, v);
    let b = xstep(m1, j, v)->0;
    assert(b.r =~= m.r.update(5, b.r[5]));
    lemma_xbt_rbp(n.x, m, b);
    lemma_xkeeps_spills_refl(m.r[4], m.stk);
}

/// `CmpReg` of a spilled register (x12, BT-scs's `cmp x12, x1`) with one
/// the map keeps in a machine register: its slot word loaded into rbp,
/// then `cmp` of rbp with the other.
#[verifier::spinoff_prover]
proof fn lemma_x64_bt_cmp_spill_n(n: Mach, m: Xm, a: u32, c: u32, v: int, rel: u32, at: spec_fn(int) -> int, live: bool)
    requires
        xpre_b(n, m, Op::CmpReg { n: a, m: c }, rel, at, live),
        xspilled(a as int),
        !xspilled(c as int),
    ensures
        xpost_b(n, m, Op::CmpReg { n: a, m: c }, v, rel, at, live),
{
    hide(xstep);
    reveal(nstep_bt);
    let o = Op::CmpReg { n: a, m: c };
    lemma_xbt_slot(n.x, m, a as int);
    lemma_xbt_at(n.x, m, c as int);
    let pc = xp(c as int);
    assert(nstep(n, o, v) == Some(Mach { fa: n.x[a as int], fb: n.x[c as int], pc: n.pc + 1, ..n }));
    let k = xslot_bt(a as int);
    let (i, j) = (X64::MovLoad { d: 5, b: 4, disp: xspd(k) }, X64::CmpRR { a: 5, b: pc });
    assert(xget(5, a as int) == i);
    assert(x64s(o, rel) == seq![i, j]);
    lemma_xsteps2(m, i, j, v);
    assert(xspd(k) < 0x80);
    lemma_xstep_sp(m, i, v);
    let m1 = xstep(m, i, v)->0;
    assert(m1.r == m.r.update(5, n.x[a as int]));
    lemma_xstep_cmp(m1, 5, pc, v);
    let b = xstep(m1, j, v)->0;
    assert(b.r =~= m.r.update(5, b.r[5]));
    lemma_xbt_rbp(n.x, m, b);
    lemma_xkeeps_spills_refl(m.r[4], m.stk);
}

/// `ChargeHeap`: `sub r15, imm` ([`xsubi`]), whose borrow and zero are the compare
/// of x13 with the charge `subs x13` makes.
#[verifier::spinoff_prover]
proof fn lemma_x64_bt_heap(n: Mach, m: Xm, imm: u32, v: int, rel: u32, at: spec_fn(int) -> int, live: bool)
    requires
        xpre_b(n, m, Op::ChargeHeap { imm }, rel, at, live),
    ensures
        xpost_b(n, m, Op::ChargeHeap { imm }, v, rel, at, live),
{
    reveal(nstep_bt);
    let o = Op::ChargeHeap { imm };
    lemma_xbt_at(n.x, m, 13);
    let i = xsubi(15, imm);
    assert(x64s(o, rel) == seq![i]);
    lemma_xsteps1(m, i, v);
    lemma_xstep_subi(m, 15, imm, v);
    let z = (n.x[13] - imm) % m64();
    assert(nstep(n, o, v) == Some(Mach { x: n.x.update(13, z), fa: n.x[13], fb: imm as int, pc: n.pc + 1, ..n }));
    let b = xstep(m, i, v)->0;
    assert(b.r == m.r.update(15, z));
    lemma_zero_mod(n.x[13], imm as int, m64());
    lemma_xbt_write(n.x, m, b, 13, z);
    lemma_xkeeps_spills_refl(m.r[4], m.stk);
}

/// `ChargeCalls`: `sub r11d, imm` ([`xsubiw`]), whose borrow and zero are the compare
/// of x8's low 32 bits with the charge `subs w8` makes, its result
/// zero-extended into r11 as `subs w8` zero-extends into x8.
#[verifier::spinoff_prover]
proof fn lemma_x64_bt_calls(n: Mach, m: Xm, imm: u32, v: int, rel: u32, at: spec_fn(int) -> int, live: bool)
    requires
        xpre_b(n, m, Op::ChargeCalls { imm }, rel, at, live),
    ensures
        xpost_b(n, m, Op::ChargeCalls { imm }, v, rel, at, live),
{
    reveal(nstep_bt);
    let o = Op::ChargeCalls { imm };
    lemma_xbt_at(n.x, m, 8);
    let i = xsubiw(11, imm);
    assert(x64s(o, rel) == seq![i]);
    lemma_xsteps1(m, i, v);
    lemma_xstep_subiw(m, 11, imm, v);
    let a = w32(n.x[8]);
    assert(0 <= a < m32());
    let z = (a - imm) % m32();
    assert(nstep(n, o, v) == Some(Mach { x: n.x.update(8, z), fa: a, fb: imm as int, pc: n.pc + 1, ..n }));
    let b = xstep(m, i, v)->0;
    assert(b.r == m.r.update(11, z));
    lemma_zero_mod(a, imm as int, m32());
    lemma_xbt_write(n.x, m, b, 8, z);
    lemma_xkeeps_spills_refl(m.r[4], m.stk);
}

/// x86-64's lowering refines the neutral meaning through the backtracking
/// map, one operation at a time: from an x86-64 state whose registers and
/// spill words hold the backtracking file's ([`x64_regs_bt`]), the flags
/// related while live, an operation's instructions run in turn stop
/// exactly when [`nstep`] does, and otherwise reach a state related to
/// `nstep`'s at the byte the placement gives its pc ([`xpost_b`]).
pub(crate) proof fn lemma_x64_step_b(n: Mach, m: Xm, o: Op, v: int, rel: u32, at: spec_fn(int) -> int, live: bool)
    requires
        xpre_b(n, m, o, rel, at, live),
    ensures
        xpost_b(n, m, o, v, rel, at, live),
{
    match o {
        Op::AddImm { d, n: s, imm } => lemma_x64_bt_addimm(n, m, d, s, imm, v, rel, at, live),
        Op::SubImm { d, n: s, imm } => lemma_x64_bt_subimm(n, m, d, s, imm, v, rel, at, live),
        Op::AddReg { .. } => lemma_x64_bt_addreg(n, m, o, v, rel, at, live),
        Op::Mov { .. } => lemma_x64_bt_mov(n, m, o, v, rel, at, live),
        Op::CmpReg { .. } => lemma_x64_bt_cmp(n, m, o, v, rel, at, live),
        Op::ChargeHeap { imm } => lemma_x64_bt_heap(n, m, imm, v, rel, at, live),
        Op::ChargeCalls { imm } => lemma_x64_bt_calls(n, m, imm, v, rel, at, live),
        Op::FrameAlign => lemma_x64_bt_align(n, m, v, rel, at, live),
        _ => lemma_x64_bt_shared(n, m, o, v, rel, at, live),
    }
}

// ---------------------------------------------------------------------
// The placed code and its run.

/// The backtracking operations the placed code is proved for: each of
/// [`x64_op_bt`], [`xmem_op_bt`] or [`xvec_op_bt`], but the first, which
/// may be the landing pad, and the returns, whose lowering is the frame's
/// epilogue (a run stops at a return, `nstep` has no next state there;
/// [`lemma_x64_abi_ret_b`] runs it); each branch to an operation after
/// the first or to the end (the vector skip's loop branches back), and
/// the code under 2^31 bytes, so every branch's distance fits a rel32
/// field.
pub(crate) open spec fn x64_code_bt(os: Seq<Op>) -> bool {
    &&& forall|q: int|
        0 <= q < os.len() ==> x64_op_bt(#[trigger] os[q]) || xmem_op_bt(os[q]) || xvec_op_bt(os[q]) || (q == 0
            && os[q] is Entry) || os[q] is Ret
    &&& forall|q: int| 0 <= q < os.len() && nbranch(#[trigger] os[q]) ==> 1 <= ntarget(q, os[q]) <= os.len()
    &&& xpos(os, os.len() as int) < 0x8000_0000
}

/// Every instruction of a backtracking operation's lowering is of the
/// encoding's operand table ([`xwf`]), and only its last can branch or
/// return.
pub(crate) proof fn lemma_x64s_wf_bt(o: Op, rel: u32)
    requires
        x64_op_bt(o),
    ensures
        forall|j: int| 0 <= j < x64s(o, rel).len() ==> xwf(#[trigger] x64s(o, rel)[j]),
        forall|j: int|
            0 <= j < x64s(o, rel).len() - 1 ==> !(#[trigger] x64s(o, rel)[j] is Jmp || x64s(o, rel)[j] is Jcc
                || x64s(o, rel)[j] is Ret),
{
    if x64_op(o) {
        lemma_x64s_wf_shared(o, rel);
    } else {
        lemma_x64s_wf_own(o, rel);
    }
}

/// [`lemma_x64s_wf_bt`] for the operations both files have.
proof fn lemma_x64s_wf_shared(o: Op, rel: u32)
    requires
        x64_op_bt(o),
        x64_op(o),
    ensures
        forall|j: int| 0 <= j < x64s(o, rel).len() ==> xwf(#[trigger] x64s(o, rel)[j]),
        forall|j: int|
            0 <= j < x64s(o, rel).len() - 1 ==> !(#[trigger] x64s(o, rel)[j] is Jmp || x64s(o, rel)[j] is Jcc
                || x64s(o, rel)[j] is Ret),
{
}

/// [`lemma_x64s_wf_bt`] for the backtracking file's own operations.
proof fn lemma_x64s_wf_own(o: Op, rel: u32)
    requires
        x64_op_bt(o),
        !x64_op(o),
    ensures
        forall|j: int| 0 <= j < x64s(o, rel).len() ==> xwf(#[trigger] x64s(o, rel)[j]),
        forall|j: int|
            0 <= j < x64s(o, rel).len() - 1 ==> !(#[trigger] x64s(o, rel)[j] is Jmp || x64s(o, rel)[j] is Jcc
                || x64s(o, rel)[j] is Ret),
{
}

/// No lowering of a backtracking scalar operation has an SSE form, so
/// each leaves the xmm registers as they were.
pub(crate) proof fn lemma_x64s_nosse_bt(o: Op, rel: u32)
    requires
        x64_op_bt(o),
    ensures
        forall|j: int| 0 <= j < x64s(o, rel).len() ==> !xsse(#[trigger] x64s(o, rel)[j]),
{
    if x64_op(o) {
        lemma_x64s_nosse(o, rel);
    }
}

/// The kinds of [`x64_op_bt`], whatever their operands.
pub(crate) open spec fn xbt_scalar(o: Op) -> bool {
    o is Jump || o is Br || o is BrW || o is BrX || o is CmpPosLen || o is CmpWImm || o is CmpTemps
        || o is LoadUnit || o is LoadTable || o is IncPos || o is PrevPos || o is SetW || o is UnitsLeft
        || o is CmpLeft16 || o is AddPos16 || o is AddImm || o is SubImm || o is AddReg || o is Mov || o is CmpReg
        || o is ChargeHeap || o is ChargeCalls || o is FrameAlign
}

/// An operation of the backtracking profile (`op::bt::nbt`: its word of
/// `check::wf_bt`'s operands) of a kind [`x64_op_bt`] names has its
/// operands: the backtracking emitter's operations, which `btemit::emit`
/// proves of the profile, meet [`x64_code_bt`]'s operand clause by kind
/// alone.
pub(crate) proof fn lemma_nbt_x64_op_bt(o: Op)
    requires
        nbt(o),
        xbt_scalar(o),
    ensures
        x64_op_bt(o),
{
    lemma_nbt_one(o);
}

/// The backtracking code's operations are all ones [`x64s`] lowers.
pub(crate) proof fn lemma_x64_code_bt_placed(os: Seq<Op>)
    requires
        x64_code_bt(os),
    ensures
        xplaced(os),
{
    assert forall|q: int| 0 <= q < os.len() implies xlowers(#[trigger] os[q]) by {
        assert(x64_op_bt(os[q]) || xmem_op_bt(os[q]) || xvec_op_bt(os[q]) || os[q] is Entry || os[q] is Ret);
    }
}

/// The backtracking code gives what the computed placement needs
/// ([`xplace_ok`](super::xplace_ok)).
pub(crate) proof fn lemma_x64_code_bt_place_ok(os: Seq<Op>)
    requires
        x64_code_bt(os),
    ensures
        super::xplace_ok(os),
{
    lemma_x64_code_bt_placed(os);
}

/// None of the operations is a memory or a vector operation: the code
/// [`lemma_x64_run_b`] runs over [`nrun`], which has neither memory nor
/// vector registers.
pub(crate) open spec fn xscalar_bt(os: Seq<Op>) -> bool {
    forall|q: int| 0 <= q < os.len() ==> !xmem_op_bt(#[trigger] os[q]) && !xvec_op_bt(os[q])
}

/// The kinds of [`xvec_op_bt`], whatever their operands.
pub(crate) open spec fn xbt_vector(o: Op) -> bool {
    o is VConstPair || o is VLoad || o is VRange || o is VMaskNarrow || o is VFirst || o is VSub || o is VAtLeast
        || o is VOr
}

/// An operation of the backtracking profile (`op::bt::nbt`) of a kind
/// [`xvec_op_bt`] names, of a kind x86-64 lowers ([`xkind`]: a range of
/// the four v16-v23 hold, as `btemit::emit` proves of its operations,
/// [`xkinds_bt`](super::xkinds_bt)), has its operands. `nbt` alone does
/// not bound a range: its subtraction's field `(16 + 2k) as u32` is 18
/// for `k` = 2^31 + 1 too.
pub(crate) proof fn lemma_nbt_x64_vec_bt(o: Op)
    requires
        nbt(o),
        xkind(o),
        xbt_vector(o),
    ensures
        xvec_op_bt(o),
{
    lemma_alen(o);
    assert(wf_bt(a64s(o)[0]));
    if let Op::VRange { k, exit } = o {
        assert(wf_bt(a64s(o)[1]));
        assert(k < 2);
    }
}

/// [`xvec_op_bt`] admits no operation past the backtracking profile's
/// (`op::bt::nbt`) and the kinds x86-64 lowers ([`xkind`]).
pub(crate) proof fn lemma_x64_vec_bt_nbt(o: Op)
    requires
        xvec_op_bt(o),
    ensures
        nbt(o),
        xkind(o),
{
    lemma_alen(o);
    assert forall|i: int| 0 <= i < alen(o) implies wf_bt(#[trigger] a64s(o)[i]) by {
        if !multi(o) {
            assert(a64s(o)[0] == a64(o));
        }
    }
}

/// An operation of the backtracking profile (`op::bt::nbt`) of a kind
/// x86-64 lowers ([`xkind`]) is one [`x64_code_bt`] admits: a scalar, a
/// memory or a vector operation of its operands, the landing pad or the
/// return. Every other kind's word is outside `check::wf_bt`.
pub(crate) proof fn lemma_nbt_x64_bt(o: Op)
    requires
        nbt(o),
        xkind(o),
    ensures
        x64_op_bt(o) || xmem_op_bt(o) || xvec_op_bt(o) || o is Entry || o is Ret,
{
    if xbt_scalar(o) {
        lemma_nbt_x64_op_bt(o);
    } else if xbt_vector(o) {
        lemma_nbt_x64_vec_bt(o);
    } else {
        lemma_alen(o);
        assert(!multi(o));
        lemma_nbt_one(o);
    }
}

/// [`x64_code_bt`] of the backtracking emitter's operations
/// (`btemit::emit`: [`xkinds_bt`](super::xkinds_bt), each of the profile,
/// at most 0x3FFFF words placed): each operation by
/// [`lemma_nbt_x64_bt`], and the size clause, since an operation is a
/// word at least and 58 bytes at most, so the code is under 2^24 bytes.
pub(crate) proof fn lemma_x64_code_of_bt(os: Seq<Op>)
    requires
        super::xkinds_bt(os),
        super::super::bt::nbt_code(os),
        super::super::a64_placed(os).len() <= 0x3_FFFF,
    ensures
        x64_code_bt(os),
{
    super::super::lemma_placed_len(os);
    super::super::lemma_pos(os, 0);
    super::super::lemma_pos_mono(os, 0, os.len() as int);
    super::lemma_xpos_le(os, os.len() as int);
    assert forall|q: int| 0 <= q < os.len() implies x64_op_bt(#[trigger] os[q]) || xmem_op_bt(os[q]) || xvec_op_bt(
        os[q],
    ) || (q == 0 && os[q] is Entry) || os[q] is Ret by {
        lemma_nbt_x64_bt(os[q]);
    }
}

/// A memory operation's lowering, one `mov`, is of the encoding's operand
/// table and neither branches nor returns.
proof fn lemma_x64s_wf_mem(o: Op, rel: u32)
    requires
        xmem_op_bt(o),
    ensures
        x64s(o, rel).len() == 1,
        xwf(x64s(o, rel)[0]),
        !(x64s(o, rel)[0] is Jmp || x64s(o, rel)[0] is Jcc || x64s(o, rel)[0] is Ret),
{
}

/// A backtracking vector operation's lowering is of the encoding's
/// operand table and none of its instructions branches or returns: the
/// constants' two `movdqu` (r9 a base a disp32 may have), the others the
/// linear file's.
pub(crate) proof fn lemma_x64s_wf_vec(o: Op, rel: u32)
    requires
        xvec_op_bt(o),
    ensures
        forall|j: int| 0 <= j < x64s(o, rel).len() ==> xwf(#[trigger] x64s(o, rel)[j]) && !(x64s(o, rel)[j] is Jmp
            || x64s(o, rel)[j] is Jcc || x64s(o, rel)[j] is Ret),
{
    if !(o is VConstPair) {
        lemma_x64s_wf(o, rel);
        lemma_x64s_len(o, rel);
        if xvec_op(o) {
            lemma_xvops_wf(o);
        }
    }
}

/// From operation `q`'s first byte, the placed code runs its lowering's
/// instructions in turn, as [`lemma_x64_op_run`](super::lemma_x64_op_run)
/// for the linear file.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_x64_op_run_b(os: Seq<Op>, q: int, m: Xm, v: int)
    requires
        x64_code_bt(os),
        0 <= q < os.len(),
        m.pc == xpos(os, q),
    ensures
        1 <= xop(os, q).len(),
        xrun(xcode(os), m, vrep(v, xop(os, q).len() as int), xop(os, q).len() as nat) == xsteps(m, xop(os, q), v),
{
    let is = xop(os, q);
    lemma_x64_code_bt_placed(os);
    lemma_x64_place_code(os, q);
    lemma_x64s_len(os[q], xrel(os, q));
    if os[q] is Entry || os[q] is Ret {
        lemma_x64s_wf(os[q], xrel(os, q));
    } else if xmem_op_bt(os[q]) {
        lemma_x64s_wf_mem(os[q], xrel(os, q));
    } else if xvec_op_bt(os[q]) {
        lemma_x64s_wf_vec(os[q], xrel(os, q));
    } else {
        lemma_x64s_wf_bt(os[q], xrel(os, q));
    }
    lemma_xrun_seq(xcode(os), m, is, v, is.len() as nat);
    assert(is.subrange(0, is.len() as int) =~= is);
}

/// Operation `q` of `os`, placed by [`xpos`], refines its meaning through
/// the backtracking map.
proof fn lemma_x64_placed_op_b(os: Seq<Op>, n: Mach, m: Xm, v: int, live: bool)
    requires
        x64_code_bt(os),
        0 <= n.pc < os.len(),
        x64_op_bt(os[n.pc]),
        x64_regs_bt(n.x, m),
        live ==> xflags(n, m),
        os[n.pc] is Br ==> live,
        m.pc == xpos(os, n.pc),
    ensures
        xpost_b(n, m, os[n.pc], v, xrel(os, n.pc), |q: int| xpos(os, q), live),
{
    lemma_x64_fits(os, n.pc);
    lemma_x64_place(os, n.pc);
    let at = |q: int| xpos(os, q);
    assert(xpre_b(n, m, os[n.pc], xrel(os, n.pc), at, live));
    lemma_x64_step_b(n, m, os[n.pc], v, xrel(os, n.pc), at, live);
}

/// An operation's next one is the one after it or its branch target.
proof fn lemma_nstep_pc_b(m: Mach, o: Op, v: int)
    ensures
        nstep(m, o, v) matches Some(a) ==> a.pc == m.pc + 1 || (nbranch(o) && a.pc == ntarget(m.pc, o)),
{
}

/// The placed x86-64 code runs as the backtracking operations do, through
/// the backtracking map: from the first byte of an operation after the
/// landing pad that is not a `Br` (or from the end), with the registers
/// and spill words related ([`x64_regs_bt`]), through the instructions of
/// the first `k` operations [`nrun`] reaches, each reading its operation's
/// value ([`xvs`]), the state's registers and spill words hold the
/// operations', its pc is the first byte of the operation the run is at,
/// the flags are related wherever the operations' are live (`op::nlive`),
/// rsp is as it was and no word but a spill slot's was written. The
/// backtracking counterpart of [`lemma_x64_run`](super::lemma_x64_run).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_x64_run_b(os: Seq<Op>, n: Mach, m: Xm, vs: Seq<int>, k: nat)
    requires
        x64_code_bt(os),
        xscalar_bt(os),
        nflags_ok(os),
        1 <= n.pc <= os.len(),
        n.pc < os.len() ==> !(os[n.pc] is Br),
        x64_regs_bt(n.x, m),
        m.pc == xpos(os, n.pc),
    ensures
        nrun(os, n, vs, k) matches Some(a) ==> {
            let w = xvs(os, n, vs, k);
            &&& k <= w.len()
            &&& 1 <= a.pc
            &&& xrun(xcode(os), m, w, w.len() as nat) matches Some(b) && x64_regs_bt(a.x, b) && b.pc == xpos(os, a.pc)
                && (nlive(os, n, vs, k) ==> xflags(a, b)) && b.r[4] == m.r[4] && xkeeps_spills(m.r[4], m.stk, b.stk)
        },
    decreases k,
{
    if k == 0 {
        lemma_xkeeps_spills_refl(m.r[4], m.stk);
    } else {
        lemma_x64_run_b(os, n, m, vs, (k - 1) as nat);
        lemma_flags_live(os, n, vs, (k - 1) as nat);
        if let Some(p) = nrun(os, n, vs, (k - 1) as nat) {
            if 0 <= p.pc < os.len() && os[p.pc] is Ret {
                // A run stops at a return: nothing is claimed of its lowering.
                assert(nstep(p, os[p.pc], vs[(k - 1) as int]) is None);
            } else if 0 <= p.pc < os.len() {
                lemma_nstep_pc_b(p, os[p.pc], vs[(k - 1) as int]);
                let code = xcode(os);
                let o = os[p.pc];
                let v = vs[(k - 1) as int];
                let w1 = xvs(os, n, vs, (k - 1) as nat);
                let w2 = xvs(os, n, vs, k);
                let c = xop(os, p.pc).len();
                let live = nlive(os, n, vs, (k - 1) as nat);
                let b = xrun(code, m, w1, w1.len() as nat)->0;
                assert(x64_op_bt(o));
                lemma_x64_op_run_b(os, p.pc, b, v);
                assert(w2 == w1 + vrep(v, c as int));
                lemma_xrun_prefix(code, m, w1, w2, w1.len() as nat);
                lemma_xrun_split(code, m, w2, w1.len() as nat, c as nat);
                assert(w2.subrange(w1.len() as int, w2.len() as int) =~= vrep(v, c as int));
                assert(w1.len() as nat + c as nat == w2.len() as nat);
                lemma_x64_placed_op_b(os, p, b, v, live);
                if let Some(a) = nstep(p, o, v) {
                    let e = xsteps(b, xop(os, p.pc), v)->0;
                    lemma_xkeeps_spills_trans(m.r[4], m.stk, b.stk, e.stk);
                }
            }
        }
    }
}

// ---------------------------------------------------------------------
// The frame: a System V call of the backtracking entry, the prologue and
// epilogue both files' code shares, and the spill slots in it.

/// The state `e` at the first instruction of a System V call (System V
/// AMD64 psABI 3.2.2 and 3.2.3) of `BtEntry` (docs/jit.md 3.2) passing the
/// neutral entry's registers `nx`: `subject`, `len`, `at` and `block`
/// (x0-x3) in rdi, rsi, rdx and rcx, `classes` (x5) in r9; `frames`, the
/// fifth, in r8, which the map gives x14, so it is x14's value; `top` and
/// `limit`, the seventh and eighth, in the two words above the return
/// address, each a 64-bit value: `top` x6 and also x4, the frame region's
/// base (the entry's frame top is the base, `btcheck::entry_bt`), `limit`
/// x7 and also x16, which the prologue loads it into (r10). rsp + 8 a
/// multiple of 16. `nx` names what the caller left in the registers the
/// map gives the other temporaries (x8 r11, x9 rbx, x10 r12, x11 r13, x13
/// r15, x15 r14) and in the two words the prologue leaves below the saved
/// registers, x12's and x17's spill slots, eight and nine words below the
/// return address; the neutral entry asks nothing of them.
pub(crate) open spec fn xcall_bt(nx: Seq<int>, e: Xm) -> bool {
    let sp = e.r[4];
    &&& xregs_ok(e.r)
    &&& 18 <= nx.len()
    &&& e.r[7] == nx[0] && e.r[6] == nx[1] && e.r[2] == nx[2] && e.r[1] == nx[3] && e.r[9] == nx[5] && e.r[8] == nx[14]
    &&& (e.stk)(xsp(sp, -1)) == nx[6] && nx[4] == nx[6] && (e.stk)(xsp(sp, -2)) == nx[7] && nx[16] == nx[7]
    &&& 0 <= nx[6] < m64() && 0 <= nx[7] < m64()
    &&& (e.stk)(xsp(sp, 8)) == nx[12] && (e.stk)(xsp(sp, 9)) == nx[17]
    &&& 0 <= nx[12] < m64() && 0 <= nx[17] < m64()
    &&& e.r[11] == nx[8] && e.r[3] == nx[9] && e.r[12] == nx[10] && e.r[13] == nx[11] && e.r[15] == nx[13] && e.r[14]
        == nx[15]
    &&& sp % 16 == 8
}

/// The spill slots' words from the body's rsp, nine words below the entry
/// rsp `sp` ([`xframe`]): x4's and x7's the two stack arguments above the
/// return address, x12's and x17's the eighth and ninth words below it.
/// The two the lowerings write are neither the return address's word nor
/// a saved register's.
pub(crate) proof fn lemma_xbt_slots(sp: int)
    requires
        0 <= sp < m64(),
    ensures
        xspa(xsp(sp, 9), 0) == xsp(sp, -1),
        xspa(xsp(sp, 9), 1) == xsp(sp, -2),
        xspa(xsp(sp, 9), 2) == xsp(sp, 8),
        xspa(xsp(sp, 9), 3) == xsp(sp, 9),
        forall|j: int| 0 <= j <= 6 ==> xsp(sp, 8) != #[trigger] xsp(sp, j) && xsp(sp, 9) != xsp(sp, j),
        forall|j: int| 0 <= j <= 9 ==> xsp(sp, -1) != #[trigger] xsp(sp, j) && xsp(sp, -2) != xsp(sp, j),
        xsp(sp, -1) != xsp(sp, -2),
        xsp(sp, 8) != xsp(sp, 9),
{
    lemma_xsp(sp);
    lemma_xsp_args(sp);
    lemma_mod64(xsp(sp, 9) + 8);
    lemma_mod64(xsp(sp, 9));
}

/// The prologue from a System V call of the backtracking entry
/// ([`xcall_bt`]) leaves the backtracking file's registers and spill
/// words related ([`x64_regs_bt`]): `top` in rax (x6), `limit` in r10
/// (x16), and the spill slots' words holding x4, x7, x12 and x17, which
/// the prologue's pushes miss.
proof fn lemma_xcall_bt_regs(nx: Seq<int>, e: Xm, b: Xm)
    requires
        xcall_bt(nx, e),
        b.r == e.r.update(4, xsp(e.r[4], 9)).update(0, (e.stk)(xsp(e.r[4], -1)) % m64()).update(
            10,
            (e.stk)(xsp(e.r[4], -2)) % m64(),
        ),
        xkeeps_frame(e.r[4], e.stk, b.stk),
    ensures
        x64_regs_bt(nx, b),
{
    let sp = e.r[4];
    reveal(xkeeps_frame);
    lemma_xsp(sp);
    lemma_xbt_slots(sp);
    lemma_mod64(nx[6]);
    lemma_mod64(nx[7]);
    assert(b.r[0] == nx[6] && b.r[10] == nx[7] && b.r[4] == xsp(sp, 9));
    assert(xspills(b)[0] == nx[4]) by {
        assert(xsp(sp, -1) != xsp(sp, 1) && xsp(sp, -1) != xsp(sp, 2) && xsp(sp, -1) != xsp(sp, 3));
        assert(xsp(sp, -1) != xsp(sp, 4) && xsp(sp, -1) != xsp(sp, 5) && xsp(sp, -1) != xsp(sp, 6));
    }
    assert(xspills(b)[1] == nx[7]) by {
        assert(xsp(sp, -2) != xsp(sp, 1) && xsp(sp, -2) != xsp(sp, 2) && xsp(sp, -2) != xsp(sp, 3));
        assert(xsp(sp, -2) != xsp(sp, 4) && xsp(sp, -2) != xsp(sp, 5) && xsp(sp, -2) != xsp(sp, 6));
    }
    assert(xspills(b)[2] == nx[12]) by {
        assert(xsp(sp, 8) != xsp(sp, 1) && xsp(sp, 8) != xsp(sp, 2) && xsp(sp, 8) != xsp(sp, 3));
        assert(xsp(sp, 8) != xsp(sp, 4) && xsp(sp, 8) != xsp(sp, 5) && xsp(sp, 8) != xsp(sp, 6));
    }
    assert(xspills(b)[3] == nx[17]) by {
        assert(xsp(sp, 9) != xsp(sp, 1) && xsp(sp, 9) != xsp(sp, 2) && xsp(sp, 9) != xsp(sp, 3));
        assert(xsp(sp, 9) != xsp(sp, 4) && xsp(sp, 9) != xsp(sp, 5) && xsp(sp, 9) != xsp(sp, 6));
    }
    assert forall|p: int| 0 <= p < 16 implies 0 <= #[trigger] b.r[p] < m64() by {
        assert(0 <= e.r[p] < m64());
    }
    assert forall|v: int| 0 <= v < nregs(File::Bt) implies v < nx.len() && match #[trigger] x64_map_bt()(v) {
        Loc::Reg(p) => 0 <= p < b.r.len() && b.r[p] == nx[v],
        Loc::Spill(k) => 0 <= k < xspills(b).len() && xspills(b)[k] == nx[v],
    } by {
        lemma_xp_bt(v);
        assert(x64_map_bt()(v) == xp_bt(v));
    }
}

/// The landing pad of backtracking code from a System V call of its entry
/// ([`xcall_bt`]): its 14 instructions, the prologue both files' code
/// shares (its bytes [`xpro_bytes`](super::xpro_bytes), its saved
/// registers rbp, rbx and r12-r15), leave the backtracking file's
/// registers and spill words related, the frame saved ([`xframe`]) and
/// rsp 16-byte aligned, at operation 1's first byte.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_x64_abi_b_pro(os: Seq<Op>, n: Mach, e: Xm)
    requires
        x64_code_bt(os),
        os.len() >= 1,
        os[0] is Entry,
        e.pc == 0,
        xcall_bt(n.x, e),
    ensures
        xbytes(os).subrange(0, xpos(os, 1)) == xencs(xpro()),
        xrun(xcode(os), e, vrep(0, 14), 14) matches Some(p) && x64_regs_bt(n.x, p) && p.pc == xpos(os, 1) && xframe(e, p)
            && p.r[4] % 16 == 0 && p.r[4] == xsp(e.r[4], 9) && xkeeps_frame(e.r[4], e.stk, p.stk),
{
    lemma_xsp(e.r[4]);
    assert(xpos(os, 0) == 0);
    assert(xop(os, 0) == xpro());
    lemma_x64_code_bt_placed(os);
    lemma_x64_place_code(os, 0);
    lemma_x64_op_run_b(os, 0, e, 0);
    lemma_xpro(e, 0);
    let p = xsteps(e, xpro(), 0)->0;
    lemma_xcall_bt_regs(n.x, e, p);
    assert(xpos(os, 1) == 52);
}

/// The lowerings' stores miss the frame: from `p` holding [`xframe`] of
/// entry `e` with rsp nine words below the entry's, a state `b` with rsp
/// as `p`'s and every word but the frame's spill slots' as `p`'s holds it
/// too.
proof fn lemma_xbt_keeps_frame(e: Xm, p: Xm, b: Xm)
    requires
        0 <= e.r[4] < m64(),
        xframe(e, p),
        p.r[4] == xsp(e.r[4], 9),
        b.r[4] == p.r[4],
        xkeeps_spills(p.r[4], p.stk, b.stk),
    ensures
        xframe(e, b),
{
    let sp = e.r[4];
    reveal(xkeeps_spills);
    lemma_xbt_slots(sp);
    assert(!xspill_at(p.r[4], sp)) by {
        assert(xsp(sp, 8) != xsp(sp, 0) && xsp(sp, 9) != xsp(sp, 0));
    }
    assert(!xspill_at(p.r[4], xsp(sp, 1)) && !xspill_at(p.r[4], xsp(sp, 2)) && !xspill_at(p.r[4], xsp(sp, 3))) by {
        assert(xsp(sp, 8) != xsp(sp, 1) && xsp(sp, 9) != xsp(sp, 1));
        assert(xsp(sp, 8) != xsp(sp, 2) && xsp(sp, 9) != xsp(sp, 2));
        assert(xsp(sp, 8) != xsp(sp, 3) && xsp(sp, 9) != xsp(sp, 3));
    }
    assert(!xspill_at(p.r[4], xsp(sp, 4)) && !xspill_at(p.r[4], xsp(sp, 5)) && !xspill_at(p.r[4], xsp(sp, 6))) by {
        assert(xsp(sp, 8) != xsp(sp, 4) && xsp(sp, 9) != xsp(sp, 4));
        assert(xsp(sp, 8) != xsp(sp, 5) && xsp(sp, 9) != xsp(sp, 5));
        assert(xsp(sp, 8) != xsp(sp, 6) && xsp(sp, 9) != xsp(sp, 6));
    }
}

/// A `Ret` of backtracking code reached with the frame intact: its
/// epilogue, the one both files' code shares, reaches its `ret` 8
/// instructions on with rax holding rdi (x0), rbx, r12-r15, rsp and rbp as
/// at entry, the return address's word as at entry and no word written.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_x64_abi_ret_b(os: Seq<Op>, q: int, e: Xm, b: Xm, w: Seq<int>)
    requires
        x64_code_bt(os),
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
    lemma_x64_code_bt_placed(os);
    lemma_x64_place_code(os, q);
    lemma_xrun_seq(code, b, xepi(), 0, 8);
    lemma_xepi(b, e, 0);
    let w2 = w + vrep(0, 8);
    lemma_xrun_split(code, e, w2, w.len() as nat, 8);
    lemma_xrun_prefix(code, e, w2, w, w.len() as nat);
    assert(w2.subrange(w.len() as int, w2.len() as int) =~= vrep(0, 8));
    assert((w.len() + 8) as nat == w.len() as nat + 8);
}

/// The words the frame lets backtracking code write: `t` is `u` but at the
/// six saved registers' words and the two spill words below them, the
/// frame's own words from the entry rsp `sp`. The call's stack arguments,
/// which x4 and x7 are read from, are not among them.
#[verifier::opaque]
pub(crate) open spec fn xkeeps_frame_b(sp: int, u: spec_fn(int) -> int, t: spec_fn(int) -> int) -> bool {
    forall|a: int|
        a != xsp(sp, 1) && a != xsp(sp, 2) && a != xsp(sp, 3) && a != xsp(sp, 4) && a != xsp(sp, 5) && a != xsp(sp, 6)
            && a != xsp(sp, 8) && a != xsp(sp, 9) ==> #[trigger] t(a) == u(a)
}

/// The prologue's pushes and the lowerings' spill stores write only the
/// frame's own words ([`xkeeps_frame_b`]).
proof fn lemma_xkeeps_frame_b(sp: int, e: spec_fn(int) -> int, p: spec_fn(int) -> int, b: spec_fn(int) -> int)
    requires
        0 <= sp < m64(),
        xkeeps_frame(sp, e, p),
        xkeeps_spills(xsp(sp, 9), p, b),
    ensures
        xkeeps_frame_b(sp, e, b),
{
    reveal(xkeeps_frame);
    reveal(xkeeps_spills);
    reveal(xkeeps_frame_b);
    lemma_xbt_slots(sp);
}

/// The System V frame around backtracking code of the scalar operations
/// (the counterpart of [`lemma_x64_abi`](super::lemma_x64_abi), over the
/// same prologue and epilogue). Called at its first byte by a System V
/// call of the backtracking entry passing the neutral registers
/// ([`xcall_bt`]), with the landing pad there:
/// - the prologue (14 instructions) leaves the backtracking file's
///   registers and spill words related ([`x64_regs_bt`]), its frame saved
///   ([`xframe`]) and rsp 16-byte aligned, at operation 1's first byte,
///   its placed bytes the string written by hand from the SDM
///   ([`xpro_bytes`](super::xpro_bytes)); the neutral landing pad moves
///   only the pc;
/// - through the prologue and then the instructions of the first `k`
///   operations [`nrun`] reaches from operation 1 ([`xvs`]), the
///   registers and spill words hold `nrun`'s at the first byte of its
///   operation, with the frame intact, rsp 16-byte aligned, and no word
///   written but the frame's own ([`xkeeps_frame_b`]);
/// - when that operation is a `Ret`, the epilogue's 8 instructions before
///   its `ret` reach the `ret` with rax holding the neutral x0, rbx,
///   r12-r15, rsp and rbp as at entry, the return address's word as at
///   entry, its placed bytes [`xepi_bytes`](super::xepi_bytes).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_x64_abi_b(os: Seq<Op>, n: Mach, e: Xm, vs: Seq<int>, k: nat)
    requires
        x64_code_bt(os),
        xscalar_bt(os),
        nflags_ok(os),
        os.len() >= 1,
        os[0] is Entry,
        n.pc == 0,
        e.pc == 0,
        xcall_bt(n.x, e),
    ensures
        ({
            let n1 = Mach { pc: 1, ..n };
            let code = xcode(os);
            let w = vrep(0, 14) + xvs(os, n1, vs, k);
            &&& nstep(n, os[0], 0) == Some(n1)
            &&& xbytes(os).subrange(0, xpos(os, 1)) == xpro_bytes()
            &&& xrun(code, e, vrep(0, 14), 14) matches Some(p) && x64_regs_bt(n.x, p) && p.pc == xpos(os, 1) && xframe(e, p)
                && p.r[4] % 16 == 0
            &&& nrun(os, n1, vs, k) matches Some(a) ==> {
                &&& xrun(code, e, w, w.len() as nat) matches Some(b) && x64_regs_bt(a.x, b) && b.pc == xpos(os, a.pc)
                    && xframe(e, b) && b.r[4] % 16 == 0 && xkeeps_frame_b(e.r[4], e.stk, b.stk)
                &&& 0 <= a.pc < os.len() && os[a.pc] is Ret ==> (xrun(code, e, w + vrep(0, 8), w.len() + 8) matches Some(
                    c,
                ) && xbytes(os).subrange(xpos(os, a.pc), xpos(os, a.pc + 1)) == xepi_bytes() && 0 <= c.pc < code.len()
                    && code[c.pc] == Some(X64::Ret) && c.r[0] == a.x[0] && c.r[3] == e.r[3] && c.r[12] == e.r[12]
                    && c.r[13] == e.r[13] && c.r[14] == e.r[14] && c.r[15] == e.r[15] && c.r[4] == e.r[4] && c.r[5]
                    == e.r[5] && (c.stk)(e.r[4]) == (e.stk)(e.r[4]) && xkeeps_frame_b(e.r[4], e.stk, c.stk))
            }
        }),
{
    let n1 = Mach { pc: 1, ..n };
    let code = xcode(os);
    let len = os.len() as int;
    reveal(nstep_bt);
    assert(nstep(n, os[0], 0) == Some(n1));
    lemma_xframe_bytes();
    lemma_x64_abi_b_pro(os, n, e);
    let p = xrun(code, e, vrep(0, 14), 14)->0;
    lemma_xsp(e.r[4]);
    lemma_xpro(e, 0);
    assert(os.len() > 1 ==> !(os[1] is Br)) by {
        if os.len() > 1 && os[1] is Br {
            assert(nsets(os[0]) || os[0] is Br);
        }
    }
    lemma_x64_run_b(os, n1, p, vs, k);
    if let Some(a) = nrun(os, n1, vs, k) {
        let w1 = xvs(os, n1, vs, k);
        let w = vrep(0, 14) + w1;
        lemma_xrun_split(code, e, w, 14, w1.len() as nat);
        lemma_xrun_prefix(code, e, w, vrep(0, 14), 14);
        assert(w.subrange(14, w.len() as int) =~= w1);
        assert((14 + w1.len()) as nat == w.len() as nat);
        let b = xrun(code, p, w1, w1.len() as nat)->0;
        lemma_xbt_keeps_frame(e, p, b);
        lemma_xkeeps_frame_b(e.r[4], e.stk, p.stk, b.stk);
        if 0 <= a.pc < len && os[a.pc] is Ret {
            lemma_xbt_len(a.x, b);
            lemma_xbt_at(a.x, b, 0);
            lemma_x64_abi_ret_b(os, a.pc, e, b, w);
        }
    }
}

} // verus!
