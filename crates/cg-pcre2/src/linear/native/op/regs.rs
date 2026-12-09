//! Virtual registers: each profile's register file, and each
//! architecture's map from it to machine registers and spill slots
//! (docs/jit.md section 2.5).
//!
//! An operation's register fields ([`VReg`]) index the neutral machine's
//! register file. A profile uses the first [`nregs`] of them: x0-x13 for
//! the linear JIT (docs/jit.md section 2.3), x0-x17 for the backtracking
//! JIT (section 3.2). Its [`hot`] registers are read on every step and must
//! be machine registers on every architecture; the others ([`cold`]) may
//! live in a spill slot on an architecture with fewer registers, which the
//! backtracking file needs on x86-64 (18 registers, 15 to hold them).
//!
//! An architecture's register map ([`map_ok`]) gives each virtual register
//! of the file its own location ([`Loc`]), and its lowering is proved
//! against the registers through that map ([`regs_rel`]). The neutral
//! meaning reads and writes only the general registers an operation names
//! ([`ntop`]): [`lemma_nstep_agree`], with the profiles' memory
//! [`lemma_nstep_c_agree`] and [`lemma_nstep_b_agree`]. The emitters'
//! operations name only their file's general registers
//! ([`lemma_placed_file`], from the operand tables `check::wf` and
//! `check::wf_bt`), and the linear emitters' write neither x3 nor x4, the
//! slot arrays' bases ([`lemma_placed_bases`], from `check::wf`), which an
//! architecture addressing the arrays through those registers needs.
//!
//! The flags are related only while live ([`agree_l`]): the flags rule
//! (`op::nflags_ok`) lets only a `Br` read them, and only after a writer
//! with `Br`s alone between, so an architecture whose lowerings clobber
//! its flags (x86's `add`, `sub`, `test` write EFLAGS) need keep them
//! equal only from a writer to its `Br`s. [`lemma_nstep_agree_l`] is the
//! neutral meaning's reading of that: from states agreeing on the file,
//! and on the flags if live (as a `Br` needs), an operation leaves them
//! agreeing, on the flags if they were live or it wrote them, which is
//! whenever `op::nlive_after` says they are live.
//!
//! The vector registers are related through a vector map ([`vmap_ok`],
//! [`vregs_rel`]) over the twelve the profiles name ([`vfile`]: v0, v1,
//! v4, v5, v16-v23). An operation's lanes read and write only the vector
//! registers it names ([`vnames`]: [`lemma_nvregs_names`],
//! [`lemma_nvregs_b_names`]), the emitters' operations name only
//! [`vfile`]'s ([`lemma_placed_vfile`], from the operand tables), and the
//! profiles' meanings read only those ([`lemma_nstep_c_agree_l`],
//! [`lemma_nstep_b_agree_l`]: states that agree on the file, on the flags
//! while live and on the vector registers of a set holding those the
//! operation names, step to states that agree so). Through a map,
//! [`lemma_nstep_c_vmap`] and [`lemma_nstep_b_vmap`]: a machine whose
//! vector registers hold the neutral ones through the map steps as the
//! neutral meaning on the registers read back through it ([`vpull`]), and
//! writing the operation's vector registers through the map ([`vpush`])
//! keeps the relation; that is the statement an architecture's lowering of
//! a vector operation is proved against. Memory stays identical: the
//! profiles' memory is the subject, the tables and the slot or block and
//! frame arrays at the addresses the registers give, which an architecture
//! keeps where the neutral meaning reads them.
//!
//! aarch64's maps are the identity, with no spill slot ([`lemma_a64_map`],
//! [`lemma_a64_vmap`]), and [`lemma_a64_step_map`] and
//! [`lemma_a64_steps_map`] prove its lowering through the register map.
//! The identity's instances of the general lemmas are the equalities the
//! transport uses: [`lemma_nstep_agree`], [`lemma_nstep_c_agree`] and
//! [`lemma_nstep_b_agree`] (the flags live, every vector register in the
//! set). The JIT's theorems over the operations (`op::lin`, `op::bt`) are
//! about the whole register file, which the identity keeps. Beyond that,
//! only x86-64's lowering consumes [`regs_rel`] (`x64::x64_regs`),
//! [`vregs_rel`] (`x64::xvec_rel`) and [`spills`] (`x64::lemma_x64_map`). An
//! architecture that spills would relate the file only, and would widen
//! JS1's accesses by its spill slots, which JS1 does not yet state.
//!
//! Nothing here is trusted or executable.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::btsim::{BMem, Bm};
#[cfg(verus_keep_ghost)]
use super::super::check::{Insn, Mach, run, step, wf, wf_bt, within};
#[cfg(verus_keep_ghost)]
use super::super::sim::{Cm, Mem};
#[cfg(verus_keep_ghost)]
use super::bt::{nloaded_b, nstep_b, nvec_b, nvregs_b};
#[cfg(verus_keep_ghost)]
use super::lin::{nis_vec, nloaded, nstep_c, nvregs};
#[cfg(verus_keep_ghost)]
use super::{
    Op, a64, a64_at, a64_placed, a64s, alen, lemma_a64_ats, lemma_a64_step, lemma_a64_steps,
    lemma_nstep_len, lemma_placed_word, multi, nlive_after, nnext_pc, nsets, nstep, nstep_bt, vrep,
};

verus! {

/// A profile's register file.
// Ghost: only proofs construct it.
#[allow(dead_code)]
pub(crate) ghost enum File {
    /// The linear JIT's (one-pass, dense and find code).
    Lin,
    /// The backtracking JIT's.
    Bt,
}

/// The virtual registers profile `f` uses: x0-x13 linear, x0-x17
/// backtracking.
pub(crate) open spec fn nregs(f: File) -> int {
    match f {
        File::Lin => 14,
        File::Bt => 18,
    }
}

/// The registers of `f` that every architecture keeps in machine
/// registers. Linear: the subject, length and position, the two slot
/// arrays, the class and word tables, the class and the scratch
/// registers; the last match's end, "this step recorded" and a find
/// program's try start and tries left may spill. Backtracking: the window,
/// length and position, the block, the class map, the frame top, the unit
/// and the scratch registers, a repeat's count and the frame being pushed
/// or popped; the frame region's base and limit, the match calls and heap
/// bytes left, a frame's aux word, a repeat's start and x12 (the whole length, BT-send) may
/// spill.
pub(crate) open spec fn hot(f: File, v: int) -> bool {
    match f {
        File::Lin => v == 0 || v == 1 || v == 2 || v == 3 || v == 4 || v == 5 || v == 7 || v == 9 || v == 10 || v
            == 11,
        File::Bt => v == 0 || v == 1 || v == 2 || v == 3 || v == 5 || v == 6 || v == 9 || v == 10 || v == 11 || v
            == 15 || v == 16,
    }
}

/// The registers of `f` an architecture may keep in a spill slot.
pub(crate) open spec fn cold(f: File, v: int) -> bool {
    0 <= v < nregs(f) && !hot(f, v)
}

/// Where an architecture keeps a virtual register: machine register `p`,
/// or spill slot `k`.
// Ghost: only proofs construct it.
#[allow(dead_code)]
pub(crate) ghost enum Loc {
    Reg(int),
    Spill(int),
}

/// `map` is a register map for `f` on a machine of `nphys` registers:
/// each virtual register of `f` has a location of its own, a machine
/// register below `nphys` or a spill slot, and a [`hot`] one a machine
/// register.
pub(crate) open spec fn map_ok(map: spec_fn(int) -> Loc, f: File, nphys: int) -> bool {
    &&& forall|v: int|
        0 <= v < nregs(f) ==> match #[trigger] map(v) {
            Loc::Reg(p) => 0 <= p < nphys,
            Loc::Spill(k) => 0 <= k && !hot(f, v),
        }
    &&& forall|a: int, b: int| 0 <= a < nregs(f) && 0 <= b < nregs(f) && a != b ==> #[trigger] map(a) != #[trigger] map(b)
}

/// Spill slot `k` holds one of `f`'s registers under `map`.
pub(crate) open spec fn spills(map: spec_fn(int) -> Loc, f: File, k: int) -> bool {
    exists|v: int| 0 <= v < nregs(f) && #[trigger] map(v) == Loc::Spill(k)
}

/// The machine registers `rx` and spill slots `sp` hold the neutral
/// registers `nx` through `map`: each virtual register of `f` is where
/// `map` keeps it.
pub(crate) open spec fn regs_rel(map: spec_fn(int) -> Loc, f: File, nx: Seq<int>, rx: Seq<int>, sp: Seq<int>) -> bool {
    forall|v: int|
        0 <= v < nregs(f) ==> v < nx.len() && match #[trigger] map(v) {
            Loc::Reg(p) => 0 <= p < rx.len() && rx[p] == nx[v],
            Loc::Spill(k) => 0 <= k < sp.len() && sp[k] == nx[v],
        }
}

/// aarch64's register map: virtual register `v` is machine register `v`.
pub(crate) open spec fn a64_map() -> spec_fn(int) -> Loc {
    |v: int| Loc::Reg(v)
}

/// aarch64's map is a register map for either file on its 32 registers,
/// the identity, with no spill slot.
pub(crate) proof fn lemma_a64_map(f: File)
    ensures
        map_ok(a64_map(), f, 32),
        forall|v: int| #[trigger] a64_map()(v) == Loc::Reg(v),
        forall|k: int| !spills(a64_map(), f, k),
{
    assert forall|k: int| !spills(a64_map(), f, k) by {}
}

// ---------------------------------------------------------------------
// The registers an operation names, and the neutral meaning's reading of
// only those.

/// The larger of `a` and `b`.
pub(crate) open spec fn mx(a: int, b: int) -> int {
    if a < b {
        b
    } else {
        a
    }
}

/// One more than the highest register `o` reads or writes, its fields and
/// the fixed registers its doc names (a memory operation's base among
/// them); 0 for an operation that names none.
pub(crate) open spec fn ntop(o: Op) -> int {
    match o {
        Op::Entry => 0,
        Op::Ret => 0,
        Op::Jump { .. } => 0,
        Op::Br { .. } => 0,
        Op::BrPos { .. } => 3,
        Op::BrW { r, .. } => r as int + 1,
        Op::BrX { r, .. } => r as int + 1,
        Op::CmpPosLen => 3,
        Op::CmpWImm { n, .. } => n as int + 1,
        Op::CmpTemps => 12,
        Op::CmpReg { n, m } => mx(n as int, m as int) + 1,
        Op::LoadUnit { t, m } => mx(t as int, m as int) + 1,
        Op::LoadTable { t, b } => mx(t as int, b as int) + 1,
        Op::IncPos => 3,
        Op::PrevPos { t } => mx(t as int, 2) + 1,
        Op::SetW { t, .. } => t as int + 1,
        Op::Answer => 7,
        Op::MarkEnd => 7,
        Op::StorePos { b, .. } => mx(b as int, 2) + 1,
        Op::LoadPath { t, .. } => mx(t as int, 4) + 1,
        Op::StoreOut { t, .. } => mx(t as int, 3) + 1,
        Op::StorePath { t, .. } => mx(t as int, 4) + 1,
        Op::UnitsLeft => 11,
        Op::CmpLeft16 => 11,
        Op::VLoad => 3,
        Op::VConst { .. } => 8,
        Op::VConstPair { .. } => 6,
        Op::VSub { .. } => 0,
        Op::VAtLeast { .. } => 0,
        Op::VAbove { .. } => 0,
        Op::VOr => 0,
        Op::VAnd => 0,
        Op::VMax => 0,
        Op::VMaxToW => 11,
        Op::VNarrow => 0,
        Op::VMaskToX => 11,
        Op::RevBits => 11,
        Op::LeadZeros => 11,
        Op::AddPos16 => 3,
        Op::AddPosQuarter => 11,
        Op::CmpEndNone => 7,
        Op::MarkTry => 13,
        Op::BackToTry => 13,
        Op::SetTries { .. } => 14,
        Op::DecTries => 14,
        Op::LoadBlk { t, .. } => mx(t as int, 3) + 1,
        Op::StoreBlk { t, .. } => mx(t as int, 3) + 1,
        Op::StoreFrame { t, .. } => mx(t as int, 6) + 1,
        Op::LoadFrame { t, .. } => mx(t as int, 16) + 1,
        Op::AddImm { d, n, .. } => mx(d as int, n as int) + 1,
        Op::SubImm { d, n, .. } => mx(d as int, n as int) + 1,
        Op::AddReg { d, n, m } => mx(mx(d as int, n as int), m as int) + 1,
        Op::Mov { d, s } => mx(d as int, s as int) + 1,
        Op::ChargeHeap { .. } => 14,
        Op::ChargeCalls { .. } => 9,
        Op::VRange { .. } => 0,
        Op::VMaskNarrow => 11,
        Op::VFirst => 11,
        Op::FrameAlign => 17,
    }
}

/// `o` names only registers of `f`'s file.
pub(crate) open spec fn in_file(o: Op, f: File) -> bool {
    ntop(o) <= nregs(f)
}

/// Every operation of `os` names only registers of `f`'s file.
pub(crate) open spec fn file_code(os: Seq<Op>, f: File) -> bool {
    forall|q: int| 0 <= q < os.len() ==> in_file(#[trigger] os[q], f)
}

/// `n` and `m` agree on `f`'s registers, with the same flags and pc.
pub(crate) open spec fn agree(f: File, n: Mach, m: Mach) -> bool {
    &&& n.pc == m.pc && n.fa == m.fa && n.fb == m.fb
    &&& n.x.len() == m.x.len() && nregs(f) <= n.x.len()
    &&& forall|v: int| 0 <= v < nregs(f) ==> #[trigger] n.x[v] == m.x[v]
}

/// `n` and `m` agree on `f`'s registers and the pc, and on the flags if
/// `live`: [`agree`] with the flags related only while the flags rule
/// lets a `Br` read them (`op::nlive_after`), which is all an
/// architecture whose lowerings clobber its flags (x86's EFLAGS) keeps.
pub(crate) open spec fn agree_l(f: File, live: bool, n: Mach, m: Mach) -> bool {
    &&& n.pc == m.pc
    &&& live ==> n.fa == m.fa && n.fb == m.fb
    &&& n.x.len() == m.x.len() && nregs(f) <= n.x.len()
    &&& forall|v: int| 0 <= v < nregs(f) ==> #[trigger] n.x[v] == m.x[v]
}

/// [`agree`] is [`agree_l`] with the flags live.
pub(crate) proof fn lemma_agree_live(f: File, n: Mach, m: Mach)
    ensures
        agree(f, n, m) == agree_l(f, true, n, m),
{
}

/// [`lemma_nstep_agree_l`] for the backtracking profile's own operations
/// ([`nstep_bt`]).
#[verifier::spinoff_prover]
proof fn lemma_nstep_bt_agree_l(f: File, live: bool, n: Mach, m: Mach, o: Op, v: int)
    requires
        agree_l(f, live, n, m),
        in_file(o, f),
    ensures
        agree_l(f, live || o is CmpReg || o is ChargeHeap || o is ChargeCalls, nstep_bt(n, o, v), nstep_bt(m, o, v)),
{
    reveal(nstep_bt);
    let (a, b) = (nstep_bt(n, o, v), nstep_bt(m, o, v));
    assert forall|r: int| 0 <= r < nregs(f) implies #[trigger] a.x[r] == b.x[r] by {
        assert(n.x[r] == m.x[r]);
    }
}

/// The neutral meaning reads only the registers `o` names, and the flags
/// only in a `Br`: from two states that agree on `f`'s registers, and on
/// the flags if `live` (as they must be for a `Br`), `o` stops in both or
/// in neither, and leaves them agreeing, on the flags if they were live or
/// `o` wrote them. That covers every operation the flags rule says the
/// flags are live after (`op::nlive_after`).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_nstep_agree_l(f: File, live: bool, n: Mach, m: Mach, o: Op, v: int)
    requires
        agree_l(f, live, n, m),
        in_file(o, f),
        o is Br ==> live,
    ensures
        nstep(n, o, v) is Some == nstep(m, o, v) is Some,
        nstep(n, o, v) matches Some(a) ==> agree_l(f, live || nsets(o), a, nstep(m, o, v)->0),
        nlive_after(live, o) ==> live || nsets(o),
{
    assert(nnext_pc(n, o) == nnext_pc(m, o));
    lemma_nstep_bt_agree_l(f, live, n, m, o, v);
    if let Some(a) = nstep(n, o, v) {
        let b = nstep(m, o, v)->0;
        assert forall|r: int| 0 <= r < nregs(f) implies #[trigger] a.x[r] == b.x[r] by {
            assert(n.x[r] == m.x[r]);
        }
    }
}

/// The neutral meaning reads only the registers `o` names: from two
/// states that agree on `f`'s registers (and the flags), `o` stops in both
/// or in neither, and leaves them agreeing. [`lemma_nstep_agree_l`] with
/// the flags live.
pub(crate) proof fn lemma_nstep_agree(f: File, n: Mach, m: Mach, o: Op, v: int)
    requires
        agree(f, n, m),
        in_file(o, f),
    ensures
        nstep(n, o, v) is Some == nstep(m, o, v) is Some,
        nstep(n, o, v) matches Some(a) ==> agree(f, a, nstep(m, o, v)->0),
{
    lemma_agree_live(f, n, m);
    lemma_nstep_agree_l(f, true, n, m, o, v);
    if let Some(a) = nstep(n, o, v) {
        lemma_agree_live(f, a, nstep(m, o, v)->0);
    }
}

// ---------------------------------------------------------------------
// aarch64's lowering through its map.

/// aarch64's relation of a neutral state `n` to a machine state `m`: `m`'s
/// registers hold `f`'s through [`a64_map`] (no spill slot), with the same
/// flags and pc, both register files the machine's 32.
pub(crate) open spec fn a64_rel(f: File, n: Mach, m: Mach) -> bool {
    &&& regs_rel(a64_map(), f, n.x, m.x, Seq::empty())
    &&& n.pc == m.pc && n.fa == m.fa && n.fb == m.fb
    &&& n.x.len() == 32 && m.x.len() == 32
}

/// Through the identity, [`a64_rel`] is [`agree`] on states of 32
/// registers, and every such state is related to itself: the transport's
/// run equalities (`op::lemma_a64_run`) are the relation's instances.
pub(crate) proof fn lemma_a64_rel(f: File, n: Mach, m: Mach)
    ensures
        a64_rel(f, n, m) == (agree(f, n, m) && n.x.len() == 32),
        m.x.len() == 32 ==> a64_rel(f, m, m),
{
    lemma_a64_map(f);
    if agree(f, n, m) && n.x.len() == 32 {
        assert forall|v: int| 0 <= v < nregs(f) implies v < n.x.len() && match #[trigger] a64_map()(v) {
            Loc::Reg(p) => 0 <= p < m.x.len() && m.x[p] == n.x[v],
            Loc::Spill(k) => 0 <= k < Seq::<int>::empty().len() && Seq::<int>::empty()[k] == n.x[v],
        } by {
            assert(a64_map()(v) == Loc::Reg(v));
        }
    }
    if a64_rel(f, n, m) {
        assert forall|v: int| 0 <= v < nregs(f) implies #[trigger] n.x[v] == m.x[v] by {
            assert(a64_map()(v) == Loc::Reg(v));
        }
    }
    if m.x.len() == 32 {
        assert forall|v: int| 0 <= v < nregs(f) implies v < m.x.len() && match #[trigger] a64_map()(v) {
            Loc::Reg(p) => 0 <= p < m.x.len() && m.x[p] == m.x[v],
            Loc::Spill(k) => 0 <= k < Seq::<int>::empty().len() && Seq::<int>::empty()[k] == m.x[v],
        } by {
            assert(a64_map()(v) == Loc::Reg(v));
        }
    }
}

/// The aarch64 lowering of an operation of one word refines its meaning
/// through aarch64's map: from related states, `a64(o)` (S-jit-2's
/// `check::step`) and `o` stop together or step to related states.
pub(crate) proof fn lemma_a64_step_map(f: File, n: Mach, m: Mach, o: Op, v: int)
    requires
        !multi(o),
        in_file(o, f),
        a64_rel(f, n, m),
    ensures
        step(m, a64(o), v) is Some == nstep(n, o, v) is Some,
        nstep(n, o, v) matches Some(a) ==> a64_rel(f, a, step(m, a64(o), v)->0),
{
    lemma_a64_rel(f, n, m);
    lemma_a64_step(m, o, v);
    lemma_nstep_agree(f, n, m, o, v);
    lemma_nstep_len(n, o, v);
    lemma_nstep_len(m, o, v);
    if let Some(a) = nstep(n, o, v) {
        lemma_a64_rel(f, a, step(m, a64(o), v)->0);
    }
}

/// The aarch64 words of a vector operation of more than one word refine
/// its meaning through aarch64's map: from related states, run in turn
/// from the first word, each reading `v`, they reach a state related to
/// `o`'s at the word past them.
pub(crate) proof fn lemma_a64_steps_map(f: File, is: Seq<Insn>, n: Mach, m: Mach, o: Op, v: int)
    requires
        multi(o),
        in_file(o, f),
        a64_rel(f, n, m),
        0 <= m.pc,
        m.pc + alen(o) <= is.len(),
        forall|i: int| 0 <= i < alen(o) ==> is[m.pc + i] == #[trigger] a64s(o)[i],
    ensures
        nstep(n, o, v) is Some,
        run(is, m, vrep(v, alen(o)), alen(o) as nat) matches Some(b) && a64_rel(
            f,
            Mach { pc: n.pc + alen(o), ..nstep(n, o, v)->0 },
            b,
        ),
{
    lemma_a64_rel(f, n, m);
    lemma_a64_steps(is, m, o, v);
    lemma_nstep_agree(f, n, m, o, v);
    lemma_nstep_len(n, o, v);
    lemma_nstep_len(m, o, v);
    let a = Mach { pc: n.pc + alen(o), ..nstep(n, o, v)->0 };
    let b = Mach { pc: m.pc + alen(o), ..nstep(m, o, v)->0 };
    assert(agree(f, a, b));
    lemma_a64_rel(f, a, b);
}

// ---------------------------------------------------------------------
// The profiles' memory reads registers as the operation names them.

/// [`lin::nstep_c`](super::lin::nstep_c) reads only the registers `o`
/// names, the flags only while live, and only the vector registers `s`
/// holds, when `s` holds those `o` names: from two states that agree on
/// `f`'s registers, on the flags if `live`, and on `s`'s vector registers,
/// and are alike elsewhere, `o` stops in both or in neither, and leaves
/// them so, each vector register `o` does not name as it was.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_nstep_c_agree_l(
    f: File,
    live: bool,
    s: spec_fn(int) -> bool,
    c: Cm,
    d: Cm,
    o: Op,
    mem: Mem,
)
    requires
        agree_l(f, live, c.m, d.m),
        vagree(s, c.v, d.v),
        d == (Cm { m: d.m, v: d.v, ..c }),
        in_file(o, f),
        o is Br ==> live,
        forall|r: int| #[trigger] vnames(o).contains(r) ==> s(r),
    ensures
        nstep_c(c, o, mem) is Some == nstep_c(d, o, mem) is Some,
        nstep_c(c, o, mem) matches Some(a) ==> nstep_c(d, o, mem) matches Some(b) && agree_l(
            f,
            live || nsets(o),
            a.m,
            b.m,
        ) && vagree(s, a.v, b.v) && b == (Cm { m: b.m, v: b.v, ..a }) && forall|r: int|
            !vnames(o).contains(r) ==> #[trigger] (a.v)(r) == (c.v)(r) && (b.v)(r) == (d.v)(r),
{
    reveal(nstep_c);
    lemma_vnames_at(o, c.v, d.v);
    lemma_vnames_keep(o, c, mem);
    lemma_vnames_keep(o, d, mem);
    assert(nloaded(c, o, mem) == nloaded(d, o, mem));
    lemma_nstep_agree_l(f, live, c.m, d.m, o, nloaded(c, o, mem));
    if nis_vec(o) {
        lemma_nvregs_on(f, s, c, d, o, mem);
    }
}

/// [`lin::nvregs`](super::lin::nvregs) of two states agreeing on the
/// registers `o` names agrees on `s`'s vector registers.
#[verifier::spinoff_prover]
proof fn lemma_nvregs_on(f: File, s: spec_fn(int) -> bool, c: Cm, d: Cm, o: Op, mem: Mem)
    requires
        forall|v: int| 0 <= v < nregs(f) ==> #[trigger] c.m.x[v] == d.m.x[v],
        nregs(f) <= c.m.x.len(),
        vagree(s, c.v, d.v),
        in_file(o, f),
        forall|r: int| #[trigger] vnames(o).contains(r) ==> s(r),
    ensures
        vagree(s, nvregs(c, o, mem), nvregs(d, o, mem)),
{
    reveal(nvregs);
    lemma_vnames_at(o, c.v, d.v);
    lemma_vnames_keep(o, c, mem);
    lemma_vnames_keep(o, d, mem);
    assert forall|r: int| s(r) implies #[trigger] nvregs(c, o, mem)(r) == nvregs(d, o, mem)(r) by {
        if !vnames(o).contains(r) {
            assert((c.v)(r) == (d.v)(r));
        }
    }
}

/// An operation leaves the vector registers it does not name as they
/// were ([`lemma_nvregs_names`]'s third clause, for one state).
proof fn lemma_vnames_keep(o: Op, c: Cm, mem: Mem)
    ensures
        forall|r: int| !vnames(o).contains(r) ==> #[trigger] nvregs(c, o, mem)(r) == (c.v)(r),
{
    lemma_nvregs_names(c, c, o, mem);
}

/// [`lin::nstep_c`](super::lin::nstep_c) reads only the registers `o`
/// names: from two states that agree on `f`'s registers and are alike
/// elsewhere, `o` stops in both or in neither, and leaves them so.
/// [`lemma_nstep_c_agree_l`] with the flags live and every vector
/// register in `s`: the identity map's instance.
pub(crate) proof fn lemma_nstep_c_agree(f: File, c: Cm, d: Cm, o: Op, mem: Mem)
    requires
        agree(f, c.m, d.m),
        d == (Cm { m: d.m, ..c }),
        in_file(o, f),
    ensures
        nstep_c(c, o, mem) is Some == nstep_c(d, o, mem) is Some,
        nstep_c(c, o, mem) matches Some(a) ==> nstep_c(d, o, mem) matches Some(b) && agree(f, a.m, b.m) && b == (Cm {
            m: b.m,
            ..a
        }),
{
    let s = |r: int| true;
    lemma_agree_live(f, c.m, d.m);
    lemma_nstep_c_agree_l(f, true, s, c, d, o, mem);
    if let Some(a) = nstep_c(c, o, mem) {
        let b = nstep_c(d, o, mem)->0;
        lemma_agree_live(f, a.m, b.m);
        assert(a.v =~= b.v) by {
            assert forall|r: int| #[trigger] (a.v)(r) == (b.v)(r) by {
                assert(s(r));
            }
        }
    }
}

/// [`bt::nstep_b`](super::bt::nstep_b) reads only the registers `o` names,
/// the flags only while live, and only the vector registers `s` holds,
/// when `s` holds those `o` names, as [`lemma_nstep_c_agree_l`].
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_nstep_b_agree_l(
    f: File,
    live: bool,
    s: spec_fn(int) -> bool,
    c: Bm,
    d: Bm,
    o: Op,
    mem: BMem,
)
    requires
        agree_l(f, live, c.m, d.m),
        vagree(s, c.v, d.v),
        d == (Bm { m: d.m, v: d.v, ..c }),
        in_file(o, f),
        o is Br ==> live,
        forall|r: int| #[trigger] vnames(o).contains(r) ==> s(r),
    ensures
        nstep_b(c, o, mem) is Some == nstep_b(d, o, mem) is Some,
        nstep_b(c, o, mem) matches Some(a) ==> nstep_b(d, o, mem) matches Some(b) && agree_l(
            f,
            live || nsets(o),
            a.m,
            b.m,
        ) && vagree(s, a.v, b.v) && b == (Bm { m: b.m, v: b.v, ..a }) && forall|r: int|
            !vnames(o).contains(r) ==> #[trigger] (a.v)(r) == (c.v)(r) && (b.v)(r) == (d.v)(r),
{
    reveal(nstep_b);
    lemma_vnames_at(o, c.v, d.v);
    lemma_vnames_keep_b(o, c, mem);
    lemma_vnames_keep_b(o, d, mem);
    assert(nloaded_b(c, o, mem) == nloaded_b(d, o, mem));
    lemma_nstep_agree_l(f, live, c.m, d.m, o, nloaded_b(c, o, mem));
    if nvec_b(o) {
        lemma_nvregs_b_on(f, s, c, d, o, mem);
    }
}

/// [`bt::nvregs_b`](super::bt::nvregs_b) of two states agreeing on the
/// registers `o` names agrees on `s`'s vector registers.
#[verifier::spinoff_prover]
proof fn lemma_nvregs_b_on(f: File, s: spec_fn(int) -> bool, c: Bm, d: Bm, o: Op, mem: BMem)
    requires
        forall|v: int| 0 <= v < nregs(f) ==> #[trigger] c.m.x[v] == d.m.x[v],
        nregs(f) <= c.m.x.len(),
        vagree(s, c.v, d.v),
        in_file(o, f),
        forall|r: int| #[trigger] vnames(o).contains(r) ==> s(r),
    ensures
        vagree(s, nvregs_b(c, o, mem), nvregs_b(d, o, mem)),
{
    lemma_vnames_at(o, c.v, d.v);
    lemma_vnames_keep_b(o, c, mem);
    lemma_vnames_keep_b(o, d, mem);
    assert forall|r: int| s(r) implies #[trigger] nvregs_b(c, o, mem)(r) == nvregs_b(d, o, mem)(r) by {
        if !vnames(o).contains(r) {
            assert((c.v)(r) == (d.v)(r));
        }
    }
}

/// [`lemma_vnames_keep`] for the backtracking profile.
proof fn lemma_vnames_keep_b(o: Op, c: Bm, mem: BMem)
    ensures
        forall|r: int| !vnames(o).contains(r) ==> #[trigger] nvregs_b(c, o, mem)(r) == (c.v)(r),
{
    lemma_nvregs_b_names(c, c, o, mem);
}

/// [`bt::nstep_b`](super::bt::nstep_b) reads only the registers `o` names:
/// from two states that agree on `f`'s registers and are alike elsewhere,
/// `o` stops in both or in neither, and leaves them so.
/// [`lemma_nstep_b_agree_l`]'s identity instance.
pub(crate) proof fn lemma_nstep_b_agree(f: File, c: Bm, d: Bm, o: Op, mem: BMem)
    requires
        agree(f, c.m, d.m),
        d == (Bm { m: d.m, ..c }),
        in_file(o, f),
    ensures
        nstep_b(c, o, mem) is Some == nstep_b(d, o, mem) is Some,
        nstep_b(c, o, mem) matches Some(a) ==> nstep_b(d, o, mem) matches Some(b) && agree(f, a.m, b.m) && b == (Bm {
            m: b.m,
            ..a
        }),
{
    let s = |r: int| true;
    lemma_agree_live(f, c.m, d.m);
    lemma_nstep_b_agree_l(f, true, s, c, d, o, mem);
    if let Some(a) = nstep_b(c, o, mem) {
        let b = nstep_b(d, o, mem)->0;
        lemma_agree_live(f, a.m, b.m);
        assert(a.v =~= b.v) by {
            assert forall|r: int| #[trigger] (a.v)(r) == (b.v)(r) by {
                assert(s(r));
            }
        }
    }
}

// ---------------------------------------------------------------------
// The vector registers through a vector map.

/// `v` and `w` agree on the vector registers `s` holds.
pub(crate) open spec fn vagree(s: spec_fn(int) -> bool, v: spec_fn(int) -> Seq<u8>, w: spec_fn(int) -> Seq<u8>) -> bool {
    forall|r: int| #[trigger] s(r) ==> v(r) == w(r)
}

/// The vector registers the profiles' operations name: v0, v1, v4, v5
/// and v16-v23, the vector operands of `check::wf` and `check::wf_bt`.
/// Twelve, so x86-64's sixteen xmm registers hold them with none spilled.
pub(crate) open spec fn vfile(r: int) -> bool {
    r == 0 || r == 1 || r == 4 || r == 5 || 16 <= r <= 23
}

/// `o` names only [`vfile`]'s vector registers.
pub(crate) open spec fn vin_file(o: Op) -> bool {
    forall|r: int| #[trigger] vnames(o).contains(r) ==> vfile(r)
}

/// Every operation of `os` names only [`vfile`]'s vector registers.
pub(crate) open spec fn vfile_code(os: Seq<Op>) -> bool {
    forall|q: int| 0 <= q < os.len() ==> vin_file(#[trigger] os[q])
}

/// `vm` is a vector register map on a machine of `nv` vector registers:
/// each register of [`vfile`] has a machine vector register of its own.
pub(crate) open spec fn vmap_ok(vm: spec_fn(int) -> int, nv: int) -> bool {
    &&& forall|r: int| #[trigger] vfile(r) ==> 0 <= vm(r) < nv
    &&& forall|a: int, b: int| vfile(a) && vfile(b) && a != b ==> #[trigger] vm(a) != #[trigger] vm(b)
}

/// The machine's vector registers `w` hold the neutral ones `v` through
/// `vm`: each register of [`vfile`] is where `vm` keeps it.
pub(crate) open spec fn vregs_rel(vm: spec_fn(int) -> int, v: spec_fn(int) -> Seq<u8>, w: spec_fn(int) -> Seq<u8>) -> bool {
    forall|r: int| #[trigger] vfile(r) ==> w(vm(r)) == v(r)
}

/// The machine's vector registers `w` read back through `vm`: the neutral
/// vector registers a machine state holds.
pub(crate) open spec fn vpull(vm: spec_fn(int) -> int, w: spec_fn(int) -> Seq<u8>) -> spec_fn(int) -> Seq<u8> {
    |r: int| w(vm(r))
}

/// The machine's vector registers `w` with the neutral registers in `rs`
/// written through `vm`, each with its value in `a`; every other machine
/// vector register as in `w`.
pub(crate) open spec fn vpush(
    vm: spec_fn(int) -> int,
    w: spec_fn(int) -> Seq<u8>,
    a: spec_fn(int) -> Seq<u8>,
    rs: Set<int>,
) -> spec_fn(int) -> Seq<u8> {
    |p: int|
        if exists|r: int| #[trigger] rs.contains(r) && vm(r) == p {
            a(choose|r: int| #[trigger] rs.contains(r) && vm(r) == p)
        } else {
            w(p)
        }
}

/// [`vregs_rel`] is agreement with the registers read back through the
/// map, on [`vfile`].
pub(crate) proof fn lemma_vpull(vm: spec_fn(int) -> int, v: spec_fn(int) -> Seq<u8>, w: spec_fn(int) -> Seq<u8>)
    ensures
        vregs_rel(vm, v, w) == vagree(|r: int| vfile(r), v, vpull(vm, w)),
{
    let s = |r: int| vfile(r);
    if vregs_rel(vm, v, w) {
        assert forall|r: int| #[trigger] s(r) implies v(r) == vpull(vm, w)(r) by {
            assert(vfile(r));
        }
    }
    if vagree(s, v, vpull(vm, w)) {
        assert forall|r: int| #[trigger] vfile(r) implies w(vm(r)) == v(r) by {
            assert(s(r));
        }
    }
}

/// Writing an operation's vector registers through a map keeps the
/// relation: when `w` holds `v` through `vm`, and `a` is `v` but for the
/// registers in `rs` (all of [`vfile`]), the machine registers with those
/// written ([`vpush`]) hold `a`; every machine register `vm` does not put
/// a register of `rs` in is as it was.
pub(crate) proof fn lemma_vpush(
    vm: spec_fn(int) -> int,
    nv: int,
    v: spec_fn(int) -> Seq<u8>,
    a: spec_fn(int) -> Seq<u8>,
    w: spec_fn(int) -> Seq<u8>,
    rs: Set<int>,
)
    requires
        vmap_ok(vm, nv),
        vregs_rel(vm, v, w),
        forall|r: int| #[trigger] rs.contains(r) ==> vfile(r),
        forall|r: int| vfile(r) && !rs.contains(r) ==> #[trigger] a(r) == v(r),
    ensures
        vregs_rel(vm, a, vpush(vm, w, a, rs)),
        forall|p: int|
            !(exists|r: int| #[trigger] rs.contains(r) && vm(r) == p) ==> #[trigger] vpush(vm, w, a, rs)(p) == w(p),
{
    let u = vpush(vm, w, a, rs);
    assert forall|r: int| #[trigger] vfile(r) implies u(vm(r)) == a(r) by {
        let p = vm(r);
        if rs.contains(r) {
            assert(exists|t: int| #[trigger] rs.contains(t) && vm(t) == p);
            let t = choose|t: int| #[trigger] rs.contains(t) && vm(t) == p;
            assert(vfile(t));
            assert(t == r);
        } else {
            if exists|t: int| #[trigger] rs.contains(t) && vm(t) == p {
                let t = choose|t: int| #[trigger] rs.contains(t) && vm(t) == p;
                assert(vfile(t) && t != r);
            }
            assert(w(vm(r)) == v(r));
        }
    }
}

/// The neutral meaning through a vector map, for the linear profile: a
/// machine whose vector registers `w` hold `c`'s through `vm`, and whose
/// state otherwise is `c`'s, reaches what `c` does when the registers it
/// reads back through the map ([`vpull`]) step; writing `o`'s vector
/// registers' results through the map ([`vpush`]) keeps the relation.
/// This is what an architecture's lowering of a vector operation is
/// proved against: its vector registers after the lowering are the
/// [`vpush`] of the neutral result.
pub(crate) proof fn lemma_nstep_c_vmap(vm: spec_fn(int) -> int, nv: int, c: Cm, w: spec_fn(int) -> Seq<u8>, o: Op, mem: Mem)
    requires
        vmap_ok(vm, nv),
        vregs_rel(vm, c.v, w),
        vin_file(o),
    ensures
        nstep_c(c, o, mem) is Some == nstep_c(Cm { v: vpull(vm, w), ..c }, o, mem) is Some,
        nstep_c(c, o, mem) matches Some(a) ==> nstep_c(Cm { v: vpull(vm, w), ..c }, o, mem) matches Some(b) && b == (Cm {
            v: b.v,
            ..a
        }) && vregs_rel(vm, a.v, vpush(vm, w, a.v, vnames(o))) && vregs_rel(vm, b.v, vpush(vm, w, a.v, vnames(o))),
{
    let d = Cm { v: vpull(vm, w), ..c };
    lemma_vpull(vm, c.v, w);
    assert forall|r: int| #[trigger] vnames(o).contains(r) implies (c.v)(r) == (d.v)(r) by {
        assert(vfile(r));
    }
    lemma_nvregs_names(c, d, o, mem);
    lemma_vnames_keep(o, d, mem);
    reveal(nstep_c);
    if let Some(a) = nstep_c(c, o, mem) {
        let b = nstep_c(d, o, mem)->0;
        lemma_vpush(vm, nv, c.v, a.v, w, vnames(o));
        assert forall|r: int| #[trigger] vfile(r) implies vpush(vm, w, a.v, vnames(o))(vm(r)) == (b.v)(r) by {
            if !vnames(o).contains(r) {
                assert((d.v)(r) == w(vm(r)));
            }
        }
    }
}

/// [`lemma_nstep_c_vmap`] for the backtracking profile.
pub(crate) proof fn lemma_nstep_b_vmap(vm: spec_fn(int) -> int, nv: int, c: Bm, w: spec_fn(int) -> Seq<u8>, o: Op, mem: BMem)
    requires
        vmap_ok(vm, nv),
        vregs_rel(vm, c.v, w),
        vin_file(o),
    ensures
        nstep_b(c, o, mem) is Some == nstep_b(Bm { v: vpull(vm, w), ..c }, o, mem) is Some,
        nstep_b(c, o, mem) matches Some(a) ==> nstep_b(Bm { v: vpull(vm, w), ..c }, o, mem) matches Some(b) && b == (Bm {
            v: b.v,
            ..a
        }) && vregs_rel(vm, a.v, vpush(vm, w, a.v, vnames(o))) && vregs_rel(vm, b.v, vpush(vm, w, a.v, vnames(o))),
{
    let d = Bm { v: vpull(vm, w), ..c };
    lemma_vpull(vm, c.v, w);
    assert forall|r: int| #[trigger] vnames(o).contains(r) implies (c.v)(r) == (d.v)(r) by {
        assert(vfile(r));
    }
    lemma_nvregs_b_names(c, d, o, mem);
    lemma_vnames_keep_b(o, d, mem);
    reveal(nstep_b);
    if let Some(a) = nstep_b(c, o, mem) {
        let b = nstep_b(d, o, mem)->0;
        lemma_vpush(vm, nv, c.v, a.v, w, vnames(o));
        assert forall|r: int| #[trigger] vfile(r) implies vpush(vm, w, a.v, vnames(o))(vm(r)) == (b.v)(r) by {
            if !vnames(o).contains(r) {
                assert((d.v)(r) == w(vm(r)));
            }
        }
    }
}

/// aarch64's vector map: neutral vector register `r` is machine vector
/// register `r`.
pub(crate) open spec fn a64_vmap() -> spec_fn(int) -> int {
    |r: int| r
}

/// aarch64's vector map is a vector map on its 32 vector registers, the
/// identity: every vector file is related to itself through it, and the
/// registers read back through it are the machine's own.
pub(crate) proof fn lemma_a64_vmap(w: spec_fn(int) -> Seq<u8>)
    ensures
        vmap_ok(a64_vmap(), 32),
        vregs_rel(a64_vmap(), w, w),
        vpull(a64_vmap(), w) == w,
{
    assert(vpull(a64_vmap(), w) =~= w);
}

// ---------------------------------------------------------------------
// The vector operations read and write only the vector registers they
// name.

/// The vector registers `o` names: those its lanes or its loaded value
/// read and those it writes. [`ntop`] bounds only the general registers;
/// a vector register map is stated over these.
pub(crate) open spec fn vnames(o: Op) -> Set<int> {
    match o {
        Op::VLoad => set![0],
        Op::VConst { d, .. } => set![d as int],
        Op::VConstPair { k } => set![16 + 2 * k, 17 + 2 * k],
        Op::VSub { m } => set![0, 1, m as int],
        Op::VAtLeast { i, n } => set![1, i as int, n as int],
        Op::VAbove { i, m } => set![1, i as int, m as int],
        Op::VOr => set![1, 4],
        Op::VAnd => set![1, 4],
        Op::VMax => set![4, 5],
        Op::VMaxToW => set![5],
        Op::VNarrow => set![4, 5],
        Op::VMaskToX => set![5],
        Op::VRange { k, .. } => set![0, 1, 4, ((16 + 2 * k) as u32) as int, ((17 + 2 * k) as u32) as int],
        Op::VMaskNarrow => set![4, 5],
        _ => Set::empty(),
    }
}

/// [`lin::nvregs`](super::lin::nvregs) and [`lin::nloaded`](super::lin::nloaded)
/// read only the vector registers `o` names ([`vnames`]), and `o` leaves
/// every other vector register as it was: from two states alike but for
/// the vector registers, agreeing on those `o` names, `o` loads the same
/// value and writes the same lanes into them.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_nvregs_names(c: Cm, d: Cm, o: Op, mem: Mem)
    requires
        d == (Cm { v: d.v, ..c }),
        forall|r: int| #[trigger] vnames(o).contains(r) ==> (c.v)(r) == (d.v)(r),
    ensures
        nloaded(c, o, mem) == nloaded(d, o, mem),
        forall|r: int| vnames(o).contains(r) ==> #[trigger] nvregs(c, o, mem)(r) == nvregs(d, o, mem)(r),
        forall|r: int| !vnames(o).contains(r) ==> #[trigger] nvregs(c, o, mem)(r) == (c.v)(r),
{
    reveal(nvregs);
    lemma_vnames_at(o, c.v, d.v);
}

/// [`bt::nvregs_b`](super::bt::nvregs_b) and
/// [`bt::nloaded_b`](super::bt::nloaded_b) read only the vector registers
/// `o` names ([`vnames`]), and `o` leaves every other as it was, as
/// [`lemma_nvregs_names`].
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_nvregs_b_names(c: Bm, d: Bm, o: Op, mem: BMem)
    requires
        d == (Bm { v: d.v, ..c }),
        forall|r: int| #[trigger] vnames(o).contains(r) ==> (c.v)(r) == (d.v)(r),
    ensures
        nloaded_b(c, o, mem) == nloaded_b(d, o, mem),
        forall|r: int| vnames(o).contains(r) ==> #[trigger] nvregs_b(c, o, mem)(r) == nvregs_b(d, o, mem)(r),
        forall|r: int| !vnames(o).contains(r) ==> #[trigger] nvregs_b(c, o, mem)(r) == (c.v)(r),
{
    lemma_vnames_at(o, c.v, d.v);
}

/// The registers a vector operation reads, which [`vnames`] holds, agree
/// in `v` and `w` when every named one does.
proof fn lemma_vnames_at(o: Op, v: spec_fn(int) -> Seq<u8>, w: spec_fn(int) -> Seq<u8>)
    requires
        forall|r: int| #[trigger] vnames(o).contains(r) ==> v(r) == w(r),
    ensures
        o is VLoad || o is VSub || o is VRange ==> v(0) == w(0),
        o is VSub || o is VAtLeast || o is VAbove || o is VOr || o is VAnd || o is VRange ==> v(1) == w(1),
        o is VOr || o is VAnd || o is VMax || o is VNarrow || o is VRange || o is VMaskNarrow ==> v(4) == w(4),
        o is VMaxToW || o is VMaskToX ==> v(5) == w(5),
        o matches Op::VSub { m } ==> v(m as int) == w(m as int),
        o matches Op::VAtLeast { n, .. } ==> v(n as int) == w(n as int),
        o matches Op::VAbove { m, .. } ==> v(m as int) == w(m as int),
        o matches Op::VRange { k, .. } ==> v(((16 + 2 * k) as u32) as int) == w(((16 + 2 * k) as u32) as int) && v(
            ((17 + 2 * k) as u32) as int,
        ) == w(((17 + 2 * k) as u32) as int),
{
    match o {
        Op::VLoad => assert(vnames(o).contains(0)),
        Op::VSub { m } => {
            assert(vnames(o).contains(0));
            assert(vnames(o).contains(1));
            assert(vnames(o).contains(m as int));
        },
        Op::VAtLeast { n, .. } => {
            assert(vnames(o).contains(1));
            assert(vnames(o).contains(n as int));
        },
        Op::VAbove { m, .. } => {
            assert(vnames(o).contains(1));
            assert(vnames(o).contains(m as int));
        },
        Op::VRange { k, .. } => {
            assert(vnames(o).contains(0));
            assert(vnames(o).contains(1));
            assert(vnames(o).contains(4));
            assert(vnames(o).contains(((16 + 2 * k) as u32) as int));
            assert(vnames(o).contains(((17 + 2 * k) as u32) as int));
        },
        Op::VMaxToW => assert(vnames(o).contains(5)),
        Op::VMaskToX => assert(vnames(o).contains(5)),
        Op::VOr => {
            assert(vnames(o).contains(1));
            assert(vnames(o).contains(4));
        },
        Op::VAnd => {
            assert(vnames(o).contains(1));
            assert(vnames(o).contains(4));
        },
        _ => {
            if o is VMax || o is VNarrow || o is VMaskNarrow {
                assert(vnames(o).contains(4));
            }
        },
    }
}

// ---------------------------------------------------------------------
// The emitters' operations name only their file's registers.

/// `i` is `o`'s lowering up to its branch field: the same form on the
/// same registers.
pub(crate) open spec fn same_regs(i: Insn, o: Op) -> bool {
    match o {
        Op::Jump { .. } => i is B,
        Op::Br { cond, .. } => i matches Insn::BCond { cond: c, .. } && c == cond,
        Op::BrPos { nz, .. } => i matches Insn::CbX2 { nz: z, .. } && z == nz,
        Op::BrW { r, nz, .. } => i matches Insn::CbW { r: s, nz: z, .. } && s == r && z == nz,
        Op::BrX { r, nz, .. } => i matches Insn::CbX { r: s, nz: z, .. } && s == r && z == nz,
        _ => i == a64(o),
    }
}

/// An operation placed at its word is its lowering up to the branch
/// field.
proof fn lemma_at_same(os: Seq<Op>, q: int)
    requires
        0 <= q < os.len(),
    ensures
        same_regs(a64_at(os, q), os[q]),
{
}

/// An operation whose lowering, up to its branch field, is of
/// `check::wf`'s operands names only the linear file's registers.
#[verifier::spinoff_prover]
proof fn lemma_wf_lin(i: Insn, o: Op)
    requires
        same_regs(i, o),
        wf(i),
    ensures
        in_file(o, File::Lin),
{
    match o {
        Op::BrW { .. } => {},
        Op::CmpWImm { .. } => {},
        Op::LoadUnit { .. } => {},
        Op::LoadTable { .. } => {},
        Op::PrevPos { .. } => {},
        Op::SetW { .. } => {},
        Op::StorePos { .. } => {},
        Op::LoadPath { .. } => {},
        Op::StoreOut { .. } => {},
        Op::StorePath { .. } => {},
        _ => {},
    }
}

/// An operation whose lowering, up to its branch field, is of
/// `check::wf_bt`'s operands names only the backtracking file's
/// registers.
#[verifier::spinoff_prover]
proof fn lemma_wf_bt(i: Insn, o: Op)
    requires
        same_regs(i, o),
        wf_bt(i),
    ensures
        in_file(o, File::Bt),
{
    match o {
        Op::BrW { .. } => {},
        Op::BrX { .. } => {},
        Op::CmpWImm { .. } => {},
        Op::CmpReg { .. } => {},
        Op::LoadUnit { .. } => {},
        Op::LoadTable { .. } => {},
        Op::PrevPos { .. } => {},
        Op::SetW { .. } => {},
        Op::LoadBlk { .. } => {},
        Op::StoreBlk { .. } => {},
        Op::StoreFrame { .. } => {},
        Op::LoadFrame { .. } => {},
        Op::AddImm { .. } => {},
        Op::SubImm { .. } => {},
        Op::AddReg { .. } => {},
        Op::Mov { .. } => {},
        _ => {},
    }
}

/// An operation placed at a well-formed word names only its profile's
/// registers: `check::wf`'s operands are the linear file's, `wf_bt`'s the
/// backtracking file's.
pub(crate) proof fn lemma_wf_file(os: Seq<Op>, q: int)
    requires
        0 <= q < os.len(),
    ensures
        wf(a64_at(os, q)) ==> in_file(os[q], File::Lin),
        wf_bt(a64_at(os, q)) ==> in_file(os[q], File::Bt),
{
    lemma_at_same(os, q);
    if wf(a64_at(os, q)) {
        lemma_wf_lin(a64_at(os, q), os[q]);
    }
    if wf_bt(a64_at(os, q)) {
        lemma_wf_bt(a64_at(os, q), os[q]);
    }
}

/// An operation whose first word is of `check::wf`'s or `check::wf_bt`'s
/// operands names only [`vfile`]'s vector registers: a vector range's
/// constants are those its `sub` names.
#[verifier::spinoff_prover]
proof fn lemma_wf_vfile(i: Insn, o: Op)
    requires
        same_regs(i, o),
        wf(i) || wf_bt(i),
    ensures
        vin_file(o),
{
    match o {
        Op::VRange { k, .. } => {
            let m = ((16 + 2 * k) as u32) as int;
            assert(i == Insn::VSub { m: m as u32 });
            assert(m == 16 || m == 18 || m == 20 || m == 22);
            let k32: u32 = k;
            assert(((17 + 2 * k) as u32) == ((16 + 2 * k) as u32) + 1) by (bit_vector)
                requires
                    ((16 + 2 * k32) as u32) == 16u32 || ((16 + 2 * k32) as u32) == 18u32 || ((16 + 2 * k32) as u32)
                        == 20u32 || ((16 + 2 * k32) as u32) == 22u32,
            ;
        },
        _ => {},
    }
}

/// The operations whose placed code is well formed for `f`'s profile name
/// only [`vfile`]'s vector registers: the vector map an architecture
/// gives [`vfile`] covers every vector register the emitters' operations
/// name.
pub(crate) proof fn lemma_placed_vfile(os: Seq<Op>, is: Seq<Insn>, f: File)
    requires
        is == a64_placed(os),
        f == File::Lin ==> forall|w: int| 0 <= w < is.len() ==> wf(#[trigger] is[w]),
        f == File::Bt ==> forall|w: int| 0 <= w < is.len() ==> wf_bt(#[trigger] is[w]),
    ensures
        vfile_code(os),
{
    assert forall|q: int| 0 <= q < os.len() implies vin_file(#[trigger] os[q]) by {
        lemma_a64_ats(os, q);
        lemma_placed_word(os, q, 0);
        lemma_at_same(os, q);
        if multi(os[q]) {
        } else {
            assert(is[super::pos(os, q)] == a64_at(os, q));
        }
        lemma_wf_vfile(a64_at(os, q), os[q]);
    }
}

/// The operations whose placed code is well formed for `f`'s profile name
/// only `f`'s registers.
pub(crate) proof fn lemma_placed_file(os: Seq<Op>, is: Seq<Insn>, f: File)
    requires
        is == a64_placed(os),
        f == File::Lin ==> forall|w: int| 0 <= w < is.len() ==> wf(#[trigger] is[w]),
        f == File::Bt ==> forall|w: int| 0 <= w < is.len() ==> wf_bt(#[trigger] is[w]),
    ensures
        file_code(os, f),
{
    assert forall|q: int| 0 <= q < os.len() implies in_file(#[trigger] os[q], f) by {
        lemma_a64_ats(os, q);
        lemma_placed_word(os, q, 0);
        lemma_wf_file(os, q);
        if multi(os[q]) {
        } else {
            assert(is[super::pos(os, q)] == a64_at(os, q));
        }
    }
}

// ---------------------------------------------------------------------
// The slot arrays' bases: no operation of the linear code writes x3 or x4.

/// `o` writes neither x3 nor x4, the linear profile's slot arrays' bases
/// (`out` and `path`). aarch64's meaning reads the arrays apart from the
/// registers (`sim::step_c`), so it needs nothing of them; an architecture
/// whose stores and loads address the arrays through the registers holding
/// x3 and x4 needs them kept from the entry.
pub(crate) open spec fn nkeeps_bases(o: Op) -> bool {
    match o {
        Op::LoadUnit { t, .. } => t != 3 && t != 4,
        Op::LoadTable { t, .. } => t != 3 && t != 4,
        Op::PrevPos { t } => t != 3 && t != 4,
        Op::SetW { t, .. } => t != 3 && t != 4,
        Op::LoadPath { t, .. } => t != 3 && t != 4,
        Op::LoadBlk { t, .. } => t != 3 && t != 4,
        Op::LoadFrame { t, .. } => t != 3 && t != 4,
        Op::AddImm { d, .. } => d != 3 && d != 4,
        Op::SubImm { d, .. } => d != 3 && d != 4,
        Op::AddReg { d, .. } => d != 3 && d != 4,
        Op::Mov { d, .. } => d != 3 && d != 4,
        _ => true,
    }
}

/// Every operation of `os` keeps the bases ([`nkeeps_bases`]).
pub(crate) open spec fn bases_code(os: Seq<Op>) -> bool {
    forall|q: int| 0 <= q < os.len() ==> nkeeps_bases(#[trigger] os[q])
}

/// An operation that keeps the bases leaves x3 and x4 as they were.
pub(crate) proof fn lemma_nstep_bases(m: Mach, o: Op, v: int)
    requires
        nkeeps_bases(o),
        5 <= m.x.len(),
    ensures
        nstep(m, o, v) matches Some(a) ==> a.x[3] == m.x[3] && a.x[4] == m.x[4],
{
    reveal(nstep_bt);
}

/// An operation whose lowering, up to its branch field, is of
/// `check::wf`'s operands keeps the bases: the operand table writes no
/// x3 or x4.
#[verifier::spinoff_prover]
proof fn lemma_wf_bases(i: Insn, o: Op)
    requires
        same_regs(i, o),
        wf(i),
    ensures
        nkeeps_bases(o),
{
    match o {
        Op::LoadUnit { .. } => {},
        Op::LoadTable { .. } => {},
        Op::PrevPos { .. } => {},
        Op::SetW { .. } => {},
        Op::LoadPath { .. } => {},
        _ => {},
    }
}

/// The operations whose placed code is well formed for the linear profile
/// keep the bases.
pub(crate) proof fn lemma_placed_bases(os: Seq<Op>, is: Seq<Insn>)
    requires
        is == a64_placed(os),
        forall|w: int| 0 <= w < is.len() ==> wf(#[trigger] is[w]),
    ensures
        bases_code(os),
{
    assert forall|q: int| 0 <= q < os.len() implies nkeeps_bases(#[trigger] os[q]) by {
        lemma_a64_ats(os, q);
        lemma_placed_word(os, q, 0);
        lemma_at_same(os, q);
        if !multi(os[q]) {
            assert(is[super::pos(os, q)] == a64_at(os, q));
        }
        lemma_wf_bases(a64_at(os, q), os[q]);
    }
}

/// A slot `o` names is below `s`, its slot arrays' width
/// (`check::within` of its lowering).
pub(crate) open spec fn nwithin(o: Op, s: int) -> bool {
    match o {
        Op::StorePos { k, .. } => k < s,
        Op::LoadPath { k, .. } => k < s,
        Op::StoreOut { k, .. } => k < s,
        Op::StorePath { k, .. } => k < s,
        _ => true,
    }
}

/// Every operation of `os` names only slots below `s` ([`nwithin`]).
pub(crate) open spec fn within_code(os: Seq<Op>, s: int) -> bool {
    forall|q: int| 0 <= q < os.len() ==> nwithin(#[trigger] os[q], s)
}

/// The operations whose placed words each name only slots below `s`
/// (`check::within`) name only slots below `s`.
pub(crate) proof fn lemma_placed_within(os: Seq<Op>, is: Seq<Insn>, s: u32)
    requires
        is == a64_placed(os),
        forall|w: int| 0 <= w < is.len() ==> within(#[trigger] is[w], s),
    ensures
        within_code(os, s as int),
{
    assert forall|q: int| 0 <= q < os.len() implies nwithin(#[trigger] os[q], s as int) by {
        lemma_a64_ats(os, q);
        lemma_placed_word(os, q, 0);
        lemma_at_same(os, q);
        if !multi(os[q]) {
            assert(is[super::pos(os, q)] == a64_at(os, q));
        }
    }
}

} // verus!
