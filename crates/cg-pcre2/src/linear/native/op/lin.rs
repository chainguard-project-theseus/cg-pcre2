//! The neutral meaning with the linear profile's memory, and the linear
//! JIT's theorems over it (docs/jit.md section 2.5).
//!
//! [`nstep_c`] is [`super::nstep`] with the memory `sim::step_c` gives the
//! aarch64 instructions: the subject, the class and word tables and the
//! path's slots read, the two slot arrays written, and the vector
//! registers' lanes (`lanes`). It is written from its own body over the
//! operations. [`lemma_a64_step_c`] and [`lemma_a64_steps_c`] prove
//! aarch64's lowering refines it one operation at a time, an operation of
//! one word or a vector operation's words, so the placed code's run
//! (`sim::exec_c`) is the operations' run ([`nexec_c`],
//! [`lemma_a64_exec_c`]), and every state that run reaches is an
//! operation's, or within a vector operation's words
//! ([`lemma_exec_c_back`]).
//!
//! The theorems are then the aarch64 ones, read at the operations:
//! - JS3 ([`lemma_native`]): the operations whose lowering is accepted
//!   code for a program, run from the entry, return `ir_search`'s match;
//! - JF1 ([`lemma_native_find`]): a find program's, the leftmost match;
//! - JS1 ([`lemma_cert_safe`]) and JS2 ([`lemma_cert_steps`]): certified
//!   operations' run stays in the code and in bounds, and returns within
//!   the bound the code's length gives.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::check::{
    Env, Facts, Insn, KMAX, Mach, cert, entry, holds, inv, kept_abi,
    lemma_cert_safe as a64_cert_safe, lemma_cert_steps as a64_cert_steps, m64, safe,
};
#[cfg(verus_keep_ghost)]
use super::super::fsim::{
    FindLay, find_answer, lemma_native_find as a64_native_find, native_find_code, unset_path,
};
#[cfg(verus_keep_ghost)]
use super::super::lanes::{
    and_lanes, clz64, cmhi_lanes, cmhs_lanes, le64, lew, orr_lanes, rbit64, shrn_lanes, sub_lanes,
    umaxv_lanes,
};
#[cfg(verus_keep_ghost)]
use super::super::sim::{
    Cm, Mem, enc, exec_c, lemma_exec_split, lemma_native as a64_native, loaded, mem_ok, native_ok,
    sane, step_c,
};
#[cfg(verus_keep_ghost)]
use super::super::spec::ir_search;
#[cfg(verus_keep_ghost)]
use super::super::vsim::{
    is_vec, lemma_s_addlsr, lemma_s_clz, lemma_s_fmovx, lemma_s_rbit, lemma_s_vec, vregs, vset,
};
#[cfg(verus_keep_ghost)]
use super::super::{Find, Program};
#[cfg(verus_keep_ghost)]
use super::{
    Op, a64, a64_at, a64_ats, a64_code, a64_placed, a64s, alen, at_word, lemma_a64_ats,
    lemma_a64_run, lemma_a64_step, lemma_alen, lemma_code_unit, lemma_flags_next, lemma_lift_a64,
    lemma_nstep_len, lemma_placed_len, lemma_placed_step, lemma_placed_word, lemma_pos,
    lemma_pos_in, multi, nflags_ok, nlive_after, no_multi, nrun, nstep, nwf_code, pos, wlen, wvs,
};

verus! {

/// The value `o` loads from `c`, or the scalar a vector-to-scalar move or
/// a bit count makes; 0 for an operation that makes none. A vector
/// operation of more than one word makes its last word's.
pub(crate) open spec fn nloaded(c: Cm, o: Op, mem: Mem) -> int {
    let x = c.m.x;
    match o {
        Op::LoadUnit { m, .. } => mem.subj[x[m as int]] as int,
        Op::LoadTable { t, b } => if b == 5 {
            mem.cls[x[t as int]] as int
        } else {
            mem.wtab[x[t as int]] as int
        },
        Op::LoadPath { k, .. } => c.path[k as int] as int,
        Op::VMaxToW => lew((c.v)(5)),
        Op::VMaskToX => le64((c.v)(5)) as int,
        Op::RevBits => rbit64(x[10] as u64) as int,
        Op::LeadZeros => clz64(x[10] as u64) as int,
        Op::VMaskNarrow => le64(shrn_lanes((c.v)(4))) as int,
        Op::VFirst => clz64(rbit64(x[10] as u64)) as int,
        _ => 0,
    }
}

/// The operations that write a vector register.
pub(crate) open spec fn nis_vec(o: Op) -> bool {
    o is VLoad || o is VConst || o is VSub || o is VAtLeast || o is VAbove || o is VOr || o is VAnd || o is VMax
        || o is VNarrow || o is VRange || o is VMaskNarrow
}

/// The vector registers after range `k`'s test ([`Op::VRange`]) from `v`:
/// v1 the lanes (v0) minus the range's first unit, the compare of v1 with
/// its width into v4 (the first range) or v1, and past the first range
/// v4 or-ed (`exit`) or and-ed with v1.
pub(crate) open spec fn nrange_lanes(v: spec_fn(int) -> Seq<u8>, k: u32, exit: bool) -> spec_fn(int) -> Seq<u8> {
    let lo = ((16 + 2 * k) as u32) as int;
    let w = ((17 + 2 * k) as u32) as int;
    let into: int = if k == 0 {
        4
    } else {
        1
    };
    let s = vset(v, 1, sub_lanes(v(0), v(lo)));
    let t = if exit {
        vset(s, into, cmhs_lanes(s(w), s(1)))
    } else {
        vset(s, into, cmhi_lanes(s(1), s(w)))
    };
    if k == 0 {
        t
    } else if exit {
        vset(t, 4, orr_lanes(t(4), t(1)))
    } else {
        vset(t, 4, and_lanes(t(4), t(1)))
    }
}

/// The vector registers after the vector operation `o` from `c`: the
/// loads read 16 subject units at the position or 16 word-table bytes at
/// `16 * imm`, and the rest write one register (a range two or three) with
/// their `lanes` function of the registers they name.
#[verifier::opaque]
pub(crate) open spec fn nvregs(c: Cm, o: Op, mem: Mem) -> spec_fn(int) -> Seq<u8> {
    let v = c.v;
    let x = c.m.x;
    match o {
        Op::VLoad => vset(v, 0, mem.subj.subrange(x[2], x[2] + 16)),
        Op::VConst { d, imm } => vset(v, d as int, mem.wtab.subrange(16 * imm, 16 * imm + 16)),
        Op::VSub { m } => vset(v, 1, sub_lanes(v(0), v(m as int))),
        Op::VAtLeast { i: d, n } => vset(v, d as int, cmhs_lanes(v(n as int), v(1))),
        Op::VAbove { i: d, m } => vset(v, d as int, cmhi_lanes(v(1), v(m as int))),
        Op::VOr => vset(v, 4, orr_lanes(v(4), v(1))),
        Op::VAnd => vset(v, 4, and_lanes(v(4), v(1))),
        Op::VMax => vset(v, 5, umaxv_lanes(v(4))),
        Op::VNarrow => vset(v, 5, shrn_lanes(v(4))),
        Op::VRange { k, exit } => nrange_lanes(v, k, exit),
        Op::VMaskNarrow => vset(v, 5, shrn_lanes(v(4))),
        _ => v,
    }
}

/// `o` run from `c` with memory `mem`: [`nstep`] with the loaded value,
/// the stores into the slot arrays, and the vector operations' lanes.
#[verifier::opaque]
pub(crate) open spec fn nstep_c(c: Cm, o: Op, mem: Mem) -> Option<Cm> {
    match nstep(c.m, o, nloaded(c, o, mem)) {
        None => None,
        Some(m) => {
            let x = c.m.x;
            Some(
                match o {
                    Op::StorePos { b, k } => if b == 3 {
                        Cm { m, out: c.out.update(k as int, x[2] as usize), ..c }
                    } else {
                        Cm { m, path: c.path.update(k as int, x[2] as usize), ..c }
                    },
                    Op::StoreOut { t, k } => Cm { m, out: c.out.update(k as int, x[t as int] as usize), ..c },
                    Op::StorePath { t, k } => Cm { m, path: c.path.update(k as int, x[t as int] as usize), ..c },
                    _ => if nis_vec(o) {
                        Cm { m, v: nvregs(c, o, mem), ..c }
                    } else {
                        Cm { m, ..c }
                    },
                },
            )
        },
    }
}

/// `k` operations of `os` from `c`: `None` once it returns or leaves the
/// code.
pub(crate) open spec fn nexec_c(os: Seq<Op>, c: Cm, mem: Mem, k: nat) -> Option<Cm>
    decreases k,
{
    if k == 0 {
        Some(c)
    } else if 0 <= c.m.pc < os.len() {
        match nstep_c(c, os[c.m.pc], mem) {
            None => None,
            Some(n) => nexec_c(os, n, mem, (k - 1) as nat),
        }
    } else {
        None
    }
}

/// The lowering of an operation of one word loads what the operation
/// loads.
pub(crate) proof fn lemma_a64_loaded(c: Cm, o: Op, mem: Mem)
    requires
        !multi(o),
    ensures
        loaded(c, a64(o), mem) == nloaded(c, o, mem),
{
    match o {
        Op::LoadUnit { .. } => {},
        Op::LoadTable { .. } => {},
        Op::LoadPath { .. } => {},
        Op::VMaxToW => {},
        Op::VMaskToX => {},
        Op::RevBits => {},
        Op::LeadZeros => {},
        _ => {},
    }
}

/// The lowering of an operation of one word writes the vector registers
/// the operation writes, with the same lanes.
pub(crate) proof fn lemma_a64_vregs(c: Cm, o: Op, mem: Mem)
    requires
        !multi(o),
    ensures
        is_vec(a64(o)) == nis_vec(o),
        vregs(c, a64(o), mem) == nvregs(c, o, mem),
{
    reveal(vregs);
    reveal(nvregs);
    match o {
        Op::VLoad => {},
        Op::VConst { .. } => {},
        Op::VSub { .. } => {},
        Op::VAtLeast { .. } => {},
        Op::VAbove { .. } => {},
        Op::VOr => {},
        Op::VAnd => {},
        Op::VMax => {},
        Op::VNarrow => {},
        _ => {},
    }
}

/// The aarch64 lowering refines the neutral meaning with memory, one
/// operation of one word at a time: `a64(o)` run from `c`
/// (`sim::step_c`) is `o` run from `c`, registers, slot arrays and vector
/// registers alike.
pub(crate) proof fn lemma_a64_step_c(c: Cm, o: Op, mem: Mem)
    requires
        !multi(o),
    ensures
        step_c(c, a64(o), mem) == nstep_c(c, o, mem),
{
    reveal(step_c);
    reveal(nstep_c);
    lemma_a64_loaded(c, o, mem);
    lemma_a64_vregs(c, o, mem);
    lemma_a64_step(c.m, o, nloaded(c, o, mem));
    match o {
        Op::StorePos { .. } => {},
        Op::StoreOut { .. } => {},
        Op::StorePath { .. } => {},
        _ => {},
    }
}

/// `c` with its pc moved to `pc`.
pub(crate) open spec fn at_pc(c: Cm, pc: int) -> Cm {
    Cm { m: Mach { pc, ..c.m }, ..c }
}

/// [`lemma_a64_steps_c`] for a range: the vector forms write the lanes
/// [`nrange_lanes`] composes.
#[verifier::spinoff_prover]
proof fn lemma_steps_c_range(is: Seq<Insn>, c: Cm, k: u32, exit: bool, mem: Mem)
    requires
        c.m.x.len() == 32,
        0 <= c.m.pc,
        c.m.pc + alen(Op::VRange { k, exit }) <= is.len(),
        forall|i: int| 0 <= i < alen(Op::VRange { k, exit }) ==> is[c.m.pc + i] == #[trigger] a64s(Op::VRange { k, exit })[i],
    ensures
        exec_c(is, c, mem, 1) matches Some(d) && d.m.pc == c.m.pc + 1,
        k != 0 ==> (exec_c(is, c, mem, 2) matches Some(d) && d.m.pc == c.m.pc + 2),
        exec_c(is, c, mem, alen(Op::VRange { k, exit }) as nat) == Some(
            Cm { m: Mach { pc: c.m.pc + alen(Op::VRange { k, exit }), ..c.m }, v: nrange_lanes(c.v, k, exit), ..c },
        ),
{
    let o = Op::VRange { k, exit };
    let w = a64s(o);
    let q = c.m.pc;
    assert(is[q + 0] == w[0]);
    assert(is[q + 1] == w[1]);
    lemma_s_vec(c, w[0], mem);
    let c1 = Cm { m: Mach { pc: q + 1, ..c.m }, v: vregs(c, w[0], mem), ..c };
    lemma_s_vec(c1, w[1], mem);
    let c2 = Cm { m: Mach { pc: q + 2, ..c.m }, v: vregs(c1, w[1], mem), ..c };
    reveal(vregs);
    assert(exec_c(is, c2, mem, 0) == Some(c2));
    assert(exec_c(is, c1, mem, 1) == Some(c2));
    assert(exec_c(is, c, mem, 2) == Some(c2));
    assert(exec_c(is, c1, mem, 0) == Some(c1));
    assert(exec_c(is, c, mem, 1) == Some(c1));
    if k != 0 {
        assert(is[q + 2] == w[2]);
        lemma_s_vec(c2, w[2], mem);
        let c3 = Cm { m: Mach { pc: q + 3, ..c.m }, v: vregs(c2, w[2], mem), ..c };
        assert(exec_c(is, c3, mem, 0) == Some(c3));
        assert(exec_c(is, c2, mem, 1) == Some(c3));
        assert(exec_c(is, c1, mem, 2) == Some(c3));
        assert(exec_c(is, c, mem, 3) == Some(c3));
        assert(c3.v == nrange_lanes(c.v, k, exit));
    } else {
        assert(c2.v == nrange_lanes(c.v, k, exit));
    }
}

/// [`lemma_a64_steps_c`] for the mask: `shrn` writes v5, and the move its
/// low 64 bits to x10.
#[verifier::spinoff_prover]
proof fn lemma_steps_c_mask(is: Seq<Insn>, c: Cm, o: Op, mem: Mem)
    requires
        o is VMaskNarrow,
        c.m.x.len() == 32,
        0 <= c.m.pc,
        c.m.pc + 2 <= is.len(),
        is[c.m.pc] == a64s(o)[0],
        is[c.m.pc + 1] == a64s(o)[1],
    ensures
        exec_c(is, c, mem, 1) matches Some(d) && d.m.pc == c.m.pc + 1,
        exec_c(is, c, mem, 2) == Some(at_pc(nstep_c(c, o, mem)->0, c.m.pc + 2)),
{
    let q = c.m.pc;
    let i = a64s(o)[0];
    lemma_s_vec(c, i, mem);
    let c1 = Cm { m: Mach { pc: q + 1, ..c.m }, v: vregs(c, i, mem), ..c };
    reveal(vregs);
    reveal(nvregs);
    reveal(nstep_c);
    lemma_s_fmovx(c1, mem);
    let c2 = step_c(c1, is[q + 1], mem)->0;
    assert(exec_c(is, c2, mem, 0) == Some(c2));
    assert(exec_c(is, c1, mem, 1) == Some(c2));
    assert(exec_c(is, c, mem, 2) == Some(c2));
    assert(exec_c(is, c1, mem, 0) == Some(c1));
    assert(exec_c(is, c, mem, 1) == Some(c1));
}

/// [`lemma_a64_steps_c`] for the first lane: `rbit` and `clz` write x10,
/// and the add moves the position by a quarter of the count.
#[verifier::spinoff_prover]
proof fn lemma_steps_c_first(is: Seq<Insn>, c: Cm, mem: Mem)
    requires
        c.m.x.len() == 32,
        0 <= c.m.pc,
        c.m.pc + 3 <= is.len(),
        is[c.m.pc] == Insn::Rbit,
        is[c.m.pc + 1] == Insn::Clz,
        is[c.m.pc + 2] == Insn::AddX2Lsr,
    ensures
        exec_c(is, c, mem, 1) matches Some(d) && d.m.pc == c.m.pc + 1,
        exec_c(is, c, mem, 2) matches Some(d) && d.m.pc == c.m.pc + 2,
        exec_c(is, c, mem, 3) == Some(at_pc(nstep_c(c, Op::VFirst, mem)->0, c.m.pc + 3)),
{
    let q = c.m.pc;
    let x = c.m.x;
    lemma_s_rbit(c, mem);
    let r = rbit64(x[10] as u64);
    let c1 = super::super::sim::mv(c, q + 1, x.update(10, (r as int) % m64()), c.m.fa, c.m.fb);
    assert((r as int) % m64() == r as int);
    lemma_s_clz(c1, mem);
    let n = clz64(r);
    let c2 = super::super::sim::mv(c1, q + 2, c1.m.x.update(10, (n as int) % 65), c.m.fa, c.m.fb);
    lemma_s_addlsr(c2, mem);
    let c3 = super::super::sim::mv(c2, q + 3, c2.m.x.update(2, (c2.m.x[2] + c2.m.x[10] / 4) % m64()), c.m.fa, c.m.fb);
    assert(exec_c(is, c3, mem, 0) == Some(c3));
    assert(exec_c(is, c2, mem, 1) == Some(c3));
    assert(exec_c(is, c1, mem, 2) == Some(c3));
    assert(exec_c(is, c, mem, 3) == Some(c3));
    assert(exec_c(is, c2, mem, 0) == Some(c2));
    assert(exec_c(is, c1, mem, 1) == Some(c2));
    assert(exec_c(is, c, mem, 2) == Some(c2));
    assert(exec_c(is, c1, mem, 0) == Some(c1));
    assert(exec_c(is, c, mem, 1) == Some(c1));
    reveal(nstep_c);
    let v = nloaded(c, Op::VFirst, mem);
    assert(v == n as int);
    assert(c3.m.x =~= x.update(10, v % 65).update(2, (x[2] + (v % 65) / 4) % m64()));
}

/// The aarch64 lowering of a vector operation of more than one word
/// refines its meaning with memory: its words ([`super::a64s`]), run from
/// `c` at the first, are `o` run from `c`, at the word past them; every
/// prefix of them runs, a word a step.
pub(crate) proof fn lemma_a64_steps_c(is: Seq<Insn>, c: Cm, o: Op, mem: Mem, j: int)
    requires
        multi(o),
        c.m.x.len() == 32,
        0 <= c.m.pc,
        c.m.pc + alen(o) <= is.len(),
        forall|i: int| 0 <= i < alen(o) ==> is[c.m.pc + i] == #[trigger] a64s(o)[i],
        0 <= j < alen(o),
    ensures
        exec_c(is, c, mem, j as nat) matches Some(d) && d.m.pc == c.m.pc + j,
        exec_c(is, c, mem, alen(o) as nat) == Some(at_pc(nstep_c(c, o, mem)->0, c.m.pc + alen(o))),
{
    assert(is[c.m.pc + 0] == a64s(o)[0]);
    assert(is[c.m.pc + 1] == a64s(o)[1]);
    assert(exec_c(is, c, mem, 0) == Some(c));
    match o {
        Op::VRange { k, exit } => {
            lemma_steps_c_range(is, c, k, exit, mem);
            reveal(nstep_c);
            reveal(nvregs);
            reveal(super::nstep_bt);
        },
        Op::VFirst => {
            assert(is[c.m.pc + 2] == a64s(o)[2]);
            lemma_steps_c_first(is, c, mem);
        },
        _ => lemma_steps_c_mask(is, c, o, mem),
    }
}

/// [`nexec_c`] keeps the register file's size.
pub(crate) proof fn lemma_nexec_c_len(os: Seq<Op>, c: Cm, mem: Mem, k: nat)
    ensures
        nexec_c(os, c, mem, k) matches Some(d) ==> d.m.x.len() == c.m.x.len(),
    decreases k,
{
    if k > 0 && 0 <= c.m.pc < os.len() {
        reveal(nstep_c);
        lemma_nstep_len(c.m, os[c.m.pc], nloaded(c, os[c.m.pc], mem));
        if let Some(n) = nstep_c(c, os[c.m.pc], mem) {
            lemma_nexec_c_len(os, n, mem, (k - 1) as nat);
        }
    }
}

/// The operations' code, each operation of one word lowered on its own,
/// runs as the operations do: the same state after every step.
pub(crate) proof fn lemma_code_exec_c(os: Seq<Op>, c: Cm, mem: Mem, k: nat)
    requires
        no_multi(os),
    ensures
        exec_c(a64_code(os), c, mem, k) == nexec_c(os, c, mem, k),
    decreases k,
{
    lemma_code_unit(os);
    if k > 0 && 0 <= c.m.pc < os.len() {
        assert(a64_code(os)[c.m.pc] == a64(os[c.m.pc]));
        lemma_a64_step_c(c, os[c.m.pc], mem);
        if let Some(n) = nstep_c(c, os[c.m.pc], mem) {
            lemma_code_exec_c(os, n, mem, (k - 1) as nat);
        }
    }
}

/// `c` with its pc, an operation's index in `os`, at that operation's
/// word.
pub(crate) open spec fn at_c(os: Seq<Op>, c: Cm) -> Cm {
    Cm { m: at_word(os, c.m), ..c }
}

/// A vector operation of more than one word runs alike from any pc: its
/// meaning does not read the pc, and it goes to the next operation.
#[verifier::spinoff_prover]
proof fn lemma_nstep_c_pc(c: Cm, o: Op, mem: Mem, w: int)
    requires
        multi(o),
    ensures
        nstep_c(c, o, mem) is Some,
        nstep_c(c, o, mem)->0.m.pc == c.m.pc + 1,
        nstep_c(at_pc(c, w), o, mem) == Some(at_pc(nstep_c(c, o, mem)->0, w + 1)),
{
    reveal(nstep_c);
    reveal(nvregs);
    match o {
        Op::VRange { .. } => reveal(super::nstep_bt),
        _ => {},
    }
}

/// One operation of `os`, placed: its words, run from its word, are the
/// operation run, at the next operation's word.
pub(crate) proof fn lemma_placed_op_c(os: Seq<Op>, c: Cm, mem: Mem)
    requires
        nwf_code(os),
        0 <= c.m.pc < os.len(),
        c.m.x.len() == 32,
    ensures
        exec_c(a64_placed(os), at_c(os, c), mem, alen(os[c.m.pc]) as nat) == match nstep_c(c, os[c.m.pc], mem) {
            None => None::<Cm>,
            Some(n) => Some(at_c(os, n)),
        },
{
    let q = c.m.pc;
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
        lemma_a64_steps_c(is, at_c(os, c), o, mem, 0);
        lemma_nstep_c_pc(c, o, mem, pos(os, q));
        assert(at_c(os, c) == at_pc(c, pos(os, q)));
        assert(at_pc(nstep_c(at_c(os, c), o, mem)->0, pos(os, q) + alen(o)) == at_c(os, nstep_c(c, o, mem)->0));
    } else {
        let a = at_c(os, c);
        assert(is[pos(os, q)] == a64_at(os, q));
        reveal(nstep_c);
        reveal(step_c);
        lemma_a64_loaded(c, o, mem);
        lemma_a64_vregs(c, o, mem);
        lemma_placed_step(os, c.m, nloaded(c, o, mem));
        reveal(vregs);
        reveal(nvregs);
        assert(loaded(a, a64_at(os, q), mem) == nloaded(c, o, mem));
        assert(is_vec(a64_at(os, q)) == nis_vec(o));
        assert(vregs(a, a64_at(os, q), mem) == nvregs(c, o, mem));
        match step_c(a, a64_at(os, q), mem) {
            Some(n) => assert(exec_c(is, n, mem, 0) == Some(n)),
            None => {},
        }
    }
}

/// The words the placed code runs for the first `k` operations [`nexec_c`]
/// runs from `c`: each operation's [`alen`].
pub(crate) open spec fn wsteps_c(os: Seq<Op>, c: Cm, mem: Mem, k: nat) -> nat
    decreases k,
{
    if k > 0 && 0 <= c.m.pc < os.len() {
        match nstep_c(c, os[c.m.pc], mem) {
            Some(n) => alen(os[c.m.pc]) as nat + wsteps_c(os, n, mem, (k - 1) as nat),
            None => alen(os[c.m.pc]) as nat,
        }
    } else {
        0
    }
}

/// The placed code runs as the operations do: from an operation's word,
/// through the words of the first `k` operations ([`wsteps_c`]), the
/// state is the operations' at its operation's word.
pub(crate) proof fn lemma_a64_exec_c(os: Seq<Op>, c: Cm, mem: Mem, k: nat)
    requires
        nwf_code(os),
        c.m.x.len() == 32,
    ensures
        nexec_c(os, c, mem, k) matches Some(d) ==> exec_c(a64_placed(os), at_c(os, c), mem, wsteps_c(os, c, mem, k))
            == Some(at_c(os, d)),
    decreases k,
{
    if k > 0 && 0 <= c.m.pc < os.len() {
        if let Some(n) = nstep_c(c, os[c.m.pc], mem) {
            reveal(nstep_c);
            lemma_nstep_len(c.m, os[c.m.pc], nloaded(c, os[c.m.pc], mem));
            lemma_a64_exec_c(os, n, mem, (k - 1) as nat);
            lemma_placed_op_c(os, c, mem);
            lemma_exec_split(a64_placed(os), at_c(os, c), mem, alen(os[c.m.pc]) as nat, wsteps_c(os, n, mem, (k - 1) as nat));
        }
    }
}

/// `d`, a state the placed code's run reaches from `c`'s operation's word
/// after `kw` words, is within operation `k`'s words: after the words of
/// the first `k` operations ([`wsteps_c`]) and `j` more, at that
/// operation's word for `j` 0, else `j` words into a vector operation's.
pub(crate) open spec fn back_at(os: Seq<Op>, c: Cm, mem: Mem, kw: nat, d: Cm, k: nat, j: int) -> bool {
    nexec_c(os, c, mem, k) matches Some(n) && wsteps_c(os, c, mem, k) + j == kw && (j == 0 ==> d == at_c(os, n)) && (j
        != 0 ==> 0 <= n.m.pc < os.len() && multi(os[n.m.pc]) && 0 < j < alen(os[n.m.pc]) && d.m.pc == pos(os, n.m.pc)
        + j)
}

/// Every state the placed code's run reaches from an operation's word is
/// within some operation's words ([`back_at`]).
pub(crate) proof fn lemma_exec_c_back(os: Seq<Op>, c: Cm, mem: Mem, kw: nat)
    requires
        nwf_code(os),
        c.m.x.len() == 32,
    ensures
        exec_c(a64_placed(os), at_c(os, c), mem, kw) matches Some(d) ==> exists|k: nat, j: int|
            #[trigger] back_at(os, c, mem, kw, d, k, j),
    decreases kw,
{
    let is = a64_placed(os);
    if let Some(d) = exec_c(is, at_c(os, c), mem, kw) {
        if kw == 0 {
            assert(nexec_c(os, c, mem, 0) == Some(c));
            assert(back_at(os, c, mem, kw, d, 0, 0));
        } else {
            lemma_placed_len(os);
            lemma_pos_in(os, c.m.pc);
            assert(0 <= c.m.pc < os.len());
            let q = c.m.pc;
            let o = os[q];
            lemma_alen(o);
            if kw < alen(o) {
                lemma_a64_ats(os, q);
                assert forall|i: int| 0 <= i < alen(o) implies is[pos(os, q) + i] == #[trigger] a64s(o)[i] by {
                    lemma_placed_word(os, q, i);
                }
                lemma_placed_word(os, q, 0);
                lemma_pos(os, q);
                lemma_placed_word(os, q, alen(o) - 1);
                lemma_a64_steps_c(is, at_c(os, c), o, mem, kw as int);
                assert(nexec_c(os, c, mem, 0) == Some(c));
                assert(back_at(os, c, mem, kw, d, 0, kw as int));
            } else {
                let rest = (kw - alen(o)) as nat;
                lemma_placed_op_c(os, c, mem);
                lemma_exec_split(is, at_c(os, c), mem, alen(o) as nat, rest);
                assert(alen(o) as nat + rest == kw);
                let n1 = nstep_c(c, o, mem)->0;
                reveal(nstep_c);
                lemma_nstep_len(c.m, o, nloaded(c, o, mem));
                lemma_exec_c_back(os, n1, mem, rest);
                let (k1, j) = choose|k1: nat, j: int| #[trigger] back_at(os, n1, mem, rest, d, k1, j);
                assert(nexec_c(os, c, mem, k1 + 1) == nexec_c(os, n1, mem, k1));
                assert(wsteps_c(os, c, mem, k1 + 1) == alen(o) as nat + wsteps_c(os, n1, mem, k1));
                assert(back_at(os, c, mem, kw, d, k1 + 1, j));
            }
        }
    }
}

/// The placed code's run reaches a return only at an operation's word:
/// within a vector operation's words is no `ret`, and an operation whose
/// placed first word is `ret` is the return.
proof fn lemma_ret_at(os: Seq<Op>, c: Cm, mem: Mem, kw: nat)
    requires
        nwf_code(os),
        c.m.x.len() == 32,
        exec_c(a64_placed(os), at_c(os, c), mem, kw) matches Some(d) && 0 <= d.m.pc < a64_placed(os).len() && a64_placed(
            os,
        )[d.m.pc] == Insn::Ret,
    ensures
        exists|k: nat| #[trigger] nexec_c(os, c, mem, k) matches Some(n) && 0 <= n.m.pc < os.len() && os[n.m.pc] == Op::Ret
            && exec_c(a64_placed(os), at_c(os, c), mem, kw) == Some(at_c(os, n)),
{
    let is = a64_placed(os);
    let d = exec_c(is, at_c(os, c), mem, kw)->0;
    lemma_exec_c_back(os, c, mem, kw);
    let (k, j) = choose|k: nat, j: int| #[trigger] back_at(os, c, mem, kw, d, k, j);
    let n = nexec_c(os, c, mem, k)->0;
    if j != 0 {
        lemma_a64_ats(os, n.m.pc);
        lemma_placed_word(os, n.m.pc, j);
        assert(is[d.m.pc] == a64s(os[n.m.pc])[j]);
        assert(false);
    }
    lemma_placed_len(os);
    lemma_pos_in(os, n.m.pc);
    lemma_a64_ats(os, n.m.pc);
    lemma_placed_word(os, n.m.pc, 0);
    let o = os[n.m.pc];
    if !multi(o) {
        assert(a64_at(os, n.m.pc) == Insn::Ret);
        if !(o is Jump || o is Br || o is BrPos || o is BrW || o is BrX) {
            lemma_lift_a64(o);
        }
    }
    assert(o == Op::Ret);
}

/// JS3 over the operations: [`nwf`](super::nwf) operations whose placed
/// aarch64 code is the native code of `p` (`sim::native_ok`), run from the
/// entry on a subject, a start and fresh slot arrays, return the match
/// `ir_search` gives (in x0, `usize::MAX` for none) with its output slots.
/// From `sim::lemma_native` through [`lemma_ret_at`].
pub(crate) proof fn lemma_native(
    os: Seq<Op>,
    p: Program,
    mem: Mem,
    heads: Seq<int>,
    lay: Seq<(int, int, int)>,
    c0: Cm,
)
    requires
        nwf_code(os),
        native_ok(a64_placed(os), p, mem, heads, lay),
        sane(c0, mem),
        c0.m.pc == 0,
        c0.m.x[6] == usize::MAX as int,
        c0.path == Seq::new(mem.slots, |j: int| usize::MAX),
        ir_search(p, mem.subj, c0.m.x[2], c0.out) is Some,
    ensures
        ({
            let (f, o) = ir_search(p, mem.subj, c0.m.x[2], c0.out)->0;
            exists|k: nat| #[trigger] nexec_c(os, c0, mem, k) matches Some(d) && 0 <= d.m.pc < os.len() && os[d.m.pc]
                == Op::Ret && d.m.x[0] == enc(f) && d.out == o
        }),
{
    let is = a64_placed(os);
    a64_native(is, p, mem, heads, lay, c0);
    let (f, o) = ir_search(p, mem.subj, c0.m.x[2], c0.out)->0;
    let kw = choose|k: nat| #[trigger] exec_c(is, c0, mem, k) matches Some(d) && 0 <= d.m.pc < is.len() && is[d.m.pc]
        == Insn::Ret && d.m.x[0] == enc(f) && d.out == o;
    lemma_at_entry_c(os, c0);
    lemma_ret_at(os, c0, mem, kw);
    let k = choose|k: nat| #[trigger] nexec_c(os, c0, mem, k) matches Some(n) && 0 <= n.m.pc < os.len() && os[n.m.pc]
        == Op::Ret && exec_c(is, at_c(os, c0), mem, kw) == Some(at_c(os, n));
    assert(nexec_c(os, c0, mem, k) matches Some(d) && 0 <= d.m.pc < os.len() && os[d.m.pc] == Op::Ret && d.m.x[0]
        == enc(f) && d.out == o);
}

/// JF1 over the operations: a find program's [`nwf`](super::nwf)
/// operations whose placed aarch64 code is its native code
/// (`fsim::native_find_code`), run from the entry on a subject, a start
/// `at` and fresh slot arrays, return the leftmost match by tries
/// (`fsim::find_answer`), on a 64-bit target. From
/// `fsim::lemma_native_find` through [`lemma_ret_at`].
pub(crate) proof fn lemma_native_find(
    os: Seq<Op>,
    p: Program,
    f: Find,
    tries: u32,
    heads: Seq<int>,
    lay: Seq<(int, int, int)>,
    fl: FindLay,
    mem: Mem,
    c0: Cm,
)
    requires
        nwf_code(os),
        native_find_code(a64_placed(os), p, f, tries, heads, lay, fl),
        mem_ok(mem, p),
        mem.subj.len() < usize::MAX,
        usize::MAX as int == super::super::check::m64() - 1,
        sane(c0, mem),
        c0.m.pc == 0,
        c0.m.x[6] == usize::MAX as int,
        c0.path == unset_path(mem.slots),
    ensures
        exists|k: nat| #[trigger] nexec_c(os, c0, mem, k) matches Some(d) && 0 <= d.m.pc < os.len() && os[d.m.pc] == Op::Ret
            && find_answer(p, mem.subj, c0.m.x[2], c0.out, d.m.x[0], d.path[0], d.out),
{
    let is = a64_placed(os);
    a64_native_find(is, p, f, tries, heads, lay, fl, mem, c0);
    let kw = choose|k: nat| #[trigger] exec_c(is, c0, mem, k) matches Some(d) && 0 <= d.m.pc < is.len() && is[d.m.pc]
        == Insn::Ret && find_answer(p, mem.subj, c0.m.x[2], c0.out, d.m.x[0], d.path[0], d.out);
    lemma_at_entry_c(os, c0);
    lemma_ret_at(os, c0, mem, kw);
    let k = choose|k: nat| #[trigger] nexec_c(os, c0, mem, k) matches Some(n) && 0 <= n.m.pc < os.len() && os[n.m.pc]
        == Op::Ret && exec_c(is, at_c(os, c0), mem, kw) == Some(at_c(os, n));
    assert(nexec_c(os, c0, mem, k) matches Some(d) && 0 <= d.m.pc < os.len() && os[d.m.pc] == Op::Ret && find_answer(
        p,
        mem.subj,
        c0.m.x[2],
        c0.out,
        d.m.x[0],
        d.path[0],
        d.out,
    ));
}

/// The entry operation's word is the entry: operation 0 starts at word 0.
proof fn lemma_at_entry_c(os: Seq<Op>, c: Cm)
    requires
        c.m.pc == 0,
    ensures
        at_c(os, c) == c,
{
    lemma_pos(os, 0);
    assert(at_word(os, c.m) == c.m);
}

/// Whether the flags are live after `k` operations of `os` from `c`
/// ([`nexec_c`]), `live` at `c`.
pub(crate) open spec fn nlive_c(os: Seq<Op>, c: Cm, mem: Mem, live: bool, k: nat) -> bool
    decreases k,
{
    if k > 0 && 0 <= c.m.pc < os.len() {
        match nstep_c(c, os[c.m.pc], mem) {
            None => live,
            Some(n) => nlive_c(os, n, mem, nlive_after(live, os[c.m.pc]), (k - 1) as nat),
        }
    } else {
        live
    }
}

/// Under the flags rule, every `Br` the operations' run ([`nexec_c`])
/// reaches reads live flags, given live flags at a `Br` it starts from.
pub(crate) proof fn lemma_flags_live_c(os: Seq<Op>, c: Cm, mem: Mem, live: bool, k: nat)
    requires
        nflags_ok(os),
        0 <= c.m.pc < os.len() && os[c.m.pc] is Br ==> live,
    ensures
        nexec_c(os, c, mem, k) matches Some(d) && 0 <= d.m.pc < os.len() && os[d.m.pc] is Br ==> nlive_c(os, c, mem, live, k),
    decreases k,
{
    if k > 0 && 0 <= c.m.pc < os.len() {
        reveal(nstep_c);
        if let Some(n) = nstep_c(c, os[c.m.pc], mem) {
            lemma_flags_next(os, c.m, live, n.m.pc);
            lemma_flags_live_c(os, n, mem, nlive_after(live, os[c.m.pc]), (k - 1) as nat);
        }
    }
}

/// A state at its operation's word holds what the state holds: the
/// invariant, the facts, the accesses and the ABI's registers read no pc.
proof fn lemma_at_same(m: Mach, a: Mach, m0: Mach, f: Facts, i: Insn, e: Env)
    requires
        a.x == m.x,
        a.fa == m.fa,
        a.fb == m.fb,
    ensures
        inv(a, e) == inv(m, e),
        holds(f, a, e) == holds(f, m, e),
        safe(a, i, e) == safe(m, i, e),
        kept_abi(a, m0) == kept_abi(m, m0),
{
    reveal(super::super::check::holds_t);
}

/// JS1 over the operations: certified [`nwf`](super::nwf) operations
/// (their placed aarch64 code certified, `check::cert`) run from the entry
/// state reach only states inside the code that hold their word's facts,
/// keep the ABI's registers, and whose operation's placed first word is in
/// bounds (`check::safe`); a vector operation's other words access
/// nothing. From `check::lemma_cert_safe` through
/// [`super::lemma_a64_run`].
pub(crate) proof fn lemma_cert_safe(ws: Seq<u32>, os: Seq<Op>, fs: Seq<Facts>, e: Env, m0: Mach, vs: Seq<int>, k: nat)
    requires
        nwf_code(os),
        cert(ws, a64_placed(os), fs, e.slots),
        entry(m0, e),
    ensures
        nrun(os, m0, vs, k) matches Some(m) ==> 0 <= m.pc < os.len() && inv(m, e) && holds(fs[pos(os, m.pc)], m, e)
            && safe(m, a64_at(os, m.pc), e) && kept_abi(m, m0),
{
    lemma_a64_run(os, m0, vs, k);
    lemma_pos(os, 0);
    assert(at_word(os, m0) == m0);
    if let Some(m) = nrun(os, m0, vs, k) {
        let w = wvs(os, m0, vs, k);
        a64_cert_safe(ws, a64_placed(os), fs, e, m0, w, w.len() as nat);
        let a = at_word(os, m);
        lemma_placed_len(os);
        lemma_pos_in(os, m.pc);
        lemma_a64_ats(os, m.pc);
        lemma_placed_word(os, m.pc, 0);
        assert(a64_placed(os)[a.pc] == a64_ats(os, m.pc)[0]);
        lemma_at_same(m, a, m0, fs[pos(os, m.pc)], a64_at(os, m.pc), e);
    }
}

/// The values a run's first `n` steps with memory load, step by step (0
/// where a step loads none, or past the run's end).
pub(crate) open spec fn loads_c(is: Seq<Insn>, c: Cm, mem: Mem, n: nat) -> Seq<int> {
    Seq::new(
        n,
        |i: int|
            match exec_c(is, c, mem, i as nat) {
                Some(d) => if 0 <= d.m.pc < is.len() {
                    loaded(d, is[d.m.pc], mem)
                } else {
                    0
                },
                None => 0,
            },
    )
}

/// A run with memory (`sim::exec_c`) is a run of the checker's model
/// reading the values it loads ([`loads_c`]).
pub(crate) proof fn lemma_exec_run_c(is: Seq<Insn>, c: Cm, mem: Mem, k: nat, n: nat)
    requires
        k <= n,
        exec_c(is, c, mem, k) is Some,
    ensures
        super::super::check::run(is, c.m, loads_c(is, c, mem, n), k) == Some(exec_c(is, c, mem, k)->0.m),
    decreases k,
{
    if k > 0 {
        let j = (k - 1) as nat;
        lemma_exec_split(is, c, mem, j, 1);
        assert(exec_c(is, c, mem, j) is Some);
        lemma_exec_run_c(is, c, mem, j, n);
        let p = exec_c(is, c, mem, j)->0;
        reveal_with_fuel(exec_c, 2);
        assert(0 <= p.m.pc < is.len());
        assert(loads_c(is, c, mem, n)[j as int] == loaded(p, is[p.m.pc], mem));
        reveal(step_c);
        assert(j + 1 == k);
    }
}

/// JS1 over the operations' run with memory ([`nexec_c`]), as
/// [`lemma_cert_safe`] over [`nrun`]: certified operations run from the
/// entry, with any memory, reach only states inside the code that hold
/// the invariant and whose operation's placed first word is in bounds
/// (`check::safe`). The operations' run is the placed code's
/// ([`lemma_a64_exec_c`]), which is the checker's run reading the values
/// it loads ([`lemma_exec_run_c`]), so `check::lemma_cert_safe` holds of
/// it. This exposes the neutral state at each operation to another
/// architecture's transport, which reads its loads' bounds here.
pub(crate) proof fn lemma_cert_safe_c(ws: Seq<u32>, os: Seq<Op>, fs: Seq<Facts>, e: Env, c0: Cm, mem: Mem, k: nat)
    requires
        nwf_code(os),
        cert(ws, a64_placed(os), fs, e.slots),
        entry(c0.m, e),
    ensures
        nexec_c(os, c0, mem, k) matches Some(d) ==> 0 <= d.m.pc < os.len() && inv(d.m, e) && safe(
            d.m,
            a64_at(os, d.m.pc),
            e,
        ) && super::super::check::wf(a64_ats(os, d.m.pc)[0]),
{
    lemma_a64_exec_c(os, c0, mem, k);
    lemma_pos(os, 0);
    assert(at_c(os, c0) == c0);
    if let Some(d) = nexec_c(os, c0, mem, k) {
        let is = a64_placed(os);
        let n = wsteps_c(os, c0, mem, k);
        lemma_exec_run_c(is, c0, mem, n, n);
        a64_cert_safe(ws, is, fs, e, c0.m, loads_c(is, c0, mem, n), n);
        let a = at_word(os, d.m);
        lemma_placed_len(os);
        lemma_pos_in(os, d.m.pc);
        lemma_a64_ats(os, d.m.pc);
        lemma_placed_word(os, d.m.pc, 0);
        assert(is[a.pc] == a64_ats(os, d.m.pc)[0]);
        lemma_at_same(d.m, a, c0.m, fs[pos(os, d.m.pc)], a64_at(os, d.m.pc), e);
    }
}

/// JS2 over the operations: certified [`nwf`](super::nwf) operations' run
/// from the entry state returns within `(KMAX + 1) * (n * (len - start) +
/// 3n + 2)` steps, `n` the words of their placed code ([`super::wlen`]).
/// From `check::lemma_cert_steps` through [`super::lemma_a64_run`]: each
/// operation is at least a word.
pub(crate) proof fn lemma_cert_steps(ws: Seq<u32>, os: Seq<Op>, fs: Seq<Facts>, e: Env, m0: Mach, vs: Seq<int>, k: nat)
    requires
        nwf_code(os),
        cert(ws, a64_placed(os), fs, e.slots),
        entry(m0, e),
    ensures
        nrun(os, m0, vs, k) is Some ==> k <= (KMAX + 1) * (wlen(os) * (e.len - m0.x[2]) + 3 * wlen(os) + 2),
{
    lemma_a64_run(os, m0, vs, k);
    lemma_pos(os, 0);
    assert(at_word(os, m0) == m0);
    if let Some(m) = nrun(os, m0, vs, k) {
        let w = wvs(os, m0, vs, k);
        a64_cert_steps(ws, a64_placed(os), fs, e, m0, w, w.len() as nat);
        lemma_placed_len(os);
    }
}

} // verus!
