//! JS3: the native code refines the IR (the simulation; `refine` has JS4). The checker's memory-safety
//! model ([`check::step`]) reads loaded values as arbitrary; here the
//! machine reads memory (the subject, the class and word tables, the
//! path's slots) and writes the two slot arrays ([`step_c`]), so a run's
//! result can be compared with [`spec::ir_search`].
//!
//! The comparison is translation validation, template by template: the
//! checker rebuilds each template's words from the program (a record, a
//! save, a look, a dispatch, an edge) and compares them with the code;
//! each template's simulation lemma says what running its words does.

// `Mem` and `Cm` are ghost: they exist only in proofs.
#![allow(missing_debug_implementations)]

use vstd::prelude::*;

use super::check::Mach;
#[cfg(verus_keep_ghost)]
use super::check::{Cond, Insn, lemma_pow2, m64, simm, step, target, w32};
#[cfg(verus_keep_ghost)]
use super::spec::{
    IrState, class_at, edge_spec, ir_run, ir_search, ir_start, ir_turn, run_end, take_record,
};
#[cfg(verus_keep_ghost)]
use super::{Block, Edge, Program, Record};
#[cfg(verus_keep_ghost)]
use crate::linear::onepass::{
    LOOK_END, LOOK_END_LINE, LOOK_NOT_WORD, LOOK_START, LOOK_START_LINE, LOOK_WORD, is_word_spec,
    looks_spec, record_spec, save_spec,
};

verus! {

/// Slot `k` is in the mask `m` (as `record_spec` reads it).
pub(crate) open spec fn bit(m: u32, k: int) -> bool {
    m & (1u32 << (k as u32)) != 0
}

/// Every slot `m` names (below 32) is below `w`.
pub(crate) open spec fn fits(m: u32, w: int) -> bool {
    forall|j: int| 0 <= j < 32 && #[trigger] bit(m, j) ==> j < w
}

/// What the code reads: the subject, the class table and the word table.
#[allow(dead_code)]
pub(crate) ghost struct Mem {
    /// The slots in each slot array: the program's width
    /// ([`Program::width_spec`](super::Program::width_spec)).
    pub slots: nat,
    pub subj: Seq<u8>,
    pub cls: Seq<u8>,
    pub wtab: Seq<u8>,
}

/// A machine state with the two slot arrays: `out`, the last match's, and
/// `path`, the slots the search has saved.
#[allow(dead_code)]
pub(crate) ghost struct Cm {
    pub m: Mach,
    pub out: Seq<usize>,
    pub path: Seq<usize>,
    /// The vector registers, 16 lanes each (`vsim`).
    pub v: spec_fn(int) -> Seq<u8>,
}

/// The value `i` loads from `c`, or the scalar a vector-to-general move
/// or a bit count makes (`vsim`); 0 for an instruction that makes none.
pub(crate) open spec fn loaded(c: Cm, i: Insn, mem: Mem) -> int {
    let x = c.m.x;
    match i {
        Insn::LdrbSubject { m, .. } => mem.subj[x[m as int]] as int,
        Insn::LdrbTable { t, b } => if b == 5 {
            mem.cls[x[t as int]] as int
        } else {
            mem.wtab[x[t as int]] as int
        },
        Insn::LdrSlot { k, .. } => c.path[k as int] as int,
        Insn::FmovW10 => super::vsim::fmov_w(c.v),
        Insn::FmovX10 => super::vsim::fmov_x(c.v),
        Insn::Rbit => super::lanes::rbit64(x[10] as u64) as int,
        Insn::Clz => super::lanes::clz64(x[10] as u64) as int,
        _ => 0,
    }
}

/// `i` run from `c` with memory `mem` (S-jit-2 with memory): the checker's
/// [`step`] with the loaded value, the stores into the slot arrays, and
/// the vector forms' lanes ([`super::vsim::vregs`]).
#[verifier::opaque]
pub(crate) open spec fn step_c(c: Cm, i: Insn, mem: Mem) -> Option<Cm> {
    match step(c.m, i, loaded(c, i, mem)) {
        None => None,
        Some(m) => {
            let x = c.m.x;
            Some(
                match i {
                    Insn::StrX2 { b, k } => if b == 3 {
                        Cm { m, out: c.out.update(k as int, x[2] as usize), ..c }
                    } else {
                        Cm { m, path: c.path.update(k as int, x[2] as usize), ..c }
                    },
                    Insn::StrSlot { t, k } => Cm { m, out: c.out.update(k as int, x[t as int] as usize), ..c },
                    Insn::StrPath { t, k } => Cm { m, path: c.path.update(k as int, x[t as int] as usize), ..c },
                    _ => if super::vsim::is_vec(i) {
                        Cm { m, v: super::vsim::vregs(c, i, mem), ..c }
                    } else {
                        Cm { m, ..c }
                    },
                },
            )
        },
    }
}

/// `k` steps of the code `is` from `c`: `None` once it returns or leaves
/// the code.
pub(crate) open spec fn exec_c(is: Seq<Insn>, c: Cm, mem: Mem, k: nat) -> Option<Cm>
    decreases k,
{
    if k == 0 {
        Some(c)
    } else if 0 <= c.m.pc < is.len() {
        match step_c(c, is[c.m.pc], mem) {
            None => None,
            Some(n) => exec_c(is, n, mem, (k - 1) as nat),
        }
    } else {
        None
    }
}

/// Running `j` steps, then `k`, is running `j + k`.
pub(crate) proof fn lemma_exec_split(is: Seq<Insn>, c: Cm, mem: Mem, j: nat, k: nat)
    ensures
        exec_c(is, c, mem, j + k) == match exec_c(is, c, mem, j) {
            None => None,
            Some(d) => exec_c(is, d, mem, k),
        },
    decreases j,
{
    if j > 0 && 0 <= c.m.pc < is.len() {
        if let Some(n) = step_c(c, is[c.m.pc], mem) {
            lemma_exec_split(is, n, mem, (j - 1) as nat, k);
            assert((j - 1) as nat + k == (j + k - 1) as nat);
        }
    }
}

/// The record template (a64 `record`) for slots `k..n`: per slot, `str x2,
/// [x3, #8k]` for a saved slot, else `ldr x11, [x4, #8k]; str x11, [x3,
/// #8k]`; then `mov x6, x2`.
pub(crate) open spec fn rec_insns(saves: u32, n: int, k: int) -> Seq<Insn>
    decreases n - k,
{
    if k >= n || k >= 32 {
        seq![Insn::MovX6X2]
    } else if bit(saves, k) {
        seq![Insn::StrX2 { b: 3, k: k as u32 }] + rec_insns(saves, n, k + 1)
    } else {
        seq![Insn::LdrSlot { t: 11, k: k as u32 }, Insn::StrSlot { t: 11, k: k as u32 }] + rec_insns(saves, n, k + 1)
    }
}

/// `out` with the record's slots `k..n` written: the path's, or `at` for
/// a saved slot.
pub(crate) open spec fn rec_out(path: Seq<usize>, n: int, saves: u32, at: usize, out: Seq<usize>, k: int) -> Seq<usize> {
    Seq::new(
        out.len(),
        |j: int|
            if k <= j < n {
                if bit(saves, j) {
                    at
                } else {
                    path[j]
                }
            } else {
                out[j]
            },
    )
}

/// `str x2, [xB, #8k]`: the slot gets x2.
pub(crate) proof fn lemma_step_str_x2(c: Cm, b: u32, k: u32, mem: Mem)
    requires
        b == 3 || b == 4,
        c.m.x.len() == 32,
    ensures
        step_c(c, Insn::StrX2 { b, k }, mem) == Some(
            if b == 3 {
                Cm { m: Mach { pc: c.m.pc + 1, ..c.m }, out: c.out.update(k as int, c.m.x[2] as usize), ..c }
            } else {
                Cm { m: Mach { pc: c.m.pc + 1, ..c.m }, path: c.path.update(k as int, c.m.x[2] as usize), ..c }
            },
        ),
{
    reveal(step_c);
}

/// `ldr x11, [x4, #8k]`: x11 gets the path's slot.
pub(crate) proof fn lemma_step_ldr_slot(c: Cm, k: u32, mem: Mem)
    requires
        c.m.x.len() == 32,
        k < c.path.len(),
    ensures
        step_c(c, Insn::LdrSlot { t: 11, k }, mem) == Some(
            Cm { m: Mach { pc: c.m.pc + 1, x: c.m.x.update(11, c.path[k as int] as int), ..c.m }, ..c },
        ),
{
    reveal(step_c);
    assert((c.path[k as int] as int) % m64() == c.path[k as int] as int);
}

/// `str x11, [x3, #8k]`: the output slot gets x11.
pub(crate) proof fn lemma_step_str_slot(c: Cm, k: u32, mem: Mem)
    requires
        c.m.x.len() == 32,
    ensures
        step_c(c, Insn::StrSlot { t: 11, k }, mem) == Some(
            Cm { m: Mach { pc: c.m.pc + 1, ..c.m }, out: c.out.update(k as int, c.m.x[11] as usize), ..c },
        ),
{
    reveal(step_c);
}

/// `mov x6, x2`.
pub(crate) proof fn lemma_step_mov_x6(c: Cm, mem: Mem)
    requires
        c.m.x.len() == 32,
    ensures
        step_c(c, Insn::MovX6X2, mem) == Some(Cm { m: Mach { pc: c.m.pc + 1, x: c.m.x.update(6, c.m.x[2]), ..c.m }, ..c }),
{
    reveal(step_c);
}

/// The number of instructions in [`rec_insns`].
pub(crate) proof fn lemma_rec_len(saves: u32, n: int, k: int)
    ensures
        rec_insns(saves, n, k).len() >= 1,
        rec_insns(saves, n, k).last() == Insn::MovX6X2,
    decreases n - k,
{
    if !(k >= n || k >= 32) {
        lemma_rec_len(saves, n, k + 1);
    }
}

/// The record template's simulation: from `c` at `pc`, its words write the
/// record's slots `k..n` into `out` and set x6 to x2, touching nothing
/// else but x11.
pub(crate) proof fn lemma_rec(is: Seq<Insn>, c: Cm, mem: Mem, saves: u32, n: int, k: int, pc: int)
    requires
        0 <= k,
        n <= c.path.len(),
        c.m.x.len() == 32,
        c.out.len() == c.path.len(),
        c.path.len() <= 32,
        forall|r: int| 0 <= r < 32 ==> 0 <= #[trigger] c.m.x[r] < m64(),
        c.m.pc == pc,
        0 <= pc,
        pc + rec_insns(saves, n, k).len() <= is.len(),
        is.subrange(pc, pc + rec_insns(saves, n, k).len()) == rec_insns(saves, n, k),
    ensures
        exec_c(is, c, mem, rec_insns(saves, n, k).len() as nat) matches Some(d) && d.m.pc == pc + rec_insns(saves, n, k).len()
            && d.out == rec_out(c.path, n, saves, c.m.x[2] as usize, c.out, k) && d.path == c.path && d.m.x[6] == c.m.x[2]
            && d.m.x[2] == c.m.x[2] && d.m.fa == c.m.fa && d.m.fb == c.m.fb && d.m.x.len() == 32
            && (forall|r: int| 0 <= r < 32 && r != 6 && r != 11 ==> #[trigger] d.m.x[r] == c.m.x[r])
            && (forall|r: int| 0 <= r < 32 ==> 0 <= #[trigger] d.m.x[r] < m64()),
    decreases n - k,
{
    let ins = rec_insns(saves, n, k);
    assert(is[pc] == ins[0]);
    if k >= n || k >= 32 {
        lemma_step_mov_x6(c, mem);
        assert(0 <= c.m.x[2] < m64());
        assert(exec_c(is, c, mem, 1) == exec_c(is, step_c(c, is[pc], mem)->0, mem, 0));
        assert(rec_out(c.path, n, saves, c.m.x[2] as usize, c.out, k) =~= c.out);
    } else if bit(saves, k) {
        let tail = rec_insns(saves, n, k + 1);
        lemma_step_str_x2(c, 3, k as u32, mem);
        let c1 = step_c(c, ins[0], mem)->0;
        assert forall|q: int| 0 <= q < tail.len() implies is.subrange(pc + 1, pc + 1 + tail.len())[q] == tail[q] by {
            assert(ins[1 + q] == tail[q]);
            assert(is.subrange(pc, pc + ins.len())[1 + q] == is[pc + 1 + q]);
        }
        assert(is.subrange(pc + 1, pc + 1 + tail.len()) =~= tail);
        lemma_rec(is, c1, mem, saves, n, k + 1, pc + 1);
        lemma_exec_split(is, c, mem, 1, tail.len() as nat);
        assert(rec_out(c1.path, n, saves, c1.m.x[2] as usize, c1.out, k + 1) =~= rec_out(
            c.path,
            n,
            saves,
            c.m.x[2] as usize,
            c.out,
            k,
        ));
    } else {
        let tail = rec_insns(saves, n, k + 1);
        lemma_step_ldr_slot(c, k as u32, mem);
        let c1 = step_c(c, ins[0], mem)->0;
        let c2 = step_c(c1, ins[1], mem)->0;
        lemma_step_str_slot(c1, k as u32, mem);
        assert(is[pc + 1] == ins[1]);
        assert(is.subrange(pc, pc + ins.len())[1] == is[pc + 1]);
        assert forall|q: int| 0 <= q < tail.len() implies is.subrange(pc + 2, pc + 2 + tail.len())[q] == tail[q] by {
            assert(ins[2 + q] == tail[q]);
            assert(is.subrange(pc, pc + ins.len())[2 + q] == is[pc + 2 + q]);
        }
        assert(is.subrange(pc + 2, pc + 2 + tail.len()) =~= tail);
        assert forall|r: int| 0 <= r < 32 implies 0 <= #[trigger] c2.m.x[r] < m64() by {
            assert(0 <= c.m.x[r] < m64());
        }
        lemma_rec(is, c2, mem, saves, n, k + 1, pc + 2);
        lemma_exec_split(is, c, mem, 1, (1 + tail.len()) as nat);
        lemma_exec_split(is, c1, mem, 1, tail.len() as nat);
        assert(rec_out(c2.path, n, saves, c2.m.x[2] as usize, c2.out, k + 1) =~= rec_out(
            c.path,
            n,
            saves,
            c.m.x[2] as usize,
            c.out,
            k,
        ));
    }
}

/// The 19-bit offset field of a branch at `from` to `to`.
pub(crate) open spec fn rel19(from: int, to: int) -> u32 {
    ((to - from) % 0x8_0000) as u32
}

/// A branch's 19-bit field reads back as the distance, within range.
pub(crate) proof fn lemma_rel19(from: int, to: int)
    requires
        -0x4_0000 <= to - from < 0x4_0000,
    ensures
        simm(rel19(from, to), 19) == to - from,
        rel19(from, to) < 0x8_0000,
{
    lemma_pow2();
    let d = to - from;
    if d < 0 {
        assert(d % 0x8_0000 == d + 0x8_0000);
    } else {
        assert(d % 0x8_0000 == d);
    }
}

/// The registers but x10 and x11, the flags aside, and the slot arrays are
/// as in `c`.
pub(crate) open spec fn kept(d: Cm, c: Cm) -> bool {
    &&& d.m.x.len() == 32
    &&& forall|r: int| 0 <= r < 32 && r != 10 && r != 11 ==> #[trigger] d.m.x[r] == c.m.x[r]
    &&& forall|r: int| 0 <= r < 32 ==> 0 <= #[trigger] d.m.x[r] < m64()
    &&& d.out == c.out
    &&& d.path == c.path
}

/// The code reaches `to` from `c` in some steps, with [`kept`] state.
pub(crate) open spec fn reach(is: Seq<Insn>, c: Cm, mem: Mem, to: int) -> bool {
    exists|k: nat| #[trigger] exec_c(is, c, mem, k) matches Some(d) && d.m.pc == to && kept(d, c)
}

/// What the templates need of a state: 64-bit registers, x1 the subject's
/// length, x2 at most it, and both slot arrays.
pub(crate) open spec fn sane(c: Cm, mem: Mem) -> bool {
    &&& c.m.x.len() == 32
    &&& forall|r: int| 0 <= r < 32 ==> 0 <= #[trigger] c.m.x[r] < m64()
    &&& c.m.x[1] == mem.subj.len()
    &&& c.m.x[2] <= c.m.x[1]
    &&& c.out.len() == mem.slots
    &&& c.path.len() == mem.slots
    &&& (mem.slots == 16 || mem.slots == 32)
}

/// `is` holds `t` at `q`.
pub(crate) open spec fn at_code(is: Seq<Insn>, q: int, t: Seq<Insn>) -> bool {
    &&& 0 <= q
    &&& q + t.len() <= is.len()
    &&& forall|j: int| 0 <= j < t.len() ==> #[trigger] is[q + j] == t[j]
}

/// `^` (LOOK_START): `cbnz x2, fail`.
pub(crate) open spec fn start_insns(q: int, fail: int) -> Seq<Insn> {
    seq![Insn::CbX2 { nz: true, imm: rel19(q, fail) }]
}

/// The `^` template: on to `q + 1` at the subject's start, else to `fail`.
pub(crate) proof fn lemma_start(is: Seq<Insn>, c: Cm, mem: Mem, q: int, fail: int)
    requires
        sane(c, mem),
        c.m.pc == q,
        at_code(is, q, start_insns(q, fail)),
        -0x4_0000 <= fail - q < 0x4_0000,
    ensures
        c.m.x[2] == 0 ==> reach(is, c, mem, q + 1),
        c.m.x[2] != 0 ==> reach(is, c, mem, fail),
{
    reveal(step_c);
    lemma_rel19(q, fail);
    reveal_with_fuel(exec_c, 2);
    assert(is[q + 0] == start_insns(q, fail)[0]);
    assert(q + 0 == q);
    let i = Insn::CbX2 { nz: true, imm: rel19(q, fail) };
    assert(is[c.m.pc] == i);
    assert(step(c.m, i, 0) is Some);
    assert(step_c(c, i, mem) is Some);
    let d = exec_c(is, c, mem, 1)->0;
    assert(exec_c(is, c, mem, 1) is Some);
    assert(kept(d, c));
}

/// One step of the code from `c`, when it takes one.
pub(crate) open spec fn one(is: Seq<Insn>, c: Cm, mem: Mem) -> Cm {
    step_c(c, is[c.m.pc], mem)->0
}

/// Reaching `to` from where `k` steps lead, with the state kept, is
/// reaching it from `c`.
pub(crate) proof fn lemma_reach_after(is: Seq<Insn>, c: Cm, d: Cm, mem: Mem, k: nat, to: int)
    requires
        exec_c(is, c, mem, k) == Some(d),
        kept(d, c),
        reach(is, d, mem, to),
    ensures
        reach(is, c, mem, to),
{
    let j = choose|j: nat| #[trigger] exec_c(is, d, mem, j) matches Some(e) && e.m.pc == to && kept(e, d);
    lemma_exec_split(is, c, mem, k, j);
    let e = exec_c(is, d, mem, j)->0;
    assert(kept(e, c));
    assert(exec_c(is, c, mem, k + j) matches Some(e2) && e2.m.pc == to && kept(e2, c));
}

/// Standing at `to` is reaching it.
pub(crate) proof fn lemma_reach_here(is: Seq<Insn>, c: Cm, mem: Mem)
    requires
        sane(c, mem),
    ensures
        reach(is, c, mem, c.m.pc),
{
    assert(exec_c(is, c, mem, 0) == Some(c));
}

/// `c` at instruction `pc`, its registers `x` and its flags `(fa, fb)`.
pub(crate) open spec fn mv(c: Cm, pc: int, x: Seq<int>, fa: int, fb: int) -> Cm {
    Cm { m: Mach { x, fa, fb, pc }, ..c }
}

/// The next step, when the code takes one: `k + 1` steps are `k` from it.
pub(crate) proof fn lemma_exec_one(is: Seq<Insn>, c: Cm, mem: Mem, k: nat)
    requires
        0 <= c.m.pc < is.len(),
        step_c(c, is[c.m.pc], mem) is Some,
    ensures
        exec_c(is, c, mem, k + 1) == exec_c(is, one(is, c, mem), mem, k),
{
    assert((k + 1) as nat - 1 == k);
}

/// `cbz x2` / `cbnz x2`.
pub(crate) proof fn lemma_s_cbx2(c: Cm, nz: bool, imm: u32, mem: Mem)
    requires
        c.m.x.len() == 32,
    ensures
        step_c(c, Insn::CbX2 { nz, imm }, mem) == Some(
            mv(c, if (c.m.x[2] != 0) == nz { c.m.pc + simm(imm, 19) } else { c.m.pc + 1 }, c.m.x, c.m.fa, c.m.fb),
        ),
{
    reveal(step_c);
}

/// `b.cond`.
pub(crate) proof fn lemma_s_bcond(c: Cm, cond: Cond, imm: u32, mem: Mem)
    requires
        c.m.x.len() == 32,
    ensures
        step_c(c, Insn::BCond { cond, imm }, mem) == Some(
            mv(
                c,
                if (match cond {
                    Cond::Eq => c.m.fa == c.m.fb,
                    Cond::Ne => c.m.fa != c.m.fb,
                    Cond::Hs => c.m.fa >= c.m.fb,
                    Cond::Lo => c.m.fa < c.m.fb,
                    Cond::Hi => c.m.fa > c.m.fb,
                    Cond::Ls => c.m.fa <= c.m.fb,
                }) {
                    c.m.pc + simm(imm, 19)
                } else {
                    c.m.pc + 1
                },
                c.m.x,
                c.m.fa,
                c.m.fb,
            ),
        ),
{
    reveal(step_c);
}

/// `cbz wR` / `cbnz wR`.
pub(crate) proof fn lemma_s_cbw(c: Cm, r: u32, nz: bool, imm: u32, mem: Mem)
    requires
        c.m.x.len() == 32,
        r == 8 || r == 10,
    ensures
        step_c(c, Insn::CbW { r, nz, imm }, mem) == Some(
            mv(c, if (w32(c.m.x[r as int]) != 0) == nz { c.m.pc + simm(imm, 19) } else { c.m.pc + 1 }, c.m.x, c.m.fa, c.m.fb),
        ),
{
    reveal(step_c);
}

/// `cbz x10` / `cbnz x10`.
pub(crate) proof fn lemma_s_cbx10(c: Cm, nz: bool, imm: u32, mem: Mem)
    requires
        c.m.x.len() == 32,
    ensures
        step_c(c, Insn::CbX { r: 10, nz, imm }, mem) == Some(
            mv(c, if (c.m.x[10] != 0) == nz { c.m.pc + simm(imm, 19) } else { c.m.pc + 1 }, c.m.x, c.m.fa, c.m.fb),
        ),
{
    reveal(step_c);
}

/// `b`.
pub(crate) proof fn lemma_s_b(c: Cm, imm: u32, mem: Mem)
    requires
        c.m.x.len() == 32,
    ensures
        step_c(c, Insn::B { imm }, mem) == Some(mv(c, c.m.pc + simm(imm, 26), c.m.x, c.m.fa, c.m.fb)),
{
    reveal(step_c);
}

/// `cmp x2, x1`.
pub(crate) proof fn lemma_s_cmp_len(c: Cm, mem: Mem)
    requires
        c.m.x.len() == 32,
    ensures
        step_c(c, Insn::CmpX2X1, mem) == Some(mv(c, c.m.pc + 1, c.m.x, c.m.x[2], c.m.x[1])),
{
    reveal(step_c);
}

/// `cmp wN, #imm`.
pub(crate) proof fn lemma_s_cmp_imm(c: Cm, n: u32, imm: u32, mem: Mem)
    requires
        c.m.x.len() == 32,
    ensures
        step_c(c, Insn::CmpImm { n, imm }, mem) == Some(mv(c, c.m.pc + 1, c.m.x, w32(c.m.x[n as int]), imm as int)),
{
    reveal(step_c);
}

/// `cmp w10, w11`.
pub(crate) proof fn lemma_s_cmp_w(c: Cm, mem: Mem)
    requires
        c.m.x.len() == 32,
    ensures
        step_c(c, Insn::CmpW10W11, mem) == Some(mv(c, c.m.pc + 1, c.m.x, w32(c.m.x[10]), w32(c.m.x[11]))),
{
    reveal(step_c);
}

/// `sub xT, x2, #1` at a position above 0.
pub(crate) proof fn lemma_s_sub(c: Cm, t: u32, mem: Mem)
    requires
        c.m.x.len() == 32,
        0 < c.m.x[2] < m64(),
    ensures
        step_c(c, Insn::SubX2 { t }, mem) == Some(mv(c, c.m.pc + 1, c.m.x.update(t as int, c.m.x[2] - 1), c.m.fa, c.m.fb)),
{
    reveal(step_c);
}

/// `ldrb wT, [x0, xM]`: the subject's unit.
pub(crate) proof fn lemma_s_ldrb_subj(c: Cm, t: u32, m: u32, mem: Mem)
    requires
        c.m.x.len() == 32,
    ensures
        step_c(c, Insn::LdrbSubject { t, m }, mem) == Some(
            mv(c, c.m.pc + 1, c.m.x.update(t as int, mem.subj[c.m.x[m as int]] as int), c.m.fa, c.m.fb),
        ),
{
    reveal(step_c);
}

/// `ldrb wT, [xB, xT]`: a table's entry.
pub(crate) proof fn lemma_s_ldrb_tab(c: Cm, t: u32, b: u32, mem: Mem)
    requires
        c.m.x.len() == 32,
    ensures
        step_c(c, Insn::LdrbTable { t, b }, mem) == Some(
            mv(
                c,
                c.m.pc + 1,
                c.m.x.update(t as int, if b == 5 { mem.cls[c.m.x[t as int]] as int } else { mem.wtab[c.m.x[t as int]] as int }),
                c.m.fa,
                c.m.fb,
            ),
        ),
{
    reveal(step_c);
}

/// `movz wT, #imm`.
pub(crate) proof fn lemma_s_movz(c: Cm, t: u32, imm: u32, mem: Mem)
    requires
        c.m.x.len() == 32,
    ensures
        step_c(c, Insn::Movz { t, imm }, mem) == Some(mv(c, c.m.pc + 1, c.m.x.update(t as int, imm as int), c.m.fa, c.m.fb)),
{
    reveal(step_c);
}

/// `add x2, x2, #1` below the subject's end.
pub(crate) proof fn lemma_s_add(c: Cm, mem: Mem)
    requires
        c.m.x.len() == 32,
        0 <= c.m.x[2] < c.m.x[1] < m64(),
    ensures
        step_c(c, Insn::AddX2, mem) == Some(mv(c, c.m.pc + 1, c.m.x.update(2, c.m.x[2] + 1), c.m.fa, c.m.fb)),
{
    reveal(step_c);
}

/// `mov x0, x6`.
pub(crate) proof fn lemma_s_mov_x0(c: Cm, mem: Mem)
    requires
        c.m.x.len() == 32,
    ensures
        step_c(c, Insn::MovX0X6, mem) == Some(mv(c, c.m.pc + 1, c.m.x.update(0, c.m.x[6]), c.m.fa, c.m.fb)),
{
    reveal(step_c);
}

/// `ret`: the run ends.
pub(crate) proof fn lemma_s_ret(c: Cm, mem: Mem)
    ensures
        step_c(c, Insn::Ret, mem) is None,
{
    reveal(step_c);
}

/// `$` (LOOK_END): `cmp x2, x1; b.ne fail`.
pub(crate) open spec fn end_insns(q: int, fail: int) -> Seq<Insn> {
    seq![Insn::CmpX2X1, Insn::BCond { cond: Cond::Ne, imm: rel19(q + 1, fail) }]
}

/// The `$` template: on to `q + 2` at the subject's end, else to `fail`.
pub(crate) proof fn lemma_end(is: Seq<Insn>, c: Cm, mem: Mem, q: int, fail: int)
    requires
        sane(c, mem),
        c.m.pc == q,
        at_code(is, q, end_insns(q, fail)),
        -0x4_0000 <= fail - (q + 1) < 0x4_0000,
    ensures
        c.m.x[2] == c.m.x[1] ==> reach(is, c, mem, q + 2),
        c.m.x[2] != c.m.x[1] ==> reach(is, c, mem, fail),
{
    lemma_rel19(q + 1, fail);
    let t = end_insns(q, fail);
    assert(is[q + 0] == t[0] && q + 0 == q);
    assert(is[q + 1] == t[1]);
    lemma_s_cmp_len(c, mem);
    let c1 = one(is, c, mem);
    lemma_s_bcond(c1, Cond::Ne, rel19(q + 1, fail), mem);
    let c2 = one(is, c1, mem);
    lemma_exec_one(is, c, mem, 1);
    lemma_exec_one(is, c1, mem, 0);
    assert(exec_c(is, c, mem, 2) == Some(c2));
    assert(kept(c2, c));
}

/// The start of a line (LOOK_START_LINE): `cbz x2, ok; sub x10, x2, #1;
/// ldrb w10, [x0, x10]; cmp w10, #nl; b.ne fail; ok:`.
pub(crate) open spec fn sline_insns(q: int, nl: u8, fail: int) -> Seq<Insn> {
    seq![
        Insn::CbX2 { nz: false, imm: rel19(q, q + 5) },
        Insn::SubX2 { t: 10 },
        Insn::LdrbSubject { t: 10, m: 10 },
        Insn::CmpImm { n: 10, imm: nl as u32 },
        Insn::BCond { cond: Cond::Ne, imm: rel19(q + 4, fail) },
    ]
}

/// The start-of-line template: on to `q + 5` where the look holds, else
/// to `fail`.
pub(crate) proof fn lemma_sline(is: Seq<Insn>, c: Cm, mem: Mem, q: int, nl: u8, fail: int)
    requires
        sane(c, mem),
        c.m.pc == q,
        at_code(is, q, sline_insns(q, nl, fail)),
        -0x4_0000 <= fail - (q + 4) < 0x4_0000,
    ensures
        ({
            let x2 = c.m.x[2];
            let ok = x2 == 0 || mem.subj[x2 - 1] == nl;
            &&& ok ==> reach(is, c, mem, q + 5)
            &&& !ok ==> reach(is, c, mem, fail)
        }),
{
    lemma_rel19(q, q + 5);
    lemma_rel19(q + 4, fail);
    let t = sline_insns(q, nl, fail);
    assert(is[q + 0] == t[0] && q + 0 == q);
    assert(is[q + 1] == t[1] && is[q + 2] == t[2] && is[q + 3] == t[3] && is[q + 4] == t[4]);
    assert(0 <= c.m.x[2] < m64());
    lemma_s_cbx2(c, false, rel19(q, q + 5), mem);
    let c1 = one(is, c, mem);
    lemma_exec_one(is, c, mem, 0);
    if c.m.x[2] == 0 {
        assert(kept(c1, c));
    } else {
        lemma_s_sub(c1, 10, mem);
        let c2 = one(is, c1, mem);
        lemma_s_ldrb_subj(c2, 10, 10, mem);
        let c3 = one(is, c2, mem);
        lemma_s_cmp_imm(c3, 10, nl as u32, mem);
        let c4 = one(is, c3, mem);
        lemma_s_bcond(c4, Cond::Ne, rel19(q + 4, fail), mem);
        let c5 = one(is, c4, mem);
        lemma_exec_one(is, c, mem, 4);
        lemma_exec_one(is, c1, mem, 3);
        lemma_exec_one(is, c2, mem, 2);
        lemma_exec_one(is, c3, mem, 1);
        lemma_exec_one(is, c4, mem, 0);
        assert(exec_c(is, c, mem, 5) == Some(c5));
        assert(w32(c3.m.x[10]) == mem.subj[c.m.x[2] - 1] as int);
        assert forall|r: int| 0 <= r < 32 implies 0 <= #[trigger] c5.m.x[r] < m64() by {
            assert(0 <= c.m.x[r] < m64());
        }
        assert(kept(c5, c));
    }
}

/// The end of a line (LOOK_END_LINE): `cmp x2, x1; b.hs ok; ldrb w10,
/// [x0, x2]; cmp w10, #nl; b.ne fail; ok:`.
pub(crate) open spec fn eline_insns(q: int, nl: u8, fail: int) -> Seq<Insn> {
    seq![
        Insn::CmpX2X1,
        Insn::BCond { cond: Cond::Hs, imm: rel19(q + 1, q + 5) },
        Insn::LdrbSubject { t: 10, m: 2 },
        Insn::CmpImm { n: 10, imm: nl as u32 },
        Insn::BCond { cond: Cond::Ne, imm: rel19(q + 4, fail) },
    ]
}

/// The end-of-line template: on to `q + 5` where the look holds, else to
/// `fail`.
pub(crate) proof fn lemma_eline(is: Seq<Insn>, c: Cm, mem: Mem, q: int, nl: u8, fail: int)
    requires
        sane(c, mem),
        c.m.pc == q,
        at_code(is, q, eline_insns(q, nl, fail)),
        -0x4_0000 <= fail - (q + 4) < 0x4_0000,
    ensures
        ({
            let x2 = c.m.x[2];
            let ok = x2 == mem.subj.len() || mem.subj[x2] == nl;
            &&& ok ==> reach(is, c, mem, q + 5)
            &&& !ok ==> reach(is, c, mem, fail)
        }),
{
    lemma_rel19(q + 1, q + 5);
    lemma_rel19(q + 4, fail);
    let t = eline_insns(q, nl, fail);
    assert(is[q + 0] == t[0] && q + 0 == q);
    assert(is[q + 1] == t[1] && is[q + 2] == t[2] && is[q + 3] == t[3] && is[q + 4] == t[4]);
    lemma_s_cmp_len(c, mem);
    let c1 = one(is, c, mem);
    lemma_s_bcond(c1, Cond::Hs, rel19(q + 1, q + 5), mem);
    let c2 = one(is, c1, mem);
    lemma_exec_one(is, c, mem, 1);
    lemma_exec_one(is, c1, mem, 0);
    if c.m.x[2] >= c.m.x[1] {
        assert(exec_c(is, c, mem, 2) == Some(c2));
        assert(kept(c2, c));
    } else {
        lemma_s_ldrb_subj(c2, 10, 2, mem);
        let c3 = one(is, c2, mem);
        lemma_s_cmp_imm(c3, 10, nl as u32, mem);
        let c4 = one(is, c3, mem);
        lemma_s_bcond(c4, Cond::Ne, rel19(q + 4, fail), mem);
        let c5 = one(is, c4, mem);
        lemma_exec_one(is, c, mem, 4);
        lemma_exec_one(is, c1, mem, 3);
        lemma_exec_one(is, c2, mem, 2);
        lemma_exec_one(is, c3, mem, 1);
        lemma_exec_one(is, c4, mem, 0);
        assert(exec_c(is, c, mem, 5) == Some(c5));
        assert(w32(c3.m.x[10]) == mem.subj[c.m.x[2]] as int);
        assert forall|r: int| 0 <= r < 32 implies 0 <= #[trigger] c5.m.x[r] < m64() by {
            assert(0 <= c.m.x[r] < m64());
        }
        assert(kept(c5, c));
    }
}

/// The word table's first 256 entries: 1 for a word unit, else 0 (the
/// ABI's `CODE_DATA`, which x7 points to).
pub(crate) open spec fn wtab_ok(mem: Mem) -> bool {
    &&& mem.wtab.len() >= 256
    &&& forall|b: int| 0 <= b < 256 ==> #[trigger] mem.wtab[b] == (if is_word_spec(b as u8) { 1u8 } else { 0u8 })
}

/// Whether the unit before and the unit at `at` are word units.
pub(crate) open spec fn word_before(s: Seq<u8>, at: int) -> bool {
    at > 0 && is_word_spec(s[at - 1])
}

/// Whether the unit at `at` is a word unit.
pub(crate) open spec fn word_after(s: Seq<u8>, at: int) -> bool {
    at < s.len() && is_word_spec(s[at])
}

/// 1 for true, 0 for false.
pub(crate) open spec fn b01(b: bool) -> int {
    if b {
        1
    } else {
        0
    }
}

/// `\b` / `\B`'s first part: `movz w10, #0; cbz x2, before; sub x10, x2,
/// #1; ldrb w10, [x0, x10]; ldrb w10, [x7, x10]; before:`.
pub(crate) open spec fn wbefore_insns(q: int) -> Seq<Insn> {
    seq![
        Insn::Movz { t: 10, imm: 0 },
        Insn::CbX2 { nz: false, imm: rel19(q + 1, q + 5) },
        Insn::SubX2 { t: 10 },
        Insn::LdrbSubject { t: 10, m: 10 },
        Insn::LdrbTable { t: 10, b: 7 },
    ]
}

/// The code reaches `to` from `c` with x10 `v` and the state but x11
/// kept.
pub(crate) open spec fn reach10(is: Seq<Insn>, c: Cm, mem: Mem, to: int, v: int) -> bool {
    exists|k: nat| #[trigger] exec_c(is, c, mem, k) matches Some(d) && d.m.pc == to && kept(d, c) && d.m.x[10] == v
        && d.m.x[11] == c.m.x[11]
}

/// The first part: x10 is whether the unit before is a word unit.
pub(crate) proof fn lemma_wbefore(is: Seq<Insn>, c: Cm, mem: Mem, q: int)
    requires
        sane(c, mem),
        wtab_ok(mem),
        c.m.pc == q,
        at_code(is, q, wbefore_insns(q)),
    ensures
        reach10(is, c, mem, q + 5, b01(word_before(mem.subj, c.m.x[2]))),
{
    lemma_rel19(q + 1, q + 5);
    let t = wbefore_insns(q);
    assert(is[q + 0] == t[0] && q + 0 == q);
    assert(is[q + 1] == t[1] && is[q + 2] == t[2] && is[q + 3] == t[3] && is[q + 4] == t[4]);
    assert(0 <= c.m.x[2] < m64());
    lemma_s_movz(c, 10, 0, mem);
    let c1 = one(is, c, mem);
    lemma_s_cbx2(c1, false, rel19(q + 1, q + 5), mem);
    let c2 = one(is, c1, mem);
    lemma_exec_one(is, c, mem, 1);
    lemma_exec_one(is, c1, mem, 0);
    if c.m.x[2] == 0 {
        assert(exec_c(is, c, mem, 2) == Some(c2));
        assert forall|r: int| 0 <= r < 32 implies 0 <= #[trigger] c2.m.x[r] < m64() by {
            assert(0 <= c.m.x[r] < m64());
        }
        assert(kept(c2, c));
    } else {
        lemma_s_sub(c2, 10, mem);
        let c3 = one(is, c2, mem);
        lemma_s_ldrb_subj(c3, 10, 10, mem);
        let c4 = one(is, c3, mem);
        lemma_s_ldrb_tab(c4, 10, 7, mem);
        let c5 = one(is, c4, mem);
        lemma_exec_one(is, c, mem, 4);
        lemma_exec_one(is, c1, mem, 3);
        lemma_exec_one(is, c2, mem, 2);
        lemma_exec_one(is, c3, mem, 1);
        lemma_exec_one(is, c4, mem, 0);
        assert(exec_c(is, c, mem, 5) == Some(c5));
        let u = mem.subj[c.m.x[2] - 1];
        assert(c4.m.x[10] == u as int);
        assert(mem.wtab[u as int] == (if is_word_spec(u) { 1u8 } else { 0u8 }));
        assert forall|r: int| 0 <= r < 32 implies 0 <= #[trigger] c5.m.x[r] < m64() by {
            assert(0 <= c.m.x[r] < m64());
        }
        assert(kept(c5, c));
    }
}

/// `\b` / `\B`'s second part: `movz w11, #0; cmp x2, x1; b.hs after; ldrb
/// w11, [x0, x2]; ldrb w11, [x7, x11]; after:`.
pub(crate) open spec fn wafter_insns(q: int) -> Seq<Insn> {
    seq![
        Insn::Movz { t: 11, imm: 0 },
        Insn::CmpX2X1,
        Insn::BCond { cond: Cond::Hs, imm: rel19(q + 2, q + 5) },
        Insn::LdrbSubject { t: 11, m: 2 },
        Insn::LdrbTable { t: 11, b: 7 },
    ]
}

/// The code reaches `to` from `c` with x11 `v` and the state but the flags
/// kept, x10 among it.
pub(crate) open spec fn reach11(is: Seq<Insn>, c: Cm, mem: Mem, to: int, v: int) -> bool {
    exists|k: nat| #[trigger] exec_c(is, c, mem, k) matches Some(d) && d.m.pc == to && kept(d, c) && d.m.x[11] == v
        && d.m.x[10] == c.m.x[10]
}

/// The second part: x11 is whether the unit at the position is a word
/// unit.
pub(crate) proof fn lemma_wafter(is: Seq<Insn>, c: Cm, mem: Mem, q: int)
    requires
        sane(c, mem),
        wtab_ok(mem),
        c.m.pc == q,
        at_code(is, q, wafter_insns(q)),
    ensures
        reach11(is, c, mem, q + 5, b01(word_after(mem.subj, c.m.x[2]))),
{
    lemma_rel19(q + 2, q + 5);
    let t = wafter_insns(q);
    assert(is[q + 0] == t[0] && q + 0 == q);
    assert(is[q + 1] == t[1] && is[q + 2] == t[2] && is[q + 3] == t[3] && is[q + 4] == t[4]);
    lemma_s_movz(c, 11, 0, mem);
    let c1 = one(is, c, mem);
    lemma_s_cmp_len(c1, mem);
    let c2 = one(is, c1, mem);
    lemma_s_bcond(c2, Cond::Hs, rel19(q + 2, q + 5), mem);
    let c3 = one(is, c2, mem);
    lemma_exec_one(is, c, mem, 2);
    lemma_exec_one(is, c1, mem, 1);
    lemma_exec_one(is, c2, mem, 0);
    if c.m.x[2] >= c.m.x[1] {
        assert(exec_c(is, c, mem, 3) == Some(c3));
        assert forall|r: int| 0 <= r < 32 implies 0 <= #[trigger] c3.m.x[r] < m64() by {
            assert(0 <= c.m.x[r] < m64());
        }
        assert(kept(c3, c));
    } else {
        lemma_s_ldrb_subj(c3, 11, 2, mem);
        let c4 = one(is, c3, mem);
        lemma_s_ldrb_tab(c4, 11, 7, mem);
        let c5 = one(is, c4, mem);
        lemma_exec_one(is, c, mem, 4);
        lemma_exec_one(is, c1, mem, 3);
        lemma_exec_one(is, c2, mem, 2);
        lemma_exec_one(is, c3, mem, 1);
        lemma_exec_one(is, c4, mem, 0);
        assert(exec_c(is, c, mem, 5) == Some(c5));
        let u = mem.subj[c.m.x[2]];
        assert(c4.m.x[11] == u as int);
        assert(mem.wtab[u as int] == (if is_word_spec(u) { 1u8 } else { 0u8 }));
        assert forall|r: int| 0 <= r < 32 implies 0 <= #[trigger] c5.m.x[r] < m64() by {
            assert(0 <= c.m.x[r] < m64());
        }
        assert(kept(c5, c));
    }
}

/// Where the class dispatch from `pc` leads for class `c` (in w9), with the
/// last compare's operands `(fa, fb)`: it follows `cmp w9, #imm`, `b.cond`
/// and `b`, and stops at the first other instruction. `None` when it runs
/// past `fuel` steps or leaves the code.
pub(crate) open spec fn walk(is: Seq<Insn>, pc: int, c: int, fa: int, fb: int, fuel: nat) -> Option<int>
    decreases fuel,
{
    if fuel == 0 || !(0 <= pc < is.len()) {
        None
    } else {
        match is[pc] {
            Insn::CmpImm { n, imm } => if n == 9 {
                walk(is, pc + 1, c, c, imm as int, (fuel - 1) as nat)
            } else {
                Some(pc)
            },
            Insn::BCond { cond, imm } => {
                let tk = match cond {
                    Cond::Eq => fa == fb,
                    Cond::Ne => fa != fb,
                    Cond::Hs => fa >= fb,
                    Cond::Lo => fa < fb,
                    Cond::Hi => fa > fb,
                    Cond::Ls => fa <= fb,
                };
                walk(is, if tk { pc + simm(imm, 19) } else { pc + 1 }, c, fa, fb, (fuel - 1) as nat)
            },
            Insn::B { imm } => walk(is, pc + simm(imm, 26), c, fa, fb, (fuel - 1) as nat),
            _ => Some(pc),
        }
    }
}

/// The dispatch's simulation: from `d` at `pc` with w9 the class `c` and
/// flags `(fa, fb)`, the code reaches where [`walk`] says, with the state
/// kept (only the flags change).
pub(crate) proof fn lemma_walk(is: Seq<Insn>, d: Cm, mem: Mem, c: int, fuel: nat)
    requires
        sane(d, mem),
        w32(d.m.x[9]) == c,
        walk(is, d.m.pc, c, d.m.fa, d.m.fb, fuel) is Some,
    ensures
        reach(is, d, mem, walk(is, d.m.pc, c, d.m.fa, d.m.fb, fuel)->0),
    decreases fuel,
{
    let pc = d.m.pc;
    match is[pc] {
        Insn::CmpImm { n, imm } => {
            if n == 9 {
                lemma_s_cmp_imm(d, n, imm, mem);
                let d1 = one(is, d, mem);
                lemma_walk(is, d1, mem, c, (fuel - 1) as nat);
                lemma_exec_one(is, d, mem, 0);
                lemma_reach_after(is, d, d1, mem, 1, walk(is, pc, c, d.m.fa, d.m.fb, fuel)->0);
            } else {
                lemma_reach_here(is, d, mem);
            }
        },
        Insn::BCond { cond, imm } => {
            lemma_s_bcond(d, cond, imm, mem);
            let d1 = one(is, d, mem);
            lemma_walk(is, d1, mem, c, (fuel - 1) as nat);
            lemma_exec_one(is, d, mem, 0);
            lemma_reach_after(is, d, d1, mem, 1, walk(is, pc, c, d.m.fa, d.m.fb, fuel)->0);
        },
        Insn::B { imm } => {
            lemma_s_b(d, imm, mem);
            let d1 = one(is, d, mem);
            lemma_walk(is, d1, mem, c, (fuel - 1) as nat);
            lemma_exec_one(is, d, mem, 0);
            lemma_reach_after(is, d, d1, mem, 1, walk(is, pc, c, d.m.fa, d.m.fb, fuel)->0);
        },
        _ => {
            lemma_reach_here(is, d, mem);
        },
    }
}

/// A witness of [`reach`]: the steps and the state they lead to.
pub(crate) proof fn reach_get(is: Seq<Insn>, c: Cm, mem: Mem, to: int) -> (r: (nat, Cm))
    requires
        reach(is, c, mem, to),
    ensures
        exec_c(is, c, mem, r.0) == Some(r.1),
        r.1.m.pc == to,
        kept(r.1, c),
{
    let k = choose|k: nat| #[trigger] exec_c(is, c, mem, k) matches Some(d) && d.m.pc == to && kept(d, c);
    (k, exec_c(is, c, mem, k)->0)
}

/// A kept state of a sane one is sane.
pub(crate) proof fn lemma_kept_sane(d: Cm, c: Cm, mem: Mem)
    requires
        sane(c, mem),
        kept(d, c),
    ensures
        sane(d, mem),
{
    assert(d.m.x[1] == c.m.x[1] && d.m.x[2] == c.m.x[2]);
}

/// Reaching `mid` and then, from there, `to`, reaches `to`.
pub(crate) proof fn lemma_reach_then(is: Seq<Insn>, c: Cm, d: Cm, mem: Mem, k: nat, to: int)
    requires
        exec_c(is, c, mem, k) == Some(d),
        kept(d, c),
        reach(is, d, mem, to),
    ensures
        reach(is, c, mem, to),
{
    lemma_reach_after(is, c, d, mem, k, to);
}

/// `\b` / `\B`'s compare: `cmp w10, w11`, then `b.eq fail` for `\b` and
/// `b.ne fail` for `\B`.
pub(crate) open spec fn wcmp_insns(q: int, lk: u8, fail: int) -> Seq<Insn> {
    let a = seq![Insn::CmpW10W11];
    let b = if lk & 16 != 0 {
        seq![Insn::BCond { cond: Cond::Eq, imm: rel19(q + 1, fail) }]
    } else {
        seq![]
    };
    let c = if lk & 32 != 0 {
        seq![Insn::BCond { cond: Cond::Ne, imm: rel19(q + 1 + b.len(), fail) }]
    } else {
        seq![]
    };
    a + b + c
}

/// The compare: with x10 and x11 the two sides' word flags, on to the end
/// when the boundary looks hold, else to `fail`.
pub(crate) proof fn lemma_wcmp(is: Seq<Insn>, c: Cm, mem: Mem, q: int, lk: u8, fail: int, bf: bool, af: bool)
    requires
        sane(c, mem),
        c.m.pc == q,
        c.m.x[10] == b01(bf),
        c.m.x[11] == b01(af),
        at_code(is, q, wcmp_insns(q, lk, fail)),
        -0x4_0000 <= fail - (q + 2) < 0x4_0000,
        -0x4_0000 <= fail - (q + 1) < 0x4_0000,
    ensures
        ({
            let ok = (lk & 16 != 0 ==> bf != af) && (lk & 32 != 0 ==> bf == af);
            &&& ok ==> reach(is, c, mem, q + wcmp_insns(q, lk, fail).len())
            &&& !ok ==> reach(is, c, mem, fail)
        }),
{
    let t = wcmp_insns(q, lk, fail);
    let e = if lk & 16 != 0 { 1int } else { 0int };
    lemma_rel19(q + 1, fail);
    lemma_rel19(q + 1 + e, fail);
    assert(is[q + 0] == t[0] && q + 0 == q);
    lemma_s_cmp_w(c, mem);
    let c1 = one(is, c, mem);
    lemma_exec_one(is, c, mem, 0);
    assert(c1.m.fa == b01(bf) && c1.m.fb == b01(af));
    assert(kept(c1, c));
    if lk & 16 != 0 {
        assert(is[q + 1] == t[1]);
        lemma_s_bcond(c1, Cond::Eq, rel19(q + 1, fail), mem);
        let c2 = one(is, c1, mem);
        lemma_exec_one(is, c, mem, 1);
        lemma_exec_one(is, c1, mem, 0);
        assert(kept(c2, c));
        if bf != af && lk & 32 != 0 {
            assert(is[q + 2] == t[2]);
            lemma_s_bcond(c2, Cond::Ne, rel19(q + 2, fail), mem);
            let c3 = one(is, c2, mem);
            lemma_exec_one(is, c, mem, 2);
            lemma_exec_one(is, c1, mem, 1);
            lemma_exec_one(is, c2, mem, 0);
            assert(exec_c(is, c, mem, 3) == Some(c3));
            assert(kept(c3, c));
        } else {
            assert(exec_c(is, c, mem, 2) == Some(c2));
        }
    } else if lk & 32 != 0 {
        assert(is[q + 1] == t[1]);
        lemma_s_bcond(c1, Cond::Ne, rel19(q + 1, fail), mem);
        let c2 = one(is, c1, mem);
        lemma_exec_one(is, c, mem, 1);
        lemma_exec_one(is, c1, mem, 0);
        assert(exec_c(is, c, mem, 2) == Some(c2));
        assert(kept(c2, c));
    } else {
        assert(exec_c(is, c, mem, 1) == Some(c1));
    }
}

/// Code holding `a + b` at `q` holds `a` at `q` and `b` after it.
pub(crate) proof fn lemma_at_code_split(is: Seq<Insn>, q: int, a: Seq<Insn>, b: Seq<Insn>)
    requires
        at_code(is, q, a + b),
    ensures
        at_code(is, q, a),
        at_code(is, q + a.len(), b),
{
    assert forall|j: int| 0 <= j < a.len() implies #[trigger] is[q + j] == a[j] by {
        assert((a + b)[j] == a[j]);
    }
    assert forall|j: int| 0 <= j < b.len() implies #[trigger] is[q + a.len() + j] == b[j] by {
        assert((a + b)[a.len() + j] == b[j]);
        assert(is[q + (a.len() + j)] == (a + b)[a.len() + j]);
        assert(q + (a.len() + j) == q + a.len() + j);
    }
}

/// The word boundary looks' template: both halves and the compare.
pub(crate) open spec fn word_insns(q: int, lk: u8, fail: int) -> Seq<Insn> {
    wbefore_insns(q) + wafter_insns(q + 5) + wcmp_insns(q + 10, lk, fail)
}

/// The word boundary template: on to its end when `\b` and `\B` in `lk`
/// hold, else to `fail`.
pub(crate) proof fn lemma_word(is: Seq<Insn>, c: Cm, mem: Mem, q: int, lk: u8, fail: int)
    requires
        sane(c, mem),
        wtab_ok(mem),
        c.m.pc == q,
        at_code(is, q, word_insns(q, lk, fail)),
        -0x3_0000 <= fail - q < 0x3_0000,
    ensures
        ({
            let bf = word_before(mem.subj, c.m.x[2]);
            let af = word_after(mem.subj, c.m.x[2]);
            let ok = (lk & 16 != 0 ==> bf != af) && (lk & 32 != 0 ==> bf == af);
            &&& ok ==> reach(is, c, mem, q + word_insns(q, lk, fail).len())
            &&& !ok ==> reach(is, c, mem, fail)
        }),
{
    let bf = word_before(mem.subj, c.m.x[2]);
    let af = word_after(mem.subj, c.m.x[2]);
    let t1 = wbefore_insns(q);
    let t2 = wafter_insns(q + 5);
    let t3 = wcmp_insns(q + 10, lk, fail);
    lemma_at_code_split(is, q, t1 + t2, t3);
    lemma_at_code_split(is, q, t1, t2);
    lemma_wbefore(is, c, mem, q);
    let (k1, d1) = reach10_get(is, c, mem, q + 5, b01(bf));
    lemma_kept_sane(d1, c, mem);
    lemma_wafter(is, d1, mem, q + 5);
    let (k2, d2) = reach11_get(is, d1, mem, q + 10, b01(af));
    lemma_kept_sane(d2, d1, mem);
    assert(d2.m.x[10] == b01(bf));
    lemma_wcmp(is, d2, mem, q + 10, lk, fail, bf, af);
    lemma_exec_split(is, c, mem, k1, k2);
    assert(kept(d2, c));
    let ok = (lk & 16 != 0 ==> bf != af) && (lk & 32 != 0 ==> bf == af);
    if ok {
        lemma_reach_then(is, c, d2, mem, k1 + k2, q + word_insns(q, lk, fail).len());
    } else {
        lemma_reach_then(is, c, d2, mem, k1 + k2, fail);
    }
}

/// A witness of [`reach10`].
pub(crate) proof fn reach10_get(is: Seq<Insn>, c: Cm, mem: Mem, to: int, v: int) -> (r: (nat, Cm))
    requires
        reach10(is, c, mem, to, v),
    ensures
        exec_c(is, c, mem, r.0) == Some(r.1),
        r.1.m.pc == to,
        kept(r.1, c),
        r.1.m.x[10] == v,
        r.1.m.x[11] == c.m.x[11],
{
    let k = choose|k: nat| #[trigger] exec_c(is, c, mem, k) matches Some(d) && d.m.pc == to && kept(d, c) && d.m.x[10] == v
        && d.m.x[11] == c.m.x[11];
    (k, exec_c(is, c, mem, k)->0)
}

/// A witness of [`reach11`].
pub(crate) proof fn reach11_get(is: Seq<Insn>, c: Cm, mem: Mem, to: int, v: int) -> (r: (nat, Cm))
    requires
        reach11(is, c, mem, to, v),
    ensures
        exec_c(is, c, mem, r.0) == Some(r.1),
        r.1.m.pc == to,
        kept(r.1, c),
        r.1.m.x[11] == v,
        r.1.m.x[10] == c.m.x[10],
{
    let k = choose|k: nat| #[trigger] exec_c(is, c, mem, k) matches Some(d) && d.m.pc == to && kept(d, c) && d.m.x[11] == v
        && d.m.x[10] == c.m.x[10];
    (k, exec_c(is, c, mem, k)->0)
}

/// A look's part of the looks template, if `lk` has it.
pub(crate) open spec fn part(has: bool, t: Seq<Insn>) -> Seq<Insn> {
    if has {
        t
    } else {
        seq![]
    }
}

/// The looks template (a64 `looks`) at `q` for `lk`, branching to `fail`:
/// `^`, `$`, the start and end of a line, then the word boundary looks,
/// each where `lk` has it.
pub(crate) open spec fn looks_insns(lk: u8, nl: u8, q: int, fail: int) -> Seq<Insn> {
    let s1 = part(lk & 1 != 0, start_insns(q, fail));
    let q1 = q + s1.len();
    let s2 = part(lk & 2 != 0, end_insns(q1, fail));
    let q2 = q1 + s2.len();
    let s3 = part(lk & 4 != 0, sline_insns(q2, nl, fail));
    let q3 = q2 + s3.len();
    let s4 = part(lk & 8 != 0, eline_insns(q3, nl, fail));
    let q4 = q3 + s4.len();
    let s5 = part(lk & 48 != 0, word_insns(q4, lk, fail));
    s1 + s2 + s3 + s4 + s5
}

/// The looks template's simulation: on to its end when [`looks_spec`]
/// holds at x2, else to `fail`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_looks(is: Seq<Insn>, c: Cm, mem: Mem, lk: u8, nl: u8, q: int, fail: int)
    requires
        sane(c, mem),
        wtab_ok(mem),
        c.m.pc == q,
        at_code(is, q, looks_insns(lk, nl, q, fail)),
        -0x2_0000 <= fail - q < 0x2_0000,
    ensures
        looks_spec(lk, mem.subj, c.m.x[2], nl) ==> reach(is, c, mem, q + looks_insns(lk, nl, q, fail).len()),
        !looks_spec(lk, mem.subj, c.m.x[2], nl) ==> reach(is, c, mem, fail),
{
    let x2 = c.m.x[2];
    let s = mem.subj;
    let s1 = part(lk & 1 != 0, start_insns(q, fail));
    let q1 = q + s1.len();
    let s2 = part(lk & 2 != 0, end_insns(q1, fail));
    let q2 = q1 + s2.len();
    let s3 = part(lk & 4 != 0, sline_insns(q2, nl, fail));
    let q3 = q2 + s3.len();
    let s4 = part(lk & 8 != 0, eline_insns(q3, nl, fail));
    let q4 = q3 + s4.len();
    let s5 = part(lk & 48 != 0, word_insns(q4, lk, fail));
    let all = s1 + s2 + s3 + s4 + s5;
    let end = q + all.len();
    lemma_at_code_split(is, q, s1 + s2 + s3 + s4, s5);
    lemma_at_code_split(is, q, s1 + s2 + s3, s4);
    lemma_at_code_split(is, q, s1 + s2, s3);
    lemma_at_code_split(is, q, s1, s2);
    assert((lk & 16 != 0 || lk & 32 != 0) == (lk & 48 != 0)) by (bit_vector);
    // Each stage: the part's look holds and the code is at the next part,
    // or it fails and the code reaches `fail`.
    let ok1 = lk & 1 != 0 ==> x2 == 0;
    let ok2 = lk & 2 != 0 ==> x2 == s.len();
    let ok3 = lk & 4 != 0 ==> (x2 == 0 || s[x2 - 1] == nl);
    let ok4 = lk & 8 != 0 ==> (x2 == s.len() || s[x2] == nl);
    let bf = word_before(s, x2);
    let af = word_after(s, x2);
    let ok5 = (lk & 16 != 0 ==> bf != af) && (lk & 32 != 0 ==> bf == af);
    assert(LOOK_START == 1u8 && LOOK_END == 2u8 && LOOK_START_LINE == 4u8 && LOOK_END_LINE == 8u8 && LOOK_WORD == 16u8 && LOOK_NOT_WORD == 32u8);
    assert((lk & (16u8 | 32u8) != 0) == (lk & 48 != 0)) by (bit_vector);
    assert(looks_spec(lk, s, x2, nl) == (ok1 && ok2 && ok3 && ok4 && ok5));
    // Stage 1.
    let mut d = c;
    let mut k: nat = 0;
    lemma_reach_here(is, c, mem);
    if lk & 1 != 0 {
        lemma_start(is, c, mem, q, fail);
        if !ok1 {
            return;
        }
        let (k1, d1) = reach_get(is, c, mem, q1);
        d = d1;
        k = k1;
    }
    assert(exec_c(is, c, mem, k) == Some(d) && d.m.pc == q1 && kept(d, c));
    lemma_kept_sane(d, c, mem);
    // Stage 2.
    if lk & 2 != 0 {
        lemma_end(is, d, mem, q1, fail);
        if !ok2 {
            lemma_reach_then(is, c, d, mem, k, fail);
            return;
        }
        let (k2, d2) = reach_get(is, d, mem, q2);
        lemma_exec_split(is, c, mem, k, k2);
        d = d2;
        k = k + k2;
    }
    assert(exec_c(is, c, mem, k) == Some(d) && d.m.pc == q2 && kept(d, c));
    lemma_kept_sane(d, c, mem);
    // Stage 3.
    if lk & 4 != 0 {
        lemma_sline(is, d, mem, q2, nl, fail);
        if !ok3 {
            lemma_reach_then(is, c, d, mem, k, fail);
            return;
        }
        let (k3, d3) = reach_get(is, d, mem, q3);
        lemma_exec_split(is, c, mem, k, k3);
        d = d3;
        k = k + k3;
    }
    assert(exec_c(is, c, mem, k) == Some(d) && d.m.pc == q3 && kept(d, c));
    lemma_kept_sane(d, c, mem);
    // Stage 4.
    if lk & 8 != 0 {
        lemma_eline(is, d, mem, q3, nl, fail);
        if !ok4 {
            lemma_reach_then(is, c, d, mem, k, fail);
            return;
        }
        let (k4, d4) = reach_get(is, d, mem, q4);
        lemma_exec_split(is, c, mem, k, k4);
        d = d4;
        k = k + k4;
    }
    assert(exec_c(is, c, mem, k) == Some(d) && d.m.pc == q4 && kept(d, c));
    lemma_kept_sane(d, c, mem);
    // Stage 5.
    if lk & 48 != 0 {
        lemma_word(is, d, mem, q4, lk, fail);
        if !ok5 {
            lemma_reach_then(is, c, d, mem, k, fail);
            return;
        }
        let (k5, d5) = reach_get(is, d, mem, end);
        lemma_exec_split(is, c, mem, k, k5);
        d = d5;
        k = k + k5;
    }
    assert(exec_c(is, c, mem, k) == Some(d) && d.m.pc == end && kept(d, c));
}

/// The 26-bit offset field of a `b` at `from` to `to`.
pub(crate) open spec fn rel26(from: int, to: int) -> u32 {
    ((to - from) % 0x400_0000) as u32
}

/// A `b`'s 26-bit field reads back as the distance, within range.
pub(crate) proof fn lemma_rel26(from: int, to: int)
    requires
        -0x200_0000 <= to - from < 0x200_0000,
    ensures
        simm(rel26(from, to), 26) == to - from,
        rel26(from, to) < 0x400_0000,
{
    lemma_pow2();
    let d = to - from;
    if d < 0 {
        assert(d % 0x400_0000 == d + 0x400_0000);
    } else {
        assert(d % 0x400_0000 == d);
    }
}

/// The save template (a64 `edge`'s saves) for slots `k..w`, `w` the
/// program's width: `str x2, [x4, #8k]` for each slot in `saves`.
pub(crate) open spec fn save_insns(saves: u32, k: int, w: int) -> Seq<Insn>
    decreases w - k,
{
    if k >= w || k < 0 {
        seq![]
    } else if bit(saves, k) {
        seq![Insn::StrX2 { b: 4, k: k as u32 }] + save_insns(saves, k + 1, w)
    } else {
        save_insns(saves, k + 1, w)
    }
}

/// `path` with the slots from `k` in `saves` set to `at`.
pub(crate) open spec fn save_from(path: Seq<usize>, saves: u32, at: usize, k: int) -> Seq<usize> {
    Seq::new(path.len(), |j: int| if k <= j && bit(saves, j) { at } else { path[j] })
}

/// The save template's simulation: the path's slots in `saves` get x2.
pub(crate) proof fn lemma_save(is: Seq<Insn>, c: Cm, mem: Mem, saves: u32, k: int, w: int)
    requires
        sane(c, mem),
        w == c.path.len(),
        0 <= k <= w,
        at_code(is, c.m.pc, save_insns(saves, k, w)),
    ensures
        exec_c(is, c, mem, save_insns(saves, k, w).len() as nat) matches Some(d) && d.m.pc == c.m.pc + save_insns(saves, k, w).len()
            && d.m == (Mach { pc: d.m.pc, ..c.m }) && d.out == c.out && d.path == save_from(c.path, saves, c.m.x[2] as usize, k),
    decreases w - k,
{
    if k >= w {
        assert(save_from(c.path, saves, c.m.x[2] as usize, k) =~= c.path);
    } else if bit(saves, k) {
        let t = save_insns(saves, k, w);
        let tail = save_insns(saves, k + 1, w);
        assert(t == seq![Insn::StrX2 { b: 4, k: k as u32 }] + tail);
        lemma_at_code_split(is, c.m.pc, seq![Insn::StrX2 { b: 4, k: k as u32 }], tail);
        assert(is[c.m.pc + 0] == t[0] && c.m.pc + 0 == c.m.pc);
        lemma_step_str_x2(c, 4, k as u32, mem);
        let c1 = one(is, c, mem);
        lemma_save(is, c1, mem, saves, k + 1, w);
        lemma_exec_one(is, c, mem, tail.len() as nat);
        assert(save_from(c1.path, saves, c.m.x[2] as usize, k + 1) =~= save_from(c.path, saves, c.m.x[2] as usize, k));
    } else {
        lemma_save(is, c, mem, saves, k + 1, w);
        assert(save_from(c.path, saves, c.m.x[2] as usize, k + 1) =~= save_from(c.path, saves, c.m.x[2] as usize, k));
    }
}

/// The code reaches `to` from `c` having moved one unit on with the path's
/// `saves` slots set to the old position: an edge that goes on.
pub(crate) open spec fn reach_go(is: Seq<Insn>, c: Cm, mem: Mem, to: int, saves: u32) -> bool {
    exists|k: nat| #[trigger] exec_c(is, c, mem, k) matches Some(d) && d.m.pc == to && d.m.x.len() == 32
        && d.m.x[2] == c.m.x[2] + 1 && (forall|r: int| 0 <= r < 32 && r != 2 && r != 10 && r != 11 ==> #[trigger] d.m.x[r] == c.m.x[r])
        && (forall|r: int| 0 <= r < 32 ==> 0 <= #[trigger] d.m.x[r] < m64()) && d.out == c.out && d.path == save_spec(
        c.path,
        saves,
        c.m.x[2] as usize,
    )
}

/// The `wins` part of an edge: `b ret` when the block always records,
/// `cbnz w8, ret` when its record has looks, nothing otherwise.
pub(crate) open spec fn wins_insns(wins: bool, rec: Option<Record>, q: int, ret: int) -> Seq<Insn> {
    if wins {
        match rec {
            Some(r) => if r.looks == 0 {
                seq![Insn::B { imm: rel26(q, ret) }]
            } else {
                seq![Insn::CbW { r: 8, nz: true, imm: rel19(q, ret) }]
            },
            None => seq![],
        }
    } else {
        seq![]
    }
}

/// An edge's template (a64 `edge`) at `q`: to the return for `Stop`; for
/// `Go`, the `wins` part, its looks, its saves, `add x2, x2, #1` and `b`
/// to block `to`'s head.
pub(crate) open spec fn edge_insns(e: Edge, rec: Option<Record>, nl: u8, w: int, q: int, ret: int, head: int) -> Seq<Insn> {
    match e {
        Edge::Stop => seq![Insn::B { imm: rel26(q, ret) }],
        Edge::Go { looks, saves, wins, .. } => {
            let wi = wins_insns(wins, rec, q, ret);
            if wins && rec is Some && rec->0.looks == 0 {
                wi
            } else {
                let q1 = q + wi.len();
                let l = part(looks != 0, looks_insns(looks, nl, q1, ret));
                let q2 = q1 + l.len();
                let s = save_insns(saves, 0, w);
                let q3 = q2 + s.len();
                wi + l + s + seq![Insn::AddX2, Insn::B { imm: rel26(q3 + 1, head) }]
            }
        },
    }
}

/// `save_from` from slot 0 is `save_spec`.
pub(crate) proof fn lemma_save_all(path: Seq<usize>, saves: u32, at: usize)
    requires
        path.len() <= 32,
    ensures
        save_from(path, saves, at, 0) == save_spec(path, saves, at),
{
    assert forall|j: int| 0 <= j < path.len() implies ((saves >> (j as u32)) & 1u32 == 1u32) == bit(saves, j) by {
        let ju = j as u32;
        assert(ju < 32 ==> ((saves >> ju) & 1u32 == 1u32) == (saves & (1u32 << ju) != 0)) by (bit_vector);
    }
    assert(save_from(path, saves, at, 0) =~= save_spec(path, saves, at));
}

/// What the block's code before an edge says of `recorded` (this step
/// recorded a match): w8 holds it when the record has looks; a record
/// with no looks always records; no record never does.
pub(crate) open spec fn rec_flag(c: Cm, rec: Option<Record>, recorded: bool) -> bool {
    match rec {
        Some(r) => if r.looks == 0 {
            recorded
        } else {
            w32(c.m.x[8]) == b01(recorded)
        },
        None => !recorded,
    }
}

/// The edge template's simulation, from `c` at `q` with a unit left:
/// `Stop`, a winning record, or failing looks reach the return; otherwise
/// the code reaches block `to`'s head one unit on, the saves made.
pub(crate) proof fn lemma_edge(
    is: Seq<Insn>,
    c: Cm,
    mem: Mem,
    e: Edge,
    rec: Option<Record>,
    recorded: bool,
    nl: u8,
    w: int,
    q: int,
    ret: int,
    head: int,
)
    requires
        sane(c, mem),
        w == mem.slots,
        wtab_ok(mem),
        c.m.pc == q,
        c.m.x[2] < c.m.x[1],
        rec_flag(c, rec, recorded),
        at_code(is, q, edge_insns(e, rec, nl, w, q, ret, head)),
        -0x1_0000 <= ret - q < 0x1_0000,
        -0xF0_0000 <= head - q < 0xF0_0000,
    ensures
        match e {
            Edge::Stop => reach(is, c, mem, ret),
            Edge::Go { looks, saves, wins, .. } => if wins && recorded {
                reach(is, c, mem, ret)
            } else if looks != 0 && !looks_spec(looks, mem.subj, c.m.x[2], nl) {
                reach(is, c, mem, ret)
            } else {
                reach_go(is, c, mem, head, saves)
            },
        },
{
    let t = edge_insns(e, rec, nl, w, q, ret, head);
    match e {
        Edge::Stop => {
            lemma_rel26(q, ret);
            assert(is[q + 0] == t[0] && q + 0 == q);
            lemma_s_b(c, rel26(q, ret), mem);
            let c1 = one(is, c, mem);
            lemma_exec_one(is, c, mem, 0);
            assert(kept(c1, c));
        },
        Edge::Go { looks, saves, wins, .. } => {
            let wi = wins_insns(wins, rec, q, ret);
            if wins && rec is Some && rec->0.looks == 0 {
                lemma_rel26(q, ret);
                assert(is[q + 0] == t[0] && q + 0 == q);
                lemma_s_b(c, rel26(q, ret), mem);
                let c1 = one(is, c, mem);
                lemma_exec_one(is, c, mem, 0);
                assert(kept(c1, c));
                return;
            }
            let q1 = q + wi.len();
            let l = part(looks != 0, looks_insns(looks, nl, q1, ret));
            let q2 = q1 + l.len();
            let s = save_insns(saves, 0, w);
            let q3 = q2 + s.len();
            let tl = seq![Insn::AddX2, Insn::B { imm: rel26(q3 + 1, head) }];
            // The wins part.
            let mut d = c;
            let mut k: nat = 0;
            if wi.len() > 0 {
                lemma_rel19(q, ret);
                assert(is[q + 0] == wi[0] && q + 0 == q);
                lemma_s_cbw(c, 8, true, rel19(q, ret), mem);
                let c1 = one(is, c, mem);
                lemma_exec_one(is, c, mem, 0);
                assert(kept(c1, c));
                if recorded {
                    return;
                }
                d = c1;
                k = 1;
            }
            assert(exec_c(is, c, mem, k) == Some(d) && d.m.pc == q1 && kept(d, c));
            lemma_kept_sane(d, c, mem);
            assert(t == wi + (l + s + tl)) by {
                assert(wi + l + s + tl =~= wi + (l + s + tl));
            }
            lemma_at_code_split(is, q, wi, l + s + tl);
            assert(wi.len() <= 1);
            lemma_edge_rest(is, d, mem, looks, saves, nl, w, q1, ret, head);
            if looks != 0 && !looks_spec(looks, mem.subj, c.m.x[2], nl) {
                lemma_reach_then(is, c, d, mem, k, ret);
            } else {
                lemma_go_after(is, c, d, mem, k, head, saves);
            }
        },
    }
}

/// The save template has at most one word per slot left.
pub(crate) proof fn lemma_save_len(saves: u32, k: int, w: int)
    requires
        0 <= k <= w,
    ensures
        save_insns(saves, k, w).len() <= w - k,
    decreases w - k,
{
    if k < w {
        lemma_save_len(saves, k + 1, w);
    }
}

/// The looks template has at most 26 words.
pub(crate) proof fn lemma_looks_len(lk: u8, nl: u8, q: int, fail: int)
    ensures
        looks_insns(lk, nl, q, fail).len() <= 26,
{
    assert(wcmp_insns(q, lk, fail).len() <= 3);
    assert forall|q4: int| #[trigger] word_insns(q4, lk, fail).len() <= 13 by {
        assert(wcmp_insns(q4 + 10, lk, fail).len() <= 3);
    }
}

/// An edge's tail: the saves, `add x2, x2, #1` and `b` to the head.
pub(crate) proof fn lemma_edge_tail(is: Seq<Insn>, d: Cm, mem: Mem, saves: u32, w: int, q2: int, head: int)
    requires
        sane(d, mem),
        w == mem.slots,
        d.m.pc == q2,
        d.m.x[2] < d.m.x[1],
        at_code(
            is,
            q2,
            save_insns(saves, 0, w) + seq![Insn::AddX2, Insn::B { imm: rel26(q2 + save_insns(saves, 0, w).len() + 1, head) }],
        ),
        -0x100_0000 <= head - q2 < 0x100_0000,
    ensures
        reach_go(is, d, mem, head, saves),
{
    let s = save_insns(saves, 0, w);
    lemma_save_len(saves, 0, w);
    let q3 = q2 + s.len();
    let tl = seq![Insn::AddX2, Insn::B { imm: rel26(q3 + 1, head) }];
    lemma_at_code_split(is, q2, s, tl);
    lemma_save(is, d, mem, saves, 0, w);
    lemma_save_all(d.path, saves, d.m.x[2] as usize);
    let d3 = exec_c(is, d, mem, s.len() as nat)->0;
    assert(is[q3 + 0] == tl[0] && q3 + 0 == q3);
    assert(is[q3 + 1] == tl[1]);
    assert(d3.m.x == d.m.x);
    lemma_s_add(d3, mem);
    let d4 = one(is, d3, mem);
    lemma_rel26(q3 + 1, head);
    lemma_s_b(d4, rel26(q3 + 1, head), mem);
    let d5 = one(is, d4, mem);
    lemma_exec_one(is, d3, mem, 1);
    lemma_exec_one(is, d4, mem, 0);
    lemma_exec_split(is, d, mem, s.len() as nat, 2);
    assert(exec_c(is, d, mem, (s.len() + 2) as nat) == Some(d5));
    assert forall|r: int| 0 <= r < 32 implies 0 <= #[trigger] d5.m.x[r] < m64() by {
        assert(0 <= d.m.x[r] < m64());
    }
    assert(d5.m.x[2] == d.m.x[2] + 1);
}

/// Going on from a state kept from `c` is going on from `c`.
pub(crate) proof fn lemma_go_after(is: Seq<Insn>, c: Cm, d: Cm, mem: Mem, k: nat, to: int, saves: u32)
    requires
        exec_c(is, c, mem, k) == Some(d),
        kept(d, c),
        reach_go(is, d, mem, to, saves),
    ensures
        reach_go(is, c, mem, to, saves),
{
    let j = choose|j: nat| #[trigger] exec_c(is, d, mem, j) matches Some(e) && e.m.pc == to && e.m.x.len() == 32
        && e.m.x[2] == d.m.x[2] + 1 && (forall|r: int| 0 <= r < 32 && r != 2 && r != 10 && r != 11 ==> #[trigger] e.m.x[r] == d.m.x[r])
        && (forall|r: int| 0 <= r < 32 ==> 0 <= #[trigger] e.m.x[r] < m64()) && e.out == d.out && e.path == save_spec(
        d.path,
        saves,
        d.m.x[2] as usize,
    );
    lemma_exec_split(is, c, mem, k, j);
    let e = exec_c(is, d, mem, j)->0;
    assert(exec_c(is, c, mem, k + j) == Some(e));
}

/// The class table in memory is the program's.
pub(crate) open spec fn cls_ok(mem: Mem, p: Program) -> bool {
    mem.cls == p.classes@
}

/// The code reaches `to` from `c` with the position at `e` and the class of
/// the unit there in w9 (when `cls9`), everything else but x9, x10, x11
/// and the flags kept.
pub(crate) open spec fn reach_at(is: Seq<Insn>, c: Cm, mem: Mem, to: int, e: int) -> bool {
    exists|k: nat| #[trigger] exec_c(is, c, mem, k) matches Some(d) && d.m.pc == to && d.m.x.len() == 32 && d.m.x[2] == e
        && (forall|r: int| 0 <= r < 32 && r != 2 && r != 9 && r != 10 && r != 11 ==> #[trigger] d.m.x[r] == c.m.x[r])
        && (forall|r: int| 0 <= r < 32 ==> 0 <= #[trigger] d.m.x[r] < m64()) && d.out == c.out && d.path == c.path && (e
        < mem.subj.len() ==> d.m.x[9] == mem.cls[mem.subj[e] as int] as int)
}

/// [`walk`] that stops at `stop`: the run's dispatch, which ends at its
/// step label even where the step's own dispatch would walk on.
pub(crate) open spec fn walk_s(is: Seq<Insn>, pc: int, c: int, fa: int, fb: int, fuel: nat, stop: int) -> Option<int>
    decreases fuel,
{
    if fuel == 0 || !(0 <= pc < is.len()) {
        None
    } else if pc == stop {
        Some(pc)
    } else {
        match is[pc] {
            Insn::CmpImm { n, imm } => if n == 9 {
                walk_s(is, pc + 1, c, c, imm as int, (fuel - 1) as nat, stop)
            } else {
                Some(pc)
            },
            Insn::BCond { cond, imm } => {
                let tk = match cond {
                    Cond::Eq => fa == fb,
                    Cond::Ne => fa != fb,
                    Cond::Hs => fa >= fb,
                    Cond::Lo => fa < fb,
                    Cond::Hi => fa > fb,
                    Cond::Ls => fa <= fb,
                };
                walk_s(is, if tk { pc + simm(imm, 19) } else { pc + 1 }, c, fa, fb, (fuel - 1) as nat, stop)
            },
            Insn::B { imm } => walk_s(is, pc + simm(imm, 26), c, fa, fb, (fuel - 1) as nat, stop),
            _ => Some(pc),
        }
    }
}

/// [`walk0`] that stops at `stop`.
pub(crate) open spec fn walk0_s(is: Seq<Insn>, pc: int, c: int, fuel: nat, stop: int) -> Option<int>
    decreases fuel,
{
    if fuel == 0 || !(0 <= pc < is.len()) {
        None
    } else if pc == stop {
        Some(pc)
    } else {
        match is[pc] {
            Insn::CmpImm { n, imm } => if n == 9 {
                walk_s(is, pc + 1, c, c, imm as int, (fuel - 1) as nat, stop)
            } else {
                Some(pc)
            },
            Insn::BCond { .. } => None,
            Insn::B { imm } => walk0_s(is, pc + simm(imm, 26), c, (fuel - 1) as nat, stop),
            _ => Some(pc),
        }
    }
}

/// A stopping walk that reads no flags before its first compare goes
/// where it goes whatever the flags.
pub(crate) proof fn lemma_walk0_s(is: Seq<Insn>, pc: int, c: int, fa: int, fb: int, fuel: nat, stop: int)
    requires
        walk0_s(is, pc, c, fuel, stop) is Some,
    ensures
        walk_s(is, pc, c, fa, fb, fuel, stop) == walk0_s(is, pc, c, fuel, stop),
    decreases fuel,
{
    if pc != stop {
        if let Insn::B { imm } = is[pc] {
            lemma_walk0_s(is, pc + simm(imm, 26), c, fa, fb, (fuel - 1) as nat, stop);
        }
    }
}

/// [`lemma_walk`] for the stopping walk.
pub(crate) proof fn lemma_walk_s(is: Seq<Insn>, d: Cm, mem: Mem, c: int, fuel: nat, stop: int)
    requires
        sane(d, mem),
        w32(d.m.x[9]) == c,
        walk_s(is, d.m.pc, c, d.m.fa, d.m.fb, fuel, stop) is Some,
    ensures
        reach(is, d, mem, walk_s(is, d.m.pc, c, d.m.fa, d.m.fb, fuel, stop)->0),
    decreases fuel,
{
    let pc = d.m.pc;
    if pc == stop {
        lemma_reach_here(is, d, mem);
        return;
    }
    match is[pc] {
        Insn::CmpImm { n, imm } => {
            if n == 9 {
                lemma_s_cmp_imm(d, n, imm, mem);
                let d1 = one(is, d, mem);
                lemma_walk_s(is, d1, mem, c, (fuel - 1) as nat, stop);
                lemma_exec_one(is, d, mem, 0);
                lemma_reach_after(is, d, d1, mem, 1, walk_s(is, pc, c, d.m.fa, d.m.fb, fuel, stop)->0);
            } else {
                lemma_reach_here(is, d, mem);
            }
        },
        Insn::BCond { cond, imm } => {
            lemma_s_bcond(d, cond, imm, mem);
            let d1 = one(is, d, mem);
            lemma_walk_s(is, d1, mem, c, (fuel - 1) as nat, stop);
            lemma_exec_one(is, d, mem, 0);
            lemma_reach_after(is, d, d1, mem, 1, walk_s(is, pc, c, d.m.fa, d.m.fb, fuel, stop)->0);
        },
        Insn::B { imm } => {
            lemma_s_b(d, imm, mem);
            let d1 = one(is, d, mem);
            lemma_walk_s(is, d1, mem, c, (fuel - 1) as nat, stop);
            lemma_exec_one(is, d, mem, 0);
            lemma_reach_after(is, d, d1, mem, 1, walk_s(is, pc, c, d.m.fa, d.m.fb, fuel, stop)->0);
        },
        _ => {
            lemma_reach_here(is, d, mem);
        },
    }
}

/// A block's head: `cmp x2, x1; b.hs end; ldrb w9, [x0, x2]; ldrb w9,
/// [x5, x9]`, the unit's class in w9.
pub(crate) open spec fn head_insns(h: int, end: int) -> Seq<Insn> {
    seq![
        Insn::CmpX2X1,
        Insn::BCond { cond: Cond::Hs, imm: rel19(h + 1, end) },
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::LdrbTable { t: 9, b: 5 },
    ]
}

/// The run's loop back: `add x2, x2, #1; b head`.
pub(crate) open spec fn next_insns(q: int, h: int) -> Seq<Insn> {
    seq![Insn::AddX2, Insn::B { imm: rel26(q + 1, h) }]
}

/// A block's run code, at its head `h`: the head, then a dispatch from
/// `h + 4` that sends each run class to the loop back at `next` and every
/// other class to `step` (with no run, `step` is `h + 4`); the dispatch's
/// walk stops at `step`, where the step's own code may compare again.
pub(crate) open spec fn run_ok(is: Seq<Insn>, p: Program, blk: Block, h: int, end: int, next: int, step: int) -> bool {
    &&& at_code(is, h, head_insns(h, end))
    &&& -0x4_0000 <= end - (h + 1) < 0x4_0000
    &&& (blk.run@.len() > 0 ==> at_code(is, next, next_insns(next, h)) && -0x100_0000 <= h - (next + 1) < 0x100_0000)
    &&& (blk.run@.len() == 0 ==> step == h + 4)
    &&& forall|u: int|
        0 <= u < 256 ==> (#[trigger] walk0_s(is, h + 4, p.classes@[u] as int, is.len() as nat, step) == Some(
            if blk.run@.contains(p.classes@[u]) {
                next
            } else {
                step
            },
        ) || blk.run@.len() == 0)
}

/// [`walk`] before any compare: a `b.cond` there has no flags it can read
/// (`None`).
pub(crate) open spec fn walk0(is: Seq<Insn>, pc: int, c: int, fuel: nat) -> Option<int>
    decreases fuel,
{
    if fuel == 0 || !(0 <= pc < is.len()) {
        None
    } else {
        match is[pc] {
            Insn::CmpImm { n, imm } => if n == 9 {
                walk(is, pc + 1, c, c, imm as int, (fuel - 1) as nat)
            } else {
                Some(pc)
            },
            Insn::BCond { .. } => None,
            Insn::B { imm } => walk0(is, pc + simm(imm, 26), c, (fuel - 1) as nat),
            _ => Some(pc),
        }
    }
}

/// A walk that reads no flags before its first compare goes where it
/// goes whatever the flags.
pub(crate) proof fn lemma_walk0(is: Seq<Insn>, pc: int, c: int, fa: int, fb: int, fuel: nat)
    requires
        walk0(is, pc, c, fuel) is Some,
    ensures
        walk(is, pc, c, fa, fb, fuel) == walk0(is, pc, c, fuel),
    decreases fuel,
{
    if let Insn::B { imm } = is[pc] {
        lemma_walk0(is, pc + simm(imm, 26), c, fa, fb, (fuel - 1) as nat);
    }
}

/// A witness of [`reach_at`].
pub(crate) proof fn reach_at_get(is: Seq<Insn>, c: Cm, mem: Mem, to: int, e: int) -> (r: (nat, Cm))
    requires
        reach_at(is, c, mem, to, e),
    ensures
        exec_c(is, c, mem, r.0) == Some(r.1),
        r.1.m.pc == to,
        r.1.m.x.len() == 32,
        r.1.m.x[2] == e,
        forall|q: int| 0 <= q < 32 && q != 2 && q != 9 && q != 10 && q != 11 ==> #[trigger] r.1.m.x[q] == c.m.x[q],
        forall|q: int| 0 <= q < 32 ==> 0 <= #[trigger] r.1.m.x[q] < m64(),
        r.1.out == c.out,
        r.1.path == c.path,
        e < mem.subj.len() ==> r.1.m.x[9] == mem.cls[mem.subj[e] as int] as int,
{
    let k = choose|k: nat| #[trigger] exec_c(is, c, mem, k) matches Some(d) && d.m.pc == to && d.m.x.len() == 32 && d.m.x[2] == e
        && (forall|r: int| 0 <= r < 32 && r != 2 && r != 9 && r != 10 && r != 11 ==> #[trigger] d.m.x[r] == c.m.x[r])
        && (forall|r: int| 0 <= r < 32 ==> 0 <= #[trigger] d.m.x[r] < m64()) && d.out == c.out && d.path == c.path && (e
        < mem.subj.len() ==> d.m.x[9] == mem.cls[mem.subj[e] as int] as int);
    (k, exec_c(is, c, mem, k)->0)
}

/// The run's simulation, from a block's head: the code skips the run's
/// units and reaches the block's end code at the subject's end, else its
/// step with the unit's class in w9, at the run's end.
pub(crate) proof fn lemma_run(is: Seq<Insn>, p: Program, blk: Block, mem: Mem, c: Cm, h: int, end: int, next: int, step: int)
    requires
        run_ok(is, p, blk, h, end, next, step),
        sane(c, mem),
        cls_ok(mem, p),
        p.classes@.len() == 256,
        c.m.pc == h,
    ensures
        ({
            let e = run_end(p, blk, mem.subj, c.m.x[2]);
            &&& e >= mem.subj.len() ==> reach_at(is, c, mem, end, e)
            &&& e < mem.subj.len() ==> reach_at(is, c, mem, step, e)
        }),
    decreases mem.subj.len() - c.m.x[2],
{
    let s = mem.subj;
    let x2 = c.m.x[2];
    let t = head_insns(h, end);
    lemma_rel19(h + 1, end);
    assert(is[h + 0] == t[0] && h + 0 == h);
    assert(is[h + 1] == t[1] && is[h + 2] == t[2] && is[h + 3] == t[3]);
    assert(0 <= x2 < m64());
    lemma_s_cmp_len(c, mem);
    let c1 = one(is, c, mem);
    lemma_s_bcond(c1, Cond::Hs, rel19(h + 1, end), mem);
    let c2 = one(is, c1, mem);
    lemma_exec_one(is, c, mem, 1);
    lemma_exec_one(is, c1, mem, 0);
    if x2 >= s.len() {
        assert(run_end(p, blk, s, x2) == x2);
        assert(exec_c(is, c, mem, 2) == Some(c2));
        return;
    }
    lemma_s_ldrb_subj(c2, 9, 2, mem);
    let c3 = one(is, c2, mem);
    lemma_s_ldrb_tab(c3, 9, 5, mem);
    let c4 = one(is, c3, mem);
    lemma_exec_one(is, c, mem, 3);
    lemma_exec_one(is, c1, mem, 2);
    lemma_exec_one(is, c2, mem, 1);
    lemma_exec_one(is, c3, mem, 0);
    assert(exec_c(is, c, mem, 4) == Some(c4));
    let u = s[x2] as int;
    let cl = p.classes@[u];
    assert(c4.m.x[9] == cl as int);
    assert(class_at(p, s, x2) == cl);
    assert forall|r: int| 0 <= r < 32 implies 0 <= #[trigger] c4.m.x[r] < m64() by {
        assert(0 <= c.m.x[r] < m64());
    }
    assert(sane(c4, mem));
    if blk.run@.len() == 0 {
        assert(!blk.run@.contains(cl));
        assert(run_end(p, blk, s, x2) == x2);
        return;
    }
    // The dispatch: to the loop back for a run class, else to the step.
    let to = if blk.run@.contains(cl) {
        next
    } else {
        step
    };
    assert(walk0_s(is, h + 4, cl as int, is.len() as nat, step) == Some(to));
    lemma_walk0_s(is, h + 4, cl as int, c4.m.fa, c4.m.fb, is.len() as nat, step);
    assert(w32(c4.m.x[9]) == cl as int);
    lemma_walk_s(is, c4, mem, cl as int, is.len() as nat, step);
    let (k5, c5) = reach_get(is, c4, mem, to);
    lemma_exec_split(is, c, mem, 4, k5);
    lemma_kept_sane(c5, c4, mem);
    if !blk.run@.contains(cl) {
        assert(run_end(p, blk, s, x2) == x2);
        assert(exec_c(is, c, mem, 4 + k5) == Some(c5));
        return;
    }
    // The loop back: one unit on, to the head again.
    let nt = next_insns(next, h);
    assert(is[next + 0] == nt[0] && next + 0 == next);
    assert(is[next + 1] == nt[1]);
    lemma_s_add(c5, mem);
    let c6 = one(is, c5, mem);
    lemma_rel26(next + 1, h);
    lemma_s_b(c6, rel26(next + 1, h), mem);
    let c7 = one(is, c6, mem);
    lemma_exec_one(is, c5, mem, 1);
    lemma_exec_one(is, c6, mem, 0);
    lemma_exec_split(is, c, mem, 4 + k5, 2);
    assert(exec_c(is, c, mem, 4 + k5 + 2) == Some(c7));
    assert forall|r: int| 0 <= r < 32 implies 0 <= #[trigger] c7.m.x[r] < m64() by {
        assert(0 <= c5.m.x[r] < m64());
    }
    assert(c7.m.x[2] == x2 + 1);
    assert(sane(c7, mem));
    assert(run_end(p, blk, s, x2) == run_end(p, blk, s, x2 + 1));
    lemma_run(is, p, blk, mem, c7, h, end, next, step);
    let e = run_end(p, blk, s, x2);
    let target = if e >= s.len() {
        end
    } else {
        step
    };
    let (k8, c8) = reach_at_get(is, c7, mem, target, e);
    lemma_exec_split(is, c, mem, 4 + k5 + 2, k8);
    assert(exec_c(is, c, mem, 4 + k5 + 2 + k8) == Some(c8));
}

/// A step's record code (a64 `block`'s record): nothing with no record;
/// the record template when it has no looks; else `movz w8, #0`, the
/// looks (to `skip` when they fail), the record template and `movz w8,
/// #1`, `skip` after them.
pub(crate) open spec fn recpart_insns(rec: Option<Record>, n: int, nl: u8, q: int) -> Seq<Insn> {
    match rec {
        None => seq![],
        Some(r) => if r.looks == 0 {
            rec_insns(r.saves, n, 0)
        } else {
            let lk = looks_insns(r.looks, nl, q + 1, q + 1 + looks_insns(r.looks, nl, q + 1, 0).len() + rec_insns(r.saves, n, 0).len() + 1);
            seq![Insn::Movz { t: 8, imm: 0 }] + lk + rec_insns(r.saves, n, 0) + seq![Insn::Movz { t: 8, imm: 1 }]
        },
    }
}

/// The looks template's length does not depend on where it branches.
pub(crate) proof fn lemma_looks_len_fail(lk: u8, nl: u8, q: int, f1: int, f2: int)
    ensures
        looks_insns(lk, nl, q, f1).len() == looks_insns(lk, nl, q, f2).len(),
{
}

/// The code reaches `to` from `c` with the record `rec` taken or not
/// (`recorded`) as `take_record` does: `out` and x6 the record's when it
/// recorded, w8 saying so where the edges read it, the rest kept.
pub(crate) open spec fn reach_rec(is: Seq<Insn>, c: Cm, mem: Mem, to: int, rec: Option<Record>, n: int, recorded: bool) -> bool {
    exists|k: nat| #[trigger] exec_c(is, c, mem, k) matches Some(d) && d.m.pc == to && d.m.x.len() == 32
        && (forall|r: int| 0 <= r < 32 && r != 6 && r != 8 && r != 10 && r != 11 ==> #[trigger] d.m.x[r] == c.m.x[r])
        && (forall|r: int| 0 <= r < 32 ==> 0 <= #[trigger] d.m.x[r] < m64()) && d.path == c.path && rec_flag(d, rec, recorded)
        && (recorded ==> d.out == record_spec(c.path, n, rec->0.saves, c.m.x[2] as usize, c.out) && d.m.x[6] == c.m.x[2])
        && (!recorded ==> d.out == c.out && d.m.x[6] == c.m.x[6])
}

/// `rec_out` from slot 0 is `record_spec`.
pub(crate) proof fn lemma_rec_all(path: Seq<usize>, n: int, saves: u32, at: usize, out: Seq<usize>)
    requires
        out.len() <= 32,
    ensures
        rec_out(path, n, saves, at, out, 0) == record_spec(path, n, saves, at, out),
{
    assert(rec_out(path, n, saves, at, out, 0) =~= record_spec(path, n, saves, at, out));
}

/// The record code's simulation at a step: the record is taken exactly
/// when it exists and its looks hold at x2.
pub(crate) proof fn lemma_recpart(is: Seq<Insn>, c: Cm, mem: Mem, rec: Option<Record>, n: int, nl: u8, q: int)
    requires
        sane(c, mem),
        wtab_ok(mem),
        0 <= n <= mem.slots,
        c.m.pc == q,
        at_code(is, q, recpart_insns(rec, n, nl, q)),
    ensures
        reach_rec(
            is,
            c,
            mem,
            q + recpart_insns(rec, n, nl, q).len(),
            rec,
            n,
            rec is Some && looks_spec(rec->0.looks, mem.subj, c.m.x[2], nl),
        ),
{
    let t = recpart_insns(rec, n, nl, q);
    match rec {
        None => {
            assert(exec_c(is, c, mem, 0) == Some(c));
        },
        Some(r) => {
            lemma_rec_len(r.saves, n, 0);
            lemma_rec_all(c.path, n, r.saves, c.m.x[2] as usize, c.out);
            if r.looks == 0 {
                assert(0u8 & 1u8 == 0 && 0u8 & 2u8 == 0 && 0u8 & 4u8 == 0 && 0u8 & 8u8 == 0 && 0u8 & 16u8 == 0 && 0u8 & 32u8 == 0) by (bit_vector);
                assert(looks_spec(0, mem.subj, c.m.x[2], nl));
                lemma_at_code_sub(is, q, rec_insns(r.saves, n, 0));
                lemma_rec(is, c, mem, r.saves, n, 0, q);
            } else {
                lemma_recpart_looks(is, c, mem, r, n, nl, q);
            }
        },
    }
}

/// [`lemma_recpart`] for a record with looks: `movz w8, #0`, the looks
/// (failing past the record), the record and `movz w8, #1`.
#[verifier::spinoff_prover]
proof fn lemma_recpart_looks(is: Seq<Insn>, c: Cm, mem: Mem, r: Record, n: int, nl: u8, q: int)
    requires
        sane(c, mem),
        wtab_ok(mem),
        0 <= n <= mem.slots,
        c.m.pc == q,
        r.looks != 0,
        at_code(is, q, recpart_insns(Some(r), n, nl, q)),
    ensures
        reach_rec(
            is,
            c,
            mem,
            q + recpart_insns(Some(r), n, nl, q).len(),
            Some(r),
            n,
            looks_spec(r.looks, mem.subj, c.m.x[2], nl),
        ),
{
    lemma_rec_len(r.saves, n, 0);
    lemma_rec_all(c.path, n, r.saves, c.m.x[2] as usize, c.out);
    let ri = rec_insns(r.saves, n, 0);
    lemma_rec_le(r.saves, n, 0);
    let ln0 = looks_insns(r.looks, nl, q + 1, 0).len();
    let skip = q + 1 + ln0 + ri.len() + 1;
    let lk = looks_insns(r.looks, nl, q + 1, skip);
    lemma_looks_len_fail(r.looks, nl, q + 1, 0, skip);
    lemma_looks_len(r.looks, nl, q + 1, skip);
    let m0 = seq![Insn::Movz { t: 8, imm: 0 }];
    let m1 = seq![Insn::Movz { t: 8, imm: 1 }];
    lemma_at_code_split(is, q, m0 + lk + ri, m1);
    lemma_at_code_split(is, q, m0 + lk, ri);
    lemma_at_code_split(is, q, m0, lk);
    assert(is[q + 0] == m0[0] && q + 0 == q);
    lemma_s_movz(c, 8, 0, mem);
    let c1 = one(is, c, mem);
    lemma_exec_one(is, c, mem, 0);
    assert forall|r2: int| 0 <= r2 < 32 implies 0 <= #[trigger] c1.m.x[r2] < m64() by {
        assert(0 <= c.m.x[r2] < m64());
    }
    assert(sane(c1, mem));
    lemma_looks(is, c1, mem, r.looks, nl, q + 1, skip);
    if !looks_spec(r.looks, mem.subj, c.m.x[2], nl) {
        let (k2, c2) = reach_get(is, c1, mem, skip);
        lemma_exec_split(is, c, mem, 1, k2);
        assert(exec_c(is, c, mem, 1 + k2) == Some(c2));
        assert(c2.m.x[8] == 0);
        return;
    }
    lemma_recpart_looks_rec(is, c, mem, r, n, q, ln0 as int);
}

/// [`lemma_recpart_looks`] once the looks hold: from `movz w8, #0`
/// through the looks (`ln0` words) to the record and `movz w8, #1`.
#[verifier::spinoff_prover]
proof fn lemma_recpart_looks_rec(is: Seq<Insn>, c: Cm, mem: Mem, r: Record, n: int, q: int, ln0: int)
    requires
        sane(c, mem),
        wtab_ok(mem),
        0 <= n <= mem.slots,
        c.m.pc == q,
        0 <= ln0,
        at_code(is, q, seq![Insn::Movz { t: 8, imm: 0 }]),
        at_code(is, q + 1 + ln0, rec_insns(r.saves, n, 0)),
        at_code(is, q + 1 + ln0 + rec_insns(r.saves, n, 0).len(), seq![Insn::Movz { t: 8, imm: 1 }]),
        reach(is, one(is, c, mem), mem, q + 1 + ln0),
    ensures
        reach_rec(is, c, mem, q + 1 + ln0 + rec_insns(r.saves, n, 0).len() + 1, Some(r), n, true),
{
    lemma_rec_len(r.saves, n, 0);
    lemma_rec_all(c.path, n, r.saves, c.m.x[2] as usize, c.out);
    let ri = rec_insns(r.saves, n, 0);
    lemma_rec_le(r.saves, n, 0);
    let m0 = seq![Insn::Movz { t: 8, imm: 0 }];
    let m1 = seq![Insn::Movz { t: 8, imm: 1 }];
    assert(is[q + 0] == m0[0] && q + 0 == q);
    lemma_s_movz(c, 8, 0, mem);
    let c1 = one(is, c, mem);
    lemma_exec_one(is, c, mem, 0);
    assert forall|r2: int| 0 <= r2 < 32 implies 0 <= #[trigger] c1.m.x[r2] < m64() by {
        assert(0 <= c.m.x[r2] < m64());
    }
    assert(sane(c1, mem));
    let (k2, c2) = reach_get(is, c1, mem, q + 1 + ln0);
    lemma_exec_split(is, c, mem, 1, k2);
    lemma_kept_sane(c2, c1, mem);
    lemma_at_code_sub(is, q + 1 + ln0, ri);
    assert(c2.path.len() == mem.slots && c2.out.len() == mem.slots && n <= c2.path.len());
    lemma_rec(is, c2, mem, r.saves, n, 0, q + 1 + ln0);
    let c3 = exec_c(is, c2, mem, ri.len() as nat)->0;
    lemma_exec_split(is, c, mem, 1 + k2, ri.len() as nat);
    let q3 = q + 1 + ln0 + ri.len();
    assert(is[q3 + 0] == m1[0] && q3 + 0 == q3);
    lemma_s_movz(c3, 8, 1, mem);
    let c4 = one(is, c3, mem);
    lemma_exec_one(is, c3, mem, 0);
    lemma_exec_split(is, c, mem, 1 + k2 + ri.len(), 1);
    assert(exec_c(is, c, mem, 1 + k2 + ri.len() + 1) == Some(c4));
    assert forall|r2: int| 0 <= r2 < 32 implies 0 <= #[trigger] c4.m.x[r2] < m64() by {
        assert(0 <= c2.m.x[r2] < m64());
    }
    assert(w32(c4.m.x[8]) == 1);
}

/// The record template has at most two words per slot and one more.
pub(crate) proof fn lemma_rec_le(saves: u32, n: int, k: int)
    requires
        0 <= k,
    ensures
        rec_insns(saves, n, k).len() <= 2 * (32 - k) + 1 || k >= 32,
        rec_insns(saves, n, k).len() <= 65,
    decreases n - k,
{
    if !(k >= n || k >= 32) {
        lemma_rec_le(saves, n, k + 1);
    }
}

/// Code holding `t` at `q` has `t` as its subrange there.
pub(crate) proof fn lemma_at_code_sub(is: Seq<Insn>, q: int, t: Seq<Insn>)
    requires
        at_code(is, q, t),
    ensures
        is.subrange(q, q + t.len()) == t,
{
    assert forall|j: int| 0 <= j < t.len() implies is.subrange(q, q + t.len())[j] == t[j] by {
        assert(is[q + j] == t[j]);
    }
    assert(is.subrange(q, q + t.len()) =~= t);
}

/// A block's end code (a64 `block`'s end): the end record's looks (to the
/// return when they fail) and its record, then `b ret`; just `b ret` with
/// no end record.
pub(crate) open spec fn endpart_insns(rec: Option<Record>, n: int, nl: u8, q: int, ret: int) -> Seq<Insn> {
    match rec {
        None => seq![Insn::B { imm: rel26(q, ret) }],
        Some(r) => {
            let lk = looks_insns(r.looks, nl, q, ret);
            let ri = rec_insns(r.saves, n, 0);
            lk + ri + seq![Insn::B { imm: rel26(q + lk.len() + ri.len(), ret) }]
        },
    }
}

/// The code reaches the return `ret` from `c` with x6 `f6` and the output
/// slots `out`, everything but x6, x8, x9, x10, x11 kept.
pub(crate) open spec fn reach_ret(is: Seq<Insn>, c: Cm, mem: Mem, ret: int, f6: int, out: Seq<usize>) -> bool {
    exists|k: nat| #[trigger] exec_c(is, c, mem, k) matches Some(d) && d.m.pc == ret && d.m.x.len() == 32 && d.m.x[6] == f6
        && d.out == out && (forall|r: int| 0 <= r < 32 ==> 0 <= #[trigger] d.m.x[r] < m64())
        && (forall|r: int| 0 <= r < 32 && r != 2 && r != 6 && r != 8 && r != 9 && r != 10 && r != 11 ==> #[trigger] d.m.x[r] == c.m.x[r])
}

/// The end code's simulation at the subject's end: the end record is taken
/// when its looks hold there, and the code returns.
pub(crate) proof fn lemma_endpart(is: Seq<Insn>, c: Cm, mem: Mem, rec: Option<Record>, n: int, nl: u8, q: int, ret: int)
    requires
        sane(c, mem),
        wtab_ok(mem),
        0 <= n <= mem.slots,
        c.m.pc == q,
        c.m.x[2] == mem.subj.len(),
        at_code(is, q, endpart_insns(rec, n, nl, q, ret)),
        -0x1_0000 <= ret - q < 0x1_0000,
    ensures
        ({
            let taken = rec is Some && looks_spec(rec->0.looks, mem.subj, c.m.x[2], nl);
            &&& taken ==> reach_ret(is, c, mem, ret, c.m.x[2], record_spec(c.path, n, rec->0.saves, c.m.x[2] as usize, c.out))
            &&& !taken ==> reach_ret(is, c, mem, ret, c.m.x[6], c.out)
        }),
{
    match rec {
        None => {
            lemma_rel26(q, ret);
            assert(is[q + 0] == endpart_insns(rec, n, nl, q, ret)[0] && q + 0 == q);
            lemma_s_b(c, rel26(q, ret), mem);
            let c1 = one(is, c, mem);
            lemma_exec_one(is, c, mem, 0);
            assert(exec_c(is, c, mem, 1) == Some(c1));
        },
        Some(r) => {
            let lk = looks_insns(r.looks, nl, q, ret);
            let ri = rec_insns(r.saves, n, 0);
            lemma_looks_len(r.looks, nl, q, ret);
            lemma_rec_le(r.saves, n, 0);
            let bt = seq![Insn::B { imm: rel26(q + lk.len() + ri.len(), ret) }];
            lemma_at_code_split(is, q, lk + ri, bt);
            lemma_at_code_split(is, q, lk, ri);
            lemma_looks(is, c, mem, r.looks, nl, q, ret);
            if !looks_spec(r.looks, mem.subj, c.m.x[2], nl) {
                let (k1, c1) = reach_get(is, c, mem, ret);
                assert(exec_c(is, c, mem, k1) == Some(c1));
                return;
            }
            let (k1, c1) = reach_get(is, c, mem, q + lk.len());
            lemma_kept_sane(c1, c, mem);
            lemma_at_code_sub(is, q + lk.len(), ri);
            lemma_rec(is, c1, mem, r.saves, n, 0, q + lk.len());
            lemma_rec_all(c1.path, n, r.saves, c1.m.x[2] as usize, c1.out);
            let c2 = exec_c(is, c1, mem, ri.len() as nat)->0;
            lemma_exec_split(is, c, mem, k1, ri.len() as nat);
            let q2 = q + lk.len() + ri.len();
            assert(is[q2 + 0] == bt[0] && q2 + 0 == q2);
            lemma_rel26(q2, ret);
            lemma_s_b(c2, rel26(q2, ret), mem);
            let c3 = one(is, c2, mem);
            lemma_exec_one(is, c2, mem, 0);
            lemma_exec_split(is, c, mem, k1 + ri.len(), 1);
            assert(exec_c(is, c, mem, k1 + ri.len() + 1) == Some(c3));
        },
    }
}

/// The return code: `mov x0, x6; ret`.
pub(crate) open spec fn ret_insns() -> Seq<Insn> {
    seq![Insn::MovX0X6, Insn::Ret]
}

/// The return code's simulation: the run ends with x6 in x0.
pub(crate) proof fn lemma_ret(is: Seq<Insn>, c: Cm, mem: Mem, ret: int)
    requires
        c.m.x.len() == 32,
        c.m.pc == ret,
        at_code(is, ret, ret_insns()),
    ensures
        exec_c(is, c, mem, 1) matches Some(d) && d.m.pc == ret + 1 && d.m.x[0] == c.m.x[6] && is[d.m.pc] == Insn::Ret && d.out
            == c.out,
{
    assert(is[ret + 0] == ret_insns()[0] && ret + 0 == ret);
    assert(is[ret + 1] == ret_insns()[1]);
    lemma_s_mov_x0(c, mem);
    lemma_exec_one(is, c, mem, 0);
}

/// x6's encoding of the last match: its end, or `usize::MAX` for none.
pub(crate) open spec fn enc(f: Option<usize>) -> int {
    match f {
        Some(e) => e as int,
        None => usize::MAX as int,
    }
}

/// The machine state `c` stands for the IR state `st`: at block `st.b`'s
/// head, at its position, with its path, output and last match.
pub(crate) open spec fn rel(c: Cm, st: IrState, heads: Seq<int>) -> bool {
    &&& 0 <= st.b < heads.len()
    &&& c.m.pc == heads[st.b]
    &&& c.m.x[2] == st.pos
    &&& c.path == st.path
    &&& c.out == st.out
    &&& c.m.x[6] == enc(st.found)
}

/// The code reaches a state standing for `st` from `c`.
pub(crate) open spec fn reach_rel(is: Seq<Insn>, c: Cm, mem: Mem, st: IrState, heads: Seq<int>) -> bool {
    exists|k: nat| #[trigger] exec_c(is, c, mem, k) matches Some(d) && rel(d, st, heads) && sane(d, mem) && 0 <= d.m.pc < is.len()
        && (forall|r: int| 0 <= r < 32 && r != 2 && r != 6 && r != 8 && r != 9 && r != 10 && r != 11 ==> #[trigger] d.m.x[r] == c.m.x[r])
}

/// An edge whose code is a lone `b ret` (so the dispatch walk runs on to
/// the return): `Stop`, or a `wins` edge after a record with no looks.
pub(crate) open spec fn stops_at_once(e: Edge, rec: Option<Record>) -> bool {
    match e {
        Edge::Stop => true,
        Edge::Go { wins, .. } => wins && rec is Some && rec->0.looks == 0,
    }
}

/// The head of the block an edge goes to (the return for `Stop`).
pub(crate) open spec fn head_of(e: Edge, heads: Seq<int>, ret: int) -> int {
    match e {
        Edge::Go { to, .. } => if (to as int) < heads.len() {
            heads[to as int]
        } else {
            ret
        },
        Edge::Stop => ret,
    }
}

/// Class `cl`'s edge code from the step's dispatch at `a`: the walk ends at
/// the return for an edge that stops at once, else at the edge's template.
pub(crate) open spec fn edge_ok(is: Seq<Insn>, p: Program, blk: Block, cl: u8, a: int, heads: Seq<int>, ret: int) -> bool {
    let e = edge_spec(blk, cl);
    let w = walk0(is, a, cl as int, is.len() as nat);
    &&& w is Some
    &&& stops_at_once(e, blk.record) ==> w->0 == ret
    &&& !stops_at_once(e, blk.record) ==> at_code(is, w->0, edge_insns(e, blk.record, p.newline, p.width_spec() as int, w->0, ret, head_of(e, heads, ret)))
    &&& 0 <= head_of(e, heads, ret) < is.len()
}

/// Block `b`'s code, with its labels `end`, `next` and `step`: the run
/// (a vector scan, when it has one, behind its gate or not, then the
/// unit-at-a-time loop), the step's record and its edges, and the end
/// code.
pub(crate) open spec fn block_ok(is: Seq<Insn>, p: Program, b: int, heads: Seq<int>, ret: int, end: int, next: int, step: int) -> bool {
    let blk = p.blocks@[b];
    let n = p.slots as int;
    let nl = p.newline;
    let a = step + recpart_insns(blk.record, n, nl, step).len();
    let h = super::vsim::scalar_head(is, blk, heads[b], next);
    &&& h == heads[b] || super::vsim::vec_ok(is, p, blk, heads[b], h) || super::vsim::gate_ok(is, p, blk, heads[b], h, end, step)
    &&& run_ok(is, p, blk, h, end, next, step)
    &&& at_code(is, step, recpart_insns(blk.record, n, nl, step))
    &&& at_code(is, end, endpart_insns(blk.end, n, nl, end, ret))
    &&& forall|u: int| 0 <= u < 256 && !blk.run@.contains(#[trigger] p.classes@[u]) ==> edge_ok(is, p, blk, p.classes@[u], a, heads, ret)
}

/// A witness of [`reach_rec`].
pub(crate) proof fn reach_rec_get(is: Seq<Insn>, c: Cm, mem: Mem, to: int, rec: Option<Record>, n: int, recorded: bool) -> (r: (nat, Cm))
    requires
        reach_rec(is, c, mem, to, rec, n, recorded),
    ensures
        exec_c(is, c, mem, r.0) == Some(r.1),
        ({
            let d = r.1;
            &&& d.m.pc == to && d.m.x.len() == 32
            &&& forall|q: int| 0 <= q < 32 && q != 6 && q != 8 && q != 10 && q != 11 ==> #[trigger] d.m.x[q] == c.m.x[q]
            &&& forall|q: int| 0 <= q < 32 ==> 0 <= #[trigger] d.m.x[q] < m64()
            &&& d.path == c.path && rec_flag(d, rec, recorded)
            &&& recorded ==> d.out == record_spec(c.path, n, rec->0.saves, c.m.x[2] as usize, c.out) && d.m.x[6] == c.m.x[2]
            &&& !recorded ==> d.out == c.out && d.m.x[6] == c.m.x[6]
        }),
{
    let k = choose|k: nat| #[trigger] exec_c(is, c, mem, k) matches Some(d) && d.m.pc == to && d.m.x.len() == 32
        && (forall|r: int| 0 <= r < 32 && r != 6 && r != 8 && r != 10 && r != 11 ==> #[trigger] d.m.x[r] == c.m.x[r])
        && (forall|r: int| 0 <= r < 32 ==> 0 <= #[trigger] d.m.x[r] < m64()) && d.path == c.path && rec_flag(d, rec, recorded)
        && (recorded ==> d.out == record_spec(c.path, n, rec->0.saves, c.m.x[2] as usize, c.out) && d.m.x[6] == c.m.x[2])
        && (!recorded ==> d.out == c.out && d.m.x[6] == c.m.x[6]);
    (k, exec_c(is, c, mem, k)->0)
}

/// A witness of [`reach_ret`].
pub(crate) proof fn reach_ret_get(is: Seq<Insn>, c: Cm, mem: Mem, ret: int, f6: int, out: Seq<usize>) -> (r: (nat, Cm))
    requires
        reach_ret(is, c, mem, ret, f6, out),
    ensures
        exec_c(is, c, mem, r.0) == Some(r.1),
        r.1.m.pc == ret && r.1.m.x.len() == 32 && r.1.m.x[6] == f6 && r.1.out == out,
        forall|q: int| 0 <= q < 32 ==> 0 <= #[trigger] r.1.m.x[q] < m64(),
        forall|q: int| 0 <= q < 32 && q != 2 && q != 6 && q != 8 && q != 9 && q != 10 && q != 11 ==> #[trigger] r.1.m.x[q] == c.m.x[q],
{
    let k = choose|k: nat| #[trigger] exec_c(is, c, mem, k) matches Some(d) && d.m.pc == ret && d.m.x.len() == 32 && d.m.x[6] == f6
        && d.out == out && (forall|r: int| 0 <= r < 32 ==> 0 <= #[trigger] d.m.x[r] < m64())
        && (forall|r: int| 0 <= r < 32 && r != 2 && r != 6 && r != 8 && r != 9 && r != 10 && r != 11 ==> #[trigger] d.m.x[r] == c.m.x[r]);
    (k, exec_c(is, c, mem, k)->0)
}

/// A witness of [`reach_go`].
pub(crate) proof fn reach_go_get(is: Seq<Insn>, c: Cm, mem: Mem, to: int, saves: u32) -> (r: (nat, Cm))
    requires
        reach_go(is, c, mem, to, saves),
    ensures
        exec_c(is, c, mem, r.0) == Some(r.1),
        r.1.m.pc == to && r.1.m.x.len() == 32 && r.1.m.x[2] == c.m.x[2] + 1,
        forall|q: int| 0 <= q < 32 && q != 2 && q != 10 && q != 11 ==> #[trigger] r.1.m.x[q] == c.m.x[q],
        forall|q: int| 0 <= q < 32 ==> 0 <= #[trigger] r.1.m.x[q] < m64(),
        r.1.out == c.out && r.1.path == save_spec(c.path, saves, c.m.x[2] as usize),
{
    let k = choose|k: nat| #[trigger] exec_c(is, c, mem, k) matches Some(d) && d.m.pc == to && d.m.x.len() == 32
        && d.m.x[2] == c.m.x[2] + 1 && (forall|r: int| 0 <= r < 32 && r != 2 && r != 10 && r != 11 ==> #[trigger] d.m.x[r] == c.m.x[r])
        && (forall|r: int| 0 <= r < 32 ==> 0 <= #[trigger] d.m.x[r] < m64()) && d.out == c.out && d.path == save_spec(
        c.path,
        saves,
        c.m.x[2] as usize,
    );
    (k, exec_c(is, c, mem, k)->0)
}

/// What the turn lemmas need of the code and the memory: a program of at
/// most 0x8000 words (every branch in range), the return code at `ret`,
/// the tables in memory, and block `b`'s code.
pub(crate) open spec fn turn_pre(
    is: Seq<Insn>,
    p: Program,
    mem: Mem,
    heads: Seq<int>,
    ret: int,
    b: int,
    end: int,
    next: int,
    step: int,
) -> bool {
    code_pre(is, p, heads, ret, b, end, next, step) && mem_ok(mem, p)
}

/// What the memory must be: the subject's length a `usize`, the word
/// table the ABI's (its word flags and range constants), and the class
/// table the program's.
pub(crate) open spec fn mem_ok(mem: Mem, p: Program) -> bool {
    &&& mem.slots == p.width_spec()
    &&& mem.subj.len() <= usize::MAX
    &&& wtab_ok(mem)
    &&& super::vsim::wtab_splat(mem)
    &&& cls_ok(mem, p)
}

/// What block `b`'s code must be, with its labels.
pub(crate) open spec fn code_pre(is: Seq<Insn>, p: Program, heads: Seq<int>, ret: int, b: int, end: int, next: int, step: int) -> bool {
    &&& is.len() <= 0x8000
    &&& p.wf()
    &&& 0 <= b < p.blocks@.len()
    &&& heads.len() == p.blocks@.len()
    &&& 0 <= heads[b] < is.len()
    &&& 0 <= ret < is.len()
    &&& 0 <= end < is.len() && 0 <= step < is.len()
    &&& p.classes@.len() == 256
    &&& (block_ok(is, p, b, heads, ret, end, next, step) || stop_block(is, p, b, heads, ret))
}

/// A block that stops at once (the dead state's): no run, no record, no
/// end record and only `Stop` edges, its code a lone `b ret`.
pub(crate) open spec fn stop_block(is: Seq<Insn>, p: Program, b: int, heads: Seq<int>, ret: int) -> bool {
    let blk = p.blocks@[b];
    &&& blk.run@.len() == 0
    &&& blk.record is None
    &&& blk.end is None
    &&& blk.default is Stop
    &&& forall|j: int| 0 <= j < blk.arms@.len() ==> (#[trigger] blk.arms@[j]).1 is Stop
    &&& at_code(is, heads[b], seq![Insn::B { imm: rel26(heads[b], ret) }])
}

/// A turn that reaches the subject's end: the end record, then the return,
/// as `ir_turn` says.
pub(crate) proof fn lemma_turn_end(
    is: Seq<Insn>,
    p: Program,
    mem: Mem,
    st: IrState,
    c: Cm,
    heads: Seq<int>,
    ret: int,
    end: int,
    next: int,
    step: int,
)
    requires
        turn_pre(is, p, mem, heads, ret, st.b, end, next, step),
        sane(c, mem),
        rel(c, st, heads),
        run_end(p, p.blocks@[st.b], mem.subj, st.pos) >= mem.subj.len(),
        block_ok(is, p, st.b, heads, ret, end, next, step),
    ensures
        ir_turn(p, mem.subj, st) matches Err((f, o)) && reach_ret(is, c, mem, ret, enc(f), o),
{
    let blk = p.blocks@[st.b];
    let s = mem.subj;
    super::vsim::lemma_vrun(is, p, blk, mem, c, heads[st.b], super::vsim::scalar_head(is, blk, heads[st.b], next), end, next, step);
    let e = run_end(p, blk, s, st.pos);
    lemma_run_end_le(p, blk, s, st.pos);
    let (k1, d1) = reach_at_get(is, c, mem, end, e);
    assert(sane(d1, mem));
    lemma_endpart(is, d1, mem, blk.end, p.slots as int, p.newline, end, ret);
    let taken = blk.end is Some && looks_spec(blk.end->0.looks, s, s.len() as int, p.newline);
    let (found, out, _) = take_record(p, s, st, blk.end, s.len() as int);
    assert(d1.m.x[2] == s.len());
    assert(0 <= c.m.x[1] < m64());
    assert(s.len() <= usize::MAX);
    assert(((s.len() as int) as usize) as int == s.len() as int);
    assert(d1.m.x[6] == c.m.x[6]);
    let f6 = if taken { s.len() as int } else { d1.m.x[6] };
    let o = if taken {
        record_spec(d1.path, p.slots as int, blk.end->0.saves, d1.m.x[2] as usize, d1.out)
    } else {
        d1.out
    };
    let (k2, d2) = reach_ret_get(is, d1, mem, ret, f6, o);
    lemma_exec_split(is, c, mem, k1, k2);
    assert(enc(found) == f6);
    assert(out == o);
    assert(exec_c(is, c, mem, k1 + k2) == Some(d2));
}

/// A run ends at or before the subject's end, from a position in it.
pub(crate) proof fn lemma_run_end_le(p: Program, b: Block, s: Seq<u8>, pos: int)
    requires
        0 <= pos <= s.len(),
    ensures
        pos <= run_end(p, b, s, pos) <= s.len(),
{
    super::spec::lemma_run_end(p, b, s, pos);
}

/// Where a run ends before the subject's end, the unit's class leaves it.
pub(crate) proof fn lemma_run_end_leaves(p: Program, b: Block, s: Seq<u8>, pos: int)
    requires
        0 <= pos <= s.len(),
        run_end(p, b, s, pos) < s.len(),
    ensures
        !b.run@.contains(class_at(p, s, run_end(p, b, s, pos))),
    decreases s.len() - pos,
{
    if pos < s.len() && b.run@.contains(class_at(p, s, pos)) {
        lemma_run_end_leaves(p, b, s, pos + 1);
    }
}

/// The edge part of a turn, from the state after the step's record (at the
/// dispatch `a`, the class in w9): as `ir_turn` says from the record's
/// result on.
pub(crate) proof fn lemma_turn_edge(
    is: Seq<Insn>,
    p: Program,
    mem: Mem,
    st: IrState,
    d2: Cm,
    heads: Seq<int>,
    ret: int,
    a: int,
    e: int,
    found: Option<usize>,
    out: Seq<usize>,
    recorded: bool,
)
    requires
        is.len() <= 0x8000,
        p.wf(),
        0 <= st.b < p.blocks@.len(),
        heads.len() == p.blocks@.len(),
        0 <= heads[st.b] < is.len(),
        0 <= ret < is.len(),
        wtab_ok(mem),
        mem.slots == p.width_spec(),
        sane(d2, mem),
        d2.m.pc == a,
        0 <= e < mem.subj.len(),
        e <= usize::MAX,
        d2.m.x[2] == e,
        d2.m.x[9] == class_at(p, mem.subj, e) as int,
        rec_flag(d2, p.blocks@[st.b].record, recorded),
        d2.path == st.path,
        d2.out == out,
        d2.m.x[6] == enc(found),
        edge_ok(is, p, p.blocks@[st.b], class_at(p, mem.subj, e), a, heads, ret),
        recorded == (p.blocks@[st.b].record is Some && looks_spec(p.blocks@[st.b].record->0.looks, mem.subj, e, p.newline)),
    ensures
        ({
            let blk = p.blocks@[st.b];
            match edge_spec(blk, class_at(p, mem.subj, e)) {
                Edge::Stop => reach_ret(is, d2, mem, ret, enc(found), out),
                Edge::Go { looks, saves, wins, to } => if wins && recorded {
                    reach_ret(is, d2, mem, ret, enc(found), out)
                } else if looks != 0 && !looks_spec(looks, mem.subj, e, p.newline) {
                    reach_ret(is, d2, mem, ret, enc(found), out)
                } else {
                    reach_rel(
                        is,
                        d2,
                        mem,
                        IrState { b: to as int, pos: e + 1, path: save_spec(st.path, saves, e as usize), found, out },
                        heads,
                    )
                },
            }
        }),
{
    let blk = p.blocks@[st.b];
    let cl = class_at(p, mem.subj, e);
    let ed = edge_spec(blk, cl);
    assert(super::block_wf(blk, p.blocks@.len() as int));
    super::spec::lemma_edge_wf(blk, cl, 0, p.blocks@.len() as int);
    let w = walk0(is, a, cl as int, is.len() as nat)->0;
    lemma_walk0(is, a, cl as int, d2.m.fa, d2.m.fb, is.len() as nat);
    assert(w32(d2.m.x[9]) == cl as int);
    lemma_walk(is, d2, mem, cl as int, is.len() as nat);
    let (k3, d3) = reach_get(is, d2, mem, w);
    lemma_kept_sane(d3, d2, mem);
    if stops_at_once(ed, blk.record) {
        if let Edge::Go { wins, .. } = ed {
            assert(0u8 & 1u8 == 0 && 0u8 & 2u8 == 0 && 0u8 & 4u8 == 0 && 0u8 & 8u8 == 0 && 0u8 & 16u8 == 0 && 0u8 & 32u8 == 0) by (bit_vector);
            assert(recorded);
        }
        assert(exec_c(is, d2, mem, k3) == Some(d3));
        return;
    }
    assert(rec_flag(d3, blk.record, recorded));
    lemma_edge(is, d3, mem, ed, blk.record, recorded, p.newline, p.width_spec() as int, w, ret, head_of(ed, heads, ret));
    match ed {
        Edge::Stop => {},
        Edge::Go { looks, saves, wins, to } => {
            if wins && recorded {
                lemma_reach_after(is, d2, d3, mem, k3, ret);
                let (k4, d4) = reach_get(is, d3, mem, ret);
                lemma_exec_split(is, d2, mem, k3, k4);
                assert(exec_c(is, d2, mem, k3 + k4) == Some(d4));
            } else if looks != 0 && !looks_spec(looks, mem.subj, e, p.newline) {
                let (k4, d4) = reach_get(is, d3, mem, ret);
                lemma_exec_split(is, d2, mem, k3, k4);
                assert(exec_c(is, d2, mem, k3 + k4) == Some(d4));
            } else {
                let (k4, d4) = reach_go_get(is, d3, mem, head_of(ed, heads, ret), saves);
                lemma_exec_split(is, d2, mem, k3, k4);
                assert(exec_c(is, d2, mem, k3 + k4) == Some(d4));
                let nx = IrState { b: to as int, pos: e + 1, path: save_spec(st.path, saves, e as usize), found, out };
                assert(d4.m.x[2] == e + 1);
                assert(sane(d4, mem));
                assert(rel(d4, nx, heads));
            }
        },
    }
}

/// What the code does for one IR turn from a state standing for `st`:
/// it returns with the turn's match and output when the turn ends, else
/// it reaches a state standing for the next.
pub(crate) open spec fn turn_done(is: Seq<Insn>, p: Program, mem: Mem, st: IrState, c: Cm, heads: Seq<int>, ret: int) -> bool {
    match ir_turn(p, mem.subj, st) {
        Err((f, o)) => reach_ret(is, c, mem, ret, enc(f), o),
        Ok(nx) => reach_rel(is, c, mem, nx, heads),
    }
}

/// Reaching the return or a next state after some steps that kept the rest
/// is reaching it from the start.
pub(crate) proof fn lemma_turn_after(
    is: Seq<Insn>,
    p: Program,
    mem: Mem,
    st: IrState,
    c: Cm,
    d: Cm,
    k: nat,
    heads: Seq<int>,
    ret: int,
)
    requires
        exec_c(is, c, mem, k) == Some(d),
        forall|q: int| 0 <= q < 32 && q != 2 && q != 6 && q != 8 && q != 9 && q != 10 && q != 11 ==> #[trigger] d.m.x[q] == c.m.x[q],
        turn_done(is, p, mem, st, d, heads, ret),
    ensures
        turn_done(is, p, mem, st, c, heads, ret),
{
    match ir_turn(p, mem.subj, st) {
        Err((f, o)) => {
            let (j, e) = reach_ret_get(is, d, mem, ret, enc(f), o);
            lemma_exec_split(is, c, mem, k, j);
            assert(exec_c(is, c, mem, k + j) == Some(e));
        },
        Ok(nx) => {
            let j = choose|j: nat| #[trigger] exec_c(is, d, mem, j) matches Some(e) && rel(e, nx, heads) && sane(e, mem) && 0 <= e.m.pc < is.len()
                && (forall|r: int| 0 <= r < 32 && r != 2 && r != 6 && r != 8 && r != 9 && r != 10 && r != 11 ==> #[trigger] e.m.x[r] == d.m.x[r]);
            let e = exec_c(is, d, mem, j)->0;
            lemma_exec_split(is, c, mem, k, j);
            assert(exec_c(is, c, mem, k + j) == Some(e));
        },
    }
}

/// One IR turn, simulated: from a state standing for `st` at block
/// `st.b`'s head, the code does what [`ir_turn`] says.
pub(crate) proof fn lemma_turn(
    is: Seq<Insn>,
    p: Program,
    mem: Mem,
    st: IrState,
    c: Cm,
    heads: Seq<int>,
    ret: int,
    end: int,
    next: int,
    step: int,
)
    requires
        turn_pre(is, p, mem, heads, ret, st.b, end, next, step),
        sane(c, mem),
        rel(c, st, heads),
    ensures
        turn_done(is, p, mem, st, c, heads, ret),
{
    if !block_ok(is, p, st.b, heads, ret, end, next, step) {
        lemma_turn_stop(is, p, mem, st, c, heads, ret, end, next, step);
        return;
    }
    let blk = p.blocks@[st.b];
    let s = mem.subj;
    let e = run_end(p, blk, s, st.pos);
    lemma_run_end_le(p, blk, s, st.pos);
    if e >= s.len() {
        lemma_turn_end(is, p, mem, st, c, heads, ret, end, next, step);
        return;
    }
    super::vsim::lemma_vrun(is, p, blk, mem, c, heads[st.b], super::vsim::scalar_head(is, blk, heads[st.b], next), end, next, step);
    let (k1, d1) = reach_at_get(is, c, mem, step, e);
    assert(sane(d1, mem));
    let n = p.slots as int;
    lemma_recpart(is, d1, mem, blk.record, n, p.newline, step);
    let a = step + recpart_insns(blk.record, n, p.newline, step).len();
    let recorded = blk.record is Some && looks_spec(blk.record->0.looks, s, e, p.newline);
    let (k2, d2) = reach_rec_get(is, d1, mem, a, blk.record, n, recorded);
    lemma_exec_split(is, c, mem, k1, k2);
    let (found, out, rd) = take_record(p, s, st, blk.record, e);
    assert(rd == recorded);
    assert(0 <= c.m.x[1] < m64());
    assert(((e as usize) as int) == e);
    assert(d2.m.x[6] == enc(found));
    assert(d2.out == out);
    assert(d2.m.x[9] == d1.m.x[9]);
    lemma_run_end_leaves(p, blk, s, st.pos);
    let cl = class_at(p, s, e);
    assert(0 <= s[e] < 256);
    assert(p.classes@[s[e] as int] == cl);
    assert(edge_ok(is, p, blk, cl, a, heads, ret));
    assert(d2.out.len() == mem.slots) by {
        if recorded {
            assert(record_spec(d1.path, n, blk.record->0.saves, d1.m.x[2] as usize, d1.out).len() == d1.out.len());
        }
    }
    assert(sane(d2, mem));
    lemma_turn_edge(is, p, mem, st, d2, heads, ret, a, e, found, out, recorded);
    assert(turn_done(is, p, mem, st, d2, heads, ret));
    lemma_turn_after(is, p, mem, st, c, d2, k1 + k2, heads, ret);
}

/// What the whole code must be for JS3, with each block's head and labels
/// (`lay[b]`: its end, next and step): the entry (`bti c; b start`), the
/// return code at 2, and every block's code.
pub(crate) open spec fn native_ok(is: Seq<Insn>, p: Program, mem: Mem, heads: Seq<int>, lay: Seq<(int, int, int)>) -> bool {
    native_code(is, p, heads, lay) && mem_ok(mem, p)
}

/// What the code must be for JS3: [`native_ok`] but the memory.
pub(crate) open spec fn native_code(is: Seq<Insn>, p: Program, heads: Seq<int>, lay: Seq<(int, int, int)>) -> bool {
    &&& is.len() >= 4
    &&& at_code(is, 2, ret_insns())
    &&& p.wf()
    &&& heads.len() == p.blocks@.len()
    &&& is[0] == Insn::Bti
    &&& is[1] == Insn::B { imm: rel26(1, heads[p.start as int]) }
    &&& 0 <= heads[p.start as int] < is.len()
    &&& lay.len() == p.blocks@.len()
    &&& forall|b: int|
        0 <= b < p.blocks@.len() && 0 <= heads[b] < is.len() ==> #[trigger] code_pre(is, p, heads, 2, b, lay[b].0, lay[b].1, lay[b].2)
}

/// The search, simulated: from a state standing for `st`, the code
/// returns with the match and output `ir_run` gives.
pub(crate) proof fn lemma_search(
    is: Seq<Insn>,
    p: Program,
    mem: Mem,
    heads: Seq<int>,
    lay: Seq<(int, int, int)>,
    st: IrState,
    c: Cm,
    fuel: nat,
)
    requires
        native_ok(is, p, mem, heads, lay),
        sane(c, mem),
        rel(c, st, heads),
        0 <= c.m.pc < is.len(),
        ir_run(p, mem.subj, st, fuel) is Some,
    ensures
        ({
            let (f, o) = ir_run(p, mem.subj, st, fuel)->0;
            reach_ret(is, c, mem, 2, enc(f), o)
        }),
    decreases fuel,
{
    let b = st.b;
    assert(0 <= b < p.blocks@.len());
    assert(turn_pre(is, p, mem, heads, 2, b, lay[b].0, lay[b].1, lay[b].2));
    lemma_turn(is, p, mem, st, c, heads, 2, lay[b].0, lay[b].1, lay[b].2);
    match ir_turn(p, mem.subj, st) {
        Err((f, o)) => {},
        Ok(nx) => {
            let j = choose|j: nat| #[trigger] exec_c(is, c, mem, j) matches Some(e) && rel(e, nx, heads) && sane(e, mem) && 0 <= e.m.pc < is.len()
                && (forall|r: int| 0 <= r < 32 && r != 2 && r != 6 && r != 8 && r != 9 && r != 10 && r != 11 ==> #[trigger] e.m.x[r] == c.m.x[r]);
            let d = exec_c(is, c, mem, j)->0;
            lemma_search(is, p, mem, heads, lay, nx, d, (fuel - 1) as nat);
            let (f, o) = ir_run(p, mem.subj, nx, (fuel - 1) as nat)->0;
            let (k, e) = reach_ret_get(is, d, mem, 2, enc(f), o);
            lemma_exec_split(is, c, mem, j, k);
            assert(exec_c(is, c, mem, j + k) == Some(e));
        },
    }
}

/// JS3: the native code, run from the entry on a subject,
/// a start and fresh slot arrays, returns the match `ir_search` gives (in
/// x0, `usize::MAX` for none) with its output slots.
pub(crate) proof fn lemma_native(is: Seq<Insn>, p: Program, mem: Mem, heads: Seq<int>, lay: Seq<(int, int, int)>, c0: Cm)
    requires
        native_ok(is, p, mem, heads, lay),
        sane(c0, mem),
        c0.m.pc == 0,
        c0.m.x[6] == usize::MAX as int,
        c0.path == Seq::new(mem.slots, |j: int| usize::MAX),
        ir_search(p, mem.subj, c0.m.x[2], c0.out) is Some,
    ensures
        ({
            let (f, o) = ir_search(p, mem.subj, c0.m.x[2], c0.out)->0;
            exists|k: nat| #[trigger] exec_c(is, c0, mem, k) matches Some(d) && 0 <= d.m.pc < is.len() && is[d.m.pc] == Insn::Ret
                && d.m.x[0] == enc(f) && d.out == o
        }),
{
    let st = ir_start(p, c0.m.x[2], c0.out);
    assert(turn_pre(is, p, mem, heads, 2, p.start as int, lay[p.start as int].0, lay[p.start as int].1, lay[p.start as int].2));
    // bti c; b start
    reveal(step_c);
    let c1 = one(is, c0, mem);
    lemma_exec_one(is, c0, mem, 1);
    assert(c1.m.pc == 1 && c1.m.x == c0.m.x && c1.out == c0.out && c1.path == c0.path);
    lemma_rel26(1, heads[p.start as int]);
    lemma_s_b(c1, rel26(1, heads[p.start as int]), mem);
    let c2 = one(is, c1, mem);
    lemma_exec_one(is, c1, mem, 0);
    assert(exec_c(is, c0, mem, 2) == Some(c2));
    assert(c2.path =~= st.path);
    assert(rel(c2, st, heads));
    assert(sane(c2, mem));
    lemma_search(is, p, mem, heads, lay, st, c2, (mem.subj.len() - c0.m.x[2] + 1) as nat);
    let (f, o) = ir_search(p, mem.subj, c0.m.x[2], c0.out)->0;
    let (k3, d3) = reach_ret_get(is, c2, mem, 2, enc(f), o);
    lemma_exec_split(is, c0, mem, 2, k3);
    lemma_ret(is, d3, mem, 2);
    let d4 = exec_c(is, d3, mem, 1)->0;
    lemma_exec_split(is, c0, mem, 2 + k3, 1);
    assert(exec_c(is, c0, mem, 2 + k3 + 1) == Some(d4));
}

/// An edge's code after its `wins` part: the looks (to the return when they
/// fail), then the saves, the advance and the branch to the head.
pub(crate) proof fn lemma_edge_rest(
    is: Seq<Insn>,
    d: Cm,
    mem: Mem,
    looks: u8,
    saves: u32,
    nl: u8,
    w: int,
    q1: int,
    ret: int,
    head: int,
)
    requires
        sane(d, mem),
        w == mem.slots,
        wtab_ok(mem),
        d.m.pc == q1,
        d.m.x[2] < d.m.x[1],
        ({
            let l = part(looks != 0, looks_insns(looks, nl, q1, ret));
            let q2 = q1 + l.len();
            let s = save_insns(saves, 0, w);
            let q3 = q2 + s.len();
            at_code(is, q1, l + s + seq![Insn::AddX2, Insn::B { imm: rel26(q3 + 1, head) }])
        }),
        -0x1_8000 <= ret - q1 < 0x1_8000,
        -0xF8_0000 <= head - q1 < 0xF8_0000,
    ensures
        looks != 0 && !looks_spec(looks, mem.subj, d.m.x[2], nl) ==> reach(is, d, mem, ret),
        !(looks != 0 && !looks_spec(looks, mem.subj, d.m.x[2], nl)) ==> reach_go(is, d, mem, head, saves),
{
    let l = part(looks != 0, looks_insns(looks, nl, q1, ret));
    let q2 = q1 + l.len();
    let s = save_insns(saves, 0, w);
    let q3 = q2 + s.len();
    let tl = seq![Insn::AddX2, Insn::B { imm: rel26(q3 + 1, head) }];
    lemma_at_code_split(is, q1, l, s + tl);
    assert(l + s + tl == l + (s + tl));
    lemma_save_len(saves, 0, w);
    lemma_looks_len(looks, nl, q1, ret);
    let mut e = d;
    let mut k: nat = 0;
    if looks != 0 {
        lemma_looks(is, d, mem, looks, nl, q1, ret);
        if !looks_spec(looks, mem.subj, d.m.x[2], nl) {
            return;
        }
        let (k2, d2) = reach_get(is, d, mem, q2);
        e = d2;
        k = k2;
    } else {
        assert(exec_c(is, d, mem, 0) == Some(d));
    }
    assert(exec_c(is, d, mem, k) == Some(e) && e.m.pc == q2 && kept(e, d));
    lemma_kept_sane(e, d, mem);
    lemma_edge_tail(is, e, mem, saves, w, q2, head);
    lemma_go_after(is, d, e, mem, k, head, saves);
}

/// Every edge of a block whose arms and default all stop is `Stop`.
pub(crate) proof fn lemma_stops(b: Block, c: u8, i: int)
    requires
        b.default is Stop,
        forall|j: int| 0 <= j < b.arms@.len() ==> (#[trigger] b.arms@[j]).1 is Stop,
    ensures
        super::spec::edge_from(b, c, i) is Stop,
    decreases b.arms@.len() - i,
{
    if 0 <= i < b.arms@.len() && !b.arms@[i].0@.contains(c) {
        lemma_stops(b, c, i + 1);
    }
}

/// A turn in a block that stops at once: its `b ret` ends the search with
/// the match and output as they are, as `ir_turn` does.
pub(crate) proof fn lemma_turn_stop(
    is: Seq<Insn>,
    p: Program,
    mem: Mem,
    st: IrState,
    c: Cm,
    heads: Seq<int>,
    ret: int,
    end: int,
    next: int,
    step: int,
)
    requires
        turn_pre(is, p, mem, heads, ret, st.b, end, next, step),
        stop_block(is, p, st.b, heads, ret),
        sane(c, mem),
        rel(c, st, heads),
    ensures
        turn_done(is, p, mem, st, c, heads, ret),
{
    let blk = p.blocks@[st.b];
    let s = mem.subj;
    let h = heads[st.b];
    assert(run_end(p, blk, s, st.pos) == st.pos);
    if st.pos < s.len() {
        lemma_stops(blk, class_at(p, s, st.pos), 0);
    }
    lemma_rel26(h, ret);
    assert(is[h + 0] == (seq![Insn::B { imm: rel26(h, ret) }])[0] && h + 0 == h);
    lemma_s_b(c, rel26(h, ret), mem);
    let c1 = one(is, c, mem);
    lemma_exec_one(is, c, mem, 0);
    assert(exec_c(is, c, mem, 1) == Some(c1));
    assert(c1.m.pc == ret);
}

} // verus!
