//! The neutral meaning with the backtracking profile's memory, and the
//! backtracking JIT's theorems over it (docs/jit.md section 2.5).
//!
//! [`nstep_b`] is [`super::nstep`] with the memory `btsim::step_b` gives
//! the aarch64 instructions: the subject and the class map read, the
//! block's words and the frame region's words read and written, and the
//! vector registers' lanes (`lanes`). It is written from its own body over
//! the operations, and defined exactly on the backtracking profile's
//! operations ([`nbt`]: every word of the lowering of `check::wf_bt`), so
//! it claims nothing of a form `btsim` does not model
//! ([`lemma_nstep_b_dom`]). [`lemma_a64_step_b`] and [`lemma_a64_steps_b`]
//! prove aarch64's lowering refines it one operation at a time, an operation of
//! one word or a vector operation's words, so the placed code's run
//! (`btsim::exec_b`) is the operations' run ([`nexec_b`],
//! [`lemma_a64_exec_b`]).
//!
//! The theorems are then the aarch64 ones, read at the operations:
//! - JS3' ([`lemma_bt_native`]): a call whose operations' run
//!   ([`nbt_ran`]: [`nexec_b`] from the ABI's entry, for every operation
//!   sequence whose placed aarch64 code the words are) returned status 0,
//!   1 or 3 answers the search (`btcall::bt_searched`), and keeps every
//!   block word outside the store range ([`lemma_bt_kept`]);
//! - JS1 ([`lemma_cert_bt_safe`]) and JS2 ([`lemma_cert_bt_steps`]):
//!   certified operations' run stays in the code and in bounds, and
//!   returns within the bound the code's length gives.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::btcall::{
    bt_block0, bt_kept, bt_ran, bt_run_from, bt_searched, bt_vk, calls_ok,
    lemma_bt_kept as a64_bt_kept, lemma_bt_kept_is as a64_bt_kept_is,
    lemma_bt_native as a64_bt_native, lemma_bt_native_is as a64_bt_native_is, lemma_bt_ran_of,
    words_bt,
};
#[cfg(verus_keep_ghost)]
use super::super::btcheck::{
    BtEnv, Facts, Shape, cert_bt, entry_bt, holds_bt, inv_bt, kept_bt,
    lemma_cert_bt_safe as a64_cert_bt_safe, lemma_cert_bt_steps as a64_cert_bt_steps, ok_bt,
    safe_bt, shape_ok, succ_bt, unit_a, wmax,
};
#[cfg(verus_keep_ghost)]
use super::super::btenc::B_HI;
#[cfg(verus_keep_ghost)]
use super::super::btrun::{lemma_exec_run, loads_b, sized_b};
#[cfg(verus_keep_ghost)]
use super::super::btsim::{BMem, Bm, exec_b, fr_word, loaded_b, step_b, vec_b, vregs_b};
#[cfg(verus_keep_ghost)]
use super::super::btvalidate::{BtLayout, bt_program_code, bt_program_insns};
#[cfg(verus_keep_ghost)]
use super::super::check::{Insn, Mach, m64, step, wf_bt};
#[cfg(verus_keep_ghost)]
use super::super::lanes::{
    and_lanes, clz64, cmhi_lanes, cmhs_lanes, le64, lew, orr_lanes, rbit64, shrn_lanes, sub_lanes,
    umaxv_lanes,
};
#[cfg(verus_keep_ghost)]
use super::super::vsim::vset;
#[cfg(verus_keep_ghost)]
use super::lin::nrange_lanes;
#[cfg(verus_keep_ghost)]
use super::{
    Op, a64, a64_at, a64_ats, a64_code, a64_placed, a64s, alen, at_word, lemma_a64_ats,
    lemma_a64_code_lift, lemma_a64_placed, lemma_a64_run, lemma_a64_step, lemma_a64s, lemma_alen,
    lemma_code_unit, lemma_flags_next, lemma_lift_code_one, lemma_nwf, lemma_nwf_unit,
    lemma_placed_len, lemma_placed_word, lemma_pos, lemma_pos_in, lemma_pos_unit, lift_code, multi,
    nflags_ok, nlive_after, no_multi, nrun, nstep, nwf, nwf_code, pos, wlen, wvs,
};
#[cfg(verus_keep_ghost)]
use crate::vm::prog::Program;

verus! {

/// The value `o` loads from `c`, or the scalar a vector-to-scalar move or
/// a bit count makes; 0 for an operation that makes none. A vector
/// operation of more than one word makes its last word's.
pub(crate) open spec fn nloaded_b(c: Bm, o: Op, mem: BMem) -> int {
    let x = c.m.x;
    match o {
        Op::LoadUnit { m, .. } => mem.subj[x[m as int]] as int,
        Op::LoadTable { t, .. } => if t == 9 {
            mem.cls[x[t as int]] as int
        } else {
            mem.fold[x[t as int] - super::super::btcheck::FOLD] as int
        },
        Op::LoadBlk { k, .. } => c.blk[k as int],
        Op::LoadFrame { k, .. } => c.fr[fr_word(mem, x[16], k)],
        Op::VMaxToW => lew((c.v)(5)),
        Op::VMaskToX => le64((c.v)(5)) as int,
        Op::RevBits => rbit64(x[10] as u64) as int,
        Op::LeadZeros => clz64(x[10] as u64) as int,
        Op::VMaskNarrow => le64(shrn_lanes((c.v)(4))) as int,
        Op::VFirst => clz64(rbit64(x[10] as u64)) as int,
        _ => 0,
    }
}

/// The vector registers after the vector operation `o` from `c`: the
/// subject load reads 16 units at the position, the constant pair range
/// `k`'s 32 bytes past the class map, and the rest write one register (a
/// range two or three, `lin::nrange_lanes`) with their `lanes` function of
/// the registers they name.
pub(crate) open spec fn nvregs_b(c: Bm, o: Op, mem: BMem) -> spec_fn(int) -> Seq<u8> {
    let v = c.v;
    let x = c.m.x;
    match o {
        Op::VLoad => vset(v, 0, mem.subj.subrange(x[2], x[2] + 16)),
        Op::VConstPair { k } => vset(
            vset(v, 16 + 2 * k, mem.vk.subrange(32 * k, 32 * k + 16)),
            17 + 2 * k,
            mem.vk.subrange(32 * k + 16, 32 * k + 32),
        ),
        Op::VSub { m } => vset(v, 1, sub_lanes(v(0), v(m as int))),
        Op::VAtLeast { i: d, n } => vset(v, d as int, cmhs_lanes(v(n as int), v(1))),
        Op::VAbove { i: d, m } => vset(v, d as int, cmhi_lanes(v(1), v(m as int))),
        Op::VNarrow => vset(v, 5, shrn_lanes(v(4))),
        Op::VOr => vset(v, 4, orr_lanes(v(4), v(1))),
        Op::VAnd => vset(v, 4, and_lanes(v(4), v(1))),
        Op::VMax => vset(v, 5, umaxv_lanes(v(4))),
        Op::VRange { k, exit } => nrange_lanes(v, k, exit),
        Op::VMaskNarrow => vset(v, 5, shrn_lanes(v(4))),
        _ => v,
    }
}

/// The operations that write a vector register, as `btsim::vec_b` has
/// their words do; [`nstep_b`] reads this only for the profile's
/// operations ([`nbt`]).
pub(crate) open spec fn nvec_b(o: Op) -> bool {
    o is VLoad || o is VConstPair || o is VSub || o is VAtLeast || o is VAbove || o is VNarrow || o is VOr || o is VAnd
        || o is VMax || o is VRange || o is VMaskNarrow
}

/// The operations of the backtracking profile: every word of the aarch64
/// lowering ([`super::a64s`]) is of `check::wf_bt`, the forms and
/// operands the bt theorems admit. [`nstep_b`] gives these, and only
/// these, a meaning ([`lemma_nstep_b_dom`]): `btsim::step_b` leaves the
/// registers and memory as they were for a form it does not model, which
/// is no meaning to lower another architecture against.
pub(crate) open spec fn nbt(o: Op) -> bool {
    forall|i: int| 0 <= i < alen(o) ==> wf_bt(#[trigger] a64s(o)[i])
}

/// Every operation of `os` is [`nbt`].
pub(crate) open spec fn nbt_code(os: Seq<Op>) -> bool {
    forall|q: int| 0 <= q < os.len() ==> nbt(#[trigger] os[q])
}

/// An operation of one word is [`nbt`] exactly when its lowering is of
/// `check::wf_bt`.
pub(crate) proof fn lemma_nbt_one(o: Op)
    requires
        !multi(o),
    ensures
        nbt(o) == wf_bt(a64(o)),
{
    lemma_a64s(o);
    lemma_alen(o);
    assert(a64s(o)[0] == a64(o));
}

/// Operations whose placed code is the profile's words
/// (`btcall::words_bt`) are each of the profile: a word placed at its
/// own operation's lowering, but for a branch, whose field the placement
/// sets and whose own field `nwf` bounds as `check::wf_bt` does.
pub(crate) proof fn lemma_nbt_placed(ws: Seq<u32>, os: Seq<Op>)
    requires
        nwf_code(os),
        words_bt(ws, a64_placed(os)),
    ensures
        nbt_code(os),
{
    assert forall|q: int| 0 <= q < os.len() implies nbt(#[trigger] os[q]) by {
        let o = os[q];
        lemma_alen(o);
        lemma_a64s(o);
        lemma_a64_ats(os, q);
        assert(nwf(o) && 0 <= q < os.len());
        assert forall|i: int| 0 <= i < alen(o) implies wf_bt(#[trigger] a64s(o)[i]) by {
            lemma_placed_word(os, q, i);
            assert(wf_bt(a64_placed(os)[pos(os, q) + i]));
            if !multi(o) {
                assert(wf_bt(a64_at(os, q)));
            }
        }
    }
}

/// `o` run from `c` with memory `mem`: for an operation of the profile
/// ([`nbt`]), [`nstep`] with the loaded value, and the stores into the
/// block and the frame region; no meaning for any other.
#[verifier::opaque]
pub(crate) open spec fn nstep_b(c: Bm, o: Op, mem: BMem) -> Option<Bm> {
    if !nbt(o) {
        None
    } else {
        match nstep(c.m, o, nloaded_b(c, o, mem)) {
            None => None,
            Some(m) => {
                let x = c.m.x;
                Some(
                    match o {
                        Op::StoreBlk { t, k } => Bm { m, blk: c.blk.update(k as int, x[t as int]), ..c },
                        Op::StoreFrame { t, k } => Bm { m, fr: c.fr.update(fr_word(mem, x[6], k), x[t as int]), ..c },
                        _ => if nvec_b(o) {
                            Bm { m, v: nvregs_b(c, o, mem), ..c }
                        } else {
                            Bm { m, ..c }
                        },
                    },
                )
            },
        }
    }
}

/// [`nstep_b`]'s domain: `o` has a meaning exactly when it is of the
/// profile ([`nbt`]) and does not return.
pub(crate) proof fn lemma_nstep_b_dom(c: Bm, o: Op, mem: BMem)
    ensures
        nstep_b(c, o, mem) is Some <==> nbt(o) && !(o is Ret),
{
    reveal(nstep_b);
}

/// `k` operations of `os` from `c`: `None` once it returns or leaves the
/// code.
pub(crate) open spec fn nexec_b(os: Seq<Op>, c: Bm, mem: BMem, k: nat) -> Option<Bm>
    decreases k,
{
    if k == 0 {
        Some(c)
    } else if 0 <= c.m.pc < os.len() {
        match nstep_b(c, os[c.m.pc], mem) {
            None => None,
            Some(n) => nexec_b(os, n, mem, (k - 1) as nat),
        }
    } else {
        None
    }
}

/// The lowering of an operation of one word loads what the operation
/// loads.
pub(crate) proof fn lemma_a64_loaded_b(c: Bm, o: Op, mem: BMem)
    requires
        !multi(o),
    ensures
        loaded_b(c, a64(o), mem) == nloaded_b(c, o, mem),
{
    match o {
        Op::LoadUnit { .. } => {},
        Op::LoadTable { .. } => {},
        Op::LoadBlk { .. } => {},
        Op::LoadFrame { .. } => {},
        Op::VMaxToW => {},
        Op::VMaskToX => {},
        Op::RevBits => {},
        Op::LeadZeros => {},
        _ => {},
    }
}

/// The lowering of an operation of one word writes the vector registers
/// the operation writes, with the same lanes.
pub(crate) proof fn lemma_a64_vregs_b(c: Bm, o: Op, mem: BMem)
    requires
        !multi(o),
    ensures
        vec_b(a64(o)) == nvec_b(o),
        vregs_b(c, a64(o), mem) == nvregs_b(c, o, mem),
{
    match o {
        Op::VLoad => {},
        Op::VConstPair { .. } => {},
        Op::VSub { .. } => {},
        Op::VAtLeast { .. } => {},
        Op::VAbove { .. } => {},
        Op::VNarrow => {},
        Op::VOr => {},
        Op::VAnd => {},
        Op::VMax => {},
        _ => {},
    }
}

/// The aarch64 lowering refines the neutral meaning with memory, one
/// operation of one word of the profile at a time: `a64(o)` run from `c`
/// (`btsim::step_b`) is `o` run from `c`, registers, block, frame region
/// and vector registers alike.
pub(crate) proof fn lemma_a64_step_b(c: Bm, o: Op, mem: BMem)
    requires
        !multi(o),
        nbt(o),
    ensures
        step_b(c, a64(o), mem) == nstep_b(c, o, mem),
{
    reveal(step_b);
    reveal(nstep_b);
    lemma_a64_loaded_b(c, o, mem);
    lemma_a64_vregs_b(c, o, mem);
    lemma_a64_step(c.m, o, nloaded_b(c, o, mem));
    match o {
        Op::StoreBlk { .. } => {},
        Op::StoreFrame { .. } => {},
        _ => {},
    }
}

/// `c` with its pc moved to `pc`.
pub(crate) open spec fn at_pc_b(c: Bm, pc: int) -> Bm {
    Bm { m: Mach { pc, ..c.m }, ..c }
}

/// One word of a vector operation's lowering in the profile's model: the
/// checker's step with the loaded value, and the lanes of a form the
/// model writes.
proof fn lemma_word_b(c: Bm, i: Insn, mem: BMem)
    requires
        i is VSub || i is VCmhs || i is VCmhi || i is VOrr || i is VAnd || i is Umaxv || i is Shrn || i is FmovW10
            || i is FmovX10 || i is Rbit || i is Clz || i is AddX2Lsr,
    ensures
        step_b(c, i, mem) == Some(
            Bm {
                m: step(c.m, i, loaded_b(c, i, mem))->0,
                v: if vec_b(i) {
                    vregs_b(c, i, mem)
                } else {
                    c.v
                },
                ..c
            },
        ),
        step(c.m, i, loaded_b(c, i, mem)) is Some,
{
    reveal(step_b);
}

/// [`lemma_a64_steps_b`] for a range: the vector forms write the lanes
/// `lin::nrange_lanes` composes.
#[verifier::spinoff_prover]
proof fn lemma_steps_b_range(is: Seq<Insn>, c: Bm, k: u32, exit: bool, mem: BMem)
    requires
        0 <= c.m.pc,
        c.m.pc + alen(Op::VRange { k, exit }) <= is.len(),
        forall|i: int| 0 <= i < alen(Op::VRange { k, exit }) ==> is[c.m.pc + i] == #[trigger] a64s(Op::VRange { k, exit })[i],
    ensures
        exec_b(is, c, mem, alen(Op::VRange { k, exit }) as nat) == Some(
            Bm { m: Mach { pc: c.m.pc + alen(Op::VRange { k, exit }), ..c.m }, v: nrange_lanes(c.v, k, exit), ..c },
        ),
{
    let o = Op::VRange { k, exit };
    let w = a64s(o);
    let q = c.m.pc;
    assert(is[q + 0] == w[0]);
    assert(is[q + 1] == w[1]);
    lemma_word_b(c, w[0], mem);
    let c1 = step_b(c, w[0], mem)->0;
    lemma_word_b(c1, w[1], mem);
    let c2 = step_b(c1, w[1], mem)->0;
    assert(exec_b(is, c2, mem, 0) == Some(c2));
    assert(exec_b(is, c1, mem, 1) == Some(c2));
    assert(exec_b(is, c, mem, 2) == Some(c2));
    if k != 0 {
        assert(is[q + 2] == w[2]);
        lemma_word_b(c2, w[2], mem);
        let c3 = step_b(c2, w[2], mem)->0;
        assert(exec_b(is, c3, mem, 0) == Some(c3));
        assert(exec_b(is, c2, mem, 1) == Some(c3));
        assert(exec_b(is, c1, mem, 2) == Some(c3));
        assert(exec_b(is, c, mem, 3) == Some(c3));
        assert(c3.v == nrange_lanes(c.v, k, exit));
        assert(c3.m == Mach { pc: q + 3, ..c.m });
    } else {
        assert(c2.v == nrange_lanes(c.v, k, exit));
        assert(c2.m == Mach { pc: q + 2, ..c.m });
    }
}

/// [`lemma_a64_steps_b`] for the mask: `shrn` writes v5, and the move its
/// low 64 bits to x10.
#[verifier::spinoff_prover]
proof fn lemma_steps_b_mask(is: Seq<Insn>, c: Bm, o: Op, mem: BMem)
    requires
        o is VMaskNarrow,
        nbt(o),
        0 <= c.m.pc,
        c.m.pc + 2 <= is.len(),
        is[c.m.pc] == a64s(o)[0],
        is[c.m.pc + 1] == a64s(o)[1],
    ensures
        exec_b(is, c, mem, 2) == Some(at_pc_b(nstep_b(c, o, mem)->0, c.m.pc + 2)),
{
    let q = c.m.pc;
    lemma_word_b(c, a64s(o)[0], mem);
    let c1 = step_b(c, a64s(o)[0], mem)->0;
    lemma_word_b(c1, a64s(o)[1], mem);
    let c2 = step_b(c1, a64s(o)[1], mem)->0;
    assert(exec_b(is, c2, mem, 0) == Some(c2));
    assert(exec_b(is, c1, mem, 1) == Some(c2));
    assert(exec_b(is, c, mem, 2) == Some(c2));
    reveal(nstep_b);
}

/// [`lemma_a64_steps_b`] for the first lane: `rbit` and `clz` write x10,
/// and the add moves the position by a quarter of the count.
#[verifier::spinoff_prover]
proof fn lemma_steps_b_first(is: Seq<Insn>, c: Bm, mem: BMem)
    requires
        nbt(Op::VFirst),
        c.m.x.len() == 32,
        0 <= c.m.pc,
        c.m.pc + 3 <= is.len(),
        is[c.m.pc] == Insn::Rbit,
        is[c.m.pc + 1] == Insn::Clz,
        is[c.m.pc + 2] == Insn::AddX2Lsr,
    ensures
        exec_b(is, c, mem, 3) == Some(at_pc_b(nstep_b(c, Op::VFirst, mem)->0, c.m.pc + 3)),
{
    let q = c.m.pc;
    let x = c.m.x;
    lemma_word_b(c, Insn::Rbit, mem);
    let c1 = step_b(c, Insn::Rbit, mem)->0;
    let r = rbit64(x[10] as u64);
    assert((r as int) % m64() == r as int);
    assert(c1.m.x == x.update(10, r as int));
    lemma_word_b(c1, Insn::Clz, mem);
    let c2 = step_b(c1, Insn::Clz, mem)->0;
    lemma_word_b(c2, Insn::AddX2Lsr, mem);
    let c3 = step_b(c2, Insn::AddX2Lsr, mem)->0;
    assert(exec_b(is, c3, mem, 0) == Some(c3));
    assert(exec_b(is, c2, mem, 1) == Some(c3));
    assert(exec_b(is, c1, mem, 2) == Some(c3));
    assert(exec_b(is, c, mem, 3) == Some(c3));
    reveal(nstep_b);
    let v = nloaded_b(c, Op::VFirst, mem);
    assert(c3.m.x =~= x.update(10, v % 65).update(2, (x[2] + (v % 65) / 4) % m64()));
}

/// The aarch64 lowering of a vector operation of more than one word
/// of the profile refines its meaning with memory: its words
/// ([`super::a64s`]), run from `c` at the first, are `o` run from `c`, at
/// the word past them.
pub(crate) proof fn lemma_a64_steps_b(is: Seq<Insn>, c: Bm, o: Op, mem: BMem)
    requires
        multi(o),
        nbt(o),
        c.m.x.len() == 32,
        0 <= c.m.pc,
        c.m.pc + alen(o) <= is.len(),
        forall|i: int| 0 <= i < alen(o) ==> is[c.m.pc + i] == #[trigger] a64s(o)[i],
    ensures
        exec_b(is, c, mem, alen(o) as nat) == Some(at_pc_b(nstep_b(c, o, mem)->0, c.m.pc + alen(o))),
{
    assert(is[c.m.pc + 0] == a64s(o)[0]);
    assert(is[c.m.pc + 1] == a64s(o)[1]);
    match o {
        Op::VRange { k, exit } => {
            lemma_steps_b_range(is, c, k, exit, mem);
            reveal(nstep_b);
            reveal(super::nstep_bt);
        },
        Op::VFirst => {
            assert(is[c.m.pc + 2] == a64s(o)[2]);
            lemma_steps_b_first(is, c, mem);
        },
        _ => lemma_steps_b_mask(is, c, o, mem),
    }
}

/// A vector operation of more than one word of the profile runs alike
/// from any pc: its meaning does not read the pc, and it goes to the next
/// operation.
#[verifier::spinoff_prover]
proof fn lemma_nstep_b_pc(c: Bm, o: Op, mem: BMem, w: int)
    requires
        multi(o),
        nbt(o),
    ensures
        nstep_b(c, o, mem) is Some,
        nstep_b(c, o, mem)->0.m.pc == c.m.pc + 1,
        nstep_b(at_pc_b(c, w), o, mem) == Some(at_pc_b(nstep_b(c, o, mem)->0, w + 1)),
{
    reveal(nstep_b);
    match o {
        Op::VRange { .. } => reveal(super::nstep_bt),
        _ => {},
    }
}

/// The operations' code, each operation of one word of the profile
/// lowered on its own, runs as the operations do: the same state after
/// every step.
pub(crate) proof fn lemma_code_exec_b(os: Seq<Op>, c: Bm, mem: BMem, k: nat)
    requires
        no_multi(os),
        nbt_code(os),
    ensures
        exec_b(a64_code(os), c, mem, k) == nexec_b(os, c, mem, k),
    decreases k,
{
    lemma_code_unit(os);
    if k > 0 && 0 <= c.m.pc < os.len() {
        assert(a64_code(os)[c.m.pc] == a64(os[c.m.pc]));
        lemma_a64_step_b(c, os[c.m.pc], mem);
        if let Some(n) = nstep_b(c, os[c.m.pc], mem) {
            lemma_code_exec_b(os, n, mem, (k - 1) as nat);
        }
    }
}

/// `c` with its pc, an operation's index in `os`, at that operation's
/// word.
pub(crate) open spec fn at_b(os: Seq<Op>, c: Bm) -> Bm {
    Bm { m: at_word(os, c.m), ..c }
}

/// One operation of `os` of the profile, placed: its words, run from its
/// word, are the operation run, at the next operation's word.
pub(crate) proof fn lemma_placed_op_b(os: Seq<Op>, c: Bm, mem: BMem)
    requires
        nwf_code(os),
        0 <= c.m.pc < os.len(),
        nbt(os[c.m.pc]),
        c.m.x.len() == 32,
    ensures
        exec_b(a64_placed(os), at_b(os, c), mem, alen(os[c.m.pc]) as nat) == match nstep_b(c, os[c.m.pc], mem) {
            None => None::<Bm>,
            Some(n) => Some(at_b(os, n)),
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
        lemma_a64_steps_b(is, at_b(os, c), o, mem);
        lemma_nstep_b_pc(c, o, mem, pos(os, q));
        assert(at_b(os, c) == at_pc_b(c, pos(os, q)));
        assert(at_pc_b(nstep_b(at_b(os, c), o, mem)->0, pos(os, q) + alen(o)) == at_b(os, nstep_b(c, o, mem)->0));
    } else {
        let a = at_b(os, c);
        assert(is[pos(os, q)] == a64_at(os, q));
        reveal(nstep_b);
        reveal(step_b);
        lemma_a64_loaded_b(c, o, mem);
        lemma_a64_vregs_b(c, o, mem);
        super::lemma_placed_step(os, c.m, nloaded_b(c, o, mem));
        assert(loaded_b(a, a64_at(os, q), mem) == nloaded_b(c, o, mem));
        assert(vec_b(a64_at(os, q)) == nvec_b(o));
        assert(vregs_b(a, a64_at(os, q), mem) == nvregs_b(c, o, mem));
        match step_b(a, a64_at(os, q), mem) {
            Some(n) => assert(exec_b(is, n, mem, 0) == Some(n)),
            None => {},
        }
    }
}

/// The words the placed code runs for the first `k` operations [`nexec_b`]
/// runs from `c`: each operation's [`alen`].
pub(crate) open spec fn wsteps_b(os: Seq<Op>, c: Bm, mem: BMem, k: nat) -> nat
    decreases k,
{
    if k > 0 && 0 <= c.m.pc < os.len() {
        match nstep_b(c, os[c.m.pc], mem) {
            Some(n) => alen(os[c.m.pc]) as nat + wsteps_b(os, n, mem, (k - 1) as nat),
            None => alen(os[c.m.pc]) as nat,
        }
    } else {
        0
    }
}

/// Running `j` steps, then `k`, is running `j + k`.
proof fn lemma_exec_b_split(is: Seq<Insn>, c: Bm, mem: BMem, j: nat, k: nat)
    ensures
        exec_b(is, c, mem, j + k) == match exec_b(is, c, mem, j) {
            None => None,
            Some(d) => exec_b(is, d, mem, k),
        },
    decreases j,
{
    if j > 0 && 0 <= c.m.pc < is.len() {
        if let Some(n) = step_b(c, is[c.m.pc], mem) {
            lemma_exec_b_split(is, n, mem, (j - 1) as nat, k);
            assert((j - 1) as nat + k == (j + k - 1) as nat);
        }
    }
}

/// The placed code runs as the operations do: from an operation's word,
/// through the words of the first `k` operations ([`wsteps_b`]), the
/// state is the operations' at its operation's word.
pub(crate) proof fn lemma_a64_exec_b(os: Seq<Op>, c: Bm, mem: BMem, k: nat)
    requires
        nwf_code(os),
        c.m.x.len() == 32,
    ensures
        nexec_b(os, c, mem, k) matches Some(d) ==> exec_b(a64_placed(os), at_b(os, c), mem, wsteps_b(os, c, mem, k))
            == Some(at_b(os, d)),
    decreases k,
{
    if k > 0 && 0 <= c.m.pc < os.len() {
        if let Some(n) = nstep_b(c, os[c.m.pc], mem) {
            reveal(nstep_b);
            super::lemma_nstep_len(c.m, os[c.m.pc], nloaded_b(c, os[c.m.pc], mem));
            lemma_a64_exec_b(os, n, mem, (k - 1) as nat);
            lemma_placed_op_b(os, c, mem);
            lemma_exec_b_split(a64_placed(os), at_b(os, c), mem, alen(os[c.m.pc]) as nat, wsteps_b(os, n, mem, (k - 1) as nat));
        }
    }
}

/// [`lemma_a64_exec_b`] with every operation one word of the profile: the
/// placed code's run is the operations' run, step for step.
proof fn lemma_a64_exec_b_unit(os: Seq<Op>, c: Bm, mem: BMem, k: nat)
    requires
        nwf_code(os),
        no_multi(os),
        nbt_code(os),
    ensures
        exec_b(a64_placed(os), c, mem, k) == nexec_b(os, c, mem, k),
{
    lemma_a64_placed(os);
    lemma_code_exec_b(os, c, mem, k);
}

/// Whether the flags are live after `k` operations of `os` from `c`
/// ([`nexec_b`]), `live` at `c`.
pub(crate) open spec fn nlive_b(os: Seq<Op>, c: Bm, mem: BMem, live: bool, k: nat) -> bool
    decreases k,
{
    if k > 0 && 0 <= c.m.pc < os.len() {
        match nstep_b(c, os[c.m.pc], mem) {
            None => live,
            Some(n) => nlive_b(os, n, mem, nlive_after(live, os[c.m.pc]), (k - 1) as nat),
        }
    } else {
        live
    }
}

/// Under the flags rule, every `Br` the operations' run ([`nexec_b`])
/// reaches reads live flags, given live flags at a `Br` it starts from.
pub(crate) proof fn lemma_flags_live_b(os: Seq<Op>, c: Bm, mem: BMem, live: bool, k: nat)
    requires
        nflags_ok(os),
        0 <= c.m.pc < os.len() && os[c.m.pc] is Br ==> live,
    ensures
        nexec_b(os, c, mem, k) matches Some(d) && 0 <= d.m.pc < os.len() && os[d.m.pc] is Br ==> nlive_b(os, c, mem, live, k),
    decreases k,
{
    if k > 0 && 0 <= c.m.pc < os.len() {
        reveal(nstep_b);
        if let Some(n) = nstep_b(c, os[c.m.pc], mem) {
            lemma_flags_next(os, c.m, live, n.m.pc);
            lemma_flags_live_b(os, n, mem, nlive_after(live, os[c.m.pc]), (k - 1) as nat);
        }
    }
}

/// `d` is at a return of `os`.
pub(crate) open spec fn nfin(os: Seq<Op>, d: Bm) -> bool {
    0 <= d.m.pc < os.len() && os[d.m.pc] is Ret
}

/// `btcall::bt_run_from` over the operations: from the entry the
/// backtracking ABI gives, with the window, the class map, the block's
/// words and room for the frame region's, the operations' run ([`nexec_b`])
/// reaches a return in `k` steps with status `s` in x0 and the block
/// `blk`.
pub(crate) open spec fn nbt_run_from(
    os: Seq<Op>,
    sh: Shape,
    cls: Seq<u8>,
    w: Seq<u8>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
    e: BtEnv,
    c0: Bm,
    mem: BMem,
    k: nat,
) -> bool {
    &&& entry_bt(c0.m, e)
    &&& sized_b(c0, mem, e, sh)
    &&& e.len == w.len()
    &&& c0.m.x[2] == at
    &&& mem.subj == w
    &&& mem.cls == cls.subrange(0, 256)
    &&& mem.vk == cls.subrange(256, 320)
    &&& mem.fold == cls.subrange(320, 576)
    &&& c0.blk == blk0
    &&& forall|i: int| 0 <= i < c0.fr.len() ==> 0 <= #[trigger] c0.fr[i] < m64()
    &&& nexec_b(os, c0, mem, k) matches Some(d) && nfin(os, d) && d.m.x[0] == s && d.blk == blk
}

/// `btcall::bt_ran` over the operations: for every [`nwf`](super::nwf)
/// operation sequence whose placed aarch64 code the words `ws` are, a run
/// of it from the ABI's entry that returned status `s` and the block
/// `blk` ([`nbt_run_from`]).
pub(crate) open spec fn nbt_ran(
    ws: Seq<u32>,
    sh: Shape,
    cls: Seq<u8>,
    w: Seq<u8>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
) -> bool {
    forall|os: Seq<Op>|
        nwf_code(os) && #[trigger] words_bt(ws, a64_placed(os)) ==> exists|e: BtEnv, c0: Bm, mem: BMem, k: nat|
            #[trigger] nbt_run_from(os, sh, cls, w, at, blk0, s, blk, e, c0, mem, k)
}

/// The operations' run is the lowered code's: [`nbt_ran`] gives
/// `btcall::bt_ran`. Every instruction sequence the words are is the
/// placed code of its lift, whose operations are each one word
/// ([`super::lemma_a64_code_lift`], [`super::lemma_a64_placed`]), and
/// whose run is the lowered run step for step
/// ([`lemma_a64_exec_b_unit`]).
pub(crate) proof fn lemma_bt_ran(
    ws: Seq<u32>,
    sh: Shape,
    cls: Seq<u8>,
    w: Seq<u8>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
)
    requires
        nbt_ran(ws, sh, cls, w, at, blk0, s, blk),
    ensures
        bt_ran(ws, sh, cls, w, at, blk0, s, blk),
{
    assert forall|is: Seq<Insn>| #[trigger] words_bt(ws, is) implies exists|e: BtEnv, c0: Bm, mem: BMem, k: nat|
        #[trigger] bt_run_from(is, sh, cls, w, at, blk0, s, blk, e, c0, mem, k) by {
        let os = lift_code(is);
        lemma_a64_code_lift(is);
        lemma_lift_code_one(is);
        lemma_code_unit(os);
        assert forall|q: int| 0 <= q < os.len() implies nwf(#[trigger] os[q]) && nbt(os[q]) by {
            assert(a64(os[q]) == a64_code(os)[q]);
            lemma_nwf(os[q]);
            assert(wf_bt(is[q]));
            lemma_nbt_one(os[q]);
        }
        lemma_nwf_unit(os);
        lemma_a64_placed(os);
        assert(words_bt(ws, a64_placed(os)));
        let (e, c0, mem, k) = choose|e: BtEnv, c0: Bm, mem: BMem, k: nat|
            #[trigger] nbt_run_from(os, sh, cls, w, at, blk0, s, blk, e, c0, mem, k);
        lemma_a64_exec_b_unit(os, c0, mem, k);
        let d = nexec_b(os, c0, mem, k)->0;
        assert(is[d.m.pc] == a64(os[d.m.pc]));
        assert(bt_run_from(is, sh, cls, w, at, blk0, s, blk, e, c0, mem, k));
    }
    lemma_bt_ran_of(ws, sh, cls, w, at, blk0, s, blk);
}

/// JS3' over the operations: code `bt_program_code` accepted for `p`
/// whose operations' run ([`nbt_ran`]) from a block `bt_block0`
/// describes, with the layout's class map, over a window of at most
/// `isize::MAX` units whose length is at least the last start, returned
/// status 0, 1 or 3, answers the search as the state model's attempts
/// within the credit word's steps each (`btcall::bt_searched`). From
/// `btcall::lemma_bt_native` through [`lemma_bt_ran`].
pub(crate) proof fn lemma_bt_native(
    ws: Seq<u32>,
    p: Program<u8>,
    sh: Shape,
    l: BtLayout,
    cls: Seq<u8>,
    w: Seq<u8>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
)
    requires
        bt_program_code(ws, p, sh, l),
        cls.len() == 576,
        cls.subrange(0, 256) == l.cls@,
        cls.subrange(256, 320) == bt_vk(l),
        cls.subrange(320, 576) == l.fold@,
        0 <= at <= w.len(),
        w.len() <= isize::MAX,
        bt_block0(l, blk0, at),
        calls_ok(l, blk0),
        blk0[B_HI as int] <= w.len(),
        nbt_ran(ws, sh, cls, w, at, blk0, s, blk),
        s == 0 || s == 1 || s == 3,
    ensures
        bt_searched(p, w, at, blk0, s, blk, l),
{
    lemma_bt_ran(ws, sh, cls, w, at, blk0, s, blk);
    a64_bt_native(ws, p, sh, l, cls, w, at, blk0, s, blk);
}

/// A call of certified code whose operations' run ([`nbt_ran`]) returned
/// keeps every block word outside the store range (`btcall::bt_kept`).
/// From `btcall::lemma_bt_kept` through [`lemma_bt_ran`].
pub(crate) proof fn lemma_bt_kept(
    ws: Seq<u32>,
    p: Program<u8>,
    sh: Shape,
    l: BtLayout,
    cls: Seq<u8>,
    w: Seq<u8>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
)
    requires
        bt_program_code(ws, p, sh, l),
        nbt_ran(ws, sh, cls, w, at, blk0, s, blk),
    ensures
        bt_kept(sh, blk0, blk),
{
    lemma_bt_ran(ws, sh, cls, w, at, blk0, s, blk);
    a64_bt_kept(ws, p, sh, l, cls, w, at, blk0, s, blk);
}

/// One run of the operations ([`nbt_run_from`]) is a run of their placed
/// code (`btcall::bt_run_from`) from the same entry, to the return's word
/// with the same status and block: [`lemma_a64_exec_b`], the entry at
/// word 0 and a return's word `ret`.
proof fn lemma_bt_run_placed(
    os: Seq<Op>,
    sh: Shape,
    cls: Seq<u8>,
    w: Seq<u8>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
    e: BtEnv,
    c0: Bm,
    mem: BMem,
    k: nat,
)
    requires
        nwf_code(os),
        nbt_run_from(os, sh, cls, w, at, blk0, s, blk, e, c0, mem, k),
    ensures
        bt_run_from(a64_placed(os), sh, cls, w, at, blk0, s, blk, e, c0, mem, wsteps_b(os, c0, mem, k)),
{
    lemma_a64_exec_b(os, c0, mem, k);
    lemma_pos(os, 0);
    assert(at_b(os, c0) == c0);
    let d = nexec_b(os, c0, mem, k)->0;
    let q = d.m.pc;
    lemma_placed_len(os);
    lemma_pos_in(os, q);
    lemma_a64_ats(os, q);
    lemma_placed_word(os, q, 0);
    lemma_alen(os[q]);
    lemma_a64s(os[q]);
    assert(a64_placed(os)[pos(os, q)] == a64(os[q]));
}

/// JS3' over one run of the operations: operations `os` whose placed
/// code `btvalidate::bt_program_insns` names (the emitter's, `btemit::emit`)
/// and whose run ([`nbt_run_from`]) from a block `bt_block0` describes, with
/// the layout's class map, over a window of at most `isize::MAX` units
/// whose length is at least the last start, returned status 0, 1 or 3,
/// answer the search as the state model's attempts within the credit
/// word's steps each (`btcall::bt_searched`). Unlike [`lemma_bt_native`]
/// it asks for a run of these operations only, not of every sequence
/// whose placed code the words are: what an architecture that runs these
/// operations' own lowering can supply.
pub(crate) proof fn lemma_bt_native_of(
    os: Seq<Op>,
    ws: Seq<u32>,
    p: Program<u8>,
    sh: Shape,
    l: BtLayout,
    cls: Seq<u8>,
    w: Seq<u8>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
    e: BtEnv,
    c0: Bm,
    mem: BMem,
    k: nat,
)
    requires
        nwf_code(os),
        bt_program_insns(ws, a64_placed(os), p, sh, l),
        cls.len() == 576,
        cls.subrange(0, 256) == l.cls@,
        cls.subrange(256, 320) == bt_vk(l),
        cls.subrange(320, 576) == l.fold@,
        0 <= at <= w.len(),
        w.len() <= isize::MAX,
        bt_block0(l, blk0, at),
        calls_ok(l, blk0),
        blk0[B_HI as int] <= w.len(),
        nbt_run_from(os, sh, cls, w, at, blk0, s, blk, e, c0, mem, k),
        s == 0 || s == 1 || s == 3,
    ensures
        bt_searched(p, w, at, blk0, s, blk, l),
{
    lemma_bt_run_placed(os, sh, cls, w, at, blk0, s, blk, e, c0, mem, k);
    a64_bt_native_is(ws, a64_placed(os), p, sh, l, cls, w, at, blk0, s, blk, e, c0, mem, wsteps_b(os, c0, mem, k));
}

/// [`lemma_bt_kept`] over one run of the operations, as
/// [`lemma_bt_native_of`].
pub(crate) proof fn lemma_bt_kept_of(
    os: Seq<Op>,
    ws: Seq<u32>,
    p: Program<u8>,
    sh: Shape,
    l: BtLayout,
    cls: Seq<u8>,
    w: Seq<u8>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
    e: BtEnv,
    c0: Bm,
    mem: BMem,
    k: nat,
)
    requires
        nwf_code(os),
        bt_program_insns(ws, a64_placed(os), p, sh, l),
        nbt_run_from(os, sh, cls, w, at, blk0, s, blk, e, c0, mem, k),
    ensures
        bt_kept(sh, blk0, blk),
{
    lemma_bt_run_placed(os, sh, cls, w, at, blk0, s, blk, e, c0, mem, k);
    a64_bt_kept_is(ws, a64_placed(os), p, sh, l, cls, w, at, blk0, s, blk, e, c0, mem, wsteps_b(os, c0, mem, k));
}

/// A state at its operation's word holds what the state holds: the
/// invariant, the facts, the accesses and the ABI's registers read no pc.
proof fn lemma_at_same_b(m: Mach, a: Mach, m0: Mach, f: Facts, i: Insn, e: BtEnv, sh: Shape)
    requires
        a.x == m.x,
        a.fa == m.fa,
        a.fb == m.fb,
    ensures
        inv_bt(a, e) == inv_bt(m, e),
        holds_bt(f, a, e, sh) == holds_bt(f, m, e, sh),
        safe_bt(a, i, e, sh) == safe_bt(m, i, e, sh),
        kept_bt(a, m0) == kept_bt(m, m0),
{
}

/// JS1 over the operations: certified [`nwf`](super::nwf) operations
/// (their placed aarch64 code certified, `btcheck::cert_bt`) run from the
/// entry reach only states inside the code that hold their word's facts,
/// keep the ABI's registers, and whose operation's placed first word is in
/// bounds (`btcheck::safe_bt`); a vector operation's other words access
/// nothing. From `btcheck::lemma_cert_bt_safe` through
/// [`super::lemma_a64_run`].
pub(crate) proof fn lemma_cert_bt_safe(
    ws: Seq<u32>,
    os: Seq<Op>,
    fs: Seq<Facts>,
    sh: Shape,
    e: BtEnv,
    m0: Mach,
    vs: Seq<int>,
    k: nat,
)
    requires
        nwf_code(os),
        cert_bt(ws, a64_placed(os), fs, sh),
        entry_bt(m0, e),
    ensures
        nrun(os, m0, vs, k) matches Some(m) ==> 0 <= m.pc < os.len() && inv_bt(m, e) && holds_bt(fs[pos(os, m.pc)], m, e, sh)
            && safe_bt(m, a64_at(os, m.pc), e, sh) && kept_bt(m, m0),
{
    lemma_a64_run(os, m0, vs, k);
    lemma_pos(os, 0);
    assert(at_word(os, m0) == m0);
    if let Some(m) = nrun(os, m0, vs, k) {
        let w = wvs(os, m0, vs, k);
        a64_cert_bt_safe(ws, a64_placed(os), fs, sh, e, m0, w, w.len() as nat);
        let a = at_word(os, m);
        lemma_placed_len(os);
        lemma_pos_in(os, m.pc);
        lemma_a64_ats(os, m.pc);
        lemma_placed_word(os, m.pc, 0);
        assert(a64_placed(os)[a.pc] == a64_ats(os, m.pc)[0]);
        lemma_at_same_b(m, a, m0, fs[pos(os, m.pc)], a64_at(os, m.pc), e, sh);
    }
}

/// JS1 over the operations' run with memory ([`nexec_b`]), as
/// [`lemma_cert_bt_safe`] over [`nrun`]: certified
/// [`nwf`](super::nwf) operations run from the entry, with any memory,
/// reach only states inside the code that hold the invariant and their
/// word's facts and whose operation's placed first word is in bounds
/// (`btcheck::safe_bt`). The operations' run is the placed code's
/// ([`lemma_a64_exec_b`]), which is the checker's run reading the values
/// it loads (`btrun::lemma_exec_run`), so `btcheck::lemma_cert_bt_safe`
/// holds of it. This exposes the neutral state at each operation to
/// another architecture's transport, which reads its accesses' bounds
/// here.
pub(crate) proof fn lemma_cert_bt_safe_b(
    ws: Seq<u32>,
    os: Seq<Op>,
    fs: Seq<Facts>,
    sh: Shape,
    e: BtEnv,
    c0: Bm,
    mem: BMem,
    k: nat,
)
    requires
        nwf_code(os),
        cert_bt(ws, a64_placed(os), fs, sh),
        entry_bt(c0.m, e),
    ensures
        nexec_b(os, c0, mem, k) matches Some(d) ==> 0 <= d.m.pc < os.len() && inv_bt(d.m, e) && holds_bt(
            fs[pos(os, d.m.pc)],
            d.m,
            e,
            sh,
        ) && safe_bt(d.m, a64_at(os, d.m.pc), e, sh),
{
    lemma_a64_exec_b(os, c0, mem, k);
    lemma_pos(os, 0);
    assert(at_b(os, c0) == c0);
    if let Some(d) = nexec_b(os, c0, mem, k) {
        let is = a64_placed(os);
        let n = wsteps_b(os, c0, mem, k);
        lemma_exec_run(is, c0, mem, n, n);
        a64_cert_bt_safe(ws, is, fs, sh, e, c0.m, loads_b(is, c0, mem, n), n);
        let a = at_word(os, d.m);
        lemma_placed_len(os);
        lemma_pos_in(os, d.m.pc);
        lemma_a64_ats(os, d.m.pc);
        lemma_placed_word(os, d.m.pc, 0);
        assert(is[a.pc] == a64_ats(os, d.m.pc)[0]);
        lemma_at_same_b(d.m, a, c0.m, fs[pos(os, d.m.pc)], a64_at(os, d.m.pc), e, sh);
    }
}

/// What a certificate says of each operation of certified
/// [`nwf`](super::nwf) operations, wherever a run reaches it: its placed
/// first word is of `check::wf_bt` and `btcheck::ok_bt` under its facts,
/// and those facts have the frame top in the region (`btcheck::succ_bt`).
pub(crate) proof fn lemma_cert_bt_op(ws: Seq<u32>, os: Seq<Op>, fs: Seq<Facts>, sh: Shape, q: int)
    requires
        nwf_code(os),
        cert_bt(ws, a64_placed(os), fs, sh),
        0 <= q < os.len(),
    ensures
        0 <= pos(os, q) < fs.len(),
        shape_ok(sh),
        wf_bt(a64_at(os, q)),
        ok_bt(fs[pos(os, q)], a64_at(os, q), sh),
        fs[pos(os, q)].fr,
{
    let is = a64_placed(os);
    let p = pos(os, q);
    lemma_placed_len(os);
    lemma_pos_in(os, q);
    lemma_a64_ats(os, q);
    lemma_placed_word(os, q, 0);
    lemma_a64s(os[q]);
    assert(is[p] == a64_ats(os, q)[0]);
    assert(is[p] == a64_at(os, q));
    assert(succ_bt(is, fs, sh, p));
}

/// JS2 over the operations: certified [`nwf`](super::nwf) operations' run
/// from the entry returns within `(2W + 1) * A` steps, `A = n (len + 1) +
/// 3n + 2` (`btcheck::unit_a`) for `n` the words of their placed code
/// ([`super::wlen`]). From `btcheck::lemma_cert_bt_steps` through
/// [`super::lemma_a64_run`]: each operation is at least a word.
pub(crate) proof fn lemma_cert_bt_steps(
    ws: Seq<u32>,
    os: Seq<Op>,
    fs: Seq<Facts>,
    sh: Shape,
    e: BtEnv,
    m0: Mach,
    vs: Seq<int>,
    k: nat,
)
    requires
        nwf_code(os),
        cert_bt(ws, a64_placed(os), fs, sh),
        entry_bt(m0, e),
    ensures
        nrun(os, m0, vs, k) is Some ==> k <= (2 * wmax() + 1) * unit_a(wlen(os), e),
{
    lemma_a64_run(os, m0, vs, k);
    lemma_pos(os, 0);
    assert(at_word(os, m0) == m0);
    if let Some(m) = nrun(os, m0, vs, k) {
        let w = wvs(os, m0, vs, k);
        a64_cert_bt_steps(ws, a64_placed(os), fs, sh, e, m0, w, w.len() as nat);
        lemma_placed_len(os);
    }
}

} // verus!
