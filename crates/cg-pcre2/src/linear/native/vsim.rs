//! JS3 for vector runs. The vector forms' lanes (S-jit-2's model, as
//! [`super::sim::step_c`] runs them), and the vector scan's simulation:
//! it moves the position only over units the run keeps, so the
//! unit-at-a-time loop after it ends where the run ends
//! ([`lemma_vrun`]).
//!
//! The scan (a64 `vector_run`) loads the range constants once per entry
//! (`ldr qD, [x7, #16imm]`, a unit repeated 16 times from the word table),
//! then while 16 units are left loads them, builds a mask of the units
//! that leave the run from the ranges (`sub`, `cmhs`/`cmhi`, `orr`/`and`),
//! packs it (`shrn`, four mask bits per unit, into x10), and either moves
//! 16 on (the packed mask zero) or moves to the first leaving unit
//! (`rbit; clz` counts the zeros below the first, `lsr #2` makes them
//! units).

// `VShape` is ghost: it exists only in proofs.
#![allow(missing_debug_implementations)]

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::Block;
#[cfg(verus_keep_ghost)]
use super::Program;
#[cfg(verus_keep_ghost)]
use super::check::{Cond, Insn, Mach, m64, simm, w32};
#[cfg(verus_keep_ghost)]
use super::lanes::{
    and_lanes, bit64, clz_from, clz64, cmhi_lanes, cmhs_lanes, le64, lew, orr_lanes, rbit_n,
    rbit64, shrn_lane, shrn_lanes, sub_lanes, tbit, umaxv_lanes,
};
#[cfg(verus_keep_ghost)]
use super::sim::{
    Cm, Mem, at_code, exec_c, lemma_exec_one, lemma_exec_split, lemma_rel19, lemma_rel26, one,
    rel19, rel26, sane, step_c,
};
#[cfg(verus_keep_ghost)]
use super::spec::{class_at, run_end};

verus! {

/// The forms that write a vector register.
pub(crate) open spec fn is_vec(i: Insn) -> bool {
    i is LdrQ || i is LdrQTable || i is VSub || i is VCmhs || i is VCmhi || i is VOrr || i is VAnd || i is Umaxv || i is Shrn
}

/// The vector registers `v` with register `d` set to `s`.
pub(crate) open spec fn vset(v: spec_fn(int) -> Seq<u8>, d: int, s: Seq<u8>) -> spec_fn(int) -> Seq<u8> {
    |r: int| if r == d { s } else { v(r) }
}

/// The vector registers after the vector form `i` from `c` (S-jit-2): the
/// loads read 16 subject units at x2 (`ldr q0, [x0, x2]`) or 16 word-table
/// bytes at `16 * imm` (`ldr qD, [x7, #16imm]`), and the rest write one
/// register with their [`super::lanes`] function of the registers they
/// name.
#[verifier::opaque]
pub(crate) open spec fn vregs(c: Cm, i: Insn, mem: Mem) -> spec_fn(int) -> Seq<u8> {
    let v = c.v;
    let x = c.m.x;
    match i {
        Insn::LdrQ => vset(v, 0, mem.subj.subrange(x[2], x[2] + 16)),
        Insn::LdrQTable { d, imm } => vset(v, d as int, mem.wtab.subrange(16 * imm, 16 * imm + 16)),
        Insn::VSub { m } => vset(v, 1, sub_lanes(v(0), v(m as int))),
        Insn::VCmhs { i: d, n } => vset(v, d as int, cmhs_lanes(v(n as int), v(1))),
        Insn::VCmhi { i: d, m } => vset(v, d as int, cmhi_lanes(v(1), v(m as int))),
        Insn::VOrr => vset(v, 4, orr_lanes(v(4), v(1))),
        Insn::VAnd => vset(v, 4, and_lanes(v(4), v(1))),
        Insn::Umaxv => vset(v, 5, umaxv_lanes(v(4))),
        Insn::Shrn => vset(v, 5, shrn_lanes(v(4))),
        _ => v,
    }
}

/// `fmov w10, s5`: v5's low 32 bits.
pub(crate) open spec fn fmov_w(v: spec_fn(int) -> Seq<u8>) -> int {
    lew(v(5))
}

/// `fmov x10, d5`: v5's low 64 bits.
pub(crate) open spec fn fmov_x(v: spec_fn(int) -> Seq<u8>) -> int {
    le64(v(5)) as int
}

proof fn bv_or_bit(r: u64, b: u64, s: u64, t: u64)
    requires
        b <= 1,
        s < 64,
        t < 64,
    ensures
        s == t ==> ((r | (b << s)) >> t) & 1 == ((r >> t) & 1) | b,
        s != t ==> ((r | (b << s)) >> t) & 1 == (r >> t) & 1,
{
    assert(s == t ==> ((r | (b << s)) >> t) & 1 == ((r >> t) & 1) | b) by (bit_vector)
        requires
            b <= 1,
            s < 64,
            t < 64,
    ;
    assert(s != t ==> ((r | (b << s)) >> t) & 1 == (r >> t) & 1) by (bit_vector)
        requires
            b <= 1,
            s < 64,
            t < 64,
    ;
}

/// Bit `63 - k` of [`rbit_n`] is bit `k` of `x`, for the reversed bits.
proof fn lemma_rbit_n(x: u64, n: nat, k: int)
    requires
        n <= 64,
        0 <= k < 64,
    ensures
        bit64(rbit_n(x, n), 63 - k) == if k < n {
            bit64(x, k)
        } else {
            0u64
        },
    decreases n,
{
    if n == 0 {
        assert(bit64(0u64, 63 - k) == 0) by {
            let t = (63 - k) as u64;
            assert((0u64 >> t) & 1u64 == 0u64) by (bit_vector);
        }
    } else {
        lemma_rbit_n(x, (n - 1) as nat, k);
        let r = rbit_n(x, (n - 1) as nat);
        let b = bit64(x, n - 1);
        assert(b <= 1) by {
            let y = x >> ((n - 1) as u64);
            assert(y & 1u64 <= 1u64) by (bit_vector);
        }
        bv_or_bit(r, b, (64 - n) as u64, (63 - k) as u64);
        let lo = bit64(r, 63 - k);
        assert(lo | 0u64 == lo) by (bit_vector);
        assert(0u64 | b == b) by (bit_vector);
    }
}

/// Bit `63 - k` of `rbit` is bit `k`.
pub(crate) proof fn lemma_rbit(x: u64, k: int)
    requires
        0 <= k < 64,
    ensures
        bit64(rbit64(x), 63 - k) == bit64(x, k),
{
    lemma_rbit_n(x, 64, k);
}

/// `clz` from `k` finds the first set bit at `n`.
proof fn lemma_clz_from(y: u64, k: nat, n: nat)
    requires
        k <= n < 64,
        forall|i: int| k <= i < n ==> #[trigger] tbit(y, i) == 0,
        tbit(y, n as int) == 1,
    ensures
        clz_from(y, k) == n,
    decreases n - k,
{
    if k < n {
        lemma_clz_from(y, k + 1, n);
    }
}

/// `clz(rbit(x))` is the index of `x`'s lowest set bit.
pub(crate) proof fn lemma_ctz(x: u64, n: nat)
    requires
        n < 64,
        forall|i: int| 0 <= i < n ==> #[trigger] bit64(x, i) == 0,
        bit64(x, n as int) == 1,
    ensures
        clz64(rbit64(x)) == n,
{
    let y = rbit64(x);
    assert forall|i: int| 0 <= i < n implies #[trigger] tbit(y, i) == 0 by {
        lemma_rbit(x, i);
    }
    lemma_rbit(x, n as int);
    lemma_clz_from(y, 0, n);
}

/// A mask lane: 0 or all ones.
pub(crate) open spec fn lane01(a: u8) -> bool {
    a == 0 || a == 0xFF
}

/// A mask lane's bit: 1 for all ones.
pub(crate) open spec fn on(a: u8) -> u64 {
    if a == 0 {
        0
    } else {
        1
    }
}

/// `shrn`'s byte from two mask lanes holds four copies of each lane's bit:
/// bits 0 to 3 the first's, 4 to 7 the second's.
proof fn lemma_shrn_bits(a: u8, b: u8, r: u64)
    requires
        lane01(a),
        lane01(b),
        r < 8,
    ensures
        ((((((a as u16) | ((b as u16) << 8u16)) >> 4u16) & 0xFFu16) as u8 as u64) >> r) & 1 == if r < 4 {
            on(a)
        } else {
            on(b)
        },
{
    let x = ((((a as u16) | ((b as u16) << 8u16)) >> 4u16) & 0xFFu16) as u8 as u64;
    assert(r < 4 ==> (x >> r) & 1 == ((a as u64) >> 7u64) & 1) by (bit_vector)
        requires
            a == 0 || a == 0xFF,
            b == 0 || b == 0xFF,
            r < 8,
            x == ((((a as u16) | ((b as u16) << 8u16)) >> 4u16) & 0xFFu16) as u8 as u64,
    ;
    assert(r >= 4 ==> (x >> r) & 1 == ((b as u64) >> 7u64) & 1) by (bit_vector)
        requires
            a == 0 || a == 0xFF,
            b == 0 || b == 0xFF,
            r < 8,
            x == ((((a as u16) | ((b as u16) << 8u16)) >> 4u16) & 0xFFu16) as u8 as u64,
    ;
    assert(((a as u64) >> 7u64) & 1 == on(a)) by {
        if a == 0 {
            assert(((0u8 as u64) >> 7u64) & 1 == 0) by (bit_vector);
        } else {
            assert(((0xFFu8 as u64) >> 7u64) & 1 == 1) by (bit_vector);
        }
    }
    assert(((b as u64) >> 7u64) & 1 == on(b)) by {
        if b == 0 {
            assert(((0u8 as u64) >> 7u64) & 1 == 0) by (bit_vector);
        } else {
            assert(((0xFFu8 as u64) >> 7u64) & 1 == 1) by (bit_vector);
        }
    }
}

/// Bit `8q + r` of a little-endian value is bit `r` of its byte `q`.
proof fn lemma_le64_bit(s: Seq<u8>, q: int, r: u64)
    requires
        s.len() >= 8,
        0 <= q < 8,
        r < 8,
    ensures
        bit64(le64(s), 8 * q + r) == ((s[q] as u64) >> r) & 1,
{
    let (b0, b1, b2, b3, b4, b5, b6, b7) = (s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]);
    let x = le64(s);
    let qq = q as u64;
    let t = (8 * q + r) as u64;
    assert(t == 8 * qq + r);
    assert(qq == 0 ==> (x >> t) & 1 == ((b0 as u64) >> r) & 1) by (bit_vector)
        requires
            x == (b0 as u64) | ((b1 as u64) << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64) | ((b4 as u64) << 32u64) | ((
            b5 as u64) << 40u64) | ((b6 as u64) << 48u64) | ((b7 as u64) << 56u64),
            t == 8 * qq + r,
            r < 8,
    ;
    assert(qq == 1 ==> (x >> t) & 1 == ((b1 as u64) >> r) & 1) by (bit_vector)
        requires
            x == (b0 as u64) | ((b1 as u64) << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64) | ((b4 as u64) << 32u64) | ((
            b5 as u64) << 40u64) | ((b6 as u64) << 48u64) | ((b7 as u64) << 56u64),
            t == 8 * qq + r,
            r < 8,
    ;
    assert(qq == 2 ==> (x >> t) & 1 == ((b2 as u64) >> r) & 1) by (bit_vector)
        requires
            x == (b0 as u64) | ((b1 as u64) << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64) | ((b4 as u64) << 32u64) | ((
            b5 as u64) << 40u64) | ((b6 as u64) << 48u64) | ((b7 as u64) << 56u64),
            t == 8 * qq + r,
            r < 8,
    ;
    assert(qq == 3 ==> (x >> t) & 1 == ((b3 as u64) >> r) & 1) by (bit_vector)
        requires
            x == (b0 as u64) | ((b1 as u64) << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64) | ((b4 as u64) << 32u64) | ((
            b5 as u64) << 40u64) | ((b6 as u64) << 48u64) | ((b7 as u64) << 56u64),
            t == 8 * qq + r,
            r < 8,
    ;
    assert(qq == 4 ==> (x >> t) & 1 == ((b4 as u64) >> r) & 1) by (bit_vector)
        requires
            x == (b0 as u64) | ((b1 as u64) << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64) | ((b4 as u64) << 32u64) | ((
            b5 as u64) << 40u64) | ((b6 as u64) << 48u64) | ((b7 as u64) << 56u64),
            t == 8 * qq + r,
            r < 8,
    ;
    assert(qq == 5 ==> (x >> t) & 1 == ((b5 as u64) >> r) & 1) by (bit_vector)
        requires
            x == (b0 as u64) | ((b1 as u64) << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64) | ((b4 as u64) << 32u64) | ((
            b5 as u64) << 40u64) | ((b6 as u64) << 48u64) | ((b7 as u64) << 56u64),
            t == 8 * qq + r,
            r < 8,
    ;
    assert(qq == 6 ==> (x >> t) & 1 == ((b6 as u64) >> r) & 1) by (bit_vector)
        requires
            x == (b0 as u64) | ((b1 as u64) << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64) | ((b4 as u64) << 32u64) | ((
            b5 as u64) << 40u64) | ((b6 as u64) << 48u64) | ((b7 as u64) << 56u64),
            t == 8 * qq + r,
            r < 8,
    ;
    assert(qq == 7 ==> (x >> t) & 1 == ((b7 as u64) >> r) & 1) by (bit_vector)
        requires
            x == (b0 as u64) | ((b1 as u64) << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64) | ((b4 as u64) << 32u64) | ((
            b5 as u64) << 40u64) | ((b6 as u64) << 48u64) | ((b7 as u64) << 56u64),
            t == 8 * qq + r,
            r < 8,
    ;
}

/// Bit `i` of the packed mask is lane `i / 4`'s bit.
pub(crate) proof fn lemma_packed_bit(l: Seq<u8>, i: int)
    requires
        l.len() == 16,
        forall|j: int| 0 <= j < 16 ==> lane01(#[trigger] l[j]),
        0 <= i < 64,
    ensures
        bit64(le64(shrn_lanes(l)), i) == on(l[i / 4]),
{
    let q = i / 8;
    let r = (i % 8) as u64;
    assert(i == 8 * q + r);
    lemma_le64_bit(shrn_lanes(l), q, r);
    assert(shrn_lanes(l)[q] == shrn_lane(l, q));
    assert(lane01(l[2 * q]) && lane01(l[2 * q + 1]));
    lemma_shrn_bits(l[2 * q], l[2 * q + 1], r);
    if r < 4 {
        assert(i / 4 == 2 * q);
    } else {
        assert(i / 4 == 2 * q + 1);
    }
}

/// The scan's found arm: from mask lanes whose first set lane is `j0`,
/// `shrn; fmov; rbit; clz` make `4 * j0`.
pub(crate) proof fn lemma_first_lane(l: Seq<u8>, j0: int)
    requires
        l.len() == 16,
        forall|j: int| 0 <= j < 16 ==> lane01(#[trigger] l[j]),
        0 <= j0 < 16,
        l[j0] != 0,
        forall|j: int| 0 <= j < j0 ==> l[j] == 0,
    ensures
        clz64(rbit64(le64(shrn_lanes(l)))) == 4 * j0,
{
    let x = le64(shrn_lanes(l));
    assert forall|i: int| 0 <= i < 4 * j0 implies bit64(x, i) == 0 by {
        lemma_packed_bit(l, i);
        assert(i / 4 < j0);
    }
    lemma_packed_bit(l, 4 * j0);
    assert((4 * j0) / 4 == j0);
    lemma_ctz(x, (4 * j0) as nat);
}

/// Zero lanes pack to a zero word.
proof fn lemma_shrn_zero(l: Seq<u8>)
    requires
        l.len() == 16,
        forall|j: int| 0 <= j < 16 ==> l[j] == 0,
    ensures
        le64(shrn_lanes(l)) == 0,
{
    let s = shrn_lanes(l);
    assert forall|j: int| 0 <= j < 8 implies #[trigger] s[j] == 0 by {
        let a = l[2 * j];
        let b = l[2 * j + 1];
        assert(((((a as u16) | ((b as u16) << 8u16)) >> 4u16) & 0xFFu16) as u8 == 0u8) by (bit_vector)
            requires
                a == 0u8,
                b == 0u8,
        ;
        assert(shrn_lane(l, j) == 0);
    }
    let (b0, b1, b2, b3, b4, b5, b6, b7) = (s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]);
    assert((b0 as u64) | ((b1 as u64) << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64) | ((b4 as u64) << 32u64)
        | ((b5 as u64) << 40u64) | ((b6 as u64) << 48u64) | ((b7 as u64) << 56u64) == 0u64) by (bit_vector)
        requires
            b0 == 0u8 && b1 == 0u8 && b2 == 0u8 && b3 == 0u8 && b4 == 0u8 && b5 == 0u8 && b6 == 0u8 && b7 == 0u8,
    ;
}

/// A packed mask of 0-or-ones lanes is zero exactly when every lane is:
/// the scan's any test (`cbnz x10` on the packed mask).
pub(crate) proof fn lemma_packed_zero(l: Seq<u8>)
    requires
        l.len() == 16,
        forall|j: int| 0 <= j < 16 ==> lane01(#[trigger] l[j]),
    ensures
        (le64(shrn_lanes(l)) == 0) == (forall|j: int| 0 <= j < 16 ==> l[j] == 0),
{
    if le64(shrn_lanes(l)) == 0 {
        assert forall|j: int| 0 <= j < 16 implies l[j] == 0 by {
            lemma_packed_bit(l, 4 * j);
            assert((4 * j) / 4 == j);
            let i = (4 * j) as u64;
            assert((0u64 >> i) & 1u64 == 0u64) by (bit_vector);
            assert(on(l[j]) == 0);
        }
    }
    if forall|j: int| 0 <= j < 16 ==> l[j] == 0 {
        lemma_shrn_zero(l);
    }
}

/// A vector scan's shape, as its code holds it: `nr` ranges (1 to 4),
/// each a first unit `lo[k]` and a width `w[k]`, tested for leaving the
/// run (`exit`: the units in a range leave it) or for staying (else: the
/// units outside every range leave it).
// Ghost: only proofs construct it.
#[allow(dead_code)]
pub(crate) ghost struct VShape {
    pub nr: int,
    pub exit: bool,
    pub lo: Seq<int>,
    pub w: Seq<int>,
}

/// A shape the encoder makes: 1 to 4 ranges of units.
pub(crate) open spec fn shape_wf(sh: VShape) -> bool {
    &&& 1 <= sh.nr <= 4
    &&& sh.lo.len() == sh.nr
    &&& sh.w.len() == sh.nr
    &&& forall|k: int| 0 <= k < sh.nr ==> 0 <= #[trigger] sh.lo[k] < 256 && 0 <= sh.w[k] < 256
}

/// Range `k`'s test of unit `u`, as its two instructions make it: `(u -
/// lo) % 256 <= w` (in the range) for an exit scan, `> w` (outside it)
/// for a stay scan.
pub(crate) open spec fn hit(sh: VShape, k: int, u: int) -> bool {
    if sh.exit {
        sh.w[k] >= (u - sh.lo[k]) % 256
    } else {
        (u - sh.lo[k]) % 256 > sh.w[k]
    }
}

/// The mask over the first `n` ranges: any hit (exit), or every one
/// (stay).
pub(crate) open spec fn mask_to(sh: VShape, n: int, u: int) -> bool
    decreases n,
{
    if n <= 1 {
        hit(sh, 0, u)
    } else if sh.exit {
        mask_to(sh, n - 1, u) || hit(sh, n - 1, u)
    } else {
        mask_to(sh, n - 1, u) && hit(sh, n - 1, u)
    }
}

/// A mask lane for `b`.
pub(crate) open spec fn lanev(b: bool) -> u8 {
    if b {
        0xFF
    } else {
        0
    }
}

/// The `j`th constant: range `j / 2`'s first unit (even `j`) or width.
pub(crate) open spec fn kval(sh: VShape, j: int) -> int {
    if j % 2 == 0 {
        sh.lo[j / 2]
    } else {
        sh.w[j / 2]
    }
}

/// The constants' loads: `ldr q(16 + j), [x7, #16 * (16 + kval)]`, unit
/// `kval` 16 times.
pub(crate) open spec fn pre_insns(sh: VShape) -> Seq<Insn> {
    Seq::new((2 * sh.nr) as nat, |j: int| Insn::LdrQTable { d: (16 + j) as u32, imm: (16 + kval(sh, j)) as u32 })
}

/// Range `k`'s compare: `cmhs` (exit) or `cmhi` (stay) of its width, into
/// v4 for the first range, else v1.
pub(crate) open spec fn cmh(sh: VShape, k: int) -> Insn {
    let into: u32 = if k == 0 {
        4
    } else {
        1
    };
    if sh.exit {
        Insn::VCmhs { i: into, n: (17 + 2 * k) as u32 }
    } else {
        Insn::VCmhi { i: into, m: (17 + 2 * k) as u32 }
    }
}

/// Range `k`'s code: `sub v1, v0, v(16 + 2k)`, the compare, and (after
/// the first) `orr` (exit) or `and` (stay) into v4.
pub(crate) open spec fn range_insns(sh: VShape, k: int) -> Seq<Insn> {
    if k == 0 {
        seq![Insn::VSub { m: 16 }, cmh(sh, 0)]
    } else {
        seq![
            Insn::VSub { m: (16 + 2 * k) as u32 },
            cmh(sh, k),
            if sh.exit {
                Insn::VOrr
            } else {
                Insn::VAnd
            },
        ]
    }
}

/// The first `n` ranges' code.
pub(crate) open spec fn mask_insns(sh: VShape, n: int) -> Seq<Insn>
    decreases n,
{
    if n <= 0 {
        seq![]
    } else {
        mask_insns(sh, n - 1) + range_insns(sh, n - 1)
    }
}

/// The length of the first `n` ranges' code.
pub(crate) open spec fn mlen(n: int) -> int {
    if n <= 0 {
        0
    } else {
        3 * n - 1
    }
}

/// The ranges' code depends only on which test the scan makes.
pub(crate) proof fn lemma_mask_exit(a: VShape, b: VShape, n: int)
    requires
        a.exit == b.exit,
    ensures
        mask_insns(a, n) == mask_insns(b, n),
    decreases n,
{
    if n > 0 {
        lemma_mask_exit(a, b, n - 1);
        assert(range_insns(a, n - 1) == range_insns(b, n - 1));
    }
}

/// [`mask_insns`]' length.
pub(crate) proof fn lemma_mask_len(sh: VShape, n: int)
    requires
        0 <= n,
    ensures
        mask_insns(sh, n).len() == mlen(n),
    decreases n,
{
    if n > 0 {
        lemma_mask_len(sh, n - 1);
    }
}

/// The scan's loop at `top`, the unit-at-a-time loop at `h`: `sub x10, x1,
/// x2; cmp x10, #16; b.lo h; ldr q0, [x0, x2]`, the ranges, `shrn v5.8b,
/// v4.8h, #4; fmov x10, d5; cbnz x10, found; add x2, x2, #16; b top`, and
/// at `found`: `rbit x10, x10; clz x10, x10; add x2, x2, x10, lsr #2`,
/// which falls into `h`.
pub(crate) open spec fn loop_insns(sh: VShape, top: int, h: int) -> Seq<Insn> {
    head4(top, h) + mask_insns(sh, sh.nr) + tail_insns(sh, top)
}

/// The loop's first four instructions.
pub(crate) open spec fn head4(top: int, h: int) -> Seq<Insn> {
    seq![Insn::SubLen, Insn::CmpX10_16, Insn::BCond { cond: Cond::Lo, imm: rel19(top + 2, h) }, Insn::LdrQ]
}

/// The loop's last eight, from `shrn` at `top + 3 + 3 * nr`.
pub(crate) open spec fn tail_insns(sh: VShape, top: int) -> Seq<Insn> {
    let q = top + 3 + 3 * sh.nr;
    seq![
        Insn::Shrn,
        Insn::FmovX10,
        Insn::CbX { r: 10, nz: true, imm: rel19(q + 2, q + 5) },
        Insn::AddX2By16,
        Insn::B { imm: rel26(q + 4, top) },
        Insn::Rbit,
        Insn::Clz,
        Insn::AddX2Lsr,
    ]
}

/// The loop's three parts in the code.
pub(crate) proof fn lemma_loop_parts(is: Seq<Insn>, sh: VShape, top: int, h: int)
    requires
        shape_wf(sh),
        at_code(is, top, loop_insns(sh, top, h)),
    ensures
        at_code(is, top, head4(top, h)),
        at_code(is, top + 4, mask_insns(sh, sh.nr)),
        at_code(is, top + 3 + 3 * sh.nr, tail_insns(sh, top)),
{
    lemma_mask_len(sh, sh.nr);
    super::sim::lemma_at_code_split(is, top, head4(top, h) + mask_insns(sh, sh.nr), tail_insns(sh, top));
    super::sim::lemma_at_code_split(is, top, head4(top, h), mask_insns(sh, sh.nr));
    assert(top + (head4(top, h) + mask_insns(sh, sh.nr)).len() == top + 3 + 3 * sh.nr);
}

/// Block `blk`'s vector scan at its head `h0`, the unit-at-a-time loop at
/// `h`, with shape `sh`: the constants, the loop, and a mask that marks
/// exactly the units whose class leaves the run.
pub(crate) open spec fn vec_code(is: Seq<Insn>, p: Program, blk: Block, h0: int, h: int, sh: VShape) -> bool {
    &&& shape_wf(sh)
    &&& blk.run@.len() > 0
    &&& h == h0 + 5 * sh.nr + 11
    &&& at_code(is, h0, pre_insns(sh))
    &&& at_code(is, h0 + 2 * sh.nr, loop_insns(sh, h0 + 2 * sh.nr, h))
    &&& forall|u: int| 0 <= u < 256 ==> mask_to(sh, sh.nr, u) == !blk.run@.contains(#[trigger] p.classes@[u])
}

/// Block `blk` has a vector scan at `h0` before its loop at `h`.
pub(crate) open spec fn vec_ok(is: Seq<Insn>, p: Program, blk: Block, h0: int, h: int) -> bool {
    exists|sh: VShape| #[trigger] vec_code(is, p, blk, h0, h, sh)
}

/// The word table's range constants: from byte 256, each unit 16 times.
pub(crate) open spec fn wtab_splat(mem: Mem) -> bool {
    &&& mem.wtab.len() == 256 + 16 * 256
    &&& forall|u: int, j: int| 0 <= u < 256 && 0 <= j < 16 ==> #[trigger] mem.wtab[256 + 16 * u + j] == u as u8
}

/// Unit `u` in all 16 lanes.
pub(crate) open spec fn splat(u: int) -> Seq<u8> {
    Seq::new(16, |j: int| u as u8)
}

/// Range `k`'s constants are in v(16 + 2k) and v(17 + 2k).
pub(crate) open spec fn kconst(v: spec_fn(int) -> Seq<u8>, sh: VShape, k: int) -> bool {
    v(16 + 2 * k) == splat(sh.lo[k]) && v(17 + 2 * k) == splat(sh.w[k])
}

/// Every range's constants are loaded.
pub(crate) open spec fn consts(v: spec_fn(int) -> Seq<u8>, sh: VShape) -> bool {
    forall|k: int| 0 <= k < sh.nr ==> #[trigger] kconst(v, sh, k)
}

/// A vector form's step: the next instruction, its registers.
pub(crate) proof fn lemma_s_vec(c: Cm, i: Insn, mem: Mem)
    requires
        c.m.x.len() == 32,
        is_vec(i),
    ensures
        step_c(c, i, mem) == Some(Cm { m: Mach { pc: c.m.pc + 1, ..c.m }, v: vregs(c, i, mem), ..c }),
{
    reveal(step_c);
}

/// `sub x10, x1, x2`.
pub(crate) proof fn lemma_s_sublen(c: Cm, mem: Mem)
    requires
        c.m.x.len() == 32,
    ensures
        step_c(c, Insn::SubLen, mem) == Some(super::sim::mv(c, c.m.pc + 1, c.m.x.update(10, (c.m.x[1] - c.m.x[2]) % m64()), c.m.fa, c.m.fb)),
{
    reveal(step_c);
}

/// `cmp x10, #16`.
pub(crate) proof fn lemma_s_cmp16(c: Cm, mem: Mem)
    requires
        c.m.x.len() == 32,
    ensures
        step_c(c, Insn::CmpX10_16, mem) == Some(super::sim::mv(c, c.m.pc + 1, c.m.x, c.m.x[10], 16)),
{
    reveal(step_c);
}

/// `fmov x10, d5`.
pub(crate) proof fn lemma_s_fmovx(c: Cm, mem: Mem)
    requires
        c.m.x.len() == 32,
    ensures
        step_c(c, Insn::FmovX10, mem) == Some(super::sim::mv(c, c.m.pc + 1, c.m.x.update(10, fmov_x(c.v) % m64()), c.m.fa, c.m.fb)),
{
    reveal(step_c);
}

/// `rbit x10, x10`.
pub(crate) proof fn lemma_s_rbit(c: Cm, mem: Mem)
    requires
        c.m.x.len() == 32,
    ensures
        step_c(c, Insn::Rbit, mem) == Some(
            super::sim::mv(c, c.m.pc + 1, c.m.x.update(10, (rbit64(c.m.x[10] as u64) as int) % m64()), c.m.fa, c.m.fb),
        ),
{
    reveal(step_c);
}

/// `clz x10, x10`.
pub(crate) proof fn lemma_s_clz(c: Cm, mem: Mem)
    requires
        c.m.x.len() == 32,
    ensures
        step_c(c, Insn::Clz, mem) == Some(
            super::sim::mv(c, c.m.pc + 1, c.m.x.update(10, (clz64(c.m.x[10] as u64) as int) % 65), c.m.fa, c.m.fb),
        ),
{
    reveal(step_c);
}

/// `add x2, x2, #16`.
pub(crate) proof fn lemma_s_add16(c: Cm, mem: Mem)
    requires
        c.m.x.len() == 32,
    ensures
        step_c(c, Insn::AddX2By16, mem) == Some(super::sim::mv(c, c.m.pc + 1, c.m.x.update(2, (c.m.x[2] + 16) % m64()), c.m.fa, c.m.fb)),
{
    reveal(step_c);
}

/// `add x2, x2, x10, lsr #2`.
pub(crate) proof fn lemma_s_addlsr(c: Cm, mem: Mem)
    requires
        c.m.x.len() == 32,
    ensures
        step_c(c, Insn::AddX2Lsr, mem) == Some(
            super::sim::mv(c, c.m.pc + 1, c.m.x.update(2, (c.m.x[2] + c.m.x[10] / 4) % m64()), c.m.fa, c.m.fb),
        ),
{
    reveal(step_c);
}

/// The constants' loads, the first `j`: v(16 + i) holds constant `i`.
pub(crate) proof fn lemma_pre_n(is: Seq<Insn>, c: Cm, mem: Mem, sh: VShape, h0: int, j: int)
    requires
        shape_wf(sh),
        wtab_splat(mem),
        c.m.x.len() == 32,
        c.m.pc == h0,
        at_code(is, h0, pre_insns(sh)),
        0 <= j <= 2 * sh.nr,
    ensures
        exec_c(is, c, mem, j as nat) matches Some(d) && d.m == (Mach { pc: h0 + j, ..c.m }) && d.out == c.out && d.path == c.path
            && forall|i: int| 0 <= i < j ==> #[trigger] (d.v)(16 + i) == splat(kval(sh, i)),
    decreases j,
{
    if j > 0 {
        lemma_pre_n(is, c, mem, sh, h0, j - 1);
        let d = exec_c(is, c, mem, (j - 1) as nat)->0;
        let i = j - 1;
        let u = kval(sh, i);
        assert(0 <= i / 2 < sh.nr);
        assert(0 <= u < 256) by {
            assert(0 <= sh.lo[i / 2] < 256 && 0 <= sh.w[i / 2] < 256);
        }
        let ins = Insn::LdrQTable { d: (16 + i) as u32, imm: (16 + u) as u32 };
        assert(pre_insns(sh)[i] == ins);
        assert(is[h0 + i] == ins);
        lemma_s_vec(d, ins, mem);
        reveal(vregs);
        let s = mem.wtab.subrange(16 * (16 + u), 16 * (16 + u) + 16);
        assert(s =~= splat(u)) by {
            assert forall|q: int| 0 <= q < 16 implies s[q] == splat(u)[q] by {
                assert(mem.wtab[256 + 16 * u + q] == u as u8);
                assert(16 * (16 + u) + q == 256 + 16 * u + q);
            }
        }
        let e = Cm { m: Mach { pc: d.m.pc + 1, ..d.m }, v: vset(d.v, 16 + i, s), ..d };
        assert(step_c(d, is[d.m.pc], mem) == Some(e));
        assert(pre_insns(sh).len() == 2 * sh.nr);
        assert(0 <= d.m.pc < is.len());
        lemma_exec_one(is, d, mem, 0);
        lemma_exec_split(is, c, mem, (j - 1) as nat, 1);
        assert(exec_c(is, d, mem, 1) == Some(e));
        assert(exec_c(is, c, mem, j as nat) == Some(e));
        assert forall|t: int| 0 <= t < j implies #[trigger] (e.v)(16 + t) == splat(kval(sh, t)) by {
            if t < i {
                assert((d.v)(16 + t) == splat(kval(sh, t)));
            }
        }
    }
}

/// The constants' loads: every range's constants loaded, at the loop.
pub(crate) proof fn lemma_pre(is: Seq<Insn>, c: Cm, mem: Mem, sh: VShape, h0: int) -> (d: Cm)
    requires
        shape_wf(sh),
        wtab_splat(mem),
        c.m.x.len() == 32,
        c.m.pc == h0,
        at_code(is, h0, pre_insns(sh)),
    ensures
        exec_c(is, c, mem, (2 * sh.nr) as nat) == Some(d),
        d.m == (Mach { pc: h0 + 2 * sh.nr, ..c.m }),
        d.out == c.out,
        d.path == c.path,
        consts(d.v, sh),
{
    lemma_pre_n(is, c, mem, sh, h0, 2 * sh.nr);
    let d = exec_c(is, c, mem, (2 * sh.nr) as nat)->0;
    assert forall|k: int| 0 <= k < sh.nr implies #[trigger] kconst(d.v, sh, k) by {
        assert((d.v)(16 + 2 * k) == splat(kval(sh, 2 * k)));
        assert((d.v)(16 + (2 * k + 1)) == splat(kval(sh, 2 * k + 1)));
        assert((2 * k) / 2 == k && (2 * k) % 2 == 0);
        assert((2 * k + 1) / 2 == k && (2 * k + 1) % 2 == 1);
        assert(16 + (2 * k + 1) == 17 + 2 * k);
    }
    d
}

/// Mask lanes combine as their tests do.
pub(crate) proof fn lemma_lane_ops(a: bool, b: bool)
    ensures
        lanev(a) | lanev(b) == lanev(a || b),
        lanev(a) & lanev(b) == lanev(a && b),
        lane01(lanev(a)),
{
    assert(0xFFu8 | 0xFFu8 == 0xFFu8 && 0xFFu8 | 0u8 == 0xFFu8 && 0u8 | 0xFFu8 == 0xFFu8 && 0u8 | 0u8 == 0u8) by (bit_vector);
    assert(0xFFu8 & 0xFFu8 == 0xFFu8 && 0xFFu8 & 0u8 == 0u8 && 0u8 & 0xFFu8 == 0u8 && 0u8 & 0u8 == 0u8) by (bit_vector);
}

/// A vector form's step from `c` at `pc`, in the code.
proof fn lemma_vstep(is: Seq<Insn>, c: Cm, mem: Mem, k: nat) -> (d: Cm)
    requires
        c.m.x.len() == 32,
        0 <= c.m.pc < is.len(),
        is_vec(is[c.m.pc]),
    ensures
        d == (Cm { m: Mach { pc: c.m.pc + 1, ..c.m }, v: vregs(c, is[c.m.pc], mem), ..c }),
        exec_c(is, c, mem, k + 1) == exec_c(is, d, mem, k),
{
    lemma_s_vec(c, is[c.m.pc], mem);
    lemma_exec_one(is, c, mem, k);
    one(is, c, mem)
}

/// Range `k`'s code, from `q`: v4 becomes the mask over the first `k + 1`
/// ranges of v0's units.
pub(crate) proof fn lemma_range(is: Seq<Insn>, c: Cm, mem: Mem, sh: VShape, k: int, q: int)
    requires
        shape_wf(sh),
        0 <= k < sh.nr,
        c.m.x.len() == 32,
        c.m.pc == q,
        at_code(is, q, range_insns(sh, k)),
        consts(c.v, sh),
        (c.v)(0).len() == 16,
        k > 0 ==> (c.v)(4).len() == 16 && forall|j: int| 0 <= j < 16 ==> #[trigger] (c.v)(4)[j] == lanev(mask_to(sh, k, (c.v)(0)[j] as int)),
    ensures
        exec_c(is, c, mem, range_insns(sh, k).len()) matches Some(d) && d.m == (Mach { pc: q + range_insns(sh, k).len(), ..c.m })
            && d.out == c.out && d.path == c.path && (d.v)(0) == (c.v)(0) && consts(d.v, sh) && (d.v)(4).len() == 16 && forall|j: int|
            0 <= j < 16 ==> #[trigger] (d.v)(4)[j] == lanev(mask_to(sh, k + 1, (c.v)(0)[j] as int)),
{
    reveal(vregs);
    let t = range_insns(sh, k);
    let u0 = (c.v)(0);
    assert(kconst(c.v, sh, k));
    let lo = sh.lo[k];
    let w = sh.w[k];
    assert(0 <= lo < 256 && 0 <= w < 256);
    // sub v1.16b, v0.16b, v(16 + 2k).16b
    assert(is[q + 0] == t[0] && q + 0 == q);
    let c1 = lemma_vstep(is, c, mem, (t.len() - 1) as nat);
    let d1 = Seq::new(16, |j: int| ((u0[j] - (c.v)(16 + 2 * k)[j]) % 256) as u8);
    assert((c1.v)(1) == d1);
    assert forall|j: int| 0 <= j < 16 implies #[trigger] d1[j] as int == (u0[j] as int - lo) % 256 by {
        assert((c.v)(16 + 2 * k)[j] == lo as u8);
    }
    // the compare
    assert(is[q + 1] == t[1]);
    let into: int = if k == 0 {
        4
    } else {
        1
    };
    let c2 = lemma_vstep(is, c1, mem, (t.len() - 2) as nat);
    assert((c1.v)(17 + 2 * k) == splat(w));
    let hv = Seq::new(16, |j: int| lanev(hit(sh, k, u0[j] as int)));
    assert((c2.v)(into) =~= hv) by {
        assert forall|j: int| 0 <= j < 16 implies (c2.v)(into)[j] == hv[j] by {
            assert(d1[j] as int == (u0[j] as int - lo) % 256);
            assert((c1.v)(17 + 2 * k)[j] == w as u8);
        }
    }
    assert(consts(c2.v, sh)) by {
        assert forall|i: int| 0 <= i < sh.nr implies #[trigger] kconst(c2.v, sh, i) by {
            assert(kconst(c.v, sh, i));
        }
    }
    if k == 0 {
        assert(t.len() == 2);
        assert forall|j: int| 0 <= j < 16 implies #[trigger] (c2.v)(4)[j] == lanev(mask_to(sh, 1, u0[j] as int)) by {
            assert(hv[j] == lanev(hit(sh, 0, u0[j] as int)));
        }
        lemma_exec_split(is, c, mem, 2, 0);
        assert(exec_c(is, c2, mem, 0) == Some(c2));
    } else {
        // orr / and v4.16b, v4.16b, v1.16b
        assert(is[q + 2] == t[2]);
        let c3 = lemma_vstep(is, c2, mem, 0);
        assert(exec_c(is, c3, mem, 0) == Some(c3));
        assert((c2.v)(4) == (c.v)(4));
        assert forall|j: int| 0 <= j < 16 implies #[trigger] (c3.v)(4)[j] == lanev(mask_to(sh, k + 1, u0[j] as int)) by {
            lemma_lane_ops(mask_to(sh, k, u0[j] as int), hit(sh, k, u0[j] as int));
            assert((c2.v)(1)[j] == hv[j]);
        }
        assert(consts(c3.v, sh)) by {
            assert forall|i: int| 0 <= i < sh.nr implies #[trigger] kconst(c3.v, sh, i) by {
                assert(kconst(c2.v, sh, i));
            }
        }
    }
}

/// The first `n` ranges' code, from `mq`: v4 the mask over them.
pub(crate) proof fn lemma_mask_n(is: Seq<Insn>, c: Cm, mem: Mem, sh: VShape, n: int, mq: int)
    requires
        shape_wf(sh),
        1 <= n <= sh.nr,
        c.m.x.len() == 32,
        c.m.pc == mq,
        at_code(is, mq, mask_insns(sh, n)),
        consts(c.v, sh),
        (c.v)(0).len() == 16,
    ensures
        exec_c(is, c, mem, mlen(n) as nat) matches Some(d) && d.m == (Mach { pc: mq + mlen(n), ..c.m }) && d.out == c.out && d.path
            == c.path && (d.v)(0) == (c.v)(0) && consts(d.v, sh) && (d.v)(4).len() == 16 && forall|j: int|
            0 <= j < 16 ==> #[trigger] (d.v)(4)[j] == lanev(mask_to(sh, n, (c.v)(0)[j] as int)),
    decreases n,
{
    lemma_mask_len(sh, n - 1);
    super::sim::lemma_at_code_split(is, mq, mask_insns(sh, n - 1), range_insns(sh, n - 1));
    let q = mq + mlen(n - 1);
    if n == 1 {
        assert(mask_insns(sh, 0) =~= seq![]);
        assert(exec_c(is, c, mem, 0) == Some(c));
        lemma_range(is, c, mem, sh, 0, q);
    } else {
        lemma_mask_n(is, c, mem, sh, n - 1, mq);
        let d = exec_c(is, c, mem, mlen(n - 1) as nat)->0;
        lemma_range(is, d, mem, sh, n - 1, q);
        lemma_exec_split(is, c, mem, mlen(n - 1) as nat, range_insns(sh, n - 1).len());
        assert(mlen(n - 1) + range_insns(sh, n - 1).len() == mlen(n));
    }
}

/// The first lane of `l` from `j` that is not zero (16 for none).
pub(crate) open spec fn first(l: Seq<u8>, j: int) -> int
    decreases 16 - j,
{
    if j >= 16 {
        16
    } else if l[j] != 0 {
        j
    } else {
        first(l, j + 1)
    }
}

/// [`first`] is the first lane that is not zero.
pub(crate) proof fn lemma_first(l: Seq<u8>, j: int)
    requires
        0 <= j <= 16,
    ensures
        j <= first(l, j) <= 16,
        forall|i: int| j <= i < first(l, j) ==> l[i] == 0,
        first(l, j) < 16 ==> l[first(l, j)] != 0,
        first(l, j) == 16 ==> forall|i: int| j <= i < 16 ==> l[i] == 0,
    decreases 16 - j,
{
    if j < 16 && l[j] == 0 {
        lemma_first(l, j + 1);
    }
}

/// A run's end is the same from any position it passes.
pub(crate) proof fn lemma_run_skip(p: Program, blk: Block, s: Seq<u8>, a: int, b: int)
    requires
        0 <= a <= b <= s.len(),
        forall|q: int| a <= q < b ==> blk.run@.contains(#[trigger] class_at(p, s, q)),
    ensures
        run_end(p, blk, s, a) == run_end(p, blk, s, b),
    decreases b - a,
{
    if a < b {
        assert(blk.run@.contains(class_at(p, s, a)));
        lemma_run_skip(p, blk, s, a + 1, b);
    }
}

/// The scan reached the unit-at-a-time loop at `h` from `c`: the position
/// moved forward only over units the run keeps, and nothing changed but
/// x2, x10, the flags and the vector registers.
pub(crate) open spec fn vdone(c: Cm, d: Cm, mem: Mem, p: Program, blk: Block, h: int) -> bool {
    &&& d.m.pc == h
    &&& d.m.x.len() == 32
    &&& c.m.x[2] <= d.m.x[2] <= mem.subj.len()
    &&& run_end(p, blk, mem.subj, d.m.x[2]) == run_end(p, blk, mem.subj, c.m.x[2])
    &&& forall|r: int| 0 <= r < 32 && r != 2 && r != 10 ==> #[trigger] d.m.x[r] == c.m.x[r]
    &&& forall|r: int| 0 <= r < 32 ==> 0 <= #[trigger] d.m.x[r] < m64()
    &&& d.out == c.out
    &&& d.path == c.path
}

/// The code reaches a [`vdone`] state from `c`.
pub(crate) open spec fn vreach(is: Seq<Insn>, c: Cm, mem: Mem, p: Program, blk: Block, h: int) -> bool {
    exists|k: nat| #[trigger] exec_c(is, c, mem, k) matches Some(d) && vdone(c, d, mem, p, blk, h)
}

/// A witness of [`vreach`].
pub(crate) proof fn vreach_get(is: Seq<Insn>, c: Cm, mem: Mem, p: Program, blk: Block, h: int) -> (r: (nat, Cm))
    requires
        vreach(is, c, mem, p, blk, h),
    ensures
        exec_c(is, c, mem, r.0) == Some(r.1),
        vdone(c, r.1, mem, p, blk, h),
{
    let k = choose|k: nat| #[trigger] exec_c(is, c, mem, k) matches Some(d) && vdone(c, d, mem, p, blk, h);
    (k, exec_c(is, c, mem, k)->0)
}

/// What the scan's loop needs at `top`.
pub(crate) open spec fn vloop_pre(is: Seq<Insn>, p: Program, blk: Block, mem: Mem, c: Cm, sh: VShape, top: int, h: int) -> bool {
    &&& shape_wf(sh)
    &&& sane(c, mem)
    &&& p.classes@.len() == 256
    &&& mem.cls == p.classes@
    &&& c.m.pc == top
    &&& is.len() <= 0x8000
    &&& h == top + 3 * sh.nr + 11
    &&& at_code(is, top, loop_insns(sh, top, h))
    &&& consts(c.v, sh)
    &&& forall|u: int| 0 <= u < 256 ==> mask_to(sh, sh.nr, u) == !blk.run@.contains(#[trigger] p.classes@[u])
}

/// A scalar step from `c` in the code.
proof fn lemma_sstep(is: Seq<Insn>, c: Cm, mem: Mem, k: nat, d: Cm)
    requires
        0 <= c.m.pc < is.len(),
        step_c(c, is[c.m.pc], mem) == Some(d),
    ensures
        exec_c(is, c, mem, k + 1) == exec_c(is, d, mem, k),
{
    lemma_exec_one(is, c, mem, k);
}

/// The loop's head from `top` with 16 units left: the load and the ranges,
/// to `shrn` with v4 the mask of the 16 units at x2.
proof fn lemma_vhead(is: Seq<Insn>, p: Program, blk: Block, mem: Mem, c: Cm, sh: VShape, top: int, h: int) -> (d: Cm)
    requires
        vloop_pre(is, p, blk, mem, c, sh, top, h),
        c.m.x[2] + 16 <= mem.subj.len(),
    ensures
        exec_c(is, c, mem, (4 + mlen(sh.nr)) as nat) == Some(d),
        d.m.pc == top + 3 + 3 * sh.nr,
        d.m.x == c.m.x.update(10, c.m.x[1] - c.m.x[2]),
        d.out == c.out && d.path == c.path,
        consts(d.v, sh),
        (d.v)(4).len() == 16,
        forall|j: int| 0 <= j < 16 ==> #[trigger] (d.v)(4)[j] == lanev(!blk.run@.contains(class_at(p, mem.subj, c.m.x[2] + j))),
{
    let x = c.m.x;
    lemma_mask_len(sh, sh.nr);
    let hd = head4(top, h);
    lemma_loop_parts(is, sh, top, h);
    assert(is[top + 0] == hd[0] && top + 0 == top);
    assert(is[top + 1] == hd[1] && is[top + 2] == hd[2] && is[top + 3] == hd[3]);
    assert(0 <= x[2] <= x[1] < m64());
    lemma_s_sublen(c, mem);
    let c1 = super::sim::mv(c, top + 1, x.update(10, x[1] - x[2]), c.m.fa, c.m.fb);
    assert((x[1] - x[2]) % m64() == x[1] - x[2]);
    lemma_sstep(is, c, mem, (3 + mlen(sh.nr)) as nat, c1);
    lemma_s_cmp16(c1, mem);
    let c2 = super::sim::mv(c1, top + 2, c1.m.x, x[1] - x[2], 16);
    lemma_sstep(is, c1, mem, (2 + mlen(sh.nr)) as nat, c2);
    lemma_rel19(top + 2, h);
    super::sim::lemma_s_bcond(c2, Cond::Lo, rel19(top + 2, h), mem);
    let c3 = super::sim::mv(c2, top + 3, c1.m.x, x[1] - x[2], 16);
    lemma_sstep(is, c2, mem, (1 + mlen(sh.nr)) as nat, c3);
    let c4 = lemma_vstep(is, c3, mem, mlen(sh.nr) as nat);
    reveal(vregs);
    let u = mem.subj.subrange(x[2], x[2] + 16);
    assert((c4.v)(0) == u);
    assert(consts(c4.v, sh)) by {
        assert forall|i: int| 0 <= i < sh.nr implies #[trigger] kconst(c4.v, sh, i) by {
            assert(kconst(c.v, sh, i));
        }
    }
    lemma_mask_n(is, c4, mem, sh, sh.nr, top + 4);
    let d = exec_c(is, c4, mem, mlen(sh.nr) as nat)->0;
    assert forall|j: int| 0 <= j < 16 implies #[trigger] (d.v)(4)[j] == lanev(!blk.run@.contains(class_at(p, mem.subj, x[2] + j))) by {
        assert(u[j] == mem.subj[x[2] + j]);
        let b = mem.subj[x[2] + j] as int;
        assert(0 <= b < 256);
        assert(mask_to(sh, sh.nr, b) == !blk.run@.contains(p.classes@[b]));
    }
    d
}

/// From `shrn` with no unit leaving: 16 units on, back at `top`.
proof fn lemma_vnone(is: Seq<Insn>, mem: Mem, d: Cm, sh: VShape, top: int, h: int) -> (e: Cm)
    requires
        shape_wf(sh),
        is.len() <= 0x8000,
        h == top + 3 * sh.nr + 11,
        at_code(is, top, loop_insns(sh, top, h)),
        d.m.x.len() == 32,
        d.m.pc == top + 3 + 3 * sh.nr,
        0 <= d.m.x[2] && d.m.x[2] + 16 < m64(),
        (d.v)(4).len() == 16,
        forall|j: int| 0 <= j < 16 ==> #[trigger] (d.v)(4)[j] == 0,
    ensures
        exec_c(is, d, mem, 5) == Some(e),
        e.m.pc == top,
        e.m.x == d.m.x.update(10, 0).update(2, d.m.x[2] + 16),
        e.out == d.out && e.path == d.path,
        forall|r: int| r != 0 && r != 1 && r != 4 && r != 5 ==> #[trigger] (e.v)(r) == (d.v)(r),
{
    let q = top + 3 + 3 * sh.nr;
    let l = tail_insns(sh, top);
    lemma_loop_parts(is, sh, top, h);
    assert(is[q + 0] == l[0] && q + 0 == q);
    assert(is[q + 1] == l[1] && is[q + 2] == l[2] && is[q + 3] == l[3] && is[q + 4] == l[4]);
    let e1 = lemma_vstep(is, d, mem, 4);
    reveal(vregs);
    lemma_shrn_zero((d.v)(4));
    lemma_s_fmovx(e1, mem);
    let e2 = super::sim::mv(e1, q + 2, d.m.x.update(10, 0), d.m.fa, d.m.fb);
    assert(fmov_x(e1.v) == 0);
    lemma_sstep(is, e1, mem, 3, e2);
    super::sim::lemma_s_cbx10(e2, true, rel19(q + 2, q + 5), mem);
    let e3 = super::sim::mv(e2, q + 3, e2.m.x, d.m.fa, d.m.fb);
    lemma_sstep(is, e2, mem, 2, e3);
    lemma_s_add16(e3, mem);
    let e4 = super::sim::mv(e3, q + 4, e2.m.x.update(2, d.m.x[2] + 16), d.m.fa, d.m.fb);
    lemma_sstep(is, e3, mem, 1, e4);
    lemma_rel26(q + 4, top);
    super::sim::lemma_s_b(e4, rel26(q + 4, top), mem);
    let e5 = super::sim::mv(e4, top, e4.m.x, d.m.fa, d.m.fb);
    lemma_sstep(is, e4, mem, 0, e5);
    assert(exec_c(is, e5, mem, 0) == Some(e5));
    e5
}

/// From `shrn` with lane `j0` the first unit that leaves: the packed mask
/// is not zero, so `cbnz` goes to `found`, and on to `h`, the position at
/// that unit.
proof fn lemma_vfound(is: Seq<Insn>, mem: Mem, d: Cm, sh: VShape, top: int, h: int, j0: int) -> (e: Cm)
    requires
        shape_wf(sh),
        is.len() <= 0x8000,
        h == top + 3 * sh.nr + 11,
        at_code(is, top, loop_insns(sh, top, h)),
        d.m.x.len() == 32,
        d.m.pc == top + 3 + 3 * sh.nr,
        0 <= d.m.x[2] && d.m.x[2] + 16 < m64(),
        (d.v)(4).len() == 16,
        forall|j: int| 0 <= j < 16 ==> lane01(#[trigger] (d.v)(4)[j]),
        0 <= j0 < 16,
        (d.v)(4)[j0] != 0,
        forall|j: int| 0 <= j < j0 ==> #[trigger] (d.v)(4)[j] == 0,
    ensures
        exec_c(is, d, mem, 6) == Some(e),
        e.m.pc == h,
        e.m.x == d.m.x.update(10, 4 * j0).update(2, d.m.x[2] + j0),
        e.out == d.out && e.path == d.path,
{
    let q = top + 3 + 3 * sh.nr;
    let l = tail_insns(sh, top);
    lemma_loop_parts(is, sh, top, h);
    assert(is[q + 0] == l[0] && q + 0 == q);
    assert(is[q + 1] == l[1] && is[q + 2] == l[2]);
    assert(is[q + 5] == l[5] && is[q + 6] == l[6] && is[q + 7] == l[7]);
    let l4 = (d.v)(4);
    let e1 = lemma_vstep(is, d, mem, 5);
    reveal(vregs);
    assert((e1.v)(5) =~= shrn_lanes(l4));
    lemma_s_fmovx(e1, mem);
    let px = le64(shrn_lanes(l4));
    let e2 = super::sim::mv(e1, q + 2, d.m.x.update(10, px as int), d.m.fa, d.m.fb);
    lemma_sstep(is, e1, mem, 4, e2);
    lemma_packed_zero(l4);
    assert(px != 0);
    lemma_rel19(q + 2, q + 5);
    super::sim::lemma_s_cbx10(e2, true, rel19(q + 2, q + 5), mem);
    let e3 = super::sim::mv(e2, q + 5, e2.m.x, d.m.fa, d.m.fb);
    lemma_sstep(is, e2, mem, 3, e3);
    lemma_s_rbit(e3, mem);
    let rx = rbit64(px);
    assert(((px as int) as u64) == px);
    assert((rx as int) % m64() == rx as int);
    assert(e3.m.x.update(10, rx as int) =~= e2.m.x.update(10, rx as int));
    let e4 = super::sim::mv(e3, q + 6, e2.m.x.update(10, rx as int), d.m.fa, d.m.fb);
    lemma_sstep(is, e3, mem, 2, e4);
    lemma_first_lane(l4, j0);
    lemma_s_clz(e4, mem);
    assert(clz64(rx) == 4 * j0);
    assert(((rx as int) as u64) == rx);
    assert((clz64(rx) as int) % 65 == 4 * j0);
    assert(e4.m.x.update(10, 4 * j0) =~= e2.m.x.update(10, 4 * j0));
    let e5 = super::sim::mv(e4, q + 7, e2.m.x.update(10, 4 * j0), d.m.fa, d.m.fb);
    lemma_sstep(is, e4, mem, 1, e5);
    lemma_s_addlsr(e5, mem);
    let e6 = super::sim::mv(e5, q + 8, e2.m.x.update(10, 4 * j0).update(2, d.m.x[2] + j0), d.m.fa, d.m.fb);
    lemma_sstep(is, e5, mem, 0, e6);
    assert(exec_c(is, e6, mem, 0) == Some(e6));
    assert(e6.m.x =~= d.m.x.update(10, 4 * j0).update(2, d.m.x[2] + j0));
    e6
}

/// The scan's loop, from `top`: it reaches `h` with the position past only
/// units the run keeps.
pub(crate) proof fn lemma_vloop(is: Seq<Insn>, p: Program, blk: Block, mem: Mem, c: Cm, sh: VShape, top: int, h: int)
    requires
        vloop_pre(is, p, blk, mem, c, sh, top, h),
    ensures
        vreach(is, c, mem, p, blk, h),
    decreases mem.subj.len() - c.m.x[2],
{
    let x = c.m.x;
    let s = mem.subj;
    assert(0 <= x[2] <= x[1] < m64());
    if x[2] + 16 > s.len() {
        lemma_loop_parts(is, sh, top, h);
        let hd = head4(top, h);
        assert(is[top + 0] == hd[0] && top + 0 == top);
        assert(is[top + 1] == hd[1] && is[top + 2] == hd[2]);
        lemma_s_sublen(c, mem);
        assert((x[1] - x[2]) % m64() == x[1] - x[2]);
        let c1 = super::sim::mv(c, top + 1, x.update(10, x[1] - x[2]), c.m.fa, c.m.fb);
        lemma_sstep(is, c, mem, 2, c1);
        lemma_s_cmp16(c1, mem);
        let c2 = super::sim::mv(c1, top + 2, c1.m.x, x[1] - x[2], 16);
        lemma_sstep(is, c1, mem, 1, c2);
        lemma_rel19(top + 2, h);
        super::sim::lemma_s_bcond(c2, Cond::Lo, rel19(top + 2, h), mem);
        let c3 = super::sim::mv(c2, h, c1.m.x, x[1] - x[2], 16);
        lemma_sstep(is, c2, mem, 0, c3);
        assert(exec_c(is, c3, mem, 0) == Some(c3));
        assert(vdone(c, c3, mem, p, blk, h));
        assert(exec_c(is, c, mem, 3) matches Some(d) && vdone(c, d, mem, p, blk, h));
        return;
    }
    let d = lemma_vhead(is, p, blk, mem, c, sh, top, h);
    let k1 = (4 + mlen(sh.nr)) as nat;
    let l4 = (d.v)(4);
    assert forall|j: int| 0 <= j < 16 implies lane01(#[trigger] l4[j]) by {
        lemma_lane_ops(!blk.run@.contains(class_at(p, s, x[2] + j)), false);
    }
    assert forall|j: int| 0 <= j < 16 && l4[j] == 0 implies blk.run@.contains(#[trigger] class_at(p, s, x[2] + j)) by {
        assert(l4[j] == lanev(!blk.run@.contains(class_at(p, s, x[2] + j))));
    }
    lemma_first(l4, 0);
    let j0 = first(l4, 0);
    if j0 == 16 {
        let e = lemma_vnone(is, mem, d, sh, top, h);
        assert(e.m.x =~= x.update(10, 0).update(2, x[2] + 16));
        assert forall|r: int| 0 <= r < 32 implies 0 <= #[trigger] e.m.x[r] < m64() by {
            assert(0 <= x[r] < m64());
        }
        assert(consts(e.v, sh)) by {
            assert forall|i: int| 0 <= i < sh.nr implies #[trigger] kconst(e.v, sh, i) by {
                assert(kconst(d.v, sh, i));
                assert((e.v)(16 + 2 * i) == (d.v)(16 + 2 * i));
                assert((e.v)(17 + 2 * i) == (d.v)(17 + 2 * i));
            }
        }
        assert(vloop_pre(is, p, blk, mem, e, sh, top, h));
        lemma_vloop(is, p, blk, mem, e, sh, top, h);
        let (k2, f) = vreach_get(is, e, mem, p, blk, h);
        lemma_exec_split(is, c, mem, k1, 5);
        lemma_exec_split(is, c, mem, k1 + 5, k2);
        assert forall|q: int| x[2] <= q < x[2] + 16 implies blk.run@.contains(#[trigger] class_at(p, s, q)) by {
            assert(l4[q - x[2]] == 0);
            assert(x[2] + (q - x[2]) == q);
        }
        lemma_run_skip(p, blk, s, x[2], x[2] + 16);
        assert(vdone(c, f, mem, p, blk, h));
        assert(exec_c(is, c, mem, k1 + 5 + k2) matches Some(g) && vdone(c, g, mem, p, blk, h));
    } else {
        let e = lemma_vfound(is, mem, d, sh, top, h, j0);
        lemma_exec_split(is, c, mem, k1, 6);
        assert(e.m.x =~= x.update(10, 4 * j0).update(2, x[2] + j0));
        assert forall|q: int| x[2] <= q < x[2] + j0 implies blk.run@.contains(#[trigger] class_at(p, s, q)) by {
            assert(l4[q - x[2]] == 0);
            assert(x[2] + (q - x[2]) == q);
        }
        lemma_run_skip(p, blk, s, x[2], x[2] + j0);
        assert forall|r: int| 0 <= r < 32 implies 0 <= #[trigger] e.m.x[r] < m64() by {
            assert(0 <= x[r] < m64());
        }
        assert(vdone(c, e, mem, p, blk, h));
        assert(exec_c(is, c, mem, k1 + 6) matches Some(g) && vdone(c, g, mem, p, blk, h));
    }
}

/// Where a block's unit-at-a-time loop starts: the loop back's target
/// when it has a run, else its head `h0`.
pub(crate) open spec fn scalar_head(is: Seq<Insn>, blk: Block, h0: int, next: int) -> int {
    if blk.run@.len() > 0 && 0 <= next + 1 < is.len() {
        match is[next + 1] {
            Insn::B { imm } => next + 1 + simm(imm, 26),
            _ => h0,
        }
    } else {
        h0
    }
}

/// Block `blk`'s gate at its head `h0`, before a vector scan at `g + 1`
/// whose unit-at-a-time loop is at `h` (a64 `block`): the head (the unit's
/// class in w9, to `end` at the subject's end), then a dispatch from
/// `h0 + 4` that sends each run class to `add x2, x2, #1` at `g`, just
/// before the scan, and every other class to `step`.
pub(crate) open spec fn gate_code(is: Seq<Insn>, p: Program, blk: Block, h0: int, g: int, h: int, end: int, step: int) -> bool {
    &&& blk.run@.len() > 0
    &&& at_code(is, h0, super::sim::head_insns(h0, end))
    &&& -0x4_0000 <= end - (h0 + 1) < 0x4_0000
    &&& 0 <= g < is.len()
    &&& is[g] == Insn::AddX2
    &&& vec_ok(is, p, blk, g + 1, h)
    &&& forall|u: int|
        0 <= u < 256 ==> #[trigger] super::sim::walk0_s(is, h0 + 4, p.classes@[u] as int, is.len() as nat, step) == Some(
            if blk.run@.contains(p.classes@[u]) {
                g
            } else {
                step
            },
        )
}

/// Block `blk` has a gate at `h0` before a vector scan and its loop at `h`.
pub(crate) open spec fn gate_ok(is: Seq<Insn>, p: Program, blk: Block, h0: int, h: int, end: int, step: int) -> bool {
    exists|g: int| #[trigger] gate_code(is, p, blk, h0, g, h, end, step)
}

/// The run's simulation from a vector scan at `h0` before its loop at `h`:
/// as [`super::sim::lemma_run`] says from `h`.
proof fn lemma_vscan(
    is: Seq<Insn>,
    p: Program,
    blk: Block,
    mem: Mem,
    c: Cm,
    h0: int,
    h: int,
    end: int,
    next: int,
    step: int,
)
    requires
        vec_ok(is, p, blk, h0, h),
        super::sim::run_ok(is, p, blk, h, end, next, step),
        sane(c, mem),
        super::sim::cls_ok(mem, p),
        wtab_splat(mem),
        p.classes@.len() == 256,
        is.len() <= 0x8000,
        c.m.pc == h0,
    ensures
        ({
            let e = run_end(p, blk, mem.subj, c.m.x[2]);
            &&& e >= mem.subj.len() ==> super::sim::reach_at(is, c, mem, end, e)
            &&& e < mem.subj.len() ==> super::sim::reach_at(is, c, mem, step, e)
        }),
{
    let sh = choose|sh: VShape| #[trigger] vec_code(is, p, blk, h0, h, sh);
    let d = lemma_pre(is, c, mem, sh, h0);
    let top = h0 + 2 * sh.nr;
    assert(sane(d, mem));
    lemma_vloop(is, p, blk, mem, d, sh, top, h);
    let (k2, f) = vreach_get(is, d, mem, p, blk, h);
    lemma_exec_split(is, c, mem, (2 * sh.nr) as nat, k2);
    assert(sane(f, mem));
    super::sim::lemma_run(is, p, blk, mem, f, h, end, next, step);
    let e = run_end(p, blk, mem.subj, c.m.x[2]);
    let to = if e >= mem.subj.len() {
        end
    } else {
        step
    };
    let (k3, g) = super::sim::reach_at_get(is, f, mem, to, e);
    lemma_exec_split(is, c, mem, (2 * sh.nr) as nat + k2, k3);
    assert(exec_c(is, c, mem, (2 * sh.nr) as nat + k2 + k3) == Some(g));
}

/// The run's simulation from a gate at `h0`: the first unit tested alone,
/// to `end` or `step` where the run is empty, else one unit on and the
/// vector scan from there, as [`super::sim::lemma_run`] says from `h`.
proof fn lemma_gate(
    is: Seq<Insn>,
    p: Program,
    blk: Block,
    mem: Mem,
    c: Cm,
    h0: int,
    h: int,
    end: int,
    next: int,
    step: int,
)
    requires
        gate_ok(is, p, blk, h0, h, end, step),
        super::sim::run_ok(is, p, blk, h, end, next, step),
        sane(c, mem),
        super::sim::cls_ok(mem, p),
        wtab_splat(mem),
        p.classes@.len() == 256,
        is.len() <= 0x8000,
        c.m.pc == h0,
    ensures
        ({
            let e = run_end(p, blk, mem.subj, c.m.x[2]);
            &&& e >= mem.subj.len() ==> super::sim::reach_at(is, c, mem, end, e)
            &&& e < mem.subj.len() ==> super::sim::reach_at(is, c, mem, step, e)
        }),
{
    let g = choose|g: int| #[trigger] gate_code(is, p, blk, h0, g, h, end, step);
    let s = mem.subj;
    let x2 = c.m.x[2];
    let t = super::sim::head_insns(h0, end);
    lemma_rel19(h0 + 1, end);
    assert(is[h0 + 0] == t[0] && h0 + 0 == h0);
    assert(is[h0 + 1] == t[1] && is[h0 + 2] == t[2] && is[h0 + 3] == t[3]);
    assert(0 <= x2 < m64());
    super::sim::lemma_s_cmp_len(c, mem);
    let c1 = one(is, c, mem);
    super::sim::lemma_s_bcond(c1, Cond::Hs, rel19(h0 + 1, end), mem);
    let c2 = one(is, c1, mem);
    lemma_exec_one(is, c, mem, 1);
    lemma_exec_one(is, c1, mem, 0);
    if x2 >= s.len() {
        assert(run_end(p, blk, s, x2) == x2);
        assert(exec_c(is, c, mem, 2) == Some(c2));
        return;
    }
    super::sim::lemma_s_ldrb_subj(c2, 9, 2, mem);
    let c3 = one(is, c2, mem);
    super::sim::lemma_s_ldrb_tab(c3, 9, 5, mem);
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
    // The dispatch: one unit on before the scan for a run class, else to
    // the step.
    let to = if blk.run@.contains(cl) {
        g
    } else {
        step
    };
    assert(super::sim::walk0_s(is, h0 + 4, cl as int, is.len() as nat, step) == Some(to));
    super::sim::lemma_walk0_s(is, h0 + 4, cl as int, c4.m.fa, c4.m.fb, is.len() as nat, step);
    assert(w32(c4.m.x[9]) == cl as int);
    super::sim::lemma_walk_s(is, c4, mem, cl as int, is.len() as nat, step);
    let (k5, c5) = super::sim::reach_get(is, c4, mem, to);
    lemma_exec_split(is, c, mem, 4, k5);
    super::sim::lemma_kept_sane(c5, c4, mem);
    if !blk.run@.contains(cl) {
        assert(run_end(p, blk, s, x2) == x2);
        assert(exec_c(is, c, mem, 4 + k5) == Some(c5));
        return;
    }
    super::sim::lemma_s_add(c5, mem);
    let c6 = one(is, c5, mem);
    lemma_exec_one(is, c5, mem, 0);
    lemma_exec_split(is, c, mem, 4 + k5, 1);
    assert(exec_c(is, c, mem, 4 + k5 + 1) == Some(c6));
    assert forall|r: int| 0 <= r < 32 implies 0 <= #[trigger] c6.m.x[r] < m64() by {
        assert(0 <= c5.m.x[r] < m64());
    }
    assert(c6.m.x[2] == x2 + 1);
    assert(c6.m.pc == g + 1);
    assert(sane(c6, mem));
    assert(run_end(p, blk, s, x2) == run_end(p, blk, s, x2 + 1));
    lemma_vscan(is, p, blk, mem, c6, g + 1, h, end, next, step);
    let e = run_end(p, blk, s, x2);
    let target = if e >= s.len() {
        end
    } else {
        step
    };
    let (k7, c7) = super::sim::reach_at_get(is, c6, mem, target, e);
    lemma_exec_split(is, c, mem, 4 + k5 + 1, k7);
    assert(exec_c(is, c, mem, 4 + k5 + 1 + k7) == Some(c7));
}

/// The run's simulation from a block's head `h0`, with or without a
/// vector scan (gated or not) before its loop at `h`: as
/// [`super::sim::lemma_run`] says from `h`.
pub(crate) proof fn lemma_vrun(
    is: Seq<Insn>,
    p: Program,
    blk: Block,
    mem: Mem,
    c: Cm,
    h0: int,
    h: int,
    end: int,
    next: int,
    step: int,
)
    requires
        h == h0 || vec_ok(is, p, blk, h0, h) || gate_ok(is, p, blk, h0, h, end, step),
        super::sim::run_ok(is, p, blk, h, end, next, step),
        sane(c, mem),
        super::sim::cls_ok(mem, p),
        wtab_splat(mem),
        p.classes@.len() == 256,
        is.len() <= 0x8000,
        c.m.pc == h0,
    ensures
        ({
            let e = run_end(p, blk, mem.subj, c.m.x[2]);
            &&& e >= mem.subj.len() ==> super::sim::reach_at(is, c, mem, end, e)
            &&& e < mem.subj.len() ==> super::sim::reach_at(is, c, mem, step, e)
        }),
{
    if h == h0 {
        super::sim::lemma_run(is, p, blk, mem, c, h, end, next, step);
    } else if vec_ok(is, p, blk, h0, h) {
        lemma_vscan(is, p, blk, mem, c, h0, h, end, next, step);
    } else {
        lemma_gate(is, p, blk, mem, c, h0, h, end, next, step);
    }
}

} // verus!
