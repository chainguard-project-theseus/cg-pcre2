//! JS3's checker side: the code the encoder emitted for a program is the
//! code [`sim::native_code`] describes, checked from the decoded words,
//! the program and each block's first word ([`validate`]). With
//! [`sim::lemma_native`], a validated program's native code answers as
//! `ir_search`.
//!
//! The templates are rebuilt here from the program as operations (each
//! generator is proved to build operations whose aarch64 lowering is its
//! `sim` spec, the emitter's code) and compared with the decoded code;
//! the class dispatches are walked for each unit's class.

// Branch offsets and labels are word indexes within at most 0x8000 words.
#![allow(
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    clippy::cast_possible_wrap
)]
// Comparisons, not `RangeInclusive::contains`, which vstd states only
// through `contains_spec`; and a `match`, whose result Verus states where
// `matches!` would hide it. Each store arm keeps its
// check in its body, beside the other arms' checks.
#![allow(
    clippy::manual_range_contains,
    clippy::match_like_matches_macro,
    clippy::collapsible_match
)]

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::Find;
use super::check::{Cond, Insn, decode_words};
#[cfg(verus_keep_ghost)]
use super::check::{enc, lemma_pow2, simm, wf};
#[cfg(verus_keep_ghost)]
use super::fsim::{
    FindLay, exits_insns, lemma_reset_len, native_find_code, reset_insns, resets_cover, skip_insns,
    try_insns, tryend_insns,
};
use super::op::{Op, Ops, a64_exec, ops};
#[cfg(verus_keep_ghost)]
use super::op::{a64, a64s};
#[cfg(verus_keep_ghost)]
use super::sim::{
    at_code, bit, block_ok, code_pre, edge_insns, edge_ok, eline_insns, end_insns, endpart_insns,
    head_insns, head_of, looks_insns, native_code, next_insns, part, rec_insns, recpart_insns,
    rel19, rel26, ret_insns, run_ok, save_insns, sline_insns, start_insns, stop_block,
    stops_at_once, wafter_insns, walk, walk_s, walk0, walk0_s, wbefore_insns, wcmp_insns,
    wins_insns, word_insns,
};
#[cfg(verus_keep_ghost)]
use super::vsim::{
    VShape, gate_code, gate_ok, head4, hit, kval, loop_insns, mask_insns, mask_to, pre_insns,
    range_insns, shape_wf, tail_insns, vec_code, vec_ok,
};
use super::{Block, Edge, Program, Record};

verus! {

/// `a` and `b` are the same instruction.
pub(crate) fn insn_eq(a: Insn, b: Insn) -> (r: bool)
    ensures
        r == (a == b),
{
    match (a, b) {
        (Insn::Bti, Insn::Bti) => true,
        (Insn::Ret, Insn::Ret) => true,
        (Insn::B { imm: x }, Insn::B { imm: y }) => x == y,
        (Insn::BCond { cond: c, imm: x }, Insn::BCond { cond: d, imm: y }) => cond_eq(c, d) && x == y,
        (Insn::CbX2 { nz: n, imm: x }, Insn::CbX2 { nz: m, imm: y }) => n == m && x == y,
        (Insn::CbW { r: s, nz: n, imm: x }, Insn::CbW { r: t, nz: m, imm: y }) => s == t && n == m && x == y,
        (Insn::CmpX2X1, Insn::CmpX2X1) => true,
        (Insn::CmpImm { n: s, imm: x }, Insn::CmpImm { n: t, imm: y }) => s == t && x == y,
        (Insn::CmpW10W11, Insn::CmpW10W11) => true,
        (Insn::LdrbSubject { t: s, m: x }, Insn::LdrbSubject { t: u, m: y }) => s == u && x == y,
        (Insn::LdrbTable { t: s, b: x }, Insn::LdrbTable { t: u, b: y }) => s == u && x == y,
        (Insn::AddX2, Insn::AddX2) => true,
        (Insn::SubX2 { t: s }, Insn::SubX2 { t: u }) => s == u,
        (Insn::Movz { t: s, imm: x }, Insn::Movz { t: u, imm: y }) => s == u && x == y,
        (Insn::MovX0X6, Insn::MovX0X6) => true,
        (Insn::MovX6X2, Insn::MovX6X2) => true,
        (Insn::StrX2 { b: s, k: x }, Insn::StrX2 { b: u, k: y }) => s == u && x == y,
        (Insn::LdrSlot { t: s, k: x }, Insn::LdrSlot { t: u, k: y }) => s == u && x == y,
        (Insn::StrSlot { t: s, k: x }, Insn::StrSlot { t: u, k: y }) => s == u && x == y,
        (Insn::SubLen, Insn::SubLen) => true,
        (Insn::CmpX10_16, Insn::CmpX10_16) => true,
        (Insn::LdrQ, Insn::LdrQ) => true,
        (Insn::LdrQTable { d: s, imm: x }, Insn::LdrQTable { d: u, imm: y }) => s == u && x == y,
        (Insn::VSub { m: s }, Insn::VSub { m: u }) => s == u,
        (Insn::VCmhs { i: s, n: x }, Insn::VCmhs { i: u, n: y }) => s == u && x == y,
        (Insn::VCmhi { i: s, m: x }, Insn::VCmhi { i: u, m: y }) => s == u && x == y,
        (Insn::VOrr, Insn::VOrr) => true,
        (Insn::VAnd, Insn::VAnd) => true,
        (Insn::Umaxv, Insn::Umaxv) => true,
        (Insn::FmovW10, Insn::FmovW10) => true,
        (Insn::Shrn, Insn::Shrn) => true,
        (Insn::FmovX10, Insn::FmovX10) => true,
        (Insn::Rbit, Insn::Rbit) => true,
        (Insn::Clz, Insn::Clz) => true,
        (Insn::AddX2By16, Insn::AddX2By16) => true,
        (Insn::AddX2Lsr, Insn::AddX2Lsr) => true,
        (Insn::CmnX6, Insn::CmnX6) => true,
        (Insn::MovX12X2, Insn::MovX12X2) => true,
        (Insn::MovX2X12, Insn::MovX2X12) => true,
        (Insn::MovzW13 { imm: x }, Insn::MovzW13 { imm: y }) => x == y,
        (Insn::SubW13, Insn::SubW13) => true,
        (Insn::StrPath { t: s, k: x }, Insn::StrPath { t: u, k: y }) => s == u && x == y,
        (Insn::LdrBlk { t: s, k: x }, Insn::LdrBlk { t: u, k: y }) => s == u && x == y,
        (Insn::StrBlk { t: s, k: x }, Insn::StrBlk { t: u, k: y }) => s == u && x == y,
        (Insn::FrStr { t: s, k: x }, Insn::FrStr { t: u, k: y }) => s == u && x == y,
        (Insn::FrLdr { t: s, k: x }, Insn::FrLdr { t: u, k: y }) => s == u && x == y,
        (Insn::AddImm { d: s, n: x, imm: p }, Insn::AddImm { d: u, n: y, imm: q }) => s == u && x == y && p == q,
        (Insn::SubImm { d: s, n: x, imm: p }, Insn::SubImm { d: u, n: y, imm: q }) => s == u && x == y && p == q,
        (Insn::SubsX13 { imm: x }, Insn::SubsX13 { imm: y }) => x == y,
        (Insn::Mov { d: s, s: x }, Insn::Mov { d: u, s: y }) => s == u && x == y,
        (Insn::AddReg { d: s, n: x, m: p }, Insn::AddReg { d: u, n: y, m: q }) => s == u && x == y && p == q,
        (Insn::CmpReg { n: s, m: x }, Insn::CmpReg { n: u, m: y }) => s == u && x == y,
        (Insn::CbX { r: s, nz: n, imm: x }, Insn::CbX { r: t, nz: m, imm: y }) => s == t && n == m && x == y,
        (Insn::SubsW8 { imm: x }, Insn::SubsW8 { imm: y }) => x == y,
        (Insn::LdpQCls { k: x }, Insn::LdpQCls { k: y }) => x == y,
        (Insn::AndX9X16, Insn::AndX9X16) => true,
        _ => false,
    }
}

/// `a` and `b` are the same condition.
fn cond_eq(a: Cond, b: Cond) -> (r: bool)
    ensures
        r == (a == b),
{
    match (a, b) {
        (Cond::Eq, Cond::Eq) => true,
        (Cond::Ne, Cond::Ne) => true,
        (Cond::Hs, Cond::Hs) => true,
        (Cond::Lo, Cond::Lo) => true,
        (Cond::Hi, Cond::Hi) => true,
        (Cond::Ls, Cond::Ls) => true,
        _ => false,
    }
}

/// [`at_code`]: `is` holds `t` at `q`.
pub(crate) fn at_code_exec(is: &Vec<Insn>, q: usize, t: &Vec<Insn>) -> (r: bool)
    ensures
        r == at_code(is@, q as int, t@),
{
    let n = is.len();
    if q > n || t.len() > n - q {
        return false;
    }
    let mut j = 0;
    while j < t.len()
        invariant
            n == is@.len(),
            q + t@.len() <= is@.len(),
            j <= t@.len(),
            forall|i: int| 0 <= i < j ==> #[trigger] is@[q + i] == t@[i],
        decreases t@.len() - j,
    {
        if !insn_eq(is[q + j], t[j]) {
            return false;
        }
        j += 1;
    }
    true
}

/// [`rel19`], for words within 0x8000 of each other.
pub(crate) fn rel19_exec(from: usize, to: usize) -> (r: u32)
    requires
        from < 0x8000,
        to < 0x8000,
    ensures
        r == rel19(from as int, to as int),
{
    let d = to as i64 - from as i64;
    let m = if d < 0 {
        d + 0x8_0000
    } else {
        d
    };
    assert((to - from) % 0x8_0000 == m);
    m as u32
}

/// [`rel26`], for words within 0x8000 of each other.
pub(crate) fn rel26_exec(from: usize, to: usize) -> (r: u32)
    requires
        from < 0x8000,
        to < 0x8000,
    ensures
        r == rel26(from as int, to as int),
{
    let d = to as i64 - from as i64;
    let m = if d < 0 {
        d + 0x400_0000
    } else {
        d
    };
    assert((to - from) % 0x400_0000 == m);
    m as u32
}

/// The target of a branch at `pc` with an `bits`-bit field `imm`, as a
/// word index within the code of `n` words, if it is one.
fn branch_to(pc: usize, imm: u32, bits: u32, n: usize) -> (r: Option<usize>)
    requires
        pc < n <= 0x8000,
        bits == 19 || bits == 26,
        bits == 19 ==> imm < 0x8_0000,
        bits == 26 ==> imm < 0x400_0000,
    ensures
        r matches Some(t) ==> t < n && t as int == pc as int + simm(imm, bits as nat),
        r is None ==> !(0 <= pc as int + simm(imm, bits as nat) < n),
{
    proof {
        lemma_pow2();
    }
    let full: i64 = if bits == 26 {
        0x400_0000
    } else {
        0x8_0000
    };
    let off: i64 = if (imm as i64) >= full / 2 {
        imm as i64 - full
    } else {
        imm as i64
    };
    let t = pc as i64 + off;
    if 0 <= t && t < n as i64 {
        Some(t as usize)
    } else {
        None
    }
}

/// [`walk`], computed: where the dispatch from `pc` leads for class `c`
/// with the flags `(fa, fb)`.
pub(crate) fn walk_exec(is: &Vec<Insn>, pc: usize, c: u8, fa: u32, fb: u32, fuel: usize) -> (r: Option<usize>)
    requires
        is@.len() <= 0x8000,
        forall|q: int| 0 <= q < is@.len() ==> super::check::wf(#[trigger] is@[q]),
    ensures
        r matches Some(t) ==> walk(is@, pc as int, c as int, fa as int, fb as int, fuel as nat) == Some(t as int) && t
            < is@.len(),
{
    let (mut at, mut a, mut b, mut f) = (pc, fa, fb, fuel);
    while f > 0
        invariant
            is@.len() <= 0x8000,
            forall|q: int| 0 <= q < is@.len() ==> super::check::wf(#[trigger] is@[q]),
            walk(is@, at as int, c as int, a as int, b as int, f as nat) == walk(
                is@,
                pc as int,
                c as int,
                fa as int,
                fb as int,
                fuel as nat,
            ),
        decreases f,
    {
        if at >= is.len() {
            return None;
        }
        match is[at] {
            Insn::CmpImm { n, imm } => if n == 9 {
                at += 1;
                a = c as u32;
                b = imm;
            } else {
                return Some(at);
            },
            Insn::BCond { cond, imm } => {
                let tk = match cond {
                    Cond::Eq => a == b,
                    Cond::Ne => a != b,
                    Cond::Hs => a >= b,
                    Cond::Lo => a < b,
                    Cond::Hi => a > b,
                    Cond::Ls => a <= b,
                };
                if tk {
                    match branch_to(at, imm, 19, is.len()) {
                        Some(t) => at = t,
                        None => return None,
                    }
                } else {
                    at += 1;
                }
            },
            Insn::B { imm } => match branch_to(at, imm, 26, is.len()) {
                Some(t) => at = t,
                None => return None,
            },
            _ => return Some(at),
        }
        f -= 1;
    }
    None
}

/// [`walk0`], computed.
pub(crate) fn walk0_exec(is: &Vec<Insn>, pc: usize, c: u8, fuel: usize) -> (r: Option<usize>)
    requires
        is@.len() <= 0x8000,
        forall|q: int| 0 <= q < is@.len() ==> super::check::wf(#[trigger] is@[q]),
    ensures
        r matches Some(t) ==> walk0(is@, pc as int, c as int, fuel as nat) == Some(t as int) && t < is@.len(),
{
    let (mut at, mut f) = (pc, fuel);
    while f > 0
        invariant
            is@.len() <= 0x8000,
            forall|q: int| 0 <= q < is@.len() ==> super::check::wf(#[trigger] is@[q]),
            walk0(is@, at as int, c as int, f as nat) == walk0(is@, pc as int, c as int, fuel as nat),
        decreases f,
    {
        if at >= is.len() {
            return None;
        }
        match is[at] {
            Insn::CmpImm { n, imm } => if n == 9 {
                return walk_exec(is, at + 1, c, c as u32, imm, f - 1);
            } else {
                return Some(at);
            },
            Insn::BCond { .. } => return None,
            Insn::B { imm } => match branch_to(at, imm, 26, is.len()) {
                Some(t) => at = t,
                None => return None,
            },
            _ => return Some(at),
        }
        f -= 1;
    }
    None
}

/// [`walk_s`], computed.
pub(crate) fn walk_s_exec(is: &Vec<Insn>, pc: usize, c: u8, fa: u32, fb: u32, fuel: usize, stop: usize) -> (r: Option<usize>)
    requires
        is@.len() <= 0x8000,
        forall|q: int| 0 <= q < is@.len() ==> super::check::wf(#[trigger] is@[q]),
    ensures
        r matches Some(t) ==> walk_s(is@, pc as int, c as int, fa as int, fb as int, fuel as nat, stop as int) == Some(t as int) && t
            < is@.len(),
{
    let (mut at, mut a, mut b, mut f) = (pc, fa, fb, fuel);
    while f > 0
        invariant
            is@.len() <= 0x8000,
            forall|q: int| 0 <= q < is@.len() ==> super::check::wf(#[trigger] is@[q]),
            walk_s(is@, at as int, c as int, a as int, b as int, f as nat, stop as int) == walk_s(
                is@,
                pc as int,
                c as int,
                fa as int,
                fb as int,
                fuel as nat,
                stop as int,
            ),
        decreases f,
    {
        if at >= is.len() {
            return None;
        }
        if at == stop {
            return Some(at);
        }
        match is[at] {
            Insn::CmpImm { n, imm } => if n == 9 {
                at += 1;
                a = c as u32;
                b = imm;
            } else {
                return Some(at);
            },
            Insn::BCond { cond, imm } => {
                let tk = match cond {
                    Cond::Eq => a == b,
                    Cond::Ne => a != b,
                    Cond::Hs => a >= b,
                    Cond::Lo => a < b,
                    Cond::Hi => a > b,
                    Cond::Ls => a <= b,
                };
                if tk {
                    match branch_to(at, imm, 19, is.len()) {
                        Some(t) => at = t,
                        None => return None,
                    }
                } else {
                    at += 1;
                }
            },
            Insn::B { imm } => match branch_to(at, imm, 26, is.len()) {
                Some(t) => at = t,
                None => return None,
            },
            _ => return Some(at),
        }
        f -= 1;
    }
    None
}

/// [`walk0_s`], computed.
pub(crate) fn walk0_s_exec(is: &Vec<Insn>, pc: usize, c: u8, fuel: usize, stop: usize) -> (r: Option<usize>)
    requires
        is@.len() <= 0x8000,
        forall|q: int| 0 <= q < is@.len() ==> super::check::wf(#[trigger] is@[q]),
    ensures
        r matches Some(t) ==> walk0_s(is@, pc as int, c as int, fuel as nat, stop as int) == Some(t as int) && t < is@.len(),
{
    let (mut at, mut f) = (pc, fuel);
    while f > 0
        invariant
            is@.len() <= 0x8000,
            forall|q: int| 0 <= q < is@.len() ==> super::check::wf(#[trigger] is@[q]),
            walk0_s(is@, at as int, c as int, f as nat, stop as int) == walk0_s(is@, pc as int, c as int, fuel as nat, stop as int),
        decreases f,
    {
        if at >= is.len() {
            return None;
        }
        if at == stop {
            return Some(at);
        }
        match is[at] {
            Insn::CmpImm { n, imm } => if n == 9 {
                return walk_s_exec(is, at + 1, c, c as u32, imm, f - 1, stop);
            } else {
                return Some(at);
            },
            Insn::BCond { .. } => return None,
            Insn::B { imm } => match branch_to(at, imm, 26, is.len()) {
                Some(t) => at = t,
                None => return None,
            },
            _ => return Some(at),
        }
        f -= 1;
    }
    None
}

/// [`at_code`]: `is` holds the lowering of the operations `t` at `q`.
pub(crate) fn at_ops_exec(is: &Vec<Insn>, q: usize, t: &Ops) -> (r: bool)
    ensures
        r == at_code(is@, q as int, t@),
{
    let n = is.len();
    if q > n || t.len() > n - q {
        return false;
    }
    let mut j = 0;
    while j < t.len()
        invariant
            n == is@.len(),
            q + t@.len() <= is@.len(),
            j <= t@.len(),
            forall|i: int| 0 <= i < j ==> #[trigger] is@[q + i] == t@[i],
        decreases t@.len() - j,
    {
        if !insn_eq(is[q + j], a64_exec(t.get(j))) {
            return false;
        }
        j += 1;
    }
    true
}

/// Slot `k` is in `m`.
fn bit_exec(m: u32, k: u32) -> (r: bool)
    requires
        k < 32,
    ensures
        r == bit(m, k as int),
{
    m & (1u32 << k) != 0
}

/// [`rec_insns`] from slot 0.
pub(crate) fn rec_insns_exec(saves: u32, n: u32) -> (r: Ops)
    ensures
        r@ == rec_insns(saves, n as int, 0),
        r.body(),
{
    let mut v: Ops = Ops::new();
    let mut j: u32 = 0;
    while j < n && j < 32
        invariant
            j <= 32,
            v@ + rec_insns(saves, n as int, j as int) == rec_insns(saves, n as int, 0),
            v.body(),
        decreases 32 - j,
    {
        let ghost v0 = v@;
        if bit_exec(saves, j) {
            v.push(Op::StorePos { b: 3, k: j });
            proof {
                assert(rec_insns(saves, n as int, j as int) == seq![Insn::StrX2 { b: 3, k: j }] + rec_insns(saves, n as int, j as int + 1));
                assert(v@ =~= v0 + seq![Insn::StrX2 { b: 3, k: j }]);
                assert(v@ + rec_insns(saves, n as int, j as int + 1) =~= v0 + rec_insns(saves, n as int, j as int));
            }
        } else {
            v.push(Op::LoadPath { t: 11, k: j });
            v.push(Op::StoreOut { t: 11, k: j });
            proof {
                let pc = seq![Insn::LdrSlot { t: 11, k: j }, Insn::StrSlot { t: 11, k: j }];
                assert(rec_insns(saves, n as int, j as int) == pc + rec_insns(saves, n as int, j as int + 1));
                assert(v@ =~= v0 + pc);
                assert(v@ + rec_insns(saves, n as int, j as int + 1) =~= v0 + rec_insns(saves, n as int, j as int));
            }
        }
        j += 1;
    }
    let ghost v0 = v@;
    v.push(Op::MarkEnd);
    assert(rec_insns(saves, n as int, j as int) == seq![Insn::MovX6X2]);
    assert(v@ =~= v0 + seq![Insn::MovX6X2]);
    v
}

/// [`save_insns`] from slot 0.
pub(crate) fn save_insns_exec(saves: u32, wd: u32) -> (r: Ops)
    requires
        wd <= 32,
    ensures
        r@ == save_insns(saves, 0, wd as int),
        r.body(),
{
    let mut v: Ops = Ops::new();
    let mut j: u32 = 0;
    while j < wd
        invariant
            j <= wd <= 32,
            v@ + save_insns(saves, j as int, wd as int) == save_insns(saves, 0, wd as int),
            v.body(),
        decreases wd - j,
    {
        let ghost v0 = v@;
        if bit_exec(saves, j) {
            v.push(Op::StorePos { b: 4, k: j });
            proof {
                assert(save_insns(saves, j as int, wd as int) == seq![Insn::StrX2 { b: 4, k: j }] + save_insns(saves, j as int + 1, wd as int));
                assert(v@ =~= v0 + seq![Insn::StrX2 { b: 4, k: j }]);
                assert(v@ + save_insns(saves, j as int + 1, wd as int) =~= v0 + save_insns(saves, j as int, wd as int));
            }
        } else {
            assert(save_insns(saves, j as int, wd as int) == save_insns(saves, j as int + 1, wd as int));
        }
        j += 1;
    }
    assert(save_insns(saves, wd as int, wd as int) == Seq::<Insn>::empty());
    assert(v@ =~= v@ + save_insns(saves, wd as int, wd as int));
    v
}

/// Appends `t` to `v`.
pub(crate) fn push_all(v: &mut Ops, t: Ops)
    requires
        old(v).body(),
        t.body(),
    ensures
        final(v)@ == old(v)@ + t@,
        final(v).body(),
{
    v.append(t);
}

/// [`start_insns`], if `has`.
fn start_part(on: bool, q: usize, fail: usize) -> (r: Ops)
    requires
        q < 0x7F00,
        fail < 0x7F00,
    ensures
        r@ == part(on, start_insns(q as int, fail as int)),
        r.body(),
{
    if !on {
        return Ops::new();
    }
    let v = ops![Op::BrPos { nz: true, imm: rel19_exec(q, fail) }];
    assert(v@ =~= start_insns(q as int, fail as int));
    v
}

/// [`end_insns`], if `has`.
fn end_part(on: bool, q: usize, fail: usize) -> (r: Ops)
    requires
        q < 0x7F00,
        fail < 0x7F00,
    ensures
        r@ == part(on, end_insns(q as int, fail as int)),
        r.body(),
{
    if !on {
        return Ops::new();
    }
    let v = ops![Op::CmpPosLen, Op::Br { cond: Cond::Ne, imm: rel19_exec(q + 1, fail) }];
    assert(v@ =~= end_insns(q as int, fail as int));
    v
}

/// [`sline_insns`], if `has`.
pub(crate) fn sline_part(on: bool, q: usize, nl: u8, fail: usize) -> (r: Ops)
    requires
        q < 0x7F00,
        fail < 0x7F00,
    ensures
        r@ == part(on, sline_insns(q as int, nl, fail as int)),
        r.body(),
{
    if !on {
        return Ops::new();
    }
    let v = ops![
        Op::BrPos { nz: false, imm: rel19_exec(q, q + 5) },
        Op::PrevPos { t: 10 },
        Op::LoadUnit { t: 10, m: 10 },
        Op::CmpWImm { n: 10, imm: nl as u32 },
        Op::Br { cond: Cond::Ne, imm: rel19_exec(q + 4, fail) },
    ];
    assert(v@ =~= sline_insns(q as int, nl, fail as int));
    v
}

/// [`eline_insns`], if `has`.
fn eline_part(on: bool, q: usize, nl: u8, fail: usize) -> (r: Ops)
    requires
        q < 0x7F00,
        fail < 0x7F00,
    ensures
        r@ == part(on, eline_insns(q as int, nl, fail as int)),
        r.body(),
{
    if !on {
        return Ops::new();
    }
    let v = ops![
        Op::CmpPosLen,
        Op::Br { cond: Cond::Hs, imm: rel19_exec(q + 1, q + 5) },
        Op::LoadUnit { t: 10, m: 2 },
        Op::CmpWImm { n: 10, imm: nl as u32 },
        Op::Br { cond: Cond::Ne, imm: rel19_exec(q + 4, fail) },
    ];
    assert(v@ =~= eline_insns(q as int, nl, fail as int));
    v
}

/// [`word_insns`], if `has`.
fn word_part(on: bool, q: usize, lk: u8, fail: usize) -> (r: Ops)
    requires
        q < 0x7F00,
        fail < 0x7F00,
    ensures
        r@ == part(on, word_insns(q as int, lk, fail as int)),
        r.body(),
{
    if !on {
        return Ops::new();
    }
    let mut w = ops![
        Op::SetW { t: 10, imm: 0 },
        Op::BrPos { nz: false, imm: rel19_exec(q + 1, q + 5) },
        Op::PrevPos { t: 10 },
        Op::LoadUnit { t: 10, m: 10 },
        Op::LoadTable { t: 10, b: 7 },
        Op::SetW { t: 11, imm: 0 },
        Op::CmpPosLen,
        Op::Br { cond: Cond::Hs, imm: rel19_exec(q + 7, q + 10) },
        Op::LoadUnit { t: 11, m: 2 },
        Op::LoadTable { t: 11, b: 7 },
        Op::CmpTemps,
    ];
    let mut e = 0usize;
    if lk & 16 != 0 {
        w.push(Op::Br { cond: Cond::Eq, imm: rel19_exec(q + 11, fail) });
        e = 1;
    }
    if lk & 32 != 0 {
        w.push(Op::Br { cond: Cond::Ne, imm: rel19_exec(q + 11 + e, fail) });
    }
    assert(wbefore_insns(q as int) + wafter_insns(q as int + 5) + wcmp_insns(q as int + 10, lk, fail as int) =~= w@);
    w
}

/// [`looks_insns`], for a template at `q` branching to `fail`, both in the
/// first 0x7F00 words.
pub(crate) fn looks_insns_exec(lk: u8, nl: u8, q: usize, fail: usize) -> (r: Ops)
    requires
        q < 0x7E00,
        fail < 0x7F00,
    ensures
        r@ == looks_insns(lk, nl, q as int, fail as int),
        r.body(),
{
    let mut v = start_part(lk & 1 != 0, q, fail);
    let q1 = q + v.len();
    let b = end_part(lk & 2 != 0, q1, fail);
    let q2 = q1 + b.len();
    let c = sline_part(lk & 4 != 0, q2, nl, fail);
    let q3 = q2 + c.len();
    let d = eline_part(lk & 8 != 0, q3, nl, fail);
    let q4 = q3 + d.len();
    let e = word_part(lk & 48 != 0, q4, lk, fail);
    push_all(&mut v, b);
    push_all(&mut v, c);
    push_all(&mut v, d);
    push_all(&mut v, e);
    v
}

/// [`wins_insns`].
fn wins_exec(wins: bool, rec: Option<Record>, q: usize, ret: usize) -> (r: Ops)
    requires
        q < 0x7F00,
        ret < 0x7F00,
    ensures
        r@ == wins_insns(wins, rec, q as int, ret as int),
        r.body(),
{
    if !wins {
        return Ops::new();
    }
    match rec {
        Some(r) => if r.looks == 0 {
            let v = ops![Op::Jump { imm: rel26_exec(q, ret) }];
            assert(v@ =~= wins_insns(wins, rec, q as int, ret as int));
            v
        } else {
            let v = ops![Op::BrW { r: 8, nz: true, imm: rel19_exec(q, ret) }];
            assert(v@ =~= wins_insns(wins, rec, q as int, ret as int));
            v
        },
        None => Ops::new(),
    }
}

/// [`edge_insns`], for an edge at `q` to the return `ret` and the head
/// `head`.
#[verifier::spinoff_prover]
pub(crate) fn edge_exec(e: Edge, rec: Option<Record>, nl: u8, wd: u32, q: usize, ret: usize, head: usize) -> (r: Ops)
    requires
        wd <= 32,
        q < 0x7D00,
        ret < 0x7D00,
        head < 0x7D00,
    ensures
        r@ == edge_insns(e, rec, nl, wd as int, q as int, ret as int, head as int),
        r.body(),
{
    match e {
        Edge::Stop => {
            let v = ops![Op::Jump { imm: rel26_exec(q, ret) }];
            assert(v@ =~= edge_insns(e, rec, nl, wd as int, q as int, ret as int, head as int));
            v
        },
        Edge::Go { looks, saves, wins, .. } => {
            let mut v = wins_exec(wins, rec, q, ret);
            let once = wins && match rec {
                Some(r) => r.looks == 0,
                None => false,
            };
            if once {
                return v;
            }
            let rest = edge_rest_exec(looks, saves, nl, wd, q + v.len(), ret, head);
            if v.len() == 0 {
                return rest;
            }
            push_all(&mut v, rest);
            v
        },
    }
}

/// An edge's code after its `wins` part, at `q1`.
fn edge_rest_exec(looks: u8, saves: u32, nl: u8, wd: u32, q1: usize, ret: usize, head: usize) -> (r: Ops)
    requires
        wd <= 32,
        q1 < 0x7D01,
        ret < 0x7D00,
        head < 0x7D00,
    ensures
        ({
            let l = part(looks != 0, looks_insns(looks, nl, q1 as int, ret as int));
            let q2 = q1 + l.len();
            let s = save_insns(saves, 0, wd as int);
            let q3 = q2 + s.len();
            r@ == l + s + seq![Insn::AddX2, Insn::B { imm: rel26(q3 + 1, head as int) }]
        }),
        r.body(),
{
    let mut l = if looks != 0 {
        looks_insns_exec(looks, nl, q1, ret)
    } else {
        Ops::new()
    };
    proof {
        super::sim::lemma_looks_len(looks, nl, q1 as int, ret as int);
        super::sim::lemma_save_len(saves, 0, wd as int);
    }
    let q2 = q1 + l.len();
    let s = save_insns_exec(saves, wd);
    let q3 = q2 + s.len();
    l.reserve(s.len() + 2);
    push_all(&mut l, s);
    l.push(Op::IncPos);
    l.push(Op::Jump { imm: rel26_exec(q3 + 1, head) });
    l
}

/// [`recpart_insns`].
pub(crate) fn recpart_exec(rec: Option<Record>, n: u8, nl: u8, q: usize) -> (r: Ops)
    requires
        q < 0x7D00,
        n <= 32,
    ensures
        r@ == recpart_insns(rec, n as int, nl, q as int),
        r.body(),
{
    match rec {
        None => Ops::new(),
        Some(r) => if r.looks == 0 {
            rec_insns_exec(r.saves, n as u32)
        } else {
            let ri = rec_insns_exec(r.saves, n as u32);
            proof {
                super::sim::lemma_rec_le(r.saves, n as int, 0);
                super::sim::lemma_looks_len(r.looks, nl, q as int + 1, 0);
            }
            let ln0 = looks_insns_exec(r.looks, nl, q + 1, 0).len();
            let skip = q + 1 + ln0 + ri.len() + 1;
            let lk = looks_insns_exec(r.looks, nl, q + 1, skip);
            let mut v = ops![Op::SetW { t: 8, imm: 0 }];
            push_all(&mut v, lk);
            push_all(&mut v, ri);
            push_all(&mut v, ops![Op::SetW { t: 8, imm: 1 }]);
            v
        },
    }
}

/// [`endpart_insns`].
pub(crate) fn endpart_exec(rec: Option<Record>, n: u8, nl: u8, q: usize, ret: usize) -> (r: Ops)
    requires
        q < 0x7D00,
        ret < 0x7D00,
        n <= 32,
    ensures
        r@ == endpart_insns(rec, n as int, nl, q as int, ret as int),
        r.body(),
{
    match rec {
        None => {
            let v = ops![Op::Jump { imm: rel26_exec(q, ret) }];
            assert(v@ =~= endpart_insns(rec, n as int, nl, q as int, ret as int));
            v
        },
        Some(r) => {
            let mut v = looks_insns_exec(r.looks, nl, q, ret);
            proof {
                super::sim::lemma_looks_len(r.looks, nl, q as int, ret as int);
                super::sim::lemma_rec_le(r.saves, n as int, 0);
            }
            let ri = rec_insns_exec(r.saves, n as u32);
            let q2 = q + v.len() + ri.len();
            v.reserve(ri.len() + 1);
            push_all(&mut v, ri);
            v.push(Op::Jump { imm: rel26_exec(q2, ret) });
            v
        },
    }
}

/// [`head_insns`].
pub(crate) fn head_exec(h: usize, end: usize) -> (r: Ops)
    requires
        h < 0x7D00,
        end < 0x7D00,
    ensures
        r@ == head_insns(h as int, end as int),
        r.body(),
{
    let v = ops![
        Op::CmpPosLen,
        Op::Br { cond: Cond::Hs, imm: rel19_exec(h + 1, end) },
        Op::LoadUnit { t: 9, m: 2 },
        Op::LoadTable { t: 9, b: 5 },
    ];
    assert(v@ =~= head_insns(h as int, end as int));
    v
}

/// One flag per class, none set: the classes a per-unit check has done.
fn unseen() -> (r: Vec<bool>)
    ensures
        r@.len() == 256,
        forall|k: int| 0 <= k < 256 ==> !#[trigger] r@[k],
{
    let mut r: Vec<bool> = Vec::with_capacity(256);
    let mut k: usize = 0;
    while k < 256
        invariant
            k <= 256,
            r@.len() == k,
            forall|j: int| 0 <= j < k ==> !#[trigger] r@[j],
        decreases 256 - k,
    {
        r.push(false);
        k += 1;
    }
    r
}

/// [`next_insns`].
pub(crate) fn next_exec(q: usize, h: usize) -> (r: Ops)
    requires
        q < 0x7D00,
        h < 0x7D00,
    ensures
        r@ == next_insns(q as int, h as int),
        r.body(),
{
    let v = ops![Op::IncPos, Op::Jump { imm: rel26_exec(q + 1, h) }];
    assert(v@ =~= next_insns(q as int, h as int));
    v
}

/// The run code of block `blk` at its head `h` with its end code at `end`:
/// the loop back `next` and the step `step` its dispatch sends the classes
/// to ([`run_ok`]).
fn run_labels(is: &Vec<Insn>, p: &Program, blk: &Block, h: usize, end: usize) -> (r: Option<(usize, usize)>)
    requires
        is@.len() <= 0x7C00,
        forall|q: int| 0 <= q < is@.len() ==> super::check::wf(#[trigger] is@[q]),
        h < is@.len(),
        end < is@.len(),
    ensures
        r matches Some((next, step)) ==> run_ok(is@, *p, *blk, h as int, end as int, next as int, step as int) && step
            < is@.len(),
{
    if !at_ops_exec(is, h, &head_exec(h, end)) {
        return None;
    }
    if h + 4 >= is.len() {
        return None;
    }
    if blk.run.len() == 0 {
        return Some((0, h + 4));
    }
    // The loop back: where a run class's dispatch goes; the step is past it.
    let mut next: usize = 0;
    let mut found = false;
    let mut u: usize = 0;
    while u < 256
        invariant
            u <= 256,
            is@.len() <= 0x7C00,
            found ==> next < is@.len(),
            h + 4 < is@.len(),
            forall|q: int| 0 <= q < is@.len() ==> super::check::wf(#[trigger] is@[q]),
        decreases 256 - u,
    {
        let c = p.classes[u];
        if !found && super::has(&blk.run, c) {
            match walk0_exec(is, h + 4, c, is.len()) {
                Some(t) => {
                    next = t;
                    found = true;
                },
                None => return None,
            }
        }
        u += 1;
    }
    if !found || next + 2 >= is.len() {
        return None;
    }
    let step = next + 2;
    if !at_ops_exec(is, next, &next_exec(next, h)) {
        return None;
    }
    // Each class is walked once, at its first unit: the walk depends on the
    // class alone.
    let mut seen = unseen();
    let mut u: usize = 0;
    while u < 256
        invariant
            u <= 256,
            is@.len() <= 0x7C00,
            h + 4 < is@.len(),
            forall|q: int| 0 <= q < is@.len() ==> super::check::wf(#[trigger] is@[q]),
            seen@.len() == 256,
            forall|c: u8|
                #[trigger] seen@[c as int] ==> walk0_s(is@, h + 4, c as int, is@.len() as nat, step as int) == Some(
                    if blk.run@.contains(c) {
                        next as int
                    } else {
                        step as int
                    },
                ),
            forall|v: int| 0 <= v < u ==> seen@[#[trigger] p.classes@[v] as int],
        decreases 256 - u,
    {
        let c = p.classes[u];
        if !seen[c as usize] {
            let want = if super::has(&blk.run, c) {
                next
            } else {
                step
            };
            match walk0_s_exec(is, h + 4, c, is.len(), step) {
                Some(t) => if t != want {
                    return None;
                },
                None => return None,
            }
            seen.set(c as usize, true);
        }
        u += 1;
    }
    assert forall|v: int| 0 <= v < 256 implies #[trigger] walk0_s(is@, h + 4, p.classes@[v] as int, is@.len() as nat, step as int)
        == Some(if blk.run@.contains(p.classes@[v]) {
            next as int
        } else {
            step as int
        }) by {
        assert(seen@[p.classes@[v] as int]);
    }
    Some((next, step))
}

/// The ghost shape of a scan with constants `lo`, `w`.
pub(crate) open spec fn vshape(lo: Seq<u8>, w: Seq<u8>, exit: bool) -> VShape {
    VShape { nr: lo.len() as int, exit, lo: lo.map_values(|b: u8| b as int), w: w.map_values(|b: u8| b as int) }
}

/// [`pre_insns`], built (the same for either test).
pub(crate) fn pre_exec(lo: &Vec<u8>, w: &Vec<u8>) -> (r: Ops)
    requires
        1 <= lo@.len() <= 4,
        w@.len() == lo@.len(),
    ensures
        forall|e: bool| r@ == #[trigger] pre_insns(vshape(lo@, w@, e)),
        r.body(),
{
    let ghost sh = vshape(lo@, w@, false);
    let nr = lo.len();
    let mut v: Ops = Ops::new();
    let mut k: usize = 0;
    while k < nr
        invariant
            nr == lo@.len() == w@.len() == sh.nr,
            1 <= nr <= 4,
            k <= nr,
            v.body(),
            sh == vshape(lo@, w@, false),
            v@.len() == 2 * k,
            forall|i: int| 0 <= i < 2 * k ==> #[trigger] v@[i] == pre_insns(sh)[i],
        decreases nr - k,
    {
        assert(lo@[k as int] as int == kval(sh, 2 * k as int)) by {
            assert((2 * k as int) % 2 == 0 && (2 * k as int) / 2 == k);
        }
        assert(w@[k as int] as int == kval(sh, 2 * k as int + 1)) by {
            assert((2 * k as int + 1) % 2 == 1 && (2 * k as int + 1) / 2 == k);
        }
        v.push(Op::VConst { d: (16 + 2 * k) as u32, imm: 16 + lo[k] as u32 });
        v.push(Op::VConst { d: (17 + 2 * k) as u32, imm: 16 + w[k] as u32 });
        k += 1;
    }
    assert forall|e: bool| v@ == #[trigger] pre_insns(vshape(lo@, w@, e)) by {
        assert(v@ =~= pre_insns(vshape(lo@, w@, e)));
    }
    v
}

/// [`mask_insns`] for the first `nr` ranges, built.
fn mask_exec(exit: bool, nr: usize) -> (r: Ops)
    requires
        1 <= nr <= 4,
    ensures
        forall|s: VShape| s.exit == exit ==> r@ == #[trigger] mask_insns(s, nr as int),
        r.body(),
{
    let ghost sh = VShape { nr: nr as int, exit, lo: seq![], w: seq![] };
    let mut v: Ops = Ops::new();
    let mut k: usize = 0;
    while k < nr
        invariant
            1 <= nr <= 4,
            k <= nr,
            v.body(),
            sh.exit == exit,
            v@ == mask_insns(sh, k as int),
        decreases nr - k,
    {
        let ghost v0 = v@;
        v.push_v(Op::VRange { k: k as u32, exit });
        assert(a64s(Op::VRange { k: k as u32, exit }) =~= range_insns(sh, k as int));
        assert(v@ =~= v0 + range_insns(sh, k as int));
        k += 1;
    }
    assert forall|s: VShape| s.exit == exit implies v@ == #[trigger] mask_insns(s, nr as int) by {
        super::vsim::lemma_mask_exit(s, sh, nr as int);
    }
    v
}

/// [`loop_insns`], built.
pub(crate) fn loop_exec(exit: bool, nr: usize, top: usize, h: usize) -> (r: Ops)
    requires
        1 <= nr <= 4,
        top + 3 + 3 * nr + 5 < 0x8000,
        h < 0x8000,
    ensures
        forall|s: VShape| s.exit == exit && s.nr == nr ==> r@ == #[trigger] loop_insns(s, top as int, h as int),
        r.body(),
{
    let q = top + 3 + 3 * nr;
    let mut v = ops![Op::UnitsLeft, Op::CmpLeft16, Op::Br { cond: Cond::Lo, imm: rel19_exec(top + 2, h) }, Op::VLoad];
    assert(v@ =~= head4(top as int, h as int));
    let m = mask_exec(exit, nr);
    push_all(&mut v, m);
    let ghost vm = v@;
    let mut t = Ops::with_capacity(8);
    t.push_v(Op::VMaskNarrow);
    t.push(Op::BrX { r: 10, nz: true, imm: rel19_exec(q + 2, q + 5) });
    t.push(Op::AddPos16);
    t.push(Op::Jump { imm: rel26_exec(q + 4, top) });
    t.push_v(Op::VFirst);
    push_all(&mut v, t);
    assert forall|s: VShape| s.exit == exit && s.nr == nr implies v@ == #[trigger] loop_insns(s, top as int, h as int) by {
        assert(t@ =~= tail_insns(s, top as int));
        assert(vm =~= head4(top as int, h as int) + mask_insns(s, nr as int));
        assert(v@ =~= loop_insns(s, top as int, h as int));
    }
    v
}

/// [`mask_to`] over all `lo@.len()` ranges, for unit `u`, computed.
pub(crate) fn vmask_exec(lo: &Vec<u8>, w: &Vec<u8>, exit: bool, u: u8) -> (r: bool)
    requires
        1 <= lo@.len() <= 4,
        w@.len() == lo@.len(),
    ensures
        r == mask_to(vshape(lo@, w@, exit), lo@.len() as int, u as int),
{
    let ghost sh = vshape(lo@, w@, exit);
    let nr = lo.len();
    let mut acc = false;
    let mut k: usize = 0;
    while k < nr
        invariant
            nr == lo@.len() == w@.len() == sh.nr,
            1 <= nr <= 4,
            k <= nr,
            sh == vshape(lo@, w@, exit),
            k > 0 ==> acc == mask_to(sh, k as int, u as int),
        decreases nr - k,
    {
        let d = (u as u32 + 256 - lo[k] as u32) % 256;
        assert(d as int == (u as int - sh.lo[k as int]) % 256) by {
            assert(sh.lo[k as int] == lo@[k as int] as int);
            if u as int >= lo@[k as int] as int {
                assert((u as int + 256 - lo@[k as int] as int) % 256 == u as int - lo@[k as int] as int);
                assert((u as int - lo@[k as int] as int) % 256 == u as int - lo@[k as int] as int);
            } else {
                assert((u as int - lo@[k as int] as int) % 256 == u as int + 256 - lo@[k as int] as int);
            }
        }
        let hk = if exit {
            w[k] as u32 >= d
        } else {
            d > w[k] as u32
        };
        assert(sh.w[k as int] == w@[k as int] as int);
        assert(hk == hit(sh, k as int, u as int));
        acc = if k == 0 {
            hk
        } else if exit {
            acc || hk
        } else {
            acc && hk
        };
        k += 1;
    }
    acc
}

/// Block `blk`'s vector scan at `h0`, read from the code: where its
/// unit-at-a-time loop starts ([`vec_ok`]).
fn vec_labels(is: &Vec<Insn>, p: &Program, blk: &Block, h0: usize) -> (r: Option<usize>)
    requires
        is@.len() <= 0x7C00,
        h0 < is@.len(),
        p.classes@.len() == 256,
    ensures
        r matches Some(h) ==> h < is@.len() && vec_ok(is@, *p, *blk, h0 as int, h as int),
{
    if blk.run.len() == 0 {
        return None;
    }
    let n = is.len();
    let mut lo: Vec<u8> = Vec::new();
    let mut w: Vec<u8> = Vec::new();
    let mut k: usize = 0;
    while k < 4 && h0 + 2 * k + 1 < n
        invariant
            k <= 4,
            lo@.len() == k,
            w@.len() == k,
            n == is@.len() <= 0x7C00,
            h0 < n,
        decreases 4 - k,
    {
        let (a, b) = match (is[h0 + 2 * k], is[h0 + 2 * k + 1]) {
            (Insn::LdrQTable { d: d0, imm: i0 }, Insn::LdrQTable { d: d1, imm: i1 }) => {
                if d0 as usize != 16 + 2 * k || d1 as usize != 17 + 2 * k || i0 < 16 || i0 > 271 || i1 < 16 || i1 > 271 {
                    break;
                }
                ((i0 - 16) as u8, (i1 - 16) as u8)
            },
            _ => break,
        };
        lo.push(a);
        w.push(b);
        k += 1;
    }
    let nr = k;
    if nr == 0 {
        return None;
    }
    let top = h0 + 2 * nr;
    let h = h0 + 5 * nr + 11;
    if h >= n {
        return None;
    }
    let exit = match is[top + 5] {
        Insn::VCmhs { .. } => true,
        Insn::VCmhi { .. } => false,
        _ => return None,
    };
    let ghost sh = vshape(lo@, w@, exit);
    let pre = pre_exec(&lo, &w);
    if !at_ops_exec(is, h0, &pre) {
        return None;
    }
    let lp = loop_exec(exit, nr, top, h);
    if !at_ops_exec(is, top, &lp) {
        return None;
    }
    let mut u: usize = 0;
    while u < 256
        invariant
            u <= 256,
            1 <= lo@.len() <= 4,
            w@.len() == lo@.len(),
            p.classes@.len() == 256,
            sh == vshape(lo@, w@, exit),
            forall|v: int| 0 <= v < u ==> mask_to(sh, sh.nr, v) == !blk.run@.contains(#[trigger] p.classes@[v]),
        decreases 256 - u,
    {
        if vmask_exec(&lo, &w, exit, u as u8) != !super::has(&blk.run, p.classes[u]) {
            return None;
        }
        u += 1;
    }
    assert(shape_wf(sh));
    assert(vec_code(is@, *p, *blk, h0 as int, h as int, sh));
    Some(h)
}

/// Block `blk`'s gate at its head `h0`, if it has one: where a run class's
/// dispatch from `h0 + 4` goes, `g`, holds `add x2, x2, #1` and a vector
/// scan follows it, whose loop is at `h`. `Some((g, h))`; the rest of
/// [`gate_code`] is [`gate_check`]'s.
fn gate_labels(is: &Vec<Insn>, p: &Program, blk: &Block, h0: usize) -> (r: Option<(usize, usize)>)
    requires
        is@.len() <= 0x7C00,
        forall|q: int| 0 <= q < is@.len() ==> super::check::wf(#[trigger] is@[q]),
        h0 < is@.len(),
        p.classes@.len() == 256,
    ensures
        r matches Some((g, h)) ==> g < is@.len() && h < is@.len() && is@[g as int] == Insn::AddX2 && vec_ok(
            is@,
            *p,
            *blk,
            g + 1,
            h as int,
        ),
{
    if blk.run.len() == 0 || !insn_eq(is[h0], Insn::CmpX2X1) {
        return None;
    }
    let mut u: usize = 0;
    while u < 256
        invariant
            u <= 256,
            is@.len() <= 0x7C00,
            h0 < is@.len(),
            p.classes@.len() == 256,
            forall|q: int| 0 <= q < is@.len() ==> super::check::wf(#[trigger] is@[q]),
        decreases 256 - u,
    {
        let c = p.classes[u];
        if super::has(&blk.run, c) {
            let g = match walk0_exec(is, h0 + 4, c, is.len()) {
                Some(g) => g,
                None => return None,
            };
            if g + 1 >= is.len() || !insn_eq(is[g], Insn::AddX2) {
                return None;
            }
            return match is[g + 1] {
                Insn::LdrQTable { .. } => match vec_labels(is, p, blk, g + 1) {
                    Some(h) => Some((g, h)),
                    None => None,
                },
                _ => None,
            };
        }
        u += 1;
    }
    None
}

/// The rest of [`gate_code`] at `h0`, with the gate's `g` and `h` from
/// [`gate_labels`] and the block's `end` and `step`: the head, and the
/// dispatch that sends each run class to `g` and every other to `step`.
#[allow(clippy::too_many_arguments)]
fn gate_check(is: &Vec<Insn>, p: &Program, blk: &Block, h0: usize, g: usize, Ghost(h): Ghost<int>, end: usize, step: usize) -> (r: bool)
    requires
        is@.len() <= 0x7C00,
        forall|q: int| 0 <= q < is@.len() ==> super::check::wf(#[trigger] is@[q]),
        h0 < is@.len(),
        end < is@.len(),
        p.classes@.len() == 256,
        g < is@.len() && is@[g as int] == Insn::AddX2 && vec_ok(is@, *p, *blk, g + 1, h),
    ensures
        r ==> gate_ok(is@, *p, *blk, h0 as int, h, end as int, step as int),
{
    if blk.run.len() == 0 || !at_ops_exec(is, h0, &head_exec(h0, end)) {
        return false;
    }
    let mut u: usize = 0;
    while u < 256
        invariant
            u <= 256,
            is@.len() <= 0x7C00,
            h0 < is@.len(),
            p.classes@.len() == 256,
            forall|q: int| 0 <= q < is@.len() ==> super::check::wf(#[trigger] is@[q]),
            forall|v: int|
                0 <= v < u ==> #[trigger] walk0_s(is@, h0 + 4, p.classes@[v] as int, is@.len() as nat, step as int) == Some(
                    if blk.run@.contains(p.classes@[v]) {
                        g as int
                    } else {
                        step as int
                    },
                ),
        decreases 256 - u,
    {
        let c = p.classes[u];
        let want = if super::has(&blk.run, c) {
            g
        } else {
            step
        };
        match walk0_s_exec(is, h0 + 4, c, is.len(), step) {
            Some(t) => if t != want {
                return false;
            },
            None => return false,
        }
        u += 1;
    }
    assert(gate_code(is@, *p, *blk, h0 as int, g as int, h, end as int, step as int));
    true
}

/// The heads as the spec reads them.
pub(crate) open spec fn hs(heads: Seq<u32>) -> Seq<int> {
    heads.map_values(|h: u32| h as int)
}

/// Block `blk` stops at once: no run, record or end record, and every
/// edge `Stop`.
pub(crate) fn stops(blk: &Block) -> (r: bool)
    ensures
        r ==> blk.run@.len() == 0 && blk.record is None && blk.end is None && blk.default is Stop && forall|j: int|
            0 <= j < blk.arms@.len() ==> (#[trigger] blk.arms@[j]).1 is Stop,
{
    if blk.run.len() != 0 || blk.record.is_some() || blk.end.is_some() || !matches!(blk.default, Edge::Stop) {
        return false;
    }
    let mut j = 0;
    while j < blk.arms.len()
        invariant
            j <= blk.arms@.len(),
            forall|i: int| 0 <= i < j ==> (#[trigger] blk.arms@[i]).1 is Stop,
        decreases blk.arms@.len() - j,
    {
        if !matches!(blk.arms[j].1, Edge::Stop) {
            return false;
        }
        j += 1;
    }
    true
}

/// [`head_of`], computed.
pub(crate) fn head_of_exec(e: Edge, heads: &[u32], ret: usize) -> (r: usize)
    ensures
        r as int == head_of(e, hs(heads@), ret as int),
{
    match e {
        Edge::Go { to, .. } => if (to as usize) < heads.len() {
            heads[to as usize] as usize
        } else {
            ret
        },
        Edge::Stop => ret,
    }
}

/// [`stops_at_once`], computed.
pub(crate) fn stops_at_once_exec(e: Edge, rec: Option<Record>) -> (r: bool)
    ensures
        r == stops_at_once(e, rec),
{
    match e {
        Edge::Stop => true,
        Edge::Go { wins, .. } => wins && match rec {
            Some(r) => r.looks == 0,
            None => false,
        },
    }
}

/// Block `b`'s code at its head: the labels of a block that runs, steps
/// and ends as its templates say ([`block_ok`]), or one that stops at once
/// ([`stop_block`]).
#[verifier::spinoff_prover]
fn block_labels(is: &Vec<Insn>, p: &Program, heads: &[u32], b: usize, ret: usize) -> (r: Option<(usize, usize, usize)>)
    requires
        ret < is@.len(),
        is@.len() <= 0x7C00,
        is@.len() >= 4,
        forall|q: int| 0 <= q < is@.len() ==> super::check::wf(#[trigger] is@[q]),
        p.wf(),
        b < p.blocks@.len(),
        b < heads@.len(),
        (heads@[b as int] as int) < is@.len(),
    ensures
        r matches Some((end, next, step)) ==> end < is@.len() && step < is@.len() && (block_ok(
            is@,
            *p,
            b as int,
            hs(heads@),
            ret as int,
            end as int,
            next as int,
            step as int,
        ) || stop_block(is@, *p, b as int, hs(heads@), ret as int)),
{
    let blk = &p.blocks[b];
    let h0 = heads[b] as usize;
    if stops(blk) {
        let one = vec![Insn::B { imm: rel26_exec(h0, ret) }];
        if at_code_exec(is, h0, &one) {
            assert(one@ =~= seq![Insn::B { imm: rel26(h0 as int, ret as int) }]);
            return Some((0, 0, 0));
        }
    }
    // A vector scan before the unit-at-a-time loop, when the block has
    // one, behind its gate or not.
    let gate = gate_labels(is, p, blk, h0);
    let h = match gate {
        Some((_, h)) => h,
        None => match is[h0] {
            Insn::LdrQTable { .. } => match vec_labels(is, p, blk, h0) {
                Some(h) => h,
                None => return None,
            },
            _ => h0,
        },
    };
    if h + 1 >= is.len() {
        return None;
    }
    let end = match is[h + 1] {
        Insn::BCond { imm, .. } => match branch_to(h + 1, imm, 19, is.len()) {
            Some(t) => t,
            None => return None,
        },
        _ => return None,
    };
    let (next, step) = match run_labels(is, p, blk, h, end) {
        Some(l) => l,
        None => return None,
    };
    if let Some((g, _)) = gate {
        if !gate_check(is, p, blk, h0, g, Ghost(h as int), end, step) {
            return None;
        }
    }
    proof {
        if blk.run@.len() > 0 {
            super::sim::lemma_rel26(next + 1, h as int);
            assert(is@[next + 1] == next_insns(next as int, h as int)[1]);
        }
        assert(super::vsim::scalar_head(is@, *blk, h0 as int, next as int) == h);
    }
    let n = p.slots;
    let nl = p.newline;
    let rp = recpart_exec(blk.record, n, nl, step);
    if !at_ops_exec(is, step, &rp) {
        return None;
    }
    let a = step + rp.len();
    if a >= is.len() {
        return None;
    }
    let ep = endpart_exec(blk.end, n, nl, end, ret);
    if !at_ops_exec(is, end, &ep) {
        return None;
    }
    // Each class's edge is checked once, at its first unit: the edge code
    // depends on the class alone.
    let mut seen = unseen();
    let mut u: usize = 0;
    while u < 256
        invariant
            u <= 256,
            is@.len() <= 0x7C00,
            forall|q: int| 0 <= q < is@.len() ==> super::check::wf(#[trigger] is@[q]),
            a < is@.len(),
            *blk == p.blocks@[b as int],
            ret < is@.len(),
            seen@.len() == 256,
            forall|c: u8|
                #[trigger] seen@[c as int] && !blk.run@.contains(c) ==> edge_ok(is@, *p, *blk, c, a as int, hs(heads@), ret as int),
            forall|v: int| 0 <= v < u ==> seen@[#[trigger] p.classes@[v] as int],
        decreases 256 - u,
    {
        let c = p.classes[u];
        if !seen[c as usize] {
            if !(super::has(&blk.run, c)) {
                if !edge_check(is, p, blk, c, a, heads, ret) {
                    return None;
                }
            }
            seen.set(c as usize, true);
        }
        u += 1;
    }
    assert forall|v: int| 0 <= v < 256 && !blk.run@.contains(#[trigger] p.classes@[v]) implies edge_ok(
        is@,
        *p,
        *blk,
        p.classes@[v],
        a as int,
        hs(heads@),
        ret as int,
    ) by {
        assert(seen@[p.classes@[v] as int]);
    }
    Some((end, next, step))
}

/// Class `c`'s edge code from the dispatch at `a` ([`edge_ok`]).
fn edge_check(is: &Vec<Insn>, p: &Program, blk: &Block, c: u8, a: usize, heads: &[u32], ret: usize) -> (r: bool)
    requires
        ret < is@.len(),
        is@.len() <= 0x7C00,
        forall|q: int| 0 <= q < is@.len() ==> super::check::wf(#[trigger] is@[q]),
    ensures
        r ==> edge_ok(is@, *p, *blk, c, a as int, hs(heads@), ret as int),
{
    let e = blk.edge(c);
    let w = match walk0_exec(is, a, c, is.len()) {
        Some(w) => w,
        None => return false,
    };
    let hd = head_of_exec(e, heads, ret);
    if hd >= is.len() {
        return false;
    }
    if stops_at_once_exec(e, blk.record) {
        return w == ret;
    }
    let t = edge_exec(e, blk.record, p.newline, p.width() as u32, w, ret, hd);
    at_ops_exec(is, w, &t)
}

/// JS3's check: `is`, the encoder's code for `p` decoded
/// ([`decode_words`]), with each block's first word `heads` (`u32::MAX`
/// for a block it did not emit), meets [`native_code`], so that
/// [`super::sim::lemma_native`] gives its answer: `ir_search`'s. `false`
/// for code the check cannot place.
pub(crate) fn validate(is: &Vec<Insn>, p: &Program, heads: &[u32]) -> (r: bool)
    requires
        p.wf(),
        forall|q: int| 0 <= q < is@.len() ==> wf(#[trigger] is@[q]),
    ensures
        r ==> exists|lay: Seq<(int, int, int)>|
            #![trigger native_code(is@, *p, hs(heads@), lay)]
            native_code(is@, *p, hs(heads@), lay),
{
    let n = is.len();
    if n < 4 || n > 0x7C00 || heads.len() != p.blocks.len() {
        return false;
    }
    let start = p.start as usize;
    let hst = heads[start] as usize;
    if hst >= n || !insn_eq(is[0], Insn::Bti) || !insn_eq(is[1], Insn::B { imm: rel26_exec(1, hst) }) {
        return false;
    }
    let rt = vec![Insn::MovX0X6, Insn::Ret];
    assert(rt@ =~= ret_insns());
    if !at_code_exec(is, 2, &rt) {
        return false;
    }
    let mut lay: Vec<(usize, usize, usize)> = Vec::new();
    let mut b = 0;
    while b < p.blocks.len()
        invariant
            n == is@.len(),
            4 <= n <= 0x7C00,
            p.wf(),
            heads@.len() == p.blocks@.len(),
            b <= p.blocks@.len(),
            lay@.len() == b,
            at_code(is@, 2, ret_insns()),
            forall|q: int| 0 <= q < n ==> wf(#[trigger] is@[q]),
            forall|j: int|
                0 <= j < b && 0 <= hs(heads@)[j] < is@.len() ==> #[trigger] code_pre(
                    is@,
                    *p,
                    hs(heads@),
                    2,
                    j,
                    lay@[j].0 as int,
                    lay@[j].1 as int,
                    lay@[j].2 as int,
                ),
        decreases p.blocks@.len() - b,
    {
        if (heads[b] as usize) < n {
            match block_labels(is, p, heads, b, 2) {
                Some(l) => lay.push(l),
                None => return false,
            }
        } else {
            lay.push((0, 0, 0));
        }
        b += 1;
    }
    let ghost li = lay@.map_values(|l: (usize, usize, usize)| (l.0 as int, l.1 as int, l.2 as int));
    assert(native_code(is@, *p, hs(heads@), li));
    true
}


/// [`reset_insns`], computed.
pub(crate) fn reset_insns_exec(resets: u32) -> (r: Ops)
    ensures
        r@ == reset_insns(resets, 0),
        r.body(),
{
    let mut v: Ops = Ops::new();
    let mut j: u32 = 0;
    while j < 32
        invariant
            j <= 32,
            v@ + reset_insns(resets, j as int) == reset_insns(resets, 0),
            v.body(),
        decreases 32 - j,
    {
        let ghost v0 = v@;
        if bit_exec(resets, j) {
            v.push(Op::StorePath { t: 6, k: j });
            proof {
                assert(reset_insns(resets, j as int) == seq![Insn::StrPath { t: 6, k: j }] + reset_insns(resets, j as int + 1));
                assert(v@ =~= v0 + seq![Insn::StrPath { t: 6, k: j }]);
                assert(v@ + reset_insns(resets, j as int + 1) =~= v0 + reset_insns(resets, j as int));
            }
        } else {
            assert(reset_insns(resets, j as int) == reset_insns(resets, j as int + 1));
        }
        j += 1;
    }
    assert(reset_insns(resets, 32) == Seq::<Insn>::empty());
    assert(v@ =~= v@ + reset_insns(resets, 32));
    v
}

/// [`tryend_insns`], computed.
pub(crate) fn tryend_exec(resets: u32, r: usize) -> (v: Ops)
    requires
        2 <= r < 0x7C00,
    ensures
        v@ == tryend_insns(resets, r as int),
        v.body(),
{
    let mut v = ops![Op::CmpEndNone];
    let rs = reset_insns_exec(resets);
    let l = rs.len();
    proof {
        lemma_reset_len(resets, 0);
    }
    let q = r + 2 + l;
    let hit = q + 7;
    v.push(Op::Br { cond: Cond::Ne, imm: rel19_exec(r + 1, hit) });
    push_all(&mut v, rs);
    push_all(
        &mut v,
        ops![
            Op::DecTries,
            Op::BackToTry,
            Op::CmpPosLen,
            Op::Br { cond: Cond::Hs, imm: rel19_exec(q + 3, hit + 3) },
            Op::IncPos,
            Op::BrW { r: 13, nz: false, imm: rel19_exec(q + 5, hit + 6) },
            Op::Jump { imm: rel26_exec(q + 6, 2) },
        ],
    );
    proof {
        let t = seq![
            Insn::SubW13,
            Insn::MovX2X12,
            Insn::CmpX2X1,
            Insn::BCond { cond: Cond::Hs, imm: rel19(q + 3, hit + 3) },
            Insn::AddX2,
            Insn::CbW { r: 13, nz: false, imm: rel19(q + 5, hit + 6) },
            Insn::B { imm: rel26(q + 6, 2) },
        ];
        assert(v@ =~= seq![Insn::CmnX6, Insn::BCond { cond: Cond::Ne, imm: rel19(r + 1, hit as int) }] + reset_insns(resets, 0) + t);
    }
    v
}

/// JS3's check for a find program (JF1): `ws`, `emit::encode_find`'s code
/// for `p` with each block's first word `heads`, its try's end at `ret`
/// and its try at `tried`, decodes to code that meets
/// [`native_find_code`] for `p`'s skips ([`super::find_of`]) and
/// `tries`, which `fsim::lemma_native_find` turns into `ir_find`'s answer.
/// `false` for code the check cannot place.
// `next` and `skip` are read by the proof, which a plain build erases.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables, unused_assignments))]
pub(crate) fn validate_find(is: &Vec<Insn>, p: &Program, heads: &[u32], ret: usize, tried: usize, tries: u32) -> (r: bool)
    requires
        p.wf(),
        forall|q: int| 0 <= q < is@.len() ==> wf(#[trigger] is@[q]),
    ensures
        r ==> exists|f: Find, lay: Seq<(int, int, int)>, fl: FindLay|
            #![trigger native_find_code(is@, *p, f, tries, hs(heads@), lay, fl)]
            native_find_code(is@, *p, f, tries, hs(heads@), lay, fl) && fl.r == ret as int && fl.tried == tried as int,
{
    let n = is.len();
    if n < 4 || n > 0x7C00 || heads.len() != p.blocks.len() || ret < 2 || ret >= n || tried >= n || tries == 0
        || tries > 15 {
        return false;
    }
    let f = super::find_of(p);
    let hst = heads[p.start as usize] as usize;
    if hst >= n || !insn_eq(is[0], Insn::Bti) || !insn_eq(is[1], Insn::MovzW13 { imm: tries }) {
        return false;
    }
    // The scan: a vector scan when it has one, then the run at `h`.
    let h = match is[2] {
        Insn::LdrQTable { .. } => match vec_labels(is, p, &f.scan, 2) {
            Some(h) => h,
            None => return false,
        },
        _ => 2,
    };
    if h + 1 >= n {
        return false;
    }
    let end = match is[h + 1] {
        Insn::BCond { imm, .. } => match branch_to(h + 1, imm, 19, n) {
            Some(t) => t,
            None => return false,
        },
        _ => return false,
    };
    let (next, step) = match run_labels(is, p, &f.scan, h, end) {
        Some(l) => l,
        None => return false,
    };
    // The start-of-line gate, and where it skips to.
    let mut skip: usize = 0;
    if f.line {
        if step + 5 >= n {
            return false;
        }
        skip = match is[step + 4] {
            Insn::BCond { imm, .. } => match branch_to(step + 4, imm, 19, n) {
                Some(t) => t,
                None => return false,
            },
            _ => return false,
        };
        let sl = sline_part(true, step, p.newline, skip);
        if !at_ops_exec(is, step, &sl) || tried != step + 5 {
            return false;
        }
        if skip + 6 >= n {
            return false;
        }
        let sk = vec![
            Insn::CmpX2X1,
            Insn::BCond { cond: Cond::Hs, imm: rel19_exec(skip + 1, end) },
            Insn::LdrbSubject { t: 10, m: 2 },
            Insn::AddX2,
            Insn::CmpImm { n: 10, imm: p.newline as u32 },
            Insn::BCond { cond: Cond::Ne, imm: rel19_exec(skip + 5, skip) },
            Insn::B { imm: rel26_exec(skip + 6, 2) },
        ];
        if !at_code_exec(is, skip, &sk) {
            return false;
        }
        assert(sk@ =~= skip_insns(skip as int, p.newline, end as int));
    } else if tried != step {
        return false;
    }
    let tr = vec![Insn::MovX12X2, Insn::B { imm: rel26_exec(tried + 1, hst) }];
    if tried + 1 >= n || !at_code_exec(is, tried, &tr) {
        return false;
    }
    assert(tr@ =~= try_insns(tried as int, hst as int));
    // The try's end and the returns after it.
    let te = tryend_exec(f.resets, ret);
    if !at_ops_exec(is, ret, &te) {
        return false;
    }
    let hit = ret + te.len();
    let ex = vec![
        Insn::StrPath { t: 12, k: 0 },
        Insn::MovX0X6,
        Insn::Ret,
        Insn::StrPath { t: 6, k: 0 },
        Insn::MovX0X6,
        Insn::Ret,
        Insn::MovX12X2,
        Insn::StrPath { t: 12, k: 0 },
        Insn::MovX0X6,
        Insn::Ret,
    ];
    if !at_code_exec(is, hit, &ex) {
        return false;
    }
    assert(ex@ =~= exits_insns());
    if f.at_end {
        let te2 = vec![Insn::MovX12X2, Insn::B { imm: rel26_exec(end + 1, hst) }];
        if end + 1 >= n || !at_code_exec(is, end, &te2) {
            return false;
        }
        assert(te2@ =~= try_insns(end as int, hst as int));
    } else {
        let bm = vec![Insn::B { imm: rel26_exec(end, hit + 3) }];
        if !at_code_exec(is, end, &bm) {
            return false;
        }
        assert(bm@ =~= seq![Insn::B { imm: rel26(end as int, hit + 3) }]);
    }
    // Every path store sets a slot the try's end sets back.
    let mut pc = 0;
    while pc < n
        invariant
            n == is@.len(),
            pc <= n,
            forall|q: int| 0 <= q < n ==> wf(#[trigger] is@[q]),
            forall|q: int| 0 <= q < pc ==> resets_cover(f.resets, #[trigger] is@[q]),
        decreases n - pc,
    {
        match is[pc] {
            Insn::StrX2 { b, k } => {
                if b == 4 && !bit_exec(f.resets, k) {
                    return false;
                }
            },
            Insn::StrPath { k, .. } => {
                if !bit_exec(f.resets, k) {
                    return false;
                }
            },
            _ => {},
        }
        pc += 1;
    }
    // The blocks, each with the try's end as its return.
    let mut lay: Vec<(usize, usize, usize)> = Vec::new();
    let mut b = 0;
    while b < p.blocks.len()
        invariant
            n == is@.len(),
            4 <= n <= 0x7C00,
            p.wf(),
            ret < n,
            heads@.len() == p.blocks@.len(),
            b <= p.blocks@.len(),
            lay@.len() == b,
            forall|q: int| 0 <= q < n ==> wf(#[trigger] is@[q]),
            forall|j: int|
                0 <= j < b && 0 <= hs(heads@)[j] < is@.len() ==> #[trigger] code_pre(
                    is@,
                    *p,
                    hs(heads@),
                    ret as int,
                    j,
                    lay@[j].0 as int,
                    lay@[j].1 as int,
                    lay@[j].2 as int,
                ),
        decreases p.blocks@.len() - b,
    {
        if (heads[b] as usize) < n {
            match block_labels(is, p, heads, b, ret) {
                Some(l) => lay.push(l),
                None => return false,
            }
        } else {
            lay.push((0, 0, 0));
        }
        b += 1;
    }
    let ghost li = lay@.map_values(|l: (usize, usize, usize)| (l.0 as int, l.1 as int, l.2 as int));
    let ghost fl = FindLay {
        r: ret as int,
        h: h as int,
        end: end as int,
        next: next as int,
        step: step as int,
        tried: tried as int,
        skip: skip as int,
    };
    proof {
        super::lemma_resets_fit(*p);
    }
    assert(native_find_code(is@, *p, f, tries, hs(heads@), li, fl));
    true
}

/// [`super::edge_wf`], computed.
fn edge_wf_exec(e: Edge, n: usize) -> (r: bool)
    ensures
        r == super::edge_wf(e, n as int),
{
    match e {
        Edge::Go { to, .. } => (to as usize) < n,
        Edge::Stop => true,
    }
}

/// [`Program::wf`], computed.
fn prog_wf(p: &Program) -> (r: bool)
    ensures
        r == p.wf(),
{
    if p.slots as usize > super::WIDE || p.start as usize >= p.blocks.len() {
        return false;
    }
    let n = p.blocks.len();
    let mut b = 0;
    while b < n
        invariant
            n == p.blocks@.len(),
            b <= n,
            forall|i: int| 0 <= i < b ==> super::block_wf(#[trigger] p.blocks@[i], n as int),
        decreases n - b,
    {
        let blk = &p.blocks[b];
        if !edge_wf_exec(blk.default, n) {
            assert(!super::block_wf(*blk, n as int));
            return false;
        }
        let mut j = 0;
        while j < blk.arms.len()
            invariant
                j <= blk.arms@.len(),
                *blk == p.blocks@[b as int],
                b < n,
                n == p.blocks@.len(),
                forall|i: int| 0 <= i < j ==> super::edge_wf(#[trigger] blk.arms@[i].1, n as int),
            decreases blk.arms@.len() - j,
        {
            if !edge_wf_exec(blk.arms[j].1, n) {
                assert(!super::block_wf(*blk, n as int));
                return false;
            }
            j += 1;
        }
        b += 1;
    }
    true
}

/// The native code check before code is mapped (JS1, JS2, JS3): the code
/// `code` (little-endian words) for program `prog`, with each block's
/// first word `heads`, decodes once, and the one decoding has the
/// checker's certificate ([`super::check::check_decoded`]: every run is
/// memory safe, keeps the ABI and returns within linear steps) and meets
/// [`native_code`] ([`validate`]: it answers as `ir_search`,
/// [`super::sim::lemma_native`], vector scans included).
pub fn check_program(code: &[u8], prog: &Program, heads: &[u32]) -> (r: bool)
    ensures
        r ==> code@.len() % 4 == 0 && (exists|is: Seq<Insn>, fs: Seq<super::check::Facts>|
            super::check::cert(super::check::le_words(code@), is, fs, prog.width_spec())) && program_code(code@, *prog, heads@),
{
    if !code.len().is_multiple_of(4) || code.len() > 0x2_0000 {
        return false;
    }
    let n = code.len() / 4;
    let mut ws: Vec<u32> = Vec::with_capacity(n);
    let mut i = 0;
    while i < n
        invariant
            n == code@.len() / 4,
            code@.len() % 4 == 0,
            code@.len() <= 0x2_0000,
            i <= n,
            ws@.len() == i,
            forall|q: int| 0 <= q < i ==> #[trigger] ws@[q] == super::check::le_word(code@, q),
        decreases n - i,
    {
        let w = (code[4 * i] as u32) | ((code[4 * i + 1] as u32) << 8) | ((code[4 * i + 2] as u32) << 16) | ((code[4 * i
            + 3] as u32) << 24);
        ws.push(w);
        i += 1;
    }
    assert(ws@ =~= super::check::le_words(code@));
    let is = match decode_words(&ws) {
        Some(is) => is,
        None => return false,
    };
    if !super::check::check_decoded(&ws, &is, prog.width() as u32) {
        return false;
    }
    if !prog_wf(prog) {
        return false;
    }
    let r = validate(&is, prog, heads);
    proof {
        if r {
            let fs = choose|fs: Seq<super::check::Facts>| super::check::cert(ws@, is@, fs, prog.width_spec());
            let lay = choose|lay: Seq<(int, int, int)>| native_code(is@, *prog, hs(heads@), lay);
            assert(super::check::cert(super::check::le_words(code@), is@, fs, prog.width_spec()) && native_code(is@, *prog, hs(heads@), lay));
        }
    }
    r
}

/// `code`'s little-endian words decode to one sequence of instructions
/// that has the checker's certificate (JS1, JS2) and meets [`native_code`]
/// for `prog` with each block's first word `heads` (JS3): what
/// [`check_program`] accepts. Closed because `native_code` is the crate's.
pub closed spec fn program_code(code: Seq<u8>, prog: Program, heads: Seq<u32>) -> bool {
    exists|is: Seq<Insn>, fs: Seq<super::check::Facts>, lay: Seq<(int, int, int)>|
        #![trigger super::check::cert(super::check::le_words(code), is, fs, prog.width_spec()), native_code(is, prog, hs(heads), lay)]
        super::check::cert(super::check::le_words(code), is, fs, prog.width_spec()) && native_code(is, prog, hs(heads), lay)
}

/// Code with the checker's certificate whose instructions meet
/// [`native_code`] is [`program_code`]: what [`check_program`] accepts,
/// for code built to meet it (`emit::encode`).
pub(crate) proof fn lemma_program_code(
    code: Seq<u8>,
    prog: Program,
    heads: Seq<u32>,
    is: Seq<Insn>,
    fs: Seq<super::check::Facts>,
    lay: Seq<(int, int, int)>,
)
    requires
        super::check::cert(super::check::le_words(code), is, fs, prog.width_spec()),
        native_code(is, prog, hs(heads), lay),
    ensures
        program_code(code, prog, heads),
{
}

/// The native code check at `pcre2_jit_compile` for a find program (JF1;
/// JS1, JS2, JS3): `code` (little-endian words), `emit::encode_find`'s for
/// `prog` with each block's first word `heads`, its try's end at `ret` and
/// its try at `tried`, passes the checker (every run is memory safe, keeps
/// the ABI and returns within linear steps, the tries' bound included) and
/// [`validate_find`] (it answers as `ir_find`).
pub fn check_find_program(code: &[u8], prog: &Program, heads: &[u32], ret: usize, tried: usize) -> (r: bool)
    ensures
        r ==> code@.len() % 4 == 0 && (exists|is: Seq<Insn>, fs: Seq<super::check::Facts>|
            super::check::cert(super::check::le_words(code@), is, fs, prog.width_spec())) && find_program_code(code@, *prog, heads@, ret, tried),
{
    if !code.len().is_multiple_of(4) || code.len() > 0x2_0000 {
        return false;
    }
    let n = code.len() / 4;
    let mut ws: Vec<u32> = Vec::with_capacity(n);
    let mut i = 0;
    while i < n
        invariant
            n == code@.len() / 4,
            code@.len() % 4 == 0,
            code@.len() <= 0x2_0000,
            i <= n,
            ws@.len() == i,
            forall|q: int| 0 <= q < i ==> #[trigger] ws@[q] == super::check::le_word(code@, q),
        decreases n - i,
    {
        let w = (code[4 * i] as u32) | ((code[4 * i + 1] as u32) << 8) | ((code[4 * i + 2] as u32) << 16) | ((code[4 * i
            + 3] as u32) << 24);
        ws.push(w);
        i += 1;
    }
    assert(ws@ =~= super::check::le_words(code@));
    let is = match decode_words(&ws) {
        Some(is) => is,
        None => return false,
    };
    if !super::check::check_decoded(&ws, &is, prog.width() as u32) {
        return false;
    }
    if !prog_wf(prog) {
        return false;
    }
    let r = validate_find(&is, prog, heads, ret, tried, super::FIND_TRIES);
    proof {
        if r {
            let fs = choose|fs: Seq<super::check::Facts>| super::check::cert(ws@, is@, fs, prog.width_spec());
            let (f, lay, fl) = choose|f: Find, lay: Seq<(int, int, int)>, fl: FindLay|
                native_find_code(is@, *prog, f, super::FIND_TRIES, hs(heads@), lay, fl) && fl.r == ret as int && fl.tried == tried as int;
            assert(super::check::cert(super::check::le_words(code@), is@, fs, prog.width_spec()) && native_find_code(
                is@,
                *prog,
                f,
                super::FIND_TRIES,
                hs(heads@),
                lay,
                fl,
            ));
        }
    }
    r
}

/// Code with the checker's certificate that meets [`native_find_code`] is
/// [`find_program_code`]: what [`check_find_program`] accepts, proved
/// instead of checked ([`super::encode_find`]).
pub(crate) proof fn lemma_find_program_code(
    code: Seq<u8>,
    prog: Program,
    heads: Seq<u32>,
    ret: usize,
    tried: usize,
    is: Seq<Insn>,
    fs: Seq<super::check::Facts>,
    f: Find,
    lay: Seq<(int, int, int)>,
    fl: FindLay,
)
    requires
        super::check::cert(super::check::le_words(code), is, fs, prog.width_spec()),
        native_find_code(is, prog, f, super::FIND_TRIES, hs(heads), lay, fl),
        fl.r == ret,
        fl.tried == tried,
    ensures
        find_program_code(code, prog, heads, ret, tried),
{
}

/// `code`'s little-endian words decode to one sequence of instructions
/// that has the checker's certificate (JS1, JS2) and meets
/// [`native_find_code`] for `prog` (JS3 for the unanchored driver): what
/// [`check_find_program`] accepts.
pub closed spec fn find_program_code(code: Seq<u8>, prog: Program, heads: Seq<u32>, ret: usize, tried: usize) -> bool {
    exists|is: Seq<Insn>, fs: Seq<super::check::Facts>, f: Find, lay: Seq<(int, int, int)>, fl: FindLay|
        #![trigger super::check::cert(super::check::le_words(code), is, fs, prog.width_spec()), native_find_code(is, prog, f, super::FIND_TRIES, hs(heads), lay, fl)]
        super::check::cert(super::check::le_words(code), is, fs, prog.width_spec()) && native_find_code(
            is,
            prog,
            f,
            super::FIND_TRIES,
            hs(heads),
            lay,
            fl,
        ) && fl.r == ret && fl.tried == tried
}

/// The aarch64 placement of `os` has the checker's certificate (JS1, JS2)
/// at `prog`'s width: among what it bounds, every 16-byte load of the
/// subject (`ldr q0`, after a `x2 + 16 <= len` guard, `check::safe`) and
/// of the word table (`LdrQTable`, a row below 272), at the addresses
/// x86-64's `movdqu`s of the same operations read
/// (`op::x64::lemma_x64_vload_addr`).
pub(crate) open spec fn a64_certified(os: Seq<Op>, prog: Program) -> bool {
    exists|ws: Seq<u32>, fs: Seq<super::check::Facts>|
        #[trigger] super::check::cert(ws, super::op::a64_placed(os), fs, prog.width_spec())
}

/// The code premises `op::x64::lemma_x64_native` and
/// `lemma_x64_native_find` take of the operations `os`, beside their
/// aarch64 placement's: `op::x64::x64_code`, the flags rule, `nwf_code`,
/// x3 and x4 kept, and slots below `prog`'s width; with JS7 over the
/// x86-64 lowering (`templates::xlowered`) and the aarch64 placement's
/// certificate ([`a64_certified`]), which the C API's call of the bytes
/// relies on for the 16-byte loads' bounds (S-jit-3-x64).
pub(crate) open spec fn x64_ops(os: Seq<Op>, prog: Program) -> bool {
    &&& super::op::x64::x64_code(os)
    &&& super::op::nflags_ok(os)
    &&& super::op::nwf_code(os)
    &&& super::op::regs::bases_code(os)
    &&& super::op::regs::within_code(os, prog.width_spec() as int)
    &&& super::templates::xlowered(os, prog)
    &&& a64_certified(os, prog)
}

/// `code` is the x86-64 placement (`op::x64::xbytes`) of operations that
/// meet every code premise of `op::x64::lemma_x64_native` for `prog`
/// with each block's first word `heads` (JS3 on x86-64): called at
/// `op::x64::xentry`, the bytes answer as the program. Closed, as
/// [`program_code`] is.
pub closed spec fn x64_program_code(code: Seq<u8>, prog: Program, heads: Seq<u32>) -> bool {
    exists|os: Seq<Op>, lay: Seq<(int, int, int)>|
        #![trigger super::op::x64::xbytes(os), native_code(super::op::a64_placed(os), prog, hs(heads), lay)]
        x64_ops(os, prog) && native_code(super::op::a64_placed(os), prog, hs(heads), lay) && code
            == super::op::x64::xbytes(os)
}

/// The x86-64 placement of operations meeting `lemma_x64_native`'s code
/// premises is [`x64_program_code`] (`emit::encode_x64`'s bytes).
pub(crate) proof fn lemma_x64_program_code(
    code: Seq<u8>,
    prog: Program,
    heads: Seq<u32>,
    os: Seq<Op>,
    lay: Seq<(int, int, int)>,
)
    requires
        x64_ops(os, prog),
        native_code(super::op::a64_placed(os), prog, hs(heads), lay),
        code == super::op::x64::xbytes(os),
    ensures
        x64_program_code(code, prog, heads),
{
}

/// `code` is the x86-64 placement of operations that meet every code
/// premise of `op::x64::lemma_x64_native_find` for `prog` with each
/// block's first word `heads` (JF1 on x86-64): called at
/// `op::x64::xentry`, the bytes answer as the unanchored driver over the
/// program.
pub closed spec fn x64_find_program_code(code: Seq<u8>, prog: Program, heads: Seq<u32>) -> bool {
    exists|os: Seq<Op>, f: Find, lay: Seq<(int, int, int)>, fl: FindLay|
        #![trigger super::op::x64::xbytes(os), native_find_code(super::op::a64_placed(os), prog, f, super::FIND_TRIES, hs(heads), lay, fl)]
        x64_ops(os, prog) && native_find_code(super::op::a64_placed(os), prog, f, super::FIND_TRIES, hs(heads), lay, fl)
            && code == super::op::x64::xbytes(os)
}

/// The x86-64 placement of operations meeting
/// `lemma_x64_native_find`'s code premises is [`x64_find_program_code`]
/// (`emit::find::encode_find_x64`'s bytes).
pub(crate) proof fn lemma_x64_find_program_code(
    code: Seq<u8>,
    prog: Program,
    heads: Seq<u32>,
    os: Seq<Op>,
    f: Find,
    lay: Seq<(int, int, int)>,
    fl: FindLay,
)
    requires
        x64_ops(os, prog),
        native_find_code(super::op::a64_placed(os), prog, f, super::FIND_TRIES, hs(heads), lay, fl),
        code == super::op::x64::xbytes(os),
    ensures
        x64_find_program_code(code, prog, heads),
{
}
} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    /// `code`'s words as the bytes the C API maps (little-endian).
    fn bytes(code: &[u32]) -> Vec<u8> {
        code.iter().flat_map(|w| w.to_le_bytes()).collect()
    }

    /// [`validate`] on `code` decoded, which [`check_program`] answers the
    /// same way on `code`'s bytes.
    fn checked(code: &[u32], p: &Program, heads: &[u32]) -> bool {
        let r = decode_words(code).is_some_and(|is| validate(&is, p, heads));
        assert_eq!(
            check_program(&bytes(code), p, heads),
            r,
            "check_program against validate"
        );
        r
    }

    /// A gate the encoder laid out, as the validator places it: its block
    /// `b`, the block's head `h0`, where the gate sends a run class (`g`,
    /// its `add x2, x2, #1`), its vector scan's loop `h`, and the block's `end`
    /// and `step`.
    pub(super) struct Gate {
        b: usize,
        h0: usize,
        g: usize,
        // Read only by gate_holds's ghost argument, which ordinary builds erase.
        #[allow(dead_code)]
        h: usize,
        end: usize,
        step: usize,
    }

    /// The blocks of `p` the encoder emitted with a gate, from its own
    /// layout rule (`a64::gated`), not from the code.
    pub(super) fn gated_blocks(p: &Program, heads: &[u32]) -> Vec<usize> {
        (0..p.blocks.len())
            .filter(|&b| heads[b] != u32::MAX && super::super::a64::gated(p, b))
            .collect()
    }

    /// Block `b`'s gate in `w`, which [`gate_labels`] must find and
    /// [`gate_check`] must accept.
    pub(super) fn gate_of(
        w: &[u32],
        p: &Program,
        heads: &[u32],
        b: usize,
        ret: usize,
        name: &str,
    ) -> Gate {
        let is = decode_words(w).unwrap();
        let h0 = heads[b] as usize;
        let (g, h) = gate_labels(&is, p, &p.blocks[b], h0)
            .unwrap_or_else(|| panic!("{name}: block {b}'s gate not found"));
        let (end, _, step) = block_labels(&is, p, heads, b, ret)
            .unwrap_or_else(|| panic!("{name}: block {b} refused"));
        let gate = Gate {
            b,
            h0,
            g,
            h,
            end,
            step,
        };
        assert!(
            gate_holds(w, p, &gate),
            "{name}: block {b}'s gate refused by gate_check"
        );
        gate
    }

    // Inside `verus!` so the ghost `h` is passed as [`block_labels`]
    // passes it, `Ghost(h as int)`, not minted by hand with `assume_new`,
    // which ci/lint-unsafe.sh allows only in a token seam.
    verus! {

    /// [`gate_check`] on `w` at `gate`'s labels, with the scan loop `h`
    /// [`gate_labels`] found in the encoder's code.
    pub(super) fn gate_holds(w: &[u32], p: &Program, gate: &Gate) -> bool {
        match decode_words(w) {
            Some(is) => gate_check(&is, p, &p.blocks[gate.b], gate.h0, gate.g, Ghost(gate.h as int), gate.end, gate.step),
            None => false,
        }
    }

    } // verus!

    /// Whether [`gate_labels`] finds a gate at `gate`'s head in `w`.
    pub(super) fn gate_found(w: &[u32], p: &Program, gate: &Gate) -> bool {
        decode_words(w).is_some_and(|is| gate_labels(&is, p, &p.blocks[gate.b], gate.h0).is_some())
    }

    /// `w` with the gate's first compare, the `cmp w9, #imm` at `h0 + 4`,
    /// on another class; `None` when its dispatch opens otherwise.
    pub(super) fn compare_moved(w: &[u32], gate: &Gate) -> Option<Vec<u32>> {
        let at = gate.h0 + 4;
        (w[at] & 0xFFC0_03FF == 0x7100_013F).then(|| {
            let mut q = w.to_vec();
            q[at] ^= 1 << 10;
            q
        })
    }

    /// `w` with the gate's one unit on, its `add x2, x2, #1`, made sixteen.
    pub(super) fn advance_sixteen(w: &[u32], gate: &Gate) -> Vec<u32> {
        assert_eq!(w[gate.g], 0x9100_0442, "the gate's advance");
        let mut q = w.to_vec();
        q[gate.g] = 0x9100_4042;
        q
    }

    /// JS3's check accepts the encoder's code for every one-pass table in
    /// the corpus, vector scans included, and refuses a mutation of a
    /// block's template, of a scan's range constant, of how a scan
    /// combines its ranges, and of each gate's compare and advance,
    /// through [`validate`] and [`check_program`] (a gate's by its own
    /// check too); [`check_program`] also refuses the template mutant's
    /// word with its bytes in the other order.
    #[test]
    fn validates_the_encoder_s_code() {
        let (mut scalar, mut vector, mut refused, mut vrefused, mut brefused, mut drefused) =
            (0, 0, 0, 0, 0, 0);
        let (mut grefused, mut arefused) = (0, 0);
        super::super::tests::corpus(|re, _, name| {
            let Some(lin) = re.program().linear() else {
                return;
            };
            let Some(op) = lin.onepass_table() else {
                return;
            };
            let p = super::super::lower(op).unwrap();
            let (w, heads) = super::super::a64::encode(&p).unwrap();
            assert!(checked(&w, &p, &heads), "{name}: refused");
            if !w.contains(&0x3CE2_6800) {
                scalar += 1;
            } else {
                vector += 1;
                // The first range's first unit moved by one: the mask no
                // longer marks the units that leave the run.
                let at = w
                    .iter()
                    .position(|&x| x & 0xFFC0_03FF == 0x3DC0_00F0)
                    .unwrap();
                let imm = (w[at] >> 10) & 0xFFF;
                let moved = if imm < 271 { imm + 1 } else { imm - 1 };
                let mut q = w.clone();
                q[at] = (w[at] & !(0xFFF << 10)) | moved << 10;
                assert!(!checked(&q, &p, &heads), "{name}: constant moved, accepted");
                vrefused += 1;
                // Two ranges combined the other way (`orr` for `and`).
                for (at, &word) in w.iter().enumerate() {
                    if word == 0x4EA1_1C84 || word == 0x4E21_1C84 {
                        let mut q = w.clone();
                        q[at] = word ^ 0x0080_0000;
                        assert!(
                            !checked(&q, &p, &heads),
                            "{name}: combine flipped, accepted"
                        );
                        vrefused += 1;
                        break;
                    }
                }
            }
            // Each gate the encoder lays out ([`gated_blocks`]):
            // its first compare on another class (a unit that leaves the
            // run is stepped over, or one that stays goes to the step), and
            // its one unit on made sixteen. The gate's own check refuses
            // each, and so does the whole check.
            let gates: Vec<Gate> = gated_blocks(&p, &heads)
                .into_iter()
                .map(|b| gate_of(&w, &p, &heads, b, 2, name))
                .collect();
            for gate in &gates {
                let b = gate.b;
                if let Some(q) = compare_moved(&w, gate) {
                    assert!(
                        !gate_holds(&q, &p, gate),
                        "{name}: block {b}'s gate compare moved, gate_check accepted"
                    );
                    assert!(
                        !checked(&q, &p, &heads),
                        "{name}: block {b}'s gate compare moved, accepted"
                    );
                    grefused += 1;
                }
                let q = advance_sixteen(&w, gate);
                assert!(
                    !gate_found(&q, &p, gate),
                    "{name}: block {b}'s gate advance made sixteen, gate_labels found it"
                );
                assert!(
                    !checked(&q, &p, &heads),
                    "{name}: block {b}'s gate advance made sixteen, accepted"
                );
                arefused += 1;
            }
            // A class compare of a run or step dispatch moved by one (`cmp
            // w9, #imm`), skipping each gate's own dispatch (its head through
            // its advance): where that sends a class elsewhere, the per-class
            // walks refuse it, while every gate's own check still accepts. The
            // corpus measured 175 of 177; the bound below is 80% of that.
            let in_gate = |at: usize| gates.iter().any(|g| (g.h0..=g.g).contains(&at));
            if let Some(at) =
                (0..w.len()).find(|&at| w[at] & 0xFFC0_03FF == 0x7100_013F && !in_gate(at))
            {
                let imm = (w[at] >> 10) & 0xFFF;
                let moved = if imm < 0xFF { imm + 1 } else { imm - 1 };
                let mut q = w.clone();
                q[at] = (w[at] & !(0xFFF << 10)) | moved << 10;
                for gate in &gates {
                    assert!(
                        gate_holds(&q, &p, gate),
                        "{name}: dispatch compare at {at} moved, block {}'s gate refused",
                        gate.b
                    );
                }
                drefused += usize::from(!checked(&q, &p, &heads));
            }
            // A record's slot store moved to the other array, or a save
            // dropped: the code no longer is the program's.
            for (at, &word) in w.iter().enumerate() {
                if word & 0xFFFF_C3FF == 0xF900_0062 {
                    let mut q = w.clone();
                    q[at] = word ^ (7 << 5);
                    assert!(
                        !checked(&q, &p, &heads),
                        "{name}: word {at} mutated, accepted"
                    );
                    refused += 1;
                    // The record store's bytes read big-endian.
                    let mut b = bytes(&w);
                    b[4 * at..4 * at + 4].reverse();
                    assert!(
                        !check_program(&b, &p, &heads),
                        "{name}: word {at} reversed, accepted"
                    );
                    brefused += 1;
                    break;
                }
            }
        });
        eprintln!(
            "validated {scalar} scalar and {vector} vector programs; {refused} template, {vrefused} scan, {grefused} gate compare, {arefused} gate advance, {drefused} dispatch and {brefused} byte-order mutants refused"
        );
        assert!(
            scalar > 50
                && vector > 40
                && refused > 20
                && vrefused > 40
                && grefused > 40
                && arefused > 40
                && drefused > 140
                && brefused > 20,
            "{scalar} scalar, {vector} vector programs, {refused}, {vrefused}, {grefused}, {arefused}, {drefused} and {brefused} mutants"
        );
    }

    /// JS3's check accepts the encoder's code for the dense DFA's lowered
    /// forward tables (`lower_dense`), whose code the C API maps too, for
    /// every pattern in the corpus that has one.
    #[test]
    fn validates_the_dense_code() {
        let (mut programs, mut vector) = (0, 0);
        super::super::tests::corpus(|re, _, name| {
            let Some(lin) = re.program().linear() else {
                return;
            };
            let Some(built) = lin.regex() else { return };
            let Some(d) = super::super::super::dense::build(
                &built.hir,
                lin.facts.newline,
                lin.facts.synthetic,
            ) else {
                return;
            };
            for k in 0..12 {
                let Some(p) = super::super::lower_dense(&d.fwd, k, d.newline) else {
                    continue;
                };
                let Some((w, heads)) = super::super::a64::encode(&p) else {
                    continue;
                };
                assert!(checked(&w, &p, &heads), "{name}: kind {k} refused");
                programs += 1;
                vector += usize::from(w.contains(&0x3CE2_6800));
            }
        });
        eprintln!("validated {programs} dense programs ({vector} with vector scans)");
        assert!(programs > 50, "{programs} dense programs");
    }
}

#[cfg(test)]
mod find_tests {
    use super::super::{FIND_TRIES, a64, find_of, lower};
    use super::tests::{
        advance_sixteen, compare_moved, gate_found, gate_holds, gate_of, gated_blocks,
    };
    use super::*;

    /// The encoder's find code for `p`, as bytes, with its block starts, try's
    /// end and try.
    pub(super) fn find_code(p: &Program) -> (Vec<u32>, Vec<u32>, usize, usize) {
        let (w, mut heads) = a64::encode_find(p, &find_of(p), FIND_TRIES).unwrap();
        let tried = heads.pop().unwrap() as usize;
        let ret = heads.pop().unwrap() as usize;
        (w, heads, ret, tried)
    }

    /// JS1, JS2 and JS3's check accept the encoder's find code (JF1) for
    /// every one-pass table in the corpus, line-gated ones and ones with a
    /// vector scan among them.
    #[test]
    fn checks_the_encoder_s_find_code() {
        let (mut n, mut line, mut vector) = (0, 0, 0);
        super::super::tests::corpus(|re, _, name| {
            let Some(op) = re.program().linear().and_then(|l| l.onepass_table()) else {
                return;
            };
            let p = lower(op).unwrap();
            let (w, heads, ret, tried) = find_code(&p);
            let bytes: Vec<u8> = w.iter().flat_map(|x| x.to_le_bytes()).collect();
            assert!(
                check_find_program(&bytes, &p, &heads, ret, tried),
                "{name}: refused"
            );
            n += 1;
            line += usize::from(find_of(&p).line);
            vector += usize::from(w[2] & 0xFFC0_03E0 == 0x3DC0_00E0);
        });
        eprintln!("{n} find programs, {line} line-gated, {vector} with a vector scan");
        assert!(n > 100 && line > 0 && vector > 0, "{n} {line} {vector}");
    }

    /// JF1's mutation evidence: a broken find loop is refused. Over every
    /// find program in the corpus, each of these mutations of the
    /// encoder's code makes `check_find_program` refuse it: by the checker
    /// (JS1, JS2) for the tries' count and the position's moves, by the
    /// validator (JS3) for the rest. A mutation that leaves a program no
    /// word to mutate is skipped for it; each is applied at least once.
    #[test]
    fn refuses_broken_find_loops() {
        use super::super::{Edge, Find};
        // `movz w8, #0`: a word the subset has that does nothing here.
        const NOP: u32 = 0x5280_0008;
        let names = [
            "cbz w13 dropped",
            "sub w13 dropped",
            "add x2 after the setback dropped",
            "a path reset dropped",
            "b.ne hit made b.eq",
            "the resume stores the try's start",
            "a startable class in the scan",
            "the line gate on a pattern that needs none",
            "the try's start not recorded",
            "a block gate's first compare on another class",
            "a block gate's one unit on made sixteen",
        ];
        let mut applied = [0usize; 11];
        let mut refuse = |p: &Program,
                          w: &[u32],
                          heads: &[u32],
                          ret: usize,
                          tried: usize,
                          k: usize,
                          name: &str| {
            let bytes: Vec<u8> = w.iter().flat_map(|x| x.to_le_bytes()).collect();
            assert!(
                !check_find_program(&bytes, p, heads, ret, tried),
                "{name}: {} accepted",
                names[k]
            );
            applied[k] += 1;
        };
        super::super::tests::corpus(|re, _, name| {
            let Some(op) = re.program().linear().and_then(|l| l.onepass_table()) else {
                return;
            };
            let p = lower(op).unwrap();
            let f = find_of(&p);
            let (w, heads, ret, tried) = find_code(&p);
            let l = (0..16).filter(|k| f.resets & (1 << k) != 0).count();
            let q0 = ret + 2 + l;
            let hit = q0 + 7;
            let mutate = |at: usize, word: u32| {
                let mut v = w.clone();
                v[at] = word;
                v
            };
            refuse(&p, &mutate(q0 + 5, NOP), &heads, ret, tried, 0, name);
            refuse(&p, &mutate(q0, NOP), &heads, ret, tried, 1, name);
            refuse(&p, &mutate(q0 + 4, NOP), &heads, ret, tried, 2, name);
            refuse(&p, &mutate(ret + 2, NOP), &heads, ret, tried, 3, name);
            refuse(
                &p,
                &mutate(ret + 1, w[ret + 1] & !0xF),
                &heads,
                ret,
                tried,
                4,
                name,
            );
            refuse(&p, &mutate(hit + 6, NOP), &heads, ret, tried, 5, name);
            refuse(&p, &mutate(tried, NOP), &heads, ret, tried, 8, name);
            // Each try block's gate, as validates_the_encoder_s_code mutates
            // the anchored program's, refused by the gate's own check too.
            for b in gated_blocks(&p, &heads) {
                let gate = gate_of(&w, &p, &heads, b, ret, name);
                if let Some(q) = compare_moved(&w, &gate) {
                    assert!(
                        !gate_holds(&q, &p, &gate),
                        "{name}: block {b}'s gate compare moved, gate_check accepted"
                    );
                    refuse(&p, &q, &heads, ret, tried, 9, name);
                }
                let q = advance_sixteen(&w, &gate);
                assert!(
                    !gate_found(&q, &p, &gate),
                    "{name}: block {b}'s gate advance made sixteen, gate_labels found it"
                );
                refuse(&p, &q, &heads, ret, tried, 10, name);
            }
            // The encoder given wrong skips: the checker recomputes them.
            let b0 = &p.blocks[p.start as usize];
            if let Some(c) = (0..=255u8).find(|&c| {
                !f.scan.run.contains(&c)
                    && !matches!(b0.edge(c), Edge::Stop)
                    && p.classes.contains(&c)
            }) {
                let mut bad = f.clone();
                bad.scan.run.push(c);
                bad.line = false;
                if let Some((w2, mut h2)) = a64::encode_find(&p, &bad, FIND_TRIES) {
                    let t2 = h2.pop().unwrap() as usize;
                    let r2 = h2.pop().unwrap() as usize;
                    refuse(&p, &w2, &h2, r2, t2, 6, name);
                }
            }
            if !f.line {
                let bad = Find {
                    line: true,
                    scan: Block {
                        run: Vec::new(),
                        ..f.scan.clone()
                    },
                    ..f.clone()
                };
                if let Some((w2, mut h2)) = a64::encode_find(&p, &bad, FIND_TRIES) {
                    let t2 = h2.pop().unwrap() as usize;
                    let r2 = h2.pop().unwrap() as usize;
                    refuse(&p, &w2, &h2, r2, t2, 7, name);
                }
            }
        });
        eprintln!(
            "refused: {:?}",
            names.iter().zip(applied).collect::<Vec<_>>()
        );
        assert!(applied.iter().all(|&n| n > 0), "{applied:?}");
    }
}
