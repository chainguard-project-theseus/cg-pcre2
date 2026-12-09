//! The x86-64 placement, computed: [`emit_x64`] writes the bytes of the
//! emitters' operations relinked ([`xbytes`] of `op::link::relink`), the
//! bytes the x86-64 theorems (`lemma_x64_native`, `lemma_x64_native_find`)
//! are about, and is proved to write exactly those.
//!
//! It reads the operations back from the slots (`op::Ops::ops_exec`),
//! places each at the bytes of those before it ([`xpos`], from
//! [`xslen_exec`]), and finds each branch's target operation by the word
//! the branch names: the relink sends a branch to the operation that
//! starts at that word (`op::link::lemma_relink_at`), so a table from
//! each operation's first word to the operation gives it, and the rel32
//! field is the distance from the end of the branch's lowering to that
//! operation's first byte ([`xrel`]). Each operation's lowering
//! ([`x64s`]) is encoded by [`enc_into`] into a buffer reserved once for
//! all the bytes, so the only failure is an allocation's: every vector
//! here grows by `try_reserve_exact`, and every write is within the
//! capacity reserved.
//!
//! `native::encode` and `encode_find` call it on x86-64 with the
//! `x86-jit` feature (the C API's default), and the C API maps its bytes
//! (S-jit-3-x64).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::budget::spec_capacity;
use crate::budget::{push_within, try_reserve_exact};

#[cfg(verus_keep_ghost)]
use super::super::super::btenc::MAX_WORDS;
use super::super::super::check::{Cond, Insn};
#[cfg(verus_keep_ghost)]
use super::super::super::check::{lemma_pow2, target, wf, wf_bt};
#[cfg(verus_keep_ghost)]
use super::super::super::emit::EMIT_MAX;
#[cfg(verus_keep_ghost)]
use super::super::link::{self, codes, relink, relink_op};
use super::super::{Op, Ops, alen_exec};
#[cfg(verus_keep_ghost)]
use super::super::{
    a64, aflags_ok, alen, lemma_pos, lemma_pos_in, lemma_pos_mono, nbranch, ntarget, pos, wlen,
};
#[cfg(verus_keep_ghost)]
use super::xbt::{lemma_x64_code_bt_place_ok, x64_code_bt};
use super::{Bits, Cc, Sse, X64, enc_into, xq_exec};
#[cfg(verus_keep_ghost)]
use super::{
    enc, lemma_enc_len, lemma_x64_code_place_ok, lemma_xcode_len, lemma_xpos_mono, lemma_xslots,
    rel32, x64_code, x64_low, x64s, xaddi, xbytes, xbytes_to, xcc, xccz, xencs, xget, ximm_len,
    xlowers, xmem_len, xop, xp, xplace_ok, xpos, xrel, xslen, xslot_bt, xspd, xspilled, xsubi,
    xsubiw, xvec_op, xvge, xvgt, xvops,
};

verus! {

// ---------------------------------------------------------------------
// The lowering's operand fields and lengths, computed.

/// [`xaddi`], computed.
fn xaddi_exec(d: u8, imm: u32) -> (r: X64)
    ensures
        r == xaddi(d, imm),
{
    if imm < 0x80 {
        X64::AddImm8 { d, imm: imm as u8 }
    } else {
        X64::AddImm32 { d, imm }
    }
}

/// [`xsubi`], computed.
fn xsubi_exec(d: u8, imm: u32) -> (r: X64)
    ensures
        r == xsubi(d, imm),
{
    if imm < 0x80 {
        X64::SubImm8 { d, imm: imm as u8 }
    } else {
        X64::SubImm32 { d, imm }
    }
}

/// [`xsubiw`], computed.
fn xsubiw_exec(d: u8, imm: u32) -> (r: X64)
    ensures
        r == xsubiw(d, imm),
{
    if imm < 0x80 {
        X64::SubImm8W { d, imm: imm as u8 }
    } else {
        X64::SubImm32W { d, imm }
    }
}

/// [`ximm_len`], computed.
fn ximm_len_exec(imm: u32) -> (r: u32)
    ensures
        r == ximm_len(imm),
{
    if imm < 0x80 {
        4
    } else {
        7
    }
}

/// [`xmem_len`], computed.
fn xmem_len_exec(b: u8, disp: u32) -> (r: u32)
    ensures
        r == xmem_len(b, disp),
{
    (if disp < 0x80 {
        4
    } else {
        7
    }) + (if b % 8 == 4 {
        1
    } else {
        0
    })
}

/// [`xp`], computed.
fn xp_exec(v: u32) -> (r: u8)
    ensures
        r == xp(v as int),
{
    match v {
        0 => 7,
        1 => 6,
        2 => 2,
        3 => 1,
        4 => 8,
        5 => 9,
        6 => 0,
        7 => 10,
        8 => 11,
        9 => 3,
        10 => 12,
        11 => 13,
        12 => 14,
        14 => 8,
        15 => 14,
        16 => 10,
        _ => 15,
    }
}

/// [`xspilled`], computed.
fn xspilled_exec(v: u32) -> (r: bool)
    ensures
        r == xspilled(v as int),
{
    v == 4 || v == 7 || v == 12 || v == 17
}

/// The disp from rsp of a spilled register's word ([`xspd`] of its
/// slot, [`xslot_bt`]), computed.
fn xspill_disp_exec(v: u32) -> (r: u32)
    requires
        xspilled(v as int),
    ensures
        r == xspd(xslot_bt(v as int)),
{
    if v == 4 {
        80
    } else if v == 7 {
        88
    } else if v == 12 {
        8
    } else {
        0
    }
}

/// [`xget`], computed.
fn xget_exec(d: u8, v: u32) -> (r: X64)
    ensures
        r == xget(d, v as int),
{
    if xspilled_exec(v) {
        X64::MovLoad { d, b: 4, disp: xspill_disp_exec(v) }
    } else {
        X64::MovRR { d, s: xp_exec(v) }
    }
}

/// [`xcc`], computed.
fn xcc_exec(c: Cond) -> (r: Cc)
    ensures
        r == xcc(c),
{
    match c {
        Cond::Eq => Cc::E,
        Cond::Ne => Cc::Ne,
        Cond::Hs => Cc::Ae,
        Cond::Lo => Cc::B,
        Cond::Hi => Cc::A,
        Cond::Ls => Cc::Be,
    }
}

/// [`xccz`], computed.
fn xccz_exec(nz: bool) -> (r: Cc)
    ensures
        r == xccz(nz),
{
    if nz {
        Cc::Ne
    } else {
        Cc::E
    }
}

/// [`xslen`], computed: the bytes of `o`'s lowering.
// A slot's disp is `(8 * k) as u32`, as `x64s` writes it.
#[allow(clippy::cast_possible_truncation)]
fn xslen_exec(o: Op) -> (r: u32)
    ensures
        r == xslen(o),
{
    match o {
        Op::Entry => 52,
        Op::Ret => 20,
        Op::Jump { .. } => 5,
        Op::Br { .. } => 6,
        Op::BrPos { .. } => 9,
        Op::BrW { .. } => 9,
        Op::BrX { .. } => 9,
        Op::CmpPosLen => 3,
        Op::CmpWImm { .. } => 7,
        Op::CmpTemps => 3,
        Op::CmpLeft16 => 4,
        Op::CmpEndNone => 4,
        Op::LoadUnit { .. } => 5,
        Op::LoadTable { b, .. } => if xp_exec(b) % 8 == 5 {
            6
        } else {
            5
        },
        Op::IncPos => 4,
        Op::AddPos16 => 4,
        Op::PrevPos { .. } => 7,
        Op::SetW { .. } => 6,
        Op::Answer => 3,
        Op::MarkEnd => 3,
        Op::UnitsLeft => 6,
        Op::MarkTry => 3,
        Op::BackToTry => 3,
        Op::SetTries { .. } => 6,
        Op::DecTries => 4,
        Op::StorePos { b, k } => xmem_len_exec(xp_exec(b), ((k as u64) * 8) as u32),
        Op::StoreOut { k, .. } => xmem_len_exec(1, ((k as u64) * 8) as u32),
        Op::StorePath { k, .. } => xmem_len_exec(8, ((k as u64) * 8) as u32),
        Op::LoadPath { k, .. } => xmem_len_exec(8, ((k as u64) * 8) as u32),
        Op::AddImm { d, n, imm } | Op::SubImm { d, n, imm } => if d == n {
            ximm_len_exec(imm)
        } else if xspilled_exec(n) {
            5 + ximm_len_exec(imm)
        } else {
            3 + ximm_len_exec(imm)
        },
        Op::AddReg { n, .. } => if xspilled_exec(n) {
            8
        } else {
            6
        },
        Op::Mov { d, s } => if xspilled_exec(d) || xspilled_exec(s) {
            5
        } else {
            3
        },
        Op::CmpReg { n, m } => if xspilled_exec(m) || xspilled_exec(n) {
            8
        } else {
            3
        },
        Op::ChargeHeap { imm } => ximm_len_exec(imm),
        Op::ChargeCalls { imm } => ximm_len_exec(imm),
        Op::LoadBlk { k, .. } => xmem_len_exec(1, ((k as u64) * 8) as u32),
        Op::StoreBlk { k, .. } => xmem_len_exec(1, ((k as u64) * 8) as u32),
        Op::StoreFrame { k, .. } => xmem_len_exec(0, ((k as u64) * 8) as u32),
        Op::LoadFrame { k, .. } => xmem_len_exec(10, ((k as u64) * 8) as u32),
        Op::VConstPair { .. } => 18,
        Op::VMaskNarrow => 26,
        Op::VFirst => 15,
        Op::FrameAlign => 7,
        Op::VLoad => 6,
        Op::VConst { .. } => 9,
        Op::VSub { .. } => 10,
        Op::VAtLeast { i, .. } => if i == 1 {
            10
        } else {
            15
        },
        Op::VAbove { i, .. } => if i == 1 {
            15
        } else {
            20
        },
        Op::VOr => 5,
        Op::VAnd => 5,
        Op::VRange { exit, .. } => if exit {
            25
        } else {
            30
        },
        _ => 0,
    }
}

/// `o` branches ([`nbranch`]), computed.
fn nbranch_exec(o: Op) -> (r: bool)
    ensures
        r == nbranch(o),
{
    matches!(o, Op::Jump { .. } | Op::Br { .. } | Op::BrPos { .. } | Op::BrW { .. } | Op::BrX { .. })
}

/// The word a branch `o` at word `w` goes to ([`target`] of its aarch64
/// word), computed.
// `w` is at most `MAX_WORDS`, so it fits an `i64`.
#[allow(clippy::cast_possible_wrap)]
fn target_exec(o: Op, w: usize) -> (r: i64)
    requires
        nbranch(o),
        w <= MAX_WORDS,
    ensures
        r == target(w as int, a64(o)),
{
    proof {
        lemma_pow2();
    }
    let (imm, half, full): (u32, i64, i64) = match o {
        Op::Jump { imm } => (imm, 0x200_0000, 0x400_0000),
        Op::Br { imm, .. } => (imm, 0x4_0000, 0x8_0000),
        Op::BrPos { imm, .. } => (imm, 0x4_0000, 0x8_0000),
        Op::BrW { imm, .. } => (imm, 0x4_0000, 0x8_0000),
        Op::BrX { imm, .. } => (imm, 0x4_0000, 0x8_0000),
        _ => (0, 1, 2),
    };
    if imm as i64 >= half {
        w as i64 + (imm as i64 - full)
    } else {
        w as i64 + imm as i64
    }
}

/// [`rel32`] of the distance from byte `b` to byte `a`, computed.
fn rel_exec(a: u32, b: u32) -> (r: u32)
    requires
        a < 0x8000_0000,
        b < 0x8000_0000,
    ensures
        r == rel32(a - b),
{
    if a >= b {
        a - b
    } else {
        (0x1_0000_0000u64 - (b - a) as u64) as u32
    }
}

// ---------------------------------------------------------------------
// Encoding a lowering into reserved capacity.

/// The bytes of `a` then `b` are `a`'s then `b`'s.
proof fn lemma_xencs_cat(a: Seq<X64>, b: Seq<X64>)
    ensures
        xencs(a + b) == xencs(a) + xencs(b),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        assert(xencs(a) + xencs(b) =~= xencs(b));
    } else {
        let t = a.subrange(1, a.len() as int);
        assert((a + b).subrange(1, (a + b).len() as int) =~= t + b);
        assert((a + b)[0] == a[0]);
        lemma_xencs_cat(t, b);
        assert(xencs(a + b) =~= xencs(a) + xencs(b));
    }
}

/// One instruction's bytes are its encoding.
proof fn lemma_xencs_one(i: X64)
    ensures
        xencs(seq![i]) == enc(i),
{
    reveal_with_fuel(xencs, 2);
    assert(seq![i].subrange(1, 1) =~= Seq::<X64>::empty());
    assert(xencs(seq![i]) =~= enc(i));
}

/// Appends the bytes of `is` ([`xencs`]) to `out`, within its capacity.
fn encs_into(out: &mut Vec<u8>, is: &[X64])
    requires
        old(out)@.len() + xencs(is@).len() <= spec_capacity(old(out)),
    ensures
        final(out)@ == old(out)@ + xencs(is@),
        spec_capacity(final(out)) == spec_capacity(old(out)),
{
    assert(is@.subrange(0, 0) =~= Seq::<X64>::empty());
    assert(is@.subrange(0, is@.len() as int) =~= is@);
    assert(xencs(Seq::<X64>::empty()) =~= Seq::<u8>::empty());
    let mut k = 0;
    while k < is.len()
        invariant
            k <= is@.len(),
            out@ == old(out)@ + xencs(is@.subrange(0, k as int)),
            xencs(is@) == xencs(is@.subrange(0, k as int)) + xencs(is@.subrange(k as int, is@.len() as int)),
            spec_capacity(out) == spec_capacity(old(out)),
            old(out)@.len() + xencs(is@).len() <= spec_capacity(old(out)),
        decreases is@.len() - k,
    {
        let ghost a = is@.subrange(0, k as int);
        let ghost b = is@.subrange(k as int + 1, is@.len() as int);
        proof {
            let i = is@[k as int];
            assert(is@.subrange(k as int, is@.len() as int) =~= seq![i] + b);
            lemma_xencs_cat(seq![i], b);
            lemma_xencs_one(i);
            lemma_enc_len(i);
            assert(is@.subrange(0, k as int + 1) =~= a + seq![i]);
            lemma_xencs_cat(a, seq![i]);
            lemma_xencs_cat(a + seq![i], b);
            assert(a + seq![i] + b =~= is@);
        }
        enc_into(out, is[k]);
        k += 1;
        assert(out@ =~= old(out)@ + xencs(is@.subrange(0, k as int)));
    }
    assert(is@.subrange(0, is@.len() as int) =~= is@);
}

/// Appends [`xvge`] of `d` and `x` (or [`xvgt`], for `gt`) to `out`,
/// within its capacity.
fn xvcmp_into(out: &mut Vec<u8>, d: u8, x: u8, gt: bool)
    requires
        old(out)@.len() + xencs(
            if gt {
                xvgt(d, x)
            } else {
                xvge(d, x)
            },
        ).len() <= spec_capacity(old(out)),
    ensures
        final(out)@ == old(out)@ + xencs(
            if gt {
                xvgt(d, x)
            } else {
                xvge(d, x)
            },
        ),
        spec_capacity(final(out)) == spec_capacity(old(out)),
{
    let p = X64::Sse { i: Sse::Pmaxub { d, s: x } };
    let e = X64::Sse { i: Sse::Pcmpeqb { d, s: x } };
    let m = X64::Sse { i: Sse::Movdqa { d, s: 1 } };
    let z = X64::Sse { i: Sse::Pcmpeqb { d, s: 6 } };
    if gt {
        if d == 1 {
            let a: &[X64] = &[p, e, z];
            assert(a@ =~= xvgt(d, x));
            encs_into(out, a);
        } else {
            let a: &[X64] = &[m, p, e, z];
            assert(a@ =~= xvgt(d, x));
            encs_into(out, a);
        }
    } else {
        if d == 1 {
            let a: &[X64] = &[p, e];
            assert(a@ =~= xvge(d, x));
            encs_into(out, a);
        } else {
            let a: &[X64] = &[m, p, e];
            assert(a@ =~= xvge(d, x));
            encs_into(out, a);
        }
    }
}

/// Appends the bytes of [`xvops`]' lowering of `o` to `out`, within its
/// capacity.
fn xvops_into(out: &mut Vec<u8>, o: Op)
    requires
        xvec_op(o),
        old(out)@.len() + xencs(xvops(o)).len() <= spec_capacity(old(out)),
    ensures
        final(out)@ == old(out)@ + xencs(xvops(o)),
        spec_capacity(final(out)) == spec_capacity(old(out)),
{
    proof {
        reveal(xvops);
    }
    match o {
        Op::VLoad => {
            let a: &[X64] = &[X64::Sse { i: Sse::MovdquBX { d: 0, b: 7, x: 2 } }];
            assert(a@ =~= xvops(o));
            encs_into(out, a);
        },
        Op::VConst { d, imm } => {
            let a: &[X64] = &[X64::Sse { i: Sse::MovdquBD { d: xq_exec(d), b: 10, disp: 16 * imm } }];
            assert(a@ =~= xvops(o));
            encs_into(out, a);
        },
        Op::VSub { m } => {
            let a: &[X64] = &[X64::Sse { i: Sse::Movdqa { d: 1, s: 0 } }, X64::Sse { i: Sse::Psubb { d: 1, s: xq_exec(m) } }];
            assert(a@ =~= xvops(o));
            encs_into(out, a);
        },
        Op::VAtLeast { i, n } => xvcmp_into(out, xq_exec(i), xq_exec(n), false),
        Op::VAbove { i, m } => xvcmp_into(out, xq_exec(i), xq_exec(m), true),
        Op::VOr => {
            let a: &[X64] = &[X64::Sse { i: Sse::Por { d: 4, s: 1 } }];
            assert(a@ =~= xvops(o));
            encs_into(out, a);
        },
        Op::VAnd => {
            let a: &[X64] = &[X64::Sse { i: Sse::Pand { d: 4, s: 1 } }];
            assert(a@ =~= xvops(o));
            encs_into(out, a);
        },
        Op::VRange { k, exit } => {
            let into: u8 = if k == 0 {
                4
            } else {
                1
            };
            let lo = xq_exec(16 + 2 * k);
            let w = xq_exec(17 + 2 * k);
            let s: &[X64] = &[X64::Sse { i: Sse::Movdqa { d: 1, s: 0 } }, X64::Sse { i: Sse::Psubb { d: 1, s: lo } }];
            let ghost c = if exit {
                xvge(into, w)
            } else {
                xvgt(into, w)
            };
            let ghost t = if k == 0 {
                Seq::<X64>::empty()
            } else if exit {
                seq![X64::Sse { i: Sse::Por { d: 4, s: 1 } }]
            } else {
                seq![X64::Sse { i: Sse::Pand { d: 4, s: 1 } }]
            };
            proof {
                assert(xvops(o) == s@ + c + t);
                lemma_xencs_cat(s@, c);
                lemma_xencs_cat(s@ + c, t);
            }
            encs_into(out, s);
            xvcmp_into(out, into, w, !exit);
            if k != 0 {
                let a: &[X64] = if exit {
                    &[X64::Sse { i: Sse::Por { d: 4, s: 1 } }]
                } else {
                    &[X64::Sse { i: Sse::Pand { d: 4, s: 1 } }]
                };
                assert(a@ =~= t);
                encs_into(out, a);
            } else {
                assert(xencs(t) =~= Seq::<u8>::empty());
            }
            assert(out@ =~= old(out)@ + xencs(xvops(o)));
        },
        _ => {},
    }
}

/// Appends the bytes of `o`'s lowering with rel32 field `rel` ([`x64s`])
/// to `out`, within its capacity.
fn xop_into(out: &mut Vec<u8>, o: Op, rel: u32)
    requires
        xlowers(o),
        old(out)@.len() + xslen(o) <= spec_capacity(old(out)),
    ensures
        final(out)@ == old(out)@ + xencs(x64s(o, rel)),
        spec_capacity(final(out)) == spec_capacity(old(out)),
{
    proof {
        lemma_xslots(o, rel);
    }
    match o {
        Op::Entry => {
            let a: &[X64] = &[
                X64::Endbr64,
                X64::Push { s: 5 },
                X64::Push { s: 3 },
                X64::Push { s: 12 },
                X64::Push { s: 13 },
                X64::Push { s: 14 },
                X64::Push { s: 15 },
                X64::SubImm8 { d: 4, imm: 24 },
                X64::Sse { i: Sse::Pcmpeqb { d: 2, s: 2 } },
                X64::Sse { i: Sse::Psrlw { d: 2, imm: 8 } },
                X64::Sse { i: Sse::Movdqa { d: 6, s: 2 } },
                X64::Sse { i: Sse::Psrlw { d: 6, imm: 8 } },
                X64::MovLoad { d: 0, b: 4, disp: 80 },
                X64::MovLoad { d: 10, b: 4, disp: 88 },
            ];
            assert(a@ =~= x64s(o, rel));
            encs_into(out, a);
        },
        Op::Ret => {
            let a: &[X64] = &[
                X64::MovRR { d: 0, s: 7 },
                X64::AddImm8 { d: 4, imm: 24 },
                X64::Pop { d: 15 },
                X64::Pop { d: 14 },
                X64::Pop { d: 13 },
                X64::Pop { d: 12 },
                X64::Pop { d: 3 },
                X64::Pop { d: 5 },
                X64::Ret,
            ];
            assert(a@ =~= x64s(o, rel));
            encs_into(out, a);
        },
        Op::VMaskNarrow => {
            let a: &[X64] = &[
                X64::Sse { i: Sse::Movdqa { d: 5, s: 4 } },
                X64::Sse { i: Sse::Psrlw { d: 5, imm: 4 } },
                X64::Sse { i: Sse::Pand { d: 5, s: 2 } },
                X64::Sse { i: Sse::Packuswb { d: 5, s: 6 } },
                X64::Sse { i: Sse::MovqRX { d: 12, s: 5 } },
            ];
            assert(a@ =~= x64s(o, rel));
            encs_into(out, a);
        },
        Op::VFirst => {
            let a: &[X64] = &[
                X64::Bits { i: Bits::Tzcnt { d: 12, s: 12 } },
                X64::MovRR { d: 5, s: 12 },
                X64::Bits { i: Bits::ShrImm8 { d: 5, imm: 2 } },
                X64::Bits { i: Bits::AddRR { d: 2, s: 5 } },
            ];
            assert(a@ =~= x64s(o, rel));
            encs_into(out, a);
        },
        Op::VConstPair { k } => {
            let a: &[X64] = &[
                X64::Sse { i: Sse::MovdquBD { d: xq_exec(16 + 2 * k), b: 9, disp: 256 + 32 * k } },
                X64::Sse { i: Sse::MovdquBD { d: xq_exec(17 + 2 * k), b: 9, disp: 272 + 32 * k } },
            ];
            assert(a@ =~= x64s(o, rel));
            encs_into(out, a);
        },
        Op::VLoad | Op::VConst { .. } | Op::VSub { .. } | Op::VAtLeast { .. } | Op::VAbove { .. } | Op::VOr | Op::VAnd
        | Op::VRange { .. } => {
            assert(x64s(o, rel) == xvops(o));
            xvops_into(out, o);
        },
        _ => {
            let (i, j): (X64, Option<X64>) = match o {
                Op::Jump { .. } => (X64::Jmp { rel }, None),
                Op::Br { cond, .. } => (X64::Jcc { cc: xcc_exec(cond), rel }, None),
                Op::BrPos { nz, .. } => (X64::TestR { a: 2 }, Some(X64::Jcc { cc: xccz_exec(nz), rel })),
                Op::BrW { r, nz, .. } => (X64::TestRW { a: xp_exec(r) }, Some(X64::Jcc { cc: xccz_exec(nz), rel })),
                Op::BrX { r, nz, .. } => (X64::TestR { a: xp_exec(r) }, Some(X64::Jcc { cc: xccz_exec(nz), rel })),
                Op::CmpPosLen => (X64::CmpRR { a: 2, b: 6 }, None),
                Op::CmpWImm { n, imm } => (X64::CmpImm32W { a: xp_exec(n), imm }, None),
                Op::CmpTemps => (X64::CmpRRW { a: 12, b: 13 }, None),
                Op::CmpLeft16 => (X64::CmpImm8 { a: 12, imm: 16 }, None),
                Op::CmpEndNone => (X64::CmpImm8 { a: 0, imm: 0xFF }, None),
                Op::LoadUnit { t, m } => (X64::MovzxLoad { d: xp_exec(t), b: 7, x: xp_exec(m) }, None),
                Op::LoadTable { t, b } => (X64::MovzxLoad { d: xp_exec(t), b: xp_exec(b), x: xp_exec(t) }, None),
                Op::IncPos => (X64::AddImm8 { d: 2, imm: 1 }, None),
                Op::AddPos16 => (X64::AddImm8 { d: 2, imm: 16 }, None),
                Op::PrevPos { t } => (X64::MovRR { d: xp_exec(t), s: 2 }, Some(X64::SubImm8 { d: xp_exec(t), imm: 1 })),
                Op::SetW { t, imm } => (X64::MovImm32 { d: xp_exec(t), imm }, None),
                Op::Answer => (X64::MovRR { d: 7, s: 0 }, None),
                Op::MarkEnd => (X64::MovRR { d: 0, s: 2 }, None),
                Op::UnitsLeft => (X64::MovRR { d: 12, s: 6 }, Some(X64::SubRR { d: 12, s: 2 })),
                Op::MarkTry => (X64::MovRR { d: 14, s: 2 }, None),
                Op::BackToTry => (X64::MovRR { d: 2, s: 14 }, None),
                Op::SetTries { imm } => (X64::MovImm32 { d: 15, imm }, None),
                Op::DecTries => (X64::SubImm8W { d: 15, imm: 1 }, None),
                Op::StorePos { b, k } => (X64::MovStore { b: xp_exec(b), disp: 8 * k, s: 2 }, None),
                Op::StoreOut { t, k } => (X64::MovStore { b: 1, disp: 8 * k, s: xp_exec(t) }, None),
                Op::StorePath { t, k } => (X64::MovStore { b: 8, disp: 8 * k, s: xp_exec(t) }, None),
                Op::LoadPath { t, k } => (X64::MovLoad { d: xp_exec(t), b: 8, disp: 8 * k }, None),
                Op::AddImm { d, n, imm } => if d == n {
                    (xaddi_exec(xp_exec(d), imm), None)
                } else {
                    (xget_exec(xp_exec(d), n), Some(xaddi_exec(xp_exec(d), imm)))
                },
                Op::SubImm { d, n, imm } => if d == n {
                    (xsubi_exec(xp_exec(d), imm), None)
                } else {
                    (xget_exec(xp_exec(d), n), Some(xsubi_exec(xp_exec(d), imm)))
                },
                Op::AddReg { d, n, m } => (
                    xget_exec(xp_exec(d), n),
                    Some(X64::Bits { i: Bits::AddRR { d: xp_exec(d), s: xp_exec(m) } }),
                ),
                Op::Mov { d, s } => if xspilled_exec(d) {
                    (X64::MovStore { b: 4, disp: xspill_disp_exec(d), s: xp_exec(s) }, None)
                } else {
                    (xget_exec(xp_exec(d), s), None)
                },
                Op::CmpReg { n, m } => if xspilled_exec(m) {
                    (xget_exec(5, m), Some(X64::CmpRR { a: xp_exec(n), b: 5 }))
                } else if xspilled_exec(n) {
                    (xget_exec(5, n), Some(X64::CmpRR { a: 5, b: xp_exec(m) }))
                } else {
                    (X64::CmpRR { a: xp_exec(n), b: xp_exec(m) }, None)
                },
                Op::ChargeHeap { imm } => (xsubi_exec(15, imm), None),
                Op::ChargeCalls { imm } => (xsubiw_exec(11, imm), None),
                Op::LoadBlk { t, k } => (X64::MovLoad { d: xp_exec(t), b: 1, disp: 8 * k }, None),
                Op::StoreBlk { t, k } => (X64::MovStore { b: 1, disp: 8 * k, s: xp_exec(t) }, None),
                Op::StoreFrame { t, k } => (X64::MovStore { b: 0, disp: 8 * k, s: xp_exec(t) }, None),
                Op::LoadFrame { t, k } => (X64::MovLoad { d: xp_exec(t), b: 10, disp: 8 * k }, None),
                Op::FrameAlign => (X64::MovRR { d: 3, s: 10 }, Some(X64::Bits { i: Bits::AndImm8 { d: 3, imm: 7 } })),
                // No other operation is of the lowered subset.
                _ => (X64::Ret, None),
            };
            match j {
                None => {
                    let a: &[X64] = &[i];
                    assert(a@ =~= x64s(o, rel));
                    encs_into(out, a);
                },
                Some(j) => {
                    let a: &[X64] = &[i, j];
                    assert(a@ =~= x64s(o, rel));
                    encs_into(out, a);
                },
            }
        },
    }
}

// ---------------------------------------------------------------------
// The placement.

/// A relink changes only a branch's offset field, which no lowering reads:
/// operation `q` relinked lowers, measures, branches and is of the lowered
/// subset as it did.
proof fn lemma_relink_x64(os: Seq<Op>, q: int, rel: u32)
    requires
        0 <= q < os.len(),
    ensures
        relink(os).len() == os.len(),
        x64s(relink(os)[q], rel) == x64s(os[q], rel),
        xslen(relink(os)[q]) == xslen(os[q]),
        nbranch(relink(os)[q]) == nbranch(os[q]),
        x64_low(relink(os)[q]) == x64_low(os[q]),
        xlowers(relink(os)[q]) == xlowers(os[q]),
{
    assert(relink(os)[q] == relink_op(os, q));
}

/// The bytes of `os`'s lowerings placed by [`xpos`], each branch's rel32
/// field to its target operation ([`xbytes`]), computed; `None` only when
/// memory for them cannot be had. The operations are the emitters' read
/// back, branches as placed in words (`os`, whose code is `is`), and the
/// bytes are those of `os` relinked, the operations the x86-64 theorems
/// are about.
// A branch's target word is proved in the code, so not negative.
#[allow(clippy::cast_sign_loss)]
fn emit_x64_ops(os: &Vec<Op>, Ghost(is): Ghost<Seq<Insn>>) -> (r: Option<Vec<u8>>)
    requires
        codes(os@, is),
        forall|pc: int| 0 <= pc < is.len() ==> wf(#[trigger] is[pc]) || wf_bt(is[pc]),
        aflags_ok(is),
        is.len() <= MAX_WORDS,
        xplace_ok(relink(os@)),
    ensures
        r matches Some(b) ==> b@ == xbytes(relink(os@)),
{
    let ghost rs = relink(os@);
    let n = os.len();
    proof {
        link::lemma_relink_pos(os@, n as int);
        lemma_pos(os@, 0);
        lemma_pos_mono(os@, 0, n as int);
        lemma_xpos_mono(rs, 0, n as int);
    }
    // Each operation's first byte, and the code's words.
    let mut xs: Vec<u32> = Vec::new();
    if try_reserve_exact(&mut xs, n + 1).is_err() {
        return None;
    }
    push_within(&mut xs, 0);
    let mut nw: usize = 0;
    let mut q: usize = 0;
    while q < n
        invariant
            n == os@.len(),
            rs == relink(os@),
            rs.len() == n,
            wlen(os@) == is.len() <= MAX_WORDS,
            xplace_ok(rs),
            q <= n,
            xs@.len() == q + 1,
            n + 1 <= spec_capacity(&xs),
            forall|j: int| 0 <= j <= q ==> #[trigger] xs@[j] == xpos(rs, j),
            nw == pos(os@, q as int),
        decreases n - q,
    {
        let o = os[q];
        proof {
            lemma_relink_x64(os@, q as int, 0);
            lemma_xpos_mono(rs, q + 1, n as int);
            lemma_pos(os@, q as int);
            lemma_pos_mono(os@, q + 1, n as int);
        }
        let x = xs[q] + xslen_exec(o);
        push_within(&mut xs, x);
        nw += alen_exec(o);
        q += 1;
    }
    // Each operation's index at its first word: a branch's target
    // operation, found by the word it names.
    let mut wop: Vec<u32> = Vec::new();
    if try_reserve_exact(&mut wop, nw + 1).is_err() {
        return None;
    }
    let mut q: usize = 0;
    while q < n
        invariant
            n == os@.len(),
            n <= wlen(os@) == is.len() <= MAX_WORDS,
            nw == wlen(os@),
            q <= n,
            wop@.len() == pos(os@, q as int),
            nw + 1 <= spec_capacity(&wop),
            forall|p: int| 0 <= p < q ==> #[trigger] wop@[pos(os@, p)] == p,
        decreases n - q,
    {
        let o = os[q];
        let l = alen_exec(o);
        proof {
            lemma_pos(os@, q as int);
            lemma_pos_mono(os@, q + 1, n as int);
        }
        let ghost w0 = wop@;
        push_within(&mut wop, q as u32);
        let mut j: usize = 1;
        while j < l
            invariant
                1 <= j <= l,
                l == alen(o),
                w0.len() == pos(os@, q as int),
                pos(os@, q + 1) == pos(os@, q as int) + l,
                pos(os@, q + 1) <= nw,
                nw + 1 <= spec_capacity(&wop),
                wop@.len() == w0.len() + j,
                forall|i: int| 0 <= i < w0.len() ==> #[trigger] wop@[i] == w0[i],
                wop@[w0.len() as int] == q,
            decreases l - j,
        {
            push_within(&mut wop, q as u32);
            j += 1;
        }
        proof {
            assert forall|p: int| 0 <= p < q + 1 implies #[trigger] wop@[pos(os@, p)] == p by {
                if p < q {
                    lemma_pos_mono(os@, p + 1, q as int);
                    lemma_pos(os@, p);
                    lemma_pos_in(os@, p);
                }
            }
        }
        q += 1;
    }
    proof {
        lemma_pos_in(os@, n as int);
    }
    push_within(&mut wop, n as u32);
    proof {
        assert forall|p: int| 0 <= p <= n implies #[trigger] wop@[pos(os@, p)] == p by {
            if p < n {
                lemma_pos_mono(os@, p + 1, n as int);
                lemma_pos(os@, p);
                lemma_pos_in(os@, p);
            }
        }
    }
    // The bytes, each operation's lowering in turn.
    let total = xs[n] as usize;
    let mut out: Vec<u8> = Vec::new();
    if try_reserve_exact(&mut out, total).is_err() {
        return None;
    }
    proof {
        lemma_xcode_len(rs, 0);
    }
    let mut q: usize = 0;
    let mut w: usize = 0;
    while q < n
        invariant
            n == os@.len(),
            rs == relink(os@),
            rs.len() == n,
            codes(os@, is),
            forall|pc: int| 0 <= pc < is.len() ==> wf(#[trigger] is[pc]) || wf_bt(is[pc]),
            aflags_ok(is),
            wlen(os@) == is.len() <= MAX_WORDS,
            xplace_ok(rs),
            q <= n,
            xs@.len() == n + 1,
            forall|j: int| 0 <= j <= n ==> #[trigger] xs@[j] == xpos(rs, j),
            wop@.len() == wlen(os@) + 1,
            forall|p: int| 0 <= p <= n ==> #[trigger] wop@[pos(os@, p)] == p,
            total == xpos(rs, n as int),
            total <= spec_capacity(&out),
            w == pos(os@, q as int),
            out@ == xbytes_to(rs, q as int),
            out@.len() == xpos(rs, q as int),
        decreases n - q,
    {
        let o = os[q];
        proof {
            lemma_relink_x64(os@, q as int, 0);
            lemma_pos(os@, q as int);
            lemma_pos_in(os@, q as int);
            lemma_pos_mono(os@, q + 1, n as int);
            lemma_xpos_mono(rs, q + 1, n as int);
            lemma_xpos_mono(rs, 0, n as int);
        }
        let rel = if nbranch_exec(o) {
            let t = target_exec(o, w);
            let ghost p = ntarget(q as int, rs[q as int]);
            proof {
                link::lemma_relink_at(os@, is, q as int);
                assert(1 <= p <= n);
                lemma_pos_in(os@, p);
            }
            let p = wop[t as usize] as usize;
            proof {
                lemma_xpos_mono(rs, p as int, n as int);
            }
            rel_exec(xs[p], xs[q + 1])
        } else {
            0
        };
        proof {
            lemma_relink_x64(os@, q as int, rel);
            assert(rel == xrel(rs, q as int));
            assert(xop(rs, q as int) == x64s(o, rel));
            lemma_xslots(o, rel);
            lemma_xcode_len(rs, q + 1);
        }
        xop_into(&mut out, o, rel);
        w += alen_exec(o);
        q += 1;
    }
    Some(out)
}

/// The x86-64 bytes of the emitters' operations `ops` relinked
/// ([`xbytes`]), computed; `None` only when memory for them cannot be had.
/// Its premises are what `emit::encode` proves of the operations it
/// encodes: every word in a profile's subset, the flags rule, at most
/// `EMIT_MAX` words, and the relinked operations `x64_code`.
#[allow(dead_code)]
pub(crate) fn emit_x64(ops: &Ops) -> (r: Option<Vec<u8>>)
    requires
        forall|pc: int| 0 <= pc < ops@.len() ==> wf(#[trigger] ops@[pc]) || wf_bt(ops@[pc]),
        aflags_ok(ops@),
        ops@.len() <= EMIT_MAX,
        x64_code(relink(ops.ops())),
    ensures
        r matches Some(b) ==> b@ == xbytes(relink(ops.ops())),
{
    let os = match ops.ops_exec() {
        Some(v) => v,
        None => return None,
    };
    proof {
        ops.lemma_ops();
        lemma_x64_code_place_ok(relink(ops.ops()));
    }
    emit_x64_ops(&os, Ghost(ops@))
}

/// [`emit_x64`] for the backtracking emitter's operations
/// (`btemit::emit`): every word of the profile's (`check::wf_bt`), the
/// flags rule, at most `btenc::MAX_WORDS` words, and the relinked
/// operations `xbt::x64_code_bt`.
pub(crate) fn emit_x64_bt(ops: &Ops) -> (r: Option<Vec<u8>>)
    requires
        forall|pc: int| 0 <= pc < ops@.len() ==> wf_bt(#[trigger] ops@[pc]),
        aflags_ok(ops@),
        ops@.len() <= MAX_WORDS,
        x64_code_bt(relink(ops.ops())),
    ensures
        r matches Some(b) ==> b@ == xbytes(relink(ops.ops())),
{
    let os = match ops.ops_exec() {
        Some(v) => v,
        None => return None,
    };
    proof {
        ops.lemma_ops();
        lemma_x64_code_bt_place_ok(relink(ops.ops()));
    }
    emit_x64_ops(&os, Ghost(ops@))
}

} // verus!

#[cfg(test)]
pub(crate) mod tests {
    use super::super::super::super::btvalidate::vscan_b;
    use super::super::super::super::check::Cond;
    use super::super::super::super::emit::{
        emit, encode, encode_find_of, encode_find_x64_of, encode_x64,
    };
    use super::super::super::super::tests::corpus;
    use super::super::super::super::{Program, lower, lower_dense};
    use super::super::super::{Op, Ops, alen_exec};
    use super::super::tests::enc_exec;
    use super::super::{
        Bits, Cc, X64, xepi_exec, xpro_exec, xvfirst_exec, xvmask_exec, xvops_exec, xvpair_exec,
    };
    use super::{emit_x64, emit_x64_bt};

    /// `o`'s lowering with rel32 field `rel`, written again from
    /// `op::x64::x64s`'s table for the tests.
    fn lowering(o: Op, rel: u32) -> Vec<X64> {
        const XP: [u8; 18] = [
            7, 6, 2, 1, 8, 9, 0, 10, 11, 3, 12, 13, 14, 15, 8, 14, 10, 15,
        ];
        let xp = |v: u32| XP[v as usize];
        // The backtracking file's spilled registers' words, from rsp.
        let spill = |v: u32| match v {
            4 => Some(80),
            7 => Some(88),
            12 => Some(8),
            17 => Some(0),
            _ => None,
        };
        let get = |d: u8, v: u32| match spill(v) {
            Some(disp) => X64::MovLoad { d, b: 4, disp },
            None => X64::MovRR { d, s: xp(v) },
        };
        let cc = |c: Cond| match c {
            Cond::Eq => Cc::E,
            Cond::Ne => Cc::Ne,
            Cond::Hs => Cc::Ae,
            Cond::Lo => Cc::B,
            Cond::Hi => Cc::A,
            Cond::Ls => Cc::Be,
        };
        let z = |nz: bool| if nz { Cc::Ne } else { Cc::E };
        // An immediate below 0x80 takes the imm8 form.
        let add = |d: u8, imm: u32| {
            if imm < 0x80 {
                X64::AddImm8 { d, imm: imm as u8 }
            } else {
                X64::AddImm32 { d, imm }
            }
        };
        let sub = |d: u8, imm: u32| {
            if imm < 0x80 {
                X64::SubImm8 { d, imm: imm as u8 }
            } else {
                X64::SubImm32 { d, imm }
            }
        };
        match o {
            Op::Entry => xpro_exec(),
            Op::Ret => xepi_exec(),
            Op::VMaskNarrow => xvmask_exec(),
            Op::VFirst => xvfirst_exec(),
            Op::VConstPair { k } => xvpair_exec(k),
            Op::VLoad
            | Op::VConst { .. }
            | Op::VSub { .. }
            | Op::VAtLeast { .. }
            | Op::VAbove { .. }
            | Op::VOr
            | Op::VAnd
            | Op::VRange { .. } => xvops_exec(o),
            Op::Jump { .. } => vec![X64::Jmp { rel }],
            Op::Br { cond, .. } => vec![X64::Jcc { cc: cc(cond), rel }],
            Op::BrPos { nz, .. } => vec![X64::TestR { a: 2 }, X64::Jcc { cc: z(nz), rel }],
            Op::BrW { r, nz, .. } => vec![X64::TestRW { a: xp(r) }, X64::Jcc { cc: z(nz), rel }],
            Op::BrX { r, nz, .. } => vec![X64::TestR { a: xp(r) }, X64::Jcc { cc: z(nz), rel }],
            Op::CmpPosLen => vec![X64::CmpRR { a: 2, b: 6 }],
            Op::CmpWImm { n, imm } => vec![X64::CmpImm32W { a: xp(n), imm }],
            Op::CmpTemps => vec![X64::CmpRRW { a: 12, b: 13 }],
            Op::CmpLeft16 => vec![X64::CmpImm8 { a: 12, imm: 16 }],
            Op::CmpEndNone => vec![X64::CmpImm8 { a: 0, imm: 0xFF }],
            Op::LoadUnit { t, m } => vec![X64::MovzxLoad {
                d: xp(t),
                b: 7,
                x: xp(m),
            }],
            Op::LoadTable { t, b } => vec![X64::MovzxLoad {
                d: xp(t),
                b: xp(b),
                x: xp(t),
            }],
            Op::IncPos => vec![X64::AddImm8 { d: 2, imm: 1 }],
            Op::AddPos16 => vec![X64::AddImm8 { d: 2, imm: 16 }],
            Op::PrevPos { t } => vec![
                X64::MovRR { d: xp(t), s: 2 },
                X64::SubImm8 { d: xp(t), imm: 1 },
            ],
            Op::SetW { t, imm } => vec![X64::MovImm32 { d: xp(t), imm }],
            Op::Answer => vec![X64::MovRR { d: 7, s: 0 }],
            Op::MarkEnd => vec![X64::MovRR { d: 0, s: 2 }],
            Op::UnitsLeft => vec![X64::MovRR { d: 12, s: 6 }, X64::SubRR { d: 12, s: 2 }],
            Op::MarkTry => vec![X64::MovRR { d: 14, s: 2 }],
            Op::BackToTry => vec![X64::MovRR { d: 2, s: 14 }],
            Op::SetTries { imm } => vec![X64::MovImm32 { d: 15, imm }],
            Op::DecTries => vec![X64::SubImm8W { d: 15, imm: 1 }],
            Op::StorePos { b, k } => vec![X64::MovStore {
                b: xp(b),
                disp: 8 * k,
                s: 2,
            }],
            Op::StoreOut { t, k } => vec![X64::MovStore {
                b: 1,
                disp: 8 * k,
                s: xp(t),
            }],
            Op::StorePath { t, k } => vec![X64::MovStore {
                b: 8,
                disp: 8 * k,
                s: xp(t),
            }],
            Op::LoadPath { t, k } => vec![X64::MovLoad {
                d: xp(t),
                b: 8,
                disp: 8 * k,
            }],
            Op::AddImm { d, n, imm } if d == n => vec![add(xp(d), imm)],
            Op::AddImm { d, n, imm } => vec![get(xp(d), n), add(xp(d), imm)],
            Op::SubImm { d, n, imm } if d == n => vec![sub(xp(d), imm)],
            Op::SubImm { d, n, imm } => vec![get(xp(d), n), sub(xp(d), imm)],
            Op::AddReg { d, n, m } => vec![
                get(xp(d), n),
                X64::Bits {
                    i: Bits::AddRR { d: xp(d), s: xp(m) },
                },
            ],
            Op::Mov { d, s } => match spill(d) {
                Some(disp) => vec![X64::MovStore {
                    b: 4,
                    disp,
                    s: xp(s),
                }],
                None => vec![get(xp(d), s)],
            },
            Op::CmpReg { n, m } => match (spill(n), spill(m)) {
                (_, Some(_)) => vec![get(5, m), X64::CmpRR { a: xp(n), b: 5 }],
                (Some(_), None) => vec![get(5, n), X64::CmpRR { a: 5, b: xp(m) }],
                (None, None) => vec![X64::CmpRR { a: xp(n), b: xp(m) }],
            },
            Op::ChargeHeap { imm } => vec![sub(15, imm)],
            Op::ChargeCalls { imm } => vec![if imm < 0x80 {
                X64::SubImm8W {
                    d: 11,
                    imm: imm as u8,
                }
            } else {
                X64::SubImm32W { d: 11, imm }
            }],
            Op::LoadBlk { t, k } => vec![X64::MovLoad {
                d: xp(t),
                b: 1,
                disp: 8 * k,
            }],
            Op::StoreBlk { t, k } => vec![X64::MovStore {
                b: 1,
                disp: 8 * k,
                s: xp(t),
            }],
            Op::StoreFrame { t, k } => vec![X64::MovStore {
                b: 0,
                disp: 8 * k,
                s: xp(t),
            }],
            Op::LoadFrame { t, k } => vec![X64::MovLoad {
                d: xp(t),
                b: 10,
                disp: 8 * k,
            }],
            Op::FrameAlign => vec![
                X64::MovRR { d: 3, s: 10 },
                X64::Bits {
                    i: Bits::AndImm8 { d: 3, imm: 7 },
                },
            ],
            _ => panic!("{o:?} has no x86-64 lowering"),
        }
    }

    /// A branch's offset field in words and its width.
    fn branch(o: Op) -> Option<(u32, u32)> {
        match o {
            Op::Jump { imm } => Some((imm, 26)),
            Op::Br { imm, .. }
            | Op::BrPos { imm, .. }
            | Op::BrW { imm, .. }
            | Op::BrX { imm, .. } => Some((imm, 19)),
            _ => None,
        }
    }

    /// The bytes of `os` placed, computed apart from `emit_x64`: each
    /// operation's lowering, encoded, a branch's rel32 field the bytes
    /// from its lowering's end to the first byte of the operation that
    /// starts at the word its offset field names.
    // The words and bytes are far under 2^31, and the rel32 field is the
    // distance's two's complement.
    #[allow(
        clippy::cast_possible_wrap,
        clippy::cast_possible_truncation,
        clippy::cast_sign_loss
    )]
    pub(crate) fn placed(os: &[Op]) -> Vec<u8> {
        placed_insns(os)
            .into_iter()
            .flat_map(|(_, i)| enc_exec(i))
            .collect()
    }

    /// The instructions of `os` placed as [`placed`] places them, each with
    /// the byte it starts at: what a run of the placed code fetches.
    #[allow(
        clippy::cast_possible_wrap,
        clippy::cast_possible_truncation,
        clippy::cast_sign_loss
    )]
    pub(crate) fn placed_insns(os: &[Op]) -> Vec<(usize, X64)> {
        let mut words = vec![0usize];
        let mut bytes = vec![0usize];
        for o in os {
            words.push(words.last().unwrap() + alen_exec(*o));
            let n: usize = lowering(*o, 0).into_iter().map(|i| enc_exec(i).len()).sum();
            bytes.push(bytes.last().unwrap() + n);
        }
        let mut out = Vec::new();
        let mut at = 0usize;
        for (q, o) in os.iter().enumerate() {
            let rel = match branch(*o) {
                None => 0,
                Some((imm, bits)) => {
                    let d = if imm >= 1 << (bits - 1) {
                        i64::from(imm) - (1i64 << bits)
                    } else {
                        i64::from(imm)
                    };
                    let t = words[q] as i64 + d;
                    let p = words
                        .iter()
                        .position(|&w| w as i64 == t)
                        .unwrap_or_else(|| {
                            panic!("operation {q}: no operation starts at word {t}")
                        });
                    (bytes[p] as i64 - bytes[q + 1] as i64) as i32 as u32
                }
            };
            for i in lowering(*o, rel) {
                out.push((at, i));
                at += enc_exec(i).len();
            }
        }
        out
    }

    /// For every one-pass and dense program in the corpus, anchored and
    /// find code, `encode_x64`'s and `encode_find_x64`'s bytes are each
    /// operation's lowering encoded in turn, its branches' rel32 fields
    /// reaching their targets' first bytes ([`placed`]), and their words
    /// and heads are `encode`'s and `encode_find`'s.
    #[test]
    fn places_the_corpus() {
        let (mut n, mut most) = (0, 0);
        let mut same = |p: &Program, name: &str| {
            if let Some((ws, heads, _)) = encode(p) {
                let (xw, xh, xb, _) =
                    encode_x64(p).unwrap_or_else(|| panic!("{name}: x86-64 placement refused"));
                assert_eq!(xw, ws, "{name}: words");
                assert_eq!(xh, heads, "{name}: heads");
                let (is, _, _) = emit(p).unwrap();
                let os = is.ops_exec().unwrap();
                assert_eq!(xb, placed(&os), "{name}: bytes");
                n += 1;
                most = most.max(xb.len());
            }
            if let Some((ws, heads, _, _, _)) = encode_find_of(p) {
                let (xw, xh, xb, is) = encode_find_x64_of(p)
                    .unwrap_or_else(|| panic!("{name}: x86-64 find placement refused"));
                assert_eq!(xw, ws, "{name}: find words");
                assert_eq!(xh, heads, "{name}: find heads");
                let os = is.ops_exec().unwrap();
                assert_eq!(xb, placed(&os), "{name}: find bytes");
                n += 1;
                most = most.max(xb.len());
            }
        };
        corpus(|re, _, name| {
            let Some(lin) = re.program().linear() else {
                return;
            };
            if let Some(op) = lin.onepass_table() {
                let p = lower(op).unwrap();
                same(&p, name);
            }
            let Some(built) = lin.regex() else { return };
            let Some(d) = super::super::super::super::super::dense::build(
                &built.hir,
                lin.facts.newline,
                lin.facts.synthetic,
            ) else {
                return;
            };
            for k in 0..12 {
                if let Some(p) = lower_dense(&d.fwd, k, d.newline) {
                    same(&p, &format!("{name} dense {k}"));
                }
            }
        });
        eprintln!("placed {n} programs as x86-64; the largest {most} bytes");
        assert!(n > 200, "{n} programs");
    }

    /// The prologue's bytes, written by hand from the SDM (as
    /// `frame_encodings` derives them).
    const PROLOGUE: &[u8] = &[
        0xF3, 0x0F, 0x1E, 0xFA, 0x40, 0x55, 0x40, 0x53, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41,
        0x57, 0x48, 0x83, 0xEC, 0x18, 0x66, 0x40, 0x0F, 0x74, 0xD2, 0x66, 0x40, 0x0F, 0x71, 0xD2,
        0x08, 0x66, 0x40, 0x0F, 0x6F, 0xF2, 0x66, 0x40, 0x0F, 0x71, 0xD6, 0x08, 0x48, 0x8B, 0x44,
        0x24, 0x50, 0x4C, 0x8B, 0x54, 0x24, 0x58,
    ];

    /// The epilogue's bytes, written by hand from the SDM.
    const EPILOGUE: &[u8] = &[
        0x48, 0x89, 0xF8, 0x48, 0x83, 0xC4, 0x18, 0x41, 0x5F, 0x41, 0x5E, 0x41, 0x5D, 0x41, 0x5C,
        0x40, 0x5B, 0x40, 0x5D, 0xC3,
    ];

    fn ops_of(os: &[Op]) -> Ops {
        let mut ops = Ops::new();
        for o in os {
            ops.push(*o);
        }
        ops
    }

    /// Two small programs placed, against bytes written by hand from the
    /// SDM Vol. 2 opcode rows: a forward branch over one operation and a
    /// backward jump.
    #[test]
    fn places_small_programs() {
        // Words: 0 Entry, 1 BrPos (to word 1 + 2, the return), 2 Answer,
        // 3 Ret. TEST r/m64, r64: REX.W + 85 /r, test rdx, rdx: 48 85 D2;
        // JNE rel32: 0F 85 cd, over the 3 bytes of mov rdi, rax (REX.W +
        // 89 /r: 48 89 C7).
        let ops = ops_of(&[
            Op::Entry,
            Op::BrPos { nz: true, imm: 2 },
            Op::Answer,
            Op::Ret,
        ]);
        let want = [
            PROLOGUE,
            &[0x48, 0x85, 0xD2],
            &[0x0F, 0x85, 0x03, 0x00, 0x00, 0x00],
            &[0x48, 0x89, 0xC7],
            EPILOGUE,
        ]
        .concat();
        assert_eq!(emit_x64(&ops), Some(want));
        // Words: 0 Entry, 1 IncPos, 2 Jump (to word 2 - 1, the IncPos), 3
        // Ret. ADD r/m64, imm8: REX.W + 83 /0 ib, add rdx, 1: 48 83 C2 01;
        // JMP rel32: E9 cd, back over itself (5) and the add (4): -9.
        let ops = ops_of(&[Op::Entry, Op::IncPos, Op::Jump { imm: 0x3FF_FFFF }, Op::Ret]);
        let want = [
            PROLOGUE,
            &[0x48, 0x83, 0xC2, 0x01],
            &[0xE9, 0xF7, 0xFF, 0xFF, 0xFF],
            EPILOGUE,
        ]
        .concat();
        assert_eq!(emit_x64(&ops), Some(want));
    }

    /// A small program of the backtracking file's own operations placed
    /// (`emit_x64_bt`), against bytes written by hand from the SDM Vol. 2
    /// opcode rows (MOV 8B /r and 89 /r with a disp8, ADD and SUB 83 /0
    /// and /5 ib, CMP 39 /r, TEST 85 /r, JNE 0F 85 cd; a SIB 24 for an rsp
    /// base). Words: 0
    /// Entry, 1 LoadBlk, 2 StoreBlk, 3 Mov into x17's spill word, 4 CmpReg
    /// with x7 read from `limit`'s stack word, 5 AddImm with d != n, 6 BrX
    /// (to word 8), 7 ChargeCalls, 8 LoadFrame, 9 StoreFrame, 10 Ret.
    #[test]
    fn places_small_bt_programs() {
        let ops = ops_of(&[
            Op::Entry,
            Op::LoadBlk { t: 2, k: 3 },
            Op::StoreBlk { t: 11, k: 4 },
            Op::Mov { d: 17, s: 2 },
            Op::CmpReg { n: 16, m: 7 },
            Op::AddImm {
                d: 16,
                n: 6,
                imm: 0x48,
            },
            Op::BrX {
                r: 14,
                nz: true,
                imm: 2,
            },
            Op::ChargeCalls { imm: 1 },
            Op::LoadFrame { t: 9, k: 2 },
            Op::StoreFrame { t: 14, k: 1 },
            Op::Ret,
        ]);
        let want = [
            PROLOGUE,
            // mov rdx, [rcx + 24]: REX.W 48, ModRM 01 010 001, disp8.
            &[0x48, 0x8B, 0x51, 0x18],
            // mov [rcx + 32], r13: REX.W.R 4C, ModRM 01 101 001.
            &[0x4C, 0x89, 0x69, 0x20],
            // mov [rsp + 0], rdx: REX.W 48, ModRM 01 010 100, SIB 24.
            &[0x48, 0x89, 0x54, 0x24, 0x00],
            // mov rbp, [rsp + 88]: REX.W 48, ModRM 01 101 100, SIB 24; cmp
            // r10, rbp: REX.W.B 49, ModRM 11 101 010.
            &[0x48, 0x8B, 0x6C, 0x24, 0x58],
            &[0x49, 0x39, 0xEA],
            // mov r10, rax: REX.W.B 49, ModRM 11 000 010; add r10, 0x48:
            // REX.W.B 49, 83 /0 ib.
            &[0x49, 0x89, 0xC2],
            &[0x49, 0x83, 0xC2, 0x48],
            // test r8, r8: REX.W.R.B 4D, ModRM 11 000 000; jne over the 4
            // bytes of the charge.
            &[0x4D, 0x85, 0xC0],
            &[0x0F, 0x85, 0x04, 0x00, 0x00, 0x00],
            // sub r11d, 1: REX.B 41, 83 /5 ib.
            &[0x41, 0x83, 0xEB, 0x01],
            // mov rbx, [r10 + 16]: REX.W.B 49, ModRM 01 011 010.
            &[0x49, 0x8B, 0x5A, 0x10],
            // mov [rax + 8], r8: REX.W.R 4C, ModRM 01 000 000.
            &[0x4C, 0x89, 0x40, 0x08],
            EPILOGUE,
        ]
        .concat();
        assert_eq!(emit_x64_bt(&ops), Some(want.clone()));
        assert_eq!(placed(&ops.ops_exec().unwrap()), want);
    }

    /// The subject end's forms (BT-send) placed, against bytes written by
    /// hand from the SDM Vol. 2 opcode rows (MOV 89 /r and 8B /r, CMP 39
    /// /r; a SIB 24 for an rsp base): x1 is rsi, x11 r13, x12 spill slot 2
    /// at `[rsp + 8]`. Words: 0 Entry, 1 `mov x12, x1`, 2 `cmp x11, x12`,
    /// 3 `cmp x11, x1`, 4 `mov x1, x11`, 5 Ret.
    #[test]
    fn places_the_end_forms() {
        let ops = ops_of(&[
            Op::Entry,
            Op::Mov { d: 12, s: 1 },
            Op::CmpReg { n: 11, m: 12 },
            Op::CmpReg { n: 11, m: 1 },
            Op::Mov { d: 1, s: 11 },
            Op::Ret,
        ]);
        let want = [
            PROLOGUE,
            // mov [rsp + 8], rsi: REX.W 48, ModRM 01 110 100, SIB 24, disp8.
            &[0x48, 0x89, 0x74, 0x24, 0x08],
            // mov rbp, [rsp + 8]: REX.W 48, ModRM 01 101 100, SIB 24; cmp
            // r13, rbp: REX.W.B 49, ModRM 11 101 101.
            &[0x48, 0x8B, 0x6C, 0x24, 0x08],
            &[0x49, 0x39, 0xED],
            // cmp r13, rsi: REX.W.B 49, ModRM 11 110 101.
            &[0x49, 0x39, 0xF5],
            // mov rsi, r13: REX.W.R 4C, ModRM 11 101 110.
            &[0x4C, 0x89, 0xEE],
            EPILOGUE,
        ]
        .concat();
        assert_eq!(emit_x64_bt(&ops), Some(want.clone()));
        assert_eq!(placed(&ops.ops_exec().unwrap()), want);
    }

    /// The call link's alignment test (BT-link S0, `and x9, x16, #7;
    /// cbnz x9`) placed, against bytes written by hand from the SDM Vol. 2
    /// opcode rows (MOV 89 /r, AND 83 /4 ib, TEST 85 /r, JNE 0F 85 cd): x9
    /// is rbx, x16 r10. Words: 0 Entry, 1 FrameAlign, 2 BrX (to word 4),
    /// 3 Ret, 4 Ret.
    #[test]
    fn places_the_align_test() {
        let ops = ops_of(&[
            Op::Entry,
            Op::FrameAlign,
            Op::BrX {
                r: 9,
                nz: true,
                imm: 2,
            },
            Op::Ret,
            Op::Ret,
        ]);
        let want = [
            PROLOGUE,
            // mov rbx, r10: REX.W.R 4C, ModRM 11 010 011.
            &[0x4C, 0x89, 0xD3],
            // and rbx, 7: REX.W 48, 83 /4 ib, ModRM 11 100 011.
            &[0x48, 0x83, 0xE3, 0x07],
            // test rbx, rbx: REX.W 48, ModRM 11 011 011; jne over the
            // first epilogue's 20 bytes.
            &[0x48, 0x85, 0xDB],
            &[0x0F, 0x85, 0x14, 0x00, 0x00, 0x00],
            EPILOGUE,
            EPILOGUE,
        ]
        .concat();
        assert_eq!(emit_x64_bt(&ops), Some(want.clone()));
        assert_eq!(placed(&ops.ops_exec().unwrap()), want);
    }

    /// The whole-view guard's compare (BT-scs, `cmp x12, x1`) placed,
    /// against bytes written by hand from the SDM Vol. 2 opcode rows (MOV
    /// 8B /r with a SIB 24 for an rsp base, CMP 39 /r): x12 is spill slot 2
    /// at `[rsp + 8]`, loaded into rbp, x1 rsi. Words: 0 Entry, 1 CmpReg,
    /// 2 Ret.
    #[test]
    fn places_the_view_guard_form() {
        let ops = ops_of(&[Op::Entry, Op::CmpReg { n: 12, m: 1 }, Op::Ret]);
        let want = [
            PROLOGUE,
            // mov rbp, [rsp + 8]: REX.W 48, ModRM 01 101 100, SIB 24, disp8.
            &[0x48, 0x8B, 0x6C, 0x24, 0x08],
            // cmp rbp, rsi: REX.W 48, ModRM 11 110 101.
            &[0x48, 0x39, 0xF5],
            EPILOGUE,
        ]
        .concat();
        assert_eq!(emit_x64_bt(&ops), Some(want.clone()));
        assert_eq!(placed(&ops.ops_exec().unwrap()), want);
    }

    /// The subject end stored into a restore frame's word 2 (BT-sx1, `str
    /// x1, [x6, #16]`) placed, against bytes written by hand from the SDM
    /// Vol. 2 opcode row (MOV 89 /r with a disp8): x1 is rsi, x6 rax.
    /// Words: 0 Entry, 1 StoreFrame, 2 Ret.
    #[test]
    fn places_the_frame_end_form() {
        let ops = ops_of(&[Op::Entry, Op::StoreFrame { t: 1, k: 2 }, Op::Ret]);
        let want = [
            PROLOGUE,
            // mov [rax + 16], rsi: REX.W 48, ModRM 01 110 000, disp8.
            &[0x48, 0x89, 0x70, 0x10],
            EPILOGUE,
        ]
        .concat();
        assert_eq!(emit_x64_bt(&ops), Some(want.clone()));
        assert_eq!(placed(&ops.ops_exec().unwrap()), want);
    }

    /// The call link's forms (BT-link, `ldr x16, [x3, #48]`, `sub x16,
    /// x16, #32`, `str x16, [x3, #48]`) placed, against bytes written by
    /// hand from the SDM Vol. 2 opcode rows (MOV 8B /r and 89 /r with a
    /// disp8, SUB 83 /5 ib): x16 is r10, x3 rcx. Words: 0 Entry, 1
    /// LoadBlk, 2 SubImm, 3 StoreBlk, 4 Ret.
    #[test]
    fn places_the_link_forms() {
        let ops = ops_of(&[
            Op::Entry,
            Op::LoadBlk { t: 16, k: 6 },
            Op::SubImm {
                d: 16,
                n: 16,
                imm: 32,
            },
            Op::StoreBlk { t: 16, k: 6 },
            Op::Ret,
        ]);
        let want = [
            PROLOGUE,
            // mov r10, [rcx + 48]: REX.WR 4C, ModRM 01 010 001, disp8.
            &[0x4C, 0x8B, 0x51, 0x30],
            // sub r10, 32: REX.WB 49, ModRM 11 101 010, imm8.
            &[0x49, 0x83, 0xEA, 0x20],
            // mov [rcx + 48], r10: REX.WR 4C, ModRM 01 010 001, disp8.
            &[0x4C, 0x89, 0x51, 0x30],
            EPILOGUE,
        ]
        .concat();
        assert_eq!(emit_x64_bt(&ops), Some(want.clone()));
        assert_eq!(placed(&ops.ops_exec().unwrap()), want);
    }

    /// One loop of the backtracking vector skip, as the backtracking
    /// emitter builds it (`btvalidate::vscan_b`, at word 0), placed against
    /// bytes written by hand from the SDM Vol. 2 opcode rows. Words: 0 the
    /// constants, 1 the units left, 2 their compare with 16, 3 the exit
    /// past the loop (word 15), 4 the load, 5-6 the range's test, 7-8 the
    /// narrowed mask, 9 its test (to word 12), 10 the step, 11 the jump back
    /// to word 1, 12-14 the first set lane. Bytes: 0, 18, 24, 28, 34, 40,
    /// 65, 91, 100, 104, 109, and 124 past the loop.
    #[test]
    fn places_a_vector_skip_loop() {
        let mut ops = Ops::new();
        vscan_b(&mut ops, 0);
        let os = ops.ops_exec().unwrap();
        let want: &[&[u8]] = &[
            // MOVDQU xmm1, xmm2/m128: F3 0F 6F /r (Vol. 2B, MOVDQU). movdqu
            // xmm8, [r9 + 0x100]: REX.RB 45, ModRM 10 000 001, disp32;
            // movdqu xmm9, [r9 + 0x110]: ModRM 10 001 001.
            &[0xF3, 0x45, 0x0F, 0x6F, 0x81, 0x00, 0x01, 0x00, 0x00],
            &[0xF3, 0x45, 0x0F, 0x6F, 0x89, 0x10, 0x01, 0x00, 0x00],
            // MOV r/m64, r64: REX.W + 89 /r. mov r12, rsi: REX.W.B 49, ModRM
            // 11 110 100. SUB r/m64, r64: REX.W + 29 /r. sub r12, rdx: ModRM
            // 11 010 100.
            &[0x49, 0x89, 0xF4],
            &[0x49, 0x29, 0xD4],
            // CMP r/m64, imm8: REX.W + 83 /7 ib. cmp r12, 16: ModRM 11 111
            // 100.
            &[0x49, 0x83, 0xFC, 0x10],
            // JB rel32: 0F 82 cd, from byte 34 to 124: 90.
            &[0x0F, 0x82, 0x5A, 0x00, 0x00, 0x00],
            // movdqu xmm0, [rdi + rdx]: REX 40, ModRM 00 000 100, SIB 00 010
            // 111.
            &[0xF3, 0x40, 0x0F, 0x6F, 0x04, 0x17],
            // The first exit range: movdqa xmm1, xmm0; psubb xmm1, xmm8;
            // movdqa xmm4, xmm1; pmaxub xmm4, xmm9; pcmpeqb xmm4, xmm9.
            &[0x66, 0x40, 0x0F, 0x6F, 0xC8],
            &[0x66, 0x41, 0x0F, 0xF8, 0xC8],
            &[0x66, 0x40, 0x0F, 0x6F, 0xE1],
            &[0x66, 0x41, 0x0F, 0xDE, 0xE1],
            &[0x66, 0x41, 0x0F, 0x74, 0xE1],
            // The narrowed mask: movdqa xmm5, xmm4; psrlw xmm5, 4; pand
            // xmm5, xmm2; packuswb xmm5, xmm6; movq r12, xmm5.
            &[0x66, 0x40, 0x0F, 0x6F, 0xEC],
            &[0x66, 0x40, 0x0F, 0x71, 0xD5, 0x04],
            &[0x66, 0x40, 0x0F, 0xDB, 0xEA],
            &[0x66, 0x40, 0x0F, 0x67, 0xEE],
            &[0x66, 0x49, 0x0F, 0x7E, 0xEC],
            // TEST r/m64, r64: REX.W + 85 /r. test r12, r12: REX.W.R.B 4D,
            // ModRM 11 100 100. JNE rel32: 0F 85 cd, from byte 100 to 109: 9.
            &[0x4D, 0x85, 0xE4],
            &[0x0F, 0x85, 0x09, 0x00, 0x00, 0x00],
            // ADD r/m64, imm8: REX.W + 83 /0 ib. add rdx, 16.
            &[0x48, 0x83, 0xC2, 0x10],
            // JMP rel32: E9 cd, from byte 109 back to 18: -91.
            &[0xE9, 0xA5, 0xFF, 0xFF, 0xFF],
            // The first set lane: tzcnt r12, r12; mov rbp, r12; shr rbp, 2;
            // add rdx, rbp.
            &[0xF3, 0x4D, 0x0F, 0xBC, 0xE4],
            &[0x4C, 0x89, 0xE5],
            &[0x48, 0xC1, 0xED, 0x02],
            &[0x48, 0x01, 0xEA],
        ];
        assert_eq!(placed(&os), want.concat());
    }
}
