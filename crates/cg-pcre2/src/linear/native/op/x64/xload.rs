//! The aarch64 certificate's load bounds carried to the x86-64 run of the
//! linear profile: every load the placed code makes reads inside its
//! buffer.
//!
//! `op::lin::lemma_cert_safe_c` gives, at every operation the certified
//! neutral run with memory (`op::lin::nexec_c`) reaches from the entry,
//! the invariant and the bound of the operation's first word
//! (`check::safe`: a unit below the length, a class or word-table byte
//! below 256, 16 units from the position inside the window before `ldr
//! q0`, a word-table row inside the table). [`lemma_x64_abi_c`](super::lemma_x64_abi_c)
//! gives the x86-64 state at that operation's first byte, its registers
//! the neutral ones through the map. A load's address is a function of
//! those registers ([`xaddr`]), so the bound holds at the x86-64 address
//! ([`xloads_ok`], [`lemma_x64_loads_c`]). Every load the run makes is
//! the first instruction of a load operation's lowering, which the run
//! enters only at its first byte, so this covers each of them, the 16-byte
//! `movdqu`s among them.
//!
//! Nothing here is executable or trusted: the instruction model is
//! S-jit-2-x64's.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::check::{Env, Facts, WORD_BYTES, cert, entry, inv, m64, safe, wf};
#[cfg(verus_keep_ghost)]
use super::super::super::sim::{Cm, Mem};
#[cfg(verus_keep_ghost)]
use super::super::lin::{lemma_cert_safe_c, nexec_c};
#[cfg(verus_keep_ghost)]
use super::super::regs::vregs_rel;
#[cfg(verus_keep_ghost)]
use super::super::regs::{File, in_file};
#[cfg(verus_keep_ghost)]
use super::super::{Op, a64, a64_ats, a64_placed, nflags_ok, nwf_code};
#[cfg(verus_keep_ghost)]
use super::{
    Sse, X64, Xm, lemma_x64_abi_c, lemma_x64_at, x64_code, x64_low, x64_regs, x64_vmap, x64s,
    xaddr, xcall, xcode, xmem_pre, xp, xq, xrel, xrun, xvnorm, xvops, xvs_c,
};

verus! {

/// The buffers the linear code reads lie inside the address space: the
/// subject, the class map's 256 bytes and the word table's `WORD_BYTES`.
pub(crate) open spec fn xspace(e: Env) -> bool {
    &&& 0 <= e.base && e.base + e.len <= m64()
    &&& 0 <= e.classes && e.classes + 256 <= m64()
    &&& 0 <= e.word && e.word + WORD_BYTES <= m64()
}

/// Where `o`'s load from `m` reads, its first instruction's address
/// ([`xaddr`]): a unit inside the subject, a byte of the class map or the
/// word table, the 16 units of a `movdqu` inside the subject, a row of
/// the word table's inside it.
pub(crate) open spec fn xloads_ok(o: Op, m: Xm, rel: u32, e: Env) -> bool {
    let a = xaddr(m, x64s(o, rel)[0]);
    match o {
        Op::LoadUnit { .. } => e.base <= a < e.base + e.len,
        Op::LoadTable { b, .. } => if b == 5 {
            e.classes <= a < e.classes + 256
        } else {
            e.word <= a < e.word + WORD_BYTES
        },
        Op::VLoad => e.base <= a && a + 16 <= e.base + e.len,
        Op::VConst { .. } => e.word <= a && a + 16 <= e.word + WORD_BYTES,
        _ => true,
    }
}

/// A load operation's address is in its buffer at an x86-64 state whose
/// registers hold neutral ones that meet its word's bound
/// (`check::safe`), the invariant placing the buffers.
proof fn lemma_x64_loads_ok(c: Cm, m: Xm, o: Op, rel: u32, e: Env)
    requires
        x64_low(o),
        in_file(o, File::Lin),
        x64_regs(c.m.x, m.r),
        inv(c.m, e),
        safe(c.m, a64(o), e),
        wf(a64(o)),
        xspace(e),
    ensures
        xloads_ok(o, m, rel, e),
{
    match o {
        Op::LoadUnit { t, m: r } => {
            lemma_x64_at(c.m.x, m.r, 0);
            lemma_x64_at(c.m.x, m.r, r as int);
        },
        Op::LoadTable { t, b } => {
            lemma_x64_at(c.m.x, m.r, t as int);
            lemma_x64_at(c.m.x, m.r, b as int);
        },
        Op::VLoad => {
            reveal(xvops);
            lemma_x64_at(c.m.x, m.r, 0);
            lemma_x64_at(c.m.x, m.r, 2);
            assert(x64s(o, rel)[0] == X64::Sse { i: Sse::MovdquBX { d: 0, b: xp(0), x: xp(2) } });
        },
        Op::VConst { d, imm } => {
            reveal(xvops);
            lemma_x64_at(c.m.x, m.r, 7);
            assert(x64s(o, rel)[0] == X64::Sse { i: Sse::MovdquBD { d: xq(d as int), b: xp(7), disp: (16 * imm) as u32 } });
        },
        _ => {},
    }
}

/// The certificate's load bounds hold of the x86-64 run of the linear
/// profile (S-jit-3-x64's former residue): for operations with a
/// certified placed aarch64 code (`check::cert` with facts `fs`) run from
/// the certificate's entry (`check::entry` of `e`, whose buffers lie in
/// the address space, [`xspace`]), called as
/// [`lemma_x64_abi_c`](super::lemma_x64_abi_c) is, after the instructions
/// of the first `k >= 1` operations `op::lin::nexec_c` takes ([`xvs_c`]),
/// the load of the operation the run is at reads inside its buffer
/// ([`xloads_ok`]): the subject's unit at a position below its length,
/// the 16 units a `movdqu` reads inside the subject, a byte of the class
/// map or the word table, a row of the word table inside it.
pub(crate) proof fn lemma_x64_loads_c(
    ws: Seq<u32>,
    os: Seq<Op>,
    fs: Seq<Facts>,
    e: Env,
    c0: Cm,
    x: Xm,
    mem: Mem,
    s: nat,
    k: nat,
)
    requires
        x64_code(os),
        nflags_ok(os),
        nwf_code(os),
        cert(ws, a64_placed(os), fs, e.slots),
        entry(c0.m, e),
        xspace(e),
        os.len() >= 1,
        os[0] is Entry,
        x.pc == 0,
        xcall(c0.m.x, x),
        vregs_rel(x64_vmap(), xvnorm(c0.v), x.xmm),
        xmem_pre(os, c0, x.stk, x.r[1], x.r[8], x.r[4], s),
    ensures
        1 <= k ==> (nexec_c(os, c0, mem, k) matches Some(d) ==> {
            let w = xvs_c(os, c0, mem, k);
            xrun(xcode(os), x, w, w.len() as nat) matches Some(b) && xloads_ok(os[d.m.pc], b, xrel(os, d.m.pc), e)
        }),
{
    if 1 <= k {
        if let Some(d) = nexec_c(os, c0, mem, k) {
            lemma_x64_abi_c(os, c0, x, mem, s, k);
            lemma_cert_safe_c(ws, os, fs, e, c0, mem, k);
            let q = d.m.pc;
            let o = os[q];
            let w = xvs_c(os, c0, mem, k);
            let b = xrun(xcode(os), x, w, w.len() as nat)->0;
            assert(x64_low(o) && in_file(o, File::Lin));
            if o is LoadUnit || o is LoadTable || o is VLoad || o is VConst {
                assert(a64_ats(os, q)[0] == a64(o));
                lemma_x64_loads_ok(d, b, o, xrel(os, q), e);
            }
        }
    }
}

/// The load of the operation the x86-64 run is at after the first `k`
/// operations `op::lin::nexec_c` takes reads inside its buffer
/// ([`xloads_ok`]).
pub(crate) open spec fn xload_at(os: Seq<Op>, c0: Cm, mem: Mem, x: Xm, e: Env, k: nat) -> bool {
    nexec_c(os, c0, mem, k) matches Some(d) ==> {
        let w = xvs_c(os, c0, mem, k);
        xrun(xcode(os), x, w, w.len() as nat) matches Some(b) && xloads_ok(os[d.m.pc], b, xrel(os, d.m.pc), e)
    }
}

/// [`lemma_x64_loads_c`] at every count of operations, as the
/// end-to-end theorems (`lemma_x64_native`, `lemma_x64_native_find`)
/// state it.
pub(crate) proof fn lemma_x64_loads_all(
    ws: Seq<u32>,
    os: Seq<Op>,
    fs: Seq<Facts>,
    e: Env,
    c0: Cm,
    x: Xm,
    mem: Mem,
    s: nat,
)
    requires
        x64_code(os),
        nflags_ok(os),
        nwf_code(os),
        cert(ws, a64_placed(os), fs, e.slots),
        entry(c0.m, e),
        xspace(e),
        os.len() >= 1,
        os[0] is Entry,
        x.pc == 0,
        xcall(c0.m.x, x),
        vregs_rel(x64_vmap(), xvnorm(c0.v), x.xmm),
        xmem_pre(os, c0, x.stk, x.r[1], x.r[8], x.r[4], s),
    ensures
        forall|k: nat| 1 <= k ==> #[trigger] xload_at(os, c0, mem, x, e, k),
{
    assert forall|k: nat| 1 <= k implies #[trigger] xload_at(os, c0, mem, x, e, k) by {
        lemma_x64_loads_c(ws, os, fs, e, c0, x, mem, s, k);
    }
}

} // verus!
