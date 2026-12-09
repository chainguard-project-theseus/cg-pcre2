//! JS3' for backtracking code over the x86-64 bytes: a System V call of
//! the placed code ([`xentry_b`]) that returns status 0, 1 or 3 with a
//! block answers the search as the state model's attempts
//! (`btcall::bt_searched`), keeps every block word outside the store
//! range (`btcall::bt_kept`), and every access the run makes lands at the
//! certificate's bound ([`xaccess_ok`]).
//!
//! The run is S-jit-2-x64's model of the placed bytes, each load reading
//! the value the neutral meaning with memory loads (`op::bt::nexec_b`,
//! [`xvs_b`]), to a `ret` reached when the neutral run is at a return
//! ([`xret_b`], as `op::x64::xret` is at `op::lin::nexec_c`'s): what the C
//! call trusts of the hardware (S-jit-2-x64, S-jit-3-x64). What is proved
//! is that the x86-64 state there holds the neutral status in rax and the
//! neutral block in the block's words ([`lemma_x64_abi_bm`]), so the
//! neutral run is one `op::bt::nbt_run_from` names, and `op::bt`'s
//! single-run JS3' ([`lemma_bt_native_of`], [`lemma_bt_kept_of`]) finishes.
//! Status 2 promises nothing, as on aarch64.
//!
//! Nothing here is executable or trusted.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::btcall::{bt_block0, bt_kept, bt_searched, bt_vk, calls_ok};
#[cfg(verus_keep_ghost)]
use super::super::super::btcheck::{BtEnv, Facts, Shape, cert_bt, entry_bt};
#[cfg(verus_keep_ghost)]
use super::super::super::btenc::{B_HI, Ctx};
#[cfg(verus_keep_ghost)]
use super::super::super::btrun::sized_b;
#[cfg(verus_keep_ghost)]
use super::super::super::btsim::{BMem, Bm};
#[cfg(verus_keep_ghost)]
use super::super::super::btvalidate::{BtLayout, bt_program_insns, lemma_bt_program_insns};
#[cfg(verus_keep_ghost)]
use super::super::super::check::m64;
#[cfg(verus_keep_ghost)]
use super::super::super::templates::xlowered_bt;
#[cfg(verus_keep_ghost)]
use super::super::bt::{
    lemma_bt_kept_of, lemma_bt_native_of, nbt_code, nbt_run_from, nexec_b, nfin,
};
#[cfg(verus_keep_ghost)]
use super::super::{Op, a64_placed, nflags_ok, nwf_code, vrep};
#[cfg(verus_keep_ghost)]
use super::xbt::x64_code_bt;
#[cfg(verus_keep_ghost)]
use super::xbtm::{lemma_x64_abi_bm, xaccess_ok, xbm_code, xentry_b, xvs_b, xwrites_bt};
#[cfg(verus_keep_ghost)]
use super::{X64, Xm, xbytes, xcode, xrel, xrun, xslot};
#[cfg(verus_keep_ghost)]
use crate::vm::prog::Program;

verus! {

/// The code premises x86-64's backtracking theorems take of the
/// operations `os`, beside their aarch64 placement's certificate: each an
/// operation x86-64 lowers ([`x64_code_bt`]), the flags rule, `nwf_code`,
/// each of the profile (`op::bt::nbt_code`), and the landing pad first.
/// `btemit::emit` ensures each of its operations.
pub(crate) open spec fn x64_bt_ops(os: Seq<Op>) -> bool {
    &&& x64_code_bt(os)
    &&& nflags_ok(os)
    &&& nwf_code(os)
    &&& nbt_code(os)
    &&& os.len() >= 1
    &&& os[0] is Entry
}

/// The block's `bw` words in `stk`, word `k` at the block's base plus
/// `8k`.
pub(crate) open spec fn xblk(stk: spec_fn(int) -> int, e: BtEnv, bw: nat) -> Seq<int> {
    Seq::new(bw, |k: int| stk(xslot(e.block, k)))
}

/// The placed code's run from the call `x`, each instruction reading the
/// value its operation loads in the first `k` operations `op::bt::nexec_b`
/// runs from `c0` ([`xvs_b`]) and the epilogue's reading none: the state
/// it reaches, when that is a `ret` of the code with rbx, rbp, r12-r15,
/// rsp and the return address's word as at entry (System V's
/// callee-saved state) and only the words JS1 admits written
/// ([`xwrites_bt`]).
pub(crate) open spec fn xret_b(os: Seq<Op>, c0: Bm, mem: BMem, x: Xm, e: BtEnv, sh: Shape, k: nat) -> Option<Xm> {
    let code = xcode(os);
    let w = xvs_b(os, c0, mem, k) + vrep(0, 8);
    match xrun(code, x, w, w.len() as nat) {
        Some(c) => if 0 <= c.pc < code.len() && code[c.pc] == Some(X64::Ret) && c.r[3] == x.r[3] && c.r[5] == x.r[5]
            && c.r[12] == x.r[12] && c.r[13] == x.r[13] && c.r[14] == x.r[14] && c.r[15] == x.r[15] && c.r[4] == x.r[4]
            && (c.stk)(x.r[4]) == (x.stk)(x.r[4]) && xwrites_bt(e, sh, x.r[4], x.stk, c.stk) {
            Some(c)
        } else {
            None
        },
        None => None,
    }
}

/// `op::bt::nbt_run_from` over the x86-64 bytes: from the entry the
/// backtracking ABI gives, with the window, the class map, the block's
/// words and room for the frame region's, called as System V calls
/// `BtEntry` ([`xentry_b`]: the entry's registers in the argument
/// registers and the two stack words, the vector registers in the xmm
/// registers, the block and the frame region apart from each other and
/// the frame), the operations' run at a return after `k` operations and
/// the placed code's at its `ret` ([`xret_b`]) with status `s` in rax and
/// the block's words `blk`.
pub(crate) open spec fn xbt_run_from(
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
    x: Xm,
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
    &&& xentry_b(c0, x, e, sh, mem)
    &&& nexec_b(os, c0, mem, k) matches Some(d) && nfin(os, d)
    &&& xret_b(os, c0, mem, x, e, sh, k) matches Some(c) && c.r[0] == s && xblk(c.stk, e, sh.bw as nat) == blk
}

/// [`xbt_run_from`] over every operation sequence of [`x64_bt_ops`]
/// whose x86-64 placement the bytes `code` are: a run of it that returned
/// status `s` and the block `blk`. What the C call of x86-64 backtracking
/// code trusts of the hardware (S-jit-2-x64, S-jit-3-x64), as
/// `btcall::bt_ran` is of aarch64's.
pub closed spec fn xbt_ran(
    code: Seq<u8>,
    sh: Shape,
    cls: Seq<u8>,
    w: Seq<u8>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
) -> bool {
    forall|os: Seq<Op>|
        x64_bt_ops(os) && #[trigger] xbytes(os) == code ==> exists|e: BtEnv, c0: Bm, mem: BMem, x: Xm, k: nat|
            #[trigger] xbt_run_from(os, sh, cls, w, at, blk0, s, blk, e, c0, mem, x, k)
}

/// [`xbt_ran`] opened at the operations `os`: one run of them.
pub(crate) proof fn lemma_xbt_ran(
    code: Seq<u8>,
    os: Seq<Op>,
    sh: Shape,
    cls: Seq<u8>,
    w: Seq<u8>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
)
    requires
        xbt_ran(code, sh, cls, w, at, blk0, s, blk),
        x64_bt_ops(os),
        xbytes(os) == code,
    ensures
        exists|e: BtEnv, c0: Bm, mem: BMem, x: Xm, k: nat| #[trigger] xbt_run_from(os, sh, cls, w, at, blk0, s, blk, e, c0, mem, x, k),
{
}

/// The access of the operation the x86-64 run is at after the first `j`
/// operations lands at its certified bound ([`xaccess_ok`]).
pub(crate) open spec fn xat_ok(os: Seq<Op>, c0: Bm, mem: BMem, x: Xm, e: BtEnv, sh: Shape, j: nat) -> bool {
    nexec_b(os, c0, mem, j) matches Some(d) ==> {
        let v = xvs_b(os, c0, mem, j);
        xrun(xcode(os), x, v, v.len() as nat) matches Some(b) && 0 <= d.m.pc < os.len() && xaccess_ok(
            os[d.m.pc],
            b,
            xrel(os, d.m.pc),
            e,
            sh,
        )
    }
}

/// The x86-64 run ([`xbt_run_from`]) of certified code is a run of its
/// operations (`op::bt::nbt_run_from`): at the neutral return, rax holds
/// the neutral x0 and the block's words the neutral block
/// ([`lemma_x64_abi_bm`]); and every access it makes on the way lands at
/// the certificate's bound ([`xat_ok`]).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_x64_bt_run(
    ws: Seq<u32>,
    os: Seq<Op>,
    fs: Seq<Facts>,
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
    x: Xm,
    k: nat,
)
    requires
        x64_bt_ops(os),
        cert_bt(ws, a64_placed(os), fs, sh),
        xbt_run_from(os, sh, cls, w, at, blk0, s, blk, e, c0, mem, x, k),
    ensures
        nbt_run_from(os, sh, cls, w, at, blk0, s, blk, e, c0, mem, k),
        forall|j: nat| 1 <= j <= k ==> #[trigger] xat_ok(os, c0, mem, x, e, sh, j),
{
    assert(xbm_code(ws, os, fs, sh));
    if k == 0 {
        assert(nexec_b(os, c0, mem, 0) == Some(c0));
        assert(false);
    }
    lemma_x64_abi_bm(ws, os, fs, sh, e, c0, mem, x, k);
    let d = nexec_b(os, c0, mem, k)->0;
    let c = xret_b(os, c0, mem, x, e, sh, k)->0;
    assert(d.blk.len() == sh.bw);
    assert(d.blk =~= blk);
    assert forall|j: nat| 1 <= j <= k implies #[trigger] xat_ok(os, c0, mem, x, e, sh, j) by {
        lemma_x64_abi_bm(ws, os, fs, sh, e, c0, mem, x, j);
    }
}

/// JS3' on x86-64 for backtracking code: operations of [`x64_bt_ops`]
/// whose placed aarch64 code `btvalidate::bt_program_insns` names for
/// `p` (the emitter's, `btemit::emit`), called at their x86-64 bytes as
/// System V calls `BtEntry` ([`xbt_run_from`]) with a block `bt_block0`
/// describes and the layout's class map, over a window of at most
/// `isize::MAX` units whose length is at least the last start, returning
/// status 0, 1 or 3, answer the search as the state model's attempts
/// within the credit word's steps each (`btcall::bt_searched`); and every
/// access the run makes lands at the certificate's bound ([`xat_ok`]: the
/// subject's unit or 16 units inside the window, the class map's entry
/// and the vector skip's constants inside its first 320 bytes, a fold
/// load at 320..576, a block word
/// below the block's words, a store's in the store range, a frame word
/// inside the region).
pub(crate) proof fn lemma_x64_bt_native(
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
    x: Xm,
    k: nat,
)
    requires
        x64_bt_ops(os),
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
        xbt_run_from(os, sh, cls, w, at, blk0, s, blk, e, c0, mem, x, k),
        s == 0 || s == 1 || s == 3,
    ensures
        bt_searched(p, w, at, blk0, s, blk, l),
        forall|j: nat| 1 <= j <= k ==> #[trigger] xat_ok(os, c0, mem, x, e, sh, j),
{
    lemma_bt_program_insns(ws, a64_placed(os), p, sh, l);
    let fs = choose|fs: Seq<Facts>| cert_bt(ws, a64_placed(os), fs, sh);
    lemma_x64_bt_run(ws, os, fs, sh, cls, w, at, blk0, s, blk, e, c0, mem, x, k);
    lemma_bt_native_of(os, ws, p, sh, l, cls, w, at, blk0, s, blk, e, c0, mem, k);
}

/// A returning x86-64 call of certified code ([`xbt_run_from`]) keeps
/// every block word outside the store range (`btcall::bt_kept`), as
/// [`lemma_x64_bt_native`].
pub(crate) proof fn lemma_x64_bt_kept(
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
    x: Xm,
    k: nat,
)
    requires
        x64_bt_ops(os),
        bt_program_insns(ws, a64_placed(os), p, sh, l),
        xbt_run_from(os, sh, cls, w, at, blk0, s, blk, e, c0, mem, x, k),
    ensures
        bt_kept(sh, blk0, blk),
{
    lemma_bt_program_insns(ws, a64_placed(os), p, sh, l);
    let fs = choose|fs: Seq<Facts>| cert_bt(ws, a64_placed(os), fs, sh);
    lemma_x64_bt_run(ws, os, fs, sh, cls, w, at, blk0, s, blk, e, c0, mem, x, k);
    lemma_bt_kept_of(os, ws, p, sh, l, cls, w, at, blk0, s, blk, e, c0, mem, k);
}

// ---------------------------------------------------------------------
// The bytes the C API maps.

/// `code` is the x86-64 placement (`op::x64::xbytes`) of operations that
/// meet every code premise of [`lemma_x64_bt_native`] for `p` with layout
/// `l` and shape `sh` ([`x64_bt_ops`], their placed aarch64 code
/// `btvalidate::bt_program_insns` for `p`: certified and the encoder's),
/// with JS7 over the lowering for the context `c`
/// (`templates::xlowered_bt`). `btemit::encode_x64`'s bytes.
pub closed spec fn x64_bt_program_code(code: Seq<u8>, p: Program<u8>, sh: Shape, l: BtLayout, c: Ctx) -> bool {
    exists|os: Seq<Op>, ws: Seq<u32>|
        #![trigger xbytes(os), bt_program_insns(ws, a64_placed(os), p, sh, l)]
        x64_bt_ops(os) && bt_program_insns(ws, a64_placed(os), p, sh, l) && xlowered_bt(os, c, sh) && code == xbytes(
            os,
        )
}

/// The x86-64 placement of operations meeting [`lemma_x64_bt_native`]'s
/// code premises, with JS7 over them, is [`x64_bt_program_code`].
pub(crate) proof fn lemma_x64_bt_program_code(
    code: Seq<u8>,
    p: Program<u8>,
    sh: Shape,
    l: BtLayout,
    c: Ctx,
    os: Seq<Op>,
    ws: Seq<u32>,
)
    requires
        x64_bt_ops(os),
        bt_program_insns(ws, a64_placed(os), p, sh, l),
        xlowered_bt(os, c, sh),
        code == xbytes(os),
    ensures
        x64_bt_program_code(code, p, sh, l, c),
{
}

/// [`x64_bt_program_code`] opened: some operations and words it names.
proof fn lemma_x64_bt_code_ops(code: Seq<u8>, p: Program<u8>, sh: Shape, l: BtLayout, c: Ctx)
    requires
        x64_bt_program_code(code, p, sh, l, c),
    ensures
        exists|os: Seq<Op>, ws: Seq<u32>| x64_bt_ops(os) && bt_program_insns(ws, a64_placed(os), p, sh, l) && code == xbytes(os),
{
}

/// JS3' for x86-64 backtracking bytes, at the C API's call: the bytes of
/// [`x64_bt_program_code`] for `p` whose run S-jit-2-x64's model gives
/// ([`xbt_ran`]) from a block `bt_block0` describes, with the layout's
/// class map, over a window of at most `isize::MAX` units whose length is
/// at least the last start, returning status 0, 1 or 3, answer the search
/// as the state model's attempts (`btcall::bt_searched`): one run of the
/// operations the bytes are ([`lemma_x64_bt_native`], which also states
/// every access of the run at its certified bound). The one call is in
/// the C API (`exec::BtMap::run`).
pub proof fn lemma_bt_native_x64(
    code: Seq<u8>,
    p: Program<u8>,
    sh: Shape,
    l: BtLayout,
    c: Ctx,
    cls: Seq<u8>,
    w: Seq<u8>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
)
    requires
        x64_bt_program_code(code, p, sh, l, c),
        cls.len() == 576,
        cls.subrange(0, 256) == l.cls@,
        cls.subrange(256, 320) == bt_vk(l),
        cls.subrange(320, 576) == l.fold@,
        0 <= at <= w.len(),
        w.len() <= isize::MAX,
        bt_block0(l, blk0, at),
        calls_ok(l, blk0),
        blk0[B_HI as int] <= w.len(),
        xbt_ran(code, sh, cls, w, at, blk0, s, blk),
        s == 0 || s == 1 || s == 3,
    ensures
        bt_searched(p, w, at, blk0, s, blk, l),
{
    lemma_x64_bt_code_ops(code, p, sh, l, c);
    let (os, ws) = choose|os: Seq<Op>, ws: Seq<u32>|
        x64_bt_ops(os) && bt_program_insns(ws, a64_placed(os), p, sh, l) && code == xbytes(os);
    lemma_xbt_ran(code, os, sh, cls, w, at, blk0, s, blk);
    let (e, c0, mem, x, k) = choose|e: BtEnv, c0: Bm, mem: BMem, x: Xm, k: nat|
        xbt_run_from(os, sh, cls, w, at, blk0, s, blk, e, c0, mem, x, k);
    lemma_x64_bt_native(os, ws, p, sh, l, cls, w, at, blk0, s, blk, e, c0, mem, x, k);
}

/// A returning call of x86-64 backtracking bytes ([`xbt_ran`]) keeps
/// every block word outside the store range (`btcall::bt_kept`), as
/// [`lemma_bt_native_x64`].
pub proof fn lemma_bt_kept_x64(
    code: Seq<u8>,
    p: Program<u8>,
    sh: Shape,
    l: BtLayout,
    c: Ctx,
    cls: Seq<u8>,
    w: Seq<u8>,
    at: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
)
    requires
        x64_bt_program_code(code, p, sh, l, c),
        xbt_ran(code, sh, cls, w, at, blk0, s, blk),
    ensures
        bt_kept(sh, blk0, blk),
{
    lemma_x64_bt_code_ops(code, p, sh, l, c);
    let (os, ws) = choose|os: Seq<Op>, ws: Seq<u32>|
        x64_bt_ops(os) && bt_program_insns(ws, a64_placed(os), p, sh, l) && code == xbytes(os);
    lemma_xbt_ran(code, os, sh, cls, w, at, blk0, s, blk);
    let (e, c0, mem, x, k) = choose|e: BtEnv, c0: Bm, mem: BMem, x: Xm, k: nat|
        xbt_run_from(os, sh, cls, w, at, blk0, s, blk, e, c0, mem, x, k);
    lemma_x64_bt_kept(os, ws, p, sh, l, cls, w, at, blk0, s, blk, e, c0, mem, x, k);
}

} // verus!
