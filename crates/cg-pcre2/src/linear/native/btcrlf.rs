//! BT-crlf (#2278): native backtracking code for `.`
//! (`Inst::AnyNotNewline`) under `(*CRLF)` outside UTF mode, proved
//! against the state model's step (`vm::spec::local_item_spec` over
//! `newline_at_spec`; verus/theorems/JIT-LOOK-crlf.md).
//!
//! - The template ([`crlf_insns`]): to the backtrack routine at the
//!   window's end; the unit at the position, and where it is a CR, the
//!   unit after it through the cursor x15 (`x15 = x2 + 1`, bounded by the
//!   window, loaded), to the backtrack routine where that is an LF; then
//!   the position moves on one unit (`btwide::adv_insns`) to the
//!   template's end. A lone CR, a lone LF and a CR at the window's end
//!   pass. No class map, no bail; no new form, operand or checker fact.
//! - JS3' ([`lemma_crlf_run`], [`lemma_body_crlf`]): the template ends
//!   where [`crlf_byte`] says, which is `local_item_spec` of `.` under
//!   CRLF outside UTF mode ([`lemma_crlf_byte`]), else at the backtrack
//!   routine; one `vm_run_cs` step, paid by its block's charge as a local
//!   item's is.
//! - JS1 and JS2 ([`crlf_f`], [`lemma_crlf_cert`]), the flags rule
//!   ([`lemma_crlf_flags`]) and JS7 ([`lemma_crlf_lowered`]: the
//!   immediates 0x0D and 0x0A, `templates::cmp_const`, and the cursor's
//!   offset 1).
//! - Layer 1's condition ([`crlf_ok`]): no site, no bail class, and not
//!   the body of a one-step lookaround (whose template tests its body's
//!   units through the class map, `btsim::item_ok`).

use vstd::prelude::*;

use super::btvalidate::{BtLayout, bc_x};
use super::check::Cond;
use super::op::{Op, Ops};
use crate::vm::prog::{Inst, Newline, Program};

#[cfg(verus_keep_ghost)]
use super::btcert::{at_f, bd, cb, fcf, lctx, lemma_at_f_split, lemma_br, lok, ut_out};
#[cfg(verus_keep_ghost)]
use super::btcheck::{Facts, Shape, sub};
#[cfg(verus_keep_ghost)]
use super::btnative::{
    Nx, Way, at_back, at_body, at_head, back_t, lemma_body_code, lemma_charges, lemma_core_vars,
    lemma_moved_vars, run_t, way_ok,
};
#[cfg(verus_keep_ghost)]
use super::btref::{lemma_s_addimm, lemma_s_ldrb};
#[cfg(verus_keep_ghost)]
use super::btrun::{
    lemma_at, lemma_s_add2, lemma_s_bc, lemma_s_cmp9, lemma_s_cmp21, lemma_s_cmpreg, lemma_then,
    place, regs_ok,
};
#[cfg(verus_keep_ghost)]
use super::btsim::{BMem, Bm, BtLay, bc, body_insns, bt_code, exec_b, falls, inst_ok};
#[cfg(verus_keep_ghost)]
use super::btwide::{adv_f, adv_insns, f151f, kept2915, l15f, lemma_adv_cert, lemma_adv_len, ltf};
#[cfg(verus_keep_ghost)]
use super::check::{Insn, m64};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{AttemptView, ChoiceC, Config, local_item_spec, moved};

verus! {

// ---- The template ----

/// `.` of `p` is the one this module encodes: under `(*CRLF)`.
pub(crate) open spec fn crlf_at(p: Program<u8>) -> bool {
    p.newline == Newline::CrLf
}

/// `inst` of `p` is `.` under `(*CRLF)` ([`crlf_at`]): a local item
/// (`btcert::local_inst`) whose body is not the unit tests'.
pub(crate) open spec fn crlf_inst(p: Program<u8>, inst: Inst) -> bool {
    inst is AnyNotNewline && crlf_at(p)
}

/// The template's words.
pub(crate) open spec fn crlf_len() -> int {
    14
}

/// The template's tests at `q`: to `back` at the window's end; the unit,
/// to the move at `q + 11` where it is no CR; the cursor at the unit
/// after it, to the move past the window's end; that unit, to `back`
/// where it is an LF.
pub(crate) open spec fn crlf_head(q: int, back: int) -> Seq<Insn> {
    seq![
        Insn::CmpX2X1,
        bc(q + 1, Cond::Hs, back),
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::CmpImm { n: 9, imm: 0x0d },
        bc(q + 4, Cond::Ne, q + 11),
        Insn::AddImm { d: 15, n: 2, imm: 1 },
        Insn::CmpReg { n: 15, m: 1 },
        bc(q + 7, Cond::Hs, q + 11),
        Insn::LdrbSubject { t: 9, m: 15 },
        Insn::CmpImm { n: 9, imm: 0x0a },
        bc(q + 10, Cond::Eq, back),
    ]
}

/// The template of `.` under CRLF at `q` (BT-crlf), `back` the backtrack
/// routine: [`crlf_head`], then one unit's move.
#[verifier::opaque]
pub(crate) open spec fn crlf_insns(q: int, back: int) -> Seq<Insn> {
    crlf_head(q, back) + adv_insns(q + 11, 1, back)
}

/// [`crlf_insns`]' parts and length.
pub(crate) proof fn lemma_crlf_len(q: int, back: int)
    ensures
        crlf_insns(q, back).len() == crlf_len(),
        crlf_insns(q, back) == crlf_head(q, back) + adv_insns(q + 11, 1, back),
        crlf_head(q, back).len() == 11,
        adv_insns(q + 11, 1, back) == seq![Insn::CmpX2X1, bc(q + 12, Cond::Hs, back), Insn::AddX2],
{
    reveal(crlf_insns);
    lemma_adv_len(q + 11, 1, back);
    assert(adv_insns(q + 14, 0, back) =~= Seq::<Insn>::empty());
    assert(adv_insns(q + 11, 1, back) =~= seq![Insn::CmpX2X1, bc(q + 12, Cond::Hs, back), Insn::AddX2]);
}

/// What layer 1 asks of `.` under CRLF at `k`: no site, no bail class
/// (whose read set the template's lookahead would widen), and not the
/// body of a one-step lookaround, whose template tests its body through
/// the class map (`btlook`, from `btsim::item_ok`).
pub(crate) open spec fn crlf_ok(p: Program<u8>, l: BtLay, k: int) -> bool {
    &&& l.site[k] == -1
    &&& !l.bail
    &&& !(1 <= k && crate::vm::spec::look1_at(p, k - 1))
}

// ---- The step over bytes ----

/// Where `.` under CRLF at `pos` of the bytes `s` ends outside UTF mode:
/// nothing at the window's end or at a CR before an LF, else one unit on.
pub(crate) open spec fn crlf_byte(s: Seq<u8>, pos: int) -> Option<int> {
    if !(0 <= pos < s.len()) {
        None
    } else if s[pos] == 0x0d && pos + 1 < s.len() && s[pos + 1] == 0x0a {
        None
    } else {
        Some(pos + 1)
    }
}

/// `local_item_spec` of `.` under CRLF outside UTF mode is [`crlf_byte`].
pub(crate) proof fn lemma_crlf_byte(p: Program<u8>, s: Seq<u8>, pos: int)
    requires
        crlf_at(p),
        !p.utf,
    ensures
        local_item_spec(p, s, pos, Inst::AnyNotNewline) == crlf_byte(s, pos),
{
    reveal(crate::vm::spec::newline_at_spec);
}

// ---- JS3': the template's run ----

/// What the template's run needs of `c` at `q`.
pub(crate) open spec fn crlf_pre(is: Seq<Insn>, c: Bm, mem: BMem, q: int, back: int) -> bool {
    &&& at_code(is, q, crlf_insns(q, back))
    &&& c.m.pc == q
    &&& regs_ok(c.m)
    &&& c.m.x[1] == mem.subj.len()
    &&& 0 <= c.m.x[2] <= c.m.x[1]
    &&& c.m.x[1] < 0x8000_0000_0000_0000
    &&& 0 <= q
    &&& place(q + crlf_len())
    &&& place(back)
}

/// One step more from `ck`, `k` steps from `c`, with x1 kept at `ck`:
/// `k + 1` steps from `c`, x1 kept up to them (`btscs::x1_kept`).
proof fn lemma_x1_step(is: Seq<Insn>, c: Bm, ck: Bm, d: Bm, mem: BMem, k: nat)
    requires
        super::btscs::x1_kept(is, c, mem, k),
        exec_b(is, c, mem, k) == Some(ck),
        exec_b(is, ck, mem, 1) == Some(d),
        ck.m.x[1] == c.m.x[1],
    ensures
        super::btscs::x1_kept(is, c, mem, k + 1),
        exec_b(is, c, mem, k + 1) == Some(d),
{
    assert(super::btscs::x1_kept(is, ck, mem, 1));
    super::btscs::lemma_x1_then(is, c, ck, mem, k, 1);
    lemma_then(is, c, ck, d, mem, k, 1);
}

/// The move at `q + 11` from `ck`, `k` steps from `c` (x1 kept up to
/// it, the position `c`'s and before the window's end): to the
/// template's end one unit on.
proof fn lemma_crlf_adv(is: Seq<Insn>, c: Bm, ck: Bm, mem: BMem, k: nat, q: int, back: int) -> (d: Bm)
    requires
        at_code(is, q, crlf_insns(q, back)),
        super::btscs::x1_kept(is, c, mem, k),
        exec_b(is, c, mem, k) == Some(ck),
        kept2915(ck, c),
        regs_ok(c.m),
        ck.m.pc == q + 11,
        ck.m.x[2] == c.m.x[2],
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] < c.m.x[1],
        0 <= q,
        place(q + crlf_len()),
        place(back),
    ensures
        super::btscs::x1_kept(is, c, mem, k + 3),
        exec_b(is, c, mem, k + 3) == Some(d),
        kept2915(d, c),
        d.m.pc == q + crlf_len(),
        d.m.x[2] == c.m.x[2] + 1,
{
    lemma_crlf_len(q, back);
    let all = crlf_insns(q, back);
    lemma_at(is, q, all, 11);
    lemma_at(is, q, all, 12);
    lemma_at(is, q, all, 13);
    lemma_s_cmp21(is, ck, mem);
    let d1 = exec_b(is, ck, mem, 1)->0;
    lemma_x1_step(is, c, ck, d1, mem, k);
    lemma_s_bc(is, d1, mem, Cond::Hs, back);
    let d2 = exec_b(is, d1, mem, 1)->0;
    lemma_x1_step(is, c, d1, d2, mem, k + 1);
    lemma_s_add2(is, d2, mem);
    let d3 = exec_b(is, d2, mem, 1)->0;
    lemma_x1_step(is, c, d2, d3, mem, k + 2);
    d3
}

/// The template's run from `q` ([`crlf_insns`]): to its end with the
/// position where [`crlf_byte`] ends, else to `back`, writing only the
/// position, x9, x15 and the flags, x1 kept up to its landing.
pub(crate) proof fn lemma_crlf_run(is: Seq<Insn>, c: Bm, mem: BMem, q: int, back: int) -> (r: (nat, Bm))
    requires
        crlf_pre(is, c, mem, q, back),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept2915(r.1, c),
        super::btscs::x1_kept(is, c, mem, r.0),
        r.1.m.pc == match crlf_byte(mem.subj, c.m.x[2]) {
            Some(_) => q + crlf_len(),
            None => back,
        },
        crlf_byte(mem.subj, c.m.x[2]) matches Some(e) ==> r.1.m.x[2] == e,
{
    let x2 = c.m.x[2];
    let s = mem.subj;
    lemma_crlf_len(q, back);
    let all = crlf_insns(q, back);
    lemma_at(is, q, all, 0);
    lemma_at(is, q, all, 1);
    lemma_s_cmp21(is, c, mem);
    let c1 = exec_b(is, c, mem, 1)->0;
    assert(super::btscs::x1_kept(is, c, mem, 1));
    lemma_s_bc(is, c1, mem, Cond::Hs, back);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_x1_step(is, c, c1, c2, mem, 1);
    assert(kept2915(c2, c));
    if x2 >= s.len() {
        return (2, c2);
    }
    lemma_at(is, q, all, 2);
    lemma_at(is, q, all, 3);
    lemma_at(is, q, all, 4);
    lemma_s_ldrb(is, c2, mem, 9, 2);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_x1_step(is, c, c2, c3, mem, 2);
    assert(c3.m.x[9] == s[x2]);
    lemma_s_cmp9(is, c3, mem, 0x0d);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_x1_step(is, c, c3, c4, mem, 3);
    lemma_s_bc(is, c4, mem, Cond::Ne, q + 11);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_x1_step(is, c, c4, c5, mem, 4);
    assert(kept2915(c5, c));
    if s[x2] != 0x0d {
        let d = lemma_crlf_adv(is, c, c5, mem, 5, q, back);
        return (8, d);
    }
    lemma_at(is, q, all, 5);
    lemma_at(is, q, all, 6);
    lemma_at(is, q, all, 7);
    lemma_s_addimm(is, c5, mem, 15, 2, 1);
    let c6 = exec_b(is, c5, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod((x2 + 1) as nat, m64() as nat);
    assert(c6.m.x[15] == x2 + 1);
    lemma_x1_step(is, c, c5, c6, mem, 5);
    lemma_s_cmpreg(is, c6, mem, 15, 1);
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_x1_step(is, c, c6, c7, mem, 6);
    lemma_s_bc(is, c7, mem, Cond::Hs, q + 11);
    let c8 = exec_b(is, c7, mem, 1)->0;
    lemma_x1_step(is, c, c7, c8, mem, 7);
    assert(kept2915(c8, c));
    if x2 + 1 >= s.len() {
        let d = lemma_crlf_adv(is, c, c8, mem, 8, q, back);
        return (11, d);
    }
    lemma_at(is, q, all, 8);
    lemma_at(is, q, all, 9);
    lemma_at(is, q, all, 10);
    lemma_s_ldrb(is, c8, mem, 9, 15);
    let c9 = exec_b(is, c8, mem, 1)->0;
    lemma_x1_step(is, c, c8, c9, mem, 8);
    assert(c9.m.x[9] == s[x2 + 1]);
    lemma_s_cmp9(is, c9, mem, 0x0a);
    let c10 = exec_b(is, c9, mem, 1)->0;
    lemma_x1_step(is, c, c9, c10, mem, 9);
    lemma_s_bc(is, c10, mem, Cond::Eq, back);
    let c11 = exec_b(is, c10, mem, 1)->0;
    lemma_x1_step(is, c, c10, c11, mem, 10);
    assert(kept2915(c11, c));
    if s[x2 + 1] == 0x0a {
        return (11, c11);
    }
    let d = lemma_crlf_adv(is, c, c11, mem, 11, q, back);
    (14, d)
}

// ---- JS3': the step ----

/// `run_t`'s step (`vm_run_csm`'s) at `.`: `local_item_spec`'s.
proof fn lemma_vm_crlf(p: Program<u8>, l: BtLay, v: AttemptView<u8>, mem: BMem, cfg: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is AnyNotNewline,
    ensures
        run_t(p, l, v, mem, cfg, st, f) == match local_item_spec(p, v.s, cfg.pos, Inst::AnyNotNewline) {
            Some(e) => run_t(p, l, v, mem, moved(cfg, cfg.pc + 1, e), st, (f - 1) as nat),
            None => back_t(p, l, v, mem, st, (f - 1) as nat),
        },
{
    reveal_with_fuel(crate::vm::spec_csm::vm_run_csm, 1);
}

/// The body of `.` under CRLF ([`crlf_insns`]): to the next head one
/// unit on where [`crlf_byte`] passes, else to the backtrack routine,
/// one `run_t` step either way. Its layout has no bail class.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_crlf(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        at_body(c, mem, p, l, v, cfg, st, f),
        p.insts@[cfg.pc] is AnyNotNewline,
        crlf_at(p),
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
        super::btscs::x1_kept(is, c, mem, w.j),
{
    let k = cfg.pc;
    let q = c.m.pc;
    let x2 = c.m.x[2];
    assert(inst_ok(p, l, k));
    assert(crlf_ok(p, l, k)) by {
        reveal(inst_ok);
    }
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    assert(falls(p, k));
    assert(k + 1 < p.insts@.len());
    lemma_charges(p, l, k + 1);
    assert(body_insns(p, l, k, q) == crlf_insns(q, l.back));
    lemma_crlf_len(q, l.back);
    assert(l.heads[k + 1] == q + crlf_len());
    let (j, d) = lemma_crlf_run(is, c, mem, q, l.back);
    let f1 = (f - 1) as nat;
    lemma_vm_crlf(p, l, v, mem, cfg, st, f);
    lemma_crlf_byte(p, v.s, x2);
    lemma_core_vars(c, d, mem, p, l, v, st);
    match crlf_byte(v.s, x2) {
        Some(e) => {
            let n2 = moved(cfg, k + 1, e);
            lemma_moved_vars(c.blk, l, cfg, k + 1, e);
            assert(d.m.x[8] == c.m.x[8]);
            assert(at_head(d, mem, p, l, v, n2, st, f1));
            Way { j, e: d, nx: Nx::Head(n2, st, f1) }
        },
        None => {
            assert(at_back(d, mem, p, l, v, st, f1));
            Way { j, e: d, nx: Nx::Back(st, f1) }
        },
    }
}

} // verus!

verus! {

// ---- JS1 and JS2: the facts ----

/// The facts of [`crlf_head`]: the bound's compare and branch, the unit's
/// load and compare, then the cursor's (`btwany::cont_f`'s first six).
pub(crate) open spec fn crlf_head_f() -> Seq<Facts> {
    seq![bd(), fcf(bd()), ltf(bd()), bd(), bd(), bd(), bd(), f151f(), l15f(), cb(), bd()]
}

/// The facts of [`crlf_insns`] (`btcert::body_f`'s arm).
#[verifier::opaque]
pub(crate) open spec fn crlf_f() -> Seq<Facts> {
    crlf_head_f() + adv_f(1, bd())
}

/// [`crlf_f`]'s length and its first facts.
pub(crate) proof fn lemma_crlf_f()
    ensures
        crlf_f().len() == crlf_len(),
        crlf_f()[0] == bd(),
        crlf_f() == crlf_head_f() + adv_f(1, bd()),
        adv_f(1, bd()) == seq![bd(), fcf(bd()), ltf(bd())],
{
    reveal(crlf_f);
    reveal_with_fuel(adv_f, 2);
    assert(adv_f(1, bd()) =~= seq![bd(), fcf(bd()), ltf(bd())]);
}

/// No fact of the template is `fresh8` (`btscs::nf8`), for a
/// scan_substring's program (`btscs::lemma_nf8_body`).
pub(crate) proof fn lemma_crlf_nf8()
    ensures
        super::btscs::nf8(crlf_f()),
{
    lemma_crlf_f();
    let f = crlf_f();
    assert forall|j: int| 0 <= j < f.len() implies !(#[trigger] f[j]).fresh8 by {
        assert(j < 11 ==> f[j] == crlf_head_f()[j]);
        assert(j >= 11 ==> f[j] == adv_f(1, bd())[j - 11]);
    }
}

/// What the template's certificate takes of the code around it at `q`.
pub(crate) open spec fn crlf_cpre(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int) -> bool {
    &&& lctx(is, fs, sh, l)
    &&& 0 <= q
    &&& at_code(is, q, crlf_insns(q, l.back))
    &&& at_f(fs, q, crlf_f())
    &&& q + crlf_len() <= l.back
    &&& sub(fs[q + crlf_len()], bd())
}

/// The tests ([`crlf_head`]) at `q` are certified.
#[verifier::spinoff_prover]
proof fn lemma_crlf_head_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        at_code(is, q, crlf_head(q, l.back)),
        at_f(fs, q, crlf_head_f()),
        q + 11 < l.back,
        fs[q + 11] == bd(),
    ensures
        forall|x: int| q <= x < q + 11 ==> #[trigger] lok(is, fs, sh, x),
{
    let h = crlf_head(q, l.back);
    let hf = crlf_head_f();
    lemma_at(is, q, h, 0);
    lemma_at(is, q, h, 1);
    lemma_at(is, q, h, 2);
    lemma_at(is, q, h, 3);
    lemma_at(is, q, h, 4);
    lemma_at(is, q, h, 5);
    lemma_at(is, q, h, 6);
    lemma_at(is, q, h, 7);
    lemma_at(is, q, h, 8);
    lemma_at(is, q, h, 9);
    lemma_at(is, q, h, 10);
    assert(fs[q + 0] == hf[0] && fs[q + 1] == hf[1] && fs[q + 2] == hf[2] && fs[q + 3] == hf[3]);
    assert(fs[q + 4] == hf[4] && fs[q + 5] == hf[5] && fs[q + 6] == hf[6] && fs[q + 7] == hf[7]);
    assert(fs[q + 8] == hf[8] && fs[q + 9] == hf[9] && fs[q + 10] == hf[10]);
    lemma_br(q + 1, l.back);
    lemma_br(q + 4, q + 11);
    lemma_br(q + 7, q + 11);
    lemma_br(q + 10, l.back);
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 1));
    assert(lok(is, fs, sh, q + 2));
    assert(lok(is, fs, sh, q + 3));
    assert(lok(is, fs, sh, q + 4));
    assert(lok(is, fs, sh, q + 5));
    assert(lok(is, fs, sh, q + 6));
    assert(lok(is, fs, sh, q + 7));
    assert(lok(is, fs, sh, q + 8));
    assert(lok(is, fs, sh, q + 9));
    assert(lok(is, fs, sh, q + 10));
    assert forall|x: int| q <= x < q + 11 implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == q || x == q + 1 || x == q + 2 || x == q + 3 || x == q + 4 || x == q + 5 || x == q + 6 || x
            == q + 7 || x == q + 8 || x == q + 9 || x == q + 10);
    }
}

/// The template at `q` is certified (JS1, JS2): every word in the
/// profile, in bounds under its facts, keeping them along each edge, and
/// no back edge.
pub(crate) proof fn lemma_crlf_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        crlf_cpre(is, fs, sh, l, q),
    ensures
        forall|x: int| q <= x < q + crlf_len() ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_crlf_len(q, l.back);
    lemma_crlf_f();
    let h = crlf_head(q, l.back);
    let a = adv_insns(q + 11, 1, l.back);
    lemma_at_code_split(is, q, h, a);
    lemma_at_f_split(fs, q, crlf_head_f(), adv_f(1, bd()));
    assert(fs[q + 11 + 0] == bd());
    lemma_crlf_head_cert(is, fs, sh, l, q);
    assert(sub(fs[q + 11 + 3], ut_out(bd())));
    lemma_adv_cert(is, fs, sh, l, q + 11, 1, bd());
}

} // verus!

verus! {

// ---- JS7 ----

/// JS7 of the template: its immediates are 0x0D and 0x0A
/// (`templates::cmp_const`) and the cursor's offset 1, no value of the
/// pattern's.
pub(crate) proof fn lemma_crlf_lowered(q: int, back: int, c: super::btenc::Ctx)
    ensures
        super::btlowered::lowered(crlf_insns(q, back), c),
{
    lemma_crlf_len(q, back);
    let h = crlf_head(q, back);
    assert(super::templates::cmp_const(0x0d) && super::templates::cmp_const(0x0a));
    assert(super::btlowered::lowered(h, c));
    super::btwide::lemma_adv_lowered(q + 11, 1, back, c);
    super::btlowered::lemma_cat(h, adv_insns(q + 11, 1, back), c);
}

// ---- The flags rule ----

/// The template at `q` keeps the flags rule (`op::aflags_ok`), on to its
/// end: each `b.cond` follows its compare, and its branches go to the
/// backtrack routine and to the move at `q + 11`, where a branch may land.
pub(crate) proof fn lemma_crlf_flags(is: Seq<Insn>, q: int, back: int)
    requires
        is.len() <= super::btenc::MAX_WORDS,
        0 <= q,
        at_code(is, q, crlf_insns(q, back)),
        0 <= back,
        super::emit::flags::lab(is, back),
        super::emit::flags::lab(is, q + crlf_insns(q, back).len()),
    ensures
        super::op::aflags_in(is, q, q + crlf_insns(q, back).len()),
        super::emit::flags::lab(is, q),
{
    lemma_crlf_len(q, back);
    assert(super::btenc::MAX_WORDS < 0x4_0000);
    if back > is.len() {
        assert(super::emit::flags::lab(is, back));
    }
    let h = crlf_head(q, back);
    let a = adv_insns(q + 11, 1, back);
    lemma_at_code_split(is, q, h, a);
    super::btwide::lemma_adv_flags(is, q + 11, 1, back);
    lemma_at(is, q + 11, a, 0);
    lemma_at(is, q, h, 0);
    lemma_at(is, q, h, 1);
    lemma_at(is, q, h, 2);
    lemma_at(is, q, h, 3);
    lemma_at(is, q, h, 4);
    lemma_at(is, q, h, 5);
    lemma_at(is, q, h, 6);
    lemma_at(is, q, h, 7);
    lemma_at(is, q, h, 8);
    lemma_at(is, q, h, 9);
    lemma_at(is, q, h, 10);
    lemma_br(q + 1, back);
    lemma_br(q + 4, q + 11);
    lemma_br(q + 7, q + 11);
    lemma_br(q + 10, back);
    assert(super::emit::flags::lab(is, q + 11));
    assert forall|pc: int| q <= pc < q + 11 implies #[trigger] super::op::aflag_at(is, pc) by {
        assert(pc == q || pc == q + 1 || pc == q + 2 || pc == q + 3 || pc == q + 4 || pc == q + 5 || pc == q + 6
            || pc == q + 7 || pc == q + 8 || pc == q + 9 || pc == q + 10);
    }
    super::emit::flags::lemma_in_cat(is, q, q + 11, q + 14);
}

} // verus!

verus! {

// ---- The dispatch: layer 1's arms ----

/// [`body_insns`]' arm, its facts' (`btcert::body_f`), as many, from
/// [`bd`].
pub(crate) proof fn lemma_body_crlf_eq(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is AnyNotNewline,
        crlf_at(p),
    ensures
        body_insns(p, l, k, q) == crlf_insns(q, l.back),
        super::btcert::body_f(p, l, k) == crlf_f(),
        super::btcert::body_f(p, l, k).len() == body_insns(p, l, k, q).len(),
        super::btcert::body_f(p, l, k).len() > 0 && super::btcert::body_f(p, l, k)[0] == bd(),
{
    reveal(super::btcert::body_f);
    lemma_crlf_len(q, l.back);
    lemma_crlf_f();
}

/// The body of `.` under CRLF at `q` is certified.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_crlf_cert(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    p: Program<u8>,
    k: int,
    q: int,
    e: int,
)
    requires
        super::btcert::body_pre(is, fs, sh, l, p, k, q, e),
        p.insts@[k] is AnyNotNewline,
        crlf_at(p),
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_body_crlf_eq(p, l, k, q);
    lemma_crlf_len(q, l.back);
    lemma_crlf_cert(is, fs, sh, l, q);
}

/// [`lemma_tmpl_len`](super::btvalidate::lemma_tmpl_len) for `.` under
/// CRLF.
pub(crate) proof fn lemma_tmpl_len_crlf(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is AnyNotNewline,
        crlf_at(p),
    ensures
        super::btsim::tmpl(p, l, k).len() == super::btvalidate::tmpl_len(p, l, k),
{
    reveal(super::btsim::tmpl);
    lemma_crlf_len(l.heads[k] + super::btsim::chg_len(l.chg[k]), l.back);
}

/// The flags rule of the body of `.` under CRLF
/// (`btemit::flags::lemma_body`'s arm).
pub(crate) proof fn lemma_crlf_body_flags(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        super::btemit::flags::bctx(is, l),
        0 <= k < p.insts@.len(),
        p.insts@[k] is AnyNotNewline,
        crlf_at(p),
        0 <= q,
        at_code(is, q, body_insns(p, l, k, q)),
        super::emit::flags::lab(is, q + body_insns(p, l, k, q).len()),
    ensures
        super::op::aflags_in(is, q, q + body_insns(p, l, k, q).len()),
        super::emit::flags::lab(is, q),
{
    let b = l.back;
    assert(0 <= b);
    assert(body_insns(p, l, k, q) == crlf_insns(q, b));
    lemma_crlf_flags(is, q, b);
}

} // verus!

verus! {

// ---- The emitter ----

/// Whether the instruction at `k` is `.` under CRLF ([`crlf_at`]), the
/// arm the dispatch takes for it.
pub(crate) fn crlf_item_x(p: &Program<u8>, k: usize) -> (r: bool)
    requires
        k < p.insts@.len(),
    ensures
        r == (p.insts@[k as int] is AnyNotNewline && crlf_at(*p)),
{
    matches!(p.insts[k], Inst::AnyNotNewline) && matches!(p.newline, Newline::CrLf)
}

/// [`inst_ok`] of `.` under CRLF at `k`: [`crlf_ok`], computed.
pub(crate) fn crlf_inst_ok_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is AnyNotNewline,
        crlf_at(*p),
    ensures
        r == inst_ok(*p, l.lay(), k as int),
{
    proof {
        reveal(inst_ok);
    }
    let ghost lay = l.lay();
    let site = l.site[k];
    assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
    let look = k >= 1 && super::btenc::look1_x(p, k - 1);
    site == u32::MAX && !l.bail && !look
}

/// [`tmpl_len`](super::btvalidate::tmpl_len) of `.` under CRLF at `k`:
/// its charge, then its words ([`crlf_len`]).
pub(crate) fn crlf_tmpl_len_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is AnyNotNewline,
        crlf_at(*p),
    ensures
        r as int == super::btvalidate::tmpl_len(*p, l.lay(), k as int),
        r <= 0x10000,
{
    let _ = p;  // named by the contract only
    let ghost lay = l.lay();
    assert(lay.chg[k as int] == l.chg@[k as int] as int);
    let c: usize = if l.chg[k] > 0 {
        2
    } else {
        0
    };
    c + 14
}

/// Appends the body of `.` under CRLF at `k` at `q` to `out`
/// (`btvalidate::tmpl_b`'s arm), stated as `body_insns`.
pub(crate) fn crlf_body_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is AnyNotNewline,
        crlf_at(*p),
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + super::btsim::body_insns(*p, l.lay(), k as int, q as int),
{
    let _ = (p, k);  // named by the contract only
    crlf_b(out, q, l.back);
    assert(super::btsim::body_insns(*p, l.lay(), k as int, q as int) == crlf_insns(q as int, l.lay().back));
}

/// Appends [`crlf_insns`] at `q` to `out` (BT-crlf).
pub(crate) fn crlf_b(out: &mut Ops, q: usize, back: usize)
    requires
        q < 0x0800_1000,
        back < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + crlf_insns(q as int, back as int),
{
    let ghost start = old(out)@;
    out.push(Op::CmpPosLen);
    out.push(bc_x(q + 1, Cond::Hs, back));
    out.push(Op::LoadUnit { t: 9, m: 2 });
    out.push(Op::CmpWImm { n: 9, imm: 0x0d });
    out.push(bc_x(q + 4, Cond::Ne, q + 11));
    out.push(Op::AddImm { d: 15, n: 2, imm: 1 });
    out.push(Op::CmpReg { n: 15, m: 1 });
    out.push(bc_x(q + 7, Cond::Hs, q + 11));
    out.push(Op::LoadUnit { t: 9, m: 15 });
    out.push(Op::CmpWImm { n: 9, imm: 0x0a });
    out.push(bc_x(q + 10, Cond::Eq, back));
    out.push(Op::CmpPosLen);
    out.push(bc_x(q + 12, Cond::Hs, back));
    out.push(Op::IncPos);
    proof {
        lemma_crlf_len(q as int, back as int);
    }
    assert(out@ =~= start + crlf_insns(q as int, back as int));
}

} // verus!
