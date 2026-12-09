//! BT-R-rep-utf (#1783 part 2, verus/theorems/JIT-NL-rep-utf.md): the
//! resume's give-back of one `\R` of a greedy `RepeatOne` over `\R` in UTF
//! mode, the UTF twin of `btnlrep::nlr_give`.
//!
//! The give-back ([`nlru_give`]) from the run's end in x2 and its floor in
//! x14: to the bail exit at or below the floor (`RepNext::Stuck`, as
//! `nlr_give`); else one unit back, then back over the continuation units
//! (0x80 to 0xBF) above the floor, up to three, which is
//! `spec::back_char_spec` from `pos - 1` ([`lemma_nlru_walk`]); at a fourth
//! continuation unit above the floor, the bail class's exit (the VM reruns
//! the attempt; `back_char_spec` is unbounded on malformed input, and
//! well-formed UTF-8 never gets there). Then `nlr_give`'s CRLF test: the
//! CR before an LF given back goes too (`nlrep::lf_after_cr`), to `cont`
//! at or below the floor, else on to the push. That is `nrep_back`'s
//! greedy arm over `nlrep::give_back_n` of a UTF program, on any subject
//! ([`lemma_nrep_back_nlu`]), with no frame invariant.
//!
//! Its immediates are 0x80 and 0xC0 (`templates::wide_unit`, as btwany's)
//! and 0x0A and 0x0D (`templates::cmp_const`, as btnlrep's).
//!
//! The dispatch: `btsim::resume_insns`' arm for a `RepeatOne` over the
//! view's `NlWide` is `btnlu2::nlrepw_res_insns`, which wraps this
//! give-back, and `btnlu2::lemma_nlrepw_resume` answers it as `nrep_back`
//! of the state model's `RepeatOne<NlWide>` (VS-nlw-rep), under either
//! `\R` convention.

use vstd::prelude::*;

use super::btvalidate::bc_x;
use super::check::Cond;
use super::op::{Op, Ops};

#[cfg(verus_keep_ghost)]
use super::btcert::{at_f, bd, fx2f, lctx, lemma_br, lok};
#[cfg(verus_keep_ghost)]
use super::btcheck::{Facts, Shape};
#[cfg(verus_keep_ghost)]
use super::btnl::lemma_cmpb;
#[cfg(verus_keep_ghost)]
use super::btrep::lemma_s_subx2;
#[cfg(verus_keep_ghost)]
use super::btrun::{
    kept29, lemma_at, lemma_s_add2, lemma_s_bc, lemma_s_cmp9, lemma_s_cmpreg, lemma_s_unit,
    lemma_then, place, regs_ok,
};
#[cfg(verus_keep_ghost)]
use super::btsim::{BMem, Bm, BtLay, b3_pc, bail_pc, bc, exec_b};
#[cfg(verus_keep_ghost)]
use super::btwany::cont_at;
#[cfg(verus_keep_ghost)]
use super::check::Insn;
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
#[cfg(verus_keep_ghost)]
use crate::vm::exec::CodeUnit;
#[cfg(verus_keep_ghost)]
use crate::vm::nlrep::{give_back_n, lf_after_cr, nl_rep, nrep_back};
#[cfg(verus_keep_ghost)]
use crate::vm::prog::{Inst, Program, RepeatMode};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{Choice, RepNext, back_char_spec, give_back_spec};

verus! {

// ---- The template ----

/// One step of the walk back at `a`, eight words: to `d` at or below the
/// floor or where the unit at the position is no continuation unit; else
/// one unit back, on to `a + 8`.
pub(crate) open spec fn nlru_step(a: int, d: int) -> Seq<Insn> {
    seq![
        Insn::CmpReg { n: 2, m: 14 },
        bc(a + 1, Cond::Ls, d),
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::CmpImm { n: 9, imm: 0x80 },
        bc(a + 4, Cond::Lo, d),
        Insn::CmpImm { n: 9, imm: 0xc0 },
        bc(a + 6, Cond::Hs, d),
        Insn::SubX2 { t: 2 },
    ]
}

/// The walk's fourth test at `a`, seven words: on to `a + 7` at or below
/// the floor or where the unit is no continuation unit; at a fourth
/// continuation unit, the bail class's exit.
pub(crate) open spec fn nlru_last(a: int) -> Seq<Insn> {
    seq![
        Insn::CmpReg { n: 2, m: 14 },
        bc(a + 1, Cond::Ls, a + 7),
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::CmpImm { n: 9, imm: 0x80 },
        bc(a + 4, Cond::Lo, a + 7),
        Insn::CmpImm { n: 9, imm: 0xc0 },
        bc(a + 6, Cond::Lo, b3_pc()),
    ]
}

/// The CRLF test at `d` (`btnlrep::nlr_give`'s words past its give-back),
/// twelve words: to `cont` at or below the floor; a CR before the LF at
/// the position goes too; then to `cont` at or below the floor, else on
/// to `d + 12`.
pub(crate) open spec fn nlru_crlf(d: int, cont: int) -> Seq<Insn> {
    let pp = d + 10;
    seq![
        Insn::CmpReg { n: 2, m: 14 },
        bc(d + 1, Cond::Ls, cont),
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::CmpImm { n: 9, imm: 0x0a },
        bc(d + 4, Cond::Ne, pp),
        Insn::SubX2 { t: 2 },
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::CmpImm { n: 9, imm: 0x0d },
        bc(d + 8, Cond::Eq, pp),
        Insn::AddX2,
        Insn::CmpReg { n: 2, m: 14 },
        bc(d + 11, Cond::Ls, cont),
    ]
}

/// The give-back's head at `q`, three words: to the bail exit at or below
/// the floor, else one unit back.
pub(crate) open spec fn nlru_head(q: int) -> Seq<Insn> {
    seq![Insn::CmpReg { n: 2, m: 14 }, bc(q + 1, Cond::Ls, bail_pc()), Insn::SubX2 { t: 2 }]
}

/// Where the walk ends: the CRLF test's place.
pub(crate) open spec fn nlru_d(q: int) -> int {
    q + 34
}

/// The give-back's words.
pub(crate) open spec fn nlru_len() -> int {
    46
}

/// The give-back of one UTF `\R` at `q`, to `cont` with no frame, else on
/// to the push at `q + 46` ([`nlru_len`]).
#[verifier::opaque]
pub(crate) open spec fn nlru_give(q: int, cont: int) -> Seq<Insn> {
    let d = nlru_d(q);
    nlru_head(q) + nlru_step(q + 3, d) + nlru_step(q + 11, d) + nlru_step(q + 19, d) + nlru_last(q + 27) + nlru_crlf(
        d,
        cont,
    )
}

/// [`nlru_give`]'s parts, where they are, and its length.
pub(crate) proof fn lemma_nlru_parts(is: Seq<Insn>, q: int, cont: int)
    requires
        at_code(is, q, nlru_give(q, cont)),
    ensures
        nlru_give(q, cont).len() == nlru_len(),
        at_code(is, q, nlru_head(q)),
        at_code(is, q + 3, nlru_step(q + 3, nlru_d(q))),
        at_code(is, q + 11, nlru_step(q + 11, nlru_d(q))),
        at_code(is, q + 19, nlru_step(q + 19, nlru_d(q))),
        at_code(is, q + 27, nlru_last(q + 27)),
        at_code(is, nlru_d(q), nlru_crlf(nlru_d(q), cont)),
{
    reveal(nlru_give);
    let d = nlru_d(q);
    let h = nlru_head(q);
    let s1 = nlru_step(q + 3, d);
    let s2 = nlru_step(q + 11, d);
    let s3 = nlru_step(q + 19, d);
    let la = nlru_last(q + 27);
    let cr = nlru_crlf(d, cont);
    lemma_at_code_split(is, q, h + s1 + s2 + s3 + la, cr);
    lemma_at_code_split(is, q, h + s1 + s2 + s3, la);
    lemma_at_code_split(is, q, h + s1 + s2, s3);
    lemma_at_code_split(is, q, h + s1, s2);
    lemma_at_code_split(is, q, h, s1);
}

// ---- JS3': the walk and the state model ----

/// Where the walk back from `b` over the continuation units above `aux`
/// stops, or nothing at a fourth one.
pub(crate) open spec fn nlru_walk(s: Seq<u8>, b: int, aux: int) -> Option<int> {
    if !(b > aux && cont_at(s, b)) {
        Some(b)
    } else if !(b - 1 > aux && cont_at(s, b - 1)) {
        Some(b - 1)
    } else if !(b - 2 > aux && cont_at(s, b - 2)) {
        Some(b - 2)
    } else if !(b - 3 > aux && cont_at(s, b - 3)) {
        Some(b - 3)
    } else {
        None
    }
}

/// Where the walk stops is `back_char_spec`'s, at or above the floor.
pub(crate) proof fn lemma_nlru_walk(s: Seq<u8>, b: int, aux: int)
    requires
        aux <= b,
    ensures
        nlru_walk(s, b, aux) matches Some(r) ==> r == back_char_spec(s, b, aux) && aux <= r <= b,
{
    <u8 as CodeUnit>::lemma_width();
    reveal_with_fuel(back_char_spec, 5);
}

/// `nrep_back`'s greedy arm for a `\R` repeat in UTF mode: stuck at or
/// below the floor, else on at the give-back (one character back,
/// `back_char_spec`, and the CR of a CRLF too), with the frame again
/// while above the floor. The UTF twin of `btnlrep::lemma_nrep_back_nl`.
pub(crate) proof fn lemma_nrep_back_nlu(p: Program<u8>, s: Seq<u8>, k: int, pos: int, aux: int)
    requires
        nl_rep(p, k),
        p.utf,
        p.insts@[k] matches Inst::RepeatOne { mode, .. } && mode == RepeatMode::Greedy,
        0 <= aux,
        pos <= s.len(),
    ensures
        pos <= aux ==> nrep_back(p, s, k, pos, aux) == RepNext::Stuck,
        pos > aux ==> ({
            let b = back_char_spec(s, pos - 1, aux);
            let g = if lf_after_cr(s, aux, b) {
                b - 1
            } else {
                b
            };
            &&& aux <= b < pos
            &&& nrep_back(p, s, k, pos, aux) == RepNext::Go(
                g,
                if g > aux {
                    Some(Choice::Rep(k, g, aux))
                } else {
                    None
                },
            )
        }),
{
    if pos > aux {
        let b = back_char_spec(s, pos - 1, aux);
        lemma_back_char_range(s, pos - 1, aux);
        assert(give_back_spec(p, s, Inst::Any, pos, aux) == Some(b));
        assert(give_back_n(p, s, p.insts@[k + 1], pos, aux) == Some(
            if lf_after_cr(s, aux, b) {
                b - 1
            } else {
                b
            },
        ));
    }
}

/// `back_char_spec` from `b` at or above the floor stays between the
/// floor and `b`.
pub(crate) proof fn lemma_back_char_range(s: Seq<u8>, b: int, aux: int)
    requires
        aux <= b,
    ensures
        aux <= back_char_spec(s, b, aux) <= b,
    decreases b - aux,
{
    <u8 as CodeUnit>::lemma_width();
    if b > aux && 0 <= b < s.len() && s[b].spec_continuation() {
        lemma_back_char_range(s, b - 1, aux);
    }
}

// ---- JS3': the template's run ----

/// One step of the walk at `a` ([`nlru_step`]): one unit back, on to
/// `a + 8`, above the floor at a continuation unit; else to `d` with the
/// position kept.
proof fn lemma_nlru_step_run(is: Seq<Insn>, c: Bm, mem: BMem, a: int, d: int) -> (r: (nat, Bm))
    requires
        at_code(is, a, nlru_step(a, d)),
        c.m.pc == a,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] < c.m.x[1],
        place(a + 8),
        place(d),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept29(r.1, c),
        c.m.x[2] > c.m.x[14] && cont_at(mem.subj, c.m.x[2]) ==> r.1.m.pc == a + 8 && r.1.m.x[2] == c.m.x[2] - 1,
        !(c.m.x[2] > c.m.x[14] && cont_at(mem.subj, c.m.x[2])) ==> r.1.m.pc == d && r.1.m.x[2] == c.m.x[2],
{
    let h = nlru_step(a, d);
    let s = mem.subj;
    let x2 = c.m.x[2];
    lemma_at(is, a, h, 0);
    lemma_s_cmpreg(is, c, mem, 2, 14);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_at(is, a, h, 1);
    lemma_s_bc(is, c1, mem, Cond::Ls, d);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    if x2 <= c.m.x[14] {
        return (2, c2);
    }
    lemma_at(is, a, h, 2);
    lemma_s_unit(is, c2, mem);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    lemma_at(is, a, h, 3);
    lemma_s_cmp9(is, c3, mem, 0x80);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    lemma_at(is, a, h, 4);
    lemma_s_bc(is, c4, mem, Cond::Lo, d);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c4, c5, mem, 4, 1);
    if s[x2] < 0x80 {
        assert(!cont_at(s, x2));
        return (5, c5);
    }
    lemma_at(is, a, h, 5);
    lemma_s_cmp9(is, c5, mem, 0xc0);
    let c6 = exec_b(is, c5, mem, 1)->0;
    lemma_then(is, c, c5, c6, mem, 5, 1);
    lemma_at(is, a, h, 6);
    lemma_s_bc(is, c6, mem, Cond::Hs, d);
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_then(is, c, c6, c7, mem, 6, 1);
    assert(cont_at(s, x2) == (s[x2] < 0xc0));
    if s[x2] >= 0xc0 {
        return (7, c7);
    }
    lemma_at(is, a, h, 7);
    lemma_s_subx2(is, c7, mem);
    let c8 = exec_b(is, c7, mem, 1)->0;
    lemma_then(is, c, c7, c8, mem, 7, 1);
    (8, c8)
}

/// The walk's fourth test at `a` ([`nlru_last`]): the bail class's exit
/// above the floor at a continuation unit; else on to `a + 7` with the
/// position kept.
proof fn lemma_nlru_last_run(is: Seq<Insn>, c: Bm, mem: BMem, a: int) -> (r: (nat, Bm))
    requires
        at_code(is, a, nlru_last(a)),
        c.m.pc == a,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] < c.m.x[1],
        place(a + 7),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept29(r.1, c),
        r.1.m.x[2] == c.m.x[2],
        r.1.m.pc == if c.m.x[2] > c.m.x[14] && cont_at(mem.subj, c.m.x[2]) {
            b3_pc()
        } else {
            a + 7
        },
{
    let h = nlru_last(a);
    let s = mem.subj;
    let x2 = c.m.x[2];
    lemma_at(is, a, h, 0);
    lemma_s_cmpreg(is, c, mem, 2, 14);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_at(is, a, h, 1);
    lemma_s_bc(is, c1, mem, Cond::Ls, a + 7);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    if x2 <= c.m.x[14] {
        return (2, c2);
    }
    lemma_at(is, a, h, 2);
    lemma_s_unit(is, c2, mem);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    lemma_at(is, a, h, 3);
    lemma_s_cmp9(is, c3, mem, 0x80);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    lemma_at(is, a, h, 4);
    lemma_s_bc(is, c4, mem, Cond::Lo, a + 7);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c4, c5, mem, 4, 1);
    if s[x2] < 0x80 {
        assert(!cont_at(s, x2));
        return (5, c5);
    }
    lemma_at(is, a, h, 5);
    lemma_s_cmp9(is, c5, mem, 0xc0);
    let c6 = exec_b(is, c5, mem, 1)->0;
    lemma_then(is, c, c5, c6, mem, 5, 1);
    lemma_at(is, a, h, 6);
    lemma_s_bc(is, c6, mem, Cond::Lo, b3_pc());
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_then(is, c, c6, c7, mem, 6, 1);
    assert(cont_at(s, x2) == (s[x2] < 0xc0));
    (7, c7)
}

/// The CRLF test at `d` ([`nlru_crlf`]) from the given-back position `b`
/// in x2, at or above the floor in x14: the CR before an LF at `b`, above
/// the floor, goes too (`lf_after_cr`); to `cont` at or below the floor,
/// else on to `d + 12`.
#[verifier::spinoff_prover]
proof fn lemma_nlru_crlf_run(is: Seq<Insn>, c: Bm, mem: BMem, d: int, cont: int) -> (r: (nat, Bm))
    requires
        at_code(is, d, nlru_crlf(d, cont)),
        c.m.pc == d,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] < c.m.x[1],
        place(d + 12),
        place(cont),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept29(r.1, c),
        ({
            let b = c.m.x[2];
            let g = if lf_after_cr(mem.subj, c.m.x[14], b) {
                b - 1
            } else {
                b
            };
            &&& r.1.m.x[2] == g
            &&& r.1.m.pc == if g <= c.m.x[14] {
                cont
            } else {
                d + 12
            }
        }),
{
    let gv = nlru_crlf(d, cont);
    let b = c.m.x[2];
    let aux = c.m.x[14];
    let s = mem.subj;
    let pp = d + 10;
    lemma_at(is, d, gv, 0);
    lemma_s_cmpreg(is, c, mem, 2, 14);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_at(is, d, gv, 1);
    lemma_s_bc(is, c1, mem, Cond::Ls, cont);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    if b <= aux {
        assert(!lf_after_cr(s, aux, b));
        return (2, c2);
    }
    lemma_at(is, d, gv, 2);
    lemma_s_unit(is, c2, mem);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    lemma_at(is, d, gv, 3);
    lemma_at(is, d, gv, 4);
    let c5 = lemma_cmpb(is, c3, mem, 0x0a, Cond::Ne, pp);
    lemma_then(is, c, c3, c5, mem, 3, 2);
    lemma_at(is, d, gv, 10);
    lemma_at(is, d, gv, 11);
    if s[b] != 0x0a {
        assert(!lf_after_cr(s, aux, b));
        lemma_s_cmpreg(is, c5, mem, 2, 14);
        let c6 = exec_b(is, c5, mem, 1)->0;
        lemma_s_bc(is, c6, mem, Cond::Ls, cont);
        let c7 = exec_b(is, c6, mem, 1)->0;
        lemma_then(is, c, c5, c6, mem, 5, 1);
        lemma_then(is, c, c6, c7, mem, 6, 1);
        return (7, c7);
    }
    lemma_at(is, d, gv, 5);
    lemma_s_subx2(is, c5, mem);
    let c6 = exec_b(is, c5, mem, 1)->0;
    lemma_at(is, d, gv, 6);
    lemma_s_unit(is, c6, mem);
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_then(is, c, c5, c6, mem, 5, 1);
    lemma_then(is, c, c6, c7, mem, 6, 1);
    lemma_at(is, d, gv, 7);
    lemma_at(is, d, gv, 8);
    let c9 = lemma_cmpb(is, c7, mem, 0x0d, Cond::Eq, pp);
    lemma_then(is, c, c7, c9, mem, 7, 2);
    let (j, c10) = if s[b - 1] == 0x0d {
        assert(lf_after_cr(s, aux, b));
        (9nat, c9)
    } else {
        assert(!lf_after_cr(s, aux, b));
        lemma_at(is, d, gv, 9);
        lemma_s_add2(is, c9, mem);
        let c10 = exec_b(is, c9, mem, 1)->0;
        lemma_then(is, c, c9, c10, mem, 9, 1);
        (10nat, c10)
    };
    assert(c10.m.pc == pp);
    lemma_s_cmpreg(is, c10, mem, 2, 14);
    let c11 = exec_b(is, c10, mem, 1)->0;
    lemma_s_bc(is, c11, mem, Cond::Ls, cont);
    let c12 = exec_b(is, c11, mem, 1)->0;
    lemma_then(is, c, c10, c11, mem, j, 1);
    lemma_then(is, c, c11, c12, mem, j + 1, 1);
    ((j + 2) as nat, c12)
}

/// The give-back at `q` ([`nlru_give`]) from the run's end `pos` in x2
/// and its floor `aux` in x14: to the bail exit at or below the floor;
/// else one unit back and over the continuation units above the floor
/// ([`nlru_walk`]), to the bail class's exit at a fourth one; else the CR
/// of a CRLF too, to `cont` at or below the floor, else on to the push
/// at `q + 46`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_nlru_give_run(is: Seq<Insn>, c: Bm, mem: BMem, q: int, cont: int) -> (r: (nat, Bm))
    requires
        at_code(is, q, nlru_give(q, cont)),
        c.m.pc == q,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] <= c.m.x[1],
        0 <= q,
        place(q + 46),
        place(cont),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept29(r.1, c),
        c.m.x[2] <= c.m.x[14] ==> r.1.m.pc == bail_pc(),
        c.m.x[2] > c.m.x[14] ==> match nlru_walk(mem.subj, c.m.x[2] - 1, c.m.x[14]) {
            None => r.1.m.pc == b3_pc(),
            Some(b) => {
                let g = if lf_after_cr(mem.subj, c.m.x[14], b) {
                    b - 1
                } else {
                    b
                };
                &&& r.1.m.x[2] == g
                &&& r.1.m.pc == if g <= c.m.x[14] {
                    cont
                } else {
                    q + 46
                }
            },
        },
{
    lemma_nlru_parts(is, q, cont);
    let pos = c.m.x[2];
    let aux = c.m.x[14];
    let s = mem.subj;
    let d = nlru_d(q);
    let h = nlru_head(q);
    lemma_at(is, q, h, 0);
    lemma_s_cmpreg(is, c, mem, 2, 14);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_at(is, q, h, 1);
    lemma_s_bc(is, c1, mem, Cond::Ls, bail_pc());
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    if pos <= aux {
        return (2, c2);
    }
    lemma_at(is, q, h, 2);
    lemma_s_subx2(is, c2, mem);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    let b = pos - 1;
    // The walk: each step on past a continuation unit above the floor.
    let (j1, e1) = lemma_nlru_step_run(is, c3, mem, q + 3, d);
    lemma_then(is, c, c3, e1, mem, 3, j1);
    let n1 = 3 + j1;
    let (n, e) = if e1.m.pc == d {
        (n1, e1)
    } else {
        let (j2, e2) = lemma_nlru_step_run(is, e1, mem, q + 11, d);
        lemma_then(is, c, e1, e2, mem, n1, j2);
        let n2 = n1 + j2;
        if e2.m.pc == d {
            (n2, e2)
        } else {
            let (j3, e3) = lemma_nlru_step_run(is, e2, mem, q + 19, d);
            lemma_then(is, c, e2, e3, mem, n2, j3);
            let n3 = n2 + j3;
            if e3.m.pc == d {
                (n3, e3)
            } else {
                let (j4, e4) = lemma_nlru_last_run(is, e3, mem, q + 27);
                lemma_then(is, c, e3, e4, mem, n3, j4);
                (n3 + j4, e4)
            }
        }
    };
    assert(kept29(e, c));
    if e.m.pc == b3_pc() {
        assert(nlru_walk(s, b, aux) is None);
        return (n as nat, e);
    }
    assert(e.m.pc == d);
    assert(nlru_walk(s, b, aux) == Some(e.m.x[2]));
    let (jt, f) = lemma_nlru_crlf_run(is, e, mem, d, cont);
    lemma_then(is, c, e, f, mem, n as nat, jt);
    ((n + jt) as nat, f)
}

// ---- JS1 and JS2: the facts ----

/// The facts of one walk step ([`nlru_step`]) from the position in the
/// window: above the floor past its test, the unit in w9 through the
/// compares and the move back.
pub(crate) open spec fn nlru_step_f() -> Seq<Facts> {
    let lt = Facts { lt: true, ..bd() };
    let g = Facts { lt: true, nz: true, ..bd() };
    let g9 = Facts { b9: true, ..g };
    seq![lt, fx2f(lt), g, g9, g9, g9, g9, g9]
}

/// The facts of the walk's fourth test ([`nlru_last`]).
pub(crate) open spec fn nlru_last_f() -> Seq<Facts> {
    nlru_step_f().subrange(0, 7)
}

/// The facts of the CRLF test ([`nlru_crlf`]): `btnlrep::nlr_give_f`'s
/// past its give-back.
pub(crate) open spec fn nlru_crlf_f() -> Seq<Facts> {
    let lt = Facts { lt: true, ..bd() };
    let g = Facts { lt: true, nz: true, ..bd() };
    let g9 = Facts { b9: true, ..g };
    let h9 = Facts { lt: true, b9: true, ..bd() };
    seq![lt, fx2f(lt), g, g9, g9, g9, h9, h9, h9, h9, bd(), fx2f(bd())]
}

/// The facts of the give-back's head ([`nlru_head`]).
pub(crate) open spec fn nlru_head_f() -> Seq<Facts> {
    seq![bd(), fx2f(bd()), Facts { nz: true, ..bd() }]
}

/// The give-back's facts ([`nlru_give`]) from [`bd`].
#[verifier::opaque]
pub(crate) open spec fn nlru_f() -> Seq<Facts> {
    nlru_head_f() + nlru_step_f() + nlru_step_f() + nlru_step_f() + nlru_last_f() + nlru_crlf_f()
}

/// [`nlru_f`]'s parts, where they are.
pub(crate) proof fn lemma_nlru_f_parts(fs: Seq<Facts>, q: int)
    requires
        at_f(fs, q, nlru_f()),
    ensures
        nlru_f().len() == nlru_len(),
        at_f(fs, q, nlru_head_f()),
        at_f(fs, q + 3, nlru_step_f()),
        at_f(fs, q + 11, nlru_step_f()),
        at_f(fs, q + 19, nlru_step_f()),
        at_f(fs, q + 27, nlru_last_f()),
        at_f(fs, q + 34, nlru_crlf_f()),
{
    reveal(nlru_f);
    let f = nlru_f();
    assert(nlru_last_f().len() == 7);
    assert forall|j: int| 0 <= j < 3 implies #[trigger] fs[q + j] == nlru_head_f()[j] by {
        assert(f[j] == nlru_head_f()[j]);
        assert(fs[q + j] == f[j]);
    }
    assert forall|j: int| 0 <= j < 8 implies #[trigger] fs[q + 3 + j] == nlru_step_f()[j] by {
        assert(f[3 + j] == nlru_step_f()[j]);
        assert(fs[q + (3 + j)] == f[3 + j]);
    }
    assert forall|j: int| 0 <= j < 8 implies #[trigger] fs[q + 11 + j] == nlru_step_f()[j] by {
        assert(f[11 + j] == nlru_step_f()[j]);
        assert(fs[q + (11 + j)] == f[11 + j]);
    }
    assert forall|j: int| 0 <= j < 8 implies #[trigger] fs[q + 19 + j] == nlru_step_f()[j] by {
        assert(f[19 + j] == nlru_step_f()[j]);
        assert(fs[q + (19 + j)] == f[19 + j]);
    }
    assert forall|j: int| 0 <= j < 7 implies #[trigger] fs[q + 27 + j] == nlru_last_f()[j] by {
        assert(f[27 + j] == nlru_last_f()[j]);
        assert(fs[q + (27 + j)] == f[27 + j]);
    }
    assert forall|j: int| 0 <= j < 12 implies #[trigger] fs[q + 34 + j] == nlru_crlf_f()[j] by {
        assert(f[34 + j] == nlru_crlf_f()[j]);
        assert(fs[q + (34 + j)] == f[34 + j]);
    }
}

/// A walk step at `a` is certified.
proof fn lemma_nlru_step_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, a: int, d: int)
    requires
        lctx(is, fs, sh, l),
        8 <= a && a + 8 <= d < is.len(),
        at_code(is, a, nlru_step(a, d)),
        at_f(fs, a, nlru_step_f()),
        fs[a + 8] == nlru_step_f()[0],
        fs[d] == nlru_step_f()[0],
    ensures
        forall|x: int| a <= x < a + 8 ==> #[trigger] lok(is, fs, sh, x),
{
    let t = nlru_step(a, d);
    let ft = nlru_step_f();
    lemma_br(a + 1, d);
    lemma_br(a + 4, d);
    lemma_br(a + 6, d);
    assert forall|j: int| 0 <= j < 8 implies is[a + j] == t[j] && fs[a + j] == ft[j] by {
        lemma_at(is, a, t, j);
    }
    assert(lok(is, fs, sh, a));
    assert(lok(is, fs, sh, a + 1));
    assert(lok(is, fs, sh, a + 2));
    assert(lok(is, fs, sh, a + 3));
    assert(lok(is, fs, sh, a + 4));
    assert(lok(is, fs, sh, a + 5));
    assert(lok(is, fs, sh, a + 6));
    assert(lok(is, fs, sh, a + 7));
    assert forall|x: int| a <= x < a + 8 implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == a || x == a + 1 || x == a + 2 || x == a + 3 || x == a + 4 || x == a + 5 || x == a + 6 || x
            == a + 7);
    }
}

/// The walk's fourth test at `a` is certified.
proof fn lemma_nlru_last_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, a: int)
    requires
        lctx(is, fs, sh, l),
        8 <= a && a + 7 < is.len(),
        at_code(is, a, nlru_last(a)),
        at_f(fs, a, nlru_last_f()),
        fs[a + 7] == nlru_step_f()[0],
    ensures
        forall|x: int| a <= x < a + 7 ==> #[trigger] lok(is, fs, sh, x),
{
    let t = nlru_last(a);
    let ft = nlru_last_f();
    lemma_br(a + 1, a + 7);
    lemma_br(a + 4, a + 7);
    lemma_br(a + 6, b3_pc());
    assert forall|j: int| 0 <= j < 7 implies is[a + j] == t[j] && fs[a + j] == ft[j] by {
        lemma_at(is, a, t, j);
    }
    assert(lok(is, fs, sh, a));
    assert(lok(is, fs, sh, a + 1));
    assert(lok(is, fs, sh, a + 2));
    assert(lok(is, fs, sh, a + 3));
    assert(lok(is, fs, sh, a + 4));
    assert(lok(is, fs, sh, a + 5));
    assert(lok(is, fs, sh, a + 6));
    assert forall|x: int| a <= x < a + 7 implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == a || x == a + 1 || x == a + 2 || x == a + 3 || x == a + 4 || x == a + 5 || x == a + 6);
    }
}

/// The CRLF test at `d` is certified.
#[verifier::spinoff_prover]
proof fn lemma_nlru_crlf_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, d: int, cont: int)
    requires
        lctx(is, fs, sh, l),
        8 <= d && d + 12 < cont < is.len(),
        at_code(is, d, nlru_crlf(d, cont)),
        at_f(fs, d, nlru_crlf_f()),
        fs[d + 12] == bd() && fs[cont] == super::btcert::rs(),
    ensures
        forall|x: int| d <= x < d + 12 ==> #[trigger] lok(is, fs, sh, x),
{
    let t = nlru_crlf(d, cont);
    let ft = nlru_crlf_f();
    lemma_br(d + 1, cont);
    lemma_br(d + 4, d + 10);
    lemma_br(d + 8, d + 10);
    lemma_br(d + 11, cont);
    assert forall|j: int| 0 <= j < 12 implies is[d + j] == t[j] && fs[d + j] == ft[j] by {
        lemma_at(is, d, t, j);
    }
    assert(lok(is, fs, sh, d));
    assert(lok(is, fs, sh, d + 1));
    assert(lok(is, fs, sh, d + 2));
    assert(lok(is, fs, sh, d + 3));
    assert(lok(is, fs, sh, d + 4));
    assert(lok(is, fs, sh, d + 5));
    assert(lok(is, fs, sh, d + 6));
    assert(lok(is, fs, sh, d + 7));
    assert(lok(is, fs, sh, d + 8));
    assert(lok(is, fs, sh, d + 9));
    assert(lok(is, fs, sh, d + 10));
    assert(lok(is, fs, sh, d + 11));
    assert forall|x: int| d <= x < d + 12 implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == d || x == d + 1 || x == d + 2 || x == d + 3 || x == d + 4 || x == d + 5 || x == d + 6 || x
            == d + 7 || x == d + 8 || x == d + 9 || x == d + 10 || x == d + 11);
    }
}

/// The give-back at `q` is certified (JS1, JS2): every position read is
/// in the window (each move back above the floor), and the code is
/// straight-line.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_nlru_give_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, cont: int)
    requires
        lctx(is, fs, sh, l),
        8 <= q && q + 46 < cont < is.len(),
        at_code(is, q, nlru_give(q, cont)),
        at_f(fs, q, nlru_f()),
        fs[q + 46] == bd() && fs[cont] == super::btcert::rs(),
    ensures
        forall|x: int| q <= x < q + 46 ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_nlru_parts(is, q, cont);
    lemma_nlru_f_parts(fs, q);
    let d = nlru_d(q);
    let h = nlru_head(q);
    let fh = nlru_head_f();
    lemma_br(q + 1, bail_pc());
    assert forall|j: int| 0 <= j < 3 implies is[q + j] == h[j] && fs[q + j] == fh[j] by {
        lemma_at(is, q, h, j);
    }
    assert(fs[(q + 3) + 0] == nlru_step_f()[0]);
    assert(fs[(q + 11) + 0] == nlru_step_f()[0]);
    assert(fs[(q + 19) + 0] == nlru_step_f()[0]);
    assert(fs[(q + 27) + 0] == nlru_last_f()[0]);
    assert(nlru_last_f()[0] == nlru_step_f()[0]);
    assert(fs[(q + 34) + 0] == nlru_crlf_f()[0]);
    assert(nlru_crlf_f()[0] == nlru_step_f()[0]);
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 1));
    assert(lok(is, fs, sh, q + 2));
    lemma_nlru_step_cert(is, fs, sh, l, q + 3, d);
    lemma_nlru_step_cert(is, fs, sh, l, q + 11, d);
    lemma_nlru_step_cert(is, fs, sh, l, q + 19, d);
    lemma_nlru_last_cert(is, fs, sh, l, q + 27);
    lemma_nlru_crlf_cert(is, fs, sh, l, d, cont);
    assert forall|x: int| q <= x < q + 46 implies #[trigger] lok(is, fs, sh, x) by {
        if x < q + 3 {
            assert(x == q || x == q + 1 || x == q + 2);
        }
    }
}

// ---- JS7 ----

/// JS7 of the give-back: its immediates are the continuation bounds 0x80
/// and 0xC0 and the newline units LF and CR; no value of the pattern's.
pub(crate) proof fn lemma_nlru_lowered(q: int, cont: int, c: super::btenc::Ctx)
    ensures
        super::btlowered::lowered(nlru_give(q, cont), c),
{
    reveal(nlru_give);
    let d = nlru_d(q);
    let h = nlru_head(q);
    let s1 = nlru_step(q + 3, d);
    let s2 = nlru_step(q + 11, d);
    let s3 = nlru_step(q + 19, d);
    let la = nlru_last(q + 27);
    let cr = nlru_crlf(d, cont);
    assert(super::btlowered::lowered(h, c));
    assert(super::btlowered::lowered(s1, c));
    assert(super::btlowered::lowered(s2, c));
    assert(super::btlowered::lowered(s3, c));
    assert(super::btlowered::lowered(la, c));
    assert(super::btlowered::lowered(cr, c));
    super::btlowered::lemma_cat(h, s1, c);
    super::btlowered::lemma_cat(h + s1, s2, c);
    super::btlowered::lemma_cat(h + s1 + s2, s3, c);
    super::btlowered::lemma_cat(h + s1 + s2 + s3, la, c);
    super::btlowered::lemma_cat(h + s1 + s2 + s3 + la, cr, c);
}

// ---- The flags rule ----

/// A walk step at `a` keeps the flags rule: each `b.cond` after its
/// compare, each target a landing word.
proof fn lemma_nlru_step_flags(is: Seq<Insn>, a: int, d: int)
    requires
        at_code(is, a, nlru_step(a, d)),
        0 <= a,
        place(a + 8),
        place(d),
        super::emit::flags::lab(is, d),
    ensures
        super::op::aflags_in(is, a, a + 8),
{
    let t = nlru_step(a, d);
    assert forall|j: int| 0 <= j < 8 implies #[trigger] is[a + j] == t[j] by {
        lemma_at(is, a, t, j);
    }
    super::emit::lemma_f19(a + 1, d);
    super::emit::lemma_f19(a + 4, d);
    super::emit::lemma_f19(a + 6, d);
    assert forall|x: int| a <= x < a + 8 implies #[trigger] super::op::aflag_at(is, x) by {
        assert(is[a + (x - a)] == t[x - a]);
        if x > a {
            assert(is[a + (x - 1 - a)] == t[x - 1 - a]);
        }
    }
}

/// The walk's fourth test at `a` keeps the flags rule.
proof fn lemma_nlru_last_flags(is: Seq<Insn>, a: int)
    requires
        at_code(is, a, nlru_last(a)),
        0 <= a,
        place(a + 7),
        super::emit::flags::lab(is, a + 7),
        super::emit::flags::lab(is, b3_pc()),
    ensures
        super::op::aflags_in(is, a, a + 7),
{
    let t = nlru_last(a);
    assert forall|j: int| 0 <= j < 7 implies #[trigger] is[a + j] == t[j] by {
        lemma_at(is, a, t, j);
    }
    super::emit::lemma_f19(a + 1, a + 7);
    super::emit::lemma_f19(a + 4, a + 7);
    super::emit::lemma_f19(a + 6, b3_pc());
    assert forall|x: int| a <= x < a + 7 implies #[trigger] super::op::aflag_at(is, x) by {
        assert(is[a + (x - a)] == t[x - a]);
        if x > a {
            assert(is[a + (x - 1 - a)] == t[x - 1 - a]);
        }
    }
}

/// The CRLF test at `d` keeps the flags rule.
proof fn lemma_nlru_crlf_flags(is: Seq<Insn>, d: int, cont: int)
    requires
        at_code(is, d, nlru_crlf(d, cont)),
        0 <= d,
        place(d + 12),
        place(cont),
        super::emit::flags::lab(is, cont),
    ensures
        super::op::aflags_in(is, d, d + 12),
{
    let t = nlru_crlf(d, cont);
    assert forall|j: int| 0 <= j < 12 implies #[trigger] is[d + j] == t[j] by {
        lemma_at(is, d, t, j);
    }
    super::emit::lemma_f19(d + 1, cont);
    super::emit::lemma_f19(d + 4, d + 10);
    super::emit::lemma_f19(d + 8, d + 10);
    super::emit::lemma_f19(d + 11, cont);
    assert(is[d + 10] == t[10]);
    assert forall|x: int| d <= x < d + 12 implies #[trigger] super::op::aflag_at(is, x) by {
        assert(is[d + (x - d)] == t[x - d]);
        if x > d {
            assert(is[d + (x - 1 - d)] == t[x - 1 - d]);
        }
    }
}

/// The give-back at `q` keeps the flags rule, on to its end, and starts
/// at a landing word.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_nlru_flags(is: Seq<Insn>, l: BtLay, q: int, cont: int)
    requires
        super::btemit::flags::bctx(is, l),
        0 <= q,
        place(q + 46),
        place(cont),
        at_code(is, q, nlru_give(q, cont)),
        super::emit::flags::lab(is, cont),
    ensures
        super::op::aflags_in(is, q, q + 46),
        super::op::land(is[q]),
{
    lemma_nlru_parts(is, q, cont);
    let d = nlru_d(q);
    let h = nlru_head(q);
    let cr = nlru_crlf(d, cont);
    assert forall|j: int| 0 <= j < 3 implies #[trigger] is[q + j] == h[j] by {
        lemma_at(is, q, h, j);
    }
    lemma_at(is, q, h, 0);
    assert(is[q] == h[0]);
    lemma_at(is, d, cr, 0);
    assert(is[d] == cr[0]);
    assert(super::emit::flags::lab(is, d));
    super::emit::lemma_f19(q + 1, bail_pc());
    assert forall|x: int| q <= x < q + 3 implies #[trigger] super::op::aflag_at(is, x) by {
        assert(is[q + (x - q)] == h[x - q]);
        if x > q {
            assert(is[q + (x - 1 - q)] == h[x - 1 - q]);
        }
    }
    lemma_nlru_step_flags(is, q + 3, d);
    lemma_nlru_step_flags(is, q + 11, d);
    lemma_nlru_step_flags(is, q + 19, d);
    lemma_nlru_last_flags(is, q + 27);
    lemma_nlru_crlf_flags(is, d, cont);
    super::emit::flags::lemma_in_cat(is, q, q + 3, q + 11);
    super::emit::flags::lemma_in_cat(is, q, q + 11, q + 19);
    super::emit::flags::lemma_in_cat(is, q, q + 19, q + 27);
    super::emit::flags::lemma_in_cat(is, q, q + 27, q + 34);
    super::emit::flags::lemma_in_cat(is, q, q + 34, q + 46);
}

// ---- The emitter's builder ----

/// Appends a walk step at `a` to `out` ([`nlru_step`]).
fn nlru_step_b(out: &mut Ops, a: usize, d: usize)
    requires
        a + 8 < 0x4000_0000,
        d < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + nlru_step(a as int, d as int),
{
    let ghost pre = out@;
    out.push(Op::CmpReg { n: 2, m: 14 });
    out.push(bc_x(a + 1, Cond::Ls, d));
    out.push(Op::LoadUnit { t: 9, m: 2 });
    out.push(Op::CmpWImm { n: 9, imm: 0x80 });
    out.push(bc_x(a + 4, Cond::Lo, d));
    out.push(Op::CmpWImm { n: 9, imm: 0xc0 });
    out.push(bc_x(a + 6, Cond::Hs, d));
    out.push(Op::PrevPos { t: 2 });
    assert(out@ =~= pre + nlru_step(a as int, d as int));
}

/// Appends the give-back at `q` to `out`, to `cont` with no frame
/// ([`nlru_give`]; the wide resume's builder,
/// `btnlu2::nlrepw_res_seq_b`, calls it).
pub(crate) fn nlru_give_b(out: &mut Ops, q: usize, cont: usize)
    requires
        q + 46 < 0x4000_0000,
        cont < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + nlru_give(q as int, cont as int),
{
    let ghost pre = out@;
    let d = q + 34;
    out.push(Op::CmpReg { n: 2, m: 14 });
    out.push(bc_x(q + 1, Cond::Ls, 4));
    out.push(Op::PrevPos { t: 2 });
    let ghost o1 = out@;
    assert(o1 =~= pre + nlru_head(q as int));
    nlru_step_b(out, q + 3, d);
    nlru_step_b(out, q + 11, d);
    nlru_step_b(out, q + 19, d);
    let ghost o2 = out@;
    let a = q + 27;
    out.push(Op::CmpReg { n: 2, m: 14 });
    out.push(bc_x(a + 1, Cond::Ls, a + 7));
    out.push(Op::LoadUnit { t: 9, m: 2 });
    out.push(Op::CmpWImm { n: 9, imm: 0x80 });
    out.push(bc_x(a + 4, Cond::Lo, a + 7));
    out.push(Op::CmpWImm { n: 9, imm: 0xc0 });
    out.push(bc_x(a + 6, Cond::Lo, 6));
    let ghost o3 = out@;
    assert(o3 =~= o2 + nlru_last(a as int));
    out.push(Op::CmpReg { n: 2, m: 14 });
    out.push(bc_x(d + 1, Cond::Ls, cont));
    out.push(Op::LoadUnit { t: 9, m: 2 });
    out.push(Op::CmpWImm { n: 9, imm: 0x0a });
    out.push(bc_x(d + 4, Cond::Ne, d + 10));
    out.push(Op::PrevPos { t: 2 });
    out.push(Op::LoadUnit { t: 9, m: 2 });
    out.push(Op::CmpWImm { n: 9, imm: 0x0d });
    out.push(bc_x(d + 8, Cond::Eq, d + 10));
    out.push(Op::IncPos);
    out.push(Op::CmpReg { n: 2, m: 14 });
    out.push(bc_x(d + 11, Cond::Ls, cont));
    proof {
        assert(bail_pc() == 4 && b3_pc() == 6);
        assert(out@ =~= o3 + nlru_crlf(d as int, cont as int));
        reveal(nlru_give);
    }
    assert(out@ =~= pre + nlru_give(q as int, cont as int));
}

} // verus!
