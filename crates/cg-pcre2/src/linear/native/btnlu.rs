//! BT-R-utf (#1784): native backtracking code for `Inst::NlWide`, the
//! wide view's mode-free `\R` (`vm::spec::nlw_next`, VS-nlw, #2132;
//! verus/theorems/JIT-NL-utf.md), which stands for a lone `\R` of a UTF
//! program.
//!
//! - Under `PCRE2_BSR_UNICODE` the template ([`nlu_insns`]) compares the
//!   unit at the position with the newlines' units themselves (no class
//!   map): a CR goes on one unit, and one more where an LF follows it
//!   inside the window; an LF, a VT or an FF goes on one unit; a 0xC2
//!   followed by 0x85 (U+0085) goes on two; a 0xE2 followed by 0x80 and
//!   then 0xA8 or 0xA9 (U+2028, U+2029) goes on three; anything else,
//!   among them a lone 0x85, or the window's end, backtracks. The units
//!   after the position are read through the cursor x15 (`x15 = x2 + j`,
//!   bounded by the window), as `btwany`'s are. No bail exit.
//! - Under `PCRE2_BSR_ANYCRLF` it is `btnl`'s template outside Unicode
//!   ([`btnl::nl_insns`](super::btnl::nl_insns) with `uni` false): a unit
//!   at or above 0x80 starts no CR or LF in either mode
//!   ([`lemma_nlu_crlf`]).
//! - JS3' ([`lemma_nlw_run`], [`lemma_body_nlw`]): the template ends where
//!   `nl_end(s, true, bsr, pos)` says on any subject, well-formed or not
//!   ([`lemma_nlu_bridge`], over `spec_lalt::lemma_enc_read` and
//!   `lemma_read_enc`), else at the backtrack routine; the step is one
//!   `vm_run_cs` step, paid by its block's charge as a local item's is.
//! - JS1 and JS2 ([`nlu_f`], [`lemma_nlu_cert`]), the flags rule
//!   ([`lemma_nlu_flags`]) and JS7 ([`lemma_nlu_lowered`]: the newline
//!   units, `templates::cmp_const` and `templates::wide_unit`, and the
//!   cursor's offsets 1 and 2).

use vstd::prelude::*;

use super::btvalidate::{BtLayout, b_to_x, bc_x};
use super::check::Cond;
use super::op::{Op, Ops};
use crate::vm::prog::{Bsr, Inst, Program};

#[cfg(verus_keep_ghost)]
use super::btcert::{at_f, bd, cb, fcf, fu, lctx, lemma_at_f_split, lemma_br, lok, ut_out};
#[cfg(verus_keep_ghost)]
use super::btcheck::{Facts, Shape, sub};
#[cfg(verus_keep_ghost)]
use super::btnative::{
    Nx, Way, at_back, at_body, at_head, lemma_body_code, lemma_charges, lemma_core_vars,
    lemma_moved_vars, way_ok, way_reads,
};
#[cfg(verus_keep_ghost)]
use super::btnl::{nl_byte, nl_head, nl_insns, nl_len, nl_lt};
#[cfg(verus_keep_ghost)]
use super::btref::{lemma_s_addimm, lemma_s_ldrb};
#[cfg(verus_keep_ghost)]
use super::btrun::{
    lemma_at, lemma_s_add2, lemma_s_b, lemma_s_bc, lemma_s_cmp9, lemma_s_cmp21, lemma_s_cmpreg,
    lemma_s_unit, lemma_then, place, regs_ok,
};
#[cfg(verus_keep_ghost)]
use super::btsim::{BMem, Bm, BtLay, b_to, bc, body_insns, bt_code, exec_b, falls, inst_ok};
#[cfg(verus_keep_ghost)]
use super::btutf::reads_ascii;
#[cfg(verus_keep_ghost)]
use super::btwany::{adv1_f, lemma_adv_one};
#[cfg(verus_keep_ghost)]
use super::btwide::{adv_insns, f151f, kept2915, l15f, lemma_adv_len, lemma_adv_run, ltf};
#[cfg(verus_keep_ghost)]
use super::check::{Insn, m64};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{AttemptView, ChoiceC, Config, moved, nl_end};

verus! {

// ---- The template ----

/// The Unicode template's words.
pub(crate) open spec fn nlu_len() -> int {
    53
}

/// The compares after [`nl_head`] at `a` (the template's `q + 5`): LF,
/// VT and FF to the one-unit move at `a + 45`, 0xC2 to the NEL's test at
/// `a + 25`, and anything but 0xE2 to `back`.
pub(crate) open spec fn nlu_ones(a: int, back: int) -> Seq<Insn> {
    seq![
        Insn::CmpImm { n: 9, imm: 0x0a },
        bc(a + 1, Cond::Eq, a + 45),
        Insn::CmpImm { n: 9, imm: 0x0b },
        bc(a + 3, Cond::Eq, a + 45),
        Insn::CmpImm { n: 9, imm: 0x0c },
        bc(a + 5, Cond::Eq, a + 45),
        Insn::CmpImm { n: 9, imm: 0xc2 },
        bc(a + 7, Cond::Eq, a + 25),
        Insn::CmpImm { n: 9, imm: 0xe2 },
        bc(a + 9, Cond::Ne, back),
    ]
}

/// The template's first 15 words at `q`: [`nl_head`] (to `back` at the
/// window's end, the unit into w9, to the CR's way at `q + 37`), then
/// [`nlu_ones`].
pub(crate) open spec fn nlu_hd(q: int, back: int) -> Seq<Insn> {
    nl_head(q, back, q + 37) + nlu_ones(q + 5, back)
}

/// The unit `j` past the position at `a`, four words: the cursor at it,
/// to `to` past the window's end, the unit into w9.
pub(crate) open spec fn cur_insns(a: int, j: int, to: int) -> Seq<Insn> {
    seq![
        Insn::AddImm { d: 15, n: 2, imm: j as u32 },
        Insn::CmpReg { n: 15, m: 1 },
        bc(a + 2, Cond::Hs, to),
        Insn::LdrbSubject { t: 9, m: 15 },
    ]
}

/// The tests of an 0xE2's two units at `a` (15 words): 0x80, then 0xA8 or
/// 0xA9, to the three-unit move at `a + 29`; else to `back`.
pub(crate) open spec fn nlu_e2(a: int, back: int) -> Seq<Insn> {
    cur_insns(a, 1, back) + seq![Insn::CmpImm { n: 9, imm: 0x80 }, bc(a + 5, Cond::Ne, back)] + cur_insns(a + 6, 2, back)
        + seq![
        Insn::CmpImm { n: 9, imm: 0xa8 },
        bc(a + 11, Cond::Eq, a + 29),
        Insn::CmpImm { n: 9, imm: 0xa9 },
        bc(a + 13, Cond::Eq, a + 29),
        b_to(a + 14, back),
    ]
}

/// The test of an 0xC2's unit at `a` (7 words): 0x85 to the two-unit
/// move at `a + 17`, else to `back`.
pub(crate) open spec fn nlu_nel(a: int, back: int) -> Seq<Insn> {
    cur_insns(a, 1, back) + seq![Insn::CmpImm { n: 9, imm: 0x85 }, bc(a + 5, Cond::Eq, a + 17), b_to(a + 6, back)]
}

/// The CR's way at `a` (7 words): past the CR, then to the one-unit move
/// at `a + 13` where an LF follows inside the window, else to the end at
/// `a + 16`.
pub(crate) open spec fn nlu_cr(a: int) -> Seq<Insn> {
    seq![
        Insn::AddX2,
        Insn::CmpX2X1,
        bc(a + 2, Cond::Hs, a + 16),
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::CmpImm { n: 9, imm: 0x0a },
        bc(a + 5, Cond::Eq, a + 13),
        b_to(a + 6, a + 16),
    ]
}

/// The template of `NlWide` at `q` under `PCRE2_BSR_UNICODE`
/// (BT-R-utf), `back` the backtrack routine: the head and its compares,
/// the 0xE2 tests at `q + 15`, the NEL's at `q + 30`, the CR's way at
/// `q + 37`, and the moves of three, two or one units at `q + 44`,
/// `q + 47` and `q + 50`, to the end at `q + 53`.
#[verifier::opaque]
pub(crate) open spec fn nlu_insns(q: int, back: int) -> Seq<Insn> {
    nlu_hd(q, back) + nlu_e2(q + 15, back) + nlu_nel(q + 30, back) + nlu_cr(q + 37) + adv_insns(q + 44, 3, back)
}

/// [`nlu_insns`]' parts and length.
pub(crate) proof fn lemma_nlu_len(q: int, back: int)
    ensures
        nlu_insns(q, back).len() == nlu_len(),
        nlu_insns(q, back) == nlu_hd(q, back) + nlu_e2(q + 15, back) + nlu_nel(q + 30, back) + nlu_cr(q + 37)
            + adv_insns(q + 44, 3, back),
        nlu_hd(q, back).len() == 15,
        nlu_e2(q + 15, back).len() == 15,
        nlu_nel(q + 30, back).len() == 7,
        nlu_cr(q + 37).len() == 7,
        adv_insns(q + 44, 3, back).len() == 9,
{
    reveal(nlu_insns);
    lemma_adv_len(q + 44, 3, back);
}

/// [`nlu_insns`]' five parts at `q`, each where it is.
proof fn lemma_nlu_split(is: Seq<Insn>, q: int, back: int)
    requires
        at_code(is, q, nlu_insns(q, back)),
    ensures
        at_code(is, q, nlu_hd(q, back)),
        at_code(is, q + 15, nlu_e2(q + 15, back)),
        at_code(is, q + 30, nlu_nel(q + 30, back)),
        at_code(is, q + 37, nlu_cr(q + 37)),
        at_code(is, q + 44, adv_insns(q + 44, 3, back)),
{
    lemma_nlu_len(q, back);
    let h = nlu_hd(q, back);
    let e = nlu_e2(q + 15, back);
    let n = nlu_nel(q + 30, back);
    let c = nlu_cr(q + 37);
    let a = adv_insns(q + 44, 3, back);
    lemma_at_code_split(is, q, h + e + n + c, a);
    lemma_at_code_split(is, q, h + e + n, c);
    lemma_at_code_split(is, q, h + e, n);
    lemma_at_code_split(is, q, h, e);
}

/// The moves of three units at `a` hold those of two at `a + 3` and of
/// one at `a + 6`.
proof fn lemma_adv3(is: Seq<Insn>, a: int, back: int)
    requires
        at_code(is, a, adv_insns(a, 3, back)),
    ensures
        at_code(is, a + 3, adv_insns(a + 3, 2, back)),
        at_code(is, a + 6, adv_insns(a + 6, 1, back)),
{
    lemma_adv_one(a, 3, back);
    lemma_adv_len(a, 1, back);
    lemma_at_code_split(is, a, adv_insns(a, 1, back), adv_insns(a + 3, 2, back));
    lemma_adv_one(a + 3, 2, back);
    lemma_adv_len(a + 3, 1, back);
    lemma_at_code_split(is, a + 3, adv_insns(a + 3, 1, back), adv_insns(a + 6, 1, back));
}

// ---- The step over bytes ----

/// Where `\R` at `pos` of the bytes `s` ends in UTF mode under
/// `PCRE2_BSR_UNICODE`, as the template reads the units: a CR (with an
/// LF after it), an LF, a VT or an FF, C2 85, or E2 80 A8 or A9.
pub(crate) open spec fn nlu_at(s: Seq<u8>, pos: int) -> Option<int> {
    if !(0 <= pos < s.len()) {
        None
    } else if s[pos] == 0x0d {
        if pos + 1 < s.len() && s[pos + 1] == 0x0a {
            Some(pos + 2)
        } else {
            Some(pos + 1)
        }
    } else if s[pos] == 0x0a || s[pos] == 0x0b || s[pos] == 0x0c {
        Some(pos + 1)
    } else if s[pos] == 0xc2 {
        if pos + 1 < s.len() && s[pos + 1] == 0x85 {
            Some(pos + 2)
        } else {
            None
        }
    } else if s[pos] == 0xe2 {
        if pos + 2 < s.len() && s[pos + 1] == 0x80 && (s[pos + 2] == 0xa8 || s[pos + 2] == 0xa9) {
            Some(pos + 3)
        } else {
            None
        }
    } else {
        None
    }
}

/// The encodings of U+0085, U+2028 and U+2029.
proof fn lemma_nl_encs()
    ensures
        vstd::utf8::is_scalar(0x85),
        vstd::utf8::is_scalar(0x2028),
        vstd::utf8::is_scalar(0x2029),
        vstd::utf8::encode_scalar(0x85) == seq![0xc2u8, 0x85u8],
        vstd::utf8::encode_scalar(0x2028) == seq![0xe2u8, 0x80u8, 0xa8u8],
        vstd::utf8::encode_scalar(0x2029) == seq![0xe2u8, 0x80u8, 0xa9u8],
{
    assert(vstd::utf8::leading_byte_width_2(0x85) == 0xc2u8) by (compute_only);
    assert(vstd::utf8::last_continuation_byte(0x85) == 0x85u8) by (compute_only);
    assert(vstd::utf8::leading_byte_width_3(0x2028) == 0xe2u8) by (compute_only);
    assert(vstd::utf8::second_last_continuation_byte(0x2028) == 0x80u8) by (compute_only);
    assert(vstd::utf8::last_continuation_byte(0x2028) == 0xa8u8) by (compute_only);
    assert(vstd::utf8::leading_byte_width_3(0x2029) == 0xe2u8) by (compute_only);
    assert(vstd::utf8::second_last_continuation_byte(0x2029) == 0x80u8) by (compute_only);
    assert(vstd::utf8::last_continuation_byte(0x2029) == 0xa9u8) by (compute_only);
    assert(vstd::utf8::encode_scalar(0x85) =~= seq![0xc2u8, 0x85u8]);
    assert(vstd::utf8::encode_scalar(0x2028) =~= seq![0xe2u8, 0x80u8, 0xa8u8]);
    assert(vstd::utf8::encode_scalar(0x2029) =~= seq![0xe2u8, 0x80u8, 0xa9u8]);
}

/// The bridge (JS3'), under `PCRE2_BSR_UNICODE`: `\R` in UTF mode ends
/// where [`nlu_at`] says, on any subject. A wide newline is read only
/// from its encoding (`spec_lalt::lemma_read_enc`: the unchecked form is
/// a surrogate), and its encoding is read as it
/// (`spec_lalt::lemma_enc_read`); a unit at or above 0x80 starts no
/// character below 0x80 (`spec::lemma_ascii_read`).
pub(crate) proof fn lemma_nlu_bridge(s: Seq<u8>, pos: int)
    ensures
        nl_end(s, true, Bsr::Unicode, pos) == nlu_at(s, pos),
{
    reveal(crate::vm::spec::char_at_spec);
    if !(0 <= pos < s.len()) || s[pos] < 0x80 {
        return;
    }
    lemma_nl_encs();
    if nlu_at(s, pos) is Some {
        reveal(crate::vm::spec::literal_spec);
        if s[pos] == 0xc2 {
            assert(s.subrange(pos, pos + 2) =~= seq![0xc2u8, 0x85u8]);
            crate::vm::spec_lalt::lemma_enc_read(s, pos, 0x85);
        } else if s[pos + 2] == 0xa8 {
            assert(s.subrange(pos, pos + 3) =~= seq![0xe2u8, 0x80u8, 0xa8u8]);
            crate::vm::spec_lalt::lemma_enc_read(s, pos, 0x2028);
        } else {
            assert(s.subrange(pos, pos + 3) =~= seq![0xe2u8, 0x80u8, 0xa9u8]);
            crate::vm::spec_lalt::lemma_enc_read(s, pos, 0x2029);
        }
    } else {
        match crate::vm::spec::char_at_spec(s, true, pos) {
            Some((c, n)) => {
                if c < 0x80 {
                    crate::vm::spec::lemma_ascii_read(s, true, pos, c, n);
                } else if c == 0x85 || c == 0x2028 || c == 0x2029 {
                    crate::vm::spec_lalt::lemma_read_enc(s, pos, c, n);
                    reveal(crate::vm::spec::literal_spec);
                    let e = vstd::utf8::encode_scalar(c);
                    assert(s.subrange(pos, pos + e.len())[0] == s[pos]);
                    assert(s.subrange(pos, pos + e.len())[1] == s[pos + 1]);
                    if c != 0x85 {
                        assert(s.subrange(pos, pos + e.len())[2] == s[pos + 2]);
                    }
                }
            },
            None => {},
        }
    }
}

/// The bridge under `PCRE2_BSR_ANYCRLF`: `\R` in UTF mode ends where it
/// does outside it ([`nl_byte`] outside Unicode), since a unit at or
/// above 0x80 starts no CR or LF.
pub(crate) proof fn lemma_nlu_crlf(s: Seq<u8>, pos: int)
    ensures
        nl_end(s, true, Bsr::AnyCrLf, pos) == nl_byte(s, false, pos),
{
    reveal(crate::vm::spec::char_at_spec);
    if 0 <= pos < s.len() && s[pos] >= 0x80 {
        match crate::vm::spec::char_at_spec(s, true, pos) {
            Some((c, n)) => {
                if c < 0x80 {
                    crate::vm::spec::lemma_ascii_read(s, true, pos, c, n);
                }
            },
            None => {},
        }
    }
}

// ---- JS3': the template's run ----

/// The cursor at the unit `j` past the position at `a` ([`cur_insns`]):
/// to `to` past the window's end, else on with the unit in w9.
proof fn lemma_cur_run(is: Seq<Insn>, c: Bm, mem: BMem, a: int, j: int, to: int) -> (r: (nat, Bm))
    requires
        at_code(is, a, cur_insns(a, j, to)),
        1 <= j <= 2,
        c.m.pc == a,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] < c.m.x[1],
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= a,
        place(a + 4),
        place(to),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept2915(r.1, c),
        r.1.m.x[2] == c.m.x[2],
        r.1.m.pc == if c.m.x[2] + j >= mem.subj.len() {
            to
        } else {
            a + 4
        },
        c.m.x[2] + j < mem.subj.len() ==> r.1.m.x[9] == mem.subj[c.m.x[2] + j] && r.1.m.x[9] < 256,
{
    let x2 = c.m.x[2];
    let s = mem.subj;
    let h = cur_insns(a, j, to);
    lemma_at(is, a, h, 0);
    lemma_at(is, a, h, 1);
    lemma_at(is, a, h, 2);
    lemma_at(is, a, h, 3);
    lemma_s_addimm(is, c, mem, 15, 2, j as u32);
    let c1 = exec_b(is, c, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod((x2 + j) as nat, m64() as nat);
    assert(c1.m.x[15] == x2 + j);
    lemma_s_cmpreg(is, c1, mem, 15, 1);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_s_bc(is, c2, mem, Cond::Hs, to);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    assert(kept2915(c3, c));
    if x2 + j >= s.len() {
        return (3, c3);
    }
    lemma_s_ldrb(is, c3, mem, 9, 15);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    assert(c4.m.x[9] == s[x2 + j]);
    assert(kept2915(c4, c));
    (4, c4)
}

/// `cmp w9, #imm; b.cond to` at `c`'s pc (`btnl::lemma_cmpb`), kept
/// as [`kept2915`] states it.
proof fn lemma_cb(is: Seq<Insn>, c: Bm, c0: Bm, mem: BMem, imm: u32, cond: Cond, to: int) -> (d: Bm)
    requires
        0 <= c.m.pc,
        c.m.pc + 1 < is.len(),
        is[c.m.pc] == (Insn::CmpImm { n: 9, imm }),
        is[c.m.pc + 1] == bc(c.m.pc + 1, cond, to),
        regs_ok(c.m),
        c.m.x[9] < 256,
        place(c.m.pc + 1),
        place(to),
        cond == Cond::Eq || cond == Cond::Ne,
        kept2915(c, c0),
    ensures
        exec_b(is, c, mem, 2) == Some(d),
        d.m.x == c.m.x,
        kept2915(d, c0),
        d.m.pc == if (c.m.x[9] == imm as int) == (cond == Cond::Eq) {
            to
        } else {
            c.m.pc + 2
        },
{
    super::btnl::lemma_cmpb(is, c, mem, imm, cond, to)
}

/// The head and its compares at `q` ([`nlu_hd`]): to `back` at the
/// window's end or at a unit that starts no newline, else to the way of
/// the unit at the position.
pub(crate) open spec fn nlu_hd_to(s: Seq<u8>, x2: int, q: int, back: int) -> int {
    if x2 >= s.len() {
        back
    } else if s[x2] == 0x0d {
        q + 37
    } else if s[x2] == 0x0a || s[x2] == 0x0b || s[x2] == 0x0c {
        q + 50
    } else if s[x2] == 0xc2 {
        q + 30
    } else if s[x2] == 0xe2 {
        q + 15
    } else {
        back
    }
}

/// [`nlu_hd`]'s run from `q`.
#[verifier::spinoff_prover]
proof fn lemma_nlu_hd_run(is: Seq<Insn>, c: Bm, mem: BMem, q: int, back: int) -> (r: (nat, Bm))
    requires
        at_code(is, q, nlu_hd(q, back)),
        c.m.pc == q,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] <= c.m.x[1],
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= q,
        place(q + nlu_len()),
        place(back),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept2915(r.1, c),
        r.1.m.x[2] == c.m.x[2],
        r.1.m.pc == nlu_hd_to(mem.subj, c.m.x[2], q, back),
{
    let x2 = c.m.x[2];
    let s = mem.subj;
    let hd = nl_head(q, back, q + 37);
    let o = nlu_ones(q + 5, back);
    lemma_at_code_split(is, q, hd, o);
    lemma_at(is, q, hd, 0);
    lemma_at(is, q, hd, 1);
    lemma_s_cmp21(is, c, mem);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_bc(is, c1, mem, Cond::Hs, back);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    if x2 >= s.len() {
        return (2, c2);
    }
    lemma_at(is, q, hd, 2);
    lemma_at(is, q, hd, 3);
    lemma_at(is, q, hd, 4);
    lemma_s_unit(is, c2, mem);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    assert(c3.m.x[9] == s[x2]);
    let c5 = lemma_cb(is, c3, c, mem, 0x0d, Cond::Eq, q + 37);
    lemma_then(is, c, c3, c5, mem, 3, 2);
    if s[x2] == 0x0d {
        return (5, c5);
    }
    let a = q + 5;
    lemma_at(is, a, o, 0);
    lemma_at(is, a, o, 1);
    let c7 = lemma_cb(is, c5, c, mem, 0x0a, Cond::Eq, a + 45);
    lemma_then(is, c, c5, c7, mem, 5, 2);
    if s[x2] == 0x0a {
        return (7, c7);
    }
    lemma_at(is, a, o, 2);
    lemma_at(is, a, o, 3);
    let c9 = lemma_cb(is, c7, c, mem, 0x0b, Cond::Eq, a + 45);
    lemma_then(is, c, c7, c9, mem, 7, 2);
    if s[x2] == 0x0b {
        return (9, c9);
    }
    lemma_at(is, a, o, 4);
    lemma_at(is, a, o, 5);
    let c11 = lemma_cb(is, c9, c, mem, 0x0c, Cond::Eq, a + 45);
    lemma_then(is, c, c9, c11, mem, 9, 2);
    if s[x2] == 0x0c {
        return (11, c11);
    }
    lemma_at(is, a, o, 6);
    lemma_at(is, a, o, 7);
    let c13 = lemma_cb(is, c11, c, mem, 0xc2, Cond::Eq, a + 25);
    lemma_then(is, c, c11, c13, mem, 11, 2);
    if s[x2] == 0xc2 {
        return (13, c13);
    }
    lemma_at(is, a, o, 8);
    lemma_at(is, a, o, 9);
    let c15 = lemma_cb(is, c13, c, mem, 0xe2, Cond::Ne, back);
    lemma_then(is, c, c13, c15, mem, 13, 2);
    (15, c15)
}

/// The two units after an 0xE2 at `x2` are 0x80 and 0xA8 or 0xA9, inside
/// the window.
pub(crate) open spec fn e2_ok(s: Seq<u8>, x2: int) -> bool {
    x2 + 2 < s.len() && s[x2 + 1] == 0x80 && (s[x2 + 2] == 0xa8 || s[x2 + 2] == 0xa9)
}

/// [`nlu_e2`]'s run from `a`: to the three-unit move at `a + 29` where
/// [`e2_ok`] holds, else to `back`.
#[verifier::spinoff_prover]
proof fn lemma_nlu_e2_run(is: Seq<Insn>, c: Bm, mem: BMem, a: int, back: int) -> (r: (nat, Bm))
    requires
        at_code(is, a, nlu_e2(a, back)),
        c.m.pc == a,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] < c.m.x[1],
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= a,
        place(a + 29),
        place(back),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept2915(r.1, c),
        r.1.m.x[2] == c.m.x[2],
        r.1.m.pc == if e2_ok(mem.subj, c.m.x[2]) {
            a + 29
        } else {
            back
        },
{
    let x2 = c.m.x[2];
    let s = mem.subj;
    let u1 = cur_insns(a, 1, back);
    let t1 = seq![Insn::CmpImm { n: 9, imm: 0x80 }, bc(a + 5, Cond::Ne, back)];
    let u2 = cur_insns(a + 6, 2, back);
    let t2 = seq![
        Insn::CmpImm { n: 9, imm: 0xa8 },
        bc(a + 11, Cond::Eq, a + 29),
        Insn::CmpImm { n: 9, imm: 0xa9 },
        bc(a + 13, Cond::Eq, a + 29),
        b_to(a + 14, back),
    ];
    assert(nlu_e2(a, back) == u1 + t1 + u2 + t2);
    lemma_at_code_split(is, a, u1 + t1 + u2, t2);
    lemma_at_code_split(is, a, u1 + t1, u2);
    lemma_at_code_split(is, a, u1, t1);
    let (k1, c1) = lemma_cur_run(is, c, mem, a, 1, back);
    if x2 + 1 >= s.len() {
        return (k1, c1);
    }
    lemma_at(is, a + 4, t1, 0);
    lemma_at(is, a + 4, t1, 1);
    let c2 = lemma_cb(is, c1, c, mem, 0x80, Cond::Ne, back);
    lemma_then(is, c, c1, c2, mem, k1, 2);
    if s[x2 + 1] != 0x80 {
        return ((k1 + 2) as nat, c2);
    }
    let (k3, c3) = lemma_cur_run(is, c2, mem, a + 6, 2, back);
    lemma_then(is, c, c2, c3, mem, (k1 + 2) as nat, k3);
    let n3 = (k1 + 2 + k3) as nat;
    if x2 + 2 >= s.len() {
        return (n3, c3);
    }
    lemma_at(is, a + 10, t2, 0);
    lemma_at(is, a + 10, t2, 1);
    lemma_at(is, a + 10, t2, 2);
    lemma_at(is, a + 10, t2, 3);
    lemma_at(is, a + 10, t2, 4);
    let c4 = lemma_cb(is, c3, c, mem, 0xa8, Cond::Eq, a + 29);
    lemma_then(is, c, c3, c4, mem, n3, 2);
    if s[x2 + 2] == 0xa8 {
        return ((n3 + 2) as nat, c4);
    }
    let c5 = lemma_cb(is, c4, c, mem, 0xa9, Cond::Eq, a + 29);
    lemma_then(is, c, c4, c5, mem, (n3 + 2) as nat, 2);
    if s[x2 + 2] == 0xa9 {
        return ((n3 + 4) as nat, c5);
    }
    lemma_s_b(is, c5, mem, back);
    let c6 = exec_b(is, c5, mem, 1)->0;
    lemma_then(is, c, c5, c6, mem, (n3 + 4) as nat, 1);
    ((n3 + 5) as nat, c6)
}

/// [`nlu_nel`]'s run from `a`: to the two-unit move at `a + 17` where an
/// 0x85 follows inside the window, else to `back`.
#[verifier::spinoff_prover]
proof fn lemma_nlu_nel_run(is: Seq<Insn>, c: Bm, mem: BMem, a: int, back: int) -> (r: (nat, Bm))
    requires
        at_code(is, a, nlu_nel(a, back)),
        c.m.pc == a,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] < c.m.x[1],
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= a,
        place(a + 17),
        place(back),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept2915(r.1, c),
        r.1.m.x[2] == c.m.x[2],
        r.1.m.pc == if c.m.x[2] + 1 < mem.subj.len() && mem.subj[c.m.x[2] + 1] == 0x85 {
            a + 17
        } else {
            back
        },
{
    let x2 = c.m.x[2];
    let s = mem.subj;
    let u1 = cur_insns(a, 1, back);
    let t1 = seq![Insn::CmpImm { n: 9, imm: 0x85 }, bc(a + 5, Cond::Eq, a + 17), b_to(a + 6, back)];
    lemma_at_code_split(is, a, u1, t1);
    let (k1, c1) = lemma_cur_run(is, c, mem, a, 1, back);
    if x2 + 1 >= s.len() {
        return (k1, c1);
    }
    lemma_at(is, a + 4, t1, 0);
    lemma_at(is, a + 4, t1, 1);
    lemma_at(is, a + 4, t1, 2);
    let c2 = lemma_cb(is, c1, c, mem, 0x85, Cond::Eq, a + 17);
    lemma_then(is, c, c1, c2, mem, k1, 2);
    if s[x2 + 1] == 0x85 {
        return ((k1 + 2) as nat, c2);
    }
    lemma_s_b(is, c2, mem, back);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, (k1 + 2) as nat, 1);
    ((k1 + 3) as nat, c3)
}

/// [`nlu_cr`]'s run from `a`, the position at a CR: past it, then to the
/// one-unit move at `a + 13` where an LF follows inside the window, else
/// to the end at `a + 16`.
#[verifier::spinoff_prover]
proof fn lemma_nlu_cr_run(is: Seq<Insn>, c: Bm, mem: BMem, a: int) -> (r: (nat, Bm))
    requires
        at_code(is, a, nlu_cr(a)),
        c.m.pc == a,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] < c.m.x[1],
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= a,
        place(a + 16),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept2915(r.1, c),
        r.1.m.x[2] == c.m.x[2] + 1,
        r.1.m.pc == if c.m.x[2] + 1 < mem.subj.len() && mem.subj[c.m.x[2] + 1] == 0x0a {
            a + 13
        } else {
            a + 16
        },
{
    let x2 = c.m.x[2];
    let s = mem.subj;
    let h = nlu_cr(a);
    lemma_at(is, a, h, 0);
    lemma_at(is, a, h, 1);
    lemma_at(is, a, h, 2);
    lemma_s_add2(is, c, mem);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_cmp21(is, c1, mem);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_s_bc(is, c2, mem, Cond::Hs, a + 16);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    assert(kept2915(c3, c));
    if x2 + 1 >= s.len() {
        return (3, c3);
    }
    lemma_at(is, a, h, 3);
    lemma_at(is, a, h, 4);
    lemma_at(is, a, h, 5);
    lemma_at(is, a, h, 6);
    lemma_s_unit(is, c3, mem);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    assert(kept2915(c4, c));
    let c6 = lemma_cb(is, c4, c, mem, 0x0a, Cond::Eq, a + 13);
    lemma_then(is, c, c4, c6, mem, 4, 2);
    if s[x2 + 1] == 0x0a {
        return (6, c6);
    }
    lemma_s_b(is, c6, mem, a + 16);
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_then(is, c, c6, c7, mem, 6, 1);
    (7, c7)
}

/// What the template's run needs of `c` at `q`.
pub(crate) open spec fn nlu_pre(is: Seq<Insn>, c: Bm, mem: BMem, q: int, back: int) -> bool {
    &&& at_code(is, q, nlu_insns(q, back))
    &&& c.m.pc == q
    &&& regs_ok(c.m)
    &&& c.m.x[1] == mem.subj.len()
    &&& 0 <= c.m.x[2] <= c.m.x[1]
    &&& c.m.x[1] < 0x8000_0000_0000_0000
    &&& 0 <= q
    &&& place(q + nlu_len())
    &&& place(back)
}

/// The moves of `n` units at `a` to the template's end `a + 3 * n`.
proof fn lemma_nlu_adv(is: Seq<Insn>, c0: Bm, c: Bm, mem: BMem, a: int, n: int, back: int, k: nat) -> (r: (nat, Bm))
    requires
        exec_b(is, c0, mem, k) == Some(c),
        kept2915(c, c0),
        at_code(is, a, adv_insns(a, n, back)),
        1 <= n <= 3,
        c.m.pc == a,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2],
        c.m.x[2] + n <= c.m.x[1],
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= a,
        place(a + 3 * n),
        place(back),
    ensures
        exec_b(is, c0, mem, r.0) == Some(r.1),
        r.0 >= k,
        kept2915(r.1, c0),
        r.1.m.x[2] == c.m.x[2] + n,
        r.1.m.pc == a + 3 * n,
{
    let (j, d) = lemma_adv_run(is, c, mem, a, n, back);
    lemma_then(is, c0, c, d, mem, k, j);
    ((k + j) as nat, d)
}

/// The template's run from `q` ([`nlu_insns`]): to its end with the
/// position where [`nlu_at`] ends, else to `back`, writing only the
/// position, x9, x15 and the flags.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_nlu_run(is: Seq<Insn>, c: Bm, mem: BMem, q: int, back: int) -> (r: (nat, Bm))
    requires
        nlu_pre(is, c, mem, q, back),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept2915(r.1, c),
        r.1.m.pc == match nlu_at(mem.subj, c.m.x[2]) {
            Some(_) => q + nlu_len(),
            None => back,
        },
        nlu_at(mem.subj, c.m.x[2]) matches Some(e) ==> r.1.m.x[2] == e,
{
    let x2 = c.m.x[2];
    let s = mem.subj;
    lemma_nlu_split(is, q, back);
    lemma_adv3(is, q + 44, back);
    let (k1, c1) = lemma_nlu_hd_run(is, c, mem, q, back);
    if x2 >= s.len() {
        return (k1, c1);
    }
    if s[x2] == 0x0d {
        let (k2, c2) = lemma_nlu_cr_run(is, c1, mem, q + 37);
        lemma_then(is, c, c1, c2, mem, k1, k2);
        if x2 + 1 < s.len() && s[x2 + 1] == 0x0a {
            return lemma_nlu_adv(is, c, c2, mem, q + 50, 1, back, (k1 + k2) as nat);
        }
        return ((k1 + k2) as nat, c2);
    }
    if s[x2] == 0x0a || s[x2] == 0x0b || s[x2] == 0x0c {
        return lemma_nlu_adv(is, c, c1, mem, q + 50, 1, back, k1);
    }
    if s[x2] == 0xc2 {
        let (k2, c2) = lemma_nlu_nel_run(is, c1, mem, q + 30, back);
        lemma_then(is, c, c1, c2, mem, k1, k2);
        if x2 + 1 < s.len() && s[x2 + 1] == 0x85 {
            return lemma_nlu_adv(is, c, c2, mem, q + 47, 2, back, (k1 + k2) as nat);
        }
        return ((k1 + k2) as nat, c2);
    }
    if s[x2] == 0xe2 {
        let (k2, c2) = lemma_nlu_e2_run(is, c1, mem, q + 15, back);
        lemma_then(is, c, c1, c2, mem, k1, k2);
        if e2_ok(s, x2) {
            return lemma_nlu_adv(is, c, c2, mem, q + 44, 3, back, (k1 + k2) as nat);
        }
        return ((k1 + k2) as nat, c2);
    }
    (k1, c1)
}

// ---- Either convention ----

/// `NlWide`'s template at `q`: [`nlu_insns`] under
/// `PCRE2_BSR_UNICODE` (`uni`), else `btnl`'s outside Unicode.
pub(crate) open spec fn nlw_insns(q: int, back: int, uni: bool) -> Seq<Insn> {
    if uni {
        nlu_insns(q, back)
    } else {
        nl_insns(q, back, false)
    }
}

/// [`nlw_insns`]' words.
pub(crate) open spec fn nlw_len(uni: bool) -> int {
    if uni {
        nlu_len()
    } else {
        nl_len(false)
    }
}

/// [`nlw_insns`]' length.
pub(crate) proof fn lemma_nlw_len(q: int, back: int, uni: bool)
    ensures
        nlw_insns(q, back, uni).len() == nlw_len(uni),
        nlw_len(uni) <= 53,
{
    if uni {
        lemma_nlu_len(q, back);
    } else {
        super::btnl::lemma_nl_len(q, back, false);
    }
}

/// Where the template reads `\R` at `pos` to end.
pub(crate) open spec fn nlw_at(s: Seq<u8>, pos: int, uni: bool) -> Option<int> {
    if uni {
        nlu_at(s, pos)
    } else {
        nl_byte(s, false, pos)
    }
}

/// The bridge (JS3'): `NlWide`'s step ends where the template reads it
/// to.
pub(crate) proof fn lemma_nlw_bridge(p: Program<u8>, v: AttemptView<u8>, pos: int)
    ensures
        crate::vm::spec::nlw_next(p, v, pos) == nlw_at(v.s, pos, p.bsr == Bsr::Unicode),
{
    if p.bsr == Bsr::Unicode {
        lemma_nlu_bridge(v.s, pos);
    } else {
        lemma_nlu_crlf(v.s, pos);
    }
}

/// The template's run from `q` ([`nlw_insns`]), either convention.
pub(crate) proof fn lemma_nlw_run(is: Seq<Insn>, c: Bm, mem: BMem, q: int, back: int, uni: bool) -> (r: (nat, Bm))
    requires
        at_code(is, q, nlw_insns(q, back, uni)),
        c.m.pc == q,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] <= c.m.x[1],
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= q,
        place(q + nlw_len(uni)),
        place(back),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept2915(r.1, c),
        r.1.m.pc == match nlw_at(mem.subj, c.m.x[2], uni) {
            Some(_) => q + nlw_len(uni),
            None => back,
        },
        nlw_at(mem.subj, c.m.x[2], uni) matches Some(e) ==> r.1.m.x[2] == e,
{
    if uni {
        lemma_nlu_run(is, c, mem, q, back)
    } else {
        let r = super::btnl::lemma_nl_run(is, c, mem, q, back, false);
        assert(kept2915(r.1, c));
        r
    }
}

} // verus!

verus! {

// ---- JS1 and JS2: the facts ----

/// The facts of [`nlu_hd`]: the bound's compare and branch, the unit's
/// load, then the unit in w9 through the compares.
pub(crate) open spec fn hd_f() -> Seq<Facts> {
    seq![bd(), fcf(bd()), nl_lt(bd())] + super::btcert::same(12, fu(bd()))
}

/// The facts of [`cur_insns`] (`btwany::cont_f`'s first four).
pub(crate) open spec fn cur_f() -> Seq<Facts> {
    seq![bd(), bd(), f151f(), l15f()]
}

/// The facts of [`nlu_e2`].
pub(crate) open spec fn e2_f() -> Seq<Facts> {
    cur_f() + seq![cb(), bd()] + cur_f() + seq![cb(), bd(), bd(), bd(), bd()]
}

/// The facts of [`nlu_nel`].
pub(crate) open spec fn nel_f() -> Seq<Facts> {
    cur_f() + seq![cb(), bd(), bd()]
}

/// The facts of [`nlu_cr`]: past the CR ([`ut_out`]), its LF's bound and
/// load, and its compare.
pub(crate) open spec fn cr_f() -> Seq<Facts> {
    let o = ut_out(bd());
    seq![fu(bd()), o, fcf(o), nl_lt(o), fu(o), fu(o), fu(o)]
}

/// The facts of [`nlu_insns`] (`btcert::body_f`'s arm).
#[verifier::opaque]
pub(crate) open spec fn nlu_f() -> Seq<Facts> {
    hd_f() + e2_f() + nel_f() + cr_f() + (adv1_f() + adv1_f() + adv1_f())
}

/// [`nlu_f`]'s length and its first facts.
pub(crate) proof fn lemma_nlu_f()
    ensures
        nlu_f().len() == nlu_len(),
        nlu_f()[0] == bd(),
{
    reveal(nlu_f);
}

/// The facts of the template's parts, each where it is.
proof fn lemma_nlu_f_split(fs: Seq<Facts>, q: int)
    requires
        at_f(fs, q, nlu_f()),
    ensures
        at_f(fs, q, hd_f()),
        at_f(fs, q + 15, e2_f()),
        at_f(fs, q + 30, nel_f()),
        at_f(fs, q + 37, cr_f()),
        at_f(fs, q + 44, adv1_f()),
        at_f(fs, q + 47, adv1_f()),
        at_f(fs, q + 50, adv1_f()),
{
    reveal(nlu_f);
    let h = hd_f();
    let e = e2_f();
    let n = nel_f();
    let c = cr_f();
    let a = adv1_f();
    lemma_at_f_split(fs, q, h + e + n + c, a + a + a);
    lemma_at_f_split(fs, q, h + e + n, c);
    lemma_at_f_split(fs, q, h + e, n);
    lemma_at_f_split(fs, q, h, e);
    lemma_at_f_split(fs, q + 44, a + a, a);
    lemma_at_f_split(fs, q + 44, a, a);
}

/// [`nlu_hd`] at `q` is certified.
#[verifier::spinoff_prover]
proof fn lemma_nlu_hd_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        at_code(is, q, nlu_hd(q, l.back)),
        at_f(fs, q, hd_f()),
        q + 53 <= l.back,
        fs[q + 15] == bd(),
        fs[q + 30] == bd(),
        fs[q + 37] == fu(bd()),
        fs[q + 50] == bd(),
    ensures
        forall|x: int| q <= x < q + 15 ==> #[trigger] lok(is, fs, sh, x),
{
    let hd = nl_head(q, l.back, q + 37);
    let o = nlu_ones(q + 5, l.back);
    let h = hd_f();
    lemma_at_code_split(is, q, hd, o);
    assert forall|j: int| 0 <= j < 5 implies #[trigger] is[q + j] == hd[j] by {
        lemma_at(is, q, hd, j);
    }
    assert forall|j: int| 0 <= j < 10 implies #[trigger] is[q + 5 + j] == o[j] by {
        lemma_at(is, q + 5, o, j);
    }
    assert forall|j: int| 3 <= j < 15 implies #[trigger] fs[q + j] == fu(bd()) by {
        assert(fs[q + j] == h[j]);
    }
    assert(fs[q + 0] == h[0] && fs[q + 1] == h[1] && fs[q + 2] == h[2]);
    lemma_br(q + 1, l.back);
    lemma_br(q + 4, q + 37);
    lemma_br(q + 6, q + 50);
    lemma_br(q + 8, q + 50);
    lemma_br(q + 10, q + 50);
    lemma_br(q + 12, q + 30);
    lemma_br(q + 14, l.back);
    assert(is[q + 0] == hd[0] && is[q + 1] == hd[1] && is[q + 2] == hd[2] && is[q + 3] == hd[3] && is[q + 4] == hd[4]);
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 1));
    assert(lok(is, fs, sh, q + 2));
    assert(lok(is, fs, sh, q + 3));
    assert(lok(is, fs, sh, q + 4));
    assert forall|x: int| q + 5 <= x < q + 15 implies #[trigger] lok(is, fs, sh, x) by {
        assert(is[q + 5 + (x - q - 5)] == o[x - q - 5]);
        assert(fs[q + (x - q)] == fu(bd()));
        assert(fs[q + (x + 1 - q)] == fu(bd()) || x + 1 == q + 15);
    }
    assert forall|x: int| q <= x < q + 15 implies #[trigger] lok(is, fs, sh, x) by {
        if x < q + 5 {
            assert(x == q || x == q + 1 || x == q + 2 || x == q + 3 || x == q + 4);
        }
    }
}

/// [`cur_insns`] at `a` is certified, with [`bd`] at `to`.
proof fn lemma_cur_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, a: int, j: int, to: int)
    requires
        lctx(is, fs, sh, l),
        1 <= j <= 2,
        0 <= a,
        at_code(is, a, cur_insns(a, j, to)),
        at_f(fs, a, cur_f()),
        a + 4 < is.len(),
        fs[a + 4] == cb(),
        to == l.back,
    ensures
        forall|x: int| a <= x < a + 4 ==> #[trigger] lok(is, fs, sh, x),
{
    let h = cur_insns(a, j, to);
    let hf = cur_f();
    lemma_at(is, a, h, 0);
    lemma_at(is, a, h, 1);
    lemma_at(is, a, h, 2);
    lemma_at(is, a, h, 3);
    assert(fs[a + 0] == hf[0] && fs[a + 1] == hf[1] && fs[a + 2] == hf[2] && fs[a + 3] == hf[3]);
    lemma_br(a + 2, to);
    assert(lok(is, fs, sh, a));
    assert(lok(is, fs, sh, a + 1));
    assert(lok(is, fs, sh, a + 2));
    assert(lok(is, fs, sh, a + 3));
    assert forall|x: int| a <= x < a + 4 implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == a || x == a + 1 || x == a + 2 || x == a + 3);
    }
}

/// [`nlu_e2`] at `a` is certified.
#[verifier::spinoff_prover]
proof fn lemma_nlu_e2_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, a: int)
    requires
        lctx(is, fs, sh, l),
        0 <= a,
        at_code(is, a, nlu_e2(a, l.back)),
        at_f(fs, a, e2_f()),
        a + 29 < l.back,
        fs[a + 29] == bd(),
    ensures
        forall|x: int| a <= x < a + 15 ==> #[trigger] lok(is, fs, sh, x),
{
    let back = l.back;
    let u1 = cur_insns(a, 1, back);
    let t1 = seq![Insn::CmpImm { n: 9, imm: 0x80 }, bc(a + 5, Cond::Ne, back)];
    let u2 = cur_insns(a + 6, 2, back);
    let t2 = seq![
        Insn::CmpImm { n: 9, imm: 0xa8 },
        bc(a + 11, Cond::Eq, a + 29),
        Insn::CmpImm { n: 9, imm: 0xa9 },
        bc(a + 13, Cond::Eq, a + 29),
        b_to(a + 14, back),
    ];
    assert(nlu_e2(a, back) == u1 + t1 + u2 + t2);
    lemma_at_code_split(is, a, u1 + t1 + u2, t2);
    lemma_at_code_split(is, a, u1 + t1, u2);
    lemma_at_code_split(is, a, u1, t1);
    let f1 = cur_f();
    let g1 = seq![cb(), bd()];
    let g2 = seq![cb(), bd(), bd(), bd(), bd()];
    assert(e2_f() == f1 + g1 + f1 + g2);
    lemma_at_f_split(fs, a, f1 + g1 + f1, g2);
    lemma_at_f_split(fs, a, f1 + g1, f1);
    lemma_at_f_split(fs, a, f1, g1);
    assert(fs[a + 4 + 0] == g1[0]);
    assert(fs[a + 10 + 0] == g2[0]);
    lemma_cur_cert(is, fs, sh, l, a, 1, back);
    lemma_cur_cert(is, fs, sh, l, a + 6, 2, back);
    lemma_at(is, a + 4, t1, 0);
    lemma_at(is, a + 4, t1, 1);
    assert(fs[a + 4 + 1] == g1[1]);
    assert(fs[a + 6 + 0] == f1[0]);
    lemma_br(a + 5, back);
    assert(lok(is, fs, sh, a + 4));
    assert(lok(is, fs, sh, a + 5));
    lemma_at(is, a + 10, t2, 0);
    lemma_at(is, a + 10, t2, 1);
    lemma_at(is, a + 10, t2, 2);
    lemma_at(is, a + 10, t2, 3);
    lemma_at(is, a + 10, t2, 4);
    assert(fs[a + 10 + 1] == g2[1] && fs[a + 10 + 2] == g2[2] && fs[a + 10 + 3] == g2[3] && fs[a + 10 + 4] == g2[4]);
    lemma_br(a + 11, a + 29);
    lemma_br(a + 13, a + 29);
    lemma_br(a + 14, back);
    assert(lok(is, fs, sh, a + 10));
    assert(lok(is, fs, sh, a + 11));
    assert(lok(is, fs, sh, a + 12));
    assert(lok(is, fs, sh, a + 13));
    assert(lok(is, fs, sh, a + 14));
    assert forall|x: int| a <= x < a + 15 implies #[trigger] lok(is, fs, sh, x) by {
        if x < a + 4 {
        } else if x < a + 6 {
            assert(x == a + 4 || x == a + 5);
        } else if x < a + 10 {
        } else {
            assert(x == a + 10 || x == a + 11 || x == a + 12 || x == a + 13 || x == a + 14);
        }
    }
}

/// [`nlu_nel`] at `a` is certified.
#[verifier::spinoff_prover]
proof fn lemma_nlu_nel_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, a: int)
    requires
        lctx(is, fs, sh, l),
        0 <= a,
        at_code(is, a, nlu_nel(a, l.back)),
        at_f(fs, a, nel_f()),
        a + 17 < l.back,
        fs[a + 17] == bd(),
    ensures
        forall|x: int| a <= x < a + 7 ==> #[trigger] lok(is, fs, sh, x),
{
    let back = l.back;
    let u1 = cur_insns(a, 1, back);
    let t1 = seq![Insn::CmpImm { n: 9, imm: 0x85 }, bc(a + 5, Cond::Eq, a + 17), b_to(a + 6, back)];
    lemma_at_code_split(is, a, u1, t1);
    let f1 = cur_f();
    let g1 = seq![cb(), bd(), bd()];
    lemma_at_f_split(fs, a, f1, g1);
    assert(fs[a + 4 + 0] == g1[0]);
    lemma_cur_cert(is, fs, sh, l, a, 1, back);
    lemma_at(is, a + 4, t1, 0);
    lemma_at(is, a + 4, t1, 1);
    lemma_at(is, a + 4, t1, 2);
    assert(fs[a + 4 + 1] == g1[1] && fs[a + 4 + 2] == g1[2]);
    lemma_br(a + 5, a + 17);
    lemma_br(a + 6, back);
    assert(lok(is, fs, sh, a + 4));
    assert(lok(is, fs, sh, a + 5));
    assert(lok(is, fs, sh, a + 6));
    assert forall|x: int| a <= x < a + 7 implies #[trigger] lok(is, fs, sh, x) by {
        if x >= a + 4 {
            assert(x == a + 4 || x == a + 5 || x == a + 6);
        }
    }
}

/// [`nlu_cr`] at `a` is certified.
#[verifier::spinoff_prover]
proof fn lemma_nlu_cr_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, a: int)
    requires
        lctx(is, fs, sh, l),
        0 <= a,
        at_code(is, a, nlu_cr(a)),
        at_f(fs, a, cr_f()),
        a + 16 <= l.back,
        fs[a + 13] == bd(),
        sub(fs[a + 16], bd()),
    ensures
        forall|x: int| a <= x < a + 7 ==> #[trigger] lok(is, fs, sh, x),
{
    let h = nlu_cr(a);
    let hf = cr_f();
    lemma_at(is, a, h, 0);
    lemma_at(is, a, h, 1);
    lemma_at(is, a, h, 2);
    lemma_at(is, a, h, 3);
    lemma_at(is, a, h, 4);
    lemma_at(is, a, h, 5);
    lemma_at(is, a, h, 6);
    assert(fs[a + 0] == hf[0] && fs[a + 1] == hf[1] && fs[a + 2] == hf[2] && fs[a + 3] == hf[3]);
    assert(fs[a + 4] == hf[4] && fs[a + 5] == hf[5] && fs[a + 6] == hf[6]);
    lemma_br(a + 2, a + 16);
    lemma_br(a + 5, a + 13);
    lemma_br(a + 6, a + 16);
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

/// The moves of three units at `e` (each entered with [`bd`]) are
/// certified.
#[verifier::spinoff_prover]
proof fn lemma_nlu_adv_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, e: int)
    requires
        lctx(is, fs, sh, l),
        0 <= e,
        at_code(is, e, adv_insns(e, 3, l.back)),
        at_f(fs, e, adv1_f()),
        at_f(fs, e + 3, adv1_f()),
        at_f(fs, e + 6, adv1_f()),
        e + 9 <= l.back,
        sub(fs[e + 9], bd()),
    ensures
        forall|x: int| e <= x < e + 9 ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_adv3(is, e, l.back);
    lemma_adv_one(e, 3, l.back);
    lemma_adv_len(e, 1, l.back);
    lemma_at_code_split(is, e, adv_insns(e, 1, l.back), adv_insns(e + 3, 2, l.back));
    lemma_adv_one(e + 3, 2, l.back);
    lemma_adv_len(e + 3, 1, l.back);
    lemma_at_code_split(is, e + 3, adv_insns(e + 3, 1, l.back), adv_insns(e + 6, 1, l.back));
    reveal_with_fuel(super::btwide::adv_f, 2);
    assert(super::btwide::adv_f(1, bd()) =~= adv1_f());
    assert(fs[e + 3 + 0] == bd());
    assert(fs[e + 6 + 0] == bd());
    assert(sub(fs[e + 3], ut_out(bd())));
    assert(sub(fs[e + 6], ut_out(bd())));
    assert(sub(fs[e + 9], ut_out(bd())));
    super::btwide::lemma_adv_cert(is, fs, sh, l, e, 1, bd());
    super::btwide::lemma_adv_cert(is, fs, sh, l, e + 3, 1, bd());
    super::btwide::lemma_adv_cert(is, fs, sh, l, e + 6, 1, bd());
}

/// What the template's certificate takes of the code around it at `q`.
pub(crate) open spec fn nlu_cpre(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int) -> bool {
    &&& lctx(is, fs, sh, l)
    &&& 0 <= q
    &&& at_code(is, q, nlu_insns(q, l.back))
    &&& at_f(fs, q, nlu_f())
    &&& q + nlu_len() <= l.back
    &&& sub(fs[q + nlu_len()], bd())
}

/// The template at `q` is certified (JS1, JS2): every word in the
/// profile, in bounds under its facts, keeping them along each edge, and
/// no back edge.
pub(crate) proof fn lemma_nlu_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        nlu_cpre(is, fs, sh, l, q),
    ensures
        forall|x: int| q <= x < q + nlu_len() ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_nlu_split(is, q, l.back);
    lemma_nlu_f_split(fs, q);
    assert(fs[q + 15 + 0] == e2_f()[0]);
    assert(fs[q + 30 + 0] == nel_f()[0]);
    assert(fs[q + 37 + 0] == cr_f()[0]);
    assert(fs[q + 44 + 0] == adv1_f()[0]);
    assert(fs[q + 47 + 0] == adv1_f()[0]);
    assert(fs[q + 50 + 0] == adv1_f()[0]);
    lemma_nlu_hd_cert(is, fs, sh, l, q);
    lemma_nlu_e2_cert(is, fs, sh, l, q + 15);
    lemma_nlu_nel_cert(is, fs, sh, l, q + 30);
    lemma_nlu_cr_cert(is, fs, sh, l, q + 37);
    lemma_nlu_adv_cert(is, fs, sh, l, q + 44);
    assert forall|x: int| q <= x < q + nlu_len() implies #[trigger] lok(is, fs, sh, x) by {
        if x < q + 15 {
        } else if x < q + 30 {
            assert(lok(is, fs, sh, x));
        } else if x < q + 37 {
            assert(lok(is, fs, sh, x));
        } else if x < q + 44 {
            assert(lok(is, fs, sh, x));
        } else {
            assert(lok(is, fs, sh, x));
        }
    }
}

} // verus!

verus! {

// ---- JS7 ----

/// JS7 of the Unicode template: its immediates are the newline units
/// (`templates::cmp_const`), 0x80, 0x85, 0xA8, 0xA9, 0xC2 and 0xE2
/// (`templates::wide_unit`) and the cursor's offsets, no value of the
/// pattern's.
pub(crate) proof fn lemma_nlu_lowered(q: int, back: int, c: super::btenc::Ctx)
    ensures
        super::btlowered::lowered(nlu_insns(q, back), c),
{
    lemma_nlu_len(q, back);
    let hd = nl_head(q, back, q + 37);
    let o = nlu_ones(q + 5, back);
    let h = nlu_hd(q, back);
    let e = nlu_e2(q + 15, back);
    let n = nlu_nel(q + 30, back);
    let r = nlu_cr(q + 37);
    let a = adv_insns(q + 44, 3, back);
    assert(super::templates::wide_unit(0x80) && super::templates::wide_unit(0x85) && super::templates::wide_unit(0xa8)
        && super::templates::wide_unit(0xa9) && super::templates::wide_unit(0xc2) && super::templates::wide_unit(0xe2));
    assert(super::btlowered::lowered(hd, c));
    assert(super::btlowered::lowered(o, c));
    super::btlowered::lemma_cat(hd, o, c);
    assert(super::btlowered::lowered(e, c));
    assert(super::btlowered::lowered(n, c));
    assert(super::btlowered::lowered(r, c));
    super::btwide::lemma_adv_lowered(q + 44, 3, back, c);
    super::btlowered::lemma_cat(h, e, c);
    super::btlowered::lemma_cat(h + e, n, c);
    super::btlowered::lemma_cat(h + e + n, r, c);
    super::btlowered::lemma_cat(h + e + n + r, a, c);
}

// ---- The flags rule ----

/// The Unicode template at `q` keeps the flags rule (`op::aflags_ok`),
/// on to its end: each `b.cond` follows its compare, or another
/// `b.cond`, and its branches go to the backtrack routine, its own
/// compares, adds and moves, and its end.
pub(crate) proof fn lemma_nlu_flags(is: Seq<Insn>, q: int, back: int)
    requires
        is.len() <= super::btenc::MAX_WORDS,
        0 <= q,
        0 <= back,
        at_code(is, q, nlu_insns(q, back)),
        super::emit::flags::lab(is, back),
        super::emit::flags::lab(is, q + nlu_len()),
    ensures
        super::op::aflags_in(is, q, q + nlu_len()),
        super::emit::flags::lab(is, q),
{
    lemma_nlu_len(q, back);
    assert(super::btenc::MAX_WORDS < 0x4_0000);
    lemma_nlu_split(is, q, back);
    lemma_adv3(is, q + 44, back);
    lemma_nlu_flags_hd(is, q, back);
    lemma_nlu_flags_mid(is, q, back);
    lemma_nlu_flags_adv(is, q, back);
    super::emit::flags::lemma_in_cat(is, q, q + 15, q + 37);
    super::emit::flags::lemma_in_cat(is, q, q + 37, q + 53);
}

/// The words the template's branches land on: its CR's way, the 0xE2
/// and NEL tests and the moves.
proof fn lemma_nlu_lands(is: Seq<Insn>, q: int, back: int)
    requires
        0 <= q,
        q + 53 <= is.len(),
        at_code(is, q + 15, nlu_e2(q + 15, back)),
        at_code(is, q + 30, nlu_nel(q + 30, back)),
        at_code(is, q + 37, nlu_cr(q + 37)),
        at_code(is, q + 44, adv_insns(q + 44, 3, back)),
        at_code(is, q + 47, adv_insns(q + 47, 2, back)),
        at_code(is, q + 50, adv_insns(q + 50, 1, back)),
    ensures
        super::emit::flags::lab(is, q + 15),
        super::emit::flags::lab(is, q + 30),
        super::emit::flags::lab(is, q + 37),
        super::emit::flags::lab(is, q + 44),
        super::emit::flags::lab(is, q + 47),
        super::emit::flags::lab(is, q + 50),
{
    lemma_at(is, q + 15, nlu_e2(q + 15, back), 0);
    lemma_at(is, q + 30, nlu_nel(q + 30, back), 0);
    lemma_at(is, q + 37, nlu_cr(q + 37), 0);
    lemma_adv_len(q + 44, 3, back);
    lemma_adv_len(q + 47, 2, back);
    lemma_adv_len(q + 50, 1, back);
    lemma_at(is, q + 44, adv_insns(q + 44, 3, back), 0);
    lemma_at(is, q + 47, adv_insns(q + 47, 2, back), 0);
    lemma_at(is, q + 50, adv_insns(q + 50, 1, back), 0);
}

/// The flags rule over [`nlu_hd`].
#[verifier::spinoff_prover]
proof fn lemma_nlu_flags_hd(is: Seq<Insn>, q: int, back: int)
    requires
        is.len() <= super::btenc::MAX_WORDS,
        0 <= q,
        0 <= back,
        q + 53 <= is.len(),
        at_code(is, q, nlu_hd(q, back)),
        at_code(is, q + 15, nlu_e2(q + 15, back)),
        at_code(is, q + 30, nlu_nel(q + 30, back)),
        at_code(is, q + 37, nlu_cr(q + 37)),
        at_code(is, q + 44, adv_insns(q + 44, 3, back)),
        at_code(is, q + 47, adv_insns(q + 47, 2, back)),
        at_code(is, q + 50, adv_insns(q + 50, 1, back)),
        super::emit::flags::lab(is, back),
    ensures
        super::op::aflags_in(is, q, q + 15),
        super::emit::flags::lab(is, q),
{
    assert(super::btenc::MAX_WORDS < 0x4_0000);
    lemma_nlu_lands(is, q, back);
    let hd = nl_head(q, back, q + 37);
    let o = nlu_ones(q + 5, back);
    lemma_at_code_split(is, q, hd, o);
    assert forall|j: int| 0 <= j < 5 implies #[trigger] is[q + j] == hd[j] by {
        lemma_at(is, q, hd, j);
    }
    assert forall|j: int| 0 <= j < 10 implies #[trigger] is[q + 5 + j] == o[j] by {
        lemma_at(is, q + 5, o, j);
    }
    lemma_br(q + 1, back);
    lemma_br(q + 4, q + 37);
    lemma_br(q + 6, q + 50);
    lemma_br(q + 8, q + 50);
    lemma_br(q + 10, q + 50);
    lemma_br(q + 12, q + 30);
    lemma_br(q + 14, back);
    assert(is[q + 0] == hd[0]);
    assert forall|pc: int| q <= pc < q + 15 implies #[trigger] super::op::aflag_at(is, pc) by {
        if pc < q + 5 {
            assert(pc == q || pc == q + 1 || pc == q + 2 || pc == q + 3 || pc == q + 4);
            assert(is[q + 0] == hd[0] && is[q + 1] == hd[1] && is[q + 2] == hd[2] && is[q + 3] == hd[3] && is[q + 4] == hd[4]);
        } else {
            assert(is[q + 5 + (pc - q - 5)] == o[pc - q - 5]);
            if pc > q + 5 {
                assert(is[q + 5 + (pc - 1 - q - 5)] == o[pc - 1 - q - 5]);
            } else {
                assert(is[q + 4] == hd[4]);
            }
        }
    }
}

/// The flags rule over the 0xE2 and NEL tests and the CR's way.
#[verifier::spinoff_prover]
proof fn lemma_nlu_flags_mid(is: Seq<Insn>, q: int, back: int)
    requires
        is.len() <= super::btenc::MAX_WORDS,
        0 <= q,
        0 <= back,
        q + 53 <= is.len(),
        at_code(is, q + 15, nlu_e2(q + 15, back)),
        at_code(is, q + 30, nlu_nel(q + 30, back)),
        at_code(is, q + 37, nlu_cr(q + 37)),
        at_code(is, q + 44, adv_insns(q + 44, 3, back)),
        at_code(is, q + 47, adv_insns(q + 47, 2, back)),
        at_code(is, q + 50, adv_insns(q + 50, 1, back)),
        super::emit::flags::lab(is, back),
        super::emit::flags::lab(is, q + 53),
    ensures
        super::op::aflags_in(is, q + 15, q + 37),
        super::op::aflags_in(is, q + 37, q + 44),
{
    assert(super::btenc::MAX_WORDS < 0x4_0000);
    lemma_nlu_lands(is, q, back);
    let a = q + 15;
    let u1 = cur_insns(a, 1, back);
    let t1 = seq![Insn::CmpImm { n: 9, imm: 0x80 }, bc(a + 5, Cond::Ne, back)];
    let u2 = cur_insns(a + 6, 2, back);
    let t2 = seq![
        Insn::CmpImm { n: 9, imm: 0xa8 },
        bc(a + 11, Cond::Eq, a + 29),
        Insn::CmpImm { n: 9, imm: 0xa9 },
        bc(a + 13, Cond::Eq, a + 29),
        b_to(a + 14, back),
    ];
    let e = u1 + t1 + u2 + t2;
    assert(nlu_e2(a, back) == e);
    assert forall|j: int| 0 <= j < 15 implies #[trigger] is[a + j] == e[j] by {
        lemma_at(is, a, e, j);
    }
    let b = q + 30;
    let n = cur_insns(b, 1, back) + seq![Insn::CmpImm { n: 9, imm: 0x85 }, bc(b + 5, Cond::Eq, b + 17), b_to(b + 6, back)];
    assert(nlu_nel(b, back) == n);
    assert forall|j: int| 0 <= j < 7 implies #[trigger] is[b + j] == n[j] by {
        lemma_at(is, b, n, j);
    }
    let r = nlu_cr(q + 37);
    assert forall|j: int| 0 <= j < 7 implies #[trigger] is[q + 37 + j] == r[j] by {
        lemma_at(is, q + 37, r, j);
    }
    lemma_br(a + 2, back);
    lemma_br(a + 5, back);
    lemma_br(a + 8, back);
    lemma_br(a + 11, a + 29);
    lemma_br(a + 13, a + 29);
    lemma_br(a + 14, back);
    lemma_br(b + 2, back);
    lemma_br(b + 5, b + 17);
    lemma_br(b + 6, back);
    lemma_br(q + 39, q + 53);
    lemma_br(q + 42, q + 50);
    lemma_br(q + 43, q + 53);
    assert forall|pc: int| q + 15 <= pc < q + 37 implies #[trigger] super::op::aflag_at(is, pc) by {
        if pc < q + 30 {
            assert(is[a + (pc - a)] == e[pc - a]);
            if pc > a {
                assert(is[a + (pc - 1 - a)] == e[pc - 1 - a]);
            }
        } else {
            assert(is[b + (pc - b)] == n[pc - b]);
            if pc > b {
                assert(is[b + (pc - 1 - b)] == n[pc - 1 - b]);
            }
        }
    }
    assert forall|pc: int| q + 37 <= pc < q + 44 implies #[trigger] super::op::aflag_at(is, pc) by {
        assert(is[q + 37 + (pc - q - 37)] == r[pc - q - 37]);
        if pc > q + 37 {
            assert(is[q + 37 + (pc - 1 - q - 37)] == r[pc - 1 - q - 37]);
        }
    }
}

/// The flags rule over the moves.
proof fn lemma_nlu_flags_adv(is: Seq<Insn>, q: int, back: int)
    requires
        is.len() <= super::btenc::MAX_WORDS,
        0 <= q,
        0 <= back,
        q + 53 <= is.len(),
        at_code(is, q + 44, adv_insns(q + 44, 3, back)),
        super::emit::flags::lab(is, back),
    ensures
        super::op::aflags_in(is, q + 44, q + 53),
{
    assert(super::btenc::MAX_WORDS < 0x4_0000);
    if back >= 0x4_0000 {
        assert(super::emit::flags::lab(is, back));
    }
    super::btwide::lemma_adv_flags(is, q + 44, 3, back);
}

} // verus!

verus! {

// ---- The dispatch: layer 1's arms ----

/// `NlWide`'s template under the program's convention.
pub(crate) open spec fn nlw_uni(p: Program<u8>) -> bool {
    p.bsr == Bsr::Unicode
}

/// The template of the `NlWide` at `k` at `q` (`btsim::body_insns`'
/// arm).
pub(crate) closed spec fn nlw_body(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    nlw_insns(q, l.back, nlw_uni(p))
}

/// [`nlw_body`] unfolded, for `btsim::body_insns`' readers outside this
/// module.
pub(crate) proof fn lemma_nlw_body(p: Program<u8>, l: BtLay, k: int)
    ensures
        forall|q: int| #[trigger] nlw_body(p, l, k, q) == nlw_insns(q, l.back, nlw_uni(p)),
{
}

/// The facts of [`nlw_insns`].
pub(crate) open spec fn nlw_f(uni: bool) -> Seq<Facts> {
    if uni {
        nlu_f()
    } else {
        super::btnl::nl_f(false)
    }
}

/// `run_t`'s step (`vm_run_csm`'s) at an `NlWide`.
proof fn lemma_vm_nlw(p: Program<u8>, l: BtLay, v: AttemptView<u8>, mem: BMem, cfg: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is NlWide,
    ensures
        super::btnative::run_t(p, l, v, mem, cfg, st, f) == match crate::vm::spec::nlw_next(p, v, cfg.pos) {
            Some(e) => super::btnative::run_t(p, l, v, mem, moved(cfg, cfg.pc + 1, e), st, (f - 1) as nat),
            None => super::btnative::back_t(p, l, v, mem, st, (f - 1) as nat),
        },
{
    reveal_with_fuel(crate::vm::spec_csm::vm_run_csm, 1);
}

/// `reads_ascii`'s step at an `NlWide`: the reads of where it goes.
proof fn lemma_reads_nlw(p: Program<u8>, v: AttemptView<u8>, cfg: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is NlWide,
    ensures
        reads_ascii(p, v, cfg, st, f) == match crate::vm::spec::nlw_next(p, v, cfg.pos) {
            Some(e) => reads_ascii(p, v, moved(cfg, cfg.pc + 1, e), st, (f - 1) as nat),
            None => super::btutf::reads_back(p, v, st, (f - 1) as nat),
        },
{
    reveal_with_fuel(reads_ascii, 1);
}

/// An `NlWide`'s body ([`nlw_insns`]): to the next head at the position
/// past the newline where `nlw_next` finds one, else to the backtrack
/// routine, one `run_t` step either way. It reads no unit through the
/// class map, so its read set is the next term's.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_nlw(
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
        p.insts@[cfg.pc] is NlWide,
    ensures
        way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
{
    hide(body_insns);
    let k = cfg.pc;
    let q = c.m.pc;
    let x2 = c.m.x[2];
    let uni = nlw_uni(p);
    assert(inst_ok(p, l, k));
    lemma_body_nlw_eq(p, l, k, q);
    assert(falls(p, k));
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    assert(k + 1 < p.insts@.len());
    lemma_charges(p, l, k + 1);
    lemma_nlw_len(q, l.back, uni);
    assert(l.heads[k + 1] == q + nlw_len(uni));
    let (j, d) = lemma_nlw_run(is, c, mem, q, l.back, uni);
    let f1 = (f - 1) as nat;
    lemma_vm_nlw(p, l, v, mem, cfg, st, f);
    lemma_reads_nlw(p, v, cfg, st, f);
    lemma_nlw_bridge(p, v, x2);
    crate::vm::spec::lemma_nlw_moves(p, v, x2);
    lemma_core_vars(c, d, mem, p, l, v, st);
    match nlw_at(v.s, x2, uni) {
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

/// An `NlWide`'s body and its facts (`btcert::body_f`): the template's,
/// as many, from [`bd`].
pub(crate) proof fn lemma_body_nlw_eq(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is NlWide,
    ensures
        body_insns(p, l, k, q) == nlw_body(p, l, k, q),
        nlw_body(p, l, k, q) == nlw_insns(q, l.back, nlw_uni(p)),
        super::btcert::body_f(p, l, k) == nlw_f(nlw_uni(p)),
        super::btcert::body_f(p, l, k).len() == body_insns(p, l, k, q).len(),
        super::btcert::body_f(p, l, k).len() > 0 && super::btcert::body_f(p, l, k)[0] == bd(),
{
    reveal(super::btcert::body_f);
    lemma_nlw_len(q, l.back, nlw_uni(p));
    lemma_nlu_f();
    super::btnl::lemma_nl_f(false);
}

/// An `NlWide`'s body at `q` is certified.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_nlw_cert(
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
        p.insts@[k] is NlWide,
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_body_nlw_eq(p, l, k, q);
    lemma_nlw_len(q, l.back, nlw_uni(p));
    if nlw_uni(p) {
        lemma_nlu_cert(is, fs, sh, l, q);
    } else {
        super::btnl::lemma_nl_f(false);
        super::btnl::lemma_nl_cert(is, fs, sh, l, q, false);
    }
}

/// [`lemma_tmpl_len`](super::btvalidate::lemma_tmpl_len) for an
/// `NlWide`.
pub(crate) proof fn lemma_tmpl_len_nlw(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is NlWide,
    ensures
        super::btsim::tmpl(p, l, k).len() == super::btvalidate::tmpl_len(p, l, k),
{
    reveal(super::btsim::tmpl);
    let q = l.heads[k] + super::btsim::chg_len(l.chg[k]);
    lemma_body_nlw_eq(p, l, k, q);
    lemma_nlw_len(q, l.back, nlw_uni(p));
}

/// JS7 of an `NlWide`'s body (`btlowered::lemma_tmpl`'s arm).
pub(crate) proof fn lemma_nlw_body_lowered(p: Program<u8>, l: BtLay, k: int, q: int, c: super::btenc::Ctx)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is NlWide,
    ensures
        super::btlowered::lowered(nlw_body(p, l, k, q), c),
{
    if nlw_uni(p) {
        lemma_nlu_lowered(q, l.back, c);
    } else {
        super::btnl::lemma_nl_lowered(q, l.back, false, c);
    }
}

/// The flags rule of an `NlWide`'s body (`btemit::flags::lemma_body`'s
/// arm).
pub(crate) proof fn lemma_nlw_body_flags(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        super::btemit::flags::bctx(is, l),
        0 <= k < p.insts@.len(),
        p.insts@[k] is NlWide,
        0 <= q,
        at_code(is, q, nlw_body(p, l, k, q)),
        super::emit::flags::lab(is, q + nlw_body(p, l, k, q).len()),
    ensures
        super::op::aflags_in(is, q, q + nlw_body(p, l, k, q).len()),
        super::emit::flags::lab(is, q),
{
    let b = l.back;
    assert(0 <= b);
    lemma_nlw_len(q, b, nlw_uni(p));
    if nlw_uni(p) {
        lemma_nlu_flags(is, q, b);
    } else {
        super::btnl::lemma_nl_flags(is, q, b, false);
    }
}

} // verus!

verus! {

// ---- The emitter's builder, checks and lengths ----

/// Appends [`cur_insns`] at `a` to `out`.
fn cur_b(out: &mut Ops, a: usize, j: u32, to: usize)
    requires
        a + 4 < 0x4000_0000,
        1 <= j <= 2,
        to < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + cur_insns(a as int, j as int, to as int),
{
    let ghost pre = out@;
    out.push(Op::AddImm { d: 15, n: 2, imm: j });
    out.push(Op::CmpReg { n: 15, m: 1 });
    out.push(bc_x(a + 2, Cond::Hs, to));
    out.push(Op::LoadUnit { t: 9, m: 15 });
    assert(out@ =~= pre + cur_insns(a as int, j as int, to as int));
}

/// Appends [`nlu_hd`] at `q` to `out`.
fn nlu_hd_b(out: &mut Ops, q: usize, back: usize)
    requires
        q < 0x0800_1000,
        back < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + nlu_hd(q as int, back as int),
{
    let ghost start = old(out)@;
    out.push(Op::CmpPosLen);
    out.push(bc_x(q + 1, Cond::Hs, back));
    out.push(Op::LoadUnit { t: 9, m: 2 });
    out.push(Op::CmpWImm { n: 9, imm: 0x0d });
    out.push(bc_x(q + 4, Cond::Eq, q + 37));
    out.push(Op::CmpWImm { n: 9, imm: 0x0a });
    out.push(bc_x(q + 6, Cond::Eq, q + 50));
    out.push(Op::CmpWImm { n: 9, imm: 0x0b });
    out.push(bc_x(q + 8, Cond::Eq, q + 50));
    out.push(Op::CmpWImm { n: 9, imm: 0x0c });
    out.push(bc_x(q + 10, Cond::Eq, q + 50));
    out.push(Op::CmpWImm { n: 9, imm: 0xc2 });
    out.push(bc_x(q + 12, Cond::Eq, q + 30));
    out.push(Op::CmpWImm { n: 9, imm: 0xe2 });
    out.push(bc_x(q + 14, Cond::Ne, back));
    assert(out@ =~= start + nlu_hd(q as int, back as int));
}

/// Appends [`nlu_e2`] at `a` to `out`.
fn nlu_e2_b(out: &mut Ops, a: usize, back: usize)
    requires
        a < 0x0800_1000,
        back < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + nlu_e2(a as int, back as int),
{
    let ghost start = old(out)@;
    cur_b(out, a, 1, back);
    out.push(Op::CmpWImm { n: 9, imm: 0x80 });
    out.push(bc_x(a + 5, Cond::Ne, back));
    let ghost s1 = out@;
    cur_b(out, a + 6, 2, back);
    let ghost s2 = out@;
    out.push(Op::CmpWImm { n: 9, imm: 0xa8 });
    out.push(bc_x(a + 11, Cond::Eq, a + 29));
    out.push(Op::CmpWImm { n: 9, imm: 0xa9 });
    out.push(bc_x(a + 13, Cond::Eq, a + 29));
    out.push(b_to_x(a + 14, back));
    assert(s1 =~= start + cur_insns(a as int, 1, back as int) + seq![
        Insn::CmpImm { n: 9, imm: 0x80 },
        bc(a + 5, Cond::Ne, back as int),
    ]);
    assert(out@ =~= start + nlu_e2(a as int, back as int));
}

/// Appends [`nlu_nel`] at `a` to `out`.
fn nlu_nel_b(out: &mut Ops, a: usize, back: usize)
    requires
        a < 0x0800_1000,
        back < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + nlu_nel(a as int, back as int),
{
    let ghost start = old(out)@;
    cur_b(out, a, 1, back);
    out.push(Op::CmpWImm { n: 9, imm: 0x85 });
    out.push(bc_x(a + 5, Cond::Eq, a + 17));
    out.push(b_to_x(a + 6, back));
    assert(out@ =~= start + nlu_nel(a as int, back as int));
}

/// Appends [`nlu_cr`] at `a` to `out`.
fn nlu_cr_b(out: &mut Ops, a: usize)
    requires
        a < 0x0800_1000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + nlu_cr(a as int),
{
    let ghost start = old(out)@;
    out.push(Op::IncPos);
    out.push(Op::CmpPosLen);
    out.push(bc_x(a + 2, Cond::Hs, a + 16));
    out.push(Op::LoadUnit { t: 9, m: 2 });
    out.push(Op::CmpWImm { n: 9, imm: 0x0a });
    out.push(bc_x(a + 5, Cond::Eq, a + 13));
    out.push(b_to_x(a + 6, a + 16));
    assert(out@ =~= start + nlu_cr(a as int));
}

/// Appends [`nlu_insns`] at `q` to `out` (BT-R-utf).
pub(crate) fn nlu_b(out: &mut Ops, q: usize, back: usize)
    requires
        q < 0x0800_0010,
        back < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + nlu_insns(q as int, back as int),
{
    let ghost start = old(out)@;
    nlu_hd_b(out, q, back);
    nlu_e2_b(out, q + 15, back);
    nlu_nel_b(out, q + 30, back);
    nlu_cr_b(out, q + 37);
    super::btwide::adv_b(out, q + 44, 3, back);
    proof {
        reveal(nlu_insns);
    }
    assert(out@ =~= start + nlu_insns(q as int, back as int));
}

/// Appends the body of the `NlWide` at `k` at `q` to `out`
/// (`btvalidate::tmpl_b`'s arm), stated as `body_insns`.
pub(crate) fn nlw_body_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is NlWide,
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + super::btsim::body_insns(*p, l.lay(), k as int, q as int),
{
    let _ = k;  // named by the contract only
    proof {
        lemma_body_nlw_eq(*p, l.lay(), k as int, q as int);
    }
    if matches!(p.bsr, Bsr::Unicode) {
        nlu_b(out, q, l.back);
    } else {
        super::btnl::nl_b(out, q, l.back, false);
    }
}

/// What layer 1 asks of an `NlWide` at `k`: no site (it reads no class
/// and has no bail exit, so neither the bail class nor the mode matters).
pub(crate) open spec fn nlw_ok(l: BtLay, k: int) -> bool {
    l.site[k] == -1
}

/// [`inst_ok`] of the `NlWide` at `k`: [`nlw_ok`], computed.
pub(crate) fn nlw_inst_ok_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is NlWide,
    ensures
        r == inst_ok(*p, l.lay(), k as int),
{
    proof {
        reveal(inst_ok);
    }
    let ghost lay = l.lay();
    let site = l.site[k];
    assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
    matches!(p.insts[k], Inst::NlWide) && site == u32::MAX
}

/// [`tmpl_len`](super::btvalidate::tmpl_len) of the `NlWide` at `k`: its
/// charge, then its words ([`nlw_len`]).
pub(crate) fn nlw_tmpl_len_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is NlWide,
    ensures
        r as int == super::btvalidate::tmpl_len(*p, l.lay(), k as int),
        r <= 0x10000,
{
    let ghost lay = l.lay();
    assert(lay.chg[k as int] == l.chg@[k as int] as int);
    let c: usize = if l.chg[k] > 0 {
        2
    } else {
        0
    };
    let w: usize = if matches!(p.bsr, Bsr::Unicode) {
        53
    } else {
        15
    };
    c + w
}

/// A route, not a proof (BT-R-utf, #1784): a UTF program with a `\R`
/// tries its wide view's copy in `vm::bt::make`, whose lone `\R`s are
/// `NlWide`s (`btwide::wview_parts`); the view's own checks decide
/// whether it gets code.
pub(crate) fn nl_view_x(p: &Program<u8>) -> bool {
    p.utf && crate::vm::spec_nl::has_nl_x(p)
}

} // verus!
