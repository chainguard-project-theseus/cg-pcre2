//! BT-wide (#1825): native backtracking code for `Inst::LiteralAlt`, the
//! item the native code's view of a UTF program puts where a wide caseless
//! item was (verus/theorems/JIT-UTF-wide.md).
//!
//! - The template ([`lalt_insns`]): for each member's encoding in turn,
//!   the units compared with immediates through the cursor x15 (`x15 =
//!   x2 + j`, bounded by the window, loaded, compared), to the next member
//!   at the first that differs or is past the window; where all are
//!   there, the position moves on over them, one unit at a time, and on
//!   to the template's end. Past the last member, the backtrack routine.
//!   No class map, no bail; no new form, operand or checker fact.
//! - JS3' ([`lemma_lalt_run`]): the template ends where
//!   `spec_lalt::lalt_from` says, else at the backtrack routine, writing
//!   only the position, x9, x15 and the flags.
//! - The members' units are at or above 0x80 ([`lalt_units_ok`]): JS7
//!   admits them as `templates::wide_unit` immediates.

use vstd::prelude::*;

use super::btvalidate::{BtLayout, b_to_x, bc_x};
use super::check::Cond;
use super::op::{Op, Ops};
use crate::vm::prog::{CalloutPoint, Class, GroupName, Inst, Program};
use crate::vm::verify::copy_vec;

#[cfg(verus_keep_ghost)]
use super::btcert::{at_f, bd, cb, fcf, lctx, lemma_at_f_split, lemma_br, lok, ut_out};
#[cfg(verus_keep_ghost)]
use super::btcheck::{Facts, Shape, sub};
#[cfg(verus_keep_ghost)]
use super::btnative::{
    Nx, Way, at_back, at_body, at_head, lemma_body_code, lemma_charges, lemma_core_vars,
    lemma_moved_vars, way_ok, way_reads,
};
#[cfg(verus_keep_ghost)]
use super::btref::{lemma_s_addimm, lemma_s_ldrb};
#[cfg(verus_keep_ghost)]
use super::btrun::{
    lemma_at, lemma_s_add2, lemma_s_b, lemma_s_bc, lemma_s_cmp9, lemma_s_cmp21, lemma_s_cmpreg,
    lemma_then, place, regs_ok,
};
#[cfg(verus_keep_ghost)]
use super::btsim::{BMem, Bm, BtLay, b_to, bc, body_insns, bt_code, exec_b, falls, inst_ok};
#[cfg(verus_keep_ghost)]
use super::btutf::reads_ascii;
#[cfg(verus_keep_ghost)]
use super::check::{Insn, m64};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
#[cfg(verus_keep_ghost)]
use crate::compile::subset::same_class;
#[cfg(verus_keep_ghost)]
use crate::vm::spec::literal_spec;
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{AttemptView, ChoiceC, Config, moved};
#[cfg(verus_keep_ghost)]
use crate::vm::spec_lalt::{encodes, lalt_from};
#[cfg(verus_keep_ghost)]
use crate::vm::spec_propw::{propc_of, propc_ok};
#[cfg(verus_keep_ghost)]
use crate::vm::spec_wview::{
    lemma_wfirst, lemma_wview_at, members, same_callout, wcopy, wcount, wfirst, wide_item,
    wide_members, wtab, wview, wview_core, wview_inst, wview_premises,
};
#[cfg(verus_keep_ghost)]
use vstd::utf8::{encode_scalar, is_scalar};

verus! {

// ---- The template ----

/// The compares at `a` of a member's units `b[j..]`, six words each: the
/// cursor at unit `j`, to `next` past the window's end, the unit, to
/// `next` where it is not `b[j]`.
pub(crate) open spec fn chk_insns(a: int, b: Seq<u8>, j: int, next: int) -> Seq<Insn>
    decreases b.len() - j,
{
    if j < 0 || j >= b.len() {
        seq![]
    } else {
        seq![
            Insn::AddImm { d: 15, n: 2, imm: j as u32 },
            Insn::CmpReg { n: 15, m: 1 },
            bc(a + 2, Cond::Hs, next),
            Insn::LdrbSubject { t: 9, m: 15 },
            Insn::CmpImm { n: 9, imm: b[j] as u32 },
            bc(a + 5, Cond::Ne, next),
        ] + chk_insns(a + 6, b, j + 1, next)
    }
}

/// The position's moves at `a`, `n` units, three words each: bounded
/// (to `back` past the window's end, which a run after the compares
/// never takes) and on one.
pub(crate) open spec fn adv_insns(a: int, n: int, back: int) -> Seq<Insn>
    decreases n,
{
    if n <= 0 {
        seq![]
    } else {
        seq![Insn::CmpX2X1, bc(a + 1, Cond::Hs, back), Insn::AddX2] + adv_insns(a + 3, n - 1, back)
    }
}

/// A member's words: `9n + 1` for `n` units.
pub(crate) open spec fn mem_len(b: Seq<u8>) -> int {
    9 * (b.len() as int) + 1
}

/// The member `b` at `a`: its compares (to the next member at
/// `a + mem_len(b)`), its moves, and `b fin`.
pub(crate) open spec fn member_insns(a: int, b: Seq<u8>, back: int, fin: int) -> Seq<Insn> {
    let n = b.len() as int;
    chk_insns(a, b, 0, a + 9 * n + 1) + adv_insns(a + 6 * n, n, back) + seq![b_to(a + 9 * n, fin)]
}

/// The members `lits[j..end]` at `a`, then `b back`.
pub(crate) open spec fn alts_insns(a: int, lits: Seq<Vec<u8>>, j: int, end: int, back: int, fin: int) -> Seq<Insn>
    decreases end - j,
{
    if j < 0 || j >= end || j >= lits.len() {
        seq![b_to(a, back)]
    } else {
        let m = member_insns(a, lits[j]@, back, fin);
        m + alts_insns(a + m.len(), lits, j + 1, end, back, fin)
    }
}

/// The words of the members `lits[j..end]` and the last `b`.
pub(crate) open spec fn alts_len(lits: Seq<Vec<u8>>, j: int, end: int) -> int
    decreases end - j,
{
    if j < 0 || j >= end || j >= lits.len() {
        1
    } else {
        mem_len(lits[j]@) + alts_len(lits, j + 1, end)
    }
}

/// The template's words.
pub(crate) open spec fn lalt_len(lits: Seq<Vec<u8>>, first: u32, count: u32) -> int {
    alts_len(lits, first as int, first as int + count as int)
}

/// The template of `LiteralAlt { first, count }` at `q` over the
/// literals `lits` (BT-wide), `back` the backtrack routine.
#[verifier::opaque]
pub(crate) open spec fn lalt_insns(q: int, lits: Seq<Vec<u8>>, first: u32, count: u32, back: int) -> Seq<Insn> {
    alts_insns(q, lits, first as int, first as int + count as int, back, q + lalt_len(lits, first, count))
}

/// What the layer asks of the literals `first..first + count`: one to
/// four, each one to four units, every unit at or above 0x80.
pub(crate) open spec fn lalt_units_ok(lits: Seq<Vec<u8>>, first: u32, count: u32) -> bool {
    &&& 1 <= count <= 4
    &&& first as int + count as int <= lits.len()
    &&& forall|j: int|
        first <= j < first + count ==> 1 <= (#[trigger] lits[j])@.len() <= 4 && forall|i: int|
            0 <= i < lits[j]@.len() ==> 0x80 <= #[trigger] lits[j]@[i]
}

/// [`chk_insns`]' length.
pub(crate) proof fn lemma_chk_len(a: int, b: Seq<u8>, j: int, next: int)
    requires
        0 <= j <= b.len(),
    ensures
        chk_insns(a, b, j, next).len() == 6 * (b.len() - j),
    decreases b.len() - j,
{
    if j < b.len() {
        lemma_chk_len(a + 6, b, j + 1, next);
    }
}

/// [`adv_insns`]' length.
pub(crate) proof fn lemma_adv_len(a: int, n: int, back: int)
    requires
        0 <= n,
    ensures
        adv_insns(a, n, back).len() == 3 * n,
    decreases n,
{
    if n > 0 {
        lemma_adv_len(a + 3, n - 1, back);
    }
}

/// One step of [`alts_insns`]: member `j`, then the members after it.
/// Its own query, so [`lalt_b`]'s loop body does not unfold
/// [`alts_insns`] beside the builders' postconditions.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_alts_step(
    start: Seq<Insn>,
    all: Seq<Insn>,
    pre: Seq<Insn>,
    post: Seq<Insn>,
    a: int,
    lits: Seq<Vec<u8>>,
    j: int,
    end: int,
    back: int,
    fin: int,
)
    requires
        0 <= j < end,
        end <= lits.len(),
        start + all == pre + alts_insns(a, lits, j, end, back, fin),
        post == pre + member_insns(a, lits[j]@, back, fin),
    ensures
        start + all == post + alts_insns(a + mem_len(lits[j]@), lits, j + 1, end, back, fin),
{
    let b = lits[j]@;
    let m = member_insns(a, b, back, fin);
    lemma_member_len(a, b, back, fin);
    assert(alts_insns(a, lits, j, end, back, fin) == m + alts_insns(a + mem_len(b), lits, j + 1, end, back, fin));
    assert(pre + (m + alts_insns(a + mem_len(b), lits, j + 1, end, back, fin)) =~= post + alts_insns(
        a + mem_len(b),
        lits,
        j + 1,
        end,
        back,
        fin,
    ));
}

/// [`member_insns`]' length.
pub(crate) proof fn lemma_member_len(a: int, b: Seq<u8>, back: int, fin: int)
    ensures
        member_insns(a, b, back, fin).len() == mem_len(b),
{
    lemma_chk_len(a, b, 0, a + 9 * b.len() + 1);
    lemma_adv_len(a + 6 * b.len(), b.len() as int, back);
}

/// [`alts_insns`]' length.
pub(crate) proof fn lemma_alts_len(a: int, lits: Seq<Vec<u8>>, j: int, end: int, back: int, fin: int)
    ensures
        alts_insns(a, lits, j, end, back, fin).len() == alts_len(lits, j, end),
        alts_len(lits, j, end) >= 1,
    decreases end - j,
{
    if !(j < 0 || j >= end || j >= lits.len()) {
        lemma_member_len(a, lits[j]@, back, fin);
        lemma_alts_len(a + mem_len(lits[j]@), lits, j + 1, end, back, fin);
    }
}

/// [`alts_len`] is at most `37` a member and one.
pub(crate) proof fn lemma_alts_bound(lits: Seq<Vec<u8>>, j: int, end: int)
    requires
        0 <= j <= end <= lits.len(),
        forall|i: int| j <= i < end ==> (#[trigger] lits[i])@.len() <= 4,
    ensures
        alts_len(lits, j, end) <= 37 * (end - j) + 1,
    decreases end - j,
{
    if j < end {
        lemma_alts_bound(lits, j + 1, end);
    }
}

/// [`lalt_insns`]' length.
pub(crate) proof fn lemma_lalt_len(q: int, lits: Seq<Vec<u8>>, first: u32, count: u32, back: int)
    ensures
        lalt_insns(q, lits, first, count, back).len() == lalt_len(lits, first, count),
        lalt_len(lits, first, count) >= 1,
        lalt_units_ok(lits, first, count) ==> lalt_len(lits, first, count) <= 149,
{
    reveal(lalt_insns);
    lemma_alts_len(q, lits, first as int, first as int + count as int, back, q + lalt_len(lits, first, count));
    if lalt_units_ok(lits, first, count) {
        lemma_alts_bound(lits, first as int, first as int + count as int);
    }
}

// ---- JS3': the template's run ----

/// `d` is `c` but for the position, x9, x15 and the flags: what the
/// template writes.
pub(crate) open spec fn kept2915(d: Bm, c: Bm) -> bool {
    &&& regs_ok(d.m)
    &&& forall|r: int| 0 <= r < 32 && r != 2 && r != 9 && r != 15 ==> #[trigger] d.m.x[r] == c.m.x[r]
    &&& d.blk == c.blk
    &&& d.fr == c.fr
}

/// The member's units `b[j..]` are at `pos + j..` of `s`.
pub(crate) open spec fn there_from(s: Seq<u8>, pos: int, b: Seq<u8>, j: int) -> bool {
    &&& pos + b.len() <= s.len()
    &&& forall|i: int| j <= i < b.len() ==> s[pos + i] == #[trigger] b[i]
}

/// A literal is there where its units are, from 0.
proof fn lemma_there_literal(s: Seq<u8>, pos: int, b: Seq<u8>)
    requires
        0 <= pos,
    ensures
        there_from(s, pos, b, 0) == literal_spec(s, pos, b),
{
    reveal(literal_spec);
    if there_from(s, pos, b, 0) {
        assert(s.subrange(pos, pos + b.len()) =~= b);
    }
    if literal_spec(s, pos, b) {
        assert forall|i: int| 0 <= i < b.len() implies s[pos + i] == #[trigger] b[i] by {
            assert(s.subrange(pos, pos + b.len())[i] == s[pos + i]);
        }
    }
}

/// The compares from unit `j` ([`chk_insns`]): on past them where the
/// units `b[j..]` are there, else to `next`; the position kept.
proof fn lemma_chk_run(is: Seq<Insn>, c: Bm, mem: BMem, a: int, b: Seq<u8>, j: int, next: int) -> (r: (nat, Bm))
    requires
        at_code(is, a, chk_insns(a, b, j, next)),
        0 <= j <= b.len() <= 4,
        1 <= b.len(),
        0 < j ==> c.m.x[2] + j <= c.m.x[1],
        c.m.pc == a,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] <= c.m.x[1],
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= a,
        place(a + 6 * (b.len() - j)),
        place(next),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept2915(r.1, c),
        r.1.m.x[2] == c.m.x[2],
        r.1.m.pc == if there_from(mem.subj, c.m.x[2], b, j) {
            a + 6 * (b.len() - j)
        } else {
            next
        },
    decreases b.len() - j,
{
    let x2 = c.m.x[2];
    let s = mem.subj;
    if j >= b.len() {
        assert(exec_b(is, c, mem, 0) == Some(c)) by {
            reveal_with_fuel(exec_b, 1);
        }
        return (0, c);
    }
    let t = chk_insns(a, b, j, next);
    let h = seq![
        Insn::AddImm { d: 15, n: 2, imm: j as u32 },
        Insn::CmpReg { n: 15, m: 1 },
        bc(a + 2, Cond::Hs, next),
        Insn::LdrbSubject { t: 9, m: 15 },
        Insn::CmpImm { n: 9, imm: b[j] as u32 },
        bc(a + 5, Cond::Ne, next),
    ];
    assert(t == h + chk_insns(a + 6, b, j + 1, next));
    lemma_at_code_split(is, a, h, chk_insns(a + 6, b, j + 1, next));
    lemma_chk_len(a + 6, b, j + 1, next);
    lemma_at(is, a, h, 0);
    lemma_at(is, a, h, 1);
    lemma_at(is, a, h, 2);
    lemma_s_addimm(is, c, mem, 15, 2, j as u32);
    let c1 = exec_b(is, c, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod((x2 + j) as nat, m64() as nat);
    assert(c1.m.x[15] == x2 + j);
    lemma_s_cmpreg(is, c1, mem, 15, 1);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_s_bc(is, c2, mem, Cond::Hs, next);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    assert(kept2915(c3, c));
    if x2 + j >= s.len() {
        return (3, c3);
    }
    lemma_at(is, a, h, 3);
    lemma_at(is, a, h, 4);
    lemma_at(is, a, h, 5);
    lemma_s_ldrb(is, c3, mem, 9, 15);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    assert(c4.m.x[9] == s[x2 + j]);
    lemma_s_cmp9(is, c4, mem, b[j] as u32);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c4, c5, mem, 4, 1);
    lemma_s_bc(is, c5, mem, Cond::Ne, next);
    let c6 = exec_b(is, c5, mem, 1)->0;
    lemma_then(is, c, c5, c6, mem, 5, 1);
    assert(kept2915(c6, c));
    if s[x2 + j] != b[j] {
        return (6, c6);
    }
    assert(c6.m.pc == a + 6);
    let (k, d) = lemma_chk_run(is, c6, mem, a + 6, b, j + 1, next);
    lemma_then(is, c, c6, d, mem, 6, k);
    assert(there_from(s, x2, b, j) == there_from(s, x2, b, j + 1));
    ((6 + k) as nat, d)
}

/// The moves at `a` ([`adv_insns`]) inside the window: on past them, `n`
/// units on.
pub(crate) proof fn lemma_adv_run(is: Seq<Insn>, c: Bm, mem: BMem, a: int, n: int, back: int) -> (r: (nat, Bm))
    requires
        at_code(is, a, adv_insns(a, n, back)),
        0 <= n,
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
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept2915(r.1, c),
        r.1.m.x[2] == c.m.x[2] + n,
        r.1.m.x[15] == c.m.x[15],
        r.1.m.pc == a + 3 * n,
    decreases n,
{
    if n <= 0 {
        assert(exec_b(is, c, mem, 0) == Some(c)) by {
            reveal_with_fuel(exec_b, 1);
        }
        return (0, c);
    }
    let h = seq![Insn::CmpX2X1, bc(a + 1, Cond::Hs, back), Insn::AddX2];
    assert(adv_insns(a, n, back) == h + adv_insns(a + 3, n - 1, back));
    lemma_at_code_split(is, a, h, adv_insns(a + 3, n - 1, back));
    lemma_adv_len(a + 3, n - 1, back);
    lemma_at(is, a, h, 0);
    lemma_at(is, a, h, 1);
    lemma_at(is, a, h, 2);
    lemma_s_cmp21(is, c, mem);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_bc(is, c1, mem, Cond::Hs, back);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_s_add2(is, c2, mem);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    let (k, d) = lemma_adv_run(is, c3, mem, a + 3, n - 1, back);
    lemma_then(is, c, c3, d, mem, 3, k);
    ((3 + k) as nat, d)
}

/// A member's run at `a` ([`member_insns`]): to `fin` with the position
/// past it where it is there, else to the next member at
/// `a + mem_len(b)` with the position kept.
proof fn lemma_member_run(is: Seq<Insn>, c: Bm, mem: BMem, a: int, b: Seq<u8>, back: int, fin: int) -> (r: (nat, Bm))
    requires
        at_code(is, a, member_insns(a, b, back, fin)),
        1 <= b.len() <= 4,
        c.m.pc == a,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] <= c.m.x[1],
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= a,
        place(a + mem_len(b)),
        place(back),
        place(fin),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept2915(r.1, c),
        literal_spec(mem.subj, c.m.x[2], b) ==> r.1.m.pc == fin && r.1.m.x[2] == c.m.x[2] + b.len(),
        !literal_spec(mem.subj, c.m.x[2], b) ==> r.1.m.pc == a + mem_len(b) && r.1.m.x[2] == c.m.x[2],
{
    let n = b.len() as int;
    let next = a + 9 * n + 1;
    let ck = chk_insns(a, b, 0, next);
    let ad = adv_insns(a + 6 * n, n, back);
    let tl = seq![b_to(a + 9 * n, fin)];
    lemma_chk_len(a, b, 0, next);
    lemma_adv_len(a + 6 * n, n, back);
    lemma_at_code_split(is, a, ck, ad + tl);
    lemma_at_code_split(is, a + 6 * n, ad, tl);
    lemma_there_literal(mem.subj, c.m.x[2], b);
    let (k1, c1) = lemma_chk_run(is, c, mem, a, b, 0, next);
    if !there_from(mem.subj, c.m.x[2], b, 0) {
        return (k1, c1);
    }
    let (k2, c2) = lemma_adv_run(is, c1, mem, a + 6 * n, n, back);
    lemma_then(is, c, c1, c2, mem, k1, k2);
    lemma_at(is, a + 6 * n + 3 * n, tl, 0);
    lemma_s_b(is, c2, mem, fin);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, k1 + k2, 1);
    ((k1 + k2 + 1) as nat, c3)
}

/// The members' run from `j` at `a` ([`alts_insns`]): to `fin` with the
/// position where [`lalt_from`] ends, else to `back`.
proof fn lemma_alts_run(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    a: int,
    lits: Seq<Vec<u8>>,
    j: int,
    end: int,
    back: int,
    fin: int,
) -> (r: (nat, Bm))
    requires
        at_code(is, a, alts_insns(a, lits, j, end, back, fin)),
        0 <= j <= end <= lits.len(),
        forall|i: int| j <= i < end ==> 1 <= (#[trigger] lits[i])@.len() <= 4,
        c.m.pc == a,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] <= c.m.x[1],
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= a,
        place(a + alts_len(lits, j, end)),
        place(back),
        place(fin),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept2915(r.1, c),
        r.1.m.pc == match lalt_from(lits, mem.subj, c.m.x[2], j, end) {
            Some(_) => fin,
            None => back,
        },
        lalt_from(lits, mem.subj, c.m.x[2], j, end) matches Some(e) ==> r.1.m.x[2] == e,
    decreases end - j,
{
    if j >= end {
        lemma_at(is, a, seq![b_to(a, back)], 0);
        lemma_s_b(is, c, mem, back);
        return (1, exec_b(is, c, mem, 1)->0);
    }
    let b = lits[j]@;
    let m = member_insns(a, b, back, fin);
    lemma_member_len(a, b, back, fin);
    lemma_alts_len(a + mem_len(b), lits, j + 1, end, back, fin);
    lemma_at_code_split(is, a, m, alts_insns(a + mem_len(b), lits, j + 1, end, back, fin));
    let (k1, c1) = lemma_member_run(is, c, mem, a, b, back, fin);
    if literal_spec(mem.subj, c.m.x[2], b) {
        assert(k1 >= 1) by {
            if k1 == 0 {
                reveal_with_fuel(exec_b, 1);
            }
        }
        return (k1, c1);
    }
    let (k2, c2) = lemma_alts_run(is, c1, mem, a + mem_len(b), lits, j + 1, end, back, fin);
    lemma_then(is, c, c1, c2, mem, k1, k2);
    ((k1 + k2) as nat, c2)
}

/// What the template's run needs of `c` at `q`.
pub(crate) open spec fn lalt_pre(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    q: int,
    lits: Seq<Vec<u8>>,
    first: u32,
    count: u32,
    back: int,
) -> bool {
    &&& at_code(is, q, lalt_insns(q, lits, first, count, back))
    &&& lalt_units_ok(lits, first, count)
    &&& c.m.pc == q
    &&& regs_ok(c.m)
    &&& c.m.x[1] == mem.subj.len()
    &&& 0 <= c.m.x[2] <= c.m.x[1]
    &&& c.m.x[1] < 0x8000_0000_0000_0000
    &&& 0 <= q
    &&& place(q + lalt_len(lits, first, count))
    &&& place(back)
}

/// The template's run from `q` ([`lalt_insns`]): to its end with the
/// position where `LiteralAlt`'s step ends (`spec_lalt::lalt_spec`),
/// else to `back`, writing only the position, x9, x15 and the flags.
pub(crate) proof fn lemma_lalt_run(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    q: int,
    lits: Seq<Vec<u8>>,
    first: u32,
    count: u32,
    back: int,
) -> (r: (nat, Bm))
    requires
        lalt_pre(is, c, mem, q, lits, first, count, back),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept2915(r.1, c),
        r.1.m.pc == match crate::vm::spec_lalt::lalt_spec(lits, mem.subj, c.m.x[2], first, count) {
            Some(_) => q + lalt_len(lits, first, count),
            None => back,
        },
        crate::vm::spec_lalt::lalt_spec(lits, mem.subj, c.m.x[2], first, count) matches Some(e) ==> r.1.m.x[2] == e,
{
    reveal(lalt_insns);
    reveal(crate::vm::spec_lalt::lalt_spec);
    let end = first as int + count as int;
    lemma_lalt_run_pre(lits, first, count);
    lemma_alts_run(is, c, mem, q, lits, first as int, end, back, q + lalt_len(lits, first, count))
}

/// [`lalt_units_ok`]'s lengths, for [`lemma_alts_run`].
proof fn lemma_lalt_run_pre(lits: Seq<Vec<u8>>, first: u32, count: u32)
    requires
        lalt_units_ok(lits, first, count),
    ensures
        forall|i: int| first <= i < first + count ==> 1 <= (#[trigger] lits[i])@.len() <= 4,
{
}

} // verus!

verus! {

// ---- JS1 and JS2: the facts ----

/// [`bd`] with the flags of `cmp x15, x1`.
pub(crate) open spec fn f151f() -> Facts {
    Facts { f151: true, ..bd() }
}

/// [`bd`] with the cursor before the window's end.
pub(crate) open spec fn l15f() -> Facts {
    Facts { l15: true, ..bd() }
}

/// `s` with the position before the window's end.
pub(crate) open spec fn ltf(s: Facts) -> Facts {
    Facts { lt: true, ..s }
}

/// The facts of [`chk_insns`] from unit `j`.
pub(crate) open spec fn chk_f(b: Seq<u8>, j: int) -> Seq<Facts>
    decreases b.len() - j,
{
    if j < 0 || j >= b.len() {
        seq![]
    } else {
        seq![bd(), bd(), f151f(), l15f(), cb(), bd()] + chk_f(b, j + 1)
    }
}

/// The facts of [`adv_insns`] of `n` units, from `s`.
pub(crate) open spec fn adv_f(n: int, s: Facts) -> Seq<Facts>
    decreases n,
{
    if n <= 0 {
        seq![]
    } else {
        seq![s, fcf(s), ltf(s)] + adv_f(n - 1, ut_out(bd()))
    }
}

/// The facts of [`member_insns`].
pub(crate) open spec fn member_f(b: Seq<u8>) -> Seq<Facts> {
    chk_f(b, 0) + adv_f(b.len() as int, bd()) + seq![if b.len() == 0 { bd() } else { ut_out(bd()) }]
}

/// The facts of [`alts_insns`].
pub(crate) open spec fn alts_f(lits: Seq<Vec<u8>>, j: int, end: int) -> Seq<Facts>
    decreases end - j,
{
    if j < 0 || j >= end || j >= lits.len() {
        seq![bd()]
    } else {
        member_f(lits[j]@) + alts_f(lits, j + 1, end)
    }
}

/// The facts of [`lalt_insns`] (`btcert::body_f`'s arm).
#[verifier::opaque]
pub(crate) open spec fn lalt_f(lits: Seq<Vec<u8>>, first: u32, count: u32) -> Seq<Facts> {
    alts_f(lits, first as int, first as int + count as int)
}

/// [`chk_f`]'s length.
proof fn lemma_chk_f_len(b: Seq<u8>, j: int)
    requires
        0 <= j <= b.len(),
    ensures
        chk_f(b, j).len() == 6 * (b.len() - j),
    decreases b.len() - j,
{
    if j < b.len() {
        lemma_chk_f_len(b, j + 1);
    }
}

/// [`adv_f`]'s length.
proof fn lemma_adv_f_len(n: int, s: Facts)
    requires
        0 <= n,
    ensures
        adv_f(n, s).len() == 3 * n,
    decreases n,
{
    if n > 0 {
        lemma_adv_f_len(n - 1, ut_out(bd()));
    }
}

/// [`alts_f`]'s length, and its first facts.
proof fn lemma_alts_f_len(lits: Seq<Vec<u8>>, j: int, end: int)
    requires
        true,
    ensures
        alts_f(lits, j, end).len() == alts_len(lits, j, end),
        alts_f(lits, j, end)[0] == bd(),
    decreases end - j,
{
    if !(j < 0 || j >= end || j >= lits.len()) {
        let b = lits[j]@;
        lemma_chk_f_len(b, 0);
        lemma_adv_f_len(b.len() as int, bd());
        lemma_alts_f_len(lits, j + 1, end);
        if b.len() > 0 {
            assert(chk_f(b, 0)[0] == bd());
        }
        assert(member_f(b)[0] == bd());
    }
}

/// [`lalt_f`]'s length and its first facts.
pub(crate) proof fn lemma_lalt_f(lits: Seq<Vec<u8>>, first: u32, count: u32)
    requires
        lalt_units_ok(lits, first, count),
    ensures
        lalt_f(lits, first, count).len() == lalt_len(lits, first, count),
        lalt_f(lits, first, count)[0] == bd(),
{
    reveal(lalt_f);
    lemma_lalt_run_pre(lits, first, count);
    lemma_alts_f_len(lits, first as int, first as int + count as int);
}

/// The compares from unit `j` are certified.
proof fn lemma_chk_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, a: int, b: Seq<u8>, j: int, next: int)
    requires
        lctx(is, fs, sh, l),
        0 <= j <= b.len() <= 4,
        0 <= a,
        at_code(is, a, chk_insns(a, b, j, next)),
        at_f(fs, a, chk_f(b, j)),
        a + 6 * (b.len() - j) < next < is.len(),
        sub(fs[next], bd()),
        a + 6 * (b.len() - j) < is.len(),
        sub(fs[a + 6 * (b.len() - j)], bd()),
    ensures
        forall|x: int| a <= x < a + 6 * (b.len() - j) ==> #[trigger] lok(is, fs, sh, x),
    decreases b.len() - j,
{
    if j >= b.len() {
        return;
    }
    let h = seq![
        Insn::AddImm { d: 15, n: 2, imm: j as u32 },
        Insn::CmpReg { n: 15, m: 1 },
        bc(a + 2, Cond::Hs, next),
        Insn::LdrbSubject { t: 9, m: 15 },
        Insn::CmpImm { n: 9, imm: b[j] as u32 },
        bc(a + 5, Cond::Ne, next),
    ];
    let hf = seq![bd(), bd(), f151f(), l15f(), cb(), bd()];
    assert(chk_insns(a, b, j, next) == h + chk_insns(a + 6, b, j + 1, next));
    assert(chk_f(b, j) == hf + chk_f(b, j + 1));
    lemma_at_code_split(is, a, h, chk_insns(a + 6, b, j + 1, next));
    lemma_at_f_split(fs, a, hf, chk_f(b, j + 1));
    lemma_chk_len(a + 6, b, j + 1, next);
    lemma_chk_f_len(b, j + 1);
    lemma_chk_cert(is, fs, sh, l, a + 6, b, j + 1, next);
    lemma_at(is, a, h, 0);
    lemma_at(is, a, h, 1);
    lemma_at(is, a, h, 2);
    lemma_at(is, a, h, 3);
    lemma_at(is, a, h, 4);
    lemma_at(is, a, h, 5);
    assert(fs[a + 0] == bd() && fs[a + 1] == bd() && fs[a + 2] == f151f() && fs[a + 3] == l15f() && fs[a + 4] == cb()
        && fs[a + 5] == bd());
    if j + 1 < b.len() {
        assert(chk_f(b, j + 1)[0] == bd());
        assert(fs[a + 6 + 0] == bd());
    }
    assert(sub(fs[a + 6], bd()));
    lemma_br(a + 2, next);
    lemma_br(a + 5, next);
    assert(b[j] < 256);
    assert(lok(is, fs, sh, a));
    assert(lok(is, fs, sh, a + 1));
    assert(lok(is, fs, sh, a + 2));
    assert(lok(is, fs, sh, a + 3));
    assert(lok(is, fs, sh, a + 4));
    assert(lok(is, fs, sh, a + 5));
    assert forall|x: int| a <= x < a + 6 * (b.len() - j) implies #[trigger] lok(is, fs, sh, x) by {
        if x < a + 6 {
            assert(x == a || x == a + 1 || x == a + 2 || x == a + 3 || x == a + 4 || x == a + 5);
        }
    }
}

/// The moves of `n` units from `s` are certified.
pub(crate) proof fn lemma_adv_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, a: int, n: int, s: Facts)
    requires
        lctx(is, fs, sh, l),
        0 <= n <= 4,
        0 <= a,
        s == bd() || s == ut_out(bd()),
        at_code(is, a, adv_insns(a, n, l.back)),
        at_f(fs, a, adv_f(n, s)),
        a + 3 * n <= l.back,
        n > 0 ==> sub(fs[a + 3 * n], ut_out(bd())),
    ensures
        forall|x: int| a <= x < a + 3 * n ==> #[trigger] lok(is, fs, sh, x),
    decreases n,
{
    if n <= 0 {
        return;
    }
    let h = seq![Insn::CmpX2X1, bc(a + 1, Cond::Hs, l.back), Insn::AddX2];
    let hf = seq![s, fcf(s), ltf(s)];
    assert(adv_insns(a, n, l.back) == h + adv_insns(a + 3, n - 1, l.back));
    assert(adv_f(n, s) == hf + adv_f(n - 1, ut_out(bd())));
    lemma_at_code_split(is, a, h, adv_insns(a + 3, n - 1, l.back));
    lemma_at_f_split(fs, a, hf, adv_f(n - 1, ut_out(bd())));
    lemma_adv_len(a + 3, n - 1, l.back);
    lemma_adv_f_len(n - 1, ut_out(bd()));
    if n > 1 {
        assert(adv_f(n - 1, ut_out(bd()))[0] == ut_out(bd()));
        assert(fs[a + 3 + 0] == ut_out(bd()));
    }
    assert(sub(fs[a + 3], ut_out(bd())));
    lemma_adv_cert(is, fs, sh, l, a + 3, n - 1, ut_out(bd()));
    lemma_at(is, a, h, 0);
    lemma_at(is, a, h, 1);
    lemma_at(is, a, h, 2);
    assert(fs[a + 0] == s && fs[a + 1] == fcf(s) && fs[a + 2] == ltf(s));
    lemma_br(a + 1, l.back);
    assert(lok(is, fs, sh, a));
    assert(lok(is, fs, sh, a + 1));
    assert(lok(is, fs, sh, a + 2));
    assert forall|x: int| a <= x < a + 3 * n implies #[trigger] lok(is, fs, sh, x) by {
        if x < a + 3 {
            assert(x == a || x == a + 1 || x == a + 2);
        }
    }
}

/// A member at `a` is certified, its end at `fin`.
proof fn lemma_member_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, a: int, b: Seq<u8>, fin: int)
    requires
        lctx(is, fs, sh, l),
        1 <= b.len() <= 4,
        0 <= a,
        at_code(is, a, member_insns(a, b, l.back, fin)),
        at_f(fs, a, member_f(b)),
        a + mem_len(b) <= fin <= l.back,
        sub(fs[fin], bd()),
        sub(fs[a + mem_len(b)], bd()),
    ensures
        forall|x: int| a <= x < a + mem_len(b) ==> #[trigger] lok(is, fs, sh, x),
{
    let n = b.len() as int;
    let next = a + 9 * n + 1;
    let ck = chk_insns(a, b, 0, next);
    let ad = adv_insns(a + 6 * n, n, l.back);
    let tl = seq![b_to(a + 9 * n, fin)];
    let cf = chk_f(b, 0);
    let af = adv_f(n, bd());
    let tf = seq![ut_out(bd())];
    lemma_chk_len(a, b, 0, next);
    lemma_adv_len(a + 6 * n, n, l.back);
    lemma_chk_f_len(b, 0);
    lemma_adv_f_len(n, bd());
    lemma_at_code_split(is, a, ck, ad + tl);
    lemma_at_code_split(is, a + 6 * n, ad, tl);
    lemma_at_f_split(fs, a, cf, af + tf);
    lemma_at_f_split(fs, a + 6 * n, af, tf);
    assert(af[0] == bd());
    assert(fs[a + 6 * n + 0] == bd());
    assert(fs[a + 9 * n + 0] == ut_out(bd()));
    lemma_chk_cert(is, fs, sh, l, a, b, 0, next);
    lemma_adv_cert(is, fs, sh, l, a + 6 * n, n, bd());
    lemma_at(is, a + 9 * n, tl, 0);
    lemma_br(a + 9 * n, fin);
    assert(lok(is, fs, sh, a + 9 * n));
}

/// The members from `j` at `a` are certified.
proof fn lemma_alts_cert(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    a: int,
    lits: Seq<Vec<u8>>,
    j: int,
    end: int,
    fin: int,
)
    requires
        lctx(is, fs, sh, l),
        0 <= j <= end <= lits.len(),
        forall|i: int| j <= i < end ==> 1 <= (#[trigger] lits[i])@.len() <= 4,
        0 <= a,
        at_code(is, a, alts_insns(a, lits, j, end, l.back, fin)),
        at_f(fs, a, alts_f(lits, j, end)),
        a + alts_len(lits, j, end) <= fin <= l.back,
        sub(fs[fin], bd()),
    ensures
        forall|x: int| a <= x < a + alts_len(lits, j, end) ==> #[trigger] lok(is, fs, sh, x),
    decreases end - j,
{
    if j >= end {
        lemma_at(is, a, seq![b_to(a, l.back)], 0);
        assert(fs[a + 0] == bd());
        lemma_br(a, l.back);
        assert(lok(is, fs, sh, a));
        assert forall|x: int| a <= x < a + alts_len(lits, j, end) implies #[trigger] lok(is, fs, sh, x) by {
            assert(x == a);
        }
        return;
    }
    let b = lits[j]@;
    let m = member_insns(a, b, l.back, fin);
    lemma_member_len(a, b, l.back, fin);
    lemma_alts_len(a + mem_len(b), lits, j + 1, end, l.back, fin);
    lemma_chk_f_len(b, 0);
    lemma_adv_f_len(b.len() as int, bd());
    lemma_alts_f_len(lits, j + 1, end);
    lemma_at_code_split(is, a, m, alts_insns(a + mem_len(b), lits, j + 1, end, l.back, fin));
    lemma_at_f_split(fs, a, member_f(b), alts_f(lits, j + 1, end));
    assert(fs[a + mem_len(b) + 0] == bd());
    lemma_member_cert(is, fs, sh, l, a, b, fin);
    lemma_alts_cert(is, fs, sh, l, a + mem_len(b), lits, j + 1, end, fin);
}

/// What the template's certificate takes of the code around it at `q`:
/// the layout's facts, the words and their facts, its end's facts
/// [`bd`]'s at most, and the backtrack routine past it.
pub(crate) open spec fn lalt_cpre(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    q: int,
    lits: Seq<Vec<u8>>,
    first: u32,
    count: u32,
) -> bool {
    &&& lctx(is, fs, sh, l)
    &&& lalt_units_ok(lits, first, count)
    &&& 0 <= q
    &&& at_code(is, q, lalt_insns(q, lits, first, count, l.back))
    &&& at_f(fs, q, lalt_f(lits, first, count))
    &&& q + lalt_len(lits, first, count) <= l.back
    &&& sub(fs[q + lalt_len(lits, first, count)], bd())
}

/// The template at `q` is certified (JS1, JS2): every word in the
/// profile, in bounds under its facts, keeping them along each edge, and
/// no back edge.
pub(crate) proof fn lemma_lalt_cert(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    q: int,
    lits: Seq<Vec<u8>>,
    first: u32,
    count: u32,
)
    requires
        lalt_cpre(is, fs, sh, l, q, lits, first, count),
    ensures
        forall|x: int| q <= x < q + lalt_len(lits, first, count) ==> #[trigger] lok(is, fs, sh, x),
{
    reveal(lalt_insns);
    reveal(lalt_f);
    lemma_lalt_run_pre(lits, first, count);
    lemma_alts_cert(is, fs, sh, l, q, lits, first as int, first as int + count as int, q + lalt_len(lits, first, count));
}

} // verus!

verus! {

// ---- JS7 ----

/// The compares from unit `j` carry the units, each at or above 0x80
/// (`templates::wide_unit`).
proof fn lemma_chk_lowered(a: int, b: Seq<u8>, j: int, next: int, c: super::btenc::Ctx)
    requires
        forall|i: int| 0 <= i < b.len() ==> 0x80 <= #[trigger] b[i],
    ensures
        super::btlowered::lowered(chk_insns(a, b, j, next), c),
    decreases b.len() - j,
{
    if !(j < 0 || j >= b.len()) {
        let h = seq![
            Insn::AddImm { d: 15, n: 2, imm: j as u32 },
            Insn::CmpReg { n: 15, m: 1 },
            bc(a + 2, Cond::Hs, next),
            Insn::LdrbSubject { t: 9, m: 15 },
            Insn::CmpImm { n: 9, imm: b[j] as u32 },
            bc(a + 5, Cond::Ne, next),
        ];
        assert(super::templates::wide_unit(b[j] as u32));
        assert(super::btlowered::lowered(h, c));
        lemma_chk_lowered(a + 6, b, j + 1, next, c);
        super::btlowered::lemma_cat(h, chk_insns(a + 6, b, j + 1, next), c);
    }
}

/// The moves carry no immediate.
pub(crate) proof fn lemma_adv_lowered(a: int, n: int, back: int, c: super::btenc::Ctx)
    ensures
        super::btlowered::lowered(adv_insns(a, n, back), c),
    decreases n,
{
    if n > 0 {
        let h = seq![Insn::CmpX2X1, bc(a + 1, Cond::Hs, back), Insn::AddX2];
        assert(super::btlowered::lowered(h, c));
        lemma_adv_lowered(a + 3, n - 1, back, c);
        super::btlowered::lemma_cat(h, adv_insns(a + 3, n - 1, back), c);
    }
}

/// The members from `j`.
proof fn lemma_alts_lowered(a: int, lits: Seq<Vec<u8>>, j: int, end: int, back: int, fin: int, c: super::btenc::Ctx)
    requires
        forall|i: int|
            j <= i < end && 0 <= i < lits.len() ==> forall|u: int|
                0 <= u < (#[trigger] lits[i])@.len() ==> 0x80 <= #[trigger] lits[i]@[u],
    ensures
        super::btlowered::lowered(alts_insns(a, lits, j, end, back, fin), c),
    decreases end - j,
{
    if j < 0 || j >= end || j >= lits.len() {
        assert(super::btlowered::lowered(seq![b_to(a, back)], c));
    } else {
        let b = lits[j]@;
        let n = b.len() as int;
        let ck = chk_insns(a, b, 0, a + 9 * n + 1);
        let ad = adv_insns(a + 6 * n, n, back);
        let tl = seq![b_to(a + 9 * n, fin)];
        assert forall|i: int| 0 <= i < b.len() implies 0x80 <= #[trigger] b[i] by {
            assert(lits[j]@[i] == b[i]);
        }
        lemma_chk_lowered(a, b, 0, a + 9 * n + 1, c);
        lemma_adv_lowered(a + 6 * n, n, back, c);
        assert(super::btlowered::lowered(tl, c));
        super::btlowered::lemma_cat(ck, ad, c);
        super::btlowered::lemma_cat(ck + ad, tl, c);
        let m = member_insns(a, b, back, fin);
        lemma_member_len(a, b, back, fin);
        lemma_alts_lowered(a + m.len(), lits, j + 1, end, back, fin, c);
        super::btlowered::lemma_cat(m, alts_insns(a + m.len(), lits, j + 1, end, back, fin), c);
    }
}

/// JS7 of the template: its immediates are the members' units, each at
/// or above 0x80 (`templates::wide_unit`), and the cursor's offsets.
pub(crate) proof fn lemma_lalt_lowered(
    q: int,
    lits: Seq<Vec<u8>>,
    first: u32,
    count: u32,
    back: int,
    c: super::btenc::Ctx,
)
    requires
        lalt_units_ok(lits, first, count),
    ensures
        super::btlowered::lowered(lalt_insns(q, lits, first, count, back), c),
{
    reveal(lalt_insns);
    lemma_alts_lowered(q, lits, first as int, first as int + count as int, back, q + lalt_len(lits, first, count), c);
}

// ---- The flags rule ----

/// The compares from unit `j` keep the flags rule: each `b.cond` follows
/// its compare, and goes to `next`, where a branch may land.
proof fn lemma_chk_flags(is: Seq<Insn>, a: int, b: Seq<u8>, j: int, next: int)
    requires
        0 <= j <= b.len(),
        0 <= a,
        at_code(is, a, chk_insns(a, b, j, next)),
        a + 6 * (b.len() - j) < 0x4_0000,
        0 <= next < 0x4_0000,
        super::emit::flags::lab(is, next),
    ensures
        super::op::aflags_in(is, a, a + 6 * (b.len() - j)),
    decreases b.len() - j,
{
    if j >= b.len() {
        return;
    }
    let h = seq![
        Insn::AddImm { d: 15, n: 2, imm: j as u32 },
        Insn::CmpReg { n: 15, m: 1 },
        bc(a + 2, Cond::Hs, next),
        Insn::LdrbSubject { t: 9, m: 15 },
        Insn::CmpImm { n: 9, imm: b[j] as u32 },
        bc(a + 5, Cond::Ne, next),
    ];
    assert(chk_insns(a, b, j, next) == h + chk_insns(a + 6, b, j + 1, next));
    lemma_at_code_split(is, a, h, chk_insns(a + 6, b, j + 1, next));
    lemma_chk_len(a + 6, b, j + 1, next);
    lemma_chk_flags(is, a + 6, b, j + 1, next);
    lemma_at(is, a, h, 0);
    lemma_at(is, a, h, 1);
    lemma_at(is, a, h, 2);
    lemma_at(is, a, h, 3);
    lemma_at(is, a, h, 4);
    lemma_at(is, a, h, 5);
    lemma_br(a + 2, next);
    lemma_br(a + 5, next);
    assert forall|pc: int| a <= pc < a + 6 * (b.len() - j) implies #[trigger] super::op::aflag_at(is, pc) by {
        if pc < a + 6 {
            assert(pc == a || pc == a + 1 || pc == a + 2 || pc == a + 3 || pc == a + 4 || pc == a + 5);
        }
    }
}

/// The moves keep the flags rule: each `b.hs` follows `cmp x2, x1`, to
/// `back`.
pub(crate) proof fn lemma_adv_flags(is: Seq<Insn>, a: int, n: int, back: int)
    requires
        0 <= n,
        0 <= a,
        at_code(is, a, adv_insns(a, n, back)),
        a + 3 * n < 0x4_0000,
        0 <= back < 0x4_0000,
        super::emit::flags::lab(is, back),
    ensures
        super::op::aflags_in(is, a, a + 3 * n),
    decreases n,
{
    if n <= 0 {
        return;
    }
    let h = seq![Insn::CmpX2X1, bc(a + 1, Cond::Hs, back), Insn::AddX2];
    assert(adv_insns(a, n, back) == h + adv_insns(a + 3, n - 1, back));
    lemma_at_code_split(is, a, h, adv_insns(a + 3, n - 1, back));
    lemma_adv_len(a + 3, n - 1, back);
    lemma_adv_flags(is, a + 3, n - 1, back);
    lemma_at(is, a, h, 0);
    lemma_at(is, a, h, 1);
    lemma_at(is, a, h, 2);
    lemma_br(a + 1, back);
    assert forall|pc: int| a <= pc < a + 3 * n implies #[trigger] super::op::aflag_at(is, pc) by {
        if pc < a + 3 {
            assert(pc == a || pc == a + 1 || pc == a + 2);
        }
    }
}

/// The members from `j` at `a` keep the flags rule, and a branch may
/// land at `a`.
proof fn lemma_alts_flags(is: Seq<Insn>, a: int, lits: Seq<Vec<u8>>, j: int, end: int, back: int, fin: int)
    requires
        0 <= a,
        at_code(is, a, alts_insns(a, lits, j, end, back, fin)),
        forall|i: int| j <= i < end && 0 <= i < lits.len() ==> 1 <= (#[trigger] lits[i])@.len(),
        a + alts_len(lits, j, end) < 0x4_0000,
        0 <= back < 0x4_0000,
        0 <= fin < 0x4_0000,
        super::emit::flags::lab(is, back),
        super::emit::flags::lab(is, fin),
    ensures
        super::op::aflags_in(is, a, a + alts_len(lits, j, end)),
        super::emit::flags::lab(is, a),
    decreases end - j,
{
    if j < 0 || j >= end || j >= lits.len() {
        lemma_at(is, a, seq![b_to(a, back)], 0);
        lemma_br(a, back);
        assert forall|pc: int| a <= pc < a + alts_len(lits, j, end) implies #[trigger] super::op::aflag_at(is, pc) by {
            assert(pc == a);
        }
        return;
    }
    let b = lits[j]@;
    let n = b.len() as int;
    let next = a + 9 * n + 1;
    let m = member_insns(a, b, back, fin);
    let ck = chk_insns(a, b, 0, next);
    let ad = adv_insns(a + 6 * n, n, back);
    let tl = seq![b_to(a + 9 * n, fin)];
    lemma_member_len(a, b, back, fin);
    lemma_chk_len(a, b, 0, next);
    lemma_adv_len(a + 6 * n, n, back);
    lemma_alts_len(next, lits, j + 1, end, back, fin);
    lemma_at_code_split(is, a, m, alts_insns(next, lits, j + 1, end, back, fin));
    lemma_at_code_split(is, a, ck, ad + tl);
    lemma_at_code_split(is, a + 6 * n, ad, tl);
    lemma_alts_flags(is, next, lits, j + 1, end, back, fin);
    lemma_chk_flags(is, a, b, 0, next);
    lemma_adv_flags(is, a + 6 * n, n, back);
    lemma_at(is, a + 9 * n, tl, 0);
    lemma_br(a + 9 * n, fin);
    assert(super::op::aflag_at(is, a + 9 * n));
    lemma_at(is, a, ck, 0);
    super::emit::flags::lemma_in_cat(is, a, a + 6 * n, a + 9 * n);
    assert(super::op::aflags_in(is, a + 9 * n, next)) by {
        assert forall|pc: int| a + 9 * n <= pc < next implies #[trigger] super::op::aflag_at(is, pc) by {
            assert(pc == a + 9 * n);
        }
    }
    super::emit::flags::lemma_in_cat(is, a, a + 9 * n, next);
    super::emit::flags::lemma_in_cat(is, a, next, a + alts_len(lits, j, end));
}

/// The template at `q` keeps the flags rule (`op::aflags_ok`), on to its
/// end: each `b.cond` follows its compare, and its branches go to the
/// next member, the backtrack routine and its end.
pub(crate) proof fn lemma_lalt_flags(is: Seq<Insn>, q: int, lits: Seq<Vec<u8>>, first: u32, count: u32, back: int)
    requires
        is.len() <= super::btenc::MAX_WORDS,
        0 <= q,
        lalt_units_ok(lits, first, count),
        at_code(is, q, lalt_insns(q, lits, first, count, back)),
        0 <= back,
        super::emit::flags::lab(is, back),
        super::emit::flags::lab(is, q + lalt_insns(q, lits, first, count, back).len()),
    ensures
        super::op::aflags_in(is, q, q + lalt_insns(q, lits, first, count, back).len()),
        super::emit::flags::lab(is, q),
{
    reveal(lalt_insns);
    lemma_lalt_run_pre(lits, first, count);
    lemma_lalt_len(q, lits, first, count, back);
    assert(super::btenc::MAX_WORDS < 0x4_0000);
    if back > is.len() {
        assert(super::emit::flags::lab(is, back));
    }
    lemma_alts_flags(is, q, lits, first as int, first as int + count as int, back, q + lalt_len(lits, first, count));
}

} // verus!

verus! {

// ---- JS3': the step ----

/// What layer 1 asks of a `LiteralAlt` at `k`: its literals'
/// ([`lalt_units_ok`]), and no site.
pub(crate) open spec fn lalt_ok(p: Program<u8>, l: BtLay, k: int) -> bool {
    &&& p.insts@[k] is LiteralAlt
    &&& lalt_units_ok(p.literals@, p.insts@[k]->LiteralAlt_first, p.insts@[k]->LiteralAlt_count)
    &&& l.site[k] == -1
}

/// The template of the `LiteralAlt` at `k` at `q` (`btsim::body_insns`'
/// arm).
pub(crate) closed spec fn lalt_body(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    lalt_insns(q, p.literals@, p.insts@[k]->LiteralAlt_first, p.insts@[k]->LiteralAlt_count, l.back)
}

/// [`lalt_body`] unfolded, for `btsim::body_insns`' readers outside this
/// module (it is closed: open, it took `btreccert::lemma_body_end` past
/// its rlimit share).
pub(crate) proof fn lemma_lalt_body(p: Program<u8>, l: BtLay, k: int)
    ensures
        forall|q: int|
            #[trigger] lalt_body(p, l, k, q) == lalt_insns(
                q,
                p.literals@,
                p.insts@[k]->LiteralAlt_first,
                p.insts@[k]->LiteralAlt_count,
                l.back,
            ),
{
}

/// The step of the `LiteralAlt` at `k` of `p` at `pos` of `s`.
pub(crate) open spec fn lalt_at(p: Program<u8>, k: int, s: Seq<u8>, pos: int) -> Option<int> {
    crate::vm::spec_lalt::lalt_spec(p.literals@, s, pos, p.insts@[k]->LiteralAlt_first, p.insts@[k]->LiteralAlt_count)
}

/// `vm_run_cs`'s step at a `LiteralAlt`.
proof fn lemma_vm_lalt(p: Program<u8>, l: BtLay, v: AttemptView<u8>, mem: BMem, cfg: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is LiteralAlt,
    ensures
        super::btnative::run_t(p, l, v, mem, cfg, st, f) == match lalt_at(p, cfg.pc, v.s, cfg.pos) {
            Some(e) => super::btnative::run_t(p, l, v, mem, moved(cfg, cfg.pc + 1, e), st, (f - 1) as nat),
            None => super::btnative::back_t(p, l, v, mem, st, (f - 1) as nat),
        },
{
    reveal_with_fuel(crate::vm::spec_csm::vm_run_csm, 1);
}

/// `reads_ascii`'s step at a `LiteralAlt`: the reads of where it goes.
proof fn lemma_reads_lalt(p: Program<u8>, v: AttemptView<u8>, cfg: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is LiteralAlt,
    ensures
        reads_ascii(p, v, cfg, st, f) == match lalt_at(p, cfg.pc, v.s, cfg.pos) {
            Some(e) => reads_ascii(p, v, moved(cfg, cfg.pc + 1, e), st, (f - 1) as nat),
            None => super::btutf::reads_back(p, v, st, (f - 1) as nat),
        },
{
    reveal_with_fuel(reads_ascii, 1);
}

/// A `LiteralAlt`'s body ([`lalt_insns`]): to the next head at the
/// position past the first of its literals there, else to the backtrack
/// routine, one `vm_run_cs` step either way. It reads no unit through the
/// class map and never bails, so its read set is the next term's.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_lalt(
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
        p.insts@[cfg.pc] is LiteralAlt,
    ensures
        way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
{
    hide(body_insns);
    let k = cfg.pc;
    let q = c.m.pc;
    let x2 = c.m.x[2];
    let inst = p.insts@[k];
    let first = inst->LiteralAlt_first;
    let count = inst->LiteralAlt_count;
    let lits = p.literals@;
    assert(inst_ok(p, l, k));
    assert(lalt_ok(p, l, k)) by {
        reveal(inst_ok);
    }
    lemma_body_lalt_eq(p, l, k, q);
    assert(falls(p, k));
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    assert(k + 1 < p.insts@.len());
    lemma_charges(p, l, k + 1);
    lemma_lalt_len(q, lits, first, count, l.back);
    assert(l.heads[k + 1] == q + lalt_len(lits, first, count));
    let (j, d) = lemma_lalt_run(is, c, mem, q, lits, first, count, l.back);
    let f1 = (f - 1) as nat;
    lemma_vm_lalt(p, l, v, mem, cfg, st, f);
    lemma_reads_lalt(p, v, cfg, st, f);
    crate::vm::spec_lalt::lemma_lalt_moves(lits, v.s, x2, first, count);
    lemma_core_vars(c, d, mem, p, l, v, st);
    match lalt_at(p, k, v.s, x2) {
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

// ---- The emitter's builder ----

/// Appends the compares of the member `b` at `a` to `out`
/// ([`chk_insns`] from 0), to `next`.
fn chk_b(out: &mut Ops, a: usize, b: &Vec<u8>, next: usize)
    requires
        a + 6 * b@.len() < 0x4000_0000,
        b@.len() <= 4,
        next < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + chk_insns(a as int, b@, 0, next as int),
{
    let ghost start = old(out)@;
    let n = b.len();
    let mut j: usize = 0;
    assert(start + chk_insns(a as int, b@, 0, next as int) =~= out@ + chk_insns(a as int, b@, 0, next as int));
    while j < n
        invariant
            n == b@.len() <= 4,
            j <= n,
            a + 6 * n < 0x4000_0000,
            next < 0x4000_0000,
            out.low(),
            start + chk_insns(a as int, b@, 0, next as int) == out@ + chk_insns(a + 6 * j, b@, j as int, next as int),
        decreases n - j,
    {
        let ghost pre = out@;
        let at = a + 6 * j;
        out.push(Op::AddImm { d: 15, n: 2, imm: j as u32 });
        out.push(Op::CmpReg { n: 15, m: 1 });
        out.push(bc_x(at + 2, Cond::Hs, next));
        out.push(Op::LoadUnit { t: 9, m: 15 });
        out.push(Op::CmpWImm { n: 9, imm: b[j] as u32 });
        out.push(bc_x(at + 5, Cond::Ne, next));
        proof {
            let h = seq![
                Insn::AddImm { d: 15, n: 2, imm: j as u32 },
                Insn::CmpReg { n: 15, m: 1 },
                bc(at + 2, Cond::Hs, next as int),
                Insn::LdrbSubject { t: 9, m: 15 },
                Insn::CmpImm { n: 9, imm: b@[j as int] as u32 },
                bc(at + 5, Cond::Ne, next as int),
            ];
            assert(out@ =~= pre + h);
            assert(chk_insns(at as int, b@, j as int, next as int) == h + chk_insns(at + 6, b@, j + 1, next as int));
            assert(pre + chk_insns(at as int, b@, j as int, next as int) =~= out@ + chk_insns(at + 6, b@, j + 1, next as int));
        }
        j += 1;
    }
    assert(chk_insns(a + 6 * n, b@, n as int, next as int) =~= Seq::<Insn>::empty());
    assert(out@ =~= start + chk_insns(a as int, b@, 0, next as int));
}

/// Appends the moves of `n` units at `a` to `out` ([`adv_insns`]).
pub(crate) fn adv_b(out: &mut Ops, a: usize, n: usize, back: usize)
    requires
        a + 3 * n < 0x4000_0000,
        n <= 4,
        back < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + adv_insns(a as int, n as int, back as int),
{
    let ghost start = old(out)@;
    let mut i: usize = 0;
    assert(start + adv_insns(a as int, n as int, back as int) =~= out@ + adv_insns(a as int, n as int, back as int));
    while i < n
        invariant
            i <= n <= 4,
            a + 3 * n < 0x4000_0000,
            back < 0x4000_0000,
            out.low(),
            start + adv_insns(a as int, n as int, back as int) == out@ + adv_insns(a + 3 * i, n - i, back as int),
        decreases n - i,
    {
        let ghost pre = out@;
        let at = a + 3 * i;
        out.push(Op::CmpPosLen);
        out.push(bc_x(at + 1, Cond::Hs, back));
        out.push(Op::IncPos);
        proof {
            let h = seq![Insn::CmpX2X1, bc(at + 1, Cond::Hs, back as int), Insn::AddX2];
            assert(out@ =~= pre + h);
            assert(adv_insns(at as int, n - i, back as int) == h + adv_insns(at + 3, n - i - 1, back as int));
            assert(pre + adv_insns(at as int, n - i, back as int) =~= out@ + adv_insns(at + 3, n - i - 1, back as int));
        }
        i += 1;
    }
    assert(adv_insns(a + 3 * n, 0, back as int) =~= Seq::<Insn>::empty());
    assert(out@ =~= start + adv_insns(a as int, n as int, back as int));
}

/// [`lalt_len`], computed.
pub(crate) fn lalt_len_x(lits: &Vec<Vec<u8>>, first: u32, count: u32) -> (r: usize)
    requires
        lalt_units_ok(lits@, first, count),
    ensures
        r as int == lalt_len(lits@, first, count),
        r <= 149,
{
    proof {
        lemma_lalt_run_pre(lits@, first, count);
    }
    let _n = lits.len();
    let end = first as usize + count as usize;
    let mut j = first as usize;
    let mut acc: usize = 0;
    while j < end
        invariant
            first <= j <= end,
            end == first + count,
            end <= lits@.len(),
            count <= 4,
            forall|i: int| first <= i < end ==> 1 <= (#[trigger] lits@[i])@.len() <= 4,
            acc <= 37 * (j - first),
            acc + alts_len(lits@, j as int, end as int) == alts_len(lits@, first as int, end as int),
        decreases end - j,
    {
        acc = acc + 9 * lits[j].len() + 1;
        j += 1;
    }
    acc + 1
}

/// Appends [`lalt_insns`] at `q` to `out` (BT-wide).
pub(crate) fn lalt_b(out: &mut Ops, q: usize, lits: &Vec<Vec<u8>>, first: u32, count: u32, back: usize)
    requires
        q < 0x0800_0010,
        back < 0x4000_0000,
        lalt_units_ok(lits@, first, count),
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + lalt_insns(q as int, lits@, first, count, back as int),
{
    let ghost start = old(out)@;
    proof {
        lemma_lalt_run_pre(lits@, first, count);
        reveal(lalt_insns);
    }
    let fin = q + lalt_len_x(lits, first, count);
    let _n = lits.len();
    let end = first as usize + count as usize;
    let ghost all = alts_insns(q as int, lits@, first as int, end as int, back as int, fin as int);
    let mut j = first as usize;
    let mut a = q;
    assert(start + all =~= out@ + alts_insns(a as int, lits@, j as int, end as int, back as int, fin as int));
    while j < end
        invariant
            first <= j <= end,
            end == first + count,
            end <= lits@.len(),
            count <= 4,
            forall|i: int| first <= i < end ==> 1 <= (#[trigger] lits@[i])@.len() <= 4,
            q <= a <= q + 37 * (j - first),
            q < 0x0800_0010,
            fin < 0x0800_0200,
            back < 0x4000_0000,
            out.low(),
            start + all == out@ + alts_insns(a as int, lits@, j as int, end as int, back as int, fin as int),
        decreases end - j,
    {
        let ghost pre = out@;
        let b = &lits[j];
        let n = b.len();
        chk_b(out, a, b, a + 9 * n + 1);
        adv_b(out, a + 6 * n, n, back);
        out.push(b_to_x(a + 9 * n, fin));
        proof {
            assert(out@ =~= pre + member_insns(a as int, b@, back as int, fin as int));
            lemma_alts_step(start, all, pre, out@, a as int, lits@, j as int, end as int, back as int, fin as int);
        }
        a = a + 9 * n + 1;
        j += 1;
    }
    out.push(b_to_x(a, back));
    proof {
        assert(alts_insns(a as int, lits@, end as int, end as int, back as int, fin as int) == seq![b_to(a as int, back as int)]);
    }
    assert(out@ =~= start + lalt_insns(q as int, lits@, first, count, back as int));
}

} // verus!

verus! {

// ---- The dispatch: layer 1's arms ----

/// [`lalt_f`]'s length and its first facts, for any literals.
pub(crate) proof fn lemma_lalt_f_any(lits: Seq<Vec<u8>>, first: u32, count: u32)
    ensures
        lalt_f(lits, first, count).len() == lalt_len(lits, first, count),
        lalt_f(lits, first, count)[0] == bd(),
{
    reveal(lalt_f);
    lemma_alts_f_len(lits, first as int, first as int + count as int);
}

/// A `LiteralAlt`'s body and its facts (`btcert::body_f`): the
/// template's, as many, from [`bd`].
pub(crate) proof fn lemma_body_lalt_eq(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is LiteralAlt,
    ensures
        body_insns(p, l, k, q) == lalt_body(p, l, k, q),
        super::btcert::body_f(p, l, k) == lalt_f(p.literals@, p.insts@[k]->LiteralAlt_first, p.insts@[k]->LiteralAlt_count),
        super::btcert::body_f(p, l, k).len() == body_insns(p, l, k, q).len(),
        super::btcert::body_f(p, l, k).len() > 0 && super::btcert::body_f(p, l, k)[0] == bd(),
{
    reveal(super::btcert::body_f);
    let first = p.insts@[k]->LiteralAlt_first;
    let count = p.insts@[k]->LiteralAlt_count;
    lemma_lalt_len(q, p.literals@, first, count, l.back);
    lemma_lalt_f_any(p.literals@, first, count);
}

/// A `LiteralAlt`'s body at `q` is certified.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_lalt_cert(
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
        p.insts@[k] is LiteralAlt,
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    let first = p.insts@[k]->LiteralAlt_first;
    let count = p.insts@[k]->LiteralAlt_count;
    lemma_body_lalt_eq(p, l, k, q);
    assert(lalt_ok(p, l, k)) by {
        reveal(super::btsim::inst_ok);
    }
    lemma_lalt_len(q, p.literals@, first, count, l.back);
    lemma_lalt_cert(is, fs, sh, l, q, p.literals@, first, count);
}

/// [`lemma_tmpl_len`](super::btvalidate::lemma_tmpl_len) for a
/// `LiteralAlt`.
pub(crate) proof fn lemma_tmpl_len_lalt(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is LiteralAlt,
    ensures
        super::btsim::tmpl(p, l, k).len() == super::btvalidate::tmpl_len(p, l, k),
{
    reveal(super::btsim::tmpl);
    lemma_lalt_len(
        l.heads[k] + super::btsim::chg_len(l.chg[k]),
        p.literals@,
        p.insts@[k]->LiteralAlt_first,
        p.insts@[k]->LiteralAlt_count,
        l.back,
    );
}

/// [`lalt_units_ok`], computed.
pub(crate) fn lalt_units_ok_x(lits: &Vec<Vec<u8>>, first: u32, count: u32) -> (r: bool)
    ensures
        r == lalt_units_ok(lits@, first, count),
{
    if count == 0 || count > 4 || first as usize > lits.len() || count as usize > lits.len() - first as usize {
        return false;
    }
    let end = first as usize + count as usize;
    let mut j = first as usize;
    while j < end
        invariant
            first <= j <= end,
            end == first + count,
            end <= lits@.len(),
            forall|i: int|
                first <= i < j ==> 1 <= (#[trigger] lits@[i])@.len() <= 4 && forall|u: int|
                    0 <= u < lits@[i]@.len() ==> 0x80 <= #[trigger] lits@[i]@[u],
        decreases end - j,
    {
        let b = &lits[j];
        if b.len() == 0 || b.len() > 4 {
            proof {
                lemma_units_not_ok(lits@, first, count, j as int);
            }
            return false;
        }
        let mut u = 0;
        while u < b.len()
            invariant
                u <= b@.len(),
                first <= j < end,
                end == first + count,
                end <= lits@.len(),
                b@ == lits@[j as int]@,
                1 <= b@.len() <= 4,
                forall|i: int| 0 <= i < u ==> 0x80 <= #[trigger] b@[i],
                forall|i: int|
                    first <= i < j ==> 1 <= (#[trigger] lits@[i])@.len() <= 4 && forall|w: int|
                        0 <= w < lits@[i]@.len() ==> 0x80 <= #[trigger] lits@[i]@[w],
            decreases b@.len() - u,
        {
            if b[u] < 0x80 {
                proof {
                    lemma_unit_not_ok(lits@, first, count, j as int, u as int);
                }
                return false;
            }
            u += 1;
        }
        j += 1;
    }
    true
}

/// [`inst_ok`](super::btsim::inst_ok) of the `LiteralAlt` at `k`:
/// [`lalt_ok`], computed.
pub(crate) fn lalt_inst_ok_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is LiteralAlt,
    ensures
        r == super::btsim::inst_ok(*p, l.lay(), k as int),
{
    proof {
        reveal(super::btsim::inst_ok);
    }
    let ghost lay = l.lay();
    let site = l.site[k];
    assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
    match p.insts[k] {
        Inst::LiteralAlt { first, count } => site == u32::MAX && lalt_units_ok_x(&p.literals, first, count),
        _ => false,
    }
}

/// [`tmpl_len`](super::btvalidate::tmpl_len) of the `LiteralAlt` at `k`
/// (layer 1 takes it): its charge, then its words ([`lalt_len`]).
pub(crate) fn lalt_tmpl_len_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is LiteralAlt,
        super::btsim::inst_ok(*p, l.lay(), k as int),
    ensures
        r as int == super::btvalidate::tmpl_len(*p, l.lay(), k as int),
        r <= 0x10000,
{
    proof {
        reveal(super::btsim::inst_ok);
    }
    let ghost lay = l.lay();
    assert(lay.chg[k as int] == l.chg@[k as int] as int);
    let c: usize = if l.chg[k] > 0 {
        2
    } else {
        0
    };
    match p.insts[k] {
        Inst::LiteralAlt { first, count } => c + lalt_len_x(&p.literals, first, count),
        _ => 0,
    }
}

/// Appends the body of the `LiteralAlt` at `k` at `q` to `out`
/// (`btvalidate::tmpl_b`'s arm), stated as `body_insns`.
pub(crate) fn lalt_body_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is LiteralAlt,
        super::btsim::inst_ok(*p, l.lay(), k as int),
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + super::btsim::body_insns(*p, l.lay(), k as int, q as int),
{
    proof {
        reveal(super::btsim::inst_ok);
        lemma_body_lalt_eq(*p, l.lay(), k as int, q as int);
    }
    match p.insts[k] {
        Inst::LiteralAlt { first, count } => lalt_b(out, q, &p.literals, first, count, l.back),
        _ => {},
    }
}

} // verus!

verus! {

/// A literal of the wrong length among `first..first + count` fails
/// [`lalt_units_ok`].
proof fn lemma_units_not_ok(lits: Seq<Vec<u8>>, first: u32, count: u32, j: int)
    requires
        first <= j < first + count,
        !(1 <= lits[j]@.len() <= 4),
    ensures
        !lalt_units_ok(lits, first, count),
{
}

/// A unit below 0x80 in a literal among `first..first + count` fails
/// [`lalt_units_ok`].
proof fn lemma_unit_not_ok(lits: Seq<Vec<u8>>, first: u32, count: u32, j: int, u: int)
    requires
        first <= j < first + count,
        0 <= u < lits[j]@.len(),
        lits[j]@[u] < 0x80,
    ensures
        !lalt_units_ok(lits, first, count),
{
    if lalt_units_ok(lits, first, count) {
        assert(1 <= lits[j]@.len() <= 4 && forall|i: int| 0 <= i < lits[j]@.len() ==> 0x80 <= #[trigger] lits[j]@[i]);
    }
}

} // verus!

verus! {

// ---- The canonical view, read from the program (no view built) ----

/// The UTF-8 encoding of the scalar `c` (`vstd::utf8::encode_scalar`).
pub(crate) fn enc_x(c: u32) -> (r: Vec<u8>)
    requires
        is_scalar(c),
    ensures
        r@ == encode_scalar(c),
{
    let mut r: Vec<u8> = Vec::new();
    if c <= 0x7F {
        r.push((c & 0x7F) as u8);
    } else if c <= 0x7FF {
        r.push(0xC0u8 | ((c >> 6) & 0x1F) as u8);
        r.push(0x80u8 | (c & 0x3F) as u8);
    } else if c <= 0xFFFF {
        r.push(0xE0u8 | ((c >> 12) & 0x0F) as u8);
        r.push(0x80u8 | ((c >> 6) & 0x3F) as u8);
        r.push(0x80u8 | (c & 0x3F) as u8);
    } else {
        r.push(0xF0u8 | ((c >> 18) & 0x7) as u8);
        r.push(0x80u8 | ((c >> 12) & 0x3F) as u8);
        r.push(0x80u8 | ((c >> 6) & 0x3F) as u8);
        r.push(0x80u8 | (c & 0x3F) as u8);
    }
    assert(r@ =~= encode_scalar(c));
    r
}

/// The encodings of the members `ms` where they are [`wide_members`],
/// in order; nothing where they are not.
#[allow(clippy::manual_range_contains)]
fn enc_all(ms: &Vec<u32>) -> (r: Option<Vec<Vec<u8>>>)
    ensures
        r is Some <==> wide_members(ms@),
        r matches Some(v) ==> v@.len() == ms@.len() && forall|j: int|
            0 <= j < ms@.len() ==> (#[trigger] v@[j])@ == encode_scalar(ms@[j]),
{
    if ms.len() == 0 || ms.len() > 4 {
        return None;
    }
    let mut v: Vec<Vec<u8>> = Vec::new();
    let mut j: usize = 0;
    while j < ms.len()
        invariant
            j <= ms@.len() <= 4,
            v@.len() == j,
            forall|i: int| 0 <= i < j ==> is_scalar(#[trigger] ms@[i]) && 0x80 <= ms@[i],
            forall|i: int| 0 <= i < j ==> (#[trigger] v@[i])@ == encode_scalar(ms@[i]),
        decreases ms@.len() - j,
    {
        let c = ms[j];
        if c < 0x80 || c > 0x10FFFF || (0xD800 <= c && c <= 0xDFFF) {
            proof {
                assert(!(is_scalar(ms@[j as int]) && 0x80 <= ms@[j as int]));
            }
            return None;
        }
        let e = enc_x(c);
        v.push(e);
        j += 1;
    }
    Some(v)
}

/// The encodings of the members of `p`'s item at `k` where the
/// canonical view takes it ([`wide_item`]), in order: the literals of the
/// view's `LiteralAlt` there ([`lemma_wview_at`]); nothing where it does
/// not take it. `plain` is whether `p` is `spec_wview::klook_plain`
/// ([`klook_plain_x`]), which a one-step lookahead's pair needs
/// ([`klook_x`]).
#[allow(clippy::vec_init_then_push)]
pub(crate) fn wide_members_x(p: &Program<u8>, k: usize, plain: bool) -> (r: Option<Vec<Vec<u8>>>)
    requires
        k < p.insts@.len(),
        plain == crate::vm::spec_wview::klook_plain(*p),
    ensures
        r is Some <==> wide_item(*p, k as int),
        r matches Some(v) ==> wide_encs(*p, k as int, v@),
{
    if k > 0 {
        match p.insts[k - 1] {
            Inst::RepeatOne { .. } => return None,
            // K-look: a one-step lookahead's caseless pair.
            Inst::LookStart { .. } => if !klook_x(p, k, plain) {
                return None;
            },
            _ => {},
        }
    }
    match p.insts[k] {
        Inst::CharCaseless(a, b) => {
            let mut ms: Vec<u32> = Vec::new();
            ms.push(a);
            ms.push(b);
            assert(ms@ =~= members(*p, p.insts@[k as int]));
            enc_all(&ms)
        },
        Inst::CaselessSet(i) => {
            if i as usize >= p.sets.len() {
                return None;
            }
            enc_all(&p.sets[i as usize])
        },
        _ => None,
    }
}

/// K-look: whether the item at `k` of `p` is a one-step lookahead's
/// caseless pair (`spec_wview::klook_pre`), `plain` being whether `p` is
/// `spec_wview::klook_plain` ([`klook_plain_x`]).
pub(crate) fn klook_x(p: &Program<u8>, k: usize, plain: bool) -> (r: bool)
    requires
        plain == crate::vm::spec_wview::klook_plain(*p),
    ensures
        r == crate::vm::spec_wview::klook_pre(*p, k as int),
{
    if !plain || k == 0 || k >= p.insts.len() {
        return false;
    }
    if !super::btenc::look1_x(p, k - 1) {
        return false;
    }
    let ahead = match p.insts[k - 1] {
        Inst::LookStart { look, .. } => matches!(look.kind, crate::vm::prog::LookKind::Ahead),
        _ => false,
    };
    ahead && matches!(p.insts[k], Inst::CharCaseless(..))
}

/// K-look: whether `p` is `spec_wview::klook_plain`: `spec_nl::plain_nl`
/// (`vm::bt::has_verb`). Its other half, no repeated `NlWide`, a
/// verified program has with no pass at run time: `verify::inst_ok`
/// refuses every `NlWide` (`spec_wview::lemma_wf_nlw_free`).
pub(crate) fn klook_plain_x(p: &Program<u8>) -> (r: bool)
    requires
        crate::vm::verify::wf_ranges(p),
    ensures
        r == crate::vm::spec_wview::klook_plain(*p),
{
    proof {
        crate::vm::spec_wview::lemma_wf_nlw_free(*p);
    }
    !crate::vm::bt::has_verb(p)
}

/// `v` holds the encodings of the members of `p`'s item at `k`, in
/// order.
pub(crate) open spec fn wide_encs(p: Program<u8>, k: int, v: Seq<Vec<u8>>) -> bool {
    &&& v.len() == members(p, p.insts@[k]).len()
    &&& forall|j: int| 0 <= j < v.len() ==> (#[trigger] v[j])@ == encode_scalar(members(p, p.insts@[k])[j])
}

// ---- The canonical view exists ----

/// A copy of the literal run `v`.
fn copy_run(v: &Vec<u8>) -> (r: Vec<u8>)
    ensures
        r@ == v@,
{
    let mut r: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v@.len(),
            r@ == v@.subrange(0, i as int),
        decreases v@.len() - i,
    {
        r.push(v[i]);
        i += 1;
        assert(r@ =~= v@.subrange(0, i as int));
    }
    assert(r@ =~= v@);
    r
}

/// A copy of the literal runs `v`, each run's units the same.
fn copy_runs(v: &Vec<Vec<u8>>) -> (r: Vec<Vec<u8>>)
    ensures
        r@.len() == v@.len(),
        forall|i: int| 0 <= i < v@.len() ==> (#[trigger] r@[i])@ == v@[i]@,
{
    let mut r: Vec<Vec<u8>> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v@.len(),
            r@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] r@[j])@ == v@[j]@,
        decreases v@.len() - i,
    {
        let c = copy_run(&v[i]);
        r.push(c);
        i += 1;
    }
    r
}

/// The canonical wide view's instructions and literals ([`wview_core`]):
/// `p`'s, but at each wide item a `LiteralAlt` over its members'
/// encodings, appended to a copy of `p`'s literals; `None` where the
/// view's literal indices do not fit a `u32`.
fn wview_parts(p: &Program<u8>) -> (r: Option<(Vec<Inst>, Vec<Vec<u8>>)>)
    requires
        crate::vm::verify::wf_ranges(p),
    ensures
        r is Some ==> wfirst(*p, p.insts@.len() as int) <= u32::MAX,
        r matches Some((insts, lits)) ==> wview_core(*p, Program { insts, literals: lits, ..*p }),
{
    let ghost p0 = *p;
    let n = p.insts.len();
    proof {
        lemma_wfirst(p0, 0, n as int);
    }
    if p.literals.len() > u32::MAX as usize {
        return None;
    }
    let mut insts: Vec<Inst> = Vec::new();
    let mut lits: Vec<Vec<u8>> = copy_runs(&p.literals);
    let plain = klook_plain_x(p);
    let mut k: usize = 0;
    while k < n
        invariant
            *p == p0,
            n == p0.insts@.len(),
            k <= n,
            plain == crate::vm::spec_wview::klook_plain(p0),
            insts@.len() == k,
            lits@.len() == wfirst(p0, k as int),
            wfirst(p0, k as int) <= u32::MAX,
            forall|i: int| 0 <= i < p0.literals@.len() ==> (#[trigger] lits@[i])@ == p0.literals@[i]@,
            forall|j: int| 0 <= j < k ==> #[trigger] insts@[j] == wview_inst0(p0, j),
            forall|j: int|
                #[trigger] wide_item(p0, j) && j < k ==> encodes(lits@, wfirst(p0, j), members(p0, p0.insts@[j])),
        decreases n - k,
    {
        proof {
            lemma_wfirst(p0, k as int, n as int);
            lemma_wfirst(p0, (k + 1) as int, n as int);
        }
        match wide_members_x(p, k, plain) {
            Some(v) => {
                let mut v = v;
                if lits.len() > u32::MAX as usize || v.len() > u32::MAX as usize - lits.len() {
                    return None;
                }
                let ghost old_lits = lits@;
                let ghost vv = v@;
                let first = lits.len() as u32;
                let count = v.len() as u32;
                insts.push(Inst::LiteralAlt { first, count });
                lits.append(&mut v);
                proof {
                    assert forall|i: int| 0 <= i < old_lits.len() implies #[trigger] lits@[i] == old_lits[i] by {}
                    assert forall|j: int| #[trigger] wide_item(p0, j) && j < k + 1 implies encodes(
                        lits@,
                        wfirst(p0, j),
                        members(p0, p0.insts@[j]),
                    ) by {
                        if j < k {
                            lemma_wfirst(p0, j, k as int);
                            lemma_wfirst(p0, j + 1, k as int);
                            let ms = members(p0, p0.insts@[j]);
                            assert(encodes(old_lits, wfirst(p0, j), ms));
                            assert forall|i: int| 0 <= i < ms.len() implies #[trigger] lits@[wfirst(p0, j) + i]@
                                == encode_scalar(ms[i]) by {
                                assert(old_lits[wfirst(p0, j) + i]@ == encode_scalar(ms[i]));
                            }
                        } else {
                            let ms = members(p0, p0.insts@[j]);
                            assert forall|i: int| 0 <= i < ms.len() implies #[trigger] lits@[wfirst(p0, j) + i]@
                                == encode_scalar(ms[i]) by {
                                assert(lits@[wfirst(p0, j) + i] == vv[i]);
                            }
                        }
                    }
                }
            },
            None => {
                insts.push(p.insts[k]);
            },
        }
        k += 1;
    }
    proof {
        lemma_wfirst(p0, 0, n as int);
    }
    // BT-refu-wide: the compare's table after every wide item's literals,
    // and each caseless `Backref` the view's `BackrefWide` over it
    // (`spec_wview::refw_item`).
    let tab = lits.len();
    let keys = if has_refw_x(p) {
        super::btrefw::refw_keys_x(p, REFW_KEYS)
    } else {
        Vec::new()
    };
    if keys.len() > u32::MAX as usize - tab {
        return None;
    }
    let tc = keys.len();
    let ghost lits0 = lits@;
    let mut i: usize = 0;
    while i < tc
        invariant
            i <= tc == keys@.len(),
            tab == lits0.len(),
            lits@.len() == tab + i,
            forall|j: int| 0 <= j < tab ==> #[trigger] lits@[j] == lits0[j],
            forall|j: int| 0 <= j < keys@.len() ==> super::btrefw::wkey(#[trigger] keys@[j]),
        decreases tc - i,
    {
        lits.push(enc_x(keys[i]));
        i += 1;
    }
    let mut j: usize = 0;
    while j < n
        invariant
            *p == p0,
            n == p0.insts@.len(),
            j <= n,
            insts@.len() == n,
            tab == wtab(p0),
            tc + tab <= u32::MAX,
            lits@.len() == tab + tc,
            forall|i: int| 0 <= i < j ==> #[trigger] insts@[i] == wview_inst(p0, i, tc as int),
            forall|i: int| j <= i < n ==> #[trigger] insts@[i] == wview_inst0(p0, i),
        decreases n - j,
    {
        let kept = j > 0 && matches!(p.insts[j - 1], Inst::RepeatOne { .. } | Inst::LookStart { .. });
        match p.insts[j] {
            Inst::Backref { group, caseless: true } => {
                if !kept {
                    insts.set(j, Inst::BackrefWide { group, first: tab as u32, count: tc as u32, extra: p.extra_options });
                }
            },
            // BT-refc (#2201): a reference with its own case options, the
            // view's `BackrefWide` under them.
            Inst::BackrefCaseless { group, extra } => {
                if !kept {
                    insts.set(j, Inst::BackrefWide { group, first: tab as u32, count: tc as u32, extra });
                }
            },
            // BT-wany: a lone `.` (`spec_wview::wany_item`).
            Inst::Any => {
                if !kept {
                    insts.set(j, Inst::AnyWide { nl: false });
                }
            },
            Inst::AnyNotNewline => {
                if !kept && matches!(p.newline, crate::vm::prog::Newline::Lf | crate::vm::prog::Newline::Cr) {
                    insts.set(j, Inst::AnyWide { nl: true });
                }
            },
            // BT-R-utf (#1784): a UTF `\R` (`spec_wview::nlw_item`), lone
            // or a repeat's item (BT-R-rep-utf, #1783).
            Inst::AnyNewline => {
                if !(j > 0 && matches!(p.insts[j - 1], Inst::LookStart { .. })) && p.utf {
                    insts.set(j, Inst::NlWide);
                }
            },
            // BT-propw: a lone `\p`, or a possessive repeat's (S2b,
            // `spec_wview::propw_item`).
            Inst::Prop { prop, negated } => {
                let rkept = j > 0 && match p.insts[j - 1] {
                    Inst::LookStart { .. } => true,
                    Inst::RepeatOne { mode, .. } => !matches!(mode, crate::vm::prog::RepeatMode::Possessive),
                    _ => false,
                };
                if !rkept {
                    insts.set(j, Inst::PropWide { prop, negated });
                }
            },
            // BT-propc (#2263): a one-property class, lone or a possessive
            // repeat's, as the `PropWide` it is in UTF mode
            // (`spec_wview::propc_item`).
            Inst::Class(ci) => {
                let rkept = j > 0 && match p.insts[j - 1] {
                    Inst::LookStart { .. } => true,
                    Inst::RepeatOne { mode, .. } => !matches!(mode, crate::vm::prog::RepeatMode::Possessive),
                    _ => false,
                };
                if !rkept {
                    if let Some(pw) = propc_x(p, ci) {
                        insts.set(j, pw);
                    }
                }
            },
            _ => {},
        }
        j += 1;
    }
    Some((insts, lits))
}

/// BT-propc (#2263): the `PropWide` the class `i` of `p` is in UTF mode
/// (`spec_propw::propc_of`), where it is one (`spec_propw::propc_ok`): no
/// ranges, one property item, and every bitmap member passing that item
/// (each of the 256 bits read with the VM's own test,
/// `btprop::prop_unit_x`); or (BT-propc-none, #2286) no item, negated,
/// the one range 256 to 0x10FFFF and every bit set
/// (`spec_propw::propc_none`), as `\P{Any}`.
fn propc_x(p: &Program<u8>, i: u32) -> (r: Option<Inst>)
    ensures
        r == (if propc_ok(*p, i as int) {
            Some(propc_of(*p, i as int))
        } else {
            None::<Inst>
        }),
{
    if i as usize >= p.classes.len() {
        return None;
    }
    let c = &p.classes[i as usize];
    // BT-propc-none (#2286): no item, negated, the one range 256 to
    // 0x10FFFF and every bit set, a class that matches no character in
    // UTF mode (`spec_propw::propc_none`), is `\P{Any}`.
    if c.props.len() == 0 {
        if !c.negated || c.ranges.len() != 1 || c.ranges[0].0 != 256 || c.ranges[0].1 != 0x10ffff {
            return None;
        }
        let mut u: u32 = 0;
        while u < 256
            invariant
                u <= 256,
                c == p.classes@[i as int],
                c.props@.len() == 0 && c.negated && c.ranges@.len() == 1,
                c.ranges@[0] == (256u32, 0x10ffffu32),
                forall|x: u32| x < u ==> #[trigger] c.has_bit(x),
            decreases 256 - u,
        {
            if !c.bit(u) {
                return None;
            }
            u += 1;
        }
        return Some(
            Inst::PropWide { prop: crate::vm::prog::Property { kind: crate::vm::prog::PropKind::Any, value: 0 }, negated: true },
        );
    }
    if c.ranges.len() != 0 || c.props.len() != 1 {
        return None;
    }
    let cp = c.props[0];
    proof {
        reveal(crate::vm::spec_prop::prop_local);
        reveal(crate::vm::spec_prop::prop_ok);
    }
    if !crate::vm::unicode::operand_known(cp.prop) {
        return None;
    }
    let mut u: u32 = 0;
    while u < 256
        invariant
            u <= 256,
            c == p.classes@[i as int],
            c.props@.len() == 1,
            cp == c.props@[0],
            super::btprop::prop_item(Inst::Prop { prop: cp.prop, negated: cp.negated }),
            forall|x: u32| x < u && #[trigger] c.has_bit(x) ==> crate::vm::spec_prop::prop_char(cp.prop, cp.negated, x),
        decreases 256 - u,
    {
        if c.bit(u) && !super::btprop::prop_unit_x(cp.prop, cp.negated, u) {
            return None;
        }
        u += 1;
    }
    Some(Inst::PropWide { prop: cp.prop, negated: cp.negated != c.negated })
}

/// The view's instruction at `k` but at a caseless `Backref`, which it
/// keeps (`wview_parts`' first pass).
pub(crate) open spec fn wview_inst0(p: Program<u8>, k: int) -> Inst {
    if wide_item(p, k) {
        Inst::LiteralAlt { first: wfirst(p, k) as u32, count: wcount(p, k) as u32 }
    } else {
        p.insts@[k]
    }
}

/// At most this many keys in the compare's table (BT-refu-wide): each
/// is a few words of code per backreference.
const REFW_KEYS: usize = 64;

/// Whether `p` holds a caseless `Backref` or a `BackrefCaseless` (the
/// view's `BackrefWide`).
fn has_refw_x(p: &Program<u8>) -> bool {
    let mut k: usize = 0;
    while k < p.insts.len()
        decreases p.insts@.len() - k,
    {
        if matches!(p.insts[k], Inst::Backref { caseless: true, .. } | Inst::BackrefCaseless { .. }) {
            return true;
        }
        k += 1;
    }
    false
}

/// A copy of each of `v`'s runs; `None` when memory runs out.
fn copy_vecs_x<T: Copy>(v: &Vec<Vec<T>>) -> (r: Option<Vec<Vec<T>>>)
    ensures
        r matches Some(w) ==> w@.len() == v@.len() && forall|i: int| 0 <= i < v@.len() ==> (#[trigger] w@[i])@ == v@[i]@,
{
    let mut w: Vec<Vec<T>> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v@.len(),
            w@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] w@[j])@ == v@[j]@,
        decreases v@.len() - i,
    {
        let x = copy_vec(v[i].as_slice())?;
        w.push(x);
        i += 1;
    }
    Some(w)
}

/// The wide view of `p` as a program of its own (option b, #1825): its
/// instructions and literals [`wview_parts`]', every other field a copy
/// of `p`'s, equal by its views ([`wcopy`]), so that its state model run
/// is `p`'s (`spec_wview::lemma_wcopy_run`). `None` where the view's
/// literal indices do not fit a `u32` or memory runs out.
pub(crate) fn wview_copy(p: &Program<u8>) -> (r: Option<Program<u8>>)
    requires
        crate::vm::verify::wf_ranges(p),
    ensures
        r matches Some(w) ==> wcopy(*p, w),
{
    let (insts, literals) = wview_parts(p)?;
    let mut names: Vec<GroupName<u8>> = Vec::new();
    let mut i: usize = 0;
    while i < p.names.len()
        invariant
            i <= p.names@.len(),
            names@.len() == i,
            forall|j: int|
                0 <= j < i ==> (#[trigger] names@[j]).name@ == p.names@[j].name@ && names@[j].group == p.names@[j].group,
        decreases p.names@.len() - i,
    {
        let name = copy_vec(p.names[i].name.as_slice())?;
        names.push(GroupName { name, group: p.names[i].group });
        i += 1;
    }
    let mut classes: Vec<Class> = Vec::new();
    let mut i: usize = 0;
    while i < p.classes.len()
        invariant
            i <= p.classes@.len(),
            classes@.len() == i,
            forall|j: int| 0 <= j < i ==> same_class(#[trigger] classes@[j], p.classes@[j]),
        decreases p.classes@.len() - i,
    {
        let c = &p.classes[i];
        let ranges = copy_vec(c.ranges.as_slice())?;
        let props = copy_vec(c.props.as_slice())?;
        classes.push(Class { bits: c.bits, ranges, props, negated: c.negated, in_place: c.in_place, class_op: c.class_op });
        i += 1;
    }
    let mut callouts: Vec<CalloutPoint<u8>> = Vec::new();
    let mut i: usize = 0;
    while i < p.callouts.len()
        invariant
            i <= p.callouts@.len(),
            callouts@.len() == i,
            forall|j: int| 0 <= j < i ==> same_callout(#[trigger] callouts@[j], p.callouts@[j]),
        decreases p.callouts@.len() - i,
    {
        let c = &p.callouts[i];
        let string = match &c.string {
            Some(s) => Some(copy_vec(s.as_slice())?),
            None => None,
        };
        callouts.push(
            CalloutPoint {
                number: c.number,
                string,
                string_offset: c.string_offset,
                pattern_position: c.pattern_position,
                next_item_length: c.next_item_length,
            },
        );
        i += 1;
    }
    let lists = copy_vecs_x(&p.lists)?;
    let sets = copy_vecs_x(&p.sets)?;
    let verb_names = copy_vecs_x(&p.verb_names)?;
    Some(
        Program {
            insts,
            captures: p.captures,
            regs: p.regs,
            names,
            classes,
            literals,
            lists,
            sets,
            verb_names,
            callouts,
            utf: p.utf,
            ucp: p.ucp,
            newline: p.newline,
            bsr: p.bsr,
            compile_options: p.compile_options,
            extra_options: p.extra_options,
            tables: p.tables.copy(),
        },
    )
}

// ---- The route (option b, #1825) ----

/// What `btemit::emit` needs of a program, which `verify::wf_ranges`
/// gives of every verified one: its sizes and side tables, the last
/// instruction's targets ([`last_ok`]) and no fall past the end; not
/// `verify::inst_ok` at each instruction, which refuses the code program
/// of a wide view ([`wview_copy`]) at its `LiteralAlt`s. (A quantifier
/// over `inst_ok` here moved an unrelated function's rlimit share,
/// `compile::Compiler::repeat_one`, from 53.9% to 65.4%.)
pub(crate) open spec fn wf_ranges_w(p: &Program<u8>) -> bool {
    &&& p.insts@.len() > 0
    &&& p.insts@.len() <= usize::MAX
    &&& p.captures <= crate::vm::verify::MAX_CAPTURES
    &&& crate::vm::verify::tables_ok(p)
    &&& last_ok(p)
    &&& forall|pc: int|
        0 <= pc < p.insts@.len() && crate::vm::verify::can_fall_through(#[trigger] p.insts@[pc]) ==> pc + 1
            < p.insts@.len()
}

/// The last instruction's targets are in the program: what
/// `btemit::lemma_no_fall` reads of `verify::inst_ok`.
pub(crate) open spec fn last_ok(p: &Program<u8>) -> bool {
    let k = p.insts@.len() - 1;
    &&& p.insts@[k] matches Inst::Split { first, .. } ==> (first as int) < p.insts@.len()
    &&& p.insts@[k] matches Inst::Jump(t) ==> (t as int) < p.insts@.len()
}

/// A copy of the wide view of a well-formed program is one
/// [`wf_ranges_w`] holds of: the side tables equal by their views
/// (`same_parts`), the last instruction `p`'s or a wide item's
/// `LiteralAlt`, which falls through where the item did.
pub(crate) proof fn lemma_wf_copy(p: Program<u8>, w: Program<u8>)
    requires
        wcopy(p, w),
        crate::vm::verify::wf_ranges(&p),
    ensures
        wf_ranges_w(&w),
{
    let n = p.insts@.len() as int;
    // The last instruction's targets (`last_ok`): `p`'s, or a wide item's
    // `LiteralAlt`, which has none.
    let k = n - 1;
    assert(crate::vm::verify::inst_ok(&p, k));
    assert(w.insts@[k] == wview_inst(p, k, w.literals@.len() - crate::vm::spec_wview::wtab(p)));
    assert forall|pc: int|
        0 <= pc < n && crate::vm::verify::can_fall_through(#[trigger] w.insts@[pc]) implies pc + 1 < n by {
        assert(w.insts@[pc] == wview_inst(p, pc, w.literals@.len() - crate::vm::spec_wview::wtab(p)));
        assert(crate::vm::verify::can_fall_through(p.insts@[pc]));
    }
    assert(crate::vm::verify::tables_ok(&w)) by {
        assert forall|k: int, j: int| 0 <= k < w.classes@.len() && 0 <= j < w.classes@[k].ranges@.len() implies {
            let r = #[trigger] w.classes@[k].ranges@[j];
            r.0 <= r.1
        } by {
            assert(same_class(w.classes@[k], p.classes@[k]));
            assert(w.classes@[k].ranges@[j] == p.classes@[k].ranges@[j]);
        }
        assert forall|k: int| 0 <= k < w.lists@.len() implies (#[trigger] w.lists@[k])@.len() > 0 by {
            assert(w.lists@[k]@ == p.lists@[k]@);
        }
        assert forall|k: int| 0 <= k < w.names@.len() implies 1 <= (#[trigger] w.names@[k]).group <= w.captures by {
            assert(w.names@[k].group == p.names@[k].group);
        }
    }
}

/// The code program for `p`'s wide items (option b, #1825): the copy of
/// its wide view ([`wview_copy`]) for a UTF program compiled without
/// `PCRE2_MATCH_INVALID_UTF` (whose search is never lazy, so no cut is
/// asked of its code, `btutf::lazy_cut`), with no verb or other
/// instruction that makes it not `plain_nl` but conditions on the capture
/// state and counted groups (`spec_wview::wcv`, [`wcv_x`],
/// BT-refu-wide-cv, #1924), no lookaround or atomic
/// group, no duplicate-name backreference (a `Backref` the view takes,
/// caseless as a `BackrefWide`, BT-refu-wide), no `LiteralAlt` and its
/// literals its own:
/// then the copy's run is `p`'s (`spec_wview::lemma_wcopy_run`, and
/// `lemma_wcopy_run_cv` over `vm_run_cv`). `None`
/// for any other program, where the copy cannot be had, or where a near
/// miss of the copy's code would bail ([`refw_bails_x`]).
pub(crate) fn wview_route(p: &Program<u8>) -> (r: Option<Program<u8>>)
    requires
        crate::vm::verify::wf_ranges(p),
    ensures
        r matches Some(w) ==> wcopy(*p, w) && wview_premises(*p) && crate::vm::spec_wview::wcv(*p)
            && !super::btutf::lazy_cut(*p),
{
    if !p.utf || p.compile_options & crate::options::MATCH_INVALID_UTF != 0 || !wcv_x(p) {
        return None;
    }
    let plain = klook_plain_x(p);
    let n = p.insts.len();
    let mut k: usize = 0;
    while k < n
        invariant
            n == p.insts@.len(),
            k <= n,
            plain == crate::vm::spec_wview::klook_plain(*p),
            forall|j: int|
                0 <= j < k ==> !(#[trigger] p.insts@[j] is AtomicStart) && !(p.insts@[j] is AtomicEnd) && (
                p.insts@[j] is LookStart ==> crate::vm::spec_wview::klook_pre(*p, j + 1)) && !(p.insts@[j] is BackrefList) && !(
                p.insts@[j] is LiteralAlt) && !(p.insts@[j] is BackrefWide) && (p.insts@[j] matches Inst::Literal(i) ==> (i as int)
                < p.literals@.len()),
        decreases n - k,
    {
        match p.insts[k] {
            // K-look: a one-step lookahead whose body is a wide caseless
            // pair, which the view takes (`spec_wview::klook_at`): after a
            // `LookStart`, `wide_members_x` takes only `klook_pre`'s pair.
            Inst::LookStart { .. } => {
                if k + 1 >= n || wide_members_x(p, k + 1, plain).is_none() {
                    return None;
                }
            },
            Inst::AtomicStart | Inst::AtomicEnd | Inst::BackrefList { .. } | Inst::LiteralAlt { .. }
            | Inst::BackrefWide { .. } => {
                return None;
            },
            Inst::Literal(i) => {
                if i as usize >= p.literals.len() {
                    return None;
                }
            },
            _ => {},
        }
        k += 1;
    }
    proof {
        assert(crate::vm::spec::no_group(*p)) by {
            assert forall|j: int| 0 <= j < p.insts@.len() implies !(#[trigger] p.insts@[j] is AtomicStart) && !(
            p.insts@[j] is AtomicEnd) && !crate::vm::spec::look_g_at(*p, j) && !crate::vm::spec_napl::look_n_at(*p, j)
                && !crate::vm::spec_vlb::look_v_at(*p, j) && !crate::vm::spec_scs::scs_at(*p, j) by {
                if p.insts@[j] is LookStart {
                    assert(crate::vm::spec_wview::klook_pre(*p, j + 1));
                    assert(crate::vm::spec::look1_at(*p, j));
                }
            }
        }
    }
    let w = wview_copy(p)?;
    if refw_bails_x(&w) {
        return None;
    }
    // A condition's or a counted group's program (BT-refu-wide-cv, #1924)
    // skips `vm::bt::attempt_in`'s start-unit route for a view's plan; its
    // bails are profiled only by #1945's window (`Bt::looks`, which
    // `has_look` sets for `Cond`, `Repeat` and `NullCheck`), which turns
    // the code off after a window of mostly bailing runs. A view whose
    // local items bail keeps the VM rather than pay that window
    // ([`cv_bails_x`]).
    if crate::vm::bt::has_verb(p) && cv_bails_x(&w) {
        return None;
    }
    Some(w)
}

/// A route, not a proof (BT-refu-wide-cv, #1924): whether the view `w`
/// holds an item whose code bails at a unit at or above 0x80: a local
/// item (`btvalidate::item_ok_x`) that is a repeat's item or is not
/// narrow (`btnarrow::narrow_x`), but not a greedy or possessive
/// repeat's wide literal ([`rlit_item_x`], BT-rep-lit-2a, #2018:
/// `(?i:(\x{10a}))?(?(1)\x{20ac}*|b)z` is native). Without a `BackrefWide`
/// ([`refw_bails_x`] then says no), `(\x{10a}[^x]){2,3}z` over
/// `ĊéĊé...` would run the code, bail at `é` and run the attempt again
/// on the VM at each start until the profile's window turned the code
/// off. (A lone `.` there is an `AnyWide` since BT-wany, #1971: not a
/// local item, and it decodes `é` rather than bail, so
/// `(\x{10a}.){2,3}z` is taken.) Other code that can bail (a
/// case-sensitive `Backref`'s loop, a word boundary's or a multiline
/// `^`'s probe) is not counted here and is left to that profile.
fn cv_bails_x(w: &Program<u8>) -> bool {
    let n = w.insts.len();
    let mut k: usize = 0;
    while k < n
        invariant
            n == w.insts@.len(),
            k <= n,
        decreases n - k,
    {
        let rep = k > 0 && matches!(w.insts[k - 1], Inst::RepeatOne { .. });
        if super::btvalidate::item_ok_x(w, w.insts[k], true) && (rep || !super::btnarrow::narrow_x(w, &w.insts[k]))
            && !rlit_item_x(w, k)
        {
            return true;
        }
        k += 1;
    }
    false
}

/// A route, not a proof (BT-rep-lit-2a, #2018): whether the item at `k`
/// is the `Literal` of a greedy or possessive `RepeatOne` that
/// `btreplit::rlit_scan_x` takes. Since BT-rep-lit (#2002) its code
/// (`btreplit::rlit_insns`) compares the literal's units, each at or
/// above 0x80, without a bail compare: at a wide unit it fails or
/// matches, never bails, so [`refw_bails_x`] and [`cv_bails_x`] do not
/// count it. A lazy repeat's item still counts: `bt_scan` takes no lazy
/// repeat of a literal. So does a repeat of a caseless wide character
/// (`\x{20ac}*` under `CASELESS` is a `RepeatOne` over
/// `CharCaseless(0x20ac, 0x20ac)`, whose code keeps the bail compare).
fn rlit_item_x(w: &Program<u8>, k: usize) -> bool
    requires
        k < w.insts@.len(),
{
    k > 0 && matches!(w.insts[k - 1], Inst::RepeatOne { .. }) && matches!(w.insts[k], Inst::Literal(_))
        && super::btreplit::rlit_scan_x(w, k - 1)
}

/// Whether `p` is [`crate::vm::spec_wview::wcv`] (BT-refu-wide-cv, #1924):
/// `vm::bt::has_verb`'s test but for conditions on the capture state and
/// counted groups' tests and empty-iteration checks, whose runs the view
/// keeps (`spec_wview::lemma_wcopy_run_cv`).
pub(crate) fn wcv_x(p: &Program<u8>) -> (r: bool)
    ensures
        r == crate::vm::spec_wview::wcv(*p),
{
    let mut k = 0;
    while k < p.insts.len()
        invariant
            k <= p.insts@.len(),
            forall|j: int| 0 <= j < k ==> #[trigger] crate::vm::spec::verb_kind(*p, j) is None,
            forall|j: int| 0 <= j < k ==> !crate::vm::spec::recurse_inst(#[trigger] p.insts@[j]),
            forall|j: int| 0 <= j < k ==> !#[trigger] crate::vm::spec::accept_at(*p, j),
            // BT-R-utf (#1784): a `\R` only in UTF mode and no lookaround's
            // body (`spec_wview::nl_lone`; BT-R-rep-utf: a repeat's too).
            forall|j: int|
                0 <= j < k && #[trigger] p.insts@[j] is AnyNewline ==> p.utf && (j == 0 || !(p.insts@[j - 1] is LookStart)),
            forall|j: int| 0 <= j < k ==> !(#[trigger] p.insts@[j] is ScriptRun) && !(p.insts@[j] is ExtGrapheme),
        decreases p.insts@.len() - k,
    {
        if super::btscope::verb_kind_x(p, k) != 0 || matches!(p.insts[k], Inst::Recurse { .. } | Inst::GroupEnd { .. }) {
            return false;
        }
        if matches!(p.insts[k], Inst::AnyNewline) && (!p.utf || (k > 0 && matches!(p.insts[k - 1], Inst::LookStart { .. }))) {
            return false;
        }
        if matches!(p.insts[k], Inst::ScriptRun { .. } | Inst::ExtGrapheme) {
            proof {
                assert(crate::vm::spec::sr_at(*p, k as int) || crate::vm::spec::xg_at(*p, k as int));
            }
            return false;
        }
        if super::btenc::accept_x(p, k) {
            return false;
        }
        k += 1;
    }
    !(super::btenc::has_look_c_x(p) || crate::vm::spec_napl::has_na_x(p) || crate::vm::spec_nl::has_co_x(p))
}

/// A route, not a proof (BT-refu-wide, #1825; the view's analogue of
/// `vm::bt::any_no_unit_x`): whether the view `w` holds a `BackrefWide`,
/// a local item (`btvalidate::item_ok_x`, whose code in UTF mode bails at
/// every unit at or above 0x80 it reads) and a choice (a `Split`, a
/// `Repeat` or a `RepeatOne`). Then an attempt where a wide item fails
/// at a wide character backtracks to a local item at the same unit, or a
/// repeat's item runs into it, and bails: a near miss reruns on the VM,
/// #1721's cost (`(\x{10a}|a)b\1`, `(a\x{10a}b|ab)\1`: +17% to +156%
/// per call against the VM alone). [`wview_route`] refuses such a view,
/// so the program keeps the VM, as before BT-refu-wide. It also refuses
/// a view with a local item after a `BackrefWide`: without a choice that
/// item meets a wide unit only after the wide items matched
/// (`(\x{2c65}\x{2c65})\1Y` on a long wide run with one `Y`), but then
/// every attempt bails there, +31% to +32% per call against the VM
/// alone. Local items before the first `BackrefWide` (`(ΣΆΜΟΣ) \1`)
/// stay: the backreference ends the attempt's reads. A narrow lone item
/// (`btnarrow::narrow_x`: ASCII members only) counts for neither clause:
/// its code fails, not bails, at a wide unit (BT-narrow, #1936), so
/// `(\x{2c65}\x{2c65})\1Y` is native. A repeat's item still counts: its
/// code keeps the bail compare; but a greedy or possessive repeat of a
/// wide literal ([`rlit_item_x`], BT-rep-lit-2a, #2018) has none and
/// counts for neither, so caseless `(\x{10a})(?-i:\x{20ac}*)\1` is
/// native. (Caseless `\x{20ac}*` is a repeat of a `CharCaseless`, not
/// of a literal, and still counts.)
fn refw_bails_x(w: &Program<u8>) -> bool {
    let (mut refw, mut local, mut choice, mut late) = (false, false, false, false);
    let n = w.insts.len();
    let mut k: usize = 0;
    while k < n
        invariant
            n == w.insts@.len(),
            k <= n,
        decreases n - k,
    {
        match w.insts[k] {
            Inst::BackrefWide { .. } => {
                refw = true;
            },
            Inst::Split { .. } | Inst::Repeat { .. } | Inst::RepeatOne { .. } => {
                choice = true;
            },
            _ => {
                // A narrow lone item fails, not bails, at a wide unit
                // (BT-narrow, #1936); a repeat's item still bails there.
                let rep = k > 0 && matches!(w.insts[k - 1], Inst::RepeatOne { .. });
                // A repeated wide literal's code has no bail compare
                // (BT-rep-lit-2a, #2018: [`rlit_item_x`]).
                if super::btvalidate::item_ok_x(w, w.insts[k], true) && (rep || !super::btnarrow::narrow_x(w, &w.insts[k]))
                    && !rlit_item_x(w, k)
                {
                    local = true;
                    if refw {
                        late = true;
                    }
                }
            },
        }
        k += 1;
    }
    refw && (late || (local && choice))
}

/// A route, not a proof (BT-ref-tk, #2095): a UTF program under
/// `PCRE2_EXTRA_TURKISH_CASING` with a caseless `Backref`. Layer 1's own
/// caseless backreference refuses Turkish casing (`btutf::refu_ascii`),
/// so such a program gets code only through its wide view, whose
/// `BackrefWide` compares `I` and `i` through their Turkish classes
/// (`btrefw::refw_walk`). So too a UTF program with a `BackrefCaseless`
/// (BT-refc, #2201), which layer 1 refuses and the view gives as a
/// `BackrefWide` under its own case options.
pub(crate) fn tk_ref_x(p: &Program<u8>) -> bool {
    p.utf && (p.extra_options & crate::options::EXTRA_TURKISH_CASING != 0 && has_refw_x(p) || has_refc_x(p))
}

/// Whether `p` holds a `BackrefCaseless` (BT-refc, #2201).
fn has_refc_x(p: &Program<u8>) -> bool {
    let mut k: usize = 0;
    while k < p.insts.len()
        decreases p.insts@.len() - k,
    {
        if matches!(p.insts[k], Inst::BackrefCaseless { .. }) {
            return true;
        }
        k += 1;
    }
    false
}

/// A route, not a proof: whether `p` holds a wide caseless item the view
/// takes (`spec_wview::wide_item`), for `vm::bt::make` to try the view's
/// copy where the program's own code would bail at each wide character;
/// or a caseless `Backref` under Turkish casing ([`tk_ref_x`]), which
/// only the view's code takes.
pub(crate) fn has_wide_x(p: &Program<u8>) -> bool
    requires
        crate::vm::verify::wf_ranges(p),
{
    if tk_ref_x(p) {
        return true;
    }
    let plain = klook_plain_x(p);
    let n = p.insts.len();
    let mut k: usize = 0;
    while k < n
        invariant
            n == p.insts@.len(),
            k <= n,
            plain == crate::vm::spec_wview::klook_plain(*p),
        decreases n - k,
    {
        if wide_members_x(p, k, plain).is_some() {
            return true;
        }
        k += 1;
    }
    false
}
} // verus!

#[cfg(test)]
mod tests {
    use super::{enc_x, klook_plain_x, wide_members_x, wview_copy};
    use crate::options::{CASELESS, CompileOptions, UTF};
    use crate::regex::Regex;
    use crate::vm::prog::Inst;

    /// `enc_x` is `char::encode_utf8` for every scalar.
    #[test]
    fn enc_x_is_encode_utf8() {
        let mut buf = [0u8; 4];
        for c in (0u32..=0x10_FFFF).filter_map(char::from_u32) {
            assert_eq!(
                enc_x(c as u32),
                c.encode_utf8(&mut buf).as_bytes(),
                "U+{:04X}",
                c as u32
            );
        }
    }

    /// `wide_members_x` reads the members of the wide items of
    /// `bttests::wide_corpus`'s programs (11 items) and encodes each as
    /// `char::encode_utf8` does; it takes no repeat's item and no item
    /// with a member below U+0080.
    #[test]
    fn wide_members_x_encodes_the_members() {
        let corpus = [
            "(?i)\u{e9}",
            "(?i)a\u{e9}b",
            "(?i)(\u{e9}|\u{f6})x",
            "(?i)\u{b5}",
            "(?i)x(\u{3c3})y",
            "(?i)\u{c5}\u{c5}",
            "(?i)\u{23a}",
            "(?i)(\u{2c65})z",
            "(?i)y\u{e9}\u{e9}+x",
            "(?i)k\u{e9}s",
        ];
        let (mut items, mut members) = (0, 0);
        let mut buf = [0u8; 4];
        for pat in corpus {
            let re = Regex::new_tiered_up(
                pat.as_bytes(),
                &CompileOptions::with_options(UTF | CASELESS),
            )
            .unwrap();
            let p = re.program().vm().unwrap().as_program();
            for k in 0..p.insts.len() {
                let ms: Vec<u32> = match p.insts[k] {
                    Inst::CharCaseless(a, b) => vec![a, b],
                    Inst::CaselessSet(i) => p.sets[i as usize].clone(),
                    _ => {
                        assert!(
                            wide_members_x(p, k, klook_plain_x(p)).is_none(),
                            "{pat}: {k}"
                        );
                        continue;
                    }
                };
                let rep = k > 0
                    && matches!(
                        p.insts[k - 1],
                        Inst::RepeatOne { .. } | Inst::LookStart { .. }
                    );
                let wide = !rep && (1..=4).contains(&ms.len()) && ms.iter().all(|&m| m >= 0x80);
                let got = wide_members_x(p, k, klook_plain_x(p));
                assert_eq!(got.is_some(), wide, "{pat}: {k}: {ms:x?}");
                if let Some(v) = got {
                    items += 1;
                    assert_eq!(v.len(), ms.len());
                    for (e, &m) in v.iter().zip(&ms) {
                        members += 1;
                        let c = char::from_u32(m).unwrap();
                        assert_eq!(
                            e.as_slice(),
                            c.encode_utf8(&mut buf).as_bytes(),
                            "{pat}: U+{m:04X}"
                        );
                    }
                }
            }
        }
        // The corpus' 11, and `(?i)k\u{e9}s`'s é (its k and s sets have
        // ASCII members).
        assert_eq!(items, 12);
        assert!(members >= 22, "{members}");
    }

    /// `wview_copy` is the view as a program of its own: every field but
    /// the instructions and literals `p`'s, `p`'s literals first, and at
    /// each wide item a `LiteralAlt` over its members' encodings, `p`'s
    /// instruction elsewhere.
    #[test]
    fn wview_copy_is_the_view() {
        let mut buf = [0u8; 4];
        let mut items = 0;
        for pat in [
            "(?i)\u{e9}",
            "(?i)a\u{e9}b",
            "(?i)(\u{e9}|\u{f6})x",
            "(?i)x(\u{3c3})y",
            "(?i)\u{c5}\u{c5}",
            "(?i)y\u{e9}\u{e9}+x",
            "(?i)k\u{e9}s",
            "(?i)(?<n>\u{e9})[a-z](?C1)(?C\"s\")",
            "abc",
        ] {
            let re = Regex::new_tiered_up(
                pat.as_bytes(),
                &CompileOptions::with_options(UTF | CASELESS),
            )
            .unwrap();
            let p = re.program().vm().unwrap().as_program();
            let w = wview_copy(p).unwrap();
            let rest = crate::vm::prog::Program {
                insts: p.insts.clone(),
                literals: p.literals.clone(),
                ..w.clone()
            };
            assert!(rest == *p, "{pat}");
            assert_eq!(w.insts.len(), p.insts.len(), "{pat}");
            assert_eq!(w.literals[..p.literals.len()], p.literals[..], "{pat}");
            for k in 0..p.insts.len() {
                match (wide_members_x(p, k, klook_plain_x(p)), w.insts[k]) {
                    (Some(v), Inst::LiteralAlt { first, count }) => {
                        items += 1;
                        assert_eq!(count as usize, v.len(), "{pat}: {k}");
                        let ms: Vec<u32> = match p.insts[k] {
                            Inst::CharCaseless(a, b) => vec![a, b],
                            Inst::CaselessSet(i) => p.sets[i as usize].clone(),
                            ref i => panic!("{pat}: {k}: {i:?}"),
                        };
                        for (j, &m) in ms.iter().enumerate() {
                            let c = char::from_u32(m).unwrap();
                            assert_eq!(
                                w.literals[first as usize + j],
                                c.encode_utf8(&mut buf).as_bytes(),
                                "{pat}: {k}"
                            );
                        }
                    }
                    (None, i) => assert_eq!(i, p.insts[k], "{pat}: {k}"),
                    (Some(_), i) => panic!("{pat}: {k}: {i:?}"),
                }
            }
        }
        assert!(items >= 9, "{items}");
    }
}
