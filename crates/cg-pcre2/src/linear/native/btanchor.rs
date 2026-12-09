//! JS3' for the backtracking profile, the anchor and word-boundary
//! templates (BT-WB, docs/jit.md section 3.5): an
//! `Assert` and a `WordBoundary` (not UCP) step as the VM spec's state-model
//! run does, by `anchor_spec` and `boundary_spec`.
//!
//! - The probes ([`lemma_probe_at`], [`lemma_probe_before`]): the class of
//!   the unit at the position, or of the one before it, tested against a
//!   class set ([`lemma_cls`]); the position does not move.
//! - The templates ([`lemma_anchor`], [`lemma_wb`]): to their end where the
//!   anchor or the boundary holds, to the backtrack routine where not,
//!   writing only x9, x11, x15 and the flags. The newline unit's classes
//!   and the word units' are the program's (`btsim::sets_ok`: `\b` reads
//!   the program's own tables), and the block's words give the start
//!   offset, `NOTBOL`, `NOTEOL` and the floor (`btrun::call_words`).
//! - The step ([`lemma_body_look`]): one `vm_run_c` step, paid by its
//!   block's charge as a local item's is.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btenc::{B_FLOOR, B_NOTBOL, B_NOTEOL, B_OFFSET};
#[cfg(verus_keep_ghost)]
use super::btnative::{
    Nx, Way, at_back, at_body, at_head, back_t, lemma_body_code, lemma_charges, lemma_core_vars,
    lemma_moved_vars, pend, run_t, way_ok,
};
#[cfg(verus_keep_ghost)]
use super::btref::{lemma_s_addimm, lemma_s_ldrb};
#[cfg(verus_keep_ghost)]
use super::btrep::lemma_s_cbx;
#[cfg(verus_keep_ghost)]
use super::btrun::{
    call_words, kept29, lemma_at, lemma_bchk, lemma_chain, lemma_chain_len, lemma_s, lemma_s_bc,
    lemma_s_cbw, lemma_s_class, lemma_s_cmp21, lemma_s_cmpreg, lemma_s_ldr, lemma_s_unit,
    lemma_then, lemma_w32_flag, place, regs_ok, ut_mem,
};
#[cfg(verus_keep_ghost)]
use super::btsim::{
    BMem, Bm, BtLay, anchor_insns, anchor_len, b_to, b3_pc, bail_pc, bc, bchk, bk, body_insns,
    bt_code, cbw, cbx, chain_insns, cls_insns, cls_len, exec_b, falls, in_b, inst_ok, nl_unit,
    pa_len, pb_len, probe_at, probe_before, reads_nl, sets_ok, takes, unit_ok, wb_insns, wb_len,
    zed_insns, zed_len,
};
#[cfg(verus_keep_ghost)]
use super::check::{Cond, Insn, Mach, m64, w32};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split, lemma_rel26};
#[cfg(verus_keep_ghost)]
use crate::vm::prog::{Anchor, Inst, Newline, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    AttemptView, ChoiceC, Config, anchor_spec, boundary_char_before_spec, boundary_spec,
    char_at_spec, char_before_spec, final_newline_spec, moved, newline_at_spec, split_unit_spec,
    vm_back_cs, vm_rep_cs, vm_run_cs, was_newline_spec, word_spec,
};

verus! {

broadcast use super::btsim::lemma_bchk_len, super::btsim::lemma_bk, super::btsim::lemma_vs_len;

// ---- Steps ----

/// `sub xD, xN, #imm` from a value at least `imm`.
proof fn lemma_s_subimm(is: Seq<Insn>, c: Bm, mem: BMem, d: u32, n: u32, imm: u32)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == (Insn::SubImm { d, n, imm }),
        imm <= c.m.x[n as int] < m64(),
    ensures
        exec_b(is, c, mem, 1) == Some(
            Bm { m: Mach { x: c.m.x.update(d as int, c.m.x[n as int] - imm), pc: c.m.pc + 1, ..c.m }, ..c },
        ),
{
    lemma_s(is, c, mem, Insn::SubImm { d, n, imm });
    reveal(super::check::step_bt);
    vstd::arithmetic::div_mod::lemma_small_mod((c.m.x[n as int] - imm) as nat, m64() as nat);
}

/// What an anchor's or a word boundary's template writes: x9, x11, x15
/// and the flags.
pub(crate) open spec fn kept_look(d: Bm, c: Bm) -> bool {
    &&& regs_ok(d.m)
    &&& forall|r: int| 0 <= r < 32 && r != 9 && r != 11 && r != 15 ==> #[trigger] d.m.x[r] == c.m.x[r]
    &&& d.blk == c.blk
    &&& d.fr == c.fr
}

/// A class test's words ([`cls_len`]).
pub(crate) proof fn lemma_cls_len(pc: int, ins: Seq<bool>, n: int, yes: int, no: int)
    requires
        0 <= n,
    ensures
        cls_insns(pc, ins, n, yes, no).len() == cls_len(ins, n),
{
    let take = takes(ins, n);
    let to = if take {
        yes
    } else {
        no
    };
    lemma_chain_len(pc, ins, take, 0, n, to);
}

/// The class test at `pc` ([`cls_insns`]) with a class below `n` in x9:
/// to `yes` when it is in `ins`, else to `no`, writing only the flags.
pub(crate) proof fn lemma_cls(is: Seq<Insn>, c: Bm, mem: BMem, pc: int, ins: Seq<bool>, n: int, yes: int, no: int) -> (r: (
    nat,
    Bm,
))
    requires
        at_code(is, pc, cls_insns(pc, ins, n, yes, no)),
        c.m.pc == pc,
        regs_ok(c.m),
        1 <= n <= 256,
        ins.len() == n,
        0 <= c.m.x[9] < n,
        place(pc),
        place(pc + cls_len(ins, n)),
        place(yes),
        place(no),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.m.pc == if ins[c.m.x[9]] {
            yes
        } else {
            no
        },
        kept29(r.1, c),
        r.1.m.x[2] == c.m.x[2],
        // BT-scs: x1 is kept up to the landing (main's (A); #2047).
        super::btscs::x1_kept(is, c, mem, r.0),
{
    let take = takes(ins, n);
    let to = if take {
        yes
    } else {
        no
    };
    let other = if take {
        no
    } else {
        yes
    };
    let ch = chain_insns(pc, ins, take, 0, n, to);
    lemma_chain_len(pc, ins, take, 0, n, to);
    lemma_cls_len(pc, ins, n, yes, no);
    let at = pc + ch.len();
    assert(cls_insns(pc, ins, n, yes, no) == ch + seq![b_to(at, other)]);
    lemma_at_code_split(is, pc, ch, seq![b_to(at, other)]);
    lemma_at(is, at, seq![b_to(at, other)], 0);
    lemma_chain(is, c, mem, pc, ins, take, 0, n, to);
    let w = c.m.x[9];
    let x2 = c.m.x[2];
    if ins[w] == take {
        assert(super::btscs::reach29x(is, c, mem, to, x2));
    } else {
        assert(super::btscs::reach29x(is, c, mem, at, x2));
        lemma_rel26(at, other);
        super::btscs::lemma_reach_bx(is, c, mem, at, other);
        assert(super::btscs::reach29x(is, c, mem, other, x2));
    }
    let dest = if ins[w] {
        yes
    } else {
        no
    };
    assert(super::btscs::reach29x(is, c, mem, dest, x2));
    let k = choose|k: nat|
        #[trigger] exec_b(is, c, mem, k) matches Some(d) && d.m.pc == dest && d.m.x[2] == x2 && kept29(d, c)
            && super::btscs::x1_kept(is, c, mem, k);
    (k, exec_b(is, c, mem, k)->0)
}

/// The probe at `q` ([`probe_at`]): to `end` at the window's end, to the
/// bail exit at a unit of the bail class (`n - 1`, with `bb`), else to
/// `yes` or `no` as the unit's class is in `ins`, the position kept.
pub(crate) proof fn lemma_probe_at(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    q: int,
    ins: Seq<bool>,
    n: int,
    bb: bool,
    end: int,
    yes: int,
    no: int,
) -> (r: (nat, Bm))
    requires
        at_code(is, q, probe_at(q, ins, n, bb, end, yes, no)),
        c.m.pc == q,
        ut_mem(c, mem, n),
        1 <= n <= 256,
        ins.len() == n,
        place(q),
        place(q + pa_len(ins, n, bb)),
        place(end),
        place(yes),
        place(no),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.m.pc == if c.m.x[2] >= c.m.x[1] {
            end
        } else if bb && mem.cls[mem.subj[c.m.x[2]] as int] as int == n - 1 {
            b3_pc()
        } else if ins[mem.cls[mem.subj[c.m.x[2]] as int] as int] {
            yes
        } else {
            no
        },
        kept_look(r.1, c),
        // BT-scs: x1 is kept up to the landing (main's (A); #2047).
        super::btscs::x1_kept(is, c, mem, r.0),
{
    let x = c.m.x;
    let hd = seq![
        Insn::CmpX2X1,
        bc(q + 1, Cond::Hs, end),
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::LdrbTable { t: 9, b: 5 },
    ];
    reveal(probe_at);
    let bk_ = bchk(q + 4, n, bb);
    let ct = cls_insns(q + 4 + bk(bb), ins, n, yes, no);
    assert(probe_at(q, ins, n, bb, end, yes, no) == hd + bk_ + ct);
    lemma_at_code_split(is, q, hd + bk_, ct);
    lemma_at_code_split(is, q, hd, bk_);
    lemma_cls_len(q + 4 + bk(bb), ins, n, yes, no);
    lemma_at(is, q, hd, 0);
    lemma_at(is, q, hd, 1);
    lemma_s_cmp21(is, c, mem);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_bc(is, c1, mem, Cond::Hs, end);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    super::btscs::lemma_x1_more(is, c, mem, 1, c1);
    if x[2] >= x[1] {
        return (2, c2);
    }
    lemma_at(is, q, hd, 2);
    lemma_at(is, q, hd, 3);
    lemma_s_unit(is, c2, mem);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_s_class(is, c3, mem);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    lemma_then(is, c, c3, c4, mem, 3, 1);
    super::btscs::lemma_x1_more(is, c, mem, 2, c2);
    super::btscs::lemma_x1_more(is, c, mem, 3, c3);
    assert(c4.m.x[9] == mem.cls[mem.subj[x[2]] as int] as int);
    let (jb, c5) = lemma_bchk(is, c4, mem, n, bb);
    lemma_then(is, c, c4, c5, mem, 4, jb);
    super::btscs::lemma_x1_then(is, c, c4, mem, 4, jb);
    if bb && c4.m.x[9] == n - 1 {
        assert forall|r: int| 0 <= r < 32 && r != 9 && r != 11 && r != 15 implies #[trigger] c5.m.x[r] == c.m.x[r] by {}
        return (4 + jb, c5);
    }
    let (j, d) = lemma_cls(is, c5, mem, q + 4 + bk(bb), ins, n, yes, no);
    lemma_then(is, c, c5, d, mem, 4 + jb, j);
    super::btscs::lemma_x1_then(is, c, c5, mem, 4 + jb, j);
    assert forall|r: int| 0 <= r < 32 && r != 9 && r != 11 && r != 15 implies #[trigger] d.m.x[r] == c.m.x[r] by {
        assert(d.m.x[r] == c5.m.x[r]);
    }
    (4 + jb + j, d)
}

/// The probe before the position at `q` ([`probe_before`]), the position
/// past 0: to the bail exit when the unit before it is of the bail class
/// (`n - 1`, with `bb`), else to `yes` or `no` as its class is in `ins`,
/// the position kept.
pub(crate) proof fn lemma_probe_before(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    q: int,
    ins: Seq<bool>,
    n: int,
    bb: bool,
    yes: int,
    no: int,
) -> (r: (nat, Bm))
    requires
        at_code(is, q, probe_before(q, ins, n, bb, yes, no)),
        c.m.pc == q,
        ut_mem(c, mem, n),
        1 <= c.m.x[2],
        1 <= n <= 256,
        ins.len() == n,
        place(q),
        place(q + pb_len(ins, n, bb)),
        place(yes),
        place(no),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.m.pc == if bb && mem.cls[mem.subj[c.m.x[2] - 1] as int] as int == n - 1 {
            b3_pc()
        } else if ins[mem.cls[mem.subj[c.m.x[2] - 1] as int] as int] {
            yes
        } else {
            no
        },
        kept_look(r.1, c),
        // BT-scs: x1 is kept up to the landing (main's (A); #2047).
        super::btscs::x1_kept(is, c, mem, r.0),
{
    let x = c.m.x;
    let hd = seq![
        Insn::SubImm { d: 15, n: 2, imm: 1 },
        Insn::CmpReg { n: 15, m: 1 },
        bc(q + 2, Cond::Hs, bail_pc()),
        Insn::LdrbSubject { t: 9, m: 15 },
        Insn::LdrbTable { t: 9, b: 5 },
    ];
    reveal(probe_before);
    let bk_ = bchk(q + 5, n, bb);
    let ct = cls_insns(q + 5 + bk(bb), ins, n, yes, no);
    assert(probe_before(q, ins, n, bb, yes, no) == hd + bk_ + ct);
    lemma_at_code_split(is, q, hd + bk_, ct);
    lemma_at_code_split(is, q, hd, bk_);
    lemma_cls_len(q + 5 + bk(bb), ins, n, yes, no);
    lemma_at(is, q, hd, 0);
    lemma_at(is, q, hd, 1);
    lemma_at(is, q, hd, 2);
    lemma_at(is, q, hd, 3);
    lemma_at(is, q, hd, 4);
    lemma_s_subimm(is, c, mem, 15, 2, 1);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_cmpreg(is, c1, mem, 15, 1);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_s_bc(is, c2, mem, Cond::Hs, bail_pc());
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_then(is, c, c2, c3, mem, 2, 1);
    assert(c3.m.pc == q + 3 && c3.m.x[15] == x[2] - 1);
    lemma_s_ldrb(is, c3, mem, 9, 15);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_s_class(is, c4, mem);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    lemma_then(is, c, c4, c5, mem, 4, 1);
    super::btscs::lemma_x1_more(is, c, mem, 1, c1);
    super::btscs::lemma_x1_more(is, c, mem, 2, c2);
    super::btscs::lemma_x1_more(is, c, mem, 3, c3);
    super::btscs::lemma_x1_more(is, c, mem, 4, c4);
    assert(c5.m.x[9] == mem.cls[mem.subj[x[2] - 1] as int] as int);
    let (jb, c6) = lemma_bchk(is, c5, mem, n, bb);
    lemma_then(is, c, c5, c6, mem, 5, jb);
    super::btscs::lemma_x1_then(is, c, c5, mem, 5, jb);
    if bb && c5.m.x[9] == n - 1 {
        assert forall|r: int| 0 <= r < 32 && r != 9 && r != 11 && r != 15 implies #[trigger] c6.m.x[r] == c.m.x[r] by {}
        return (5 + jb, c6);
    }
    let (j, d) = lemma_cls(is, c6, mem, q + 5 + bk(bb), ins, n, yes, no);
    lemma_then(is, c, c6, d, mem, 5 + jb, j);
    super::btscs::lemma_x1_then(is, c, c6, mem, 5 + jb, j);
    assert forall|r: int| 0 <= r < 32 && r != 9 && r != 11 && r != 15 implies #[trigger] d.m.x[r] == c.m.x[r] by {
        assert(d.m.x[r] == c6.m.x[r]);
    }
    (5 + jb + j, d)
}

/// `\Z`'s test at `q` ([`zed_insns`]): to `e` at the window's end, or one
/// unit before it at a unit whose class is in `ins`; to the bail exit one
/// unit before it at a unit of the bail class; else to `back`.
proof fn lemma_zed(is: Seq<Insn>, c: Bm, mem: BMem, q: int, ins: Seq<bool>, n: int, bb: bool, e: int, back: int) -> (r: (nat, Bm))
    requires
        at_code(is, q, zed_insns(q, ins, n, bb, e, back)),
        c.m.pc == q,
        ut_mem(c, mem, n),
        c.m.x[1] < 0x8000_0000_0000_0000,
        1 <= n <= 256,
        ins.len() == n,
        place(q),
        place(q + zed_len(ins, n, bb)),
        place(e),
        place(back),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.m.pc == if c.m.x[2] + 1 == c.m.x[1] && bb && mem.cls[mem.subj[c.m.x[2]] as int] as int == n - 1 {
            b3_pc()
        } else if c.m.x[2] == c.m.x[1] || (c.m.x[2] + 1 == c.m.x[1] && ins[mem.cls[mem.subj[c.m.x[2]] as int] as int]) {
            e
        } else {
            back
        },
        kept_look(r.1, c),
        // BT-scs: x1 is kept up to the landing (main's (A); #2047).
        super::btscs::x1_kept(is, c, mem, r.0),
{
    let x = c.m.x;
    lemma_cls_lens(ins, n);
    let hd = seq![
        Insn::CmpX2X1,
        bc(q + 1, Cond::Eq, e),
        Insn::AddImm { d: 15, n: 2, imm: 1 },
        Insn::CmpReg { n: 15, m: 1 },
        bc(q + 4, Cond::Ne, back),
    ];
    let pr = probe_at(q + 5, ins, n, bb, back, e, back);
    assert(zed_insns(q, ins, n, bb, e, back) == hd + pr);
    lemma_at_code_split(is, q, hd, pr);
    lemma_at(is, q, hd, 0);
    lemma_at(is, q, hd, 1);
    lemma_s_cmp21(is, c, mem);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_bc(is, c1, mem, Cond::Eq, e);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    super::btscs::lemma_x1_more(is, c, mem, 1, c1);
    if x[2] == x[1] {
        return (2, c2);
    }
    lemma_at(is, q, hd, 2);
    lemma_at(is, q, hd, 3);
    lemma_at(is, q, hd, 4);
    lemma_s_addimm(is, c2, mem, 15, 2, 1);
    let c3 = exec_b(is, c2, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod((x[2] + 1) as nat, m64() as nat);
    lemma_s_cmpreg(is, c3, mem, 15, 1);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_s_bc(is, c4, mem, Cond::Ne, back);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    lemma_then(is, c, c3, c4, mem, 3, 1);
    lemma_then(is, c, c4, c5, mem, 4, 1);
    super::btscs::lemma_x1_more(is, c, mem, 2, c2);
    super::btscs::lemma_x1_more(is, c, mem, 3, c3);
    super::btscs::lemma_x1_more(is, c, mem, 4, c4);
    if x[2] + 1 != x[1] {
        assert forall|r: int| 0 <= r < 32 && r != 9 && r != 11 && r != 15 implies #[trigger] c5.m.x[r] == c.m.x[r] by {}
        return (5, c5);
    }
    let (j, d) = lemma_probe_at(is, c5, mem, q + 5, ins, n, bb, back, e, back);
    lemma_then(is, c, c5, d, mem, 5, j);
    super::btscs::lemma_x1_then(is, c, c5, mem, 5, j);
    assert forall|r: int| 0 <= r < 32 && r != 9 && r != 11 && r != 15 implies #[trigger] d.m.x[r] == c.m.x[r] by {
        assert(d.m.x[r] == c5.m.x[r]);
    }
    (5 + j, d)
}

// ---- The anchors ----

/// The class sets `ins` are the newline unit's (one unit, `nl` below 256,
/// or none): a unit's class is in the set exactly when it is that unit.
pub(crate) open spec fn nl_set(ins: Seq<bool>, cls: Seq<u8>, nl: int, n: int, bb: bool) -> bool {
    forall|u: int| 0 <= u < 256 && !(bb && cls[u] as int == n - 1) ==> #[trigger] ins[cls[u] as int] == (u == nl)
}

/// A unit is the newline of a single-unit convention exactly when
/// `newline_at_spec` finds it, one unit long, outside UTF mode.
proof fn lemma_nl_at(s: Seq<u8>, nl: Newline, pos: int)
    requires
        nl_unit(nl) < 256,
        0 <= pos < s.len(),
    ensures
        newline_at_spec(s, nl, false, pos) == if s[pos] as int == nl_unit(nl) {
            Some(1int)
        } else {
            None
        },
{
    reveal(newline_at_spec);
}

/// What an anchor's template needs at its head: the code, the window (the
/// whole subject, ending at the true end) and the class map with the
/// newline unit's classes `ins`, the block's call words, and the places.
pub(crate) open spec fn anchor_pre(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    q: int,
    l: BtLay,
    a: Anchor,
    ins: Seq<bool>,
    v: AttemptView<u8>,
    nl: Newline,
) -> bool {
    &&& at_code(is, q, anchor_insns(q, l, a, ins))
    &&& c.m.pc == q
    &&& ut_mem(c, mem, l.ncl)
    &&& 1 <= l.ncl <= 256
    &&& ins.len() == l.ncl
    &&& nl_set(ins, mem.cls, nl_unit(nl), l.ncl, l.bail)
    &&& reads_nl(a) ==> nl_unit(nl) < 256
    &&& mem.subj == v.s
    &&& v.whole == v.s
    &&& v.true_end == v.s.len()
    &&& c.m.x[1] < 0x8000_0000_0000_0000
    &&& call_words(c.blk, v)
    &&& forall|j: int| 0 <= j < c.blk.len() ==> 0 <= #[trigger] c.blk[j] < m64()
    &&& place(q)
    &&& place(q + anchor_len(a, ins, l.ncl, l.bail))
    &&& place(l.back)
}

/// Where an anchor's template goes: its end where `anchor_spec` holds
/// outside UTF mode, else the backtrack routine.
pub(crate) open spec fn anchor_to(c: Bm, q: int, l: BtLay, a: Anchor, ins: Seq<bool>, v: AttemptView<u8>, nl: Newline) -> int {
    if anchor_spec(a, v.s, v.whole, v.true_end, v.notbol, v.noteol, v.start_offset, nl, false, c.m.x[2]) {
        q + anchor_len(a, ins, l.ncl, l.bail)
    } else {
        l.back
    }
}

/// A class test's words, at every place: at least one.
pub(crate) proof fn lemma_cls_lens(ins: Seq<bool>, n: int)
    requires
        0 <= n,
    ensures
        cls_len(ins, n) >= 1,
        forall|pc: int, yes: int, no: int| #[trigger] cls_insns(pc, ins, n, yes, no).len() == cls_len(ins, n),
        forall|q: int, bb: bool, end: int, yes: int, no: int| #[trigger] probe_at(q, ins, n, bb, end, yes, no).len()
            == pa_len(ins, n, bb),
        forall|q: int, bb: bool, yes: int, no: int| #[trigger] probe_before(q, ins, n, bb, yes, no).len() == pb_len(
            ins,
            n,
            bb,
        ),
{
    super::btrun::lemma_count_split(ins, 0, n);
    assert forall|pc: int, yes: int, no: int| #[trigger] cls_insns(pc, ins, n, yes, no).len() == cls_len(ins, n) by {
        lemma_cls_len(pc, ins, n, yes, no);
    }
    assert forall|q: int, bb: bool, end: int, yes: int, no: int| #[trigger] probe_at(q, ins, n, bb, end, yes, no).len()
        == pa_len(ins, n, bb) by {
        reveal(probe_at);
        lemma_cls_len(q + 4 + bk(bb), ins, n, yes, no);
    }
    assert forall|q: int, bb: bool, yes: int, no: int| #[trigger] probe_before(q, ins, n, bb, yes, no).len() == pb_len(
        ins,
        n,
        bb,
    ) by {
        reveal(probe_before);
        lemma_cls_len(q + 5 + bk(bb), ins, n, yes, no);
    }
}

/// [`lemma_anchor`] for `\A`, `\z`, `\G`, `^` and `$` with
/// `PCRE2_DOLLAR_ENDONLY`, which read no newline.
#[verifier::spinoff_prover]
proof fn lemma_anchor_plain(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    q: int,
    l: BtLay,
    a: Anchor,
    ins: Seq<bool>,
    v: AttemptView<u8>,
    nl: Newline,
) -> (r: (nat, Bm))
    requires
        anchor_pre(is, c, mem, q, l, a, ins, v, nl),
        a is SubjectStart || a is SubjectEnd || a is MatchStart || a is Circ || (a matches Anchor::Dollar { endonly } && endonly),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.m.pc == anchor_to(c, q, l, a, ins, v, nl),
        kept_look(r.1, c),
        // BT-scs: x1 is kept up to the landing (main's (A); #2047).
        super::btscs::x1_kept(is, c, mem, r.0),
{
    let back = l.back;
    let pos = c.m.x[2];
    let t = anchor_insns(q, l, a, ins);
    assert(c.blk[B_NOTBOL as int] == 0 || c.blk[B_NOTBOL as int] == 1);
    assert(c.blk[B_NOTEOL as int] == 0 || c.blk[B_NOTEOL as int] == 1);
    match a {
        Anchor::SubjectStart => {
            lemma_at(is, q, t, 0);
            lemma_s_cbx(is, c, mem, 2, true, back);
            let c1 = exec_b(is, c, mem, 1)->0;
            (1, c1)
        },
        Anchor::SubjectEnd => {
            lemma_at(is, q, t, 0);
            lemma_at(is, q, t, 1);
            lemma_s_cmp21(is, c, mem);
            let c1 = exec_b(is, c, mem, 1)->0;
            lemma_s_bc(is, c1, mem, Cond::Ne, back);
            let c2 = exec_b(is, c1, mem, 1)->0;
            lemma_then(is, c, c1, c2, mem, 1, 1);
            super::btscs::lemma_x1_more(is, c, mem, 1, c1);
            (2, c2)
        },
        Anchor::MatchStart => {
            lemma_at(is, q, t, 0);
            lemma_at(is, q, t, 1);
            lemma_at(is, q, t, 2);
            lemma_s_ldr(is, c, mem, 11, B_OFFSET);
            let c1 = exec_b(is, c, mem, 1)->0;
            lemma_s_cmpreg(is, c1, mem, 2, 11);
            let c2 = exec_b(is, c1, mem, 1)->0;
            lemma_s_bc(is, c2, mem, Cond::Ne, back);
            let c3 = exec_b(is, c2, mem, 1)->0;
            lemma_then(is, c, c1, c2, mem, 1, 1);
            lemma_then(is, c, c2, c3, mem, 2, 1);
            super::btscs::lemma_x1_more(is, c, mem, 1, c1);
            super::btscs::lemma_x1_more(is, c, mem, 2, c2);
            (3, c3)
        },
        Anchor::Circ => {
            lemma_at(is, q, t, 0);
            lemma_at(is, q, t, 1);
            lemma_at(is, q, t, 2);
            lemma_s_cbx(is, c, mem, 2, true, back);
            let c1 = exec_b(is, c, mem, 1)->0;
            if pos != 0 {
                return (1, c1);
            }
            lemma_s_ldr(is, c1, mem, 11, B_NOTBOL);
            let c2 = exec_b(is, c1, mem, 1)->0;
            lemma_w32_flag(c.blk[B_NOTBOL as int]);
            lemma_s_cbw(is, c2, mem, 11, true, back);
            let c3 = exec_b(is, c2, mem, 1)->0;
            lemma_then(is, c, c1, c2, mem, 1, 1);
            lemma_then(is, c, c2, c3, mem, 2, 1);
            super::btscs::lemma_x1_more(is, c, mem, 1, c1);
            super::btscs::lemma_x1_more(is, c, mem, 2, c2);
            (3, c3)
        },
        _ => {
            lemma_at(is, q, t, 0);
            lemma_at(is, q, t, 1);
            lemma_at(is, q, t, 2);
            lemma_at(is, q, t, 3);
            lemma_s_ldr(is, c, mem, 11, B_NOTEOL);
            let c1 = exec_b(is, c, mem, 1)->0;
            lemma_w32_flag(c.blk[B_NOTEOL as int]);
            lemma_s_cbw(is, c1, mem, 11, true, back);
            let c2 = exec_b(is, c1, mem, 1)->0;
            lemma_then(is, c, c1, c2, mem, 1, 1);
            super::btscs::lemma_x1_more(is, c, mem, 1, c1);
            if v.noteol {
                return (2, c2);
            }
            lemma_s_cmp21(is, c2, mem);
            let c3 = exec_b(is, c2, mem, 1)->0;
            lemma_s_bc(is, c3, mem, Cond::Ne, back);
            let c4 = exec_b(is, c3, mem, 1)->0;
            lemma_then(is, c, c2, c3, mem, 2, 1);
            lemma_then(is, c, c3, c4, mem, 3, 1);
            super::btscs::lemma_x1_more(is, c, mem, 2, c2);
            super::btscs::lemma_x1_more(is, c, mem, 3, c3);
            (4, c4)
        },
    }
}

/// [`lemma_anchor`] for `\Z` and `$` (not `PCRE2_DOLLAR_ENDONLY`): the end,
/// or a newline one unit before it.
#[verifier::spinoff_prover]
proof fn lemma_anchor_zed(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    q: int,
    l: BtLay,
    a: Anchor,
    ins: Seq<bool>,
    v: AttemptView<u8>,
    nl: Newline,
) -> (r: (nat, Bm))
    requires
        anchor_pre(is, c, mem, q, l, a, ins, v, nl),
        a is SubjectEndOrNewline || (a matches Anchor::Dollar { endonly } && !endonly),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.m.pc == b3_pc() || r.1.m.pc == anchor_to(c, q, l, a, ins, v, nl),
        kept_look(r.1, c),
        // BT-scs: x1 is kept up to the landing (main's (A); #2047).
        super::btscs::x1_kept(is, c, mem, r.0),
{
    let n = l.ncl;
    let bb = l.bail;
    let back = l.back;
    let e = q + anchor_len(a, ins, n, bb);
    let pos = c.m.x[2];
    let s = v.s;
    let t = anchor_insns(q, l, a, ins);
    lemma_cls_lens(ins, n);
    if pos < s.len() {
        lemma_nl_at(s, nl, pos);
    }
    if a is SubjectEndOrNewline {
        return lemma_zed(is, c, mem, q, ins, n, bb, e, back);
    }
    assert(c.blk[B_NOTEOL as int] == 0 || c.blk[B_NOTEOL as int] == 1);
    let hd = seq![Insn::LdrBlk { t: 11, k: B_NOTEOL }, cbw(q + 1, 11, true, back)];
    let tl = zed_insns(q + 2, ins, n, bb, e, back);
    assert(t == hd + tl);
    lemma_at_code_split(is, q, hd, tl);
    lemma_at(is, q, hd, 0);
    lemma_at(is, q, hd, 1);
    lemma_s_ldr(is, c, mem, 11, B_NOTEOL);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_w32_flag(c.blk[B_NOTEOL as int]);
    lemma_s_cbw(is, c1, mem, 11, true, back);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    super::btscs::lemma_x1_more(is, c, mem, 1, c1);
    if v.noteol {
        return (2, c2);
    }
    let (j, d) = lemma_zed(is, c2, mem, q + 2, ins, n, bb, e, back);
    lemma_then(is, c, c2, d, mem, 2, j);
    super::btscs::lemma_x1_then(is, c, c2, mem, 2, j);
    assert forall|r: int| 0 <= r < 32 && r != 9 && r != 11 && r != 15 implies #[trigger] d.m.x[r] == c.m.x[r] by {
        assert(d.m.x[r] == c2.m.x[r]);
    }
    (2 + j, d)
}

/// [`lemma_anchor`] for multiline `$`: before a newline, or at the end
/// without `NOTEOL`.
#[verifier::spinoff_prover]
proof fn lemma_anchor_mld(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    q: int,
    l: BtLay,
    ins: Seq<bool>,
    v: AttemptView<u8>,
    nl: Newline,
) -> (r: (nat, Bm))
    requires
        anchor_pre(is, c, mem, q, l, Anchor::DollarMultiline, ins, v, nl),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.m.pc == b3_pc() || r.1.m.pc == anchor_to(c, q, l, Anchor::DollarMultiline, ins, v, nl),
        kept_look(r.1, c),
        // BT-scs: x1 is kept up to the landing (main's (A); #2047).
        super::btscs::x1_kept(is, c, mem, r.0),
{
    let a = Anchor::DollarMultiline;
    let n = l.ncl;
    let bb = l.bail;
    let back = l.back;
    let e = q + anchor_len(a, ins, n, bb);
    let pos = c.m.x[2];
    let s = v.s;
    let t = anchor_insns(q, l, a, ins);
    lemma_cls_lens(ins, n);
    let at_end = q + pa_len(ins, n, bb);
    let pr = probe_at(q, ins, n, bb, at_end, e, back);
    let tl = seq![Insn::LdrBlk { t: 11, k: B_NOTEOL }, cbw(at_end + 1, 11, true, back)];
    assert(t == pr + tl);
    lemma_at_code_split(is, q, pr, tl);
    let (j, d) = lemma_probe_at(is, c, mem, q, ins, n, bb, at_end, e, back);
    if pos < s.len() {
        lemma_nl_at(s, nl, pos);
        return (j, d);
    }
    assert(c.blk[B_NOTEOL as int] == 0 || c.blk[B_NOTEOL as int] == 1);
    assert(d.m.pc == at_end);
    lemma_at(is, at_end, tl, 0);
    lemma_at(is, at_end, tl, 1);
    lemma_s_ldr(is, d, mem, 11, B_NOTEOL);
    let d1 = exec_b(is, d, mem, 1)->0;
    lemma_w32_flag(c.blk[B_NOTEOL as int]);
    lemma_s_cbw(is, d1, mem, 11, true, back);
    let d2 = exec_b(is, d1, mem, 1)->0;
    lemma_then(is, c, d, d1, mem, j, 1);
    lemma_then(is, c, d1, d2, mem, j + 1, 1);
    super::btscs::lemma_x1_more(is, c, mem, j, d);
    super::btscs::lemma_x1_more(is, c, mem, j + 1, d1);
    assert forall|r: int| 0 <= r < 32 && r != 9 && r != 11 && r != 15 implies #[trigger] d2.m.x[r] == c.m.x[r] by {
        assert(d2.m.x[r] == d.m.x[r]);
    }
    (j + 2, d2)
}

/// [`lemma_anchor`] for multiline `^`: at the start without `NOTBOL`, or
/// after a newline, but at the end only with `PCRE2_ALT_CIRCUMFLEX`.
#[verifier::spinoff_prover]
proof fn lemma_anchor_mlc(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    q: int,
    l: BtLay,
    alt: bool,
    ins: Seq<bool>,
    v: AttemptView<u8>,
    nl: Newline,
) -> (r: (nat, Bm))
    requires
        anchor_pre(is, c, mem, q, l, Anchor::CircMultiline { alt_circumflex: alt }, ins, v, nl),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.m.pc == b3_pc() || r.1.m.pc == anchor_to(c, q, l, Anchor::CircMultiline { alt_circumflex: alt }, ins, v, nl),
        l.bail && r.1.m.pc != b3_pc() ==> super::btutf::anchor_reads(Anchor::CircMultiline { alt_circumflex: alt }, v.s, c.m.x[2]),
        kept_look(r.1, c),
        // BT-scs: x1 is kept up to the landing (main's (A); #2047).
        super::btscs::x1_kept(is, c, mem, r.0),
{
    let a = Anchor::CircMultiline { alt_circumflex: alt };
    let n = l.ncl;
    let bb = l.bail;
    let back = l.back;
    let e = q + anchor_len(a, ins, n, bb);
    let x = c.m.x;
    let pos = x[2];
    let s = v.s;
    let t = anchor_insns(q, l, a, ins);
    lemma_cls_lens(ins, n);
    let a2 = if alt {
        0int
    } else {
        2int
    };
    let hd = seq![cbx(q, 2, true, q + 4), Insn::LdrBlk { t: 11, k: B_NOTBOL }, cbw(q + 2, 11, true, back), b_to(q + 3, e)];
    let mid: Seq<Insn> = if alt {
        seq![]
    } else {
        seq![Insn::CmpX2X1, bc(q + 5, Cond::Eq, back)]
    };
    let pk = super::btsim::cml_pk(alt, bb);
    let w = super::btsim::pkw(n, bb, pk);
    let tk = super::btsim::pk_tail(q + 4 + a2, n, bb, pk);
    let b0 = q + 4 + a2 + w;
    let pb = probe_before(b0, ins, n, bb, e, back);
    assert(tk.len() == w);
    assert(t == hd + mid + tk + pb);
    lemma_at_code_split(is, q, hd + mid + tk, pb);
    lemma_at_code_split(is, q, hd + mid, tk);
    lemma_at_code_split(is, q, hd, mid);
    lemma_at(is, q, hd, 0);
    lemma_s_cbx(is, c, mem, 2, true, q + 4);
    let c1 = exec_b(is, c, mem, 1)->0;
    if pos == 0 {
        assert(c.blk[B_NOTBOL as int] == 0 || c.blk[B_NOTBOL as int] == 1);
        lemma_at(is, q, hd, 1);
        lemma_at(is, q, hd, 2);
        lemma_at(is, q, hd, 3);
        lemma_s_ldr(is, c1, mem, 11, B_NOTBOL);
        let c2 = exec_b(is, c1, mem, 1)->0;
        lemma_w32_flag(c.blk[B_NOTBOL as int]);
        lemma_s_cbw(is, c2, mem, 11, true, back);
        let c3 = exec_b(is, c2, mem, 1)->0;
        lemma_then(is, c, c1, c2, mem, 1, 1);
        lemma_then(is, c, c2, c3, mem, 2, 1);
        super::btscs::lemma_x1_more(is, c, mem, 1, c1);
        super::btscs::lemma_x1_more(is, c, mem, 2, c2);
        if v.notbol {
            return (3, c3);
        }
        lemma_rel26(q + 3, e);
        super::btrun::lemma_s_b(is, c3, mem, e);
        let c4 = exec_b(is, c3, mem, 1)->0;
        lemma_then(is, c, c3, c4, mem, 3, 1);
        super::btscs::lemma_x1_more(is, c, mem, 3, c3);
        return (4, c4);
    }
    let mut k: nat = 1;
    let mut ck = c1;
    if !alt {
        lemma_at(is, q + 4, mid, 0);
        lemma_at(is, q + 4, mid, 1);
        lemma_s_cmp21(is, c1, mem);
        let c2 = exec_b(is, c1, mem, 1)->0;
        lemma_s_bc(is, c2, mem, Cond::Eq, back);
        let c3 = exec_b(is, c2, mem, 1)->0;
        lemma_then(is, c, c1, c2, mem, 1, 1);
        lemma_then(is, c, c2, c3, mem, 2, 1);
        super::btscs::lemma_x1_more(is, c, mem, 1, c1);
        super::btscs::lemma_x1_more(is, c, mem, 2, c2);
        if pos == s.len() {
            return (3, c3);
        }
        k = 3;
        ck = c3;
        assert(c3.m.x == x);
        // The peek at the unit at the position (#835).
        if pk {
            assert(tk == super::btsim::peek_insns(q + 6, n, bb));
            let (jp, cp) = super::btrun::lemma_peek_run(is, c3, mem, q + 6, n, bb);
            lemma_then(is, c, c3, cp, mem, 3, jp);
            super::btscs::lemma_x1_then(is, c, c3, mem, 3, jp);
            if cp.m.pc == b3_pc() {
                assert forall|r: int| 0 <= r < 32 && r != 9 && r != 11 && r != 15 implies #[trigger] cp.m.x[r] == c.m.x[r] by {
                    assert(cp.m.x[r] == c3.m.x[r]);
                }
                return ((3 + jp) as nat, cp);
            }
            assert(s[pos] < 0x80);
            k = (3 + jp) as nat;
            ck = cp;
        }
    }
    assert(exec_b(is, c, mem, k) == Some(ck));
    assert(ck.m.pc == b0 && ck.m.x[1] == x[1] && ck.m.x[2] == x[2]);
    assert(forall|r: int| 0 <= r < 32 && r != 9 ==> #[trigger] ck.m.x[r] == x[r]);
    let (j, d) = lemma_probe_before(is, ck, mem, b0, ins, n, bb, e, back);
    lemma_then(is, c, ck, d, mem, k, j);
    assert(super::btscs::x1_kept(is, c, mem, k));
    super::btscs::lemma_x1_then(is, c, ck, mem, k, j);
    assert(nl == Newline::Lf || nl == Newline::Cr || nl == Newline::Nul);
    reveal(was_newline_spec);
    assert(was_newline_spec(s, pos, nl, false) == (s[pos - 1] as int == nl_unit(nl)));
    assert forall|r: int| 0 <= r < 32 && r != 9 && r != 11 && r != 15 implies #[trigger] d.m.x[r] == c.m.x[r] by {
        assert(d.m.x[r] == ck.m.x[r]);
    }
    (k + j, d)
}

/// The anchor `a`'s template at `q` ([`anchor_insns`], `ins` the newline
/// unit's classes): to its end where `anchor_spec` holds outside UTF mode
/// (the window the whole subject, ending at the true end; the start
/// offset, `NOTBOL` and `NOTEOL` the block's words), else to the
/// backtrack routine, writing only x9, x11, x15 and the flags.
pub(crate) proof fn lemma_anchor(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    q: int,
    l: BtLay,
    a: Anchor,
    ins: Seq<bool>,
    v: AttemptView<u8>,
    nl: Newline,
) -> (r: (nat, Bm))
    requires
        anchor_pre(is, c, mem, q, l, a, ins, v, nl),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.m.pc == b3_pc() || r.1.m.pc == anchor_to(c, q, l, a, ins, v, nl),
        l.bail && r.1.m.pc != b3_pc() ==> super::btutf::anchor_reads(a, v.s, c.m.x[2]),
        kept_look(r.1, c),
        // BT-scs: x1 is kept up to the landing (main's (A); #2047).
        super::btscs::x1_kept(is, c, mem, r.0),
{
    match a {
        Anchor::SubjectEndOrNewline => lemma_anchor_zed(is, c, mem, q, l, a, ins, v, nl),
        Anchor::Dollar { endonly } => if endonly {
            lemma_anchor_plain(is, c, mem, q, l, a, ins, v, nl)
        } else {
            lemma_anchor_zed(is, c, mem, q, l, a, ins, v, nl)
        },
        Anchor::DollarMultiline => lemma_anchor_mld(is, c, mem, q, l, ins, v, nl),
        Anchor::CircMultiline { alt_circumflex } => lemma_anchor_mlc(is, c, mem, q, l, alt_circumflex, ins, v, nl),
        _ => lemma_anchor_plain(is, c, mem, q, l, a, ins, v, nl),
    }
}

// ---- The word boundary ----

/// The class sets `ins` are the word units' by the tables `tb`.
pub(crate) open spec fn word_set(ins: Seq<bool>, cls: Seq<u8>, tb: crate::tables::Tables, n: int, bb: bool) -> bool {
    forall|u: int| 0 <= u < 256 && !(bb && cls[u] as int == n - 1) ==> #[trigger] ins[cls[u] as int] == word_spec(tb, u as u32)
}

/// `boundary_spec` outside UTF mode: the unit before the position a word
/// unit when the position is past the floor, the unit at it when one is
/// left.
proof fn lemma_boundary_plain(tb: crate::tables::Tables, s: Seq<u8>, floor: int, pos: int, neg: bool)
    requires
        0 <= pos <= s.len(),
        0 <= floor,
    ensures
        boundary_spec(tb, s, floor, false, pos, neg) == ({
            let before = pos > floor && word_spec(tb, s[pos - 1] as u32);
            let after = pos < s.len() && word_spec(tb, s[pos] as u32);
            (before != after) != neg
        }),
{
    reveal(char_before_spec);
    reveal(boundary_char_before_spec);
    reveal(char_at_spec);
    reveal(split_unit_spec);
}

/// `\b`'s template at `q` ([`wb_insns`], `\B` when `neg`, `ins` the word
/// units' classes): to its end where `boundary_spec` holds outside UTF
/// mode (the floor the block's word), else to the backtrack routine,
/// writing only x9, x11, x15 and the flags.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_wb(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    q: int,
    l: BtLay,
    neg: bool,
    ins: Seq<bool>,
    v: AttemptView<u8>,
    tb: crate::tables::Tables,
) -> (r: (nat, Bm))
    requires
        at_code(is, q, wb_insns(q, l, neg, ins)),
        c.m.pc == q,
        ut_mem(c, mem, l.ncl),
        1 <= l.ncl <= 256,
        ins.len() == l.ncl,
        word_set(ins, mem.cls, tb, l.ncl, l.bail),
        mem.subj == v.s,
        call_words(c.blk, v),
        forall|j: int| 0 <= j < c.blk.len() ==> 0 <= #[trigger] c.blk[j] < m64(),
        place(q),
        place(q + wb_len(ins, l.ncl, l.bail)),
        place(l.back),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.m.pc == b3_pc() || r.1.m.pc == if boundary_spec(tb, v.s, v.floor, false, c.m.x[2], neg) {
            q + wb_len(ins, l.ncl, l.bail)
        } else {
            l.back
        },
        kept_look(r.1, c),
        r.1.m.pc != b3_pc() ==> !(l.bail && c.m.x[2] > v.floor && mem.cls[mem.subj[c.m.x[2] - 1] as int] as int == l.ncl - 1)
            && !(l.bail && c.m.x[2] < v.s.len() && mem.cls[mem.subj[c.m.x[2]] as int] as int == l.ncl - 1),
        // BT-scs: x1 is kept up to the landing (main's (A); #2047).
        super::btscs::x1_kept(is, c, mem, r.0),
{
    let n = l.ncl;
    let bb = l.bail;
    let back = l.back;
    let x = c.m.x;
    let pos = x[2];
    let s = v.s;
    let bw = q + 3 + pb_len(ins, n, bb);
    let bn = bw + pa_len(ins, n, bb);
    let e = bn + pa_len(ins, n, bb);
    let rne = if neg {
        back
    } else {
        e
    };
    let req = if neg {
        e
    } else {
        back
    };
    lemma_cls_len(0, ins, n, 0, 0);
    lemma_cls_lens(ins, n);
    let hd = seq![Insn::LdrBlk { t: 11, k: B_FLOOR }, Insn::CmpReg { n: 2, m: 11 }, bc(q + 2, Cond::Ls, bn)];
    let pb = probe_before(q + 3, ins, n, bb, bw, bn);
    let pw = probe_at(bw, ins, n, bb, rne, req, rne);
    let pn = probe_at(bn, ins, n, bb, req, rne, req);
    assert(wb_insns(q, l, neg, ins) == hd + pb + pw + pn);
    lemma_at_code_split(is, q, hd + pb + pw, pn);
    lemma_at_code_split(is, q, hd + pb, pw);
    lemma_at_code_split(is, q, hd, pb);
    lemma_at(is, q, hd, 0);
    lemma_at(is, q, hd, 1);
    lemma_at(is, q, hd, 2);
    let floor = v.floor;
    lemma_s_ldr(is, c, mem, 11, B_FLOOR);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_cmpreg(is, c1, mem, 2, 11);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_s_bc(is, c2, mem, Cond::Ls, bn);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_then(is, c, c2, c3, mem, 2, 1);
    super::btscs::lemma_x1_more(is, c, mem, 1, c1);
    super::btscs::lemma_x1_more(is, c, mem, 2, c2);
    assert(c3.m.x == c1.m.x && c1.m.x[11] == floor);
    lemma_boundary_plain(tb, s, floor, pos, neg);
    let before = pos > floor && word_spec(tb, s[pos - 1] as u32);
    let after = pos < s.len() && word_spec(tb, s[pos] as u32);
    // The unit before: a word unit, or none.
    if pos > floor && bb && mem.cls[mem.subj[pos - 1] as int] as int == n - 1 {
        let (j, d) = lemma_probe_before(is, c3, mem, q + 3, ins, n, bb, bw, bn);
        lemma_then(is, c, c3, d, mem, 3, j);
        super::btscs::lemma_x1_then(is, c, c3, mem, 3, j);
        assert forall|r: int| 0 <= r < 32 && r != 9 && r != 11 && r != 15 implies #[trigger] d.m.x[r] == c.m.x[r] by {
            assert(d.m.x[r] == c3.m.x[r]);
        }
        return (3 + j, d);
    }
    let (k, ck) = if pos > floor {
        let (j, d) = lemma_probe_before(is, c3, mem, q + 3, ins, n, bb, bw, bn);
        lemma_then(is, c, c3, d, mem, 3, j);
        super::btscs::lemma_x1_then(is, c, c3, mem, 3, j);
        assert(ins[mem.cls[mem.subj[pos - 1] as int] as int] == word_spec(tb, s[pos - 1] as u32));
        assert(d.m.pc == if before {
            bw
        } else {
            bn
        });
        (3 + j, d)
    } else {
        assert(c3.m.pc == bn);
        (3nat, c3)
    };
    assert(exec_b(is, c, mem, k) == Some(ck));
    assert(ck.m.x[2] == pos && ck.m.x[1] == x[1] && regs_ok(ck.m));
    assert(ck.blk == c.blk);
    if pos < s.len() && !(bb && mem.cls[mem.subj[pos] as int] as int == n - 1) {
        assert(ins[mem.cls[mem.subj[pos] as int] as int] == word_spec(tb, s[pos] as u32));
    }
    let (j2, d2) = if before {
        let (j, d) = lemma_probe_at(is, ck, mem, bw, ins, n, bb, rne, req, rne);
        (j, d)
    } else {
        let (j, d) = lemma_probe_at(is, ck, mem, bn, ins, n, bb, req, rne, req);
        (j, d)
    };
    lemma_then(is, c, ck, d2, mem, k, j2);
    assert(super::btscs::x1_kept(is, c, mem, k));
    super::btscs::lemma_x1_then(is, c, ck, mem, k, j2);
    assert forall|r: int| 0 <= r < 32 && r != 9 && r != 11 && r != 15 implies #[trigger] d2.m.x[r] == c.m.x[r] by {
        assert(d2.m.x[r] == ck.m.x[r]);
    }
    if pos < s.len() && bb && mem.cls[mem.subj[pos] as int] as int == n - 1 {
        assert(d2.m.pc == b3_pc());
        return (k + j2, d2);
    }
    assert(d2.m.pc == if (before != after) != neg {
        e
    } else {
        back
    });
    (k + j2, d2)
}

// ---- The step ----

/// `vm_run_c`'s step at an anchor or a word boundary outside UTF mode.
proof fn lemma_vm_look(p: Program<u8>, l: BtLay, v: AttemptView<u8>, mem: BMem, cfg: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= cfg.pc < p.insts@.len(),
        !p.utf,
    ensures
        p.insts@[cfg.pc] matches Inst::Assert(a) ==> run_t(p, l, v, mem, cfg, st, f) == if anchor_spec(
            a,
            v.s,
            v.whole,
            v.true_end,
            v.notbol,
            v.noteol,
            v.start_offset,
            p.newline,
            false,
            cfg.pos,
        ) {
            run_t(p, l, v, mem, moved(cfg, cfg.pc + 1, cfg.pos), st, (f - 1) as nat)
        } else {
            back_t(p, l, v, mem, st, (f - 1) as nat)
        },
        p.insts@[cfg.pc] matches Inst::WordBoundary { negated } ==> run_t(p, l, v, mem, cfg, st, f) == if boundary_spec(
            p.tables,
            v.s,
            v.floor,
            false,
            cfg.pos,
            negated,
        ) {
            run_t(p, l, v, mem, moved(cfg, cfg.pc + 1, cfg.pos), st, (f - 1) as nat)
        } else {
            back_t(p, l, v, mem, st, (f - 1) as nat)
        },
{
    reveal_with_fuel(crate::vm::spec_csm::vm_run_csm, 1);
    reveal_with_fuel(crate::vm::spec_csm::vm_back_csm, 1);
    reveal_with_fuel(crate::vm::spec_csm::vm_rep_csm, 1);
}

/// An anchor's template's words ([`anchor_len`], at least one), and its
/// first word is not the backtrack routine's (a `sub x16, x6, #FS`).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_anchor_len(q: int, l: BtLay, ins: Seq<bool>, a: Anchor)
    requires
        1 <= l.ncl <= 256,
    ensures
        anchor_insns(q, l, a, ins).len() == anchor_len(a, ins, l.ncl, l.bail),
        anchor_len(a, ins, l.ncl, l.bail) >= 1,
        !(anchor_insns(q, l, a, ins)[0] is SubImm),
{
    let n = l.ncl;
    let bb = l.bail;
    reveal(probe_at);
    reveal(probe_before);
    let back = l.back;
    let e = q + anchor_len(a, ins, n, bb);
    lemma_cls_lens(ins, n);
    match a {
        Anchor::Dollar { endonly } => {
            let hd = seq![Insn::LdrBlk { t: 11, k: B_NOTEOL }, cbw(q + 1, 11, true, back)];
            if !endonly {
                let z = zed_insns(q + 2, ins, n, bb, e, back);
                assert(z.len() == zed_len(ins, n, bb));
            }
        },
        Anchor::SubjectEndOrNewline => {
            assert(zed_insns(q, ins, n, bb, e, back).len() == zed_len(ins, n, bb));
        },
        Anchor::DollarMultiline => {
            assert(probe_at(q, ins, n, bb, q + pa_len(ins, n, bb), e, back).len() == pa_len(ins, n, bb));
        },
        Anchor::CircMultiline { alt_circumflex } => {
            let a2 = if alt_circumflex {
                0int
            } else {
                2int
            };
            assert(probe_before(q + 4 + a2, ins, n, bb, e, back).len() == pb_len(ins, n, bb));
        },
        _ => {},
    }
}

/// A word boundary's template's words ([`wb_len`]), and its first word is
/// not the backtrack routine's.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_wb_len(q: int, l: BtLay, ins: Seq<bool>, neg: bool)
    requires
        1 <= l.ncl <= 256,
    ensures
        wb_insns(q, l, neg, ins).len() == wb_len(ins, l.ncl, l.bail),
        !(wb_insns(q, l, neg, ins)[0] is SubImm),
{
    lemma_cls_lens(ins, l.ncl);
}

/// The backtrack routine's first word is a `sub`.
proof fn lemma_back_first(is: Seq<Insn>, p: Program<u8>, l: BtLay)
    requires
        bt_code(is, p, l),
    ensures
        is[l.back] is SubImm,
{
    reveal(super::btsim::back_insns);
    lemma_at(is, l.back, super::btsim::back_insns(l), 0);
}

/// An anchor's or a word boundary's body ([`anchor_insns`],
/// [`wb_insns`]): to the next head at the position where `anchor_spec` or
/// `boundary_spec` holds, else to the backtrack routine, one `vm_run_c`
/// step either way.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_look(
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
        p.insts@[cfg.pc] is Assert || p.insts@[cfg.pc] is WordBoundary,
        sets_ok(p, l, p.insts@[cfg.pc], l.ins[cfg.pc]),
        p.insts@[cfg.pc] matches Inst::Assert(a) ==> (reads_nl(a) ==> nl_unit(p.newline) < 256),
        // BT-scs: a `$` reads NOTEOL, which the block holds for the whole
        // view and a scanned group's (`btrun::call_words`); under the flag
        // every view is one of those (`btscs::vs_inv`, #2047).
        !l.scs ==> v.whole == v.s,
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
        // BT-scs: x1 is kept up to the landing (main's (A); #2047).
        super::btscs::x1_kept(is, c, mem, w.j),
{
    if l.scs {
        super::btscs::lemma_vs_inv_at(l, v);
    }
    let k = cfg.pc;
    let q = c.m.pc;
    let inst = p.insts@[k];
    let x2 = c.m.x[2];
    let n = l.ncl;
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    assert(falls(p, k));
    assert(k + 1 < p.insts@.len());
    lemma_charges(p, l, k + 1);
    let ins = l.ins[k][0];
    assert(ins.len() == n);
    let b = body_insns(p, l, k, q);
    let a = match inst {
        Inst::Assert(a) => a,
        _ => Anchor::SubjectStart,
    };
    let neg = match inst {
        Inst::WordBoundary { negated } => negated,
        _ => false,
    };
    lemma_anchor_len(q, l, ins, a);
    lemma_wb_len(q, l, ins, neg);
    lemma_back_first(is, p, l);
    assert(l.heads[k + 1] == q + b.len());
    let f1 = (f - 1) as nat;
    lemma_vm_look(p, l, v, mem, cfg, st, f);
    super::btutf::lemma_reads_look(p, v, cfg, st, f);
    let holds = if inst is Assert {
        anchor_spec(a, v.s, v.whole, v.true_end, v.notbol, v.noteol, v.start_offset, p.newline, false, x2)
    } else {
        boundary_spec(p.tables, v.s, v.floor, false, x2, neg)
    };
    let (j, d) = if inst is Assert {
        assert(inst == Inst::Assert(a));
        assert(nl_set(ins, mem.cls, nl_unit(p.newline), l.ncl, l.bail)) by {
            assert forall|u: int| 0 <= u < 256 && !(l.bail && mem.cls[u] as int == l.ncl - 1) implies #[trigger] ins[mem.cls[u] as int] == (u == nl_unit(p.newline)) by {
                assert(mem.cls[u] == l.cls[u]);
                assert(!in_b(l, u));
                assert(unit_ok(p, inst, 0, u) == l.ins[k][0][l.cls[u] as int]);
            }
        }
        assert(b == anchor_insns(q, l, a, ins));
        // BT-view: the template over the view cut to its own subject,
        // which answers as the prefix view.
        // BT-scs: with the block's NOTEOL, which a `$` reads only at the
        // whole view, where it is the view's.
        let vw = AttemptView { whole: v.s, noteol: c.blk[super::btenc::B_NOTEOL as int] == 1, ..v };
        super::btnative::lemma_anchor_prefix(a, v.s, v.whole, v.true_end, v.notbol, v.noteol, v.start_offset, p.newline, x2);
        assert(anchor_spec(a, v.s, v.s, v.true_end, v.notbol, vw.noteol, v.start_offset, p.newline, false, x2)
            == anchor_spec(a, v.s, v.s, v.true_end, v.notbol, v.noteol, v.start_offset, p.newline, false, x2));
        lemma_anchor(is, c, mem, q, l, a, ins, vw, p.newline)
    } else {
        assert(inst == Inst::WordBoundary { negated: neg });
        assert(word_set(ins, mem.cls, p.tables, l.ncl, l.bail)) by {
            assert forall|u: int| 0 <= u < 256 && !(l.bail && mem.cls[u] as int == l.ncl - 1) implies #[trigger] ins[mem.cls[u] as int] == word_spec(p.tables, u as u32) by {
                assert(mem.cls[u] == l.cls[u]);
                assert(!in_b(l, u));
                assert(unit_ok(p, inst, 0, u) == l.ins[k][0][l.cls[u] as int]);
            }
        }
        assert(b == wb_insns(q, l, neg, ins));
        lemma_wb(is, c, mem, q, l, neg, ins, v, p.tables)
    };
    // A unit of the bail class read: the bail exit, at least one step on
    // (the template starts past the prologue's bail exit).
    if d.m.pc == b3_pc() {
        super::btnative::lemma_heads_ge(is, p, l, k);
        if j == 0 {
            assert(exec_b(is, c, mem, 0) == Some(c));
        }
        return Way { j, e: d, nx: Nx::B3 };
    }
    // `\b` that did not bail read its units below 0x80.
    if !(inst is Assert) && l.bail {
        assert(c.blk[B_FLOOR as int] == v.floor);
        if x2 > v.floor {
            assert(!in_b(l, v.s[x2 - 1] as int));
        }
        if x2 < v.s.len() {
            assert(!in_b(l, v.s[x2] as int));
        }
        assert(super::btutf::wb_reads(v.s, v.floor, x2));
    }
    // Multiline `^` that did not bail read its unit below 0x80 (#835).
    if inst is Assert && l.bail {
        assert(super::btutf::anchor_reads(a, v.s, x2));
    }
    assert(d.m.pc == if holds {
        q + b.len()
    } else {
        l.back
    });
    // At least one step: the template is not empty, and its first word
    // is not the backtrack routine's.
    if j == 0 {
        assert(exec_b(is, c, mem, 0) == Some(c));
        lemma_at(is, q, b, 0);
    }
    lemma_core_vars(c, d, mem, p, l, v, st);
    if holds {
        let n2 = moved(cfg, k + 1, x2);
        lemma_moved_vars(c.blk, l, cfg, k + 1, x2);
        assert(d.m.x[8] == c.m.x[8]);
        assert(at_head(d, mem, p, l, v, n2, st, f1));
        Way { j, e: d, nx: Nx::Head(n2, st, f1) }
    } else {
        assert(at_back(d, mem, p, l, v, st, f1));
        Way { j, e: d, nx: Nx::Back(st, f1) }
    }
}

} // verus!
