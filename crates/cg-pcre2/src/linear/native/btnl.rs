//! BT-R (#1784): native backtracking code for a lone `\R`
//! (`Inst::AnyNewline`) outside UTF mode, proved against the state
//! model's step (`vm::spec::nl_next`, VS-R; `vm_run_cs`'s arm, VS-R-c).
//!
//! - The template ([`nl_insns`]): the unit at the position compared
//!   with the newline units themselves (no class map): a CR goes on one
//!   unit, and one more where an LF follows it inside the window; an LF,
//!   and under `PCRE2_BSR_UNICODE` a VT, an FF or a NEL (0x85), goes on
//!   one unit; anything else, or the window's end, backtracks.
//! - JS3' ([`lemma_nl_run`], [`lemma_body_nl`]): the template ends where
//!   `nl_end` says, else at the backtrack routine; the step is one
//!   `vm_run_cs` step, paid by its block's charge as a local item's is.
//! - JS1 and JS2 ([`nl_f`], [`lemma_nl_cert`]), the flags rule
//!   ([`lemma_nl_flags`]) and JS7 ([`lemma_nl_lowered`]).
//! - The emitter's builder ([`nl_b`]) and the layer-1 condition
//!   ([`nl_ok`]): no site, no bail class (a UTF program's `\R` is
//!   refused, `vm::bt::utf_looks`).

use vstd::prelude::*;

use super::btvalidate::BtLayout;
use super::btvalidate::{b_to_x, bc_x};
use super::check::Cond;
use super::op::{Op, Ops};
use crate::vm::prog::{Bsr, Inst, Program};

#[cfg(verus_keep_ghost)]
use super::btcert::{at_f, bd, fcf, fu, lctx, lemma_br, lok, same, ut_out};
#[cfg(verus_keep_ghost)]
use super::btcheck::{Facts, Shape, sub};
#[cfg(verus_keep_ghost)]
use super::btnative::{
    Nx, Way, at_back, at_body, at_head, back_t, lemma_body_code, lemma_charges, lemma_core_vars,
    lemma_moved_vars, run_t, way_ok,
};
#[cfg(verus_keep_ghost)]
use super::btrun::{
    kept29, lemma_at, lemma_s_add2, lemma_s_b, lemma_s_bc, lemma_s_cmp9, lemma_s_cmp21,
    lemma_s_unit, lemma_then, place, regs_ok,
};
#[cfg(verus_keep_ghost)]
use super::btsim::{BMem, Bm, BtLay, b_to, bc, body_insns, bt_code, exec_b, falls, inst_ok};
#[cfg(verus_keep_ghost)]
use super::check::Insn;
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{AttemptView, ChoiceC, Config, moved, nl_end};

verus! {

// ---- The template ----

/// `\R` under `PCRE2_BSR_UNICODE` (VT, FF and NEL too).
pub(crate) open spec fn nl_uni(p: Program<u8>) -> bool {
    p.bsr == Bsr::Unicode
}

/// The template's words.
pub(crate) open spec fn nl_len(uni: bool) -> int {
    if uni {
        21
    } else {
        15
    }
}

/// Where the template's `b` to the backtrack routine is, past the
/// compares.
pub(crate) open spec fn nl_t(q: int, uni: bool) -> int {
    q + if uni {
        13int
    } else {
        7int
    }
}

/// The template's first words at `q`: to `back` at the window's end, the
/// unit into w9, to `cr` at a CR.
pub(crate) open spec fn nl_head(q: int, back: int, cr: int) -> Seq<Insn> {
    seq![
        Insn::CmpX2X1,
        bc(q + 1, Cond::Hs, back),
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::CmpImm { n: 9, imm: 0x0d },
        bc(q + 4, Cond::Eq, cr),
    ]
}

/// The compares at `a` with the newlines of one unit but CR, each to
/// `one`: LF, and under `PCRE2_BSR_UNICODE` VT, FF and NEL.
pub(crate) open spec fn nl_ones(a: int, uni: bool, one: int) -> Seq<Insn> {
    if uni {
        seq![
            Insn::CmpImm { n: 9, imm: 0x0a },
            bc(a + 1, Cond::Eq, one),
            Insn::CmpImm { n: 9, imm: 0x0b },
            bc(a + 3, Cond::Eq, one),
            Insn::CmpImm { n: 9, imm: 0x0c },
            bc(a + 5, Cond::Eq, one),
            Insn::CmpImm { n: 9, imm: 0x85 },
            bc(a + 7, Cond::Eq, one),
        ]
    } else {
        seq![Insn::CmpImm { n: 9, imm: 0x0a }, bc(a + 1, Cond::Eq, one)]
    }
}

/// The template's last words at `t`: `b back` (no newline), then a CR's
/// way at `t + 1` (past it, and past an LF inside the window after it),
/// and the one-unit newlines' way at `t + 7`, to the end at `t + 8`.
pub(crate) open spec fn nl_tail(t: int, back: int) -> Seq<Insn> {
    seq![
        b_to(t, back),
        Insn::AddX2,
        Insn::CmpX2X1,
        bc(t + 3, Cond::Hs, t + 8),
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::CmpImm { n: 9, imm: 0x0a },
        bc(t + 6, Cond::Ne, t + 8),
        Insn::AddX2,
    ]
}

/// The template of `\R` at `q` (BT-R), `back` the backtrack routine.
#[verifier::opaque]
pub(crate) open spec fn nl_insns(q: int, back: int, uni: bool) -> Seq<Insn> {
    let t = nl_t(q, uni);
    nl_head(q, back, t + 1) + nl_ones(q + 5, uni, t + 7) + nl_tail(t, back)
}

/// [`nl_insns`]'s parts and length.
pub(crate) proof fn lemma_nl_len(q: int, back: int, uni: bool)
    ensures
        nl_insns(q, back, uni).len() == nl_len(uni),
        nl_insns(q, back, uni) == nl_head(q, back, nl_t(q, uni) + 1) + nl_ones(q + 5, uni, nl_t(q, uni) + 7) + nl_tail(
            nl_t(q, uni),
            back,
        ),
        nl_ones(q + 5, uni, nl_t(q, uni) + 7).len() == nl_t(q, uni) - q - 5,
{
    reveal(nl_insns);
}

/// What layer 1 asks of a `\R` at `k`: no site, and no bail class (a
/// UTF program's is refused, `vm::bt::utf_looks`).
pub(crate) open spec fn nl_ok(l: BtLay, k: int) -> bool {
    l.site[k] == -1 && !l.bail
}

// ---- The step over bytes ----

/// A unit other than CR that is a `\R` by itself.
pub(crate) open spec fn nl_one(u: int, uni: bool) -> bool {
    u == 0x0a || (uni && (u == 0x0b || u == 0x0c || u == 0x85))
}

/// Where `\R` at `pos` of the bytes `s` ends outside UTF mode.
pub(crate) open spec fn nl_byte(s: Seq<u8>, uni: bool, pos: int) -> Option<int> {
    if !(0 <= pos < s.len()) {
        None
    } else if s[pos] == 0x0d {
        if pos + 1 < s.len() && s[pos + 1] == 0x0a {
            Some(pos + 2)
        } else {
            Some(pos + 1)
        }
    } else if nl_one(s[pos] as int, uni) {
        Some(pos + 1)
    } else {
        None
    }
}

/// `nl_end` outside UTF mode is [`nl_byte`].
pub(crate) proof fn lemma_nl_byte(s: Seq<u8>, bsr: Bsr, pos: int)
    ensures
        nl_end(s, false, bsr, pos) == nl_byte(s, bsr == Bsr::Unicode, pos),
{
    reveal(crate::vm::spec::char_at_spec);
}

// ---- JS3': the template's run ----

/// `cmp w9, #imm; b.cond to` at `c`'s pc: two steps, to `to` where the
/// unit in w9 is taken, else on.
pub(crate) proof fn lemma_cmpb(is: Seq<Insn>, c: Bm, mem: BMem, imm: u32, cond: Cond, to: int) -> (d: Bm)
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
    ensures
        exec_b(is, c, mem, 2) == Some(d),
        d.m.x == c.m.x,
        d.blk == c.blk && d.fr == c.fr,
        d.m.pc == if (c.m.x[9] == imm as int) == (cond == Cond::Eq) {
            to
        } else {
            c.m.pc + 2
        },
{
    lemma_s_cmp9(is, c, mem, imm);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_bc(is, c1, mem, cond, to);
    let d = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, d, mem, 1, 1);
    d
}

/// What the template's run needs of `c` at `q`.
pub(crate) open spec fn nl_pre(is: Seq<Insn>, c: Bm, mem: BMem, q: int, back: int, uni: bool) -> bool {
    &&& at_code(is, q, nl_insns(q, back, uni))
    &&& c.m.pc == q
    &&& regs_ok(c.m)
    &&& c.m.x[1] == mem.subj.len()
    &&& 0 <= c.m.x[2] <= c.m.x[1]
    &&& c.m.x[1] < 0x8000_0000_0000_0000
    &&& 0 <= q
    &&& place(q + nl_len(uni))
    &&& place(back)
}

/// The CR's way at `t + 1` ([`nl_tail`]): past the CR, and past an LF
/// inside the window after it, to the end at `t + 8`.
proof fn lemma_nl_cr(is: Seq<Insn>, c: Bm, mem: BMem, t: int, back: int) -> (r: (nat, Bm))
    requires
        at_code(is, t, nl_tail(t, back)),
        c.m.pc == t + 1,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] < c.m.x[1],
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= t,
        place(t + 8),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept29(r.1, c),
        r.1.m.pc == t + 8,
        r.1.m.x[2] == if c.m.x[2] + 1 < mem.subj.len() && mem.subj[c.m.x[2] + 1] == 0x0a {
            c.m.x[2] + 2
        } else {
            c.m.x[2] + 1
        },
{
    let tl = nl_tail(t, back);
    let x2 = c.m.x[2];
    lemma_at(is, t, tl, 1);
    lemma_at(is, t, tl, 2);
    lemma_at(is, t, tl, 3);
    lemma_s_add2(is, c, mem);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_cmp21(is, c1, mem);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_s_bc(is, c2, mem, Cond::Hs, t + 8);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_then(is, c, c2, c3, mem, 2, 1);
    if x2 + 1 >= mem.subj.len() {
        return (3, c3);
    }
    lemma_at(is, t, tl, 4);
    lemma_at(is, t, tl, 5);
    lemma_at(is, t, tl, 6);
    lemma_s_unit(is, c3, mem);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    let c6 = lemma_cmpb(is, c4, mem, 0x0a, Cond::Ne, t + 8);
    lemma_then(is, c, c4, c6, mem, 4, 2);
    if mem.subj[x2 + 1] != 0x0a {
        return (6, c6);
    }
    lemma_at(is, t, tl, 7);
    lemma_s_add2(is, c6, mem);
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_then(is, c, c6, c7, mem, 6, 1);
    (7, c7)
}

/// The one-unit newlines' compares at `a` ([`nl_ones`]) of the unit `u`
/// in w9: to `one` at one of them, else on past them.
pub(crate) proof fn lemma_nl_ones(is: Seq<Insn>, c: Bm, mem: BMem, a: int, uni: bool, one: int) -> (r: (nat, Bm))
    requires
        at_code(is, a, nl_ones(a, uni, one)),
        c.m.pc == a,
        regs_ok(c.m),
        c.m.x[9] < 256,
        0 <= a,
        place(a + nl_ones(a, uni, one).len()),
        place(one),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.m.x == c.m.x,
        r.1.blk == c.blk && r.1.fr == c.fr,
        r.1.m.pc == if nl_one(c.m.x[9], uni) {
            one
        } else {
            a + nl_ones(a, uni, one).len()
        },
{
    let o = nl_ones(a, uni, one);
    let u = c.m.x[9];
    lemma_at(is, a, o, 0);
    lemma_at(is, a, o, 1);
    let c2 = lemma_cmpb(is, c, mem, 0x0a, Cond::Eq, one);
    if !uni || u == 0x0a {
        return (2, c2);
    }
    lemma_at(is, a, o, 2);
    lemma_at(is, a, o, 3);
    let c4 = lemma_cmpb(is, c2, mem, 0x0b, Cond::Eq, one);
    lemma_then(is, c, c2, c4, mem, 2, 2);
    if u == 0x0b {
        return (4, c4);
    }
    lemma_at(is, a, o, 4);
    lemma_at(is, a, o, 5);
    let c6 = lemma_cmpb(is, c4, mem, 0x0c, Cond::Eq, one);
    lemma_then(is, c, c4, c6, mem, 4, 2);
    if u == 0x0c {
        return (6, c6);
    }
    lemma_at(is, a, o, 6);
    lemma_at(is, a, o, 7);
    let c8 = lemma_cmpb(is, c6, mem, 0x85, Cond::Eq, one);
    lemma_then(is, c, c6, c8, mem, 6, 2);
    (8, c8)
}

/// The template's run from `q` ([`nl_insns`]): to its end with the
/// position where [`nl_byte`] ends, else to `back`, writing only the
/// position, x9 and the flags.
pub(crate) proof fn lemma_nl_run(is: Seq<Insn>, c: Bm, mem: BMem, q: int, back: int, uni: bool) -> (r: (nat, Bm))
    requires
        nl_pre(is, c, mem, q, back, uni),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept29(r.1, c),
        r.1.m.pc == match nl_byte(mem.subj, uni, c.m.x[2]) {
            Some(_) => q + nl_len(uni),
            None => back,
        },
        nl_byte(mem.subj, uni, c.m.x[2]) matches Some(e) ==> r.1.m.x[2] == e,
{
    let t = nl_t(q, uni);
    let x2 = c.m.x[2];
    let s = mem.subj;
    lemma_nl_len(q, back, uni);
    let hd = nl_head(q, back, t + 1);
    let o = nl_ones(q + 5, uni, t + 7);
    let tl = nl_tail(t, back);
    lemma_at_code_split(is, q, hd, o + tl);
    lemma_at_code_split(is, q + 5, o, tl);
    assert(q + 5 + o.len() == t);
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
    let c5 = lemma_cmpb(is, c3, mem, 0x0d, Cond::Eq, t + 1);
    lemma_then(is, c, c3, c5, mem, 3, 2);
    if s[x2] == 0x0d {
        let (j, d) = lemma_nl_cr(is, c5, mem, t, back);
        lemma_then(is, c, c5, d, mem, 5, j);
        return ((5 + j) as nat, d);
    }
    let (j, c6) = lemma_nl_ones(is, c5, mem, q + 5, uni, t + 7);
    lemma_then(is, c, c5, c6, mem, 5, j);
    if nl_one(s[x2] as int, uni) {
        lemma_at(is, t, tl, 7);
        lemma_s_add2(is, c6, mem);
        let d = exec_b(is, c6, mem, 1)->0;
        lemma_then(is, c, c6, d, mem, 5 + j, 1);
        return ((5 + j + 1) as nat, d);
    }
    lemma_at(is, t, tl, 0);
    lemma_s_b(is, c6, mem, back);
    let d = exec_b(is, c6, mem, 1)->0;
    lemma_then(is, c, c6, d, mem, 5 + j, 1);
    ((5 + j + 1) as nat, d)
}

// ---- JS3': the step ----

/// `vm_run_cs`'s step at a `\R` (VS-R-c).
proof fn lemma_vm_nl(p: Program<u8>, l: BtLay, v: AttemptView<u8>, mem: BMem, cfg: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is AnyNewline,
    ensures
        run_t(p, l, v, mem, cfg, st, f) == match crate::vm::spec::nl_next(p, v, cfg.pos) {
            Some(e) => run_t(p, l, v, mem, moved(cfg, cfg.pc + 1, e), st, (f - 1) as nat),
            None => back_t(p, l, v, mem, st, (f - 1) as nat),
        },
{
    reveal_with_fuel(crate::vm::spec_csm::vm_run_csm, 1);
}

/// A `\R`'s body ([`nl_insns`]): to the next head at the position past
/// the newline where `nl_next` finds one, else to the backtrack routine,
/// one `vm_run_cs` step either way.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_nl(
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
        p.insts@[cfg.pc] is AnyNewline,
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
{
    let k = cfg.pc;
    let q = c.m.pc;
    let x2 = c.m.x[2];
    let uni = nl_uni(p);
    assert(inst_ok(p, l, k));
    assert(nl_ok(l, k)) by {
        reveal(inst_ok);
    }
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    assert(falls(p, k));
    assert(k + 1 < p.insts@.len());
    lemma_charges(p, l, k + 1);
    assert(body_insns(p, l, k, q) == nl_insns(q, l.back, uni));
    lemma_nl_len(q, l.back, uni);
    assert(l.heads[k + 1] == q + nl_len(uni));
    let (j, d) = lemma_nl_run(is, c, mem, q, l.back, uni);
    let f1 = (f - 1) as nat;
    lemma_vm_nl(p, l, v, mem, cfg, st, f);
    lemma_nl_byte(v.s, p.bsr, x2);
    lemma_core_vars(c, d, mem, p, l, v, st);
    match nl_byte(v.s, uni, x2) {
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

/// `f` past the unit's load: the position before the window's end.
pub(crate) open spec fn nl_lt(f: Facts) -> Facts {
    Facts { lt: true, ..f }
}

/// The facts of the template ([`nl_insns`]) from [`bd`]: the bound's
/// compare and branch, the unit in w9 through the compares and the CR's
/// step, then past the CR ([`ut_out`]) its LF's bound and load, and the
/// one-unit newlines' step.
#[verifier::opaque]
pub(crate) open spec fn nl_f(uni: bool) -> Seq<Facts> {
    let s = bd();
    let o = ut_out(s);
    seq![s, fcf(s), nl_lt(s)] + same(nl_len(uni) - 9, fu(s)) + seq![o, fcf(o), nl_lt(o), fu(o), fu(o), fu(s)]
}

/// [`nl_f`]'s length and its words.
pub(crate) proof fn lemma_nl_f(uni: bool)
    ensures
        nl_f(uni).len() == nl_len(uni),
        nl_f(uni)[0] == bd(),
        nl_f(uni)[1] == fcf(bd()),
        nl_f(uni)[2] == nl_lt(bd()),
        forall|j: int| 3 <= j < nl_len(uni) - 6 ==> #[trigger] nl_f(uni)[j] == fu(bd()),
        nl_f(uni)[nl_len(uni) - 6] == ut_out(bd()),
        nl_f(uni)[nl_len(uni) - 5] == fcf(ut_out(bd())),
        nl_f(uni)[nl_len(uni) - 4] == nl_lt(ut_out(bd())),
        nl_f(uni)[nl_len(uni) - 3] == fu(ut_out(bd())),
        nl_f(uni)[nl_len(uni) - 2] == fu(ut_out(bd())),
        nl_f(uni)[nl_len(uni) - 1] == fu(bd()),
{
    reveal(nl_f);
    let s = bd();
    let o = ut_out(s);
    let a = seq![s, fcf(s), nl_lt(s)];
    let m = same(nl_len(uni) - 9, fu(s));
    let b = seq![o, fcf(o), nl_lt(o), fu(o), fu(o), fu(s)];
    assert(nl_f(uni) == a + m + b);
    assert forall|j: int| 3 <= j < nl_len(uni) - 6 implies #[trigger] nl_f(uni)[j] == fu(bd()) by {
        assert((a + m + b)[j] == m[j - 3]);
    }
}

/// What the template's certificate takes of the code around it at `q`:
/// the layout's facts, the words and their facts, its end's facts
/// [`bd`]'s at most, and the backtrack routine past it.
pub(crate) open spec fn nl_cpre(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, uni: bool) -> bool {
    &&& lctx(is, fs, sh, l)
    &&& 0 <= q
    &&& at_code(is, q, nl_insns(q, l.back, uni))
    &&& at_f(fs, q, nl_f(uni))
    &&& q + nl_len(uni) <= l.back
    &&& sub(fs[q + nl_len(uni)], bd())
}

/// The facts at word `j` of the template at `q`.
proof fn lemma_nl_fs(fs: Seq<Facts>, q: int, uni: bool, j: int)
    requires
        at_f(fs, q, nl_f(uni)),
        0 <= j < nl_len(uni),
    ensures
        fs[q + j] == nl_f(uni)[j],
{
    lemma_nl_f(uni);
}

/// The template's head ([`nl_head`]) and the one-unit compares
/// ([`nl_ones`]) are certified.
#[verifier::spinoff_prover]
proof fn lemma_nl_cert_head(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, uni: bool)
    requires
        nl_cpre(is, fs, sh, l, q, uni),
    ensures
        forall|x: int| q <= x < nl_t(q, uni) ==> #[trigger] lok(is, fs, sh, x),
{
    let t = nl_t(q, uni);
    lemma_nl_len(q, l.back, uni);
    lemma_nl_f(uni);
    let all = nl_insns(q, l.back, uni);
    let hd = nl_head(q, l.back, t + 1);
    let o = nl_ones(q + 5, uni, t + 7);
    assert forall|j: int| 0 <= j < nl_len(uni) implies #[trigger] is[q + j] == all[j] by {
        lemma_at(is, q, all, j);
    }
    assert forall|j: int| 0 <= j < 5 implies #[trigger] all[j] == hd[j] by {}
    assert forall|j: int| 5 <= j < t - q implies #[trigger] all[j] == o[j - 5] by {}
    assert forall|j: int| 0 <= j < nl_len(uni) implies #[trigger] fs[q + j] == nl_f(uni)[j] by {
        lemma_nl_fs(fs, q, uni, j);
    }
    lemma_nl_fs(fs, q, uni, t + 1 - q);
    lemma_nl_fs(fs, q, uni, t + 7 - q);
    lemma_br(q + 1, l.back);
    lemma_br(q + 4, t + 1);
    assert(is[q + 0] == hd[0] && is[q + 1] == hd[1] && is[q + 2] == hd[2] && is[q + 3] == hd[3] && is[q + 4] == hd[4]);
    assert(fs[q + 0] == bd() && fs[q + 1] == fcf(bd()) && fs[q + 2] == nl_lt(bd()));
    assert(fs[q + 3] == fu(bd()) && fs[q + 4] == fu(bd()) && fs[q + 5] == fu(bd()));
    assert(fs[t + 1] == fu(bd()) && fs[t + 7] == fu(bd()));
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 1));
    assert(lok(is, fs, sh, q + 2));
    assert(lok(is, fs, sh, q + 3));
    assert(lok(is, fs, sh, q + 4));
    assert forall|x: int| q + 5 <= x < t implies #[trigger] lok(is, fs, sh, x) by {
        lemma_nl_fs(fs, q, uni, x - q);
        lemma_nl_fs(fs, q, uni, x + 1 - q);
        assert(is[q + (x - q)] == o[x - q - 5]);
        if (x - q - 5) % 2 == 1 {
            lemma_br(x, t + 7);
        }
    }
    assert forall|x: int| q <= x < t implies #[trigger] lok(is, fs, sh, x) by {
        if x < q + 5 {
            assert(x == q || x == q + 1 || x == q + 2 || x == q + 3 || x == q + 4);
        }
    }
}

/// The template's tail ([`nl_tail`]) is certified.
#[verifier::spinoff_prover]
proof fn lemma_nl_cert_tail(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, uni: bool)
    requires
        nl_cpre(is, fs, sh, l, q, uni),
    ensures
        forall|x: int| nl_t(q, uni) <= x < q + nl_len(uni) ==> #[trigger] lok(is, fs, sh, x),
{
    let t = nl_t(q, uni);
    let e = q + nl_len(uni);
    assert(e == t + 8);
    lemma_nl_len(q, l.back, uni);
    lemma_nl_f(uni);
    let all = nl_insns(q, l.back, uni);
    let tl = nl_tail(t, l.back);
    assert forall|j: int| 0 <= j < 8 implies #[trigger] is[t + j] == tl[j] by {
        lemma_at(is, q, all, t - q + j);
        assert(all[t - q + j] == tl[j]);
    }
    let d = t - q;
    lemma_nl_fs(fs, q, uni, d);
    lemma_nl_fs(fs, q, uni, d + 1);
    lemma_nl_fs(fs, q, uni, d + 2);
    lemma_nl_fs(fs, q, uni, d + 3);
    lemma_nl_fs(fs, q, uni, d + 4);
    lemma_nl_fs(fs, q, uni, d + 5);
    lemma_nl_fs(fs, q, uni, d + 6);
    lemma_nl_fs(fs, q, uni, d + 7);
    assert(fs[t] == fu(bd()));
    assert(fs[t + 1] == fu(bd()));
    assert(fs[t + 2] == ut_out(bd()));
    assert(fs[t + 3] == fcf(ut_out(bd())));
    assert(fs[t + 4] == nl_lt(ut_out(bd())));
    assert(fs[t + 5] == fu(ut_out(bd())));
    assert(fs[t + 6] == fu(ut_out(bd())));
    assert(fs[t + 7] == fu(bd()));
    lemma_br(t, l.back);
    lemma_br(t + 3, e);
    lemma_br(t + 6, e);
    assert(is[t + 0] == tl[0] && is[t + 1] == tl[1] && is[t + 2] == tl[2] && is[t + 3] == tl[3]);
    assert(is[t + 4] == tl[4] && is[t + 5] == tl[5] && is[t + 6] == tl[6] && is[t + 7] == tl[7]);
    assert(lok(is, fs, sh, t));
    assert(lok(is, fs, sh, t + 1));
    assert(lok(is, fs, sh, t + 2));
    assert(lok(is, fs, sh, t + 3));
    assert(lok(is, fs, sh, t + 4));
    assert(lok(is, fs, sh, t + 5));
    assert(lok(is, fs, sh, t + 6));
    assert(lok(is, fs, sh, t + 7));
    assert forall|x: int| t <= x < e implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == t || x == t + 1 || x == t + 2 || x == t + 3 || x == t + 4 || x == t + 5 || x == t + 6 || x == t + 7);
    }
}

/// The template at `q` is certified (JS1, JS2): every word in the
/// profile, in bounds under its facts, keeping them along each edge, and
/// no back edge.
pub(crate) proof fn lemma_nl_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, uni: bool)
    requires
        nl_cpre(is, fs, sh, l, q, uni),
    ensures
        forall|x: int| q <= x < q + nl_len(uni) ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_nl_cert_head(is, fs, sh, l, q, uni);
    lemma_nl_cert_tail(is, fs, sh, l, q, uni);
}

} // verus!

verus! {

// ---- JS7 ----

/// JS7 of the template: its immediates are the newline units, constants
/// of `templates::cmp_const`, no value of the pattern's.
pub(crate) proof fn lemma_nl_lowered(q: int, back: int, uni: bool, c: super::btenc::Ctx)
    ensures
        super::btlowered::lowered(nl_insns(q, back, uni), c),
{
    lemma_nl_len(q, back, uni);
    let t = nl_t(q, uni);
    let a = nl_head(q, back, t + 1);
    let b = nl_ones(q + 5, uni, t + 7);
    let d = nl_tail(t, back);
    assert(super::btlowered::lowered(a, c));
    assert(super::btlowered::lowered(b, c));
    assert(super::btlowered::lowered(d, c));
    super::btlowered::lemma_cat(a, b, c);
    super::btlowered::lemma_cat(a + b, d, c);
}

} // verus!

verus! {


// ---- The flags rule ----

/// The template at `q` keeps the flags rule (`op::aflags_ok`), on to its
/// end: each `b.cond` follows its compare, and its branches go to the
/// backtrack routine, its own adds, and its end.
pub(crate) proof fn lemma_nl_flags(is: Seq<Insn>, q: int, back: int, uni: bool)
    requires
        is.len() <= super::btenc::MAX_WORDS,
        0 <= q,
        at_code(is, q, nl_insns(q, back, uni)),
        super::emit::flags::lab(is, back),
        super::emit::flags::lab(is, q + nl_insns(q, back, uni).len()),
    ensures
        super::op::aflags_in(is, q, q + nl_insns(q, back, uni).len()),
        super::emit::flags::lab(is, q),
{
    let e = q + nl_len(uni);
    lemma_nl_len(q, back, uni);
    let all = nl_insns(q, back, uni);
    assert forall|j: int| 0 <= j < nl_len(uni) implies #[trigger] is[q + j] == all[j] by {
        lemma_at(is, q, all, j);
    }
    assert forall|pc: int| q <= pc < e implies #[trigger] super::op::aflag_at(is, pc) by {
        lemma_nl_flag_at(is, q, back, uni, pc);
    }
    lemma_nl_lab(is, q, back, uni);
}

/// One instruction of [`lemma_nl_flags`], so that the template's three
/// parts are unfolded for one `pc` at a time.
#[verifier::spinoff_prover]
proof fn lemma_nl_flag_at(is: Seq<Insn>, q: int, back: int, uni: bool, pc: int)
    requires
        is.len() <= super::btenc::MAX_WORDS,
        0 <= q,
        q <= pc < q + nl_len(uni),
        nl_insns(q, back, uni).len() == nl_len(uni),
        forall|j: int| 0 <= j < nl_len(uni) ==> #[trigger] is[q + j] == nl_insns(q, back, uni)[j],
        super::emit::flags::lab(is, back),
        super::emit::flags::lab(is, q + nl_len(uni)),
    ensures
        super::op::aflag_at(is, pc),
{
    let t = nl_t(q, uni);
    let e = q + nl_len(uni);
    lemma_nl_len(q, back, uni);
    let all = nl_insns(q, back, uni);
    let hd = nl_head(q, back, t + 1);
    let o = nl_ones(q + 5, uni, t + 7);
    let tl = nl_tail(t, back);
    // Only the words this `pc` reads, each from its part.
    assert(all[t + 1 - q] == tl[1]);
    assert(all[t + 7 - q] == tl[7]);
    assert(is[q + (t + 1 - q)] == all[t + 1 - q]);
    assert(is[q + (t + 7 - q)] == all[t + 7 - q]);
    assert(is[t + 1] == Insn::AddX2);
    assert(is[t + 7] == Insn::AddX2);
    let j = pc - q;
    if j < 5 {
        assert(all[j] == hd[j]);
    } else if j < t - q {
        assert(all[j] == o[j - 5]);
    } else {
        assert(all[j] == tl[j - (t - q)]);
    }
    assert(is[q + (pc - q)] == all[pc - q]);
    if pc > q {
        let i = j - 1;
        if i < 5 {
            assert(all[i] == hd[i]);
        } else if i < t - q {
            assert(all[i] == o[i - 5]);
        } else {
            assert(all[i] == tl[i - (t - q)]);
        }
        assert(is[q + (pc - 1 - q)] == all[pc - 1 - q]);
    }
    lemma_br(pc, back);
    lemma_br(pc, t + 1);
    lemma_br(pc, t + 7);
    lemma_br(pc, e);
}

/// [`lemma_nl_flags`]'s template starts at a landing word (its first
/// compare), apart from [`lemma_nl_flag_at`].
proof fn lemma_nl_lab(is: Seq<Insn>, q: int, back: int, uni: bool)
    requires
        is.len() <= super::btenc::MAX_WORDS,
        0 <= q,
        nl_insns(q, back, uni).len() == nl_len(uni),
        forall|j: int| 0 <= j < nl_len(uni) ==> #[trigger] is[q + j] == nl_insns(q, back, uni)[j],
        super::emit::flags::lab(is, q + nl_len(uni)),
    ensures
        super::emit::flags::lab(is, q),
{
    let t = nl_t(q, uni);
    lemma_nl_len(q, back, uni);
    let all = nl_insns(q, back, uni);
    let hd = nl_head(q, back, t + 1);
    assert(all[0] == hd[0]);
    assert(is[q + 0] == all[0]);
}

} // verus!

verus! {

// ---- The certificate's dispatch ----

/// A `\R`'s body and its facts (`btcert::body_f`): the template's, as
/// many, from [`bd`].
pub(crate) proof fn lemma_body_nl_eq(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is AnyNewline,
    ensures
        body_insns(p, l, k, q) == nl_insns(q, l.back, nl_uni(p)),
        super::btcert::body_f(p, l, k) == nl_f(nl_uni(p)),
        super::btcert::body_f(p, l, k).len() == body_insns(p, l, k, q).len(),
        super::btcert::body_f(p, l, k).len() > 0 && super::btcert::body_f(p, l, k)[0] == bd(),
{
    reveal(super::btcert::body_f);
    lemma_nl_len(q, l.back, nl_uni(p));
    lemma_nl_f(nl_uni(p));
}

/// A `\R`'s body at `q` is certified.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_nl_cert(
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
        p.insts@[k] is AnyNewline,
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_body_nl_eq(p, l, k, q);
    lemma_nl_f(nl_uni(p));
    lemma_nl_len(q, l.back, nl_uni(p));
    lemma_nl_cert(is, fs, sh, l, q, nl_uni(p));
}

} // verus!

verus! {

// ---- The emitter's builder ----

/// Appends the body of the `\R` at `k` at `q` to `out`
/// (`btvalidate::tmpl_b`'s arm): [`nl_b`], stated as `body_insns`, so
/// that `tmpl_b` does not unfold the template (its arm took `tmpl_b`
/// from 19% to 74% of its rlimit).
pub(crate) fn nl_body_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is AnyNewline,
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + super::btsim::body_insns(*p, l.lay(), k as int, q as int),
{
    let _ = k;  // named by the contract only
    let uni = matches!(p.bsr, Bsr::Unicode);
    nl_b(out, q, l.back, uni);
    assert(super::btsim::body_insns(*p, l.lay(), k as int, q as int) == nl_insns(q as int, l.lay().back, uni));
}

/// Appends [`nl_insns`] at `q` to `out` (BT-R): `uni` under
/// `PCRE2_BSR_UNICODE`.
pub(crate) fn nl_b(out: &mut Ops, q: usize, back: usize, uni: bool)
    requires
        q < 0x0800_1000,
        back < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + nl_insns(q as int, back as int, uni),
{
    let ghost start = old(out)@;
    let t = if uni {
        q + 13
    } else {
        q + 7
    };
    out.push(Op::CmpPosLen);
    out.push(bc_x(q + 1, Cond::Hs, back));
    out.push(Op::LoadUnit { t: 9, m: 2 });
    out.push(Op::CmpWImm { n: 9, imm: 0x0d });
    out.push(bc_x(q + 4, Cond::Eq, t + 1));
    out.push(Op::CmpWImm { n: 9, imm: 0x0a });
    out.push(bc_x(q + 6, Cond::Eq, t + 7));
    if uni {
        out.push(Op::CmpWImm { n: 9, imm: 0x0b });
        out.push(bc_x(q + 8, Cond::Eq, t + 7));
        out.push(Op::CmpWImm { n: 9, imm: 0x0c });
        out.push(bc_x(q + 10, Cond::Eq, t + 7));
        out.push(Op::CmpWImm { n: 9, imm: 0x85 });
        out.push(bc_x(q + 12, Cond::Eq, t + 7));
    }
    out.push(b_to_x(t, back));
    out.push(Op::IncPos);
    out.push(Op::CmpPosLen);
    out.push(bc_x(t + 3, Cond::Hs, t + 8));
    out.push(Op::LoadUnit { t: 9, m: 2 });
    out.push(Op::CmpWImm { n: 9, imm: 0x0a });
    out.push(bc_x(t + 6, Cond::Ne, t + 8));
    out.push(Op::IncPos);
    proof {
        reveal(nl_insns);
    }
    assert(out@ =~= start + nl_insns(q as int, back as int, uni));
}

} // verus!

verus! {

// ---- The emitter's checks and lengths ----

/// [`inst_ok`] of the `\R` at `k`: [`nl_ok`], computed.
pub(crate) fn nl_inst_ok_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is AnyNewline,
    ensures
        r == inst_ok(*p, l.lay(), k as int),
{
    proof {
        reveal(inst_ok);
    }
    let ghost lay = l.lay();
    let site = l.site[k];
    assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
    matches!(p.insts[k], Inst::AnyNewline) && site == u32::MAX && !l.bail
}

/// [`tmpl_len`](super::btvalidate::tmpl_len) of the `\R` at `k`: its
/// charge, then its words ([`nl_len`]).
pub(crate) fn nl_tmpl_len_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is AnyNewline,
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
        21
    } else {
        15
    };
    c + w
}

/// [`lemma_tmpl_len`](super::btvalidate::lemma_tmpl_len) for a `\R`.
pub(crate) proof fn lemma_tmpl_len_nl(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is AnyNewline,
    ensures
        super::btsim::tmpl(p, l, k).len() == super::btvalidate::tmpl_len(p, l, k),
{
    reveal(super::btsim::tmpl);
    lemma_nl_len(l.heads[k] + super::btsim::chg_len(l.chg[k]), l.back, nl_uni(p));
}

} // verus!

verus! {

/// `btcert::lemma_body_eq`'s line for a call's or a called group's end
/// alone, for `btreccert::lemma_body_end`: with the `\R` arm beside them,
/// the whole `lemma_body_eq` took that lemma past its rlimit share.
pub(crate) proof fn lemma_body_eq_rec(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        p.insts@[k] is Recurse || p.insts@[k] is GroupEnd,
    ensures
        body_insns(p, l, k, q) == super::btrecurse::rec_insns(p, l, k, q),
        super::btcert::body_f(p, l, k) == super::btreccert::rec_f(p, l, k),
{
    reveal(super::btcert::body_f);
}

} // verus!
