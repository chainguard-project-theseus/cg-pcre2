//! BT-sr-u (#2027, docs/jit.md): native backtracking code for a script
//! run's check (`Inst::ScriptRun`) with the bail class, the layout of a
//! UTF program (verus/theorems/JIT-UTF-sr.md).
//!
//! - The template ([`sru_insns`], 13 words): the run's start from its
//!   register into x11, then a walk back on x15 from the position to the
//!   start, loading each unit, to the bail exit at a unit at or above
//!   0x80 (status 3: the VM answers), one call charged for each unit, on
//!   past the template once x15 reaches the start. The cursor's bound
//!   (`cmp x15, x1`) is never taken; it is the certificate's subject
//!   bound for the load.
//! - JS3' ([`lemma_sru_loop`], [`lemma_body_sru`]): where the template
//!   goes on, every unit from the start to the position is below 0x80
//!   ([`sru_ascii`]) and its cost is paid, as `vm::spec::sr_cost` says;
//!   such a run passes in either mode (SC1-L1, `lemma_sr_next_8bit`, for
//!   the layer-1 program; SC1-A, `lemma_sr_next_ascii`, for the UTF
//!   program in the read-set bridge, `btutf::reads_ascii`'s arm).
//! - JS1 and JS2 ([`sru_f`], [`lemma_body_sru_cert`]), the flags rule
//!   ([`lemma_sru_flags`]), JS7 ([`lemma_sru_lowered`]: 0x80 is
//!   `templates::wide_unit`) and the builder ([`sru_b`]).

use vstd::prelude::*;

use super::btvalidate::BtLayout;
use super::btvalidate::{b_to_x, bc_x, chg_b};
use super::check::Cond;
use super::op::{Op, Ops};
use crate::vm::prog::{Inst, Program};

#[cfg(verus_keep_ghost)]
use super::btcert::{at_f, bd, charged, chg_f, hd, lctx, lemma_br, lemma_chg, lok};
#[cfg(verus_keep_ghost)]
use super::btcheck::{Facts, Shape, sub};
#[cfg(verus_keep_ghost)]
use super::btenc::V0;
#[cfg(verus_keep_ghost)]
use super::btnative::{Nx, Way, at_body, at_head, lemma_body_code, lemma_charges, pend, way_ok};
#[cfg(verus_keep_ghost)]
use super::btref::{lemma_s_addimm, lemma_s_ldrb};
#[cfg(verus_keep_ghost)]
use super::btrep::lemma_s_subimm;
#[cfg(verus_keep_ghost)]
use super::btrun::{
    lemma_at, lemma_charge, lemma_s_b, lemma_s_bc, lemma_s_cmp9, lemma_s_cmpreg, lemma_s_ldr,
    lemma_then, place, regs_ok,
};
#[cfg(verus_keep_ghost)]
use super::btsim::{
    BMem, Bm, BtLay, b_to, b3_pc, bail_pc, bc, body_insns, bt_code, charges_ok, chg_insns, exec_b,
    inst_ok,
};
#[cfg(verus_keep_ghost)]
use super::btsr::sr_units;
#[cfg(verus_keep_ghost)]
use super::check::{Insn, m64, w32};
#[cfg(verus_keep_ghost)]
use super::sim::at_code;
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{AttemptView, ChoiceC, Config, moved, sr_cost, sr_next};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::units::CodeUnit;

verus! {

// ---- The template ----

/// The template of a script run's check with the bail class at `q`
/// (BT-sr-u), its start in register `r`: the start into x11, the cursor
/// x15 from the position down to it, each unit loaded and sent to the
/// bail exit at or above 0x80, one call charged for each. Opaque, as
/// `btsim::sr_insns` is.
#[verifier::opaque]
pub(crate) open spec fn sru_insns(q: int, l: BtLay, r: int) -> Seq<Insn> {
    seq![
        Insn::LdrBlk { t: 11, k: (V0 + l.nslots + r) as u32 },
        Insn::AddImm { d: 15, n: 2, imm: 0 },
        Insn::CmpReg { n: 11, m: 15 },
        bc(q + 3, Cond::Hs, q + 13),
        Insn::SubImm { d: 15, n: 15, imm: 1 },
        Insn::CmpReg { n: 15, m: 1 },
        bc(q + 6, Cond::Hs, b3_pc()),
        Insn::LdrbSubject { t: 9, m: 15 },
        Insn::CmpImm { n: 9, imm: 0x80 },
        bc(q + 9, Cond::Hs, b3_pc()),
    ] + chg_insns(q + 10, 1) + seq![b_to(q + 12, q + 2)]
}

/// The template's length, thirteen words.
pub(crate) proof fn lemma_sru_len(q: int, l: BtLay, r: int)
    ensures
        sru_insns(q, l, r).len() == 13,
{
    reveal(sru_insns);
    assert(chg_insns(q + 10, 1).len() == 2);
}

/// The units from `a` to `b` are below 0x80.
pub(crate) open spec fn sru_ascii(s: Seq<u8>, a: int, b: int) -> bool {
    forall|i: int| a <= i < b ==> (#[trigger] s[i]) < 0x80
}

/// What the check at `c` naming `reg` reads (`btutf::reads_ascii`'s arm):
/// the units from its start to the position, where it reads any.
pub(crate) open spec fn sr_reads(s: Seq<u8>, c: Config, reg: u32) -> bool {
    (reg as int) < c.regs.len() && 0 <= c.regs[reg as int] < c.pos ==> sru_ascii(s, c.regs[reg as int], c.pos)
}

/// The bridge (BT-sr-u): a script run's check whose units read are below
/// 0x80 ([`sr_reads`]) steps alike in a UTF program and outside UTF mode,
/// passing where it is specified (SC1-A, `script_run::lemma_sr_next_ascii`).
pub(crate) proof fn lemma_sru_mode(p: Program<u8>, v: AttemptView<u8>, c: Config, reg: u32, fuel: nat)
    requires
        fuel >= sr_cost(c, reg) ==> sr_reads(v.s, c, reg),
    ensures
        fuel >= sr_cost(c, reg) ==> sr_next(super::btsim::nonutf(p), v, c, reg) == sr_next(p, v, c, reg) && (sr_next(
            p,
            v,
            c,
            reg,
        ) is Some ==> sr_next(p, v, c, reg) == Some(true)),
{
    let q = super::btsim::nonutf(p);
    if fuel >= sr_cost(c, reg) && sr_next(p, v, c, reg) is Some {
        assert(sr_next(q, v, c, reg) is Some);
        assert forall|i: int|
            (reg as int) < c.regs.len() && c.regs[reg as int] <= i < c.pos implies (#[trigger] v.s[i]).spec_value()
            < 0x80 by {
            assert(sru_ascii(v.s, c.regs[reg as int], c.pos));
            assert(v.s[i] < 0x80);
        }
        crate::vm::script_run::lemma_sr_next_ascii(p, v, c, reg);
        crate::vm::script_run::lemma_sr_next_ascii(q, v, c, reg);
    }
}

/// The lazy cut (`btcut::lemma_run_cut`'s case, BT-sr-u): a script run's
/// check at a position inside the cut reads and steps the same in the
/// view cut at `f` as in the whole one, outside UTF mode.
pub(crate) proof fn lemma_sru_cut(q: Program<u8>, v: AttemptView<u8>, f: int, c: Config, reg: u32)
    requires
        !q.utf,
        0 <= f <= v.s.len(),
        c.pos <= f,
    ensures
        sr_reads(crate::vm::spec::cut_view(v, f).s, c, reg) == sr_reads(v.s, c, reg),
        sr_next(q, crate::vm::spec::cut_view(v, f), c, reg) == sr_next(q, v, c, reg),
{
    let w = crate::vm::spec::cut_view(v, f);
    assert(w.s.len() == f);
    assert forall|i: int| 0 <= i < f implies #[trigger] w.s[i] == v.s[i] by {}
    if sr_next(q, v, c, reg) is Some {
        crate::vm::script_run::lemma_sr_next_8bit(q, v, c, reg);
        assert(sr_next(q, w, c, reg) is Some);
        crate::vm::script_run::lemma_sr_next_8bit(q, w, c, reg);
    }
    if (reg as int) < c.regs.len() && c.regs[reg as int] < c.pos && c.regs[reg as int] >= 0 {
        assert(sru_ascii(w.s, c.regs[reg as int], c.pos) == sru_ascii(v.s, c.regs[reg as int], c.pos)) by {
            if sru_ascii(v.s, c.regs[reg as int], c.pos) {
                assert forall|i: int| c.regs[reg as int] <= i < c.pos implies (#[trigger] w.s[i]) < 0x80 by {
                    assert(w.s[i] == v.s[i]);
                }
            }
            if sru_ascii(w.s, c.regs[reg as int], c.pos) {
                assert forall|i: int| c.regs[reg as int] <= i < c.pos implies (#[trigger] v.s[i]) < 0x80 by {
                    assert(w.s[i] == v.s[i]);
                }
            }
        }
    }
}

/// The template's words, one by one.
proof fn lemma_sru_parts(is: Seq<Insn>, q: int, l: BtLay, r: int)
    requires
        at_code(is, q, sru_insns(q, l, r)),
    ensures
        at_code(is, q + 10, chg_insns(q + 10, 1)),
        sru_insns(q, l, r).len() == 13,
        is[q] == (Insn::LdrBlk { t: 11, k: (V0 + l.nslots + r) as u32 }),
        is[q + 1] == (Insn::AddImm { d: 15, n: 2, imm: 0 }),
        is[q + 2] == (Insn::CmpReg { n: 11, m: 15 }),
        is[q + 3] == bc(q + 3, Cond::Hs, q + 13),
        is[q + 4] == (Insn::SubImm { d: 15, n: 15, imm: 1 }),
        is[q + 5] == (Insn::CmpReg { n: 15, m: 1 }),
        is[q + 6] == bc(q + 6, Cond::Hs, b3_pc()),
        is[q + 7] == (Insn::LdrbSubject { t: 9, m: 15 }),
        is[q + 8] == (Insn::CmpImm { n: 9, imm: 0x80 }),
        is[q + 9] == bc(q + 9, Cond::Hs, b3_pc()),
        is[q + 12] == b_to(q + 12, q + 2),
        q + 13 <= is.len(),
{
    reveal(sru_insns);
    let t = sru_insns(q, l, r);
    let ch = chg_insns(q + 10, 1);
    assert(ch.len() == 2);
    assert(t.len() == 13);
    lemma_at(is, q, t, 0);
    lemma_at(is, q, t, 1);
    lemma_at(is, q, t, 2);
    lemma_at(is, q, t, 3);
    lemma_at(is, q, t, 4);
    lemma_at(is, q, t, 5);
    lemma_at(is, q, t, 6);
    lemma_at(is, q, t, 7);
    lemma_at(is, q, t, 8);
    lemma_at(is, q, t, 9);
    lemma_at(is, q, t, 12);
    assert forall|j: int| 0 <= j < ch.len() implies #[trigger] is[q + 10 + j] == ch[j] by {
        lemma_at(is, q, t, 10 + j);
        assert(t[10 + j] == ch[j]);
        assert(q + (10 + j) == q + 10 + j);
    }
}

// ---- JS3' ----

/// The walk of the template at `q` ([`sru_insns`]) from its head at
/// `q + 2`, the start in x11 and the cursor in x15: to the template's end
/// at `q + 13` where the units from the start to the cursor are below
/// 0x80 and w8 has a call for each, with that many fewer; else to the
/// bail exit or the bail class's; writing only w8, w9, x15 and the flags.
#[verifier::spinoff_prover]
proof fn lemma_sru_loop(is: Seq<Insn>, c: Bm, mem: BMem, q: int, l: BtLay, r: int) -> (res: (nat, Bm))
    requires
        at_code(is, q, sru_insns(q, l, r)),
        c.m.pc == q + 2,
        regs_ok(c.m),
        place(q),
        place(q + 13),
        c.m.x[15] <= c.m.x[1],
        c.m.x[1] == mem.subj.len(),
    ensures
        res.0 >= 1,
        exec_b(is, c, mem, res.0) == Some(res.1),
        res.1.blk == c.blk && res.1.fr == c.fr,
        regs_ok(res.1.m),
        forall|t: int| 0 <= t < 32 && t != 8 && t != 9 && t != 15 ==> #[trigger] res.1.m.x[t] == c.m.x[t],
        res.1.m.pc == q + 13 || res.1.m.pc == bail_pc() || res.1.m.pc == b3_pc(),
        res.1.m.pc == q + 13 ==> sru_ascii(mem.subj, c.m.x[11], c.m.x[15]) && w32(c.m.x[8]) >= sr_units(
            c.m.x[11],
            c.m.x[15],
        ) && w32(res.1.m.x[8]) == w32(c.m.x[8]) - sr_units(c.m.x[11], c.m.x[15]),
        sru_ascii(mem.subj, c.m.x[11], c.m.x[15]) && w32(c.m.x[8]) >= sr_units(c.m.x[11], c.m.x[15]) ==> res.1.m.pc
            == q + 13,
    decreases sr_units(c.m.x[11], c.m.x[15]),
{
    let x = c.m.x;
    lemma_sru_parts(is, q, l, r);
    lemma_s_cmpreg(is, c, mem, 11, 15);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_bc(is, c1, mem, Cond::Hs, q + 13);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    if x[11] >= x[15] {
        assert(c2.m.pc == q + 13 && c2.m.x == x);
        assert(sr_units(x[11], x[15]) == 0);
        return (2, c2);
    }
    assert(c2.m.pc == q + 4 && c2.m.x == x);
    let b = x[15] - 1;
    lemma_s_subimm(is, c2, mem, 15, 15, 1);
    let c3 = exec_b(is, c2, mem, 1)->0;
    assert(c3.m.x[15] == b);
    lemma_then(is, c, c2, c3, mem, 2, 1);
    lemma_s_cmpreg(is, c3, mem, 15, 1);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    lemma_s_bc(is, c4, mem, Cond::Hs, b3_pc());
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c4, c5, mem, 4, 1);
    assert(b < x[1]);
    assert(c5.m.pc == q + 7);
    lemma_s_ldrb(is, c5, mem, 9, 15);
    let c6 = exec_b(is, c5, mem, 1)->0;
    lemma_then(is, c, c5, c6, mem, 5, 1);
    let u = mem.subj[b];
    assert(c6.m.x[9] == u as int);
    assert(regs_ok(c6.m));
    lemma_s_cmp9(is, c6, mem, 0x80);
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_then(is, c, c6, c7, mem, 6, 1);
    lemma_s_bc(is, c7, mem, Cond::Hs, b3_pc());
    let c8 = exec_b(is, c7, mem, 1)->0;
    lemma_then(is, c, c7, c8, mem, 7, 1);
    if u >= 0x80 {
        assert(c8.m.pc == b3_pc());
        assert(!sru_ascii(mem.subj, x[11], x[15]));
        return (8, c8);
    }
    assert(c8.m.pc == q + 10);
    let (j9, c9) = lemma_charge(is, c8, mem, q + 10, 1);
    lemma_then(is, c, c8, c9, mem, 8, j9);
    if w32(x[8]) < 1 {
        assert(c9.m.pc == bail_pc());
        return (8 + j9, c9);
    }
    assert(c9.m.pc == q + 12);
    lemma_s_b(is, c9, mem, q + 2);
    let c10 = exec_b(is, c9, mem, 1)->0;
    lemma_then(is, c, c9, c10, mem, 8 + j9, 1);
    let a = w32(x[8]);
    assert(c10.m.x[8] == a - 1);
    vstd::arithmetic::div_mod::lemma_small_mod((a - 1) as nat, 0x1_0000_0000nat);
    assert(w32(c10.m.x[8]) == a - 1);
    assert(regs_ok(c10.m));
    assert(c10.m.x[11] == x[11] && c10.m.x[15] == b && c10.m.x[1] == x[1]);
    assert(sr_units(c10.m.x[11], c10.m.x[15]) == sr_units(x[11], x[15]) - 1);
    let (j11, c11) = lemma_sru_loop(is, c10, mem, q, l, r);
    lemma_then(is, c, c10, c11, mem, 9 + j9, j11);
    assert forall|t: int| 0 <= t < 32 && t != 8 && t != 9 && t != 15 implies #[trigger] c11.m.x[t] == x[t] by {
        assert(c11.m.x[t] == c10.m.x[t]);
        assert(c10.m.x[t] == c9.m.x[t]);
        assert(c9.m.x[t] == c8.m.x[t]);
        assert(c8.m.x[t] == c3.m.x[t]);
    }
    if c11.m.pc == q + 13 {
        assert forall|i: int| x[11] <= i < x[15] implies #[trigger] mem.subj[i] < 0x80 by {
            if i < b {
                assert(sru_ascii(mem.subj, x[11], b));
            }
        }
    }
    if sru_ascii(mem.subj, x[11], x[15]) && w32(x[8]) >= sr_units(x[11], x[15]) {
        assert(sru_ascii(mem.subj, x[11], b));
    }
    (9 + j9 + j11, c11)
}

/// A `ScriptRun` naming register `reg` in `run_t` (`vm_run_csm`'s arm),
/// with fuel at least its cost: on at the position past it with its
/// cost less, where the check passes.
proof fn lemma_run_cs_sru(
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    mem: BMem,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
    reg: u32,
)
    requires
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] == (Inst::ScriptRun { reg }),
        f >= sr_cost(cfg, reg),
        sr_next(p, v, cfg, reg) == Some(true),
    ensures
        super::btnative::run_t(p, l, v, mem, cfg, st, f) == super::btnative::run_t(
            p,
            l,
            v,
            mem,
            moved(cfg, cfg.pc + 1, cfg.pos),
            st,
            (f - sr_cost(cfg, reg)) as nat,
        ),
{
    reveal_with_fuel(crate::vm::spec_csm::vm_run_csm, 1);
}

/// `reads_ascii`'s step at a script run's check that passes for its
/// cost, over units below 0x80: the reads of where it goes.
proof fn lemma_reads_sru(p: Program<u8>, v: AttemptView<u8>, cfg: Config, st: Seq<ChoiceC>, f: nat, reg: u32)
    requires
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] == (Inst::ScriptRun { reg }),
        f >= sr_cost(cfg, reg),
        sr_next(p, v, cfg, reg) == Some(true),
        sr_reads(v.s, cfg, reg),
    ensures
        super::btutf::reads_ascii(p, v, moved(cfg, cfg.pc + 1, cfg.pos), st, (f - sr_cost(cfg, reg)) as nat)
            ==> super::btutf::reads_ascii(p, v, cfg, st, f),
{
    reveal_with_fuel(super::btutf::reads_ascii, 1);
}

/// A script run's body with the bail class ([`sru_insns`], BT-sr-u): to
/// the next head at the position with the check's cost paid where every
/// unit from its start is below 0x80 and w8 holds the cost, else to the
/// bail exit or the bail class's; keeping the read set.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_sru(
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
        p.insts@[cfg.pc] is ScriptRun,
        l.bail,
    ensures
        way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
{
    let k = cfg.pc;
    let q = c.m.pc;
    let reg = p.insts@[k]->ScriptRun_reg;
    let r = reg as int;
    assert(inst_ok(p, l, k));
    reveal(inst_ok);
    assert(r < l.nregs && k + 1 < p.insts@.len());
    lemma_body_code(is, p, l, k);
    assert(body_insns(p, l, k, q) == sru_insns(q, l, r));
    lemma_sru_len(q, l, r);
    assert(l.heads[k + 1] == q + 13);
    lemma_charges(p, l, k);
    lemma_charges(p, l, k + 1);
    assert(l.chg[k + 1] > 0) by {
        reveal(charges_ok);
    }
    assert(pend(l, k + 1) == 0);
    lemma_sru_parts(is, q, l, r);
    assert(0 <= l.heads[k + 1] < is.len());
    assert(is.len() <= super::btenc::MAX_WORDS);
    // The register's word: the run's start.
    let kw = V0 + l.nslots + r;
    assert(0 <= kw < c.blk.len());
    assert(c.blk[kw] == cfg.regs[r]);
    lemma_s_ldr(is, c, mem, 11, kw as u32);
    let c1 = exec_b(is, c, mem, 1)->0;
    assert(c1.m.x[11] == cfg.regs[r]);
    lemma_s_addimm(is, c1, mem, 15, 2, 0);
    let c2 = exec_b(is, c1, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod(cfg.pos as nat, m64() as nat);
    assert(c2.m.x[15] == cfg.pos);
    lemma_then(is, c, c1, c2, mem, 1, 1);
    assert(regs_ok(c2.m));
    let (j3, c3) = lemma_sru_loop(is, c2, mem, q, l, r);
    lemma_then(is, c, c2, c3, mem, 2, j3);
    let u = sr_units(cfg.regs[r], cfg.pos);
    assert(c2.m.x[8] == c.m.x[8]);
    if c3.m.pc == bail_pc() {
        return Way { j: 2 + j3, e: c3, nx: Nx::Bail };
    }
    if c3.m.pc == b3_pc() {
        return Way { j: 2 + j3, e: c3, nx: Nx::B3 };
    }
    assert(c3.m.pc == q + 13);
    assert(sru_ascii(v.s, cfg.regs[r], cfg.pos));
    // The state model's step: the check passes (SC1-L1) for its cost.
    assert(sr_cost(cfg, reg) == u + 1);
    assert(sr_next(p, v, cfg, reg) is Some);
    crate::vm::script_run::lemma_sr_next_8bit(p, v, cfg, reg);
    let f1 = (f - sr_cost(cfg, reg)) as nat;
    assert(w32(c.m.x[8]) + l.pre[k] <= f);
    lemma_run_cs_sru(p, l, v, mem, cfg, st, f, reg);
    lemma_reads_sru(p, v, cfg, st, f, reg);
    let n2 = moved(cfg, k + 1, cfg.pos);
    assert(c3.m.pc == l.heads[k + 1]);
    assert(c3.m.x[2] == cfg.pos);
    assert(w32(c3.m.x[8]) + pend(l, k + 1) <= f1);
    super::btnative::lemma_moved_vars(c.blk, l, cfg, k + 1, cfg.pos);
    assert(super::btnative::rel_core(c3, mem, p, l, v, st));
    assert(at_head(c3, mem, p, l, v, n2, st, f1));
    Way { j: 2 + j3, e: c3, nx: Nx::Head(n2, st, f1) }
}

} // verus!

verus! {

// ---- JS1 and JS2: the facts ----

/// The facts of the template ([`sru_insns`]): [`bd`] at the register's
/// load, [`hd`] from the cursor's set through the walk's head and its
/// exit test, the cursor's bound's flags, the cursor bounded at the load
/// (`l15`), [`hd`] at the unit's compare, the charge's from [`hd`], then
/// [`bd`] at the back edge, which the charge before it pays for (JS2).
#[verifier::opaque]
pub(crate) open spec fn sru_f() -> Seq<Facts> {
    let h = hd();
    seq![
        bd(), h, h, h, h, h,
        Facts { f151: true, ..h },
        Facts { l15: true, f151: true, ..h },
        h, h,
    ] + chg_f(1, h) + seq![bd()]
}

/// [`sru_f`]'s length and its first word.
pub(crate) proof fn lemma_sru_f()
    ensures
        sru_f().len() == 13,
        sru_f()[0] == bd(),
{
    reveal(sru_f);
}

/// A script run's check with the bail class at `q` is certified: the
/// register's load, the walk's test to the next head, the cursor's bound
/// and the unit's compare to the bail class's exit, the charge to the
/// bail exit, and the back edge to the walk's head past the charge.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_sru_cert(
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
        p.insts@[k] is ScriptRun,
        l.bail,
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_body_sru_eq(p, l, k, q);
    reveal(inst_ok);
    reveal(sru_insns);
    reveal(sru_f);
    let r = p.insts@[k]->ScriptRun_reg as int;
    let t = sru_insns(q, l, r);
    let ft = sru_f();
    assert(t.len() == 13);
    assert(ft.len() == 13);
    assert(e == q + 13);
    assert(fs[e] == hd());
    let kw = V0 + l.nslots + r;
    assert(0 <= kw < sh.bw);
    assert((kw as u32) as int == kw);
    lemma_br(q + 3, q + 13);
    lemma_br(q + 6, b3_pc());
    lemma_br(q + 9, b3_pc());
    lemma_br(q + 11, bail_pc());
    lemma_br(q + 12, q + 2);
    assert(t[10] == Insn::SubsW8 { imm: 1 });
    assert(t[11] == bc(q + 11, Cond::Lo, bail_pc()));
    assert(ft[10] == hd());
    assert(ft[11] == Facts { s8: true, ..hd() });
    assert forall|j: int| 0 <= j < 13 implies #[trigger] is[q + j] == t[j] && fs[q + j] == ft[j] by {
        lemma_at(is, q, t, j);
    }
    assert(is[q + 0] == t[0] && is[q + 1] == t[1] && is[q + 2] == t[2] && is[q + 3] == t[3]);
    assert(is[q + 4] == t[4] && is[q + 5] == t[5] && is[q + 6] == t[6] && is[q + 7] == t[7]);
    assert(is[q + 8] == t[8] && is[q + 9] == t[9] && is[q + 10] == t[10] && is[q + 11] == t[11]);
    assert(is[q + 12] == t[12]);
    assert(fs[q + 0] == ft[0] && fs[q + 1] == ft[1] && fs[q + 2] == ft[2] && fs[q + 3] == ft[3]);
    assert(fs[q + 4] == ft[4] && fs[q + 5] == ft[5] && fs[q + 6] == ft[6] && fs[q + 7] == ft[7]);
    assert(fs[q + 8] == ft[8] && fs[q + 9] == ft[9] && fs[q + 10] == ft[10] && fs[q + 11] == ft[11]);
    assert(fs[q + 12] == ft[12]);
    // The charge, from [`hd`], to [`bd`] past it.
    let ch = chg_insns(q + 10, 1);
    let cf = chg_f(1, hd());
    assert(ch.len() == 2 && cf.len() == 2);
    assert forall|j: int| 0 <= j < ch.len() implies #[trigger] is[q + 10 + j] == ch[j] by {
        assert(is[q + (10 + j)] == t[10 + j]);
        assert(q + (10 + j) == q + 10 + j);
    }
    assert forall|j: int| 0 <= j < cf.len() implies #[trigger] fs[q + 10 + j] == cf[j] by {
        assert(fs[q + (10 + j)] == ft[10 + j]);
        assert(q + (10 + j) == q + 10 + j);
    }
    assert(charged(hd()) == bd());
    assert(fs[q + 12] == bd());
    assert(sub(fs[q + 12], charged(hd())));
    lemma_chg(is, fs, sh, l, q + 10, 1, hd());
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
    assert(lok(is, fs, sh, q + 11));
    assert(lok(is, fs, sh, q + 12));
    assert forall|x: int| q <= x < e implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == q || x == q + 1 || x == q + 2 || x == q + 3 || x == q + 4 || x == q + 5 || x == q + 6 || x == q + 7
            || x == q + 8 || x == q + 9 || x == q + 10 || x == q + 11 || x == q + 12);
    }
}

/// A script run's body and its facts with the bail class
/// (`btcert::body_f`): the template's, as many, from [`bd`].
pub(crate) proof fn lemma_body_sru_eq(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is ScriptRun,
        l.bail,
    ensures
        body_insns(p, l, k, q) == sru_insns(q, l, p.insts@[k]->ScriptRun_reg as int),
        super::btcert::body_f(p, l, k) == sru_f(),
        super::btcert::body_f(p, l, k).len() == body_insns(p, l, k, q).len(),
        super::btcert::body_f(p, l, k).len() > 0 && super::btcert::body_f(p, l, k)[0] == bd(),
{
    reveal(super::btcert::body_f);
    lemma_sru_len(q, l, p.insts@[k]->ScriptRun_reg as int);
    lemma_sru_f();
}

} // verus!

verus! {

// ---- JS7 ----

/// JS7 of the template: the register's word offset, compares, branches,
/// a charge of one, the cursor's moves and 0x80
/// (`templates::wide_unit`); nothing of the pattern.
pub(crate) proof fn lemma_sru_lowered(q: int, l: BtLay, r: int)
    requires
        0 <= r < l.nregs,
    ensures
        super::btlowered::lowered(sru_insns(q, l, r), super::btlowered::cx(l)),
{
    reveal(sru_insns);
    assert(super::templates::wide_unit(0x80));
}

// ---- The flags rule ----

/// The template at `q` keeps the flags rule (`op::aflags_ok`), on to its
/// end: each `b.cond` follows its compare or its charge's `subs`, and
/// its branches go to its end, the bail exits and the walk's head, a
/// compare.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_sru_body_flags(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        super::btemit::flags::bctx(is, l),
        0 <= k < p.insts@.len(),
        p.insts@[k] is ScriptRun,
        l.bail,
        0 <= q,
        at_code(is, q, body_insns(p, l, k, q)),
        super::emit::flags::lab(is, q + body_insns(p, l, k, q).len()),
    ensures
        super::op::aflags_in(is, q, q + body_insns(p, l, k, q).len()),
        super::emit::flags::lab(is, q),
{
    reveal(sru_insns);
    let t = sru_insns(q, l, p.insts@[k]->ScriptRun_reg as int);
    assert(body_insns(p, l, k, q) == t);
    assert(t.len() == 13);
    assert(super::btenc::MAX_WORDS < 0x4_0000);
    assert forall|x: int| q <= x < q + 13 implies #[trigger] super::op::aflag_at(is, x) by {
        lemma_sru_flag_at(is, q, l, p.insts@[k]->ScriptRun_reg as int, x);
    }
    super::emit::flags::lemma_at(is, q, t, q);
}

/// One instruction of [`lemma_sru_body_flags`].
#[verifier::spinoff_prover]
proof fn lemma_sru_flag_at(is: Seq<Insn>, q: int, l: BtLay, r: int, pc: int)
    requires
        super::btemit::flags::bx(is),
        0 <= q,
        q <= pc < q + 13,
        at_code(is, q, sru_insns(q, l, r)),
        super::emit::flags::lab(is, q + 13),
    ensures
        super::op::aflag_at(is, pc),
{
    reveal(sru_insns);
    let t = sru_insns(q, l, r);
    assert(t.len() == 13);
    assert(super::btenc::MAX_WORDS < 0x4_0000);
    assert forall|j: int| 0 <= j < 13 implies #[trigger] is[q + j] == t[j] by {
        lemma_at(is, q, t, j);
    }
    lemma_br(pc, q + 2);
    lemma_br(pc, q + 13);
    lemma_br(pc, b3_pc());
    lemma_br(pc, bail_pc());
    assert(is[q + 2] == t[2]);
    assert(is[q + (pc - q)] == t[pc - q]);
    if pc > q {
        assert(is[q + (pc - 1 - q)] == t[pc - 1 - q]);
    }
}

} // verus!

verus! {

// ---- The emitter's builder ----

/// Appends [`sru_insns`] for the script run's check at `k` at `q` to
/// `out` (`btvalidate::tmpl_b`'s arm, BT-sr-u), stated as `body_insns`.
pub(crate) fn sru_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        super::btvalidate::tmpl_pre(*p, l, k as int),
        p.insts@[k as int] is ScriptRun,
        l.bail,
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + super::btsim::body_insns(*p, l.lay(), k as int, q as int),
{
    let ghost start = old(out)@;
    let ghost lay = l.lay();
    let vreg = super::btenc::V0 + l.nslots;
    assert(inst_ok(*p, lay, k as int));
    proof {
        reveal(inst_ok);
        assert(b3_pc() == 6);
    }
    if let Inst::ScriptRun { reg } = p.insts[k] {
        out.push(Op::LoadBlk { t: 11, k: vreg + reg });
        out.push(Op::AddImm { d: 15, n: 2, imm: 0 });
        out.push(Op::CmpReg { n: 11, m: 15 });
        out.push(bc_x(q + 3, Cond::Hs, q + 13));
        out.push(Op::SubImm { d: 15, n: 15, imm: 1 });
        out.push(Op::CmpReg { n: 15, m: 1 });
        out.push(bc_x(q + 6, Cond::Hs, 6));
        out.push(Op::LoadUnit { t: 9, m: 15 });
        out.push(Op::CmpWImm { n: 9, imm: 0x80 });
        out.push(bc_x(q + 9, Cond::Hs, 6));
        chg_b(out, q + 10, 1);
        out.push(b_to_x(q + 12, q + 2));
        proof {
            reveal(sru_insns);
        }
        assert(out@ =~= start + sru_insns(q as int, lay, reg as int));
    }
}

} // verus!
