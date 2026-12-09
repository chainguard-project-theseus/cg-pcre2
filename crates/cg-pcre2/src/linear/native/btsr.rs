//! JS3' for the backtracking profile, the script run's template (BT-sr,
//! #1600, docs/jit.md): outside UTF mode a `ScriptRun` steps as the VM
//! spec's state-model run does (`vm::spec::sr_next`, `vm::spec::sr_cost`).
//!
//! - The template ([`lemma_sr_loop`], `btsim::sr_insns`): the run's start
//!   from its register into x11, then one call charged for each unit from
//!   it to the position, to the bail exit when the calls run out, else on
//!   past the template.
//! - The step ([`lemma_body_sr`]): outside UTF mode every run of 8-bit
//!   units passes (`script_run::lemma_sr_next_8bit`), so the check goes
//!   on at the position, for the check's cost in fuel: the head's charge
//!   pays its step, the loop one call for each unit it read.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btenc::V0;
#[cfg(verus_keep_ghost)]
use super::btnative::{Nx, Way, at_body, at_head, lemma_body_code, lemma_charges, pend, way_ok};
#[cfg(verus_keep_ghost)]
use super::btref::lemma_s_addimm;
#[cfg(verus_keep_ghost)]
use super::btrun::{
    kept_but, lemma_at, lemma_charge, lemma_s_b, lemma_s_bc, lemma_s_cmpreg, lemma_s_ldr,
    lemma_then, place, regs_ok,
};
#[cfg(verus_keep_ghost)]
use super::btsim::{
    BMem, Bm, BtLay, b_to, bail_pc, bc, body_insns, bt_code, charges_ok, chg_insns, exec_b,
    inst_ok, sr_insns,
};
#[cfg(verus_keep_ghost)]
use super::check::{Cond, Insn, m64, w32};
#[cfg(verus_keep_ghost)]
use super::sim::at_code;
#[cfg(verus_keep_ghost)]
use crate::vm::prog::{Inst, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{AttemptView, ChoiceC, Config, moved, sr_cost, sr_next};

verus! {

/// The units a script run's loop charges for from the start `a` to the
/// position `b`: none for a start at or past the position.
pub(crate) open spec fn sr_units(a: int, b: int) -> int {
    if a < b {
        b - a
    } else {
        0
    }
}

/// The template's length, seven words, with [`sr_insns`] opaque.
pub(crate) proof fn lemma_sr_len(q: int, l: BtLay, r: int)
    ensures
        sr_insns(q, l, r).len() == 7,
{
    reveal(sr_insns);
    assert(chg_insns(q + 3, 1).len() == 2);
}

/// JS7 of the template (`btlowered::lemma_tmpl`'s arm, here so that its
/// words stay out of that proof): the register's word offset, compares,
/// branches, a charge of one and an add of one; nothing of the pattern.
pub(crate) proof fn lemma_sr_lowered(q: int, l: BtLay, r: int)
    requires
        0 <= r < l.nregs,
    ensures
        super::btlowered::lowered(sr_insns(q, l, r), super::btlowered::cx(l)),
{
    reveal(sr_insns);
}

/// The template's middle, its charge, at `q + 3`.
proof fn lemma_sr_parts(is: Seq<Insn>, q: int, l: BtLay, r: int)
    requires
        at_code(is, q, sr_insns(q, l, r)),
    ensures
        at_code(is, q + 3, chg_insns(q + 3, 1)),
        sr_insns(q, l, r).len() == 7,
        is[q] == (Insn::LdrBlk { t: 11, k: (V0 + l.nslots + r) as u32 }),
        is[q + 1] == (Insn::CmpReg { n: 2, m: 11 }),
        is[q + 2] == bc(q + 2, Cond::Ls, q + 7),
        is[q + 5] == (Insn::AddImm { d: 11, n: 11, imm: 1 }),
        is[q + 6] == b_to(q + 6, q + 1),
        q + 7 <= is.len(),
{
    reveal(sr_insns);
    let t = sr_insns(q, l, r);
    let ch = chg_insns(q + 3, 1);
    assert(ch.len() == 2);
    assert(t.len() == 7);
    lemma_at(is, q, t, 0);
    lemma_at(is, q, t, 1);
    lemma_at(is, q, t, 2);
    lemma_at(is, q, t, 5);
    lemma_at(is, q, t, 6);
    assert forall|j: int| 0 <= j < ch.len() implies #[trigger] is[q + 3 + j] == ch[j] by {
        lemma_at(is, q, t, 3 + j);
        assert(t[3 + j] == ch[j]);
        assert(q + (3 + j) == q + 3 + j);
    }
}

/// The unit loop of a script run's template at `q` ([`sr_insns`]), from
/// its head at `q + 1` with the cursor in x11: one call charged for each
/// unit from the cursor to the position, to the template's end at `q + 7`
/// with that many fewer calls in w8 when they are there, else to the bail
/// exit; writing only w8, x11 and the flags.
#[verifier::spinoff_prover]
proof fn lemma_sr_loop(is: Seq<Insn>, c: Bm, mem: BMem, q: int, l: BtLay, r: int) -> (res: (nat, Bm))
    requires
        at_code(is, q, sr_insns(q, l, r)),
        c.m.pc == q + 1,
        regs_ok(c.m),
        place(q),
        place(q + 7),
        c.m.x[2] < 0x8000_0000_0000_0000,
        c.m.x[11] < 0x8000_0000_0000_0000,
    ensures
        res.0 >= 1,
        exec_b(is, c, mem, res.0) == Some(res.1),
        res.1.blk == c.blk && res.1.fr == c.fr,
        kept_but(res.1.m, c.m, 8, 11),
        w32(c.m.x[8]) >= sr_units(c.m.x[11], c.m.x[2]) ==> res.1.m.pc == q + 7 && w32(res.1.m.x[8]) == w32(c.m.x[8])
            - sr_units(c.m.x[11], c.m.x[2]),
        w32(c.m.x[8]) < sr_units(c.m.x[11], c.m.x[2]) ==> res.1.m.pc == bail_pc(),
    decreases sr_units(c.m.x[11], c.m.x[2]),
{
    let x = c.m.x;
    lemma_sr_parts(is, q, l, r);
    lemma_s_cmpreg(is, c, mem, 2, 11);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_bc(is, c1, mem, Cond::Ls, q + 7);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    if x[2] <= x[11] {
        assert(c2.m.pc == q + 7 && c2.m.x == x);
        return (2, c2);
    }
    assert(c2.m.pc == q + 3 && c2.m.x == x);
    let (j3, c3) = lemma_charge(is, c2, mem, q + 3, 1);
    lemma_then(is, c, c2, c3, mem, 2, j3);
    if w32(x[8]) < 1 {
        return (2 + j3, c3);
    }
    assert(c3.m.pc == q + 5);
    lemma_s_addimm(is, c3, mem, 11, 11, 1);
    let c4 = exec_b(is, c3, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod((x[11] + 1) as nat, m64() as nat);
    assert(c4.m.x[11] == x[11] + 1);
    lemma_s_b(is, c4, mem, q + 1);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 2 + j3, 1);
    lemma_then(is, c, c4, c5, mem, 3 + j3, 1);
    let a = w32(x[8]);
    assert(c5.m.x[8] == a - 1);
    vstd::arithmetic::div_mod::lemma_small_mod((a - 1) as nat, 0x1_0000_0000nat);
    assert(w32(c5.m.x[8]) == a - 1);
    assert(regs_ok(c5.m));
    assert(c5.m.x[2] == x[2]);
    assert(sr_units(c5.m.x[11], c5.m.x[2]) == sr_units(x[11], x[2]) - 1);
    let (j6, c6) = lemma_sr_loop(is, c5, mem, q, l, r);
    lemma_then(is, c, c5, c6, mem, 4 + j3, j6);
    assert forall|t: int| 0 <= t < 32 && t != 8 && t != 11 implies #[trigger] c6.m.x[t] == x[t] by {
        assert(c6.m.x[t] == c5.m.x[t]);
        assert(c5.m.x[t] == c4.m.x[t]);
        assert(c4.m.x[t] == c3.m.x[t]);
        assert(c3.m.x[t] == c2.m.x[t]);
    }
    (4 + j3 + j6, c6)
}

/// A `ScriptRun` naming register `reg` in `vm_run_cs`, with fuel at least
/// its cost ([`sr_cost`]): on at the position past it with its cost less,
/// where the check passes.
proof fn lemma_run_cs_sr(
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

/// A script run's body ([`sr_insns`], BT-sr): outside UTF mode, in a
/// layout with no bail class, to the next head at the position with the
/// check's cost paid where w8 holds it, else to the bail exit. The
/// template and the next head past it are `btnative::lemma_body_code`'s,
/// the register and the layout `inst_ok`'s. With the bail class (UTF
/// mode, BT-sr-u) it is `btsru::lemma_body_sru`'s.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_sr(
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
    ensures
        way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
{
    // With the bail class (BT-sr-u): `btsru`'s template.
    if l.bail {
        return super::btsru::lemma_body_sru(is, mem, p, l, v, c, cfg, st, f);
    }
    let k = cfg.pc;
    let q = c.m.pc;
    let reg = p.insts@[k]->ScriptRun_reg;
    let r = reg as int;
    // The layout (BT-sr's `inst_ok` arm): the register, something past
    // the check, verbs and no bail class.
    assert(inst_ok(p, l, k));
    reveal(inst_ok);
    assert(r < l.nregs && k + 1 < p.insts@.len() && !l.bail);
    // The template at the body, and the next head past it.
    lemma_body_code(is, p, l, k);
    assert(body_insns(p, l, k, q) == sr_insns(q, l, r));
    lemma_sr_len(q, l, r);
    assert(l.heads[k + 1] == q + 7);
    lemma_charges(p, l, k);
    lemma_charges(p, l, k + 1);
    // The next head charges: a script run's check is not straight.
    assert(l.chg[k + 1] > 0) by {
        reveal(charges_ok);
    }
    assert(pend(l, k + 1) == 0);
    lemma_sr_parts(is, q, l, r);
    assert(0 <= l.heads[k + 1] < is.len());
    assert(q + 7 < is.len());
    assert(is.len() <= super::btenc::MAX_WORDS);
    // The register's word: the run's start.
    let kw = V0 + l.nslots + r;
    assert(0 <= kw < c.blk.len());
    assert(c.blk[kw] == cfg.regs[r]);
    lemma_s_ldr(is, c, mem, 11, kw as u32);
    let c1 = exec_b(is, c, mem, 1)->0;
    assert(c1.m.x[11] == cfg.regs[r]);
    assert(regs_ok(c1.m));
    let (j2, c2) = lemma_sr_loop(is, c1, mem, q, l, r);
    lemma_then(is, c, c1, c2, mem, 1, j2);
    let u = sr_units(cfg.regs[r], cfg.pos);
    assert(c1.m.x[8] == c.m.x[8]);
    if w32(c.m.x[8]) < u {
        return Way { j: 1 + j2, e: c2, nx: Nx::Bail };
    }
    // The state model's step: the check passes (SC1-L1) for its cost.
    assert(sr_cost(cfg, reg) == u + 1);
    assert(sr_next(p, v, cfg, reg) is Some);
    crate::vm::script_run::lemma_sr_next_8bit(p, v, cfg, reg);
    let f1 = (f - sr_cost(cfg, reg)) as nat;
    assert(w32(c.m.x[8]) + l.pre[k] <= f);
    lemma_run_cs_sr(p, l, v, mem, cfg, st, f, reg);
    let n2 = moved(cfg, k + 1, cfg.pos);
    assert(c2.m.pc == l.heads[k + 1]);
    assert(c2.m.x[2] == cfg.pos);
    assert(w32(c2.m.x[8]) + pend(l, k + 1) <= f1);
    super::btnative::lemma_moved_vars(c.blk, l, cfg, k + 1, cfg.pos);
    assert(super::btnative::rel_core(c2, mem, p, l, v, st));
    assert(at_head(c2, mem, p, l, v, n2, st, f1));
    Way { j: 1 + j2, e: c2, nx: Nx::Head(n2, st, f1) }
}

} // verus!
