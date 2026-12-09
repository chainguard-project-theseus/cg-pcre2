//! JS3' for the backtracking profile, the counted groups' templates
//! (BT-count, #1469, docs/jit.md section 3.10): a counted group's test
//! (`Repeat`), a group repeat's empty-iteration check (`NullCheck`) and a
//! count's increment (`RegIncr`) step as the VM spec's state-model run
//! does (`vm::spec::count_next_c`, VS-count; `spec::state_step`).
//!
//! - `Repeat` ([`lemma_body_repeat`], `btsim::count_insns`): its count
//!   from its register; below the minimum on to the body, at or past the
//!   maximum to the exit, else its choice point pushed as a `Split`'s is
//!   (`ChoiceC::At`, resuming at `btsim::count_res`, the exit for a
//!   greedy one and the body for a lazy one) and on the other way.
//! - `NullCheck` ([`lemma_body_null`]): to the exit where its register is
//!   the position, else on.
//! - `RegIncr` ([`lemma_body_incr`], `btsim::incr_insns`): its register
//!   one more, or the bail exit at `btsim::incr_cap`, so that every
//!   register stays below `2^63` (`btnative::vars_fit`).
//!
//! A program with a `Repeat` or a `NullCheck` is laid out as one with
//! verbs (`btsim::lay_nc`): a context map that follows both their ways
//! (`spec::ctx_moves`), answers over `vm_run_cv`. In UTF mode it has the
//! bail class (BT-u-cv): neither reads a unit, so each step keeps the
//! read set (`btutf::lemma_reads_cnt`). Both end
//! their block (`btsim::straight`), and their exits charge
//! (`btsim::goes_to`).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btenc::V0;
#[cfg(verus_keep_ghost)]
use super::btnative::{
    Nx, Way, at_body, at_head, frame_enc, fw_l, lemma_body_code, lemma_charges, lemma_core_vars,
    lemma_enc_words, lemma_fw, lemma_moved_vars, lemma_push_fr, lemma_stack_push, pend, rel_core,
    run_t, var_word, way_ok, way_reads,
};
#[cfg(verus_keep_ghost)]
use super::btref::lemma_s_addimm;
#[cfg(verus_keep_ghost)]
use super::btrun::{
    lemma_at, lemma_push, lemma_s_b, lemma_s_bc, lemma_s_cmpreg, lemma_s_ldr, lemma_store,
    lemma_then, lemma_var_write, place, regs_ok, same_but_vars, vars_enc,
};
#[cfg(verus_keep_ghost)]
use super::btsim::{
    BMem, Bm, BtLay, b_to, bail_pc, body_insns, bt_code, charges_ok, count_insns, count_max,
    count_res, d0, data_at, exec_b, falls, goes_to, incr_cap, incr_insns, inst_ok, lay_nc, nv,
    push_insns, push_len, store_insns, straight,
};
#[cfg(verus_keep_ghost)]
use super::btutf::{lemma_reads_cnt, lemma_reads_state, reads_ascii};
#[cfg(verus_keep_ghost)]
use super::check::{Cond, Insn, m64};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
#[cfg(verus_keep_ghost)]
use crate::vm::prog::{Inst, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    AttemptView, ChoiceC, Config, count_inst, count_next_c, count_stack, moved, no_count,
    state_step, vm_run_cs,
};

verus! {

// ---- The layout ----

/// A program with a counted group's test or an empty-iteration check has
/// a layout with verbs (`btsim::bt_code_u`'s [`lay_nc`]).
pub(crate) proof fn lemma_count_lay(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int)
    requires
        bt_code(is, p, l),
        0 <= k < p.insts@.len(),
        count_inst(p.insts@[k]),
    ensures
        l.verbs,
{
    reveal(lay_nc);
    assert(!no_count(p)) by {
        assert(count_inst(p.insts@[k]));
    }
}

/// The heads a counted group's test or an empty-iteration check at `k`
/// goes to charge: the next one (it ends its block) and its exit (a
/// branch's target), and a `Repeat`'s choice point's
/// ([`count_res`]) is one of them.
pub(crate) proof fn lemma_count_heads(p: Program<u8>, l: BtLay, k: int)
    requires
        charges_ok(p, l),
        0 <= k,
        k + 1 < p.insts@.len(),
        (p.insts@[k] matches Inst::Repeat { exit, .. } && (exit as int) < p.insts@.len()) || (
        p.insts@[k] matches Inst::NullCheck { exit, .. } && (exit as int) < p.insts@.len()),
    ensures
        l.chg[k + 1] > 0,
        p.insts@[k] matches Inst::Repeat { exit, .. } ==> l.chg[exit as int] > 0,
        p.insts@[k] matches Inst::NullCheck { exit, .. } ==> l.chg[exit as int] > 0,
        p.insts@[k] is Repeat ==> 0 <= count_res(p.insts@[k], k) < p.insts@.len() && l.chg[count_res(
            p.insts@[k],
            k,
        )] > 0,
{
    reveal(charges_ok);
    assert(!straight(p.insts@[k]));
    assert(0 <= l.chg[k + 1]);
    match p.insts@[k] {
        Inst::Repeat { exit, .. } => {
            assert(goes_to(p.insts@[k], k, exit as int));
        },
        Inst::NullCheck { exit, .. } => {
            assert(goes_to(p.insts@[k], k, exit as int));
        },
        _ => {},
    }
}

// ---- The state model's steps ----

/// `vm_run_cs`'s step at a counted group's test or an empty-iteration
/// check.
proof fn lemma_vm_count(p: Program<u8>, l: BtLay, v: AttemptView<u8>, mem: BMem, cfg: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= cfg.pc < p.insts@.len(),
        count_inst(p.insts@[cfg.pc]),
    ensures
        run_t(p, l, v, mem, cfg, st, f) == match count_next_c(cfg, p.insts@[cfg.pc]) {
            Some((t, x)) => run_t(p, l, v, mem, moved(cfg, t, cfg.pos), count_stack(st, x), (f - 1) as nat),
            None => None,
        },
{
    reveal_with_fuel(crate::vm::spec_csm::vm_run_csm, 1);
}

/// `vm_run_cs`'s step at a `RegIncr`, a state item.
proof fn lemma_vm_incr(p: Program<u8>, l: BtLay, v: AttemptView<u8>, mem: BMem, cfg: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is RegIncr,
    ensures
        run_t(p, l, v, mem, cfg, st, f) == match state_step(p.insts@[cfg.pc], cfg) {
            Some(n) => run_t(p, l, v, mem, n, st, (f - 1) as nat),
            None => None,
        },
{
    reveal_with_fuel(crate::vm::spec_csm::vm_run_csm, 1);
}

// ---- The empty-iteration check ----

/// A `NullCheck`'s body ([`count_insns`]): to its exit's head where its
/// register holds the position, else to the next head; one `vm_run_cs`
/// step either way.
#[verifier::spinoff_prover]
proof fn lemma_body_null(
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
        p.insts@[cfg.pc] is NullCheck,
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
{
    let k = cfg.pc;
    let q = c.m.pc;
    let pos = cfg.pos;
    let inst = p.insts@[k];
    let (reg, exit) = match inst {
        Inst::NullCheck { reg, exit } => (reg as int, exit as int),
        _ => (0int, 0int),
    };
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    assert(inst_ok(p, l, k));
    reveal(inst_ok);
    assert(reg < l.nregs && exit < p.insts@.len());
    assert(falls(p, k));
    assert(k + 1 < p.insts@.len());
    lemma_count_heads(p, l, k);
    let t = count_insns(p, l, k, q);
    assert(body_insns(p, l, k, q) == t);
    assert(t.len() == 3);
    let w = V0 + l.nslots + reg;
    let eh = l.heads[exit];
    assert(l.heads[k + 1] == q + 3);
    assert(0 <= eh < is.len());
    assert(c.blk[w] == cfg.regs[reg]);
    assert(0 <= c.blk[w] < m64());
    lemma_at(is, q, t, 0);
    lemma_at(is, q, t, 1);
    lemma_at(is, q, t, 2);
    lemma_s_ldr(is, c, mem, 11, w as u32);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_cmpreg(is, c1, mem, 2, 11);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_s_bc(is, c2, mem, Cond::Eq, eh);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    let tt = if cfg.regs[reg] == pos {
        exit
    } else {
        k + 1
    };
    assert(count_next_c(cfg, inst) == Some((tt, None::<Config>)));
    assert(count_stack(st, None::<Config>) == st);
    assert(c3.m.pc == l.heads[tt]);
    lemma_core_vars(c, c3, mem, p, l, v, st);
    lemma_moved_vars(c.blk, l, cfg, tt, pos);
    lemma_vm_count(p, l, v, mem, cfg, st, f);
    let f1 = (f - 1) as nat;
    let n2 = moved(cfg, tt, pos);
    assert(l.chg[tt] > 0);
    assert(pend(l, tt) == 0);
    assert(at_head(c3, mem, p, l, v, n2, st, f1));
    lemma_reads_cnt(p, v, cfg, st, f);
    Way { j: 3, e: c3, nx: Nx::Head(n2, st, f1) }
}

// ---- The counted group's test ----

/// A `Repeat`'s tests (the first seven words of [`count_insns`]): below
/// the minimum to the next head, at or past the maximum to the exit's
/// head, else on at the push (`q + 7`); x11, x15 and the flags written.
#[verifier::spinoff_prover]
proof fn lemma_rep_tests(is: Seq<Insn>, c: Bm, mem: BMem, p: Program<u8>, l: BtLay, k: int, q: int, n: int) -> (r: (nat, Bm))
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is Repeat,
        at_code(is, q, count_insns(p, l, k, q)),
        c.m.pc == q,
        regs_ok(c.m),
        place(q),
        place(q + 7),
        place(l.heads[k + 1]),
        place(l.heads[p.insts@[k]->Repeat_exit as int]),
        ({
            let d = l.dw[k];
            let w = V0 + l.nslots + p.insts@[k]->Repeat_reg;
            &&& 0 <= w < c.blk.len()
            &&& 0 <= d && d + 1 < c.blk.len()
            &&& d + 1 < 0x1000
            &&& w < 0x1000
            &&& c.blk[w] == n
            &&& c.blk[d] == p.insts@[k]->Repeat_min as int
            &&& c.blk[d + 1] == count_max(p.insts@[k]->Repeat_max)
        }),
        0 <= n < 0x8000_0000_0000_0000,
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.blk == c.blk && r.1.fr == c.fr,
        regs_ok(r.1.m),
        forall|i: int| 0 <= i < 32 && i != 11 && i != 15 ==> #[trigger] r.1.m.x[i] == c.m.x[i],
        n < p.insts@[k]->Repeat_min as int ==> r.1.m.pc == l.heads[k + 1],
        !(n < p.insts@[k]->Repeat_min as int) && p.insts@[k]->Repeat_max != u32::MAX && n
            >= p.insts@[k]->Repeat_max as int ==> r.1.m.pc == l.heads[p.insts@[k]->Repeat_exit as int],
        !(n < p.insts@[k]->Repeat_min as int) && !(p.insts@[k]->Repeat_max != u32::MAX && n
            >= p.insts@[k]->Repeat_max as int) ==> r.1.m.pc == q + 7,
        // BT-scs: x1 is kept up to the landing (main's (A), #2047).
        super::btscs::x1_kept(is, c, mem, r.0),
{
    let inst = p.insts@[k];
    let t = count_insns(p, l, k, q);
    let d = l.dw[k];
    let w = V0 + l.nslots + inst->Repeat_reg;
    let min = inst->Repeat_min as int;
    let mx = count_max(inst->Repeat_max);
    let eh = l.heads[inst->Repeat_exit as int];
    lemma_at(is, q, t, 0);
    lemma_at(is, q, t, 1);
    lemma_at(is, q, t, 2);
    lemma_at(is, q, t, 3);
    lemma_s_ldr(is, c, mem, 11, w as u32);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_ldr(is, c1, mem, 15, d as u32);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_s_cmpreg(is, c2, mem, 11, 15);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    lemma_s_bc(is, c3, mem, Cond::Lo, l.heads[k + 1]);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    assert(c4.m.x[11] == n && c4.m.x[15] == min);
    super::btscs::lemma_x1_more(is, c, mem, 1, c1);
    super::btscs::lemma_x1_more(is, c, mem, 2, c2);
    super::btscs::lemma_x1_more(is, c, mem, 3, c3);
    if n < min {
        return (4, c4);
    }
    lemma_at(is, q, t, 4);
    lemma_at(is, q, t, 5);
    lemma_at(is, q, t, 6);
    lemma_s_ldr(is, c4, mem, 15, (d + 1) as u32);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c4, c5, mem, 4, 1);
    lemma_s_cmpreg(is, c5, mem, 11, 15);
    let c6 = exec_b(is, c5, mem, 1)->0;
    lemma_then(is, c, c5, c6, mem, 5, 1);
    lemma_s_bc(is, c6, mem, Cond::Hs, eh);
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_then(is, c, c6, c7, mem, 6, 1);
    assert(c7.m.x[11] == n && c7.m.x[15] == mx);
    super::btscs::lemma_x1_more(is, c, mem, 4, c4);
    super::btscs::lemma_x1_more(is, c, mem, 5, c5);
    super::btscs::lemma_x1_more(is, c, mem, 6, c6);
    // An unbounded repeat's maximum is `u64::MAX`, past every count.
    assert((n >= mx) == (inst->Repeat_max != u32::MAX && n >= inst->Repeat_max as int));
    (7, c7)
}

/// A `Repeat`'s body ([`count_insns`]): below its minimum to the body,
/// at or past its maximum to the exit, else its choice point pushed (or
/// the bail exit) and on the other way; one `vm_run_cs` step.
#[verifier::spinoff_prover]
proof fn lemma_body_repeat(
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
        p.insts@[cfg.pc] is Repeat,
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
        // BT-scs: x1 is kept up to the landing (main's (A), #2047).
        super::btscs::x1_kept(is, c, mem, w.j),
{
    let k = cfg.pc;
    let q = c.m.pc;
    let pos = cfg.pos;
    let inst = p.insts@[k];
    let reg = inst->Repeat_reg as int;
    let exit = inst->Repeat_exit as int;
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    assert(inst_ok(p, l, k));
    reveal(inst_ok);
    assert(reg < l.nregs && k + 1 < p.insts@.len() && exit < p.insts@.len());
    lemma_count_heads(p, l, k);
    let t = count_insns(p, l, k, q);
    assert(body_insns(p, l, k, q) == t);
    let d = l.dw[k];
    let w = V0 + l.nslots + reg;
    let n = cfg.regs[reg];
    assert(c.blk[w] == n);
    assert(data_at(l, d, inst->Repeat_min as int));
    assert(data_at(l, d + 1, count_max(inst->Repeat_max)));
    assert(c.blk[d0(l) + (d - d0(l))] == l.data[d - d0(l)]);
    assert(c.blk[d0(l) + (d + 1 - d0(l))] == l.data[d + 1 - d0(l)]);
    super::btrun::lemma_snap_len(0, nv(l));
    assert(t.len() >= 7);
    let (j1, c7) = lemma_rep_tests(is, c, mem, p, l, k, q, n);
    let f1 = (f - 1) as nat;
    lemma_vm_count(p, l, v, mem, cfg, st, f);
    lemma_reads_cnt(p, v, cfg, st, f);
    if n < inst->Repeat_min as int || inst->Repeat_max != u32::MAX && n >= inst->Repeat_max as int {
        // On to the body or the exit, no choice point.
        let tt = if n < inst->Repeat_min as int {
            k + 1
        } else {
            exit
        };
        assert(count_next_c(cfg, inst) == Some((tt, None::<Config>)));
        assert(count_stack(st, None::<Config>) == st);
        assert(c7.m.pc == l.heads[tt]);
        lemma_core_vars(c, c7, mem, p, l, v, st);
        lemma_moved_vars(c.blk, l, cfg, tt, pos);
        let n2 = moved(cfg, tt, pos);
        assert(pend(l, tt) == 0);
        assert(at_head(c7, mem, p, l, v, n2, st, f1));
        return Way { j: j1, e: c7, nx: Nx::Head(n2, st, f1) };
    }
    lemma_rep_push(is, mem, p, l, v, c, c7, j1, cfg, st, f)
}

/// [`lemma_body_repeat`] past its tests, between its bounds: the frame
/// of its choice point ([`count_res`]) pushed, then on to the body
/// (greedy) or the exit (lazy); or the bail exit.
#[verifier::spinoff_prover]
proof fn lemma_rep_push(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    c7: Bm,
    j1: nat,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        at_body(c, mem, p, l, v, cfg, st, f),
        p.insts@[cfg.pc] is Repeat,
        j1 >= 1,
        exec_b(is, c, mem, j1) == Some(c7),
        c7.blk == c.blk && c7.fr == c.fr,
        regs_ok(c7.m),
        forall|i: int| 0 <= i < 32 && i != 11 && i != 15 ==> #[trigger] c7.m.x[i] == c.m.x[i],
        c7.m.pc == c.m.pc + 7,
        !(cfg.regs[p.insts@[cfg.pc]->Repeat_reg as int] < p.insts@[cfg.pc]->Repeat_min as int),
        !(p.insts@[cfg.pc]->Repeat_max != u32::MAX && cfg.regs[p.insts@[cfg.pc]->Repeat_reg as int]
            >= p.insts@[cfg.pc]->Repeat_max as int),
        run_t(p, l, v, mem, cfg, st, f) == match count_next_c(cfg, p.insts@[cfg.pc]) {
            Some((t, x)) => run_t(p, l, v, mem, moved(cfg, t, cfg.pos), count_stack(st, x), (f - 1) as nat),
            None => None,
        },
        super::btscs::x1_kept(is, c, mem, j1),
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
        // BT-scs: x1 is kept up to the landing (main's (A), #2047).
        super::btscs::x1_kept(is, c, mem, w.j),
{
    let k = cfg.pc;
    let q = c.m.pc;
    let pos = cfg.pos;
    let inst = p.insts@[k];
    let reg = inst->Repeat_reg as int;
    let exit = inst->Repeat_exit as int;
    let greedy = inst->Repeat_greedy;
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    assert(inst_ok(p, l, k));
    reveal(inst_ok);
    assert(reg < l.nregs && k + 1 < p.insts@.len() && exit < p.insts@.len());
    lemma_count_heads(p, l, k);
    let t = count_insns(p, l, k, q);
    assert(body_insns(p, l, k, q) == t);
    let s = l.site[k];
    assert(0 <= s < super::btsim::nsites(l) && l.sitek[s] == k);
    let tl = if greedy {
        seq![]
    } else {
        seq![b_to(q + 7 + push_len(l), l.heads[exit])]
    };
    let ts = t.subrange(0, 7);
    let ps = push_insns(q + 7, s, l);
    super::btrun::lemma_snap_len(0, nv(l));
    assert(ps.len() == push_len(l));
    assert(t =~= ts + (ps + tl));
    lemma_at_code_split(is, q, ts, ps + tl);
    lemma_at_code_split(is, q + 7, ps, tl);
    let fw = fw_l(l);
    let b = st.len() * fw;
    lemma_fw(l, st.len() as int);
    assert(8 * c.fr.len() >= 8 * b);
    let (j2, d1) = lemma_push(is, c7, mem, q + 7, s, l, b);
    lemma_then(is, c, c7, d1, mem, j1, j2);
    super::btscs::lemma_x1_then(is, c, c7, mem, j1, j2);
    if d1.m.pc == bail_pc() {
        return Way { j: j1 + j2, e: d1, nx: Nx::Bail };
    }
    let fr2 = d1.fr;
    lemma_push_fr(c7, fr2, b, s, l);
    // The frame pushed: the other way.
    let other = count_res(inst, k);
    let tt = if greedy {
        k + 1
    } else {
        exit
    };
    let y = moved(cfg, other, pos);
    lemma_enc_words(c.blk, l, cfg);
    lemma_moved_vars(c.blk, l, cfg, other, pos);
    assert(8 * (b + fw) <= 8 * c.fr.len());
    assert forall|jv: int| 0 <= jv < nv(l) implies #[trigger] fr2[b + 4 + jv] == var_word(l, y, jv) by {
        assert(fr2[b + 4 + jv] == c.blk[V0 + jv]);
    }
    assert(frame_enc(fr2, b, p, l, ChoiceC::At(y)));
    lemma_stack_push(c.fr, fr2, p, l, st, ChoiceC::At(y));
    // BT-link S2: the link kept (no recursion's mark pushed; the counter's
    // word is a variable).
    assert(c7.fr == c.fr);
    super::btlink::lemma_link_push_nr(c.blk[super::btsim::blink(l)], c.fr, fr2, mem.frames, p, l, st, ChoiceC::At(y));
    if l.rec {
        super::btlink::lemma_link_in(c, mem, p, l, v, st);
        assert(d1.blk[super::btsim::blink(l)] == c.blk[super::btsim::blink(l)]);
    }
    let st2 = st.push(ChoiceC::At(y));
    assert(count_next_c(cfg, inst) == Some((tt, Some(y))));
    assert(count_stack(st, Some(y)) == st2);
    // On the other way: the body past the template, or the exit.
    let (j, e) = if !greedy {
        lemma_at(is, q + 7 + push_len(l), tl, 0);
        lemma_s_b(is, d1, mem, l.heads[exit]);
        let e = exec_b(is, d1, mem, 1)->0;
        lemma_then(is, c, d1, e, mem, j1 + j2, 1);
        super::btscs::lemma_x1_more(is, c, mem, (j1 + j2) as nat, d1);
        ((j1 + j2 + 1) as nat, e)
    } else {
        ((j1 + j2) as nat, d1)
    };
    assert(e.m.pc == l.heads[tt]);
    let f1 = (f - 1) as nat;
    let n2 = moved(cfg, tt, pos);
    lemma_moved_vars(c.blk, l, cfg, tt, pos);
    assert(e.m.x[1] == c.m.x[1] && e.m.x[2] == c.m.x[2] && e.m.x[4] == c.m.x[4] && e.m.x[7] == c.m.x[7]
        && e.m.x[8] == c.m.x[8]);
    assert(st2.len() * fw == b + fw);
    assert(pend(l, tt) == 0);
    super::btscs::lemma_rs_inv_push(l, st, v.whole.len() as int, ChoiceC::At(y));
    assert(rel_core(e, mem, p, l, v, st2));
    assert(at_head(e, mem, p, l, v, n2, st2, f1));
    lemma_reads_cnt(p, v, cfg, st, f);
    Way { j, e, nx: Nx::Head(n2, st2, f1) }
}

/// A counted group's test's or an empty-iteration check's body (BT-count):
/// one `vm_run_cs` step, which keeps the read set (BT-u-cv).
pub(crate) proof fn lemma_body_count(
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
        count_inst(p.insts@[cfg.pc]),
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
        // BT-scs: a counted group's test keeps x1 up to the landing
        // (main's (A), #2047).
        p.insts@[cfg.pc] is Repeat ==> super::btscs::x1_kept(is, c, mem, w.j),
{
    lemma_count_lay(is, p, l, cfg.pc);
    if p.insts@[cfg.pc] is NullCheck {
        lemma_body_null(is, mem, p, l, v, c, cfg, st, f)
    } else {
        lemma_body_repeat(is, mem, p, l, v, c, cfg, st, f)
    }
}

// ---- The count's increment ----

/// A `RegIncr`'s body ([`incr_insns`]): its register one more, or the
/// bail exit at [`incr_cap`]; one `vm_run_cs` step (a state item's).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_incr(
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
        p.insts@[cfg.pc] is RegIncr,
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
        // BT-scs: x1 is kept up to the landing (main's (A), #2047).
        super::btscs::x1_kept(is, c, mem, w.j),
{
    let k = cfg.pc;
    let q = c.m.pc;
    let pos = cfg.pos;
    let inst = p.insts@[k];
    let reg = inst->RegIncr_reg as int;
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    assert(inst_ok(p, l, k));
    reveal(inst_ok);
    assert(reg < l.nregs);
    assert(falls(p, k));
    assert(k + 1 < p.insts@.len());
    lemma_charges(p, l, k + 1);
    let t = incr_insns(p, l, k, q);
    assert(body_insns(p, l, k, q) == t);
    let d = l.dw[k];
    let w = V0 + l.nslots + reg;
    let n = cfg.regs[reg];
    assert(c.blk[w] == n);
    assert(data_at(l, d, incr_cap()));
    assert(c.blk[d0(l) + (d - d0(l))] == l.data[d - d0(l)]);
    assert(c.blk[d] == incr_cap());
    let head = seq![
        Insn::LdrBlk { t: 11, k: w as u32 },
        Insn::LdrBlk { t: 15, k: d as u32 },
        Insn::CmpReg { n: 11, m: 15 },
        super::btsim::bc(q + 3, Cond::Hs, bail_pc()),
        Insn::AddImm { d: 11, n: 11, imm: 1 },
    ];
    let rest = store_insns(q + 5, seq![], 11, w, l);
    assert(t =~= head + rest);
    lemma_at_code_split(is, q, head, rest);
    assert(rest.len() == 5);
    assert(l.heads[k + 1] == q + 10);
    lemma_at(is, q, head, 0);
    lemma_at(is, q, head, 1);
    lemma_at(is, q, head, 2);
    lemma_at(is, q, head, 3);
    lemma_s_ldr(is, c, mem, 11, w as u32);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_ldr(is, c1, mem, 15, d as u32);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_s_cmpreg(is, c2, mem, 11, 15);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    lemma_s_bc(is, c3, mem, Cond::Hs, bail_pc());
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    super::btscs::lemma_x1_more(is, c, mem, 1, c1);
    super::btscs::lemma_x1_more(is, c, mem, 2, c2);
    super::btscs::lemma_x1_more(is, c, mem, 3, c3);
    if n >= incr_cap() {
        assert(c4.m.pc == bail_pc());
        return Way { j: 4, e: c4, nx: Nx::Bail };
    }
    lemma_at(is, q, head, 4);
    lemma_s_addimm(is, c4, mem, 11, 11, 1);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c4, c5, mem, 4, 1);
    vstd::arithmetic::div_mod::lemma_small_mod((n + 1) as nat, m64() as nat);
    assert(c5.m.x[11] == n + 1);
    let (j6, c6) = lemma_store(is, c5, mem, q + 5, 11, w, l);
    lemma_then(is, c, c5, c6, mem, 5, j6);
    super::btscs::lemma_x1_more(is, c, mem, 4, c4);
    super::btscs::lemma_x1_then(is, c, c5, mem, 5, j6);
    if c6.m.pc == bail_pc() {
        return Way { j: 5 + j6, e: c6, nx: Nx::Bail };
    }
    let n2 = state_step(inst, cfg)->0;
    lemma_var_write(c.blk, l, w, n + 1);
    assert(vars_enc(c6.blk, l, n2)) by {
        assert(forall|i: int| 0 <= i < l.nregs ==> n2.regs[i] == if i == reg {
            n + 1
        } else {
            cfg.regs[i]
        });
    }
    assert(same_but_vars(c6.blk, c.blk, l));
    lemma_core_vars(c, c6, mem, p, l, v, st);
    lemma_vm_incr(p, l, v, mem, cfg, st, f);
    lemma_reads_state(p, v, cfg, st, f);
    let f1 = (f - 1) as nat;
    assert(n2.pc == k + 1 && n2.pos == pos);
    assert(at_head(c6, mem, p, l, v, n2, st, f1));
    Way { j: 5 + j6, e: c6, nx: Nx::Head(n2, st, f1) }
}

} // verus!
