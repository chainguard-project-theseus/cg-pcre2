//! JS3' for the backtracking profile, the condition template (BT-cond,
//! #1458, docs/jit.md section 3.10): a conditional group on the capture
//! state (`(?(n)`, `(?(<name>)`, a duplicated name's list) steps as the
//! VM spec's state-model run does (`vm::spec::cond_next_c`, VS-cond).
//!
//! - The template ([`lemma_clist`], `btsim::cond_insns`): each group's
//!   test reads its start slot and its end slot; an unset slot
//!   (`u64::MAX`, which the add wraps to 0) goes on to the next group's
//!   test, or for the last group to the "no" branch's head; both set go
//!   to the "yes" branch, the next head. That is `spec::group_any_c` over
//!   the slots the block's variables hold ([`btrun::enc_slot`]
//!   (super::btrun::enc_slot)).
//! - The step ([`lemma_body_cond`]): one `vm_run_cs` step, at the same
//!   position with the same state and stack, paid by the block's charge
//!   (a condition ends its block, `btsim::straight`, and its "no"
//!   branch's head charges, `btsim::goes_to`).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btenc::V0;
#[cfg(verus_keep_ghost)]
use super::btnative::{
    Nx, Way, at_body, at_head, lemma_body_code, lemma_charges, lemma_core_vars, lemma_moved_vars,
    pend, run_t, way_ok, way_reads,
};
#[cfg(verus_keep_ghost)]
use super::btref::lemma_s_addimm;
#[cfg(verus_keep_ghost)]
use super::btrep::lemma_s_cbx;
#[cfg(verus_keep_ghost)]
use super::btrun::{enc_slot, lemma_at, lemma_s_ldr, lemma_then, place, regs_ok};
#[cfg(verus_keep_ghost)]
use super::btsim::{
    BMem, Bm, BtLay, body_insns, bt_code, cgrp_insns, charges_ok, clist_insns, cond_groups,
    cond_insns, cond_len, cond_ok, exec_b, falls, goes_to, inst_ok,
};
#[cfg(verus_keep_ghost)]
use super::btutf::{lemma_reads_cnt, reads_ascii};
#[cfg(verus_keep_ghost)]
use super::check::{Insn, m64, w32};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
#[cfg(verus_keep_ghost)]
use crate::vm::prog::{Condition, Inst, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    AttemptView, ChoiceC, Config, cond_holds_c, cond_next_c, group_any_c, group_set_c, moved,
    no_cond, vm_run_cs,
};

verus! {

// ---- The template ----

/// What a condition's template writes: x11, x14 and x15.
pub(crate) open spec fn kept_cond(d: Bm, c: Bm) -> bool {
    &&& regs_ok(d.m)
    &&& forall|r: int| 0 <= r < 32 && r != 11 && r != 14 && r != 15 ==> #[trigger] d.m.x[r] == c.m.x[r]
    &&& d.blk == c.blk
    &&& d.fr == c.fr
}

/// The block's slot words hold `slots` ([`enc_slot`]), a set slot below
/// `u64::MAX`.
pub(crate) open spec fn slots_in(blk: Seq<int>, slots: Seq<Option<int>>) -> bool {
    &&& V0 + slots.len() <= blk.len()
    &&& forall|j: int| 0 <= j < slots.len() ==> #[trigger] blk[V0 + j] == enc_slot(slots[j])
    &&& forall|j: int| 0 <= j < slots.len() ==> (#[trigger] slots[j] matches Some(v) ==> 0 <= v < u64::MAX as int)
}

/// A 64-bit word plus one wraps to 0 exactly when it is `u64::MAX`.
proof fn lemma_wrap(w: int)
    requires
        0 <= w < m64(),
    ensures
        ((w + 1) % m64() == 0) == (w == u64::MAX as int),
{
    if w < u64::MAX as int {
        vstd::arithmetic::div_mod::lemma_small_mod((w + 1) as nat, m64() as nat);
    } else {
        vstd::arithmetic::div_mod::lemma_mod_self_0(m64());
    }
}

/// The test of group `g` at `a` ([`cgrp_insns`]): to `yes` when both its
/// slots are set; else to `no` for the last group, the next test for any
/// other. Set, its slots' words are in x15 and x14 (what a duplicate-name
/// reference's template compares, BT-reflist).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_cgrp(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    a: int,
    g: int,
    last: bool,
    yes: int,
    no: int,
    slots: Seq<Option<int>>,
) -> (r: (nat, Bm))
    requires
        at_code(is, a, cgrp_insns(a, g, last, yes, no)),
        c.m.pc == a,
        regs_ok(c.m),
        place(a),
        place(a + 6),
        place(yes),
        place(no),
        last ==> yes == a + 6,
        0 <= g,
        2 * g + 1 < slots.len(),
        V0 + 2 * g + 1 < 0x1000,
        slots_in(c.blk, slots),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept_cond(r.1, c),
        group_set_c(slots, g) == Some(true) ==> r.1.m.pc == yes,
        group_set_c(slots, g) == Some(true) ==> r.1.m.x[15] == c.blk[V0 + 2 * g] && r.1.m.x[14] == c.blk[V0 + 2 * g + 1],
        group_set_c(slots, g) == Some(false) ==> r.1.m.pc == if last {
            no
        } else {
            a + 6
        },
        group_set_c(slots, g) is Some,
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, c, mem, r.0),
{
    let t = cgrp_insns(a, g, last, yes, no);
    let sb = (V0 + 2 * g) as u32;
    let skip = if last {
        no
    } else {
        a + 6
    };
    let b = c.blk[V0 + 2 * g];
    let e = c.blk[V0 + 2 * g + 1];
    assert(b == enc_slot(slots[2 * g]));
    let j1 = 2 * g + 1;
    assert(V0 + 2 * g + 1 == V0 + j1);
    assert(c.blk[V0 + j1] == enc_slot(slots[j1]));
    assert(e == enc_slot(slots[2 * g + 1]));
    assert(0 <= b < m64() && 0 <= e < m64());
    assert(sb as int == V0 + 2 * g && (sb + 1) as u32 as int == V0 + 2 * g + 1);
    lemma_at(is, a, t, 0);
    lemma_at(is, a, t, 1);
    lemma_at(is, a, t, 2);
    lemma_s_ldr(is, c, mem, 15, sb);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_addimm(is, c1, mem, 11, 15, 1);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_wrap(b);
    lemma_s_cbx(is, c2, mem, 11, false, skip);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    super::btscs::lemma_x1_more(is, c, mem, 1, c1);
    super::btscs::lemma_x1_more(is, c, mem, 2, c2);
    if b == u64::MAX as int {
        assert(slots[2 * g] is None);
        assert(c3.m.pc == skip);
        return (3, c3);
    }
    assert(slots[2 * g] is Some);
    lemma_at(is, a, t, 3);
    lemma_at(is, a, t, 4);
    lemma_at(is, a, t, 5);
    lemma_s_ldr(is, c3, mem, 14, (sb + 1) as u32);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    lemma_s_addimm(is, c4, mem, 11, 14, 1);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c4, c5, mem, 4, 1);
    lemma_wrap(e);
    if last {
        lemma_s_cbx(is, c5, mem, 11, false, no);
    } else {
        lemma_s_cbx(is, c5, mem, 11, true, yes);
    }
    let c6 = exec_b(is, c5, mem, 1)->0;
    lemma_then(is, c, c5, c6, mem, 5, 1);
    super::btscs::lemma_x1_more(is, c, mem, 3, c3);
    super::btscs::lemma_x1_more(is, c, mem, 4, c4);
    super::btscs::lemma_x1_more(is, c, mem, 5, c5);
    if e == u64::MAX as int {
        assert(slots[2 * g + 1] is None);
    } else {
        assert(slots[2 * g + 1] is Some);
    }
    (6, c6)
}

/// The tests of the groups `gs[i..]` from `a` ([`clist_insns`]): to
/// `yes` when one is set, to `no` when none is ([`group_any_c`]).
#[verifier::spinoff_prover]
proof fn lemma_clist(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    a: int,
    gs: Seq<u32>,
    i: int,
    yes: int,
    no: int,
    slots: Seq<Option<int>>,
) -> (r: (nat, Bm))
    requires
        at_code(is, a, clist_insns(a, gs, i, yes, no)),
        c.m.pc == a,
        regs_ok(c.m),
        0 <= a,
        0 <= i < gs.len(),
        yes == a + 6 * (gs.len() - i),
        place(yes),
        place(no),
        forall|j: int| 0 <= j < gs.len() ==> 2 * (#[trigger] gs[j]) + 1 < slots.len(),
        V0 + slots.len() <= 0x1000,
        slots_in(c.blk, slots),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept_cond(r.1, c),
        group_any_c(slots, gs, i) == Some(true) ==> r.1.m.pc == yes,
        group_any_c(slots, gs, i) == Some(false) ==> r.1.m.pc == no,
        group_any_c(slots, gs, i) is Some,
        // BT-scs: x1 is kept up to the landing (main's (A), #2047).
        super::btscs::x1_kept(is, c, mem, r.0),
    decreases gs.len() - i,
{
    let g = gs[i] as int;
    let last = i == gs.len() - 1;
    let head = cgrp_insns(a, g, last, yes, no);
    let rest = clist_insns(a + 6, gs, i + 1, yes, no);
    assert(clist_insns(a, gs, i, yes, no) == head + rest);
    lemma_at_code_split(is, a, head, rest);
    assert(head.len() == 6);
    let (j, d) = lemma_cgrp(is, c, mem, a, g, last, yes, no, slots);
    if group_set_c(slots, g) == Some(true) || last {
        if last {
            assert(group_any_c(slots, gs, i + 1) == Some(false));
        }
        return (j, d);
    }
    assert(d.m.pc == a + 6);
    let (j2, d2) = lemma_clist(is, d, mem, a + 6, gs, i + 1, yes, no, slots);
    lemma_then(is, c, d, d2, mem, j, j2);
    assert(d.m.x[1] == c.m.x[1]);
    super::btscs::lemma_x1_then(is, c, d, mem, j, j2);
    assert forall|r: int| 0 <= r < 32 && r != 11 && r != 14 && r != 15 implies #[trigger] d2.m.x[r] == c.m.x[r] by {
        assert(d2.m.x[r] == d.m.x[r]);
    }
    (j + j2, d2)
}

// ---- The step ----

/// `vm_run_cs`'s step at a condition on the capture state (a recursion
/// condition's, `spec::cond_next_r`'s other case, is BT-cond-R's).
proof fn lemma_vm_cond(p: Program<u8>, l: BtLay, v: AttemptView<u8>, mem: BMem, cfg: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] matches Inst::Cond { cond, .. } && (cond is Group || cond is GroupList),
    ensures
        run_t(p, l, v, mem, cfg, st, f) == match cond_next_c(p, cfg, p.insts@[cfg.pc]) {
            Some(t) => run_t(p, l, v, mem, moved(cfg, t, cfg.pos), st, (f - 1) as nat),
            None => None,
        },
{
    reveal_with_fuel(crate::vm::spec_csm::vm_run_csm, 1);
}

/// A condition's body ([`cond_insns`]): to the next head where the
/// condition holds, to its "no" branch's head where it does not, one
/// `vm_run_cs` step at the same position either way.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_cond(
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
        p.insts@[cfg.pc] is Cond,
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
        // BT-scs: a condition on the capture state keeps x1 up to the
        // landing (main's (A), #2047).
        !crate::vm::spec::cond_r_inst(p.insts@[cfg.pc]) ==> super::btscs::x1_kept(is, c, mem, w.j),
{
    let k = cfg.pc;
    let q = c.m.pc;
    let pos = cfg.pos;
    let inst = p.insts@[k];
    let (cond, no) = match inst {
        Inst::Cond { cond, no } => (cond, no as int),
        _ => (Condition::Recursion, 0int),
    };
    if crate::vm::spec::cond_r_inst(inst) {
        // A recursion condition (BT-cond-R): its own template, with the
        // bail class too (BT-condR-u), reading no unit.
        lemma_body_code(is, p, l, k);
        lemma_charges(p, l, k);
        assert(inst_ok(p, l, k));
        reveal(inst_ok);
        assert(super::btsim::condr_ok(p, l, cond) && k < no && no < p.insts@.len());
        assert(falls(p, k));
        assert(k + 1 < p.insts@.len());
        lemma_charges(p, l, k + 1);
        assert(goes_to(inst, k, no));
        assert(l.chg[no] > 0);
        assert(l.chg[k + 1] > 0) by {
            reveal(charges_ok);
            assert(0 <= l.chg[k + 1]);
        }
        super::btsim::lemma_condr_len(p, l, k, q);
        assert(body_insns(p, l, k, q) == super::btsim::condr_insns(p, l, k, q));
        let w = super::btcondr::lemma_condr_step(is, mem, p, l, v, c, cfg, st, f);
        // Its reads are those of where it goes (BT-condR-u).
        lemma_reads_cnt(p, v, cfg, st, f);
        return w;
    }
    // A program with a condition has a layout with verbs
    // (`btsim::bt_code_u`); with the bail class too (BT-u-cv), its step
    // reading no unit.
    assert(l.verbs) by {
        reveal(super::btsim::lay_nc);
        assert(!no_cond(p)) by {
            assert(p.insts@[k] is Cond);
        }
    }
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    assert(inst_ok(p, l, k));
    reveal(inst_ok);
    assert(cond_ok(p, cond) && no < p.insts@.len());
    assert(falls(p, k));
    assert(k + 1 < p.insts@.len());
    lemma_charges(p, l, k + 1);
    assert(goes_to(inst, k, no));
    assert(l.chg[no] > 0);
    // The next head follows one not straight, so it charges.
    assert(l.chg[k + 1] > 0) by {
        reveal(charges_ok);
        assert(0 <= l.chg[k + 1]);
    }
    let gs = cond_groups(p, cond);
    let m = gs.len() as int;
    let yes = q + cond_len(m);
    let nh = l.heads[no];
    assert(body_insns(p, l, k, q) == cond_insns(p, l, k, q));
    assert(cond_insns(p, l, k, q) == clist_insns(q, gs, 0, yes, nh));
    // The template's length, six words a group.
    assert(clist_insns(q, gs, 0, yes, nh).len() == cond_len(m)) by {
        lemma_clist_len(q, gs, 0, yes, nh);
    }
    assert(l.heads[k + 1] == yes);
    assert(0 <= nh < is.len());
    // The slots' words.
    let slots = cfg.slots;
    assert(l.nslots == 2 * (p.captures + 1));
    assert(slots_in(c.blk, slots)) by {
        assert forall|j: int| 0 <= j < slots.len() implies (#[trigger] slots[j] matches Some(x) ==> 0 <= x < u64::MAX as int) by {}
    }
    assert(forall|j: int| 0 <= j < gs.len() ==> 2 * (#[trigger] gs[j]) + 1 < slots.len());
    let (j, d) = lemma_clist(is, c, mem, q, gs, 0, yes, nh, slots);
    // The state model's step.
    let f1 = (f - 1) as nat;
    lemma_vm_cond(p, l, v, mem, cfg, st, f);
    assert(cond_holds_c(p, slots, cond) == group_any_c(slots, gs, 0)) by {
        if let Condition::Group(g) = cond {
            assert(gs == seq![g]);
            reveal_with_fuel(group_any_c, 2);
        }
    }
    let t = if group_any_c(slots, gs, 0) == Some(true) {
        k + 1
    } else {
        no
    };
    assert(cond_next_c(p, cfg, inst) == Some(t));
    let n2 = moved(cfg, t, pos);
    assert(d.m.pc == l.heads[t]);
    lemma_core_vars(c, d, mem, p, l, v, st);
    lemma_moved_vars(c.blk, l, cfg, t, pos);
    assert(l.chg[t] > 0);
    assert(pend(l, t) == 0);
    assert(w32(d.m.x[8]) + pend(l, t) <= f1);
    assert(at_head(d, mem, p, l, v, n2, st, f1));
    // It reads no unit: its reads are where it goes (BT-u-cv).
    lemma_reads_cnt(p, v, cfg, st, f);
    crate::vm::spec::lemma_cond_next_r(p, cfg, st, inst);
    Way { j, e: d, nx: Nx::Head(n2, st, f1) }
}

/// [`clist_insns`] is six words a group.
pub(crate) proof fn lemma_clist_len(a: int, gs: Seq<u32>, i: int, yes: int, no: int)
    requires
        0 <= i <= gs.len(),
    ensures
        clist_insns(a, gs, i, yes, no).len() == 6 * (gs.len() - i),
    decreases gs.len() - i,
{
    if i < gs.len() {
        lemma_clist_len(a + 6, gs, i + 1, yes, no);
    }
}

} // verus!
