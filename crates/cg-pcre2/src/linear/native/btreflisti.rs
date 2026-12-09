//! A caseless duplicate-name reference outside UTF and UCP mode
//! (BT-reflist-i, #1816): `Inst::BackrefList` with `caseless` set, upstream's
//! `OP_DNREFI`. Its template ([`reflisti_insns`]) is BT-reflist's group
//! tests (`btsim::rsel_insns`) for each group but the last, whose set exit
//! enters the last group's caseless backreference template
//! (`btsim::refi_insns`, BT-ref-i) past its two loads with its own span in
//! x15 and x14; with none set, the last group's caseless template runs from
//! its start. That is `spec::ref_first_c`'s group, then `refi_end_c`'s
//! compare through the tables' lower-case map. No new instruction form,
//! operand or checker fact.
//!
//! - JS3': [`lemma_refi_from`] (the caseless template past its loads),
//!   [`lemma_reflisti`] (the template), [`lemma_body_reflisti`] (one
//!   `vm_run_c` step).
//! - JS1/JS2: [`lemma_reflisti_cert`], [`lemma_body_reflisti_cert`], over
//!   [`reflisti_f`].
//! - The flags rule: [`lemma_reflisti_flags`].
//! - JS7: [`lemma_reflisti_lowered`].
//!
//! The emitter (`btvalidate::reflist_b`) appends `btvalidate::refi_b`'s
//! words after the group tests for a caseless list; `btsim::inst_ok` admits
//! one under `btsim::fold_ok`, as BT-ref-i's `Backref`. A UTF program's
//! caseless list gets no code (`vm::bt::utf_looks`), nor a UCP program's
//! (`fold_ok`).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btcert::{all_f, at_f, bd, hd, lctx, lemma_at_f_split, lemma_same, lok, refi_f, same};
#[cfg(verus_keep_ghost)]
use super::btcheck::{Facts, Shape, sub};
#[cfg(verus_keep_ghost)]
use super::btcond::slots_in;
#[cfg(verus_keep_ghost)]
use super::btenc::V0;
#[cfg(verus_keep_ghost)]
use super::btnative::{
    Nx, Way, at_back, at_body, at_head, lemma_body_code, lemma_charges, lemma_core_vars,
    lemma_moved_vars, pend, way_ok,
};
#[cfg(verus_keep_ghost)]
use super::btref::{kept_ref, lemma_rsel, lemma_rsel_len, lemma_s_addimm, ref_ascii};
#[cfg(verus_keep_ghost)]
use super::btrefi::{
    lemma_refi, lemma_refi_literal, lemma_refi_loop, lemma_wrap1, refi_rdf, refi_text,
};
#[cfg(verus_keep_ghost)]
use super::btrep::lemma_s_cbx;
#[cfg(verus_keep_ghost)]
use super::btrun::{enc_slot, lemma_at, lemma_s_bc, lemma_s_cmpreg, lemma_then, place, regs_ok};
#[cfg(verus_keep_ghost)]
use super::btsim::{
    BMem, Bm, BtLay, b3_pc, bc, body_insns, bt_code, cbx, exec_b, falls, fold_apart, fold_ok,
    ref_groups, refi_insns, refi_len, refi_loop_insns, reflist_ok, rsel_insns, rsel_len, unset_ok,
};
#[cfg(verus_keep_ghost)]
use super::check::{Cond, Insn, m64, w32};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
#[cfg(verus_keep_ghost)]
use crate::vm::prog::{Inst, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    AttemptView, ChoiceC, Config, lemma_ref_next_c, lemma_run_cs_ref, moved, ref_first_c,
    ref_next_c, ref_span_c, refi_end_c, vm_run_cs,
};

verus! {

// ---- The template ----

/// The words of a caseless duplicate-name reference's template
/// ([`reflisti_insns`]) over `m` groups: the group tests', then the
/// caseless backreference's.
pub(crate) open spec fn reflisti_len(m: int, unset: bool, bb: bool) -> int {
    rsel_len(m) + refi_len(unset, bb)
}

/// The template of a caseless duplicate-name reference over the groups
/// `gs` at `q` (BT-reflist-i, upstream's `OP_DNREFI`): the tests of the
/// groups but the last (`btsim::rsel_insns`); the first set one goes into
/// the last group's caseless backreference template (`btsim::refi_insns`)
/// past its two loads, with its own span in x15 and x14; with none set,
/// the last group's template runs from its start.
#[verifier::opaque]
pub(crate) open spec fn reflisti_insns(q: int, l: BtLay, gs: Seq<u32>, unset: bool) -> Seq<Insn> {
    let r = q + rsel_len(gs.len() as int);
    rsel_insns(q, gs, 0, r + 2) + refi_insns(r, l, gs.last() as int, unset)
}

/// [`reflisti_insns`] is [`reflisti_len`] words, its group tests then the
/// last group's caseless template.
pub(crate) proof fn lemma_reflisti_len(q: int, l: BtLay, gs: Seq<u32>, unset: bool)
    ensures
        reflisti_insns(q, l, gs, unset).len() == reflisti_len(gs.len() as int, unset, l.bail),
        reflisti_insns(q, l, gs, unset) == rsel_insns(q, gs, 0, q + rsel_len(gs.len() as int) + 2) + refi_insns(
            q + rsel_len(gs.len() as int),
            l,
            gs.last() as int,
            unset,
        ),
        rsel_insns(q, gs, 0, q + rsel_len(gs.len() as int) + 2).len() == rsel_len(gs.len() as int),
{
    reveal(reflisti_insns);
    let r = q + rsel_len(gs.len() as int);
    if gs.len() >= 1 {
        lemma_rsel_len(q, gs, 0, r + 2);
    } else {
        assert(rsel_insns(q, gs, 0, r + 2) =~= Seq::<Insn>::empty());
    }
    assert(refi_insns(r, l, gs.last() as int, unset).len() == refi_len(unset, l.bail));
}

// ---- JS3' ----

/// The caseless backreference template at `q` (`btsim::refi_insns`) past
/// its two loads, at `q + 2`, with `b` and `e` in x15 and x14: what
/// `btrefi::lemma_refi` says of them. A caseless duplicate-name
/// reference's set group comes in here.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_refi_from(is: Seq<Insn>, c: Bm, mem: BMem, q: int, l: BtLay, g: int, unset: bool) -> (r: (nat, Bm))
    requires
        at_code(is, q, refi_insns(q, l, g, unset)),
        c.m.pc == q + 2,
        regs_ok(c.m),
        place(q),
        place(q + refi_len(unset, l.bail)),
        place(l.back),
        mem.fold.len() == 256,
        l.bail ==> fold_apart(mem.fold),
        c.m.x[1] == mem.subj.len(),
        c.m.x[2] <= c.m.x[1],
    ensures
        ({
            let b = c.m.x[15];
            let e = c.m.x[14];
            let pos = c.m.x[2];
            let none = b == u64::MAX as int || e == u64::MAX as int;
            let bl = l.bail && r.1.m.pc == b3_pc();
            &&& r.0 >= 1
            &&& exec_b(is, c, mem, r.0) == Some(r.1)
            &&& kept_ref(r.1, c)
            &&& unset && none ==> r.1.m.pc == q + refi_len(unset, l.bail) && r.1.m.x[2] == pos
            &&& !(unset && none) && !bl && b <= e <= c.m.x[1] && refi_text(mem.subj, mem.fold, pos, b, e) ==> r.1.m.pc
                == q + refi_len(unset, l.bail) && r.1.m.x[2] == pos + (e - b)
            &&& !(unset && none) && !bl && !(b <= e <= c.m.x[1] && refi_text(mem.subj, mem.fold, pos, b, e)) ==> r.1.m.pc
                == l.back
            &&& !(unset && none) && l.bail && !bl && b <= e <= c.m.x[1] && refi_text(mem.subj, mem.fold, pos, b, e)
                ==> ref_ascii(mem.subj, pos, e - b)
        }),
{
    let x = c.m.x;
    let sb = (V0 + 2 * g) as u32;
    let b = x[15];
    let e = x[14];
    let pos = x[2];
    let u = if unset {
        4int
    } else {
        0int
    };
    let lp = q + 6 + u;
    let end = q + refi_len(unset, l.bail);
    let ld = seq![Insn::LdrBlk { t: 15, k: sb }, Insn::LdrBlk { t: 14, k: (sb + 1) as u32 }];
    let un = if unset {
        seq![
            Insn::AddImm { d: 11, n: 15, imm: 1 },
            cbx(q + 3, 11, false, end),
            Insn::AddImm { d: 11, n: 14, imm: 1 },
            cbx(q + 5, 11, false, end),
        ]
    } else {
        seq![]
    };
    let chk = seq![
        Insn::CmpReg { n: 14, m: 1 },
        bc(q + 3 + u, Cond::Hi, l.back),
        Insn::CmpReg { n: 15, m: 14 },
        bc(q + 5 + u, Cond::Hi, l.back),
    ];
    let lpi = refi_loop_insns(lp, l);
    assert(refi_insns(q, l, g, unset) == ld + un + chk + lpi);
    lemma_at_code_split(is, q, ld + un + chk, lpi);
    lemma_at_code_split(is, q, ld + un, chk);
    lemma_at_code_split(is, q, ld, un);
    assert(ld.len() == 2 && un.len() == u && chk.len() == 4);
    // An unset slot, under `PCRE2_MATCH_UNSET_BACKREF`.
    let mut k: nat = 0;
    let mut ck = c;
    if unset {
        lemma_at(is, q + 2, un, 0);
        lemma_at(is, q + 2, un, 1);
        lemma_at(is, q + 2, un, 2);
        lemma_at(is, q + 2, un, 3);
        lemma_wrap1(b);
        lemma_wrap1(e);
        lemma_s_addimm(is, c, mem, 11, 15, 1);
        let c3 = exec_b(is, c, mem, 1)->0;
        lemma_s_cbx(is, c3, mem, 11, false, end);
        let c4 = exec_b(is, c3, mem, 1)->0;
        lemma_then(is, c, c3, c4, mem, 1, 1);
        if b == u64::MAX as int {
            return (2, c4);
        }
        lemma_s_addimm(is, c4, mem, 11, 14, 1);
        let c5 = exec_b(is, c4, mem, 1)->0;
        lemma_s_cbx(is, c5, mem, 11, false, end);
        let c6 = exec_b(is, c5, mem, 1)->0;
        lemma_then(is, c, c4, c5, mem, 2, 1);
        lemma_then(is, c, c5, c6, mem, 3, 1);
        if e == u64::MAX as int {
            return (4, c6);
        }
        k = 4;
        ck = c6;
    }
    assert(exec_b(is, c, mem, k) == Some(ck));
    assert(ck.m.pc == q + 2 + u && ck.m.x[15] == b && ck.m.x[14] == e && ck.m.x[2] == pos && ck.m.x[1] == x[1]);
    assert(kept_ref(ck, c));
    // The span inside the window.
    let a = q + 2 + u;
    lemma_at(is, a, chk, 0);
    lemma_at(is, a, chk, 1);
    lemma_at(is, a, chk, 2);
    lemma_at(is, a, chk, 3);
    lemma_s_cmpreg(is, ck, mem, 14, 1);
    let d1 = exec_b(is, ck, mem, 1)->0;
    lemma_s_bc(is, d1, mem, Cond::Hi, l.back);
    let d2 = exec_b(is, d1, mem, 1)->0;
    lemma_then(is, c, ck, d1, mem, k, 1);
    lemma_then(is, c, d1, d2, mem, k + 1, 1);
    if e > x[1] {
        return (k + 2, d2);
    }
    lemma_s_cmpreg(is, d2, mem, 15, 14);
    let d3 = exec_b(is, d2, mem, 1)->0;
    lemma_s_bc(is, d3, mem, Cond::Hi, l.back);
    let d4 = exec_b(is, d3, mem, 1)->0;
    lemma_then(is, c, d2, d3, mem, k + 2, 1);
    lemma_then(is, c, d3, d4, mem, k + 3, 1);
    if b > e {
        return (k + 4, d4);
    }
    // The unit loop.
    assert(d4.m.pc == lp && d4.m.x == ck.m.x);
    let (j, d) = lemma_refi_loop(is, d4, mem, lp, l, b, e, pos);
    lemma_then(is, c, d4, d, mem, k + 4, j);
    assert forall|r: int| 0 <= r < 32 && r != 2 && r != 9 && r != 10 && r != 11 && r != 14 && r != 15 implies #[trigger] d.m.x[r]
        == c.m.x[r] by {
        assert(d.m.x[r] == d4.m.x[r]);
        assert(d4.m.x[r] == ck.m.x[r]);
    }
    (k + 4 + j, d)
}

/// A caseless duplicate-name reference's template over the groups `gs` at
/// `q` ([`reflisti_insns`]): with `g` the group `spec::ref_first_c` picks
/// and `b` and `e` its slots' words, what `btrefi::lemma_refi` says of a
/// caseless backreference to `g`, at this template's end.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_reflisti(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    q: int,
    l: BtLay,
    gs: Seq<u32>,
    unset: bool,
    slots: Seq<Option<int>>,
) -> (r: (nat, Bm))
    requires
        at_code(is, q, reflisti_insns(q, l, gs, unset)),
        c.m.pc == q,
        regs_ok(c.m),
        0 <= q,
        place(q + reflisti_len(gs.len() as int, unset, l.bail)),
        place(l.back),
        mem.fold.len() == 256,
        l.bail ==> fold_apart(mem.fold),
        c.m.x[1] == mem.subj.len(),
        c.m.x[2] <= c.m.x[1],
        1 <= gs.len(),
        forall|j: int| 0 <= j < gs.len() ==> 2 * (#[trigger] gs[j]) + 1 < slots.len(),
        V0 + slots.len() <= 0x1000,
        slots_in(c.blk, slots),
    ensures
        ref_first_c(slots, gs, 0) is Some,
        ({
            let g = ref_first_c(slots, gs, 0)->0;
            let b = c.blk[V0 + 2 * g];
            let e = c.blk[V0 + 2 * g + 1];
            let pos = c.m.x[2];
            let end = q + reflisti_len(gs.len() as int, unset, l.bail);
            let none = b == u64::MAX as int || e == u64::MAX as int;
            let bl = l.bail && r.1.m.pc == b3_pc();
            &&& 0 <= g && 2 * g + 1 < slots.len()
            &&& r.0 >= 1
            &&& exec_b(is, c, mem, r.0) == Some(r.1)
            &&& kept_ref(r.1, c)
            &&& unset && none ==> r.1.m.pc == end && r.1.m.x[2] == pos
            &&& !(unset && none) && !bl && b <= e <= c.m.x[1] && refi_text(mem.subj, mem.fold, pos, b, e) ==> r.1.m.pc
                == end && r.1.m.x[2] == pos + (e - b)
            &&& !(unset && none) && !bl && !(b <= e <= c.m.x[1] && refi_text(mem.subj, mem.fold, pos, b, e)) ==> r.1.m.pc
                == l.back
            &&& !(unset && none) && l.bail && !bl && b <= e <= c.m.x[1] && refi_text(mem.subj, mem.fold, pos, b, e)
                ==> ref_ascii(mem.subj, pos, e - b)
        }),
{
    let n = gs.len() as int;
    let r0 = q + 6 * (n - 1);
    let last = gs.last() as int;
    let sel = rsel_insns(q, gs, 0, r0 + 2);
    let rf = refi_insns(r0, l, last, unset);
    lemma_reflisti_len(q, l, gs, unset);
    assert(reflisti_insns(q, l, gs, unset) == sel + rf);
    lemma_at_code_split(is, q, sel, rf);
    assert(r0 + refi_len(unset, l.bail) == q + reflisti_len(n, unset, l.bail));
    let (j1, d1) = lemma_rsel(is, c, mem, q, gs, 0, r0 + 2, slots);
    let g = ref_first_c(slots, gs, 0)->0;
    assert(2 * gs[n - 1] + 1 < slots.len());
    assert(0 <= g && 2 * g + 1 < slots.len());
    assert(d1.blk == c.blk && d1.m.x[1] == c.m.x[1] && d1.m.x[2] == c.m.x[2]);
    // The slots' words of `g`.
    let j0 = 2 * g;
    let j1s = 2 * g + 1;
    assert(V0 + 2 * g + 1 == V0 + j1s);
    assert(c.blk[V0 + j0] == enc_slot(slots[j0]));
    assert(c.blk[V0 + j1s] == enc_slot(slots[j1s]));
    assert(0 <= c.blk[V0 + 2 * g] < m64() && 0 <= c.blk[V0 + 2 * g + 1] < m64());
    if d1.m.pc == r0 + 2 {
        // A set group before the last: its span, both slots below
        // `u64::MAX`.
        assert(ref_span_c(slots, g) is Some);
        assert(c.blk[V0 + 2 * g] < u64::MAX as int && c.blk[V0 + 2 * g + 1] < u64::MAX as int);
        let (j2, d2) = lemma_refi_from(is, d1, mem, r0, l, last, unset);
        lemma_then(is, c, d1, d2, mem, j1, j2);
        assert forall|r: int| 0 <= r < 32 && r != 2 && r != 9 && r != 10 && r != 11 && r != 14 && r != 15 implies #[trigger] d2.m.x[r]
            == c.m.x[r] by {
            assert(d2.m.x[r] == d1.m.x[r]);
        }
        (j1 + j2, d2)
    } else {
        // None set before the last: the last group's template.
        assert(d1.m.pc == r0 && g == last);
        let (j2, d2) = lemma_refi(is, d1, mem, r0, l, last, unset);
        lemma_then(is, c, d1, d2, mem, j1, j2);
        assert forall|r: int| 0 <= r < 32 && r != 2 && r != 9 && r != 10 && r != 11 && r != 14 && r != 15 implies #[trigger] d2.m.x[r]
            == c.m.x[r] by {
            assert(d2.m.x[r] == d1.m.x[r]);
        }
        (j1 + j2, d2)
    }
}

/// A caseless duplicate-name reference's body ([`reflisti_insns`]): to
/// the next head at `refi_end_c`'s position for the group
/// `spec::ref_first_c` picks where the reference goes on, else to the
/// backtrack routine, one `vm_run_c` step either way; with the bail
/// class, possibly to the bail exit instead, and where it does not go
/// there the copy it took is below 0x80.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_reflisti(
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
        p.insts@[cfg.pc] matches Inst::BackrefList { list, caseless } && caseless && reflist_ok(p, list),
        fold_ok(p, l),
        v.whole == v.s,
    ensures
        way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
{
    let k = cfg.pc;
    let q = c.m.pc;
    let inst = p.insts@[k];
    let list = match inst {
        Inst::BackrefList { list, .. } => list,
        _ => 0,
    };
    let gs = ref_groups(p, list);
    let unset = unset_ok(p);
    let x2 = c.m.x[2];
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    assert(falls(p, k));
    assert(k + 1 < p.insts@.len());
    lemma_charges(p, l, k + 1);
    assert(body_insns(p, l, k, q) == reflisti_insns(q, l, gs, unset));
    lemma_reflisti_len(q, l, gs, unset);
    assert((list as int) < p.lists@.len() && gs == p.lists@[list as int]@);
    assert(mem.fold == l.fold);
    // The slots' words.
    let slots = cfg.slots;
    assert(l.nslots == 2 * (p.captures + 1));
    assert(slots_in(c.blk, slots)) by {
        assert forall|j: int| 0 <= j < slots.len() implies (#[trigger] slots[j] matches Some(x) ==> 0 <= x < u64::MAX as int) by {}
    }
    assert(forall|j: int| 0 <= j < gs.len() ==> 2 * (#[trigger] gs[j]) + 1 < slots.len());
    let (j, d) = lemma_reflisti(is, c, mem, q, l, gs, unset, slots);
    let g = ref_first_c(slots, gs, 0)->0;
    let b = c.blk[V0 + 2 * g];
    let e = c.blk[V0 + 2 * g + 1];
    // A compared pair `refi_bails` holds of: the bail exit (BT-ref-iU).
    if l.bail && d.m.pc == b3_pc() {
        super::btnative::lemma_heads_ge(is, p, l, k);
        return Way { j, e: d, nx: Nx::B3 };
    }
    // The state model's step: `bt_code` is of a program outside UTF mode,
    // and `fold_ok` has it outside UCP mode.
    assert(!p.utf && !p.ucp);
    let f1 = (f - 1) as nat;
    assert(ref_next_c(p, v, cfg, inst) == Some(refi_end_c(p, v, cfg, g)));
    crate::vm::spec_csm::lemma_run_csm_ref(p, l.ctx, v, mem.last, cfg, st, f1);
    lemma_ref_next_c(p, v, cfg, inst);
    super::btutf::lemma_reads_ref(p, v, cfg, st, f);
    assert(f1 + 1 == f);
    assert(cfg.pos == x2 && x2 <= v.s.len());
    let jb = 2 * g;
    assert(c.blk[V0 + jb] == enc_slot(cfg.slots[jb]));
    assert(c.blk[V0 + (jb + 1)] == enc_slot(cfg.slots[jb + 1]));
    assert(V0 + 2 * g + 1 == V0 + (jb + 1));
    if let (Some(sb), Some(se)) = (cfg.slots[jb], cfg.slots[jb + 1]) {
        assert(ref_span_c(cfg.slots, g) == Some((sb, se)));
        assert(b == sb && e == se && b < u64::MAX as int && e < u64::MAX as int);
        if b <= e <= v.s.len() {
            lemma_refi_literal(p.tables@, l.fold, v.s, x2, b, e);
        }
    } else {
        assert(ref_span_c(cfg.slots, g) is None);
        if !unset {
            assert(b == u64::MAX as int || e == u64::MAX as int);
            assert(!(b <= e <= c.m.x[1]));
        }
    }
    lemma_core_vars(c, d, mem, p, l, v, st);
    match refi_end_c(p, v, cfg, g) {
        Some(e2) => {
            let n2 = moved(cfg, k + 1, e2);
            assert(d.m.pc == l.heads[k + 1] && d.m.x[2] == e2);
            // The copy's units: below 0x80, as the group's are and the
            // fold table keeps wide units apart from them.
            if l.bail && e2 > x2 {
                assert(ref_ascii(v.s, x2, e - b));
                assert(e2 == x2 + (e - b));
                assert forall|i: int| x2 <= i < e2 implies #[trigger] super::btutf::ascii_at(v.s, i) by {
                    assert(v.s[x2 + (i - x2)] < 0x80);
                }
            }
            assert(l.bail ==> super::btutf::ascii_span(v.s, x2, e2));
            lemma_moved_vars(c.blk, l, cfg, k + 1, e2);
            assert(d.m.x[8] == c.m.x[8]);
            assert(w32(d.m.x[8]) + pend(l, k + 1) <= f1);
            assert(at_head(d, mem, p, l, v, n2, st, f1));
            Way { j, e: d, nx: Nx::Head(n2, st, f1) }
        },
        None => {
            assert(d.m.pc == l.back);
            assert(at_back(d, mem, p, l, v, st, f1));
            Way { j, e: d, nx: Nx::Back(st, f1) }
        },
    }
}

// ---- JS1, JS2 ----

/// The facts of a caseless duplicate-name reference's template over `m`
/// groups ([`reflisti_insns`]) from `bd`: `bd` through the group tests,
/// then the last group's caseless backreference's (`btcert::refi_f`).
pub(crate) open spec fn reflisti_f(m: int, unset: bool, bb: bool) -> Seq<Facts> {
    same(rsel_len(m), bd()) + refi_f(unset, bb)
}

/// A caseless duplicate-name reference over the groups `gs` at `q`
/// ([`reflisti_insns`]) from `bd` is certified, given the facts after it:
/// its group tests (`btcert::lemma_rsel_cert`), then the last group's
/// caseless backreference (`btcert::lemma_refi`).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_reflisti_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, gs: Seq<u32>, unset: bool)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        1 <= gs.len(),
        forall|j: int| 0 <= j < gs.len() ==> V0 + 2 * (#[trigger] gs[j]) + 1 < sh.bw,
        at_code(is, q, reflisti_insns(q, l, gs, unset)),
        at_f(fs, q, reflisti_f(gs.len() as int, unset, l.bail)),
        q + reflisti_len(gs.len() as int, unset, l.bail) <= l.back,
        sub(fs[q + reflisti_len(gs.len() as int, unset, l.bail)], hd()),
    ensures
        forall|pc: int| q <= pc < q + reflisti_len(gs.len() as int, unset, l.bail) ==> #[trigger] lok(is, fs, sh, pc),
{
    let n = gs.len() as int;
    let m = rsel_len(n);
    let r0 = q + m;
    let last = gs.last() as int;
    let sel = rsel_insns(q, gs, 0, r0 + 2);
    let rf = refi_insns(r0, l, last, unset);
    lemma_reflisti_len(q, l, gs, unset);
    assert(reflisti_insns(q, l, gs, unset) == sel + rf);
    lemma_at_code_split(is, q, sel, rf);
    lemma_at_f_split(fs, q, same(m, bd()), refi_f(unset, l.bail));
    lemma_same(fs, q, m, bd());
    assert(V0 + 2 * gs[n - 1] + 1 < sh.bw);
    super::btcert::lemma_refi(is, fs, sh, l, r0, last, unset);
    // The last group's template's first words, `bd`.
    assert(fs[r0 + 0] == refi_f(unset, l.bail)[0]);
    assert(fs[r0 + 2] == refi_f(unset, l.bail)[2]);
    assert(all_f(fs, q, r0 + 1, bd()));
    super::btcert::lemma_rsel_cert(is, fs, sh, l, q, gs, 0, r0 + 2);
    assert forall|pc: int| q <= pc < q + reflisti_len(n, unset, l.bail) implies #[trigger] lok(is, fs, sh, pc) by {
        if pc < r0 {
        } else {
        }
    }
}

// ---- The flags rule ----

/// A caseless duplicate-name reference's template at `q`, on to its end:
/// its group tests (`btemit::flags::lemma_rsel`), whose set group goes into
/// the last group's caseless backreference past its loads, to an add or a
/// compare, then that backreference (`btemit::flags::lemma_refi`).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_reflisti_flags(is: Seq<Insn>, q: int, l: BtLay, gs: Seq<u32>, unset: bool)
    requires
        super::btemit::flags::bctx(is, l),
        0 <= q,
        1 <= gs.len(),
        at_code(is, q, reflisti_insns(q, l, gs, unset)),
        super::emit::flags::lab(is, q + reflisti_len(gs.len() as int, unset, l.bail)),
    ensures
        super::op::aflags_in(is, q, q + reflisti_len(gs.len() as int, unset, l.bail)),
        super::op::land(is[q]),
{
    let n = gs.len() as int;
    let r0 = q + rsel_len(n);
    let last = gs.last() as int;
    let sel = rsel_insns(q, gs, 0, r0 + 2);
    let rf = refi_insns(r0, l, last, unset);
    let t = reflisti_insns(q, l, gs, unset);
    lemma_reflisti_len(q, l, gs, unset);
    assert(t == sel + rf);
    super::emit::flags::lemma_at_sub(is, q, t, sel.len() as int, rf);
    super::btemit::flags::lemma_refi(is, r0, l, last, unset);
    let e = q + reflisti_len(n, unset, l.bail);
    assert(r0 + refi_len(unset, l.bail) == e);
    // The set group's way in: an add (under `PCRE2_MATCH_UNSET_BACKREF`)
    // or a compare.
    super::emit::flags::lemma_at(is, r0, rf, r0 + 2);
    assert(super::op::land(is[r0 + 2]));
    assert(super::emit::flags::lab(is, r0 + 2));
    assert(super::emit::flags::lab(is, r0));
    if n > 1 {
        assert forall|j: int| 0 <= j < sel.len() implies #[trigger] is[q + j] == sel[j] by {
            assert(is[q + j] == t[j]);
        }
        super::btemit::flags::lemma_rsel(is, q, gs, 0, r0 + 2);
        super::emit::flags::lemma_in_cat(is, q, r0, e);
    }
}

// ---- JS7 ----

/// A caseless duplicate-name reference's template: its group tests, then
/// the last group's caseless backreference, each lowered.
pub(crate) proof fn lemma_reflisti_lowered(q: int, l: BtLay, gs: Seq<u32>, unset: bool)
    ensures
        super::btlowered::lowered(reflisti_insns(q, l, gs, unset), super::btlowered::cx(l)),
{
    let r0 = q + rsel_len(gs.len() as int);
    let sel = rsel_insns(q, gs, 0, r0 + 2);
    reveal(reflisti_insns);
    super::btlowered::lemma_rsel(q, gs, 0, r0 + 2, super::btlowered::cx(l));
    super::btlowered::lemma_refi(r0, l, gs.last() as int, unset);
    super::btlowered::lemma_cat(sel, refi_insns(r0, l, gs.last() as int, unset), super::btlowered::cx(l));
}

} // verus!
