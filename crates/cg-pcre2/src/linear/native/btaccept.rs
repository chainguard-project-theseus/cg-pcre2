//! JS3' for the backtracking profile, `(*ACCEPT)`'s template (BT-accept,
//! #1558, docs/jit.md section 3.5): an unnamed `(*ACCEPT)` in a program
//! with no recursion's instruction (`btsim::acc_norec`), beside verbs or
//! not (BT-accept-b, #1588), or outside every lookaround beside recursion
//! (BT-accept-rec, #1771, below), takes the step the state model's run with the
//! context map takes (`spec::accept_end`, `spec::accept_step`,
//! VS-accept). A verb's frame is one the scan passes over.
//!
//! - With no recursion's instruction, the stack holds no recursion's mark
//!   ([`lemma_no_rec`]: a frame's site names the instruction that pushed
//!   it), so `spec::accept_to` finds a lookaround's mark that encloses the
//!   verb or none (`spec::lemma_accept_to_norec`).
//! - Beside recursion (BT-accept-rec, #1771), only outside every
//!   lookaround (`btsim::no_encl`) and when every call returns through the
//!   same `GroupEnd` (`btsim::acc_rec_ok`): the stack can hold calls'
//!   marks, and `accept_to` is the open call's mark or none
//!   ([`lemma_accept_to_rec`]). [`lemma_acc_rec`]: at the call's mark the
//!   frame goes back on top and the code branches to that `GroupEnd`,
//!   which returns from the call; with no open call every popped frame
//!   goes back on and the match test runs.
//! - With no lookaround around the verb ([`lemma_acc_top`]), the match
//!   test: an empty match barred backtracks, one short of the window's
//!   end under `ENDANCHORED` ends the attempt with no match through the
//!   drain ([`lemma_drain`], BT-accept-end, #1588: every frame popped,
//!   then the backtrack routine over the empty stack), any other returns
//!   the match.
//! - Inside the lookaround the layout names, the scan for the topmost
//!   lookaround's mark (`btgroup::lemma_scan`), which `accept_to` finds
//!   when it is that lookaround's (`spec::lemma_accept_to_top`), cut as
//!   `spec::accept_look` cuts it: a negative lookaround backtracks, any
//!   other goes on at the mark's position with its match start put back
//!   ([`lemma_acc_end`]).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btenc::{B_END, B_ENDANCHORED, B_NOTEMPTY, B_NOTEMPTY_ATSTART, B_OFFSET, V0};
#[cfg(verus_keep_ghost)]
use super::btgroup::{
    lemma_s_mov616, lemma_s_sub16, lemma_scan, lemma_site_mark, lemma_stack_prefix,
};
#[cfg(verus_keep_ghost)]
use super::btnative::lemma_moved_vars;
#[cfg(verus_keep_ghost)]
use super::btnative::{
    Nx, Way, at_back, at_body, at_head, back_t, dec_slot, end_t, found_of, frame_enc, fw_l,
    lemma_body_code, lemma_charges, lemma_core_vars, lemma_fw, rel_core, run_t, stack_enc,
    var_word, way_ok,
};
#[cfg(verus_keep_ghost)]
use super::btrun::{
    kept_but, lemma_at, lemma_s, lemma_s_b, lemma_s_bc, lemma_s_cbw, lemma_s_cmp9, lemma_s_cmp21,
    lemma_s_cmpreg, lemma_s_frldr, lemma_s_ldr, lemma_s_str, lemma_then, lemma_var_write,
    lemma_w32_flag, place, regs_ok, vars_enc,
};
#[cfg(verus_keep_ghost)]
use super::btsim::{
    BMem, Bm, BtLay, acc_norec, acc_top_insns, accept_insns, accept_ok, bail_pc, body_insns,
    bt_code, cend_insns, ctgt, drain_insns, exec_b, fsb_l, goes_to, inst_ok, marks_ok, nsites, nv,
    scan_insns, vstart,
};
#[cfg(verus_keep_ghost)]
use super::check::{Cond, Insn, m64, w32};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
#[cfg(verus_keep_ghost)]
use crate::vm::prog::{Inst, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    AttemptView, ChoiceC, Config, Ended, GroupNext, MarkKind, accept_at, accept_end, accept_look,
    accept_step, accept_to, cond_target, empty_barred, lemma_accept_to_norec, lemma_accept_to_top,
    lemma_top_mark_is, look_encl, look_g_at, look_gc_at, mark_neg, no_rec_stack, passed, snap,
    state_view, top_mark, vm_back_cs, vm_run_cs,
};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{accept_ret, lemma_rec_open, moved, rec_open};

verus! {

// ---- The spec's step ----

/// [`vm_run_cs`] at an `(*ACCEPT)`: its arm.
pub(crate) proof fn lemma_vm_accept(
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    mem: BMem,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
)
    requires
        f >= 1,
        accept_at(p, cfg.pc),
    ensures
        run_t(p, l, v, mem, cfg, st, f) == match accept_end(p, v, cfg, st) {
            Some(e) => end_t(mem, cfg, e),
            None => match accept_step(p, v, cfg, st) {
                GroupNext::Go(n, s) => run_t(p, l, v, mem, n, s, (f - 1) as nat),
                GroupNext::Back(s) => back_t(p, l, v, mem, s, (f - 1) as nat),
                GroupNext::Stuck => None,
            },
        },
{
    reveal_with_fuel(crate::vm::spec_csm::vm_run_csm, 1);
    assert(p.insts@[cfg.pc] is Verb);
    assert(!crate::vm::spec::look1_at(p, cfg.pc));
    assert(crate::vm::spec::verb_kind(p, cfg.pc) is None);
    assert(!crate::vm::spec::local_item(p.insts@[cfg.pc]) && !crate::vm::spec::state_inst(p.insts@[cfg.pc]));
}

/// The frame region of a program with no recursion's instruction holds
/// no recursion's mark: a frame's site names its instruction
/// ([`frame_enc`]'s `Rec` arm).
pub(crate) proof fn lemma_no_rec(fr: Seq<int>, p: Program<u8>, l: BtLay, st: Seq<ChoiceC>)
    requires
        stack_enc(fr, p, l, st),
        crate::vm::spec::no_recurse(p),
        forall|s: int| 0 <= s < nsites(l) ==> 0 <= #[trigger] l.sitek[s] < p.insts@.len(),
    ensures
        no_rec_stack(st),
{
    assert forall|i: int| 0 <= i < st.len() implies !(#[trigger] st[i] is Rec) by {
        assert(frame_enc(fr, i * fw_l(l), p, l, st[i]));
        if let ChoiceC::Rec(y) = st[i] {
            let s = fr[i * fw_l(l)];
            assert(0 <= l.sitek[s] < p.insts@.len());
            assert(!crate::vm::spec::recurse_inst(p.insts@[l.sitek[s]]));
        }
    }
}

// ---- The top level ----

/// `(*ACCEPT)`'s test at the top level at `q` ([`acc_top_insns`]): an
/// empty match barred to the backtrack routine with the state as it was;
/// else under `ENDANCHORED` short of the window's end the drain at `q +
/// 18`, the state as it was but x11 and x15; else
/// the end into the result word, status 1 and its `ret`.
pub(crate) proof fn lemma_acc_top(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    q: int,
    l: BtLay,
    v: AttemptView<u8>,
    cfg: Config,
) -> (r: (nat, Bm))
    requires
        at_code(is, q, acc_top_insns(q, l)),
        c.m.pc == q,
        regs_ok(c.m),
        c.m.x[1] == v.s.len(),
        c.m.x[2] == cfg.pos,
        vars_enc(c.blk, l, cfg),
        super::btrun::call_words(c.blk, v),
        nv(l) <= super::btenc::MAX_VARS,
        place(q),
        place(q + 18),
        place(l.back),
        place(bail_pc()),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.fr == c.fr,
        r.1.m.x[2] == c.m.x[2],
        empty_barred(state_view(v, cfg), cfg.pos) ==> r.1.m.pc == l.back && r.1.blk == c.blk && kept_but(
            r.1.m,
            c.m,
            11,
            15,
        ),
        !empty_barred(state_view(v, cfg), cfg.pos) && v.endanchored && cfg.pos != v.s.len() ==> r.1.m.pc == q + 18
            && r.1.blk == c.blk && kept_but(r.1.m, c.m, 11, 15),
        !empty_barred(state_view(v, cfg), cfg.pos) && !(v.endanchored && cfg.pos != v.s.len()) ==> r.1.m.pc == q + 17
            && is[q + 17] == Insn::Ret && r.1.m.x[0] == 1 && r.1.blk == c.blk.update(B_END as int, c.m.x[2]),
{
    let t = acc_top_insns(q, l);
    assert forall|j: int| 0 <= j < 18 implies is[q + j] == #[trigger] t[j] by {
        lemma_at(is, q, t, j);
    }
    let x2 = c.m.x[2];
    let st = cfg.start;
    let vs = vstart(l);
    assert(0 <= vs < 0x1000 && vs < c.blk.len());
    // 0, 1, 2: the start against the position.
    lemma_s_ldr(is, c, mem, 11, vs as u32);
    let c1 = exec_b(is, c, mem, 1)->0;
    assert(c1.m.x[11] == st);
    lemma_s_cmpreg(is, c1, mem, 2, 11);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_s_bc(is, c2, mem, Cond::Ne, q + 11);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_then(is, c, c2, c3, mem, 2, 1);
    let ne = v.notempty;
    let nas = v.notempty_atstart;
    let off = v.start_offset;
    let mut k: nat = 3;
    let mut d = c3;
    if x2 == st {
        // 3, 4: NOTEMPTY.
        lemma_s_ldr(is, d, mem, 11, B_NOTEMPTY);
        let d1 = exec_b(is, d, mem, 1)->0;
        lemma_w32_flag(c.blk[B_NOTEMPTY as int]);
        lemma_s_cbw(is, d1, mem, 11, true, l.back);
        let d2 = exec_b(is, d1, mem, 1)->0;
        lemma_then(is, c, d, d1, mem, k, 1);
        lemma_then(is, c, d1, d2, mem, k + 1, 1);
        if ne {
            assert(d2.m.pc == l.back);
            assert(empty_barred(state_view(v, cfg), cfg.pos));
            assert(kept_but(d2.m, c.m, 11, 15));
            return ((k + 2) as nat, d2);
        }
        // 5, 6: NOTEMPTY_ATSTART.
        lemma_s_ldr(is, d2, mem, 11, B_NOTEMPTY_ATSTART);
        let d3 = exec_b(is, d2, mem, 1)->0;
        lemma_w32_flag(c.blk[B_NOTEMPTY_ATSTART as int]);
        lemma_s_cbw(is, d3, mem, 11, false, q + 11);
        let d4 = exec_b(is, d3, mem, 1)->0;
        lemma_then(is, c, d2, d3, mem, k + 2, 1);
        lemma_then(is, c, d3, d4, mem, k + 3, 1);
        if nas {
            // 7 to 10: the start against the start offset.
            lemma_s_ldr(is, d4, mem, 15, B_OFFSET);
            let d5 = exec_b(is, d4, mem, 1)->0;
            lemma_s_ldr(is, d5, mem, 11, vs as u32);
            let d6 = exec_b(is, d5, mem, 1)->0;
            lemma_s_cmpreg(is, d6, mem, 11, 15);
            let d7 = exec_b(is, d6, mem, 1)->0;
            lemma_s_bc(is, d7, mem, Cond::Eq, l.back);
            let d8 = exec_b(is, d7, mem, 1)->0;
            lemma_then(is, c, d4, d5, mem, k + 4, 1);
            lemma_then(is, c, d5, d6, mem, k + 5, 1);
            lemma_then(is, c, d6, d7, mem, k + 6, 1);
            lemma_then(is, c, d7, d8, mem, k + 7, 1);
            if st == off {
                assert(d8.m.pc == l.back);
                assert(empty_barred(state_view(v, cfg), cfg.pos));
                assert(kept_but(d8.m, c.m, 11, 15));
                return ((k + 8) as nat, d8);
            }
            k = (k + 8) as nat;
            d = d8;
        } else {
            k = (k + 4) as nat;
            d = d4;
        }
    }
    assert(d.m.pc == q + 11);
    assert(exec_b(is, c, mem, k) == Some(d));
    assert(kept_but(d.m, c.m, 11, 15) && d.blk == c.blk && d.fr == c.fr && d.m.x[2] == x2);
    assert(!empty_barred(state_view(v, cfg), cfg.pos));
    // 11, 12: ENDANCHORED.
    lemma_s_ldr(is, d, mem, 11, B_ENDANCHORED);
    let e1 = exec_b(is, d, mem, 1)->0;
    lemma_w32_flag(c.blk[B_ENDANCHORED as int]);
    lemma_s_cbw(is, e1, mem, 11, false, q + 15);
    let e2 = exec_b(is, e1, mem, 1)->0;
    lemma_then(is, c, d, e1, mem, k, 1);
    lemma_then(is, c, e1, e2, mem, k + 1, 1);
    let mut j: nat = (k + 2) as nat;
    let mut e = e2;
    if v.endanchored {
        // 13, 14: the window's end, else the drain.
        lemma_s_cmp21(is, e2, mem);
        let e3 = exec_b(is, e2, mem, 1)->0;
        lemma_s_bc(is, e3, mem, Cond::Ne, q + 18);
        let e4 = exec_b(is, e3, mem, 1)->0;
        lemma_then(is, c, e2, e3, mem, k + 2, 1);
        lemma_then(is, c, e3, e4, mem, k + 3, 1);
        if x2 != v.s.len() {
            assert(e4.m.pc == q + 18);
            assert(e4.blk == c.blk);
            assert(kept_but(e4.m, c.m, 11, 15));
            return ((k + 4) as nat, e4);
        }
        j = (k + 4) as nat;
        e = e4;
    }
    assert(e.m.pc == q + 15 && e.m.x[2] == x2 && e.blk == c.blk);
    assert(exec_b(is, c, mem, j) == Some(e));
    // 15, 16: the end, status 1.
    lemma_s_str(is, e, mem, 2, B_END);
    let f1 = exec_b(is, e, mem, 1)->0;
    lemma_s(is, f1, mem, Insn::Movz { t: 0, imm: 1 });
    let f2 = exec_b(is, f1, mem, 1)->0;
    lemma_then(is, c, e, f1, mem, j, 1);
    lemma_then(is, c, f1, f2, mem, j + 1, 1);
    assert(f2.m.pc == q + 17 && f2.m.x[0] == 1);
    ((j + 2) as nat, f2)
}

/// The drain at `q` ([`drain_insns`]) from `i` frames: each popped in
/// turn, then the backtrack routine with the frame top at the region's
/// base, only x6 and x16 changed.
pub(crate) proof fn lemma_drain(is: Seq<Insn>, c: Bm, mem: BMem, l: BtLay, q: int, i: int) -> (r: (nat, Bm))
    requires
        at_code(is, q, drain_insns(q, l)),
        c.m.pc == q,
        place(q),
        place(q + 4),
        place(l.back),
        regs_ok(c.m),
        1 <= nv(l) <= super::btenc::MAX_VARS,
        0 <= i,
        c.m.x[6] == mem.frames + 8 * (i * fw_l(l)),
        c.m.x[4] == mem.frames,
        0x10000 <= mem.frames,
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        r.1.blk == c.blk && r.1.fr == c.fr && r.1.v == c.v,
        regs_ok(r.1.m),
        r.1.m.pc == l.back,
        r.1.m.x[6] == mem.frames,
        forall|x: int| 0 <= x < 32 && x != 6 && x != 16 ==> #[trigger] r.1.m.x[x] == c.m.x[x],
    decreases i,
{
    let ts = drain_insns(q, l);
    let fw = fw_l(l);
    let fs = fsb_l(l);
    lemma_fw(l, i);
    let x6 = c.m.x[6];
    lemma_at(is, q, ts, 0);
    lemma_s_sub16(is, c, mem, fs as u32);
    let c1 = exec_b(is, c, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod((x6 - fs) as nat, m64() as nat);
    assert(c1.m.x[16] == x6 - fs);
    lemma_at(is, q, ts, 1);
    lemma_s_cmpreg(is, c1, mem, 16, 4);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_at(is, q, ts, 2);
    lemma_s_bc(is, c2, mem, Cond::Lo, l.back);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_then(is, c, c2, c3, mem, 2, 1);
    if i == 0 {
        assert(c3.m.pc == l.back);
        return (3, c3);
    }
    assert(x6 - fs == mem.frames + 8 * ((i - 1) * fw));
    assert(c3.m.pc == q + 3);
    lemma_at(is, q, ts, 3);
    lemma_s_mov616(is, c3, mem);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_at(is, q, ts, 4);
    lemma_s_b(is, c4, mem, q);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    lemma_then(is, c, c4, c5, mem, 4, 1);
    assert(regs_ok(c5.m));
    assert(c5.m.pc == q);
    let r = lemma_drain(is, c5, mem, l, q, i - 1);
    lemma_then(is, c, c5, r.1, mem, 5, r.0);
    (5 + r.0, r.1)
}

/// The frame top moved to the region's base, nothing else the relation
/// reads changed: the relation holds over the empty stack.
proof fn lemma_core_empty(c: Bm, e: Bm, mem: BMem, p: Program<u8>, l: BtLay, v: AttemptView<u8>, st: Seq<ChoiceC>)
    requires
        rel_core(c, mem, p, l, v, st),
        // BT-link S2: no open call (the link 0).
        rec_open(p, st, 0) == -1,
        e.blk == c.blk && e.fr == c.fr,
        regs_ok(e.m),
        e.m.x[6] == mem.frames,
        forall|x: int| 0 <= x < 32 && x != 6 && x != 11 && x != 15 && x != 16 ==> #[trigger] e.m.x[x] == c.m.x[x],
    ensures
        rel_core(e, mem, p, l, v, Seq::<ChoiceC>::empty()),
{
    if l.rec {
        super::btlink::lemma_link_drain(c.blk[super::btsim::blink(l)], c.fr, e.fr, mem.frames, p, l, st);
    }
    lemma_fw(l, st.len() as int);
    super::btscs::lemma_rs_inv_empty(l, v.whole.len() as int);
    assert(e.m.x[1] == c.m.x[1] && e.m.x[4] == c.m.x[4] && e.m.x[7] == c.m.x[7] && e.m.x[8] == c.m.x[8]);
    assert(mem.frames + 8 * (0 * fw_l(l)) == mem.frames);
    assert(stack_enc(e.fr, p, l, Seq::<ChoiceC>::empty()));
}

// ---- The step ----

/// Where an `(*ACCEPT)`'s step lands, as `spec::accept_end` and
/// `spec::accept_step` say (BT-accept-u, #2092): on at the head or the
/// backtrack their step goes to, with one less fuel, or anywhere once
/// the attempt has ended. `btnative::lemma_head_step` reads the read set
/// through it (`btutf::lemma_reads_accept`).
pub(crate) open spec fn acc_nx(p: Program<u8>, v: AttemptView<u8>, cfg: Config, st: Seq<ChoiceC>, f: nat, nx: Nx) -> bool {
    match nx {
        Nx::Head(n, s, f1) => f1 == f - 1 && accept_end(p, v, cfg, st) is None && accept_step(p, v, cfg, st)
            == GroupNext::Go(n, s),
        Nx::Back(s, f1) => accept_end(p, v, cfg, st) is Some || (f1 == f - 1 && accept_end(p, v, cfg, st) is None
            && accept_step(p, v, cfg, st) == GroupNext::Back(s)),
        Nx::Bail | Nx::B3 => true,
        _ => accept_end(p, v, cfg, st) is Some,
    }
}

/// An `(*ACCEPT)` at `cfg.pc`, at `q` past its head's charge
/// ([`accept_insns`]): one step of [`vm_run_cs`] (`spec::accept_end`,
/// `spec::accept_step`), a return with its match, or the bail exit.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_accept_step(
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
        accept_at(p, cfg.pc),
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        f >= 1,
        // BT-accept-u: it lands where the spec's step goes (S2, #2120:
        // beside recursion too).
        acc_nx(p, v, cfg, st, f, w.nx),
{
    let k = cfg.pc;
    let q = c.m.pc;
    let n = p.insts@.len() as int;
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    let t = body_insns(p, l, k, q);
    assert(t == accept_insns(p, l, k, q));
    assert(inst_ok(p, l, k));
    reveal(inst_ok);
    assert(accept_ok(p, l, k));
    assert(marks_ok(p, l));
    assert(is.len() <= 0x3_FFFF);
    // BT-napl: in a `spec_napl::napl_prog` program some lookaround
    // encloses an `(*ACCEPT)` (VS-napl-acc), so with the flag it is
    // inside one (BT-napl-accept, `btnapla`).
    crate::vm::spec_napl::lemma_napl_not_at(p, k);
    // BT-scs: nor a scan_substring's (`spec_scs::scs_prog`).
    if l.scs {
        super::btscs::lemma_scs_no_accept(is, p, l, k);
    }
    reveal(super::btsim::no_encl);
    assert(l.napl ==> l.dw[k] != k);
    let f1 = (f - 1) as nat;
    assert(f >= 1);
    let j0 = l.dw[k];
    if j0 == k && !acc_norec(p) {
        // In a program with recursion (BT-accept-rec): the open call's
        // scan first.
        assert(t == super::btsim::acc_rec_insns(q, l, l.heads[super::btsim::acc_tgt(p, l)]));
        return lemma_acc_rec(is, mem, p, l, v, c, cfg, st, f);
    }
    reveal(acc_norec);
    lemma_vm_accept(p, l, v, mem, cfg, st, f);
    lemma_no_rec(c.fr, p, l, st);
    lemma_accept_to_norec(p, st, k);
    if j0 == k {
        // No lookaround around it: the match test.
        assert(accept_to(p, st, k, 0) == -1) by {
            reveal(super::btsim::no_encl);
            if accept_to(p, st, k, 0) >= 0 {
                let y = st[accept_to(p, st, k, 0)]->Mark_0;
                assert(!look_encl(p, y.pc, k));
            }
        }
        assert(t == acc_top_insns(q, l));
        assert(place(q) && place(q + 18) && place(q + 22) && place(l.back) && place(bail_pc())) by {
            assert(q + 23 <= is.len());
        }
        crate::vm::spec::lemma_rec_open_nr(p, st, 0);
        return lemma_acc_top_way(is, mem, p, l, v, c, 0, c, cfg, st, f);
    }
    // Inside the lookaround `j0`: the scan for the topmost lookaround's mark.
    // BT-napl-accept: with the flag its bound is the closed site, so it
    // stops at a closed frame too (`btnapla::acc_t`).
    let sc = scan_insns(q, l, super::btnapla::acc_t(l));
    assert(t.subrange(0, 7) == sc);
    lemma_at_code_split(is, q, sc, t.subrange(7, t.len() as int));
    assert(sc + t.subrange(7, t.len() as int) =~= t);
    let (j1, d1, j) = lemma_scan(is, c, mem, p, l, st, q, super::btnapla::acc_t(l), st.len() as int);
    if d1.m.pc == bail_pc() {
        return Way { j: j1, e: d1, nx: Nx::Bail };
    }
    let fw = fw_l(l);
    lemma_fw(l, st.len() as int);
    assert(frame_enc(c.fr, j * fw, p, l, st[j]));
    super::btnapla::lemma_site_a(c.fr, j * fw, p, l, st[j]);
    let s = c.fr[j * fw];
    assert(d1.m.x[9] == s && s < 256);
    let cut = st.subrange(0, j);
    lemma_stack_prefix(c.fr, p, l, st, j);
    assert(cut.len() == j);
    assert(j * fw + fw <= st.len() * fw);
    super::btscs::lemma_rs_inv_prefix(l, st, v.whole.len() as int, j);
    assert(rel_core(d1, mem, p, l, v, cut));
    assert forall|jj: int| j < jj < st.len() implies passed(#[trigger] st[jj], true) by {
        assert(frame_enc(c.fr, jj * fw, p, l, st[jj]));
        super::btnapla::lemma_site_a(c.fr, jj * fw, p, l, st[jj]);
    }
    // The site's check.
    lemma_at(is, q, t, 7);
    lemma_s_cmp9(is, d1, mem, l.site[j0] as u32);
    let d2 = exec_b(is, d1, mem, 1)->0;
    lemma_at(is, q, t, 8);
    lemma_s_bc(is, d2, mem, Cond::Ne, bail_pc());
    let d3 = exec_b(is, d2, mem, 1)->0;
    lemma_then(is, c, d1, d2, mem, j1, 1);
    lemma_then(is, c, d2, d3, mem, j1 + 1, 1);
    let j3 = (j1 + 2) as nat;
    if d3.m.pc == bail_pc() {
        return Way { j: j3, e: d3, nx: Nx::Bail };
    }
    assert(d3.m.pc == q + 9);
    assert(0 <= l.site[j0] < nsites(l) && l.sitek[l.site[j0]] == j0);
    assert(s == l.site[j0]);
    assert(st[j] is Mark);
    let m = st[j]->Mark_0;
    assert(m.pc == j0);
    assert(st[j] == ChoiceC::Mark(m, MarkKind::Look));
    lemma_top_mark_is(st, true, j);
    lemma_accept_to_top(p, st, k);
    assert(accept_to(p, st, k, 0) == j);
    assert(accept_end(p, v, cfg, st) is None);
    assert(accept_step(p, v, cfg, st) == accept_look(p, cfg, st, j));
    if p.insts@[j0] matches Inst::LookStart { look, cond_no, .. } && look.negated && cond_no is None {
        // A negative lookaround: its body matched, so it fails.
        assert(look_g_at(p, m.pc) && !crate::vm::spec::look_c_at(p, m.pc)) by {
            crate::vm::spec::lemma_look_g_not_c(p, j0);
        }
        assert(mark_neg(p, m, MarkKind::Look));
        assert(t == sc + seq![
            Insn::CmpImm { n: 9, imm: l.site[j0] as u32 },
            super::btsim::bc(q + 8, Cond::Ne, bail_pc()),
        ] + seq![super::btsim::b_to(q + 9, l.back)]);
        lemma_at(is, q, t, 9);
        lemma_s_b(is, d3, mem, l.back);
        let e = exec_b(is, d3, mem, 1)->0;
        lemma_then(is, c, d3, e, mem, j3, 1);
        assert(accept_look(p, cfg, st, j) == GroupNext::Back(cut));
        assert(at_back(e, mem, p, l, v, cut, f1));
        return Way { j: j3 + 1, e, nx: Nx::Back(cut, f1) };
    }
    assert(at_code(is, q + 9, cend_insns(q + 9, l, ctgt(p, l, j0)))) by {
        let pre = scan_insns(q, l, super::btnapla::acc_t(l)) + seq![
            Insn::CmpImm { n: 9, imm: l.site[j0] as u32 },
            super::btsim::bc(q + 8, Cond::Ne, bail_pc()),
        ];
        assert(t == pre + cend_insns(q + 9, l, ctgt(p, l, j0)));
        lemma_at_code_split(is, q, pre, cend_insns(q + 9, l, ctgt(p, l, j0)));
    }
    lemma_acc_end(is, mem, p, l, v, c, cfg, st, f, d3, j3, j, m)
}

/// The match test at the top level ([`acc_top_insns`] at `c`, reached in
/// `jb` steps from `c0`), where [`accept_to`] finds nothing: an empty
/// match barred backtracks with the stack as it is, one short of the
/// window's end under `ENDANCHORED` ends the attempt through the drain,
/// any other returns the match (`spec::accept_end`, `spec::accept_step`).
#[verifier::spinoff_prover]
proof fn lemma_acc_top_way(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c0: Bm,
    jb: nat,
    c: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
) -> (w: Way)
    requires
        exec_b(is, c0, mem, jb) == Some(c),
        accept_at(p, cfg.pc),
        f >= 1,
        accept_to(p, st, cfg.pc, 0) == -1,
        at_code(is, c.m.pc, acc_top_insns(c.m.pc, l)),
        place(c.m.pc),
        place(c.m.pc + 18),
        place(c.m.pc + 22),
        place(l.back),
        place(bail_pc()),
        rel_core(c, mem, p, l, v, st),
        // BT-link S2: no open call, so the link 0.
        rec_open(p, st, 0) == -1,
        c.m.x[2] == cfg.pos,
        0 <= cfg.pos <= v.s.len(),
        vars_enc(c.blk, l, cfg),
        w32(c.m.x[8]) <= f - 1,
    ensures
        way_ok(is, mem, p, l, v, c0, w, run_t(p, l, v, mem, cfg, st, f)),
        acc_nx(p, v, cfg, st, f, w.nx),
{
    let q = c.m.pc;
    let t = acc_top_insns(q, l);
    let f1 = (f - 1) as nat;
    lemma_vm_accept(p, l, v, mem, cfg, st, f);
    let (j1, d) = lemma_acc_top(is, c, mem, q, l, v, cfg);
    lemma_then(is, c0, c, d, mem, jb, j1);
    let j = jb + j1;
    if empty_barred(state_view(v, cfg), cfg.pos) {
        assert(accept_end(p, v, cfg, st) is None);
        assert(accept_step(p, v, cfg, st) == GroupNext::Back(st));
        lemma_core_vars(c, d, mem, p, l, v, st);
        assert(at_back(d, mem, p, l, v, st, f1));
        return Way { j, e: d, nx: Nx::Back(st, f1) };
    }
    if v.endanchored && cfg.pos != v.s.len() {
        // Short of the end under `ENDANCHORED`: the attempt ends with no
        // match, the drain empties the frame region, and the backtrack
        // routine finds no frame (`vm_back_cs` of the empty stack).
        assert(accept_end(p, v, cfg, st) == Some(Ended::NoMatch));
        let dr = drain_insns(q + 18, l);
        assert(t =~= t.subrange(0, 18) + dr);
        lemma_at_code_split(is, q, t.subrange(0, 18), dr);
        lemma_fw(l, st.len() as int);
        let (j2, e) = lemma_drain(is, d, mem, l, q + 18, st.len() as int);
        lemma_then(is, c0, d, e, mem, j, j2);
        lemma_core_empty(c, e, mem, p, l, v, st);
        let em = Seq::<ChoiceC>::empty();
        assert(w32(e.m.x[8]) <= f1);
        assert(at_back(e, mem, p, l, v, em, f1));
        super::btnative::lemma_vm_back_none(p, l, v, mem, f1);
        return Way { j: j + j2, e, nx: Nx::Back(em, f1) };
    }
    assert(accept_end(p, v, cfg, st) == Some(Ended::Match((cfg.start, cfg.pos, cfg.slots))));
    let b2 = c.blk.update(B_END as int, c.m.x[2]);
    assert(d.blk == b2);
    assert(b2[vstart(l)] == c.blk[vstart(l)]);
    super::btnative::lemma_dec_slots(c.blk, l, cfg);
    assert forall|i: int| 0 <= i < l.nslots implies #[trigger] b2[V0 + i] == c.blk[V0 + i] by {}
    assert(Seq::new(l.nslots as nat, |i: int| dec_slot(b2[V0 + i])) =~= Seq::new(
        l.nslots as nat,
        |i: int| dec_slot(c.blk[V0 + i]),
    ));
    assert(found_of(d.blk, l) == (cfg.start, cfg.pos, cfg.slots));
    assert(d.blk[super::btenc::B_AT as int] == c.blk[super::btenc::B_AT as int]);
    if l.mark {
        // BT-mark part 3: the match's marks, as `btnative::lemma_body_match`'s.
        reveal(super::btnative::blast_ok);
        reveal(super::btnative::ret_marks);
        assert(d.blk[super::btsim::vmark(l)] == c.blk[super::btsim::vmark(l)]);
        assert(d.blk[super::btsim::blast(l)] == c.blk[super::btsim::blast(l)]);
        super::btnative::lemma_dec_mark(cfg.mark);
        super::btnative::lemma_dec_mark(mem.last);
    }
    Way { j, e: d, nx: Nx::Ret }
}

/// [`accept_to`] at an instruction no lookaround encloses
/// (BT-accept-rec, #1771): no lookaround's mark stops it, so it pairs
/// the returns' marks with the calls' as `spec::rec_open` does and finds
/// the open call's mark, or none.
pub(crate) proof fn lemma_accept_to_rec(p: Program<u8>, st: Seq<ChoiceC>, k: int, r: nat)
    requires
        super::btsim::no_encl(p, k),
    ensures
        accept_to(p, st, k, r) == rec_open(p, st, r),
    decreases st.len(),
{
    reveal(super::btsim::no_encl);
    if st.len() > 0 {
        let d = st.drop_last();
        lemma_accept_to_rec(p, d, k, r);
        lemma_accept_to_rec(p, d, k, r + 1);
        if r > 0 {
            lemma_accept_to_rec(p, d, k, (r - 1) as nat);
        }
        if let ChoiceC::Mark(y, _) = st.last() {
            assert(!look_encl(p, y.pc, k));
        }
    }
}

/// An `(*ACCEPT)` outside every lookaround in a program with recursion,
/// at `c` past its head's charge (BT-accept-rec, #1771,
/// [`super::btsim::acc_rec_insns`]): [`accept_to`] is the open call's
/// mark ([`lemma_accept_to_rec`]), which the scan's round finds from
/// level 0 (`btrecrun::lemma_rscan`). At it, the call's frame put back
/// on top, the stack cut just above it, and on at the called group's
/// `GroupEnd` ([`super::btsim::acc_tgt`], every call's
/// `spec::accept_ret`), as `spec::accept_step`'s `Rec` case says; with
/// none, every popped frame put back (`btrecrun::lemma_repush`) and the
/// match test ([`lemma_acc_top_way`]). Or the bail exit.
#[verifier::spinoff_prover]
proof fn lemma_acc_rec(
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
        accept_at(p, cfg.pc),
        l.dw[cfg.pc] == cfg.pc,
        !acc_norec(p),
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        // BT-accept-u S2 (#2120): it lands where the spec's step goes.
        acc_nx(p, v, cfg, st, f, w.nx),
{
    let k = cfg.pc;
    let q = c.m.pc;
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    assert(inst_ok(p, l, k));
    reveal(inst_ok);
    assert(accept_ok(p, l, k));
    assert(super::btsim::acc_rec_ok(p, l));
    let r = super::btsim::acc_tgt(p, l);
    let to = l.heads[r];
    let t = body_insns(p, l, k, q);
    assert(t == super::btsim::acc_rec_insns(q, l, to));
    reveal(super::btsim::acc_rec_insns);
    assert(super::btsim::bt_code_u(is, p, l));
    assert(marks_ok(p, l));
    assert(is.len() <= 0x3_FFFF);
    assert(f >= 1);
    let f1 = (f - 1) as nat;
    let a = super::btsim::vlv_insns();
    let sr = super::btrecurse::scan_round(q + 3, l, q + 25);
    let rp = super::btsim::repush_insns(q + 20, l);
    let mid = seq![
        super::btsim::b_to(q + 24, to),
        Insn::LdrBlk { t: 15, k: super::btenc::B_ZERO },
        Insn::SubImm { d: 15, n: 15, imm: 1 },
    ];
    let rl = super::btrecurse::repush_loop(q + 27, l, q + 37);
    let at = acc_top_insns(q + 37, l);
    assert(t == a + sr + rp + mid + rl + at);
    lemma_at_code_split(is, q, a + sr + rp + mid + rl, at);
    lemma_at_code_split(is, q, a + sr + rp + mid, rl);
    lemma_at_code_split(is, q, a + sr + rp, mid);
    lemma_at_code_split(is, q, a + sr, rp);
    lemma_at_code_split(is, q, a, sr);
    assert(q + 60 <= is.len());
    lemma_vm_accept(p, l, v, mem, cfg, st, f);
    lemma_accept_to_rec(p, st, k, 0);
    let fw = fw_l(l);
    let n = st.len() as int;
    lemma_fw(l, n);
    assert(n <= n * fw) by (nonlinear_arith)
        requires
            n >= 0,
            fw >= 1,
    ;
    // The level 0 and the count.
    assert(super::btenc::B_ZERO < c.blk.len() && c.blk[super::btenc::B_ZERO as int] == 0);
    let (j1, c1) = super::btverb::lemma_vlv(is, c, mem, q);
    assert(c1.m.x[6] == mem.frames + 8 * (n * fw));
    assert(mem.frames + 8 * (n * fw) < m64());
    assert(c1.m.x[14] == m64() - 1 - (n - n));
    assert(forall|s: int| 0 <= s < nsites(l) ==> 0 <= #[trigger] l.sitek[s] < p.insts@.len());
    let (j2, c2, jj) = super::btrecrun::lemma_rscan(is, c1, mem, p, l, st, q + 3, q + 25, n, 0);
    lemma_then(is, c, c1, c2, mem, j1, j2);
    assert(st.subrange(0, n) =~= st);
    let jt = j1 + j2;
    if c2.m.pc == q + 25 {
        // No open call: every popped frame back on, then the match test.
        assert(rec_open(p, st, 0) == -1);
        lemma_at(is, q + 24, mid, 1);
        lemma_s_ldr(is, c2, mem, 15, super::btenc::B_ZERO);
        let e1 = exec_b(is, c2, mem, 1)->0;
        lemma_at(is, q + 24, mid, 2);
        super::btrecrun::lemma_s_subw(is, e1, mem, 15, 15, 1);
        let e2 = exec_b(is, e1, mem, 1)->0;
        vstd::arithmetic::div_mod::lemma_small_mod((m64() - 1) as nat, m64() as nat);
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(-1, m64());
        lemma_then(is, c, c2, e1, mem, jt, 1);
        lemma_then(is, c, e1, e2, mem, jt + 1, 1);
        super::btrecrun::lemma_back_on(l, 0, n, n);
        assert(0 < fsb_l(l) < 0x1000);
        let (j3, e3) = super::btrecrun::lemma_repush(is, e2, mem, l, q + 27, q + 37, n);
        lemma_then(is, c, e2, e3, mem, jt + 2, j3);
        if e3.m.pc == bail_pc() {
            return Way { j: jt + 2 + j3, e: e3, nx: Nx::Bail };
        }
        if n > 0 {
            vstd::arithmetic::div_mod::lemma_small_mod(e3.m.x[8] as nat, 0x1_0000_0000nat);
        }
        assert(rel_core(c, mem, p, l, v, st));
        super::btrecrun::lemma_core_regs(c, e3, mem, p, l, v, st, st);
        assert(e3.m.pc == q + 37);
        return lemma_acc_top_way(is, mem, p, l, v, c, jt + 2 + j3, e3, cfg, st, f);
    }
    // The open call's mark `jj`, back on top, and on at its group's end.
    assert(rec_open(p, st, 0) == jj);
    lemma_rec_open(p, st, 0);
    let y = st[jj]->Rec_0;
    assert(st[jj] == ChoiceC::Rec(y) && crate::vm::spec::calls_c(p, y));
    assert(frame_enc(c.fr, jj * fw, p, l, st[jj]));
    super::btrecrun::lemma_site_rec(c.fr, jj * fw, p, l, st[jj]);
    assert(accept_ret(p, y.pc) == r) by {
        reveal(super::btsim::acc_rets);
        let s = c.fr[jj * fw];
        assert(l.c0 <= s < l.e0);
        assert(y.pc == l.sitek[s]);
    }
    let x6 = c2.m.x[6];
    assert(x6 == mem.frames + 8 * (jj * fw));
    lemma_fw(l, jj);
    lemma_at(is, q + 20, rp, 0);
    super::btref::lemma_s_addimm(is, c2, mem, 16, 6, fsb_l(l) as u32);
    let d4 = exec_b(is, c2, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod((x6 + fsb_l(l)) as nat, m64() as nat);
    assert(d4.m.x[16] == mem.frames + 8 * ((jj + 1) * fw));
    lemma_at(is, q + 20, rp, 1);
    lemma_s_cmpreg(is, d4, mem, 16, 7);
    let d5 = exec_b(is, d4, mem, 1)->0;
    lemma_at(is, q + 20, rp, 2);
    lemma_s_bc(is, d5, mem, Cond::Hi, bail_pc());
    let d6 = exec_b(is, d5, mem, 1)->0;
    assert(d6.m.pc == q + 23);
    lemma_at(is, q + 20, rp, 3);
    lemma_s_mov616(is, d6, mem);
    let d7 = exec_b(is, d6, mem, 1)->0;
    lemma_at(is, q + 24, mid, 0);
    assert(0 <= to < is.len());
    lemma_s_b(is, d7, mem, to);
    let e = exec_b(is, d7, mem, 1)->0;
    lemma_then(is, c, c2, d4, mem, jt, 1);
    lemma_then(is, c, d4, d5, mem, jt + 1, 1);
    lemma_then(is, c, d5, d6, mem, jt + 2, 1);
    lemma_then(is, c, d6, d7, mem, jt + 3, 1);
    lemma_then(is, c, d7, e, mem, jt + 4, 1);
    let cut = st.subrange(0, jj + 1);
    lemma_stack_prefix(c.fr, p, l, st, jj + 1);
    assert(cut.len() * fw == (jj + 1) * fw);
    super::btscs::lemma_rs_inv_prefix(l, st, v.whole.len() as int, jj + 1);
    // BT-link S2: the cut keeps the open call, so its link.
    if l.rec {
        super::btlink::lemma_link_open(c.blk[super::btsim::blink(l)], c.fr, mem.frames, p, l, st);
    }
    assert(rel_core(e, mem, p, l, v, cut));
    let n2 = moved(cfg, r, cfg.pos);
    lemma_moved_vars(e.blk, l, cfg, r, cfg.pos);
    assert(accept_end(p, v, cfg, st) is None);
    assert(accept_step(p, v, cfg, st) == GroupNext::Go(n2, cut));
    assert(super::btnative::pend(l, r) == 0);
    assert(at_head(e, mem, p, l, v, n2, cut, f1));
    Way { j: jt + 5, e, nx: Nx::Head(n2, cut, f1) }
}

/// `(*ACCEPT)` inside a lookaround that does not backtrack on it, past its
/// scan and site check, at `d3` ([`cend_insns`]): the topmost lookaround's
/// mark, `st[j]`, is the lookaround's; the mark's match start put back,
/// then on at its position where a matched body goes, the stack cut below
/// the mark (`spec::accept_look`).
#[verifier::spinoff_prover]
proof fn lemma_acc_end(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
    d3: Bm,
    j3: nat,
    j: int,
    m: Config,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        at_body(c, mem, p, l, v, cfg, st, f),
        accept_at(p, cfg.pc),
        accept_ok(p, l, cfg.pc),
        f >= 1,
        run_t(p, l, v, mem, cfg, st, f) == match accept_look(p, cfg, st, j) {
            GroupNext::Go(n, s) => run_t(p, l, v, mem, n, s, (f - 1) as nat),
            GroupNext::Back(s) => back_t(p, l, v, mem, s, (f - 1) as nat),
            GroupNext::Stuck => None,
        },
        0 <= j < st.len(),
        st[j] == ChoiceC::Mark(m, MarkKind::Look),
        m.pc == l.dw[cfg.pc],
        0 <= m.pc,
        !(p.insts@[m.pc] matches Inst::LookStart { look, cond_no, .. } && look.negated && cond_no is None),
        exec_b(is, c, mem, j3) == Some(d3),
        j3 >= 1,
        d3.m.pc == c.m.pc + 9,
        at_code(is, c.m.pc + 9, cend_insns(c.m.pc + 9, l, ctgt(p, l, m.pc))),
        regs_ok(d3.m),
        d3.blk == c.blk && d3.fr == c.fr,
        d3.m.x[16] == mem.frames + 8 * (j * fw_l(l)),
        d3.m.x[8] == c.m.x[8],
        rel_core(d3, mem, p, l, v, st.subrange(0, j)),
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        w.nx is Bail || (w.nx matches Nx::Head(n, s, f1) && f1 == f - 1 && accept_look(p, cfg, st, j) == GroupNext::Go(
            n,
            s,
        )),
{
    let k = cfg.pc;
    let q9 = c.m.pc + 9;
    let n = p.insts@.len() as int;
    let fw = fw_l(l);
    let b = j * fw;
    let f1 = (f - 1) as nat;
    let cut = st.subrange(0, j);
    let to = ctgt(p, l, m.pc);
    let ce = cend_insns(q9, l, to);
    lemma_charges(p, l, k);
    assert(w32(c.m.x[8]) <= f1);
    assert(is.len() <= 0x3_FFFF);
    lemma_fw(l, st.len() as int);
    assert(rel_core(c, mem, p, l, v, st));
    assert(frame_enc(c.fr, j * fw, p, l, st[j]));
    assert(snap(st[j]) == m);
    let vi = l.nslots + l.nregs;
    // The mark's match start, the variable after the registers.
    assert(c.fr[b + 4 + vi] == var_word(l, m, vi));
    assert(var_word(l, m, vi) == m.start);
    assert(c.fr[b + 1] == m.pos);
    lemma_at(is, q9, ce, 0);
    lemma_s_frldr(is, d3, mem, 11, (4 + vi) as u32, b);
    let d4 = exec_b(is, d3, mem, 1)->0;
    lemma_at(is, q9, ce, 1);
    lemma_s_str(is, d4, mem, 11, vstart(l) as u32);
    let d5 = exec_b(is, d4, mem, 1)->0;
    lemma_at(is, q9, ce, 2);
    lemma_s_frldr(is, d5, mem, 2, 1, b);
    let d6 = exec_b(is, d5, mem, 1)->0;
    lemma_at(is, q9, ce, 3);
    lemma_s_cmp21(is, d6, mem);
    let d7 = exec_b(is, d6, mem, 1)->0;
    lemma_at(is, q9, ce, 4);
    lemma_s_bc(is, d7, mem, Cond::Hi, bail_pc());
    let d8 = exec_b(is, d7, mem, 1)->0;
    lemma_then(is, c, d3, d4, mem, j3, 1);
    lemma_then(is, c, d4, d5, mem, j3 + 1, 1);
    lemma_then(is, c, d5, d6, mem, j3 + 2, 1);
    lemma_then(is, c, d6, d7, mem, j3 + 3, 1);
    lemma_then(is, c, d7, d8, mem, j3 + 4, 1);
    if d8.m.pc == bail_pc() {
        return Way { j: j3 + 5, e: d8, nx: Nx::Bail };
    }
    // On at the mark's position, the match start put back.
    let target = cond_target(p, m.pc, !mark_neg(p, m, MarkKind::Look));
    // VS-mark-b: an assertion condition puts back its mark's mark, which
    // native code does not carry (no mark-setting verb is native).
    let n2 = if crate::vm::spec::look_c_at(p, m.pc) {
        Config { pc: target, pos: m.pos, start: m.start, mark: m.mark, ..cfg }
    } else {
        Config { pc: target, pos: m.pos, start: m.start, ..cfg }
    };
    let w = vstart(l);
    lemma_var_write(c.blk, l, w, m.start);
    assert(d8.blk == c.blk.update(w, m.start));
    assert(vars_enc(d8.blk, l, n2));
    lemma_core_vars(d3, d8, mem, p, l, v, cut);
    assert(super::btnapla::acc_look_ok(p, l, m.pc));
    match p.insts@[m.pc] {
        Inst::LookStart { look, end, cond_no } => {
            if look.negated {
                // A negative condition: its "no" branch.
                assert(cond_no is Some);
                let tt = cond_no->0 as int;
                assert(target == tt && to == l.heads[tt]);
                assert(goes_to(p.insts@[m.pc], m.pc, tt));
            } else {
                assert(target == end + 1 && to == l.heads[end + 1]);
                assert(goes_to(p.insts@[m.pc], m.pc, end + 1));
            }
            lemma_charges(p, l, m.pc);
            if crate::vm::spec::look_c_at(p, m.pc) {
                assert(accept_look(p, cfg, st, j) == GroupNext::Go(n2, cut));
            } else {
                super::btnapla::lemma_acc_look_pos(p, cfg, st, j, m);
                assert(!look.negated);
                assert(accept_look(p, cfg, st, j) == GroupNext::Go(n2, cut));
            }
        },
        _ => {},
    }
    assert(0 <= target < n);
    lemma_at(is, q9, ce, 5);
    lemma_s_b(is, d8, mem, to);
    let e = exec_b(is, d8, mem, 1)->0;
    lemma_then(is, c, d8, e, mem, j3 + 5, 1);
    assert(rel_core(d8, mem, p, l, v, cut));
    assert(e.m.x == d8.m.x && e.blk == d8.blk && e.fr == d8.fr);
    assert(rel_core(e, mem, p, l, v, cut));
    assert(e.m.pc == l.heads[target]);
    assert(e.m.x[2] == m.pos);
    assert(0 <= m.pos <= v.s.len());
    assert(l.chg[target] > 0);
    assert(super::btnative::pend(l, target) == 0);
    assert(w32(e.m.x[8]) <= f1);
    assert(at_head(e, mem, p, l, v, n2, cut, f1));
    Way { j: j3 + 6, e, nx: Nx::Head(n2, cut, f1) }
}

} // verus!
