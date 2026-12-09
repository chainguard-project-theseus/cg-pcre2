//! JS3' for the backtracking profile, the recursion's templates
//! (BT-recurse, #1515, docs/jit.md section 3.5): a call (`Recurse`) and a
//! called group's end (`GroupEnd`) take steps as `spec::vm_run_cs`'s
//! recursion arms do, and backtracking onto a call's or a return's mark as
//! its `Rec` arm does.
//!
//! - A call's or a return's mark is an ordinary frame
//!   ([`btnative::frame_enc`](super::btnative::frame_enc)'s `Rec` arm),
//!   its site its instruction's. The calls' sites are `c0..e0` and the
//!   returns' `e0..m0` (`btrecurse::recs_ok`), so a frame's site says
//!   whether it is a call's mark, a return's, or neither
//!   ([`lemma_site_rec`]).
//! - A call ([`lemma_call_step`]): its charge, its mark pushed, on into
//!   the group.
//! - A `GroupEnd` ([`lemma_end_step`], BT-link S3): the call link's load
//!   ([`lemma_link_run`]: `btlink::link_ok` says the word is the frame
//!   end of `spec::rec_open`'s call, or 0 with none, so its bounds checks
//!   pass and x16 lands on that frame and x9 on its site). With no open
//!   call, on past the `GroupEnd` ([`lemma_end_off`]). Else the compare
//!   tree (`btcondr::lemma_rctree`) over the sites of the calls into the
//!   group: none of them, a call into another group, on past it
//!   ([`lemma_end_call_other`]), as `spec::ret_step`'s `Some(None)` says;
//!   one, the return ([`lemma_end_ret`]): the return's mark pushed, the
//!   link loaded again over the stack with the mark, the tree to the
//!   call's return ([`lemma_rtree`]) and the return ([`lemma_end_found`]):
//!   the caller's variables but the return list's slots and the match
//!   start restored from the call's frame ([`lemma_rvars`]), the link put
//!   back from the frame's aux word, the return's charge and on past the
//!   call.
//! - Backtracking onto a call's or a return's mark ([`lemma_rec_resume`]):
//!   a charged step, then on backtracking.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btenc::{B_ZERO, V0};
#[cfg(verus_keep_ghost)]
use super::btgroup::lemma_stack_prefix;
#[cfg(verus_keep_ghost)]
use super::btnative::{
    Nx, Way, at_back, at_body, at_head, back_t, frame_enc, fw_l, lemma_body_code, lemma_charges,
    lemma_enc_words, lemma_fw, lemma_moved_vars, lemma_push_fr, lemma_stack_push, lemma_words_enc,
    rel_core, run_t, stack_enc, var_word, vars_fit, way_ok, way_reads,
};
#[cfg(verus_keep_ghost)]
use super::btreccert::tree_to;
#[cfg(verus_keep_ghost)]
use super::btrecurse::{
    call_cost_l, call_insns, calls_into, end_insns, end_r, end_r0, lemma_calls_into,
    lemma_end_code, lemma_restore_len, lemma_ret_len, lemma_ret_vars, lemma_rets_len,
    lemma_tree_len, link_insns, list_at, rec_insns, rec_list, rec_ok, rec_res_insns, recs_ok,
    repush_loop, restore_vars, ret_cost_l, ret_insns, ret_len, ret_vars, rets_insns, rets_len,
    scan_round, tree_insns,
};
#[cfg(verus_keep_ghost)]
use super::btref::lemma_s_addimm;
#[cfg(verus_keep_ghost)]
use super::btrep::lemma_s_cbx;
#[cfg(verus_keep_ghost)]
use super::btrun::{
    lemma_at, lemma_charge, lemma_push, lemma_s, lemma_s_b, lemma_s_bc, lemma_s_cmp9,
    lemma_s_cmpreg, lemma_s_frldr, lemma_s_ldr, lemma_s_str, lemma_then, place, regs_ok, vars_enc,
};
#[cfg(verus_keep_ghost)]
use super::btsim::{
    BMem, Bm, BtLay, b_to, bail_pc, blink, body_insns, bt_code, charges_ok, chg_insns, exec_b,
    fsb_l, inst_ok, nsites, nv, push_insns, push_len, resume_insns, straight,
};
#[cfg(verus_keep_ghost)]
use super::btutf::{reads_ascii, reads_back};
#[cfg(verus_keep_ghost)]
use super::btutf_rec::{lemma_reads_rec, lemma_reads_rec_back};
#[cfg(verus_keep_ghost)]
use super::check::{Cond, Insn, Mach, m64, w32};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
#[cfg(verus_keep_ghost)]
use crate::vm::prog::{Inst, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    AttemptView, ChoiceC, Config, call_cost, calls_c, in_list, lemma_back_cs_unfold,
    lemma_rec_open, moved, rec_open, ret_config, ret_cost, ret_slots, ret_step, returns_list, snap,
    vm_back_cs, vm_run_cs,
};

verus! {

// ---- Steps ----

/// `mov x6, x16`.
proof fn lemma_s_mov616(is: Seq<Insn>, c: Bm, mem: BMem)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == (Insn::Mov { d: 6, s: 16 }),
    ensures
        exec_b(is, c, mem, 1) == Some(Bm { m: Mach { x: c.m.x.update(6, c.m.x[16]), pc: c.m.pc + 1, ..c.m }, ..c }),
{
    lemma_s(is, c, mem, Insn::Mov { d: 6, s: 16 });
    reveal(super::check::step_bt);
}

/// `sub xD, xN, #imm`, wrapping.
pub(crate) proof fn lemma_s_subw(is: Seq<Insn>, c: Bm, mem: BMem, d: u32, n: u32, imm: u32)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == (Insn::SubImm { d, n, imm }),
    ensures
        exec_b(is, c, mem, 1) == Some(
            Bm { m: Mach { x: c.m.x.update(d as int, (c.m.x[n as int] - imm) % m64()), pc: c.m.pc + 1, ..c.m }, ..c },
        ),
{
    lemma_s(is, c, mem, Insn::SubImm { d, n, imm });
    reveal(super::check::step_bt);
}

// ---- The sites ----

/// A frame's site says whether it is a call's mark (`c0..e0`), a
/// return's (`e0..m0`) or neither.
pub(crate) proof fn lemma_site_rec(fr: Seq<int>, b: int, p: Program<u8>, l: BtLay, ch: ChoiceC)
    requires
        frame_enc(fr, b, p, l, ch),
        recs_ok(p, l),
        forall|s: int| 0 <= s < nsites(l) ==> 0 <= #[trigger] l.sitek[s] < p.insts@.len(),
    ensures
        0 <= fr[b] < nsites(l),
        0 <= l.c0 <= l.e0 <= l.m0,
        (l.c0 <= fr[b] < l.e0) == (ch matches ChoiceC::Rec(y) && calls_c(p, y)),
        (l.e0 <= fr[b] < l.m0) == (ch matches ChoiceC::Rec(y) && !calls_c(p, y)),
        ch matches ChoiceC::Rec(y) ==> y.pc == l.sitek[fr[b]] && 0 <= y.pc < p.insts@.len(),
{
    reveal(super::btrecurse::recs_at);
    // BT-scs: a scan_substring's mark (`btscs::scs_mark`) needs the flags.
    reveal(super::btscs::scs_mark);
    let s = fr[b];
    assert(0 <= s < nsites(l));
    let k = l.sitek[s];
    assert((l.c0 <= s < l.e0) == (p.insts@[k] is Recurse));
    assert((l.e0 <= s < l.m0) == (p.insts@[k] is GroupEnd));
    match ch {
        ChoiceC::Mark(y, kind) => {
            // BT-napl: a closed frame's site is the closed one, below `c0`.
            if super::btnapl::closed_fr(l, ch) {
                assert(s == l.c0 - 1);
            } else if super::btscs::rs_fr(l, ch) {
                // BT-scs: a restore frame's site is the restore one, below `c0`.
                assert(s == l.c0 - 2);
            } else if kind is Look {
                assert(crate::vm::spec::look_gc_at(p, y.pc) || super::btnapl::napl_at(p, l, y.pc)
                    || super::btscs::scs_mark(p, l, y.pc));
            }
        },
        ChoiceC::Verb(y) => {
            // A verb's frame, a mark-setting one's too (BT-mark part 3),
            // or a `(*SKIP:NAME)`'s (BT-skipname).
            crate::vm::spec::lemma_verb_kind_m(p, y.pc);
            assert(crate::vm::spec::verb_kind_m(p, y.pc) is Some || crate::vm::spec::skip_named(p, y.pc) is Some);
        },
        _ => {},
    }
}

// ---- The scan ----

/// The scan's round at `d` ([`scan_round`]) from `i` frames of the stack
/// `st` at the level `lv`: at `none` with no frame left, `spec::rec_open`
/// of the frames there finding none; else at `d + 17` popped down to the
/// call's frame `j` (the third result) that `rec_open` finds. x14 is
/// minus one more than the frames popped.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rscan(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    st: Seq<ChoiceC>,
    d: int,
    none: int,
    i: int,
    lv: int,
) -> (r: (nat, Bm, int))
    requires
        at_code(is, d, scan_round(d, l, none)),
        c.m.pc == d,
        place(d),
        place(d + 17),
        place(none),
        regs_ok(c.m),
        stack_enc(c.fr, p, l, st),
        forall|w: int| 0 <= w < c.fr.len() ==> 0 <= #[trigger] c.fr[w] < m64(),
        recs_ok(p, l),
        forall|s: int| 0 <= s < nsites(l) ==> 0 <= #[trigger] l.sitek[s] < p.insts@.len(),
        1 <= l.m0 <= 255,
        nsites(l) <= 1023,
        1 <= nv(l) <= super::btenc::MAX_VARS,
        0 <= i <= st.len(),
        0 <= lv <= st.len() - i,
        mem.frames + 8 * (st.len() * fw_l(l)) < m64(),
        c.m.x[6] == mem.frames + 8 * (i * fw_l(l)),
        c.m.x[4] == mem.frames,
        0x10000 <= mem.frames,
        c.m.x[15] == lv,
        c.m.x[14] == m64() - 1 - (st.len() - i),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.blk == c.blk && r.1.fr == c.fr,
        regs_ok(r.1.m),
        forall|x: int|
            0 <= x < 32 && x != 6 && x != 9 && x != 14 && x != 15 && x != 16 ==> #[trigger] r.1.m.x[x] == c.m.x[x],
        0 <= r.2 <= i,
        r.1.m.x[6] == mem.frames + 8 * (r.2 * fw_l(l)),
        r.1.m.x[14] == m64() - 1 - (st.len() - r.2),
        (r.1.m.pc == none && r.2 == 0 && rec_open(p, st.subrange(0, i), lv as nat) == -1) || (r.1.m.pc == d + 17 && r.2
            < i && r.1.m.x[16] == r.1.m.x[6] && r.1.m.x[9] == c.fr[r.2 * fw_l(l)] && rec_open(
            p,
            st.subrange(0, i),
            lv as nat,
        ) == r.2),
    decreases i,
{
    let ts = scan_round(d, l, none);
    let fw = fw_l(l);
    let fs = fsb_l(l);
    let n = st.len() as int;
    lemma_fw(l, i);
    lemma_fw(l, n);
    assert(n <= n * fw) by (nonlinear_arith)
        requires
            n >= 0,
            fw >= 1,
    ;
    let sub = st.subrange(0, i);
    let x6 = c.m.x[6];
    lemma_at(is, d, ts, 0);
    lemma_s_subw(is, c, mem, 16, 6, fs as u32);
    let c1 = exec_b(is, c, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod((x6 - fs) as nat, m64() as nat);
    lemma_at(is, d, ts, 1);
    lemma_s_cmpreg(is, c1, mem, 16, 4);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_at(is, d, ts, 2);
    lemma_s_bc(is, c2, mem, Cond::Lo, none);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_then(is, c, c2, c3, mem, 2, 1);
    if i == 0 {
        assert(c3.m.pc == none);
        assert(sub.len() == 0);
        return (3, c3, 0);
    }
    let b = (i - 1) * fw;
    assert(x6 - fs == mem.frames + 8 * b);
    assert(c3.m.pc == d + 3);
    assert(frame_enc(c.fr, (i - 1) * fw, p, l, st[i - 1]));
    lemma_site_rec(c.fr, b, p, l, st[i - 1]);
    lemma_at(is, d, ts, 3);
    lemma_s_mov616(is, c3, mem);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_at(is, d, ts, 4);
    lemma_s_subw(is, c4, mem, 14, 14, 1);
    let c5 = exec_b(is, c4, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod((c.m.x[14] - 1) as nat, m64() as nat);
    lemma_at(is, d, ts, 5);
    lemma_s_frldr(is, c5, mem, 9, 0, b);
    let c6 = exec_b(is, c5, mem, 1)->0;
    let s = c.fr[b];
    lemma_at(is, d, ts, 6);
    lemma_s_cmp9(is, c6, mem, l.c0 as u32);
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_at(is, d, ts, 7);
    lemma_s_bc(is, c7, mem, Cond::Lo, d);
    let c8 = exec_b(is, c7, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    lemma_then(is, c, c4, c5, mem, 4, 1);
    lemma_then(is, c, c5, c6, mem, 5, 1);
    lemma_then(is, c, c6, c7, mem, 6, 1);
    lemma_then(is, c, c7, c8, mem, 7, 1);
    let rest = st.subrange(0, i - 1);
    assert(sub.drop_last() =~= rest);
    assert(sub.last() == st[i - 1]);
    lemma_rec_open(p, sub, lv as nat);
    if s < l.c0 {
        // Neither a call's mark nor a return's: on at the same level.
        assert(c8.m.pc == d);
        assert(!(st[i - 1] is Rec));
        let r = lemma_rscan(is, c8, mem, p, l, st, d, none, i - 1, lv);
        lemma_then(is, c, c8, r.1, mem, 8, r.0);
        return (8 + r.0, r.1, r.2);
    }
    assert(c8.m.pc == d + 8);
    lemma_at(is, d, ts, 8);
    lemma_s_cmp9(is, c8, mem, l.e0 as u32);
    let c9 = exec_b(is, c8, mem, 1)->0;
    lemma_at(is, d, ts, 9);
    lemma_s_bc(is, c9, mem, Cond::Lo, d + 14);
    let c10 = exec_b(is, c9, mem, 1)->0;
    lemma_then(is, c, c8, c9, mem, 8, 1);
    lemma_then(is, c, c9, c10, mem, 9, 1);
    if s < l.e0 {
        // A call's mark: found with no level left, else one level down.
        assert(c10.m.pc == d + 14);
        lemma_at(is, d, ts, 14);
        lemma_s_cbx(is, c10, mem, 15, false, d + 17);
        let c11 = exec_b(is, c10, mem, 1)->0;
        lemma_then(is, c, c10, c11, mem, 10, 1);
        if lv == 0 {
            assert(c11.m.pc == d + 17);
            return (11, c11, i - 1);
        }
        lemma_at(is, d, ts, 15);
        lemma_s_subw(is, c11, mem, 15, 15, 1);
        let c12 = exec_b(is, c11, mem, 1)->0;
        vstd::arithmetic::div_mod::lemma_small_mod((lv - 1) as nat, m64() as nat);
        lemma_at(is, d, ts, 16);
        lemma_s_b(is, c12, mem, d);
        let c13 = exec_b(is, c12, mem, 1)->0;
        lemma_then(is, c, c11, c12, mem, 11, 1);
        lemma_then(is, c, c12, c13, mem, 12, 1);
        let r = lemma_rscan(is, c13, mem, p, l, st, d, none, i - 1, lv - 1);
        lemma_then(is, c, c13, r.1, mem, 13, r.0);
        return (13 + r.0, r.1, r.2);
    }
    assert(c10.m.pc == d + 10);
    lemma_at(is, d, ts, 10);
    lemma_s_cmp9(is, c10, mem, (l.m0 - 1) as u32);
    let c11 = exec_b(is, c10, mem, 1)->0;
    lemma_at(is, d, ts, 11);
    lemma_s_bc(is, c11, mem, Cond::Hi, d);
    let c12 = exec_b(is, c11, mem, 1)->0;
    lemma_then(is, c, c10, c11, mem, 10, 1);
    lemma_then(is, c, c11, c12, mem, 11, 1);
    if s > l.m0 - 1 {
        // A group's mark: on at the same level.
        assert(c12.m.pc == d);
        assert(!(st[i - 1] is Rec));
        let r = lemma_rscan(is, c12, mem, p, l, st, d, none, i - 1, lv);
        lemma_then(is, c, c12, r.1, mem, 12, r.0);
        return (12 + r.0, r.1, r.2);
    }
    // A return's mark: one level up.
    assert(c12.m.pc == d + 12);
    lemma_at(is, d, ts, 12);
    lemma_s_addimm(is, c12, mem, 15, 15, 1);
    let c13 = exec_b(is, c12, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod((lv + 1) as nat, m64() as nat);
    lemma_at(is, d, ts, 13);
    lemma_s_b(is, c13, mem, d);
    let c14 = exec_b(is, c13, mem, 1)->0;
    lemma_then(is, c, c12, c13, mem, 12, 1);
    lemma_then(is, c, c13, c14, mem, 13, 1);
    let r = lemma_rscan(is, c14, mem, p, l, st, d, none, i - 1, lv + 1);
    lemma_then(is, c, c14, r.1, mem, 14, r.0);
    (14 + r.0, r.1, r.2)
}

// ---- The compare tree and the returns ----

/// [`rets_len`] falls from `i` to `t`.
pub(crate) proof fn lemma_rets_mono(p: Program<u8>, l: BtLay, cs: Seq<int>, i: int, t: int)
    requires
        0 <= i <= t <= cs.len(),
    ensures
        0 <= rets_len(p, l, cs, t) <= rets_len(p, l, cs, i),
    decreases t - i,
{
    if i < t {
        lemma_rets_mono(p, l, cs, i + 1, t);
    } else {
        lemma_rets_pos(p, l, cs, t);
    }
}

/// [`rets_len`] is not negative.
proof fn lemma_rets_pos(p: Program<u8>, l: BtLay, cs: Seq<int>, i: int)
    requires
        0 <= i <= cs.len(),
    ensures
        rets_len(p, l, cs, i) >= 0,
    decreases cs.len() - i,
{
    if i < cs.len() {
        lemma_rets_pos(p, l, cs, i + 1);
    }
}

/// The compare tree at `at` over `cs[i..]` ([`tree_insns`]), the site in
/// x9: at the return of the first call `t` whose site it is
/// ([`tree_to`]), or past the tree with none (`t` is `cs.len()`).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rtree(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    cs: Seq<int>,
    i: int,
    at: int,
    rj: int,
) -> (r: (nat, Bm, int))
    requires
        at_code(is, at, tree_insns(p, l, cs, i, at, rj)),
        c.m.pc == at,
        0 <= i <= cs.len(),
        place(at),
        place(at + 2 * (cs.len() - i)),
        place(rj),
        place(rj + rets_len(p, l, cs, i)),
        regs_ok(c.m),
        c.m.x[9] < 0x400,
        forall|t: int| 0 <= t < cs.len() ==> 0 <= #[trigger] l.site[cs[t]] < 0x400,
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.blk == c.blk && r.1.fr == c.fr && r.1.m.x == c.m.x,
        regs_ok(r.1.m),
        i <= r.2 <= cs.len(),
        forall|t: int| i <= t < r.2 ==> #[trigger] l.site[cs[t]] != c.m.x[9],
        r.2 == cs.len() ==> r.1.m.pc == at + 2 * (cs.len() - i),
        r.2 < cs.len() ==> l.site[cs[r.2]] == c.m.x[9] && r.1.m.pc == tree_to(p, l, cs, i, r.2, rj),
    decreases cs.len() - i,
{
    if i == cs.len() {
        assert(exec_b(is, c, mem, 0) == Some(c));
        return (0, c, i);
    }
    let ts = tree_insns(p, l, cs, i, at, rj);
    let rl = ret_len(p, l, cs[i]);
    lemma_rets_mono(p, l, cs, i, i + 1);
    lemma_tree_len(p, l, cs, i + 1, at + 2, rj + rl);
    lemma_at(is, at, ts, 0);
    lemma_s_cmp9(is, c, mem, l.site[cs[i]] as u32);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_at(is, at, ts, 1);
    lemma_s_bc(is, c1, mem, Cond::Eq, rj);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    if l.site[cs[i]] == c.m.x[9] {
        assert(c2.m.pc == rj);
        return (2, c2, i);
    }
    let tl = tree_insns(p, l, cs, i + 1, at + 2, rj + rl);
    assert(ts == seq![Insn::CmpImm { n: 9, imm: l.site[cs[i]] as u32 }, super::btsim::bc(at + 1, Cond::Eq, rj)] + tl);
    lemma_at_code_split(
        is,
        at,
        seq![Insn::CmpImm { n: 9, imm: l.site[cs[i]] as u32 }, super::btsim::bc(at + 1, Cond::Eq, rj)],
        tl,
    );
    let r = lemma_rtree(is, c2, mem, p, l, cs, i + 1, at + 2, rj + rl);
    lemma_then(is, c, c2, r.1, mem, 2, r.0);
    (2 + r.0, r.1, r.2)
}

/// The return of `cs[t]` in the returns from `cs[i..]` at `at`
/// ([`rets_insns`]) is at [`tree_to`].
pub(crate) proof fn lemma_rets_at(is: Seq<Insn>, p: Program<u8>, l: BtLay, cs: Seq<int>, i: int, t: int, at: int)
    requires
        at_code(is, at, rets_insns(p, l, cs, i, at)),
        0 <= i <= t < cs.len(),
    ensures
        at_code(is, tree_to(p, l, cs, i, t, at), ret_insns(p, l, cs[t], tree_to(p, l, cs, i, t, at))),
    decreases t - i,
{
    let a = ret_insns(p, l, cs[i], at);
    let rl = ret_len(p, l, cs[i]);
    let b = rets_insns(p, l, cs, i + 1, at + rl);
    lemma_ret_len(p, l, cs[i], at);
    assert(rets_insns(p, l, cs, i, at) == a + b);
    lemma_at_code_split(is, at, a, b);
    if i < t {
        lemma_rets_at(is, p, l, cs, i + 1, t, at + rl);
        assert(tree_to(p, l, cs, i + 1, t, at + rl) == tree_to(p, l, cs, i, t, at));
    }
}

/// A call into `group` is in [`calls_into`] from `k`, at or past `k`.
pub(crate) proof fn lemma_calls_has(p: Program<u8>, group: u32, k: int, j: int)
    requires
        0 <= k <= j < p.insts@.len(),
        p.insts@[j] matches Inst::Recurse { group: g, .. } && g == group,
    ensures
        exists|t: int| 0 <= t < calls_into(p, group, k).len() && #[trigger] calls_into(p, group, k)[t] == j,
    decreases j - k,
{
    let c = calls_into(p, group, k);
    let rest = calls_into(p, group, k + 1);
    if k == j {
        assert(c[0] == j);
    } else {
        lemma_calls_has(p, group, k + 1, j);
        let t = choose|t: int| 0 <= t < rest.len() && #[trigger] rest[t] == j;
        if p.insts@[k] matches Inst::Recurse { group: g, .. } && g == group {
            assert(c[t + 1] == rest[t]);
        } else {
            assert(c =~= rest);
            assert(c[t] == rest[t]);
        }
    }
}

// ---- The restore and the repush ----

/// Whether `j` is among `vs[i..]`.
pub(crate) open spec fn in_vs(vs: Seq<int>, i: int, j: int) -> bool {
    exists|t: int| i <= t < vs.len() && #[trigger] vs[t] == j
}

/// The restore of `vs[i..]` at `q` ([`restore_vars`]) from the frame at
/// word `b`, x16 at it: each such variable's word from the frame.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rvars(is: Seq<Insn>, c: Bm, mem: BMem, l: BtLay, vs: Seq<int>, i: int, q: int, b: int) -> (r: (
    nat,
    Bm,
))
    requires
        at_code(is, q, restore_vars(vs, i)),
        c.m.pc == q,
        0 <= i <= vs.len(),
        regs_ok(c.m),
        0 <= b,
        c.m.x[16] == mem.frames + 8 * b,
        b + 4 + nv(l) <= c.fr.len(),
        forall|t: int| 0 <= t < vs.len() ==> 0 <= #[trigger] vs[t] < nv(l),
        V0 + nv(l) <= c.blk.len(),
        nv(l) <= super::btenc::MAX_VARS,
        forall|w: int| 0 <= w < c.fr.len() ==> 0 <= #[trigger] c.fr[w] < m64(),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.m.pc == q + 2 * (vs.len() - i),
        r.1.fr == c.fr,
        regs_ok(r.1.m),
        forall|x: int| 0 <= x < 32 && x != 11 ==> #[trigger] r.1.m.x[x] == c.m.x[x],
        r.1.blk.len() == c.blk.len(),
        forall|w: int|
            0 <= w < c.blk.len() && !(V0 <= w < V0 + nv(l)) ==> #[trigger] r.1.blk[w] == c.blk[w],
        forall|j: int|
            0 <= j < nv(l) ==> #[trigger] r.1.blk[V0 + j] == if in_vs(vs, i, j) {
                c.fr[b + 4 + j]
            } else {
                c.blk[V0 + j]
            },
    decreases vs.len() - i,
{
    if i == vs.len() {
        assert(exec_b(is, c, mem, 0) == Some(c));
        assert forall|j: int| 0 <= j < nv(l) implies !in_vs(vs, i, j) by {}
        return (0, c);
    }
    let ts = restore_vars(vs, i);
    let v = vs[i];
    lemma_restore_len(vs, i + 1);
    let hd = seq![Insn::FrLdr { t: 11, k: (4 + v) as u32 }, Insn::StrBlk { t: 11, k: (V0 + v) as u32 }];
    let tl = restore_vars(vs, i + 1);
    assert(ts == hd + tl);
    lemma_at_code_split(is, q, hd, tl);
    lemma_at(is, q, hd, 0);
    lemma_s_frldr(is, c, mem, 11, (4 + v) as u32, b);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_at(is, q, hd, 1);
    lemma_s_str(is, c1, mem, 11, (V0 + v) as u32);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    let r = lemma_rvars(is, c2, mem, l, vs, i + 1, q + 2, b);
    lemma_then(is, c, c2, r.1, mem, 2, r.0);
    assert forall|j: int| 0 <= j < nv(l) implies #[trigger] r.1.blk[V0 + j] == if in_vs(vs, i, j) {
        c.fr[b + 4 + j]
    } else {
        c.blk[V0 + j]
    } by {
        if in_vs(vs, i + 1, j) {
            let t = choose|t: int| i + 1 <= t < vs.len() && #[trigger] vs[t] == j;
            assert(in_vs(vs, i, j));
        } else if j == v {
            assert(in_vs(vs, i, j));
        } else {
            if in_vs(vs, i, j) {
                let t = choose|t: int| i <= t < vs.len() && #[trigger] vs[t] == j;
                assert(t != i);
                assert(in_vs(vs, i + 1, j));
            }
        }
    }
    (2 + r.0, r.1)
}

/// The repush loop at `q` ([`repush_loop`]) with `rd` rounds left (x15 is
/// x14 plus `rd`, wrapping): to `done` with the top `rd` frames on, `rd`
/// calls charged, or the bail exit.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_repush(is: Seq<Insn>, c: Bm, mem: BMem, l: BtLay, q: int, done: int, rd: int) -> (r: (nat, Bm))
    requires
        at_code(is, q, repush_loop(q, l, done)),
        c.m.pc == q,
        place(q),
        place(q + 10),
        place(done),
        regs_ok(c.m),
        1 <= c.m.x[14],
        0 <= rd,
        c.m.x[14] + rd <= m64(),
        c.m.x[15] == (c.m.x[14] + rd) % m64(),
        c.m.x[6] + rd * fsb_l(l) < m64(),
        0 < fsb_l(l) < 0x1000,
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.blk == c.blk && r.1.fr == c.fr,
        regs_ok(r.1.m),
        forall|x: int| 0 <= x < 32 && x != 6 && x != 8 && x != 15 && x != 16 ==> #[trigger] r.1.m.x[x] == c.m.x[x],
        r.1.m.pc == bail_pc() || ({
            &&& r.1.m.pc == done
            &&& r.1.m.x[6] == c.m.x[6] + rd * fsb_l(l)
            &&& r.1.m.x[6] <= c.m.x[7] || rd == 0
            &&& w32(c.m.x[8]) >= rd
            &&& r.1.m.x[8] == w32(c.m.x[8]) - rd || rd == 0 && r.1.m.x[8] == c.m.x[8]
        }),
        // BT-scs: nothing loaded from the subject.
        super::btscs::ld_free(is, c, mem, r.0),
    decreases rd,
{
    let ts = repush_loop(q, l, done);
    let fs = fsb_l(l);
    let x14 = c.m.x[14];
    lemma_at(is, q, ts, 0);
    lemma_s_cmpreg(is, c, mem, 15, 14);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_at(is, q, ts, 1);
    lemma_s_bc(is, c1, mem, Cond::Eq, done);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    super::btscs::lemma_ld_one(is, c, mem);
    super::btscs::lemma_ld_more(is, c, mem, 1, c1);
    if rd == 0 {
        vstd::arithmetic::div_mod::lemma_small_mod(x14 as nat, m64() as nat);
        assert(c2.m.pc == done);
        return (2, c2);
    }
    if x14 + rd < m64() {
        vstd::arithmetic::div_mod::lemma_small_mod((x14 + rd) as nat, m64() as nat);
    } else {
        assert(x14 + rd == m64());
        vstd::arithmetic::div_mod::lemma_mod_self_0(m64());
    }
    assert(c.m.x[15] != x14);
    assert(c2.m.pc == q + 2);
    assert(rd * fs == (rd - 1) * fs + fs) by (nonlinear_arith);
    assert((rd - 1) * fs >= 0) by (nonlinear_arith)
        requires
            rd >= 1,
            fs > 0,
    ;
    let ch = chg_insns(q + 2, 1);
    assert(ch =~= ts.subrange(2, 4));
    assert(at_code(is, q + 2, ch)) by {
        assert forall|j: int| 0 <= j < ch.len() implies #[trigger] is[q + 2 + j] == ch[j] by {
            lemma_at(is, q, ts, 2 + j);
        }
    }
    let (j3, c3) = lemma_charge(is, c2, mem, q + 2, 1);
    lemma_then(is, c, c2, c3, mem, 2, j3);
    super::btscs::lemma_ld_then(is, c, c2, mem, 2, j3);
    if c3.m.pc == bail_pc() {
        return (2 + j3, c3);
    }
    lemma_at(is, q, ts, 4);
    lemma_s_addimm(is, c3, mem, 16, 6, fs as u32);
    let c4 = exec_b(is, c3, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod((c.m.x[6] + fs) as nat, m64() as nat);
    lemma_at(is, q, ts, 5);
    lemma_s_cmpreg(is, c4, mem, 16, 7);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_at(is, q, ts, 6);
    lemma_s_bc(is, c5, mem, Cond::Hi, bail_pc());
    let c6 = exec_b(is, c5, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 2 + j3, 1);
    lemma_then(is, c, c4, c5, mem, 3 + j3, 1);
    lemma_then(is, c, c5, c6, mem, 4 + j3, 1);
    super::btscs::lemma_ld_more(is, c, mem, 2 + j3, c3);
    super::btscs::lemma_ld_more(is, c, mem, 3 + j3, c4);
    super::btscs::lemma_ld_more(is, c, mem, 4 + j3, c5);
    if c.m.x[6] + fs > c.m.x[7] {
        assert(c6.m.pc == bail_pc());
        return (5 + j3, c6);
    }
    lemma_at(is, q, ts, 7);
    lemma_s_mov616(is, c6, mem);
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_at(is, q, ts, 8);
    lemma_s_subw(is, c7, mem, 15, 15, 1);
    let c8 = exec_b(is, c7, mem, 1)->0;
    lemma_at(is, q, ts, 9);
    lemma_s_b(is, c8, mem, q);
    let c9 = exec_b(is, c8, mem, 1)->0;
    lemma_then(is, c, c6, c7, mem, 5 + j3, 1);
    lemma_then(is, c, c7, c8, mem, 6 + j3, 1);
    lemma_then(is, c, c8, c9, mem, 7 + j3, 1);
    // x15 one round fewer.
    if x14 + rd < m64() {
        vstd::arithmetic::div_mod::lemma_small_mod((x14 + rd - 1) as nat, m64() as nat);
    } else {
        vstd::arithmetic::div_mod::lemma_small_mod((m64() - 1) as nat, m64() as nat);
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(-1, m64());
        assert(c.m.x[15] == 0);
    }
    assert(c9.m.x[15] == (x14 + (rd - 1)) % m64());
    vstd::arithmetic::div_mod::lemma_small_mod(c3.m.x[8] as nat, 0x1_0000_0000nat);
    let r = lemma_repush(is, c9, mem, l, q, done, rd - 1);
    lemma_then(is, c, c9, r.1, mem, 8 + j3, r.0);
    super::btscs::lemma_ld_more(is, c, mem, 5 + j3, c6);
    super::btscs::lemma_ld_more(is, c, mem, 6 + j3, c7);
    super::btscs::lemma_ld_more(is, c, mem, 7 + j3, c8);
    super::btscs::lemma_ld_then(is, c, c9, mem, 8 + j3, r.0);
    (8 + j3 + r.0, r.1)
}

/// The variables a return restores ([`ret_vars`] from `j0`): those at or
/// past `j0`, below the slots and registers, that are no slot of the
/// return list's groups.
pub(crate) proof fn lemma_ret_vars_in(l: BtLay, list: Seq<u32>, j0: int, j: int)
    requires
        0 <= j0,
    ensures
        in_vs(ret_vars(l, list, j0), 0, j) == (j0 <= j < l.nslots + l.nregs && (j >= l.nslots || !in_list(list, j / 2))),
    decreases l.nslots + l.nregs - j0,
{
    let vs = ret_vars(l, list, j0);
    if j0 >= l.nslots + l.nregs {
        assert(vs.len() == 0);
    } else {
        lemma_ret_vars_in(l, list, j0 + 1, j);
        let rest = ret_vars(l, list, j0 + 1);
        let hd = if j0 >= l.nslots || !in_list(list, j0 / 2) {
            seq![j0]
        } else {
            Seq::<int>::empty()
        };
        assert(vs == hd + rest);
        if in_vs(vs, 0, j) {
            let t = choose|t: int| 0 <= t < vs.len() && #[trigger] vs[t] == j;
            if t >= hd.len() {
                assert(rest[t - hd.len()] == j);
                assert(in_vs(rest, 0, j));
            }
        }
        if j0 <= j < l.nslots + l.nregs && (j >= l.nslots || !in_list(list, j / 2)) {
            if j == j0 {
                assert(vs[0] == j);
            } else {
                assert(in_vs(rest, 0, j));
                let t = choose|t: int| 0 <= t < rest.len() && #[trigger] rest[t] == j;
                assert(vs[t + hd.len()] == j);
            }
        }
    }
}

// ---- The relation kept ----

/// [`rel_core`] of a state whose registers changed but x1, x4 and x7, its
/// count no higher, its frame top over the stack `sb` the region holds.
pub(crate) proof fn lemma_core_regs(
    a: Bm,
    b: Bm,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    sa: Seq<ChoiceC>,
    sb: Seq<ChoiceC>,
)
    requires
        super::btnative::rel_nl(a, mem, p, l, v, sa),
        b.blk == a.blk,
        b.fr == a.fr,
        regs_ok(b.m),
        b.m.x[1] == a.m.x[1],
        b.m.x[4] == a.m.x[4],
        b.m.x[7] == a.m.x[7],
        w32(b.m.x[8]) <= w32(a.m.x[8]),
        stack_enc(b.fr, p, l, sb),
        b.m.x[6] == mem.frames + 8 * (sb.len() * fw_l(l)),
        b.m.x[6] <= b.m.x[7],
        super::btscs::rs_inv(l, sb, v.whole.len() as int),
    ensures
        super::btnative::rel_nl(b, mem, p, l, v, sb),
        // BT-link S2: with the link of the stack `sb`.
        (l.rec ==> super::btlink::link_ok(a.blk[blink(l)], a.fr, mem.frames, p, l, sb)) ==> rel_core(b, mem, p, l, v, sb),
{
}

/// The head after a call or a called group's end: the next instruction's
/// head charges (neither is `straight`).
proof fn lemma_next_charged(p: Program<u8>, l: BtLay, k: int)
    requires
        charges_ok(p, l),
        0 <= k,
        k + 1 < p.insts@.len(),
        !straight(p.insts@[k]),
    ensures
        l.chg[k + 1] > 0,
{
    reveal(super::btsim::charges_ok);
    assert(0 <= l.chg[k + 1]);
}

// ---- The VM's steps ----

/// `vm_run_cs`'s step at a call.
pub(crate) proof fn lemma_vm_call(
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    mem: BMem,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
)
    requires
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is Recurse,
        f > 0,
    ensures
        p.insts@[cfg.pc] matches Inst::Recurse { group, target, .. } ==> run_t(p, l, v, mem, cfg, st, f) == if f
            >= call_cost(cfg, group) {
            run_t(
                p,
                l,
                v,
                mem,
                moved(cfg, target as int, cfg.pos),
                st.push(ChoiceC::Rec(cfg)),
                (f - call_cost(cfg, group)) as nat,
            )
        } else {
            None
        },
{
    reveal_with_fuel(crate::vm::spec_csm::vm_run_csm, 1);
}

/// `vm_run_cs`'s step at a called group's end.
pub(crate) proof fn lemma_vm_end(
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    mem: BMem,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
)
    requires
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is GroupEnd,
        f > 0,
    ensures
        p.insts@[cfg.pc] matches Inst::GroupEnd { group } ==> run_t(p, l, v, mem, cfg, st, f) == match ret_step(
            p,
            st,
            group,
        ) {
            Some(Some((x, list))) => if f >= ret_cost(cfg, list) {
                run_t(p, l, v, mem, ret_config(x, cfg, list), st.push(ChoiceC::Rec(cfg)), (f - ret_cost(cfg, list)) as nat)
            } else {
                None
            },
            Some(None) => run_t(p, l, v, mem, moved(cfg, cfg.pc + 1, cfg.pos), st, (f - 1) as nat),
            None => None,
        },
{
    reveal_with_fuel(crate::vm::spec_csm::vm_run_csm, 1);
}

/// [`lemma_vm_end`] where no open call is into the group: on past the
/// `GroupEnd`. Only that arm, so that [`lemma_end_call_other`] does not
/// weigh the others (BT-mark part 3 headroom).
proof fn lemma_vm_end_none(p: Program<u8>, l: BtLay, v: AttemptView<u8>, mem: BMem, cfg: Config, st: Seq<ChoiceC>, f: nat)
    requires
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is GroupEnd,
        f > 0,
        ret_step(p, st, p.insts@[cfg.pc]->GroupEnd_group) == Some(Option::<(Config, Seq<u32>)>::None),
    ensures
        run_t(p, l, v, mem, cfg, st, f) == run_t(p, l, v, mem, moved(cfg, cfg.pc + 1, cfg.pos), st, (f - 1) as nat),
{
    lemma_vm_end(p, l, v, mem, cfg, st, f);
}

// ---- A mark's push ----

/// A call or a called group's end at `cfg.pc` pushes its mark at `q`
/// (`push_insns`): the frame for `Rec(cfg)` at the top, or the bail exit.
proof fn lemma_push_rec(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    q: int,
) -> (r: (nat, Bm))
    requires
        bt_code(is, p, l),
        rel_core(c, mem, p, l, v, st),
        c.m.pc == q,
        at_code(is, q, push_insns(q, l.site[cfg.pc], l)),
        place(q),
        place(q + push_len(l)),
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is Recurse || p.insts@[cfg.pc] is GroupEnd,
        0 <= l.site[cfg.pc] < nsites(l),
        c.m.x[2] == cfg.pos,
        0 <= cfg.pos,
        vars_enc(c.blk, l, cfg),
        // BT-link S2: the link loaded, for the frame's word 2.
        l.rec,
        c.m.x[14] == c.blk[blink(l)],
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        regs_ok(r.1.m),
        r.1.blk == c.blk,
        r.1.m.pc == bail_pc() || ({
            &&& r.1.m.pc == q + push_len(l)
            &&& super::btnative::rel_nl(r.1, mem, p, l, v, st.push(ChoiceC::Rec(cfg)))
            // BT-link S2: the frames hold the links of both stacks; the
            // link's word is the caller's to store.
            &&& r.1.m.x[16] == r.1.m.x[6]
            &&& super::btlink::link_ok(
                super::btlink::lnk(mem.frames, l, rec_open(p, st.push(ChoiceC::Rec(cfg)), 0)),
                r.1.fr,
                mem.frames,
                p,
                l,
                st.push(ChoiceC::Rec(cfg)),
            )
            &&& super::btlink::link_ok(c.blk[blink(l)], r.1.fr, mem.frames, p, l, st)
            &&& p.insts@[cfg.pc] is Recurse ==> rec_open(p, st.push(ChoiceC::Rec(cfg)), 0) == st.len()
            &&& forall|x: int| 0 <= x < 32 && x != 6 && x != 11 && x != 13 && x != 16 ==> #[trigger] r.1.m.x[x] == c.m.x[x]
            &&& forall|w: int| 0 <= w < st.len() * fw_l(l) ==> #[trigger] r.1.fr[w] == c.fr[w]
        }),
{
    let k = cfg.pc;
    let s = l.site[k];
    assert(l.sitek[s] == k);
    let fw = fw_l(l);
    let b = st.len() * fw;
    lemma_fw(l, st.len() as int);
    super::btrun::lemma_snap_len(0, nv(l));
    assert(8 * c.fr.len() >= 8 * b);
    let (j1, d1) = lemma_push(is, c, mem, q, s, l, b);
    if d1.m.pc == bail_pc() {
        return (j1, d1);
    }
    let fr2 = d1.fr;
    lemma_push_fr(c, fr2, b, s, l);
    lemma_enc_words(c.blk, l, cfg);
    assert(8 * (b + fw) <= 8 * c.fr.len());
    assert forall|jv: int| 0 <= jv < nv(l) implies #[trigger] fr2[b + 4 + jv] == var_word(l, cfg, jv) by {
        assert(fr2[b + 4 + jv] == c.blk[V0 + jv]);
    }
    let ch = ChoiceC::Rec(cfg);
    assert(snap(ch) == cfg);
    assert(frame_enc(fr2, b, p, l, ch));
    lemma_stack_push(c.fr, fr2, p, l, st, ch);
    let st2 = st.push(ch);
    assert(st2.len() * fw == b + fw);
    super::btscs::lemma_rs_inv_push(l, st, v.whole.len() as int, ch);
    assert(super::btnative::rel_nl(d1, mem, p, l, v, st2));
    // BT-link S2: the frame's word 2 is the link (x14), the others kept.
    assert(fr2[b + 2] == c.blk[blink(l)]);
    assert forall|i: int| 0 <= i < st.len() && super::btlink::lk_fr(st[i]) implies fr2[i * fw_l(l) + 2] == c.fr[i * fw_l(l) + 2] by {
        assert(i * fw + 2 < b) by (nonlinear_arith)
            requires 0 <= i < st.len(), b == st.len() * fw, fw >= 4;
    }
    assert(p.insts@[k] is Recurse ==> calls_c(p, cfg));
    super::btlink::lemma_link_push(c.blk[blink(l)], c.fr, fr2, mem.frames, p, l, st, ch);
    super::btlink::lemma_link_keep(c.blk[blink(l)], c.fr, fr2, mem.frames, p, l, st);
    (j1, d1)
}

// ---- A call ----

/// A call at `k`, at `q` past its head's charge ([`call_insns`]): its
/// charge, its mark pushed, on into the group, as `vm_run_cs` does; or
/// the bail exit.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_call_step(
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
        p.insts@[cfg.pc] is Recurse,
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        // It reads no unit: its reads are the group's (BT-u-rec).
        way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
{
    hide(super::btsim::disp_len);
    let k = cfg.pc;
    let q = c.m.pc;
    let pos = cfg.pos;
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    assert(inst_ok(p, l, k));
    reveal(inst_ok);
    assert(rec_ok(p, l, k));
    assert(is.len() <= 0x3_FFFF);
    if let Inst::Recurse { group, target, returns } = p.insts@[k] {
        let cc = call_cost_l(l, group);
        let t = body_insns(p, l, k, q);
        assert(t == call_insns(p, l, k, q));
        let ch = chg_insns(q, cc);
        let ld = seq![Insn::LdrBlk { t: 14, k: blink(l) as u32 }];
        let ps = push_insns(q + 3, l.site[k], l);
        let tl = seq![Insn::StrBlk { t: 16, k: blink(l) as u32 }, b_to(q + 4 + push_len(l), l.heads[target as int])];
        super::btrun::lemma_snap_len(0, nv(l));
        assert(t == ch + ld + ps + tl);
        lemma_at_code_split(is, q, ch + ld + ps, tl);
        lemma_at_code_split(is, q, ch + ld, ps);
        lemma_at_code_split(is, q, ch, ld);
        let (j1, c1) = lemma_charge(is, c, mem, q, cc);
        if c1.m.pc == bail_pc() {
            return Way { j: j1, e: c1, nx: Nx::Bail };
        }
        vstd::arithmetic::div_mod::lemma_small_mod(c1.m.x[8] as nat, 0x1_0000_0000nat);
        lemma_core_regs(c, c1, mem, p, l, v, st, st);
        // The link loaded into x14, for the frame's aux word.
        super::btlink::lemma_link_in(c1, mem, p, l, v, st);
        lemma_at(is, q + 2, ld, 0);
        lemma_s_ldr(is, c1, mem, 14, blink(l) as u32);
        let c2 = exec_b(is, c1, mem, 1)->0;
        lemma_then(is, c, c1, c2, mem, j1, 1);
        lemma_core_regs(c1, c2, mem, p, l, v, st, st);
        let (j2, d2) = lemma_push_rec(is, mem, p, l, v, c2, cfg, st, q + 3);
        lemma_then(is, c, c2, d2, mem, j1 + 1, j2);
        if d2.m.pc == bail_pc() {
            return Way { j: j1 + 1 + j2, e: d2, nx: Nx::Bail };
        }
        let st2 = st.push(ChoiceC::Rec(cfg));
        // The new frame's end stored as the link.
        lemma_at(is, q + 3 + push_len(l), tl, 0);
        let d3 = super::btlink::lemma_s_link_str(is, d2, mem, p, l, v, st2, 16);
        // BT-link S2: the call is the innermost open one, its frame's end
        // the link.
        assert(st2.len() == st.len() + 1);
        assert(d3.blk[blink(l)] == super::btlink::lnk(mem.frames, l, rec_open(p, st2, 0)));
        assert(rel_core(d3, mem, p, l, v, st2));
        lemma_then(is, c, d2, d3, mem, j1 + 1 + j2, 1);
        lemma_at(is, q + 3 + push_len(l), tl, 1);
        assert(0 <= target < p.insts@.len());
        lemma_s_b(is, d3, mem, l.heads[target as int]);
        let e = exec_b(is, d3, mem, 1)->0;
        lemma_then(is, c, d3, e, mem, j1 + 1 + j2 + 1, 1);
        let n2 = moved(cfg, target as int, pos);
        assert(super::btsim::goes_to(p.insts@[k], k, target as int));
        assert(l.chg[target as int] > 0);
        assert(call_cost(cfg, group) == cc);
        let f2 = (f - cc) as nat;
        lemma_vm_call(p, l, v, mem, cfg, st, f);
        assert(vars_enc(d3.blk, l, cfg)) by {
            assert(d2.blk == c.blk);
            assert(super::btsim::vstart(l) < blink(l));
            assert(l.mark ==> super::btsim::vmark(l) < blink(l));
        }
        lemma_moved_vars(e.blk, l, cfg, target as int, pos);
        assert(at_head(e, mem, p, l, v, n2, st2, f2));
        lemma_reads_rec(p, v, cfg, st, f);
        Way { j: j1 + 1 + j2 + 2, e, nx: Nx::Head(n2, st2, f2) }
    } else {
        Way { j: 0, e: c, nx: Nx::Bail }
    }
}

// ---- A called group's end ----

/// `and x9, x16, #7`.
proof fn lemma_s_and9(is: Seq<Insn>, c: Bm, mem: BMem)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == Insn::AndX9X16,
    ensures
        exec_b(is, c, mem, 1) == Some(Bm { m: Mach { x: c.m.x.update(9, c.m.x[16] % 8), pc: c.m.pc + 1, ..c.m }, ..c }),
{
    lemma_s(is, c, mem, Insn::AndX9X16);
    reveal(super::check::step_bt);
}

/// The call link's load at `q` ([`link_insns`], BT-link S3) over the
/// stack `st`, the link's word that of its frame `jj` (`btlink::lnk`):
/// with none (`jj` below 0) to `none`; else past it with x16 at frame
/// `jj` and its site in x9; or the bail exit. Only x9, x16 and the flags
/// move.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_link_run(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    st: Seq<ChoiceC>,
    q: int,
    none: int,
    jj: int,
) -> (r: (nat, Bm))
    requires
        super::btnative::rel_nl(c, mem, p, l, v, st),
        l.rec,
        at_code(is, q, link_insns(q, l, none)),
        c.m.pc == q,
        place(q),
        place(q + 11),
        place(none),
        place(bail_pc()),
        -1 <= jj < st.len(),
        c.blk[blink(l)] == super::btlink::lnk(mem.frames, l, jj),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 3,
        r.1.blk == c.blk && r.1.fr == c.fr,
        regs_ok(r.1.m),
        forall|x: int| 0 <= x < 32 && x != 9 && x != 16 ==> #[trigger] r.1.m.x[x] == c.m.x[x],
        r.1.m.pc == bail_pc() || (jj < 0 && r.1.m.pc == none) || (jj >= 0 && r.1.m.pc == q + 11 && r.1.m.x[16]
            == mem.frames + 8 * (jj * fw_l(l)) && r.1.m.x[9] == c.fr[jj * fw_l(l)]),
{
    let ts = link_insns(q, l, none);
    let fw = fw_l(l);
    let fs = fsb_l(l);
    let n = st.len() as int;
    let w = c.blk[blink(l)];
    super::btlink::lemma_link_in(c, mem, p, l, v, st);
    assert(blink(l) as u32 as int == blink(l)) by {
        assert(nv(l) <= super::btenc::MAX_VARS);
    }
    lemma_at(is, q, ts, 0);
    lemma_s_ldr(is, c, mem, 16, blink(l) as u32);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_at(is, q, ts, 1);
    lemma_s_cmpreg(is, c1, mem, 16, 4);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_at(is, q, ts, 2);
    lemma_s_bc(is, c2, mem, Cond::Ls, none);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_then(is, c, c2, c3, mem, 2, 1);
    if jj < 0 {
        assert(w == 0);
        assert(c3.m.pc == none);
        return (3, c3);
    }
    lemma_fw(l, n);
    lemma_fw(l, jj);
    assert(1 <= nv(l)) by {
        assert(l.nslots >= 2);
    }
    assert(w == mem.frames + 8 * ((jj + 1) * fw));
    assert((jj + 1) * fw <= n * fw) by (nonlinear_arith)
        requires
            jj + 1 <= n,
            fw >= 0,
    ;
    assert(w <= c.m.x[6]);
    assert(w > mem.frames);
    assert(c3.m.pc == q + 3);
    lemma_at(is, q, ts, 3);
    lemma_s_cmpreg(is, c3, mem, 16, 7);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_at(is, q, ts, 4);
    lemma_s_bc(is, c4, mem, Cond::Hi, bail_pc());
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    lemma_then(is, c, c4, c5, mem, 4, 1);
    if c5.m.pc == bail_pc() {
        return (5, c5);
    }
    lemma_at(is, q, ts, 5);
    lemma_s_and9(is, c5, mem);
    let c6 = exec_b(is, c5, mem, 1)->0;
    lemma_at(is, q, ts, 6);
    lemma_s_cbx(is, c6, mem, 9, true, bail_pc());
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_then(is, c, c5, c6, mem, 5, 1);
    lemma_then(is, c, c6, c7, mem, 6, 1);
    if c7.m.pc == bail_pc() {
        return (7, c7);
    }
    lemma_at(is, q, ts, 7);
    lemma_s_subw(is, c7, mem, 16, 16, fs as u32);
    let c8 = exec_b(is, c7, mem, 1)->0;
    assert(fs as u32 as int == fs) by {
        assert(nv(l) <= super::btenc::MAX_VARS);
    }
    assert(w - fs == mem.frames + 8 * (jj * fw)) by (nonlinear_arith)
        requires
            w == mem.frames + 8 * ((jj + 1) * fw),
            fs == 8 * fw,
    ;
    assert(jj * fw >= 0) by (nonlinear_arith)
        requires
            jj >= 0,
            fw >= 0,
    ;
    vstd::arithmetic::div_mod::lemma_small_mod((w - fs) as nat, m64() as nat);
    assert(c8.m.x[16] == mem.frames + 8 * (jj * fw));
    lemma_at(is, q, ts, 8);
    lemma_s_cmpreg(is, c8, mem, 16, 4);
    let c9 = exec_b(is, c8, mem, 1)->0;
    lemma_at(is, q, ts, 9);
    lemma_s_bc(is, c9, mem, Cond::Lo, bail_pc());
    let c10 = exec_b(is, c9, mem, 1)->0;
    lemma_then(is, c, c7, c8, mem, 7, 1);
    lemma_then(is, c, c8, c9, mem, 8, 1);
    lemma_then(is, c, c9, c10, mem, 9, 1);
    assert(c10.m.pc == q + 10);
    assert(frame_enc(c.fr, jj * fw, p, l, st[jj]));
    lemma_at(is, q, ts, 10);
    lemma_s_frldr(is, c10, mem, 9, 0, jj * fw);
    let c11 = exec_b(is, c10, mem, 1)->0;
    lemma_then(is, c, c10, c11, mem, 10, 1);
    (11, c11)
}

/// What [`lemma_end_step`]'s arms take of the state `e` the link's load
/// left from `c`: only x9, x16 and the flags moved.
pub(crate) open spec fn kept16(e: Bm, c: Bm) -> bool {
    &&& e.blk == c.blk && e.fr == c.fr
    &&& regs_ok(e.m)
    &&& forall|x: int| 0 <= x < 32 && x != 9 && x != 16 ==> #[trigger] e.m.x[x] == c.m.x[x]
}

/// A `GroupEnd` at `k`, at `q` past its head's charge ([`end_insns`],
/// BT-link S3): the link's load, then with no open call on past the
/// `GroupEnd` ([`lemma_end_off`]), else the compare and the return or
/// the way on ([`lemma_end_call`]), as `vm_run_cs` does
/// (`spec::ret_step`); or the bail exit.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_end_step(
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
        recs_ok(p, l),
        at_body(c, mem, p, l, v, cfg, st, f),
        p.insts@[cfg.pc] is GroupEnd,
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        // It reads no unit: its reads are the return's or the way on's
        // (BT-u-rec).
        way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
{
    // A `GroupEnd`'s `inst_ok` does not case on the one-step lookarounds.
    hide(crate::vm::spec::look1_at);
    // The landings pass through from the callees; only the bail exit
    // unfolds. The terms pass through too.
    hide(super::btnative::lands);
    hide(super::btnative::run_t);
    hide(super::btnative::back_t);
    hide(super::btsim::mark_lay);
    hide(super::btscs::own_s);
    hide(super::btnapl::own_n);
    hide(super::btsim::stub_len);
    hide(super::btsim::prologue_insns);
    hide(super::btreplit::rlit_at);
    let k = cfg.pc;
    let q = c.m.pc;
    assert(super::btsim::bt_code_u(is, p, l));
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    lemma_end_call_ok(p, l, k);
    assert(is.len() <= 0x3_FFFF);
    let group = p.insts@[k]->GroupEnd_group;
    assert(body_insns(p, l, k, q) == rec_insns(p, l, k, q));
    lemma_end_code(is, l, p, k, q, group);
    super::btreccert::lemma_rec_lay(p, l, k);
    let m = calls_into(p, group, 0).len() as int;
    lemma_next_charged(p, l, k);
    assert(0 <= l.heads[k + 1] < is.len());
    // The link: the innermost open call's frame end, or 0.
    let jj = rec_open(p, st, 0);
    lemma_rec_open(p, st, 0);
    super::btlink::lemma_link_val(c.blk[blink(l)], c.fr, mem.frames, p, l, st);
    let (j1, e1) = lemma_link_run(is, c, mem, p, l, v, st, q, l.heads[k + 1], jj);
    if e1.m.pc == bail_pc() {
        assert(super::btnative::lands(is, mem, p, l, v, e1, Nx::Bail, run_t(p, l, v, mem, cfg, st, f))) by {
            reveal(super::btnative::lands);
        }
        return Way { j: j1, e: e1, nx: Nx::Bail };
    }
    assert(kept16(e1, c));
    if jj < 0 {
        let w2 = lemma_end_off(is, mem, p, l, v, c, e1, cfg, st, f);
        return Way { j: j1, e: e1, nx: w2.nx };
    }
    let w2 = lemma_end_call(is, mem, p, l, v, c, e1, cfg, st, f, jj, q);
    lemma_then(is, c, e1, w2.e, mem, j1, w2.j);
    Way { j: j1 + w2.j, e: w2.e, nx: w2.nx }
}

/// [`lemma_end_step`] with no open call, at the next head `e`: on past
/// the `GroupEnd` as `spec::ret_step`'s `Some(None)` says, with no push
/// and no store.
#[verifier::spinoff_prover]
proof fn lemma_end_off(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    e: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        at_body(c, mem, p, l, v, cfg, st, f),
        p.insts@[cfg.pc] is GroupEnd,
        cfg.pc + 1 < p.insts@.len(),
        rec_open(p, st, 0) == -1,
        kept16(e, c),
        e.m.pc == l.heads[cfg.pc + 1],
    ensures
        super::btnative::lands(is, mem, p, l, v, e, w.nx, run_t(p, l, v, mem, cfg, st, f)),
        way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
{
    hide(super::btsim::mark_lay);
    let k = cfg.pc;
    let group = p.insts@[k]->GroupEnd_group;
    assert(super::btsim::bt_code_u(is, p, l));
    lemma_charges(p, l, k);
    lemma_next_charged(p, l, k);
    assert(ret_step(p, st, group) == Some(Option::<(Config, Seq<u32>)>::None));
    lemma_vm_end_none(p, l, v, mem, cfg, st, f);
    lemma_core_regs(c, e, mem, p, l, v, st, st);
    let n2 = moved(cfg, k + 1, cfg.pos);
    lemma_moved_vars(e.blk, l, cfg, k + 1, cfg.pos);
    let f1 = (f - 1) as nat;
    assert(at_head(e, mem, p, l, v, n2, st, f1));
    lemma_reads_rec(p, v, cfg, st, f);
    Way { j: 0, e, nx: Nx::Head(n2, st, f1) }
}

/// [`lemma_end_step`] past the link's load, at the open call's frame
/// `jj` (x16 at it, its site in x9): the first compare, then the return
/// when the call is into the group ([`lemma_end_ret`]), else on past the
/// `GroupEnd` ([`lemma_end_call_other`]).
#[verifier::spinoff_prover]
proof fn lemma_end_call(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    e1: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
    jj: int,
    q: int,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        recs_ok(p, l),
        at_body(c, mem, p, l, v, cfg, st, f),
        p.insts@[cfg.pc] is GroupEnd,
        q == c.m.pc,
        kept16(e1, c),
        0 <= jj < st.len(),
        rec_open(p, st, 0) == jj,
        e1.m.pc == q + 11,
        e1.m.x[16] == mem.frames + 8 * (jj * fw_l(l)),
        e1.m.x[9] == c.fr[jj * fw_l(l)],
    ensures
        exec_b(is, e1, mem, w.j) == Some(w.e),
        super::btnative::lands(is, mem, p, l, v, w.e, w.nx, run_t(p, l, v, mem, cfg, st, f)),
        way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
{
    hide(super::btnapl::own_n);
    hide(super::btnative::lands);
    hide(body_insns);
    hide(super::btsim::mark_lay);
    let k = cfg.pc;
    let fw = fw_l(l);
    assert(super::btsim::bt_code_u(is, p, l));
    lemma_body_code(is, p, l, k);
    lemma_end_call_ok(p, l, k);
    assert(is.len() <= 0x3_FFFF);
    let group = p.insts@[k]->GroupEnd_group;
    super::btnl::lemma_body_eq_rec(p, l, k, q);
    assert(body_insns(p, l, k, q) == rec_insns(p, l, k, q));
    lemma_end_code(is, l, p, k, q, group);
    let cs = calls_into(p, group, 0);
    let m = cs.len() as int;
    let r = end_r(q, m);
    lemma_rets_pos(p, l, cs, 0);
    // The innermost open call's frame.
    lemma_rec_open(p, st, 0);
    let y = st[jj]->Rec_0;
    assert(st[jj] == ChoiceC::Rec(y));
    assert(calls_c(p, y));
    assert(frame_enc(c.fr, jj * fw, p, l, st[jj]));
    assert(y.pc == l.sitek[c.fr[jj * fw]]);
    assert(l.site[y.pc] == c.fr[jj * fw]);
    lemma_calls_into(p, group, 0);
    assert forall|t: int| 0 <= t < cs.len() implies 0 <= #[trigger] l.site[cs[t]] < 0x400 by {
        assert(p.insts@[cs[t]] is Recurse);
    }
    let (j4, e2, t) = super::btcondr::lemma_rctree(is, e1, mem, l, cs, 0, q + 11, r);
    if t == m {
        // The call is into another group.
        let w2 = lemma_end_call_other(is, mem, p, l, v, c, e2, cfg, st, f, jj, q);
        lemma_then(is, e1, e2, w2.e, mem, j4, w2.j);
        return Way { j: j4 + w2.j, e: w2.e, nx: w2.nx };
    }
    // The call is into the group: the return's path.
    assert(t < m && l.site[cs[t]] == e1.m.x[9] && e2.m.pc == r);
    lemma_site_inj(is, p, l, cs[t], y.pc);
    assert(cs[t] == y.pc);
    let w2 = lemma_end_ret(is, mem, p, l, v, c, e2, cfg, st, f, jj, q, y);
    lemma_then(is, e1, e2, w2.e, mem, j4, w2.j);
    Way { j: j4 + w2.j, e: w2.e, nx: w2.nx }
}

/// [`lemma_end_call`] when the compare found none of the group's calls'
/// sites, at `e` (its `b` on): the call is into another group, so on past
/// the `GroupEnd` with no push and no store.
#[verifier::spinoff_prover]
proof fn lemma_end_call_other(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    e: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
    jj: int,
    q: int,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        recs_ok(p, l),
        at_body(c, mem, p, l, v, cfg, st, f),
        p.insts@[cfg.pc] is GroupEnd,
        q == c.m.pc,
        kept16(e, c),
        0 <= jj < st.len(),
        rec_open(p, st, 0) == jj,
        e.m.x[9] == c.fr[jj * fw_l(l)],
        ({
            let group = p.insts@[cfg.pc]->GroupEnd_group;
            let cs = calls_into(p, group, 0);
            &&& forall|t: int| 0 <= t < cs.len() ==> #[trigger] l.site[cs[t]] != e.m.x[9]
            &&& e.m.pc == q + 11 + 2 * cs.len()
        }),
    ensures
        exec_b(is, e, mem, w.j) == Some(w.e),
        super::btnative::lands(is, mem, p, l, v, w.e, w.nx, run_t(p, l, v, mem, cfg, st, f)),
        way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
{
    hide(super::btnative::lands);
    let k = cfg.pc;
    lemma_end_other_code(is, mem, p, l, e, k, q);
    assert(super::btsim::bt_code_u(is, p, l));
    lemma_end_call_ok(p, l, k);
    lemma_charges(p, l, k);
    assert(f > 0);
    lemma_end_other_ret(p, l, v, mem, c, e, cfg, st, f, jj);
    let e3 = exec_b(is, e, mem, 1)->0;
    assert(kept16(e3, c));
    let w2 = lemma_end_off_at(is, mem, p, l, v, c, e3, cfg, st, f);
    Way { j: 1, e: e3, nx: w2.nx }
}

/// [`lemma_end_off`]'s landing where the VM's step is already known to go
/// on past the `GroupEnd` (`spec::ret_step`'s `Some(None)`).
#[verifier::spinoff_prover]
proof fn lemma_end_off_at(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    e: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        at_body(c, mem, p, l, v, cfg, st, f),
        p.insts@[cfg.pc] is GroupEnd,
        cfg.pc + 1 < p.insts@.len(),
        run_t(p, l, v, mem, cfg, st, f) == run_t(p, l, v, mem, moved(cfg, cfg.pc + 1, cfg.pos), st, (f - 1) as nat),
        ret_step(p, st, p.insts@[cfg.pc]->GroupEnd_group) == Some(Option::<(Config, Seq<u32>)>::None),
        kept16(e, c),
        e.m.pc == l.heads[cfg.pc + 1],
    ensures
        super::btnative::lands(is, mem, p, l, v, e, w.nx, run_t(p, l, v, mem, cfg, st, f)),
        way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
{
    hide(super::btsim::mark_lay);
    hide(super::btnative::run_t);
    let k = cfg.pc;
    assert(super::btsim::bt_code_u(is, p, l));
    lemma_charges(p, l, k);
    lemma_next_charged(p, l, k);
    lemma_core_regs(c, e, mem, p, l, v, st, st);
    let n2 = moved(cfg, k + 1, cfg.pos);
    lemma_moved_vars(e.blk, l, cfg, k + 1, cfg.pos);
    let f1 = (f - 1) as nat;
    assert(at_head(e, mem, p, l, v, n2, st, f1));
    lemma_reads_rec(p, v, cfg, st, f);
    Way { j: 0, e, nx: Nx::Head(n2, st, f1) }
}

/// [`lemma_end_call_other`]'s word: past the compare at `e`, the `b` to
/// the next head.
#[verifier::spinoff_prover]
proof fn lemma_end_other_code(is: Seq<Insn>, mem: BMem, p: Program<u8>, l: BtLay, e: Bm, k: int, q: int)
    requires
        bt_code(is, p, l),
        recs_ok(p, l),
        0 <= k < p.insts@.len(),
        p.insts@[k] is GroupEnd,
        q == l.heads[k] + super::btsim::chg_len(l.chg[k]),
        e.m.pc == q + 11 + 2 * calls_into(p, p.insts@[k]->GroupEnd_group, 0).len(),
    ensures
        k + 1 < p.insts@.len(),
        exec_b(is, e, mem, 1) == Some(Bm { m: Mach { pc: l.heads[k + 1], ..e.m }, ..e }),
{
    hide(super::btnapl::own_n);
    hide(body_insns);
    hide(super::btsim::mark_lay);
    assert(super::btsim::bt_code_u(is, p, l));
    lemma_body_code(is, p, l, k);
    lemma_end_call_ok(p, l, k);
    lemma_charges(p, l, k);
    lemma_next_charged(p, l, k);
    assert(is.len() <= 0x3_FFFF);
    let group = p.insts@[k]->GroupEnd_group;
    super::btnl::lemma_body_eq_rec(p, l, k, q);
    assert(body_insns(p, l, k, q) == rec_insns(p, l, k, q));
    lemma_end_code(is, l, p, k, q, group);
    let m = calls_into(p, group, 0).len() as int;
    assert(0 <= l.heads[k + 1] < is.len());
    lemma_at(is, q + 11 + 2 * m, seq![b_to(q + 11 + 2 * m, l.heads[k + 1])], 0);
    lemma_s_b(is, e, mem, l.heads[k + 1]);
}

/// [`lemma_end_call_other`]'s step of the VM: the innermost open call's
/// frame `jj`, whose site is none of the group's calls', is a call into
/// another group, so the `GroupEnd` goes on past it
/// ([`lemma_vm_end_none`]).
#[verifier::spinoff_prover]
proof fn lemma_end_other_ret(
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    mem: BMem,
    c: Bm,
    e: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
    jj: int,
)
    requires
        recs_ok(p, l),
        forall|j: int|
            0 <= j < p.insts@.len() && #[trigger] p.insts@[j] is Recurse ==> rec_ok(p, l, j) && 0 <= l.site[j] < 0x400,
        forall|s: int| 0 <= s < nsites(l) ==> 0 <= #[trigger] l.sitek[s] < p.insts@.len() && l.site[l.sitek[s]] == s,
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is GroupEnd,
        f > 0,
        stack_enc(c.fr, p, l, st),
        0 <= jj < st.len(),
        e.m.x[9] == c.fr[jj * fw_l(l)],
        rec_open(p, st, 0) == jj,
        ({
            let group = p.insts@[cfg.pc]->GroupEnd_group;
            let cs = calls_into(p, group, 0);
            forall|t: int| 0 <= t < cs.len() ==> #[trigger] l.site[cs[t]] != e.m.x[9]
        }),
    ensures
        ret_step(p, st, p.insts@[cfg.pc]->GroupEnd_group) == Some(Option::<(Config, Seq<u32>)>::None),
        run_t(p, l, v, mem, cfg, st, f) == run_t(p, l, v, mem, moved(cfg, cfg.pc + 1, cfg.pos), st, (f - 1) as nat),
{
    let k = cfg.pc;
    let fw = fw_l(l);
    let group = p.insts@[k]->GroupEnd_group;
    let cs = calls_into(p, group, 0);
    // The innermost open call's frame, which is not into the group.
    lemma_rec_open(p, st, 0);
    let y = st[jj]->Rec_0;
    assert(st[jj] == ChoiceC::Rec(y));
    assert(calls_c(p, y));
    assert(frame_enc(c.fr, jj * fw, p, l, st[jj]));
    assert(y.pc == l.sitek[c.fr[jj * fw]]);
    assert(l.site[y.pc] == c.fr[jj * fw]);
    lemma_calls_into(p, group, 0);
    let g = p.insts@[y.pc]->Recurse_group;
    if g == group {
        lemma_calls_has(p, group, 0, y.pc);
        let t2 = choose|t2: int| 0 <= t2 < cs.len() && #[trigger] cs[t2] == y.pc;
        assert(l.site[cs[t2]] != e.m.x[9]);
    }
    assert(ret_step(p, st, group) == Some(Option::<(Config, Seq<u32>)>::None));
    lemma_vm_end_none(p, l, v, mem, cfg, st, f);
}

/// A `GroupEnd`'s return's mark pushed at `d1` over the stack `st`
/// (BT-link S2): the relation over the stack with it but the link, whose
/// word is still the stack's below it, and the frames holding the links
/// of both stacks.
pub(crate) open spec fn end_pushed(d1: Bm, mem: BMem, p: Program<u8>, l: BtLay, v: AttemptView<u8>, cfg: Config, st: Seq<ChoiceC>) -> bool {
    &&& super::btnative::rel_nl(d1, mem, p, l, v, st.push(ChoiceC::Rec(cfg)))
    &&& l.rec
    &&& super::btlink::link_ok(d1.blk[blink(l)], d1.fr, mem.frames, p, l, st)
    &&& super::btlink::link_ok(
        super::btlink::lnk(mem.frames, l, rec_open(p, st.push(ChoiceC::Rec(cfg)), 0)),
        d1.fr,
        mem.frames,
        p,
        l,
        st.push(ChoiceC::Rec(cfg)),
    )
}

/// What holds at `e`, the return's path's compare tree, from `d1` past
/// the return's mark's push ([`end_pushed`]) and the link's load again:
/// x16 at the open call's frame `jj`, every register but x9 and x16 as
/// at `d1`.
pub(crate) open spec fn linked(
    e: Bm,
    d1: Bm,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
    jj: int,
) -> bool {
    &&& end_pushed(d1, mem, p, l, v, cfg, st)
    &&& kept16(e, d1)
    &&& 0 <= jj < st.len()
    &&& e.m.x[16] == mem.frames + 8 * (jj * fw_l(l))
    &&& vars_enc(d1.blk, l, cfg)
    &&& d1.m.x[2] == cfg.pos
    &&& 0 <= cfg.pos <= v.s.len()
    &&& w32(d1.m.x[8]) + 1 <= f
    &&& 0 <= cfg.pc && cfg.pc + 1 < p.insts@.len()
}

/// The frames `jj..` back on after the scan, `rd` of them, end at the
/// frame top of `n` frames.
pub(crate) proof fn lemma_back_on(l: BtLay, jj: int, rd: int, n: int)
    requires
        0 <= jj,
        jj + rd == n,
        0 <= rd,
    ensures
        8 * (jj * fw_l(l)) + rd * fsb_l(l) == 8 * (n * fw_l(l)),
{
    let w = fw_l(l);
    assert(8 * (jj * w) + rd * (8 * w) == 8 * ((jj + rd) * w)) by (nonlinear_arith);
}

/// [`lemma_end_call`] when the compare found the open call `y` (frame
/// `jj`) into the group, at the return's path `e`: the link into x14,
/// the return's mark pushed, the link's load again, the compare tree,
/// and the call's return ([`lemma_end_found`]); or the bail exit.
#[verifier::spinoff_prover]
proof fn lemma_end_ret(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    e: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
    jj: int,
    q: int,
    y: Config,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        recs_ok(p, l),
        at_body(c, mem, p, l, v, cfg, st, f),
        p.insts@[cfg.pc] is GroupEnd,
        q == c.m.pc,
        kept16(e, c),
        0 <= jj < st.len(),
        rec_open(p, st, 0) == jj,
        st[jj] == ChoiceC::Rec(y),
        0 <= y.pc < p.insts@.len(),
        p.insts@[y.pc] matches Inst::Recurse { group, .. } && group == p.insts@[cfg.pc]->GroupEnd_group,
        e.m.pc == end_r(q, calls_into(p, p.insts@[cfg.pc]->GroupEnd_group, 0).len() as int),
    ensures
        exec_b(is, e, mem, w.j) == Some(w.e),
        super::btnative::lands(is, mem, p, l, v, w.e, w.nx, run_t(p, l, v, mem, cfg, st, f)),
        way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
{
    hide(crate::vm::spec::look1_at);
    hide(super::btnapl::own_n);
    hide(super::btnative::lands);
    hide(super::btnative::run_t);
    hide(super::btnative::back_t);
    hide(body_insns);
    hide(super::btsim::mark_lay);
    hide(super::btnapla::acc_t);
    let k = cfg.pc;
    let fw = fw_l(l);
    let n = st.len() as int;
    assert(super::btsim::bt_code_u(is, p, l));
    lemma_body_code(is, p, l, k);
    lemma_end_call_ok(p, l, k);
    lemma_charges(p, l, k);
    assert(is.len() <= 0x3_FFFF);
    let group = p.insts@[k]->GroupEnd_group;
    super::btnl::lemma_body_eq_rec(p, l, k, q);
    assert(body_insns(p, l, k, q) == rec_insns(p, l, k, q));
    lemma_end_code(is, l, p, k, q, group);
    super::btreccert::lemma_rec_lay(p, l, k);
    let cs = calls_into(p, group, 0);
    let m = cs.len() as int;
    let r = end_r(q, m);
    let a = r + 1 + push_len(l);
    let t2 = a + 11;
    let r0 = end_r0(l, q, m);
    lemma_rets_pos(p, l, cs, 0);
    super::btrun::lemma_snap_len(0, nv(l));
    lemma_core_regs(c, e, mem, p, l, v, st, st);
    // Headroom (BT-skipname): the link's load, the return's mark's push
    // and the rest on a prover of their own, over the facts they read.
    assert(place(r + 1) && place(r + 1 + push_len(l)));
    assert(0 <= l.site[k] < nsites(l));
    lemma_end_ret_push(is, mem, p, l, v, e, cfg, st, f, jj, q, y)
}

/// [`lemma_end_ret`] from the return's path `e`: the link into x14, the
/// return's mark pushed, then [`lemma_end_relink`]; or the bail exit.
#[verifier::spinoff_prover]
proof fn lemma_end_ret_push(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    e: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
    jj: int,
    q: int,
    y: Config,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        recs_ok(p, l),
        rel_core(e, mem, p, l, v, st),
        l.rec,
        0 <= cfg.pc,
        cfg.pc + 1 < p.insts@.len(),
        p.insts@[cfg.pc] is GroupEnd,
        q == l.heads[cfg.pc] + super::btsim::chg_len(l.chg[cfg.pc]),
        e.m.pc == end_r(q, calls_into(p, p.insts@[cfg.pc]->GroupEnd_group, 0).len() as int),
        super::sim::at_code(is, e.m.pc, seq![Insn::LdrBlk { t: 14, k: blink(l) as u32 }]),
        super::sim::at_code(is, e.m.pc + 1, push_insns(e.m.pc + 1, l.site[cfg.pc], l)),
        place(e.m.pc + 1),
        place(e.m.pc + 1 + push_len(l)),
        0 <= l.site[cfg.pc] < nsites(l),
        e.m.x[2] == cfg.pos,
        0 <= cfg.pos <= v.s.len(),
        vars_enc(e.blk, l, cfg),
        w32(e.m.x[8]) + 1 <= f,
        0 <= jj < st.len(),
        rec_open(p, st, 0) == jj,
        st[jj] == ChoiceC::Rec(y),
        0 <= y.pc < p.insts@.len(),
        p.insts@[y.pc] matches Inst::Recurse { group, .. } && group == p.insts@[cfg.pc]->GroupEnd_group,
    ensures
        exec_b(is, e, mem, w.j) == Some(w.e),
        super::btnative::lands(is, mem, p, l, v, w.e, w.nx, run_t(p, l, v, mem, cfg, st, f)),
        way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
{
    hide(super::btnative::lands);
    hide(super::btnative::run_t);
    hide(super::btnative::back_t);
    let r = e.m.pc;
    // The link into x14, for the mark's aux word.
    super::btlink::lemma_link_in(e, mem, p, l, v, st);
    lemma_at(is, r, seq![Insn::LdrBlk { t: 14, k: blink(l) as u32 }], 0);
    lemma_s_ldr(is, e, mem, 14, blink(l) as u32);
    let e0 = exec_b(is, e, mem, 1)->0;
    lemma_core_regs(e, e0, mem, p, l, v, st, st);
    // The return's mark, so that its snapshot is the state here.
    let (j1, d1) = lemma_push_rec(is, mem, p, l, v, e0, cfg, st, r + 1);
    lemma_then(is, e, e0, d1, mem, 1, j1);
    if d1.m.pc == bail_pc() {
        assert(super::btnative::lands(is, mem, p, l, v, d1, Nx::Bail, run_t(p, l, v, mem, cfg, st, f))) by {
            reveal(super::btnative::lands);
        }
        return Way { j: 1 + j1, e: d1, nx: Nx::Bail };
    }
    assert(end_pushed(d1, mem, p, l, v, cfg, st));
    assert(vars_enc(d1.blk, l, cfg) && d1.m.x[2] == cfg.pos && 0 <= cfg.pos <= v.s.len() && w32(d1.m.x[8]) + 1 <= f
        && cfg.pc + 1 < p.insts@.len());
    let w2 = lemma_end_relink(is, mem, p, l, v, d1, cfg, st, f, jj, q, y);
    lemma_then(is, e, d1, w2.e, mem, 1 + j1, w2.j);
    Way { j: 1 + j1 + w2.j, e: w2.e, nx: w2.nx }
}

/// [`lemma_end_ret`] past the return's mark's push, at `d1`: the link's
/// load again over the stack with the mark (whose innermost open call is
/// the same frame `jj`), then the compare tree to the call's return
/// ([`lemma_end_tree2`]); or the bail exit.
#[verifier::spinoff_prover]
proof fn lemma_end_relink(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    d1: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
    jj: int,
    q: int,
    y: Config,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        recs_ok(p, l),
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is GroupEnd,
        q == l.heads[cfg.pc] + super::btsim::chg_len(l.chg[cfg.pc]),
        end_pushed(d1, mem, p, l, v, cfg, st),
        vars_enc(d1.blk, l, cfg),
        d1.m.x[2] == cfg.pos,
        0 <= cfg.pos <= v.s.len(),
        w32(d1.m.x[8]) + 1 <= f,
        cfg.pc + 1 < p.insts@.len(),
        0 <= jj < st.len(),
        rec_open(p, st, 0) == jj,
        st[jj] == ChoiceC::Rec(y),
        0 <= y.pc < p.insts@.len(),
        p.insts@[y.pc] matches Inst::Recurse { group, .. } && group == p.insts@[cfg.pc]->GroupEnd_group,
        d1.m.pc == end_r(q, calls_into(p, p.insts@[cfg.pc]->GroupEnd_group, 0).len() as int) + 1 + push_len(l),
    ensures
        exec_b(is, d1, mem, w.j) == Some(w.e),
        super::btnative::lands(is, mem, p, l, v, w.e, w.nx, run_t(p, l, v, mem, cfg, st, f)),
        way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
{
    hide(crate::vm::spec::look1_at);
    hide(super::btnapl::own_n);
    hide(super::btnative::lands);
    hide(super::btnative::run_t);
    hide(super::btnative::back_t);
    hide(body_insns);
    hide(super::btsim::mark_lay);
    let k = cfg.pc;
    let fw = fw_l(l);
    let n = st.len() as int;
    assert(super::btsim::bt_code_u(is, p, l));
    lemma_body_code(is, p, l, k);
    assert(is.len() <= 0x3_FFFF);
    let group = p.insts@[k]->GroupEnd_group;
    super::btnl::lemma_body_eq_rec(p, l, k, q);
    assert(body_insns(p, l, k, q) == rec_insns(p, l, k, q));
    lemma_end_code(is, l, p, k, q, group);
    let cs = calls_into(p, group, 0);
    let m = cs.len() as int;
    let a = end_r(q, m) + 1 + push_len(l);
    let st2 = st.push(ChoiceC::Rec(cfg));
    // The push left the link's word and the frames below the mark.
    super::btlink::lemma_link_val(d1.blk[blink(l)], d1.fr, mem.frames, p, l, st);
    lemma_fw(l, n);
    assert(jj * fw + fw <= n * fw);
    let (j2, e2) = lemma_link_run(is, d1, mem, p, l, v, st2, a, bail_pc(), jj);
    if e2.m.pc == bail_pc() {
        assert(super::btnative::lands(is, mem, p, l, v, e2, Nx::Bail, run_t(p, l, v, mem, cfg, st, f))) by {
            reveal(super::btnative::lands);
        }
        return Way { j: j2, e: e2, nx: Nx::Bail };
    }
    assert(e2.m.x[9] == d1.fr[jj * fw]);
    assert(l.site[y.pc] == d1.fr[jj * fw]) by {
        assert(st2[jj] == st[jj]);
        assert(frame_enc(d1.fr, jj * fw, p, l, st2[jj]));
    }
    assert(linked(e2, d1, mem, p, l, v, cfg, st, f, jj));
    let w2 = lemma_end_tree2(is, mem, p, l, v, d1, e2, cfg, st, f, jj, q, y);
    lemma_then(is, d1, e2, w2.e, mem, j2, w2.j);
    Way { j: j2 + w2.j, e: w2.e, nx: w2.nx }
}

/// [`lemma_end_ret`] at the return's path's compare tree `e`: to the
/// return of the call `y` ([`lemma_end_found`]), whose site is in x9;
/// past the tree (which no run reaches) the bail exit.
#[verifier::spinoff_prover]
proof fn lemma_end_tree2(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    d1: Bm,
    e: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
    jj: int,
    q: int,
    y: Config,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        recs_ok(p, l),
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is GroupEnd,
        q == l.heads[cfg.pc] + super::btsim::chg_len(l.chg[cfg.pc]),
        linked(e, d1, mem, p, l, v, cfg, st, f, jj),
        rec_open(p, st, 0) == jj,
        st[jj] == ChoiceC::Rec(y),
        0 <= y.pc < p.insts@.len(),
        p.insts@[y.pc] matches Inst::Recurse { group, .. } && group == p.insts@[cfg.pc]->GroupEnd_group,
        e.m.x[9] == l.site[y.pc],
        e.m.pc == end_r(q, calls_into(p, p.insts@[cfg.pc]->GroupEnd_group, 0).len() as int) + 1 + push_len(l) + 11,
    ensures
        exec_b(is, e, mem, w.j) == Some(w.e),
        super::btnative::lands(is, mem, p, l, v, w.e, w.nx, run_t(p, l, v, mem, cfg, st, f)),
        way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
{
    hide(super::btnapl::own_n);
    hide(super::btnative::lands);
    hide(body_insns);
    hide(super::btsim::mark_lay);
    let k = cfg.pc;
    assert(super::btsim::bt_code_u(is, p, l));
    lemma_body_code(is, p, l, k);
    lemma_end_call_ok(p, l, k);
    assert(is.len() <= 0x3_FFFF);
    let group = p.insts@[k]->GroupEnd_group;
    super::btnl::lemma_body_eq_rec(p, l, k, q);
    assert(body_insns(p, l, k, q) == rec_insns(p, l, k, q));
    lemma_end_code(is, l, p, k, q, group);
    let cs = calls_into(p, group, 0);
    let m = cs.len() as int;
    let t2 = e.m.pc;
    let r0 = end_r0(l, q, m);
    lemma_rets_pos(p, l, cs, 0);
    lemma_calls_into(p, group, 0);
    assert forall|t: int| 0 <= t < cs.len() implies 0 <= #[trigger] l.site[cs[t]] < 0x400 by {
        assert(p.insts@[cs[t]] is Recurse);
    }
    assert(0 <= l.site[y.pc] < 0x400);
    let (j4, e2, t) = lemma_rtree(is, e, mem, p, l, cs, 0, t2, r0);
    if t == m {
        // Past the tree: the bail exit.
        lemma_at(is, t2 + 2 * m, seq![b_to(t2 + 2 * m, bail_pc())], 0);
        lemma_s_b(is, e2, mem, bail_pc());
        let e3 = exec_b(is, e2, mem, 1)->0;
        lemma_then(is, e, e2, e3, mem, j4, 1);
        assert(super::btnative::lands(is, mem, p, l, v, e3, Nx::Bail, run_t(p, l, v, mem, cfg, st, f))) by {
            reveal(super::btnative::lands);
        }
        return Way { j: j4 + 1, e: e3, nx: Nx::Bail };
    }
    lemma_site_inj(is, p, l, cs[t], y.pc);
    assert(cs[t] == y.pc);
    let list = list_at(p, y.pc);
    assert(rec_ok(p, l, y.pc));
    lemma_rec_open(p, st, 0);
    assert(ret_step(p, st, group) == Some(Some((y, list))));
    lemma_vm_end(p, l, v, mem, cfg, st, f);
    let at = tree_to(p, l, cs, 0, t, r0);
    lemma_rets_at(is, p, l, cs, 0, t, r0);
    lemma_rets_mono(p, l, cs, 0, t);
    lemma_rets_mono(p, l, cs, t, t + 1);
    lemma_ret_len(p, l, y.pc, at);
    let w2 = lemma_end_found(is, mem, p, l, v, d1, e2, cfg, st, f, jj, y, at);
    lemma_then(is, e, e2, w2.e, mem, j4, w2.j);
    lemma_reads_rec(p, v, cfg, st, f);
    Way { j: j4 + w2.j, e: w2.e, nx: w2.nx }
}

/// The state a return goes on in ([`ret_config`]) from the call's frame,
/// for the variables the return restores, and the `GroupEnd`'s state for
/// the others: the words the return leaves in the block.
proof fn lemma_ret_words(blk: Seq<int>, blk2: Seq<int>, fr: Seq<int>, b: int, l: BtLay, y: Config, cfg: Config, list: Seq<u32>)
    requires
        vars_enc(blk, l, cfg),
        vars_fit(l, y),
        forall|j: int| 0 <= j < nv(l) ==> #[trigger] fr[b + 4 + j] == var_word(l, y, j),
        blk2.len() == blk.len(),
        forall|j: int|
            0 <= j < nv(l) ==> #[trigger] blk2[V0 + j] == if in_vs(ret_vars(l, list, 0), 0, j) {
                fr[b + 4 + j]
            } else {
                blk[V0 + j]
            },
        l.nslots >= 0,
        l.nregs >= 0,
    ensures
        vars_enc(blk2, l, ret_config(y, cfg, list)),
{
    let rc = ret_config(y, cfg, list);
    lemma_enc_words(blk, l, cfg);
    assert(rc.slots.len() == l.nslots);
    assert(vars_fit(l, rc)) by {
        assert forall|j: int| 0 <= j < l.nslots implies (#[trigger] rc.slots[j] matches Some(x) ==> 0 <= x
            < 0x8000_0000_0000_0000) by {
            assert(rc.slots[j] == if in_list(list, j / 2) { cfg.slots[j] } else { y.slots[j] });
        }
    }
    assert forall|j: int| 0 <= j < nv(l) implies #[trigger] blk2[V0 + j] == var_word(l, rc, j) by {
        lemma_ret_vars_in(l, list, 0, j);
        if j < l.nslots {
            assert(rc.slots[j] == if in_list(list, j / 2) { cfg.slots[j] } else { y.slots[j] });
        }
    }
    lemma_words_enc(blk2, l, rc);
}

/// The return from the call `y` at `at` ([`ret_insns`]), x16 at the
/// call's frame `jj`, the return's mark pushed: the caller's variables
/// but the return list's slots and the match start restored, the call's
/// parent's link stored, the return's charge and on past the call; or
/// the bail exit.
#[verifier::spinoff_prover]
proof fn lemma_end_found(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    d1: Bm,
    e: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
    jj: int,
    y: Config,
    at: int,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        linked(e, d1, mem, p, l, v, cfg, st, f, jj),
        // BT-link S2: the call found is the innermost open one, and the
        // mark pushed a return's.
        rec_open(p, st, 0) == jj,
        p.insts@[cfg.pc] is GroupEnd,
        st[jj] == ChoiceC::Rec(y),
        0 <= y.pc < p.insts@.len(),
        p.insts@[y.pc] is Recurse,
        at_code(is, at, ret_insns(p, l, y.pc, at)),
        place(at),
        place(at + ret_len(p, l, y.pc)),
        e.m.pc == at,
    ensures
        exec_b(is, e, mem, w.j) == Some(w.e),
        w.j >= 1,
        super::btnative::lands(
            is,
            mem,
            p,
            l,
            v,
            w.e,
            w.nx,
            if f >= ret_cost(cfg, list_at(p, y.pc)) {
                run_t(
                    p,
                    l,
                    v,
                    mem,
                    ret_config(y, cfg, list_at(p, y.pc)),
                    st.push(ChoiceC::Rec(cfg)),
                    (f - ret_cost(cfg, list_at(p, y.pc))) as nat,
                )
            } else {
                None
            },
        ),
        w.nx is Bail || w.nx == Nx::Head(
            ret_config(y, cfg, list_at(p, y.pc)),
            st.push(ChoiceC::Rec(cfg)),
            (f - ret_cost(cfg, list_at(p, y.pc))) as nat,
        ),
{
    let j = y.pc;
    let n = st.len() as int;
    let fw = fw_l(l);
    let st2 = st.push(ChoiceC::Rec(cfg));
    let list = list_at(p, j);
    let vs = ret_vars(l, list, 0);
    let b = jj * fw;
    let rc = ret_cost_l(l, list);
    assert(super::btsim::bt_code_u(is, p, l));
    assert(is.len() <= 0x3_FFFF);
    assert(inst_ok(p, l, j));
    reveal(inst_ok);
    assert(rec_ok(p, l, j));
    lemma_fw(l, n);
    lemma_fw(l, n + 1);
    assert(st2[jj] == st[jj]);
    assert(frame_enc(d1.fr, jj * fw, p, l, st2[jj]));
    lemma_ret_vars(l, list, 0);
    lemma_restore_len(vs, 0);
    let u = at + 2 * vs.len() + 2;
    let rv = restore_vars(vs, 0);
    let tl = seq![
        Insn::FrLdr { t: 11, k: 2 },
        Insn::StrBlk { t: 11, k: blink(l) as u32 },
        Insn::SubsW8 { imm: rc as u32 },
        super::btsim::bc(u + 1, Cond::Lo, bail_pc()),
        b_to(u + 2, l.heads[j + 1]),
    ];
    assert(ret_insns(p, l, j, at) == rv + tl);
    lemma_at_code_split(is, at, rv, tl);
    lemma_ret_len(p, l, j, at);
    // The restore from the call's frame.
    let (j1, e1) = lemma_rvars(is, e, mem, l, vs, 0, at, b);
    // The call's link, its frame's aux word, back in the link's word.
    assert(l.rec);
    super::btlink::lemma_link_in(d1, mem, p, l, v, st2);
    assert(blink(l) as u32 as int == blink(l)) by {
        assert(nv(l) <= super::btenc::MAX_VARS);
    }
    let xl = e.fr[b + 2];
    lemma_at(is, u - 2, tl, 0);
    lemma_s_frldr(is, e1, mem, 11, 2, b);
    let e1a = exec_b(is, e1, mem, 1)->0;
    lemma_then(is, e, e1, e1a, mem, j1, 1);
    lemma_at(is, u - 2, tl, 1);
    super::btrun::lemma_s_str(is, e1a, mem, 11, blink(l) as u32);
    let e1b = exec_b(is, e1a, mem, 1)->0;
    lemma_then(is, e, e1a, e1b, mem, j1 + 1, 1);
    assert(e1b.blk == e1.blk.update(blink(l), xl));
    // The return's charge.
    let ch = chg_insns(u, rc);
    assert(at_code(is, u, ch)) by {
        assert forall|t: int| 0 <= t < ch.len() implies #[trigger] is[u + t] == ch[t] by {
            lemma_at(is, u - 2, tl, 2 + t);
        }
    }
    let (j4, e4) = lemma_charge(is, e1b, mem, u, rc);
    lemma_then(is, e, e1b, e4, mem, j1 + 2, j4);
    if e4.m.pc == bail_pc() {
        return Way { j: j1 + 2 + j4, e: e4, nx: Nx::Bail };
    }
    lemma_at(is, u - 2, tl, 4);
    lemma_next_charged(p, l, j);
    assert(0 <= l.heads[j + 1] < is.len());
    lemma_s_b(is, e4, mem, l.heads[j + 1]);
    let e5 = exec_b(is, e4, mem, 1)->0;
    lemma_then(is, e, e4, e5, mem, j1 + 2 + j4, 1);
    // The relation: the variables the return's, the link the call's,
    // the stack with the mark.
    let dd = Bm { blk: e1.blk, ..d1 };
    assert forall|wd: int| 0 <= wd < dd.blk.len() implies 0 <= #[trigger] dd.blk[wd] < m64() by {
        if V0 <= wd < V0 + nv(l) {
            assert(dd.blk[V0 + (wd - V0)] == dd.blk[wd]);
        }
    }
    assert(super::btrun::same_but_vars(dd.blk, d1.blk, l));
    super::btnative::lemma_core_vars(d1, dd, mem, p, l, v, st2);
    let db = Bm { blk: e1b.blk, ..d1 };
    assert(0 <= xl < m64());
    super::btlink::lemma_link_set(dd, db, mem, p, l, v, st2, xl);
    // BT-link S2: the call's frame's word 2 is the return's link
    // (`spec::lemma_rec_open_ret`).
    assert(!calls_c(p, cfg));
    super::btlink::lemma_link_ret(d1.blk[blink(l)], d1.fr, mem.frames, p, l, st, ChoiceC::Rec(cfg));
    assert(xl == super::btlink::lnk(mem.frames, l, rec_open(p, st2, 0)));
    assert(rel_core(db, mem, p, l, v, st2));
    vstd::arithmetic::div_mod::lemma_small_mod(e4.m.x[8] as nat, 0x1_0000_0000nat);
    lemma_core_regs(db, e5, mem, p, l, v, st2, st2);
    if let ChoiceC::Rec(yy) = st2[jj] {
        assert(yy == y);
        assert(vars_fit(l, y));
        lemma_ret_words(d1.blk, e1.blk, d1.fr, b, l, y, cfg, list);
    }
    let rcfg = ret_config(y, cfg, list);
    assert(vars_enc(e1b.blk, l, rcfg)) by {
        assert(super::btsim::vstart(l) < blink(l));
        assert(l.mark ==> super::btsim::vmark(l) < blink(l));
    }
    assert(ret_cost(cfg, list) == rc);
    let f2 = (f - rc) as nat;
    assert(at_head(e5, mem, p, l, v, rcfg, st2, f2));
    Way { j: j1 + 2 + j4 + 1, e: e5, nx: Nx::Head(rcfg, st2, f2) }
}

/// A frame's site is its instruction's, which no other instruction has.
proof fn lemma_site_inj(is: Seq<Insn>, p: Program<u8>, l: BtLay, a: int, b: int)
    requires
        bt_code(is, p, l),
        0 <= a < p.insts@.len(),
        0 <= b < p.insts@.len(),
        0 <= l.site[a] < nsites(l),
        l.site[a] == l.site[b],
    ensures
        a == b,
{
    assert(l.site[a] == -1 || l.sitek[l.site[a]] == a);
    assert(l.site[b] == -1 || l.sitek[l.site[b]] == b);
}

/// What `btsim::inst_ok` says of a `GroupEnd` at `k` and of the calls
/// (`rec_ok`, a call's site below 256), on a prover of its own (BT-mark
/// part 2 headroom).
#[verifier::spinoff_prover]
proof fn lemma_end_call_ok(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is GroupEnd,
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] inst_ok(p, l, j),
    ensures
        rec_ok(p, l, k),
        forall|j: int|
            0 <= j < p.insts@.len() && #[trigger] p.insts@[j] is Recurse ==> rec_ok(p, l, j) && 0 <= l.site[j] < 0x400,
{
    // BT-refu-wide: headroom only; with `inst_ok`'s `BackrefWide` arm
    // unfolded this proof takes less of its rlimit than folded.
    reveal(super::btrefw::refw_core);
    reveal(inst_ok);
    assert(inst_ok(p, l, k));
    assert forall|j: int| 0 <= j < p.insts@.len() && #[trigger] p.insts@[j] is Recurse implies rec_ok(p, l, j) && 0
        <= l.site[j] < 0x400 by {
        assert(inst_ok(p, l, j));
    }
}

// ---- Backtracking onto a recursion's mark ----

/// The resume template of a call's or a return's mark `Rec(y)` the
/// backtrack routine popped off `rest.push(..)` ([`rec_res_insns`]): a
/// charged step, then on backtracking, as `vm_back_cs`'s `Rec` arm.
pub(crate) proof fn lemma_rec_resume(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    d: Bm,
    rest: Seq<ChoiceC>,
    y: Config,
    f: nat,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        super::btnative::rel_nl(d, mem, p, l, v, rest),
        // BT-link S2: the frame's word 2, in x14, is the link of the
        // stack below it.
        l.rec ==> super::btlink::link_ok(d.m.x[14], d.fr, mem.frames, p, l, rest),
        regs_ok(d.m),
        0 <= y.pc < p.insts@.len(),
        p.insts@[y.pc] is Recurse || p.insts@[y.pc] is GroupEnd,
        0 <= l.site[y.pc] < nsites(l),
        d.m.pc == l.res[l.site[y.pc]],
        at_code(is, l.res[l.site[y.pc]], resume_insns(p, l, y.pc)),
        w32(d.m.x[8]) <= f,
    ensures
        way_ok(is, mem, p, l, v, d, w, back_t(p, l, v, mem, rest.push(ChoiceC::Rec(y)), f)),
        // Dropped: the reads of backtracking below it (BT-u-rec).
        way_reads(p, v, w, reads_back(p, v, rest.push(ChoiceC::Rec(y)), f)),
{
    let k = y.pc;
    let q = l.res[l.site[k]];
    let st = rest.push(ChoiceC::Rec(y));
    crate::vm::spec_csm::lemma_back_csm_unfold(p, l.ctx, v, mem.last, st, f);
    assert(st.drop_last() =~= rest);
    assert(st.last() == ChoiceC::Rec(y));
    reveal(resume_insns);
    let r = resume_insns(p, l, k);
    assert(r == rec_res_insns(l, q));
    assert(super::btsim::bt_code_u(is, p, l));
    assert(place(q));
    let ch = chg_insns(q, 1);
    let tl = seq![
        Insn::AddImm { d: 11, n: 14, imm: 0 },
        Insn::StrBlk { t: 11, k: blink(l) as u32 },
        b_to(q + 4, l.back),
    ];
    assert(r == ch + tl);
    lemma_at_code_split(is, q, ch, tl);
    let (j1, d1) = lemma_charge(is, d, mem, q, 1);
    if d1.m.pc == bail_pc() {
        return Way { j: j1, e: d1, nx: Nx::Bail };
    }
    vstd::arithmetic::div_mod::lemma_small_mod(d1.m.x[8] as nat, 0x1_0000_0000nat);
    lemma_core_regs(d, d1, mem, p, l, v, rest, rest);
    // The frame's aux word, in x14, back in the link's word.
    assert(super::btsim::inst_ok(p, l, k));
    super::btreccert::lemma_rec_lay(p, l, k);
    lemma_at(is, q + 2, tl, 0);
    lemma_s_addimm(is, d1, mem, 11, 14, 0);
    let d2 = exec_b(is, d1, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod(d1.m.x[14] as nat, m64() as nat);
    lemma_then(is, d, d1, d2, mem, j1, 1);
    lemma_core_regs(d1, d2, mem, p, l, v, rest, rest);
    lemma_at(is, q + 2, tl, 1);
    let d3 = super::btlink::lemma_s_link_str(is, d2, mem, p, l, v, rest, 11);
    assert(d3.blk[blink(l)] == d.m.x[14]);
    assert(rel_core(d3, mem, p, l, v, rest));
    lemma_then(is, d, d2, d3, mem, j1 + 1, 1);
    lemma_at(is, q + 2, tl, 2);
    lemma_s_b(is, d3, mem, l.back);
    let e = exec_b(is, d3, mem, 1)->0;
    lemma_then(is, d, d3, e, mem, j1 + 2, 1);
    let f1 = (f - 1) as nat;
    assert(f >= 1);
    assert(at_back(e, mem, p, l, v, rest, f1));
    lemma_reads_rec_back(p, v, rest, y, f);
    Way { j: j1 + 3, e, nx: Nx::Back(rest, f1) }
}

} // verus!
