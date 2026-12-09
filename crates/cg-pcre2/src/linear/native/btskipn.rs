//! `(*SKIP:NAME)` in native backtracking code (BT-skipname, #2232,
//! docs/design-verbs.md 3.3, verus/theorems/JIT1-bt-skipname.md).
//!
//! The names are known when the code is built, so the search needs no
//! string compare at run time: for each `(*SKIP:NAME)`, the sites of the
//! `(*MARK:NAME)`s whose names match up to their first NUL
//! (`spec::names_match`) are computed here ([`skip_sites_x`], a verified
//! loop over the layout's sites, [`sites_below`]). A frame's site is in
//! that set exactly when its choice point is a `(*MARK)`'s that
//! `spec::skip_search` stops at.
//!
//! The run the native relation stands for, `spec_csm::vm_run_csm`, steps
//! a `(*SKIP:NAME)` (its forward push, and backtracking onto it: the
//! search, answered where it found the mark, the attempt then skipping
//! to the mark's position), and `spec_csm::lemma_run_csm_start` gives it
//! as `spec::vm_run_cm` where it answers on a program with no lookaround
//! and no recursion (`spec_csm::sk_csm`). A search that finds nothing
//! goes on below the verb there only in a program with one skip name
//! (`spec::one_skip_name`, `vm::spec_csn`); native code takes that step
//! for a name no `(*MARK)` has (BT-skipname-ign, #2275, [`skipi_insns`])
//! and otherwise bails (status 2), the VM running the attempt
//! (design-verbs 2.5).

// Site indices are below 0x400 (`btsim::nsites`), instruction indices
// below 0x1000.
#![allow(clippy::cast_possible_truncation)]
use vstd::prelude::*;

use super::btenc::{B_AT, B_END};
#[cfg(verus_keep_ghost)]
use super::btnative::{
    Nx, Way, at_body, at_head, back_t, end_t, frame_enc, fw_l, lemma_body_code, lemma_charges,
    lemma_fw, lemma_moved_vars, rel_core, run_t, stack_enc, vanswer, way_ok,
};
#[cfg(verus_keep_ghost)]
use super::btrun::{
    lemma_at, lemma_charge, lemma_s, lemma_s_b, lemma_s_bc, lemma_s_cmp9, lemma_s_cmp21,
    lemma_s_cmpreg, lemma_s_frldr, lemma_s_ldr, lemma_s_str, lemma_then, place, regs_ok,
};
#[cfg(verus_keep_ghost)]
use super::btscope::lemma_vk_code;
#[cfg(verus_keep_ghost)]
use super::btsim::{
    BMem, Bm, BtLay, b_to, bail_pc, bc, body_insns, bt_code, chg_insns, data_at, exec_b, fsb_l,
    inst_ok, nomatch_pc, nsites, nv, push_insns, push_len, resume_insns, vcode, vend_insns,
    verb_insns,
};
use super::check::Cond;
#[cfg(verus_keep_ghost)]
use super::check::{Insn, Mach, m64, w32};
use super::op::{Op, Ops};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
use crate::vm::prog::{Inst, Program, Verb};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    AttemptView, ChoiceC, Config, Ended, SkipFound, VerbKind, c_len, lemma_c_len, local_item,
    look1_at, mark_only, moved, names_match, no_look, no_mark, no_recurse, no_skip_name,
    one_skip_name, recurse_inst, skip_named, skip_search, snap, state_inst, verb_kind_m,
};
use cg_pcre2_syntax::units::CodeUnit;

verus! {

// ---- Code with no `(*SKIP:NAME)` template ----

/// The programs whose code runs on the mark route (BT-skipname-nomark,
/// #2310): one with a mark-setting verb or a `(*SKIP:NAME)`, its answers
/// over the run with marks (`spec_skw::sk_wt`, `vm_run_cm`), from a
/// layout with the mark's words. A program with neither answers over the
/// run with static boundaries (`vm_run_cs`; `spec_csm::lemma_run_csm_cs`
/// needs both absent).
pub(crate) open spec fn mk<U>(p: Program<U>) -> bool {
    !no_mark(p) || !no_skip_name(p)
}

/// A program `spec::specified_cv` admits has no `(*SKIP:NAME)`
/// (`spec::verb_kind` gives a named verb none), so a mark-route program
/// with no mark-setting verb is none of the plain route's.
pub(crate) proof fn lemma_specified_cv_no_skip<U>(p: Program<U>)
    requires
        crate::vm::spec::specified_cv(p),
    ensures
        no_skip_name(p),
{
    assert forall|k: int| 0 <= k < p.insts@.len() implies #[trigger] skip_named(p, k) is None by {
        crate::vm::spec::lemma_specified_cv_at(p, k);
    }
}

/// A layout with no mark's words takes no `(*SKIP:NAME)`
/// ([`skipn_ok`] needs `l.mark`).
pub(crate) proof fn lemma_unmarked_no_skip(p: Program<u8>, l: BtLay)
    requires
        forall|k: int| 0 <= k < p.insts@.len() ==> #[trigger] inst_ok(p, l, k),
        !l.mark,
    ensures
        no_skip_name(p),
{
    assert forall|k: int| 0 <= k < p.insts@.len() implies #[trigger] skip_named(p, k) is None by {
        reveal(inst_ok);
        assert(inst_ok(p, l, k));
    }
}

/// Whether `p` has no lookaround's start (`spec::no_look`).
pub(crate) fn no_look_x<U>(p: &Program<U>) -> (r: bool)
    ensures
        r == no_look(*p),
{
    let mut k = 0;
    while k < p.insts.len()
        invariant
            k <= p.insts@.len(),
            forall|j: int| 0 <= j < k ==> !(#[trigger] p.insts@[j] is LookStart),
        decreases p.insts@.len() - k,
    {
        if matches!(p.insts[k], Inst::LookStart { .. }) {
            return false;
        }
        k += 1;
    }
    true
}

/// [`skipn_ok`], checked from the layout (BT-skipname): the program's
/// clauses are loops over it, run once for each `(*SKIP:NAME)`.
pub(crate) fn skipn_ok_x(p: &Program<u8>, l: &super::btvalidate::BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
    ensures
        r == skipn_ok(*p, l.lay(), k as int),
{
    let ghost lay = l.lay();
    let n = p.insts.len();
    let named = match p.insts[k] {
        Inst::Verb { verb: Verb::Skip, name: Some(nm) } => (nm as usize) < p.verb_names.len(),
        _ => false,
    };
    let site = l.site[k];
    assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
    if !(k + 1 < n && named && l.verbs && l.mark && l.ctx.len() == n && site != u32::MAX && (site as usize)
        < l.sitek.len()) {
        return false;
    }
    if !no_look_x(p) {
        return false;
    }
    let rec = super::btrecurse::has_rec_x(p);
    if rec && !(l.c0 <= l.e0 && l.e0 < l.m0 && l.m0 <= 255 && (l.m0 as usize) <= l.sitek.len()) {
        return false;
    }
    assert(lay.dw[k as int] == l.dw@[k as int] as int);
    proof {
        lemma_vk_code(Some(VerbKind::Skip));
    }
    if !super::btvalidate::data_at_x(l, l.dw[k], 0x8000_0000_0000_0003u64) {
        return false;
    }
    // #2246: a name no `(*MARK)` of the layout has stays on the VM, unless
    // every `(*SKIP:NAME)` names one mark and no `(*SKIP)` is unnamed
    // (BT-skipname-ign, #2275, [`no_plain_skip`]).
    let nm: u32 = match p.insts[k] {
        Inst::Verb { name: Some(n), .. } => n,
        _ => 0,
    };
    assert(skip_named(*p, k as int) == Some(nm));
    let ss = skip_sites_x(p, &l.sitek, nm);
    proof {
        assert(lay.sitek == l.sitek@.map_values(|h: usize| h as int));
        lemma_sites_below(*p, lay.sitek, nm, nsites(lay));
        assert(ss@.map_values(|s: u32| s as int).len() == ss@.len());
        reveal(skip_marked);
        if ss@.len() > 0 {
            assert(skip_site(*p, lay.sitek, nm, skip_sites(*p, lay, nm)[0]));
        } else {
            assert forall|t: int| !skip_site(*p, lay.sitek, nm, t) by {
                if skip_site(*p, lay.sitek, nm, t) {
                    assert(skip_sites(*p, lay, nm).contains(t));
                }
            }
        }
    }
    ss.len() > 0 || one_name_x(p, Ghost(k as int), nm) && no_plain_skip_x(p)
}

/// [`no_plain_skip`].
fn no_plain_skip_x(p: &Program<u8>) -> (r: bool)
    ensures
        r == no_plain_skip(*p),
{
    let n = p.insts.len();
    let mut j: usize = 0;
    while j < n
        invariant
            n == p.insts@.len(),
            j <= n,
            forall|i: int| 0 <= i < j ==> !#[trigger] plain_skip_at(*p, i),
        decreases n - j,
    {
        if matches!(p.insts[j], Inst::Verb { verb: Verb::Skip, name: None }) {
            assert(plain_skip_at(*p, j as int));
            return false;
        }
        j += 1;
    }
    true
}

/// Whether every `(*SKIP:NAME)` of `p` names the mark the one at `k`
/// (named `nm`) names: `spec::one_skip_name` (BT-skipname-ign, #2275).
pub(crate) fn one_name_x(p: &Program<u8>, Ghost(k): Ghost<int>, nm: u32) -> (r: bool)
    requires
        skip_named(*p, k) == Some(nm),
        (nm as int) < p.verb_names@.len(),
    ensures
        r == one_skip_name(*p),
{
    let n = p.insts.len();
    let mut j: usize = 0;
    while j < n
        invariant
            n == p.insts@.len(),
            j <= n,
            skip_named(*p, k) == Some(nm),
            (nm as int) < p.verb_names@.len(),
            forall|i: int| 0 <= i < j && #[trigger] skip_named(*p, i) is Some ==> names_match(*p, nm, skip_named(*p, i)->0),
        decreases n - j,
    {
        if let Inst::Verb { verb: Verb::Skip, name: Some(m) } = p.insts[j] {
            assert(skip_named(*p, j as int) == Some(m));
            if !((m as usize) < p.verb_names.len() && names_match_x(p, nm, m)) {
                assert(!names_match(*p, nm, m));
                assert(!one_skip_name(*p)) by {
                    assert(skip_named(*p, k) is Some && skip_named(*p, j as int) is Some);
                }
                return false;
            }
        }
        j += 1;
    }
    assert forall|a: int, b: int|
        #[trigger] skip_named(*p, a) is Some && #[trigger] skip_named(*p, b) is Some implies names_match(
            *p,
            skip_named(*p, a)->0,
            skip_named(*p, b)->0,
        ) by {
        assert(names_match(*p, nm, skip_named(*p, a)->0));
        assert(names_match(*p, nm, skip_named(*p, b)->0));
    }
    true
}

/// Appends [`sdisp_insns`] for the sites `ss` from `pc` to `out`: one
/// compare and branch to `found` for each (headroom only: the loop of
/// [`skipn_res_b`], on a prover of its own).
#[verifier::spinoff_prover]
fn sdisp_b(out: &mut Ops, ss: &Vec<u32>, pc: usize, found: usize)
    requires
        ss@.len() <= 1023,
        pc < 0x0800_0200,
        found < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + sdisp_insns(pc as int, ss@.map_values(|s: u32| s as int), 0, found as int),
{
    let ghost s2 = out@;
    let ghost sv = ss@.map_values(|s: u32| s as int);
    let m = ss.len();
    let mut i: usize = 0;
    while i < m
        invariant
            i <= m == ss@.len() <= 1023,
            pc < 0x0800_0200,
            found < 0x4000_0000,
            sv == ss@.map_values(|s: u32| s as int),
            out.low(),
            out@ + sdisp_insns(pc + 2 * i, sv, i as int, found as int) =~= s2 + sdisp_insns(
                pc as int,
                sv,
                0,
                found as int,
            ),
        decreases m - i,
    {
        let ghost o0 = out@;
        assert(sdisp_insns(pc + 2 * i, sv, i as int, found as int) == seq![
            Insn::CmpImm { n: 9, imm: sv[i as int] as u32 },
            bc(pc + 2 * i + 1, Cond::Eq, found as int),
        ] + sdisp_insns(pc + 2 * i + 2, sv, i as int + 1, found as int));
        assert(sv[i as int] as u32 == ss@[i as int]);
        out.push(Op::CmpWImm { n: 9, imm: ss[i] });
        out.push(super::btvalidate::bc_x(pc + 2 * i + 1, Cond::Eq, found));
        assert(out@ =~= o0 + seq![
            Insn::CmpImm { n: 9, imm: sv[i as int] as u32 },
            bc(pc + 2 * i + 1, Cond::Eq, found as int),
        ]);
        i += 1;
    }
    assert(sdisp_insns(pc + 2 * m, sv, m as int, found as int) == Seq::<Insn>::empty());
    assert(out@ =~= s2 + sdisp_insns(pc as int, sv, 0, found as int));
}

/// Appends [`sscan_insns`] at `q + 2` for the sites `ss` to `out`
/// (headroom only: [`skipn_res_b`]'s scan, on a prover of its own).
#[verifier::spinoff_prover]
fn sscan_b(out: &mut Ops, l: &super::btvalidate::BtLayout, ss: &Vec<u32>, q: usize)
    requires
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        ss@.len() <= 1023,
        q < 0x0800_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + sscan_insns(q + 2, l.lay(), ss@.map_values(|s: u32| s as int)),
{
    let ghost lay = l.lay();
    let ghost s1 = out@;
    let ghost sv = ss@.map_values(|s: u32| s as int);
    let m = ss.len();
    let nv = super::btvalidate::nv_x(l);
    out.push(Op::SubImm { d: 16, n: 6, imm: 8 * (4 + nv) });
    out.push(Op::CmpReg { n: 16, m: 4 });
    out.push(super::btvalidate::bc_x(q + 4, Cond::Lo, 4));
    out.push(Op::Mov { d: 6, s: 16 });
    out.push(Op::LoadFrame { t: 9, k: 0 });
    let ghost s2 = out@;
    let found = q + 8 + 2 * m;
    sdisp_b(out, ss, q + 7, found);
    assert(out@ == s2 + sdisp_insns(q as int + 7, sv, 0, found as int));
    out.push(super::btvalidate::b_to_x(q + 7 + 2 * m, q + 2));
    assert(out@ =~= s1 + sscan_insns(q + 2, lay, sv));
}

/// Appends [`sscanr_insns`] at `q + 2` for the sites `ss` to `out`
/// (BT-skipname-rec, #2329; headroom only, on a prover of its own).
#[verifier::spinoff_prover]
fn sscanr_b(out: &mut Ops, l: &super::btvalidate::BtLayout, ss: &Vec<u32>, q: usize)
    requires
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        1 <= l.m0,
        ss@.len() <= 1023,
        q < 0x0800_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + sscanr_insns(q + 2, l.lay(), ss@.map_values(|s: u32| s as int)),
{
    let ghost lay = l.lay();
    let ghost s1 = out@;
    let ghost sv = ss@.map_values(|s: u32| s as int);
    let m = ss.len();
    let nv = super::btvalidate::nv_x(l);
    out.push(Op::SubImm { d: 16, n: 6, imm: 8 * (4 + nv) });
    out.push(Op::CmpReg { n: 16, m: 4 });
    out.push(super::btvalidate::bc_x(q + 4, Cond::Lo, 4));
    out.push(Op::Mov { d: 6, s: 16 });
    out.push(Op::LoadFrame { t: 9, k: 0 });
    out.push(Op::CmpWImm { n: 9, imm: l.c0 });
    out.push(super::btvalidate::bc_x(q + 8, Cond::Lo, q + 11));
    out.push(Op::CmpWImm { n: 9, imm: l.m0 - 1 });
    out.push(super::btvalidate::bc_x(q + 10, Cond::Ls, 4));
    let ghost s2 = out@;
    let found = q + 12 + 2 * m;
    sdisp_b(out, ss, q + 11, found);
    assert(out@ == s2 + sdisp_insns(q as int + 11, sv, 0, found as int));
    out.push(super::btvalidate::b_to_x(q + 11 + 2 * m, q + 2));
    assert(out@ =~= s1 + sscanr_insns(q + 2, lay, sv));
}

/// Appends [`skipir_insns`] past its charge at `q + 2` to `out`
/// (BT-skipname-ign-rec, #2444; headroom only, on a prover of its own).
#[verifier::spinoff_prover]
fn skipir_b(out: &mut Ops, l: &super::btvalidate::BtLayout, q: usize)
    requires
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        1 <= l.m0,
        q < 0x0800_0000,
        l.back < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + skipir_scan(l.lay(), q as int),
{
    let ghost lay = l.lay();
    let ghost s1 = out@;
    let nv = super::btvalidate::nv_x(l);
    out.push(Op::SubImm { d: 16, n: 6, imm: 8 * (4 + nv) });
    out.push(Op::CmpReg { n: 16, m: 4 });
    out.push(super::btvalidate::bc_x(q + 4, Cond::Lo, l.back));
    out.push(Op::LoadFrame { t: 9, k: 0 });
    out.push(Op::CmpWImm { n: 9, imm: l.c0 });
    out.push(super::btvalidate::bc_x(q + 7, Cond::Lo, q + 10));
    out.push(Op::CmpWImm { n: 9, imm: l.m0 - 1 });
    out.push(super::btvalidate::bc_x(q + 9, Cond::Ls, 4));
    out.push(Op::ChargeCalls { imm: 1 });
    out.push(super::btvalidate::bc_x(q + 11, Cond::Lo, 4));
    out.push(Op::CmpReg { n: 16, m: 4 });
    out.push(super::btvalidate::bc_x(q + 13, Cond::Ls, l.back));
    out.push(Op::CmpReg { n: 16, m: 7 });
    out.push(super::btvalidate::bc_x(q + 15, Cond::Hi, 4));
    out.push(Op::FrameAlign);
    out.push(super::btvalidate::cbx_x(q + 17, 9, true, 4));
    out.push(Op::SubImm { d: 16, n: 16, imm: 8 * (4 + nv) });
    out.push(Op::CmpReg { n: 16, m: 4 });
    out.push(super::btvalidate::bc_x(q + 20, Cond::Lo, 4));
    out.push(super::btvalidate::b_to_x(q + 21, q + 5));
    assert(out@ =~= s1 + skipir_scan(lay, q as int));
}

/// The charge then [`skips_scan`] is [`skips_insns`] ([`skipn_res_b`]'s
/// arm, headroom only).
proof fn lemma_skips_b_is(start: Seq<Insn>, o: Seq<Insn>, l: BtLay, q: int, ss: Seq<int>)
    requires
        o == start + chg_insns(q, 1) + skips_scan(l, q, ss),
    ensures
        o == start + skips_insns(l, q, ss),
{
    reveal(skips_insns);
    assert(o =~= start + skips_insns(l, q, ss));
}

/// Appends [`skips_scan`] at `q + 2` for the sites `ss` to `out`
/// (BT-skipname-hid, #2471; headroom only, on a prover of its own).
#[verifier::spinoff_prover]
fn skips_b(out: &mut Ops, l: &super::btvalidate::BtLayout, ss: &Vec<u32>, q: usize)
    requires
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        ss@.len() <= 1023,
        q < 0x0800_0000,
        l.back < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + skips_scan(l.lay(), q as int, ss@.map_values(|s: u32| s as int)),
{
    let ghost lay = l.lay();
    let ghost s1 = out@;
    let ghost sv = ss@.map_values(|s: u32| s as int);
    let m = ss.len();
    let nv = super::btvalidate::nv_x(l);
    out.push(Op::SubImm { d: 16, n: 6, imm: 8 * (4 + nv) });
    out.push(Op::CmpReg { n: 16, m: 4 });
    out.push(super::btvalidate::bc_x(q + 4, Cond::Lo, l.back));
    out.push(Op::LoadFrame { t: 9, k: 0 });
    let ghost s2 = out@;
    sdisp_b(out, ss, q + 6, 4);
    assert(out@ == s2 + sdisp_insns(q as int + 6, sv, 0, bail_pc()));
    let r = q + 6 + 2 * m;
    let ghost s3 = out@;
    out.push(Op::ChargeCalls { imm: 1 });
    out.push(super::btvalidate::bc_x(r + 1, Cond::Lo, 4));
    out.push(Op::CmpReg { n: 16, m: 4 });
    out.push(super::btvalidate::bc_x(r + 3, Cond::Ls, l.back));
    out.push(Op::CmpReg { n: 16, m: 7 });
    out.push(super::btvalidate::bc_x(r + 5, Cond::Hi, 4));
    out.push(Op::FrameAlign);
    out.push(super::btvalidate::cbx_x(r + 7, 9, true, 4));
    out.push(Op::SubImm { d: 16, n: 16, imm: 8 * (4 + nv) });
    out.push(Op::CmpReg { n: 16, m: 4 });
    out.push(super::btvalidate::bc_x(r + 10, Cond::Lo, 4));
    out.push(super::btvalidate::b_to_x(r + 11, q + 5));
    assert(out@ =~= s3 + skips_tail(lay, r as int, q as int));
    assert(out@ =~= s1 + skips_scan(lay, q as int, sv));
}

/// Appends [`skipn_res_insns`]' recursion arm past its charge at `q + 2`
/// to `out` (BT-skipname-rec, #2329; headroom only, on a prover of its
/// own): the scan, the bound and the cut.
#[verifier::spinoff_prover]
fn skipnr_b(out: &mut Ops, l: &super::btvalidate::BtLayout, ss: &Vec<u32>, q: usize, dw: u32)
    requires
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        1 <= l.m0,
        ss@.len() <= 1023,
        q < 0x0800_0000,
        l.back < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + sscanr_insns(q + 2, l.lay(), ss@.map_values(|s: u32| s as int)) + sguard_insns(
            q + 12 + 2 * ss@.len(),
        ) + super::btsim::vrec_insns(q + 15 + 2 * ss@.len(), l.lay(), true, dw as int),
{
    let ghost lay = l.lay();
    let ghost sv = ss@.map_values(|s: u32| s as int);
    let ghost r0 = out@;
    let m = ss.len();
    sscanr_b(out, l, ss, q);
    let ghost r2 = out@;
    out.push(Op::LoadFrame { t: 2, k: 1 });
    out.push(Op::CmpPosLen);
    out.push(super::btvalidate::bc_x(q + 14 + 2 * m, Cond::Hi, 4));
    assert(out@ =~= r2 + sguard_insns(q + 12 + 2 * m));
    let ghost r3 = out@;
    svrec_b(out, l, q + 15 + 2 * m, dw);
    assert(out@ =~= r0 + sscanr_insns(q + 2, lay, sv) + sguard_insns(q + 12 + 2 * m) + super::btsim::vrec_insns(
        q + 15 + 2 * m,
        lay,
        true,
        dw as int,
    ));
}

/// Appends `btsim::vrec_insns` at `q` with `(*SKIP)`'s end, its data
/// word `dw`, to `out` (BT-skipname-rec, #2329), as
/// `btvalidate::resume_b`'s BT-recurse-v arm.
fn svrec_b(out: &mut Ops, l: &super::btvalidate::BtLayout, q: usize, dw: u32)
    requires
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        1 <= l.m0,
        q < 0x0801_0000,
        l.back < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + super::btsim::vrec_insns(q as int, l.lay(), true, dw as int),
{
    let ghost lay = l.lay();
    let ghost s1 = out@;
    out.push(Op::LoadBlk { t: 15, k: super::btenc::B_ZERO });
    out.push(Op::LoadBlk { t: 14, k: super::btenc::B_ZERO });
    out.push(Op::SubImm { d: 14, n: 14, imm: 1 });
    assert(out@ =~= s1 + super::btsim::vlv_insns());
    super::btrecurse::round_b(out, l, q + 3, q + 25);
    let nv = super::btvalidate::nv_x(l);
    out.push(Op::AddImm { d: 16, n: 6, imm: 8 * (4 + nv) });
    out.push(Op::CmpReg { n: 16, m: 7 });
    out.push(super::btvalidate::bc_x(q + 22, Cond::Hi, 4));
    out.push(Op::Mov { d: 6, s: 16 });
    out.push(super::btvalidate::b_to_x(q + 24, l.back));
    out.push(Op::StoreBlk { t: 2, k: B_END });
    out.push(Op::LoadBlk { t: 11, k: dw });
    out.push(Op::StoreBlk { t: 11, k: B_AT });
    out.push(super::btvalidate::b_to_x(q + 28, 2));
    assert(out@ =~= s1 + super::btsim::vrec_insns(q as int, lay, true, dw as int));
}

/// Appends [`skipn_res_insns`] for the `(*SKIP:NAME)` at `k` at `q` to
/// `out` (`btvalidate::resume_b`'s verb arm): the sites from
/// [`skip_sites_x`], one compare and branch for each.
#[verifier::spinoff_prover]
pub(crate) fn skipn_res_b(out: &mut Ops, p: &Program<u8>, l: &super::btvalidate::BtLayout, k: usize, q: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        skipn_ok(*p, l.lay(), k as int),
        q < 0x0800_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + skipn_res_insns(*p, l.lay(), k as int, q as int),
{
    let ghost lay = l.lay();
    let ghost start = old(out)@;
    let nm: u32 = match p.insts[k] {
        Inst::Verb { name: Some(n), .. } => n,
        _ => 0,
    };
    assert(skip_named(*p, k as int) == Some(nm));
    let ss = skip_sites_x(p, &l.sitek, nm);
    let ghost sv = ss@.map_values(|s: u32| s as int);
    assert(lay.sitek == l.sitek@.map_values(|h: usize| h as int));
    assert(sv == skipn_sites(*p, lay, k as int));
    proof {
        lemma_sites_below(*p, lay.sitek, nm, nsites(lay));
    }
    let m = ss.len();
    assert(m <= 1023);
    super::btvalidate::chg_b(out, q, 1);
    if m == 0 && super::btrecurse::has_rec_x(p) {
        // BT-skipname-ign-rec (#2444): no site, beside recursion; the
        // scan for a call's or a return's frame.
        proof {
            reveal(rec_bounds);
        }
        skipir_b(out, l, q);
        assert(out@ =~= start + skipir_insns(lay, q as int));
        proof {
            lemma_skipn_res_arms(*p, lay, k as int, q as int);
        }
        assert(out@ =~= start + skipn_res_insns(*p, lay, k as int, q as int));
        return;
    }
    if m == 0 {
        // BT-skipname-ign: no site, on to the backtrack routine.
        out.push(super::btvalidate::b_to_x(q + 2, l.back));
        proof {
            lemma_skipn_res_arms(*p, lay, k as int, q as int);
        }
        assert(out@ =~= start + skipn_res_insns(*p, lay, k as int, q as int));
        return;
    }
    if super::btrecurse::has_rec_x(p) {
        // BT-skipname-rec (#2329): the scan bails at a recursion's frame,
        // and at the mark the cut is BT-recurse-v's.
        proof {
            reveal(rec_bounds);
        }
        skipnr_b(out, l, &ss, q, l.dw[k]);
        assert(lay.dw[k as int] == l.dw@[k as int] as int);
        proof {
            lemma_skipn_res_arms(*p, lay, k as int, q as int);
        }
        assert(out@ =~= start + skipn_res_insns(*p, lay, k as int, q as int));
        return;
    }
    if !l.bail && hid_x(p) {
        // BT-skipname-hid (#2471): the scan that bails at a site in the
        // set and goes on to the backtrack routine with no frame left.
        skips_b(out, l, &ss, q);
        proof {
            lemma_skips_b_is(start, out@, lay, q as int, sv);
            lemma_skipn_res_hid(*p, lay, k as int, q as int);
        }
        return;
    }
    let ghost s1 = out@;
    sscan_b(out, l, &ss, q);
    assert(out@ == s1 + sscan_insns(q + 2, lay, sv));
    let ghost s25 = out@;
    out.push(Op::LoadFrame { t: 2, k: 1 });
    out.push(Op::CmpPosLen);
    out.push(super::btvalidate::bc_x(q + 10 + 2 * m, Cond::Hi, 4));
    assert(out@ =~= s25 + sguard_insns(q + 8 + 2 * m));
    let ghost s3 = out@;
    let dw = l.dw[k];
    let at = q + 11 + 2 * m;
    out.push(Op::StoreBlk { t: 2, k: B_END });
    out.push(Op::LoadBlk { t: 11, k: dw });
    out.push(Op::StoreBlk { t: 11, k: B_AT });
    out.push(super::btvalidate::b_to_x(at + 3, 2));
    assert(lay.dw[k as int] == dw as int);
    assert(out@ =~= s3 + vend_insns(at as int, true, lay.dw[k as int]));
    proof {
        lemma_skipn_res_arms(*p, lay, k as int, q as int);
    }
    assert(out@ =~= start + skipn_res_insns(*p, lay, k as int, q as int));
}

/// [`skipn_res_insns`]' two arms, for [`skipn_res_b`] (headroom only: it
/// does not reveal the template).
pub(crate) proof fn lemma_skipn_res_arms(p: Program<u8>, l: BtLay, k: int, q: int)
    ensures
        ({
            let ss = skipn_sites(p, l, k);
            &&& ss.len() == 0 && no_recurse(p) ==> skipn_res_insns(p, l, k, q) == skipi_insns(l, q)
            &&& ss.len() == 0 && !no_recurse(p) ==> skipn_res_insns(p, l, k, q) == skipir_insns(l, q)
            &&& ss.len() > 0 && !no_recurse(p) ==> skipn_res_insns(p, l, k, q) == chg_insns(q, 1) + sscanr_insns(
                q + 2,
                l,
                ss,
            ) + sguard_insns(q + 12 + 2 * ss.len()) + super::btsim::vrec_insns(q + 15 + 2 * ss.len(), l, true, l.dw[k])
            &&& ss.len() > 0 && hid_route(p, l) ==> skipn_res_insns(p, l, k, q) == skips_insns(l, q, ss)
            &&& ss.len() > 0 && no_recurse(p) && !hid_route(p, l) ==> skipn_res_insns(p, l, k, q) == chg_insns(q, 1) + sscan_insns(q + 2, l, ss) + sguard_insns(
                q + 8 + 2 * ss.len(),
            ) + vend_insns(q + 11 + 2 * ss.len(), true, l.dw[k])
        }),
{
    reveal(skipn_res_insns);
}

/// [`lemma_skipn_res_arms`]' BT-skipname-hid arm alone (#2471), so that
/// `skipn_res_b`'s arm carries no other arm's words.
pub(crate) proof fn lemma_skipn_res_hid(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        skipn_sites(p, l, k).len() > 0,
        hid_route(p, l),
    ensures
        skipn_res_insns(p, l, k, q) == skips_insns(l, q, skipn_sites(p, l, k)),
{
    reveal(skipn_res_insns);
}

/// Whether the instruction at `k` is a `(*SKIP:NAME)`
/// (`spec::skip_named`).
pub(crate) fn skip_named_x<U>(p: &Program<U>, k: usize) -> (r: bool)
    ensures
        r == (skip_named(*p, k as int) is Some),
{
    k < p.insts.len() && matches!(p.insts[k], Inst::Verb { verb: Verb::Skip, name: Some(_) })
}

/// Whether `p` has a `(*SKIP:NAME)` (`spec::no_skip_name`), for
/// `vm::bt::bt_scan` after its loop.
pub(crate) fn any_skip_named_x<U>(p: &Program<U>) -> (r: bool)
    ensures
        r == !crate::vm::spec::no_skip_name(*p),
{
    let mut i = 0;
    while i < p.insts.len()
        invariant
            i <= p.insts@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] skip_named(*p, j) is None,
        decreases p.insts@.len() - i,
    {
        if skip_named_x(p, i) {
            return true;
        }
        i += 1;
    }
    false
}

// ---- The gate on an attempt upstream never re-runs ----
//
// In an attempt upstream never re-runs (`MatchState::no_rerun`), a
// search that finds no mark ends the attempt with no match
// (`verbs::skip_name`), not the ignore the ignore template
// ([`skipi_insns`]) takes. So `vm::bt::attempt_in` leaves such an attempt
// to the VM when the code may have that template (#2295): when some
// `(*SKIP:NAME)` has no site of a `(*MARK)` of the very same name in the
// plan's layout ([`skips_marked`], found once by [`ign_x`] when the code
// is built). A name that matches a mark's only up to a NUL counts as
// unmarked here, so such a program's attempt is the VM's too. Code of a
// program the gate lets through takes no ignore step: a backtrack onto
// a `(*SKIP:NAME)`'s frame bails or ends the attempt at the mark its
// search found ([`lemma_nr_resume`], BT-skipname-nr, #2309).

/// The names `a` and `b` of `p`'s table are the same units. Unlike
/// `spec::names_match` it reads no unit's value, so a type invariant over
/// a program of any unit can state it.
pub(crate) open spec fn same_name<U>(p: Program<U>, a: u32, b: u32) -> bool {
    &&& (a as int) < p.verb_names@.len()
    &&& (b as int) < p.verb_names@.len()
    &&& p.verb_names@[a as int]@ == p.verb_names@[b as int]@
}

/// The site `t` of `sitek` is a `(*MARK)`'s named `nm` ([`same_name`]).
pub(crate) open spec fn marked_at<U>(p: Program<U>, sitek: Seq<int>, nm: u32, t: int) -> bool {
    &&& 0 <= t < sitek.len()
    &&& mark_only(p, sitek[t]) is Some
    &&& same_name(p, mark_only(p, sitek[t])->0, nm)
}

/// Some site of `sitek` is a `(*MARK)`'s named `nm` ([`marked_at`]).
pub(crate) open spec fn marked_in<U>(p: Program<U>, sitek: Seq<int>, nm: u32) -> bool {
    exists|t: int| #[trigger] marked_at(p, sitek, nm, t)
}

/// Every `(*SKIP:NAME)` of `p` has a site in `sitek` of a `(*MARK)` of
/// its name ([`marked_in`]): code laid out with `sitek` has no ignore
/// template ([`lemma_marked_no_ign`]). `vm::bt::Bt`'s invariant holds it
/// of the plan's layout where `Bt::skipn` is false (#2295).
pub(crate) closed spec fn skips_marked<U>(p: Program<U>, sitek: Seq<int>) -> bool {
    forall|k: int| #[trigger] skip_named(p, k) is Some ==> marked_in(p, sitek, skip_named(p, k)->0)
}

/// Every `(*SKIP:NAME)` of `p` has a `(*MARK)` of its name in `p`
/// ([`same_name`]), and `p` is not one whose code has BT-skipname-hid's
/// template (#2471, [`hid_on`]), which ignores a search that finds
/// nothing: what `vm::bt::attempt_in` ensures of an attempt upstream
/// never re-runs that native code answers (#2295). Code proved of such a
/// program has no ignore template ([`lemma_named_no_ign`]).
pub(crate) closed spec fn skips_named_marks<U>(p: Program<U>) -> bool {
    &&& forall|k: int| #[trigger] skip_named(p, k) is Some ==> exists|j: int| #[trigger] mark_only(p, j) is Some && same_name(
        p,
        mark_only(p, j)->0,
        skip_named(p, k)->0,
    )
    &&& !hid_on(p)
}

/// A program whose code has BT-skipname-hid's template (#2471): [`hid_of`]
/// outside UTF mode, with no recursion. With a mark, [`hid_route`] holds
/// of its layout exactly then: a UTF mark program has the bail class
/// (`btsim::mark_lay`), and keeps the scan.
pub(crate) open spec fn hid_on<U>(p: Program<U>) -> bool {
    hid_of(p.insts@) && !p.utf && crate::vm::spec::no_recurse(p)
}

/// [`skips_named_marks`] leaves out BT-skipname-hid's template (#2471).
pub(crate) proof fn lemma_named_not_hid<U>(p: Program<U>)
    requires
        skips_named_marks(p),
    ensures
        !hid_on(p),
{
}

/// The code laid out with `sitek` has no ignore template, and every
/// `(*SKIP:NAME)` of `p` has a `(*MARK)` of its name: `vm::bt::Bt`'s
/// invariant where `Bt::skipn` is false (#2295), which [`ign_x`] gives.
pub(crate) open spec fn no_ign<U>(p: Program<U>, sitek: Seq<int>) -> bool {
    skips_marked(p, sitek) && skips_named_marks(p)
}

/// [`skips_marked`] of any layout's sites gives [`skips_named_marks`].
pub(crate) proof fn lemma_marked_named<U>(p: Program<U>, sitek: Seq<int>)
    requires
        skips_marked(p, sitek),
        !hid_on(p),
    ensures
        skips_named_marks(p),
{
    assert forall|k: int| #[trigger] skip_named(p, k) is Some implies exists|j: int| #[trigger] mark_only(p, j) is Some
        && same_name(p, mark_only(p, j)->0, skip_named(p, k)->0) by {
        let t = choose|t: int| #[trigger] marked_at(p, sitek, skip_named(p, k)->0, t);
        let j = sitek[t];
        assert(mark_only(p, j) is Some && same_name(p, mark_only(p, j)->0, skip_named(p, k)->0));
    }
}

/// The code laid out with `l` has no ignore template (BT-skipname-nr,
/// #2309): every `(*SKIP:NAME)`'s site set is non-empty, so its resume
/// template is the scan ([`skipn_res_insns`]), never [`skipi_insns`].
pub(crate) open spec fn scans(p: Program<u8>, l: BtLay) -> bool {
    forall|k: int| #[trigger] skip_named(p, k) is Some ==> skipn_sites(p, l, k).len() > 0
}

/// Code of a program with [`skips_named_marks`] has no ignore template
/// ([`scans`]): every `(*SKIP:NAME)`'s site set is non-empty, as each
/// `(*MARK)` has its site (`btsim::verb_ok`) and the site's instruction
/// is the mark.
pub(crate) proof fn lemma_named_no_ign(is: Seq<Insn>, p: Program<u8>, l: BtLay)
    requires
        bt_code(is, p, l),
        skips_named_marks(p),
    ensures
        scans(p, l),
{
    assert forall|k: int| #[trigger] skip_named(p, k) is Some implies skipn_sites(p, l, k).len() > 0 by {
        let nm = skip_named(p, k)->0;
        let j = choose|j: int| #[trigger] mark_only(p, j) is Some && same_name(p, mark_only(p, j)->0, nm);
        let m = mark_only(p, j)->0;
        reveal(inst_ok);
        assert(inst_ok(p, l, j));
        assert(!crate::vm::spec::accept_at(p, j));
        assert(skip_named(p, j) is None);
        let s = l.site[j];
        assert(0 <= s < nsites(l));
        assert(l.sitek[s] == j);
        assert(names_match(p, m, nm));
        assert(skip_site(p, l.sitek, nm, s));
        lemma_sites_below(p, l.sitek, nm, nsites(l));
        assert(sites_below(p, l.sitek, nm, nsites(l)).contains(s));
    }
}

/// [`skips_marked`] of a layout's sites gives [`skip_marked`] of each
/// `(*SKIP:NAME)`'s name: the code laid out with it has no ignore
/// template ([`skipn_ok`] takes each by its first disjunct).
pub(crate) proof fn lemma_marked_no_ign(p: Program<u8>, l: BtLay)
    requires
        skips_marked(p, l.sitek),
    ensures
        forall|k: int| #[trigger] skip_named(p, k) is Some ==> skip_marked(p, l.sitek, skip_named(p, k)->0),
{
    reveal(skip_marked);
    assert forall|k: int| #[trigger] skip_named(p, k) is Some implies skip_marked(p, l.sitek, skip_named(p, k)->0) by {
        let nm = skip_named(p, k)->0;
        let t = choose|t: int| #[trigger] marked_at(p, l.sitek, nm, t);
        assert(names_match(p, mark_only(p, l.sitek[t])->0, nm));
        assert(skip_site(p, l.sitek, nm, t));
    }
}

/// [`skips_marked`] of a layout's sites gives [`scans`]: each
/// `(*SKIP:NAME)`'s name has a site ([`lemma_marked_no_ign`]), which its
/// site set holds.
pub(crate) proof fn lemma_marked_scans(p: Program<u8>, l: BtLay)
    requires
        skips_marked(p, l.sitek),
    ensures
        scans(p, l),
{
    lemma_marked_no_ign(p, l);
    reveal(skip_marked);
    assert forall|k: int| #[trigger] skip_named(p, k) is Some implies skipn_sites(p, l, k).len() > 0 by {
        let nm = skip_named(p, k)->0;
        assert(skip_marked(p, l.sitek, nm));
        let t = choose|t: int| skip_site(p, l.sitek, nm, t);
        lemma_sites_below(p, l.sitek, nm, nsites(l));
        assert(sites_below(p, l.sitek, nm, nsites(l)).contains(t));
    }
}

/// Whether the names `a` and `b` of `p`'s table are the same units
/// ([`same_name`]).
fn same_name_x<U: CodeUnit>(p: &Program<U>, a: u32, b: u32) -> (r: bool)
    ensures
        r == same_name(*p, a, b),
{
    if a as usize >= p.verb_names.len() || b as usize >= p.verb_names.len() {
        return false;
    }
    let na = &p.verb_names[a as usize];
    let nb = &p.verb_names[b as usize];
    if na.len() != nb.len() {
        return false;
    }
    proof {
        U::lemma_eq_spec();
    }
    let mut i: usize = 0;
    while i < na.len()
        invariant
            na@.len() == nb@.len(),
            i <= na@.len(),
            na@ == p.verb_names@[a as int]@,
            nb@ == p.verb_names@[b as int]@,
            (a as int) < p.verb_names@.len(),
            (b as int) < p.verb_names@.len(),
            forall|j: int| 0 <= j < i ==> na@[j] == nb@[j],
            <U as vstd::std_specs::cmp::PartialEqSpec>::obeys_eq_spec(),
            forall|x: U, y: U| #[trigger] <U as vstd::std_specs::cmp::PartialEqSpec>::eq_spec(&x, &y) <==> (x == y),
        decreases na@.len() - i,
    {
        if !(na[i] == nb[i]) {
            return false;
        }
        i += 1;
    }
    assert(na@ =~= nb@);
    true
}

/// Whether some site of `sitek` is a `(*MARK)`'s named `nm` ([`marked_at`]).
fn marked_x<U: CodeUnit>(p: &Program<U>, sitek: &Vec<usize>, nm: u32) -> (r: bool)
    ensures
        r == marked_in(*p, sitek@.map_values(|h: usize| h as int), nm),
{
    let ghost sk = sitek@.map_values(|h: usize| h as int);
    let mut t: usize = 0;
    while t < sitek.len()
        invariant
            t <= sitek@.len(),
            sk == sitek@.map_values(|h: usize| h as int),
            forall|s: int| 0 <= s < t ==> !#[trigger] marked_at(*p, sk, nm, s),
        decreases sitek@.len() - t,
    {
        proof {
            assert(sk[t as int] == sitek@[t as int] as int);
        }
        if let Some(m) = mark_only_x(p, sitek[t]) {
            if same_name_x(p, m, nm) {
                assert(marked_at(*p, sk, nm, t as int));
                return true;
            }
        }
        t += 1;
    }
    false
}

/// Whether the code laid out with the sites `sitek` may have an ignore
/// template: some `(*SKIP:NAME)` of `p` has no site of a `(*MARK)` of its
/// name (not [`skips_marked`]), for `vm::bt::Bt::new` (#2295), or the
/// code has BT-skipname-hid's (#2471, [`hid_on`]). Once when
/// the code is built: a loop over the instructions, and over the sites
/// for each `(*SKIP:NAME)`.
pub(crate) fn ign_x<U: CodeUnit>(p: &Program<U>, sitek: &Vec<usize>) -> (r: bool)
    ensures
        r == (!skips_marked(*p, sitek@.map_values(|h: usize| h as int)) || hid_on(*p)),
        !r ==> no_ign(*p, sitek@.map_values(|h: usize| h as int)),
{
    if !p.utf && hid_x(p) && crate::vm::bt::no_rec_x(p) {
        return true;
    }
    let ghost sk = sitek@.map_values(|h: usize| h as int);
    let mut k: usize = 0;
    while k < p.insts.len()
        invariant
            k <= p.insts@.len(),
            sk == sitek@.map_values(|h: usize| h as int),
            forall|i: int|
                0 <= i < k && #[trigger] skip_named(*p, i) is Some ==> marked_in(*p, sk, skip_named(*p, i)->0),
        decreases p.insts@.len() - k,
    {
        if let Inst::Verb { verb: Verb::Skip, name: Some(nm) } = p.insts[k] {
            assert(skip_named(*p, k as int) == Some(nm));
            if !marked_x(p, sitek, nm) {
                return true;
            }
        }
        k += 1;
    }
    proof {
        lemma_marked_named(*p, sk);
    }
    false
}

/// [`skipn_res_insns`]' words ([`lemma_skipn_res_len`]). Beside recursion
/// (BT-skipname-rec, #2329) the cut's 29 more. The recursion test is
/// `no_recurse` itself, as `btvalidate::resume_len`'s other verb arms
/// have it, not the closed [`skip_rec`]: with a third arm over
/// `skip_rec`, `btemit::emit_resumes` went from 28% to 66% of its rlimit.
pub(crate) open spec fn skipn_res_len(p: Program<u8>, l: BtLay, k: int) -> int {
    if skipn_sites(p, l, k).len() == 0 {
        if !crate::vm::spec::no_recurse(p) {
            22int
        } else {
            3int
        }
    } else {
        15 + 2 * (skipn_sites(p, l, k).len() as int) + if !crate::vm::spec::no_recurse(p) {
            29int
        } else {
            hid_pad(p, l.bail) as int
        }
    }
}

/// BT-skipname-hid (#2471): the 3 more words of [`skips_insns`] than the
/// scan's. Closed, so that outside this module [`skipn_res_len`] keeps
/// its two arms: as an open third arm, `btemit::emit_resumes` exceeded
/// its rlimit. A `nat`, so that outside it the length stays positive, and
/// of the bail class alone, so that it reads no other part of the layout
/// (`btvalidate::lemma_res_at_same`, `lemma_resume_len_back`).
pub(crate) closed spec fn hid_pad(p: Program<u8>, bail: bool) -> nat {
    if no_recurse(p) && !bail && hid_of(p.insts@) {
        3nat
    } else {
        0nat
    }
}

/// [`skipn_res_len`], computed.
pub(crate) fn skipn_res_len_x(p: &Program<u8>, l: &super::btvalidate::BtLayout, k: usize) -> (r: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        skipn_ok(*p, l.lay(), k as int),
    ensures
        r as int == skipn_res_len(*p, l.lay(), k as int),
        r <= 0x1000,
{
    let ghost lay = l.lay();
    let nm: u32 = match p.insts[k] {
        Inst::Verb { name: Some(n), .. } => n,
        _ => 0,
    };
    assert(skip_named(*p, k as int) == Some(nm));
    let ss = skip_sites_x(p, &l.sitek, nm);
    assert(lay.sitek == l.sitek@.map_values(|h: usize| h as int));
    proof {
        lemma_sites_below(*p, lay.sitek, nm, nsites(lay));
    }
    assert(ss@.map_values(|s: u32| s as int).len() == ss@.len());
    proof {
        reveal(skip_rec);
    }
    if ss.len() == 0 {
        if super::btrecurse::has_rec_x(p) {
            22
        } else {
            3
        }
    } else if super::btrecurse::has_rec_x(p) {
        44 + 2 * ss.len()
    } else if !l.bail && hid_x(p) {
        // BT-skipname-hid (#2471).
        18 + 2 * ss.len()
    } else {
        15 + 2 * ss.len()
    }
}

/// [`hid_of`] of `p`'s instructions (BT-skipname-hid, #2471): one loop,
/// counting the atomic groups' starts and ends.
pub(crate) fn hid_x<U>(p: &Program<U>) -> (r: bool)
    ensures
        r == hid_of(p.insts@),
{
    let ghost is = p.insts@;
    let n = p.insts.len();
    let mut s: usize = 0;
    let mut e: usize = 0;
    let mut sk: usize = n;
    let mut j: usize = 0;
    while j < n
        invariant
            n == is.len(),
            is == p.insts@,
            j <= n,
            s == astarts(is, j as int),
            e == aends(is, j as int),
            s <= j && e <= j,
            sk == n || (sk < j && hskip(is, sk as int)),
            forall|a: int| 0 <= a < j && #[trigger] hskip(is, a) ==> a == sk,
            forall|a: int| 0 <= a < j ==> !(#[trigger] is[a] matches Inst::Verb { verb: Verb::Skip, name: None }),
            forall|a: int| 0 <= a < j && #[trigger] hskip(is, a) ==> astarts(is, a) == aends(is, a),
            forall|a: int| 0 <= a < j && #[trigger] hmark(is, a) ==> astarts(is, a) > aends(is, a),
        decreases n - j,
    {
        let ghost ji = j as int;
        assert(astarts(is, ji + 1) == astarts(is, ji) + if is[ji] is AtomicStart {
            1nat
        } else {
            0nat
        });
        assert(aends(is, ji + 1) == aends(is, ji) + if is[ji] is AtomicEnd {
            1nat
        } else {
            0nat
        });
        match &p.insts[j] {
            Inst::Verb { verb: Verb::Skip, name: None } => {
                proof {
                    reveal(hid_of);
                }
                return false;
            },
            Inst::Verb { verb: Verb::Skip, name: Some(_) } => {
                assert(hskip(is, ji));
                if sk != n || s != e {
                    proof {
                        reveal(hid_of);
                        if sk != n {
                            assert(hskip(is, sk as int) && sk as int != ji);
                        }
                    }
                    return false;
                }
                sk = j;
            },
            Inst::Verb { verb: Verb::Mark, name: Some(_) } => {
                assert(hmark(is, ji));
                if s <= e {
                    proof {
                        reveal(hid_of);
                    }
                    return false;
                }
            },
            Inst::AtomicStart => {
                s += 1;
            },
            Inst::AtomicEnd => {
                e += 1;
            },
            _ => {},
        }
        j += 1;
    }
    proof {
        reveal(hid_of);
    }
    // No `(*SKIP:NAME)` at all: not this route.
    sk != n
}

/// [`skipn_ok`] reads the program's instructions only (its mode not).
pub(crate) proof fn lemma_skipn_ok_same(p: Program<u8>, q: Program<u8>, l: BtLay, k: int)
    requires
        q.insts == p.insts,
        q.verb_names == p.verb_names,
    ensures
        skipn_ok(p, l, k) ==> skipn_ok(q, l, k),
{
    assert(q.insts@ == p.insts@);
    if skipn_ok(p, l, k) {
        assert(skip_named(q, k) == skip_named(p, k));
        assert(no_look(q));
        assert(q.verb_names@ == p.verb_names@);
        if skip_marked(p, l.sitek, skip_named(p, k)->0) {
            assert(skip_marked(q, l.sitek, skip_named(q, k)->0)) by {
                reveal(skip_marked);
                let nm = skip_named(p, k)->0;
                let t = choose|t: int| skip_site(p, l.sitek, nm, t);
                assert(mark_only(q, l.sitek[t]) == mark_only(p, l.sitek[t]));
                assert(skip_site(q, l.sitek, nm, t));
            }
        } else {
            // BT-skipname-ign: one skip name, read from the same
            // instructions and names.
            assert(one_skip_name(q)) by {
                assert forall|a: int, b: int|
                    #[trigger] skip_named(q, a) is Some && #[trigger] skip_named(q, b) is Some implies names_match(
                        q,
                        skip_named(q, a)->0,
                        skip_named(q, b)->0,
                    ) by {
                    assert(skip_named(q, a) == skip_named(p, a));
                    assert(skip_named(q, b) == skip_named(p, b));
                    assert(skip_named(p, a) is Some && skip_named(p, b) is Some);
                }
            }
            assert(no_plain_skip(q)) by {
                assert forall|j: int| 0 <= j < q.insts@.len() implies !#[trigger] plain_skip_at(q, j) by {
                    assert(plain_skip_at(q, j) == plain_skip_at(p, j));
                }
            }
        }
    }
}

/// Some site of a layout's `sitek` is a `(*MARK)`'s whose name matches
/// `nm` ([`skip_site`]): [`skip_sites`] is not empty. A `(*SKIP:NAME)`
/// whose set is empty finds no mark on every backtrack into it (#2246):
/// [`skipn_ok`] takes it only in a program with one skip name, where the
/// run goes on below it (BT-skipname-ign, #2275, [`skipi_insns`]), and
/// otherwise the VM runs the program (JS8).
#[verifier::opaque]
pub(crate) open spec fn skip_marked(p: Program<u8>, sitek: Seq<int>, nm: u32) -> bool {
    exists|t: int| skip_site(p, sitek, nm, t)
}

// ---- The site sets ----

/// The site `t` is a `(*MARK)`'s whose name matches the name `nm` up to
/// NUL (BT-skipname): the sites a `(*SKIP:NAME)` named `nm` scans for.
pub(crate) open spec fn skip_site(p: Program<u8>, sitek: Seq<int>, nm: u32, t: int) -> bool {
    &&& 0 <= t < sitek.len()
    &&& mark_only(p, sitek[t]) matches Some(m)
    &&& names_match(p, m, nm)
}

/// The sites below `t` that [`skip_site`] takes, rising.
pub(crate) open spec fn sites_below(p: Program<u8>, sitek: Seq<int>, nm: u32, t: int) -> Seq<int>
    decreases t,
{
    if t <= 0 {
        Seq::empty()
    } else if skip_site(p, sitek, nm, t - 1) {
        sites_below(p, sitek, nm, t - 1).push(t - 1)
    } else {
        sites_below(p, sitek, nm, t - 1)
    }
}

/// The sites a `(*SKIP:NAME)` named `nm` scans for in the layout `l`.
pub(crate) open spec fn skip_sites(p: Program<u8>, l: BtLay, nm: u32) -> Seq<int> {
    sites_below(p, l.sitek, nm, nsites(l))
}

/// What [`sites_below`] holds: rising sites below `t`, exactly those
/// [`skip_site`] takes.
pub(crate) proof fn lemma_sites_below(p: Program<u8>, sitek: Seq<int>, nm: u32, t: int)
    ensures
        forall|i: int| 0 <= i < sites_below(p, sitek, nm, t).len() ==> {
            let s = #[trigger] sites_below(p, sitek, nm, t)[i];
            0 <= s < t && skip_site(p, sitek, nm, s)
        },
        forall|i: int, j: int|
            0 <= i < j < sites_below(p, sitek, nm, t).len() ==> #[trigger] sites_below(p, sitek, nm, t)[i] < #[trigger] sites_below(
                p,
                sitek,
                nm,
                t,
            )[j],
        forall|s: int| 0 <= s < t && skip_site(p, sitek, nm, s) ==> #[trigger] sites_below(p, sitek, nm, t).contains(s),
        sites_below(p, sitek, nm, t).len() <= if t < 0 {
            0
        } else {
            t
        },
    decreases t,
{
    if t > 0 {
        lemma_sites_below(p, sitek, nm, t - 1);
        let a = sites_below(p, sitek, nm, t - 1);
        if skip_site(p, sitek, nm, t - 1) {
            let b = a.push(t - 1);
            assert forall|s: int| 0 <= s < t && skip_site(p, sitek, nm, s) implies #[trigger] b.contains(s) by {
                if s == t - 1 {
                    assert(b[b.len() - 1] == s);
                } else {
                    assert(a.contains(s));
                    let i = choose|i: int| 0 <= i < a.len() && a[i] == s;
                    assert(b[i] == s);
                }
            }
        } else {
            assert forall|s: int| 0 <= s < t && skip_site(p, sitek, nm, s) implies #[trigger] a.contains(s) by {
                assert(s != t - 1);
            }
        }
    }
}

/// The length of the verb name `s` up to its first zero unit: `c_len`.
fn cut_len(s: &Vec<u8>) -> (r: usize)
    ensures
        r == c_len(s@),
        r <= s@.len(),
{
    let mut end: usize = 0;
    while end < s.len() && s[end] != 0
        invariant
            end <= s@.len(),
            forall|i: int| 0 <= i < end ==> (#[trigger] s@[i]).spec_value() != 0,
        decreases s@.len() - end,
    {
        end += 1;
    }
    proof {
        lemma_c_len(s@, end as int);
    }
    end
}

/// The verb names `a` and `b` agree up to their first zero unit
/// (`spec::names_match`), both in the program's table.
fn names_match_x(p: &Program<u8>, a: u32, b: u32) -> (r: bool)
    requires
        (a as int) < p.verb_names@.len(),
        (b as int) < p.verb_names@.len(),
    ensures
        r == names_match(*p, a, b),
{
    let na = &p.verb_names[a as usize];
    let nb = &p.verb_names[b as usize];
    let la = cut_len(na);
    let lb = cut_len(nb);
    let ghost sa = na@.subrange(0, la as int);
    let ghost sb = nb@.subrange(0, lb as int);
    if la != lb {
        assert(sa.len() != sb.len());
        return false;
    }
    assert(names_match(*p, a, b) == (sa == sb));
    let mut i: usize = 0;
    while i < la
        invariant
            names_match(*p, a, b) == (sa == sb),
            la == lb,
            la <= na@.len(),
            lb <= nb@.len(),
            i <= la,
            sa == na@.subrange(0, la as int),
            sb == nb@.subrange(0, lb as int),
            forall|j: int| 0 <= j < i ==> na@[j] == nb@[j],
        decreases la - i,
    {
        if na[i] != nb[i] {
            assert(sa[i as int] != sb[i as int]);
            assert(sa != sb);
            return false;
        }
        i += 1;
    }
    assert(sa =~= sb);
    true
}

/// The name of the `(*MARK:NAME)` at `k` (`spec::mark_only`).
fn mark_only_x<U>(p: &Program<U>, k: usize) -> (r: Option<u32>)
    ensures
        r == mark_only(*p, k as int),
{
    if k < p.insts.len() {
        match &p.insts[k] {
            Inst::Verb { verb: Verb::Mark, name: Some(n) } => Some(*n),
            _ => None,
        }
    } else {
        None
    }
}

/// The sites a `(*SKIP:NAME)` named `nm` scans for ([`skip_sites`]): each
/// site of the layout's `sitek` whose instruction is a `(*MARK)` with a
/// name that matches up to NUL, rising: what [`skipn_res_b`] compares
/// with.
pub(crate) fn skip_sites_x(p: &Program<u8>, sitek: &Vec<usize>, nm: u32) -> (r: Vec<u32>)
    requires
        (nm as int) < p.verb_names@.len(),
        sitek@.len() <= 0x400,
    ensures
        r@.map_values(|s: u32| s as int) == sites_below(*p, sitek@.map_values(|h: usize| h as int), nm, sitek@.len() as int),
{
    let ghost sk = sitek@.map_values(|h: usize| h as int);
    let mut out: Vec<u32> = Vec::new();
    let mut t: usize = 0;
    while t < sitek.len()
        invariant
            t <= sitek@.len() <= 0x400,
            sk == sitek@.map_values(|h: usize| h as int),
            (nm as int) < p.verb_names@.len(),
            out@.map_values(|s: u32| s as int) == sites_below(*p, sk, nm, t as int),
        decreases sitek@.len() - t,
    {
        let ghost before = out@;
        let keep = match mark_only_x(p, sitek[t]) {
            Some(m) => (m as usize) < p.verb_names.len() && names_match_x(p, m, nm),
            None => false,
        };
        proof {
            assert(sk[t as int] == sitek@[t as int] as int);
        }
        if keep {
            out.push(t as u32);
            assert(out@.map_values(|s: u32| s as int) =~= before.map_values(|s: u32| s as int).push(t as int));
        }
        t += 1;
    }
    out
}

// ---- The template ----

/// The compares of a frame's site (x9) with the sites `ss` from the
/// `i`th on, at `pc`: `cmp w9, #s; b.eq found` for each, the compares
/// the backtrack routine's dispatch (`btsim::disp_insns`) makes, here
/// in a chain.
pub(crate) open spec fn sdisp_insns(pc: int, ss: Seq<int>, i: int, found: int) -> Seq<Insn>
    decreases ss.len() - i,
{
    if i < 0 || i >= ss.len() {
        seq![]
    } else {
        seq![Insn::CmpImm { n: 9, imm: ss[i] as u32 }, bc(pc + 1, Cond::Eq, found)] + sdisp_insns(pc + 2, ss, i + 1, found)
    }
}

/// [`sdisp_insns`]' words.
pub(crate) proof fn lemma_sdisp_len(pc: int, ss: Seq<int>, i: int, found: int)
    requires
        0 <= i <= ss.len(),
    ensures
        sdisp_insns(pc, ss, i, found).len() == 2 * (ss.len() - i),
    decreases ss.len() - i,
{
    if i < ss.len() {
        lemma_sdisp_len(pc + 2, ss, i + 1, found);
    }
}

/// The scan of a `(*SKIP:NAME)`'s resume at `q` (BT-skipname), as the
/// verbs' boundary scan (`btsim::bscan_insns`) but for a set of sites:
/// each round pops a frame (the pop guard, to the bail exit with none
/// left, and `mov x6, x16`), loads its site, and compares it with each of
/// the sites `ss` ([`sdisp_insns`]), on at `q + 6 + 2 * |ss|` at the first
/// in the set, else round again. The frame found is left popped, x16 and
/// x6 at it.
pub(crate) open spec fn sscan_insns(q: int, l: BtLay, ss: Seq<int>) -> Seq<Insn> {
    seq![
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 2, Cond::Lo, bail_pc()),
        Insn::Mov { d: 6, s: 16 },
        Insn::FrLdr { t: 9, k: 0 },
    ] + sdisp_insns(q + 5, ss, 0, q + 6 + 2 * ss.len()) + seq![b_to(q + 5 + 2 * ss.len(), q)]
}

/// [`sscan_insns`] in a program with recursion at `q` (BT-skipname-rec,
/// #2329): past the site's load, a site in `c0 .. m0` (a call's or a
/// return's frame, `btrecurse::scan_round`'s ranges) to the bail exit,
/// then the compares with the sites `ss`, on at `q + 10 + 2 * |ss|` at
/// the first in the set, else round again.
pub(crate) open spec fn sscanr_insns(q: int, l: BtLay, ss: Seq<int>) -> Seq<Insn> {
    seq![
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 2, Cond::Lo, bail_pc()),
        Insn::Mov { d: 6, s: 16 },
        Insn::FrLdr { t: 9, k: 0 },
        Insn::CmpImm { n: 9, imm: l.c0 as u32 },
        bc(q + 6, Cond::Lo, q + 9),
        Insn::CmpImm { n: 9, imm: (l.m0 - 1) as u32 },
        bc(q + 8, Cond::Ls, bail_pc()),
    ] + sdisp_insns(q + 9, ss, 0, q + 10 + 2 * ss.len()) + seq![b_to(q + 9 + 2 * ss.len(), q)]
}

/// The sites the `(*SKIP:NAME)` at `k` scans for ([`skip_sites`] of its
/// name).
pub(crate) open spec fn skipn_sites(p: Program<u8>, l: BtLay, k: int) -> Seq<int> {
    skip_sites(p, l, skip_named(p, k)->0)
}

/// The resume template of a `(*SKIP:NAME)`'s frame at `q` (BT-skipname,
/// design-verbs 3.3), reached when backtracking pops it, a step of its
/// own (charged): the scan ([`sscan_insns`]) for the topmost frame of a
/// `(*MARK)` with its name, bailing at the region's base (the search
/// found nothing: the VM runs the attempt); at the frame found, its
/// position into x2, bounded by the subject's length ([`sguard_insns`],
/// which the certificate needs), and the end of a `(*SKIP)` with no
/// boundary from there (`btsim::vend_insns`: x2 into `B_END`, the code of
/// `(*SKIP)`, the data word `dw[k]`, into `B_AT`, and the no-match exit).
/// In the programs it is laid out for ([`skipn_ok`]: no lookaround, no
/// recursion) no boundary stops the skip
/// (`spec_csm::lemma_boundary_no_look`). With no site to scan for
/// (BT-skipname-ign, #2275), [`skipi_insns`]. Opaque:
/// [`lemma_skipn_res_len`] gives its length.
///
/// In a program with recursion (BT-skipname-rec, #2329) the scan also
/// bails at a call's or a return's frame ([`sscanr_insns`]:
/// `spec::skip_search`'s `Call`, of which the model says nothing), and at
/// the frame found the cut is a cutting verb's with no scope beside
/// recursion (`btsim::vrec_insns`, BT-recurse-v): the innermost open call
/// below the mark fails, and with none the attempt ends
/// (`spec_csm::vm_back_csm`'s found arm, `spec::skip_next`'s).
#[verifier::opaque]
pub(crate) open spec fn skipn_res_insns(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    let ss = skipn_sites(p, l, k);
    if ss.len() == 0 && no_recurse(p) {
        skipi_insns(l, q)
    } else if ss.len() == 0 {
        skipir_insns(l, q)
    } else if !no_recurse(p) {
        chg_insns(q, 1) + sscanr_insns(q + 2, l, ss) + sguard_insns(q + 12 + 2 * ss.len())
            + super::btsim::vrec_insns(q + 15 + 2 * ss.len(), l, true, l.dw[k])
    } else if hid_route(p, l) {
        // BT-skipname-hid (#2471).
        skips_insns(l, q, ss)
    } else {
        chg_insns(q, 1) + sscan_insns(q + 2, l, ss) + sguard_insns(q + 8 + 2 * ss.len()) + vend_insns(
            q + 11 + 2 * ss.len(),
            true,
            l.dw[k],
        )
    }
}

/// The resume template at `q` of a `(*SKIP:NAME)` whose name no `(*MARK)`
/// of the layout has (BT-skipname-ign, #2275): its search finds nothing,
/// and the verb is ignored, so a charged step on to the backtrack
/// routine, as a marker's resume (`btsim::verb_res_insns`).
pub(crate) open spec fn skipi_insns(l: BtLay, q: int) -> Seq<Insn> {
    chg_insns(q, 1) + seq![b_to(q + 2, l.back)]
}

/// [`skipi_insns`] in a program with recursion at `q`
/// (BT-skipname-ign-rec, #2444): beside recursion `spec::skip_search`
/// with no site for the name is `Call` (of which the model says nothing)
/// at the first call's or return's frame, so the charge, then a scan
/// with a cursor in x16 (x6 stays at the top: the ignore leaves the
/// stack as it is) from the top frame down: with no frame left on to the
/// backtrack routine, a site in `c0 .. m0` (`btrecurse::scan_round`'s
/// ranges) to the bail exit, else the next frame. The top frame is
/// reached as a pop's (`sub x16, x6, #FS`), each one below it as the
/// call link's (`btrecurse::link_insns`: above the base, at most the
/// limit, word-aligned, then one frame down and in the region), so the
/// checker's facts are those two's.
pub(crate) open spec fn skipir_insns(l: BtLay, q: int) -> Seq<Insn> {
    chg_insns(q, 1) + skipir_scan(l, q)
}

/// [`skipir_insns`] past its charge at `q`.
pub(crate) open spec fn skipir_scan(l: BtLay, q: int) -> Seq<Insn> {
    seq![
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 4, Cond::Lo, l.back),
        Insn::FrLdr { t: 9, k: 0 },
        Insn::CmpImm { n: 9, imm: l.c0 as u32 },
        bc(q + 7, Cond::Lo, q + 10),
        Insn::CmpImm { n: 9, imm: (l.m0 - 1) as u32 },
        bc(q + 9, Cond::Ls, bail_pc()),
        Insn::SubsW8 { imm: 1 },
        bc(q + 11, Cond::Lo, bail_pc()),
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 13, Cond::Ls, l.back),
        Insn::CmpReg { n: 16, m: 7 },
        bc(q + 15, Cond::Hi, bail_pc()),
        Insn::AndX9X16,
        super::btsim::cbx(q + 17, 9, true, bail_pc()),
        Insn::SubImm { d: 16, n: 16, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 20, Cond::Lo, bail_pc()),
        b_to(q + 21, q + 5),
    ]
}

// ---- A name whose marks an atomic group drops (BT-skipname-hid, #2471) ----
//
// testinput1:6318 `a(?>(*:X))(*SKIP:X)(*F)|(.)`: the name has a site, so
// the scan ([`sscan_insns`]) runs, but the atomic group's end cut the
// mark's frame (`spec::group_step`), so the search never finds it and the
// scan bails at the base on every backtrack into the verb. Where every
// mark sits inside an atomic group and the one `(*SKIP:NAME)` outside
// every one ([`hid_of`], read from the instructions only), the resume is
// [`skips_insns`] instead: the scan without the pops, which bails at a
// frame whose site is in the set and goes on to the backtrack routine with
// no frame left, as `spec_csm::vm_back_csm`'s NotFound arm. [`hid_of`]
// chooses the template only: the proof needs only that the found arm
// bails (native code never acts on the skip, so no count is carried) and
// one skip name with no unnamed `(*SKIP)` ([`lemma_hid_of`]).

/// The `AtomicStart`s among the first `j` instructions.
pub(crate) open spec fn astarts(is: Seq<Inst>, j: int) -> nat
    decreases j,
{
    if j <= 0 || j > is.len() {
        0
    } else {
        astarts(is, j - 1) + if is[j - 1] is AtomicStart {
            1nat
        } else {
            0nat
        }
    }
}

/// The `AtomicEnd`s among the first `j` instructions.
pub(crate) open spec fn aends(is: Seq<Inst>, j: int) -> nat
    decreases j,
{
    if j <= 0 || j > is.len() {
        0
    } else {
        aends(is, j - 1) + if is[j - 1] is AtomicEnd {
            1nat
        } else {
            0nat
        }
    }
}

/// The instruction at `j` is a `(*SKIP:NAME)` ([`hid_of`]'s trigger).
pub(crate) open spec fn hskip(is: Seq<Inst>, j: int) -> bool {
    is[j] matches Inst::Verb { verb: Verb::Skip, name: Some(_) }
}

/// The instruction at `j` is a `(*MARK:NAME)` ([`hid_of`]'s trigger).
pub(crate) open spec fn hmark(is: Seq<Inst>, j: int) -> bool {
    is[j] matches Inst::Verb { verb: Verb::Mark, name: Some(_) }
}

/// BT-skipname-hid (#2471): the instructions `is` have exactly one
/// `(*SKIP:NAME)` and no unnamed `(*SKIP)`, the skip outside every atomic
/// group and every `(*MARK)` inside one, counted in the instructions'
/// order. Of the instructions alone, so that a program and its copy in
/// another mode agree (`btsim::lemma_res_nonutf_m`). Closed: it chooses
/// [`skips_insns`] only, and [`lemma_hid_of`] says what the proofs read.
pub(crate) closed spec fn hid_of(is: Seq<Inst>) -> bool {
    &&& exists|a: int| 0 <= a < is.len() && #[trigger] hskip(is, a)
    &&& forall|a: int, b: int| 0 <= a < is.len() && 0 <= b < is.len() && #[trigger] hskip(is, a) && #[trigger] hskip(is, b) ==> a == b
    &&& forall|j: int| 0 <= j < is.len() ==> !(#[trigger] is[j] matches Inst::Verb { verb: Verb::Skip, name: None })
    &&& forall|j: int| 0 <= j < is.len() && #[trigger] hskip(is, j) ==> astarts(is, j) == aends(is, j)
    &&& forall|j: int| 0 <= j < is.len() && #[trigger] hmark(is, j) ==> astarts(is, j) > aends(is, j)
}

/// What the proofs read of [`hid_of`]: one skip name ([`ign_ok`]), the
/// one at `k`, whose name is in the table.
pub(crate) proof fn lemma_hid_of(p: Program<u8>, k: int)
    requires
        hid_of(p.insts@),
        skip_named(p, k) is Some,
        (skip_named(p, k)->0 as int) < p.verb_names@.len(),
    ensures
        ign_ok(p),
{
    reveal(hid_of);
    let is = p.insts@;
    assert(hskip(is, k));
    assert forall|a: int, b: int|
        #[trigger] skip_named(p, a) is Some && #[trigger] skip_named(p, b) is Some implies names_match(
            p,
            skip_named(p, a)->0,
            skip_named(p, b)->0,
        ) by {
        assert(hskip(is, a) && hskip(is, b));
        assert(a == k && b == k);
    }
    assert forall|j: int| 0 <= j < p.insts@.len() implies !#[trigger] plain_skip_at(p, j) by {
        assert(!(is[j] matches Inst::Verb { verb: Verb::Skip, name: None }));
    }
    reveal(ign_ok);
    reveal(no_plain_skip);
}

/// Whether the resume of a `(*SKIP:NAME)` with sites is [`skips_insns`]
/// (BT-skipname-hid, #2471): no recursion, no bail class (whose UTF
/// proof, `btnative`'s BT-verbs-mu arm, reads that a search finding
/// nothing past a site bails), and [`hid_of`].
pub(crate) open spec fn hid_route(p: Program<u8>, l: BtLay) -> bool {
    no_recurse(p) && !l.bail && hid_of(p.insts@)
}

/// [`skips_insns`] at `q` for the sites `ss` (BT-skipname-hid, #2471):
/// the charge, then [`skips_scan`]. Opaque, so that every other arm's
/// reveal of [`skipn_res_insns`] leaves it folded ([`lemma_skips_len`]).
#[verifier::opaque]
pub(crate) open spec fn skips_insns(l: BtLay, q: int, ss: Seq<int>) -> Seq<Insn> {
    chg_insns(q, 1) + skips_scan(l, q, ss)
}

/// [`skips_insns`]' words, and its first, the charge's.
pub(crate) proof fn lemma_skips_len(l: BtLay, q: int, ss: Seq<int>)
    ensures
        skips_insns(l, q, ss).len() == 18 + 2 * ss.len(),
        skips_insns(l, q, ss)[0] == chg_insns(q, 1)[0],
{
    reveal(skips_insns);
    lemma_sdisp_len(q + 6, ss, 0, bail_pc());
}

/// [`skips_insns`] past its charge: [`skipir_scan`] with the compares of
/// the frame's site with the sites `ss` ([`sdisp_insns`], each to the
/// bail exit) in place of the recursion's: from the top frame down, with
/// no frame left on to the backtrack routine, a frame whose site is in
/// the set to the bail exit, else the round's charge and the call link's
/// checks, and the next frame. x6 stays at the top.
pub(crate) open spec fn skips_scan(l: BtLay, q: int, ss: Seq<int>) -> Seq<Insn> {
    seq![
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 4, Cond::Lo, l.back),
        Insn::FrLdr { t: 9, k: 0 },
    ] + sdisp_insns(q + 6, ss, 0, bail_pc()) + skips_tail(l, q + 6 + 2 * ss.len(), q)
}

/// [`skips_scan`] past the sites' compares at `r`: [`skipir_scan`]'s from
/// its round's charge.
pub(crate) open spec fn skips_tail(l: BtLay, r: int, q: int) -> Seq<Insn> {
    seq![
        Insn::SubsW8 { imm: 1 },
        bc(r + 1, Cond::Lo, bail_pc()),
        Insn::CmpReg { n: 16, m: 4 },
        bc(r + 3, Cond::Ls, l.back),
        Insn::CmpReg { n: 16, m: 7 },
        bc(r + 5, Cond::Hi, bail_pc()),
        Insn::AndX9X16,
        super::btsim::cbx(r + 7, 9, true, bail_pc()),
        Insn::SubImm { d: 16, n: 16, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(r + 10, Cond::Lo, bail_pc()),
        b_to(r + 11, q + 5),
    ]
}

/// The found frame's position into x2 at `fd`, past the subject's length
/// to the bail exit (as the backtrack routine's pop bounds it).
pub(crate) open spec fn sguard_insns(fd: int) -> Seq<Insn> {
    seq![Insn::FrLdr { t: 2, k: 1 }, Insn::CmpX2X1, bc(fd + 2, Cond::Hi, bail_pc())]
}

/// [`skipn_res_insns`]' words.
pub(crate) proof fn lemma_skipn_res_len(p: Program<u8>, l: BtLay, k: int, q: int)
    ensures
        skipn_res_insns(p, l, k, q).len() == skipn_res_len(p, l, k),
        skipn_res_len(p, l, k) >= 3,
{
    reveal(skipn_res_insns);
    reveal(skip_rec);
    let ss = skipn_sites(p, l, k);
    lemma_sdisp_len(q + 7, ss, 0, q + 8 + 2 * ss.len());
    lemma_sdisp_len(q + 11, ss, 0, q + 12 + 2 * ss.len());
    lemma_skips_len(l, q, ss);
}

/// What a `(*SKIP:NAME)` at `k` needs (BT-skipname, `btsim::inst_ok`'s
/// verb arm): something after it, a layout for verbs with the mark's
/// words (`btsim::mark_lay`: no bail class, outside UTF mode), a program
/// with no lookaround (so no boundary, and no frame of a lookaround whose
/// site could be a mark's) and no recursion (carried here since
/// BT-mark-rec, #2328, which dropped it from `mark_lay`), its site, and
/// its data word
/// holding the code of `(*SKIP)`. With a mark-setting verb or not: a
/// program with none runs on the mark route too ([`mk`],
/// BT-skipname-nomark, #2310). A name no `(*MARK)` of the layout has
/// ([`skip_marked`] false) only where every `(*SKIP:NAME)` names one
/// mark (`spec::one_skip_name`): its search finds nothing on every
/// backtrack into it, and the run goes on below it (BT-skipname-ign,
/// #2275, [`skipi_insns`]).
pub(crate) open spec fn skipn_ok(p: Program<u8>, l: BtLay, k: int) -> bool {
    &&& k + 1 < p.insts@.len()
    &&& skip_named(p, k) is Some
    &&& (skip_named(p, k)->0 as int) < p.verb_names@.len()
    &&& l.verbs
    &&& l.mark
    &&& no_look(p)
    // BT-skipname-rec (#2329): the scan's compares with the recursion's
    // sites, as `btsim::verb_ok`'s ([`rec_bounds`]).
    &&& rec_bounds(p, l.c0, l.e0, l.m0, nsites(l))
    &&& l.ctx.len() == p.insts@.len()
    &&& 0 <= l.site[k] < nsites(l)
    &&& data_at(l, l.dw[k], vcode(Some(VerbKind::Skip)))
    &&& (skip_marked(p, l.sitek, skip_named(p, k)->0) || ign_ok(p))
}

/// The program has recursion (BT-skipname-rec, #2329): closed, so that
/// `no_recurse`'s quantifier stays out of every other module's unfolding
/// of [`skipn_res_len`].
pub(crate) closed spec fn skip_rec(p: Program<u8>) -> bool {
    !crate::vm::spec::no_recurse(p)
}

/// Beside recursion the recursion's sites' bounds, as `btsim::verb_ok`'s
/// BT-recurse-v clause (BT-skipname-rec, #2329). Closed, as [`ign_ok`]
/// is, so that `no_recurse`'s quantifier stays out of every other
/// module's unfolding of [`skipn_ok`].
/// Over the bounds and the sites' count only, so that a layout placed
/// again keeps it.
pub(crate) closed spec fn rec_bounds(p: Program<u8>, c0: int, e0: int, m0: int, ns: int) -> bool {
    !crate::vm::spec::no_recurse(p) ==> 0 <= c0 <= e0 < m0 <= ns && m0 <= 255
}

/// The program takes the ignore template (BT-skipname-ign, #2275): every
/// `(*SKIP:NAME)` names one mark and no `(*SKIP)` is unnamed. Beside
/// recursion too (BT-skipname-ign-rec, #2444): there the template
/// ([`skipir_insns`]) bails at a call's or a return's frame, below which
/// the search is `Call`, and past the rest the search found nothing, as
/// `spec_csm::vm_back_csm`'s NotFound arm. Closed, so that the
/// quantifiers stay out of every other module's unfolding of
/// [`skipn_ok`] (`btsim::inst_ok`); [`lemma_ign_ok`] opens it.
pub(crate) closed spec fn ign_ok(p: Program<u8>) -> bool {
    one_skip_name(p) && no_plain_skip(p)
}

/// What [`ign_ok`] says.
pub(crate) proof fn lemma_ign_ok(p: Program<u8>)
    ensures
        ign_ok(p) == (one_skip_name(p) && no_plain_skip(p)),
{
}

/// `p` has no unnamed `(*SKIP)` (BT-skipname-ign, #2275). Code that
/// ignores a `(*SKIP:NAME)` keeps no count of it, which the VM carries past
/// a forward skip into the next attempt (`verbs::skip_name`); with no
/// unnamed `(*SKIP)`, a program whose `(*SKIP:NAME)`s name no mark skips
/// forward never, so no count is carried.
///
/// Closed: no proof outside this module reads it, so its quantifier stays
/// out of every other unfolding of [`skipn_ok`].
pub(crate) closed spec fn no_plain_skip(p: Program<u8>) -> bool {
    forall|j: int| 0 <= j < p.insts@.len() ==> !#[trigger] plain_skip_at(p, j)
}

/// The instruction at `j` is an unnamed `(*SKIP)` ([`no_plain_skip`]'s
/// trigger: not the bare instruction, which every unfolding of
/// [`skipn_ok`] would otherwise match).
pub(crate) open spec fn plain_skip_at(p: Program<u8>, j: int) -> bool {
    p.insts@[j] matches Inst::Verb { verb: Verb::Skip, name: None }
}

// ---- The search ----

/// A frame's site is one a `(*SKIP:NAME)` named `nm` scans for exactly
/// when its choice point is a `(*MARK)`'s whose name matches
/// (`spec::skip_search`'s stop), in a layout with no lookaround's frames.
pub(crate) proof fn lemma_skip_frame(fr: Seq<int>, b: int, p: Program<u8>, l: BtLay, ch: ChoiceC, nm: u32)
    requires
        frame_enc(fr, b, p, l, ch),
        no_look(p),
        no_recurse(p) || super::btrecurse::recs_ok(p, l),
        !l.napl,
        !l.scs,
        forall|t: int| 0 <= t < nsites(l) ==> 0 <= #[trigger] l.sitek[t] < p.insts@.len(),
    ensures
        skip_site(p, l.sitek, nm, fr[b]) == (ch matches ChoiceC::Verb(y) && (mark_only(p, y.pc) matches Some(m) && names_match(
            p,
            m,
            nm,
        ))),
{
    let s = fr[b];
    let pc = l.sitek[s];
    assert(0 <= pc < p.insts@.len());
    assert(!(p.insts@[pc] is LookStart));
    if !no_recurse(p) {
        // BT-skipname-rec (#2329): a site is a recursion's instruction's
        // exactly when its frame is a call's or a return's.
        super::btrecrun::lemma_site_rec(fr, b, p, l, ch);
        reveal(super::btrecurse::recs_at);
        assert(0 <= s < l.sitek.len());
        assert((l.c0 <= s < l.e0) == (p.insts@[l.sitek[s]] is Recurse));
        assert((l.e0 <= s < l.m0) == (p.insts@[l.sitek[s]] is GroupEnd));
    }
    if !(ch is Rec) {
        assert(!recurse_inst(p.insts@[pc]));
    }
    match ch {
        ChoiceC::At(y) => {
            assert(mark_only(p, pc) is None);
            assert(!skip_site(p, l.sitek, nm, s));
        },
        ChoiceC::Rep(y, aux) => {
            assert(p.insts@[pc] is LookEnd || p.insts@[pc] is RepeatOne);
            assert(mark_only(p, pc) is None);
            assert(!skip_site(p, l.sitek, nm, s));
        },
        ChoiceC::Mark(y, k) => {
            assert(!super::btnapl::closed_fr(l, ch));
            assert(!super::btscs::rs_fr(l, ch));
            assert(y.pc == pc);
            if p.insts@[pc] is Verb {
                assert(!(p.insts@[pc] is AtomicStart));
                assert(!crate::vm::spec::look_g_at(p, pc)) by {
                    reveal(crate::vm::spec::look_g_at);
                }
                assert(!crate::vm::spec::look_c_at(p, pc));
                assert(!super::btvlb::vlb_at(p, pc));
                assert(!super::btscs::scs_mark(p, l, pc)) by {
                    reveal(super::btscs::scs_mark);
                }
                assert(false);
            }
            assert(mark_only(p, pc) is None);
            assert(!skip_site(p, l.sitek, nm, s));
        },
        ChoiceC::Verb(y) => {
            assert(y.pc == pc);
        },
        ChoiceC::Rec(y) => {
            if no_recurse(p) {
                assert(false);
            }
            assert(y.pc == pc);
            assert(recurse_inst(p.insts@[pc]));
            assert(mark_only(p, pc) is None);
            assert(!skip_site(p, l.sitek, nm, s));
        },
    }
}

/// The scan's frame `j`, the topmost of `rest`'s first `i` whose site is
/// in the set, is `spec::skip_search`'s answer over them.
pub(crate) proof fn lemma_skip_found(fr: Seq<int>, p: Program<u8>, l: BtLay, rest: Seq<ChoiceC>, nm: u32, j: int, i: int)
    requires
        stack_enc(fr, p, l, rest),
        no_look(p),
        // BT-skipname-rec (#2329): beside recursion, no call's or
        // return's frame above the mark.
        no_recurse(p) || super::btrecurse::recs_ok(p, l) && forall|jj: int| j < jj < i ==> !(#[trigger] rest[jj] is Rec),
        !l.napl,
        !l.scs,
        forall|t: int| 0 <= t < nsites(l) ==> 0 <= #[trigger] l.sitek[t] < p.insts@.len(),
        0 <= j < i <= rest.len(),
        skip_site(p, l.sitek, nm, fr[j * fw_l(l)]),
        forall|jj: int| j < jj < i ==> !skip_site(p, l.sitek, nm, #[trigger] fr[jj * fw_l(l)]),
    ensures
        skip_search(p, rest.subrange(0, i), nm) == SkipFound::Mark(j),
    decreases i,
{
    let s = rest.subrange(0, i);
    assert(s.last() == rest[i - 1]);
    assert(frame_enc(fr, (i - 1) * fw_l(l), p, l, rest[i - 1]));
    lemma_skip_frame(fr, (i - 1) * fw_l(l), p, l, rest[i - 1], nm);
    if i - 1 != j {
        assert(!skip_site(p, l.sitek, nm, fr[(i - 1) * fw_l(l)]));
        assert(s.drop_last() =~= rest.subrange(0, i - 1));
        if let ChoiceC::Rec(y) = rest[i - 1] {
            if no_recurse(p) {
                assert(!recurse_inst(p.insts@[y.pc]));
            } else {
                assert(!(rest[i - 1] is Rec));
            }
        }
        lemma_skip_found(fr, p, l, rest, nm, j, i - 1);
    }
}

// ---- The scan's run ----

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

/// `and x9, x16, #7` (BT-skipname-ign-rec, #2444).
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

/// `sub x16, x6, #FS`.
proof fn lemma_s_sub16(is: Seq<Insn>, c: Bm, mem: BMem, imm: u32)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == (Insn::SubImm { d: 16, n: 6, imm }),
    ensures
        exec_b(is, c, mem, 1) == Some(
            Bm { m: Mach { x: c.m.x.update(16, (c.m.x[6] - imm) % m64()), pc: c.m.pc + 1, ..c.m }, ..c },
        ),
{
    lemma_s(is, c, mem, Insn::SubImm { d: 16, n: 6, imm });
    reveal(super::check::step_bt);
}

/// The compares at `pc` ([`sdisp_insns`]) from the `i`th site: on at
/// `found` when x9 is one of the sites from there, else past them.
proof fn lemma_sdisp(is: Seq<Insn>, c: Bm, mem: BMem, pc: int, ss: Seq<int>, i: int, found: int) -> (r: (nat, Bm))
    requires
        at_code(is, pc, sdisp_insns(pc, ss, i, found)),
        c.m.pc == pc,
        regs_ok(c.m),
        c.m.x[9] < 0x400,
        0 <= i <= ss.len(),
        forall|t: int| 0 <= t < ss.len() ==> 0 <= #[trigger] ss[t] < 0x400,
        place(pc),
        place(pc + 2 * (ss.len() - i)),
        place(found),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.blk == c.blk && r.1.fr == c.fr && r.1.v == c.v && r.1.m.x == c.m.x,
        regs_ok(r.1.m),
        (exists|t: int| i <= t < ss.len() && ss[t] == c.m.x[9]) ==> r.1.m.pc == found,
        !(exists|t: int| i <= t < ss.len() && ss[t] == c.m.x[9]) ==> r.1.m.pc == pc + 2 * (ss.len() - i),
    decreases ss.len() - i,
{
    if i >= ss.len() {
        assert(exec_b(is, c, mem, 0) == Some(c));
        return (0, c);
    }
    let a = seq![Insn::CmpImm { n: 9, imm: ss[i] as u32 }, bc(pc + 1, Cond::Eq, found)];
    let rest = sdisp_insns(pc + 2, ss, i + 1, found);
    assert(sdisp_insns(pc, ss, i, found) == a + rest);
    lemma_at_code_split(is, pc, a, rest);
    lemma_at(is, pc, a, 0);
    lemma_at(is, pc, a, 1);
    lemma_s_cmp9(is, c, mem, ss[i] as u32);
    let c1 = exec_b(is, c, mem, 1)->0;
    assert((ss[i] as u32) as int == ss[i]);
    lemma_s_bc(is, c1, mem, Cond::Eq, found);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    if c.m.x[9] == ss[i] {
        return (2, c2);
    }
    assert(c2.m.pc == pc + 2);
    let (n, d) = lemma_sdisp(is, c2, mem, pc + 2, ss, i + 1, found);
    lemma_then(is, c, c2, d, mem, 2, n);
    if exists|t: int| i <= t < ss.len() && ss[t] == c.m.x[9] {
        let t = choose|t: int| i <= t < ss.len() && ss[t] == c.m.x[9];
        assert(t != i);
    }
    ((2 + n) as nat, d)
}

/// The scan at `q` ([`sscan_insns`]) from `i` frames of the stack `st`:
/// the bail exit with no frame left whose site is in `ss`, else on past
/// the loop at the topmost such frame `j` (the third result), popped down
/// to it.
pub(crate) proof fn lemma_sscan(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    st: Seq<ChoiceC>,
    q: int,
    ss: Seq<int>,
    i: int,
) -> (r: (nat, Bm, int))
    requires
        at_code(is, q, sscan_insns(q, l, ss)),
        c.m.pc == q,
        place(q),
        place(q + 6 + 2 * ss.len()),
        place(bail_pc()),
        regs_ok(c.m),
        stack_enc(c.fr, p, l, st),
        1 <= nv(l) <= super::btenc::MAX_VARS,
        nsites(l) <= 1023,
        forall|t: int| 0 <= t < ss.len() ==> 0 <= #[trigger] ss[t] < 0x400,
        0 <= i <= st.len(),
        c.m.x[6] == mem.frames + 8 * (i * fw_l(l)),
        c.m.x[4] == mem.frames,
        0x10000 <= mem.frames,
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        r.1.blk == c.blk && r.1.fr == c.fr && r.1.v == c.v,
        regs_ok(r.1.m),
        forall|x: int| 0 <= x < 32 && x != 6 && x != 9 && x != 16 ==> #[trigger] r.1.m.x[x] == c.m.x[x],
        r.1.m.pc == bail_pc() || ({
            let j = r.2;
            &&& r.1.m.pc == q + 6 + 2 * ss.len()
            &&& 0 <= j < i
            &&& r.1.m.x[6] == mem.frames + 8 * (j * fw_l(l))
            &&& r.1.m.x[16] == r.1.m.x[6]
            &&& ss.contains(c.fr[j * fw_l(l)])
            &&& forall|jj: int| j < jj < i ==> !ss.contains(#[trigger] c.fr[jj * fw_l(l)])
        }),
    decreases i,
{
    let ts = sscan_insns(q, l, ss);
    let m = ss.len() as int;
    let fw = fw_l(l);
    let fs = fsb_l(l);
    let head = seq![
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 2, Cond::Lo, bail_pc()),
        Insn::Mov { d: 6, s: 16 },
        Insn::FrLdr { t: 9, k: 0 },
    ];
    let dsp = sdisp_insns(q + 5, ss, 0, q + 6 + 2 * m);
    let tl = seq![b_to(q + 5 + 2 * m, q)];
    lemma_sdisp_len(q + 5, ss, 0, q + 6 + 2 * m);
    assert(ts == head + dsp + tl);
    lemma_at_code_split(is, q, head + dsp, tl);
    lemma_at_code_split(is, q, head, dsp);
    lemma_fw(l, i);
    let x6 = c.m.x[6];
    lemma_at(is, q, head, 0);
    lemma_s_sub16(is, c, mem, fs as u32);
    let c1 = exec_b(is, c, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod((x6 - fs) as nat, m64() as nat);
    assert(c1.m.x[16] == x6 - fs);
    lemma_at(is, q, head, 1);
    lemma_s_cmpreg(is, c1, mem, 16, 4);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_at(is, q, head, 2);
    lemma_s_bc(is, c2, mem, Cond::Lo, bail_pc());
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_then(is, c, c2, c3, mem, 2, 1);
    if i == 0 {
        assert(c3.m.pc == bail_pc());
        return (3, c3, 0);
    }
    let b = (i - 1) * fw;
    assert(x6 - fs == mem.frames + 8 * b);
    assert(c3.m.pc == q + 3);
    assert(frame_enc(c.fr, (i - 1) * fw, p, l, st[i - 1]));
    lemma_at(is, q, head, 3);
    lemma_s_mov616(is, c3, mem);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_at(is, q, head, 4);
    assert(0 <= c.fr[b] < nsites(l));
    lemma_s_frldr(is, c4, mem, 9, 0, b);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    lemma_then(is, c, c4, c5, mem, 4, 1);
    assert(c5.m.x[9] == c.fr[b]);
    assert(regs_ok(c5.m));
    let (n6, c6) = lemma_sdisp(is, c5, mem, q + 5, ss, 0, q + 6 + 2 * m);
    lemma_then(is, c, c5, c6, mem, 5, n6);
    if exists|t: int| 0 <= t < m && ss[t] == c.fr[b] {
        let t = choose|t: int| 0 <= t < m && ss[t] == c.fr[b];
        assert(ss.contains(c.fr[b]));
        assert(c6.m.pc == q + 6 + 2 * m);
        return ((5 + n6) as nat, c6, i - 1);
    }
    assert(!ss.contains(c.fr[b]));
    assert(c6.m.pc == q + 5 + 2 * m);
    lemma_at(is, q + 5 + 2 * m, tl, 0);
    lemma_s_b(is, c6, mem, q);
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_then(is, c, c6, c7, mem, 5 + n6, 1);
    let r = lemma_sscan(is, c7, mem, p, l, st, q, ss, i - 1);
    lemma_then(is, c, c7, r.1, mem, 6 + n6, r.0);
    ((6 + n6 + r.0) as nat, r.1, r.2)
}

// ---- The push (JS3') ----

/// `vm_run_csm`'s step at a `(*SKIP:NAME)` (BT-skipname): its choice
/// point pushed, no mark set, on past it.
proof fn lemma_vm_skipn(p: Program<u8>, l: BtLay, v: AttemptView<u8>, mem: BMem, cfg: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= cfg.pc < p.insts@.len(),
        skip_named(p, cfg.pc) is Some,
    ensures
        run_t(p, l, v, mem, cfg, st, f) == run_t(
            p,
            l,
            v,
            mem,
            moved(cfg, cfg.pc + 1, cfg.pos),
            st.push(ChoiceC::Verb(cfg)),
            (f - 1) as nat,
        ),
{
    reveal_with_fuel(crate::vm::spec_csm::vm_run_csm, 1);
    reveal_with_fuel(crate::vm::spec_csm::vm_back_csm, 1);
    reveal_with_fuel(crate::vm::spec_csm::vm_rep_csm, 1);
    assert(p.insts@[cfg.pc] is Verb);
    assert(!local_item(p.insts@[cfg.pc]));
    assert(!state_inst(p.insts@[cfg.pc]));
    assert(!look1_at(p, cfg.pc));
    assert(crate::vm::spec::mark_name(p, cfg.pc) is None);
    assert(crate::vm::spec::mark_set(p, cfg) == cfg);
    assert(crate::vm::spec::last_set(p, cfg.pc, mem.last) == mem.last);
}

/// A `(*SKIP:NAME)` at `cfg.pc`, past its head's charge
/// (`btsim::verb_insns`, a verb's push): its frame pushed, on to the next
/// instruction, as `vm_run_csm` does; or the bail exit. As
/// `btverb::lemma_verb_step` for an unnamed verb.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_skipn_step(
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
        skip_named(p, cfg.pc) is Some,
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        w.nx is Bail || (f >= 1 && w.nx == Nx::Head(moved(cfg, cfg.pc + 1, cfg.pos), st.push(ChoiceC::Verb(cfg)), (f - 1) as nat)),
        super::btscs::x1_kept(is, c, mem, w.j),
{
    let k = cfg.pc;
    let q = c.m.pc;
    let pos = cfg.pos;
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    let t = body_insns(p, l, k, q);
    assert(t == verb_insns(p, l, k, q));
    reveal(verb_insns);
    assert(inst_ok(p, l, k));
    reveal(inst_ok);
    assert(!crate::vm::spec::accept_at(p, k));
    assert(skipn_ok(p, l, k));
    assert(crate::vm::spec::mark_name(p, k) is None);
    assert(is.len() <= 0x3_FFFF);
    let f1 = (f - 1) as nat;
    assert(f >= 1);
    lemma_vm_skipn(p, l, v, mem, cfg, st, f);
    super::btverb::lemma_next_charged(p, l, k);
    assert(w32(c.m.x[8]) <= f1);
    let ch = ChoiceC::Verb(cfg);
    let n2 = moved(cfg, k + 1, pos);
    lemma_moved_vars(c.blk, l, cfg, k + 1, pos);
    // BT-recurse-then (#2423): the link's load before the push.
    let r = super::btsim::rk(l);
    let ld = super::btsim::lk_ld(l);
    let ps = push_insns(q + r, l.site[k], l);
    let tl = seq![b_to(q + r + push_len(l), l.heads[k + 1])];
    super::btrun::lemma_snap_len(0, nv(l));
    assert(ps.len() == push_len(l));
    assert(ld.len() == r);
    assert(t == ld + ps + tl);
    lemma_at_code_split(is, q, ld + ps, tl);
    lemma_at_code_split(is, q, ld, ps);
    let (j0, c0) = super::btlink::lemma_lk_ld(is, c, mem, p, l, v, st);
    let (j1, d1) = super::btverb::lemma_push_verb(is, mem, p, l, v, c0, cfg, st, q + r);
    lemma_then(is, c, c0, d1, mem, j0, j1);
    super::btscs::lemma_x1_then(is, c, c0, mem, j0, j1);
    if d1.m.pc == bail_pc() {
        return Way { j: j0 + j1, e: d1, nx: Nx::Bail };
    }
    lemma_at(is, q + r + push_len(l), tl, 0);
    lemma_s_b(is, d1, mem, l.heads[k + 1]);
    let e = exec_b(is, d1, mem, 1)->0;
    lemma_then(is, c, d1, e, mem, j0 + j1, 1);
    super::btscs::lemma_x1_more(is, c, mem, j0 + j1, d1);
    let st2 = st.push(ch);
    assert(at_head(e, mem, p, l, v, n2, st2, f1));
    Way { j: j0 + j1 + 1, e, nx: Nx::Head(n2, st2, f1) }
}

// ---- The resume (JS3') ----

/// Where the resume of a `(*SKIP:NAME)` named `nm` over `rest` beside
/// recursion lands (BT-verbs-mur, #2463), as `spec::skip_next` says: the
/// bail exit; the end of the attempt, where the search ends it; below the
/// choice point, where it found nothing; or where it goes back to.
pub(crate) open spec fn skipr_nx(p: Program<u8>, rest: Seq<ChoiceC>, nm: u32, nx: Nx, f: nat) -> bool {
    ||| nx is Bail
    ||| nx is Verb && crate::vm::spec::skip_next(p, rest, nm) is End
    ||| f >= 1 && skip_search(p, rest, nm) is NotFound && nx == Nx::Back(rest, (f - 1) as nat)
    ||| f >= 1 && !(skip_search(p, rest, nm) is NotFound) && nx is Back && crate::vm::spec::skip_next(p, rest, nm)
        == crate::vm::spec::SkipNext::Back(nx->Back_0) && nx->Back_1 == (f - 1) as nat
}

/// The resume template of a `(*SKIP:NAME)`'s frame `Verb(y)` the
/// backtrack routine popped off `rest.push(..)` ([`skipn_res_insns`]):
/// `spec_csm::vm_back_csm`'s arm. Past its charge, the scan bails at the
/// region's base (the search found nothing, where the run has no answer),
/// or finds the topmost frame of a `(*MARK)` with the name, which is the
/// search's ([`lemma_skip_found`]), and the attempt ends as a `(*SKIP)`
/// to that frame's position.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_skipn_resume(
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
        rel_core(d, mem, p, l, v, rest),
        regs_ok(d.m),
        0 <= y.pc < p.insts@.len(),
        0 <= l.site[y.pc] < nsites(l),
        d.m.pc == l.res[l.site[y.pc]],
        at_code(is, l.res[l.site[y.pc]], resume_insns(p, l, y.pc)),
        skip_named(p, y.pc) is Some,
        w32(d.m.x[8]) <= f,
    ensures
        way_ok(is, mem, p, l, v, d, w, back_t(p, l, v, mem, rest.push(ChoiceC::Verb(y)), f)),
        // BT-skipname-rec (#2329): beside recursion, the cut to the open
        // call below the mark backtracks onto a prefix of `rest`.
        no_recurse(p) ==> w.nx is Bail || w.nx is Verb || (f >= 1 && w.nx == Nx::Back(rest, (f - 1) as nat)),
        // BT-verbs-mu: with no site to scan for and no recursion, the
        // attempt goes on below it or the code bailed (`lemma_skipi_resume`).
        skipn_sites(p, l, y.pc).len() == 0 && no_recurse(p) ==> !(w.nx is Verb),
        // BT-skipname-nr (#2309): with a site to scan for, the search
        // found its mark (`vm_back_csm`'s found arm) or the code bailed;
        // outside BT-skipname-hid's route (#2471), which goes on below it.
        skipn_sites(p, l, y.pc).len() > 0 && no_recurse(p) && !hid_route(p, l) ==> w.nx is Bail || (w.nx is Verb && skip_search(
            p,
            rest,
            skip_named(p, y.pc)->0,
        ) is Mark),
        // BT-verbs-mur (#2463): beside recursion, the search's next step.
        !no_recurse(p) ==> skipr_nx(p, rest, skip_named(p, y.pc)->0, w.nx, f),
{
    if skipn_sites(p, l, y.pc).len() == 0 {
        // BT-skipname-ign: no site to scan for.
        if no_recurse(p) {
            return lemma_skipi_resume(is, mem, p, l, v, d, rest, y, f);
        }
        // BT-skipname-ign-rec (#2444).
        return lemma_skipir_resume(is, mem, p, l, v, d, rest, y, f);
    }
    if !no_recurse(p) {
        // BT-skipname-rec.
        return lemma_skipnr_resume(is, mem, p, l, v, d, rest, y, f);
    }
    if hid_route(p, l) {
        // BT-skipname-hid (#2471).
        return lemma_skips_resume(is, mem, p, l, v, d, rest, y, f);
    }
    let k = y.pc;
    let q = l.res[l.site[k]];
    let nm = skip_named(p, k)->0;
    let st = rest.push(ChoiceC::Verb(y));
    let ss = skipn_sites(p, l, k);
    let m = ss.len() as int;
    let dw = l.dw[k];
    lemma_skipn_parts(is, p, l, k, q);
    let (j1, d1) = lemma_charge(is, d, mem, q, 1);
    if d1.m.pc == bail_pc() {
        return Way { j: j1, e: d1, nx: Nx::Bail };
    }
    assert(f >= 1);
    // The sites scanned for: each a site's, below 0x400.
    lemma_sites_below(p, l.sitek, nm, nsites(l));
    assert forall|t: int| 0 <= t < ss.len() implies 0 <= #[trigger] ss[t] < 0x400 by {
        assert(ss[t] == sites_below(p, l.sitek, nm, nsites(l))[t]);
    }
    let fw = fw_l(l);
    lemma_fw(l, rest.len() as int);
    let (j2, d2, jb) = lemma_sscan(is, d1, mem, p, l, rest, q + 2, ss, rest.len() as int);
    lemma_then(is, d, d1, d2, mem, j1, j2);
    if d2.m.pc == bail_pc() {
        return Way { j: j1 + j2, e: d2, nx: Nx::Bail };
    }
    // The frame found is the search's, and its position is the skip's.
    let pos = snap(rest[jb]).pos;
    lemma_skipn_search(d.fr, p, l, v, mem, rest, y, nm, jb, f);
    let fd = q + 8 + 2 * m;
    lemma_skipn_end(is, mem, p, l, v, d, rest, d2, j1 + j2, y, jb * fw, pos, fd)
}

/// The gate's code takes no ignore step (BT-skipname-nr, #2309): in code
/// of a program `vm::bt::attempt_in` answers an attempt upstream never
/// re-runs for ([`skips_named_marks`], [`lemma_named_no_ign`]), or laid
/// out with sites `vm::bt::Bt`'s invariant gives where `Bt::skipn` is
/// false ([`skips_marked`], [`lemma_marked_scans`]), the backtracking
/// onto a `(*SKIP:NAME)`'s frame either bails (the VM runs the attempt)
/// or ends the attempt as a `(*SKIP)` to the mark its search found
/// ([`lemma_skipn_resume`], JS3'). It never goes on below the frame, the
/// ignore `spec::vm_run_cm` models where the VM, in such an attempt, ends
/// it with no match (`verbs::skip_name`).
pub(crate) proof fn lemma_nr_resume(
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
        skips_named_marks(p) || (skips_marked(p, l.sitek) && !hid_on(p)),
        // The gate's route takes no `(*SKIP:NAME)` beside recursion
        // (`vm::bt`'s refusal of `sk && rec`).
        no_recurse(p),
        rel_core(d, mem, p, l, v, rest),
        regs_ok(d.m),
        0 <= y.pc < p.insts@.len(),
        0 <= l.site[y.pc] < nsites(l),
        d.m.pc == l.res[l.site[y.pc]],
        at_code(is, l.res[l.site[y.pc]], resume_insns(p, l, y.pc)),
        skip_named(p, y.pc) is Some,
        w32(d.m.x[8]) <= f,
    ensures
        way_ok(is, mem, p, l, v, d, w, back_t(p, l, v, mem, rest.push(ChoiceC::Verb(y)), f)),
        w.nx is Bail || (w.nx is Verb && skip_search(p, rest, skip_named(p, y.pc)->0) is Mark),
{
    if skips_named_marks(p) {
        lemma_named_no_ign(is, p, l);
        lemma_named_not_hid(p);
    } else {
        lemma_marked_scans(p, l);
    }
    if p.utf {
        // A UTF mark program has the bail class, so not BT-skipname-hid's.
        assert(!crate::vm::spec::no_skip_name(p));
        super::btnative::lemma_mark_verbs(is, p, l);
        assert(super::btsim::nonutf(p).utf != p.utf);
    }
    assert(!hid_route(p, l));
    assert(skipn_sites(p, l, y.pc).len() > 0);
    lemma_skipn_resume(is, mem, p, l, v, d, rest, y, f)
}

/// [`lemma_skipn_resume`] where no site has the name (BT-skipname-ign,
/// #2275): past its charge ([`skipi_insns`]), on to the backtrack
/// routine over `rest`, as `spec_csm::vm_back_csm`'s not-found step
/// ([`lemma_skipi_back`]).
#[verifier::spinoff_prover]
proof fn lemma_skipi_resume(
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
        rel_core(d, mem, p, l, v, rest),
        regs_ok(d.m),
        0 <= y.pc < p.insts@.len(),
        0 <= l.site[y.pc] < nsites(l),
        d.m.pc == l.res[l.site[y.pc]],
        at_code(is, l.res[l.site[y.pc]], resume_insns(p, l, y.pc)),
        skip_named(p, y.pc) is Some,
        skipn_sites(p, l, y.pc).len() == 0,
        no_recurse(p),
        w32(d.m.x[8]) <= f,
    ensures
        way_ok(is, mem, p, l, v, d, w, back_t(p, l, v, mem, rest.push(ChoiceC::Verb(y)), f)),
        w.nx is Bail || (f >= 1 && w.nx == Nx::Back(rest, (f - 1) as nat)),
{
    let k = y.pc;
    let q = l.res[l.site[k]];
    lemma_skipi_parts(is, p, l, k, q);
    let ch = chg_insns(q, 1);
    let tl = seq![b_to(q + 2, l.back)];
    lemma_at_code_split(is, q, ch, tl);
    let (j1, d1) = lemma_charge(is, d, mem, q, 1);
    if d1.m.pc == bail_pc() {
        return Way { j: j1, e: d1, nx: Nx::Bail };
    }
    let f1 = (f - 1) as nat;
    assert(f >= 1);
    vstd::arithmetic::div_mod::lemma_small_mod(d1.m.x[8] as nat, 0x1_0000_0000nat);
    assert(w32(d1.m.x[8]) <= f1);
    lemma_at(is, q + 2, tl, 0);
    lemma_s_b(is, d1, mem, l.back);
    let e = exec_b(is, d1, mem, 1)->0;
    lemma_then(is, d, d1, e, mem, j1, 1);
    assert(super::btnative::at_back(e, mem, p, l, v, rest, f1));
    lemma_skipi_back(d.fr, p, l, v, mem, rest, y, f);
    Way { j: j1 + 1, e, nx: Nx::Back(rest, f1) }
}

/// [`lemma_skipi_resume`]'s template in its pieces, and what the layout
/// gives ([`skipn_ok`]: a name no site has, so one skip name).
#[verifier::spinoff_prover]
proof fn lemma_skipi_parts(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        bt_code(is, p, l),
        0 <= k < p.insts@.len(),
        skip_named(p, k) is Some,
        0 <= l.site[k] < nsites(l),
        q == l.res[l.site[k]],
        at_code(is, q, resume_insns(p, l, k)),
        skipn_sites(p, l, k).len() == 0,
        no_recurse(p),
    ensures
        skipn_ok(p, l, k),
        one_skip_name(p),
        !l.napl && !l.scs && no_look(p),
        forall|t: int| 0 <= t < nsites(l) ==> 0 <= #[trigger] l.sitek[t] < p.insts@.len(),
        place(q) && place(q + 2),
        at_code(is, q, skipi_insns(l, q)),
{
    reveal(resume_insns);
    assert(inst_ok(p, l, k));
    reveal(inst_ok);
    assert(p.insts@[k] is Verb);
    assert(!crate::vm::spec::accept_at(p, k));
    assert(skipn_ok(p, l, k));
    assert(super::btsim::bt_code_u(is, p, l));
    assert(super::btsim::mark_lay(p, l));
    let r = resume_insns(p, l, k);
    assert(r == skipn_res_insns(p, l, k, q));
    let nm = skip_named(p, k)->0;
    lemma_sites_below(p, l.sitek, nm, nsites(l));
    assert(!skip_marked(p, l.sitek, nm)) by {
        reveal(skip_marked);
        if exists|t: int| skip_site(p, l.sitek, nm, t) {
            let t = choose|t: int| skip_site(p, l.sitek, nm, t);
            assert(skip_sites(p, l, nm).contains(t));
        }
    }
    lemma_ign_ok(p);
    reveal(skipn_res_insns);
    assert(r == skipi_insns(l, q));
    assert(q + r.len() <= is.len());
    assert forall|t: int| 0 <= t < nsites(l) implies 0 <= #[trigger] l.sitek[t] < p.insts@.len() by {}
}

/// No frame of `rest`'s first `i` has a site a `(*SKIP:NAME)` named `nm`
/// scans for (none has, BT-skipname-ign): `spec::skip_search` over them
/// finds nothing.
proof fn lemma_skip_none(fr: Seq<int>, p: Program<u8>, l: BtLay, rest: Seq<ChoiceC>, nm: u32, i: int)
    requires
        stack_enc(fr, p, l, rest),
        no_look(p),
        no_recurse(p),
        !l.napl,
        !l.scs,
        forall|t: int| 0 <= t < nsites(l) ==> 0 <= #[trigger] l.sitek[t] < p.insts@.len(),
        0 <= i <= rest.len(),
        forall|t: int| !skip_site(p, l.sitek, nm, t),
    ensures
        skip_search(p, rest.subrange(0, i), nm) is NotFound,
    decreases i,
{
    if i > 0 {
        let s = rest.subrange(0, i);
        assert(s.last() == rest[i - 1]);
        assert(frame_enc(fr, (i - 1) * fw_l(l), p, l, rest[i - 1]));
        lemma_skip_frame(fr, (i - 1) * fw_l(l), p, l, rest[i - 1], nm);
        assert(!skip_site(p, l.sitek, nm, fr[(i - 1) * fw_l(l)]));
        assert(s.drop_last() =~= rest.subrange(0, i - 1));
        if let ChoiceC::Rec(y) = rest[i - 1] {
            assert(!recurse_inst(p.insts@[y.pc]));
        }
        lemma_skip_none(fr, p, l, rest, nm, i - 1);
    } else {
        assert(rest.subrange(0, i).len() == 0);
    }
}

/// Backtracking onto a `(*SKIP:NAME)` whose name no site has
/// (BT-skipname-ign): its search finds nothing in the frames below it,
/// and in a program with one skip name the run goes on below it.
#[verifier::spinoff_prover]
proof fn lemma_skipi_back(
    fr: Seq<int>,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    mem: BMem,
    rest: Seq<ChoiceC>,
    y: Config,
    f: nat,
)
    requires
        stack_enc(fr, p, l, rest),
        no_look(p),
        no_recurse(p),
        one_skip_name(p),
        !l.napl,
        !l.scs,
        forall|t: int| 0 <= t < nsites(l) ==> 0 <= #[trigger] l.sitek[t] < p.insts@.len(),
        skip_named(p, y.pc) is Some,
        skipn_sites(p, l, y.pc).len() == 0,
        f >= 1,
    ensures
        back_t(p, l, v, mem, rest.push(ChoiceC::Verb(y)), f) == back_t(p, l, v, mem, rest, (f - 1) as nat),
{
    let nm = skip_named(p, y.pc)->0;
    let st = rest.push(ChoiceC::Verb(y));
    lemma_sites_below(p, l.sitek, nm, nsites(l));
    assert forall|t: int| !skip_site(p, l.sitek, nm, t) by {
        if skip_site(p, l.sitek, nm, t) {
            assert(skip_sites(p, l, nm).contains(t));
        }
    }
    lemma_skip_none(fr, p, l, rest, nm, rest.len() as int);
    assert(rest.subrange(0, rest.len() as int) =~= rest);
    assert(st.drop_last() =~= rest);
    crate::vm::spec_csm::lemma_back_csm_unfold(p, l.ctx, v, mem.last, st, f);
    assert(verb_kind_m(p, y.pc) is None);
}

// ---- Ignored beside recursion (BT-skipname-ign-rec, #2444) ----

/// [`lemma_skipn_resume`] where no site has the name, in a program with
/// recursion (BT-skipname-ign-rec, #2444): past its charge
/// ([`skipir_insns`]), the scan from the top frame down
/// ([`lemma_skipir_round`]) bails at a call's or a return's frame, where
/// `spec::skip_search` is `Call`, and with no frame left goes on to the
/// backtrack routine over `rest` as it is, as `spec_csm::vm_back_csm`'s
/// not-found step ([`lemma_skipir_back`]). The scan's rounds charge x8,
/// which only lowers it.
#[verifier::spinoff_prover]
proof fn lemma_skipir_resume(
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
        rel_core(d, mem, p, l, v, rest),
        regs_ok(d.m),
        0 <= y.pc < p.insts@.len(),
        0 <= l.site[y.pc] < nsites(l),
        d.m.pc == l.res[l.site[y.pc]],
        at_code(is, l.res[l.site[y.pc]], resume_insns(p, l, y.pc)),
        skip_named(p, y.pc) is Some,
        skipn_sites(p, l, y.pc).len() == 0,
        !no_recurse(p),
        w32(d.m.x[8]) <= f,
    ensures
        way_ok(is, mem, p, l, v, d, w, back_t(p, l, v, mem, rest.push(ChoiceC::Verb(y)), f)),
        skipr_nx(p, rest, skip_named(p, y.pc)->0, w.nx, f),
{
    // No local item is stepped here.
    hide(super::btsim::item_ok);
    hide(super::btsim::unit_ok);
    hide(super::btnapl::napl_at);
    hide(super::btnapl::closed_fr);
    let k = y.pc;
    let q = l.res[l.site[k]];
    let n = rest.len() as int;
    let fw = fw_l(l);
    let fs = fsb_l(l);
    lemma_skipir_parts(is, p, l, k, q);
    let (j1, d1) = lemma_charge(is, d, mem, q, 1);
    if d1.m.pc == bail_pc() {
        return Way { j: j1, e: d1, nx: Nx::Bail };
    }
    assert(f >= 1);
    let f1 = (f - 1) as nat;
    vstd::arithmetic::div_mod::lemma_small_mod(d1.m.x[8] as nat, 0x1_0000_0000nat);
    assert(w32(d1.m.x[8]) <= f1);
    lemma_fw(l, n);
    let ts = skipir_scan(l, q);
    // The top frame, as a pop's.
    lemma_at(is, q + 2, ts, 0);
    lemma_s_sub16(is, d1, mem, fs as u32);
    let c1 = exec_b(is, d1, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod((d1.m.x[6] - fs) as nat, m64() as nat);
    assert(c1.m.x[16] == d1.m.x[6] - fs);
    lemma_at(is, q + 2, ts, 1);
    lemma_s_cmpreg(is, c1, mem, 16, 4);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_at(is, q + 2, ts, 2);
    lemma_s_bc(is, c2, mem, Cond::Lo, l.back);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, d, d1, c1, mem, j1, 1);
    lemma_then(is, d, c1, c2, mem, j1 + 1, 1);
    lemma_then(is, d, c2, c3, mem, j1 + 2, 1);
    let (j, e) = if n == 0 {
        assert(c3.m.pc == l.back);
        ((j1 + 3) as nat, c3)
    } else {
        assert(c1.m.x[16] == mem.frames + 8 * ((n - 1) * fw));
        assert(c3.m.pc == q + 5);
        let (j2, c4) = lemma_skipir_round(is, c3, mem, p, l, rest, q, n);
        lemma_then(is, d, c3, c4, mem, j1 + 3, j2);
        if c4.m.pc == bail_pc() {
            return Way { j: j1 + 3 + j2, e: c4, nx: Nx::Bail };
        }
        ((j1 + 3 + j2) as nat, c4)
    };
    // At the backtrack routine over `rest` as it was: the scan moved x8,
    // x9, x16 and the flags only.
    assert(e.m.pc == l.back);
    assert(e.m.x[1] == d.m.x[1] && e.m.x[4] == d.m.x[4] && e.m.x[6] == d.m.x[6] && e.m.x[7] == d.m.x[7]);
    assert(w32(e.m.x[8]) <= f1);
    assert(super::btnative::at_back(e, mem, p, l, v, rest, f1));
    lemma_skipir_back(d.fr, p, l, v, mem, rest, y, f);
    Way { j, e, nx: Nx::Back(rest, f1) }
}

/// [`skipir_scan`]'s rounds at `q` from the round's head (`q + 5`), x16 at
/// frame `i - 1` of `st` (BT-skipname-ign-rec, #2444): the frame's site
/// in `c0 .. m0` (a call's or a return's) to the bail exit, else the
/// round's charge, and with no frame below it on to the backtrack
/// routine, else (the bound, the alignment and the base checked, each
/// to the bail exit) the next frame down. Only x8 (lowered), x9, x16 and
/// the flags move.
#[verifier::spinoff_prover]
proof fn lemma_skipir_round(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    st: Seq<ChoiceC>,
    q: int,
    i: int,
) -> (r: (nat, Bm))
    requires
        at_code(is, q + 2, skipir_scan(l, q)),
        c.m.pc == q + 5,
        forall|x: int| q <= x <= q + 22 ==> place(x),
        place(l.back),
        regs_ok(c.m),
        stack_enc(c.fr, p, l, st),
        1 <= nv(l) <= super::btenc::MAX_VARS,
        nsites(l) <= 1023,
        0 <= l.c0 <= 255 && 1 <= l.m0 <= 255,
        1 <= i <= st.len(),
        c.m.x[16] == mem.frames + 8 * ((i - 1) * fw_l(l)),
        c.m.x[4] == mem.frames,
        0x10000 <= mem.frames,
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.blk == c.blk && r.1.fr == c.fr,
        regs_ok(r.1.m),
        forall|x: int| 0 <= x < 32 && x != 8 && x != 9 && x != 16 ==> #[trigger] r.1.m.x[x] == c.m.x[x],
        r.1.m.pc != bail_pc() ==> w32(r.1.m.x[8]) <= w32(c.m.x[8]),
        r.1.m.pc == bail_pc() || (r.1.m.pc == l.back && forall|jj: int|
            0 <= jj < i ==> !(l.c0 <= #[trigger] c.fr[jj * fw_l(l)] < l.m0)),
    decreases i,
{
    let ts = skipir_scan(l, q);
    let fw = fw_l(l);
    let fs = fsb_l(l);
    let b = (i - 1) * fw;
    lemma_fw(l, i);
    lemma_fw(l, i - 1);
    assert(frame_enc(c.fr, b, p, l, st[i - 1]));
    assert(0 <= c.fr[b] < nsites(l));
    let s = c.fr[b];
    // The frame's site.
    lemma_at(is, q + 2, ts, 3);
    lemma_s_frldr(is, c, mem, 9, 0, b);
    let c1 = exec_b(is, c, mem, 1)->0;
    assert(c1.m.x[9] == s);
    assert(regs_ok(c1.m));
    assert((l.c0 as u32) as int == l.c0);
    assert(((l.m0 - 1) as u32) as int == l.m0 - 1);
    lemma_at(is, q + 2, ts, 4);
    lemma_s_cmp9(is, c1, mem, l.c0 as u32);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_at(is, q + 2, ts, 5);
    lemma_s_bc(is, c2, mem, Cond::Lo, q + 10);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_then(is, c, c2, c3, mem, 2, 1);
    let (n5, c5) = if s >= l.c0 {
        assert(c3.m.pc == q + 8);
        lemma_at(is, q + 2, ts, 6);
        lemma_s_cmp9(is, c3, mem, (l.m0 - 1) as u32);
        let c4 = exec_b(is, c3, mem, 1)->0;
        lemma_at(is, q + 2, ts, 7);
        lemma_s_bc(is, c4, mem, Cond::Ls, bail_pc());
        let c4b = exec_b(is, c4, mem, 1)->0;
        lemma_then(is, c, c3, c4, mem, 3, 1);
        lemma_then(is, c, c4, c4b, mem, 4, 1);
        if s <= l.m0 - 1 {
            assert(c4b.m.pc == bail_pc());
            return (5, c4b);
        }
        (5nat, c4b)
    } else {
        (3nat, c3)
    };
    assert(c5.m.pc == q + 10);
    assert(c5.m.x == c1.m.x);
    assert(!(l.c0 <= s < l.m0));
    // The round's charge.
    lemma_at(is, q + 2, ts, 8);
    lemma_at(is, q + 2, ts, 9);
    assert(at_code(is, q + 10, chg_insns(q + 10, 1))) by {
        let t = chg_insns(q + 10, 1);
        assert(t[0] == ts[8] && t[1] == ts[9]);
    }
    let (n6, c6) = lemma_charge(is, c5, mem, q + 10, 1);
    lemma_then(is, c, c5, c6, mem, n5, n6);
    let n6a = (n5 + n6) as nat;
    if c6.m.pc == bail_pc() {
        return (n6a, c6);
    }
    vstd::arithmetic::div_mod::lemma_small_mod(c6.m.x[8] as nat, 0x1_0000_0000nat);
    assert(w32(c6.m.x[8]) <= w32(c.m.x[8]));
    assert(c6.m.pc == q + 12);
    // No frame below: on to the backtrack routine.
    lemma_at(is, q + 2, ts, 10);
    lemma_s_cmpreg(is, c6, mem, 16, 4);
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_at(is, q + 2, ts, 11);
    lemma_s_bc(is, c7, mem, Cond::Ls, l.back);
    let c8 = exec_b(is, c7, mem, 1)->0;
    lemma_then(is, c, c6, c7, mem, n6a, 1);
    lemma_then(is, c, c7, c8, mem, n6a + 1, 1);
    if i == 1 {
        assert(b == 0);
        assert(c8.m.pc == l.back);
        return ((n6a + 2) as nat, c8);
    }
    assert(b >= fw);
    assert(c8.m.pc == q + 14);
    // The bound.
    lemma_at(is, q + 2, ts, 12);
    lemma_s_cmpreg(is, c8, mem, 16, 7);
    let c9 = exec_b(is, c8, mem, 1)->0;
    lemma_at(is, q + 2, ts, 13);
    lemma_s_bc(is, c9, mem, Cond::Hi, bail_pc());
    let c10 = exec_b(is, c9, mem, 1)->0;
    lemma_then(is, c, c8, c9, mem, n6a + 2, 1);
    lemma_then(is, c, c9, c10, mem, n6a + 3, 1);
    if c10.m.pc == bail_pc() {
        return ((n6a + 4) as nat, c10);
    }
    assert(c10.m.pc == q + 16);
    // The alignment.
    lemma_at(is, q + 2, ts, 14);
    lemma_s_and9(is, c10, mem);
    let c11 = exec_b(is, c10, mem, 1)->0;
    lemma_at(is, q + 2, ts, 15);
    super::btrep::lemma_s_cbx(is, c11, mem, 9, true, bail_pc());
    let c12 = exec_b(is, c11, mem, 1)->0;
    lemma_then(is, c, c10, c11, mem, n6a + 4, 1);
    lemma_then(is, c, c11, c12, mem, n6a + 5, 1);
    if c12.m.pc == bail_pc() {
        return ((n6a + 6) as nat, c12);
    }
    assert(c12.m.pc == q + 18);
    // One frame down, in the region.
    assert((fs as u32) as int == fs);
    lemma_at(is, q + 2, ts, 16);
    super::btrep::lemma_s_subimm(is, c12, mem, 16, 16, fs as u32);
    let c13 = exec_b(is, c12, mem, 1)->0;
    assert(c13.m.x[16] == mem.frames + 8 * ((i - 2) * fw));
    lemma_at(is, q + 2, ts, 17);
    lemma_s_cmpreg(is, c13, mem, 16, 4);
    let c14 = exec_b(is, c13, mem, 1)->0;
    lemma_at(is, q + 2, ts, 18);
    lemma_s_bc(is, c14, mem, Cond::Lo, bail_pc());
    let c15 = exec_b(is, c14, mem, 1)->0;
    lemma_then(is, c, c12, c13, mem, n6a + 6, 1);
    lemma_then(is, c, c13, c14, mem, n6a + 7, 1);
    lemma_then(is, c, c14, c15, mem, n6a + 8, 1);
    assert(c15.m.pc == q + 21);
    lemma_at(is, q + 2, ts, 19);
    lemma_s_b(is, c15, mem, q + 5);
    let c16 = exec_b(is, c15, mem, 1)->0;
    lemma_then(is, c, c15, c16, mem, n6a + 9, 1);
    assert(regs_ok(c16.m));
    let (n7, c17) = lemma_skipir_round(is, c16, mem, p, l, st, q, i - 1);
    lemma_then(is, c, c16, c17, mem, n6a + 10, n7);
    assert forall|jj: int| 0 <= jj < i && c17.m.pc != bail_pc() implies !(l.c0 <= #[trigger] c.fr[jj * fw] < l.m0) by {
        if jj == i - 1 {
            assert(jj * fw == b);
        }
    }
    ((n6a + 10 + n7) as nat, c17)
}

/// [`lemma_skipir_resume`]'s template in its pieces, and what the layout
/// gives ([`skipn_ok`]: a name no site has, so one skip name; the
/// recursion's sites' bounds).
#[verifier::spinoff_prover]
proof fn lemma_skipir_parts(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        bt_code(is, p, l),
        0 <= k < p.insts@.len(),
        skip_named(p, k) is Some,
        0 <= l.site[k] < nsites(l),
        q == l.res[l.site[k]],
        at_code(is, q, resume_insns(p, l, k)),
        skipn_sites(p, l, k).len() == 0,
        !no_recurse(p),
    ensures
        skipn_ok(p, l, k),
        one_skip_name(p),
        super::btrecurse::recs_ok(p, l),
        !l.napl && !l.scs && no_look(p),
        nsites(l) <= 1023,
        0 <= l.c0 <= 255 && 1 <= l.m0 <= 255,
        forall|t: int| 0 <= t < nsites(l) ==> 0 <= #[trigger] l.sitek[t] < p.insts@.len(),
        forall|x: int| q <= x <= q + 22 ==> place(x),
        at_code(is, q, chg_insns(q, 1)),
        at_code(is, q + 2, skipir_scan(l, q)),
{
    reveal(resume_insns);
    assert(inst_ok(p, l, k));
    reveal(inst_ok);
    assert(p.insts@[k] is Verb);
    assert(!crate::vm::spec::accept_at(p, k));
    assert(skipn_ok(p, l, k));
    assert(super::btsim::bt_code_u(is, p, l));
    assert(super::btsim::mark_lay(p, l));
    assert(super::btsim::marks_ok(p, l));
    let r = resume_insns(p, l, k);
    assert(r == skipn_res_insns(p, l, k, q));
    let nm = skip_named(p, k)->0;
    lemma_sites_below(p, l.sitek, nm, nsites(l));
    assert(!skip_marked(p, l.sitek, nm)) by {
        reveal(skip_marked);
        if exists|t: int| skip_site(p, l.sitek, nm, t) {
            let t = choose|t: int| skip_site(p, l.sitek, nm, t);
            assert(skip_sites(p, l, nm).contains(t));
        }
    }
    lemma_ign_ok(p);
    assert(0 <= l.c0 < 0x100 && 1 <= l.m0 <= 0x100) by {
        reveal(rec_bounds);
    }
    reveal(skipn_res_insns);
    assert(r == skipir_insns(l, q));
    lemma_at_code_split(is, q, chg_insns(q, 1), skipir_scan(l, q));
    assert(q + r.len() <= is.len());
    assert forall|t: int| 0 <= t < nsites(l) implies 0 <= #[trigger] l.sitek[t] < p.insts@.len() by {}
}

/// [`lemma_skip_none`] beside recursion (BT-skipname-ign-rec, #2444): no
/// frame of `rest`'s first `i` has a site in `c0 .. m0`, so none is a
/// call's or a return's, and none a `(*MARK)`'s with the name:
/// `spec::skip_search` over them finds nothing.
proof fn lemma_skip_none_r(fr: Seq<int>, p: Program<u8>, l: BtLay, rest: Seq<ChoiceC>, nm: u32, i: int)
    requires
        stack_enc(fr, p, l, rest),
        no_look(p),
        super::btrecurse::recs_ok(p, l),
        !l.napl,
        !l.scs,
        forall|t: int| 0 <= t < nsites(l) ==> 0 <= #[trigger] l.sitek[t] < p.insts@.len(),
        0 <= i <= rest.len(),
        forall|t: int| !skip_site(p, l.sitek, nm, t),
        forall|jj: int| 0 <= jj < i ==> !(l.c0 <= #[trigger] fr[jj * fw_l(l)] < l.m0),
    ensures
        skip_search(p, rest.subrange(0, i), nm) is NotFound,
    decreases i,
{
    if i > 0 {
        let s = rest.subrange(0, i);
        let b = (i - 1) * fw_l(l);
        assert(s.last() == rest[i - 1]);
        assert(frame_enc(fr, b, p, l, rest[i - 1]));
        lemma_skip_frame(fr, b, p, l, rest[i - 1], nm);
        assert(!skip_site(p, l.sitek, nm, fr[b]));
        assert(!(l.c0 <= fr[b] < l.m0));
        super::btrecrun::lemma_site_rec(fr, b, p, l, rest[i - 1]);
        assert(!(rest[i - 1] is Rec));
        assert(s.drop_last() =~= rest.subrange(0, i - 1));
        lemma_skip_none_r(fr, p, l, rest, nm, i - 1);
    } else {
        assert(rest.subrange(0, i).len() == 0);
    }
}

/// [`lemma_skipi_back`] beside recursion (BT-skipname-ign-rec, #2444):
/// with no frame of `rest` a call's or a return's (its site not in
/// `c0 .. m0`), the search finds nothing, and in a program with one skip
/// name the run goes on below the verb.
#[verifier::spinoff_prover]
proof fn lemma_skipir_back(
    fr: Seq<int>,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    mem: BMem,
    rest: Seq<ChoiceC>,
    y: Config,
    f: nat,
)
    requires
        stack_enc(fr, p, l, rest),
        no_look(p),
        super::btrecurse::recs_ok(p, l),
        one_skip_name(p),
        !l.napl,
        !l.scs,
        forall|t: int| 0 <= t < nsites(l) ==> 0 <= #[trigger] l.sitek[t] < p.insts@.len(),
        skip_named(p, y.pc) is Some,
        skipn_sites(p, l, y.pc).len() == 0,
        forall|jj: int| 0 <= jj < rest.len() ==> !(l.c0 <= #[trigger] fr[jj * fw_l(l)] < l.m0),
        f >= 1,
    ensures
        back_t(p, l, v, mem, rest.push(ChoiceC::Verb(y)), f) == back_t(p, l, v, mem, rest, (f - 1) as nat),
        skip_search(p, rest, skip_named(p, y.pc)->0) is NotFound,
{
    let nm = skip_named(p, y.pc)->0;
    let st = rest.push(ChoiceC::Verb(y));
    lemma_sites_below(p, l.sitek, nm, nsites(l));
    assert forall|t: int| !skip_site(p, l.sitek, nm, t) by {
        if skip_site(p, l.sitek, nm, t) {
            assert(skip_sites(p, l, nm).contains(t));
        }
    }
    lemma_skip_none_r(fr, p, l, rest, nm, rest.len() as int);
    assert(rest.subrange(0, rest.len() as int) =~= rest);
    assert(st.drop_last() =~= rest);
    crate::vm::spec_csm::lemma_back_csm_unfold(p, l.ctx, v, mem.last, st, f);
    assert(verb_kind_m(p, y.pc) is None);
}

// ---- A name whose marks are gone (BT-skipname-hid, #2471) ----

/// [`lemma_skipn_resume`] for [`skips_insns`] (BT-skipname-hid, #2471):
/// past its charge, the scan from the top frame down
/// ([`lemma_skips_round`]) bails at a frame whose site is in the set,
/// where the search may find the mark, and with no frame left goes on to
/// the backtrack routine over `rest` as it is, as
/// `spec_csm::vm_back_csm`'s NotFound arm ([`lemma_skips_back`]).
#[verifier::spinoff_prover]
proof fn lemma_skips_resume(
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
        rel_core(d, mem, p, l, v, rest),
        regs_ok(d.m),
        0 <= y.pc < p.insts@.len(),
        0 <= l.site[y.pc] < nsites(l),
        d.m.pc == l.res[l.site[y.pc]],
        at_code(is, l.res[l.site[y.pc]], resume_insns(p, l, y.pc)),
        skip_named(p, y.pc) is Some,
        skipn_sites(p, l, y.pc).len() > 0,
        hid_route(p, l),
        w32(d.m.x[8]) <= f,
    ensures
        way_ok(is, mem, p, l, v, d, w, back_t(p, l, v, mem, rest.push(ChoiceC::Verb(y)), f)),
        w.nx is Bail || (f >= 1 && w.nx == Nx::Back(rest, (f - 1) as nat)),
{
    // No local item is stepped here.
    hide(super::btsim::item_ok);
    hide(super::btsim::unit_ok);
    hide(super::btnapl::napl_at);
    hide(super::btnapl::closed_fr);
    let k = y.pc;
    let q = l.res[l.site[k]];
    let n = rest.len() as int;
    let fw = fw_l(l);
    let fs = fsb_l(l);
    let ss = skipn_sites(p, l, k);
    lemma_skips_parts(is, p, l, k, q);
    let (j1, d1) = lemma_charge(is, d, mem, q, 1);
    if d1.m.pc == bail_pc() {
        return Way { j: j1, e: d1, nx: Nx::Bail };
    }
    assert(f >= 1);
    let f1 = (f - 1) as nat;
    vstd::arithmetic::div_mod::lemma_small_mod(d1.m.x[8] as nat, 0x1_0000_0000nat);
    assert(w32(d1.m.x[8]) <= f1);
    lemma_fw(l, n);
    let ts = skips_scan(l, q, ss);
    // The top frame, as a pop's.
    lemma_at(is, q + 2, ts, 0);
    lemma_s_sub16(is, d1, mem, fs as u32);
    let c1 = exec_b(is, d1, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod((d1.m.x[6] - fs) as nat, m64() as nat);
    assert(c1.m.x[16] == d1.m.x[6] - fs);
    lemma_at(is, q + 2, ts, 1);
    lemma_s_cmpreg(is, c1, mem, 16, 4);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_at(is, q + 2, ts, 2);
    lemma_s_bc(is, c2, mem, Cond::Lo, l.back);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, d, d1, c1, mem, j1, 1);
    lemma_then(is, d, c1, c2, mem, j1 + 1, 1);
    lemma_then(is, d, c2, c3, mem, j1 + 2, 1);
    let (j, e) = if n == 0 {
        assert(c3.m.pc == l.back);
        ((j1 + 3) as nat, c3)
    } else {
        assert(c1.m.x[16] == mem.frames + 8 * ((n - 1) * fw));
        assert(c3.m.pc == q + 5);
        let (j2, c4) = lemma_skips_round(is, c3, mem, p, l, rest, q, ss, n);
        lemma_then(is, d, c3, c4, mem, j1 + 3, j2);
        if c4.m.pc == bail_pc() {
            return Way { j: j1 + 3 + j2, e: c4, nx: Nx::Bail };
        }
        ((j1 + 3 + j2) as nat, c4)
    };
    // At the backtrack routine over `rest` as it was: the scan moved x8,
    // x9, x16 and the flags only.
    assert(e.m.pc == l.back);
    assert(e.m.x[1] == d.m.x[1] && e.m.x[4] == d.m.x[4] && e.m.x[6] == d.m.x[6] && e.m.x[7] == d.m.x[7]);
    assert(w32(e.m.x[8]) <= f1);
    assert(super::btnative::at_back(e, mem, p, l, v, rest, f1));
    lemma_skips_back(d.fr, p, l, v, mem, rest, y, f);
    Way { j, e, nx: Nx::Back(rest, f1) }
}

/// [`skips_scan`]'s rounds at `q` from the round's head (`q + 5`), x16 at
/// frame `i - 1` of `st` (BT-skipname-hid, #2471): the frame's site in
/// the set `ss` to the bail exit, else the round's charge, and with no
/// frame below it on to the backtrack routine, else (the bound, the
/// alignment and the base checked, each to the bail exit) the next frame
/// down. Only x8 (lowered), x9, x16 and the flags move.
#[verifier::spinoff_prover]
proof fn lemma_skips_round(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    st: Seq<ChoiceC>,
    q: int,
    ss: Seq<int>,
    i: int,
) -> (r: (nat, Bm))
    requires
        at_code(is, q + 2, skips_scan(l, q, ss)),
        c.m.pc == q + 5,
        forall|x: int| q <= x <= q + 18 + 2 * ss.len() ==> place(x),
        place(l.back),
        regs_ok(c.m),
        stack_enc(c.fr, p, l, st),
        1 <= nv(l) <= super::btenc::MAX_VARS,
        nsites(l) <= 1023,
        ss.len() <= 1023,
        forall|t: int| 0 <= t < ss.len() ==> 0 <= #[trigger] ss[t] < 0x400,
        1 <= i <= st.len(),
        c.m.x[16] == mem.frames + 8 * ((i - 1) * fw_l(l)),
        c.m.x[4] == mem.frames,
        0x10000 <= mem.frames,
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.blk == c.blk && r.1.fr == c.fr,
        regs_ok(r.1.m),
        forall|x: int| 0 <= x < 32 && x != 8 && x != 9 && x != 16 ==> #[trigger] r.1.m.x[x] == c.m.x[x],
        r.1.m.pc != bail_pc() ==> w32(r.1.m.x[8]) <= w32(c.m.x[8]),
        r.1.m.pc == bail_pc() || (r.1.m.pc == l.back && forall|jj: int|
            0 <= jj < i ==> !ss.contains(#[trigger] c.fr[jj * fw_l(l)])),
    decreases i,
{
    let ts = skips_scan(l, q, ss);
    let m = ss.len() as int;
    let fw = fw_l(l);
    let fs = fsb_l(l);
    let b = (i - 1) * fw;
    let rr = q + 6 + 2 * m;
    let pre = seq![
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 4, Cond::Lo, l.back),
        Insn::FrLdr { t: 9, k: 0 },
    ];
    let ds = sdisp_insns(q + 6, ss, 0, bail_pc());
    let tc = skips_tail(l, rr, q);
    lemma_sdisp_len(q + 6, ss, 0, bail_pc());
    lemma_at_code_split(is, q + 2, pre, ds + tc);
    lemma_at_code_split(is, q + 6, ds, tc);
    lemma_fw(l, i);
    lemma_fw(l, i - 1);
    assert(frame_enc(c.fr, b, p, l, st[i - 1]));
    assert(0 <= c.fr[b] < nsites(l));
    let s = c.fr[b];
    // The frame's site.
    lemma_at(is, q + 2, ts, 3);
    lemma_s_frldr(is, c, mem, 9, 0, b);
    let c1 = exec_b(is, c, mem, 1)->0;
    assert(c1.m.x[9] == s);
    assert(regs_ok(c1.m));
    // Its compares with the set's sites: one of them to the bail exit.
    let (n2, c2) = lemma_sdisp(is, c1, mem, q + 6, ss, 0, bail_pc());
    lemma_then(is, c, c1, c2, mem, 1, n2);
    let n5 = (1 + n2) as nat;
    if ss.contains(s) {
        let t = choose|t: int| 0 <= t < ss.len() && ss[t] == s;
        assert(exists|t: int| 0 <= t < ss.len() && ss[t] == c1.m.x[9]);
        assert(c2.m.pc == bail_pc());
        return (n5, c2);
    }
    assert(!(exists|t: int| 0 <= t < ss.len() && ss[t] == c1.m.x[9])) by {
        if exists|t: int| 0 <= t < ss.len() && ss[t] == c1.m.x[9] {
            let t = choose|t: int| 0 <= t < ss.len() && ss[t] == c1.m.x[9];
            assert(ss.contains(s));
        }
    }
    let c5 = c2;
    assert(c5.m.pc == rr);
    assert(c5.m.x == c1.m.x);
    // The round's charge.
    lemma_at(is, rr, tc, 0);
    lemma_at(is, rr, tc, 1);
    assert(at_code(is, rr, chg_insns(rr, 1))) by {
        let t = chg_insns(rr, 1);
        assert(t[0] == tc[0] && t[1] == tc[1]);
    }
    let (n6, c6) = lemma_charge(is, c5, mem, rr, 1);
    lemma_then(is, c, c5, c6, mem, n5, n6);
    let n6a = (n5 + n6) as nat;
    if c6.m.pc == bail_pc() {
        return (n6a, c6);
    }
    vstd::arithmetic::div_mod::lemma_small_mod(c6.m.x[8] as nat, 0x1_0000_0000nat);
    assert(w32(c6.m.x[8]) <= w32(c.m.x[8]));
    assert(c6.m.pc == rr + 2);
    // No frame below: on to the backtrack routine.
    lemma_at(is, rr, tc, 2);
    lemma_s_cmpreg(is, c6, mem, 16, 4);
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_at(is, rr, tc, 3);
    lemma_s_bc(is, c7, mem, Cond::Ls, l.back);
    let c8 = exec_b(is, c7, mem, 1)->0;
    lemma_then(is, c, c6, c7, mem, n6a, 1);
    lemma_then(is, c, c7, c8, mem, n6a + 1, 1);
    if i == 1 {
        assert(b == 0);
        assert(c8.m.pc == l.back);
        return ((n6a + 2) as nat, c8);
    }
    assert(b >= fw);
    assert(c8.m.pc == rr + 4);
    // The bound.
    lemma_at(is, rr, tc, 4);
    lemma_s_cmpreg(is, c8, mem, 16, 7);
    let c9 = exec_b(is, c8, mem, 1)->0;
    lemma_at(is, rr, tc, 5);
    lemma_s_bc(is, c9, mem, Cond::Hi, bail_pc());
    let c10 = exec_b(is, c9, mem, 1)->0;
    lemma_then(is, c, c8, c9, mem, n6a + 2, 1);
    lemma_then(is, c, c9, c10, mem, n6a + 3, 1);
    if c10.m.pc == bail_pc() {
        return ((n6a + 4) as nat, c10);
    }
    assert(c10.m.pc == rr + 6);
    // The alignment.
    lemma_at(is, rr, tc, 6);
    lemma_s_and9(is, c10, mem);
    let c11 = exec_b(is, c10, mem, 1)->0;
    lemma_at(is, rr, tc, 7);
    super::btrep::lemma_s_cbx(is, c11, mem, 9, true, bail_pc());
    let c12 = exec_b(is, c11, mem, 1)->0;
    lemma_then(is, c, c10, c11, mem, n6a + 4, 1);
    lemma_then(is, c, c11, c12, mem, n6a + 5, 1);
    if c12.m.pc == bail_pc() {
        return ((n6a + 6) as nat, c12);
    }
    assert(c12.m.pc == rr + 8);
    // One frame down, in the region.
    assert((fs as u32) as int == fs);
    lemma_at(is, rr, tc, 8);
    super::btrep::lemma_s_subimm(is, c12, mem, 16, 16, fs as u32);
    let c13 = exec_b(is, c12, mem, 1)->0;
    assert(c13.m.x[16] == mem.frames + 8 * ((i - 2) * fw));
    lemma_at(is, rr, tc, 9);
    lemma_s_cmpreg(is, c13, mem, 16, 4);
    let c14 = exec_b(is, c13, mem, 1)->0;
    lemma_at(is, rr, tc, 10);
    lemma_s_bc(is, c14, mem, Cond::Lo, bail_pc());
    let c15 = exec_b(is, c14, mem, 1)->0;
    lemma_then(is, c, c12, c13, mem, n6a + 6, 1);
    lemma_then(is, c, c13, c14, mem, n6a + 7, 1);
    lemma_then(is, c, c14, c15, mem, n6a + 8, 1);
    assert(c15.m.pc == rr + 11);
    lemma_at(is, rr, tc, 11);
    lemma_s_b(is, c15, mem, q + 5);
    let c16 = exec_b(is, c15, mem, 1)->0;
    lemma_then(is, c, c15, c16, mem, n6a + 9, 1);
    assert(regs_ok(c16.m));
    let (n7, c17) = lemma_skips_round(is, c16, mem, p, l, st, q, ss, i - 1);
    lemma_then(is, c, c16, c17, mem, n6a + 10, n7);
    assert forall|jj: int| 0 <= jj < i && c17.m.pc != bail_pc() implies !ss.contains(#[trigger] c.fr[jj * fw]) by {
        if jj == i - 1 {
            assert(jj * fw == b);
        }
    }
    ((n6a + 10 + n7) as nat, c17)
}

/// [`lemma_skips_resume`]'s template in its pieces, and what the layout
/// gives ([`skipn_ok`], [`hid_route`]: one skip name, no recursion).
#[verifier::spinoff_prover]
proof fn lemma_skips_parts(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        bt_code(is, p, l),
        0 <= k < p.insts@.len(),
        skip_named(p, k) is Some,
        0 <= l.site[k] < nsites(l),
        q == l.res[l.site[k]],
        at_code(is, q, resume_insns(p, l, k)),
        skipn_sites(p, l, k).len() > 0,
        hid_route(p, l),
    ensures
        skipn_ok(p, l, k),
        one_skip_name(p),
        no_recurse(p),
        !l.napl && !l.scs && no_look(p),
        nsites(l) <= 1023,
        skipn_sites(p, l, k).len() <= 1023,
        forall|t: int| 0 <= t < skipn_sites(p, l, k).len() ==> 0 <= #[trigger] skipn_sites(p, l, k)[t] < 0x400,
        forall|t: int| 0 <= t < nsites(l) ==> 0 <= #[trigger] l.sitek[t] < p.insts@.len(),
        forall|x: int| q <= x <= q + 18 + 2 * skipn_sites(p, l, k).len() ==> place(x),
        at_code(is, q, chg_insns(q, 1)),
        at_code(is, q + 2, skips_scan(l, q, skipn_sites(p, l, k))),
{
    reveal(resume_insns);
    assert(inst_ok(p, l, k));
    reveal(inst_ok);
    assert(p.insts@[k] is Verb);
    assert(!crate::vm::spec::accept_at(p, k));
    assert(skipn_ok(p, l, k));
    assert(super::btsim::bt_code_u(is, p, l));
    assert(super::btsim::mark_lay(p, l));
    let r = resume_insns(p, l, k);
    assert(r == skipn_res_insns(p, l, k, q));
    let nm = skip_named(p, k)->0;
    let ss = skipn_sites(p, l, k);
    lemma_sites_below(p, l.sitek, nm, nsites(l));
    assert forall|t: int| 0 <= t < ss.len() implies 0 <= #[trigger] ss[t] < 0x400 by {
        assert(ss[t] == sites_below(p, l.sitek, nm, nsites(l))[t]);
    }
    lemma_hid_of(p, k);
    lemma_ign_ok(p);
    reveal(skipn_res_insns);
    assert(r == skips_insns(l, q, ss));
    reveal(skips_insns);
    lemma_sdisp_len(q + 6, ss, 0, bail_pc());
    lemma_at_code_split(is, q, chg_insns(q, 1), skips_scan(l, q, ss));
    assert(q + r.len() <= is.len());
    assert forall|t: int| 0 <= t < nsites(l) implies 0 <= #[trigger] l.sitek[t] < p.insts@.len() by {}
}

/// No frame of `rest`'s first `i` has a site in the set a
/// `(*SKIP:NAME)` named `nm` scans for ([`skip_sites`]): `spec::skip_search`
/// over them finds nothing (BT-skipname-hid, #2471).
proof fn lemma_skip_none_s(fr: Seq<int>, p: Program<u8>, l: BtLay, rest: Seq<ChoiceC>, nm: u32, i: int)
    requires
        stack_enc(fr, p, l, rest),
        no_look(p),
        no_recurse(p),
        !l.napl,
        !l.scs,
        forall|t: int| 0 <= t < nsites(l) ==> 0 <= #[trigger] l.sitek[t] < p.insts@.len(),
        0 <= i <= rest.len(),
        forall|jj: int| 0 <= jj < i ==> !skip_sites(p, l, nm).contains(#[trigger] fr[jj * fw_l(l)]),
    ensures
        skip_search(p, rest.subrange(0, i), nm) is NotFound,
    decreases i,
{
    if i > 0 {
        let s = rest.subrange(0, i);
        let b = (i - 1) * fw_l(l);
        assert(s.last() == rest[i - 1]);
        assert(frame_enc(fr, b, p, l, rest[i - 1]));
        lemma_skip_frame(fr, b, p, l, rest[i - 1], nm);
        lemma_sites_below(p, l.sitek, nm, nsites(l));
        assert(0 <= fr[b] < nsites(l));
        assert(!skip_sites(p, l, nm).contains(fr[b]));
        assert(!skip_site(p, l.sitek, nm, fr[b]));
        assert(s.drop_last() =~= rest.subrange(0, i - 1));
        if let ChoiceC::Rec(y) = rest[i - 1] {
            assert(!recurse_inst(p.insts@[y.pc]));
        }
        lemma_skip_none_s(fr, p, l, rest, nm, i - 1);
    } else {
        assert(rest.subrange(0, i).len() == 0);
    }
}

/// Backtracking onto a `(*SKIP:NAME)` with [`skips_insns`] where no frame
/// of `rest` has a site in the set (BT-skipname-hid, #2471): its search
/// finds nothing, and in a program with one skip name the run goes on
/// below the verb.
#[verifier::spinoff_prover]
proof fn lemma_skips_back(
    fr: Seq<int>,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    mem: BMem,
    rest: Seq<ChoiceC>,
    y: Config,
    f: nat,
)
    requires
        stack_enc(fr, p, l, rest),
        no_look(p),
        no_recurse(p),
        one_skip_name(p),
        !l.napl,
        !l.scs,
        forall|t: int| 0 <= t < nsites(l) ==> 0 <= #[trigger] l.sitek[t] < p.insts@.len(),
        skip_named(p, y.pc) is Some,
        forall|jj: int| 0 <= jj < rest.len() ==> !skipn_sites(p, l, y.pc).contains(#[trigger] fr[jj * fw_l(l)]),
        f >= 1,
    ensures
        back_t(p, l, v, mem, rest.push(ChoiceC::Verb(y)), f) == back_t(p, l, v, mem, rest, (f - 1) as nat),
{
    let nm = skip_named(p, y.pc)->0;
    let st = rest.push(ChoiceC::Verb(y));
    lemma_skip_none_s(fr, p, l, rest, nm, rest.len() as int);
    assert(rest.subrange(0, rest.len() as int) =~= rest);
    assert(st.drop_last() =~= rest);
    crate::vm::spec_csm::lemma_back_csm_unfold(p, l.ctx, v, mem.last, st, f);
    assert(verb_kind_m(p, y.pc) is None);
}

/// [`lemma_skipn_resume`]'s template in its pieces, each at its place,
/// and what the layout gives (`btsim::mark_lay`, [`skipn_ok`]): on a
/// prover of its own, so that `inst_ok`'s and `resume_insns`' every arm
/// stay out of the resume's.
#[verifier::spinoff_prover]
proof fn lemma_skipn_parts(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        bt_code(is, p, l),
        0 <= k < p.insts@.len(),
        skip_named(p, k) is Some,
        0 <= l.site[k] < nsites(l),
        q == l.res[l.site[k]],
        at_code(is, q, resume_insns(p, l, k)),
        skipn_sites(p, l, k).len() > 0,
        no_recurse(p),
        !hid_route(p, l),
    ensures
        ({
            let ss = skipn_sites(p, l, k);
            let m = ss.len() as int;
            &&& skipn_ok(p, l, k)
            &&& super::btsim::mark_lay(p, l)
            &&& !l.napl && !l.scs && no_recurse(p) && no_look(p)
            &&& is.len() <= 0x3_FFFF
            &&& nsites(l) <= 1023
            &&& super::btsim::d0(l) + l.data.len() <= 0x1000
            &&& forall|t: int| 0 <= t < nsites(l) ==> 0 <= #[trigger] l.sitek[t] < p.insts@.len()
            &&& forall|x: int| q <= x <= q + 15 + 2 * m ==> place(x)
            &&& at_code(is, q, chg_insns(q, 1))
            &&& at_code(is, q + 2, sscan_insns(q + 2, l, ss))
            &&& at_code(is, q + 8 + 2 * m, sguard_insns(q + 8 + 2 * m))
            &&& at_code(is, q + 11 + 2 * m, vend_insns(q + 11 + 2 * m, true, l.dw[k]))
        }),
{
    reveal(resume_insns);
    assert(inst_ok(p, l, k));
    reveal(inst_ok);
    assert(p.insts@[k] is Verb);
    assert(!crate::vm::spec::accept_at(p, k));
    assert(skipn_ok(p, l, k));
    assert(super::btsim::bt_code_u(is, p, l));
    assert(super::btsim::mark_lay(p, l));
    let r = resume_insns(p, l, k);
    assert(r == skipn_res_insns(p, l, k, q));
    lemma_skipn_res_len(p, l, k, q);
    reveal(skipn_res_insns);
    let ss = skipn_sites(p, l, k);
    let m = ss.len() as int;
    let ch = chg_insns(q, 1);
    let sc = sscan_insns(q + 2, l, ss);
    let ld = sguard_insns(q + 8 + 2 * m);
    let tl = vend_insns(q + 11 + 2 * m, true, l.dw[k]);
    lemma_sdisp_len(q + 7, ss, 0, q + 8 + 2 * m);
    assert(sc.len() == 6 + 2 * m);
    assert(r == ch + sc + ld + tl);
    lemma_at_code_split(is, q, ch + sc + ld, tl);
    lemma_at_code_split(is, q, ch + sc, ld);
    lemma_at_code_split(is, q, ch, sc);
    assert(q + r.len() <= is.len());
    assert forall|t: int| 0 <= t < nsites(l) implies 0 <= #[trigger] l.sitek[t] < p.insts@.len() by {}
}

/// The frame `jb` the scan found is the search's (BT-skipname): the
/// backtracking onto the `(*SKIP:NAME)` at `y` ends the attempt as a
/// `(*SKIP)` to its position, the frame's position word.
#[verifier::spinoff_prover]
proof fn lemma_skipn_search(
    fr: Seq<int>,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    mem: BMem,
    rest: Seq<ChoiceC>,
    y: Config,
    nm: u32,
    jb: int,
    f: nat,
)
    requires
        stack_enc(fr, p, l, rest),
        no_look(p),
        no_recurse(p),
        !l.napl,
        !l.scs,
        forall|t: int| 0 <= t < nsites(l) ==> 0 <= #[trigger] l.sitek[t] < p.insts@.len(),
        skip_named(p, y.pc) == Some(nm),
        0 <= jb < rest.len(),
        sites_below(p, l.sitek, nm, nsites(l)).contains(fr[jb * fw_l(l)]),
        forall|jj: int| jb < jj < rest.len() ==> !sites_below(p, l.sitek, nm, nsites(l)).contains(#[trigger] fr[jj * fw_l(l)]),
        f >= 1,
    ensures
        back_t(p, l, v, mem, rest.push(ChoiceC::Verb(y)), f) == end_t(mem, y, Ended::Skip(snap(rest[jb]).pos)),
        skip_search(p, rest, nm) == SkipFound::Mark(jb),
        fr[jb * fw_l(l) + 1] == snap(rest[jb]).pos,
        0 <= jb * fw_l(l),
        jb * fw_l(l) + 1 < fr.len(),
{
    let fw = fw_l(l);
    let st = rest.push(ChoiceC::Verb(y));
    lemma_sites_below(p, l.sitek, nm, nsites(l));
    assert(frame_enc(fr, jb * fw, p, l, rest[jb]));
    assert(skip_site(p, l.sitek, nm, fr[jb * fw]));
    assert forall|jj: int| jb < jj < rest.len() implies !skip_site(p, l.sitek, nm, #[trigger] fr[jj * fw]) by {
        assert(frame_enc(fr, jj * fw, p, l, rest[jj]));
        if skip_site(p, l.sitek, nm, fr[jj * fw]) {
            assert(sites_below(p, l.sitek, nm, nsites(l)).contains(fr[jj * fw]));
        }
    }
    lemma_skip_found(fr, p, l, rest, nm, jb, rest.len() as int);
    assert(rest.subrange(0, rest.len() as int) =~= rest);
    assert(st.drop_last() =~= rest);
    assert(st[jb] == rest[jb]);
    // No boundary below the mark (#2329's found arm): no lookaround and
    // no recursion's instruction.
    crate::vm::spec_csm::lemma_boundary_no_look(p, rest.subrange(0, jb), snap(rest[jb]).pc, 0);
    crate::vm::spec_csm::lemma_back_csm_unfold(p, l.ctx, v, mem.last, st, f);
    assert(verb_kind_m(p, y.pc) is None);
    assert(!super::btnapl::closed_fr(l, rest[jb]) && !super::btscs::rs_fr(l, rest[jb]));
    lemma_fw(l, jb);
}

/// The end of a `(*SKIP:NAME)`'s resume at `fd`, from `d2` (`j` steps
/// past `d`), x16 at the frame found at word `b`: its position into x2,
/// then the end of a `(*SKIP)` ([`vend_insns`]): x2 into `B_END`, the
/// code of `(*SKIP)` into `B_AT`, and the no-match exit, the marks the
/// end's (none, and `B_LAST`'s, which the end leaves).
#[verifier::spinoff_prover]
proof fn lemma_skipn_end(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    d: Bm,
    rest: Seq<ChoiceC>,
    d2: Bm,
    j: nat,
    y: Config,
    b: int,
    pos: int,
    fd: int,
) -> (w: Way)
    requires
        0 <= y.pc < p.insts@.len(),
        skipn_ok(p, l, y.pc),
        super::btsim::d0(l) + l.data.len() <= 0x1000,
        rel_core(d, mem, p, l, v, rest),
        at_code(is, fd, sguard_insns(fd)),
        at_code(is, fd + 3, vend_insns(fd + 3, true, l.dw[y.pc])),
        place(fd + 2),
        place(fd + 3),
        place(fd + 6),
        exec_b(is, d, mem, j) == Some(d2),
        j >= 1,
        d2.m.pc == fd,
        regs_ok(d2.m),
        d2.blk == d.blk && d2.fr == d.fr,
        d2.m.x[16] == mem.frames + 8 * b,
        0 <= b,
        b + 1 < d.fr.len(),
        d.fr[b + 1] == pos,
        0 <= pos < m64(),
    ensures
        way_ok(is, mem, p, l, v, d, w, end_t(mem, y, Ended::Skip(pos))),
        w.nx is Verb || w.nx is Bail,
{
    let dw = l.dw[y.pc];
    let ld = sguard_insns(fd);
    let tl = vend_insns(fd + 3, true, dw);
    let t = end_t(mem, y, Ended::Skip(pos));
    lemma_at(is, fd, ld, 0);
    lemma_s_frldr(is, d2, mem, 2, 1, b);
    let d1 = exec_b(is, d2, mem, 1)->0;
    lemma_then(is, d, d2, d1, mem, j, 1);
    assert(d1.m.x[2] == pos);
    // The bound: past the subject's length, the bail exit.
    lemma_at(is, fd, ld, 1);
    lemma_s_cmp21(is, d1, mem);
    let d1b = exec_b(is, d1, mem, 1)->0;
    lemma_then(is, d, d1, d1b, mem, j + 1, 1);
    lemma_at(is, fd, ld, 2);
    lemma_s_bc(is, d1b, mem, Cond::Hi, bail_pc());
    let d3 = exec_b(is, d1b, mem, 1)->0;
    lemma_then(is, d, d1b, d3, mem, j + 2, 1);
    if d3.m.pc == bail_pc() {
        return Way { j: j + 3, e: d3, nx: Nx::Bail };
    }
    assert(d3.m.pc == fd + 3);
    assert(d3.m.x[2] == pos);
    let at = fd + 3;
    assert(super::btsim::d0(l) <= dw < super::btsim::d0(l) + l.data.len());
    assert(d.blk[dw] == vcode(Some(VerbKind::Skip))) by {
        assert(d.blk[super::btsim::d0(l) + (dw - super::btsim::d0(l))] == l.data[dw - super::btsim::d0(l)]);
    }
    lemma_vk_code(Some(VerbKind::Skip));
    lemma_at(is, at, tl, 0);
    lemma_s_str(is, d3, mem, 2, B_END);
    let d4 = exec_b(is, d3, mem, 1)->0;
    assert(d4.blk[dw] == vcode(Some(VerbKind::Skip))) by {
        assert(dw != B_END);
    }
    lemma_at(is, at, tl, 1);
    assert(tl[1] == Insn::LdrBlk { t: 11, k: dw as u32 });
    assert((dw as u32) as int == dw);
    lemma_s_ldr(is, d4, mem, 11, dw as u32);
    let d5 = exec_b(is, d4, mem, 1)->0;
    assert(d5.m.x[11] == vcode(Some(VerbKind::Skip)));
    lemma_at(is, at, tl, 2);
    lemma_s_str(is, d5, mem, 11, B_AT);
    let d6 = exec_b(is, d5, mem, 1)->0;
    lemma_at(is, at, tl, 3);
    lemma_s_b(is, d6, mem, nomatch_pc());
    let e = exec_b(is, d6, mem, 1)->0;
    lemma_then(is, d, d3, d4, mem, j + 3, 1);
    lemma_then(is, d, d4, d5, mem, j + 4, 1);
    lemma_then(is, d, d5, d6, mem, j + 5, 1);
    lemma_then(is, d, d6, e, mem, j + 6, 1);
    assert(e.blk[B_AT as int] == vcode(Some(VerbKind::Skip)));
    assert(e.blk[B_END as int] == pos);
    assert(vanswer(e.blk) == Some(Ended::Skip(pos)));
    // The end's marks: none, and `B_LAST`'s, which the end leaves.
    reveal(super::btnative::blast_ok);
    reveal(super::btnative::verb_marks);
    assert(e.blk[super::btsim::blast(l)] == d.blk[super::btsim::blast(l)]);
    super::btnative::lemma_dec_mark(mem.last);
    assert(super::btnative::verb_marks(e, l, t));
    Way { j: j + 7, e, nx: Nx::Verb }
}

// ---- Beside recursion (BT-skipname-rec, #2329) ----

/// [`sscan_insns`]' run for [`sscanr_insns`] at `q`: as [`lemma_sscan`],
/// and the bail exit at a frame whose site is in `c0 .. m0`, so no frame
/// above the one found has such a site.
pub(crate) proof fn lemma_sscanr(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    st: Seq<ChoiceC>,
    q: int,
    ss: Seq<int>,
    i: int,
) -> (r: (nat, Bm, int))
    requires
        at_code(is, q, sscanr_insns(q, l, ss)),
        c.m.pc == q,
        place(q),
        place(q + 9),
        place(q + 10 + 2 * ss.len()),
        place(bail_pc()),
        regs_ok(c.m),
        stack_enc(c.fr, p, l, st),
        1 <= nv(l) <= super::btenc::MAX_VARS,
        nsites(l) <= 1023,
        0 <= l.c0 <= 255 && 1 <= l.m0 <= 255,
        forall|t: int| 0 <= t < ss.len() ==> 0 <= #[trigger] ss[t] < 0x400,
        0 <= i <= st.len(),
        c.m.x[6] == mem.frames + 8 * (i * fw_l(l)),
        c.m.x[4] == mem.frames,
        0x10000 <= mem.frames,
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        r.1.blk == c.blk && r.1.fr == c.fr && r.1.v == c.v,
        regs_ok(r.1.m),
        forall|x: int| 0 <= x < 32 && x != 6 && x != 9 && x != 16 ==> #[trigger] r.1.m.x[x] == c.m.x[x],
        r.1.m.pc == bail_pc() || ({
            let j = r.2;
            &&& r.1.m.pc == q + 10 + 2 * ss.len()
            &&& 0 <= j < i
            &&& r.1.m.x[6] == mem.frames + 8 * (j * fw_l(l))
            &&& r.1.m.x[16] == r.1.m.x[6]
            &&& ss.contains(c.fr[j * fw_l(l)])
            &&& forall|jj: int| j < jj < i ==> !ss.contains(#[trigger] c.fr[jj * fw_l(l)])
            &&& forall|jj: int| j < jj < i ==> !(l.c0 <= #[trigger] c.fr[jj * fw_l(l)] < l.m0)
        }),
    decreases i,
{
    let ts = sscanr_insns(q, l, ss);
    let m = ss.len() as int;
    let fw = fw_l(l);
    let fs = fsb_l(l);
    let found = q + 10 + 2 * m;
    let head = seq![
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 2, Cond::Lo, bail_pc()),
        Insn::Mov { d: 6, s: 16 },
        Insn::FrLdr { t: 9, k: 0 },
        Insn::CmpImm { n: 9, imm: l.c0 as u32 },
        bc(q + 6, Cond::Lo, q + 9),
        Insn::CmpImm { n: 9, imm: (l.m0 - 1) as u32 },
        bc(q + 8, Cond::Ls, bail_pc()),
    ];
    let dsp = sdisp_insns(q + 9, ss, 0, found);
    let tl = seq![b_to(q + 9 + 2 * m, q)];
    lemma_sdisp_len(q + 9, ss, 0, found);
    assert(ts == head + dsp + tl);
    lemma_at_code_split(is, q, head + dsp, tl);
    lemma_at_code_split(is, q, head, dsp);
    lemma_fw(l, i);
    let x6 = c.m.x[6];
    lemma_at(is, q, head, 0);
    lemma_s_sub16(is, c, mem, fs as u32);
    let c1 = exec_b(is, c, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod((x6 - fs) as nat, m64() as nat);
    assert(c1.m.x[16] == x6 - fs);
    lemma_at(is, q, head, 1);
    lemma_s_cmpreg(is, c1, mem, 16, 4);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_at(is, q, head, 2);
    lemma_s_bc(is, c2, mem, Cond::Lo, bail_pc());
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_then(is, c, c2, c3, mem, 2, 1);
    if i == 0 {
        assert(c3.m.pc == bail_pc());
        return (3, c3, 0);
    }
    let b = (i - 1) * fw;
    assert(x6 - fs == mem.frames + 8 * b);
    assert(c3.m.pc == q + 3);
    assert(frame_enc(c.fr, (i - 1) * fw, p, l, st[i - 1]));
    lemma_at(is, q, head, 3);
    lemma_s_mov616(is, c3, mem);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_at(is, q, head, 4);
    assert(0 <= c.fr[b] < nsites(l));
    lemma_s_frldr(is, c4, mem, 9, 0, b);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    lemma_then(is, c, c4, c5, mem, 4, 1);
    assert(c5.m.x[9] == c.fr[b]);
    assert(regs_ok(c5.m));
    let s = c.fr[b];
    assert((l.c0 as u32) as int == l.c0);
    assert(((l.m0 - 1) as u32) as int == l.m0 - 1);
    // The recursion's sites: past `c0 .. m0` on, else the bail exit.
    lemma_at(is, q, head, 5);
    lemma_s_cmp9(is, c5, mem, l.c0 as u32);
    let c6 = exec_b(is, c5, mem, 1)->0;
    lemma_at(is, q, head, 6);
    lemma_s_bc(is, c6, mem, Cond::Lo, q + 9);
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_then(is, c, c5, c6, mem, 5, 1);
    lemma_then(is, c, c6, c7, mem, 6, 1);
    let mut c9 = c7;
    let mut n9: nat = 7;
    if s >= l.c0 {
        assert(c7.m.pc == q + 7);
        lemma_at(is, q, head, 7);
        lemma_s_cmp9(is, c7, mem, (l.m0 - 1) as u32);
        let c8 = exec_b(is, c7, mem, 1)->0;
        lemma_at(is, q, head, 8);
        lemma_s_bc(is, c8, mem, Cond::Ls, bail_pc());
        let c8b = exec_b(is, c8, mem, 1)->0;
        lemma_then(is, c, c7, c8, mem, 7, 1);
        lemma_then(is, c, c8, c8b, mem, 8, 1);
        if s <= l.m0 - 1 {
            assert(c8b.m.pc == bail_pc());
            return (9, c8b, 0);
        }
        c9 = c8b;
        n9 = 9;
    }
    assert(c9.m.pc == q + 9);
    assert(c9.m.x == c5.m.x);
    assert(!(l.c0 <= s < l.m0));
    let (n6, c10) = lemma_sdisp(is, c9, mem, q + 9, ss, 0, found);
    lemma_then(is, c, c9, c10, mem, n9, n6);
    if exists|t: int| 0 <= t < m && ss[t] == c.fr[b] {
        let t = choose|t: int| 0 <= t < m && ss[t] == c.fr[b];
        assert(ss.contains(c.fr[b]));
        assert(c10.m.pc == found);
        return ((n9 + n6) as nat, c10, i - 1);
    }
    assert(!ss.contains(c.fr[b]));
    assert(c10.m.pc == q + 9 + 2 * m);
    lemma_at(is, q + 9 + 2 * m, tl, 0);
    lemma_s_b(is, c10, mem, q);
    let c11 = exec_b(is, c10, mem, 1)->0;
    lemma_then(is, c, c10, c11, mem, n9 + n6, 1);
    let r = lemma_sscanr(is, c11, mem, p, l, st, q, ss, i - 1);
    lemma_then(is, c, c11, r.1, mem, n9 + n6 + 1, r.0);
    ((n9 + n6 + 1 + r.0) as nat, r.1, r.2)
}

/// [`lemma_skipnr_resume`]'s template in its pieces, each at its place,
/// and what the layout gives: on a prover of its own.
#[verifier::spinoff_prover]
proof fn lemma_skipnr_parts(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        bt_code(is, p, l),
        0 <= k < p.insts@.len(),
        skip_named(p, k) is Some,
        0 <= l.site[k] < nsites(l),
        q == l.res[l.site[k]],
        at_code(is, q, resume_insns(p, l, k)),
        skipn_sites(p, l, k).len() > 0,
        !no_recurse(p),
    ensures
        ({
            let ss = skipn_sites(p, l, k);
            let m = ss.len() as int;
            let vv = q + 15 + 2 * m;
            &&& skipn_ok(p, l, k)
            &&& super::btsim::mark_lay(p, l)
            &&& super::btrecurse::recs_ok(p, l)
            &&& !l.napl && !l.scs && no_look(p)
            &&& is.len() <= 0x3_FFFF
            &&& nsites(l) <= 1023
            &&& 0 <= l.c0 <= l.e0 < l.m0 <= 255
            &&& super::btsim::d0(l) + l.data.len() <= 0x1000
            &&& forall|t: int| 0 <= t < nsites(l) ==> 0 <= #[trigger] l.sitek[t] < p.insts@.len()
            &&& forall|x: int| q <= x <= q + 44 + 2 * m ==> place(x)
            &&& at_code(is, q, chg_insns(q, 1))
            &&& at_code(is, q + 2, sscanr_insns(q + 2, l, ss))
            &&& at_code(is, q + 12 + 2 * m, sguard_insns(q + 12 + 2 * m))
            &&& at_code(is, vv, super::btsim::vlv_insns())
            &&& at_code(is, vv + 3, super::btrecurse::scan_round(vv + 3, l, vv + 25))
            &&& at_code(is, vv + 20, super::btsim::repush_insns(vv + 20, l))
            &&& at_code(is, vv + 24, seq![b_to(vv + 24, l.back)])
            &&& at_code(is, vv + 25, vend_insns(vv + 25, true, l.dw[k]))
        }),
{
    reveal(resume_insns);
    assert(inst_ok(p, l, k));
    reveal(inst_ok);
    assert(p.insts@[k] is Verb);
    assert(!crate::vm::spec::accept_at(p, k));
    assert(skipn_ok(p, l, k));
    assert(super::btsim::bt_code_u(is, p, l));
    assert(super::btsim::mark_lay(p, l));
    assert(super::btsim::marks_ok(p, l));
    let r = resume_insns(p, l, k);
    assert(r == skipn_res_insns(p, l, k, q));
    lemma_skipn_res_len(p, l, k, q);
    reveal(skipn_res_insns);
    let ss = skipn_sites(p, l, k);
    let m = ss.len() as int;
    let vv = q + 15 + 2 * m;
    let ch = chg_insns(q, 1);
    let sc = sscanr_insns(q + 2, l, ss);
    let ld = sguard_insns(q + 12 + 2 * m);
    let a = super::btsim::vlv_insns();
    let sr = super::btrecurse::scan_round(vv + 3, l, vv + 25);
    let rp = super::btsim::repush_insns(vv + 20, l);
    let bb = seq![b_to(vv + 24, l.back)];
    let ve = vend_insns(vv + 25, true, l.dw[k]);
    lemma_sdisp_len(q + 11, ss, 0, q + 12 + 2 * m);
    assert(sc.len() == 10 + 2 * m);
    assert(super::btsim::vrec_insns(vv, l, true, l.dw[k]) == a + sr + rp + bb + ve);
    assert(r == ch + sc + ld + a + sr + rp + bb + ve);
    lemma_at_code_split(is, q, ch + sc + ld + a + sr + rp + bb, ve);
    lemma_at_code_split(is, q, ch + sc + ld + a + sr + rp, bb);
    lemma_at_code_split(is, q, ch + sc + ld + a + sr, rp);
    lemma_at_code_split(is, q, ch + sc + ld + a, sr);
    lemma_at_code_split(is, q, ch + sc + ld, a);
    lemma_at_code_split(is, q, ch + sc, ld);
    lemma_at_code_split(is, q, ch, sc);
    assert(q + r.len() <= is.len());
    assert forall|t: int| 0 <= t < nsites(l) implies 0 <= #[trigger] l.sitek[t] < p.insts@.len() by {}
}

/// [`lemma_skipn_resume`] beside recursion (BT-skipname-rec, #2329): past
/// its charge the scan ([`lemma_sscanr`]: the bail exit at a call's or a
/// return's frame, or with no mark), the found frame's position bounded,
/// then the BT-recurse-v cut from the mark's frame down: at the open call
/// below it, that frame back on top and on backtracking onto it, and with
/// none the end of the attempt as a `(*SKIP)` to the mark's position
/// ([`lemma_skipnr_search`]).
#[verifier::spinoff_prover]
proof fn lemma_skipnr_resume(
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
        rel_core(d, mem, p, l, v, rest),
        regs_ok(d.m),
        0 <= y.pc < p.insts@.len(),
        0 <= l.site[y.pc] < nsites(l),
        d.m.pc == l.res[l.site[y.pc]],
        at_code(is, l.res[l.site[y.pc]], resume_insns(p, l, y.pc)),
        skip_named(p, y.pc) is Some,
        skipn_sites(p, l, y.pc).len() > 0,
        !no_recurse(p),
        w32(d.m.x[8]) <= f,
    ensures
        way_ok(is, mem, p, l, v, d, w, back_t(p, l, v, mem, rest.push(ChoiceC::Verb(y)), f)),
        skipr_nx(p, rest, skip_named(p, y.pc)->0, w.nx, f),
{
    // No local item is stepped here.
    hide(super::btsim::item_ok);
    hide(super::btsim::unit_ok);
    hide(super::btnapl::napl_at);
    hide(super::btnapl::closed_fr);
    let k = y.pc;
    let q = l.res[l.site[k]];
    let nm = skip_named(p, k)->0;
    let ss = skipn_sites(p, l, k);
    let m = ss.len() as int;
    let n = rest.len() as int;
    lemma_skipnr_parts(is, p, l, k, q);
    let (j1, d1) = lemma_charge(is, d, mem, q, 1);
    if d1.m.pc == bail_pc() {
        return Way { j: j1, e: d1, nx: Nx::Bail };
    }
    assert(f >= 1);
    lemma_sites_below(p, l.sitek, nm, nsites(l));
    assert forall|t: int| 0 <= t < ss.len() implies 0 <= #[trigger] ss[t] < 0x400 by {
        assert(ss[t] == sites_below(p, l.sitek, nm, nsites(l))[t]);
    }
    let fw = fw_l(l);
    lemma_fw(l, n);
    // The scan for the mark, bailing at a recursion's frame.
    let (j2, d2, jb) = lemma_sscanr(is, d1, mem, p, l, rest, q + 2, ss, n);
    lemma_then(is, d, d1, d2, mem, j1, j2);
    if d2.m.pc == bail_pc() {
        return Way { j: j1 + j2, e: d2, nx: Nx::Bail };
    }
    lemma_skipnr_found(is, mem, p, l, v, d, rest, y, f, d2, j1 + j2, jb)
}

/// [`lemma_skipnr_resume`] past the scan (headroom only, on a prover of
/// its own, #2495), from `d2` (`ja` steps past `d`) at the found frame's
/// guard, x16 and x6 at the mark's frame `jb`: the frame's position,
/// bounded, then [`lemma_skipnr_cut`].
#[verifier::spinoff_prover]
proof fn lemma_skipnr_found(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    d: Bm,
    rest: Seq<ChoiceC>,
    y: Config,
    f: nat,
    d2: Bm,
    ja: nat,
    jb: int,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        rel_core(d, mem, p, l, v, rest),
        0 <= y.pc < p.insts@.len(),
        0 <= l.site[y.pc] < nsites(l),
        at_code(is, l.res[l.site[y.pc]], resume_insns(p, l, y.pc)),
        skip_named(p, y.pc) is Some,
        skipn_sites(p, l, y.pc).len() > 0,
        !no_recurse(p),
        f >= 1,
        0 <= jb < rest.len(),
        sites_below(p, l.sitek, skip_named(p, y.pc)->0, nsites(l)).contains(d.fr[jb * fw_l(l)]),
        forall|jj: int|
            jb < jj < rest.len() ==> !sites_below(p, l.sitek, skip_named(p, y.pc)->0, nsites(l)).contains(
                #[trigger] d.fr[jj * fw_l(l)],
            ),
        forall|jj: int| jb < jj < rest.len() ==> !(l.c0 <= #[trigger] d.fr[jj * fw_l(l)] < l.m0),
        exec_b(is, d, mem, ja) == Some(d2),
        ja >= 1,
        d2.m.pc == l.res[l.site[y.pc]] + 12 + 2 * skipn_sites(p, l, y.pc).len(),
        regs_ok(d2.m),
        d2.blk == d.blk && d2.fr == d.fr,
        d2.m.x[6] == mem.frames + 8 * (jb * fw_l(l)),
        d2.m.x[16] == d2.m.x[6],
        forall|x: int| 0 <= x < 32 && x != 6 && x != 8 && x != 9 && x != 16 ==> #[trigger] d2.m.x[x] == d.m.x[x],
        w32(d2.m.x[8]) <= f - 1,
        w32(d2.m.x[8]) <= w32(d.m.x[8]),
    ensures
        way_ok(is, mem, p, l, v, d, w, back_t(p, l, v, mem, rest.push(ChoiceC::Verb(y)), f)),
        skipr_nx(p, rest, skip_named(p, y.pc)->0, w.nx, f),
{
    hide(super::btsim::item_ok);
    hide(super::btsim::unit_ok);
    hide(super::btnapl::napl_at);
    hide(super::btnapl::closed_fr);
    let k = y.pc;
    let q = l.res[l.site[k]];
    let nm = skip_named(p, k)->0;
    let m = skipn_sites(p, l, k).len() as int;
    let fd = q + 12 + 2 * m;
    let vv = q + 15 + 2 * m;
    lemma_skipnr_parts(is, p, l, k, q);
    let fw = fw_l(l);
    lemma_fw(l, rest.len() as int);
    let pos = snap(rest[jb]).pos;
    lemma_skipnr_search(d.fr, p, l, v, mem, rest, y, nm, jb, f);
    assert(d.fr[jb * fw + 1] == pos);
    // The found frame's position, bounded.
    let b0 = jb * fw;
    let ld = sguard_insns(fd);
    lemma_at(is, fd, ld, 0);
    lemma_s_frldr(is, d2, mem, 2, 1, b0);
    let e1 = exec_b(is, d2, mem, 1)->0;
    lemma_then(is, d, d2, e1, mem, ja, 1);
    assert(e1.m.x[2] == pos);
    lemma_at(is, fd, ld, 1);
    lemma_s_cmp21(is, e1, mem);
    let e2 = exec_b(is, e1, mem, 1)->0;
    lemma_then(is, d, e1, e2, mem, ja + 1, 1);
    lemma_at(is, fd, ld, 2);
    lemma_s_bc(is, e2, mem, Cond::Hi, bail_pc());
    let e3 = exec_b(is, e2, mem, 1)->0;
    lemma_then(is, d, e2, e3, mem, ja + 2, 1);
    if e3.m.pc == bail_pc() {
        return Way { j: ja + 3, e: e3, nx: Nx::Bail };
    }
    assert(e3.m.pc == vv);
    lemma_skipnr_cut(is, mem, p, l, v, d, rest, y, f, e3, ja + 3, jb)
}

/// [`lemma_skipnr_resume`] past the bound, from `e3` (`ja` steps past
/// `d`) at the cut's words, x16 and x6 at the mark's frame `jb`, x2 at
/// its position: the scan for the open call below the mark, and the cut
/// to it or the end of the attempt ([`lemma_skipnr_search`]).
#[verifier::spinoff_prover]
proof fn lemma_skipnr_cut(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    d: Bm,
    rest: Seq<ChoiceC>,
    y: Config,
    f: nat,
    e3: Bm,
    ja: nat,
    jb: int,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        rel_core(d, mem, p, l, v, rest),
        0 <= y.pc < p.insts@.len(),
        0 <= l.site[y.pc] < nsites(l),
        at_code(is, l.res[l.site[y.pc]], resume_insns(p, l, y.pc)),
        skip_named(p, y.pc) is Some,
        skipn_sites(p, l, y.pc).len() > 0,
        !no_recurse(p),
        f >= 1,
        0 <= jb < rest.len(),
        sites_below(p, l.sitek, skip_named(p, y.pc)->0, nsites(l)).contains(d.fr[jb * fw_l(l)]),
        forall|jj: int|
            jb < jj < rest.len() ==> !sites_below(p, l.sitek, skip_named(p, y.pc)->0, nsites(l)).contains(
                #[trigger] d.fr[jj * fw_l(l)],
            ),
        forall|jj: int| jb < jj < rest.len() ==> !(l.c0 <= #[trigger] d.fr[jj * fw_l(l)] < l.m0),
        exec_b(is, d, mem, ja) == Some(e3),
        ja >= 1,
        e3.m.pc == l.res[l.site[y.pc]] + 15 + 2 * skipn_sites(p, l, y.pc).len(),
        regs_ok(e3.m),
        e3.blk == d.blk && e3.fr == d.fr,
        e3.m.x[2] == snap(rest[jb]).pos,
        e3.m.x[6] == mem.frames + 8 * (jb * fw_l(l)),
        forall|x: int| 0 <= x < 32 && x != 2 && x != 6 && x != 8 && x != 9 && x != 16 ==> #[trigger] e3.m.x[x] == d.m.x[x],
        w32(e3.m.x[8]) <= f - 1,
        w32(e3.m.x[8]) <= w32(d.m.x[8]),
    ensures
        way_ok(is, mem, p, l, v, d, w, back_t(p, l, v, mem, rest.push(ChoiceC::Verb(y)), f)),
        skipr_nx(p, rest, skip_named(p, y.pc)->0, w.nx, f),
{
    hide(super::btsim::item_ok);
    hide(super::btsim::unit_ok);
    hide(super::btnapl::napl_at);
    hide(super::btnapl::closed_fr);
    // `lemma_skipnr_search` states the `back_t` this needs, whole.
    hide(super::btnative::back_t);
    // BT-skipname-ign-rec (#2444): no longer false beside recursion, and
    // not needed here (`skipn_ok`'s clause is the sites').
    hide(ign_ok);
    let k = y.pc;
    let q = l.res[l.site[k]];
    let nm = skip_named(p, k)->0;
    let ss = skipn_sites(p, l, k);
    let m = ss.len() as int;
    let vv = q + 15 + 2 * m;
    let fw = fw_l(l);
    let pos = snap(rest[jb]).pos;
    lemma_skipnr_parts(is, p, l, k, q);
    lemma_skipnr_search(d.fr, p, l, v, mem, rest, y, nm, jb, f);
    let bnd = crate::vm::spec::rec_open(p, rest.subrange(0, jb), 0);
    // The level and the count, then the scan for the open call below the
    // mark.
    assert(super::btenc::B_ZERO < e3.blk.len() && e3.blk[super::btenc::B_ZERO as int] == 0);
    let (j4, e4) = super::btverb::lemma_vlv(is, e3, mem, vv);
    lemma_then(is, d, e3, e4, mem, ja, j4);
    let below = rest.subrange(0, jb);
    super::btgroup::lemma_stack_prefix(d.fr, p, l, rest, jb);
    assert(e4.m.x[6] == mem.frames + 8 * (jb * fw));
    assert(e4.m.x[14] == m64() - 1 - (below.len() - jb));
    assert(mem.frames + 8 * (below.len() * fw) < m64()) by {
        lemma_fw(l, jb);
    }
    let (j5, e5, jj) = super::btrecrun::lemma_rscan(is, e4, mem, p, l, below, vv + 3, vv + 25, jb, 0);
    let jt = ja + j4;
    lemma_then(is, d, e4, e5, mem, jt, j5);
    assert(below.subrange(0, jb) =~= below);
    if e5.m.pc == vv + 25 {
        // No open call below the mark: the attempt ends as a `(*SKIP)`.
        assert(bnd == -1);
        assert(e5.m.x[2] == pos);
        return lemma_skipn_vend(is, mem, p, l, v, d, rest, e5, jt + j5, y, pos, vv + 25);
    }
    // The open call's mark `jj`, back on top.
    assert(bnd == jj);
    let b = jj;
    let rp = super::btsim::repush_insns(vv + 20, l);
    let bb = seq![b_to(vv + 24, l.back)];
    let x6 = e5.m.x[6];
    assert(x6 == mem.frames + 8 * (b * fw));
    lemma_fw(l, b);
    lemma_fw(l, rest.len() as int);
    assert((b + 1) * fw <= rest.len() * fw) by (nonlinear_arith)
        requires
            b + 1 <= jb < rest.len(),
            fw >= 0,
    ;
    lemma_at(is, vv + 20, rp, 0);
    super::btref::lemma_s_addimm(is, e5, mem, 16, 6, fsb_l(l) as u32);
    let g4 = exec_b(is, e5, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod((x6 + fsb_l(l)) as nat, m64() as nat);
    assert(g4.m.x[16] == mem.frames + 8 * ((b + 1) * fw));
    lemma_at(is, vv + 20, rp, 1);
    lemma_s_cmpreg(is, g4, mem, 16, 7);
    let g5 = exec_b(is, g4, mem, 1)->0;
    lemma_at(is, vv + 20, rp, 2);
    lemma_s_bc(is, g5, mem, Cond::Hi, bail_pc());
    let g6 = exec_b(is, g5, mem, 1)->0;
    assert(g6.m.pc == vv + 23);
    lemma_at(is, vv + 20, rp, 3);
    lemma_s_mov616(is, g6, mem);
    let g7 = exec_b(is, g6, mem, 1)->0;
    lemma_at(is, vv + 24, bb, 0);
    lemma_s_b(is, g7, mem, l.back);
    let e = exec_b(is, g7, mem, 1)->0;
    let jz = jt + j5;
    lemma_then(is, d, e5, g4, mem, jz, 1);
    lemma_then(is, d, g4, g5, mem, jz + 1, 1);
    lemma_then(is, d, g5, g6, mem, jz + 2, 1);
    lemma_then(is, d, g6, g7, mem, jz + 3, 1);
    lemma_then(is, d, g7, e, mem, jz + 4, 1);
    let cut = rest.subrange(0, b + 1);
    // BT-link S2: the cut keeps the open call, so its link.
    if l.rec {
        super::btlink::lemma_link_open(d.blk[super::btsim::blink(l)], d.fr, mem.frames, p, l, rest);
    }
    super::btgroup::lemma_stack_prefix(d.fr, p, l, rest, b + 1);
    assert(cut.len() * fw == (b + 1) * fw);
    super::btscs::lemma_rs_inv_prefix(l, rest, v.whole.len() as int, b + 1);
    assert(super::btnative::rel_nl(e, mem, p, l, v, cut));
    assert(l.rec ==> super::btlink::link_ok(e.blk[super::btsim::blink(l)], e.fr, mem.frames, p, l, cut));
    assert(rel_core(e, mem, p, l, v, cut));
    assert(super::btnative::at_back(e, mem, p, l, v, cut, (f - 1) as nat));
    Way { j: jz + 5, e, nx: Nx::Back(cut, (f - 1) as nat) }
}

/// Code with a `(*SKIP:NAME)` is of a program with no lookaround
/// ([`skipn_ok`]): what `spec_csm_rv::lemma_run_csm_rv` asks beside
/// recursion (#2329, `btcall::rec_verbs_m`).
pub(crate) proof fn lemma_skip_no_look(is: Seq<Insn>, p: Program<u8>, l: BtLay)
    requires
        bt_code(is, p, l),
    ensures
        no_skip_name(p) || no_look(p),
{
    if !no_skip_name(p) {
        let k = choose|k: int| 0 <= k < p.insts@.len() && !(#[trigger] skip_named(p, k) is None);
        assert(super::btsim::bt_code_u(is, p, l));
        assert(inst_ok(p, l, k));
        reveal(inst_ok);
        assert(p.insts@[k] is Verb);
        assert(!crate::vm::spec::accept_at(p, k));
        assert(skipn_ok(p, l, k));
    }
}

/// `spec::rec_open` over frames none of which above `j` is a call's or
/// a return's is `rec_open` over the first `j`.
proof fn lemma_rec_open_tail(p: Program<u8>, st: Seq<ChoiceC>, j: int, i: int)
    requires
        0 <= j <= i <= st.len(),
        forall|jj: int| j <= jj < i ==> !(#[trigger] st[jj] is Rec),
    ensures
        crate::vm::spec::rec_open(p, st.subrange(0, i), 0) == crate::vm::spec::rec_open(p, st.subrange(0, j), 0),
    decreases i,
{
    if i > j {
        let s = st.subrange(0, i);
        assert(s.last() == st[i - 1]);
        assert(s.drop_last() =~= st.subrange(0, i - 1));
        lemma_rec_open_tail(p, st, j, i - 1);
    }
}

/// The frame `jb` the scan found beside recursion is the search's
/// (BT-skipname-rec): backtracking onto the `(*SKIP:NAME)` at `y` cuts to
/// the innermost open call below the mark (`spec::rec_open`, which is
/// `spec_csm::vm_back_csm`'s boundary there), and with none ends the
/// attempt as a `(*SKIP)` to the mark's position.
#[verifier::spinoff_prover]
proof fn lemma_skipnr_search(
    fr: Seq<int>,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    mem: BMem,
    rest: Seq<ChoiceC>,
    y: Config,
    nm: u32,
    jb: int,
    f: nat,
)
    requires
        stack_enc(fr, p, l, rest),
        no_look(p),
        super::btrecurse::recs_ok(p, l),
        !l.napl,
        !l.scs,
        forall|t: int| 0 <= t < nsites(l) ==> 0 <= #[trigger] l.sitek[t] < p.insts@.len(),
        skip_named(p, y.pc) == Some(nm),
        0 <= jb < rest.len(),
        sites_below(p, l.sitek, nm, nsites(l)).contains(fr[jb * fw_l(l)]),
        forall|jj: int| jb < jj < rest.len() ==> !sites_below(p, l.sitek, nm, nsites(l)).contains(#[trigger] fr[jj * fw_l(l)]),
        forall|jj: int| jb < jj < rest.len() ==> !(l.c0 <= #[trigger] fr[jj * fw_l(l)] < l.m0),
        f >= 1,
    ensures
        ({
            let b = crate::vm::spec::rec_open(p, rest.subrange(0, jb), 0);
            &&& crate::vm::spec::rec_open(p, rest, 0) == b
            &&& -1 <= b < jb
            &&& back_t(p, l, v, mem, rest.push(ChoiceC::Verb(y)), f) == if b < 0 {
                end_t(mem, y, Ended::Skip(snap(rest[jb]).pos))
            } else {
                back_t(p, l, v, mem, rest.subrange(0, b + 1), (f - 1) as nat)
            }
            // BT-verbs-mur (#2463): the search's next step.
            &&& skip_search(p, rest, nm) is Mark
            &&& crate::vm::spec::skip_next(p, rest, nm) == if b < 0 {
                crate::vm::spec::SkipNext::End(snap(rest[jb]).pos)
            } else {
                crate::vm::spec::SkipNext::Back(rest.subrange(0, b + 1))
            }
        }),
        fr[jb * fw_l(l) + 1] == snap(rest[jb]).pos,
        0 <= jb * fw_l(l),
        jb * fw_l(l) + 1 < fr.len(),
{
    let fw = fw_l(l);
    let st = rest.push(ChoiceC::Verb(y));
    lemma_sites_below(p, l.sitek, nm, nsites(l));
    assert(frame_enc(fr, jb * fw, p, l, rest[jb]));
    assert(skip_site(p, l.sitek, nm, fr[jb * fw]));
    // No call's or return's frame above the mark: their sites are in
    // `c0 .. m0`.
    assert forall|jj: int| jb < jj < rest.len() implies !(#[trigger] rest[jj] is Rec) by {
        assert(frame_enc(fr, jj * fw, p, l, rest[jj]));
        super::btrecrun::lemma_site_rec(fr, jj * fw, p, l, rest[jj]);
    }
    assert forall|jj: int| jb < jj < rest.len() implies !skip_site(p, l.sitek, nm, #[trigger] fr[jj * fw]) by {
        assert(frame_enc(fr, jj * fw, p, l, rest[jj]));
        if skip_site(p, l.sitek, nm, fr[jj * fw]) {
            assert(sites_below(p, l.sitek, nm, nsites(l)).contains(fr[jj * fw]));
        }
    }
    lemma_skip_found(fr, p, l, rest, nm, jb, rest.len() as int);
    assert(rest.subrange(0, rest.len() as int) =~= rest);
    assert(st.drop_last() =~= rest);
    assert(st[jb] == rest[jb]);
    crate::vm::spec::lemma_skip_search(p, rest, nm);
    assert(rest[jb] is Verb);
    // The boundary below the mark is the open call's.
    let below = rest.subrange(0, jb);
    let mpc = snap(rest[jb]).pc;
    assert(crate::vm::spec::rv_free(p, mpc)) by {
        assert forall|s: int| 0 <= s < p.insts@.len() implies (#[trigger] p.insts@[s] matches Inst::LookStart {
            look,
            end,
            cond_no,
        } ==> (s < mpc < end as int ==> !look.negated && cond_no is None)) by {
            assert(!(p.insts@[s] is LookStart));
        }
    }
    crate::vm::spec::lemma_rv_vb(p, below, mpc, 0, 0);
    crate::vm::spec::lemma_rec_open(p, below, 0);
    assert forall|jj: int| jb <= jj < rest.len() implies !(#[trigger] rest[jj] is Rec) by {}
    lemma_rec_open_tail(p, rest, jb, rest.len() as int);
    crate::vm::spec_csm::lemma_back_csm_unfold(p, l.ctx, v, mem.last, st, f);
    assert(verb_kind_m(p, y.pc) is None);
    assert(!super::btnapl::closed_fr(l, rest[jb]) && !super::btscs::rs_fr(l, rest[jb]));
    lemma_fw(l, jb);
}

/// A `(*SKIP)`'s end at `at` ([`vend_insns`]), from `d3` (`j` steps past
/// `d`) with x2 at `pos`: x2 into `B_END`, the code of `(*SKIP)` into
/// `B_AT`, and the no-match exit, the marks the end's (none, and
/// `B_LAST`'s, which the end leaves).
#[verifier::spinoff_prover]
proof fn lemma_skipn_vend(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    d: Bm,
    rest: Seq<ChoiceC>,
    d3: Bm,
    j: nat,
    y: Config,
    pos: int,
    at: int,
) -> (w: Way)
    requires
        0 <= y.pc < p.insts@.len(),
        skipn_ok(p, l, y.pc),
        super::btsim::d0(l) + l.data.len() <= 0x1000,
        rel_core(d, mem, p, l, v, rest),
        at_code(is, at, vend_insns(at, true, l.dw[y.pc])),
        place(at),
        place(at + 3),
        exec_b(is, d, mem, j) == Some(d3),
        j >= 1,
        d3.m.pc == at,
        regs_ok(d3.m),
        d3.blk == d.blk,
        d3.m.x[2] == pos,
    ensures
        way_ok(is, mem, p, l, v, d, w, end_t(mem, y, Ended::Skip(pos))),
        w.nx is Verb,
{
    let dw = l.dw[y.pc];
    let tl = vend_insns(at, true, dw);
    let t = end_t(mem, y, Ended::Skip(pos));
    assert(super::btsim::d0(l) <= dw < super::btsim::d0(l) + l.data.len());
    assert(d.blk[dw] == vcode(Some(VerbKind::Skip))) by {
        assert(d.blk[super::btsim::d0(l) + (dw - super::btsim::d0(l))] == l.data[dw - super::btsim::d0(l)]);
    }
    lemma_vk_code(Some(VerbKind::Skip));
    lemma_at(is, at, tl, 0);
    lemma_s_str(is, d3, mem, 2, B_END);
    let d4 = exec_b(is, d3, mem, 1)->0;
    assert(d4.blk[dw] == vcode(Some(VerbKind::Skip))) by {
        assert(dw != B_END);
    }
    lemma_at(is, at, tl, 1);
    assert(tl[1] == Insn::LdrBlk { t: 11, k: dw as u32 });
    assert((dw as u32) as int == dw);
    lemma_s_ldr(is, d4, mem, 11, dw as u32);
    let d5 = exec_b(is, d4, mem, 1)->0;
    assert(d5.m.x[11] == vcode(Some(VerbKind::Skip)));
    lemma_at(is, at, tl, 2);
    lemma_s_str(is, d5, mem, 11, B_AT);
    let d6 = exec_b(is, d5, mem, 1)->0;
    lemma_at(is, at, tl, 3);
    lemma_s_b(is, d6, mem, nomatch_pc());
    let e = exec_b(is, d6, mem, 1)->0;
    lemma_then(is, d, d3, d4, mem, j, 1);
    lemma_then(is, d, d4, d5, mem, j + 1, 1);
    lemma_then(is, d, d5, d6, mem, j + 2, 1);
    lemma_then(is, d, d6, e, mem, j + 3, 1);
    assert(e.blk[B_AT as int] == vcode(Some(VerbKind::Skip)));
    assert(e.blk[B_END as int] == pos);
    assert(vanswer(e.blk) == Some(Ended::Skip(pos)));
    // The end's marks: none, and `B_LAST`'s, which the end leaves.
    reveal(super::btnative::blast_ok);
    reveal(super::btnative::verb_marks);
    assert(e.blk[super::btsim::blast(l)] == d.blk[super::btsim::blast(l)]);
    super::btnative::lemma_dec_mark(mem.last);
    assert(super::btnative::verb_marks(e, l, t));
    Way { j: j + 4, e, nx: Nx::Verb }
}

// ---- The certificate (JS1, JS2) ----

/// The facts of a `(*SKIP:NAME)`'s resume template ([`skipn_res_insns`],
/// `btcert::res_f`'s arm): its charge's, the scan's ([`sscan_f`]), the
/// bound's ([`guard_f`]) and the end's from `btcert::bd`. Opaque, as the
/// template is.
#[verifier::opaque]
pub(crate) open spec fn skipn_res_f(l: BtLay, k: int, p: Program<u8>) -> Seq<super::btcheck::Facts> {
    let m = skipn_sites(p, l, k).len() as int;
    if m == 0 && no_recurse(p) {
        // BT-skipname-ign: a marker's (`btcert::verb_res_f`).
        super::btcert::chg_f(1, super::btcert::rs()) + seq![super::btcert::bd()]
    } else if m == 0 {
        // BT-skipname-ign-rec (#2444).
        super::btcert::chg_f(1, super::btcert::rs()) + skipir_f()
    } else if !no_recurse(p) {
        // BT-skipname-rec: `btcert::verb_res_f`'s BT-recurse-v arm past
        // the bound.
        super::btcert::chg_f(1, super::btcert::rs()) + sscanr_f(m) + guard_f() + svrec_f()
    } else if hid_route(p, l) {
        // BT-skipname-hid (#2471).
        super::btcert::chg_f(1, super::btcert::rs()) + skips_f(m)
    } else {
        super::btcert::chg_f(1, super::btcert::rs()) + sscan_f(m) + guard_f() + super::btcert::same(4, super::btcert::bd())
    }
}

/// The facts of [`skipir_scan`] (BT-skipname-ign-rec, #2444): the pop
/// guard's from the charge's `btcert::bd` (paid, as the branch back to
/// the backtrack routine needs) up to the top frame's load,
/// `btcert::vgf` at the load and the compares, then the call link's
/// (`btreccert::link_f` of `btcert::bd`) past its load from the block,
/// its last `btcert::vgf` again.
pub(crate) open spec fn skipir_f() -> Seq<super::btcheck::Facts> {
    let b = super::btcert::bd();
    let w = skipir_w();
    seq![b, super::btcheck::Facts { sd: true, ..b }, super::btcheck::Facts { sd: true, f164: true, ..b }]
        + super::btcert::same(5, w) + seq![w, super::btcheck::Facts { s8: true, ..w }] + super::btreccert::link_f(
        b,
    ).subrange(1, 11)
}

/// The facts of [`skips_scan`] for `m` sites (BT-skipname-hid, #2471):
/// [`skipir_f`]'s, with [`skipir_w`] at the frame's load and at each of
/// the sites' compares. Opaque, as [`skips_insns`] ([`lemma_skips_f_len`]).
#[verifier::opaque]
pub(crate) open spec fn skips_f(m: int) -> Seq<super::btcheck::Facts> {
    let b = super::btcert::bd();
    let w = skipir_w();
    seq![b, super::btcheck::Facts { sd: true, ..b }, super::btcheck::Facts { sd: true, f164: true, ..b }]
        + super::btcert::same(1 + 2 * m, w) + seq![w, super::btcheck::Facts { s8: true, ..w }]
        + super::btreccert::link_f(b).subrange(1, 11)
}

/// The facts at [`skipir_scan`]'s frame load, the round's head, and its
/// compares: the frame at x16 in the region, a call charged, the credit
/// not fallen (so the round's branch back needs its charge, JS2).
pub(crate) open spec fn skipir_w() -> super::btcheck::Facts {
    super::btcheck::Facts { fx: true, ..super::btcert::lp() }
}

/// The facts of [`sscanr_insns`] for `m` sites: [`sscan_f`]'s, with
/// `btcert::vgf` at the four words of the recursion's sites' compares.
pub(crate) open spec fn sscanr_f(m: int) -> Seq<super::btcheck::Facts> {
    super::btcert::bscan_f().subrange(0, 5) + super::btcert::same(4 + 2 * m, super::btcert::vgf()) + seq![super::btcert::vgf()]
}

/// The facts of `btsim::vrec_insns` with `(*SKIP)`'s end, as
/// `btcert::verb_res_f`'s BT-recurse-v arm has them past the charge.
pub(crate) open spec fn svrec_f() -> Seq<super::btcheck::Facts> {
    super::btcert::same(3, super::btcert::lp()) + super::btreccert::round_fc(true) + super::btcert::repush_f() + seq![
        super::btcert::rs(),
    ] + super::btcert::same(4, super::btcert::lp())
}

/// The facts of the scan for `m` sites ([`sscan_insns`]): the boundary
/// scan's (`btcert::bscan_f`) up to the site's load, then
/// `btcert::vgf` at each compare and branch and at the branch back.
pub(crate) open spec fn sscan_f(m: int) -> Seq<super::btcheck::Facts> {
    super::btcert::bscan_f().subrange(0, 5) + super::btcert::same(2 * m, super::btcert::vgf()) + seq![super::btcert::vgf()]
}

/// The facts of the bound ([`sguard_insns`]), as the backtrack routine's
/// pop's: the frame's position loaded, then compared.
pub(crate) open spec fn guard_f() -> Seq<super::btcheck::Facts> {
    let g = super::btcheck::Facts { le: false, ..super::btcert::vgf() };
    seq![super::btcert::vgf(), g, super::btcert::fcf(g)]
}

/// `btcert::res_f` of a `(*SKIP:NAME)` is [`skipn_res_f`], as long as its
/// template, from `btcert::rs`.
pub(crate) proof fn lemma_skipn_res_f_len(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        skip_named(p, k) is Some,
    ensures
        super::btcert::res_f(p, l, k) == skipn_res_f(l, k, p),
        super::btcert::res_f(p, l, k).len() == resume_insns(p, l, k).len(),
        super::btcert::res_f(p, l, k)[0] == super::btcert::rs(),
{
    reveal(super::btcert::res_f);
    reveal(skipn_res_f);
    lemma_skipn_res_is(p, l, k);
    lemma_skipn_res_len(p, l, k, l.res[l.site[k]]);
    let m = skipn_sites(p, l, k).len() as int;
    let c = super::btcert::chg_f(1, super::btcert::rs());
    if m == 0 && no_recurse(p) {
        assert((c + seq![super::btcert::bd()])[0] == c[0]);
    } else if m == 0 {
        assert(skipir_f().len() == 20);
        assert((c + skipir_f())[0] == c[0]);
    } else if !no_recurse(p) {
        assert(sscanr_f(m).len() == 10 + 2 * m);
        assert(svrec_f().len() == 29);
        assert((c + sscanr_f(m) + guard_f() + svrec_f())[0] == c[0]);
    } else if hid_route(p, l) {
        // BT-skipname-hid (#2471).
        lemma_skips_f_len(m);
        assert((c + skips_f(m))[0] == c[0]);
    } else {
        assert((c + sscan_f(m) + guard_f() + super::btcert::same(4, super::btcert::bd()))[0] == c[0]);
    }
}

/// `btcert::lemma_res_verb` at a `(*SKIP:NAME)`'s site: its template is
/// certified from its facts.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_skipn_res_cert(
    is: Seq<Insn>,
    fs: Seq<super::btcheck::Facts>,
    sh: super::btcheck::Shape,
    l: BtLay,
    p: Program<u8>,
    k: int,
    q: int,
)
    requires
        super::btcert::lctx(is, fs, sh, l),
        sh.bw as int == super::btsim::d0(l) + l.data.len(),
        nsites(l) <= 1023,
        0 <= k < p.insts@.len(),
        p.insts@[k] is Verb,
        inst_ok(p, l, k),
        l.site[k] != -1,
        l.back < q,
        q == l.res[l.site[k]],
        skip_named(p, k) is Some,
        at_code(is, q, resume_insns(p, l, k)),
        super::btcert::at_f(fs, q, super::btcert::res_f(p, l, k)),
        q + resume_insns(p, l, k).len() <= is.len(),
    ensures
        super::btcert::res_f(p, l, k).len() == resume_insns(p, l, k).len() >= 1,
        super::btcert::res_f(p, l, k)[0] == super::btcert::rs(),
        forall|x: int| q <= x < q + resume_insns(p, l, k).len() ==> #[trigger] super::btcert::lok(is, fs, sh, x),
{
    lemma_skipn_res_f_len(p, l, k);
    lemma_skipn_res_is(p, l, k);
    lemma_skipn_res_len(p, l, k, q);
    assert(skipn_ok(p, l, k)) by {
        reveal(inst_ok);
        assert(!crate::vm::spec::accept_at(p, k));
    }
    if skipn_sites(p, l, k).len() == 0 && !no_recurse(p) {
        // BT-skipname-ign-rec (#2444).
        lemma_skipir_cert(is, fs, sh, l, p, k, q);
    } else if skipn_sites(p, l, k).len() == 0 {
        // BT-skipname-ign.
        lemma_skipi_cert(is, fs, sh, l, p, k, q);
    } else if !no_recurse(p) {
        // BT-skipname-rec.
        lemma_skipnr_cert(is, fs, sh, l, p, k, q);
    } else if hid_route(p, l) {
        // BT-skipname-hid (#2471).
        lemma_skips_cert(is, fs, sh, l, p, k, q);
    } else {
        lemma_skipn_cert(is, fs, sh, l, p, k, q);
    }
}

/// [`skipn_res_insns`]' recursion arm at `q` is certified from
/// [`skipn_res_f`]'s (BT-skipname-rec, #2329).
#[verifier::spinoff_prover]
proof fn lemma_skipnr_cert(
    is: Seq<Insn>,
    fs: Seq<super::btcheck::Facts>,
    sh: super::btcheck::Shape,
    l: BtLay,
    p: Program<u8>,
    k: int,
    q: int,
)
    requires
        super::btcert::lctx(is, fs, sh, l),
        sh.bw as int == super::btsim::d0(l) + l.data.len(),
        nsites(l) <= 1023,
        0 <= k < p.insts@.len(),
        skipn_ok(p, l, k),
        !no_recurse(p),
        skipn_sites(p, l, k).len() > 0,
        8 <= q,
        l.back < q,
        at_code(is, q, skipn_res_insns(p, l, k, q)),
        super::btcert::at_f(fs, q, skipn_res_f(l, k, p)),
        q + skipn_res_insns(p, l, k, q).len() <= is.len(),
    ensures
        forall|x: int| q <= x < q + skipn_res_insns(p, l, k, q).len() ==> #[trigger] super::btcert::lok(is, fs, sh, x),
{
    reveal(skipn_res_insns);
    reveal(skipn_res_f);
    let ss = skipn_sites(p, l, k);
    let m = ss.len() as int;
    let nm = skip_named(p, k)->0;
    lemma_sites_below(p, l.sitek, nm, nsites(l));
    let fd = q + 12 + 2 * m;
    let v = q + 15 + 2 * m;
    lemma_sdisp_len(q + 11, ss, 0, fd);
    let c = chg_insns(q, 1);
    let sc = sscanr_insns(q + 2, l, ss);
    let g = sguard_insns(fd);
    let dw = l.dw[k];
    let vr = super::btsim::vrec_insns(v, l, true, dw);
    let cf = super::btcert::chg_f(1, super::btcert::rs());
    let sf = sscanr_f(m);
    let gf = guard_f();
    let vf = svrec_f();
    assert(sc.len() == 10 + 2 * m);
    assert(sf.len() == 10 + 2 * m);
    let r = skipn_res_insns(p, l, k, q);
    assert(r == c + sc + g + vr);
    assert(skipn_res_f(l, k, p) == cf + sf + gf + vf);
    lemma_at_code_split(is, q, c + sc + g, vr);
    lemma_at_code_split(is, q, c + sc, g);
    lemma_at_code_split(is, q, c, sc);
    super::btcert::lemma_at_f_split(fs, q, cf + sf + gf, vf);
    super::btcert::lemma_at_f_split(fs, q, cf + sf, gf);
    super::btcert::lemma_at_f_split(fs, q, cf, sf);
    assert(vr.len() == 29);
    assert(vf.len() == 29);
    // The charge.
    assert(fs[q + 2] == super::btcert::lp()) by {
        assert(sf[0] == super::btcert::bscan_f()[0]);
    }
    assert(super::btcheck::sub(fs[q + 2], super::btcert::charged(super::btcert::rs())));
    super::btcert::lemma_chg(is, fs, sh, l, q, 1, super::btcert::rs());
    // The scan.
    assert forall|i: int| 0 <= i < ss.len() implies 0 <= #[trigger] ss[i] < 0x400 by {
        assert(ss[i] == sites_below(p, l.sitek, nm, nsites(l))[i]);
    }
    assert(fs[fd] == super::btcert::vgf()) by {
        assert(fs[fd + 0] == gf[0]);
    }
    lemma_sscanr_cert(is, fs, sh, l, q + 2, ss);
    // The bound.
    assert(fs[fd + 3] == super::btcert::lp()) by {
        assert(fs[(fd + 3) + 0] == vf[0]);
    }
    lemma_guard_cert(is, fs, sh, l, fd);
    // The cut.
    assert(super::btsim::d0(l) <= dw < sh.bw);
    lemma_svrec_cert(is, fs, sh, l, v, dw);
    assert forall|x: int| q <= x < q + r.len() implies #[trigger] super::btcert::lok(is, fs, sh, x) by {
        if x < q + 2 {
            assert(q <= x < q + super::btsim::chg_len(1));
        }
    }
}

/// `btsim::vrec_insns` at `v` with `(*SKIP)`'s end is certified from
/// [`svrec_f`] (`btcert::lemma_vrec_cert`'s steps past the charge).
#[verifier::spinoff_prover]
proof fn lemma_svrec_cert(
    is: Seq<Insn>,
    fs: Seq<super::btcheck::Facts>,
    sh: super::btcheck::Shape,
    l: BtLay,
    v: int,
    dw: int,
)
    requires
        super::btcert::lctx(is, fs, sh, l),
        8 <= v,
        l.back < v,
        super::btsim::d0(l) <= dw < sh.bw,
        0 <= l.c0 < 0x100 && 0 <= l.e0 < 0x100 && 1 <= l.m0 <= 0x100,
        at_code(is, v, super::btsim::vrec_insns(v, l, true, dw)),
        super::btcert::at_f(fs, v, svrec_f()),
        v + 29 <= is.len(),
    ensures
        forall|x: int| v <= x < v + 29 ==> #[trigger] super::btcert::lok(is, fs, sh, x),
{
    let a = super::btsim::vlv_insns();
    let sr = super::btrecurse::scan_round(v + 3, l, v + 25);
    let rp = super::btsim::repush_insns(v + 20, l);
    let bb = seq![b_to(v + 24, l.back)];
    let ve = vend_insns(v + 25, true, dw);
    let fa = super::btcert::same(3, super::btcert::lp());
    let fr = super::btreccert::round_fc(true);
    let fp = super::btcert::repush_f();
    let fb = seq![super::btcert::rs()];
    let fe = super::btcert::same(4, super::btcert::lp());
    assert(super::btsim::vrec_insns(v, l, true, dw) == a + sr + rp + bb + ve);
    lemma_at_code_split(is, v, a + sr + rp + bb, ve);
    lemma_at_code_split(is, v, a + sr + rp, bb);
    lemma_at_code_split(is, v, a + sr, rp);
    lemma_at_code_split(is, v, a, sr);
    super::btcert::lemma_at_f_split(fs, v, fa + fr + fp + fb, fe);
    super::btcert::lemma_at_f_split(fs, v, fa + fr + fp, fb);
    super::btcert::lemma_at_f_split(fs, v, fa + fr, fp);
    super::btcert::lemma_at_f_split(fs, v, fa, fr);
    // The level and the count.
    assert forall|j: int| 0 <= j < 3 implies fs[v + j] == super::btcert::lp() && is[v + j] == #[trigger] a[j] by {
        lemma_at(is, v, a, j);
    }
    assert(fs[v + 3] == fr[0]);
    assert(super::btenc::B_ZERO < sh.bw);
    assert(super::btcert::lok(is, fs, sh, v));
    assert(super::btcert::lok(is, fs, sh, v + 1));
    assert(super::btcert::lok(is, fs, sh, v + 2));
    // The round, its found and none targets.
    assert(fs[v + 20] == fp[0]);
    assert(fs[v + 25] == fe[0]);
    super::btreccert::lemma_round_cert_c(is, fs, sh, l, v + 3, v + 25, true);
    assert(fs[v + 24] == fb[0]);
    lemma_srepush_cert(is, fs, sh, l, v + 20);
    lemma_at(is, v + 24, bb, 0);
    super::btcert::lemma_b_hd(is, fs, sh, l, v + 24, l.back, super::btcert::rs());
    super::btcert::lemma_vend_cert(is, fs, sh, l, v + 25, true, dw, super::btcert::lp());
    assert forall|x: int| v <= x < v + 29 implies #[trigger] super::btcert::lok(is, fs, sh, x) by {
        if v <= x < v + 3 {
            assert(super::btcert::lok(is, fs, sh, v + (x - v)));
        } else if x == v + 24 {
        }
    }
}

/// `btcert::lemma_repush_cert`, for [`lemma_skipnr_cert`]: the
/// boundary's frame put back at `q` (`btsim::repush_insns`) is certified
/// from `btcert::repush_f`, `btcert::rs` after it.
#[verifier::spinoff_prover]
proof fn lemma_srepush_cert(is: Seq<Insn>, fs: Seq<super::btcheck::Facts>, sh: super::btcheck::Shape, l: BtLay, q: int)
    requires
        super::btcert::lctx(is, fs, sh, l),
        8 <= q,
        at_code(is, q, super::btsim::repush_insns(q, l)),
        super::btcert::at_f(fs, q, super::btcert::repush_f()),
        q + 4 < fs.len(),
        fs[q + 4] == super::btcert::rs(),
    ensures
        forall|x: int| q <= x < q + 4 ==> #[trigger] super::btcert::lok(is, fs, sh, x),
{
    let ts = super::btsim::repush_insns(q, l);
    let ft = super::btcert::repush_f();
    super::btcert::lemma_br(q + 2, bail_pc());
    assert(super::btcheck::fsb(sh) == fsb_l(l));
    assert(fsb_l(l) < 0x1000);
    assert((fsb_l(l) as u32) as int == fsb_l(l));
    assert forall|j: int| 0 <= j < 4 implies fs[q + j] == #[trigger] ft[j] && is[q + j] == ts[j] by {
        lemma_at(is, q, ts, j);
    }
    assert(super::btcert::lok(is, fs, sh, q + 0)) by {
        assert(fs[q + 1] == ft[1]);
    }
    assert(super::btcert::lok(is, fs, sh, q + 1)) by {
        assert(fs[q + 2] == ft[2]);
    }
    assert(super::btcert::lok(is, fs, sh, q + 2)) by {
        assert(fs[q + 3] == ft[3]);
    }
    assert(super::btcert::lok(is, fs, sh, q + 3));
    assert forall|x: int| q <= x < q + 4 implies #[trigger] super::btcert::lok(is, fs, sh, x) by {
        assert(super::btcert::lok(is, fs, sh, q + (x - q)));
    }
}

/// [`sscanr_insns`] at `q` is certified from [`sscanr_f`], with
/// `btcert::vgf` at the frame found and past it.
#[verifier::spinoff_prover]
proof fn lemma_sscanr_cert(
    is: Seq<Insn>,
    fs: Seq<super::btcheck::Facts>,
    sh: super::btcheck::Shape,
    l: BtLay,
    q: int,
    ss: Seq<int>,
)
    requires
        super::btcert::lctx(is, fs, sh, l),
        8 <= q,
        forall|i: int| 0 <= i < ss.len() ==> 0 <= #[trigger] ss[i] < 0x400,
        ss.len() <= 1023,
        0 <= l.c0 < 0x100 && 1 <= l.m0 <= 0x100,
        at_code(is, q, sscanr_insns(q, l, ss)),
        super::btcert::at_f(fs, q, sscanr_f(ss.len() as int)),
        q + 10 + 2 * ss.len() < fs.len(),
        fs[q + 10 + 2 * ss.len()] == super::btcert::vgf(),
    ensures
        forall|x: int| q <= x < q + 10 + 2 * ss.len() ==> #[trigger] super::btcert::lok(is, fs, sh, x),
{
    let m = ss.len() as int;
    let found = q + 10 + 2 * m;
    let ts = sscanr_insns(q, l, ss);
    let ft = sscanr_f(m);
    let ds = sdisp_insns(q + 9, ss, 0, found);
    lemma_sdisp_len(q + 9, ss, 0, found);
    assert(ts.len() == 10 + 2 * m);
    assert(ft.len() == 10 + 2 * m);
    super::btcert::lemma_br(q + 2, bail_pc());
    super::btcert::lemma_br(q + 6, q + 9);
    super::btcert::lemma_br(q + 8, bail_pc());
    super::btcert::lemma_br(q + 9 + 2 * m, q);
    assert(super::btcheck::fsb(sh) == fsb_l(l));
    assert(fsb_l(l) < 0x1000);
    assert((fsb_l(l) as u32) as int == fsb_l(l));
    assert forall|j: int| 0 <= j < 10 + 2 * m implies fs[q + j] == #[trigger] ft[j] && is[q + j] == ts[j] by {
        lemma_at(is, q, ts, j);
    }
    let bf = super::btcert::bscan_f();
    assert forall|j: int| 0 <= j < 5 implies #[trigger] ft[j] == bf[j] by {}
    assert forall|j: int| 5 <= j < 10 + 2 * m implies #[trigger] ft[j] == super::btcert::vgf() by {}
    assert(super::btcert::lok(is, fs, sh, q + 0)) by {
        assert(fs[q + 1] == ft[1]);
    }
    assert(super::btcert::lok(is, fs, sh, q + 1)) by {
        assert(fs[q + 2] == ft[2]);
    }
    assert(super::btcert::lok(is, fs, sh, q + 2)) by {
        assert(fs[q + 3] == ft[3]);
    }
    assert(super::btcert::lok(is, fs, sh, q + 3)) by {
        assert(fs[q + 4] == ft[4]);
    }
    assert(super::btcert::lok(is, fs, sh, q + 4)) by {
        assert(fs[q + 5] == ft[5]);
    }
    assert forall|j: int| 5 <= j < 9 implies #[trigger] super::btcert::lok(is, fs, sh, q + j) by {
        assert(fs[q + j] == super::btcert::vgf());
        assert(fs[q + j + 1] == ft[j + 1]);
        assert(fs[q + 9] == ft[9]);
    }
    assert forall|x: int| q + 9 <= x < q + 9 + 2 * m implies #[trigger] super::btcert::lok(is, fs, sh, x) by {
        let j = x - q - 9;
        lemma_sdisp_at(q + 9, ss, 0, found, j);
        assert(ts[x - q] == ds[j]);
        lemma_at(is, q, ts, x - q);
        assert(is[x] == ds[j]);
        assert(fs[q + (x - q)] == ft[x - q]);
        assert(ft[x - q] == super::btcert::vgf());
        assert(fs[x] == super::btcert::vgf());
        assert(fs[q + (x + 1 - q)] == ft[x + 1 - q]);
        assert(ft[x + 1 - q] == super::btcert::vgf());
        assert(fs[x + 1] == super::btcert::vgf());
        if j % 2 == 1 {
            super::btcert::lemma_br(x, found);
        }
    }
    assert(super::btcert::lok(is, fs, sh, q + 9 + 2 * m)) by {
        assert(ts[9 + 2 * m] == b_to(q + 9 + 2 * m, q));
        assert(fs[q + (9 + 2 * m)] == ft[9 + 2 * m] && is[q + (9 + 2 * m)] == ts[9 + 2 * m]);
        assert(ft[9 + 2 * m] == super::btcert::vgf());
        assert(fs[q] == ft[0]);
    }
    assert forall|x: int| q <= x < q + 10 + 2 * m implies #[trigger] super::btcert::lok(is, fs, sh, x) by {
        assert(super::btcert::lok(is, fs, sh, q + (x - q)));
    }
}

/// [`skipir_insns`] at `q` is certified from [`skipn_res_f`]'s arm for it
/// (BT-skipname-ign-rec, #2444): the charge, the pop guard's words to
/// the top frame's load, the compares, and the call link's round.
#[verifier::spinoff_prover]
proof fn lemma_skipir_cert(
    is: Seq<Insn>,
    fs: Seq<super::btcheck::Facts>,
    sh: super::btcheck::Shape,
    l: BtLay,
    p: Program<u8>,
    k: int,
    q: int,
)
    requires
        super::btcert::lctx(is, fs, sh, l),
        skipn_ok(p, l, k),
        !no_recurse(p),
        skipn_sites(p, l, k).len() == 0,
        8 <= q,
        l.back < q,
        at_code(is, q, skipn_res_insns(p, l, k, q)),
        super::btcert::at_f(fs, q, skipn_res_f(l, k, p)),
        q + skipn_res_insns(p, l, k, q).len() <= is.len(),
    ensures
        forall|x: int| q <= x < q + skipn_res_insns(p, l, k, q).len() ==> #[trigger] super::btcert::lok(is, fs, sh, x),
{
    // BT-skipname-hid (#2471): the arm's words and facts, not the other
    // arms (revealed, this went from 43% to 71% of its rlimit).
    lemma_skipn_res_arms(p, l, k, q);
    lemma_skipn_res_f_ir(p, l, k);
    reveal(super::btcheck::t_link);
    reveal(super::btcheck::t_cbx9);
    assert(0 <= l.c0 < 0x100 && 1 <= l.m0 <= 0x100) by {
        reveal(rec_bounds);
    }
    let c = chg_insns(q, 1);
    let sc = skipir_scan(l, q);
    let cf = super::btcert::chg_f(1, super::btcert::rs());
    let sf = skipir_f();
    assert(sc.len() == 20);
    assert(sf.len() == 20);
    lemma_at_code_split(is, q, c, sc);
    super::btcert::lemma_at_f_split(fs, q, cf, sf);
    // The charge.
    assert(fs[q + 2] == super::btcert::bd()) by {
        assert(fs[q + 2 + 0] == sf[0]);
    }
    assert(super::btcheck::sub(fs[q + 2], super::btcert::charged(super::btcert::rs())));
    super::btcert::lemma_chg(is, fs, sh, l, q, 1, super::btcert::rs());
    // The scan.
    let a = q + 2;
    super::btcert::lemma_br(a + 2, l.back);
    super::btcert::lemma_br(a + 5, a + 8);
    super::btcert::lemma_br(a + 7, bail_pc());
    super::btcert::lemma_br(a + 9, bail_pc());
    super::btcert::lemma_br(a + 11, l.back);
    super::btcert::lemma_br(a + 13, bail_pc());
    super::btcert::lemma_br(a + 15, bail_pc());
    super::btcert::lemma_br(a + 18, bail_pc());
    super::btcert::lemma_br(a + 19, a + 3);
    assert(super::btcheck::fsb(sh) == fsb_l(l));
    assert(fsb_l(l) < 0x1000);
    assert((fsb_l(l) as u32) as int == fsb_l(l));
    assert forall|j: int| 0 <= j < 20 implies fs[a + j] == #[trigger] sf[j] && is[a + j] == sc[j] by {
        lemma_at(is, a, sc, j);
    }
    assert(fs[l.back] == super::btcert::hd());
    assert forall|j: int| 0 <= j < 19 implies #[trigger] super::btcert::lok(is, fs, sh, a + j) by {
        assert(fs[a + j] == sf[j]);
        assert(fs[a + j + 1] == sf[j + 1]);
        assert(fs[a + 3] == sf[3]);
        assert(fs[a + 8] == sf[8]);
    }
    assert(super::btcert::lok(is, fs, sh, a + 19)) by {
        assert(fs[a + 19] == sf[19] && is[a + 19] == sc[19]);
        assert(sc[19] == b_to(a + 19, a + 3));
        assert(sf[19] == super::btreccert::link_f(super::btcert::bd())[10]);
        assert(sf[19] == super::btcert::vgf());
        assert(fs[a + 3] == sf[3]);
        assert(sf[3] == skipir_w());
    }
    assert forall|x: int| q <= x < q + skipn_res_insns(p, l, k, q).len() implies #[trigger] super::btcert::lok(
        is,
        fs,
        sh,
        x,
    ) by {
        if x < q + 2 {
            assert(q <= x < q + super::btsim::chg_len(1));
        } else {
            assert(super::btcert::lok(is, fs, sh, a + (x - a)));
        }
    }
}

/// [`skips_insns`] at `q` is certified from [`skipn_res_f`]'s arm
/// (BT-skipname-hid, #2471), as [`lemma_skipir_cert`] with the sites'
/// compares ([`lemma_sscan_cert`]'s) in place of the recursion's.
#[verifier::spinoff_prover]
proof fn lemma_skips_cert(
    is: Seq<Insn>,
    fs: Seq<super::btcheck::Facts>,
    sh: super::btcheck::Shape,
    l: BtLay,
    p: Program<u8>,
    k: int,
    q: int,
)
    requires
        super::btcert::lctx(is, fs, sh, l),
        nsites(l) <= 1023,
        0 <= k < p.insts@.len(),
        skipn_ok(p, l, k),
        hid_route(p, l),
        skipn_sites(p, l, k).len() > 0,
        8 <= q,
        l.back < q,
        at_code(is, q, skipn_res_insns(p, l, k, q)),
        super::btcert::at_f(fs, q, skipn_res_f(l, k, p)),
        q + skipn_res_insns(p, l, k, q).len() <= is.len(),
    ensures
        forall|x: int| q <= x < q + skipn_res_insns(p, l, k, q).len() ==> #[trigger] super::btcert::lok(is, fs, sh, x),
{
    let ss = skipn_sites(p, l, k);
    let nm = skip_named(p, k)->0;
    lemma_sites_below(p, l.sitek, nm, nsites(l));
    assert forall|t: int| 0 <= t < ss.len() implies 0 <= #[trigger] ss[t] < 0x400 by {
        assert(ss[t] == sites_below(p, l.sitek, nm, nsites(l))[t]);
    }
    lemma_skipn_res_arms(p, l, k, q);
    lemma_skipn_res_f_hid(p, l, k);
    lemma_skips_len(l, q, ss);
    lemma_skips_cert_g(is, fs, sh, l, q, ss);
}

/// [`skipn_res_f`]'s arm for [`skips_insns`] (BT-skipname-hid, #2471).
proof fn lemma_skipn_res_f_hid(p: Program<u8>, l: BtLay, k: int)
    requires
        hid_route(p, l),
        skipn_sites(p, l, k).len() > 0,
    ensures
        skipn_res_f(l, k, p) == super::btcert::chg_f(1, super::btcert::rs()) + skips_f(
            skipn_sites(p, l, k).len() as int,
        ),
{
    reveal(skipn_res_f);
}

/// [`skipn_res_f`]'s ignore arm beside recursion ([`lemma_skipir_cert`]),
/// so that the certificate does not reveal the other arms.
proof fn lemma_skipn_res_f_ir(p: Program<u8>, l: BtLay, k: int)
    requires
        !no_recurse(p),
        skipn_sites(p, l, k).len() == 0,
    ensures
        skipn_res_f(l, k, p) == super::btcert::chg_f(1, super::btcert::rs()) + skipir_f(),
{
    reveal(skipn_res_f);
}

/// [`lemma_skips_cert`] for the sites `ss`: the charge, then each word of
/// the scan ([`lemma_skips_lok`]).
#[verifier::spinoff_prover]
proof fn lemma_skips_cert_g(
    is: Seq<Insn>,
    fs: Seq<super::btcheck::Facts>,
    sh: super::btcheck::Shape,
    l: BtLay,
    q: int,
    ss: Seq<int>,
)
    requires
        super::btcert::lctx(is, fs, sh, l),
        forall|t: int| 0 <= t < ss.len() ==> 0 <= #[trigger] ss[t] < 0x400,
        ss.len() <= 1023,
        8 <= q,
        l.back < q,
        at_code(is, q, skips_insns(l, q, ss)),
        super::btcert::at_f(fs, q, super::btcert::chg_f(1, super::btcert::rs()) + skips_f(ss.len() as int)),
        q + skips_insns(l, q, ss).len() <= is.len(),
    ensures
        forall|x: int| q <= x < q + skips_insns(l, q, ss).len() ==> #[trigger] super::btcert::lok(is, fs, sh, x),
{
    reveal(skips_insns);
    let m = ss.len() as int;
    let c = chg_insns(q, 1);
    let sc = skips_scan(l, q, ss);
    let cf = super::btcert::chg_f(1, super::btcert::rs());
    let sf = skips_f(m);
    lemma_skips_f_len(m);
    lemma_sdisp_len(q + 6, ss, 0, bail_pc());
    assert(sc.len() == 16 + 2 * m);
    lemma_at_code_split(is, q, c, sc);
    super::btcert::lemma_at_f_split(fs, q, cf, sf);
    // The charge.
    assert(fs[q + 2] == super::btcert::bd()) by {
        assert(fs[q + 2 + 0] == sf[0]);
    }
    assert(super::btcheck::sub(fs[q + 2], super::btcert::charged(super::btcert::rs())));
    super::btcert::lemma_chg(is, fs, sh, l, q, 1, super::btcert::rs());
    // The scan.
    assert forall|x: int| q + 2 <= x < q + 18 + 2 * m implies #[trigger] super::btcert::lok(is, fs, sh, x) by {
        lemma_skips_lok(is, fs, sh, l, q, ss, x);
    }
    assert forall|x: int| q <= x < q + skips_insns(l, q, ss).len() implies #[trigger] super::btcert::lok(
        is,
        fs,
        sh,
        x,
    ) by {
        if x < q + 2 {
            assert(q <= x < q + super::btsim::chg_len(1));
        }
    }
}

/// [`skips_f`]' facts (opaque, as [`skips_insns`]).
proof fn lemma_skips_f_len(m: int)
    requires
        0 <= m,
    ensures
        skips_f(m).len() == 16 + 2 * m,
        skips_f(m)[0] == super::btcert::bd(),
{
    reveal(skips_f);
    assert(skipir_f().len() == 20);
}

/// [`lemma_skips_cert_g`] at the scan's word `x`: the head's, a site's
/// compare and its branch to the bail exit, or the tail's.
#[verifier::spinoff_prover]
proof fn lemma_skips_lok(
    is: Seq<Insn>,
    fs: Seq<super::btcheck::Facts>,
    sh: super::btcheck::Shape,
    l: BtLay,
    q: int,
    ss: Seq<int>,
    x: int,
)
    requires
        super::btcert::lctx(is, fs, sh, l),
        forall|t: int| 0 <= t < ss.len() ==> 0 <= #[trigger] ss[t] < 0x400,
        ss.len() <= 1023,
        8 <= q,
        l.back < q,
        at_code(is, q + 2, skips_scan(l, q, ss)),
        super::btcert::at_f(fs, q + 2, skips_f(ss.len() as int)),
        q + 18 + 2 * ss.len() <= is.len(),
        q + 2 <= x < q + 18 + 2 * ss.len(),
    ensures
        super::btcert::lok(is, fs, sh, x),
{
    reveal(skips_f);
    reveal(super::btcheck::t_link);
    reveal(super::btcheck::t_cbx9);
    let m = ss.len() as int;
    let a = q + 2;
    let r = a + 4 + 2 * m;
    let sc = skips_scan(l, q, ss);
    let sf = skips_f(m);
    let ds = sdisp_insns(q + 6, ss, 0, bail_pc());
    let tc = skips_tail(l, r, q);
    let b = super::btcert::bd();
    let w = skipir_w();
    let tl = seq![w, super::btcheck::Facts { s8: true, ..w }] + super::btreccert::link_f(b).subrange(1, 11);
    lemma_sdisp_len(q + 6, ss, 0, bail_pc());
    assert(skipir_f().len() == 20);
    assert(tl.len() == 12);
    assert(sc.len() == 16 + 2 * m);
    assert(sf.len() == 16 + 2 * m);
    assert(super::btcheck::fsb(sh) == fsb_l(l));
    assert(fsb_l(l) < 0x1000);
    assert((fsb_l(l) as u32) as int == fsb_l(l));
    assert(fs[l.back] == super::btcert::hd());
    let j = x - a;
    lemma_at(is, a, sc, j);
    assert(fs[a + j] == sf[j]);
    if j + 1 < 16 + 2 * m {
        assert(fs[a + (j + 1)] == sf[j + 1]);
    }
    if j < 4 {
        // The head: the top frame and its site.
        super::btcert::lemma_br(a + 2, l.back);
        assert(sf[3] == w);
        if m == 0 {
            assert(sf[4] == tl[0]);
        } else {
            assert(sf[4] == w);
        }
    } else if x < r {
        // The sites' compares, each to the bail exit.
        let i = x - a - 4;
        lemma_sdisp_at(q + 6, ss, 0, bail_pc(), i);
        assert(sc[j] == ds[i]);
        assert(sf[j] == w);
        if x + 1 < r {
            assert(sf[j + 1] == w);
        } else {
            assert(sf[j + 1] == tl[0]);
        }
        if i % 2 == 1 {
            super::btcert::lemma_br(x, bail_pc());
        }
    } else {
        lemma_skips_lok_t(is, fs, sh, l, q, ss, x);
    }
}

/// [`lemma_skips_lok`]'s tail words: the round's charge and the call
/// link's checks (headroom only, on a prover of its own).
#[verifier::spinoff_prover]
proof fn lemma_skips_lok_t(
    is: Seq<Insn>,
    fs: Seq<super::btcheck::Facts>,
    sh: super::btcheck::Shape,
    l: BtLay,
    q: int,
    ss: Seq<int>,
    x: int,
)
    requires
        super::btcert::lctx(is, fs, sh, l),
        forall|t: int| 0 <= t < ss.len() ==> 0 <= #[trigger] ss[t] < 0x400,
        ss.len() <= 1023,
        8 <= q,
        l.back < q,
        at_code(is, q + 2, skips_scan(l, q, ss)),
        super::btcert::at_f(fs, q + 2, skips_f(ss.len() as int)),
        q + 18 + 2 * ss.len() <= is.len(),
        q + 6 + 2 * ss.len() <= x < q + 18 + 2 * ss.len(),
    ensures
        super::btcert::lok(is, fs, sh, x),
{
    reveal(skips_f);
    reveal(super::btcheck::t_link);
    reveal(super::btcheck::t_cbx9);
    let m = ss.len() as int;
    let a = q + 2;
    let r = a + 4 + 2 * m;
    let sc = skips_scan(l, q, ss);
    let sf = skips_f(m);
    let tc = skips_tail(l, r, q);
    let b = super::btcert::bd();
    let w = skipir_w();
    let tl = seq![w, super::btcheck::Facts { s8: true, ..w }] + super::btreccert::link_f(b).subrange(1, 11);
    lemma_sdisp_len(q + 6, ss, 0, bail_pc());
    assert(skipir_f().len() == 20);
    assert(tl.len() == 12);
    assert(sc.len() == 16 + 2 * m);
    assert(sf.len() == 16 + 2 * m);
    assert(super::btcheck::fsb(sh) == fsb_l(l));
    assert(fsb_l(l) < 0x1000);
    assert((fsb_l(l) as u32) as int == fsb_l(l));
    assert(fs[l.back] == super::btcert::hd());
    let j = x - a;
    lemma_at(is, a, sc, j);
    assert(fs[a + j] == sf[j]);
    if j + 1 < 16 + 2 * m {
        assert(fs[a + (j + 1)] == sf[j + 1]);
    }
    {
        let t = x - r;
        assert(sf[j] == tl[t]);
        assert(sc[j] == tc[t]);
        if t < 11 {
            assert(sf[j + 1] == tl[t + 1]);
        } else {
            assert(fs[a + 3] == sf[3]);
            assert(tl[11] == super::btcert::vgf());
        }
        if t == 1 || t == 5 || t == 7 || t == 10 {
            super::btcert::lemma_br(x, bail_pc());
        } else if t == 3 {
            super::btcert::lemma_br(x, l.back);
        } else if t == 11 {
            super::btcert::lemma_br(x, a + 3);
        }
    }
}

/// [`skipi_insns`] at `q` is certified from [`skipn_res_f`]'s empty arm,
/// as a marker's resume (`btcert::lemma_res_verb`).
#[verifier::spinoff_prover]
proof fn lemma_skipi_cert(
    is: Seq<Insn>,
    fs: Seq<super::btcheck::Facts>,
    sh: super::btcheck::Shape,
    l: BtLay,
    p: Program<u8>,
    k: int,
    q: int,
)
    requires
        super::btcert::lctx(is, fs, sh, l),
        skipn_sites(p, l, k).len() == 0,
        no_recurse(p),
        l.back < q,
        at_code(is, q, skipn_res_insns(p, l, k, q)),
        super::btcert::at_f(fs, q, skipn_res_f(l, k, p)),
        q + skipn_res_insns(p, l, k, q).len() <= is.len(),
    ensures
        forall|x: int| q <= x < q + skipn_res_insns(p, l, k, q).len() ==> #[trigger] super::btcert::lok(is, fs, sh, x),
{
    reveal(skipn_res_insns);
    reveal(skipn_res_f);
    let c = chg_insns(q, 1);
    let tl = seq![b_to(q + 2, l.back)];
    let cf = super::btcert::chg_f(1, super::btcert::rs());
    let tf = seq![super::btcert::bd()];
    lemma_at_code_split(is, q, c, tl);
    super::btcert::lemma_at_f_split(fs, q, cf, tf);
    assert(fs[q + 2 + 0] == tf[0]);
    super::btcert::lemma_chg(is, fs, sh, l, q, 1, super::btcert::rs());
    lemma_at(is, q + 2, tl, 0);
    super::btcert::lemma_b_hd(is, fs, sh, l, q + 2, l.back, super::btcert::bd());
    assert forall|x: int| q <= x < q + skipn_res_insns(p, l, k, q).len() implies #[trigger] super::btcert::lok(
        is,
        fs,
        sh,
        x,
    ) by {
        if x >= q + 2 {
            assert(x == q + 2);
        } else {
            assert(q <= x < q + super::btsim::chg_len(1));
        }
    }
}

/// [`skipn_res_insns`] at `q` is certified from [`skipn_res_f`].
#[verifier::spinoff_prover]
proof fn lemma_skipn_cert(
    is: Seq<Insn>,
    fs: Seq<super::btcheck::Facts>,
    sh: super::btcheck::Shape,
    l: BtLay,
    p: Program<u8>,
    k: int,
    q: int,
)
    requires
        super::btcert::lctx(is, fs, sh, l),
        sh.bw as int == super::btsim::d0(l) + l.data.len(),
        nsites(l) <= 1023,
        0 <= k < p.insts@.len(),
        skipn_ok(p, l, k),
        no_recurse(p),
        !hid_route(p, l),
        skipn_sites(p, l, k).len() > 0,
        8 <= q,
        at_code(is, q, skipn_res_insns(p, l, k, q)),
        super::btcert::at_f(fs, q, skipn_res_f(l, k, p)),
        q + skipn_res_insns(p, l, k, q).len() <= is.len(),
    ensures
        forall|x: int| q <= x < q + skipn_res_insns(p, l, k, q).len() ==> #[trigger] super::btcert::lok(is, fs, sh, x),
{
    reveal(skipn_res_insns);
    reveal(skipn_res_f);
    let ss = skipn_sites(p, l, k);
    let m = ss.len() as int;
    let nm = skip_named(p, k)->0;
    lemma_sites_below(p, l.sitek, nm, nsites(l));
    let found = q + 8 + 2 * m;
    lemma_sdisp_len(q + 7, ss, 0, found);
    let c = chg_insns(q, 1);
    let sc = sscan_insns(q + 2, l, ss);
    let g = sguard_insns(found);
    let ve = vend_insns(q + 11 + 2 * m, true, l.dw[k]);
    let cf = super::btcert::chg_f(1, super::btcert::rs());
    let sf = sscan_f(m);
    let gf = guard_f();
    let vf = super::btcert::same(4, super::btcert::bd());
    assert(sc.len() == 6 + 2 * m);
    assert(sf.len() == 6 + 2 * m);
    lemma_at_code_split(is, q, c + sc + g, ve);
    lemma_at_code_split(is, q, c + sc, g);
    lemma_at_code_split(is, q, c, sc);
    super::btcert::lemma_at_f_split(fs, q, cf + sf + gf, vf);
    super::btcert::lemma_at_f_split(fs, q, cf + sf, gf);
    super::btcert::lemma_at_f_split(fs, q, cf, sf);
    // The charge.
    assert(fs[q + 2] == super::btcert::lp()) by {
        assert(sf[0] == super::btcert::bscan_f()[0]);
    }
    assert(super::btcheck::sub(fs[q + 2], super::btcert::charged(super::btcert::rs())));
    super::btcert::lemma_chg(is, fs, sh, l, q, 1, super::btcert::rs());
    // The scan.
    assert forall|i: int| 0 <= i < ss.len() implies 0 <= #[trigger] ss[i] < 0x400 by {
        assert(ss[i] == sites_below(p, l.sitek, nm, nsites(l))[i]);
    }
    assert(fs[q + 2 + 6 + 2 * m] == super::btcert::vgf()) by {
        assert(fs[(q + 2 + sf.len()) + 0] == gf[0]);
    }
    lemma_sscan_cert(is, fs, sh, l, q + 2, ss);
    // The bound.
    assert(fs[found + 3] == super::btcert::bd()) by {
        assert(fs[(found + 3) + 0] == vf[0]);
    }
    lemma_guard_cert(is, fs, sh, l, found);
    // The end.
    assert(super::btsim::d0(l) <= l.dw[k] < sh.bw);
    super::btcert::lemma_vend_cert(is, fs, sh, l, q + 11 + 2 * m, true, l.dw[k], super::btcert::bd());
    assert(vf.len() == ve.len());
    assert forall|x: int| q <= x < q + skipn_res_insns(p, l, k, q).len() implies #[trigger] super::btcert::lok(
        is,
        fs,
        sh,
        x,
    ) by {
        if x < q + 2 {
            assert(q <= x < q + super::btsim::chg_len(1));
        }
    }
}

/// The scan at `q` ([`sscan_insns`]) is certified from [`sscan_f`], with
/// `btcert::vgf` at the frame found and past it.
#[verifier::spinoff_prover]
proof fn lemma_sscan_cert(
    is: Seq<Insn>,
    fs: Seq<super::btcheck::Facts>,
    sh: super::btcheck::Shape,
    l: BtLay,
    q: int,
    ss: Seq<int>,
)
    requires
        super::btcert::lctx(is, fs, sh, l),
        8 <= q,
        forall|i: int| 0 <= i < ss.len() ==> 0 <= #[trigger] ss[i] < 0x400,
        ss.len() <= 1023,
        at_code(is, q, sscan_insns(q, l, ss)),
        super::btcert::at_f(fs, q, sscan_f(ss.len() as int)),
        q + 6 + 2 * ss.len() < fs.len(),
        fs[q + 6 + 2 * ss.len()] == super::btcert::vgf(),
    ensures
        forall|x: int| q <= x < q + 6 + 2 * ss.len() ==> #[trigger] super::btcert::lok(is, fs, sh, x),
{
    let m = ss.len() as int;
    let found = q + 6 + 2 * m;
    let ts = sscan_insns(q, l, ss);
    let ft = sscan_f(m);
    let ds = sdisp_insns(q + 5, ss, 0, found);
    lemma_sdisp_len(q + 5, ss, 0, found);
    assert(ts.len() == 6 + 2 * m);
    assert(ft.len() == 6 + 2 * m);
    super::btcert::lemma_br(q + 2, bail_pc());
    super::btcert::lemma_br(q + 5 + 2 * m, q);
    assert(super::btcheck::fsb(sh) == fsb_l(l));
    assert(fsb_l(l) < 0x1000);
    assert((fsb_l(l) as u32) as int == fsb_l(l));
    assert forall|j: int| 0 <= j < 6 + 2 * m implies fs[q + j] == #[trigger] ft[j] && is[q + j] == ts[j] by {
        lemma_at(is, q, ts, j);
    }
    let bf = super::btcert::bscan_f();
    assert forall|j: int| 0 <= j < 5 implies #[trigger] ft[j] == bf[j] by {}
    assert forall|j: int| 5 <= j < 6 + 2 * m implies #[trigger] ft[j] == super::btcert::vgf() by {}
    assert(super::btcert::lok(is, fs, sh, q + 0)) by {
        assert(fs[q + 1] == ft[1]);
    }
    assert(super::btcert::lok(is, fs, sh, q + 1)) by {
        assert(fs[q + 2] == ft[2]);
    }
    assert(super::btcert::lok(is, fs, sh, q + 2)) by {
        assert(fs[q + 3] == ft[3]);
    }
    assert(super::btcert::lok(is, fs, sh, q + 3)) by {
        assert(fs[q + 4] == ft[4]);
    }
    assert(super::btcert::lok(is, fs, sh, q + 4)) by {
        assert(fs[q + 5] == ft[5]);
    }
    assert forall|x: int| q + 5 <= x < q + 5 + 2 * m implies #[trigger] super::btcert::lok(is, fs, sh, x) by {
        let j = x - q - 5;
        lemma_sdisp_at(q + 5, ss, 0, found, j);
        assert(ts[x - q] == ds[j]);
        lemma_at(is, q, ts, x - q);
        assert(is[x] == ds[j]);
        assert(fs[q + (x - q)] == ft[x - q]);
        assert(ft[x - q] == super::btcert::vgf());
        assert(fs[x] == super::btcert::vgf());
        assert(fs[q + (x + 1 - q)] == ft[x + 1 - q]);
        assert(ft[x + 1 - q] == super::btcert::vgf());
        assert(fs[x + 1] == super::btcert::vgf());
        if j % 2 == 1 {
            super::btcert::lemma_br(x, found);
        }
    }
    assert(super::btcert::lok(is, fs, sh, q + 5 + 2 * m)) by {
        assert(ts[5 + 2 * m] == b_to(q + 5 + 2 * m, q));
        assert(fs[q + (5 + 2 * m)] == ft[5 + 2 * m] && is[q + (5 + 2 * m)] == ts[5 + 2 * m]);
        assert(ft[5 + 2 * m] == super::btcert::vgf());
        assert(fs[q] == ft[0]);
    }
    assert forall|x: int| q <= x < q + 6 + 2 * m implies #[trigger] super::btcert::lok(is, fs, sh, x) by {
        assert(super::btcert::lok(is, fs, sh, q + (x - q)));
    }
}

/// The bound at `fd` ([`sguard_insns`]) is certified from [`guard_f`],
/// `btcert::bd` past it.
#[verifier::spinoff_prover]
proof fn lemma_guard_cert(
    is: Seq<Insn>,
    fs: Seq<super::btcheck::Facts>,
    sh: super::btcheck::Shape,
    l: BtLay,
    fd: int,
)
    requires
        super::btcert::lctx(is, fs, sh, l),
        8 <= fd,
        at_code(is, fd, sguard_insns(fd)),
        super::btcert::at_f(fs, fd, guard_f()),
        fd + 3 < fs.len(),
        fs[fd + 3] == super::btcert::bd() || fs[fd + 3] == super::btcert::lp(),
    ensures
        forall|x: int| fd <= x < fd + 3 ==> #[trigger] super::btcert::lok(is, fs, sh, x),
{
    let t = sguard_insns(fd);
    let ft = guard_f();
    super::btcert::lemma_br(fd + 2, bail_pc());
    assert forall|j: int| 0 <= j < 3 implies is[fd + j] == t[j] && fs[fd + j] == #[trigger] ft[j] by {
        lemma_at(is, fd, t, j);
    }
    assert(super::btcert::lok(is, fs, sh, fd)) by {
        assert(fs[fd + 1] == ft[1]);
    }
    assert(super::btcert::lok(is, fs, sh, fd + 1)) by {
        assert(fs[fd + 2] == ft[2]);
    }
    assert(super::btcert::lok(is, fs, sh, fd + 2));
}

// ---- What a pattern can put in the words (JS7) ----

/// A `(*SKIP:NAME)`'s resume template is `btlowered::lowered`: the
/// scan's compares are with site ids (below the layout's sites), the
/// rest the boundary scan's and a verb's end's words.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_skipn_lowered(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        skip_named(p, k) is Some,
        0 <= l.site[k] < nsites(l),
        1 <= l.ncl <= 256,
        nsites(l) <= 1023,
        inst_ok(p, l, k),
        p.insts@[k] is Verb,
    ensures
        super::btlowered::lowered(resume_insns(p, l, k), super::btlowered::cx(l)),
{
    lemma_skipn_res_is(p, l, k);
    reveal(skipn_res_insns);
    let q = l.res[l.site[k]];
    let c = super::btlowered::cx(l);
    let ss = skipn_sites(p, l, k);
    let m = ss.len() as int;
    if m == 0 && !no_recurse(p) {
        // BT-skipname-ign-rec (#2444).
        lemma_skipir_lowered(p, l, k);
        return;
    }
    if m == 0 {
        // BT-skipname-ign: a charge and the branch back.
        let ch = chg_insns(q, 1);
        let tl = seq![b_to(q + 2, l.back)];
        assert(super::btlowered::lowered(ch, c));
        assert(super::btlowered::lowered(tl, c));
        super::btlowered::lemma_cat(ch, tl, c);
        assert(skipn_res_insns(p, l, k, q) == ch + tl);
        return;
    }
    if !no_recurse(p) {
        // BT-skipname-rec.
        lemma_skipnr_lowered(p, l, k);
        return;
    }
    if hid_route(p, l) {
        // BT-skipname-hid (#2471).
        lemma_skips_lowered(p, l, k);
        return;
    }
    let nm = skip_named(p, k)->0;
    lemma_sites_below(p, l.sitek, nm, nsites(l));
    let found = q + 8 + 2 * m;
    lemma_sdisp_len(q + 7, ss, 0, found);
    let ch = chg_insns(q, 1);
    let pre = seq![
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 4, Cond::Lo, bail_pc()),
        Insn::Mov { d: 6, s: 16 },
        Insn::FrLdr { t: 9, k: 0 },
    ];
    let ds = sdisp_insns(q + 7, ss, 0, found);
    let bk = seq![b_to(q + 7 + 2 * m, q + 2)];
    let g = sguard_insns(found);
    let ve = vend_insns(q + 11 + 2 * m, true, l.dw[k]);
    assert(super::btlowered::lowered(ch, c));
    assert(super::btlowered::lowered(pre, c));
    assert forall|j: int| 0 <= j < ds.len() implies super::templates::from_program_bt(#[trigger] ds[j], c) by {
        lemma_sdisp_at(q + 7, ss, 0, found, j);
        assert(ss[j / 2] == sites_below(p, l.sitek, nm, nsites(l))[j / 2]);
    }
    assert(super::btlowered::lowered(ds, c));
    assert(super::btlowered::lowered(bk, c));
    assert(super::btlowered::lowered(g, c));
    assert(super::btlowered::lowered(ve, c));
    super::btlowered::lemma_cat(ch, pre, c);
    super::btlowered::lemma_cat(ch + pre, ds, c);
    super::btlowered::lemma_cat(ch + pre + ds, bk, c);
    super::btlowered::lemma_cat(ch + pre + ds + bk, g, c);
    super::btlowered::lemma_cat(ch + pre + ds + bk + g, ve, c);
    assert(skipn_res_insns(p, l, k, q) =~= ch + pre + ds + bk + g + ve);
}

/// [`lemma_skipn_lowered`]'s arm for [`skips_insns`] (BT-skipname-hid,
/// #2471): the charge, the head, the sites' compares (each a site's, below
/// the layout's sites) and the tail.
#[verifier::spinoff_prover]
proof fn lemma_skips_lowered(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        skip_named(p, k) is Some,
        0 <= l.site[k] < nsites(l),
        1 <= l.ncl <= 256,
        nsites(l) <= 1023,
        hid_route(p, l),
        skipn_sites(p, l, k).len() > 0,
    ensures
        super::btlowered::lowered(resume_insns(p, l, k), super::btlowered::cx(l)),
{
    lemma_skipn_res_is(p, l, k);
    reveal(skipn_res_insns);
    reveal(skips_insns);
    let q = l.res[l.site[k]];
    let c = super::btlowered::cx(l);
    let ss = skipn_sites(p, l, k);
    let m = ss.len() as int;
    let nm = skip_named(p, k)->0;
    lemma_sites_below(p, l.sitek, nm, nsites(l));
    lemma_sdisp_len(q + 6, ss, 0, bail_pc());
    let ch = chg_insns(q, 1);
    let pre = seq![
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 4, Cond::Lo, l.back),
        Insn::FrLdr { t: 9, k: 0 },
    ];
    let ds = sdisp_insns(q + 6, ss, 0, bail_pc());
    let tl = skips_tail(l, q + 6 + 2 * m, q);
    assert(super::btlowered::lowered(ch, c));
    assert(super::btlowered::lowered(pre, c));
    assert forall|j: int| 0 <= j < ds.len() implies super::templates::from_program_bt(#[trigger] ds[j], c) by {
        lemma_sdisp_at(q + 6, ss, 0, bail_pc(), j);
        assert(ss[j / 2] == sites_below(p, l.sitek, nm, nsites(l))[j / 2]);
    }
    assert(super::btlowered::lowered(ds, c));
    assert(super::btlowered::lowered(tl, c));
    super::btlowered::lemma_cat(ch, pre, c);
    super::btlowered::lemma_cat(ch + pre, ds, c);
    super::btlowered::lemma_cat(ch + pre + ds, tl, c);
    assert(skipn_res_insns(p, l, k, q) =~= ch + pre + ds + tl);
}

/// [`lemma_skipn_lowered`]'s ignore arm beside recursion
/// (BT-skipname-ign-rec, #2444): the charge and [`skipir_scan`], whose
/// compares are with the recursion's sites, below the layout's sites.
#[verifier::spinoff_prover]
proof fn lemma_skipir_lowered(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        skip_named(p, k) is Some,
        0 <= l.site[k] < nsites(l),
        1 <= l.ncl <= 256,
        nsites(l) <= 1023,
        inst_ok(p, l, k),
        p.insts@[k] is Verb,
        !no_recurse(p),
        skipn_sites(p, l, k).len() == 0,
    ensures
        super::btlowered::lowered(resume_insns(p, l, k), super::btlowered::cx(l)),
{
    lemma_skipn_res_is(p, l, k);
    reveal(skipn_res_insns);
    assert(skipn_ok(p, l, k)) by {
        reveal(inst_ok);
        assert(!crate::vm::spec::accept_at(p, k));
    }
    let q = l.res[l.site[k]];
    let c = super::btlowered::cx(l);
    let ch = chg_insns(q, 1);
    let sc = skipir_scan(l, q);
    assert(l.c0 < nsites(l) && l.m0 - 1 < nsites(l) && l.m0 >= 1);
    assert(super::btlowered::lowered(ch, c));
    assert(super::btlowered::lowered(sc, c));
    super::btlowered::lemma_cat(ch, sc, c);
    assert(skipn_res_insns(p, l, k, q) =~= ch + sc);
}

/// [`lemma_skipn_lowered`]'s recursion arm (BT-skipname-rec, #2329): the
/// recursion's sites' compares, below the layout's sites, and the
/// BT-recurse-v cut's words (`btlowered::lemma_resume_verb`'s).
#[verifier::spinoff_prover]
proof fn lemma_skipnr_lowered(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        skip_named(p, k) is Some,
        0 <= l.site[k] < nsites(l),
        1 <= l.ncl <= 256,
        nsites(l) <= 1023,
        inst_ok(p, l, k),
        p.insts@[k] is Verb,
        !no_recurse(p),
        skipn_sites(p, l, k).len() > 0,
    ensures
        super::btlowered::lowered(resume_insns(p, l, k), super::btlowered::cx(l)),
{
    lemma_skipn_res_is(p, l, k);
    reveal(skipn_res_insns);
    assert(skipn_ok(p, l, k)) by {
        reveal(inst_ok);
        assert(!crate::vm::spec::accept_at(p, k));
    }
    let q = l.res[l.site[k]];
    let c = super::btlowered::cx(l);
    let ss = skipn_sites(p, l, k);
    let m = ss.len() as int;
    let nm = skip_named(p, k)->0;
    lemma_sites_below(p, l.sitek, nm, nsites(l));
    let found = q + 12 + 2 * m;
    let vv = q + 15 + 2 * m;
    lemma_sdisp_len(q + 11, ss, 0, found);
    let ch = chg_insns(q, 1);
    let pre = seq![
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 4, Cond::Lo, bail_pc()),
        Insn::Mov { d: 6, s: 16 },
        Insn::FrLdr { t: 9, k: 0 },
        Insn::CmpImm { n: 9, imm: l.c0 as u32 },
        bc(q + 8, Cond::Lo, q + 11),
        Insn::CmpImm { n: 9, imm: (l.m0 - 1) as u32 },
        bc(q + 10, Cond::Ls, bail_pc()),
    ];
    let ds = sdisp_insns(q + 11, ss, 0, found);
    let bk = seq![b_to(q + 11 + 2 * m, q + 2)];
    let g = sguard_insns(found);
    let a = super::btsim::vlv_insns();
    let sr = super::btrecurse::scan_round(vv + 3, l, vv + 25);
    let rp = super::btsim::repush_insns(vv + 20, l);
    let bb = seq![b_to(vv + 24, l.back)];
    let ve = vend_insns(vv + 25, true, l.dw[k]);
    assert(l.c0 < nsites(l) && l.e0 < nsites(l) && l.m0 - 1 < nsites(l) && l.m0 >= 1);
    assert(super::btlowered::lowered(ch, c));
    assert(super::btlowered::lowered(pre, c));
    assert forall|j: int| 0 <= j < ds.len() implies super::templates::from_program_bt(#[trigger] ds[j], c) by {
        lemma_sdisp_at(q + 11, ss, 0, found, j);
        assert(ss[j / 2] == sites_below(p, l.sitek, nm, nsites(l))[j / 2]);
    }
    assert(super::btlowered::lowered(ds, c));
    assert(super::btlowered::lowered(bk, c));
    assert(super::btlowered::lowered(g, c));
    assert(super::btlowered::lowered(a, c));
    assert(super::btlowered::lowered(sr, c));
    assert(super::btlowered::lowered(rp, c));
    assert(super::btlowered::lowered(bb, c));
    assert(super::btlowered::lowered(ve, c));
    super::btlowered::lemma_cat(ch, pre, c);
    super::btlowered::lemma_cat(ch + pre, ds, c);
    super::btlowered::lemma_cat(ch + pre + ds, bk, c);
    super::btlowered::lemma_cat(ch + pre + ds + bk, g, c);
    super::btlowered::lemma_cat(ch + pre + ds + bk + g, a, c);
    super::btlowered::lemma_cat(ch + pre + ds + bk + g + a, sr, c);
    super::btlowered::lemma_cat(ch + pre + ds + bk + g + a + sr, rp, c);
    super::btlowered::lemma_cat(ch + pre + ds + bk + g + a + sr + rp, bb, c);
    super::btlowered::lemma_cat(ch + pre + ds + bk + g + a + sr + rp + bb, ve, c);
    assert(super::btsim::vrec_insns(vv, l, true, l.dw[k]) == a + sr + rp + bb + ve);
    assert(skipn_res_insns(p, l, k, q) =~= ch + pre + ds + bk + g + a + sr + rp + bb + ve);
}

// ---- The flags rule ----

/// A `(*SKIP:NAME)`'s site's resume template is [`skipn_res_insns`],
/// revealed here alone so that its callers do not unfold
/// `btsim::resume_insns`' other arms.
pub(crate) proof fn lemma_skipn_res_is(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        skip_named(p, k) is Some,
    ensures
        resume_insns(p, l, k) == skipn_res_insns(p, l, k, l.res[l.site[k]]),
{
    reveal(resume_insns);
}

/// [`skipn_res_insns`] starts with its charge's first word, a landing
/// place.
pub(crate) proof fn lemma_skipn_res_first(p: Program<u8>, l: BtLay, k: int, q: int)
    ensures
        skipn_res_insns(p, l, k, q).len() > 0,
        skipn_res_insns(p, l, k, q)[0] == chg_insns(q, 1)[0],
        super::op::land(skipn_res_insns(p, l, k, q)[0]),
{
    reveal(skipn_res_insns);
    lemma_skipn_res_len(p, l, k, q);
    let ss = skipn_sites(p, l, k);
    let c = chg_insns(q, 1);
    if ss.len() == 0 && !no_recurse(p) {
        // BT-skipname-ign-rec (#2444).
        assert(skipn_res_insns(p, l, k, q) =~= c + skipir_scan(l, q));
        return;
    }
    if ss.len() == 0 {
        // BT-skipname-ign.
        assert(skipn_res_insns(p, l, k, q) =~= c + seq![b_to(q + 2, l.back)]);
        return;
    }
    if !no_recurse(p) {
        // BT-skipname-rec.
        let rest = sscanr_insns(q + 2, l, ss) + sguard_insns(q + 12 + 2 * ss.len()) + super::btsim::vrec_insns(
            q + 15 + 2 * ss.len(),
            l,
            true,
            l.dw[k],
        );
        assert(skipn_res_insns(p, l, k, q) =~= c + rest);
        return;
    }
    if hid_route(p, l) {
        // BT-skipname-hid (#2471).
        lemma_skips_len(l, q, ss);
        return;
    }
    let rest = sscan_insns(q + 2, l, ss) + sguard_insns(q + 8 + 2 * ss.len()) + vend_insns(
        q + 11 + 2 * ss.len(),
        true,
        l.dw[k],
    );
    assert(skipn_res_insns(p, l, k, q) =~= c + rest);
}

/// [`sdisp_insns`]' word `j`: a compare at an even one, its branch to
/// `found` at an odd one.
pub(crate) proof fn lemma_sdisp_at(pc: int, ss: Seq<int>, i: int, found: int, j: int)
    requires
        0 <= i <= ss.len(),
        0 <= j < 2 * (ss.len() - i),
    ensures
        sdisp_insns(pc, ss, i, found)[j] == if j % 2 == 0 {
            Insn::CmpImm { n: 9, imm: ss[i + j / 2] as u32 }
        } else {
            bc(pc + j, Cond::Eq, found)
        },
    decreases ss.len() - i,
{
    lemma_sdisp_len(pc + 2, ss, i + 1, found);
    if j >= 2 {
        lemma_sdisp_at(pc + 2, ss, i + 1, found, j - 2);
        assert(i + 1 + (j - 2) / 2 == i + j / 2);
        assert((j - 2) % 2 == j % 2);
    }
}

/// A `(*SKIP:NAME)`'s resume template at `q` keeps the flags rule
/// (`op::aflags_in`, `btemit::flags`): each conditional branch right
/// after its compare, each branch to a landing place (the exits, the
/// scan's round and the frame found), and it starts at one.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_skipn_flags(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        super::btemit::flags::bctx(is, l),
        at_code(is, q, skipn_res_insns(p, l, k, q)),
    ensures
        super::op::aflags_in(is, q, q + skipn_res_insns(p, l, k, q).len()),
        skipn_res_insns(p, l, k, q).len() > 0 && super::op::land(is[q]),
{
    if skipn_sites(p, l, k).len() == 0 && !no_recurse(p) {
        // BT-skipname-ign-rec (#2444).
        reveal(skipn_res_insns);
        lemma_skipir_flags(is, l, q);
        return;
    }
    if skipn_sites(p, l, k).len() == 0 {
        // BT-skipname-ign.
        reveal(skipn_res_insns);
        lemma_skipi_flags(is, l, q);
        return;
    }
    if !no_recurse(p) {
        // BT-skipname-rec.
        lemma_skipnr_flags(is, p, l, k, q);
        return;
    }
    if hid_route(p, l) {
        // BT-skipname-hid (#2471).
        reveal(skipn_res_insns);
        lemma_skips_flags(is, l, q, skipn_sites(p, l, k));
        return;
    }
    let t = skipn_res_insns(p, l, k, q);
    lemma_skipn_split(p, l, k, q);
    assert forall|x: int| q <= x < q + t.len() implies #[trigger] super::op::aflag_at(is, x) by {
        let j = x - q;
        let m = skipn_sites(p, l, k).len() as int;
        if j < 7 {
            lemma_skipn_flag_pre(is, p, l, k, q, x);
        } else if j < 7 + 2 * m {
            lemma_skipn_flag_ds(is, p, l, k, q, x);
        } else {
            lemma_skipn_flag_post(is, p, l, k, q, x);
        }
    }
    super::emit::flags::lemma_at(is, q, t, q);
    assert(t[0] == skipn_pre(l, q)[0]);
}

/// [`skipn_res_insns`]' recursion arm in its three parts
/// (BT-skipname-rec, #2329): the head to the recursion's sites'
/// compares, the sites' compares, and the tail (the round's branch, the
/// found frame's bound and the BT-recurse-v cut).
pub(crate) proof fn lemma_skipnr_split(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        skipn_sites(p, l, k).len() > 0,
        !no_recurse(p),
    ensures
        ({
            let ss = skipn_sites(p, l, k);
            let m = ss.len() as int;
            &&& skipn_res_insns(p, l, k, q) == skipnr_pre(l, q) + sdisp_insns(q + 11, ss, 0, q + 12 + 2 * m)
                + skipnr_post(l, k, q, m)
            &&& skipnr_pre(l, q).len() == 11
            &&& sdisp_insns(q + 11, ss, 0, q + 12 + 2 * m).len() == 2 * m
            &&& skipnr_post(l, k, q, m).len() == 33
            &&& skipn_res_insns(p, l, k, q).len() == 44 + 2 * m
        }),
{
    reveal(skipn_res_insns);
    let ss = skipn_sites(p, l, k);
    let m = ss.len() as int;
    let found = q + 12 + 2 * m;
    lemma_sdisp_len(q + 11, ss, 0, found);
    let t = skipn_res_insns(p, l, k, q);
    assert(t =~= skipnr_pre(l, q) + sdisp_insns(q + 11, ss, 0, found) + skipnr_post(l, k, q, m));
}

/// [`skipn_res_insns`]' recursion arm's head ([`lemma_skipnr_split`]).
pub(crate) open spec fn skipnr_pre(l: BtLay, q: int) -> Seq<Insn> {
    chg_insns(q, 1) + seq![
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 4, Cond::Lo, bail_pc()),
        Insn::Mov { d: 6, s: 16 },
        Insn::FrLdr { t: 9, k: 0 },
        Insn::CmpImm { n: 9, imm: l.c0 as u32 },
        bc(q + 8, Cond::Lo, q + 11),
        Insn::CmpImm { n: 9, imm: (l.m0 - 1) as u32 },
        bc(q + 10, Cond::Ls, bail_pc()),
    ]
}

/// [`skipn_res_insns`]' recursion arm's tail ([`lemma_skipnr_split`]).
pub(crate) open spec fn skipnr_post(l: BtLay, k: int, q: int, m: int) -> Seq<Insn> {
    seq![b_to(q + 11 + 2 * m, q + 2)] + sguard_insns(q + 12 + 2 * m) + super::btsim::vrec_insns(
        q + 15 + 2 * m,
        l,
        true,
        l.dw[k],
    )
}

/// [`lemma_skipn_flags`]' recursion arm (BT-skipname-rec, #2329).
#[verifier::spinoff_prover]
proof fn lemma_skipnr_flags(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        super::btemit::flags::bctx(is, l),
        at_code(is, q, skipn_res_insns(p, l, k, q)),
        skipn_sites(p, l, k).len() > 0,
        !no_recurse(p),
    ensures
        super::op::aflags_in(is, q, q + skipn_res_insns(p, l, k, q).len()),
        skipn_res_insns(p, l, k, q).len() > 0 && super::op::land(is[q]),
{
    let t = skipn_res_insns(p, l, k, q);
    lemma_skipnr_split(p, l, k, q);
    let m = skipn_sites(p, l, k).len() as int;
    assert forall|x: int| q <= x < q + t.len() implies #[trigger] super::op::aflag_at(is, x) by {
        let j = x - q;
        if j < 11 {
            lemma_skipnr_flag_pre(is, p, l, k, q, x);
        } else if j < 11 + 2 * m {
            lemma_skipnr_flag_ds(is, p, l, k, q, x);
        } else {
            lemma_skipnr_flag_post(is, p, l, k, q, x);
        }
    }
    super::emit::flags::lemma_at(is, q, t, q);
    assert(t[0] == skipnr_pre(l, q)[0]);
}

/// [`lemma_skipnr_flags`] at the `x`th word, in the head.
#[verifier::spinoff_prover]
proof fn lemma_skipnr_flag_pre(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int, x: int)
    requires
        super::btemit::flags::bctx(is, l),
        at_code(is, q, skipn_res_insns(p, l, k, q)),
        skipn_sites(p, l, k).len() > 0,
        !no_recurse(p),
        q <= x < q + 11,
    ensures
        super::op::aflag_at(is, x),
{
    broadcast use super::emit::lemma_f19, super::emit::lemma_f26;

    let t = skipn_res_insns(p, l, k, q);
    lemma_skipnr_split(p, l, k, q);
    let ss = skipn_sites(p, l, k);
    let m = ss.len() as int;
    let pre = skipnr_pre(l, q);
    let ds = sdisp_insns(q + 11, ss, 0, q + 12 + 2 * m);
    assert(q + t.len() <= is.len() <= 0x3_FFFF);
    super::emit::flags::lemma_at(is, q, t, q + 2);
    super::emit::flags::lemma_at(is, q, t, q + 11);
    super::emit::flags::lemma_at(is, q, t, x);
    lemma_sdisp_at(q + 11, ss, 0, q + 12 + 2 * m, 0);
    assert(t[11] == ds[0]);
    let j = x - q;
    assert(t[j] == pre[j]);
    assert(t[2] == pre[2]);
    if j > 0 {
        assert(t[j - 1] == pre[j - 1]);
    }
}

/// [`lemma_skipnr_flags`] at the `x`th word, among the sites' compares.
#[verifier::spinoff_prover]
proof fn lemma_skipnr_flag_ds(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int, x: int)
    requires
        super::btemit::flags::bctx(is, l),
        at_code(is, q, skipn_res_insns(p, l, k, q)),
        skipn_sites(p, l, k).len() > 0,
        !no_recurse(p),
        q + 11 <= x < q + 11 + 2 * skipn_sites(p, l, k).len(),
    ensures
        super::op::aflag_at(is, x),
{
    broadcast use super::emit::lemma_f19, super::emit::lemma_f26;

    let t = skipn_res_insns(p, l, k, q);
    lemma_skipnr_split(p, l, k, q);
    let ss = skipn_sites(p, l, k);
    let m = ss.len() as int;
    let found = q + 12 + 2 * m;
    let pre = skipnr_pre(l, q);
    let ds = sdisp_insns(q + 11, ss, 0, found);
    let post = skipnr_post(l, k, q, m);
    assert(q + t.len() <= is.len() <= 0x3_FFFF);
    super::emit::flags::lemma_at(is, q, t, found);
    super::emit::flags::lemma_at(is, q, t, x);
    assert(t[found - q] == post[1]);
    let j = x - q;
    lemma_sdisp_at(q + 11, ss, 0, found, j - 11);
    assert(t[j] == ds[j - 11]);
    if j >= 12 {
        lemma_sdisp_at(q + 11, ss, 0, found, j - 12);
        assert(t[j - 1] == ds[j - 12]);
    } else {
        assert(t[j - 1] == pre[10]);
    }
}

/// [`lemma_skipnr_flags`] at the `x`th word, in the tail: the round's
/// branch back, the bound, and the cut's words (the scan's round's
/// branches to itself, to its call's test, to the found frame's repush
/// and to the end, `btemit::flags`' BT-recurse-v arm's).
proof fn lemma_skipnr_flag_post(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int, x: int)
    requires
        super::btemit::flags::bctx(is, l),
        at_code(is, q, skipn_res_insns(p, l, k, q)),
        skipn_sites(p, l, k).len() > 0,
        !no_recurse(p),
        q + 11 + 2 * skipn_sites(p, l, k).len() <= x < q + skipn_res_insns(p, l, k, q).len(),
    ensures
        super::op::aflag_at(is, x),
{
    if x < q + 15 + 2 * skipn_sites(p, l, k).len() {
        lemma_skipnr_flag_guard(is, p, l, k, q, x);
    } else {
        lemma_skipnr_flag_cut(is, p, l, k, q, x);
    }
}

/// [`lemma_skipnr_flag_post`] over the round's branch back and the
/// found frame's guard.
#[verifier::spinoff_prover]
proof fn lemma_skipnr_flag_guard(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int, x: int)
    requires
        super::btemit::flags::bctx(is, l),
        at_code(is, q, skipn_res_insns(p, l, k, q)),
        skipn_sites(p, l, k).len() > 0,
        !no_recurse(p),
        q + 11 + 2 * skipn_sites(p, l, k).len() <= x < q + 15 + 2 * skipn_sites(p, l, k).len(),
    ensures
        super::op::aflag_at(is, x),
{
    broadcast use super::emit::lemma_f19, super::emit::lemma_f26;

    let t = skipn_res_insns(p, l, k, q);
    lemma_skipnr_split(p, l, k, q);
    let ss = skipn_sites(p, l, k);
    let m = ss.len() as int;
    let found = q + 12 + 2 * m;
    let pre = skipnr_pre(l, q);
    let ds = sdisp_insns(q + 11, ss, 0, found);
    let post = skipnr_post(l, k, q, m);
    assert(q + t.len() <= is.len() <= 0x3_FFFF);
    super::emit::flags::lemma_at(is, q, t, q + 2);
    super::emit::flags::lemma_at(is, q, t, x);
    assert(t[2] == pre[2]);
    let j = x - q;
    assert(t[j] == post[j - 11 - 2 * m]);
    if j == 11 + 2 * m {
        lemma_sdisp_at(q + 11, ss, 0, found, 2 * m - 1);
        assert(t[j - 1] == ds[2 * m - 1]);
    } else {
        assert(t[j - 1] == post[j - 12 - 2 * m]);
    }
}

/// [`lemma_skipnr_flag_post`] over the cut's words.
#[verifier::spinoff_prover]
proof fn lemma_skipnr_flag_cut(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int, x: int)
    requires
        super::btemit::flags::bctx(is, l),
        at_code(is, q, skipn_res_insns(p, l, k, q)),
        skipn_sites(p, l, k).len() > 0,
        !no_recurse(p),
        q + 15 + 2 * skipn_sites(p, l, k).len() <= x < q + skipn_res_insns(p, l, k, q).len(),
    ensures
        super::op::aflag_at(is, x),
{
    broadcast use super::emit::lemma_f19, super::emit::lemma_f26;

    let t = skipn_res_insns(p, l, k, q);
    lemma_skipnr_split(p, l, k, q);
    let ss = skipn_sites(p, l, k);
    let m = ss.len() as int;
    let vv = q + 15 + 2 * m;
    let post = skipnr_post(l, k, q, m);
    assert(q + t.len() <= is.len() <= 0x3_FFFF);
    super::emit::flags::lemma_at(is, q, t, vv + 3);
    super::emit::flags::lemma_at(is, q, t, vv + 17);
    super::emit::flags::lemma_at(is, q, t, vv + 20);
    super::emit::flags::lemma_at(is, q, t, vv + 25);
    super::emit::flags::lemma_at(is, q, t, x);
    let j = x - q;
    assert(t[j] == post[j - 11 - 2 * m]);
    assert(t[j - 1] == post[j - 12 - 2 * m]);
}

/// [`skipi_insns`] at `q` keeps the flags rule (BT-skipname-ign), as a
/// marker's resume: the charge, then the branch back to the backtrack
/// routine, a landing place.
#[verifier::spinoff_prover]
proof fn lemma_skipi_flags(is: Seq<Insn>, l: BtLay, q: int)
    requires
        super::btemit::flags::bctx(is, l),
        at_code(is, q, skipi_insns(l, q)),
    ensures
        super::op::aflags_in(is, q, q + skipi_insns(l, q).len()),
        skipi_insns(l, q).len() > 0 && super::op::land(is[q]),
{
    broadcast use super::emit::lemma_f19, super::emit::lemma_f26;

    let t = skipi_insns(l, q);
    assert(t.len() == 3);
    assert(q + t.len() <= is.len() <= 0x3_FFFF);
    super::emit::flags::lemma_at(is, q, t, q + 2);
    assert forall|x: int| q <= x < q + t.len() implies #[trigger] super::op::aflag_at(is, x) by {
        super::emit::flags::lemma_at(is, q, t, x);
        if x > q {
            super::emit::flags::lemma_at(is, q, t, x - 1);
        }
    }
    super::emit::flags::lemma_at(is, q, t, q);
}

/// [`skipir_insns`] keeps the flags rule (BT-skipname-ign-rec, #2444):
/// each conditional branch right after its compare, the exits and the
/// scan's two inner targets (a frame's step, the round) landing places.
#[verifier::spinoff_prover]
proof fn lemma_skipir_flags(is: Seq<Insn>, l: BtLay, q: int)
    requires
        super::btemit::flags::bctx(is, l),
        at_code(is, q, skipir_insns(l, q)),
    ensures
        super::op::aflags_in(is, q, q + skipir_insns(l, q).len()),
        skipir_insns(l, q).len() > 0 && super::op::land(is[q]),
{
    broadcast use super::emit::lemma_f19, super::emit::lemma_f26;

    let t = skipir_insns(l, q);
    assert(t.len() == 22);
    assert(q + t.len() <= is.len() <= 0x3_FFFF);
    super::emit::flags::lemma_at(is, q, t, q + 5);
    super::emit::flags::lemma_at(is, q, t, q + 10);
    assert forall|x: int| q <= x < q + t.len() implies #[trigger] super::op::aflag_at(is, x) by {
        super::emit::flags::lemma_at(is, q, t, x);
        if x > q {
            super::emit::flags::lemma_at(is, q, t, x - 1);
        }
    }
    super::emit::flags::lemma_at(is, q, t, q);
}

/// [`skips_insns`] keeps the flags rule (BT-skipname-hid, #2471): each
/// conditional branch right after its compare, the exits and the round's
/// head landing places.
#[verifier::spinoff_prover]
proof fn lemma_skips_flags(is: Seq<Insn>, l: BtLay, q: int, ss: Seq<int>)
    requires
        super::btemit::flags::bctx(is, l),
        at_code(is, q, skips_insns(l, q, ss)),
    ensures
        super::op::aflags_in(is, q, q + skips_insns(l, q, ss).len()),
        skips_insns(l, q, ss).len() > 0 && super::op::land(is[q]),
{
    broadcast use super::emit::lemma_f19, super::emit::lemma_f26;

    let t = skips_insns(l, q, ss);
    lemma_skips_len(l, q, ss);
    assert(q + t.len() <= is.len() <= 0x3_FFFF);
    assert forall|x: int| q <= x < q + t.len() implies #[trigger] super::op::aflag_at(is, x) by {
        lemma_skips_flag_x(is, l, q, ss, x);
    }
    super::emit::flags::lemma_at(is, q, t, q);
    reveal(skips_insns);
}

/// [`lemma_skips_flags`] at the `x`th word: in the head, the sites'
/// compares or the tail, each its own query.
proof fn lemma_skips_flag_x(is: Seq<Insn>, l: BtLay, q: int, ss: Seq<int>, x: int)
    requires
        super::btemit::flags::bctx(is, l),
        at_code(is, q, skips_insns(l, q, ss)),
        q <= x < q + 18 + 2 * ss.len(),
    ensures
        super::op::aflag_at(is, x),
{
    if x < q + 6 {
        lemma_skips_flag_hd(is, l, q, ss, x);
    } else if x < q + 6 + 2 * ss.len() {
        lemma_skips_flag_ds(is, l, q, ss, x);
    } else {
        lemma_skips_flag_tc(is, l, q, ss, x);
    }
}

/// [`skips_insns`] as its head, the sites' compares and the tail.
proof fn lemma_skips_split(l: BtLay, q: int, ss: Seq<int>)
    ensures
        ({
            let m = ss.len() as int;
            let t = skips_insns(l, q, ss);
            let hd = chg_insns(q, 1) + seq![
                Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
                Insn::CmpReg { n: 16, m: 4 },
                bc(q + 4, Cond::Lo, l.back),
                Insn::FrLdr { t: 9, k: 0 },
            ];
            let ds = sdisp_insns(q + 6, ss, 0, bail_pc());
            let tc = skips_tail(l, q + 6 + 2 * m, q);
            &&& t == hd + ds + tc
            &&& hd.len() == 6
            &&& ds.len() == 2 * m
            &&& t.len() == 18 + 2 * m
        }),
{
    reveal(skips_insns);
    let m = ss.len() as int;
    lemma_sdisp_len(q + 6, ss, 0, bail_pc());
    let hd = chg_insns(q, 1) + seq![
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 4, Cond::Lo, l.back),
        Insn::FrLdr { t: 9, k: 0 },
    ];
    assert(skips_insns(l, q, ss) =~= hd + sdisp_insns(q + 6, ss, 0, bail_pc()) + skips_tail(l, q + 6 + 2 * m, q));
}

/// [`lemma_skips_flag_x`] in the head.
#[verifier::spinoff_prover]
proof fn lemma_skips_flag_hd(is: Seq<Insn>, l: BtLay, q: int, ss: Seq<int>, x: int)
    requires
        super::btemit::flags::bctx(is, l),
        at_code(is, q, skips_insns(l, q, ss)),
        q <= x < q + 6,
    ensures
        super::op::aflag_at(is, x),
{
    broadcast use super::emit::lemma_f19, super::emit::lemma_f26;

    lemma_skips_split(l, q, ss);
    let t = skips_insns(l, q, ss);
    let hd = chg_insns(q, 1) + seq![
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 4, Cond::Lo, l.back),
        Insn::FrLdr { t: 9, k: 0 },
    ];
    assert(q + t.len() <= is.len() <= 0x3_FFFF);
    super::emit::flags::lemma_at(is, q, t, x);
    if x > q {
        super::emit::flags::lemma_at(is, q, t, x - 1);
    }
    let j = x - q;
    assert(t[j] == hd[j]);
    if j > 0 {
        assert(t[j - 1] == hd[j - 1]);
    }
}

/// [`lemma_skips_flag_x`] in the sites' compares.
#[verifier::spinoff_prover]
proof fn lemma_skips_flag_ds(is: Seq<Insn>, l: BtLay, q: int, ss: Seq<int>, x: int)
    requires
        super::btemit::flags::bctx(is, l),
        at_code(is, q, skips_insns(l, q, ss)),
        q + 6 <= x < q + 6 + 2 * ss.len(),
    ensures
        super::op::aflag_at(is, x),
{
    broadcast use super::emit::lemma_f19, super::emit::lemma_f26;

    lemma_skips_split(l, q, ss);
    let t = skips_insns(l, q, ss);
    let hd = chg_insns(q, 1) + seq![
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 4, Cond::Lo, l.back),
        Insn::FrLdr { t: 9, k: 0 },
    ];
    let ds = sdisp_insns(q + 6, ss, 0, bail_pc());
    assert(q + t.len() <= is.len() <= 0x3_FFFF);
    super::emit::flags::lemma_at(is, q, t, q + 5);
    assert(t[5] == hd[5]);
    super::emit::flags::lemma_at(is, q, t, x);
    super::emit::flags::lemma_at(is, q, t, x - 1);
    let j = x - q;
    lemma_sdisp_at(q + 6, ss, 0, bail_pc(), j - 6);
    assert(t[j] == ds[j - 6]);
    if j > 6 {
        lemma_sdisp_at(q + 6, ss, 0, bail_pc(), j - 7);
        assert(t[j - 1] == ds[j - 7]);
    } else {
        assert(t[j - 1] == hd[5]);
    }
}

/// [`lemma_skips_flag_x`] in the tail.
#[verifier::spinoff_prover]
proof fn lemma_skips_flag_tc(is: Seq<Insn>, l: BtLay, q: int, ss: Seq<int>, x: int)
    requires
        super::btemit::flags::bctx(is, l),
        at_code(is, q, skips_insns(l, q, ss)),
        q + 6 + 2 * ss.len() <= x < q + 18 + 2 * ss.len(),
    ensures
        super::op::aflag_at(is, x),
{
    broadcast use super::emit::lemma_f19, super::emit::lemma_f26;

    lemma_skips_split(l, q, ss);
    let t = skips_insns(l, q, ss);
    let m = ss.len() as int;
    let hd = chg_insns(q, 1) + seq![
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 4, Cond::Lo, l.back),
        Insn::FrLdr { t: 9, k: 0 },
    ];
    let ds = sdisp_insns(q + 6, ss, 0, bail_pc());
    let tc = skips_tail(l, q + 6 + 2 * m, q);
    assert(q + t.len() <= is.len() <= 0x3_FFFF);
    super::emit::flags::lemma_at(is, q, t, q + 5);
    assert(t[5] == hd[5]);
    super::emit::flags::lemma_at(is, q, t, x);
    super::emit::flags::lemma_at(is, q, t, x - 1);
    let j = x - q;
    assert(t[j] == tc[j - 6 - 2 * m]);
    if j > 6 + 2 * m {
        assert(t[j - 1] == tc[j - 7 - 2 * m]);
    } else if m > 0 {
        lemma_sdisp_at(q + 6, ss, 0, bail_pc(), 2 * m - 1);
        assert(t[j - 1] == ds[2 * m - 1]);
    } else {
        assert(t[j - 1] == hd[5]);
    }
}

/// [`skipn_res_insns`]' head: the change to the backtracking frame, the
/// frames' base, its bound and the first frame's site.
pub(crate) open spec fn skipn_pre(l: BtLay, q: int) -> Seq<Insn> {
    chg_insns(q, 1) + seq![
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 4, Cond::Lo, bail_pc()),
        Insn::Mov { d: 6, s: 16 },
        Insn::FrLdr { t: 9, k: 0 },
    ]
}

/// [`skipn_res_insns`]' tail past the sites' compares: the round's
/// branch, the found frame's guard and the `(*SKIP)` end.
pub(crate) open spec fn skipn_post(l: BtLay, k: int, q: int, m: int) -> Seq<Insn> {
    seq![b_to(q + 7 + 2 * m, q + 2)] + sguard_insns(q + 8 + 2 * m) + vend_insns(q + 11 + 2 * m, true, l.dw[k])
}

/// [`skipn_res_insns`] in its three parts ([`lemma_skipn_flags`]).
pub(crate) proof fn lemma_skipn_split(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        skipn_sites(p, l, k).len() > 0,
        no_recurse(p),
        !hid_route(p, l),
    ensures
        ({
            let ss = skipn_sites(p, l, k);
            let m = ss.len() as int;
            &&& skipn_res_insns(p, l, k, q) == skipn_pre(l, q) + sdisp_insns(q + 7, ss, 0, q + 8 + 2 * m) + skipn_post(
                l,
                k,
                q,
                m,
            )
            &&& skipn_pre(l, q).len() == 7
            &&& sdisp_insns(q + 7, ss, 0, q + 8 + 2 * m).len() == 2 * m
            &&& skipn_post(l, k, q, m).len() == 8
            &&& skipn_res_insns(p, l, k, q).len() == 15 + 2 * m
        }),
{
    reveal(skipn_res_insns);
    let ss = skipn_sites(p, l, k);
    let m = ss.len() as int;
    let found = q + 8 + 2 * m;
    lemma_sdisp_len(q + 7, ss, 0, found);
    let t = skipn_res_insns(p, l, k, q);
    assert(t =~= skipn_pre(l, q) + sdisp_insns(q + 7, ss, 0, found) + skipn_post(l, k, q, m));
}

/// [`lemma_skipn_flags`] at the `x`th word, in the head.
#[verifier::spinoff_prover]
proof fn lemma_skipn_flag_pre(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int, x: int)
    requires
        super::btemit::flags::bctx(is, l),
        at_code(is, q, skipn_res_insns(p, l, k, q)),
        skipn_sites(p, l, k).len() > 0,
        no_recurse(p),
        !hid_route(p, l),
        q <= x < q + 7,
    ensures
        super::op::aflag_at(is, x),
{
    broadcast use super::emit::lemma_f19, super::emit::lemma_f26;

    let t = skipn_res_insns(p, l, k, q);
    lemma_skipn_split(p, l, k, q);
    let pre = skipn_pre(l, q);
    assert(q + t.len() <= is.len() <= 0x3_FFFF);
    super::emit::flags::lemma_at(is, q, t, q + 2);
    super::emit::flags::lemma_at(is, q, t, x);
    let j = x - q;
    assert(t[j] == pre[j]);
    assert(t[2] == pre[2]);
    if j > 0 {
        assert(t[j - 1] == pre[j - 1]);
    }
}

/// [`lemma_skipn_flags`] at the `x`th word, among the sites' compares.
#[verifier::spinoff_prover]
proof fn lemma_skipn_flag_ds(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int, x: int)
    requires
        super::btemit::flags::bctx(is, l),
        at_code(is, q, skipn_res_insns(p, l, k, q)),
        skipn_sites(p, l, k).len() > 0,
        no_recurse(p),
        !hid_route(p, l),
        q + 7 <= x < q + 7 + 2 * skipn_sites(p, l, k).len(),
    ensures
        super::op::aflag_at(is, x),
{
    broadcast use super::emit::lemma_f19, super::emit::lemma_f26;

    let t = skipn_res_insns(p, l, k, q);
    lemma_skipn_split(p, l, k, q);
    let ss = skipn_sites(p, l, k);
    let m = ss.len() as int;
    let found = q + 8 + 2 * m;
    let pre = skipn_pre(l, q);
    let ds = sdisp_insns(q + 7, ss, 0, found);
    let post = skipn_post(l, k, q, m);
    assert(q + t.len() <= is.len() <= 0x3_FFFF);
    super::emit::flags::lemma_at(is, q, t, found);
    super::emit::flags::lemma_at(is, q, t, x);
    assert(t[found - q] == post[1]);
    let j = x - q;
    lemma_sdisp_at(q + 7, ss, 0, found, j - 7);
    assert(t[j] == ds[j - 7]);
    if j >= 8 {
        lemma_sdisp_at(q + 7, ss, 0, found, j - 8);
        assert(t[j - 1] == ds[j - 8]);
    } else {
        assert(t[j - 1] == pre[6]);
    }
}

/// [`lemma_skipn_flags`] at the `x`th word, in the tail.
#[verifier::spinoff_prover]
proof fn lemma_skipn_flag_post(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int, x: int)
    requires
        super::btemit::flags::bctx(is, l),
        at_code(is, q, skipn_res_insns(p, l, k, q)),
        skipn_sites(p, l, k).len() > 0,
        no_recurse(p),
        !hid_route(p, l),
        q + 7 + 2 * skipn_sites(p, l, k).len() <= x < q + skipn_res_insns(p, l, k, q).len(),
    ensures
        super::op::aflag_at(is, x),
{
    broadcast use super::emit::lemma_f19, super::emit::lemma_f26;

    let t = skipn_res_insns(p, l, k, q);
    lemma_skipn_split(p, l, k, q);
    let ss = skipn_sites(p, l, k);
    let m = ss.len() as int;
    let found = q + 8 + 2 * m;
    let pre = skipn_pre(l, q);
    let ds = sdisp_insns(q + 7, ss, 0, found);
    let post = skipn_post(l, k, q, m);
    assert(q + t.len() <= is.len() <= 0x3_FFFF);
    super::emit::flags::lemma_at(is, q, t, q + 2);
    super::emit::flags::lemma_at(is, q, t, x);
    assert(t[2] == pre[2]);
    let j = x - q;
    assert(t[j] == post[j - 7 - 2 * m]);
    if j == 7 + 2 * m {
        if m > 0 {
            lemma_sdisp_at(q + 7, ss, 0, found, 2 * m - 1);
            assert(t[j - 1] == ds[2 * m - 1]);
        } else {
            assert(t[j - 1] == pre[6]);
        }
    } else {
        assert(t[j - 1] == post[j - 8 - 2 * m]);
    }
}

} // verus!
