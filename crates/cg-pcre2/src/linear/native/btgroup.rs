//! JS3' for the backtracking profile, the groups' templates (BT-group,
//! docs/jit.md section 3.5): atomic groups and the lookarounds the state
//! model runs as groups (`spec::look_g_at`) take steps as `vm_run_c`'s
//! group arm does (`spec::group_step`, VS-group).
//!
//! - A mark is an ordinary frame ([`btnative::frame_enc`]
//!   (super::btnative::frame_enc)'s `Mark` arm), its site its start's.
//!   The marks have the last sites (`btsim::marks_ok`), so a site's range
//!   says whether the frame is a mark, and whether a lookaround's.
//! - The scan ([`lemma_scan`]) pops frames until one has a site at or above
//!   its bound: the topmost mark (`spec::top_mark`), or the topmost
//!   lookaround's mark, with every frame it popped one the spec's search
//!   passes over ([`lemma_site_mark`]).
//! - A start pushes its mark ([`lemma_push_mark`]); a lookbehind first
//!   finds its body's start, then moves the position there.
//! - Backtracking onto a mark ([`lemma_mark_resume`]): a negative
//!   lookaround holds, so the run goes on past its `LookEnd` from the
//!   snapshot; an atomic group or a positive lookaround fails, a charged
//!   step, and the run backtracks on.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btenc::{B_END, B_FLOOR, V0};
#[cfg(verus_keep_ghost)]
use super::btnative::lemma_core_vars;
#[cfg(verus_keep_ghost)]
use super::btnative::{
    Nx, Way, at_back, at_body, at_head, back_t, frame_enc, fw_l, lemma_body_code, lemma_charges,
    lemma_enc_words, lemma_fw, lemma_moved_vars, lemma_push_fr, lemma_stack_push, rel_core, run_t,
    stack_enc, var_word, way_ok,
};
#[cfg(verus_keep_ghost)]
use super::btref::lemma_s_addimm;
#[cfg(verus_keep_ghost)]
use super::btrun::{
    lemma_at, lemma_charge, lemma_push, lemma_s, lemma_s_b, lemma_s_bc, lemma_s_cmp9,
    lemma_s_cmp21, lemma_s_cmpreg, lemma_s_frldr, lemma_s_ldr, lemma_s_str, lemma_then, place,
    regs_ok,
};
#[cfg(verus_keep_ghost)]
use super::btrun::{lemma_var_write, vars_enc};
#[cfg(verus_keep_ghost)]
use super::btsim::{
    BMem, Bm, BtLay, bail_pc, body_insns, bt_code, charges_ok, exec_b, fsb_l, gbehind_insns,
    gmove_insns, group_insns, group_ok, inst_ok, look_insns, look1_part, mark_res_insns, marks_ok,
    nsites, nv, push_insns, push_len, resume_insns, scan_insns, straight,
};
#[cfg(verus_keep_ghost)]
use super::btsim::{cend_insns, ctgt, gno, rk};
#[cfg(verus_keep_ghost)]
use super::check::{Cond, Insn, Mach, m64, w32};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
#[cfg(verus_keep_ghost)]
use crate::vm::prog::{Inst, LookKind, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::lemma_back_cs_unfold;
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    AttemptView, ChoiceC, Config, GroupNext, MarkKind, group_inst, group_step, lemma_cs_group_step,
    lemma_top_mark_is, look_g_at, look1_at, mark_neg, moved, passed, snap, top_mark, vm_back_cs,
    vm_run_cs,
};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    cond_step, cond_target, lemma_look_g_not_c, look_c_at, look_gc_at, mark_cond,
};

verus! {

// ---- The marks' sites ----

/// A frame's site says whether it is a mark, and whether a lookaround's.
pub(crate) proof fn lemma_site_mark(fr: Seq<int>, b: int, p: Program<u8>, l: BtLay, ch: ChoiceC)
    requires
        frame_enc(fr, b, p, l, ch),
        marks_ok(p, l),
        // BT-napl: no closed frame (`btnapl::closed_fr`).
        !l.napl,
    ensures
        (fr[b] >= l.m0) == (ch is Mark),
        (fr[b] >= l.l0) == (ch matches ChoiceC::Mark(_, k) && k is Look),
        fr[b] < l.m0 ==> passed(ch, false) && passed(ch, true),
        fr[b] < l.l0 ==> passed(ch, true),
        ch matches ChoiceC::Mark(y, _) ==> y.pc == l.sitek[fr[b]],
{
    // BT-scs: a scan_substring's mark (`btscs::scs_mark`) needs the flags.
    reveal(super::btscs::scs_mark);
    let s = fr[b];
    assert(0 <= s < nsites(l));
    let k = l.sitek[s];
    assert((s >= l.m0) == (p.insts@[k] is AtomicStart || p.insts@[k] is LookStart));
    assert((s >= l.l0) == (p.insts@[k] is LookStart));
}

/// A frame region holding a stack holds each of its prefixes.
pub(crate) proof fn lemma_stack_prefix(fr: Seq<int>, p: Program<u8>, l: BtLay, st: Seq<ChoiceC>, j: int)
    requires
        stack_enc(fr, p, l, st),
        0 <= j <= st.len(),
    ensures
        stack_enc(fr, p, l, st.subrange(0, j)),
{
    let t = st.subrange(0, j);
    assert forall|i: int| 0 <= i < t.len() implies #[trigger] frame_enc(fr, i * fw_l(l), p, l, t[i]) by {
        assert(t[i] == st[i]);
        assert(frame_enc(fr, i * fw_l(l), p, l, st[i]));
    }
}

// ---- The scan ----

/// `mov x6, x16`.
pub(crate) proof fn lemma_s_mov616(is: Seq<Insn>, c: Bm, mem: BMem)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == (Insn::Mov { d: 6, s: 16 }),
    ensures
        exec_b(is, c, mem, 1) == Some(Bm { m: Mach { x: c.m.x.update(6, c.m.x[16]), pc: c.m.pc + 1, ..c.m }, ..c }),
{
    lemma_s(is, c, mem, Insn::Mov { d: 6, s: 16 });
    reveal(super::check::step_bt);
}

/// `sub x16, x6, #FS`.
pub(crate) proof fn lemma_s_sub16(is: Seq<Insn>, c: Bm, mem: BMem, imm: u32)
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

/// The scan at `q` ([`scan_insns`]) from `i` frames of the stack `st`,
/// every frame above them with a site below `t`: the bail exit with none
/// left whose site is at or above `t`, else on past the loop at the
/// topmost such frame `j` (the third result), popped down to it.
pub(crate) proof fn lemma_scan(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    st: Seq<ChoiceC>,
    q: int,
    t: int,
    i: int,
) -> (r: (nat, Bm, int))
    requires
        at_code(is, q, scan_insns(q, l, t)),
        c.m.pc == q,
        place(q),
        place(q + 7),
        place(bail_pc()),
        regs_ok(c.m),
        stack_enc(c.fr, p, l, st),
        1 <= nv(l) <= super::btenc::MAX_VARS,
        nsites(l) <= 1023,
        0 <= t < 0x400,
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
            &&& r.1.m.pc == q + 7
            &&& 0 <= j < i
            &&& r.1.m.x[6] == mem.frames + 8 * (j * fw_l(l))
            &&& r.1.m.x[16] == r.1.m.x[6]
            &&& r.1.m.x[9] == c.fr[j * fw_l(l)]
            &&& c.fr[j * fw_l(l)] >= t
            &&& forall|jj: int| j < jj < i ==> #[trigger] c.fr[jj * fw_l(l)] < t
        }),
    decreases i,
{
    let ts = scan_insns(q, l, t);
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
    lemma_at(is, q, ts, 3);
    lemma_s_mov616(is, c3, mem);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_at(is, q, ts, 4);
    assert(0 <= c.fr[b] < nsites(l));
    lemma_s_frldr(is, c4, mem, 9, 0, b);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_at(is, q, ts, 5);
    lemma_s_cmp9(is, c5, mem, t as u32);
    let c6 = exec_b(is, c5, mem, 1)->0;
    lemma_at(is, q, ts, 6);
    lemma_s_bc(is, c6, mem, Cond::Lo, q);
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    lemma_then(is, c, c4, c5, mem, 4, 1);
    lemma_then(is, c, c5, c6, mem, 5, 1);
    lemma_then(is, c, c6, c7, mem, 6, 1);
    assert(regs_ok(c7.m));
    if c.fr[b] < t {
        assert(c7.m.pc == q);
        let r = lemma_scan(is, c7, mem, p, l, st, q, t, i - 1);
        lemma_then(is, c, c7, r.1, mem, 7, r.0);
        (7 + r.0, r.1, r.2)
    } else {
        assert(c7.m.pc == q + 7);
        (7, c7, i - 1)
    }
}

// ---- The starts ----

/// A group's start at `cfg.pc` pushes its mark at `q` (`push_insns`): the
/// frame for `Mark(cfg, kind)` at the top, or the bail exit.
pub(crate) proof fn lemma_push_mark(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    kind: MarkKind,
    q: int,
) -> (r: (nat, Bm))
    requires
        bt_code(is, p, l),
        rel_core(c, mem, p, l, v, st),
        regs_ok(c.m),
        c.m.pc == q,
        at_code(is, q, push_insns(q, l.site[cfg.pc], l)),
        place(q),
        place(q + push_len(l)),
        0 <= cfg.pc < p.insts@.len(),
        0 <= l.site[cfg.pc] < nsites(l),
        c.m.x[2] == cfg.pos,
        0 <= cfg.pos,
        super::btrun::vars_enc(c.blk, l, cfg),
        (kind is Atomic) == (p.insts@[cfg.pc] is AtomicStart),
        kind is Look ==> look_gc_at(p, cfg.pc) || super::btnapl::napl_at(p, l, cfg.pc),
        // BT-link S2: the link loaded, for the mark's word 2.
        l.rec ==> c.m.x[14] == c.blk[super::btsim::blink(l)],
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        regs_ok(r.1.m),
        r.1.blk == c.blk,
        r.1.m.pc == bail_pc() || ({
            &&& r.1.m.pc == q + push_len(l)
            &&& rel_core(r.1, mem, p, l, v, st.push(ChoiceC::Mark(cfg, kind)))
            &&& forall|x: int| 0 <= x < 32 && x != 6 && x != 11 && x != 13 && x != 16 ==> #[trigger] r.1.m.x[x] == c.m.x[x]
        }),
        // BT-scs (#2108 item 2): x1 kept up to the landing.
        super::btscs::x1_kept(is, c, mem, r.0),
        r.1.m.x[1] == c.m.x[1],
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
    let ch = ChoiceC::Mark(cfg, kind);
    assert(snap(ch) == cfg);
    assert(frame_enc(fr2, b, p, l, ch));
    lemma_stack_push(c.fr, fr2, p, l, st, ch);
    super::btlink::lemma_link_push_nr(c.blk[super::btsim::blink(l)], c.fr, fr2, mem.frames, p, l, st, ch);
    let st2 = st.push(ch);
    assert(st2.len() * fw == b + fw);
    super::btscs::lemma_rs_inv_push(l, st, v.whole.len() as int, ch);
    assert(rel_core(d1, mem, p, l, v, st2));
    (j1, d1)
}

/// The head after a group's step: the next instruction's head charges
/// (a group's start or end is not `straight`).
proof fn lemma_next_charged(p: Program<u8>, l: BtLay, k: int)
    requires
        charges_ok(p, l),
        0 <= k,
        k + 1 < p.insts@.len(),
        !straight(p.insts@[k]),
    ensures
        l.chg[k + 1] > 0,
{
    reveal(charges_ok);
    assert(0 <= l.chg[k + 1]);
}

/// A head an instruction branches to charges ([`goes_to`]): an
/// assertion condition's "no" branch (BT-look-cond).
proof fn lemma_goes_charged(p: Program<u8>, l: BtLay, k: int, t: int)
    requires
        charges_ok(p, l),
        0 <= k < p.insts@.len(),
        0 <= t < p.insts@.len(),
        super::btsim::goes_to(p.insts@[k], k, t),
    ensures
        l.chg[t] > 0,
{
    reveal(charges_ok);
}

/// A group's start or end at `k`, at `q` past its head's charge
/// ([`group_insns`]): one `vm_run_c` step (`spec::group_step`), or the
/// bail exit.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_group_step(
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
        p.insts@[cfg.pc] is AtomicStart || p.insts@[cfg.pc] is AtomicEnd || ((p.insts@[cfg.pc] is LookStart
            || p.insts@[cfg.pc] is LookEnd) && !look1_part(p, cfg.pc)),
        // BT-napl: not one of `btnapl`'s templates.
        !super::btnapl::own_n(p, l, cfg.pc),
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        // BT-lbu: a lookaround group's reads are where it goes.
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
        // BT-scs (#2108 item 2): a lookaround's start keeps x1 up to the
        // landing; with the bail class a lookahead's (BT-scs-u part b)
        // and a lookbehind's, the wide guard's too (BT-scs-lbg, #2396).
        p.insts@[cfg.pc] is LookStart ==> super::btscs::x1_kept(is, c, mem, w.j),
{
    let k = cfg.pc;
    let q = c.m.pc;
    let pos = cfg.pos;
    let n = p.insts@.len() as int;
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    let t = body_insns(p, l, k, q);
    assert(t == group_insns(p, l, k, q));
    assert(inst_ok(p, l, k));
    reveal(inst_ok);
    assert(group_ok(p, l, k));
    assert(marks_ok(p, l));
    assert(is.len() <= 0x3_FFFF);
    let f1 = (f - 1) as nat;
    assert(f >= 1);
    assert(group_inst(p, k) || look_c_at(p, k));
    assert(!look1_at(p, k));
    if l.bail {
        super::btutf::lemma_grp_reads(p, v, cfg, st, f);
    }
    crate::vm::spec_csm::lemma_csm_group_step(p, l.ctx, v, mem.last, cfg, st, f1);
    lemma_next_charged(p, l, k);
    assert(w32(c.m.x[8]) <= f1);
    match p.insts@[k] {
        Inst::AtomicStart | Inst::LookStart { .. } => {
            let kind = if p.insts@[k] is AtomicStart {
                MarkKind::Atomic
            } else {
                MarkKind::Look
            };
            let ch = ChoiceC::Mark(cfg, kind);
            let n2 = moved(cfg, k + 1, pos);
            lemma_moved_vars(c.blk, l, cfg, k + 1, pos);
            if let Inst::LookStart { look, end, .. } = p.insts@[k] {
                if let LookKind::Behind { max, .. } = look.kind {
                    return lemma_behind_step(is, mem, p, l, v, c, cfg, st, f);
                }
            }
            // An atomic group or a lookahead: (BT-link S2: the link's
            // load,) the push, then on.
            let r = super::btsim::rk(l);
            let ld = super::btsim::lk_ld(l);
            let ps = push_insns(q + r, l.site[k], l);
            let tl = seq![super::btsim::b_to(q + r + push_len(l), l.heads[k + 1])];
            super::btrun::lemma_snap_len(0, nv(l));
            assert(ps.len() == push_len(l));
            assert(ld.len() == r);
            assert(t == ld + ps + tl);
            lemma_at_code_split(is, q, ld + ps, tl);
            lemma_at_code_split(is, q, ld, ps);
            let (j0, c0) = super::btlink::lemma_lk_ld(is, c, mem, p, l, v, st);
            let (j1, d1) = lemma_push_mark(is, mem, p, l, v, c0, cfg, st, kind, q + r);
            lemma_then(is, c, c0, d1, mem, j0, j1);
            // BT-scs (#2108 item 2) with BT-link S2: x1 kept over the link's load and the push.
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
            lemma_look_g_not_c(p, k);
            if look_c_at(p, k) {
                // An assertion condition's lookahead (BT-look-cond).
                assert(group_step(p, v, cfg, st) is Stuck);
                assert(cond_step(p, v, cfg, st) == GroupNext::Go(n2, st2));
            } else {
                assert(group_step(p, v, cfg, st) == GroupNext::Go(n2, st2));
            }
            assert(at_head(e, mem, p, l, v, n2, st2, f1));
            Way { j: j0 + j1 + 1, e, nx: Nx::Head(n2, st2, f1) }
        },
        Inst::AtomicEnd => lemma_end_step(is, mem, p, l, v, c, cfg, st, f),
        _ => lemma_end_step(is, mem, p, l, v, c, cfg, st, f),
    }
}

/// A lookbehind group's start ([`group_insns`]'s `Behind` arm): its body's
/// start `max` units back, the mark pushed, and the position moved there;
/// or, with fewer units above the floor, past its `LookEnd` (negative) or
/// the backtrack routine (positive).
#[verifier::spinoff_prover]
proof fn lemma_behind_step(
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
        p.insts@[cfg.pc] matches Inst::LookStart { look, .. } && look.kind is Behind,
        !look1_part(p, cfg.pc),
        !super::btnapl::own_n(p, l, cfg.pc),
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
        // BT-scs (#2108 item 2): x1 kept up to the landing.
        // With the bail class too, the wide guard's (BT-scs-lbg, #2396).
        super::btscs::x1_kept(is, c, mem, w.j),
{
    if super::btsim::gwide(l, p.insts@[cfg.pc]->LookStart_look.kind->Behind_max) {
        // BT-lbu-c: with the wide guard.
        return lemma_behind_step_w(is, mem, p, l, v, c, cfg, st, f);
    }
    let k = cfg.pc;
    let q = c.m.pc;
    let pos = cfg.pos;
    let n = p.insts@.len() as int;
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    let t = body_insns(p, l, k, q);
    assert(t == group_insns(p, l, k, q));
    assert(inst_ok(p, l, k));
    reveal(inst_ok);
    assert(group_ok(p, l, k));
    assert(is.len() <= 0x3_FFFF);
    let f1 = (f - 1) as nat;
    assert(group_inst(p, k) || look_c_at(p, k));
    if l.bail {
        assert(f >= 1);
        super::btutf::lemma_grp_reads(p, v, cfg, st, f);
    }
    crate::vm::spec_csm::lemma_csm_group_step(p, l.ctx, v, mem.last, cfg, st, f1);
    lemma_next_charged(p, l, k);
    if let Inst::LookStart { look, end, .. } = p.insts@[k] {
        if let LookKind::Behind { max, .. } = look.kind {
            let m = max as int;
            let e1 = end as int + 1;
            // The `LookEnd` at `end` ends a block: its next charges.
            assert(p.insts@[end as int] is LookEnd);
            lemma_next_charged(p, l, end as int);
            let no = gno(p, l, k);
            let g = gbehind_insns(q, max, no);
            // BT-link S2: the link's load before the push.
            let r = rk(l);
            let ld = super::btsim::lk_ld(l);
            let p0 = q + 6 + r + push_len(l);
            let ps = push_insns(q + 6 + r, l.site[k], l);
            let mv = gmove_insns(p0);
            let tl = seq![super::btsim::b_to(p0 + 5, l.heads[k + 1])];
            super::btrun::lemma_snap_len(0, nv(l));
            assert(ps.len() == push_len(l));
            assert(ld.len() == r);
            assert(t == g + ld + ps + mv + tl);
            lemma_at_code_split(is, q, g + ld + ps + mv, tl);
            lemma_at_code_split(is, q, g + ld + ps, mv);
            lemma_at_code_split(is, q, g + ld, ps);
            lemma_at_code_split(is, q, g, ld);
            // The body's start, and whether it is there
            // (`lemma_behind_check`, on a prover of its own: BT-mark part
            // 2 headroom).
            assert(c.blk[B_FLOOR as int] == v.floor);
            assert(c.m.x[1] == v.s.len() && v.s.len() < 0x8000_0000_0000_0000);
            assert(0 <= v.floor);
            let (j6, d6) = lemma_behind_check(is, mem, c, max, no, pos, v.floor);
            if !(pos - v.floor >= m) {
                return lemma_behind_no(is, mem, p, l, v, c, cfg, st, f, j6, d6);
            }
            let x15 = pos - m;
            assert(d6.m.pc == q + 6);
            assert(d6.blk == c.blk && d6.fr == c.fr);
            lemma_look_g_not_c(p, k);
            if look_c_at(p, k) {
                // An assertion condition's lookbehind (BT-look-cond).
                assert(group_step(p, v, cfg, st) is Stuck);
                assert(cond_step(p, v, cfg, st) == GroupNext::Go(
                    moved(cfg, k + 1, x15),
                    st.push(ChoiceC::Mark(cfg, MarkKind::Look)),
                ));
            } else {
                assert(group_step(p, v, cfg, st) == GroupNext::Go(
                    moved(cfg, k + 1, x15),
                    st.push(ChoiceC::Mark(cfg, MarkKind::Look)),
                ));
            }
            assert(at_code(is, q + 6, ld));
            assert(at_code(is, q + 6 + r, ps));
            assert(at_code(is, p0, mv));
            assert(at_code(is, p0 + 5, tl));
            assert(t.len() == 12 + r + push_len(l));
            let w = lemma_behind_on(is, mem, p, l, v, c, cfg, st, f, d6, x15, 6, 6);
            return w;
        }
    }
    Way { j: 0, e: c, nx: Nx::Bail }
}

/// A group lookaround's `LookStart` has a group's layout facts: the
/// `btsim::inst_ok` step of [`lemma_behind_step_w`], on a prover of its
/// own (headroom, BT-vlb).
#[verifier::spinoff_prover]
proof fn lemma_start_group_ok(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        inst_ok(p, l, k),
        p.insts@[k] is LookStart,
        !look1_part(p, k),
        !super::btnapl::own_n(p, l, k),
    ensures
        group_ok(p, l, k),
{
    reveal(inst_ok);
}

/// A lookbehind group's check at `c.m.pc` ([`gbehind_insns`]) for a
/// position `pos` (x2) of a subject of x1 units over the floor `floor`:
/// with `max` units above the floor, six steps on past it with the body's
/// start `pos - max` in x15; else, four or six steps on, at `no`. On a
/// prover of its own, apart from [`lemma_behind_step_w`] (BT-mark part 2
/// headroom).
#[verifier::spinoff_prover]
proof fn lemma_behind_check(is: Seq<Insn>, mem: BMem, c: Bm, max: u32, no: int, pos: int, floor: int) -> (r: (nat, Bm))
    requires
        at_code(is, c.m.pc, gbehind_insns(c.m.pc, max, no)),
        0 <= c.m.pc,
        c.m.pc + 6 < is.len() <= 0x3_FFFF,
        0 <= no < is.len(),
        regs_ok(c.m),
        c.m.x[2] == pos,
        0 <= pos <= c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= B_FLOOR < c.blk.len(),
        c.blk[B_FLOOR as int] == floor,
        0 <= floor < m64(),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        regs_ok(r.1.m),
        r.1.blk == c.blk && r.1.fr == c.fr,
        forall|x: int| 0 <= x < 32 && x != 11 && x != 15 ==> #[trigger] r.1.m.x[x] == c.m.x[x],
        pos - floor >= max as int ==> r.0 == 6 && r.1.m.pc == c.m.pc + 6 && r.1.m.x[15] == pos - max as int,
        !(pos - floor >= max as int) ==> r.1.m.pc == no,
        // BT-scs (#2108 item 2): x1 kept up to the landing.
        super::btscs::x1_kept(is, c, mem, r.0),
{
    let q = c.m.pc;
    let m = max as int;
    let g = gbehind_insns(q, max, no);
    lemma_at(is, q, g, 0);
    lemma_s_ldr(is, c, mem, 11, B_FLOOR);
    let d1 = exec_b(is, c, mem, 1)->0;
    lemma_at(is, q, g, 1);
    lemma_s(is, d1, mem, Insn::SubImm { d: 15, n: 2, imm: max });
    reveal(super::check::step_bt);
    let d2 = exec_b(is, d1, mem, 1)->0;
    let x15 = if pos >= m {
        pos - m
    } else {
        pos - m + m64()
    };
    if pos >= m {
        vstd::arithmetic::div_mod::lemma_small_mod((pos - m) as nat, m64() as nat);
    } else {
        assert((pos - m) % m64() == pos - m + m64()) by {
            vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(pos - m, m64());
            vstd::arithmetic::div_mod::lemma_small_mod((pos - m + m64()) as nat, m64() as nat);
        }
    }
    assert(d2.m.x[15] == x15);
    lemma_at(is, q, g, 2);
    lemma_s_cmpreg(is, d2, mem, 11, 15);
    let d3 = exec_b(is, d2, mem, 1)->0;
    lemma_at(is, q, g, 3);
    lemma_s_bc(is, d3, mem, Cond::Hi, no);
    let d4 = exec_b(is, d3, mem, 1)->0;
    lemma_then(is, c, d1, d2, mem, 1, 1);
    lemma_then(is, c, d2, d3, mem, 2, 1);
    lemma_then(is, c, d3, d4, mem, 3, 1);
    assert(super::btscs::x1_kept(is, c, mem, 4)) by {
        assert forall|i: nat| 0 < i < 4 implies #[trigger] super::btscs::x1_eq(exec_b(is, c, mem, i), c.m.x[1]) by {
            if i == 1 {
                assert(exec_b(is, c, mem, i) == Some(d1));
            } else if i == 2 {
                assert(exec_b(is, c, mem, i) == Some(d2));
            } else {
                assert(exec_b(is, c, mem, i) == Some(d3));
            }
        }
    }
    if floor > x15 {
        // Fewer than `max` units above the floor.
        assert(!(pos - floor >= m));
        return (4, d4);
    }
    lemma_at(is, q, g, 4);
    lemma_s_cmpreg(is, d4, mem, 15, 1);
    let d5 = exec_b(is, d4, mem, 1)->0;
    lemma_at(is, q, g, 5);
    lemma_s_bc(is, d5, mem, Cond::Hi, no);
    let d6 = exec_b(is, d5, mem, 1)->0;
    lemma_then(is, c, d4, d5, mem, 4, 1);
    lemma_then(is, c, d5, d6, mem, 5, 1);
    super::btscs::lemma_x1_more(is, c, mem, 4, d4);
    super::btscs::lemma_x1_more(is, c, mem, 5, d5);
    if x15 > c.m.x[1] {
        // The position is below `max`: the cursor wrapped.
        assert(pos < m);
        assert(!(pos - floor >= m));
        return (6, d6);
    }
    assert(pos >= m);
    assert(pos - floor >= m);
    (6, d6)
}

/// [`lemma_behind_step`] with the wide guard (BT-lbu-c, `btsim::gwide`):
/// the check, then the guard over the units walked back
/// (`btlookn::lemma_wguard_run`), to the bail exit at a unit at or above
/// 0x80, else the push and the move as without it.
#[verifier::spinoff_prover]
proof fn lemma_behind_step_w(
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
        p.insts@[cfg.pc] matches Inst::LookStart { look, .. } && look.kind is Behind,
        !look1_part(p, cfg.pc),
        // BT-lbu-c: with the wide guard (`btsim::gwide`).
        super::btsim::gwide(l, p.insts@[cfg.pc]->LookStart_look.kind->Behind_max),
        !super::btnapl::own_n(p, l, cfg.pc),
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
        // BT-scs-lbg (#2396): x1 kept up to the landing, the wide guard's
        // too.
        super::btscs::x1_kept(is, c, mem, w.j),
{
    // BT-napl: a group lookbehind's start reads none of `btnapl`'s
    // templates or checks (as `lemma_end_step`); its layout facts come
    // from `lemma_start_group_ok` (BT-vlb, headroom).
    hide(super::btnapl::end_insns);
    hide(super::btnapl::start_insns);
    hide(crate::vm::spec_napl::look_n_at);
    hide(super::btnapl::closed_enc);
    hide(super::btnapl::csite);
    // BT-vlb: nor `btvlb`'s.
    hide(super::btvlb::retry_enc);
    reveal(super::btsim::gwide_insns);
    let k = cfg.pc;
    let q = c.m.pc;
    let pos = cfg.pos;
    let n = p.insts@.len() as int;
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    let t = body_insns(p, l, k, q);
    assert(t == group_insns(p, l, k, q));
    assert(inst_ok(p, l, k));
    lemma_start_group_ok(p, l, k);
    assert(is.len() <= 0x3_FFFF);
    assert(group_inst(p, k) || look_c_at(p, k));
    // VS-wany: the step's own facts (`lemma_cs_group_step`, the reads)
    // are `lemma_behind_step_wg`'s (headroom only).
    lemma_next_charged(p, l, k);
    if let Inst::LookStart { look, end, .. } = p.insts@[k] {
        if let LookKind::Behind { max, .. } = look.kind {
            let m = max as int;
            let e1 = end as int + 1;
            // The `LookEnd` at `end` ends a block: its next charges.
            assert(p.insts@[end as int] is LookEnd);
            lemma_next_charged(p, l, end as int);
            let no = gno(p, l, k);
            let g = gbehind_insns(q, max, no);
            let w = super::btlookn::wguard_len(m, l.ncl);
            let o = 6 + w;
            let wg = super::btlookn::wguard_insns(q + 6, max, l.ncl, no);
            super::btlookn::lemma_wguard(q + 6, max, l.ncl, no);
            // BT-link S2: the link's load before the push.
            let r = rk(l);
            let ld = super::btsim::lk_ld(l);
            let p0 = q + o + r + push_len(l);
            let ps = push_insns(q + o + r, l.site[k], l);
            let mv = gmove_insns(p0);
            let tl = seq![super::btsim::b_to(p0 + 5, l.heads[k + 1])];
            super::btrun::lemma_snap_len(0, nv(l));
            assert(ps.len() == push_len(l));
            assert(ld.len() == r);
            assert(t == g + wg + ld + ps + mv + tl);
            lemma_at_code_split(is, q, g + wg + ld + ps + mv, tl);
            lemma_at_code_split(is, q, g + wg + ld + ps, mv);
            lemma_at_code_split(is, q, g + wg + ld, ps);
            lemma_at_code_split(is, q, g + wg, ld);
            lemma_at_code_split(is, q, g, wg);
            // The body's start, and whether it is there (on a prover of
            // its own, BT-mark part 2 headroom).
            assert(c.blk[B_FLOOR as int] == v.floor);
            assert(c.m.x[1] == v.s.len() && v.s.len() < 0x8000_0000_0000_0000);
            assert(0 <= v.floor);
            let (j6, d6) = lemma_behind_check(is, mem, c, max, no, pos, v.floor);
            if !(pos - v.floor >= m) {
                return lemma_behind_no(is, mem, p, l, v, c, cfg, st, f, j6, d6);
            }
            let x15 = pos - m;
            assert(d6.m.pc == q + 6);
            assert(d6.blk == c.blk && d6.fr == c.fr);
            // BT-lbu-c: the wide guard over the `max` units walked back
            // (`btlookn::lemma_wguard_run`): the bail exit at a unit at or
            // above 0x80 among them, else on with the cursor kept.
            assert(d6.m.x[2] == pos && d6.m.x[1] == v.s.len() && regs_ok(d6.m));
            let (jg, dg) = super::btlookn::lemma_wguard_run(is, d6, mem, l.ncl, max, q + 6, no);
            lemma_then(is, c, d6, dg, mem, 6, jg);
            // BT-scs-lbg (#2396): x1 kept through the check and the guard.
            super::btscs::lemma_x1_then(is, c, d6, mem, 6, jg);
            if exists|i: int| pos - m <= i < pos && #[trigger] mem.cls[mem.subj[i] as int] as int == l.ncl - 1 {
                assert(dg.m.pc == super::btsim::b3_pc());
                return Way { j: 6 + jg, e: dg, nx: Nx::B3 };
            }
            assert(dg.m.pc == q + o && dg.m.x[15] == x15);
            assert(at_code(is, q + o, ld));
            assert(at_code(is, q + o + r, ps));
            assert(at_code(is, p0, mv));
            assert(at_code(is, p0 + 5, tl));
            assert(t.len() == 12 + w + r + push_len(l));
            // VS-wany: headroom only; the step and on, on a prover of its
            // own.
            return lemma_behind_step_wg(is, mem, p, l, v, c, cfg, st, f, dg, x15, o, (6 + jg) as nat);
        }
    }
    Way { j: 0, e: c, nx: Nx::Bail }
}

/// [`lemma_behind_step_w`] past the wide guard, at `dg` (`j6` steps from
/// `c`), every unit walked back below the bail class: the step the
/// guard's units allow, then [`lemma_behind_on`] (VS-wany, #1971:
/// headroom only, so that [`lemma_behind_step_w`] does not carry it).
#[verifier::spinoff_prover]
proof fn lemma_behind_step_wg(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
    dg: Bm,
    x15: int,
    o: int,
    j6: nat,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        at_body(c, mem, p, l, v, cfg, st, f),
        p.insts@[cfg.pc] matches Inst::LookStart { look, .. } && look.kind is Behind,
        !look1_part(p, cfg.pc),
        group_ok(p, l, cfg.pc),
        l.bail,
        exec_b(is, c, mem, j6) == Some(dg),
        j6 >= 1,
        6 <= o,
        dg.m.pc == c.m.pc + o,
        regs_ok(dg.m),
        dg.blk == c.blk && dg.fr == c.fr,
        forall|x: int| 0 <= x < 32 && x != 9 && x != 11 && x != 15 ==> #[trigger] dg.m.x[x] == c.m.x[x],
        dg.m.x[15] == x15,
        x15 == cfg.pos - p.insts@[cfg.pc]->LookStart_look.kind->Behind_max,
        0 <= x15,
        v.floor <= x15,
        forall|i: int|
            x15 <= i < cfg.pos ==> #[trigger] mem.cls[mem.subj[i] as int] as int != l.ncl - 1,
        0 <= c.m.pc,
        // BT-link S2: the link's load before the push.
        at_code(is, c.m.pc + o, super::btsim::lk_ld(l)),
        at_code(is, c.m.pc + o + rk(l), push_insns(c.m.pc + o + rk(l), l.site[cfg.pc], l)),
        at_code(is, c.m.pc + o + rk(l) + push_len(l), gmove_insns(c.m.pc + o + rk(l) + push_len(l))),
        at_code(
            is,
            c.m.pc + o + rk(l) + 5 + push_len(l),
            seq![super::btsim::b_to(c.m.pc + o + rk(l) + 5 + push_len(l), l.heads[cfg.pc + 1])],
        ),
        c.m.pc + o + rk(l) + 6 + push_len(l) <= is.len(),
        l.chg[cfg.pc + 1] > 0,
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
        // BT-scs-lbg (#2396): x1 kept up to the landing
        // ([`lemma_behind_on`]'s).
        super::btscs::x1_kept(is, c, mem, j6) ==> super::btscs::x1_kept(is, c, mem, w.j),
{
    let k = cfg.pc;
    let pos = cfg.pos;
    let m = p.insts@[k]->LookStart_look.kind->Behind_max as int;
    let f1 = (f - 1) as nat;
    lemma_charges(p, l, k);
    assert(group_inst(p, k) || look_c_at(p, k));
    if l.bail {
        assert(f >= 1);
        super::btutf::lemma_grp_reads(p, v, cfg, st, f);
    }
    crate::vm::spec_csm::lemma_csm_group_step(p, l.ctx, v, mem.last, cfg, st, f1);
    // Every unit the guard read is below 0x80 (`btutfg::grp_back`).
    assert(0 <= pos - m && pos <= v.s.len());
    assert(super::btutfg::units_ascii(v.s, pos - m, pos)) by {
        assert forall|j: int| pos - m <= j < pos implies (#[trigger] v.s[j]) < 0x80 by {
            let uu = mem.subj[j] as int;
            assert(0 <= uu < 256);
            assert(!super::btsim::in_b(l, uu));
        }
    }
    lemma_look_g_not_c(p, k);
    if look_c_at(p, k) {
        // An assertion condition's lookbehind (BT-look-cond).
        assert(group_step(p, v, cfg, st) is Stuck);
        assert(cond_step(p, v, cfg, st) == GroupNext::Go(
            moved(cfg, k + 1, x15),
            st.push(ChoiceC::Mark(cfg, MarkKind::Look)),
        ));
    } else {
        assert(group_step(p, v, cfg, st) == GroupNext::Go(
            moved(cfg, k + 1, x15),
            st.push(ChoiceC::Mark(cfg, MarkKind::Look)),
        ));
    }
    lemma_behind_on(is, mem, p, l, v, c, cfg, st, f, dg, x15, o, j6)
}

/// [`lemma_behind_step`] past its check, the body's start `x15` there:
/// the push, the move, then on into the body. The caller hands over the
/// code of those three parts, so that this proof does not unfold
/// [`body_insns`]: its other templates (a caseless backreference's,
/// BT-ref-iU) took this proof past its rlimit.
#[verifier::spinoff_prover]
proof fn lemma_behind_on(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
    d6: Bm,
    x15: int,
    o: int,
    j6: nat,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        at_body(c, mem, p, l, v, cfg, st, f),
        p.insts@[cfg.pc] matches Inst::LookStart { look, .. } && look.kind is Behind,
        look_gc_at(p, cfg.pc),
        group_ok(p, l, cfg.pc),
        exec_b(is, c, mem, j6) == Some(d6),
        j6 >= 1,
        6 <= o,
        d6.m.pc == c.m.pc + o,
        regs_ok(d6.m),
        d6.blk == c.blk && d6.fr == c.fr,
        forall|x: int| 0 <= x < 32 && x != 9 && x != 11 && x != 15 ==> #[trigger] d6.m.x[x] == c.m.x[x],
        d6.m.x[15] == x15,
        0 <= x15 <= cfg.pos,
        run_t(p, l, v, mem, cfg, st, f) == run_t(
            p,
            l,
            v,
            mem,
            moved(cfg, cfg.pc + 1, x15),
            st.push(ChoiceC::Mark(cfg, MarkKind::Look)),
            (f - 1) as nat,
        ),
        0 <= c.m.pc,
        // BT-link S2: the link's load before the push.
        at_code(is, c.m.pc + o, super::btsim::lk_ld(l)),
        at_code(is, c.m.pc + o + rk(l), push_insns(c.m.pc + o + rk(l), l.site[cfg.pc], l)),
        at_code(is, c.m.pc + o + rk(l) + push_len(l), gmove_insns(c.m.pc + o + rk(l) + push_len(l))),
        at_code(
            is,
            c.m.pc + o + rk(l) + 5 + push_len(l),
            seq![super::btsim::b_to(c.m.pc + o + rk(l) + 5 + push_len(l), l.heads[cfg.pc + 1])],
        ),
        c.m.pc + o + rk(l) + 6 + push_len(l) <= is.len(),
        l.chg[cfg.pc + 1] > 0,
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        // BT-lbu: where it lands, for `lemma_behind_step`'s reads.
        w.nx is Bail || w.nx == Nx::Head(moved(cfg, cfg.pc + 1, x15), st.push(ChoiceC::Mark(cfg, MarkKind::Look)), (f - 1) as nat),
        // BT-scs (#2108 item 2): x1 kept up to the landing.
        super::btscs::x1_kept(is, c, mem, j6) ==> super::btscs::x1_kept(is, c, mem, w.j),
{
    let q = c.m.pc;
    let r = rk(l);
    assert(is.len() <= 0x3_FFFF);
    assert(rel_core(d6, mem, p, l, v, st));
    // BT-link S2: the link's load.
    let (j0, d6b) = super::btlink::lemma_lk_ld(is, d6, mem, p, l, v, st);
    lemma_then(is, c, d6, d6b, mem, j6, j0);
    // The push.
    let (j1, d7) = lemma_push_mark(is, mem, p, l, v, d6b, cfg, st, MarkKind::Look, q + o + r);
    lemma_then(is, c, d6b, d7, mem, j6 + j0, j1);
    if super::btscs::x1_kept(is, c, mem, j6) {
        super::btscs::lemma_x1_then(is, c, d6, mem, j6, j0);
        super::btscs::lemma_x1_then(is, c, d6b, mem, j6 + j0, j1);
    }
    if d7.m.pc == bail_pc() {
        return Way { j: j6 + j0 + j1, e: d7, nx: Nx::Bail };
    }
    // The move, then on.
    assert(d7.m.x[15] == x15);
    assert(d7.m.x[8] == c.m.x[8]);
    lemma_behind_move(is, mem, p, l, v, c, cfg, st, f, d7, (j6 + j0 + j1) as nat, x15, o + r)
}

/// [`lemma_behind_on`] past the push, at `d7` (`j0` steps from `c`): the
/// move of the position to the body's start `x15` through `B_END`, then on
/// into the body.
#[verifier::spinoff_prover]
proof fn lemma_behind_move(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
    d7: Bm,
    j0: nat,
    x15: int,
    o: int,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        at_body(c, mem, p, l, v, cfg, st, f),
        p.insts@[cfg.pc] matches Inst::LookStart { look, .. } && look.kind is Behind,
        group_ok(p, l, cfg.pc),
        exec_b(is, c, mem, j0) == Some(d7),
        j0 >= 1,
        6 <= o,
        d7.m.pc == c.m.pc + o + push_len(l),
        at_code(is, c.m.pc + o + push_len(l), gmove_insns(c.m.pc + o + push_len(l))),
        at_code(is, c.m.pc + o + 5 + push_len(l), seq![super::btsim::b_to(c.m.pc + o + 5 + push_len(l), l.heads[cfg.pc + 1])]),
        rel_core(d7, mem, p, l, v, st.push(ChoiceC::Mark(cfg, MarkKind::Look))),
        regs_ok(d7.m),
        d7.blk == c.blk,
        d7.m.x[15] == x15,
        d7.m.x[8] == c.m.x[8],
        0 <= x15 <= cfg.pos,
        l.chg[cfg.pc + 1] > 0,
    ensures
        way_ok(
            is,
            mem,
            p,
            l,
            v,
            c,
            w,
            run_t(p, l, v, mem, moved(cfg, cfg.pc + 1, x15), st.push(ChoiceC::Mark(cfg, MarkKind::Look)), (f - 1) as nat),
        ),
        // BT-lbu: where it lands, for `lemma_behind_step`'s reads.
        w.nx == Nx::Head(moved(cfg, cfg.pc + 1, x15), st.push(ChoiceC::Mark(cfg, MarkKind::Look)), (f - 1) as nat),
        // BT-scs (#2108 item 2): x1 kept up to the landing.
        super::btscs::x1_kept(is, c, mem, j0) && d7.m.x[1] == c.m.x[1] ==> super::btscs::x1_kept(is, c, mem, w.j),
{
    let k = cfg.pc;
    let q = c.m.pc;
    let p0 = q + o + push_len(l);
    let mv = gmove_insns(p0);
    let tl = seq![super::btsim::b_to(p0 + 5, l.heads[k + 1])];
    let st2 = st.push(ChoiceC::Mark(cfg, MarkKind::Look));
    let f1 = (f - 1) as nat;
    assert(is.len() <= 0x3_FFFF);
    super::btnative::lemma_heads_ge(is, p, l, k + 1);
    assert(w32(c.m.x[8]) <= f1) by {
        lemma_charges(p, l, k);
    }
            lemma_at(is, p0, mv, 0);
            lemma_s_addimm(is, d7, mem, 11, 15, 0);
            let d8 = exec_b(is, d7, mem, 1)->0;
            vstd::arithmetic::div_mod::lemma_small_mod(x15 as nat, m64() as nat);
            lemma_at(is, p0, mv, 1);
            lemma_s_str(is, d8, mem, 11, B_END);
            let d9 = exec_b(is, d8, mem, 1)->0;
            lemma_at(is, p0, mv, 2);
            lemma_s_ldr(is, d9, mem, 2, B_END);
            let d10 = exec_b(is, d9, mem, 1)->0;
            lemma_at(is, p0, mv, 3);
            lemma_s_cmp21(is, d10, mem);
            let d11 = exec_b(is, d10, mem, 1)->0;
            lemma_at(is, p0, mv, 4);
            lemma_s_bc(is, d11, mem, Cond::Hi, bail_pc());
            let d12 = exec_b(is, d11, mem, 1)->0;
            lemma_at(is, p0 + 5, tl, 0);
            lemma_s_b(is, d12, mem, l.heads[k + 1]);
            let e = exec_b(is, d12, mem, 1)->0;
            lemma_then(is, c, d7, d8, mem, j0, 1);
            lemma_then(is, c, d8, d9, mem, j0 + 1, 1);
            lemma_then(is, c, d9, d10, mem, j0 + 2, 1);
            lemma_then(is, c, d10, d11, mem, j0 + 3, 1);
            lemma_then(is, c, d11, d12, mem, j0 + 4, 1);
            lemma_then(is, c, d12, e, mem, j0 + 5, 1);
            if super::btscs::x1_kept(is, c, mem, j0) && d7.m.x[1] == c.m.x[1] {
                super::btscs::lemma_x1_more(is, c, mem, j0, d7);
                super::btscs::lemma_x1_more(is, c, mem, j0 + 1, d8);
                super::btscs::lemma_x1_more(is, c, mem, j0 + 2, d9);
                super::btscs::lemma_x1_more(is, c, mem, j0 + 3, d10);
                super::btscs::lemma_x1_more(is, c, mem, j0 + 4, d11);
                super::btscs::lemma_x1_more(is, c, mem, j0 + 5, d12);
            }
            let n2 = moved(cfg, k + 1, x15);
            assert(e.blk == c.blk.update(B_END as int, x15));
            lemma_moved_vars(e.blk, l, cfg, k + 1, x15);
            assert(super::btrun::vars_enc(e.blk, l, n2));
            // BT-mark part 3: `B_END` is not `B_LAST`.
            if l.mark {
                super::btnative::lemma_blast_keep(d7.blk, e.blk, l, mem.last);
            }
            assert(rel_core(e, mem, p, l, v, st2));
            assert(at_head(e, mem, p, l, v, n2, st2, f1));
    Way { j: j0 + 6, e, nx: Nx::Head(n2, st2, f1) }
}

/// A lookbehind group's start with fewer than its length's units above
/// the floor, `j` steps on at `d`, the place its check goes to: a
/// negative lookbehind holds, on past its `LookEnd`; a positive one
/// backtracks.
proof fn lemma_behind_no(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
    j: nat,
    d: Bm,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        at_body(c, mem, p, l, v, cfg, st, f),
        p.insts@[cfg.pc] matches Inst::LookStart { look, .. } && (look.kind matches LookKind::Behind { max, .. } && !(
        cfg.pos - v.floor >= max as int)),
        look_gc_at(p, cfg.pc),
        group_ok(p, l, cfg.pc),
        j >= 1,
        exec_b(is, c, mem, j) == Some(d),
        d.m.pc == gno(p, l, cfg.pc),
        regs_ok(d.m),
        d.blk == c.blk && d.fr == c.fr,
        forall|x: int| 0 <= x < 32 && x != 11 && x != 15 ==> #[trigger] d.m.x[x] == c.m.x[x],
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
        // BT-scs (#2108 item 2): it lands where the check went.
        w.j == j,
{
    let k = cfg.pc;
    let pos = cfg.pos;
    let f1 = (f - 1) as nat;
    lemma_charges(p, l, k);
    assert(group_inst(p, k) || look_c_at(p, k));
    if l.bail {
        super::btutf::lemma_grp_reads(p, v, cfg, st, f);
    }
    crate::vm::spec_csm::lemma_csm_group_step(p, l.ctx, v, mem.last, cfg, st, f1);
    assert(rel_core(d, mem, p, l, v, st));
    lemma_look_g_not_c(p, k);
    if let Inst::LookStart { look, end, cond_no } = p.insts@[k] {
        if look.negated {
            let e1 = end as int + 1;
            assert(p.insts@[end as int] is LookEnd);
            lemma_next_charged(p, l, end as int);
            let n2 = moved(cfg, e1, pos);
            lemma_moved_vars(c.blk, l, cfg, e1, pos);
            if look_c_at(p, k) {
                assert(group_step(p, v, cfg, st) is Stuck);
                assert(cond_step(p, v, cfg, st) == GroupNext::Go(n2, st));
            } else {
                assert(group_step(p, v, cfg, st) == GroupNext::Go(n2, st));
            }
            assert(at_head(d, mem, p, l, v, n2, st, f1));
            return Way { j, e: d, nx: Nx::Head(n2, st, f1) };
        } else if cond_no is Some {
            // A positive assertion condition (BT-look-cond): its "no"
            // branch, which charges (`goes_to`).
            let t = cond_no->0 as int;
            assert(look_c_at(p, k));
            lemma_goes_charged(p, l, k, t);
            let n2 = moved(cfg, t, pos);
            lemma_moved_vars(c.blk, l, cfg, t, pos);
            assert(group_step(p, v, cfg, st) is Stuck);
            assert(cond_step(p, v, cfg, st) == GroupNext::Go(n2, st));
            assert(at_head(d, mem, p, l, v, n2, st, f1));
            return Way { j, e: d, nx: Nx::Head(n2, st, f1) };
        } else {
            assert(group_step(p, v, cfg, st) == GroupNext::Back(st));
            assert(at_back(d, mem, p, l, v, st, f1));
            return Way { j, e: d, nx: Nx::Back(st, f1) };
        }
    }
    Way { j, e: d, nx: Nx::Bail }
}

/// A group's end is not `straight`: [`lemma_next_charged`]'s premise for
/// [`lemma_end_code`]. ([`lemma_end_step`] hid `straight` before #2324:
/// BT-callout-nop's arm in it took that function from 36% to 75% of its
/// rlimit. Its code facts now run apart, where no hide is needed.)
proof fn lemma_end_not_straight(inst: Inst)
    requires
        inst is AtomicEnd || inst is LookEnd,
    ensures
        !straight(inst),
{
}

/// An `AtomicEnd`'s or a group lookaround's `LookEnd`'s template
/// ([`group_insns`]): the scan for its mark, then on with the stack cut
/// below it, or the bail exit.
#[verifier::spinoff_prover]
proof fn lemma_end_step(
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
        p.insts@[cfg.pc] is AtomicEnd || (p.insts@[cfg.pc] is LookEnd && !look1_part(p, cfg.pc)),
        !super::btnapl::own_n(p, l, cfg.pc),
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
{
    let k = cfg.pc;
    let q = c.m.pc;
    // The end's words and its layout facts, on a prover of their own
    // (rlimit headroom, #2324).
    lemma_end_code(is, p, l, k, q);
    lemma_charges(p, l, k);
    if l.bail {
        assert(f >= 1);
        super::btutf::lemma_grp_reads(p, v, cfg, st, f);
    }
    let bound = if p.insts@[k] is AtomicEnd {
        l.m0
    } else {
        l.l0
    };
    let (j1, d1, j) = lemma_scan(is, c, mem, p, l, st, q, bound, st.len() as int);
    if d1.m.pc == bail_pc() {
        return Way { j: j1, e: d1, nx: Nx::Bail };
    }
    lemma_end_scanned(is, mem, p, l, v, c, cfg, st, f, d1, j1, j)
}

/// What [`lemma_end_step`] reads of the code and the layout at the end
/// `k`, its body at `q`: its template ([`group_insns`]) with the scan
/// first, the group's and the marks' layout facts, no `btnapl` flag, and
/// a charged next head.
#[verifier::spinoff_prover]
proof fn lemma_end_code(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        bt_code(is, p, l),
        0 <= k < p.insts@.len(),
        q == l.heads[k] + super::btsim::chg_len(l.chg[k]),
        p.insts@[k] is AtomicEnd || (p.insts@[k] is LookEnd && !look1_part(p, k)),
        !super::btnapl::own_n(p, l, k),
    ensures
        at_code(is, q, group_insns(p, l, k, q)),
        at_code(
            is,
            q,
            scan_insns(
                q,
                l,
                if p.insts@[k] is AtomicEnd {
                    l.m0
                } else {
                    l.l0
                },
            ),
        ),
        group_ok(p, l, k),
        marks_ok(p, l),
        !l.napl,
        is.len() <= 0x3_FFFF,
        k + 1 < p.insts@.len(),
        l.chg[k + 1] > 0,
{
    lemma_body_code(is, p, l, k);
    let t = body_insns(p, l, k, q);
    assert(t == group_insns(p, l, k, q));
    assert(inst_ok(p, l, k));
    // VS-nlw: headroom only; `inst_ok` is revealed where it is read.
    assert(group_ok(p, l, k) && marks_ok(p, l)) by {
        reveal(inst_ok);
    }
    assert(is.len() <= 0x3_FFFF);
    lemma_end_not_straight(p.insts@[k]);
    lemma_next_charged(p, l, k);
    // BT-napl: a flagged layout's ends are `btnapl`'s.
    assert(!l.napl);
    let bound = if p.insts@[k] is AtomicEnd {
        l.m0
    } else {
        l.l0
    };
    let sc = scan_insns(q, l, bound);
    assert(t.subrange(0, 7) == sc);
    lemma_at_code_split(is, q, sc, t.subrange(7, t.len() as int));
    assert(sc + t.subrange(7, t.len() as int) =~= t);
}

/// [`lemma_end_step`] past its scan, at `d1` with x16 at the topmost
/// mark at or above the end's bound, `st[j]`: the link's reload and the
/// site's check ([`lemma_end_check`]), then the atomic or lookaround
/// part, on a prover of its own for headroom (BT-link S2).
#[verifier::spinoff_prover]
proof fn lemma_end_scanned(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
    d1: Bm,
    j1: nat,
    j: int,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        at_body(c, mem, p, l, v, cfg, st, f),
        p.insts@[cfg.pc] is AtomicEnd || (p.insts@[cfg.pc] is LookEnd && !look1_part(p, cfg.pc)),
        group_ok(p, l, cfg.pc),
        marks_ok(p, l),
        !l.napl,
        f >= 1,
        cfg.pc + 1 < p.insts@.len(),
        is.len() <= 0x3_FFFF,
        at_code(is, c.m.pc, group_insns(p, l, cfg.pc, c.m.pc)),
        exec_b(is, c, mem, j1) == Some(d1),
        j1 >= 1,
        d1.blk == c.blk && d1.fr == c.fr && d1.v == c.v,
        regs_ok(d1.m),
        forall|x: int| 0 <= x < 32 && x != 6 && x != 9 && x != 16 ==> #[trigger] d1.m.x[x] == c.m.x[x],
        d1.m.pc == c.m.pc + 7,
        0 <= j < st.len(),
        d1.m.x[6] == mem.frames + 8 * (j * fw_l(l)),
        d1.m.x[16] == d1.m.x[6],
        d1.m.x[9] == c.fr[j * fw_l(l)],
        c.fr[j * fw_l(l)] >= (if p.insts@[cfg.pc] is AtomicEnd {
            l.m0
        } else {
            l.l0
        }),
        forall|jj: int|
            j < jj < st.len() ==> #[trigger] c.fr[jj * fw_l(l)] < (if p.insts@[cfg.pc] is AtomicEnd {
                l.m0
            } else {
                l.l0
            }),
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
{
    let k = cfg.pc;
    let q = c.m.pc;
    let t = group_insns(p, l, k, q);
    let atomic = p.insts@[k] is AtomicEnd;
    let fw = fw_l(l);
    lemma_fw(l, st.len() as int);
    assert(frame_enc(c.fr, j * fw, p, l, st[j]));
    lemma_site_mark(c.fr, j * fw, p, l, st[j]);
    let s = c.fr[j * fw];
    assert(d1.m.x[9] == s && s < 0x400);
    let cut = st.subrange(0, j);
    lemma_stack_prefix(c.fr, p, l, st, j);
    assert(cut.len() == j);
    assert(j * fw + fw <= st.len() * fw);
    super::btscs::lemma_rs_inv_prefix(l, st, v.whole.len() as int, j);
    assert(super::btnative::rel_nl(d1, mem, p, l, v, cut));
    assert forall|jj: int| j < jj < st.len() implies passed(#[trigger] st[jj], !atomic) by {
        assert(frame_enc(c.fr, jj * fw, p, l, st[jj]));
        lemma_site_mark(c.fr, jj * fw, p, l, st[jj]);
    }
    // BT-link S2: the link back from the mark's frame (`lk_rl`), the
    // stack cut below it.
    let r = 2 * rk(l);
    let rl = super::btsim::lk_rl(l);
    assert(st[j] is Mark);
    let imm: u32 = if atomic {
        (l.l0 - 1) as u32
    } else {
        l.site[l.dw[k]] as u32
    };
    let cond = if atomic {
        Cond::Hi
    } else {
        Cond::Ne
    };
    let piece = rl + seq![Insn::CmpImm { n: 9, imm }, super::btsim::bc(q + 8 + r, cond, bail_pc())];
    assert(at_code(is, q + 7, piece)) by {
        assert(t.subrange(7, 9 + r) =~= piece);
        assert forall|i: int| 0 <= i < piece.len() implies #[trigger] is[q + 7 + i] == piece[i] by {
            lemma_at(is, q, t, 7 + i);
            assert(t[7 + i] == t.subrange(7, 9 + r)[i]);
        }
    }
    let (j3, d3) = lemma_end_check(is, mem, p, l, v, c, st, j, d1, j1, q, atomic, imm, cond);
    if d3.m.pc == bail_pc() {
        return Way { j: j3, e: d3, nx: Nx::Bail };
    }
    assert(d3.m.pc == q + 9 + r);
    if atomic {
        // The topmost mark, an atomic group's.
        assert(s < l.l0);
        assert(st[j] matches ChoiceC::Mark(_, kk) && kk is Atomic);
        return lemma_aend(is, mem, p, l, v, c, cfg, st, f, d3, j3, j);
    }
    // The topmost lookaround's mark, its `LookStart`'s.
    let j0 = l.dw[k];
    assert(inst_ok(p, l, j0));
    assert(!look1_at(p, j0) && group_ok(p, l, j0)) by {
        reveal(inst_ok);
    }
    assert(0 <= l.site[j0] < nsites(l) && l.sitek[l.site[j0]] == j0);
    assert(s == l.site[j0]);
    lemma_lend(is, mem, p, l, v, c, cfg, st, f, d3, j3, j)
}

/// [`lemma_end_step`] past its scan, at `d1` with x16 at the mark
/// `st[j]`'s frame: the link's reload (BT-link S2, `btlink::lemma_lk_rl`),
/// the stack cut below the mark, then the site's check (`cmp w9, #imm;
/// b.cond BAIL`), on a prover of its own for headroom.
#[verifier::spinoff_prover]
proof fn lemma_end_check(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    st: Seq<ChoiceC>,
    j: int,
    d1: Bm,
    j1: nat,
    q: int,
    atomic: bool,
    imm: u32,
    cond: Cond,
) -> (r: (nat, Bm))
    requires
        rel_core(c, mem, p, l, v, st),
        exec_b(is, c, mem, j1) == Some(d1),
        d1.fr == c.fr && d1.blk == c.blk,
        super::btnative::rel_nl(d1, mem, p, l, v, st.subrange(0, j)),
        0 <= j < st.len(),
        st[j] is Mark,
        fw_l(l) >= 4,
        d1.m.x[16] == mem.frames + 8 * (j * fw_l(l)),
        0 <= j * fw_l(l),
        j * fw_l(l) + fw_l(l) <= d1.fr.len(),
        0 <= q,
        d1.m.pc == q + 7,
        place(q + 8 + 2 * rk(l)),
        regs_ok(d1.m),
        d1.m.x[9] < 0x400,
        cond == (if atomic {
            Cond::Hi
        } else {
            Cond::Ne
        }),
        at_code(
            is,
            q + 7,
            super::btsim::lk_rl(l) + seq![Insn::CmpImm { n: 9, imm }, super::btsim::bc(q + 8 + 2 * rk(l), cond, bail_pc())],
        ),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        regs_ok(r.1.m),
        r.1.fr == c.fr,
        r.1.blk.len() == c.blk.len(),
        forall|i: int| 0 <= i < c.blk.len() && i != super::btsim::blink(l) ==> #[trigger] r.1.blk[i] == c.blk[i],
        r.1.m.x[16] == d1.m.x[16],
        r.1.m.x[8] == d1.m.x[8],
        r.1.m.x[2] == d1.m.x[2],
        rel_core(r.1, mem, p, l, v, st.subrange(0, j)),
        r.1.m.pc == bail_pc() || r.1.m.pc == q + 9 + 2 * rk(l),
        r.1.m.pc != bail_pc() && atomic ==> d1.m.x[9] <= imm as int,
        r.1.m.pc != bail_pc() && !atomic ==> d1.m.x[9] == imm as int,
{
    let r = 2 * rk(l);
    let rl = super::btsim::lk_rl(l);
    let piece = rl + seq![Insn::CmpImm { n: 9, imm }, super::btsim::bc(q + 8 + r, cond, bail_pc())];
    lemma_at_code_split(is, q + 7, rl, seq![Insn::CmpImm { n: 9, imm }, super::btsim::bc(q + 8 + r, cond, bail_pc())]);
    let (jr, d1b) = super::btlink::lemma_lk_rl(is, d1, mem, p, l, v, st, j, c.blk[super::btsim::blink(l)]);
    lemma_then(is, c, d1, d1b, mem, j1, jr);
    let j1b = (j1 + jr) as nat;
    lemma_at(is, q + 7, piece, r);
    lemma_s_cmp9(is, d1b, mem, imm);
    let d2 = exec_b(is, d1b, mem, 1)->0;
    lemma_at(is, q + 7, piece, r + 1);
    lemma_s_bc(is, d2, mem, cond, bail_pc());
    let d3 = exec_b(is, d2, mem, 1)->0;
    lemma_then(is, c, d1b, d2, mem, j1b, 1);
    lemma_then(is, c, d2, d3, mem, j1b + 1, 1);
    assert(rel_core(d3, mem, p, l, v, st.subrange(0, j)));
    ((j1b + 2) as nat, d3)
}

/// A group lookaround's `LookEnd` past its scan, the link's reload and its
/// site check, at `d3` ([`lemma_end_step`]'s lookaround part, on a prover
/// of its own for headroom, BT-link S2): the topmost lookaround's mark,
/// `st[j]`, is its `LookStart`'s.
#[verifier::spinoff_prover]
proof fn lemma_lend(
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
) -> (w: Way)
    requires
        bt_code(is, p, l),
        at_body(c, mem, p, l, v, cfg, st, f),
        p.insts@[cfg.pc] is LookEnd && !look1_part(p, cfg.pc),
        group_ok(p, l, cfg.pc),
        group_ok(p, l, l.dw[cfg.pc]),
        !look1_at(p, l.dw[cfg.pc]),
        cfg.pc + 1 < p.insts@.len(),
        f >= 1,
        at_code(is, c.m.pc, group_insns(p, l, cfg.pc, c.m.pc)),
        !l.napl,
        0 <= j < st.len(),
        st[j] is Mark,
        forall|jj: int| j < jj < st.len() ==> passed(#[trigger] st[jj], true),
        0 <= j * fw_l(l) && j * fw_l(l) + fw_l(l) <= c.fr.len(),
        frame_enc(c.fr, j * fw_l(l), p, l, st[j]),
        c.fr[j * fw_l(l)] == l.site[l.dw[cfg.pc]],
        0 <= l.site[l.dw[cfg.pc]] < nsites(l) && l.sitek[l.site[l.dw[cfg.pc]]] == l.dw[cfg.pc],
        exec_b(is, c, mem, j3) == Some(d3),
        j3 >= 1,
        d3.m.pc == c.m.pc + 9 + 2 * rk(l),
        regs_ok(d3.m),
        super::btrun::vars_enc(d3.blk, l, cfg) && d3.fr == c.fr,
        d3.m.x[16] == mem.frames + 8 * (j * fw_l(l)),
        d3.m.x[8] == c.m.x[8],
        d3.m.x[2] == c.m.x[2],
        rel_core(d3, mem, p, l, v, st.subrange(0, j)),
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
{
    hide(straight);
    let k = cfg.pc;
    let q = c.m.pc;
    let t = group_insns(p, l, k, q);
    let r = 2 * rk(l);
    let rl = super::btsim::lk_rl(l);
    let cut = st.subrange(0, j);
    let fw = fw_l(l);
    let j0 = l.dw[k];
    let s = c.fr[j * fw];
    let f1 = (f - 1) as nat;
    if l.bail {
        super::btutf::lemma_grp_reads(p, v, cfg, st, f);
    }
    lemma_charges(p, l, k);
    assert(group_inst(p, k) || look_c_at(p, k));
    crate::vm::spec_csm::lemma_csm_group_step(p, l.ctx, v, mem.last, cfg, st, f1);
    lemma_end_not_straight(p.insts@[k]);
    lemma_next_charged(p, l, k);
    lemma_site_mark(c.fr, j * fw, p, l, st[j]);
    assert(st[j] is Mark);
    let m = st[j]->Mark_0;
    assert(m.pc == j0);
    lemma_top_mark_is(st, true, j);
    assert(look_gc_at(p, m.pc) && p.insts@[m.pc]->end as int == k);
    lemma_look_g_not_c(p, j0);
    if look_c_at(p, j0) {
        // An assertion condition (BT-look-cond).
        assert(st[j] == ChoiceC::Mark(m, MarkKind::Look));
        assert(at_code(is, q + 9 + r, cend_insns(q + 9 + r, l, ctgt(p, l, j0)))) by {
            let pre = scan_insns(q, l, l.l0) + rl + seq![
                Insn::CmpImm { n: 9, imm: l.site[j0] as u32 },
                super::btsim::bc(q + 8 + r, Cond::Ne, bail_pc()),
            ];
            assert(t == pre + cend_insns(q + 9 + r, l, ctgt(p, l, j0)));
            lemma_at_code_split(is, q, pre, cend_insns(q + 9 + r, l, ctgt(p, l, j0)));
        }
        return lemma_cend(is, mem, p, l, v, c, cfg, st, f, d3, j3, j, m);
    }
    if mark_neg(p, m, MarkKind::Look) {
        assert(group_step(p, v, cfg, st) == GroupNext::Back(cut));
    } else {
        assert(group_step(p, v, cfg, st) == GroupNext::Go(moved(cfg, k + 1, m.pos), cut));
    }
    assert(c.fr[j * fw + 1] == m.pos);
    lemma_gend(is, mem, p, l, v, c, cfg, st, f, d3, j3, j, m)
}

/// An `AtomicEnd` past its scan and site check, at `d3` ([`lemma_end_step`]'s
/// atomic part, on a prover of its own for headroom, BT-link S0): the
/// topmost mark, `st[j]`, is its group's, so on with the stack cut below it.
#[verifier::spinoff_prover]
proof fn lemma_aend(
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
) -> (w: Way)
    requires
        bt_code(is, p, l),
        at_body(c, mem, p, l, v, cfg, st, f),
        p.insts@[cfg.pc] is AtomicEnd,
        cfg.pc + 1 < p.insts@.len(),
        f >= 1,
        at_code(is, c.m.pc, group_insns(p, l, cfg.pc, c.m.pc)),
        !l.napl,
        0 <= j < st.len(),
        st[j] matches ChoiceC::Mark(_, kk) && kk is Atomic,
        forall|jj: int| j < jj < st.len() ==> passed(#[trigger] st[jj], false),
        0 <= j * fw_l(l) && j * fw_l(l) + fw_l(l) <= c.fr.len(),
        exec_b(is, c, mem, j3) == Some(d3),
        j3 >= 1,
        d3.m.pc == c.m.pc + 9 + 2 * rk(l),
        regs_ok(d3.m),
        // BT-link S2: the block but the link's word is `c`'s.
        super::btrun::vars_enc(d3.blk, l, cfg) && d3.fr == c.fr,
        d3.m.x[16] == mem.frames + 8 * (j * fw_l(l)),
        d3.m.x[8] == c.m.x[8],
        d3.m.x[2] == c.m.x[2],
        rel_core(d3, mem, p, l, v, st.subrange(0, j)),
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
{
    let k = cfg.pc;
    let q = c.m.pc;
    let t = group_insns(p, l, k, q);
    lemma_next_charged(p, l, k);
    if l.bail {
        super::btutf::lemma_grp_reads(p, v, cfg, st, f);
    }
    let f1 = (f - 1) as nat;
    let cut = st.subrange(0, j);
    let pos = cfg.pos;
    lemma_charges(p, l, k);
    assert(is.len() <= 0x3_FFFF);
    assert(group_inst(p, k));
    crate::vm::spec_csm::lemma_csm_group_step(p, l.ctx, v, mem.last, cfg, st, f1);
    lemma_top_mark_is(st, false, j);
    let n2 = moved(cfg, k + 1, pos);
    lemma_moved_vars(d3.blk, l, cfg, k + 1, pos);
    lemma_at(is, q, t, 9 + 2 * rk(l));
    lemma_s_b(is, d3, mem, l.heads[k + 1]);
    let e = exec_b(is, d3, mem, 1)->0;
    lemma_then(is, c, d3, e, mem, j3, 1);
    assert(group_step(p, v, cfg, st) == GroupNext::Go(n2, cut));
    assert(at_head(e, mem, p, l, v, n2, cut, f1));
    Way { j: j3 + 1, e, nx: Nx::Head(n2, cut, f1) }
}

/// A group lookaround's `LookEnd` past its scan and site check, at `d3`
/// ([`lemma_end_step`]'s last part, on a prover of its own for headroom,
/// BT-vlb): a negative one backtracks with the stack cut below its mark;
/// a positive one goes on at the mark's position, or to the bail exit.
#[verifier::spinoff_prover]
proof fn lemma_gend(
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
        p.insts@[cfg.pc] is LookEnd,
        cfg.pc + 1 < p.insts@.len(),
        f >= 1,
        at_code(is, c.m.pc, group_insns(p, l, cfg.pc, c.m.pc)),
        run_t(p, l, v, mem, cfg, st, f) == match group_step(p, v, cfg, st) {
            GroupNext::Go(n, s) => run_t(p, l, v, mem, n, s, (f - 1) as nat),
            GroupNext::Back(s) => back_t(p, l, v, mem, s, (f - 1) as nat),
            GroupNext::Stuck => match cond_step(p, v, cfg, st) {
                GroupNext::Go(n, s) => run_t(p, l, v, mem, n, s, (f - 1) as nat),
                GroupNext::Back(s) => back_t(p, l, v, mem, s, (f - 1) as nat),
                GroupNext::Stuck => None,
            },
        },
        0 <= j < st.len(),
        st[j] == ChoiceC::Mark(m, MarkKind::Look),
        m.pc == l.dw[cfg.pc],
        look_gc_at(p, m.pc),
        !look_c_at(p, m.pc),
        p.insts@[m.pc]->end as int == cfg.pc,
        mark_neg(p, m, MarkKind::Look) ==> group_step(p, v, cfg, st) == GroupNext::Back(st.subrange(0, j)),
        !mark_neg(p, m, MarkKind::Look) ==> group_step(p, v, cfg, st) == GroupNext::Go(
            moved(cfg, cfg.pc + 1, m.pos),
            st.subrange(0, j),
        ),
        c.fr[j * fw_l(l) + 1] == m.pos,
        0 <= j * fw_l(l) && j * fw_l(l) + fw_l(l) <= c.fr.len(),
        exec_b(is, c, mem, j3) == Some(d3),
        j3 >= 1,
        d3.m.pc == c.m.pc + 9 + 2 * rk(l),
        regs_ok(d3.m),
        // BT-link S2: the block but the link's word is `c`'s.
        super::btrun::vars_enc(d3.blk, l, cfg) && d3.fr == c.fr,
        d3.m.x[16] == mem.frames + 8 * (j * fw_l(l)),
        d3.m.x[8] == c.m.x[8],
        rel_core(d3, mem, p, l, v, st.subrange(0, j)),
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
{
    let k = cfg.pc;
    let q = c.m.pc;
    let t = group_insns(p, l, k, q);
    let r = 2 * rk(l);
    lemma_next_charged(p, l, k);
    if l.bail {
        super::btutf::lemma_grp_reads(p, v, cfg, st, f);
    }
    let fw = fw_l(l);
    let f1 = (f - 1) as nat;
    let cut = st.subrange(0, j);
    let pos = cfg.pos;
    lemma_charges(p, l, k);
    assert(is.len() <= 0x3_FFFF);
    if mark_neg(p, m, MarkKind::Look) {
        lemma_at(is, q, t, 9 + r);
        lemma_s_b(is, d3, mem, l.back);
        let e = exec_b(is, d3, mem, 1)->0;
        lemma_then(is, c, d3, e, mem, j3, 1);
        assert(at_back(e, mem, p, l, v, cut, f1));
        return Way { j: j3 + 1, e, nx: Nx::Back(cut, f1) };
    }
    // A positive lookaround: on at the mark's position.
    lemma_at(is, q, t, 9 + r);
    lemma_s_frldr(is, d3, mem, 2, 1, j * fw);
    let d4 = exec_b(is, d3, mem, 1)->0;
    lemma_at(is, q, t, 10 + r);
    lemma_s_cmp21(is, d4, mem);
    let d5 = exec_b(is, d4, mem, 1)->0;
    lemma_at(is, q, t, 11 + r);
    lemma_s_bc(is, d5, mem, Cond::Hi, bail_pc());
    let d6 = exec_b(is, d5, mem, 1)->0;
    lemma_then(is, c, d3, d4, mem, j3, 1);
    lemma_then(is, c, d4, d5, mem, j3 + 1, 1);
    lemma_then(is, c, d5, d6, mem, j3 + 2, 1);
    if d6.m.pc == bail_pc() {
        return Way { j: j3 + 3, e: d6, nx: Nx::Bail };
    }
    let n2 = moved(cfg, k + 1, m.pos);
    lemma_moved_vars(d3.blk, l, cfg, k + 1, m.pos);
    lemma_at(is, q, t, 12 + r);
    lemma_s_b(is, d6, mem, l.heads[k + 1]);
    let e = exec_b(is, d6, mem, 1)->0;
    lemma_then(is, c, d6, e, mem, j3 + 3, 1);
    assert(group_step(p, v, cfg, st) == GroupNext::Go(n2, cut));
    assert(at_head(e, mem, p, l, v, n2, cut, f1));
    Way { j: j3 + 4, e, nx: Nx::Head(n2, cut, f1) }
}

/// An assertion condition's `LookEnd` past its scan and site check, at
/// `d3` ([`cend_insns`], BT-look-cond): the topmost lookaround's mark,
/// `st[j]`, is its `LookStart`'s; the match start the mark snapshotted
/// put back, then on at the mark's position where a matched body sends
/// the condition (`spec::cond_step`), with the stack cut below the mark.
#[verifier::spinoff_prover]
proof fn lemma_cend(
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
        p.insts@[cfg.pc] is LookEnd,
        group_ok(p, l, cfg.pc),
        f >= 1,
        run_t(p, l, v, mem, cfg, st, f) == match group_step(p, v, cfg, st) {
            GroupNext::Go(n, s) => run_t(p, l, v, mem, n, s, (f - 1) as nat),
            GroupNext::Back(s) => back_t(p, l, v, mem, s, (f - 1) as nat),
            GroupNext::Stuck => match cond_step(p, v, cfg, st) {
                GroupNext::Go(n, s) => run_t(p, l, v, mem, n, s, (f - 1) as nat),
                GroupNext::Back(s) => back_t(p, l, v, mem, s, (f - 1) as nat),
                GroupNext::Stuck => None,
            },
        },
        0 <= j < st.len(),
        st[j] == ChoiceC::Mark(m, MarkKind::Look),
        top_mark(st, true) == j,
        m.pc == l.dw[cfg.pc],
        look_c_at(p, m.pc),
        p.insts@[m.pc]->end as int == cfg.pc,
        l.chg[cfg.pc + 1] > 0,
        exec_b(is, c, mem, j3) == Some(d3),
        j3 >= 1,
        d3.m.pc == c.m.pc + 9 + 2 * rk(l),
        at_code(is, c.m.pc + 9 + 2 * rk(l), cend_insns(c.m.pc + 9 + 2 * rk(l), l, ctgt(p, l, m.pc))),
        regs_ok(d3.m),
        // BT-link S2: the block but the link's word is `c`'s.
        super::btrun::vars_enc(d3.blk, l, cfg) && d3.fr == c.fr,
        d3.m.x[16] == mem.frames + 8 * (j * fw_l(l)),
        d3.m.x[8] == c.m.x[8],
        rel_core(d3, mem, p, l, v, st.subrange(0, j)),
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        // BT-look-cond-u S2a: where it lands, for `lemma_end_step`'s reads.
        !(w.nx is Bail) ==> group_step(p, v, cfg, st) is Stuck && (cond_step(p, v, cfg, st) matches GroupNext::Go(n, s)
            && w.nx == Nx::Head(n, s, (f - 1) as nat)),
{
    let k = cfg.pc;
    let q9 = c.m.pc + 9 + 2 * rk(l);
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
    lemma_s_str(is, d4, mem, 11, super::btsim::vstart(l) as u32);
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
    let n2 = Config { pc: target, pos: m.pos, start: m.start, ..cfg };
    let w = super::btsim::vstart(l);
    lemma_var_write(d3.blk, l, w, m.start);
    assert(d8.blk == d3.blk.update(w, m.start));
    assert(vars_enc(d8.blk, l, n2));
    lemma_core_vars(d3, d8, mem, p, l, v, cut);
    match p.insts@[m.pc] {
        Inst::LookStart { look, end, cond_no } => {
            let t = cond_no->0 as int;
            assert(group_ok(p, l, m.pc)) by {
                reveal(inst_ok);
                assert(inst_ok(p, l, m.pc));
            }
            if look.negated {
                assert(target == t && to == l.heads[t]);
                lemma_goes_charged(p, l, m.pc, t);
            } else {
                assert(target == k + 1 && to == l.heads[k + 1]);
            }
        },
        _ => {},
    }
    assert(0 <= target < n);
    lemma_at(is, q9, ce, 5);
    lemma_s_b(is, d8, mem, to);
    let e = exec_b(is, d8, mem, 1)->0;
    lemma_then(is, c, d8, e, mem, j3 + 5, 1);
    assert(group_step(p, v, cfg, st) is Stuck);
    assert(cond_step(p, v, cfg, st) == GroupNext::Go(n2, cut));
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

// ---- Backtracking onto a mark ----

/// The resume template of a mark `Mark(y, kind)` the backtrack routine
/// popped off `rest.push(..)` ([`mark_res_insns`]): `vm_back_c`'s mark
/// arm.
pub(crate) proof fn lemma_mark_resume(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    d: Bm,
    rest: Seq<ChoiceC>,
    y: Config,
    kind: MarkKind,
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
        (kind is Atomic) == (p.insts@[y.pc] is AtomicStart),
        kind is Look ==> look_gc_at(p, y.pc),
        d.m.x[2] == y.pos,
        0 <= y.pos <= v.s.len(),
        super::btrun::vars_enc(d.blk, l, y),
        w32(d.m.x[8]) <= f,
    ensures
        way_ok(is, mem, p, l, v, d, w, back_t(p, l, v, mem, rest.push(ChoiceC::Mark(y, kind)), f)),
        // BT-lbu: a lookaround group's mark reads where it goes.
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_back(p, v, rest.push(ChoiceC::Mark(y, kind)), f)),
        // BT-scs (#2108 item 2): x1 kept up to the landing.
        super::btscs::x1_kept(is, d, mem, w.j),
{
    let k = y.pc;
    let q = l.res[l.site[k]];
    let st = rest.push(ChoiceC::Mark(y, kind));
    crate::vm::spec_csm::lemma_back_csm_unfold(p, l.ctx, v, mem.last, st, f);
    crate::vm::spec_scs::lemma_cs_view(p, v, st.last());
    super::btutf::lemma_mark_reads(p, v, rest, y, kind, f);
    assert(st.drop_last() =~= rest);
    assert(st.last() == ChoiceC::Mark(y, kind));
    reveal(resume_insns);
    assert(inst_ok(p, l, k));
    reveal(inst_ok);
    assert(p.insts@[k] is AtomicStart || p.insts@[k] is LookStart);
    if p.insts@[k] is LookStart {
        assert(look_gc_at(p, k));
        lemma_look_g_not_c(p, k);
        assert(!look1_at(p, k));
    }
    assert(group_ok(p, l, k));
    let r = resume_insns(p, l, k);
    assert(r == mark_res_insns(p, l, k, q));
    assert(super::btsim::bt_code_u(is, p, l));
    assert(place(q));
    if mark_neg(p, y, kind) {
        // A negative lookaround holds: on past its `LookEnd`.
        if let Inst::LookStart { end, .. } = p.insts@[k] {
            let e1 = end as int + 1;
            assert(p.insts@[end as int] is LookEnd);
            lemma_next_charged(p, l, end as int);
            lemma_at(is, q, r, 0);
            lemma_s_b(is, d, mem, l.heads[e1]);
            let e = exec_b(is, d, mem, 1)->0;
            let n2 = moved(y, e1, y.pos);
            lemma_moved_vars(d.blk, l, y, e1, y.pos);
            assert(at_head(e, mem, p, l, v, n2, rest, f));
            return Way { j: 1, e, nx: Nx::Head(n2, rest, f) };
        }
        Way { j: 0, e: d, nx: Nx::Bail }
    } else if mark_cond(p, y, kind) {
        // A positive assertion condition's body failed (BT-look-cond): on
        // to its "no" branch from the restored snapshot.
        if let Inst::LookStart { cond_no: Some(tn), .. } = p.insts@[k] {
            let t = tn as int;
            assert(0 <= t < p.insts@.len());
            lemma_goes_charged(p, l, k, t);
            lemma_at(is, q, r, 0);
            lemma_s_b(is, d, mem, l.heads[t]);
            let e = exec_b(is, d, mem, 1)->0;
            let n2 = moved(y, t, y.pos);
            lemma_moved_vars(d.blk, l, y, t, y.pos);
            assert(moved(y, cond_target(p, y.pc, false), y.pos) == n2);
            assert(at_head(e, mem, p, l, v, n2, rest, f));
            return Way { j: 1, e, nx: Nx::Head(n2, rest, f) };
        }
        Way { j: 0, e: d, nx: Nx::Bail }
    } else {
        // It failed: a step of its own, then on backtracking.
        let ch = super::btsim::chg_insns(q, 1);
        let tl = seq![super::btsim::b_to(q + 2, l.back)];
        assert(r == ch + tl);
        lemma_at_code_split(is, q, ch, tl);
        let (j1, d1) = lemma_charge(is, d, mem, q, 1);
        if d1.m.pc == bail_pc() {
            return Way { j: j1, e: d1, nx: Nx::Bail };
        }
        lemma_at(is, q + 2, tl, 0);
        lemma_s_b(is, d1, mem, l.back);
        let e = exec_b(is, d1, mem, 1)->0;
        lemma_then(is, d, d1, e, mem, j1, 1);
        super::btscs::lemma_x1_more(is, d, mem, j1, d1);
        let f1 = (f - 1) as nat;
        assert(f >= 1);
        vstd::arithmetic::div_mod::lemma_small_mod(d1.m.x[8] as nat, 0x1_0000_0000nat);
        assert(at_back(e, mem, p, l, v, rest, f1));
        Way { j: j1 + 1, e, nx: Nx::Back(rest, f1) }
    }
}

} // verus!
