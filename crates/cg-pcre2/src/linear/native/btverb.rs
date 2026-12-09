//! JS3' for the backtracking profile, the verbs' templates (BT-verbs,
//! docs/jit.md section 3.5): `(*COMMIT)`, `(*PRUNE)`, `(*SKIP)`,
//! `(*THEN)` and the compiler's `ThenBranch` and `ThenGroupEnd` markers
//! take steps as `spec::vm_run_cs` does (VS-verbs-b's run with the static
//! boundary).
//!
//! - A verb is an ordinary frame ([`btnative::frame_enc`]
//!   (super::btnative::frame_enc)'s `Verb` arm), its site its own; the
//!   verb pushes it and goes on ([`lemma_verb_step`]).
//! - Backtracking onto it ([`lemma_verb_resume`]), a charged step: a
//!   marker backtracks on; a cutting verb with a boundary scans down to
//!   the boundary's frame ([`lemma_bscan`]), the topmost frame of the
//!   boundary's site, which is `spec::static_boundary`'s choice point
//!   ([`lemma_site_bound`]), puts it back on top and backtracks onto it;
//!   one with none ends the attempt with its outcome in the block
//!   (`btnative::vanswer`).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btenc::{B_AT, B_END, B_ZERO, V0};
#[cfg(verus_keep_ghost)]
use super::btgroup::lemma_stack_prefix;
#[cfg(verus_keep_ghost)]
use super::btnative::{
    Nx, Way, at_back, at_body, at_head, back_t, end_t, frame_enc, fw_l, lemma_body_code,
    lemma_charges, lemma_enc_words, lemma_fw, lemma_moved_vars, lemma_push_fr, lemma_stack_push,
    mlast, rel_core, run_t, stack_enc, vanswer, var_word, way_ok,
};
#[cfg(verus_keep_ghost)]
use super::btref::lemma_s_addimm;
#[cfg(verus_keep_ghost)]
use super::btrun::{
    data_in, lemma_at, lemma_charge, lemma_push, lemma_s, lemma_s_b, lemma_s_bc, lemma_s_cmp9,
    lemma_s_cmpreg, lemma_s_frldr, lemma_s_ldr, lemma_s_str, lemma_then, place, regs_ok,
};
#[cfg(verus_keep_ghost)]
use super::btscope::{lemma_vk_code, vscope_m};
#[cfg(verus_keep_ghost)]
use super::btsim::{
    BMem, Bm, BtLay, bail_pc, body_insns, bscan_insns, bt_code, charges_ok, chg_insns, data_at,
    exec_b, fsb_l, inst_ok, nomatch_pc, nsites, nv, push_insns, push_len, repush_insns,
    resume_insns, straight, vcode, vend_insns, verb_insns, verb_ok, verb_res_insns,
};
#[cfg(verus_keep_ghost)]
use super::check::{Cond, Insn, Mach, m64, w32};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
#[cfg(verus_keep_ghost)]
use crate::vm::prog::{Inst, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    AttemptView, ChoiceC, Config, VerbKind, lemma_back_cs_unfold, lemma_top_at, lemma_top_at_some,
    lemma_top_then_is, local_item, look_gc_at, look1_at, mark_at, moved, rec_open, snap,
    state_inst, static_boundary, then_at, top_at, top_then, verb_end, verb_kind, verb_kind_m,
    verb_scope, vm_back_cs, vm_rep_cs, vm_run_cs,
};

verus! {

// ---- The state model's steps ----

/// `vm_run_cs`'s step at a verb: its choice point pushed, on past it.
proof fn lemma_vm_verb(p: Program<u8>, l: BtLay, v: AttemptView<u8>, mem: BMem, cfg: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= cfg.pc < p.insts@.len(),
        // BT-mark part 3: `verb_kind` names only unnamed verbs, so this is
        // no mark-setting verb, where `vm_run_csm`'s verb arm is
        // `vm_run_cs`'s.
        verb_kind(p, cfg.pc) is Some,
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
    assert(crate::vm::spec::verb_kind_m(p, cfg.pc) == verb_kind(p, cfg.pc));
    assert(crate::vm::spec::mark_set(p, cfg) == cfg);
}

/// `vm_run_csm`'s step at a mark-setting verb (BT-mark part 3): the mark
/// set, its choice point pushed with it, on past it, the last mark its
/// name's ([`mlast`]).
proof fn lemma_vm_mark(p: Program<u8>, l: BtLay, v: AttemptView<u8>, mem: BMem, cfg: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= cfg.pc < p.insts@.len(),
        crate::vm::spec::mark_name(p, cfg.pc) is Some,
    ensures
        ({
            let m = crate::vm::spec::mark_set(p, cfg);
            run_t(p, l, v, mem, cfg, st, f) == run_t(
                p,
                l,
                v,
                mlast(mem, crate::vm::spec::last_set(p, cfg.pc, mem.last)),
                moved(m, cfg.pc + 1, cfg.pos),
                st.push(ChoiceC::Verb(m)),
                (f - 1) as nat,
            )
        }),
{
    reveal_with_fuel(crate::vm::spec_csm::vm_run_csm, 1);
    reveal_with_fuel(crate::vm::spec_csm::vm_back_csm, 1);
    reveal_with_fuel(crate::vm::spec_csm::vm_rep_csm, 1);
    crate::vm::spec::lemma_verb_kind_m(p, cfg.pc);
    assert(p.insts@[cfg.pc] is Verb);
    assert(!local_item(p.insts@[cfg.pc]));
    assert(!state_inst(p.insts@[cfg.pc]));
    assert(!look1_at(p, cfg.pc));
    assert(verb_kind_m(p, cfg.pc) is Some);
}

// ---- The boundary's site ----

/// A frame's site is the boundary's, at the scope `s` (a lookaround's
/// `LookStart` run as a group or, BT-look-cond-v, an assertion
/// condition's, or a `ThenBranch`), exactly when its choice point is one
/// `spec::top_then` stops at; at a lookaround's `LookStart`, one
/// `spec::top_at` stops at.
pub(crate) proof fn lemma_site_bound(fr: Seq<int>, b: int, p: Program<u8>, l: BtLay, ch: ChoiceC, s: int)
    requires
        frame_enc(fr, b, p, l, ch),
        0 <= s < p.insts@.len(),
        crate::vm::spec::look_gc_at(p, s) || verb_kind(p, s) == Some(VerbKind::Branch),
        0 <= l.site[s] < nsites(l),
        l.sitek[l.site[s]] == s,
        forall|t: int| 0 <= t < nsites(l) ==> 0 <= #[trigger] l.sitek[t] < p.insts@.len() && l.site[l.sitek[t]] == t,
    ensures
        (fr[b] == l.site[s]) == then_at(ch, s),
        look_gc_at(p, s) ==> then_at(ch, s) == mark_at(ch, s),
{
    let t = fr[b];
    assert(0 <= t < nsites(l));
    assert(l.site[l.sitek[t]] == t);
    match ch {
        ChoiceC::At(y) => {
            // A `Split`'s, or a counted group's test's (BT-count).
            assert(p.insts@[l.sitek[t]] is Split || p.insts@[l.sitek[t]] is Repeat);
            if t == l.site[s] {
                assert(l.sitek[t] == s);
            }
        },
        ChoiceC::Rep(y, aux) => {
            // BT-vlb: or a retry's, a `LookEnd`'s.
            assert(p.insts@[l.sitek[t]] is RepeatOne || p.insts@[l.sitek[t]] is LookEnd);
            if t == l.site[s] {
                assert(l.sitek[t] == s);
            }
        },
        ChoiceC::Mark(y, k) => {
            // BT-napl: a closed frame's site is a `LookEnd`'s.
            if super::btnapl::closed_fr(l, ch) {
                assert(p.insts@[l.sitek[t]] is LookEnd);
            } else if super::btscs::rs_fr(l, ch) {
                // BT-scs: a restore frame's site is the restore one, a `Match`'s.
                assert(p.insts@[l.sitek[t]] is Match);
            } else {
                assert(y.pc == l.sitek[t]);
                if y.pc == s {
                    assert(!(p.insts@[s] is AtomicStart));
                    assert(k is Look);
                }
            }
        },
        ChoiceC::Verb(y) => {
            assert(y.pc == l.sitek[t]);
            if y.pc == s {
                assert(p.insts@[s] is Verb);
            }
        },
        // No frame encodes a recursion's mark (VS-recurse).
        ChoiceC::Rec(_) => {},
    }
}

// ---- The scan ----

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

/// The boundary's scan at `q` ([`bscan_insns`]) from `i` frames of the
/// stack `st`, no frame above them of site `t`: the bail exit with none
/// left of site `t`, else on past the loop at the topmost such frame `j`
/// (the third result), popped down to it.
pub(crate) proof fn lemma_bscan(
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
        at_code(is, q, bscan_insns(q, l, t)),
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
            &&& c.fr[j * fw_l(l)] == t
            &&& forall|jj: int| j < jj < i ==> #[trigger] c.fr[jj * fw_l(l)] != t
        }),
    decreases i,
{
    let ts = bscan_insns(q, l, t);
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
    lemma_s_bc(is, c6, mem, Cond::Ne, q);
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    lemma_then(is, c, c4, c5, mem, 4, 1);
    lemma_then(is, c, c5, c6, mem, 5, 1);
    lemma_then(is, c, c6, c7, mem, 6, 1);
    assert(regs_ok(c7.m));
    if c.fr[b] != t {
        assert(c7.m.pc == q);
        let r = lemma_bscan(is, c7, mem, p, l, st, q, t, i - 1);
        lemma_then(is, c, c7, r.1, mem, 7, r.0);
        (7 + r.0, r.1, r.2)
    } else {
        assert(c7.m.pc == q + 7);
        (7, c7, i - 1)
    }
}

// ---- The push ----

/// A verb at `cfg.pc` pushes its frame at `q` (`push_insns`): the frame
/// for `Verb(cfg)` at the top, or the bail exit.
pub(crate) proof fn lemma_push_verb(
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
        verb_kind_m(p, cfg.pc) is Some || crate::vm::spec::skip_named(p, cfg.pc) is Some,
        // BT-recurse-then (#2423): the link loaded, for the frame's word 2.
        l.rec ==> c.m.x[14] == c.blk[super::btsim::blink(l)],
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        regs_ok(r.1.m),
        r.1.blk == c.blk,
        r.1.m.pc == bail_pc() || ({
            &&& r.1.m.pc == q + push_len(l)
            &&& rel_core(r.1, mem, p, l, v, st.push(ChoiceC::Verb(cfg)))
            &&& forall|x: int| 0 <= x < 32 && x != 6 && x != 11 && x != 13 && x != 16 ==> #[trigger] r.1.m.x[x] == c.m.x[x]
        }),
        // BT-scs (#2122): x1 is kept up to the landing.
        super::btscs::x1_kept(is, c, mem, r.0),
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
    let ch = ChoiceC::Verb(cfg);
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

/// The head after a verb: the next instruction's head charges (a verb is
/// not `straight`).
pub(crate) proof fn lemma_next_charged(p: Program<u8>, l: BtLay, k: int)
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

/// A verb at `k`, at `q` past its head's charge ([`verb_insns`]): its
/// frame pushed, on to the next instruction, as `vm_run_cs` does; or the
/// bail exit.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_verb_step(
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
        p.insts@[cfg.pc] is Verb,
        !crate::vm::spec::accept_at(p, cfg.pc),
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        // Where it lands (BT-verbs-u: the read set's verb arm); a
        // mark-setting verb (BT-mark part 3) over its last mark.
        w.nx is Bail || (f >= 1 && crate::vm::spec::mark_name(p, cfg.pc) is None && w.nx == Nx::Head(
            moved(cfg, cfg.pc + 1, cfg.pos),
            st.push(ChoiceC::Verb(cfg)),
            (f - 1) as nat,
        )) || (f >= 1 && crate::vm::spec::mark_name(p, cfg.pc) is Some && w.nx == Nx::HeadM(
            crate::vm::spec::mark_name(p, cfg.pc)->0 + 1,
            moved(crate::vm::spec::mark_set(p, cfg), cfg.pc + 1, cfg.pos),
            st.push(ChoiceC::Verb(crate::vm::spec::mark_set(p, cfg))),
            (f - 1) as nat,
        )),
        // BT-scs (#2122): an unnamed verb's push keeps x1 up to the
        // landing.
        crate::vm::spec::mark_name(p, cfg.pc) is None ==> super::btscs::x1_kept(is, c, mem, w.j),
{
    let k = cfg.pc;
    let q = c.m.pc;
    let pos = cfg.pos;
    if crate::vm::spec::mark_name(p, k) is Some {
        return lemma_mark_step(is, mem, p, l, v, c, cfg, st, f);
    }
    // BT-skipname: a `(*SKIP:NAME)`'s push (`btskipn`).
    if crate::vm::spec::skip_named(p, k) is Some {
        return super::btskipn::lemma_skipn_step(is, mem, p, l, v, c, cfg, st, f);
    }
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    let t = body_insns(p, l, k, q);
    assert(t == verb_insns(p, l, k, q));
    reveal(verb_insns);
    assert(inst_ok(p, l, k));
    reveal(inst_ok);
    assert(verb_ok(p, l, k));
    super::btscope::lemma_vscope_m(p, l.ctx, k);
    assert(is.len() <= 0x3_FFFF);
    let f1 = (f - 1) as nat;
    assert(f >= 1);
    lemma_vm_verb(p, l, v, mem, cfg, st, f);
    lemma_next_charged(p, l, k);
    assert(w32(c.m.x[8]) <= f1);
    let ch = ChoiceC::Verb(cfg);
    let n2 = moved(cfg, k + 1, pos);
    lemma_moved_vars(c.blk, l, cfg, k + 1, pos);
    // BT-recurse-then (#2423): the link's load, the push, then on.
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
    let (j1, d1) = lemma_push_verb(is, mem, p, l, v, c0, cfg, st, q + r);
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

/// [`lemma_verb_step`] for a mark-setting verb (BT-mark part 3,
/// `btsim::mark_insns`): its name's index into the mark variable (with
/// the trail's charge) and `B_LAST`, then its frame pushed with the mark
/// set, on to the next instruction over the memory with its last mark
/// (`Nx::HeadM`), as `vm_run_csm` does; or the bail exit.
#[verifier::spinoff_prover]
proof fn lemma_mark_step(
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
        p.insts@[cfg.pc] is Verb,
        !crate::vm::spec::accept_at(p, cfg.pc),
        crate::vm::spec::mark_name(p, cfg.pc) is Some,
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        w.nx is Bail || (f >= 1 && w.nx == Nx::HeadM(
            crate::vm::spec::mark_name(p, cfg.pc)->0 + 1,
            moved(crate::vm::spec::mark_set(p, cfg), cfg.pc + 1, cfg.pos),
            st.push(ChoiceC::Verb(crate::vm::spec::mark_set(p, cfg))),
            (f - 1) as nat,
        )),
{
    let k = cfg.pc;
    let q = c.m.pc;
    let pos = cfg.pos;
    let n = crate::vm::spec::mark_name(p, k)->0 as int;
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    let t = body_insns(p, l, k, q);
    assert(t == verb_insns(p, l, k, q));
    reveal(verb_insns);
    assert(inst_ok(p, l, k));
    reveal(inst_ok);
    assert(verb_ok(p, l, k));
    assert(super::btsim::bt_code_u(is, p, l));
    assert(l.mark && !l.scs);
    let d0 = super::btsim::d0(l);
    assert(data_at(l, d0 + n, n));
    assert(d0 + n < 0x1000);
    let f1 = (f - 1) as nat;
    assert(f >= 1);
    // The code: the mark's store, the push, the branch on.
    let pre = seq![Insn::LdrBlk { t: 11, k: (d0 + n) as u32 }];
    let vm = super::btsim::vmark(l);
    let bl = super::btsim::blast(l);
    let sti = super::btsim::store_insns(q + 1, seq![], 11, vm, l);
    let sb = seq![Insn::StrBlk { t: 11, k: bl as u32 }];
    // BT-recurse-then (#2423): the link's load before the push.
    let r = super::btsim::rk(l);
    let ld = super::btsim::lk_ld(l);
    let ps = push_insns(q + 7 + r, l.site[k], l);
    let tl = seq![super::btsim::b_to(q + 7 + r + push_len(l), l.heads[k + 1])];
    super::btrun::lemma_snap_len(0, nv(l));
    assert(ld.len() == r);
    assert(super::btsim::store_insns(q, pre, 11, vm, l) =~= pre + sti);
    assert(t =~= pre + sti + sb + ld + ps + tl);
    lemma_at_code_split(is, q, pre + sti + sb + ld + ps, tl);
    lemma_at_code_split(is, q, pre + sti + sb + ld, ps);
    lemma_at_code_split(is, q, pre + sti + sb, ld);
    lemma_at_code_split(is, q, pre + sti, sb);
    lemma_at_code_split(is, q, pre, sti);
    assert(place(q + 7 + r + push_len(l)));
    // The name's index into x11.
    assert(c.blk[d0 + n] == n) by {
        assert(c.blk[d0 + (d0 + n - d0)] == l.data[d0 + n - d0]);
    }
    lemma_at(is, q, pre, 0);
    lemma_s_ldr(is, c, mem, 11, (d0 + n) as u32);
    let c1 = exec_b(is, c, mem, 1)->0;
    assert(c1.m.x[11] == n);
    // The mark variable, with the trail's charge.
    let (j2, c2) = super::btrun::lemma_store(is, c1, mem, q + 1, 11, vm, l);
    lemma_then(is, c, c1, c2, mem, 1, j2);
    if c2.m.pc == bail_pc() {
        return Way { j: 1 + j2, e: c2, nx: Nx::Bail };
    }
    let m = crate::vm::spec::mark_set(p, cfg);
    assert(m == Config { mark: n + 1, ..cfg });
    assert(super::btrun::enc_mark(n + 1) == n);
    assert(c2.m.x[11] == n);
    lemma_core_mark(c, c2, mem, p, l, v, cfg, st, n);
    // `B_LAST`.
    lemma_at(is, q + 6, sb, 0);
    lemma_s_str(is, c2, mem, 11, bl as u32);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 1 + j2, 1);
    let x = n + 1;
    let mx = mlast(mem, x);
    assert(c3.blk == c2.blk.update(bl, super::btrun::enc_mark(x)));
    super::btnative::lemma_blast_set(c2, c3, mem, p, l, v, st, x);
    assert(super::btrun::vars_enc(c3.blk, l, m)) by {
        assert forall|j: int| 0 <= j < l.nslots implies #[trigger] c3.blk[V0 + j] == c2.blk[V0 + j] by {}
        assert forall|r: int| 0 <= r < l.nregs implies #[trigger] c3.blk[V0 + l.nslots + r] == c2.blk[V0 + l.nslots + r] by {}
    }
    // The push, over the memory with the last mark `x`.
    crate::vm::spec::lemma_verb_kind_m(p, k);
    let (j0, c4) = super::btlink::lemma_lk_ld(is, c3, mx, p, l, v, st);
    super::btsim::lemma_exec_b_mem(is, c3, mx, mem, j0);
    lemma_then(is, c, c3, c4, mem, 2 + j2, j0);
    let (j4, d4) = lemma_push_verb(is, mx, p, l, v, c4, m, st, q + 7 + r);
    super::btsim::lemma_exec_b_mem(is, c4, mx, mem, j4);
    lemma_then(is, c, c4, d4, mem, 2 + j2 + j0, j4);
    if d4.m.pc == bail_pc() {
        return Way { j: 2 + j2 + j0 + j4, e: d4, nx: Nx::Bail };
    }
    lemma_at(is, q + 7 + r + push_len(l), tl, 0);
    lemma_s_b(is, d4, mem, l.heads[k + 1]);
    let e = exec_b(is, d4, mem, 1)->0;
    super::btsim::lemma_exec_b_mem(is, d4, mx, mem, 1);
    lemma_then(is, c, d4, e, mem, 2 + j2 + j0 + j4, 1);
    lemma_vm_mark(p, l, v, mem, cfg, st, f);
    lemma_next_charged(p, l, k);
    let n2 = moved(m, k + 1, pos);
    lemma_moved_vars(c3.blk, l, m, k + 1, pos);
    let st2 = st.push(ChoiceC::Verb(m));
    assert(w32(e.m.x[8]) <= f1);
    assert(at_head(e, mx, p, l, v, n2, st2, f1));
    let w = Way { j: 3 + j2 + j0 + j4, e, nx: Nx::HeadM(x, n2, st2, f1) };
    assert(super::btnative::lands_m(mem, p, l, v, e, w.nx, run_t(p, l, v, mem, cfg, st, f))) by {
        reveal(super::btnative::lands_m);
    }
    w
}

/// The mark's store into its variable (BT-mark part 3): the relation
/// holds of the block it leaves, whose variables are `mark_set(cfg)`'s.
proof fn lemma_core_mark(
    c: Bm,
    c2: Bm,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    cfg: Config,
    st: Seq<ChoiceC>,
    n: int,
)
    requires
        rel_core(c, mem, p, l, v, st),
        super::btrun::vars_enc(c.blk, l, cfg),
        l.mark,
        crate::vm::spec::mark_name(p, cfg.pc) == Some(n as u32),
        0 <= n < 0x1000,
        c2.blk == c.blk.update(super::btsim::vmark(l), n),
        c2.fr == c.fr,
        super::btrun::kept_but(c2.m, c.m, 11, 13),
    ensures
        rel_core(c2, mem, p, l, v, st),
        super::btrun::vars_enc(c2.blk, l, crate::vm::spec::mark_set(p, cfg)),
        c2.m.x[2] == c.m.x[2],
{
    let vm = super::btsim::vmark(l);
    assert(V0 <= vm < V0 + nv(l));
    assert(super::btrun::same_but_vars(c2.blk, c.blk, l));
    assert forall|j: int| 0 <= j < c2.blk.len() implies 0 <= #[trigger] c2.blk[j] < m64() by {
        if j != vm {
            assert(c2.blk[j] == c.blk[j]);
        }
    }
    super::btnative::lemma_core_vars(c, c2, mem, p, l, v, st);
    let m = crate::vm::spec::mark_set(p, cfg);
    assert(super::btrun::enc_mark(n + 1) == n);
    assert(super::btrun::vars_enc(c2.blk, l, m)) by {
        assert forall|j: int| 0 <= j < l.nslots implies #[trigger] c2.blk[V0 + j] == c.blk[V0 + j] by {}
        assert forall|r: int| 0 <= r < l.nregs implies #[trigger] c2.blk[V0 + l.nslots + r] == c.blk[V0 + l.nslots + r] by {}
    }
}

// ---- Backtracking onto a verb ----

/// The boundary the scan found: the topmost frame of the boundary's site
/// `l.site[s]` at `j` is `spec::static_boundary`'s choice point.
#[verifier::spinoff_prover]
proof fn lemma_found_bound(fr: Seq<int>, p: Program<u8>, l: BtLay, rest: Seq<ChoiceC>, k: int, s: int, j: int)
    requires
        stack_enc(fr, p, l, rest),
        0 <= k < p.insts@.len(),
        verb_kind_m(p, k) is Some,
        !(verb_kind_m(p, k) == Some(VerbKind::Branch) || verb_kind_m(p, k) == Some(VerbKind::GroupEnd)
            || verb_kind_m(p, k) == Some(VerbKind::Mark)),
        s == vscope_m(p, l.ctx, k),
        0 <= s < p.insts@.len(),
        crate::vm::spec::look_gc_at(p, s) || verb_kind(p, s) == Some(VerbKind::Branch),
        verb_kind_m(p, k) != Some(VerbKind::Then) ==> look_gc_at(p, s),
        0 <= l.site[s] < nsites(l),
        l.sitek[l.site[s]] == s,
        forall|t: int| 0 <= t < nsites(l) ==> 0 <= #[trigger] l.sitek[t] < p.insts@.len() && l.site[l.sitek[t]] == t,
        0 <= j < rest.len(),
        fr[j * fw_l(l)] == l.site[s],
        forall|jj: int| j < jj < rest.len() ==> #[trigger] fr[jj * fw_l(l)] != l.site[s],
    ensures
        static_boundary(p, l.ctx, rest, verb_kind_m(p, k)->0, k) == j,
{
    let vk = verb_kind_m(p, k)->0;
    assert(frame_enc(fr, j * fw_l(l), p, l, rest[j]));
    lemma_site_bound(fr, j * fw_l(l), p, l, rest[j], s);
    assert forall|jj: int| j < jj < rest.len() implies !then_at(#[trigger] rest[jj], s) by {
        assert(frame_enc(fr, jj * fw_l(l), p, l, rest[jj]));
        lemma_site_bound(fr, jj * fw_l(l), p, l, rest[jj], s);
    }
    lemma_top_then_is(rest, s, j);
    if !(vk is Then) {
        // The scope is a `LookStart`: `top_at` stops where `top_then` does.
        assert(mark_at(rest[j], s));
        lemma_top_at_some(rest, s, j);
        lemma_top_at(rest, s);
        let ta = top_at(rest, s);
        if ta > j {
            assert(mark_at(rest[ta], s));
            assert(frame_enc(fr, ta * fw_l(l), p, l, rest[ta]));
            lemma_site_bound(fr, ta * fw_l(l), p, l, rest[ta], s);
            assert(fr[ta * fw_l(l)] != l.site[s]);
        }
        assert(verb_scope(p, k, false) == s);
    }
}

/// The resume template of a verb's frame `Verb(y)` the backtrack routine
/// popped off `rest.push(..)` ([`verb_res_insns`]): `vm_back_cs`'s verb
/// arm.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_verb_resume(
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
        verb_kind_m(p, y.pc) is Some,
        d.m.x[2] == y.pos,
        0 <= y.pos <= v.s.len(),
        super::btrun::vars_enc(d.blk, l, y),
        w32(d.m.x[8]) <= f,
    ensures
        way_ok(is, mem, p, l, v, d, w, back_t(p, l, v, mem, rest.push(ChoiceC::Verb(y)), f)),
        // Where it lands (BT-verbs-u S2b: the read set's verb arm; beside
        // recursion too since BT-verbs-ur, #2171): a marker below itself,
        // a cutting verb with a static boundary below it.
        w.nx is Bail || ({
            let vk = verb_kind_m(p, y.pc)->0;
            let sb = static_boundary(p, l.ctx, rest, vk, y.pc);
            &&& f >= 1
            &&& (vk is Branch || vk is GroupEnd || vk is Mark) ==> w.nx == Nx::Back(rest, (f - 1) as nat)
            &&& !(vk is Branch || vk is GroupEnd || vk is Mark) && sb >= 0 ==> w.nx == Nx::Back(
                rest.subrange(0, sb + 1),
                (f - 1) as nat,
            )
        }),
        // BT-scs (#2122): a cutting verb's end with no boundary, in a
        // program with no recursion, keeps x1 up to the landing.
        !(verb_kind_m(p, y.pc) == Some(VerbKind::Branch) || verb_kind_m(p, y.pc) == Some(VerbKind::GroupEnd)
            || verb_kind_m(p, y.pc) == Some(VerbKind::Mark)) && vscope_m(p, l.ctx, y.pc) < 0 && crate::vm::spec::no_recurse(p)
            ==> super::btscs::x1_kept(is, d, mem, w.j),
{
    let k = y.pc;
    let q = l.res[l.site[k]];
    let st = rest.push(ChoiceC::Verb(y));
    let vk = verb_kind_m(p, k)->0;
    crate::vm::spec_csm::lemma_back_csm_unfold(p, l.ctx, v, mem.last, st, f);
    assert(st.drop_last() =~= rest);
    assert(st.last() == ChoiceC::Verb(y));
    reveal(resume_insns);
    assert(inst_ok(p, l, k));
    reveal(inst_ok);
    assert(p.insts@[k] is Verb);
    assert(verb_ok(p, l, k));
    let r = resume_insns(p, l, k);
    assert(r == verb_res_insns(p, l, k, q));
    assert(super::btsim::bt_code_u(is, p, l));
    assert(place(q));
    let ch = chg_insns(q, 1);
    let tl = r.subrange(2, r.len() as int);
    assert(r == ch + tl);
    lemma_at_code_split(is, q, ch, tl);
    let (j1, d1) = lemma_charge(is, d, mem, q, 1);
    if d1.m.pc == bail_pc() {
        return Way { j: j1, e: d1, nx: Nx::Bail };
    }
    let f1 = (f - 1) as nat;
    assert(f >= 1);
    vstd::arithmetic::div_mod::lemma_small_mod(d1.m.x[8] as nat, 0x1_0000_0000nat);
    assert(w32(d1.m.x[8]) <= f1);
    if vk is Branch || vk is GroupEnd || vk is Mark {
        // A marker, or (BT-mark part 3) a `(*MARK:NAME)`: on backtracking.
        assert(tl == seq![super::btsim::b_to(q + 2, l.back)]);
        lemma_at(is, q + 2, tl, 0);
        lemma_s_b(is, d1, mem, l.back);
        let e = exec_b(is, d1, mem, 1)->0;
        lemma_then(is, d, d1, e, mem, j1, 1);
        assert(at_back(e, mem, p, l, v, rest, f1));
        return Way { j: j1 + 1, e, nx: Nx::Back(rest, f1) };
    }
    let s = vscope_m(p, l.ctx, k);
    if s >= 0 {
        lemma_resume_bound(is, mem, p, l, v, d, d1, j1, rest, y, f)
    } else if crate::vm::spec::no_recurse(p) {
        lemma_resume_end(is, mem, p, l, v, d, d1, j1, rest, y, f)
    } else {
        lemma_resume_rec(is, mem, p, l, v, d, d1, j1, rest, y, f)
    }
}

/// [`lemma_verb_resume`] of a cutting verb with a boundary, past its
/// charge (`d1`, after `j1` steps from `d`): the scan, the boundary's
/// frame back on top, and on backtracking onto it.
#[verifier::spinoff_prover]
proof fn lemma_resume_bound(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    d: Bm,
    d1: Bm,
    j1: nat,
    rest: Seq<ChoiceC>,
    y: Config,
    f: nat,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        rel_core(d, mem, p, l, v, rest),
        0 <= y.pc < p.insts@.len(),
        0 <= l.site[y.pc] < nsites(l),
        at_code(is, l.res[l.site[y.pc]], resume_insns(p, l, y.pc)),
        verb_kind_m(p, y.pc) is Some,
        !(verb_kind_m(p, y.pc) == Some(VerbKind::Branch) || verb_kind_m(p, y.pc) == Some(VerbKind::GroupEnd)
            || verb_kind_m(p, y.pc) == Some(VerbKind::Mark)),
        vscope_m(p, l.ctx, y.pc) >= 0,
        exec_b(is, d, mem, j1) == Some(d1),
        j1 >= 1,
        d1.m.pc == l.res[l.site[y.pc]] + 2,
        regs_ok(d1.m),
        d1.blk == d.blk && d1.fr == d.fr,
        super::btrun::kept_but(d1.m, d.m, 8, 8),
        w32(d1.m.x[8]) <= w32(d.m.x[8]),
        f >= 1,
        w32(d1.m.x[8]) <= f - 1,
    ensures
        way_ok(
            is,
            mem,
            p,
            l,
            v,
            d,
            w,
            if static_boundary(p, l.ctx, rest, verb_kind_m(p, y.pc)->0, y.pc) < 0 {
                end_t(mem, y, verb_end(verb_kind_m(p, y.pc)->0, y))
            } else {
                back_t(
                    p,
                    l,
                    v,
                    mem,
                    rest.push(ChoiceC::Verb(y)).subrange(0, static_boundary(p, l.ctx, rest, verb_kind_m(p, y.pc)->0, y.pc) + 1),
                    (f - 1) as nat,
                )
            },
        ),
        // Where it lands (BT-verbs-u S2b).
        w.nx is Bail || w.nx == Nx::Back(
            rest.subrange(0, static_boundary(p, l.ctx, rest, verb_kind_m(p, y.pc)->0, y.pc) + 1),
            (f - 1) as nat,
        ),
{
    // No local item is stepped here (as `lemma_resume_rec`).
    hide(super::btsim::item_ok);
    hide(super::btsim::unit_ok);
    // The answer is `back_t` of the cut as a whole (#2454: headroom).
    hide(super::btnative::back_t);
    let k = y.pc;
    let q = l.res[l.site[k]];
    let vk = verb_kind_m(p, k)->0;
    let s = vscope_m(p, l.ctx, k);
    // BT-recurse-then (#2423): beside recursion the boundary's frame's
    // word 2 holds the link below it (`btlink::lk_fr`), which the resume
    // reloads (`lk_rl`) before it puts the frame back on top.
    assert(inst_ok(p, l, k));
    // BT-sr: `verb_ok` alone, not `inst_ok`'s every arm (as
    // `lemma_resume_rec`).
    lemma_verb_ok(p, l, k);
    assert(l.dw[k] == s);
    let ss = l.site[s];
    let rr = 2 * super::btsim::rk(l);
    let rl = super::btsim::lk_rl(l);
    // The template's pieces, on a prover of its own (#2462: headroom).
    lemma_resume_bound_parts(is, p, l, k, q);
    assert(super::btsim::bt_code_u(is, p, l));
    assert(place(q + 13 + rr));
    let fw = fw_l(l);
    lemma_fw(l, rest.len() as int);
    let (j2, d2, jb) = lemma_bscan(is, d1, mem, p, l, rest, q + 2, ss, rest.len() as int);
    lemma_then(is, d, d1, d2, mem, j1, j2);
    if d2.m.pc == bail_pc() {
        return Way { j: j1 + j2, e: d2, nx: Nx::Bail };
    }
    // The scope's instruction: a lookaround run as a group, or (for
    // `(*THEN)`) a `ThenBranch`, each with its own site.
    lemma_scope_kind(p, l, k);
    lemma_found_bound(d.fr, p, l, rest, k, s, jb);
    let b = jb;
    lemma_fw(l, b);
    // The boundary's frame: a lookaround's mark or a `ThenBranch`'s
    // frame, so one that holds the link (`btlink::lk_fr`).
    assert(frame_enc(d.fr, b * fw, p, l, rest[b]));
    lemma_site_bound(d.fr, b * fw, p, l, rest[b], s);
    assert(crate::vm::spec::then_at(rest[b], s));
    assert(super::btlink::lk_fr(rest[b]));
    // The link back from it (BT-recurse-then): the stack below it, with
    // it kept.
    let low = rest.subrange(0, b);
    lemma_stack_prefix(d.fr, p, l, rest, b);
    super::btscs::lemma_rs_inv_prefix(l, rest, v.whole.len() as int, b);
    assert(low.len() * fw == b * fw);
    assert(super::btnative::rel_nl(d2, mem, p, l, v, low));
    assert(at_code(is, q + 9, rl));
    assert(d2.m.pc == q + 9);
    let (jr, d2b) = super::btlink::lemma_lk_rl(is, d2, mem, p, l, v, rest, b, d.blk[super::btsim::blink(l)]);
    lemma_then(is, d, d2, d2b, mem, j1 + j2, jr);
    let j2b = (j2 + jr) as nat;
    let cut = rest.subrange(0, b + 1);
    assert(cut.drop_last() =~= low);
    assert(cut.last() == rest[b]);
    if l.rec {
        super::btlink::lemma_link_keep_top(
            d.blk[super::btsim::blink(l)],
            d2b.blk[super::btsim::blink(l)],
            d.fr,
            mem.frames,
            p,
            l,
            rest,
            b,
        );
    }
    // The boundary's frame back on top, on a prover of its own (#2454:
    // headroom).
    assert(d2b.m.x[6] == mem.frames + 8 * (b * fw));
    assert(w32(d2b.m.x[8]) <= f - 1);
    assert(d2b.m.x[7] == d.m.x[7]);
    assert(rest.push(ChoiceC::Verb(y)).subrange(0, b + 1) =~= cut);
    lemma_repush_back(is, mem, p, l, v, d, d2b, j1 + j2b, rest, b, f, q + 9 + rr)
}

/// [`lemma_resume_bound`]'s tail: the frame `b` of `rest` back on top
/// ([`repush_insns`] at `pc`), then the branch to the backtrack routine,
/// which stands for the stack cut above that frame.
#[verifier::spinoff_prover]
proof fn lemma_repush_back(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    d: Bm,
    d2b: Bm,
    jd: nat,
    rest: Seq<ChoiceC>,
    b: int,
    f: nat,
    pc: int,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        rel_core(d, mem, p, l, v, rest),
        0 <= b < rest.len(),
        exec_b(is, d, mem, jd) == Some(d2b),
        jd >= 1,
        0 <= pc,
        d2b.m.pc == pc,
        at_code(is, pc, repush_insns(pc, l)),
        at_code(is, pc + 4, seq![super::btsim::b_to(pc + 4, l.back)]),
        place(pc + 4),
        rel_core(d2b, mem, p, l, v, rest.subrange(0, b)),
        d2b.fr == d.fr,
        d2b.m.x[6] == mem.frames + 8 * (b * fw_l(l)),
        d2b.m.x[7] == d.m.x[7],
        l.rec ==> super::btlink::link_ok(d2b.blk[super::btsim::blink(l)], d.fr, mem.frames, p, l, rest.subrange(0, b + 1)),
        f >= 1,
        w32(d2b.m.x[8]) <= f - 1,
    ensures
        way_ok(is, mem, p, l, v, d, w, back_t(p, l, v, mem, rest.subrange(0, b + 1), (f - 1) as nat)),
        w.nx == Nx::Back(rest.subrange(0, b + 1), (f - 1) as nat),
{
    hide(super::btsim::item_ok);
    hide(super::btsim::unit_ok);
    let fw = fw_l(l);
    let cut = rest.subrange(0, b + 1);
    let rp = repush_insns(pc, l);
    let tl = seq![super::btsim::b_to(pc + 4, l.back)];
    lemma_fw(l, b);
    lemma_fw(l, rest.len() as int);
    let x6 = d2b.m.x[6];
    lemma_at(is, pc, rp, 0);
    lemma_s_addimm(is, d2b, mem, 16, 6, fsb_l(l) as u32);
    let d3 = exec_b(is, d2b, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod((x6 + fsb_l(l)) as nat, m64() as nat);
    assert(d3.m.x[16] == mem.frames + 8 * ((b + 1) * fw));
    lemma_at(is, pc, rp, 1);
    lemma_s_cmpreg(is, d3, mem, 16, 7);
    let d4 = exec_b(is, d3, mem, 1)->0;
    lemma_at(is, pc, rp, 2);
    lemma_s_bc(is, d4, mem, Cond::Hi, bail_pc());
    let d5 = exec_b(is, d4, mem, 1)->0;
    assert(d5.m.pc == pc + 3);
    lemma_at(is, pc, rp, 3);
    lemma_s_mov616(is, d5, mem);
    let d6 = exec_b(is, d5, mem, 1)->0;
    lemma_at(is, pc + 4, tl, 0);
    lemma_s_b(is, d6, mem, l.back);
    let e = exec_b(is, d6, mem, 1)->0;
    lemma_then(is, d, d2b, d3, mem, jd, 1);
    lemma_then(is, d, d3, d4, mem, jd + 1, 1);
    lemma_then(is, d, d4, d5, mem, jd + 2, 1);
    lemma_then(is, d, d5, d6, mem, jd + 3, 1);
    lemma_then(is, d, d6, e, mem, jd + 4, 1);
    lemma_stack_prefix(d.fr, p, l, rest, b + 1);
    assert(cut.len() * fw == (b + 1) * fw);
    super::btscs::lemma_rs_inv_prefix(l, rest, v.whole.len() as int, b + 1);
    assert(rel_core(e, mem, p, l, v, cut));
    assert(at_back(e, mem, p, l, v, cut, (f - 1) as nat));
    Way { j: jd + 5, e, nx: Nx::Back(cut, (f - 1) as nat) }
}

/// The scope of a cutting verb at `k` is a lookaround run as a group or
/// an assertion condition (BT-look-cond-v; for `(*THEN)` also a
/// `ThenBranch`), with its site.
proof fn lemma_scope_kind(p: Program<u8>, l: BtLay, k: int)
    requires
        crate::vm::spec::ctx_ok(p, l.ctx),
        0 <= k < p.insts@.len(),
        verb_kind_m(p, k) is Some,
        vscope_m(p, l.ctx, k) >= 0,
    ensures
        ({
            let s = vscope_m(p, l.ctx, k);
            &&& 0 <= s < p.insts@.len()
            &&& crate::vm::spec::look_gc_at(p, s) || verb_kind(p, s) == Some(VerbKind::Branch)
            &&& verb_kind_m(p, k) != Some(VerbKind::Then) ==> look_gc_at(p, s)
        }),
{
    let s = vscope_m(p, l.ctx, k);
    if verb_kind_m(p, k) == Some(VerbKind::Then) {
        assert(crate::vm::spec::ctx_at(p, l.ctx, k));
        lemma_then_scope_kind(p, l.ctx, l.ctx[k]);
    } else {
        crate::vm::spec::lemma_scope_from(p, k, false, k - 1);
        reveal(crate::vm::spec::look_stops_c);
    }
}

/// `spec::then_scope` finds a context that is not an atomic group: a
/// lookaround run as a group or a `ThenBranch`, given the openers of a
/// context map.
proof fn lemma_then_scope_kind(p: Program<u8>, ctx: Seq<int>, o: int)
    requires
        crate::vm::spec::ctx_ok(p, ctx),
        -1 <= o < p.insts@.len(),
        o >= 0 ==> crate::vm::spec::ctx_opener(p, o),
    ensures
        ({
            let s = crate::vm::spec::then_scope(p, ctx, o);
            s >= 0 ==> 0 <= s < p.insts@.len() && (crate::vm::spec::look_gc_at(p, s) || verb_kind(p, s) == Some(
                VerbKind::Branch,
            ))
        }),
    decreases o + 1,
{
    if o >= 0 && p.insts@[o] is AtomicStart {
        assert(crate::vm::spec::ctx_at(p, ctx, o));
        let c = ctx[o];
        if -1 <= c < o {
            lemma_then_scope_kind(p, ctx, c);
        }
    }
}

/// [`lemma_verb_resume`] of a cutting verb with no boundary, past its
/// charge: its outcome into the block, and the no-match exit.
#[verifier::spinoff_prover]
proof fn lemma_resume_end(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    d: Bm,
    d1: Bm,
    j1: nat,
    rest: Seq<ChoiceC>,
    y: Config,
    f: nat,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        rel_core(d, mem, p, l, v, rest),
        0 <= y.pc < p.insts@.len(),
        0 <= l.site[y.pc] < nsites(l),
        at_code(is, l.res[l.site[y.pc]], resume_insns(p, l, y.pc)),
        verb_kind_m(p, y.pc) is Some,
        !(verb_kind_m(p, y.pc) == Some(VerbKind::Branch) || verb_kind_m(p, y.pc) == Some(VerbKind::GroupEnd)
            || verb_kind_m(p, y.pc) == Some(VerbKind::Mark)),
        vscope_m(p, l.ctx, y.pc) < 0,
        crate::vm::spec::no_recurse(p),
        exec_b(is, d, mem, j1) == Some(d1),
        j1 >= 1,
        d1.m.pc == l.res[l.site[y.pc]] + 2,
        regs_ok(d1.m),
        d1.blk == d.blk && d1.fr == d.fr,
        super::btrun::kept_but(d1.m, d.m, 8, 8),
        w32(d1.m.x[8]) <= w32(d.m.x[8]),
        d.m.x[2] == y.pos,
    ensures
        way_ok(is, mem, p, l, v, d, w, end_t(mem, y, verb_end(verb_kind_m(p, y.pc)->0, y))),
        static_boundary(p, l.ctx, rest, verb_kind_m(p, y.pc)->0, y.pc) < 0,
        // BT-scs (#2122): x1 kept up to the landing.
        super::btscs::x1_kept(is, d, mem, j1) && d1.m.x[1] == d.m.x[1] ==> super::btscs::x1_kept(is, d, mem, w.j),
{
    let k = y.pc;
    let q = l.res[l.site[k]];
    let vk = verb_kind_m(p, k)->0;
    reveal(resume_insns);
    reveal(inst_ok);
    assert(inst_ok(p, l, k));
    assert(verb_ok(p, l, k));
    let dw = l.dw[k];
    let r = resume_insns(p, l, k);
    assert(r == verb_res_insns(p, l, k, q));
    let skip = vk is Skip;
    let tl = vend_insns(q + 2, skip, dw);
    assert(r == chg_insns(q, 1) + tl);
    lemma_at_code_split(is, q, chg_insns(q, 1), tl);
    lemma_vend_run(is, mem, p, l, v, d, d1, j1, y, q + 2)
}

/// A cutting verb's end at `at` ([`vend_insns`]) from `e`, `je` steps
/// past `d`: its outcome into the block (`(*SKIP)`'s position first), and
/// the no-match exit.
#[verifier::spinoff_prover]
proof fn lemma_vend_run(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    d: Bm,
    e0: Bm,
    je: nat,
    y: Config,
    at: int,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        0 <= y.pc < p.insts@.len(),
        verb_kind_m(p, y.pc) is Some,
        !(verb_kind_m(p, y.pc) == Some(VerbKind::Branch) || verb_kind_m(p, y.pc) == Some(VerbKind::GroupEnd)
            || verb_kind_m(p, y.pc) == Some(VerbKind::Mark)),
        vscope_m(p, l.ctx, y.pc) < 0,
        data_in(d.blk, l),
        // BT-mark part 3: `B_LAST` holds the last mark.
        l.mark ==> super::btnative::blast_ok(d.blk, l, mem.last),
        at_code(is, at, vend_insns(at, verb_kind_m(p, y.pc)->0 is Skip, l.dw[y.pc])),
        exec_b(is, d, mem, je) == Some(e0),
        je >= 1,
        e0.m.pc == at,
        regs_ok(e0.m),
        e0.blk == d.blk,
        e0.m.x[2] == y.pos,
    ensures
        way_ok(is, mem, p, l, v, d, w, end_t(mem, y, verb_end(verb_kind_m(p, y.pc)->0, y))),
        // BT-scs (#2122): x1 kept up to the landing.
        super::btscs::x1_kept(is, d, mem, je) && e0.m.x[1] == d.m.x[1] ==> super::btscs::x1_kept(is, d, mem, w.j),
{
    let k = y.pc;
    let vk = verb_kind_m(p, k)->0;
    reveal(inst_ok);
    assert(super::btsim::bt_code_u(is, p, l));
    assert(inst_ok(p, l, k));
    assert(p.insts@[k] is Verb);
    assert(verb_ok(p, l, k));
    let dw = l.dw[k];
    assert(data_at(l, dw, vcode(Some(vk))));
    let skip = vk is Skip;
    let tl = vend_insns(at, skip, dw);
    assert(super::btsim::d0(l) <= dw < super::btsim::d0(l) + l.data.len());
    assert(d.blk[dw] == vcode(Some(vk))) by {
        assert(d.blk[super::btsim::d0(l) + (dw - super::btsim::d0(l))] == l.data[dw - super::btsim::d0(l)]);
    }
    lemma_vk_code(Some(vk));
    // `(*SKIP)`: its frame's position into `B_END`.
    let (j2, d2) = if skip {
        lemma_at(is, at, tl, 0);
        lemma_s_str(is, e0, mem, 2, B_END);
        (1nat, exec_b(is, e0, mem, 1)->0)
    } else {
        assert(exec_b(is, e0, mem, 0) == Some(e0));
        (0nat, e0)
    };
    let o = if skip {
        1int
    } else {
        0int
    };
    assert(d2.m.pc == at + o);
    assert(d2.blk[dw] == vcode(Some(vk))) by {
        assert(dw != B_END);
    }
    lemma_at(is, at, tl, o);
    lemma_s_ldr(is, d2, mem, 11, dw as u32);
    let d3 = exec_b(is, d2, mem, 1)->0;
    lemma_at(is, at, tl, o + 1);
    lemma_s_str(is, d3, mem, 11, B_AT);
    let d4 = exec_b(is, d3, mem, 1)->0;
    lemma_at(is, at, tl, o + 2);
    lemma_s_b(is, d4, mem, nomatch_pc());
    let e = exec_b(is, d4, mem, 1)->0;
    lemma_then(is, d, e0, d2, mem, je, j2);
    lemma_then(is, d, d2, d3, mem, je + j2, 1);
    lemma_then(is, d, d3, d4, mem, je + j2 + 1, 1);
    lemma_then(is, d, d4, e, mem, je + j2 + 2, 1);
    if super::btscs::x1_kept(is, d, mem, je) && e0.m.x[1] == d.m.x[1] {
        // BT-scs (#2122): the stores, the load into x11 and the branch
        // keep x1.
        super::btscs::lemma_x1_more(is, d, mem, je, e0);
        if skip {
            super::btscs::lemma_x1_more(is, d, mem, je + 1, d2);
        }
        super::btscs::lemma_x1_more(is, d, mem, je + j2 + 1, d3);
        super::btscs::lemma_x1_more(is, d, mem, je + j2 + 2, d4);
    }
    assert(e.blk[B_AT as int] == vcode(Some(vk)));
    if skip {
        assert(e.blk[B_END as int] == y.pos);
    }
    assert(vanswer(e.blk) == Some(verb_end(vk, y)));
    if l.mark {
        // BT-mark part 3: the end's marks, none and `B_LAST`'s, which the
        // end leaves.
        reveal(super::btnative::blast_ok);
        reveal(super::btnative::verb_marks);
        assert(e.blk[super::btsim::blast(l)] == d.blk[super::btsim::blast(l)]);
        super::btnative::lemma_dec_mark(mem.last);
        assert(super::btnative::verb_marks(e, l, end_t(mem, y, verb_end(vk, y))));
    }
    Way { j: je + j2 + 3, e, nx: Nx::Verb }
}

/// The level and the count for a verb's scan at `q`
/// ([`vlv_insns`](super::btsim::vlv_insns), BT-recurse-v): x15 0, x14
/// minus one, nothing else.
pub(crate) proof fn lemma_vlv(is: Seq<Insn>, c: Bm, mem: BMem, q: int) -> (r: (nat, Bm))
    requires
        at_code(is, q, super::btsim::vlv_insns()),
        c.m.pc == q,
        regs_ok(c.m),
        B_ZERO < c.blk.len(),
        c.blk[B_ZERO as int] == 0,
    ensures
        r.0 == 3,
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.blk == c.blk && r.1.fr == c.fr && r.1.v == c.v,
        regs_ok(r.1.m),
        r.1.m.pc == q + 3,
        r.1.m.x[15] == 0,
        r.1.m.x[14] == m64() - 1,
        forall|x: int| 0 <= x < 32 && x != 14 && x != 15 ==> #[trigger] r.1.m.x[x] == c.m.x[x],
{
    let ts = super::btsim::vlv_insns();
    lemma_at(is, q, ts, 0);
    lemma_s_ldr(is, c, mem, 15, B_ZERO);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_at(is, q, ts, 1);
    lemma_s_ldr(is, c1, mem, 14, B_ZERO);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_at(is, q, ts, 2);
    lemma_s_sub14(is, c2, mem);
    let c3 = exec_b(is, c2, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod((m64() - 1) as nat, m64() as nat);
    vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(-1, m64());
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_then(is, c, c2, c3, mem, 2, 1);
    (3, c3)
}

/// `sub x14, x14, #1`.
proof fn lemma_s_sub14(is: Seq<Insn>, c: Bm, mem: BMem)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == (Insn::SubImm { d: 14, n: 14, imm: 1 }),
    ensures
        exec_b(is, c, mem, 1) == Some(
            Bm { m: Mach { x: c.m.x.update(14, (c.m.x[14] - 1) % m64()), pc: c.m.pc + 1, ..c.m }, ..c },
        ),
{
    super::btrun::lemma_s(is, c, mem, Insn::SubImm { d: 14, n: 14, imm: 1 });
    reveal(super::check::step_bt);
}

/// What a verb's [`inst_ok`] says (`verb_ok`), on its own: revealed in
/// [`lemma_resume_rec`], `inst_ok`'s every arm, BT-reflist's quantified
/// one among them, took that lemma to 98% of its rlimit.
proof fn lemma_verb_ok(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        inst_ok(p, l, k),
        verb_kind_m(p, k) is Some,
    ensures
        verb_ok(p, l, k),
{
    reveal(inst_ok);
}

/// The pieces of [`lemma_resume_bound`]'s resume words at `q`, each at
/// its place: on a prover of its own, so that `resume_insns`' every arm
/// stays out of that lemma (#2462: headroom; as
/// [`lemma_resume_rec_parts`]).
#[verifier::spinoff_prover]
proof fn lemma_resume_bound_parts(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        0 <= l.site[k] < nsites(l),
        q == l.res[l.site[k]],
        at_code(is, q, resume_insns(p, l, k)),
        verb_kind_m(p, k) is Some,
        !(verb_kind_m(p, k) == Some(VerbKind::Branch) || verb_kind_m(p, k) == Some(VerbKind::GroupEnd)
            || verb_kind_m(p, k) == Some(VerbKind::Mark)),
        vscope_m(p, l.ctx, k) >= 0,
        l.dw[k] == vscope_m(p, l.ctx, k),
    ensures
        at_code(is, q + 2, bscan_insns(q + 2, l, l.site[l.dw[k]])),
        at_code(is, q + 9, super::btsim::lk_rl(l)),
        super::btsim::lk_rl(l).len() == 2 * super::btsim::rk(l),
        at_code(is, q + 9 + 2 * super::btsim::rk(l), repush_insns(q + 9 + 2 * super::btsim::rk(l), l)),
        at_code(
            is,
            q + 13 + 2 * super::btsim::rk(l),
            seq![super::btsim::b_to(q + 13 + 2 * super::btsim::rk(l), l.back)],
        ),
        0 <= q + 13 + 2 * super::btsim::rk(l) < is.len(),
{
    reveal(resume_insns);
    let r = resume_insns(p, l, k);
    assert(r == verb_res_insns(p, l, k, q));
    let rr = 2 * super::btsim::rk(l);
    let sc = bscan_insns(q + 2, l, l.site[l.dw[k]]);
    let rl = super::btsim::lk_rl(l);
    let rp = repush_insns(q + 9 + rr, l);
    let tl = seq![super::btsim::b_to(q + 13 + rr, l.back)];
    assert(rl.len() == rr);
    assert(r == chg_insns(q, 1) + sc + rl + rp + tl);
    lemma_at_code_split(is, q, chg_insns(q, 1) + sc + rl + rp, tl);
    lemma_at_code_split(is, q, chg_insns(q, 1) + sc + rl, rp);
    lemma_at_code_split(is, q, chg_insns(q, 1) + sc, rl);
    lemma_at_code_split(is, q, chg_insns(q, 1), sc);
    assert(0 <= q + 13 + rr < is.len()) by {
        assert(0 <= q + r.len() <= is.len());
    }
}

/// The pieces of [`lemma_resume_rec`]'s resume words at `q`, each at its
/// place: on a prover of its own, so that `resume_insns`' every arm and
/// the concatenation's index lemmas stay out of that lemma (its share
/// moved with each new `Inst` arm, BT-refu-wide).
#[verifier::spinoff_prover]
proof fn lemma_resume_rec_parts(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        0 <= l.site[k] < nsites(l),
        q == l.res[l.site[k]],
        at_code(is, q, resume_insns(p, l, k)),
        verb_kind_m(p, k) is Some,
        !(verb_kind_m(p, k) == Some(VerbKind::Branch) || verb_kind_m(p, k) == Some(VerbKind::GroupEnd)
            || verb_kind_m(p, k) == Some(VerbKind::Mark)),
        vscope_m(p, l.ctx, k) < 0,
        !crate::vm::spec::no_recurse(p),
    ensures
        at_code(is, q + 2, super::btsim::vlv_insns()),
        at_code(is, q + 5, super::btrecurse::scan_round(q + 5, l, q + 27)),
        at_code(is, q + 22, repush_insns(q + 22, l)),
        at_code(is, q + 26, seq![super::btsim::b_to(q + 26, l.back)]),
        at_code(is, q + 27, vend_insns(q + 27, verb_kind_m(p, k)->0 is Skip, l.dw[k])),
        q + 27 < is.len(),
{
    let skip = verb_kind_m(p, k)->0 is Skip;
    reveal(resume_insns);
    let dw = l.dw[k];
    let r = resume_insns(p, l, k);
    assert(r == verb_res_insns(p, l, k, q));
    let a = super::btsim::vlv_insns();
    let sr = super::btrecurse::scan_round(q + 5, l, q + 27);
    let rp = repush_insns(q + 22, l);
    let bb = seq![super::btsim::b_to(q + 26, l.back)];
    let ve = vend_insns(q + 27, skip, dw);
    assert(r == chg_insns(q, 1) + a + sr + rp + bb + ve);
    lemma_at_code_split(is, q, chg_insns(q, 1) + a + sr + rp + bb, ve);
    lemma_at_code_split(is, q, chg_insns(q, 1) + a + sr + rp, bb);
    lemma_at_code_split(is, q, chg_insns(q, 1) + a + sr, rp);
    lemma_at_code_split(is, q, chg_insns(q, 1) + a, sr);
    lemma_at_code_split(is, q, chg_insns(q, 1), a);
    assert(q + 27 < is.len()) by {
        assert(0 <= q + r.len() <= is.len());
    }
}

/// [`lemma_verb_resume`] of a cutting verb with no scope in a program
/// with recursion (BT-recurse-v), past its charge (`d1`, after `j1` steps
/// from `d`): the scan for the open call's mark (`btrecurse::scan_round`
/// from level 0, `spec::rec_open`, which is `spec::static_boundary`
/// here); at it, that frame back on top and on backtracking onto it; with
/// none, the verb's outcome and the no-match exit.
#[verifier::spinoff_prover]
proof fn lemma_resume_rec(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    d: Bm,
    d1: Bm,
    j1: nat,
    rest: Seq<ChoiceC>,
    y: Config,
    f: nat,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        rel_core(d, mem, p, l, v, rest),
        0 <= y.pc < p.insts@.len(),
        0 <= l.site[y.pc] < nsites(l),
        at_code(is, l.res[l.site[y.pc]], resume_insns(p, l, y.pc)),
        verb_kind_m(p, y.pc) is Some,
        !(verb_kind_m(p, y.pc) == Some(VerbKind::Branch) || verb_kind_m(p, y.pc) == Some(VerbKind::GroupEnd)
            || verb_kind_m(p, y.pc) == Some(VerbKind::Mark)),
        vscope_m(p, l.ctx, y.pc) < 0,
        !crate::vm::spec::no_recurse(p),
        exec_b(is, d, mem, j1) == Some(d1),
        j1 >= 1,
        d1.m.pc == l.res[l.site[y.pc]] + 2,
        regs_ok(d1.m),
        d1.blk == d.blk && d1.fr == d.fr,
        super::btrun::kept_but(d1.m, d.m, 8, 8),
        w32(d1.m.x[8]) <= w32(d.m.x[8]),
        d.m.x[2] == y.pos,
        f >= 1,
        w32(d1.m.x[8]) <= f - 1,
    ensures
        way_ok(
            is,
            mem,
            p,
            l,
            v,
            d,
            w,
            if static_boundary(p, l.ctx, rest, verb_kind_m(p, y.pc)->0, y.pc) < 0 {
                end_t(mem, y, verb_end(verb_kind_m(p, y.pc)->0, y))
            } else {
                back_t(
                    p,
                    l,
                    v,
                    mem,
                    rest.push(ChoiceC::Verb(y)).subrange(0, static_boundary(p, l.ctx, rest, verb_kind_m(p, y.pc)->0, y.pc) + 1),
                    (f - 1) as nat,
                )
            },
        ),
        // Where it lands at the open call's mark (BT-verbs-ur, #2171: the
        // read set's verb arm beside recursion).
        static_boundary(p, l.ctx, rest, verb_kind_m(p, y.pc)->0, y.pc) >= 0 ==> w.nx is Bail || w.nx == Nx::Back(
            rest.subrange(0, static_boundary(p, l.ctx, rest, verb_kind_m(p, y.pc)->0, y.pc) + 1),
            (f - 1) as nat,
        ),
{
    // No local item is stepped here: keep the items' kinds out of this
    // prover (BT-prop, #1792, added one).
    hide(super::btsim::item_ok);
    hide(super::btsim::unit_ok);
    // BT-napl: a verb's resume reads none of `btnapl`'s templates.
    hide(super::btnapl::napl_at);
    hide(super::btnapl::closed_fr);
    let k = y.pc;
    let q = l.res[l.site[k]];
    let vk = verb_kind_m(p, k)->0;
    assert(inst_ok(p, l, k));
    lemma_verb_ok(p, l, k);
    // The words' pieces, on a prover of their own.
    lemma_resume_rec_parts(is, p, l, k, q);
    let rp = repush_insns(q + 22, l);
    let bb = seq![super::btsim::b_to(q + 26, l.back)];
    assert(super::btsim::bt_code_u(is, p, l));
    assert(super::btsim::marks_ok(p, l));
    let fw = fw_l(l);
    let n = rest.len() as int;
    lemma_fw(l, n);
    assert(place(q + 5) && place(q + 22) && place(q + 27)) by {
        assert(q + 27 < is.len());
    }
    // The static boundary is the open call's mark: the verb has no scope
    // (`vscope`, `spec::then_scope` for a `(*THEN)`, BT-recurse-v's second
    // slice) and is one `spec::rv_verb` admits (`btrecurse::recs_ok`).
    // BT-recurse-then (#2423): or, in a program of `spec_rt::rt_ok`, one
    // `spec_rt::rt_verb` admits with no scope, so one `rv_verb` admits.
    super::btrecurse::lemma_rec_split(p, l);
    if super::btrecurse::rec_alone(p) {
        super::btrecurse::lemma_rec_rv(p, l);
    }
    // BT-mark-rec (#2328): a cutting verb beside recursion sets no mark
    // (`btrecurse::rec_cut`), though a `(*MARK:NAME)` may sit beside it.
    super::btrecurse::lemma_rec_named(p, l, k);
    super::btscope::lemma_vscope_m(p, l.ctx, k);
    if !super::btrecurse::rec_alone(p) {
        assert(crate::vm::spec_rt::rt_at(p, l.ctx, k));
    }
    assert(crate::vm::spec::rv_verb(p, k));
    assert(static_boundary(p, l.ctx, rest, vk, k) == rec_open(p, rest, 0));
    // The level 0 and the count.
    assert(B_ZERO < d1.blk.len() && d1.blk[B_ZERO as int] == 0);
    let (j2, d2) = lemma_vlv(is, d1, mem, q + 2);
    lemma_then(is, d, d1, d2, mem, j1, j2);
    assert(d2.m.x[6] == mem.frames + 8 * (n * fw));
    assert(mem.frames + 8 * (n * fw) < m64());
    assert(d2.m.x[14] == m64() - 1 - (n - n));
    let (j3, d3, jj) = super::btrecrun::lemma_rscan(is, d2, mem, p, l, rest, q + 5, q + 27, n, 0);
    lemma_then(is, d, d2, d3, mem, j1 + j2, j3);
    assert(rest.subrange(0, n) =~= rest);
    if d3.m.pc == q + 27 {
        // No open call: the verb's outcome.
        assert(rec_open(p, rest, 0) == -1);
        assert(d3.m.x[2] == y.pos);
        return lemma_vend_run(is, mem, p, l, v, d, d3, j1 + j2 + j3, y, q + 27);
    }
    // The open call's mark `jj`, back on top.
    assert(rec_open(p, rest, 0) == jj);
    let b = jj;
    let x6 = d3.m.x[6];
    assert(x6 == mem.frames + 8 * (b * fw));
    lemma_fw(l, b);
    lemma_at(is, q + 22, rp, 0);
    lemma_s_addimm(is, d3, mem, 16, 6, fsb_l(l) as u32);
    let d4 = exec_b(is, d3, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod((x6 + fsb_l(l)) as nat, m64() as nat);
    assert(d4.m.x[16] == mem.frames + 8 * ((b + 1) * fw));
    lemma_at(is, q + 22, rp, 1);
    lemma_s_cmpreg(is, d4, mem, 16, 7);
    let d5 = exec_b(is, d4, mem, 1)->0;
    lemma_at(is, q + 22, rp, 2);
    lemma_s_bc(is, d5, mem, Cond::Hi, bail_pc());
    let d6 = exec_b(is, d5, mem, 1)->0;
    assert(d6.m.pc == q + 25);
    lemma_at(is, q + 22, rp, 3);
    lemma_s_mov616(is, d6, mem);
    let d7 = exec_b(is, d6, mem, 1)->0;
    lemma_at(is, q + 26, bb, 0);
    lemma_s_b(is, d7, mem, l.back);
    let e = exec_b(is, d7, mem, 1)->0;
    let jt = j1 + j2 + j3;
    lemma_then(is, d, d3, d4, mem, jt, 1);
    lemma_then(is, d, d4, d5, mem, jt + 1, 1);
    lemma_then(is, d, d5, d6, mem, jt + 2, 1);
    lemma_then(is, d, d6, d7, mem, jt + 3, 1);
    lemma_then(is, d, d7, e, mem, jt + 4, 1);
    let cut = rest.subrange(0, b + 1);
    // BT-link S2: the cut keeps the open call, so its link.
    if l.rec {
        super::btlink::lemma_link_open(d.blk[super::btsim::blink(l)], d.fr, mem.frames, p, l, rest);
    }
    lemma_stack_prefix(d.fr, p, l, rest, b + 1);
    assert(cut.len() * fw == (b + 1) * fw);
    assert(rest.push(ChoiceC::Verb(y)).subrange(0, b + 1) =~= cut);
    super::btscs::lemma_rs_inv_prefix(l, rest, v.whole.len() as int, b + 1);
    assert(rel_core(e, mem, p, l, v, cut));
    assert(at_back(e, mem, p, l, v, cut, (f - 1) as nat));
    Way { j: jt + 5, e, nx: Nx::Back(cut, (f - 1) as nat) }
}

} // verus!
