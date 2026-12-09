//! napl-g (#2137, verus/theorems/JIT-LOOK-naplg.md): a positive group
//! lookaround's `LookEnd` (`spec::look_g_at`, not negated) in a layout
//! with BT-napl's flag (`BtLay::napl`), beside non-atomic lookarounds.
//!
//! BT-group's `LookEnd` template (`btsim::group_insns`) scans with
//! `btsim::scan_insns`, which knows no closed frame, so a flagged layout
//! sends every `LookEnd` to `btnapl`'s templates. This module's
//! [`gend_insns`] is BT-napl's scan (`btnapl::scan_n_insns`, which pops a
//! closed span whole, `spec_napl::top_open`'s search) and its site checks
//! (`btnapl::lmid_insns`: a frame below the lookarounds' marks' sites is
//! passed over, a lookaround's mark other than its own `LookStart`'s is
//! the bail exit), then at its own mark the cut and on at the mark's
//! position, as `spec_napl::napl_step`'s `look_g_at` branch says (and
//! `spec::group_step`, when no closed marker is above the mark):
//! `FrLdr x2, [x16, #1]`, `cmp x2, x1`, `b.hi bail`, `b next`. x6 is
//! already the mark's frame (the scan's last `mov x6, x16`), so the
//! stack is cut below it.
//!
//! Its length lemma, builder, certificate (JS1, JS2), the flags rule, JS7
//! (`btlowered::lowered`) and JS3' (`spec::vm_run_cs`'s step, through
//! `spec_csm::lemma_csm_group_step`) are here; `btnapl`'s dispatch
//! (`end_insns`, `end_len`, `end_f`, `end_ok_n` and their computed forms,
//! the cert, flags, lowered and step lemmas) calls into it with one line
//! each. x86-64's bytes come from the same instructions (`btemit::encode_x64`).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btcert::{at_f, gf, hd, lctx, lemma_br, lok};
#[cfg(verus_keep_ghost)]
use super::btcheck::{Facts, Shape};
#[cfg(verus_keep_ghost)]
use super::btnapl::{lmid_insns, scan_n_f, scan_n_insns};
#[cfg(verus_keep_ghost)]
use super::btnative::{frame_enc, fw_l, lemma_fw};
#[cfg(verus_keep_ghost)]
use super::btsim::{BMem, Bm, BtLay, b_to, bail_pc, bc, exec_b, nsites};
use super::btvalidate::{BtLayout, b_to_x, bc_x};
use super::check::Cond;
#[cfg(verus_keep_ghost)]
use super::check::Insn;
#[cfg(verus_keep_ghost)]
use super::emit::flags::lab;
use super::op::{Op, Ops};
#[cfg(verus_keep_ghost)]
use super::op::{aflag_at, aflags_in};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
use crate::vm::prog::{Inst, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{ChoiceC, Config, snap};

verus! {

// ---- Which `LookEnd`s ----

/// The `LookStart` at `j` is a positive group lookaround's
/// (`spec::look_g_at`, not negated): the `LookEnd`s of a flagged layout
/// whose template is [`gend_insns`] name one in their data word.
pub(crate) open spec fn gend_dw(p: Program<u8>, j: int) -> bool {
    crate::vm::spec::look_g_at(p, j) && !p.insts@[j]->look.negated
}

/// The `LookEnd` at `k` has [`gend_insns`] for its template in a flagged
/// layout (`btnapl::end_insns`): its data word names a [`gend_dw`]
/// lookaround.
pub(crate) open spec fn gend_at(p: Program<u8>, l: BtLay, k: int) -> bool {
    gend_dw(p, l.dw[k])
}

/// [`gend_dw`], computed.
pub(crate) fn gend_dw_x(p: &Program<u8>, j: usize) -> (r: bool)
    ensures
        r == gend_dw(*p, j as int),
{
    if !super::btenc::look_g_x(p, j) {
        return false;
    }
    match p.insts[j] {
        Inst::LookStart { look, .. } => !look.negated,
        _ => false,
    }
}

// ---- The template ----

/// The tail of [`gend_insns`] past the site checks, at `q + 22`: the
/// mark's position into x2 (past the subject's end: bail), then on at
/// `next`.
pub(crate) open spec fn gtail_insns(q: int, next: int) -> Seq<Insn> {
    seq![
        Insn::FrLdr { t: 2, k: 1 },
        Insn::CmpX2X1,
        bc(q + 24, Cond::Hi, bail_pc()),
        b_to(q + 25, next),
    ]
}

/// A positive group lookaround's `LookEnd`'s template at `q` past its
/// head's charge, in a flagged layout, `ms` its `LookStart`'s site: the
/// scan (`btnapl::scan_n_insns`), the site checks
/// (`btnapl::lmid_insns`), then the cut at the mark and on at its
/// position ([`gtail_insns`]).
#[verifier::opaque]
pub(crate) open spec fn gend_insns(q: int, l: BtLay, ms: int, next: int) -> Seq<Insn> {
    scan_n_insns(q, l) + lmid_insns(q, l, ms) + gtail_insns(q, next)
}

/// [`gend_insns`]' words.
pub(crate) open spec fn gend_len() -> int {
    26
}

pub(crate) proof fn lemma_gend_len(q: int, l: BtLay, ms: int, next: int)
    ensures
        gend_insns(q, l, ms, next).len() == gend_len(),
{
    reveal(gend_insns);
    super::btnapl::lemma_scan_n_len(q, l);
}

/// [`gend_insns`] is its parts in turn, at `q`, `q + 18` and `q + 22`.
pub(crate) proof fn lemma_gend_parts(is: Seq<Insn>, q: int, l: BtLay, ms: int, next: int)
    requires
        at_code(is, q, gend_insns(q, l, ms, next)),
    ensures
        at_code(is, q, scan_n_insns(q, l)),
        at_code(is, q + 18, lmid_insns(q, l, ms)),
        at_code(is, q + 22, gtail_insns(q, next)),
{
    reveal(gend_insns);
    super::btnapl::lemma_scan_n_len(q, l);
    let sc = scan_n_insns(q, l);
    let md = lmid_insns(q, l, ms);
    let tl = gtail_insns(q, next);
    lemma_at_code_split(is, q, sc + md, tl);
    lemma_at_code_split(is, q, sc, md);
}

/// Appends [`gend_insns`] at `q` to `out`.
pub(crate) fn gend_b(out: &mut Ops, q: usize, l: &BtLayout, ms: u32, next: usize)
    requires
        q < 0x0800_0010,
        next < 0x0800_0010,
        ms < 0x400,
        super::btnapl::bld_pre(l),
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + gend_insns(q as int, l.lay(), ms as int, next as int),
{
    let ghost start = old(out)@;
    super::btnapl::scan_n_b(out, q, l);
    out.push(Op::CmpWImm { n: 9, imm: l.l0 });
    out.push(bc_x(q + 19, Cond::Lo, q + 1));
    out.push(Op::CmpWImm { n: 9, imm: ms });
    out.push(bc_x(q + 21, Cond::Ne, 4));
    out.push(Op::LoadFrame { t: 2, k: 1 });
    out.push(Op::CmpPosLen);
    out.push(bc_x(q + 24, Cond::Hi, 4));
    out.push(b_to_x(q + 25, next));
    proof {
        reveal(gend_insns);
    }
    assert(out@ =~= start + gend_insns(q as int, l.lay(), ms as int, next as int));
}

// ---- JS1 and JS2: the certificate's facts ----

/// The facts of [`gend_insns`]: the scan's (`btnapl::scan_n_f`), then
/// the site checks' and the position's load, bound and branch, as
/// `btcert::gpos_f`'s.
pub(crate) open spec fn gend_f() -> Seq<Facts> {
    let g = Facts { le: false, ..gf() };
    scan_n_f() + seq![gf(), gf(), gf(), gf(), gf(), g, Facts { fc: true, fx2: true, ..g }, Facts { fc: true, fx2: true, ..gf() }]
}

/// [`gend_f`]'s length is the template's, from [`hd`].
pub(crate) proof fn lemma_gend_f_len()
    ensures
        gend_f().len() == gend_len(),
        gend_f()[0] == hd(),
{
}

/// [`gend_insns`] at `q` is certified from [`gend_f`].
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_gend_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, ms: int, next: int)
    requires
        lctx(is, fs, sh, l),
        8 <= q,
        q + gend_len() <= next < is.len(),
        fs[next] == hd(),
        1 <= l.c0 <= 0x400,
        0 <= l.l0 < 0x100,
        0 <= ms < 0x400,
        at_code(is, q, gend_insns(q, l, ms, next)),
        at_f(fs, q, gend_f()),
        super::btenc::B_ZERO < sh.bw,
    ensures
        forall|x: int| q <= x < q + gend_len() ==> #[trigger] lok(is, fs, sh, x),
{
    reveal(gend_insns);
    let sc = scan_n_insns(q, l);
    super::btnapl::lemma_scan_n_len(q, l);
    let g = Facts { le: false, ..gf() };
    let mid = lmid_insns(q, l, ms) + gtail_insns(q, next);
    let fm = seq![gf(), gf(), gf(), gf(), gf(), g, Facts { fc: true, fx2: true, ..g }, Facts { fc: true, fx2: true, ..gf() }];
    assert(gend_insns(q, l, ms, next) =~= sc + mid);
    assert(gend_f() == scan_n_f() + fm);
    lemma_at_code_split(is, q, sc, mid);
    super::btcert::lemma_at_f_split(fs, q, scan_n_f(), fm);
    assert(fs[q + 18] == gf()) by {
        assert(fs[q + 18 + 0] == fm[0]);
    }
    super::btnapl::lemma_scan_n_cert(is, fs, sh, l, q);
    assert(fs[q + 1] == hd()) by {
        assert(fs[q + 1] == scan_n_f()[1]);
    }
    lemma_br(q + 19, q + 1);
    lemma_br(q + 21, bail_pc());
    lemma_br(q + 24, bail_pc());
    lemma_br(q + 25, next);
    assert forall|j: int| 0 <= j < 8 implies fs[q + 18 + j] == #[trigger] fm[j] && is[q + 18 + j] == mid[j] by {
        super::btrun::lemma_at(is, q + 18, mid, j);
    }
    assert(lok(is, fs, sh, q + 18));
    assert(lok(is, fs, sh, q + 19));
    assert(lok(is, fs, sh, q + 20));
    assert(lok(is, fs, sh, q + 21));
    assert(lok(is, fs, sh, q + 22));
    assert(lok(is, fs, sh, q + 23));
    assert(lok(is, fs, sh, q + 24));
    assert(lok(is, fs, sh, q + 25));
    assert forall|x: int| q <= x < q + gend_len() implies #[trigger] lok(is, fs, sh, x) by {
        if q + 18 <= x < q + 26 {
            assert(x == q + 18 || x == q + 19 || x == q + 20 || x == q + 21 || x == q + 22 || x == q + 23 || x
                == q + 24 || x == q + 25);
        }
    }
}

// ---- JS7 ----

/// [`gend_insns`] is `btlowered::lowered`: its compares are with site
/// ids (the closed site, `l0` and its lookaround's site), no unit or
/// count of the pattern.
pub(crate) proof fn lemma_gend_lowered(l: BtLay, q: int, ms: int, next: int)
    requires
        0 <= l.l0 < 0x100,
        0 <= ms < nsites(l),
        1 <= l.c0 <= nsites(l),
        l.l0 < nsites(l),
        nsites(l) <= 1023,
    ensures
        super::btlowered::lowered(gend_insns(q, l, ms, next), super::btlowered::cx(l)),
{
    let c = super::btlowered::cx(l);
    reveal(gend_insns);
    reveal(scan_n_insns);
    let sc = scan_n_insns(q, l);
    let md = lmid_insns(q, l, ms);
    let tl = gtail_insns(q, next);
    assert(super::btlowered::lowered(sc, c));
    assert(super::btlowered::lowered(md, c));
    assert(super::btlowered::lowered(tl, c));
    super::btlowered::lemma_cat(sc, md, c);
    super::btlowered::lemma_cat(sc + md, tl, c);
}

// ---- The flags rule ----

/// [`gend_insns`] at `q` keeps the flags rule, `next` a [`lab`].
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_gend_flags(is: Seq<Insn>, l: BtLay, q: int, ms: int, next: int)
    requires
        super::btemit::flags::bx(is),
        at_code(is, q, gend_insns(q, l, ms, next)),
        lab(is, next),
        0 <= q,
    ensures
        aflags_in(is, q, q + gend_len()),
        lab(is, q),
{
    lemma_gend_parts(is, q, l, ms, next);
    let mid = lmid_insns(q, l, ms) + gtail_insns(q, next);
    reveal(gend_insns);
    super::btnapl::lemma_scan_n_len(q, l);
    lemma_at_code_split(is, q, scan_n_insns(q, l), mid);
    assert(gend_insns(q, l, ms, next) =~= scan_n_insns(q, l) + mid);
    super::emit::flags::lemma_at(is, q + 18, mid, q + 18);
    assert(lab(is, q + 18));
    super::btnapl::lemma_scan_n_flags(is, l, q);
    assert forall|x: int| q + 18 <= x < q + 26 implies #[trigger] aflag_at(is, x) by {
        super::emit::flags::lemma_at(is, q + 18, mid, x);
        lemma_br(x, q + 1);
        lemma_br(x, bail_pc());
        lemma_br(x, next);
    }
    super::emit::flags::lemma_in_cat(is, q, q + 18, q + 26);
}

// ---- JS3': the step ----

/// The state model at a [`gend_at`] `LookEnd` when the scan found the
/// mark at `t` (`spec_napl::top_open`) of its own `LookStart`'s site:
/// `spec_napl::napl_step` cuts the stack below the mark and goes on past
/// the `LookEnd` at the mark's position, and `spec::group_step` does the
/// same unless it is `Stuck` (a closed marker above the mark), when
/// `spec::cond_step` is `Stuck` too.
pub(crate) proof fn lemma_gend_napl_step(
    fr: Seq<int>,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    cfg: Config,
    st: Seq<ChoiceC>,
    t: int,
)
    requires
        super::btnapl::sframes(fr, p, l, st),
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is LookEnd,
        gend_at(p, l, cfg.pc),
        p.insts@[l.dw[cfg.pc]]->end as int == cfg.pc,
        0 <= l.site[l.dw[cfg.pc]] < nsites(l),
        crate::vm::spec::no_look_c(p),
        t == crate::vm::spec_napl::top_open(st, true),
        0 <= t < st.len(),
        fr[t * fw_l(l)] == l.site[l.dw[cfg.pc]],
        forall|s: int| 0 <= s < nsites(l) ==> #[trigger] l.site[l.sitek[s]] == s,
        forall|k: int| 0 <= k < p.insts@.len() ==> #[trigger] l.site[k] == -1 || (0 <= l.site[k] < nsites(l) && l.sitek[l.site[k]] == k),
    ensures
        st[t] is Mark,
        st[t]->Mark_0.pc == l.dw[cfg.pc],
        crate::vm::spec_napl::napl_step(p, v, cfg, st) == crate::vm::spec::GroupNext::Go(
            crate::vm::spec::moved(cfg, cfg.pc + 1, snap(st[t]).pos),
            st.subrange(0, t),
        ),
        !(crate::vm::spec::group_step(p, v, cfg, st) is Stuck) ==> crate::vm::spec::group_step(p, v, cfg, st)
            == crate::vm::spec::GroupNext::Go(crate::vm::spec::moved(cfg, cfg.pc + 1, snap(st[t]).pos), st.subrange(0, t)),
        crate::vm::spec::group_step(p, v, cfg, st) is Stuck ==> crate::vm::spec::cond_step(p, v, cfg, st) is Stuck,
{
    let fw = fw_l(l);
    let j = l.dw[cfg.pc];
    lemma_fw(l, st.len() as int);
    crate::vm::spec_napl::lemma_top_open(st, true);
    assert(frame_enc(fr, t * fw, p, l, st[t]));
    super::btnapl::lemma_site_n(fr, t * fw, p, l, st[t]);
    assert(!crate::vm::spec_napl::is_closed(st[t])) by {
        if crate::vm::spec_napl::is_closed(st[t]) {
            // `top_open`'s mark is never a closed marker.
        }
    }
    assert(0 <= j < p.insts@.len());
    assert(l.sitek[l.site[j]] == j);
    assert(fr[t * fw] >= l.l0) by {
        reveal(super::btsim::marks_ok);
    }
    assert(!super::btscs::rs_fr(l, st[t])) by {
        reveal(super::btscs::rs_fr);
    }
    let m = st[t]->Mark_0;
    assert(m.pc == j);
    if crate::vm::spec_napl::look_n_at(p, j) {
        crate::vm::spec_napl::lemma_look_n_apart(p, j);
    }
    assert(!crate::vm::spec_napl::look_n_at(p, m.pc));
    reveal(crate::vm::spec_napl::napl_step);
    // `spec::group_step`: its topmost mark is `top_open`'s unless a closed
    // marker (instruction -1, no lookaround's) is above it.
    crate::vm::spec::lemma_top_mark(st, true);
    let i = crate::vm::spec::top_mark(st, true);
    if 0 <= i < st.len() {
        if !crate::vm::spec_napl::is_closed(st[i]) {
            crate::vm::spec_napl::lemma_top_open_mark(st, true);
            assert(i == t);
        }
        if let ChoiceC::Mark(y, _) = st[i] {
            if 0 <= y.pc < p.insts@.len() {
                assert(!crate::vm::spec::look_c_at(p, y.pc));
            }
        }
    }
}
}

// ---- JS3': the template's run ----

verus! {

/// A [`gend_at`] `LookEnd` in a flagged layout ([`gend_insns`]): the scan
/// for `spec_napl::top_open`'s mark, its own `LookStart`'s; the stack cut
/// below it and on at its position (past the subject's end, or at any
/// other mark: the bail exit).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_gend_step(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    c: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
) -> (w: super::btnative::Way)
    requires
        !super::btvlb::own_v(p, l, cfg.pc),
        super::btsim::bt_code(is, p, l),
        super::btnative::at_body(c, mem, p, l, v, cfg, st, f),
        super::btnapl::own_n(p, l, cfg.pc),
        !super::btscs::own_s(p, l, cfg.pc),
        p.insts@[cfg.pc] is LookEnd,
        gend_at(p, l, cfg.pc),
    ensures
        super::btnative::way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        // #2108 item 2: nothing loaded from the subject, so that in a
        // scan_substring's program the way is the run over the window
        // too (`btscs::lemma_scs_head_gend`).
        super::btscs::ld_free(is, c, mem, w.j),
        // BT-scs-u part b: where it lands, `spec_napl::napl_step`'s step,
        // which `spec::group_step`'s is unless `Stuck`, when
        // `spec::cond_step`'s is `Stuck` too ([`lemma_gend_napl_step`]),
        // so that the reads there give those at the end
        // (`btutf_scs::lemma_gend_reads`).
        !(w.nx is Bail) ==> f >= 1 && crate::vm::spec_napl::napl_step(p, v, cfg, st) is Go,
        !(w.nx is Bail) ==> w.nx == super::btnative::Nx::Head(
            crate::vm::spec_napl::napl_step(p, v, cfg, st)->Go_0,
            crate::vm::spec_napl::napl_step(p, v, cfg, st)->Go_1,
            (f - 1) as nat,
        ),
        !(w.nx is Bail) && !(crate::vm::spec::group_step(p, v, cfg, st) is Stuck) ==> crate::vm::spec::group_step(p, v, cfg, st)
            == crate::vm::spec_napl::napl_step(p, v, cfg, st),
        !(w.nx is Bail) && crate::vm::spec::group_step(p, v, cfg, st) is Stuck ==> crate::vm::spec::cond_step(p, v, cfg, st) is Stuck,
{
    super::btsim::lemma_code_no_mark(is, p, l);
    let k = cfg.pc;
    let q = c.m.pc;
    let n = p.insts@.len() as int;
    super::btnative::lemma_body_code(is, p, l, k);
    super::btnative::lemma_charges(p, l, k);
    super::btnative::lemma_heads_ge(is, p, l, k);
    assert(super::btsim::inst_ok(p, l, k));
    reveal(super::btsim::inst_ok);
    assert(super::btnapl::end_ok(p, l, k));
    let next = l.heads[k + 1];
    let j0 = l.dw[k];
    let ms = l.site[j0];
    let t = super::btsim::body_insns(p, l, k, q);
    assert(t == gend_insns(q, l, ms, next));
    lemma_gend_len(q, l, ms, next);
    assert(is.len() <= 0x3_FFFF);
    assert(8 <= q && q + gend_len() <= is.len());
    let f1 = (f - 1) as nat;
    assert(f >= 1);
    // The program is a `napl_prog` one, or (#2108 item 2) a
    // scan_substring's (`spec_scs::scs_prog`): no assertion condition.
    if l.scs {
        reveal(super::btscs::scs_adm);
        crate::vm::spec_scs::lemma_scs_prog(p);
    } else {
        crate::vm::spec_napl::lemma_napl_prog(p);
    }
    assert(0 <= k < n);
    assert(!crate::vm::spec::look1_at(p, k)) by {
        reveal(crate::vm::spec::look1_at);
    }
    assert(crate::vm::spec::group_inst(p, k));
    crate::vm::spec_csm::lemma_csm_group_step(p, l.ctx, v, mem.last, cfg, st, f1);
    super::btnapl::lemma_next_chg(p, l, k);
    super::btnapl::lemma_core_sframes(is, c, mem, p, l, v, st, k);
    lemma_gend_parts(is, q, l, ms, next);
    // x14 from the zero word.
    assert(t[0] == (Insn::LdrBlk { t: 14, k: super::btenc::B_ZERO })) by {
        reveal(gend_insns);
        reveal(scan_n_insns);
    }
    super::btrun::lemma_at(is, q, t, 0);
    super::btrun::lemma_s_ldr(is, c, mem, 14, super::btenc::B_ZERO);
    let c1 = exec_b(is, c, mem, 1)->0;
    assert(c1.m.x[14] == super::btnapl::negw(0));
    let (j2, c2, tt) = super::btnapl::lemma_nscan(is, c1, mem, p, l, st, q, st.len() as int, ms);
    super::btrun::lemma_then(is, c, c1, c2, mem, 1, j2);
    super::btscs::lemma_ld_one(is, c, mem);
    super::btscs::lemma_ld_then(is, c, c1, mem, 1, j2);
    if c2.m.pc == bail_pc() {
        return super::btnative::Way { j: 1 + j2, e: c2, nx: super::btnative::Nx::Bail };
    }
    assert(st.subrange(0, st.len() as int) =~= st);
    let fw = fw_l(l);
    lemma_fw(l, st.len() as int);
    lemma_gend_napl_step(c.fr, p, l, v, cfg, st, tt);
    let m = snap(st[tt]);
    assert(frame_enc(c.fr, tt * fw, p, l, st[tt]));
    assert(c.fr[tt * fw + 1] == m.pos);
    let cut = st.subrange(0, tt);
    super::btgroup::lemma_stack_prefix(c.fr, p, l, st, tt);
    assert(tt * fw + fw <= st.len() * fw);
    // The mark's position; past the subject's end, the bail exit.
    let tl = gtail_insns(q, next);
    super::btrun::lemma_at(is, q + 22, tl, 0);
    super::btrun::lemma_s_frldr(is, c2, mem, 2, 1, tt * fw);
    let c3 = exec_b(is, c2, mem, 1)->0;
    super::btrun::lemma_at(is, q + 22, tl, 1);
    super::btrun::lemma_s_cmp21(is, c3, mem);
    let c4 = exec_b(is, c3, mem, 1)->0;
    super::btrun::lemma_at(is, q + 22, tl, 2);
    super::btrun::lemma_s_bc(is, c4, mem, Cond::Hi, bail_pc());
    let c5 = exec_b(is, c4, mem, 1)->0;
    super::btrun::lemma_then(is, c, c2, c3, mem, 1 + j2, 1);
    super::btrun::lemma_then(is, c, c3, c4, mem, 2 + j2, 1);
    super::btrun::lemma_then(is, c, c4, c5, mem, 3 + j2, 1);
    // The tail loads nothing from the subject.
    super::btscs::lemma_ld_more(is, c, mem, 1 + j2, c2);
    super::btscs::lemma_ld_more(is, c, mem, 2 + j2, c3);
    super::btscs::lemma_ld_more(is, c, mem, 3 + j2, c4);
    if c5.m.pc == bail_pc() {
        return super::btnative::Way { j: 4 + j2, e: c5, nx: super::btnative::Nx::Bail };
    }
    assert(c5.m.pc == q + 25);
    super::btrun::lemma_at(is, q + 22, tl, 3);
    super::btrun::lemma_s_b(is, c5, mem, next);
    let e = exec_b(is, c5, mem, 1)->0;
    super::btrun::lemma_then(is, c, c5, e, mem, 4 + j2, 1);
    super::btscs::lemma_ld_more(is, c, mem, 4 + j2, c5);
    let n2 = crate::vm::spec::moved(cfg, k + 1, m.pos);
    super::btnative::lemma_moved_vars(c.blk, l, cfg, k + 1, m.pos);
    super::btscs::lemma_rs_inv_prefix(l, st, v.whole.len() as int, tt);
    assert(super::btnative::rel_core(e, mem, p, l, v, cut));
    assert(super::btnative::pend(l, k + 1) == 0);
    assert(e.m.x[2] == m.pos);
    assert(super::btnative::at_head(e, mem, p, l, v, n2, cut, f1));
    super::btnative::Way { j: 5 + j2, e, nx: super::btnative::Nx::Head(n2, cut, f1) }
}

} // verus!
