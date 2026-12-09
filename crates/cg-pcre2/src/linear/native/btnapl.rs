//! BT-napl (#1840, verus/theorems/JIT-LOOK-napl-bt.md): non-atomic
//! positive lookarounds (`(*napla:`, `(?*`, `(*naplb:`, `(?<*`,
//! `spec_napl::look_n_at`) in native backtracking code, on the state
//! model VS-napl (#1796) gave them (`spec_napl::napl_step`).
//!
//! The layout's flag `BtLay::napl` is set only for a program with such a
//! lookaround; every other program's frames, templates and proofs read
//! as before (`closed_fr` is false with the flag clear, and so is
//! `napl_at` except at a variable-length lookbehind's mark, BT-vlb).
//!
//! - **Frames.** A non-atomic lookaround's mark is an ordinary group mark
//!   (`btnative::frame_enc`'s `Mark` arm admits [`napl_at`]). The closed
//!   marker a `LookEnd` pushes (`spec_napl::closed_mark`, instruction -1)
//!   is a frame of the closed site, `l.c0 - 1`, the last ordinary site,
//!   whose instruction is a `LookEnd` ([`closed_enc`]). Its third word
//!   holds the number of frames from it down to its lookaround's mark,
//!   negated (as x14 counts a scan's pops), so that a scan skips the
//!   closed span without a multiply; its position word is not read.
//! - **Templates** ([`own_n`] names their instructions): the scan
//!   ([`scan_n_insns`], `spec_napl::top_open`'s search), an `AtomicEnd`'s
//!   ([`aend_insns`]), the non-atomic `LookEnd`'s ([`lend_insns`]: the
//!   scan, every popped frame pushed back, the closed frame pushed) and
//!   `LookStart`'s ([`start_insns`]: a charge, then a group lookaround's
//!   start). Each with its length lemma, its builder, its certificate's
//!   facts and proof (JS1, JS2), the flags rule and JS7.
//! - **Resume.** Backtracking onto a closed frame or a non-atomic mark
//!   pops it, a charged step, and backtracks on ([`closed_res_insns`]),
//!   as `spec::vm_back_cs` pops a mark that is no negative lookaround's
//!   and no condition's.
//! - **JS3'** against `spec_napl::napl_step` through `spec::vm_run_cs`
//!   ([`lemma_napl_step`], [`lemma_napl_resume`]), from the scan's native
//!   side over the frames ([`lemma_round_n`], [`lemma_lscan`],
//!   [`lemma_ascan`], [`lemma_closed_frame`]). `btsim::bt_code_u` gives a
//!   flagged layout's program `spec_napl::napl_prog`, outside UTF mode.
//! - **The flag**, computed ([`napl_x`], [`wt_prog_x`]), and the closed
//!   site ([`closed_site`]), for `btvalidate::layout_base`.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btcert::chg_f;
#[cfg(verus_keep_ghost)]
use super::btcert::{at_f, bd, gf, hd, lctx, lemma_br, lok, push_f, rs};
#[cfg(verus_keep_ghost)]
use super::btcheck::{Facts, Shape, fsb};
use super::btenc::B_ZERO;
#[cfg(verus_keep_ghost)]
use super::btenc::V0;
#[cfg(verus_keep_ghost)]
use super::btnative::fw_l;
#[cfg(verus_keep_ghost)]
use super::btnative::{frame_enc, lemma_fw};
#[cfg(verus_keep_ghost)]
use super::btrecurse::repush_loop;
#[cfg(verus_keep_ghost)]
use super::btrun::place;
#[cfg(verus_keep_ghost)]
use super::btrun::regs_ok;
#[cfg(verus_keep_ghost)]
use super::btsim::{BMem, Bm, exec_b};
#[cfg(verus_keep_ghost)]
use super::btsim::{
    BtLay, b_to, bail_pc, bc, cbx, chg_insns, fsb_l, nsites, nv, push_insns, push_len,
};
use super::btvalidate::{BtLayout, b_to_x, bc_x, cbx_x, nv_x, push_b};
use super::check::Cond;
#[cfg(verus_keep_ghost)]
use super::check::{Insn, m64};
#[cfg(verus_keep_ghost)]
use super::emit::flags::lab;
use super::op::{Op, Ops};
#[cfg(verus_keep_ghost)]
use super::op::{aflag_at, aflags_in};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
use crate::vm::prog::{Inst, LookKind, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{ChoiceC, Config, passed, snap};

verus! {

// ---- The frames ----

/// `ch` is a closed marker (`spec_napl::is_closed`) in a layout with the
/// flag set: the frames [`closed_enc`] describes.
pub(crate) open spec fn closed_fr(l: BtLay, ch: ChoiceC) -> bool {
    l.napl && crate::vm::spec_napl::is_closed(ch)
}

/// The mark at instruction `pc` is a non-atomic lookaround's
/// (`spec_napl::look_n_at`), in a layout with the flag set; or (BT-vlb,
/// #1927) a variable-length lookbehind's (`btvlb::vlb_at`), whose mark
/// and template this module's dispatch carries too.
pub(crate) open spec fn napl_at(p: Program<u8>, l: BtLay, pc: int) -> bool {
    (l.napl && crate::vm::spec_napl::look_n_at(p, pc)) || super::btvlb::vlb_at(p, pc)
}

/// The closed site: the last ordinary site, below the calls' (`l.c0`).
pub(crate) open spec fn csite(l: BtLay) -> int {
    l.c0 - 1
}

/// The frame at word `b` of `fr` holds the closed marker `y`
/// (`spec_napl::closed_mark`, its lookaround's mark at index `y.pos`): its
/// site the closed site, whose instruction is a `LookEnd`; the mark below
/// it; and its third word the frames from it down to the mark, negated
/// modulo 2^64.
pub(crate) open spec fn closed_enc(fr: Seq<int>, b: int, p: Program<u8>, l: BtLay, y: Config) -> bool {
    &&& 1 <= l.c0
    &&& fr[b] == csite(l)
    &&& 0 <= l.sitek[csite(l)] < p.insts@.len()
    &&& p.insts@[l.sitek[csite(l)]] is LookEnd
    &&& 0 <= y.pos < b / fw_l(l)
    &&& fr[b + 2] == m64() - (b / fw_l(l) - y.pos)
}

// ---- The layout ----

/// The closed site's facts (`btsim::inst_ok`'s arms for this module's
/// instructions): the last ordinary site, a `LookEnd`'s.
pub(crate) open spec fn csite_ok(p: Program<u8>, l: BtLay) -> bool {
    &&& 1 <= l.c0 <= nsites(l)
    &&& 0 <= l.sitek[csite(l)] < p.insts@.len()
    &&& p.insts@[l.sitek[csite(l)]] is LookEnd
}

/// What a non-atomic lookaround's `LookStart` at `k` needs ([`napl_at`],
/// `btsim::inst_ok`'s arm), as `btsim::group_ok` asks of a lookaround run
/// as a group: something after it and after its `LookEnd`, with the bail
/// class a lookahead (BT-napl-u part b), the mark sites' bounds, its site, a lookbehind's length a 12-bit
/// immediate.
pub(crate) open spec fn start_ok(p: Program<u8>, l: BtLay, k: int) -> bool {
    if super::btscs::own_s(p, l, k) {
        // BT-scs: a scan_substring's start.
        super::btscs::scs_ok(p, l, k)
    } else if super::btvlb::vlb_at(p, k) {
        // BT-vlb-u: with the bail class and in UTF mode too.
        super::btvlb::v_ok(p, l, k)
    } else {
        start_ok_n(p, l, k)
    }
}

/// [`start_ok`] of a non-atomic lookaround's `LookStart`.
pub(crate) open spec fn start_ok_n(p: Program<u8>, l: BtLay, k: int) -> bool {
    let n = p.insts@.len() as int;
    &&& k + 1 < n
    // BT-link S2: no call link beside these frames (`btlink::lemma_rec_excl`).
    &&& !l.rec
    &&& 0 <= l.m0 <= l.l0 <= nsites(l)
    &&& l.l0 < 0x100
    &&& 0 <= l.site[k] < nsites(l)
    &&& match p.insts@[k] {
        // BT-napl-u part b: with the bail class, a lookahead's, or
        // (N-lb-0 and N-lb-w, #2402) a lookbehind's of at most
        // `btlookn::LOOKN_MAX` characters, whose walk back the wide guard
        // checks (`btsim::gwide_insns`).
        // N-lb-w: its `LookEnd` past it, so that the check's exit is
        // forward of the template (`btcert::gno_fwd`).
        Inst::LookStart { look, end, cond_no } => cond_no is None && k < end as int && (end as int) + 1 < n && (
        look.kind matches LookKind::Behind { max, .. } ==> max < 0x1000 && (l.bail ==> max
            <= super::btlookn::LOOKN_MAX)) && (l.bail ==> (look.kind is Ahead || look.kind is Behind)),
        _ => false,
    }
}

/// What an end at `k` with this module's template needs ([`own_n`],
/// `btsim::inst_ok`'s arm): something after it (with the bail class
/// too, BT-napl-u part b), the mark sites' bounds, the closed site; an `AtomicEnd` no site and an atomic
/// group's mark site below the lookarounds'; a `LookEnd` the closed site
/// or none, and a non-atomic lookaround's `LookStart` in its data word,
/// with its site.
pub(crate) open spec fn end_ok(p: Program<u8>, l: BtLay, k: int) -> bool {
    if super::btscs::own_s(p, l, k) {
        super::btscs::scs_ok(p, l, k)
    } else if super::btvlb::own_v(p, l, k) {
        super::btvlb::v_ok(p, l, k)
    } else {
        end_ok_n(p, l, k)
    }
}

/// [`end_ok`] of an end with BT-napl's template.
pub(crate) open spec fn end_ok_n(p: Program<u8>, l: BtLay, k: int) -> bool {
    let n = p.insts@.len() as int;
    &&& k + 1 < n
    // BT-napl-u part b: with the bail class too (its steps keep the read
    // set, [`lemma_napl_step`]).
    // BT-link S2: no call link beside these frames.
    &&& !l.rec
    &&& 0 <= l.m0 <= l.l0 <= nsites(l)
    &&& l.l0 < 0x100
    &&& csite_ok(p, l)
    &&& match p.insts@[k] {
        Inst::AtomicEnd => l.site[k] == -1 && l.m0 < l.l0,
        // napl-g (#2137): or a positive group lookaround's
        // (`btnaplg::gend_dw`).
        Inst::LookEnd => (l.site[k] == -1 || l.site[k] == csite(l)) && 0 <= l.dw[k] < k && (l.napl && (crate::vm::spec_napl::look_n_at(p, l.dw[k]) || super::btnaplg::gend_dw(p, l.dw[k])))
            && p.insts@[l.dw[k]]->end as int == k && 0 <= l.site[l.dw[k]] < nsites(l) && l.l0 < nsites(l),
        _ => false,
    }
}

// ---- The resume ----

/// The resume template of the closed site at `q` (`btenc`'s closed
/// resume): a charged step, then backtrack on, as `spec::vm_back_cs`'s
/// `Mark` arm pops a closed marker (`spec::mark_neg` and `spec::mark_cond`
/// are false at instruction -1).
pub(crate) open spec fn closed_res_insns(l: BtLay, q: int) -> Seq<Insn> {
    chg_insns(q, 1) + seq![b_to(q + 2, l.back)]
}

/// The resume template of a site at a `LookEnd` `k` at `q`: a
/// variable-length lookbehind's retry (BT-vlb, `btvlb::vres_at`), else
/// the closed site's ([`closed_res_insns`]). BT-scs: at the program's
/// `Match`, the restore site's (`btscs::rs_res_insns`).
#[verifier::opaque]
pub(crate) open spec fn lres_insns(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    if p.insts@[k] is Match {
        super::btscs::rs_res_insns(l, q)
    } else if super::btvlb::own_v(p, l, k) {
        super::btvlb::vres_at(p, l, k, q)
    } else {
        closed_res_insns(l, q)
    }
}

/// [`lres_insns`]' words.
pub(crate) open spec fn lres_len(p: Program<u8>, l: BtLay, k: int) -> int {
    if p.insts@[k] is Match {
        super::btscs::rs_res_len()
    } else if super::btvlb::own_v(p, l, k) {
        super::btvlb::vres_len(l)
    } else {
        3
    }
}

// ---- The ends' templates ----

/// The instruction at `k` is a group's end whose template is this
/// module's, in a layout with the flag set: an `AtomicEnd`, or a
/// `LookEnd` that is no one-step lookaround's (`btsim::look1_part`).
/// Its search is `spec_napl::top_open`'s, which skips a closed span.
/// BT-scs: a scan_substring's start or end (`btscs::own_s`), whose
/// template this module's dispatch carries too, as BT-vlb's.
pub(crate) open spec fn own_n(p: Program<u8>, l: BtLay, k: int) -> bool {
    (l.napl && (p.insts@[k] is AtomicEnd || (p.insts@[k] is LookEnd && !(k >= 2 && crate::vm::spec::look1_at(p, k
        - 2))) || (p.insts@[k] is LookStart && start_n(p, k)))) || super::btvlb::own_v(p, l, k) || super::btscs::own_s(
        p,
        l,
        k,
    )
}

/// `spec_napl::look_n_at`: what [`own_n`] asks of a `LookStart`. Open:
/// the proofs of a one-step lookaround's template read it false from
/// `spec::look1_at`. A proof that unfolds `btsim::body_insns` for an
/// instruction that is no group's hides [`own_n`]
/// (`btrecrun::lemma_end_call`).
pub(crate) open spec fn start_n(p: Program<u8>, k: int) -> bool {
    crate::vm::spec_napl::look_n_at(p, k)
}

/// What [`start_n`] says.
pub(crate) proof fn lemma_start_n(p: Program<u8>, k: int)
    ensures
        start_n(p, k) == crate::vm::spec_napl::look_n_at(p, k),
{
}

/// The scan of an end at `q` ([`own_n`]), `spec_napl::top_open`'s
/// search: x14 from the zero word; then each round pops a frame (to the
/// bail exit with none left: no mark found, `Stuck`), counts it in x14
/// (negated) and reads its site into x9. A closed frame's span is popped
/// whole: its third word counts the frames below it down to its mark
/// (negated), which the inner loop pops, counting x11 up to 0. Any other
/// frame's site is tested at `q + 18`, where the caller's test follows.
#[verifier::opaque]
pub(crate) open spec fn scan_n_insns(q: int, l: BtLay) -> Seq<Insn> {
    seq![
        Insn::LdrBlk { t: 14, k: B_ZERO },
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 3, Cond::Lo, bail_pc()),
        Insn::Mov { d: 6, s: 16 },
        Insn::SubImm { d: 14, n: 14, imm: 1 },
        Insn::FrLdr { t: 9, k: 0 },
        Insn::CmpImm { n: 9, imm: csite(l) as u32 },
        bc(q + 8, Cond::Ne, q + 18),
        Insn::FrLdr { t: 11, k: 2 },
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 12, Cond::Lo, bail_pc()),
        Insn::Mov { d: 6, s: 16 },
        Insn::SubImm { d: 14, n: 14, imm: 1 },
        Insn::AddImm { d: 11, n: 11, imm: 1 },
        cbx(q + 16, 11, true, q + 10),
        b_to(q + 17, q + 1),
    ]
}

/// [`scan_n_insns`]' words.
pub(crate) open spec fn scan_n_len() -> int {
    18
}

pub(crate) proof fn lemma_scan_n_len(q: int, l: BtLay)
    ensures
        scan_n_insns(q, l).len() == scan_n_len(),
{
    reveal(scan_n_insns);
}

/// An `AtomicEnd`'s template at `q` past its head's charge, in a layout
/// with the flag set (`spec_napl::napl_step`'s `AtomicEnd` arm): the scan
/// ([`scan_n_insns`]); a frame below the marks' sites is passed over; a
/// lookaround's mark is `Stuck` (the bail exit); an atomic group's mark,
/// popped with everything above it, goes on at `next`.
#[verifier::opaque]
pub(crate) open spec fn aend_insns(q: int, l: BtLay, next: int) -> Seq<Insn> {
    scan_n_insns(q, l) + seq![
        Insn::CmpImm { n: 9, imm: l.m0 as u32 },
        bc(q + 19, Cond::Lo, q + 1),
        Insn::CmpImm { n: 9, imm: (l.l0 - 1) as u32 },
        bc(q + 21, Cond::Hi, bail_pc()),
        b_to(q + 22, next),
    ]
}

/// [`aend_insns`]' words.
pub(crate) open spec fn aend_len() -> int {
    23
}

pub(crate) proof fn lemma_aend_len(q: int, l: BtLay, next: int)
    ensures
        aend_insns(q, l, next).len() == aend_len(),
{
    reveal(aend_insns);
    lemma_scan_n_len(q, l);
}

/// A non-atomic lookaround's `LookEnd`'s template at `q` past its head's
/// charge (`spec_napl::napl_step`'s `LookEnd` arm), `ms` its `LookStart`'s
/// site: the scan ([`scan_n_insns`]); a frame below the lookarounds'
/// marks' sites is passed over (an atomic group's mark too); a
/// lookaround's mark other than its own is `Stuck` (the bail exit). At its
/// own mark: the mark's position into x2 (past the subject's end: bail),
/// every popped frame pushed back (`btrecurse::repush_loop`, x15 from
/// the zero word down to x14), a call charged (the repush loop's last push
/// took the head's), the closed frame pushed over them
/// (`btsim::push_insns` of the closed site, whose third word is x14), and
/// on at `next`.
#[verifier::opaque]
pub(crate) open spec fn lend_insns(q: int, l: BtLay, ms: int, next: int) -> Seq<Insn> {
    let a = q + 26;
    let d = a + 10;
    scan_n_insns(q, l) + seq![
        Insn::CmpImm { n: 9, imm: l.l0 as u32 },
        bc(q + 19, Cond::Lo, q + 1),
        Insn::CmpImm { n: 9, imm: ms as u32 },
        bc(q + 21, Cond::Ne, bail_pc()),
        Insn::FrLdr { t: 2, k: 1 },
        Insn::CmpX2X1,
        bc(q + 24, Cond::Hi, bail_pc()),
        Insn::LdrBlk { t: 15, k: B_ZERO },
    ] + repush_loop(a, l, d) + chg_insns(d, 1) + push_insns(d + 2, csite(l), l) + seq![
        b_to(d + 2 + push_len(l), next),
    ]
}

/// [`lend_insns`]' words.
pub(crate) open spec fn lend_len(l: BtLay) -> int {
    39 + push_len(l)
}

pub(crate) proof fn lemma_lend_len(q: int, l: BtLay, ms: int, next: int)
    requires
        0 <= nv(l),
    ensures
        lend_insns(q, l, ms, next).len() == lend_len(l),
{
    reveal(lend_insns);
    lemma_scan_n_len(q, l);
    super::btrun::lemma_snap_len(0, nv(l));
}

/// The template of an end at `k` ([`own_n`]) at `q` past its head's
/// charge: `btsim::body_insns`' arm for it.
pub(crate) open spec fn end_insns(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    if super::btscs::own_s(p, l, k) {
        super::btscs::body_s(p, l, k, q)
    } else if super::btvlb::own_v(p, l, k) {
        super::btvlb::vbody_insns(p, l, k, q)
    } else if p.insts@[k] is AtomicEnd {
        aend_insns(q, l, l.heads[k + 1])
    } else if p.insts@[k] is LookStart {
        start_insns(p, l, k, q)
    } else if super::btnaplg::gend_at(p, l, k) {
        super::btnaplg::gend_insns(q, l, l.site[l.dw[k]], l.heads[k + 1])
    } else {
        lend_insns(q, l, l.site[l.dw[k]], l.heads[k + 1])
    }
}

/// A non-atomic lookaround's `LookStart`'s template at `q` past its
/// head's charge: a call charged, as its step takes two
/// (`spec_napl::napl_cost`, its open frame's trail entries), then a group
/// lookaround's (`btsim::group_insns`): its mark pushed, a lookbehind
/// first moving back by its length.
pub(crate) open spec fn start_insns(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    chg_insns(q, 1) + super::btsim::group_insns(p, l, k, q + 2)
}

/// [`end_insns`]' words.
pub(crate) open spec fn end_len(p: Program<u8>, l: BtLay, k: int) -> int {
    if super::btscs::own_s(p, l, k) {
        super::btscs::body_s_len(p, l, k)
    } else if super::btvlb::own_v(p, l, k) {
        super::btvlb::vbody_len(p, l, k)
    } else if p.insts@[k] is AtomicEnd {
        aend_len()
    } else if p.insts@[k] is LookStart {
        2 + super::btvalidate::group_len(p, l, k)
    } else if super::btnaplg::gend_at(p, l, k) {
        super::btnaplg::gend_len()
    } else {
        lend_len(l)
    }
}

pub(crate) proof fn lemma_end_len(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        // BT-lbu-c: the group lemmas ask it.
        1 <= l.ncl <= 256,
        0 <= k < p.insts@.len(),
        0 <= nv(l),
    ensures
        end_insns(p, l, k, q).len() == end_len(p, l, k),
{
    if super::btscs::own_s(p, l, k) {
        super::btscs::lemma_body_s_len(p, l, k, q);
        return;
    }
    if super::btvlb::own_v(p, l, k) {
        super::btvlb::lemma_vbody_len(p, l, k, q);
        return;
    }
    lemma_aend_len(q, l, l.heads[k + 1]);
    lemma_lend_len(q, l, l.site[l.dw[k]], l.heads[k + 1]);
    super::btnaplg::lemma_gend_len(q, l, l.site[l.dw[k]], l.heads[k + 1]);
    super::btvalidate::lemma_group_len(p, l, k, q + 2);
}

// ---- JS1 and JS2: the certificate's facts ----

/// The facts of [`scan_n_insns`]: [`hd`] at its start and at both loop
/// heads (a back edge's target has neither the advance nor the credit's
/// fall), the pop guard's facts, then `btcert::gf` past each pop.
pub(crate) open spec fn scan_n_f() -> Seq<Facts> {
    let s1 = Facts { sd: true, ..hd() };
    let s2 = Facts { sd: true, f164: true, ..hd() };
    let s3 = Facts { sd: true, f164: true, pop: true, fx: true, ..hd() };
    seq![hd(), hd(), s1, s2, s3, gf(), gf(), gf(), gf(), gf(), hd(), s1, s2, s3, gf(), gf(), gf(), gf()]
}

/// The facts of an end's template ([`end_insns`]): the scan's, then an
/// `AtomicEnd`'s site checks and branch with `btcert::gf`, or a
/// `LookEnd`'s site checks, the position's load and bound (as
/// `btcert::gpos_f`), the repush loop's (`btreccert::rloop_f`), the
/// charge's from [`hd`] and the closed frame's push from [`bd`].
pub(crate) open spec fn end_f(p: Program<u8>, l: BtLay, k: int) -> Seq<Facts> {
    if super::btscs::own_s(p, l, k) {
        super::btscs::body_s_f(p, l, k)
    } else if super::btvlb::own_v(p, l, k) {
        super::btvlb::vbody_f(p, l, k)
    } else if p.insts@[k] is AtomicEnd {
        scan_n_f() + seq![gf(), gf(), gf(), gf(), gf()]
    } else if p.insts@[k] is LookStart {
        chg_f(1, bd()) + super::btcert::group_f(p, l, k)
    } else if super::btnaplg::gend_at(p, l, k) {
        super::btnaplg::gend_f()
    } else {
        end_f_l(l)
    }
}

/// [`end_f`]'s length is the template's, and it starts with [`hd`] at an
/// end, with `btcert::bd` at a `LookStart`.
pub(crate) proof fn lemma_end_f_len(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        // BT-lbu-c: the group lemmas ask it.
        1 <= l.ncl <= 256,
        0 <= k < p.insts@.len(),
        1 <= nv(l),
    ensures
        end_f(p, l, k).len() == end_insns(p, l, k, q).len(),
        end_f(p, l, k).len() > 0,
        end_f(p, l, k)[0] == (if p.insts@[k] is LookStart {
            bd()
        } else {
            hd()
        }),
{
    if super::btscs::own_s(p, l, k) {
        super::btscs::lemma_body_s_len(p, l, k, q);
        return;
    }
    if super::btvlb::own_v(p, l, k) {
        super::btvlb::lemma_vbody_f_len(p, l, k, q);
        lemma_end_len(p, l, k, q);
        return;
    }
    lemma_end_len(p, l, k, q);
    super::btnaplg::lemma_gend_f_len();
    assert(push_f(l, bd()).len() == push_len(l));
    super::btcert::lemma_group_f_len(p, l, k, q + 2);
    super::btvalidate::lemma_group_len(p, l, k, q + 2);
}

/// An end's body ([`own_n`]) and its facts are this module's, of one
/// length, from [`hd`]: `btcert::lemma_body_len_other`'s arm for it.
pub(crate) proof fn lemma_end_body_f(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        // BT-lbu-c: the group lemmas ask it.
        1 <= l.ncl <= 256,
        0 <= k < p.insts@.len(),
        own_n(p, l, k),
        1 <= nv(l),
    ensures
        super::btsim::body_insns(p, l, k, q) == end_insns(p, l, k, q),
        super::btcert::body_f(p, l, k) == end_f(p, l, k),
        super::btcert::body_f(p, l, k).len() == super::btsim::body_insns(p, l, k, q).len(),
        super::btcert::body_f(p, l, k)[0] == bd() || ((p.insts@[k] is AtomicEnd || p.insts@[k] is LookEnd)
            && super::btcert::body_f(p, l, k)[0] == hd()),
        super::btsim::body_insns(p, l, k, q).len() > 0,
{
    reveal(super::btcert::body_f);
    lemma_end_f_len(p, l, k, q);
    lemma_end_len(p, l, k, q);
}

/// A branch at `q` with the facts `f` is certified: `lemma_br`'s offsets.
proof fn lemma_b_fwd(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, to: int, f: Facts)
    requires
        lctx(is, fs, sh, l),
        0 <= q < to < is.len(),
        is[q] == b_to(q, to),
        fs[q] == f,
        fs[to] == hd(),
        f.base && f.le && f.fr && !f.s8,
    ensures
        lok(is, fs, sh, q),
{
    lemma_br(q, to);
}

/// The scan at `q` ([`scan_n_insns`]) is certified from [`scan_n_f`],
/// given the facts at `q + 18` (`btcert::gf`).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_scan_n_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        lctx(is, fs, sh, l),
        8 <= q,
        1 <= l.c0 <= 0x400,
        at_code(is, q, scan_n_insns(q, l)),
        at_f(fs, q, scan_n_f()),
        q + 18 < fs.len(),
        fs[q + 18] == gf(),
        B_ZERO < sh.bw,
    ensures
        forall|x: int| q <= x < q + 18 ==> #[trigger] lok(is, fs, sh, x),
{
    reveal(scan_n_insns);
    let ts = scan_n_insns(q, l);
    let ft = scan_n_f();
    lemma_br(q + 3, bail_pc());
    lemma_br(q + 8, q + 18);
    lemma_br(q + 12, bail_pc());
    lemma_br(q + 16, q + 10);
    lemma_br(q + 17, q + 1);
    assert(fsb(sh) == fsb_l(l));
    assert(fsb_l(l) < 0x1000);
    assert((fsb_l(l) as u32) as int == fsb_l(l));
    assert forall|j: int| 0 <= j < 18 implies fs[q + j] == #[trigger] ft[j] && is[q + j] == ts[j] by {
        super::btrun::lemma_at(is, q, ts, j);
    }
    assert(lok(is, fs, sh, q + 0)) by {
        assert(fs[q + 1] == ft[1]);
    }
    assert(lok(is, fs, sh, q + 1)) by {
        assert(fs[q + 2] == ft[2]);
    }
    assert(lok(is, fs, sh, q + 2)) by {
        assert(fs[q + 3] == ft[3]);
    }
    assert(lok(is, fs, sh, q + 3)) by {
        assert(fs[q + 4] == ft[4]);
    }
    assert(lok(is, fs, sh, q + 4)) by {
        assert(fs[q + 5] == ft[5]);
    }
    assert(lok(is, fs, sh, q + 5)) by {
        assert(fs[q + 6] == ft[6]);
    }
    assert(lok(is, fs, sh, q + 6)) by {
        assert(fs[q + 7] == ft[7]);
    }
    assert(lok(is, fs, sh, q + 7)) by {
        assert(fs[q + 8] == ft[8]);
    }
    assert(lok(is, fs, sh, q + 8)) by {
        assert(fs[q + 9] == ft[9]);
    }
    assert(lok(is, fs, sh, q + 9)) by {
        assert(fs[q + 10] == ft[10]);
    }
    assert(lok(is, fs, sh, q + 10)) by {
        assert(fs[q + 11] == ft[11]);
    }
    assert(lok(is, fs, sh, q + 11)) by {
        assert(fs[q + 12] == ft[12]);
    }
    assert(lok(is, fs, sh, q + 12)) by {
        assert(fs[q + 13] == ft[13]);
    }
    assert(lok(is, fs, sh, q + 13)) by {
        assert(fs[q + 14] == ft[14]);
    }
    assert(lok(is, fs, sh, q + 14)) by {
        assert(fs[q + 15] == ft[15]);
    }
    assert(lok(is, fs, sh, q + 15)) by {
        assert(fs[q + 16] == ft[16]);
    }
    assert(lok(is, fs, sh, q + 16)) by {
        assert(fs[q + 17] == ft[17]);
        assert(fs[q + 10] == ft[10]);
    }
    assert(lok(is, fs, sh, q + 17)) by {
        assert(fs[q + 1] == ft[1]);
    }
    assert forall|x: int| q <= x < q + 18 implies #[trigger] lok(is, fs, sh, x) by {
        assert(lok(is, fs, sh, q + (x - q)));
    }
}

/// An `AtomicEnd`'s template at `q` ([`aend_insns`]) is certified from
/// [`end_f`].
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_aend_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, next: int)
    requires
        lctx(is, fs, sh, l),
        8 <= q,
        q + 23 <= next < is.len(),
        fs[next] == hd(),
        1 <= l.c0 <= 0x400,
        0 <= l.m0 < l.l0 < 0x100,
        at_code(is, q, aend_insns(q, l, next)),
        at_f(fs, q, scan_n_f() + seq![gf(), gf(), gf(), gf(), gf()]),
        B_ZERO < sh.bw,
    ensures
        forall|x: int| q <= x < q + 23 ==> #[trigger] lok(is, fs, sh, x),
{
    reveal(aend_insns);
    let sc = scan_n_insns(q, l);
    lemma_scan_n_len(q, l);
    let tl = seq![
        Insn::CmpImm { n: 9, imm: l.m0 as u32 },
        bc(q + 19, Cond::Lo, q + 1),
        Insn::CmpImm { n: 9, imm: (l.l0 - 1) as u32 },
        bc(q + 21, Cond::Hi, bail_pc()),
        b_to(q + 22, next),
    ];
    let ft = scan_n_f() + seq![gf(), gf(), gf(), gf(), gf()];
    assert(aend_insns(q, l, next) == sc + tl);
    lemma_at_code_split(is, q, sc, tl);
    super::btcert::lemma_at_f_split(fs, q, scan_n_f(), seq![gf(), gf(), gf(), gf(), gf()]);
    assert(fs[q + 18] == gf());
    assert(fs[q + 1] == hd()) by {
        assert(fs[q + 1] == ft[1]);
    }
    lemma_scan_n_cert(is, fs, sh, l, q);
    lemma_br(q + 19, q + 1);
    lemma_br(q + 21, bail_pc());
    assert forall|j: int| 0 <= j < 5 implies fs[q + 18 + j] == gf() && is[q + 18 + j] == #[trigger] tl[j] by {
        super::btrun::lemma_at(is, q + 18, tl, j);
        assert(fs[q + 18 + j] == ft[18 + j]);
    }
    assert(lok(is, fs, sh, q + 18));
    assert(lok(is, fs, sh, q + 19));
    assert(lok(is, fs, sh, q + 20));
    assert(lok(is, fs, sh, q + 21));
    lemma_b_fwd(is, fs, sh, l, q + 22, next, gf());
    assert forall|x: int| q <= x < q + 23 implies #[trigger] lok(is, fs, sh, x) by {
        if x >= q + 18 {
            assert(x == q + 18 || x == q + 19 || x == q + 20 || x == q + 21 || x == q + 22);
        }
    }
}

/// A non-atomic lookaround's `LookEnd`'s template at `q`
/// ([`lend_insns`]) is certified from [`end_f`].
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_lend_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, ms: int, next: int)
    requires
        lctx(is, fs, sh, l),
        8 <= q,
        q + lend_len(l) <= next < is.len(),
        fs[next] == hd(),
        1 <= l.c0 <= 0x400,
        0 <= l.l0 < 0x100,
        0 <= ms < 0x400,
        at_code(is, q, lend_insns(q, l, ms, next)),
        at_f(fs, q, end_f_l(l)),
        B_ZERO < sh.bw,
    ensures
        forall|x: int| q <= x < q + lend_len(l) ==> #[trigger] lok(is, fs, sh, x),
{
    // The push's words are `btcert::lemma_push`'s (BT-mark part 2).
    hide(push_insns);
    reveal(lend_insns);
    let a = q + 26;
    let d = a + 10;
    super::btsim::lemma_push_insns_len(d + 2, csite(l), l);
    let sc = scan_n_insns(q, l);
    lemma_scan_n_len(q, l);
    super::btrun::lemma_snap_len(0, nv(l));
    let g = Facts { le: false, ..gf() };
    let mid = seq![
        Insn::CmpImm { n: 9, imm: l.l0 as u32 },
        bc(q + 19, Cond::Lo, q + 1),
        Insn::CmpImm { n: 9, imm: ms as u32 },
        bc(q + 21, Cond::Ne, bail_pc()),
        Insn::FrLdr { t: 2, k: 1 },
        Insn::CmpX2X1,
        bc(q + 24, Cond::Hi, bail_pc()),
        Insn::LdrBlk { t: 15, k: B_ZERO },
    ];
    let fm = seq![
        gf(),
        gf(),
        gf(),
        gf(),
        gf(),
        g,
        Facts { fc: true, fx2: true, ..g },
        Facts { fc: true, fx2: true, ..gf() },
    ];
    let rl = repush_loop(a, l, d);
    let ch = chg_insns(d, 1);
    let ps = push_insns(d + 2, csite(l), l);
    let tl = seq![b_to(d + 2 + push_len(l), next)];
    let frl = super::btreccert::rloop_f();
    let fch = chg_f(1, hd());
    let fps = push_f(l, bd());
    assert(lend_insns(q, l, ms, next) == sc + mid + rl + ch + ps + tl);
    assert(end_f_l(l) == scan_n_f() + fm + frl + fch + fps + seq![rs()]);
    assert(ps.len() == push_len(l));
    assert(fps.len() == push_len(l));
    lemma_at_code_split(is, q, sc + mid + rl + ch + ps, tl);
    lemma_at_code_split(is, q, sc + mid + rl + ch, ps);
    lemma_at_code_split(is, q, sc + mid + rl, ch);
    lemma_at_code_split(is, q, sc + mid, rl);
    lemma_at_code_split(is, q, sc, mid);
    super::btcert::lemma_at_f_split(fs, q, scan_n_f() + fm + frl + fch + fps, seq![rs()]);
    super::btcert::lemma_at_f_split(fs, q, scan_n_f() + fm + frl + fch, fps);
    super::btcert::lemma_at_f_split(fs, q, scan_n_f() + fm + frl, fch);
    super::btcert::lemma_at_f_split(fs, q, scan_n_f() + fm, frl);
    super::btcert::lemma_at_f_split(fs, q, scan_n_f(), fm);
    // The scan.
    assert(fs[q + 18] == gf()) by {
        assert(fs[q + 18 + 0] == fm[0]);
    }
    lemma_scan_n_cert(is, fs, sh, l, q);
    assert(fs[q + 1] == hd()) by {
        assert(fs[q + 1] == scan_n_f()[1]);
    }
    // The site checks, the position's load and bound, x15.
    lemma_br(q + 19, q + 1);
    lemma_br(q + 21, bail_pc());
    lemma_br(q + 24, bail_pc());
    assert forall|j: int| 0 <= j < 8 implies fs[q + 18 + j] == #[trigger] fm[j] && is[q + 18 + j] == mid[j] by {
        super::btrun::lemma_at(is, q + 18, mid, j);
    }
    assert(fs[a] == hd()) by {
        assert(fs[a + 0] == frl[0]);
    }
    assert(lok(is, fs, sh, q + 18));
    assert(lok(is, fs, sh, q + 19));
    assert(lok(is, fs, sh, q + 20));
    assert(lok(is, fs, sh, q + 21));
    assert(lok(is, fs, sh, q + 22));
    assert(lok(is, fs, sh, q + 23));
    assert(lok(is, fs, sh, q + 24));
    assert(lok(is, fs, sh, q + 25));
    // The repush loop, the charge, the push and the branch on.
    assert(fs[d] == hd()) by {
        assert(fs[d + 0] == fch[0]);
    }
    super::btreccert::lemma_rloop_cert(is, fs, sh, l, a, d);
    assert(fs[d + 2] == bd()) by {
        assert(fs[d + 2 + 0] == fps[0]);
    }
    super::btcert::lemma_chg(is, fs, sh, l, d, 1, hd());
    assert(fs[d + 2 + push_len(l)] == rs());
    super::btcert::lemma_push(is, fs, sh, l, d + 2, csite(l), bd());
    super::btrun::lemma_at(is, d + 2 + push_len(l), tl, 0);
    super::btcert::lemma_b_hd(is, fs, sh, l, d + 2 + push_len(l), next, rs());
    assert forall|x: int| q <= x < q + lend_len(l) implies #[trigger] lok(is, fs, sh, x) by {
        if q + 18 <= x < q + 26 {
            assert(x == q + 18 || x == q + 19 || x == q + 20 || x == q + 21 || x == q + 22 || x == q + 23 || x
                == q + 24 || x == q + 25);
        }
    }
}

/// An end's template at `q` ([`own_n`], [`end_insns`]) is certified:
/// `btcert::lemma_body`'s arm for it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_end_cert(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    p: Program<u8>,
    k: int,
    q: int,
    e: int,
)
    requires
        super::btcert::body_pre(is, fs, sh, l, p, k, q, e),
        // BT-lbu-c: `btcert::lemma_group_behind` asks it.
        super::btcert::gno_fwd(p, l, k, e),
        own_n(p, l, k),
        k + 1 < p.insts@.len() ==> l.heads[k + 1] == e,
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    reveal(super::btcert::body_f);
    assert(super::btsim::body_insns(p, l, k, q) == end_insns(p, l, k, q));
    assert(super::btcert::body_f(p, l, k) == end_f(p, l, k));
    assert(super::btsim::inst_ok(p, l, k));
    reveal(super::btsim::inst_ok);
    lemma_end_f_len(p, l, k, q);
    // BT-scs: a scan_substring's start or end.
    if super::btscs::own_s(p, l, k) {
        lemma_end_len(p, l, k, q);
        super::btscs::lemma_body_s_cert(is, fs, sh, l, p, k, q);
        return;
    }
    // BT-vlb: a variable-length lookbehind's start or end.
    if super::btvlb::own_v(p, l, k) {
        if p.insts@[k] is LookStart {
            assert(start_ok(p, l, k));
        } else {
            assert(end_ok(p, l, k));
        }
        assert(k + 1 < p.insts@.len());
        assert(B_ZERO < sh.bw);
        super::btvlb::lemma_vbody_cert(is, fs, sh, l, p, k, q, e);
        return;
    }
    if p.insts@[k] is LookStart {
        lemma_start_cert(is, fs, sh, l, p, k, q, e);
        return;
    }
    assert(end_ok(p, l, k));
    assert(k + 1 < p.insts@.len());
    assert(e == l.heads[k + 1]);
    assert(fs[e] == hd());
    assert(B_ZERO < sh.bw);
    if p.insts@[k] is AtomicEnd {
        lemma_aend_len(q, l, e);
        lemma_aend_cert(is, fs, sh, l, q, e);
    } else if super::btnaplg::gend_at(p, l, k) {
        super::btnaplg::lemma_gend_len(q, l, l.site[l.dw[k]], e);
        super::btnaplg::lemma_gend_cert(is, fs, sh, l, q, l.site[l.dw[k]], e);
    } else {
        lemma_lend_len(q, l, l.site[l.dw[k]], e);
        lemma_lend_cert(is, fs, sh, l, q, l.site[l.dw[k]], e);
    }
}

/// A charge of one call at `q` from `btcert::bd` is certified, `bd`
/// after it.
proof fn lemma_chg_bd(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        lctx(is, fs, sh, l),
        8 <= q,
        at_code(is, q, chg_insns(q, 1)),
        at_f(fs, q, chg_f(1, bd())),
        q + 2 < is.len(),
        fs[q + 2] == bd(),
    ensures
        lok(is, fs, sh, q),
        lok(is, fs, sh, q + 1),
{
    let t = chg_insns(q, 1);
    let ft = chg_f(1, bd());
    lemma_br(q + 1, bail_pc());
    super::btrun::lemma_at(is, q, t, 0);
    super::btrun::lemma_at(is, q, t, 1);
    assert(fs[q + 0] == ft[0]);
    assert(fs[q + 1] == ft[1]);
    assert(lok(is, fs, sh, q + 0));
    assert(lok(is, fs, sh, q + 1));
}

/// A non-atomic lookaround's `LookStart`'s template at `q`
/// ([`start_insns`]) is certified: the charge from `btcert::bd`, then a
/// group lookaround's start (`btcert::lemma_split`, or for a lookbehind
/// `btcert::lemma_group_behind`).
#[verifier::spinoff_prover]
proof fn lemma_start_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int, e: int)
    requires
        // BT-vlb: a variable-length lookbehind's template is `btvlb`'s.
        !super::btvlb::own_v(p, l, k),
        // BT-scs: a scan_substring's is `btscs`'s.
        !super::btscs::own_s(p, l, k),
        super::btcert::body_pre(is, fs, sh, l, p, k, q, e),
        super::btcert::gno_fwd(p, l, k, e),
        own_n(p, l, k),
        p.insts@[k] is LookStart,
        super::btsim::body_insns(p, l, k, q) == end_insns(p, l, k, q),
        super::btcert::body_f(p, l, k) == end_f(p, l, k),
        k + 1 < p.insts@.len() ==> l.heads[k + 1] == e,
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    reveal(super::btsim::inst_ok);
    lemma_start_n(p, k);
    crate::vm::spec_napl::lemma_look_n_apart(p, k);
    assert(start_ok(p, l, k));
    // BT-link S2: no call link here, so no link load before the push.
    assert(!l.rec && super::btsim::lk_ld(l) =~= Seq::<Insn>::empty());
    assert(k + 1 < p.insts@.len());
    assert(e == l.heads[k + 1]);
    assert(fs[e] == hd());
    let q2 = q + 2;
    let ch = chg_insns(q, 1);
    let g = super::btsim::group_insns(p, l, k, q2);
    let fg = super::btcert::group_f(p, l, k);
    super::btcert::lemma_group_f_len(p, l, k, q2);
    super::btvalidate::lemma_group_len(p, l, k, q2);
    super::btrun::lemma_snap_len(0, nv(l));
    assert(end_insns(p, l, k, q) == ch + g);
    assert(end_f(p, l, k) == chg_f(1, bd()) + fg);
    lemma_at_code_split(is, q, ch, g);
    super::btcert::lemma_at_f_split(fs, q, chg_f(1, bd()), fg);
    assert(fs[q2] == bd()) by {
        assert(fs[q2 + 0] == fg[0]);
    }
    lemma_chg_bd(is, fs, sh, l, q);
    assert(super::btsim::look1_part(p, k) == false);
    if p.insts@[k] matches Inst::LookStart { look, .. } && look.kind is Behind {
        assert forall|j: int| 0 <= j < p.insts@.len() && super::btsim::goes_to(p.insts@[k], k, j) implies super::btcert::hd_at(
            fs,
            l,
            j,
        ) by {}
        super::btcert::lemma_group_behind(is, fs, sh, l, p, k, q2, e);
    } else {
        assert(g =~= push_insns(q2, l.site[k], l) + seq![b_to(q2 + push_len(l), e)]);
        super::btcert::lemma_split(is, fs, sh, l, q2, l.site[k], false, e);
    }
    assert forall|x: int| q <= x < e implies #[trigger] lok(is, fs, sh, x) by {
        if x < q2 {
            assert(x == q || x == q + 1);
        }
    }
}

/// The closed site's resume template at `q` ([`closed_res_insns`]) is
/// certified from `btcert::res_f`'s arm for it: a charge from
/// `btcert::rs`, then the branch to the backtrack routine with `bd`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_res_closed(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int)
    requires
        lctx(is, fs, sh, l),
        0 <= k < p.insts@.len(),
        // BT-scs: or the restore site's `Match`.
        p.insts@[k] is LookEnd || p.insts@[k] is Match,
        l.site[k] != -1,
        l.back < q,
        q == l.res[l.site[k]],
        at_code(is, q, super::btsim::resume_insns(p, l, k)),
        at_f(fs, q, super::btcert::res_f(p, l, k)),
        q + super::btsim::resume_insns(p, l, k).len() <= is.len(),
        // BT-vlb: a variable-length lookbehind's retry site goes on at its
        // body's head, charged as it follows the `LookStart`.
        super::btsim::inst_ok(p, l, k),
        forall|j: int| 0 <= j < p.insts@.len() && #[trigger] l.chg[j] > 0 ==> super::btcert::hd_at(fs, l, j),
        forall|j: int| 0 <= j < p.insts@.len() ==> 0 <= #[trigger] l.chg[j] && (l.chg[j] == 0 ==> j >= 1 && super::btsim::straight(p.insts@[j - 1])),
    ensures
        super::btcert::res_f(p, l, k).len() == super::btsim::resume_insns(p, l, k).len() >= 1,
        super::btcert::res_f(p, l, k)[0] == rs(),
        forall|x: int| q <= x < q + super::btsim::resume_insns(p, l, k).len() ==> #[trigger] lok(is, fs, sh, x),
{
    reveal(super::btsim::resume_insns);
    reveal(lres_insns);
    if p.insts@[k] is Match {
        // BT-scs: the restore site's resume (`btsim::inst_ok`'s `Match`
        // arm: a layout with the flag, so x12 the whole length).
        reveal(super::btcert::res_f);
        reveal(super::btsim::inst_ok);
        assert(super::btscs::rsite_at(p, l, k));
        super::btscs::lemma_rs_res_len(l, q);
        super::btscs::lemma_rs_res_cert(is, fs, sh, l, q);
        return;
    }
    if super::btvlb::own_v(p, l, k) {
        reveal(super::btcert::res_f);
        lemma_vres_closed(is, fs, sh, l, p, k, q);
        return;
    }
    reveal(super::btcert::res_f);
    let r = super::btsim::resume_insns(p, l, k);
    let c = chg_insns(q, 1);
    let tl = seq![b_to(q + 2, l.back)];
    assert(r == c + tl);
    lemma_at_code_split(is, q, c, tl);
    super::btcert::lemma_at_f_split(fs, q, chg_f(1, rs()), seq![bd()]);
    assert(fs[q + 2] == bd());
    super::btcert::lemma_chg(is, fs, sh, l, q, 1, rs());
    super::btrun::lemma_at(is, q + 2, tl, 0);
    super::btcert::lemma_b_hd(is, fs, sh, l, q + 2, l.back, bd());
    assert forall|x: int| q <= x < q + r.len() implies #[trigger] lok(is, fs, sh, x) by {
        if x >= q + 2 {
            assert(x == q + 2);
        }
    }
}

/// [`end_f`] of a `LookEnd`.
pub(crate) open spec fn end_f_l(l: BtLay) -> Seq<Facts> {
    let g = Facts { le: false, ..gf() };
    scan_n_f() + seq![
        gf(),
        gf(),
        gf(),
        gf(),
        gf(),
        g,
        Facts { fc: true, fx2: true, ..g },
        Facts { fc: true, fx2: true, ..gf() },
    ] + super::btreccert::rloop_f() + chg_f(1, hd()) + push_f(l, bd()) + seq![rs()]
}

// ---- JS7: what a pattern puts in the words ----

/// An end's template ([`end_insns`]) is `btlowered::lowered`: its
/// compares are with site ids (the closed site, `m0`, `l0 - 1`, `l0` and
/// its lookaround's site, each below the site count) and its push's
/// `movz` writes the closed site; no unit or count of the pattern is an
/// immediate.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_end_lowered(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        // BT-lbu-c: the group lemmas ask it.
        1 <= l.ncl <= 256,
        0 <= k < p.insts@.len(),
        super::btsim::inst_ok(p, l, k),
        own_n(p, l, k),
        nsites(l) <= 1023,
    ensures
        super::btlowered::lowered(end_insns(p, l, k, q), super::btlowered::cx(l)),
{
    reveal(super::btsim::inst_ok);
    let c = super::btlowered::cx(l);
    if super::btscs::own_s(p, l, k) {
        super::btscs::lemma_body_s_lowered(p, l, k, q);
        return;
    }
    if super::btvlb::own_v(p, l, k) {
        if p.insts@[k] is LookStart {
            assert(start_ok(p, l, k));
        } else {
            assert(end_ok(p, l, k));
        }
        super::btvlb::lemma_vbody_lowered(p, l, k, q);
        return;
    }
    if p.insts@[k] is LookStart {
        // A charge, then a group lookaround's start.
        lemma_start_n(p, k);
        crate::vm::spec_napl::lemma_look_n_apart(p, k);
        assert(super::btlowered::lowered(chg_insns(q, 1), c));
        super::btlowered::lemma_group(p, l, k, q + 2);
        super::btlowered::lemma_cat(chg_insns(q, 1), super::btsim::group_insns(p, l, k, q + 2), c);
        return;
    }
    assert(end_ok(p, l, k));
    // napl-g (#2137): a positive group lookaround's end.
    if p.insts@[k] is LookEnd && super::btnaplg::gend_at(p, l, k) {
        super::btnaplg::lemma_gend_lowered(l, q, l.site[l.dw[k]], l.heads[k + 1]);
        return;
    }
    reveal(scan_n_insns);
    let sc = scan_n_insns(q, l);
    assert(super::btlowered::lowered(sc, c));
    if p.insts@[k] is AtomicEnd {
        reveal(aend_insns);
        let next = l.heads[k + 1];
        let tl = seq![
            Insn::CmpImm { n: 9, imm: l.m0 as u32 },
            bc(q + 19, Cond::Lo, q + 1),
            Insn::CmpImm { n: 9, imm: (l.l0 - 1) as u32 },
            bc(q + 21, Cond::Hi, bail_pc()),
            b_to(q + 22, next),
        ];
        assert(aend_insns(q, l, next) == sc + tl);
        assert(super::btlowered::lowered(tl, c));
        super::btlowered::lemma_cat(sc, tl, c);
    } else {
        reveal(lend_insns);
        let ms = l.site[l.dw[k]];
        let next = l.heads[k + 1];
        let a = q + 26;
        let d = a + 10;
        let mid = seq![
            Insn::CmpImm { n: 9, imm: l.l0 as u32 },
            bc(q + 19, Cond::Lo, q + 1),
            Insn::CmpImm { n: 9, imm: ms as u32 },
            bc(q + 21, Cond::Ne, bail_pc()),
            Insn::FrLdr { t: 2, k: 1 },
            Insn::CmpX2X1,
            bc(q + 24, Cond::Hi, bail_pc()),
            Insn::LdrBlk { t: 15, k: B_ZERO },
        ];
        let rl = repush_loop(a, l, d);
        let ch = chg_insns(d, 1);
        let ps = push_insns(d + 2, csite(l), l);
        let tl = seq![b_to(d + 2 + push_len(l), next)];
        assert(lend_insns(q, l, ms, next) == sc + mid + rl + ch + ps + tl);
        assert(super::btlowered::lowered(mid, c));
        assert(super::btlowered::lowered(rl, c));
        assert(super::btlowered::lowered(ch, c));
        super::btlowered::lemma_push(d + 2, csite(l), l);
        assert(super::btlowered::lowered(tl, c));
        super::btlowered::lemma_cat(sc, mid, c);
        super::btlowered::lemma_cat(sc + mid, rl, c);
        super::btlowered::lemma_cat(sc + mid + rl, ch, c);
        super::btlowered::lemma_cat(sc + mid + rl + ch, ps, c);
        super::btlowered::lemma_cat(sc + mid + rl + ch + ps, tl, c);
    }
}


// ---- The flags rule ----

/// The scan at `q` ([`scan_n_insns`]) keeps the flags rule (`op::aflag_at`):
/// each `b.cond` follows its compare, and its branches go to its own pop
/// guards' `sub`s, to `q + 18` (given a [`lab`]) and to the bail exit.
/// Its first word and its loop heads' are `ldr` and `sub`s, each a
/// [`lab`].
pub(crate) proof fn lemma_scan_n_flags(is: Seq<Insn>, l: BtLay, q: int)
    requires
        super::btemit::flags::bx(is),
        at_code(is, q, scan_n_insns(q, l)),
        lab(is, q + 18),
        0 <= q,
    ensures
        aflags_in(is, q, q + 18),
        lab(is, q),
        lab(is, q + 1),
{
    reveal(scan_n_insns);
    let t = scan_n_insns(q, l);
    super::emit::flags::lemma_at(is, q, t, q);
    super::emit::flags::lemma_at(is, q, t, q + 1);
    super::emit::flags::lemma_at(is, q, t, q + 10);
    assert forall|x: int| q <= x < q + 18 implies #[trigger] aflag_at(is, x) by {
        super::emit::flags::lemma_at(is, q, t, x);
        lemma_br(x, q + 1);
        lemma_br(x, q + 10);
        lemma_br(x, q + 18);
        lemma_br(x, bail_pc());
    }
}

/// [`aend_insns`] at `q` keeps the flags rule, `next` a [`lab`].
#[verifier::spinoff_prover]
proof fn lemma_aend_flags(is: Seq<Insn>, l: BtLay, q: int, next: int)
    requires
        super::btemit::flags::bx(is),
        at_code(is, q, aend_insns(q, l, next)),
        lab(is, next),
        0 <= q,
    ensures
        aflags_in(is, q, q + aend_len()),
        lab(is, q),
{
    reveal(aend_insns);
    let sc = scan_n_insns(q, l);
    lemma_scan_n_len(q, l);
    let tl = seq![
        Insn::CmpImm { n: 9, imm: l.m0 as u32 },
        bc(q + 19, Cond::Lo, q + 1),
        Insn::CmpImm { n: 9, imm: (l.l0 - 1) as u32 },
        bc(q + 21, Cond::Hi, bail_pc()),
        b_to(q + 22, next),
    ];
    assert(aend_insns(q, l, next) == sc + tl);
    lemma_at_code_split(is, q, sc, tl);
    super::emit::flags::lemma_at(is, q + 18, tl, q + 18);
    lemma_scan_n_flags(is, l, q);
    assert forall|x: int| q + 18 <= x < q + 23 implies #[trigger] aflag_at(is, x) by {
        super::emit::flags::lemma_at(is, q + 18, tl, x);
        lemma_br(x, q + 1);
        lemma_br(x, bail_pc());
        lemma_br(x, next);
    }
    super::emit::flags::lemma_in_cat(is, q, q + 18, q + 23);
}

/// [`lend_insns`]'s words from `q + 18` to the repush loop: the site
/// checks, the position's load and bound, x15's load.
proof fn lemma_lmid_flags(is: Seq<Insn>, l: BtLay, q: int, ms: int)
    requires
        super::btemit::flags::bx(is),
        at_code(
            is,
            q + 18,
            seq![
                Insn::CmpImm { n: 9, imm: l.l0 as u32 },
                bc(q + 19, Cond::Lo, q + 1),
                Insn::CmpImm { n: 9, imm: ms as u32 },
                bc(q + 21, Cond::Ne, bail_pc()),
                Insn::FrLdr { t: 2, k: 1 },
                Insn::CmpX2X1,
                bc(q + 24, Cond::Hi, bail_pc()),
                Insn::LdrBlk { t: 15, k: B_ZERO },
            ],
        ),
        lab(is, q + 1),
        0 <= q,
        q + 26 <= is.len(),
    ensures
        aflags_in(is, q + 18, q + 26),
        lab(is, q + 18),
{
    let mid = seq![
        Insn::CmpImm { n: 9, imm: l.l0 as u32 },
        bc(q + 19, Cond::Lo, q + 1),
        Insn::CmpImm { n: 9, imm: ms as u32 },
        bc(q + 21, Cond::Ne, bail_pc()),
        Insn::FrLdr { t: 2, k: 1 },
        Insn::CmpX2X1,
        bc(q + 24, Cond::Hi, bail_pc()),
        Insn::LdrBlk { t: 15, k: B_ZERO },
    ];
    super::emit::flags::lemma_at(is, q + 18, mid, q + 18);
    assert forall|x: int| q + 18 <= x < q + 26 implies #[trigger] aflag_at(is, x) by {
        super::emit::flags::lemma_at(is, q + 18, mid, x);
        lemma_br(x, q + 1);
        lemma_br(x, bail_pc());
    }
}

/// [`lend_insns`] at `q` keeps the flags rule, `next` a [`lab`].
#[verifier::spinoff_prover]
proof fn lemma_lend_flags(is: Seq<Insn>, l: BtLay, q: int, ms: int, next: int)
    requires
        super::btemit::flags::bx(is),
        1 <= nv(l),
        at_code(is, q, lend_insns(q, l, ms, next)),
        lab(is, next),
        0 <= q,
    ensures
        aflags_in(is, q, q + lend_len(l)),
        lab(is, q),
{
    reveal(lend_insns);
    let a = q + 26;
    let d = a + 10;
    let sc = scan_n_insns(q, l);
    lemma_scan_n_len(q, l);
    let mid = seq![
        Insn::CmpImm { n: 9, imm: l.l0 as u32 },
        bc(q + 19, Cond::Lo, q + 1),
        Insn::CmpImm { n: 9, imm: ms as u32 },
        bc(q + 21, Cond::Ne, bail_pc()),
        Insn::FrLdr { t: 2, k: 1 },
        Insn::CmpX2X1,
        bc(q + 24, Cond::Hi, bail_pc()),
        Insn::LdrBlk { t: 15, k: B_ZERO },
    ];
    let rl = repush_loop(a, l, d);
    let ch = chg_insns(d, 1);
    let ps = push_insns(d + 2, csite(l), l);
    let tl = seq![b_to(d + 2 + push_len(l), next)];
    super::btrun::lemma_snap_len(0, nv(l));
    assert(ps.len() == push_len(l));
    assert(lend_insns(q, l, ms, next) == sc + mid + rl + ch + ps + tl);
    lemma_at_code_split(is, q, sc + mid + rl + ch + ps, tl);
    lemma_at_code_split(is, q, sc + mid + rl + ch, ps);
    lemma_at_code_split(is, q, sc + mid + rl, ch);
    lemma_at_code_split(is, q, sc + mid, rl);
    lemma_at_code_split(is, q, sc, mid);
    super::emit::flags::lemma_at(is, q + 18, mid, q + 18);
    assert(lab(is, q + 18));
    lemma_scan_n_flags(is, l, q);
    lemma_lmid_flags(is, l, q, ms);
    super::btemit::flags::lemma_chg(is, d, 1);
    super::emit::flags::lemma_at(is, d, ch, d);
    assert(lab(is, d));
    super::btemit::flags::lemma_rloop(is, l, a, d);
    super::btemit::flags::lemma_push(is, d + 2, csite(l), l);
    super::emit::flags::lemma_at(is, d + 2 + push_len(l), tl, d + 2 + push_len(l));
    lemma_br(d + 2 + push_len(l), next);
    assert(aflag_at(is, d + 2 + push_len(l)));
    super::emit::flags::lemma_in_cat(is, q, q + 18, a);
    super::emit::flags::lemma_in_cat(is, q, a, d);
    super::emit::flags::lemma_in_cat(is, q, d, d + 2);
    super::emit::flags::lemma_in_cat(is, q, d + 2, d + 2 + push_len(l));
    super::emit::flags::lemma_in_cat(is, q, d + 2 + push_len(l), d + 3 + push_len(l));
}

/// A non-atomic lookaround's `LookStart`'s template at `q`
/// ([`start_insns`]) keeps the flags rule: the charge, then a group
/// lookaround's start (`btemit::flags::lemma_group`).
#[verifier::spinoff_prover]
proof fn lemma_start_flags(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        // BT-vlb: a variable-length lookbehind's template is `btvlb`'s.
        !super::btvlb::own_v(p, l, k),
        // BT-scs: a scan_substring's is `btscs`'s.
        !super::btscs::own_s(p, l, k),
        // BT-lbu-c: the group lemmas ask it.
        1 <= l.ncl <= 256,
        super::btemit::flags::bctx(is, l),
        super::btsim::charges_ok(p, l),
        1 <= nv(l),
        0 <= k < p.insts@.len() == l.heads.len() == l.site.len() == l.dw.len() == l.chg.len(),
        super::btsim::inst_ok(p, l, k),
        own_n(p, l, k),
        p.insts@[k] is LookStart,
        at_code(is, q, end_insns(p, l, k, q)),
        lab(is, q + end_insns(p, l, k, q).len()),
    ensures
        aflags_in(is, q, q + end_insns(p, l, k, q).len()),
        lab(is, q),
{
    lemma_start_n(p, k);
    crate::vm::spec_napl::lemma_look_n_apart(p, k);
    let ch = chg_insns(q, 1);
    let g = super::btsim::group_insns(p, l, k, q + 2);
    assert(end_insns(p, l, k, q) == ch + g);
    lemma_at_code_split(is, q, ch, g);
    super::btemit::flags::lemma_chg(is, q, 1);
    super::btemit::flags::lemma_group(is, p, l, k, q + 2);
    super::emit::flags::lemma_in_cat(is, q, q + 2, q + 2 + g.len());
    super::emit::flags::lemma_at(is, q, ch, q);
}

/// An end's template at `q` ([`own_n`], [`end_insns`]) keeps the flags
/// rule: `btemit::flags::lemma_body`'s arm for it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_end_flags(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        // BT-lbu-c: the group lemmas ask it.
        1 <= l.ncl <= 256,
        super::btemit::flags::bctx(is, l),
        super::btsim::charges_ok(p, l),
        1 <= nv(l),
        0 <= k < p.insts@.len() == l.heads.len() == l.site.len() == l.dw.len() == l.chg.len(),
        super::btsim::inst_ok(p, l, k),
        own_n(p, l, k),
        at_code(is, q, end_insns(p, l, k, q)),
        lab(is, q + end_insns(p, l, k, q).len()),
    ensures
        aflags_in(is, q, q + end_insns(p, l, k, q).len()),
        lab(is, q),
{
    reveal(super::btsim::inst_ok);
    reveal(super::btsim::charges_ok);
    lemma_end_len(p, l, k, q);
    if super::btscs::own_s(p, l, k) {
        // BT-scs: a scan_substring's start or end, on at the next head.
        assert(super::btscs::scs_ok(p, l, k));
        assert(k + 1 < p.insts@.len());
        assert(0 <= l.chg[k + 1]);
        assert(l.chg[k + 1] > 0);
        assert(lab(is, l.heads[k + 1]));
        super::btscs::lemma_body_s_flags(is, p, l, k, q);
        return;
    }
    if super::btvlb::own_v(p, l, k) {
        if p.insts@[k] is LookStart {
            assert(start_ok(p, l, k));
        } else {
            assert(end_ok(p, l, k));
        }
        assert(k + 1 < p.insts@.len());
        assert(0 <= l.chg[k + 1]);
        assert(l.chg[k + 1] > 0);
        if let Inst::LookStart { end, .. } = p.insts@[k] {
            assert(super::btsim::goes_to(p.insts@[k], k, end as int + 1));
            assert(l.chg[end as int + 1] > 0);
        }
        super::btvlb::lemma_vbody_flags(is, p, l, k, q);
        return;
    }
    if p.insts@[k] is LookStart {
        lemma_start_flags(is, p, l, k, q);
        return;
    }
    assert(end_ok(p, l, k));
    assert(0 <= l.chg[k + 1]);
    assert(l.chg[k + 1] > 0);
    let next = l.heads[k + 1];
    assert(lab(is, next));
    if p.insts@[k] is AtomicEnd {
        lemma_aend_flags(is, l, q, next);
    } else if super::btnaplg::gend_at(p, l, k) {
        super::btnaplg::lemma_gend_flags(is, l, q, l.site[l.dw[k]], next);
    } else {
        lemma_lend_flags(is, l, q, l.site[l.dw[k]], next);
    }
}

// ---- JS3': the scan (the native side, for #1841) ----

/// `n` frames popped, as x14 counts them from the zero word: `-n` modulo
/// 2^64.
pub(crate) open spec fn negw(n: int) -> int {
    if n == 0 {
        0
    } else {
        m64() - n
    }
}

/// One more frame popped: `sub x14, x14, #1` from [`negw`].
pub(crate) proof fn lemma_negw_step(n: int)
    requires
        0 <= n < 0x1000_0000_0000_0000,
    ensures
        (negw(n) - 1) % m64() == negw(n + 1),
        0 <= negw(n) < m64(),
{
    if n == 0 {
        assert((0 - 1) % m64() == m64() - 1) by (compute);
    } else {
        vstd::arithmetic::div_mod::lemma_small_mod((m64() - n - 1) as nat, m64() as nat);
    }
}

/// A frame's site tells a closed frame (the closed site) from any other,
/// and of any other whether the scans pass over it: below the marks'
/// sites no mark, below the lookarounds' no lookaround's (BT-group's
/// `btgroup::lemma_site_mark`, in a layout with the flag). A closed
/// frame holds its mark's index and its span's count.
pub(crate) proof fn lemma_site_n(fr: Seq<int>, b: int, p: Program<u8>, l: BtLay, ch: ChoiceC)
    requires
        frame_enc(fr, b, p, l, ch),
        l.napl,
        csite_ok(p, l),
        super::btsim::marks_ok(p, l),
        forall|s: int| 0 <= s < nsites(l) ==> 0 <= #[trigger] l.sitek[s] < p.insts@.len(),
    ensures
        0 <= fr[b] < nsites(l),
        (fr[b] == csite(l)) == crate::vm::spec_napl::is_closed(ch),
        crate::vm::spec_napl::is_closed(ch) ==> 0 <= snap(ch).pos < b / fw_l(l) && fr[b + 2] == m64() - (b / fw_l(l)
            - snap(ch).pos),
        !crate::vm::spec_napl::is_closed(ch) ==> {
            &&& (fr[b] >= l.m0) == (ch is Mark && !super::btscs::rs_fr(l, ch))
            &&& (fr[b] >= l.l0) == (ch matches ChoiceC::Mark(_, k) && k is Look && !super::btscs::rs_fr(l, ch))
            &&& fr[b] < l.m0 ==> passed(ch, false) && passed(ch, true)
            &&& fr[b] < l.l0 ==> passed(ch, true)
            &&& !super::btscs::rs_fr(l, ch) ==> (ch matches ChoiceC::Mark(y, _) ==> y.pc == l.sitek[fr[b]])
            // BT-scs: a restore frame's site is the restore one, below the marks'.
            &&& super::btscs::rs_fr(l, ch) ==> fr[b] == super::btscs::rsite(l)
        },
{
    // BT-scs: a scan_substring's mark (`btscs::scs_mark`) needs the flags.
    reveal(super::btscs::scs_mark);
    let s = fr[b];
    let k = l.sitek[s];
    assert(0 <= s < nsites(l));
    assert((s >= l.m0) == (p.insts@[k] is AtomicStart || p.insts@[k] is LookStart));
    assert((s >= l.l0) == (p.insts@[k] is LookStart));
    if crate::vm::spec_napl::is_closed(ch) {
        assert(super::btnapl::closed_fr(l, ch));
    } else {
        assert(!closed_fr(l, ch));
        match ch {
            ChoiceC::Mark(y, kind) => {
                if super::btscs::rs_fr(l, ch) {
                    // BT-scs: a restore frame, at the restore site.
                    assert(s == super::btscs::rsite(l));
                } else if kind is Look {
                    if super::btvlb::vlb_at(p, y.pc) {
                        super::btvlb::lemma_vlb_at(p, y.pc);
                    } else if napl_at(p, l, y.pc) {
                        crate::vm::spec_napl::lemma_look_n_apart(p, y.pc);
                    }
                    assert(p.insts@[k] is LookStart);
                }
            },
            // BT-vlb: no retry frame in a flagged layout.
            ChoiceC::Rep(y, aux) => {
                if y.pc < 0 {
                    assert(super::btvlb::retry_enc(fr, b, p, l, y, aux));
                }
            },
            _ => {},
        }
        assert(s != csite(l));
    }
}

/// The scan's inner loop at `q + 10` ([`scan_n_insns`]): `cnt` frames
/// popped (x11 counting up from `-cnt` to 0), on at `q + 17`, x14 counting
/// them.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_skip_n(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    st: Seq<ChoiceC>,
    q: int,
    i: int,
    cnt: int,
) -> (r: (nat, Bm))
    requires
        at_code(is, q, scan_n_insns(q, l)),
        c.m.pc == q + 10,
        place(q + 10),
        place(q + 17),
        place(bail_pc()),
        regs_ok(c.m),
        1 <= nv(l) <= super::btenc::MAX_VARS,
        1 <= cnt <= i <= st.len(),
        st.len() < 0x1000_0000_0000_0000,
        c.m.x[6] == mem.frames + 8 * (i * fw_l(l)),
        c.m.x[4] == mem.frames,
        0x10000 <= mem.frames,
        mem.frames + 8 * (st.len() * fw_l(l)) < m64(),
        c.m.x[11] == m64() - cnt,
        c.m.x[14] == negw(st.len() - i),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.blk == c.blk && r.1.fr == c.fr && r.1.v == c.v,
        regs_ok(r.1.m),
        forall|x: int| 0 <= x < 32 && x != 6 && x != 11 && x != 14 && x != 16 ==> #[trigger] r.1.m.x[x] == c.m.x[x],
        r.1.m.pc == q + 17,
        r.1.m.x[6] == mem.frames + 8 * ((i - cnt) * fw_l(l)),
        r.1.m.x[14] == negw(st.len() - (i - cnt)),
        // BT-scs: nothing loaded from the subject.
        super::btscs::ld_free(is, c, mem, r.0),
    decreases cnt,
{
    reveal(scan_n_insns);
    let ts = scan_n_insns(q, l);
    let fw = fw_l(l);
    let fs = fsb_l(l);
    let n = st.len() as int;
    lemma_fw(l, i);
    lemma_fw(l, n);
    assert(i * fw <= n * fw) by (nonlinear_arith)
        requires
            i <= n,
            fw >= 1,
    ;
    let x6 = c.m.x[6];
    super::btrun::lemma_at(is, q, ts, 10);
    super::btrecrun::lemma_s_subw(is, c, mem, 16, 6, fs as u32);
    let c1 = exec_b(is, c, mem, 1)->0;
    assert(x6 - fs >= mem.frames);
    vstd::arithmetic::div_mod::lemma_small_mod((x6 - fs) as nat, m64() as nat);
    super::btrun::lemma_at(is, q, ts, 11);
    super::btrun::lemma_s_cmpreg(is, c1, mem, 16, 4);
    let c2 = exec_b(is, c1, mem, 1)->0;
    super::btrun::lemma_at(is, q, ts, 12);
    super::btrun::lemma_s_bc(is, c2, mem, Cond::Lo, bail_pc());
    let c3 = exec_b(is, c2, mem, 1)->0;
    assert(c3.m.pc == q + 13);
    super::btrun::lemma_at(is, q, ts, 13);
    super::btgroup::lemma_s_mov616(is, c3, mem);
    let c4 = exec_b(is, c3, mem, 1)->0;
    super::btrun::lemma_at(is, q, ts, 14);
    super::btrecrun::lemma_s_subw(is, c4, mem, 14, 14, 1);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_negw_step(n - i);
    super::btrun::lemma_at(is, q, ts, 15);
    super::btref::lemma_s_addimm(is, c5, mem, 11, 11, 1);
    let c6 = exec_b(is, c5, mem, 1)->0;
    if cnt == 1 {
        assert((m64() - 1 + 1) % m64() == 0) by (compute);
    } else {
        vstd::arithmetic::div_mod::lemma_small_mod((m64() - cnt + 1) as nat, m64() as nat);
    }
    super::btrun::lemma_at(is, q, ts, 16);
    super::btrep::lemma_s_cbx(is, c6, mem, 11, true, q + 10);
    let c7 = exec_b(is, c6, mem, 1)->0;
    super::btrun::lemma_then(is, c, c1, c2, mem, 1, 1);
    super::btrun::lemma_then(is, c, c2, c3, mem, 2, 1);
    super::btrun::lemma_then(is, c, c3, c4, mem, 3, 1);
    super::btrun::lemma_then(is, c, c4, c5, mem, 4, 1);
    super::btrun::lemma_then(is, c, c5, c6, mem, 5, 1);
    super::btrun::lemma_then(is, c, c6, c7, mem, 6, 1);
    assert(c4.m.x[6] == mem.frames + 8 * ((i - 1) * fw));
    // BT-scs: nothing loaded from the subject.
    super::btscs::lemma_ld_one(is, c, mem);
    super::btscs::lemma_ld_more(is, c, mem, 1, c1);
    super::btscs::lemma_ld_more(is, c, mem, 2, c2);
    super::btscs::lemma_ld_more(is, c, mem, 3, c3);
    super::btscs::lemma_ld_more(is, c, mem, 4, c4);
    super::btscs::lemma_ld_more(is, c, mem, 5, c5);
    super::btscs::lemma_ld_more(is, c, mem, 6, c6);
    if cnt == 1 {
        assert(c7.m.pc == q + 17);
        (7, c7)
    } else {
        assert(c7.m.pc == q + 10);
        assert(c7.m.x[11] == m64() - (cnt - 1));
        let r = lemma_skip_n(is, c7, mem, p, l, st, q, i - 1, cnt - 1);
        super::btrun::lemma_then(is, c, c7, r.1, mem, 7, r.0);
        super::btscs::lemma_ld_then(is, c, c7, mem, 7, r.0);
        (7 + r.0, r.1)
    }
}

/// What the scan's round reads of the stack `st`: its frames, every word
/// a 64-bit value, the layout's sites in a layout with the flag.
pub(crate) open spec fn sframes(fr: Seq<int>, p: Program<u8>, l: BtLay, st: Seq<ChoiceC>) -> bool {
    &&& super::btnative::stack_enc(fr, p, l, st)
    &&& forall|w: int| 0 <= w < fr.len() ==> 0 <= #[trigger] fr[w] < m64()
    &&& l.napl
    &&& csite_ok(p, l)
    &&& super::btsim::marks_ok(p, l)
    &&& forall|s: int| 0 <= s < nsites(l) ==> 0 <= #[trigger] l.sitek[s] < p.insts@.len()
    &&& nsites(l) <= 1023
    &&& 1 <= nv(l) <= super::btenc::MAX_VARS
    &&& st.len() < 0x1000_0000_0000_0000
}

/// One round of the scan from its loop head at `q + 1` over the frames
/// `0..i` of `st` ([`scan_n_insns`]): with no frame left, the bail exit;
/// a closed frame on top, its span popped whole and back at the loop
/// head at its mark's index, where `spec_napl::top_open` goes on
/// (`closes_c`); any other frame popped and its site in x9, at `q + 18`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_round_n(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    st: Seq<ChoiceC>,
    q: int,
    i: int,
) -> (r: (nat, Bm, int))
    requires
        at_code(is, q, scan_n_insns(q, l)),
        c.m.pc == q + 1,
        place(q + 1),
        place(q + 18),
        place(bail_pc()),
        regs_ok(c.m),
        sframes(c.fr, p, l, st),
        0 <= i <= st.len(),
        c.m.x[6] == mem.frames + 8 * (i * fw_l(l)),
        c.m.x[4] == mem.frames,
        0x10000 <= mem.frames,
        mem.frames + 8 * (st.len() * fw_l(l)) < m64(),
        c.m.x[14] == negw(st.len() - i),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        r.1.blk == c.blk && r.1.fr == c.fr && r.1.v == c.v,
        regs_ok(r.1.m),
        forall|x: int|
            0 <= x < 32 && x != 6 && x != 9 && x != 11 && x != 14 && x != 16 ==> #[trigger] r.1.m.x[x] == c.m.x[x],
        // BT-scs: nothing loaded from the subject.
        super::btscs::ld_free(is, c, mem, r.0),
        (r.1.m.pc == bail_pc() && i == 0) || ({
            let t = r.2;
            &&& r.1.m.pc == q + 1
            &&& 0 <= t < i - 1
            &&& crate::vm::spec_napl::is_closed(st[i - 1])
            &&& t == snap(st[i - 1]).pos
            &&& r.1.m.x[6] == mem.frames + 8 * (t * fw_l(l))
            &&& r.1.m.x[14] == negw(st.len() - t)
            &&& forall|look: bool|
                #[trigger] crate::vm::spec_napl::top_open(st.subrange(0, i), look)
                    == crate::vm::spec_napl::top_open(st.subrange(0, t), look)
        }) || ({
            &&& r.1.m.pc == q + 18
            &&& r.2 == i - 1
            &&& 1 <= i
            &&& !crate::vm::spec_napl::is_closed(st[i - 1])
            &&& r.1.m.x[6] == mem.frames + 8 * ((i - 1) * fw_l(l))
            &&& r.1.m.x[16] == r.1.m.x[6]
            &&& r.1.m.x[9] == c.fr[(i - 1) * fw_l(l)]
            &&& r.1.m.x[9] != csite(l)
            &&& r.1.m.x[14] == negw(st.len() - (i - 1))
        }),
{
    reveal(scan_n_insns);
    let ts = scan_n_insns(q, l);
    let fw = fw_l(l);
    let fs = fsb_l(l);
    let n = st.len() as int;
    lemma_fw(l, i);
    lemma_fw(l, n);
    let x6 = c.m.x[6];
    super::btrun::lemma_at(is, q, ts, 1);
    super::btrecrun::lemma_s_subw(is, c, mem, 16, 6, fs as u32);
    let c1 = exec_b(is, c, mem, 1)->0;
    super::btrun::lemma_at(is, q, ts, 2);
    super::btrun::lemma_s_cmpreg(is, c1, mem, 16, 4);
    let c2 = exec_b(is, c1, mem, 1)->0;
    super::btrun::lemma_at(is, q, ts, 3);
    super::btrun::lemma_s_bc(is, c2, mem, Cond::Lo, bail_pc());
    let c3 = exec_b(is, c2, mem, 1)->0;
    super::btrun::lemma_then(is, c, c1, c2, mem, 1, 1);
    super::btrun::lemma_then(is, c, c2, c3, mem, 2, 1);
    assert(fs < 0x10000);
    vstd::arithmetic::div_mod::lemma_small_mod((x6 - fs) as nat, m64() as nat);
    // BT-scs: nothing loaded from the subject.
    super::btscs::lemma_ld_one(is, c, mem);
    super::btscs::lemma_ld_more(is, c, mem, 1, c1);
    super::btscs::lemma_ld_more(is, c, mem, 2, c2);
    if i == 0 {
        assert(c3.m.pc == bail_pc());
        return (3, c3, 0);
    }
    let b = (i - 1) * fw;
    assert(x6 - fs == mem.frames + 8 * b);
    assert(c3.m.pc == q + 4);
    assert(frame_enc(c.fr, b, p, l, st[i - 1]));
    lemma_site_n(c.fr, b, p, l, st[i - 1]);
    super::btrun::lemma_at(is, q, ts, 4);
    super::btgroup::lemma_s_mov616(is, c3, mem);
    let c4 = exec_b(is, c3, mem, 1)->0;
    super::btrun::lemma_at(is, q, ts, 5);
    super::btrecrun::lemma_s_subw(is, c4, mem, 14, 14, 1);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_negw_step(n - i);
    super::btrun::lemma_at(is, q, ts, 6);
    super::btrun::lemma_s_frldr(is, c5, mem, 9, 0, b);
    let c6 = exec_b(is, c5, mem, 1)->0;
    let s = c.fr[b];
    super::btrun::lemma_at(is, q, ts, 7);
    super::btrun::lemma_s_cmp9(is, c6, mem, csite(l) as u32);
    let c7 = exec_b(is, c6, mem, 1)->0;
    super::btrun::lemma_at(is, q, ts, 8);
    super::btrun::lemma_s_bc(is, c7, mem, Cond::Ne, q + 18);
    let c8 = exec_b(is, c7, mem, 1)->0;
    super::btrun::lemma_then(is, c, c3, c4, mem, 3, 1);
    super::btrun::lemma_then(is, c, c4, c5, mem, 4, 1);
    super::btrun::lemma_then(is, c, c5, c6, mem, 5, 1);
    super::btrun::lemma_then(is, c, c6, c7, mem, 6, 1);
    super::btrun::lemma_then(is, c, c7, c8, mem, 7, 1);
    super::btscs::lemma_ld_more(is, c, mem, 3, c3);
    super::btscs::lemma_ld_more(is, c, mem, 4, c4);
    super::btscs::lemma_ld_more(is, c, mem, 5, c5);
    super::btscs::lemma_ld_more(is, c, mem, 6, c6);
    super::btscs::lemma_ld_more(is, c, mem, 7, c7);
    if s != csite(l) {
        assert(c8.m.pc == q + 18);
        return (8, c8, i - 1);
    }
    // A closed frame: its span's count into x11, the inner loop, on to the
    // loop head.
    assert(c8.m.pc == q + 9);
    let ch = st[i - 1];
    let t = snap(ch).pos;
    assert(b / fw == i - 1) by {
        vstd::arithmetic::div_mod::lemma_div_by_multiple(i - 1, fw);
    }
    super::btrun::lemma_at(is, q, ts, 9);
    assert(0 <= b + 2 < c.fr.len());
    super::btrun::lemma_s_frldr(is, c8, mem, 11, 2, b);
    let c9 = exec_b(is, c8, mem, 1)->0;
    super::btrun::lemma_then(is, c, c8, c9, mem, 8, 1);
    assert(c9.m.x[11] == m64() - ((i - 1) - t));
    let (j2, c10) = lemma_skip_n(is, c9, mem, p, l, st, q, i - 1, (i - 1) - t);
    super::btrun::lemma_then(is, c, c9, c10, mem, 9, j2);
    super::btrun::lemma_at(is, q, ts, 17);
    super::btrun::lemma_s_b(is, c10, mem, q + 1);
    let c11 = exec_b(is, c10, mem, 1)->0;
    super::btrun::lemma_then(is, c, c10, c11, mem, 9 + j2, 1);
    super::btscs::lemma_ld_more(is, c, mem, 8, c8);
    super::btscs::lemma_ld_then(is, c, c9, mem, 9, j2);
    super::btscs::lemma_ld_more(is, c, mem, 9 + j2, c10);
    // `top_open` skips the closed span (`closes_c`).
    let sub = st.subrange(0, i);
    assert(sub.last() == ch);
    assert(sub.subrange(0, t) =~= st.subrange(0, t));
    assert forall|look: bool|
        #[trigger] crate::vm::spec_napl::top_open(st.subrange(0, i), look) == crate::vm::spec_napl::top_open(
            st.subrange(0, t),
            look,
        ) by {
        assert(crate::vm::spec_napl::closes_c(sub));
    }
    (10 + j2, c11, t)
}

/// `spec_napl::top_open` past a frame it neither skips nor stops at: a
/// frame that is no closed marker and that it passes over.
proof fn lemma_top_open_pass(st: Seq<ChoiceC>, i: int, look: bool)
    requires
        1 <= i <= st.len(),
        !crate::vm::spec_napl::is_closed(st[i - 1]),
        passed(st[i - 1], look),
    ensures
        crate::vm::spec_napl::top_open(st.subrange(0, i), look) == crate::vm::spec_napl::top_open(
            st.subrange(0, i - 1),
            look,
        ),
{
    let sub = st.subrange(0, i);
    assert(sub.last() == st[i - 1]);
    assert(sub.drop_last() =~= st.subrange(0, i - 1));
    assert(!crate::vm::spec_napl::closes_c(sub));
}

/// `spec_napl::top_open` at a frame it stops at: no closed marker, not
/// passed over.
proof fn lemma_top_open_stop(st: Seq<ChoiceC>, i: int, look: bool)
    requires
        1 <= i <= st.len(),
        !crate::vm::spec_napl::is_closed(st[i - 1]),
        !passed(st[i - 1], look),
    ensures
        crate::vm::spec_napl::top_open(st.subrange(0, i), look) == i - 1,
{
    let sub = st.subrange(0, i);
    assert(sub.last() == st[i - 1]);
    assert(!crate::vm::spec_napl::closes_c(sub));
}

/// [`lend_insns`]' site checks after its scan, at `q + 18`: a frame below
/// the lookarounds' marks' sites to the scan's next round, another
/// lookaround's mark (site not `ms`) to the bail exit. BT-scs's end
/// (`btscs::send_insns`) has them after its scan too.
pub(crate) open spec fn lmid_insns(q: int, l: BtLay, ms: int) -> Seq<Insn> {
    seq![
        Insn::CmpImm { n: 9, imm: l.l0 as u32 },
        bc(q + 19, Cond::Lo, q + 1),
        Insn::CmpImm { n: 9, imm: ms as u32 },
        bc(q + 21, Cond::Ne, bail_pc()),
    ]
}

/// A `LookEnd`'s scan ([`lend_insns`]) over the frames `0..i` of `st`
/// from its loop head at `q + 1`: [`lemma_nscan`]'s.
pub(crate) proof fn lemma_lscan(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    st: Seq<ChoiceC>,
    q: int,
    i: int,
    ms: int,
    next: int,
) -> (r: (nat, Bm, int))
    requires
        at_code(is, q, lend_insns(q, l, ms, next)),
        8 <= q,
        c.m.pc == q + 1,
        place(q + 1),
        place(q + 18),
        place(q + 22),
        place(bail_pc()),
        regs_ok(c.m),
        sframes(c.fr, p, l, st),
        0 <= l.l0 < 0x100,
        0 <= ms < 0x400,
        0 <= i <= st.len(),
        c.m.x[6] == mem.frames + 8 * (i * fw_l(l)),
        c.m.x[4] == mem.frames,
        0x10000 <= mem.frames,
        mem.frames + 8 * (st.len() * fw_l(l)) < m64(),
        c.m.x[14] == negw(st.len() - i),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.blk == c.blk && r.1.fr == c.fr && r.1.v == c.v,
        regs_ok(r.1.m),
        forall|x: int|
            0 <= x < 32 && x != 6 && x != 9 && x != 11 && x != 14 && x != 16 ==> #[trigger] r.1.m.x[x] == c.m.x[x],
        ({
            let t = crate::vm::spec_napl::top_open(st.subrange(0, i), true);
            &&& r.1.m.pc == bail_pc() ==> t == -1 || c.fr[t * fw_l(l)] != ms
            &&& r.1.m.pc != bail_pc() ==> {
                &&& r.1.m.pc == q + 22
                &&& r.2 == t
                &&& 0 <= t < i
                &&& c.fr[t * fw_l(l)] == ms
                &&& r.1.m.x[6] == mem.frames + 8 * (t * fw_l(l))
                &&& r.1.m.x[16] == r.1.m.x[6]
                &&& r.1.m.x[14] == negw(st.len() - t)
            }
        }),
{
    reveal(lend_insns);
    let sc = scan_n_insns(q, l);
    lemma_scan_n_len(q, l);
    let t0 = lend_insns(q, l, ms, next);
    assert(t0.subrange(0, 18) =~= sc);
    assert(t0.subrange(18, 22) =~= lmid_insns(q, l, ms));
    super::emit::flags::lemma_at_sub(is, q, t0, 0, sc);
    super::emit::flags::lemma_at_sub(is, q, t0, 18, lmid_insns(q, l, ms));
    lemma_nscan(is, c, mem, p, l, st, q, i, ms)
}

/// A lookaround's end's scan ([`scan_n_insns`] at `q`, then
/// [`lmid_insns`]) over the frames `0..i` of `st` from its loop head at
/// `q + 1`: `spec_napl::top_open(.., true)`'s search. At the bail exit
/// when it finds no mark or a mark of another lookaround (site not `ms`);
/// else at `q + 22` popped down to the mark it finds, of site `ms`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_nscan(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    st: Seq<ChoiceC>,
    q: int,
    i: int,
    ms: int,
) -> (r: (nat, Bm, int))
    requires
        at_code(is, q, scan_n_insns(q, l)),
        at_code(is, q + 18, lmid_insns(q, l, ms)),
        8 <= q,
        c.m.pc == q + 1,
        place(q + 1),
        place(q + 18),
        place(q + 22),
        place(bail_pc()),
        regs_ok(c.m),
        sframes(c.fr, p, l, st),
        0 <= l.l0 < 0x100,
        0 <= ms < 0x400,
        0 <= i <= st.len(),
        c.m.x[6] == mem.frames + 8 * (i * fw_l(l)),
        c.m.x[4] == mem.frames,
        0x10000 <= mem.frames,
        mem.frames + 8 * (st.len() * fw_l(l)) < m64(),
        c.m.x[14] == negw(st.len() - i),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.blk == c.blk && r.1.fr == c.fr && r.1.v == c.v,
        regs_ok(r.1.m),
        forall|x: int|
            0 <= x < 32 && x != 6 && x != 9 && x != 11 && x != 14 && x != 16 ==> #[trigger] r.1.m.x[x] == c.m.x[x],
        ({
            let t = crate::vm::spec_napl::top_open(st.subrange(0, i), true);
            &&& r.1.m.pc == bail_pc() ==> t == -1 || c.fr[t * fw_l(l)] != ms
            &&& r.1.m.pc != bail_pc() ==> {
                &&& r.1.m.pc == q + 22
                &&& r.2 == t
                &&& 0 <= t < i
                &&& c.fr[t * fw_l(l)] == ms
                &&& r.1.m.x[6] == mem.frames + 8 * (t * fw_l(l))
                &&& r.1.m.x[16] == r.1.m.x[6]
                &&& r.1.m.x[14] == negw(st.len() - t)
            }
        }),
        // BT-scs: nothing loaded from the subject.
        super::btscs::ld_free(is, c, mem, r.0),
    decreases i,
{
    lemma_scan_n_len(q, l);
    let mid = lmid_insns(q, l, ms);
    let (j1, c1, k1) = lemma_round_n(is, c, mem, p, l, st, q, i);
    if c1.m.pc == bail_pc() {
        assert(st.subrange(0, i).len() == 0);
        return (j1, c1, -1);
    }
    let fw = fw_l(l);
    lemma_fw(l, i);
    if c1.m.pc == q + 1 {
        // A closed span popped: on from its mark's index.
        let r = lemma_nscan(is, c1, mem, p, l, st, q, k1, ms);
        super::btrun::lemma_then(is, c, c1, r.1, mem, j1, r.0);
        super::btscs::lemma_ld_then(is, c, c1, mem, j1, r.0);
        assert(crate::vm::spec_napl::top_open(st.subrange(0, i), true) == crate::vm::spec_napl::top_open(
            st.subrange(0, k1),
            true,
        ));
        return (j1 + r.0, r.1, r.2);
    }
    // Another frame, its site in x9.
    let b = (i - 1) * fw;
    assert(frame_enc(c.fr, b, p, l, st[i - 1]));
    lemma_site_n(c.fr, b, p, l, st[i - 1]);
    let s = c.fr[b];
    assert(c1.m.x[9] == s && s < 0x400);
    super::btrun::lemma_at(is, q + 18, mid, 0);
    super::btrun::lemma_s_cmp9(is, c1, mem, l.l0 as u32);
    let c2 = exec_b(is, c1, mem, 1)->0;
    super::btrun::lemma_at(is, q + 18, mid, 1);
    super::btrun::lemma_s_bc(is, c2, mem, Cond::Lo, q + 1);
    let c3 = exec_b(is, c2, mem, 1)->0;
    super::btrun::lemma_then(is, c, c1, c2, mem, j1, 1);
    super::btrun::lemma_then(is, c, c2, c3, mem, j1 + 1, 1);
    super::btscs::lemma_ld_more(is, c, mem, j1, c1);
    super::btscs::lemma_ld_more(is, c, mem, j1 + 1, c2);
    if s < l.l0 {
        // Passed over (no lookaround's mark): on below it.
        assert(c3.m.pc == q + 1);
        lemma_top_open_pass(st, i, true);
        let r = lemma_nscan(is, c3, mem, p, l, st, q, i - 1, ms);
        super::btrun::lemma_then(is, c, c3, r.1, mem, j1 + 2, r.0);
        super::btscs::lemma_ld_then(is, c, c3, mem, j1 + 2, r.0);
        return (j1 + 2 + r.0, r.1, r.2);
    }
    // A lookaround's mark: `top_open` stops here; its site checked.
    assert(c3.m.pc == q + 20);
    lemma_top_open_stop(st, i, true);
    super::btrun::lemma_at(is, q + 18, mid, 2);
    super::btrun::lemma_s_cmp9(is, c3, mem, ms as u32);
    let c4 = exec_b(is, c3, mem, 1)->0;
    super::btrun::lemma_at(is, q + 18, mid, 3);
    super::btrun::lemma_s_bc(is, c4, mem, Cond::Ne, bail_pc());
    let c5 = exec_b(is, c4, mem, 1)->0;
    super::btrun::lemma_then(is, c, c3, c4, mem, j1 + 2, 1);
    super::btrun::lemma_then(is, c, c4, c5, mem, j1 + 3, 1);
    super::btscs::lemma_ld_more(is, c, mem, j1 + 2, c3);
    super::btscs::lemma_ld_more(is, c, mem, j1 + 3, c4);
    (j1 + 4, c5, i - 1)
}

/// An `AtomicEnd`'s scan in a flagged layout ([`aend_insns`]) over the
/// frames `0..i` of `st` from its loop head at `q + 1`:
/// `spec_napl::top_open(.., false)`'s search. At the bail exit when it
/// finds no mark or a lookaround's; else at `q + 22` popped down to the
/// atomic group's mark it finds.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_ascan(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    st: Seq<ChoiceC>,
    q: int,
    i: int,
    next: int,
) -> (r: (nat, Bm, int))
    requires
        at_code(is, q, aend_insns(q, l, next)),
        8 <= q,
        c.m.pc == q + 1,
        place(q + 1),
        place(q + 18),
        place(q + 22),
        place(bail_pc()),
        regs_ok(c.m),
        sframes(c.fr, p, l, st),
        0 <= l.m0 < l.l0 < 0x100,
        0 <= i <= st.len(),
        c.m.x[6] == mem.frames + 8 * (i * fw_l(l)),
        c.m.x[4] == mem.frames,
        0x10000 <= mem.frames,
        mem.frames + 8 * (st.len() * fw_l(l)) < m64(),
        c.m.x[14] == negw(st.len() - i),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.blk == c.blk && r.1.fr == c.fr && r.1.v == c.v,
        regs_ok(r.1.m),
        forall|x: int|
            0 <= x < 32 && x != 6 && x != 9 && x != 11 && x != 14 && x != 16 ==> #[trigger] r.1.m.x[x] == c.m.x[x],
        ({
            let t = crate::vm::spec_napl::top_open(st.subrange(0, i), false);
            &&& r.1.m.pc == bail_pc() ==> t == -1 || !(st[t] matches ChoiceC::Mark(_, k) && k is Atomic)
            &&& r.1.m.pc != bail_pc() ==> {
                &&& r.1.m.pc == q + 22
                &&& r.2 == t
                &&& 0 <= t < i
                &&& st[t] matches ChoiceC::Mark(_, k) && k is Atomic
                &&& r.1.m.x[6] == mem.frames + 8 * (t * fw_l(l))
            }
        }),
    decreases i,
{
    reveal(aend_insns);
    let sc = scan_n_insns(q, l);
    lemma_scan_n_len(q, l);
    let tl = seq![
        Insn::CmpImm { n: 9, imm: l.m0 as u32 },
        bc(q + 19, Cond::Lo, q + 1),
        Insn::CmpImm { n: 9, imm: (l.l0 - 1) as u32 },
        bc(q + 21, Cond::Hi, bail_pc()),
        b_to(q + 22, next),
    ];
    assert(aend_insns(q, l, next) == sc + tl);
    lemma_at_code_split(is, q, sc, tl);
    let (j1, c1, k1) = lemma_round_n(is, c, mem, p, l, st, q, i);
    if c1.m.pc == bail_pc() {
        assert(st.subrange(0, i).len() == 0);
        return (j1, c1, -1);
    }
    let fw = fw_l(l);
    lemma_fw(l, i);
    if c1.m.pc == q + 1 {
        // A closed span popped: on from its mark's index.
        let r = lemma_ascan(is, c1, mem, p, l, st, q, k1, next);
        super::btrun::lemma_then(is, c, c1, r.1, mem, j1, r.0);
        assert(crate::vm::spec_napl::top_open(st.subrange(0, i), false) == crate::vm::spec_napl::top_open(
            st.subrange(0, k1),
            false,
        ));
        let t = crate::vm::spec_napl::top_open(st.subrange(0, k1), false);
        crate::vm::spec_napl::lemma_top_open(st.subrange(0, k1), false);
        if t >= 0 {
            assert(st.subrange(0, k1)[t] == st[t]);
        }
        return (j1 + r.0, r.1, r.2);
    }
    // Another frame, its site in x9.
    let b = (i - 1) * fw;
    assert(frame_enc(c.fr, b, p, l, st[i - 1]));
    lemma_site_n(c.fr, b, p, l, st[i - 1]);
    let s = c.fr[b];
    assert(c1.m.x[9] == s && s < 0x400);
    super::btrun::lemma_at(is, q + 18, tl, 0);
    super::btrun::lemma_s_cmp9(is, c1, mem, l.m0 as u32);
    let c2 = exec_b(is, c1, mem, 1)->0;
    super::btrun::lemma_at(is, q + 18, tl, 1);
    super::btrun::lemma_s_bc(is, c2, mem, Cond::Lo, q + 1);
    let c3 = exec_b(is, c2, mem, 1)->0;
    super::btrun::lemma_then(is, c, c1, c2, mem, j1, 1);
    super::btrun::lemma_then(is, c, c2, c3, mem, j1 + 1, 1);
    if s < l.m0 {
        // Passed over (no mark): on below it.
        assert(c3.m.pc == q + 1);
        lemma_top_open_pass(st, i, false);
        let r = lemma_ascan(is, c3, mem, p, l, st, q, i - 1, next);
        super::btrun::lemma_then(is, c, c3, r.1, mem, j1 + 2, r.0);
        let t = crate::vm::spec_napl::top_open(st.subrange(0, i - 1), false);
        crate::vm::spec_napl::lemma_top_open(st.subrange(0, i - 1), false);
        if t >= 0 {
            assert(st.subrange(0, i - 1)[t] == st[t]);
        }
        return (j1 + 2 + r.0, r.1, r.2);
    }
    // A mark: `top_open` stops here; an atomic group's goes on.
    assert(c3.m.pc == q + 20);
    lemma_top_open_stop(st, i, false);
    super::btrun::lemma_at(is, q + 18, tl, 2);
    super::btrun::lemma_s_cmp9(is, c3, mem, (l.l0 - 1) as u32);
    let c4 = exec_b(is, c3, mem, 1)->0;
    super::btrun::lemma_at(is, q + 18, tl, 3);
    super::btrun::lemma_s_bc(is, c4, mem, Cond::Hi, bail_pc());
    let c5 = exec_b(is, c4, mem, 1)->0;
    super::btrun::lemma_then(is, c, c3, c4, mem, j1 + 2, 1);
    super::btrun::lemma_then(is, c, c4, c5, mem, j1 + 3, 1);
    if c5.m.pc == bail_pc() {
        assert(s >= l.l0);
        return (j1 + 4, c5, i - 1);
    }
    assert(c5.m.pc == q + 22);
    (j1 + 4, c5, i - 1)
}

/// The closed frame a `LookEnd`'s push lays at frame `n` ([`lend_insns`]:
/// `btsim::push_insns` of the closed site, x14 the span's count from
/// [`lemma_lscan`], the variables `cfg`'s) holds the closed marker
/// `spec_napl::closed_mark(cfg, t)` over the mark at `t`.
pub(crate) proof fn lemma_closed_frame(
    fr: Seq<int>,
    blk: Seq<int>,
    p: Program<u8>,
    l: BtLay,
    cfg: Config,
    n: int,
    t: int,
)
    requires
        l.napl,
        csite_ok(p, l),
        1 <= nv(l),
        0 <= t < n,
        (n + 1) * fw_l(l) <= fr.len(),
        super::btrun::vars_enc(blk, l, cfg),
        fr[n * fw_l(l)] == csite(l),
        fr[n * fw_l(l) + 2] == negw(n - t),
        forall|j: int| 0 <= j < nv(l) ==> #[trigger] fr[n * fw_l(l) + 4 + j] == blk[V0 + j],
    ensures
        frame_enc(fr, n * fw_l(l), p, l, crate::vm::spec_napl::closed_mark(cfg, t)),
{
    let fw = fw_l(l);
    let b = n * fw;
    lemma_fw(l, n);
    let ch = crate::vm::spec_napl::closed_mark(cfg, t);
    let x = snap(ch);
    assert(x == crate::vm::spec::moved(cfg, -1, t));
    assert(closed_fr(l, ch));
    assert(b / fw == n) by {
        vstd::arithmetic::div_mod::lemma_div_by_multiple(n, fw);
    }
    assert(fr[b] == csite(l));
    assert(fr[b + 2] == negw(n - t));
    assert forall|j: int| 0 <= j < nv(l) implies #[trigger] fr[b + 4 + j] == super::btnative::var_word(l, x, j) by {
        assert(fr[b + 4 + j] == blk[V0 + j]);
        if j < l.nslots {
        } else if j < l.nslots + l.nregs {
            assert(blk[V0 + l.nslots + (j - l.nslots)] == cfg.regs[j - l.nslots]);
        } else if j == l.nslots + l.nregs {
            assert(V0 + j == super::btsim::vstart(l));
        } else {
            assert(V0 + j == super::btsim::vmark(l));
        }
    }
    assert(closed_enc(fr, b, p, l, x));
}

/// What a non-atomic lookaround's `LookEnd` at `cfg.pc` does in the state
/// model (`spec_napl::napl_step`) when the scan found the mark at `t`
/// ([`lemma_lscan`]) of its own `LookStart`'s site: it keeps the stack,
/// pushes the closed marker over it and goes on past the `LookEnd` at the
/// mark's position.
pub(crate) proof fn lemma_lend_napl_step(
    fr: Seq<int>,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    cfg: Config,
    st: Seq<ChoiceC>,
    t: int,
)
    requires
        // BT-vlb: a variable-length lookbehind's template is `btvlb`'s.
        !super::btvlb::own_v(p, l, cfg.pc),
        // BT-scs: a scan_substring's end is `btscs`'s.
        !super::btscs::own_s(p, l, cfg.pc),
        sframes(fr, p, l, st),
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is LookEnd,
        end_ok(p, l, cfg.pc),
        // napl-g (#2137): a positive group lookaround's end is
        // `btnaplg`'s.
        !super::btnaplg::gend_at(p, l, cfg.pc),
        t == crate::vm::spec_napl::top_open(st, true),
        0 <= t < st.len(),
        fr[t * fw_l(l)] == l.site[l.dw[cfg.pc]],
        forall|s: int| 0 <= s < nsites(l) ==> #[trigger] l.site[l.sitek[s]] == s,
        forall|k: int| 0 <= k < p.insts@.len() ==> #[trigger] l.site[k] == -1 || (0 <= l.site[k] < nsites(l) && l.sitek[l.site[k]] == k),
    ensures
        st[t] is Mark,
        crate::vm::spec_napl::look_n_at(p, st[t]->Mark_0.pc),
        crate::vm::spec_napl::napl_step(p, v, cfg, st) == crate::vm::spec::GroupNext::Go(
            crate::vm::spec::moved(cfg, cfg.pc + 1, snap(st[t]).pos),
            st.push(crate::vm::spec_napl::closed_mark(cfg, t)),
        ),
{
    let fw = fw_l(l);
    let j = l.dw[cfg.pc];
    lemma_fw(l, st.len() as int);
    crate::vm::spec_napl::lemma_top_open(st, true);
    assert(frame_enc(fr, t * fw, p, l, st[t]));
    assert(!crate::vm::spec_napl::is_closed(st[t]));
    assert(!closed_fr(l, st[t]));
    assert(l.sitek[l.site[j]] == j);
    let m = st[t]->Mark_0;
    assert(m.pc == j);
    assert(napl_at(p, l, j));
    reveal(crate::vm::spec_napl::napl_step);
}

/// What an `AtomicEnd` at `cfg.pc` does in the state model in a flagged
/// layout (`spec_napl::napl_step`) when the scan found an atomic group's
/// mark at `t` ([`lemma_ascan`]): the stack cut below it, on.
pub(crate) proof fn lemma_aend_napl_step(
    p: Program<u8>,
    v: crate::vm::spec::AttemptView<u8>,
    cfg: Config,
    st: Seq<ChoiceC>,
    t: int,
)
    requires
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is AtomicEnd,
        t == crate::vm::spec_napl::top_open(st, false),
        0 <= t < st.len(),
        st[t] matches ChoiceC::Mark(_, k) && k is Atomic,
    ensures
        crate::vm::spec_napl::napl_step(p, v, cfg, st) == crate::vm::spec::GroupNext::Go(
            crate::vm::spec::moved(cfg, cfg.pc + 1, cfg.pos),
            st.subrange(0, t),
        ),
{
    reveal(crate::vm::spec_napl::napl_step);
}

/// Backtracking onto a closed marker or a non-atomic lookaround's mark in
/// the run native code answers as (`spec::vm_back_cs`): popped, a step,
/// and on down the stack ([`closed_res_insns`], `btsim::mark_res_insns`'s
/// positive arm).
pub(crate) proof fn lemma_back_napl(
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    mem: BMem,
    st: Seq<ChoiceC>,
    f: nat,
)
    requires
        st.len() >= 1,
        crate::vm::spec_napl::is_closed(st.last()) || (st.last() matches ChoiceC::Mark(x, k) && k is Look
            && crate::vm::spec_napl::look_n_at(p, x.pc)),
    ensures
        super::btnative::back_t(p, l, v, mem, st, f) == if f == 0 {
            None
        } else {
            super::btnative::back_t(p, l, v, mem, st.drop_last(), (f - 1) as nat)
        },
{
    crate::vm::spec_csm::lemma_back_csm_unfold(p, l.ctx, v, mem.last, st, f);
    crate::vm::spec_scs::lemma_cs_view(p, v, st.last());
    if let ChoiceC::Mark(x, k) = st.last() {
        if crate::vm::spec_napl::look_n_at(p, x.pc) {
            crate::vm::spec_napl::lemma_look_n_apart(p, x.pc);
        }
    }
}

// ---- Where the steps land (BT-napl-u part b, #2359) ----

/// Where `spec_napl::napl_step` past `spec_napl::napl_cost` goes: the
/// head (`btnative::Nx::Head`) or backtracking (`Nx::Back`) over the same
/// view; nowhere (`Bail`) where the step is `Stuck` or the fuel short.
/// The read set at the step asks the reads there ([`lemma_napl_nx_reads`]),
/// as `btscs::scs_nx` does for a scan_substring.
pub(crate) open spec fn napl_nx(
    p: Program<u8>,
    v: crate::vm::spec::AttemptView<u8>,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
) -> super::btnative::Nx {
    let cost = crate::vm::spec_napl::napl_cost(p, cfg);
    if f >= cost {
        match crate::vm::spec_napl::napl_step(p, v, cfg, st) {
            crate::vm::spec::GroupNext::Go(n, s) => super::btnative::Nx::Head(n, s, (f - cost) as nat),
            crate::vm::spec::GroupNext::Back(s) => super::btnative::Nx::Back(s, (f - cost) as nat),
            crate::vm::spec::GroupNext::Stuck => super::btnative::Nx::Bail,
        }
    } else {
        super::btnative::Nx::Bail
    }
}

/// How `spec::vm_run_cv` reaches `spec_napl::napl_step`'s step at `cfg`:
/// `spec::group_step` takes the same one (for one unit), or it is `Stuck`
/// beside `spec::cond_step`.
pub(crate) open spec fn napl_falls(
    p: Program<u8>,
    v: crate::vm::spec::AttemptView<u8>,
    cfg: Config,
    st: Seq<ChoiceC>,
) -> bool {
    &&& !(crate::vm::spec::group_step(p, v, cfg, st) is Stuck) ==> crate::vm::spec::group_step(p, v, cfg, st)
        == crate::vm::spec_napl::napl_step(p, v, cfg, st) && crate::vm::spec_napl::napl_cost(p, cfg) == 1
    &&& crate::vm::spec::group_step(p, v, cfg, st) is Stuck ==> crate::vm::spec::cond_step(p, v, cfg, st) is Stuck
}

/// The read set at a non-atomic lookaround's `LookStart`, a `LookEnd` or
/// an `AtomicEnd`: where [`napl_nx`] does not bail and the step falls
/// through as [`napl_falls`] says, the reads of where it lands give
/// `btutf::reads_ascii` at `cfg` (`btutf_scs::lemma_napl_reads`).
pub(crate) proof fn lemma_napl_nx_reads(
    p: Program<u8>,
    v: crate::vm::spec::AttemptView<u8>,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
)
    requires
        super::btutf_scs::has_nsl(p),
        0 <= cfg.pc < p.insts@.len(),
        crate::vm::spec_napl::look_n_at(p, cfg.pc) || p.insts@[cfg.pc] is LookEnd || p.insts@[cfg.pc] is AtomicEnd,
        // N-lb-w (#2402): a lookbehind's walk back read below 0x80 (its
        // wide guard's).
        super::btutfg::grp_back(p, v, cfg),
        !(napl_nx(p, v, cfg, st, f) is Bail),
        napl_falls(p, v, cfg, st),
    ensures
        super::btnative::nx_reads(p, v, napl_nx(p, v, cfg, st, f)) ==> super::btutf::reads_ascii(p, v, cfg, st, f),
{
    if super::btnative::nx_reads(p, v, napl_nx(p, v, cfg, st, f)) {
        super::btutf_scs::lemma_napl_reads(p, v, cfg, st, f);
    }
}

/// A layout with BT-napl's flag is a program's with a non-atomic
/// lookaround or a scan_substring (`btutf_scs::has_nsl`):
/// `spec_napl::napl_prog`'s, or with BT-scs's flag `spec_scs::scs_prog`'s.
pub(crate) proof fn lemma_napl_nsl(is: Seq<Insn>, p: Program<u8>, l: BtLay)
    requires
        super::btsim::bt_code(is, p, l),
        l.napl,
    ensures
        super::btutf_scs::has_nsl(p),
{
    if l.scs {
        reveal(super::btscs::scs_adm);
        crate::vm::spec_scs::lemma_scs_prog(p);
    } else {
        crate::vm::spec_napl::lemma_napl_prog(p);
    }
}

// ---- JS3': the steps ----

/// An instruction with this module's template ([`own_n`]) past its
/// head's charge: a step of the relation standing for its run
/// (`spec::vm_run_cs`, through `spec_napl::napl_step`).
pub(crate) proof fn lemma_napl_step(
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
        super::btsim::bt_code(is, p, l),
        super::btnative::at_body(c, mem, p, l, v, cfg, st, f),
        own_n(p, l, cfg.pc),
        // BT-scs: a scan_substring's template is `btscs`'s.
        !super::btscs::own_s(p, l, cfg.pc),
    ensures
        super::btnative::way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        // BT-vlb-u: a variable-length lookbehind's steps take the bail
        // class, keeping the read set; BT-napl-u part b: so do the
        // others (a non-atomic lookahead's, a `LookEnd`'s and an
        // `AtomicEnd`'s; a non-atomic lookbehind's start of one length
        // of at most `btlookn::LOOKN_MAX` characters, N-lb-0 and N-lb-w,
        // #2402).
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
{
    if p.insts@[cfg.pc] is AtomicEnd {
        let w = lemma_aend_step(is, mem, p, l, v, c, cfg, st, f);
        if l.bail && !(w.nx is Bail) {
            lemma_napl_nsl(is, p, l);
            lemma_napl_nx_reads(p, v, cfg, st, f);
        }
        return w;
    }
    // BT-vlb: a variable-length lookbehind's `LookStart`.
    if super::btvlb::own_v(p, l, cfg.pc) && p.insts@[cfg.pc] is LookStart {
        return super::btvlb::lemma_vstart_step(is, mem, p, l, v, c, cfg, st, f);
    }
    if super::btvlb::own_v(p, l, cfg.pc) && p.insts@[cfg.pc] is LookEnd {
        return super::btvlb::lemma_vend_step(is, mem, p, l, v, c, cfg, st, f);
    }
    // napl-g (#2137): a positive group lookaround's end.
    if p.insts@[cfg.pc] is LookEnd && super::btnaplg::gend_at(p, l, cfg.pc) {
        let w = super::btnaplg::lemma_gend_step(is, mem, p, l, v, c, cfg, st, f);
        if l.bail && !(w.nx is Bail) && super::btnative::nx_reads(p, v, w.nx) {
            lemma_napl_nsl(is, p, l);
            let g = crate::vm::spec_napl::napl_step(p, v, cfg, st);
            super::btutf_scs::lemma_gend_reads(p, v, cfg, st, f, g->Go_0, g->Go_1);
        }
        return w;
    }
    if p.insts@[cfg.pc] is LookEnd {
        let w = lemma_lend_step(is, mem, p, l, v, c, cfg, st, f);
        if l.bail && !(w.nx is Bail) {
            lemma_napl_nsl(is, p, l);
            lemma_napl_nx_reads(p, v, cfg, st, f);
        }
        return w;
    }
    assert(p.insts@[cfg.pc] is LookStart);
    if let Inst::LookStart { look, .. } = p.insts@[cfg.pc] {
        if look.kind is Behind {
            return lemma_bstart_step(is, mem, p, l, v, c, cfg, st, f);
        }
    }
    let w = lemma_start_step(is, mem, p, l, v, c, cfg, st, f);
    if l.bail && !(w.nx is Bail) {
        lemma_napl_nsl(is, p, l);
        lemma_napl_nx_reads(p, v, cfg, st, f);
    }
    w
}

/// `charges_ok`: the instruction after one that is not straight-line
/// code heads a block (`btgroup`'s `lemma_next_charged`).
pub(crate) proof fn lemma_next_chg(p: Program<u8>, l: BtLay, k: int)
    requires
        super::btsim::charges_ok(p, l),
        0 <= k,
        k + 1 < p.insts@.len(),
        !super::btsim::straight(p.insts@[k]),
    ensures
        l.chg[k + 1] > 0,
{
    reveal(super::btsim::charges_ok);
    assert(0 <= l.chg[k + 1]);
}

/// What the scans read of the stack in a flagged layout ([`sframes`]),
/// from the relation's core.
pub(crate) proof fn lemma_core_sframes(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    st: Seq<ChoiceC>,
    k: int,
)
    requires
        // BT-vlb: a variable-length lookbehind's template is `btvlb`'s.
        !super::btvlb::own_v(p, l, k),
        super::btsim::bt_code(is, p, l),
        super::btnative::rel_core(c, mem, p, l, v, st),
        0 <= k < p.insts@.len(),
        end_ok(p, l, k),
        l.napl,
    ensures
        sframes(c.fr, p, l, st),
        mem.frames + 8 * (st.len() * fw_l(l)) < m64(),
{
    let fw = fw_l(l);
    lemma_fw(l, st.len() as int);
    assert(fw >= 2);
    let n = st.len() as int;
    assert(8 * (n * fw) < m64());
    assert(n < 0x1000_0000_0000_0000) by (nonlinear_arith)
        requires
            8 * (n * fw) < 0x1_0000_0000_0000_0000,
            fw >= 2,
            n >= 0,
    ;
}

/// An `AtomicEnd` in a flagged layout ([`aend_insns`]): the scan for
/// `spec_napl::top_open`'s mark, an atomic group's, then on with the
/// stack cut below it, or the bail exit.
#[verifier::spinoff_prover]
proof fn lemma_aend_step(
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
        super::btsim::bt_code(is, p, l),
        super::btnative::at_body(c, mem, p, l, v, cfg, st, f),
        own_n(p, l, cfg.pc),
        p.insts@[cfg.pc] is AtomicEnd,
    ensures
        super::btnative::way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        // BT-napl-u part b: where it lands (`btutf_scs::lemma_napl_reads`).
        !(w.nx is Bail) ==> w.nx == napl_nx(p, v, cfg, st, f) && napl_falls(p, v, cfg, st),
{
    // BT-mark part 3: no mark-setting verb, so `vm_run_csm` takes the
    // non-atomic lookarounds' steps (`spec_csm::csm_nv`).
    super::btsim::lemma_code_no_mark(is, p, l);
    let k = cfg.pc;
    let q = c.m.pc;
    let pos = cfg.pos;
    let n = p.insts@.len() as int;
    super::btnative::lemma_body_code(is, p, l, k);
    super::btnative::lemma_charges(p, l, k);
    super::btnative::lemma_heads_ge(is, p, l, k);
    assert(super::btsim::inst_ok(p, l, k));
    reveal(super::btsim::inst_ok);
    assert(end_ok(p, l, k));
    let next = l.heads[k + 1];
    let t = super::btsim::body_insns(p, l, k, q);
    assert(t == aend_insns(q, l, next));
    lemma_aend_len(q, l, next);
    assert(is.len() <= 0x3_FFFF);
    assert(8 <= q && q + 23 <= is.len());
    let f1 = (f - 1) as nat;
    assert(f >= 1);
    crate::vm::spec_csm::lemma_csm_group_step(p, l.ctx, v, mem.last, cfg, st, f1);
    lemma_next_chg(p, l, k);
    lemma_core_sframes(is, c, mem, p, l, v, st, k);
    // x14 from the zero word.
    assert(t[0] == (Insn::LdrBlk { t: 14, k: B_ZERO })) by {
        reveal(aend_insns);
        reveal(scan_n_insns);
    }
    super::btrun::lemma_at(is, q, t, 0);
    super::btrun::lemma_s_ldr(is, c, mem, 14, B_ZERO);
    let c1 = exec_b(is, c, mem, 1)->0;
    assert(c1.m.x[14] == negw(0));
    let (j2, c2, tt) = lemma_ascan(is, c1, mem, p, l, st, q, st.len() as int, next);
    super::btrun::lemma_then(is, c, c1, c2, mem, 1, j2);
    if c2.m.pc == bail_pc() {
        return super::btnative::Way { j: 1 + j2, e: c2, nx: super::btnative::Nx::Bail };
    }
    assert(st.subrange(0, st.len() as int) =~= st);
    // The atomic group's mark at `tt`: popped with everything above it.
    let fw = fw_l(l);
    lemma_fw(l, st.len() as int);
    let cut = st.subrange(0, tt);
    super::btgroup::lemma_stack_prefix(c.fr, p, l, st, tt);
    assert(tt * fw + fw <= st.len() * fw);
    assert(t[22] == b_to(q + 22, next)) by {
        reveal(aend_insns);
    }
    super::btrun::lemma_at(is, q, t, 22);
    super::btrun::lemma_s_b(is, c2, mem, next);
    let e = exec_b(is, c2, mem, 1)->0;
    super::btrun::lemma_then(is, c, c2, e, mem, 1 + j2, 1);
    let n2 = crate::vm::spec::moved(cfg, k + 1, pos);
    super::btnative::lemma_moved_vars(c.blk, l, cfg, k + 1, pos);
    // The state model: `napl_step`'s cut, which `group_step` agrees with
    // when it takes the step.
    lemma_aend_napl_step(p, v, cfg, st, tt);
    super::btscs::lemma_napl_of(is, p, l, cfg.pc);
    crate::vm::spec_napl::lemma_napl_prog(p);
    crate::vm::spec::lemma_top_mark(st, false);
    let i = crate::vm::spec::top_mark(st, false);
    if 0 <= i && (st[i] matches ChoiceC::Mark(_, kk) && kk is Atomic) {
        crate::vm::spec_napl::lemma_top_open_mark(st, false);
    }
    assert(crate::vm::spec::cond_step(p, v, cfg, st) is Stuck);
    super::btscs::lemma_rs_inv_prefix(l, st, v.whole.len() as int, tt);
    assert(super::btnative::rel_core(e, mem, p, l, v, cut));
    assert(super::btnative::pend(l, k + 1) == 0);
    assert(super::btnative::at_head(e, mem, p, l, v, n2, cut, f1));
    // BT-napl-u part b: where it lands.
    assert(napl_nx(p, v, cfg, st, f) == super::btnative::Nx::Head(n2, cut, f1));
    super::btnative::Way { j: 2 + j2, e, nx: super::btnative::Nx::Head(n2, cut, f1) }
}

/// A non-atomic lookaround's `LookEnd` in a flagged layout
/// ([`lend_insns`]): the scan for `spec_napl::top_open`'s mark, its own
/// `LookStart`'s; its position checked; then the frames pushed back and
/// the closed frame over them ([`lemma_lend_push`]); or the bail exit.
#[verifier::spinoff_prover]
proof fn lemma_lend_step(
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
        // BT-vlb: a variable-length lookbehind's template is `btvlb`'s.
        !super::btvlb::own_v(p, l, cfg.pc),
        super::btsim::bt_code(is, p, l),
        super::btnative::at_body(c, mem, p, l, v, cfg, st, f),
        own_n(p, l, cfg.pc),
        // BT-scs: a scan_substring's template is `btscs`'s.
        !super::btscs::own_s(p, l, cfg.pc),
        p.insts@[cfg.pc] is LookEnd,
        // napl-g (#2137): a positive group lookaround's is `btnaplg`'s.
        !super::btnaplg::gend_at(p, l, cfg.pc),
    ensures
        super::btnative::way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        // BT-napl-u part b: where it lands (`btutf_scs::lemma_napl_reads`).
        !(w.nx is Bail) ==> w.nx == napl_nx(p, v, cfg, st, f) && napl_falls(p, v, cfg, st),
{
    // BT-mark part 3: no mark-setting verb (`spec_csm::csm_nv`).
    super::btsim::lemma_code_no_mark(is, p, l);
    let k = cfg.pc;
    let q = c.m.pc;
    let n = p.insts@.len() as int;
    super::btnative::lemma_body_code(is, p, l, k);
    super::btnative::lemma_charges(p, l, k);
    super::btnative::lemma_heads_ge(is, p, l, k);
    assert(super::btsim::inst_ok(p, l, k));
    reveal(super::btsim::inst_ok);
    assert(end_ok(p, l, k));
    // #2108 item 2: the data word names a non-atomic lookaround, which a
    // scan_substring's program has none of (`spec_scs::scs_prog`).
    if l.scs {
        reveal(super::btscs::scs_adm);
        crate::vm::spec_scs::lemma_scs_prog(p);
        assert(crate::vm::spec_napl::look_n_at(p, l.dw[k]));
        assert(false);
    }
    let next = l.heads[k + 1];
    let ms = l.site[l.dw[k]];
    let t = super::btsim::body_insns(p, l, k, q);
    assert(t == lend_insns(q, l, ms, next));
    lemma_lend_len(q, l, ms, next);
    super::btrun::lemma_snap_len(0, nv(l));
    assert(is.len() <= 0x3_FFFF);
    assert(8 <= q && q + lend_len(l) <= is.len());
    assert(f >= 1);
    lemma_next_chg(p, l, k);
    lemma_core_sframes(is, c, mem, p, l, v, st, k);
    // x14 from the zero word.
    assert(t[0] == (Insn::LdrBlk { t: 14, k: B_ZERO })) by {
        reveal(lend_insns);
        reveal(scan_n_insns);
    }
    super::btrun::lemma_at(is, q, t, 0);
    super::btrun::lemma_s_ldr(is, c, mem, 14, B_ZERO);
    let c1 = exec_b(is, c, mem, 1)->0;
    assert(c1.m.x[14] == negw(0));
    let (j2, c2, tt) = lemma_lscan(is, c1, mem, p, l, st, q, st.len() as int, ms, next);
    super::btrun::lemma_then(is, c, c1, c2, mem, 1, j2);
    if c2.m.pc == bail_pc() {
        return super::btnative::Way { j: 1 + j2, e: c2, nx: super::btnative::Nx::Bail };
    }
    assert(st.subrange(0, st.len() as int) =~= st);
    let fw = fw_l(l);
    lemma_fw(l, st.len() as int);
    crate::vm::spec_napl::lemma_top_open(st, true);
    lemma_lend_napl_step(c.fr, p, l, v, cfg, st, tt);
    let m = snap(st[tt]);
    assert(frame_enc(c.fr, tt * fw, p, l, st[tt]));
    assert(!closed_fr(l, st[tt]));
    assert(c.fr[tt * fw + 1] == m.pos);
    // The mark's position; past the subject's end, the bail exit.
    assert(t[22] == (Insn::FrLdr { t: 2, k: 1 }) && t[23] == Insn::CmpX2X1 && t[24] == bc(q + 24, Cond::Hi, bail_pc()))
        by {
        reveal(lend_insns);
    }
    super::btrun::lemma_at(is, q, t, 22);
    super::btrun::lemma_s_frldr(is, c2, mem, 2, 1, tt * fw);
    let c3 = exec_b(is, c2, mem, 1)->0;
    super::btrun::lemma_at(is, q, t, 23);
    super::btrun::lemma_s_cmp21(is, c3, mem);
    let c4 = exec_b(is, c3, mem, 1)->0;
    super::btrun::lemma_at(is, q, t, 24);
    super::btrun::lemma_s_bc(is, c4, mem, Cond::Hi, bail_pc());
    let c5 = exec_b(is, c4, mem, 1)->0;
    super::btrun::lemma_then(is, c, c2, c3, mem, 1 + j2, 1);
    super::btrun::lemma_then(is, c, c3, c4, mem, 2 + j2, 1);
    super::btrun::lemma_then(is, c, c4, c5, mem, 3 + j2, 1);
    if c5.m.pc == bail_pc() {
        return super::btnative::Way { j: 4 + j2, e: c5, nx: super::btnative::Nx::Bail };
    }
    assert(c5.m.pc == q + 25);
    assert(0 <= m.pos <= v.s.len());
    // The state model: `napl_step`'s, as neither `group_step` nor
    // `cond_step` takes a non-atomic lookaround's end.
    crate::vm::spec_napl::lemma_napl_prog(p);
    crate::vm::spec_napl::lemma_look_n_apart(p, m.pc);
    crate::vm::spec_csm::lemma_csm_group_step(p, l.ctx, v, mem.last, cfg, st, (f - 1) as nat);
    lemma_lend_stuck(p, v, cfg, st, tt);
    let w = lemma_lend_push(is, mem, p, l, v, c, cfg, st, f, c5, (4 + j2) as nat, tt);
    // BT-napl-u part b: where it lands.
    assert(!(w.nx is Bail) ==> w.nx == napl_nx(p, v, cfg, st, f));
    w
}

/// In a [`napl_prog`](crate::vm::spec_napl::napl_prog) program neither
/// `spec::group_step` nor `spec::cond_step` takes a non-atomic
/// lookaround's `LookEnd`: it has no condition, and the topmost mark is
/// a closed marker or (napl-g, #2137, where a positive group lookaround
/// may be beside it) `spec_napl::top_open`'s, the non-atomic one's at
/// `t`, no `spec::look_g_at` one.
proof fn lemma_lend_stuck(p: Program<u8>, v: crate::vm::spec::AttemptView<u8>, cfg: Config, st: Seq<ChoiceC>, t: int)
    requires
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is LookEnd,
        crate::vm::spec::no_look_c(p),
        t == crate::vm::spec_napl::top_open(st, true),
        0 <= t < st.len(),
        st[t] is Mark,
        crate::vm::spec_napl::look_n_at(p, st[t]->Mark_0.pc),
    ensures
        crate::vm::spec::group_step(p, v, cfg, st) is Stuck,
        crate::vm::spec::cond_step(p, v, cfg, st) is Stuck,
{
    crate::vm::spec::lemma_top_mark(st, true);
    crate::vm::spec_napl::lemma_look_n_apart(p, st[t]->Mark_0.pc);
    let i = crate::vm::spec::top_mark(st, true);
    if 0 <= i < st.len() {
        if !crate::vm::spec_napl::is_closed(st[i]) {
            crate::vm::spec_napl::lemma_top_open_mark(st, true);
            assert(i == t);
        }
        if let ChoiceC::Mark(m, _) = st[i] {
            if 0 <= m.pc < p.insts@.len() {
                assert(!crate::vm::spec::look_g_at(p, m.pc));
                assert(!crate::vm::spec::look_c_at(p, m.pc));
            }
        }
    }
}

/// [`lemma_lend_step`] from the repush at `q + 25`: x15 from the zero
/// word, every frame above the mark at `tt` pushed back (`btrecurse`'s
/// repush loop: the frames are still in the region), a call charged, the
/// closed frame pushed (`spec_napl::closed_mark(cfg, tt)`), and on past
/// the `LookEnd` at the mark's position.
#[verifier::spinoff_prover]
proof fn lemma_lend_push(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    c: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
    c5: Bm,
    j5: nat,
    tt: int,
) -> (w: super::btnative::Way)
    requires
        super::btsim::bt_code(is, p, l),
        super::btnative::at_body(c, mem, p, l, v, cfg, st, f),
        own_n(p, l, cfg.pc),
        p.insts@[cfg.pc] is LookEnd,
        end_ok(p, l, cfg.pc),
        sframes(c.fr, p, l, st),
        mem.frames + 8 * (st.len() * fw_l(l)) < m64(),
        f >= 1,
        cfg.pc + 1 < p.insts@.len(),
        l.chg[cfg.pc + 1] > 0,
        at_code(is, c.m.pc, lend_insns(c.m.pc, l, l.site[l.dw[cfg.pc]], l.heads[cfg.pc + 1])),
        c.m.pc + lend_len(l) <= is.len() <= 0x3_FFFF,
        8 <= c.m.pc,
        exec_b(is, c, mem, j5) == Some(c5),
        j5 >= 1,
        c5.m.pc == c.m.pc + 25,
        regs_ok(c5.m),
        c5.blk == c.blk && c5.fr == c.fr,
        0 <= tt < st.len(),
        c5.m.x[6] == mem.frames + 8 * (tt * fw_l(l)),
        c5.m.x[14] == negw(st.len() - tt),
        c5.m.x[2] == snap(st[tt]).pos,
        0 <= snap(st[tt]).pos <= v.s.len(),
        forall|x: int| 0 <= x < 32 && x != 2 && x != 6 && x != 9 && x != 11 && x != 14 && x != 16 ==> #[trigger] c5.m.x[x] == c.m.x[x],
        super::btnative::run_t(p, l, v, mem, cfg, st, f) == super::btnative::run_t(
            p,
            l,
            v,
            mem,
            crate::vm::spec::moved(cfg, cfg.pc + 1, snap(st[tt]).pos),
            st.push(crate::vm::spec_napl::closed_mark(cfg, tt)),
            (f - 1) as nat,
        ),
    ensures
        super::btnative::way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        // BT-napl-u part b: where it lands.
        !(w.nx is Bail) ==> w.nx == super::btnative::Nx::Head(
            crate::vm::spec::moved(cfg, cfg.pc + 1, snap(st[tt]).pos),
            st.push(crate::vm::spec_napl::closed_mark(cfg, tt)),
            (f - 1) as nat,
        ),
{
    let k = cfg.pc;
    let q = c.m.pc;
    let ms = l.site[l.dw[k]];
    let next = l.heads[k + 1];
    let t = lend_insns(q, l, ms, next);
    let a = q + 26;
    let d = a + 10;
    let ns = st.len() as int;
    let rd = ns - tt;
    let fw = fw_l(l);
    let fs = fsb_l(l);
    let f1 = (f - 1) as nat;
    lemma_fw(l, ns);
    super::btrun::lemma_snap_len(0, nv(l));
    let rp = repush_loop(a, l, d);
    let ch = chg_insns(d, 1);
    let ps = push_insns(d + 2, csite(l), l);
    let tl = seq![b_to(d + 2 + push_len(l), next)];
    let hd = t.subrange(0, 26);
    assert(t == hd + rp + ch + ps + tl) by {
        reveal(lend_insns);
        lemma_scan_n_len(q, l);
        assert(t =~= hd + rp + ch + ps + tl);
    }
    assert(rp.len() == 10);
    assert(ch.len() == 2);
    assert(ps.len() == push_len(l));
    lemma_at_code_split(is, q, hd + rp + ch + ps, tl);
    lemma_at_code_split(is, q, hd + rp + ch, ps);
    lemma_at_code_split(is, q, hd + rp, ch);
    lemma_at_code_split(is, q, hd, rp);
    assert(t[25] == (Insn::LdrBlk { t: 15, k: B_ZERO })) by {
        reveal(lend_insns);
    }
    super::btrun::lemma_at(is, q, t, 25);
    super::btrun::lemma_s_ldr(is, c5, mem, 15, B_ZERO);
    let c6 = exec_b(is, c5, mem, 1)->0;
    super::btrun::lemma_then(is, c, c5, c6, mem, j5, 1);
    // Every frame above the mark pushed back.
    assert(c6.m.x[14] == m64() - rd);
    assert((c6.m.x[14] + rd) % m64() == 0) by {
        vstd::arithmetic::div_mod::lemma_mod_self_0(m64());
    }
    assert(8 * (tt * fw) + rd * fs == 8 * (ns * fw)) by (nonlinear_arith)
        requires
            rd == ns - tt,
            fs == 8 * fw,
    ;
    assert(0 < fs < 0x1000);
    let (j7, c7) = super::btrecrun::lemma_repush(is, c6, mem, l, a, d, rd);
    super::btrun::lemma_then(is, c, c6, c7, mem, j5 + 1, j7);
    let j7t = (j5 + 1 + j7) as nat;
    if c7.m.pc == bail_pc() {
        return super::btnative::Way { j: j7t, e: c7, nx: super::btnative::Nx::Bail };
    }
    // A call charged.
    let (j8, c8) = super::btrun::lemma_charge(is, c7, mem, d, 1);
    super::btrun::lemma_then(is, c, c7, c8, mem, j7t, j8);
    let j8t = (j7t + j8) as nat;
    if c8.m.pc == bail_pc() {
        return super::btnative::Way { j: j8t, e: c8, nx: super::btnative::Nx::Bail };
    }
    // The closed frame pushed.
    let b = ns * fw;
    assert(c8.m.x[6] == mem.frames + 8 * b);
    assert(8 * c.fr.len() >= 8 * b);
    let (j9, c9) = super::btrun::lemma_push(is, c8, mem, d + 2, csite(l), l, b);
    super::btrun::lemma_then(is, c, c8, c9, mem, j8t, j9);
    let j9t = (j8t + j9) as nat;
    if c9.m.pc == bail_pc() {
        return super::btnative::Way { j: j9t, e: c9, nx: super::btnative::Nx::Bail };
    }
    let fr2 = c9.fr;
    super::btnative::lemma_push_fr(c8, fr2, b, csite(l), l);
    let cm = crate::vm::spec_napl::closed_mark(cfg, tt);
    lemma_closed_frame(fr2, c.blk, p, l, cfg, ns, tt);
    super::btnative::lemma_stack_push(c.fr, fr2, p, l, st, cm);
    let st2 = st.push(cm);
    assert(st2.len() * fw == b + fw);
    super::btrun::lemma_at(is, d + 2 + push_len(l), tl, 0);
    super::btrun::lemma_s_b(is, c9, mem, next);
    let e = exec_b(is, c9, mem, 1)->0;
    super::btrun::lemma_then(is, c, c9, e, mem, j9t, 1);
    let n2 = crate::vm::spec::moved(cfg, k + 1, snap(st[tt]).pos);
    super::btnative::lemma_moved_vars(c.blk, l, cfg, k + 1, snap(st[tt]).pos);
    vstd::arithmetic::div_mod::lemma_small_mod(c8.m.x[8] as nat, 0x1_0000_0000nat);
    vstd::arithmetic::div_mod::lemma_small_mod(c7.m.x[8] as nat, 0x1_0000_0000nat);
    super::btscs::lemma_rs_inv_push(l, st, v.whole.len() as int, cm);
    // BT-link S2: no recursion beside a closed frame (`spec_napl::napl_prog`).
    super::btlink::lemma_rec_excl(is, p, l);
    assert(super::btnative::rel_core(e, mem, p, l, v, st2));
    assert(super::btnative::pend(l, k + 1) == 0);
    super::btnative::lemma_charges(p, l, k);
    assert(c6.m.x[8] == c.m.x[8]);
    assert(c7.m.x[8] == super::check::w32(c.m.x[8]) - rd);
    assert(e.m.x[8] == c7.m.x[8] - 1);
    assert(super::check::w32(e.m.x[8]) <= f1);
    assert(e.m.x[2] == snap(st[tt]).pos);
    assert(e.m.pc == l.heads[k + 1]);
    assert(super::btnative::at_head(e, mem, p, l, v, n2, st2, f1));
    super::btnative::Way { j: j9t + 1, e, nx: super::btnative::Nx::Head(n2, st2, f1) }
}

/// Backtracking onto a closed frame or a non-atomic lookaround's mark
/// `top`, the frame at word `b` of `fr` of site `s`, popped off
/// `rest.push(top)`: its resume template ([`closed_res_insns`],
/// `btsim::mark_res_insns`'s positive arm), a charged step and on
/// backtracking, as `spec::vm_back_cs` pops it ([`lemma_back_napl`]).
pub(crate) proof fn lemma_napl_resume(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    d: Bm,
    rest: Seq<ChoiceC>,
    top: ChoiceC,
    fr: Seq<int>,
    b: int,
    f: nat,
) -> (w: super::btnative::Way)
    requires
        super::btsim::bt_code(is, p, l),
        super::btnative::rel_core(d, mem, p, l, v, rest),
        regs_ok(d.m),
        frame_enc(fr, b, p, l, top),
        top is Mark,
        closed_fr(l, top) || napl_at(p, l, snap(top).pc),
        0 <= l.sitek[fr[b]] < p.insts@.len(),
        l.site[l.sitek[fr[b]]] == fr[b],
        d.m.pc == l.res[fr[b]],
        at_code(is, l.res[fr[b]], super::btsim::resume_insns(p, l, l.sitek[fr[b]])),
        super::check::w32(d.m.x[8]) <= f,
        // BT-vlb: a mark's restored position and state (its resume
        // reads them past a negative lookbehind's `LookEnd`).
        !closed_fr(l, top) ==> d.m.x[2] == snap(top).pos && 0 <= snap(top).pos <= v.s.len() && super::btrun::vars_enc(
            d.blk,
            l,
            snap(top),
        ),
    ensures
        super::btnative::way_ok(is, mem, p, l, v, d, w, super::btnative::back_t(p, l, v, mem, rest.push(top), f)),
        // BT-scs: a closed frame's resume keeps x1 up to the landing.
        closed_fr(l, top) ==> super::btscs::x1_kept(is, d, mem, w.j),
        // BT-vlb-u: a variable-length lookbehind's mark takes the bail
        // class, keeping the read set; BT-napl-u part b: so do a closed
        // frame and a non-atomic lookaround's mark
        // (`btutf_scs::lemma_back_markers`, `lemma_napl_mark_back`).
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_back(p, v, rest.push(top), f)),
        // BT-scs-u part b: a closed frame's resume lands below it with one
        // less (`btutf_scs::lemma_back_markers`).
        closed_fr(l, top) && !(w.nx is Bail) ==> f >= 1 && w.nx == super::btnative::Nx::Back(rest, (f - 1) as nat),
{
    // BT-vlb: a variable-length lookbehind's mark, as a group lookaround's.
    if !closed_fr(l, top) && super::btvlb::vlb_at(p, snap(top).pc) {
        if let ChoiceC::Mark(y, kind) = top {
            assert(y.pc == l.sitek[fr[b]]);
            assert(kind is Look);
            return super::btvlb::lemma_vmark_resume(is, mem, p, l, v, d, rest, y, kind, f);
        }
    }
    let s = fr[b];
    let k = l.sitek[s];
    let q = l.res[s];
    let st = rest.push(top);
    assert(st.drop_last() =~= rest);
    assert(st.last() == top);
    reveal(super::btsim::resume_insns);
    reveal(lres_insns);
    let ch = chg_insns(q, 1);
    let tl = seq![b_to(q + 2, l.back)];
    if closed_fr(l, top) {
        assert(p.insts@[k] is LookEnd);
        // BT-vlb: a flagged layout's program has no variable-length
        // lookbehind, so the closed site's resume is its own.
        assert(super::btsim::bt_code_u(is, p, l));
        super::btscs::lemma_napl_vlb(is, p, l);
        assert(!super::btvlb::own_v(p, l, k)) by {
            if super::btvlb::own_v(p, l, k) {
                super::btvlb::lemma_vlb_at(p, l.dw[k]);
                assert(crate::vm::spec_vlb::look_v_at(p, l.dw[k]));
            }
        }
        assert(super::btsim::resume_insns(p, l, k) == ch + tl);
    } else {
        let y = snap(top);
        assert(y.pc == k);
        crate::vm::spec_napl::lemma_look_n_apart(p, k);
        assert(super::btsim::resume_insns(p, l, k) == ch + tl);
    }
    lemma_back_napl(p, l, v, mem, st, f);
    assert(is.len() <= 0x3_FFFF);
    lemma_at_code_split(is, q, ch, tl);
    let (j1, d1) = super::btrun::lemma_charge(is, d, mem, q, 1);
    if d1.m.pc == bail_pc() {
        return super::btnative::Way { j: j1, e: d1, nx: super::btnative::Nx::Bail };
    }
    super::btrun::lemma_at(is, q + 2, tl, 0);
    super::btrun::lemma_s_b(is, d1, mem, l.back);
    let e = exec_b(is, d1, mem, 1)->0;
    super::btrun::lemma_then(is, d, d1, e, mem, j1, 1);
    super::btscs::lemma_x1_more(is, d, mem, j1, d1);
    let f1 = (f - 1) as nat;
    assert(f >= 1);
    vstd::arithmetic::div_mod::lemma_small_mod(d1.m.x[8] as nat, 0x1_0000_0000nat);
    assert(super::btnative::at_back(e, mem, p, l, v, rest, f1));
    // BT-napl-u part b: the reads below the frame give those onto it.
    if l.bail && super::btutf::reads_back(p, v, rest, f1) {
        if closed_fr(l, top) {
            lemma_napl_nsl(is, p, l);
            super::btutf_scs::lemma_back_markers(p, v, st, f);
        } else if let ChoiceC::Mark(y, kind) = top {
            super::btutf_scs::lemma_napl_mark_back(p, v, rest, y, kind, f);
        }
    }
    super::btnative::Way { j: j1 + 1, e, nx: super::btnative::Nx::Back(rest, f1) }
}

/// A non-atomic lookahead's `LookStart` in a flagged layout
/// ([`start_insns`]): a call charged (its step takes two,
/// `spec_napl::napl_cost`), its mark pushed, and on into its body.
#[verifier::spinoff_prover]
proof fn lemma_start_step(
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
        // BT-vlb: a variable-length lookbehind's template is `btvlb`'s.
        !super::btvlb::own_v(p, l, cfg.pc),
        super::btsim::bt_code(is, p, l),
        super::btnative::at_body(c, mem, p, l, v, cfg, st, f),
        own_n(p, l, cfg.pc),
        // BT-scs: a scan_substring's template is `btscs`'s.
        !super::btscs::own_s(p, l, cfg.pc),
        p.insts@[cfg.pc] matches Inst::LookStart { look, .. } && !(look.kind is Behind),
    ensures
        super::btnative::way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        // BT-napl-u part b: where it lands (`btutf_scs::lemma_napl_reads`).
        crate::vm::spec_napl::look_n_at(p, cfg.pc),
        !(w.nx is Bail) ==> w.nx == napl_nx(p, v, cfg, st, f) && napl_falls(p, v, cfg, st),
{
    // BT-mark part 3: no mark-setting verb (`spec_csm::csm_nv`).
    super::btsim::lemma_code_no_mark(is, p, l);
    let k = cfg.pc;
    let q = c.m.pc;
    let pos = cfg.pos;
    super::btnative::lemma_body_code(is, p, l, k);
    super::btnative::lemma_charges(p, l, k);
    assert(start_n(p, k));
    crate::vm::spec_napl::lemma_look_n_apart(p, k);
    assert(napl_at(p, l, k));
    assert(super::btsim::inst_ok(p, l, k));
    reveal(super::btsim::inst_ok);
    assert(start_ok(p, l, k));
    // BT-link S2: no call link here, so no link load before the push.
    assert(!l.rec && super::btsim::lk_ld(l) =~= Seq::<Insn>::empty());
    let t = super::btsim::body_insns(p, l, k, q);
    let ch = chg_insns(q, 1);
    let ps = push_insns(q + 2, l.site[k], l);
    let tl = seq![b_to(q + 2 + push_len(l), l.heads[k + 1])];
    super::btrun::lemma_snap_len(0, nv(l));
    assert(t == start_insns(p, l, k, q));
    assert(t =~= ch + ps + tl);
    assert(is.len() <= 0x3_FFFF);
    assert(q + 3 + push_len(l) <= is.len());
    lemma_at_code_split(is, q, ch + ps, tl);
    lemma_at_code_split(is, q, ch, ps);
    lemma_next_chg(p, l, k);
    // The call charged.
    let (j1, c1) = super::btrun::lemma_charge(is, c, mem, q, 1);
    if c1.m.pc == bail_pc() {
        return super::btnative::Way { j: j1, e: c1, nx: super::btnative::Nx::Bail };
    }
    vstd::arithmetic::div_mod::lemma_small_mod(c1.m.x[8] as nat, 0x1_0000_0000nat);
    assert(super::btnative::rel_core(c1, mem, p, l, v, st));
    // The mark pushed (BT-link S2: no recursion beside BT-napl's frames).
    super::btlink::lemma_rec_excl(is, p, l);
    let (j2, c2) = super::btgroup::lemma_push_mark(is, mem, p, l, v, c1, cfg, st, crate::vm::spec::MarkKind::Look, q + 2);
    super::btrun::lemma_then(is, c, c1, c2, mem, j1, j2);
    if c2.m.pc == bail_pc() {
        return super::btnative::Way { j: j1 + j2, e: c2, nx: super::btnative::Nx::Bail };
    }
    super::btrun::lemma_at(is, q + 2 + push_len(l), tl, 0);
    super::btrun::lemma_s_b(is, c2, mem, l.heads[k + 1]);
    let e = exec_b(is, c2, mem, 1)->0;
    super::btrun::lemma_then(is, c, c2, e, mem, j1 + j2, 1);
    // The state model: `napl_step`'s push, for two calls.
    let f2 = (f - 2) as nat;
    assert(f >= 2);
    let n2 = crate::vm::spec::moved(cfg, k + 1, pos);
    let st2 = st.push(ChoiceC::Mark(cfg, crate::vm::spec::MarkKind::Look));
    super::btnative::lemma_moved_vars(c.blk, l, cfg, k + 1, pos);
    super::btscs::lemma_napl_of(is, p, l, k);
    crate::vm::spec_napl::lemma_napl_prog(p);
    crate::vm::spec_napl::lemma_napl_look_start(p, v, cfg, st);
    crate::vm::spec_napl::lemma_napl_not_g(p, v, cfg, st);
    crate::vm::spec_csm::lemma_run_csm_napl(p, l.ctx, v, mem.last, cfg, st, f2);
    assert(super::btnative::pend(l, k + 1) == 0);
    assert(super::btnative::at_head(e, mem, p, l, v, n2, st2, f2));
    // BT-napl-u part b: where it lands.
    assert(napl_nx(p, v, cfg, st, f) == super::btnative::Nx::Head(n2, st2, f2));
    super::btnative::Way { j: j1 + j2 + 1, e, nx: super::btnative::Nx::Head(n2, st2, f2) }
}

/// A non-atomic lookbehind's `LookStart` in a flagged layout
/// ([`start_insns`] over `btsim::group_insns`' `Behind` arm): a call
/// charged, then its body's start `max` units back, the mark pushed and
/// the position moved there ([`lemma_bstart_chk`]); or, with fewer units
/// above the floor, the backtrack routine (`spec_napl::napl_step`'s
/// `Back`).
#[verifier::spinoff_prover]
proof fn lemma_bstart_step(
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
        // BT-vlb: a variable-length lookbehind's template is `btvlb`'s.
        !super::btvlb::own_v(p, l, cfg.pc),
        super::btsim::bt_code(is, p, l),
        super::btnative::at_body(c, mem, p, l, v, cfg, st, f),
        own_n(p, l, cfg.pc),
        p.insts@[cfg.pc] matches Inst::LookStart { look, .. } && look.kind is Behind,
    ensures
        super::btnative::way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        // BT-napl-u part b, N-lb-w (#2402): with the bail class, the units
        // walked back are below 0x80 (the wide guard's, or none at length
        // 0): where it lands (`btutf_scs::lemma_napl_reads`).
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
{
    // BT-scs: the entry's stub's cases stay folded (headroom).
    hide(super::btsim::stub_len);
    // BT-mark part 3: no mark-setting verb (`spec_csm::csm_nv`).
    super::btsim::lemma_code_no_mark(is, p, l);
    let k = cfg.pc;
    let q = c.m.pc;
    let q2 = q + 2;
    super::btnative::lemma_body_code(is, p, l, k);
    super::btnative::lemma_charges(p, l, k);
    assert(start_n(p, k));
    crate::vm::spec_napl::lemma_look_n_apart(p, k);
    assert(napl_at(p, l, k));
    assert(super::btsim::inst_ok(p, l, k));
    reveal(super::btsim::inst_ok);
    assert(start_ok(p, l, k));
    // BT-link S2: no call link here, so no link load before the push.
    assert(!l.rec && super::btsim::lk_ld(l) =~= Seq::<Insn>::empty());
    lemma_next_chg(p, l, k);
    super::btrun::lemma_snap_len(0, nv(l));
    assert(is.len() <= 0x3_FFFF);
    if let Inst::LookStart { look, end, .. } = p.insts@[k] {
        if let LookKind::Behind { max, .. } = look.kind {
            let t = super::btsim::body_insns(p, l, k, q);
            let no = super::btsim::gno(p, l, k);
            assert(no == l.back);
            assert(t == start_insns(p, l, k, q));
            // N-lb-w (#2402): the words, with the wide guard
            // (`btsim::gwide`) between the check and the push, on a prover
            // of their own (headroom).
            let wide = super::btsim::gwide(l, max);
            let o = lemma_bstart_code(is, p, l, k, q, max);
            // The call charged.
            let (j1, c1) = super::btrun::lemma_charge(is, c, mem, q, 1);
            if c1.m.pc == bail_pc() {
                return super::btnative::Way { j: j1, e: c1, nx: super::btnative::Nx::Bail };
            }
            vstd::arithmetic::div_mod::lemma_small_mod(c1.m.x[8] as nat, 0x1_0000_0000nat);
            assert(f >= 2);
            assert(super::btnative::rel_core(c1, mem, p, l, v, st));
            // The state model: `napl_step`'s, for two calls.
            super::btscs::lemma_napl_of(is, p, l, cfg.pc);
            crate::vm::spec_napl::lemma_napl_prog(p);
            crate::vm::spec_napl::lemma_napl_look_start(p, v, cfg, st);
            crate::vm::spec_napl::lemma_napl_not_g(p, v, cfg, st);
            crate::vm::spec_csm::lemma_run_csm_napl(p, l.ctx, v, mem.last, cfg, st, (f - 2) as nat);
            let w = lemma_bstart_chk(is, mem, p, l, v, c, cfg, st, f, c1, j1, max, o);
            // N-lb-0, N-lb-w (#2402): with the bail class, where it lands
            // is `napl_nx`'s, the units walked back below 0x80.
            if l.bail && !(w.nx is Bail) && !(w.nx is B3) {
                if !wide {
                    assert(max == 0);
                }
                assert(super::btutfg::grp_back(p, v, cfg));
                assert(crate::vm::spec_napl::look_n_at(p, cfg.pc));
                lemma_napl_nsl(is, p, l);
                assert(w.nx == napl_nx(p, v, cfg, st, f));
                lemma_napl_nx_reads(p, v, cfg, st, f);
            }
            return w;
        }
    }
    super::btnative::Way { j: 0, e: c, nx: super::btnative::Nx::Bail }
}

/// [`lemma_bstart_step`]'s words at `q` ([`start_insns`] of the
/// lookbehind's start at `k`, of length `max`): the charge, the check,
/// with the bail class and a length above 0 the wide guard
/// (`btsim::gwide_insns`, N-lb-w #2402), then the push at `q + o`, the
/// move and the branch on.
#[verifier::spinoff_prover]
proof fn lemma_bstart_code(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int, max: u32) -> (o: int)
    requires
        0 <= k,
        k + 1 < p.insts@.len(),
        p.insts@[k] matches Inst::LookStart { look, .. } && (look.kind matches LookKind::Behind { max: mx, .. }
            && mx == max),
        super::btsim::gno(p, l, k) == l.back,
        !l.rec,
        max < 0x1000,
        0 <= nv(l),
        0 <= l.ncl,
        at_code(is, q, start_insns(p, l, k, q)),
    ensures
        at_code(is, q, chg_insns(q, 1)),
        at_code(is, q + 2, super::btsim::gbehind_insns(q + 2, max, l.back)),
        o == 8 || (super::btsim::gwide(l, max) && max < 0x1000 && o == 8 + super::btlookn::wguard_len(
            max as int,
            l.ncl,
        ) && at_code(is, q + 8, super::btlookn::wguard_insns(q + 8, max, l.ncl, l.back))),
        super::btsim::gwide(l, max) ==> o > 8,
        !super::btsim::gwide(l, max) ==> o == 8,
        at_code(is, q + o, push_insns(q + o, l.site[k], l)),
        at_code(is, q + o + push_len(l), super::btsim::gmove_insns(q + o + push_len(l))),
        at_code(is, q + o + 5 + push_len(l), seq![b_to(q + o + 5 + push_len(l), l.heads[k + 1])]),
        q + o + 6 + push_len(l) <= is.len(),
{
    let q2 = q + 2;
    let no = l.back;
    let t = start_insns(p, l, k, q);
    let ch = chg_insns(q, 1);
    let g = super::btsim::gbehind_insns(q2, max, no);
    assert(super::btsim::lk_ld(l) =~= Seq::<Insn>::empty());
    super::btrun::lemma_snap_len(0, nv(l));
    assert(super::btsim::rk(l) == 0);
    let gi = super::btsim::group_insns(p, l, k, q2);
    assert(t == ch + gi);
    lemma_at_code_split(is, q, ch, gi);
    if super::btsim::gwide(l, max) {
        assert(gi == super::btsim::gwide_insns(q2, max, no, l.site[k], l.heads[k + 1], l));
        lemma_bstart_code_w(is, l, q2, max, no, l.site[k], l.heads[k + 1])
    } else {
        let p0 = q2 + 6 + push_len(l);
        let ps = push_insns(q2 + 6, l.site[k], l);
        let mv = super::btsim::gmove_insns(p0);
        let tl = seq![b_to(p0 + 5, l.heads[k + 1])];
        assert(gi =~= g + ps + mv + tl);
        lemma_at_code_split(is, q2, g + ps + mv, tl);
        lemma_at_code_split(is, q2, g + ps, mv);
        lemma_at_code_split(is, q2, g, ps);
        8
    }
}

/// [`lemma_bstart_code`] with the wide guard (N-lb-w, #2402): the words
/// of `btsim::gwide_insns` at `q2` (no link load, `!l.rec`).
#[verifier::spinoff_prover]
proof fn lemma_bstart_code_w(is: Seq<Insn>, l: BtLay, q2: int, max: u32, no: int, site: int, h: int) -> (o: int)
    requires
        !l.rec,
        super::btsim::gwide(l, max),
        max < 0x1000,
        0 <= nv(l),
        0 <= l.ncl,
        at_code(is, q2, super::btsim::gwide_insns(q2, max, no, site, h, l)),
    ensures
        o == 8 + super::btlookn::wguard_len(max as int, l.ncl),
        o > 8,
        at_code(is, q2, super::btsim::gbehind_insns(q2, max, no)),
        at_code(is, q2 + 6, super::btlookn::wguard_insns(q2 + 6, max, l.ncl, no)),
        at_code(is, q2 - 2 + o, push_insns(q2 - 2 + o, site, l)),
        at_code(is, q2 - 2 + o + push_len(l), super::btsim::gmove_insns(q2 - 2 + o + push_len(l))),
        at_code(is, q2 - 2 + o + 5 + push_len(l), seq![b_to(q2 - 2 + o + 5 + push_len(l), h)]),
        q2 - 2 + o + 6 + push_len(l) <= is.len(),
{
    reveal(super::btsim::gwide_insns);
    assert(super::btsim::lk_ld(l) =~= Seq::<Insn>::empty());
    assert(super::btsim::rk(l) == 0);
    super::btrun::lemma_snap_len(0, nv(l));
    super::btlookn::lemma_wguard(q2 + 6, max, l.ncl, no);
    let wl = super::btlookn::wguard_len(max as int, l.ncl);
    let u = super::btsim::ut_len(super::btsim::gset(l.ncl), l.ncl, true);
    vstd::arithmetic::mul::lemma_mul_nonnegative(max as int, u);
    assert(wl >= 2);
    let g = super::btsim::gbehind_insns(q2, max, no);
    let wg = super::btlookn::wguard_insns(q2 + 6, max, l.ncl, no);
    let p0 = q2 + 6 + wl + push_len(l);
    let ps = push_insns(q2 + 6 + wl, site, l);
    let mv = super::btsim::gmove_insns(p0);
    let tl = seq![b_to(p0 + 5, h)];
    assert(super::btsim::gwide_insns(q2, max, no, site, h, l) =~= g + wg + ps + mv + tl);
    lemma_at_code_split(is, q2, g + wg + ps + mv, tl);
    lemma_at_code_split(is, q2, g + wg + ps, mv);
    lemma_at_code_split(is, q2, g + wg, ps);
    lemma_at_code_split(is, q2, g, wg);
    8 + wl
}

/// [`lemma_bstart_step`] past its charge, at `c1` (`j1` steps from `c`):
/// the body's start `max` units back, and whether it is there.
#[verifier::spinoff_prover]
proof fn lemma_bstart_chk(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    c: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
    c1: Bm,
    j1: nat,
    max: u32,
    o: int,
) -> (w: super::btnative::Way)
    requires
        super::btsim::bt_code(is, p, l),
        super::btnative::at_body(c, mem, p, l, v, cfg, st, f),
        p.insts@[cfg.pc] matches Inst::LookStart { look, .. } && (look.kind matches LookKind::Behind { max: mx, .. }
            && mx == max),
        napl_at(p, l, cfg.pc),
        start_ok(p, l, cfg.pc),
        f >= 2,
        cfg.pc + 1 < p.insts@.len(),
        l.chg[cfg.pc + 1] > 0,
        exec_b(is, c, mem, j1) == Some(c1),
        j1 >= 1,
        c1.m.pc == c.m.pc + 2,
        regs_ok(c1.m),
        c1.blk == c.blk && c1.fr == c.fr,
        super::btnative::rel_core(c1, mem, p, l, v, st),
        c1.m.x[2] == cfg.pos,
        c1.m.x[8] + 1 <= super::check::w32(c.m.x[8]),
        super::check::w32(c1.m.x[8]) == c1.m.x[8],
        super::btnative::run_t(p, l, v, mem, cfg, st, f) == if cfg.pos - v.floor >= max as int {
            super::btnative::run_t(
                p,
                l,
                v,
                mem,
                crate::vm::spec::moved(cfg, cfg.pc + 1, cfg.pos - max as int),
                st.push(ChoiceC::Mark(cfg, crate::vm::spec::MarkKind::Look)),
                (f - 2) as nat,
            )
        } else {
            super::btnative::back_t(p, l, v, mem, st, (f - 2) as nat)
        },
        at_code(is, c.m.pc + 2, super::btsim::gbehind_insns(c.m.pc + 2, max, l.back)),
        // N-lb-w (#2402): the push at `o`, past the check (8) or past the
        // wide guard (`btsim::gwide`).
        o == 8 || (super::btsim::gwide(l, max) && max < 0x1000 && o == 8 + super::btlookn::wguard_len(
            max as int,
            l.ncl,
        ) && at_code(is, c.m.pc + 8, super::btlookn::wguard_insns(c.m.pc + 8, max, l.ncl, l.back))),
        at_code(is, c.m.pc + o, push_insns(c.m.pc + o, l.site[cfg.pc], l)),
        at_code(is, c.m.pc + o + push_len(l), super::btsim::gmove_insns(c.m.pc + o + push_len(l))),
        at_code(is, c.m.pc + o + 5 + push_len(l), seq![b_to(c.m.pc + o + 5 + push_len(l), l.heads[cfg.pc + 1])]),
        c.m.pc + o + 6 + push_len(l) <= is.len() <= 0x3_FFFF,
        0 <= c.m.pc,
    ensures
        super::btnative::way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        // N-lb-w (#2402): past the wide guard, the units walked back are
        // below 0x80 (`btutfg::grp_back`).
        o > 8 && !(w.nx is Bail) && !(w.nx is B3) ==> super::btutfg::grp_back(p, v, cfg),
        // N-lb-0 (#2402): where it lands, `spec_napl::napl_step`'s.
        !(w.nx is Bail) && !(w.nx is B3) ==> w.nx == if cfg.pos - v.floor >= max as int {
            super::btnative::Nx::Head(
                crate::vm::spec::moved(cfg, cfg.pc + 1, cfg.pos - max as int),
                st.push(ChoiceC::Mark(cfg, crate::vm::spec::MarkKind::Look)),
                (f - 2) as nat,
            )
        } else {
            super::btnative::Nx::Back(st, (f - 2) as nat)
        },
{
    let k = cfg.pc;
    let q2 = c.m.pc + 2;
    let pos = cfg.pos;
    let m = max as int;
    let no = l.back;
    let g = super::btsim::gbehind_insns(q2, max, no);
    let f2 = (f - 2) as nat;
    super::btnative::lemma_charges(p, l, k);
    assert(c1.m.x[8] <= f2);
    assert(c1.blk[super::btenc::B_FLOOR as int] == v.floor);
    super::btrun::lemma_at(is, q2, g, 0);
    super::btrun::lemma_s_ldr(is, c1, mem, 11, super::btenc::B_FLOOR);
    let d1 = exec_b(is, c1, mem, 1)->0;
    super::btrun::lemma_at(is, q2, g, 1);
    super::btrun::lemma_s(is, d1, mem, Insn::SubImm { d: 15, n: 2, imm: max });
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
    super::btrun::lemma_at(is, q2, g, 2);
    super::btrun::lemma_s_cmpreg(is, d2, mem, 11, 15);
    let d3 = exec_b(is, d2, mem, 1)->0;
    super::btrun::lemma_at(is, q2, g, 3);
    super::btrun::lemma_s_bc(is, d3, mem, Cond::Hi, no);
    let d4 = exec_b(is, d3, mem, 1)->0;
    super::btrun::lemma_then(is, c, c1, d1, mem, j1, 1);
    super::btrun::lemma_then(is, c, d1, d2, mem, j1 + 1, 1);
    super::btrun::lemma_then(is, c, d2, d3, mem, j1 + 2, 1);
    super::btrun::lemma_then(is, c, d3, d4, mem, j1 + 3, 1);
    assert(c.m.x[1] == v.s.len() && v.s.len() < 0x8000_0000_0000_0000);
    assert(0 <= v.floor);
    if v.floor > x15 {
        // Fewer than `max` units above the floor: backtrack.
        assert(!(pos - v.floor >= m));
        assert(super::btnative::rel_core(d4, mem, p, l, v, st));
        assert(super::btnative::at_back(d4, mem, p, l, v, st, f2));
        return super::btnative::Way { j: j1 + 4, e: d4, nx: super::btnative::Nx::Back(st, f2) };
    }
    super::btrun::lemma_at(is, q2, g, 4);
    super::btrun::lemma_s_cmpreg(is, d4, mem, 15, 1);
    let d5 = exec_b(is, d4, mem, 1)->0;
    super::btrun::lemma_at(is, q2, g, 5);
    super::btrun::lemma_s_bc(is, d5, mem, Cond::Hi, no);
    let d6 = exec_b(is, d5, mem, 1)->0;
    super::btrun::lemma_then(is, c, d4, d5, mem, j1 + 4, 1);
    super::btrun::lemma_then(is, c, d5, d6, mem, j1 + 5, 1);
    if x15 > c.m.x[1] {
        // The position is below `max`: the cursor wrapped.
        assert(pos < m);
        assert(!(pos - v.floor >= m));
        assert(super::btnative::rel_core(d6, mem, p, l, v, st));
        assert(super::btnative::at_back(d6, mem, p, l, v, st, f2));
        return super::btnative::Way { j: j1 + 6, e: d6, nx: super::btnative::Nx::Back(st, f2) };
    }
    assert(pos >= m);
    assert(pos - v.floor >= m);
    assert(d6.m.pc == q2 + 6);
    assert(super::btnative::rel_core(d6, mem, p, l, v, st));
    assert(x15 == pos - m);
    if o == 8 {
        return lemma_bstart_on(is, mem, p, l, v, c, cfg, st, f, d6, (j1 + 6) as nat, x15, 8);
    }
    // N-lb-w (#2402): the wide guard over the `max` units walked back
    // (`btlookn::lemma_wguard_run`): the bail exit at a unit at or above
    // 0x80 among them, else on with the cursor kept (as
    // `btgroup::lemma_behind_step_w`).
    assert(d6.m.x[2] == pos && d6.m.x[1] == v.s.len() && regs_ok(d6.m));
    let (jg, dg) = super::btlookn::lemma_wguard_run(is, d6, mem, l.ncl, max, q2 + 6, no);
    super::btrun::lemma_then(is, c, d6, dg, mem, j1 + 6, jg);
    if exists|i: int| pos - m <= i < pos && #[trigger] mem.cls[mem.subj[i] as int] as int == l.ncl - 1 {
        assert(dg.m.pc == super::btsim::b3_pc());
        return super::btnative::Way { j: j1 + 6 + jg, e: dg, nx: super::btnative::Nx::B3 };
    }
    assert(dg.m.pc == c.m.pc + o && dg.m.x[15] == x15);
    // Every unit the guard read is below 0x80 (`btutfg::grp_back`).
    assert(super::btutfg::units_ascii(v.s, pos - m, pos)) by {
        assert forall|j: int| pos - m <= j < pos implies (#[trigger] v.s[j]) < 0x80 by {
            let uu = mem.subj[j] as int;
            assert(0 <= uu < 256);
            assert(!super::btsim::in_b(l, uu));
        }
    }
    assert(super::btutfg::grp_back(p, v, cfg));
    lemma_bstart_on(is, mem, p, l, v, c, cfg, st, f, dg, (j1 + 6 + jg) as nat, x15, o)
}

/// [`lemma_bstart_step`] past its check, at `d6` (`j6` steps from `c`),
/// the body's start `x15` there: the push, the move, then on into the
/// body.
#[verifier::spinoff_prover]
proof fn lemma_bstart_on(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    c: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
    d6: Bm,
    j6: nat,
    x15: int,
    o: int,
) -> (w: super::btnative::Way)
    requires
        super::btsim::bt_code(is, p, l),
        super::btnative::at_body(c, mem, p, l, v, cfg, st, f),
        p.insts@[cfg.pc] matches Inst::LookStart { look, .. } && look.kind is Behind,
        napl_at(p, l, cfg.pc),
        start_ok(p, l, cfg.pc),
        f >= 2,
        exec_b(is, c, mem, j6) == Some(d6),
        j6 >= 1,
        // N-lb-w (#2402): the push at `o` past the start, 8 or past the
        // wide guard.
        8 <= o,
        d6.m.pc == c.m.pc + o,
        regs_ok(d6.m),
        d6.blk == c.blk && d6.fr == c.fr,
        super::btnative::rel_core(d6, mem, p, l, v, st),
        d6.m.x[2] == cfg.pos,
        super::check::w32(d6.m.x[8]) + 1 <= super::check::w32(c.m.x[8]),
        d6.m.x[15] == x15,
        0 <= x15 <= cfg.pos,
        super::btnative::run_t(p, l, v, mem, cfg, st, f) == super::btnative::run_t(
            p,
            l,
            v,
            mem,
            crate::vm::spec::moved(cfg, cfg.pc + 1, x15),
            st.push(ChoiceC::Mark(cfg, crate::vm::spec::MarkKind::Look)),
            (f - 2) as nat,
        ),
        at_code(is, c.m.pc + o, push_insns(c.m.pc + o, l.site[cfg.pc], l)),
        at_code(is, c.m.pc + o + push_len(l), super::btsim::gmove_insns(c.m.pc + o + push_len(l))),
        at_code(is, c.m.pc + o + 5 + push_len(l), seq![b_to(c.m.pc + o + 5 + push_len(l), l.heads[cfg.pc + 1])]),
        c.m.pc + o + 6 + push_len(l) <= is.len() <= 0x3_FFFF,
        0 <= c.m.pc,
        cfg.pc + 1 < p.insts@.len(),
        l.chg[cfg.pc + 1] > 0,
    ensures
        super::btnative::way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        // N-lb-0 (#2402): where it lands.
        !(w.nx is Bail) ==> w.nx == super::btnative::Nx::Head(
            crate::vm::spec::moved(cfg, cfg.pc + 1, x15),
            st.push(ChoiceC::Mark(cfg, crate::vm::spec::MarkKind::Look)),
            (f - 2) as nat,
        ),
{
    let k = cfg.pc;
    let q = c.m.pc;
    let p0 = q + o + push_len(l);
    let mv = super::btsim::gmove_insns(p0);
    let tl = seq![b_to(p0 + 5, l.heads[k + 1])];
    let st2 = st.push(ChoiceC::Mark(cfg, crate::vm::spec::MarkKind::Look));
    let f2 = (f - 2) as nat;
    super::btnative::lemma_charges(p, l, k);
    // The push (BT-link S2: no recursion beside BT-napl's frames or a
    // variable-length lookbehind).
    super::btlink::lemma_rec_excl(is, p, l);
    if l.rec {
        super::btrecurse::lemma_rec_vfree(is, p, l, cfg.pc);
    }
    let (j1, d7) = super::btgroup::lemma_push_mark(
        is,
        mem,
        p,
        l,
        v,
        d6,
        cfg,
        st,
        crate::vm::spec::MarkKind::Look,
        q + o,
    );
    super::btrun::lemma_then(is, c, d6, d7, mem, j6, j1);
    let j0 = (j6 + j1) as nat;
    if d7.m.pc == bail_pc() {
        return super::btnative::Way { j: j0, e: d7, nx: super::btnative::Nx::Bail };
    }
    // The move, then on.
    assert(d7.m.x[15] == x15);
    assert(d7.m.x[8] == d6.m.x[8]);
    super::btrun::lemma_at(is, p0, mv, 0);
    super::btref::lemma_s_addimm(is, d7, mem, 11, 15, 0);
    let d8 = exec_b(is, d7, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod(x15 as nat, m64() as nat);
    super::btrun::lemma_at(is, p0, mv, 1);
    super::btrun::lemma_s_str(is, d8, mem, 11, super::btenc::B_END);
    let d9 = exec_b(is, d8, mem, 1)->0;
    super::btrun::lemma_at(is, p0, mv, 2);
    super::btrun::lemma_s_ldr(is, d9, mem, 2, super::btenc::B_END);
    let d10 = exec_b(is, d9, mem, 1)->0;
    super::btrun::lemma_at(is, p0, mv, 3);
    super::btrun::lemma_s_cmp21(is, d10, mem);
    let d11 = exec_b(is, d10, mem, 1)->0;
    super::btrun::lemma_at(is, p0, mv, 4);
    super::btrun::lemma_s_bc(is, d11, mem, Cond::Hi, bail_pc());
    let d12 = exec_b(is, d11, mem, 1)->0;
    super::btrun::lemma_at(is, p0 + 5, tl, 0);
    super::btrun::lemma_s_b(is, d12, mem, l.heads[k + 1]);
    let e = exec_b(is, d12, mem, 1)->0;
    super::btrun::lemma_then(is, c, d7, d8, mem, j0, 1);
    super::btrun::lemma_then(is, c, d8, d9, mem, j0 + 1, 1);
    super::btrun::lemma_then(is, c, d9, d10, mem, j0 + 2, 1);
    super::btrun::lemma_then(is, c, d10, d11, mem, j0 + 3, 1);
    super::btrun::lemma_then(is, c, d11, d12, mem, j0 + 4, 1);
    super::btrun::lemma_then(is, c, d12, e, mem, j0 + 5, 1);
    let n2 = crate::vm::spec::moved(cfg, k + 1, x15);
    assert(e.blk == c.blk.update(super::btenc::B_END as int, x15));
    super::btnative::lemma_moved_vars(e.blk, l, cfg, k + 1, x15);
    assert(super::btrun::vars_enc(e.blk, l, n2));
    assert(super::btnative::rel_core(e, mem, p, l, v, st2));
    assert(super::btnative::pend(l, k + 1) == 0);
    assert(super::btnative::at_head(e, mem, p, l, v, n2, st2, f2));
    super::btnative::Way { j: j0 + 6, e, nx: super::btnative::Nx::Head(n2, st2, f2) }
}

// ---- The flag: `spec_napl::napl_prog`, computed ----

/// `lo < t <= hi`.
fn inr(t: usize, lo: usize, hi: usize) -> (b: bool)
    ensures
        b == (lo < t && t <= hi),
{
    lo < t && t <= hi
}

/// Every target of the witness automaton's moves from `k`
/// (`witness::succ`) is in `lo + 1 ..= hi`; false may also mean it could
/// not tell (a `GroupEnd`'s return, which `witness::wt_prog` excludes).
fn succ_in<U>(p: &Program<U>, k: usize, lo: usize, hi: usize) -> (r: bool)
    requires
        k < p.insts@.len(),
    ensures
        r ==> forall|t: int| #[trigger] crate::vm::witness::succ(p, k as int, t) ==> lo < t <= hi,
{
    let n = p.insts.len();
    let i = p.insts[k];
    if i.is_repeatable() || matches!(i, Inst::ExtGrapheme) {
        return inr(k + 1, lo, hi);
    }
    match i {
        Inst::Split { first, second } => inr(first as usize, lo, hi) && inr(second as usize, lo, hi),
        Inst::Jump(x) => inr(x as usize, lo, hi),
        Inst::Repeat { exit, .. } => inr(k + 1, lo, hi) && inr(exit as usize, lo, hi),
        Inst::NullCheck { exit, .. } => inr(k + 1, lo, hi) && inr(exit as usize, lo, hi),
        Inst::Cond { no, .. } => inr(k + 1, lo, hi) && inr(no as usize, lo, hi),
        Inst::Match => inr(n, lo, hi),
        Inst::Verb { verb: crate::vm::prog::Verb::Accept, .. } => inr(n, lo, hi),
        Inst::Fail => true,
        Inst::RepeatOne { .. } => k < usize::MAX - 2 && inr(k + 2, lo, hi),
        Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefCaseless { .. }
        | Inst::BackrefListCaseless { .. } => inr(k + 1, lo, hi),
        Inst::LookStart { look, end, cond_no } => {
            if matches!(look.kind, LookKind::ScanSubstring { .. }) && look.negated {
                true
            } else {
                let no_ok = match cond_no {
                    Some(no) => inr(no as usize, lo, hi),
                    None => true,
                };
                (end as usize) < usize::MAX - 1 && inr(end as usize + 1, lo, hi) && no_ok
            }
        },
        Inst::Recurse { target, .. } => inr(target as usize, lo, hi),
        Inst::GroupEnd { .. } => false,
        Inst::LookEnd => true,
        _ => inr(k + 1, lo, hi),
    }
}

/// What `witness::bodies_closed` asks of the lookaround at `s`.
pub(crate) open spec fn closed_at<U>(p: Program<U>, s: int) -> bool {
    let e = crate::vm::witness::body_end(p.insts@[s]);
    &&& s < e < p.insts@.len()
    &&& p.insts@[e] is LookEnd
    &&& forall|k: int, t: int|
        #[trigger] crate::vm::witness::in_body(&p, s, k) && k < p.insts@.len() && !crate::vm::witness::is_accept(p.insts@[k])
            && #[trigger] crate::vm::witness::succ(&p, k, t) ==> crate::vm::witness::in_body(&p, s, t)
    &&& forall|k: int|
        #[trigger] crate::vm::witness::in_body(&p, s, k) && k < p.insts@.len() && crate::vm::witness::plain_look(p.insts@[k])
            ==> crate::vm::witness::body_end(p.insts@[k]) < e
}

/// `witness::wt_prog`, checked (only the direction the flag needs): no
/// instruction the witness automaton excludes, and every lookaround's
/// body closed.
pub(crate) fn wt_prog_x<U>(p: &Program<U>) -> (r: bool)
    ensures
        r ==> crate::vm::witness::wt_prog(p),
{
    let n = p.insts.len();
    let mut k = 0;
    while k < n
        invariant
            n == p.insts@.len(),
            k <= n,
            forall|j: int| 0 <= j < k ==> !crate::vm::witness::excluded(#[trigger] p.insts@[j]),
        decreases n - k,
    {
        match p.insts[k] {
            Inst::LookStart { look, .. } => {
                if matches!(look.kind, LookKind::ScanSubstring { .. }) && look.negated {
                    return false;
                }
            },
            Inst::Recurse { .. } | Inst::GroupEnd { .. } => return false,
            _ => {},
        }
        k += 1;
    }
    let mut s = 0;
    while s < n
        invariant
            n == p.insts@.len(),
            s <= n,
            forall|j: int| 0 <= j < n ==> !crate::vm::witness::excluded(#[trigger] p.insts@[j]),
            forall|j: int| 0 <= j < s && crate::vm::witness::plain_look(#[trigger] p.insts@[j]) ==> closed_at(*p, j),
        decreases n - s,
    {
        if let Inst::LookStart { look, end, .. } = p.insts[s] {
            if !(matches!(look.kind, LookKind::ScanSubstring { .. }) && look.negated) {
                let e = end as usize;
                if e <= s || e >= n || !matches!(p.insts[e], Inst::LookEnd) {
                    return false;
                }
                let mut k = s + 1;
                while k <= e
                    invariant
                        n == p.insts@.len(),
                        s < e < n,
                        s + 1 <= k <= e + 1,
                        p.insts@[s as int] matches Inst::LookStart { end: en, .. } && en as int == e as int,
                        forall|j: int, t: int|
                            s < j < k && !crate::vm::witness::is_accept(p.insts@[j]) && #[trigger] crate::vm::witness::succ(p, j, t)
                                ==> s < t <= e,
                        forall|j: int|
                            s < j < k && crate::vm::witness::plain_look(#[trigger] p.insts@[j]) ==> crate::vm::witness::body_end(
                                p.insts@[j],
                            ) < e,
                    decreases e + 1 - k,
                {
                    let acc = matches!(p.insts[k], Inst::Verb { verb: crate::vm::prog::Verb::Accept, .. });
                    if !acc && !succ_in(p, k, s, e) {
                        return false;
                    }
                    if let Inst::LookStart { look: lk, end: ek, .. } = p.insts[k] {
                        if !(matches!(lk.kind, LookKind::ScanSubstring { .. }) && lk.negated) && ek as usize >= e {
                            return false;
                        }
                    }
                    k += 1;
                }
                proof {
                    let pp = *p;
                    assert(closed_at(pp, s as int)) by {
                        assert forall|j: int, t: int|
                            #[trigger] crate::vm::witness::in_body(&pp, s as int, j) && j < pp.insts@.len()
                                && !crate::vm::witness::is_accept(pp.insts@[j]) && #[trigger] crate::vm::witness::succ(
                                &pp,
                                j,
                                t,
                            ) implies crate::vm::witness::in_body(&pp, s as int, t) by {}
                    }
                }
            }
        }
        s += 1;
    }
    proof {
        reveal(crate::vm::witness::wt_prog);
        let pp = *p;
        assert(crate::vm::witness::bodies_closed(p)) by {
            assert forall|s: int|
                0 <= s < pp.insts@.len() && crate::vm::witness::plain_look(#[trigger] pp.insts@[s]) implies s
                < crate::vm::witness::body_end(pp.insts@[s]) < pp.insts@.len() && pp.insts@[crate::vm::witness::body_end(
                pp.insts@[s],
            )] is LookEnd by {
                assert(closed_at(pp, s));
            }
            assert forall|s: int, k: int, t: int|
                0 <= s < pp.insts@.len() && crate::vm::witness::plain_look(pp.insts@[s]) && #[trigger] crate::vm::witness::in_body(
                    &pp,
                    s,
                    k,
                ) && k < pp.insts@.len() && !crate::vm::witness::is_accept(pp.insts@[k]) && #[trigger] crate::vm::witness::succ(
                    &pp,
                    k,
                    t,
                ) implies crate::vm::witness::in_body(&pp, s, t) by {
                assert(closed_at(pp, s));
            }
            assert forall|s: int, k: int|
                0 <= s < pp.insts@.len() && crate::vm::witness::plain_look(pp.insts@[s]) && #[trigger] crate::vm::witness::in_body(
                    &pp,
                    s,
                    k,
                ) && k < pp.insts@.len() && crate::vm::witness::plain_look(pp.insts@[k]) implies crate::vm::witness::body_end(
                pp.insts@[k],
            ) < crate::vm::witness::body_end(pp.insts@[s]) by {
                assert(closed_at(pp, s));
            }
        }
    }
    true
}

/// `spec_napl::napl_prog` outside UTF mode, but for what the layout
/// checks itself (its verbs, `napl_verbs_x`; no `(*ACCEPT)`, no recursion, no assertion
/// condition), computed: a non-atomic lookaround, no negative group
/// lookaround (napl-g, #2137: a positive one may be beside it), and the
/// witness invariant's programs ([`wt_prog_x`]).
pub(crate) fn napl_x<U>(p: &Program<U>) -> (r: bool)
    ensures
        r ==> !crate::vm::spec_napl::no_napl(*p) && crate::vm::spec_napl::pos_look_g(*p) && crate::vm::witness::wt_prog(p),
        // VS-vlb: `spec_napl::napl_prog` asks these.
        r ==> !crate::vm::spec_napl::no_look_n(*p) && crate::vm::spec_vlb::no_vlb(*p),
{
    let n = p.insts.len();
    let mut any = false;
    let mut k = 0;
    while k < n
        invariant
            n == p.insts@.len(),
            k <= n,
            forall|j: int|
                0 <= j < k && #[trigger] crate::vm::spec::look_g_at(*p, j) ==> !p.insts@[j]->look.negated,
            forall|j: int| 0 <= j < k ==> !#[trigger] crate::vm::spec_vlb::look_v_at(*p, j),
            any ==> !crate::vm::spec_napl::no_napl(*p) && !crate::vm::spec_napl::no_look_n(*p),
        decreases n - k,
    {
        // napl-g (#2137): a positive group lookaround may be beside a
        // non-atomic one; a negative one stays on the VM.
        if super::btenc::look_g_x(p, k) {
            if let Inst::LookStart { look, .. } = p.insts[k] {
                if look.negated {
                    return false;
                }
            }
        }
        // VS-vlb: a lookbehind of more than one length stays on the VM.
        if let Inst::LookStart { look, .. } = p.insts[k] {
            if let LookKind::Behind { min, max } = look.kind {
                if min != max {
                    return false;
                }
            }
        }
        if look_n_x(p, k) {
            any = true;
        }
        k += 1;
    }
    any && wt_prog_x(p)
}

/// Whether every verb of `p` is one `spec::rv_verb` admits
/// (`spec::rv_verbs`, BT-napl-verb, #1886): the verbs
/// `spec_napl::napl_prog` takes. One pass over the program per verb
/// (`btrecurse::rv_free_x`, `btrecurse::rv_then_x`); `vm::bt::bt_scan`
/// and `btvalidate::layout_base` call it only for programs of fewer than
/// 0x1000 instructions.
pub(crate) fn napl_verbs_x<U>(p: &Program<U>) -> (r: bool)
    ensures
        r == crate::vm::spec::rv_verbs(*p),
{
    let n = p.insts.len();
    let mut k = 0;
    while k < n
        invariant
            n == p.insts@.len(),
            k <= n,
            forall|j: int|
                0 <= j < k && #[trigger] crate::vm::spec::verb_kind(*p, j) is Some ==> crate::vm::spec::rv_verb(*p, j),
        decreases n - k,
    {
        let c = super::btscope::verb_kind_x(p, k);
        let ok = if c == 0 {
            true
        } else if c == 1 || c == 2 || c == 3 {
            super::btrecurse::rv_free_x(p, k)
        } else if c == 4 {
            super::btrecurse::rv_then_x(p, k)
        } else {
            false
        };
        if !ok {
            proof {
                assert(crate::vm::spec::verb_kind(*p, k as int) is Some && !crate::vm::spec::rv_verb(*p, k as int));
            }
            return false;
        }
        k += 1;
    }
    true
}

/// The closed site ([`csite`]): the next site, a `LookEnd`'s (the first
/// with no site that is no one-step lookaround's), laid before the calls'
/// and the marks' (the layout takes it just before
/// `btrecurse::rec_sites`, so that it is `c0 - 1`).
/// False with no such `LookEnd` or no site left.
pub(crate) fn closed_site(p: &Program<u8>, site: &mut Vec<u32>, sitek: &mut Vec<usize>) -> (r: bool)
    requires
        old(site)@.len() == p.insts@.len(),
        p.insts@.len() <= 4096,
        old(sitek)@.len() <= 1023,
        forall|k: int| 0 <= k < p.insts@.len() ==> #[trigger] old(site)@[k] == u32::MAX || old(site)@[k] < 1023,
        super::btvalidate::sites_agree(old(site)@, old(sitek)@, p.insts@.len() as int),
        super::btvalidate::marks_order(*p, old(sitek)@, old(sitek)@.len() as int, old(sitek)@.len() as int),
        forall|s: int|
            0 <= s < old(sitek)@.len() ==> !(p.insts@[#[trigger] old(sitek)@[s] as int] is Recurse) && !(
            p.insts@[old(sitek)@[s] as int] is GroupEnd),
    ensures
        final(site)@.len() == p.insts@.len(),
        final(sitek)@.len() <= 1023,
        forall|k: int| 0 <= k < p.insts@.len() ==> #[trigger] final(site)@[k] == u32::MAX || final(site)@[k] < 1023,
        super::btvalidate::sites_agree(final(site)@, final(sitek)@, p.insts@.len() as int),
        super::btvalidate::marks_order(*p, final(sitek)@, final(sitek)@.len() as int, final(sitek)@.len() as int),
        forall|s: int|
            0 <= s < final(sitek)@.len() ==> !(p.insts@[#[trigger] final(sitek)@[s] as int] is Recurse) && !(
            p.insts@[final(sitek)@[s] as int] is GroupEnd),
{
    let n = p.insts.len();
    let mut k = 0;
    while k < n
        invariant
            n == p.insts@.len(),
            k <= n,
            site@ == old(site)@,
            sitek@ == old(sitek)@,
            site@.len() == n,
            sitek@.len() <= 1023,
            forall|q: int| 0 <= q < n ==> #[trigger] site@[q] == u32::MAX || site@[q] < 1023,
            super::btvalidate::sites_agree(site@, sitek@, n as int),
            super::btvalidate::marks_order(*p, sitek@, sitek@.len() as int, sitek@.len() as int),
            forall|s: int|
                0 <= s < sitek@.len() ==> !(p.insts@[#[trigger] sitek@[s] as int] is Recurse) && !(
                p.insts@[sitek@[s] as int] is GroupEnd),
        decreases n - k,
    {
        // A one-step lookaround's `LookEnd` keeps no site (`inst_ok`):
        // the closed site goes to another (#1877's review).
        if matches!(p.insts[k], Inst::LookEnd) && site[k] == u32::MAX && !(k >= 2 && super::btenc::look1_x(p, k - 2)) {
            if sitek.len() >= 255 {
                return false;
            }
            let s = sitek.len() as u32;
            let ghost site0 = site@;
            let ghost sitek0 = sitek@;
            site.set(k, s);
            sitek.push(k);
            proof {
                assert(sitek@ == sitek0.push(k));
                assert forall|t: int| 0 <= t < sitek@.len() implies (#[trigger] sitek@[t] as int) < n && site@[sitek@[t] as int]
                    == t as u32 by {
                    if t < sitek0.len() {
                        assert(sitek@[t] == sitek0[t]);
                        assert(sitek0[t] as int != k as int);
                    }
                }
                assert forall|q: int| 0 <= q < n implies #[trigger] site@[q] == u32::MAX || ((site@[q] as int) < sitek@.len()
                    && sitek@[site@[q] as int] == q as usize) by {
                    if q != k as int {
                        assert(site@[q] == site0[q]);
                    }
                }
                assert forall|q: int| 0 <= q < n implies #[trigger] site@[q] == u32::MAX || site@[q] < 1023 by {
                    if q != k as int {
                        assert(site@[q] == site0[q]);
                    }
                }
                assert forall|t: int| 0 <= t < sitek@.len() implies ((t >= sitek@.len()) == (
                p.insts@[#[trigger] sitek@[t] as int] is AtomicStart || p.insts@[sitek@[t] as int] is LookStart)) && ((t
                    >= sitek@.len()) == (p.insts@[sitek@[t] as int] is LookStart)) by {
                    if t < sitek0.len() {
                        assert(sitek@[t] == sitek0[t]);
                    }
                }
                assert forall|t: int| 0 <= t < sitek@.len() implies !(p.insts@[#[trigger] sitek@[t] as int] is Recurse) && !(
                p.insts@[sitek@[t] as int] is GroupEnd) by {
                    if t < sitek0.len() {
                        assert(sitek@[t] == sitek0[t]);
                    }
                }
            }
            return true;
        }
        k += 1;
    }
    false
}

// ---- The builders ----

/// The layout's bounds the builders below read.
pub(crate) open spec fn bld_pre(l: &BtLayout) -> bool {
    &&& l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS
    &&& l.fb < 0x1000
    &&& 1 <= l.c0 <= 0x400
    &&& l.m0 < 0x100
    &&& l.l0 < 0x100
}

/// Appends [`scan_n_insns`] at `q` to `out`.
pub(crate) fn scan_n_b(out: &mut Ops, q: usize, l: &BtLayout)
    requires
        q < 0x0800_1000,
        bld_pre(l),
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + scan_n_insns(q as int, l.lay()),
{
    let ghost start = old(out)@;
    let fs = 8 * (4 + nv_x(l));
    out.push(Op::LoadBlk { t: 14, k: B_ZERO });
    out.push(Op::SubImm { d: 16, n: 6, imm: fs });
    out.push(Op::CmpReg { n: 16, m: 4 });
    out.push(bc_x(q + 3, Cond::Lo, 4));
    out.push(Op::Mov { d: 6, s: 16 });
    out.push(Op::SubImm { d: 14, n: 14, imm: 1 });
    out.push(Op::LoadFrame { t: 9, k: 0 });
    out.push(Op::CmpWImm { n: 9, imm: l.c0 - 1 });
    out.push(bc_x(q + 8, Cond::Ne, q + 18));
    out.push(Op::LoadFrame { t: 11, k: 2 });
    out.push(Op::SubImm { d: 16, n: 6, imm: fs });
    out.push(Op::CmpReg { n: 16, m: 4 });
    out.push(bc_x(q + 12, Cond::Lo, 4));
    out.push(Op::Mov { d: 6, s: 16 });
    out.push(Op::SubImm { d: 14, n: 14, imm: 1 });
    out.push(Op::AddImm { d: 11, n: 11, imm: 1 });
    out.push(cbx_x(q + 16, 11, true, q + 10));
    out.push(b_to_x(q + 17, q + 1));
    proof {
        reveal(scan_n_insns);
    }
    assert(out@ =~= start + scan_n_insns(q as int, l.lay()));
}

/// Appends [`aend_insns`] at `q` to `out`.
pub(crate) fn aend_b(out: &mut Ops, q: usize, l: &BtLayout, next: usize)
    requires
        q < 0x0800_0010,
        next < 0x0800_0010,
        bld_pre(l),
        1 <= l.l0,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + aend_insns(q as int, l.lay(), next as int),
{
    let ghost start = old(out)@;
    scan_n_b(out, q, l);
    out.push(Op::CmpWImm { n: 9, imm: l.m0 });
    out.push(bc_x(q + 19, Cond::Lo, q + 1));
    out.push(Op::CmpWImm { n: 9, imm: l.l0 - 1 });
    out.push(bc_x(q + 21, Cond::Hi, 4));
    out.push(b_to_x(q + 22, next));
    proof {
        reveal(aend_insns);
    }
    assert(out@ =~= start + aend_insns(q as int, l.lay(), next as int));
}

/// Appends [`lend_insns`] at `q` to `out`.
pub(crate) fn lend_b(out: &mut Ops, q: usize, l: &BtLayout, ms: u32, next: usize)
    requires
        q < 0x0800_0010,
        next < 0x0800_0010,
        ms < 0x400,
        bld_pre(l),
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + lend_insns(q as int, l.lay(), ms as int, next as int),
{
    let ghost start = old(out)@;
    let a = q + 26;
    let d = a + 10;
    scan_n_b(out, q, l);
    out.push(Op::CmpWImm { n: 9, imm: l.l0 });
    out.push(bc_x(q + 19, Cond::Lo, q + 1));
    out.push(Op::CmpWImm { n: 9, imm: ms });
    out.push(bc_x(q + 21, Cond::Ne, 4));
    out.push(Op::LoadFrame { t: 2, k: 1 });
    out.push(Op::CmpPosLen);
    out.push(bc_x(q + 24, Cond::Hi, 4));
    out.push(Op::LoadBlk { t: 15, k: B_ZERO });
    super::btrecurse::repush_loop_b(out, a, l, d);
    out.push(Op::ChargeCalls { imm: 1 });
    out.push(bc_x(d + 1, Cond::Lo, 4));
    push_b(out, d + 2, l.c0 - 1, l);
    out.push(b_to_x(d + 13 + 2 * (nv_x(l) as usize), next));
    proof {
        reveal(lend_insns);
        super::btrun::lemma_snap_len(0, nv(l.lay()));
    }
    assert(out@ =~= start + lend_insns(q as int, l.lay(), ms as int, next as int));
}

/// `spec::local_item`, computed.
pub(crate) fn local_x(inst: Inst) -> (r: bool)
    ensures
        r == crate::vm::spec::local_item(inst),
{
    match inst {
        Inst::Char(_) | Inst::CharCaseless(..) | Inst::NotChar(_) | Inst::NotCharCaseless(..) | Inst::Any
        | Inst::AnyUnit | Inst::Class(_) | Inst::AnyNotNewline | Inst::Literal(_) | Inst::CaselessSet(_) => true,
        Inst::Prop { .. } => super::btprop::prop_item_x(inst),
        // VS-propw: the view's `\p`, local where its property converts.
        Inst::PropWide { prop, .. } => {
            let r = crate::vm::unicode::operand_known(prop);
            proof {
                reveal(crate::vm::spec_propw::propw_local);
                reveal(crate::vm::spec_prop::prop_ok);
            }
            r
        },
        _ => false,
    }
}

/// `spec_napl::look_n_at`, computed: a non-atomic positive lookaround the
/// state model runs (VS-napl).
pub(crate) fn look_n_x<U>(p: &Program<U>, pc: usize) -> (r: bool)
    ensures
        r == crate::vm::spec_napl::look_n_at(*p, pc as int),
{
    let n = p.insts.len();
    if pc >= n || super::btenc::look1_x(p, pc) {
        return false;
    }
    match p.insts[pc] {
        Inst::LookStart { look, end, cond_no } => {
            if cond_no.is_some() || look.atomic || look.negated || end as usize <= pc || end as usize >= n || !matches!(
                p.insts[end as usize],
                Inst::LookEnd
            ) {
                return false;
            }
            match look.kind {
                LookKind::Ahead => !(end as usize - pc == 2 && local_x(p.insts[pc + 1])),
                LookKind::Behind { min, max } => min == max && crate::vm::spec_lbu::behind_ok_x(p, max),
                _ => false,
            }
        },
        _ => false,
    }
}

/// [`look_n_x`] stated as the opaque `spec_napl::look_n_hid`, with what
/// `vm::bt::bt_scan`'s branch reads of it: so that the scan's
/// loop, whose other branches see the answer false, does not unfold
/// `look_n_at`.
pub(crate) fn look_n_hid_x<U>(p: &Program<U>, pc: usize) -> (r: bool)
    ensures
        r == crate::vm::spec_napl::look_n_hid(*p, pc as int),
{
    let r = look_n_x(p, pc);
    proof {
        reveal(crate::vm::spec_napl::look_n_hid);
    }
    r
}

/// `spec_napl::napl_u`, computed (BT-napl-u part c, #2365): outside UTF
/// mode true; in it, every lookbehind no condition's, no
/// `spec_napl::na_inst` one, and a one-step or group one.
pub(crate) fn napl_u_x<U>(p: &Program<U>) -> (r: bool)
    ensures
        r == crate::vm::spec_napl::napl_u(*p),
{
    reveal(crate::vm::spec_napl::napl_u);
    if !p.utf {
        return true;
    }
    let mut k = 0;
    while k < p.insts.len()
        invariant
            p.utf,
            k <= p.insts@.len(),
            forall|j: int|
                0 <= j < k && (#[trigger] p.insts@[j] matches Inst::LookStart { look, .. } && look.kind is Behind)
                    ==> p.insts@[j]->cond_no is None && (crate::vm::spec_napl::look_n_at(*p, j)
                    || !crate::vm::spec_napl::na_inst(p.insts@[j]) && (crate::vm::spec::look1_at(*p, j)
                    || crate::vm::spec::look_g_at(*p, j))),
        decreases p.insts@.len() - k,
    {
        if let Inst::LookStart { look, cond_no, .. } = &p.insts[k] {
            if let LookKind::Behind { min, max } = look.kind {
                let na = (!look.atomic && !look.negated) || min < max;
                // N-lb-0, N-lb-w (#2402): or a non-atomic one of one
                // length of at most `btlookn::LOOKN_MAX` characters
                // (`look_n_x`).
                if cond_no.is_some() || !look_n_x(p, k) && (na || !(super::btenc::look1_x(p, k)
                    || super::btenc::look_g_x(p, k))) {
                    proof {
                        reveal(crate::vm::spec_napl::napl_u);
                    }
                    return false;
                }
            }
        }
        k += 1;
    }
    proof {
        reveal(crate::vm::spec_napl::napl_u);
    }
    true
}

/// The napl arms of `btsim::inst_ok` read no mode under
/// `spec_napl::napl_u` (BT-napl-u part c, #2365), as
/// `btvlb::lemma_v_ok_nonutf` says of the variable-length lookbehinds'.
pub(crate) proof fn lemma_napl_ok_nonutf(p: Program<u8>, l: BtLay, k: int)
    requires
        crate::vm::spec_napl::napl_u(p),
    ensures
        crate::vm::spec_napl::look_n_at(super::btsim::nonutf(p), k) == crate::vm::spec_napl::look_n_at(p, k),
        start_n(super::btsim::nonutf(p), k) == start_n(p, k),
        start_ok_n(super::btsim::nonutf(p), l, k) == start_ok_n(p, l, k),
        end_ok_n(super::btsim::nonutf(p), l, k) == end_ok_n(p, l, k),
        csite_ok(super::btsim::nonutf(p), l) == csite_ok(p, l),
{
    let q = super::btsim::nonutf(p);
    assert(q.insts == p.insts);
    crate::vm::spec_napl::lemma_napl_u_same(p, q, k);
    crate::vm::spec_napl::lemma_napl_u_same(p, q, l.dw[k]);
}

/// [`napl_at`], computed.
pub(crate) fn napl_at_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    ensures
        r == napl_at(*p, l.lay(), k as int),
{
    (l.napl && look_n_x(p, k)) || super::btvlb::vlb_at_x(p, k)
}

/// [`start_ok`], computed.
pub(crate) fn start_ok_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
    ensures
        r == start_ok(*p, l.lay(), k as int),
{
    if super::btscs::own_s_x(p, l, k) {
        super::btscs::scs_ok_x(p, l, k)
    } else if super::btvlb::vlb_at_x(p, k) {
        super::btvlb::v_ok_x(p, l, k)
    } else {
        start_ok_n_x(p, l, k)
    }
}

/// [`start_ok_n`], computed.
pub(crate) fn start_ok_n_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
    ensures
        r == start_ok_n(*p, l.lay(), k as int),
{
    let ghost lay = l.lay();
    let n = p.insts.len();
    let ns = l.sitek.len();
    if k + 1 >= n || l.rec || l.m0 > l.l0 || l.l0 as usize > ns || l.l0 >= 0x100 {
        return false;
    }
    let site = l.site[k];
    assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
    if site == u32::MAX || site as usize >= ns {
        return false;
    }
    match p.insts[k] {
        Inst::LookStart { look, end, cond_no } => cond_no.is_none() && k < end as usize && (end as usize) < n - 1
            && match look.kind {
            // N-lb-w (#2402): with the bail class, of at most
            // `btlookn::LOOKN_MAX` characters.
            LookKind::Behind { max, .. } => max < 0x1000 && (!l.bail || max <= super::btlookn::LOOKN_MAX),
            // BT-napl-u part b: with the bail class, a lookahead's.
            LookKind::Ahead => true,
            _ => !l.bail,
        },
        _ => false,
    }
}

/// [`csite_ok`], computed.
pub(crate) fn csite_ok_x(p: &Program<u8>, l: &BtLayout) -> (r: bool)
    requires
        l.sized(*p),
    ensures
        r == csite_ok(*p, l.lay()),
{
    let ghost lay = l.lay();
    if l.c0 < 1 || l.c0 as usize > l.sitek.len() {
        return false;
    }
    let s = l.sitek[(l.c0 - 1) as usize];
    assert(lay.sitek[csite(lay)] == s as int);
    s < p.insts.len() && matches!(p.insts[s], Inst::LookEnd)
}

/// [`end_ok`], computed.
pub(crate) fn end_ok_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
    ensures
        r == end_ok(*p, l.lay(), k as int),
{
    if super::btscs::own_s_x(p, l, k) {
        super::btscs::scs_ok_x(p, l, k)
    } else if super::btvlb::own_v_x(p, l, k) {
        super::btvlb::v_ok_x(p, l, k)
    } else {
        end_ok_n_x(p, l, k)
    }
}

/// [`end_ok_n`], computed.
pub(crate) fn end_ok_n_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
    ensures
        r == end_ok_n(*p, l.lay(), k as int),
{
    let ghost lay = l.lay();
    let n = p.insts.len();
    let ns = l.sitek.len();
    // BT-napl-u part b: with the bail class too.
    if k + 1 >= n || l.rec || l.m0 > l.l0 || l.l0 as usize > ns || l.l0 >= 0x100 || !csite_ok_x(p, l) {
        return false;
    }
    let site = l.site[k];
    assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
    match p.insts[k] {
        Inst::AtomicEnd => site == u32::MAX && l.m0 < l.l0,
        Inst::LookEnd => {
            if !(site == u32::MAX || site == l.c0 - 1) {
                return false;
            }
            let j = l.dw[k] as usize;
            assert(lay.dw[k as int] == j as int);
            if j >= k || !(l.napl && (look_n_x(p, j) || super::btnaplg::gend_dw_x(p, j))) {
                return false;
            }
            let sj = l.site[j];
            assert(lay.site[j as int] == if sj == u32::MAX { -1int } else { sj as int });
            match p.insts[j] {
                Inst::LookStart { end, .. } => end as usize == k && sj != u32::MAX && (sj as usize) < ns && (l.l0
                    as usize) < ns,
                _ => false,
            }
        },
        _ => false,
    }
}

/// [`own_n`], computed.
pub(crate) fn own_n_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
    ensures
        r == own_n(*p, l.lay(), k as int),
{
    proof {
        lemma_start_n(*p, k as int);
    }
    super::btscs::own_s_x(p, l, k) || super::btvlb::own_v_x(p, l, k) || l.napl && match p.insts[k] {
        Inst::AtomicEnd => true,
        Inst::LookEnd => !(k >= 2 && super::btenc::look1_x(p, k - 2)),
        Inst::LookStart { .. } => look_n_x(p, k),
        _ => false,
    }
}

/// [`end_len`], computed.
pub(crate) fn end_len_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        super::btsim::inst_ok(*p, l.lay(), k as int),
        own_n(*p, l.lay(), k as int),
    ensures
        r as int == end_len(*p, l.lay(), k as int),
        // N-lb-w (#2402): a lookbehind's start with the wide guard is past
        // 0x1000 (`btvalidate::group_len_x`).
        r <= 0x8002,
{
    if super::btscs::own_s_x(p, l, k) {
        // BT-scs: a scan_substring's start or end.
        proof {
            reveal(super::btsim::inst_ok);
        }
        assert(super::btscs::scs_ok(*p, l.lay(), k as int));
        super::btscs::body_s_len_x(p, l, k)
    } else if super::btvlb::own_v_x(p, l, k) {
        proof {
            reveal(super::btsim::inst_ok);
            if p.insts@[k as int] is LookStart {
                assert(start_ok(*p, l.lay(), k as int));
            } else {
                assert(end_ok(*p, l.lay(), k as int));
            }
        }
        super::btvlb::vbody_len_x(p, l, k)
    } else if matches!(p.insts[k], Inst::AtomicEnd) {
        23
    } else if matches!(p.insts[k], Inst::LookStart { .. }) {
        proof {
            lemma_start_n(*p, k as int);
            crate::vm::spec_napl::lemma_look_n_apart(*p, k as int);
            // N-lb-w (#2402): with the bail class, a lookbehind's start
            // takes the wide guard (`btsim::gwide`).
            reveal(super::btsim::inst_ok);
            assert(start_ok(*p, l.lay(), k as int));
        }
        2 + super::btvalidate::group_len_x(p, l, k)
    } else if super::btnaplg::gend_dw_x(p, l.dw[k] as usize) {
        // napl-g (#2137): a positive group lookaround's end.
        assert(l.lay().dw[k as int] == l.dw[k as int] as int);
        26
    } else {
        39 + 11 + 2 * (nv_x(l) as usize)
    }
}

/// Appends [`end_insns`] for the end at `k` ([`own_n`]) at `q` to `out`.
pub(crate) fn end_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] super::btsim::inst_ok(*p, l.lay(), j),
        own_n(*p, l.lay(), k as int),
        q < 0x0800_0008,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + end_insns(*p, l.lay(), k as int, q as int),
{
    let ghost lay = l.lay();
    let ghost start = old(out)@;
    assert(super::btsim::inst_ok(*p, lay, k as int));
    proof {
        reveal(super::btsim::inst_ok);
    }
    // BT-scs: a scan_substring's start or end.
    if super::btscs::own_s_x(p, l, k) {
        assert(super::btscs::scs_ok(*p, lay, k as int));
        super::btscs::body_s_b(out, p, l, k, q);
        return;
    }
    // BT-vlb: a variable-length lookbehind's start or end.
    if super::btvlb::own_v_x(p, l, k) {
        proof {
            if p.insts@[k as int] is LookStart {
                assert(start_ok(*p, lay, k as int));
            } else {
                assert(end_ok(*p, lay, k as int));
            }
        }
        super::btvlb::vbody_b(out, p, l, k, q);
        return;
    }
    if matches!(p.insts[k], Inst::LookStart { .. }) {
        // A non-atomic lookaround's start: a call charged, then a group
        // lookaround's start.
        proof {
            lemma_start_n(*p, k as int);
            crate::vm::spec_napl::lemma_look_n_apart(*p, k as int);
        }
        out.push(Op::ChargeCalls { imm: 1 });
        out.push(bc_x(q + 1, Cond::Lo, 4));
        let ghost mid = out@;
        assert(mid == start + chg_insns(q as int, 1));
        super::btvalidate::group_b(out, p, l, k, q + 2);
        assert(out@ =~= start + end_insns(*p, lay, k as int, q as int));
        return;
    }
    assert(end_ok(*p, lay, k as int));
    let nh = l.heads[k + 1];
    assert(lay.heads[k + 1] == nh as int);
    assert(l.sitek@.len() <= 1023);
    if matches!(p.insts[k], Inst::AtomicEnd) {
        aend_b(out, q, l, nh);
    } else {
        let j = l.dw[k] as usize;
        assert(lay.dw[k as int] == j as int);
        let ms = l.site[j];
        assert(lay.site[j as int] == ms as int);
        if super::btnaplg::gend_dw_x(p, j) {
            // napl-g (#2137): a positive group lookaround's end.
            super::btnaplg::gend_b(out, q, l, ms, nh);
        } else {
            lend_b(out, q, l, ms, nh);
        }
    }
}

/// Appends the body (`btsim::body_insns`) of a lookaround's or a group's
/// part at `k` to `out`: a one-step lookaround's, this module's
/// ([`own_n`], [`end_b`]) or a group's (`btvalidate::group_b`).
/// `btvalidate::tmpl_b`'s arm for them, on a prover of its own.
#[verifier::spinoff_prover]
pub(crate) fn grp_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] super::btsim::inst_ok(*p, l.lay(), j),
        p.insts@[k as int] is LookStart || p.insts@[k as int] is LookEnd || p.insts@[k as int] is AtomicStart
            || p.insts@[k as int] is AtomicEnd,
        q < 0x0800_0008,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + super::btsim::body_insns(*p, l.lay(), k as int, q as int),
{
    let one = match p.insts[k] {
        Inst::LookStart { .. } => super::btenc::look1_x(p, k),
        Inst::LookEnd => k >= 2 && super::btenc::look1_x(p, k - 2),
        _ => false,
    };
    assert(one == (super::btsim::look1_part(*p, k as int) && !(p.insts@[k as int] is AtomicStart
        || p.insts@[k as int] is AtomicEnd)));
    if one {
        super::btvalidate::look1_b(out, p, l, k, q);
    } else if own_n_x(p, l, k) {
        end_b(out, p, l, k, q);
    } else {
        super::btvalidate::group_b(out, p, l, k, q);
    }
}

/// Appends [`closed_res_insns`] at `q` to `out`.
pub(crate) fn closed_res_b(out: &mut Ops, q: usize, l: &BtLayout)
    requires
        q < 0x0800_0010,
        l.back < 0x1000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + closed_res_insns(l.lay(), q as int),
{
    let ghost start = old(out)@;
    out.push(Op::ChargeCalls { imm: 1 });
    out.push(bc_x(q + 1, Cond::Lo, 4));
    out.push(b_to_x(q + 2, l.back));
    assert(out@ =~= start + closed_res_insns(l.lay(), q as int));
}


/// [`lres_len`], computed.
pub(crate) fn lres_len_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
    ensures
        r as int == lres_len(*p, l.lay(), k as int),
        r <= 0x1000,
{
    if matches!(p.insts[k], Inst::Match) {
        9
    } else if super::btvlb::own_v_x(p, l, k) {
        19 + 11 + 2 * (nv_x(l) as usize)
    } else {
        3
    }
}

/// Appends [`lres_insns`] for the site at the `LookEnd` `k` at `q` to
/// `out`.
pub(crate) fn lres_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is LookEnd || p.insts@[k as int] is Match,
        super::btsim::inst_ok(*p, l.lay(), k as int),
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + lres_insns(*p, l.lay(), k as int, q as int),
{
    proof {
        reveal(lres_insns);
    }
    if matches!(p.insts[k], Inst::Match) {
        // BT-scs: the restore site's resume.
        super::btscs::rs_res_b(out, q, l);
    } else if super::btvlb::own_v_x(p, l, k) {
        proof {
            reveal(super::btsim::inst_ok);
            assert(end_ok(*p, l.lay(), k as int));
        }
        super::btvlb::vres_at_b(out, p, l, k, q);
    } else {
        closed_res_b(out, q, l);
    }
}


// ---- BT-vlb: the resume at a `LookEnd`'s site ----

/// The facts of [`lres_insns`]: a retry's (`btvlb::vres_f`), else the
/// closed site's charge and branch back.
pub(crate) open spec fn lres_f(p: Program<u8>, l: BtLay, k: int) -> Seq<Facts> {
    if p.insts@[k] is Match {
        super::btscs::rs_res_f()
    } else if super::btvlb::own_v(p, l, k) {
        super::btvlb::vres_f(l)
    } else {
        chg_f(1, rs()) + seq![bd()]
    }
}

/// The retry's resume at `q` ([`lres_insns`] of a variable-length
/// lookbehind's `LookEnd`) is certified: `btvlb::lemma_vres_cert`, its
/// body's head charged as it follows the `LookStart`.
#[verifier::spinoff_prover]
proof fn lemma_vres_closed(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int)
    requires
        lctx(is, fs, sh, l),
        0 <= k < p.insts@.len(),
        p.insts@[k] is LookEnd,
        super::btvlb::own_v(p, l, k),
        q == l.res[l.site[k]],
        super::btsim::resume_insns(p, l, k) == lres_insns(p, l, k, q),
        super::btcert::res_f(p, l, k) == lres_f(p, l, k),
        at_code(is, q, super::btsim::resume_insns(p, l, k)),
        at_f(fs, q, super::btcert::res_f(p, l, k)),
        q + super::btsim::resume_insns(p, l, k).len() <= is.len(),
        8 <= q,
        super::btsim::inst_ok(p, l, k),
        forall|j: int| 0 <= j < p.insts@.len() && #[trigger] l.chg[j] > 0 ==> super::btcert::hd_at(fs, l, j),
        forall|j: int| 0 <= j < p.insts@.len() ==> 0 <= #[trigger] l.chg[j] && (l.chg[j] == 0 ==> j >= 1 && super::btsim::straight(p.insts@[j - 1])),
    ensures
        super::btcert::res_f(p, l, k).len() == super::btsim::resume_insns(p, l, k).len() >= 1,
        super::btcert::res_f(p, l, k)[0] == rs(),
        forall|x: int| q <= x < q + super::btsim::resume_insns(p, l, k).len() ==> #[trigger] lok(is, fs, sh, x),
{
    reveal(super::btsim::inst_ok);
    reveal(lres_insns);
    assert(end_ok(p, l, k));
    let j = l.dw[k];
    assert(0 <= j < k);
    assert(p.insts@[j] is LookStart);
    assert(l.chg[j + 1] > 0) by {
        if l.chg[j + 1] == 0 {
            assert(super::btsim::straight(p.insts@[j + 1 - 1]));
        }
    }
    assert(super::btcert::hd_at(fs, l, j + 1));
    super::btvlb::lemma_vres_len(q, l, l.site[j], l.site[k], l.heads[j + 1], l.back);
    super::btvlb::lemma_vres_f_len(l);
    super::btvlb::lemma_vres_cert(is, fs, sh, l, q, l.site[j], l.site[k], l.heads[j + 1], l.back);
}

/// [`lres_insns`] at `q` keeps the flags rule: `btemit::flags::lemma_resume`'s
/// arm for a `LookEnd`'s site.
pub(crate) proof fn lemma_lres_flags(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        super::btemit::flags::bctx(is, l),
        super::btsim::charges_ok(p, l),
        1 <= nv(l),
        0 <= k < p.insts@.len() == l.heads.len(),
        p.insts@[k] is LookEnd || p.insts@[k] is Match,
        super::btsim::inst_ok(p, l, k),
        at_code(is, q, lres_insns(p, l, k, q)),
        0 <= q,
    ensures
        aflags_in(is, q, q + lres_insns(p, l, k, q).len()),
        lres_insns(p, l, k, q).len() > 0 && super::op::land(is[q]),
{
    reveal(lres_insns);
    let t = lres_insns(p, l, k, q);
    if p.insts@[k] is Match {
        // BT-scs: the restore site's resume.
        super::btscs::lemma_rs_res_len(l, q);
        super::btscs::lemma_rs_res_flags(is, l, q);
        super::emit::flags::lemma_at(is, q, t, q);
        return;
    }
    if super::btvlb::own_v(p, l, k) {
        reveal(super::btsim::inst_ok);
        reveal(super::btsim::charges_ok);
        assert(end_ok(p, l, k));
        let j = l.dw[k];
        assert(l.chg[j + 1] > 0) by {
            if l.chg[j + 1] == 0 {
                assert(super::btsim::straight(p.insts@[j + 1 - 1]));
            }
        }
        assert(lab(is, l.heads[j + 1]));
        super::btvlb::lemma_vres_len(q, l, l.site[j], l.site[k], l.heads[j + 1], l.back);
        super::btvlb::lemma_vres_flags(is, l, q, l.site[j], l.site[k], l.heads[j + 1], l.back);
        super::emit::flags::lemma_at(is, q, t, q);
    } else {
        assert(t == closed_res_insns(l, q));
        assert forall|x: int| q <= x < q + t.len() implies #[trigger] aflag_at(is, x) by {
            super::emit::flags::lemma_at(is, q, t, x);
            lemma_br(x, l.back);
            lemma_br(x, bail_pc());
        }
        super::emit::flags::lemma_at(is, q, t, q);
    }
}

/// [`lres_insns`] is `btlowered::lowered`: `btlowered::lemma_resume`'s arm
/// for a `LookEnd`'s site.
pub(crate) proof fn lemma_lres_lowered(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is LookEnd || p.insts@[k] is Match,
        super::btsim::inst_ok(p, l, k),
    ensures
        super::btlowered::lowered(lres_insns(p, l, k, q), super::btlowered::cx(l)),
{
    reveal(lres_insns);
    if p.insts@[k] is Match {
        // BT-scs: the restore site's resume.
        super::btscs::lemma_rs_res_lowered(l, q);
        return;
    }
    if super::btvlb::own_v(p, l, k) {
        reveal(super::btsim::inst_ok);
        assert(end_ok(p, l, k));
        let j = l.dw[k];
        super::btvlb::lemma_vres_lowered(q, l, l.site[j], l.site[k], l.heads[j + 1], l.back);
    }
}


/// [`lres_insns`] starts with an `op::land`, a charge but at the restore
/// site (BT-scs, an `add`): `btemit::flags::lemma_res_first`'s arm for a
/// `LookEnd`'s site.
pub(crate) proof fn lemma_lres_first(p: Program<u8>, l: BtLay, k: int, q: int)
    ensures
        lres_insns(p, l, k, q).len() > 0,
        super::op::land(lres_insns(p, l, k, q)[0]),
{
    reveal(super::btvlb::vres_insns);
    reveal(super::btscs::rs_res_insns);
    reveal(lres_insns);
}


/// [`lres_insns`]' words: `btvalidate::lemma_resume_len`'s arm for a
/// `LookEnd`'s site.
pub(crate) proof fn lemma_lres_len(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= nv(l),
    ensures
        lres_insns(p, l, k, q).len() == lres_len(p, l, k),
{
    reveal(lres_insns);
    super::btscs::lemma_rs_res_len(l, q);
    if super::btvlb::own_v(p, l, k) {
        super::btvlb::lemma_vres_len(q, l, l.site[l.dw[k]], l.site[k], l.heads[l.dw[k] + 1], l.back);
    }
}

/// [`lres_f`] is as long as [`lres_insns`] and starts with `btcert::rs`:
/// `btcert::lemma_res_f_len`'s arm for a `LookEnd`'s site.
pub(crate) proof fn lemma_lres_f_len(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        1 <= nv(l),
    ensures
        lres_f(p, l, k).len() == lres_insns(p, l, k, q).len(),
        lres_f(p, l, k).len() > 0,
        lres_f(p, l, k)[0] == rs(),
{
    reveal(lres_insns);
    super::btscs::lemma_rs_res_len(l, q);
    if super::btvlb::own_v(p, l, k) {
        super::btvlb::lemma_vres_len(q, l, l.site[l.dw[k]], l.site[k], l.heads[l.dw[k] + 1], l.back);
        super::btvlb::lemma_vres_f_len(l);
        assert(push_f(l, bd()).len() == push_len(l));
    }
}

} // verus!
