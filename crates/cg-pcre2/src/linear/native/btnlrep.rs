//! BT-R-rep (#1784 part 2, verus/theorems/JIT-NL2.md): the templates of a
//! greedy or possessive `RepeatOne` over `\R` (`Inst::AnyNewline`) outside
//! UTF mode, with their certificate (JS1, JS2), the flags rule, JS7 and
//! their run (JS3': [`lemma_nlrep_go`], [`lemma_nlrep_resume`], from
//! [`nlrep_code`]), and their dispatch (slice 4): `btsim::body_insns`,
//! `resume_insns` and `inst_ok` ([`nlrep_ok`]) name them,
//! [`lemma_nlrep_code`] proves [`nlrep_code`] from `bt_code`, the
//! certificate's, flags rule's and JS7's arms ([`lemma_body_nlrep_cert`],
//! [`lemma_res_nlrep`]), the emitter's builders ([`nlrep_body_b`],
//! [`nlrep_res_b`]) and `vm::bt::bt_scan`'s admission ([`nlrep_scan_x`]).
//!
//! How each sequence answers the state model's step (vm/nlrep.rs):
//!
//! - The body ([`nlrep_insns`]) is `nrep_start`'s greedy or possessive
//!   arm. Its first loop takes `min` `\R`s, each the lone template
//!   (`btnl::nl_insns`) failing to the backtrack routine: `take_nl` of
//!   `min` from the position, the repeat failing short of it. The
//!   floor, where the minimum ended (`take_nl(.., min).1`), goes to x14
//!   (`mov x17, x2; add x14, x17, x15` with the count x15 at zero). Its
//!   second loop takes at most the counts past the minimum (block word
//!   `d + 1`), each `\R` failing to the loop's end with the position
//!   kept: `take_nl` of the rest from the floor, so the whole run is
//!   `take_nl(.., rep_want)` split at `min` (`nlrep::lemma_take_nl_split`).
//!   A greedy repeat then pushes its frame (the end in x2, the floor in
//!   x14 as its aux) when the end is past the floor, `rep_choice`'s
//!   `Rep(pc, end, floor)`; a possessive one pushes none.
//! - The resume ([`nlrep_res_insns`]) is `nrep_back`'s greedy arm, from
//!   the frame the backtrack routine popped (x2 the run's end, x14 its
//!   floor): it charges its step, bails at or below the floor
//!   (`RepNext::Stuck`), gives back one unit (`give_back_spec` of `Any`
//!   outside UTF mode), and at the floor goes on without a frame. Above
//!   it, where the unit given back is an LF and the one before it a CR
//!   (`lf_after_cr`), it gives that CR back too (`give_back_n`), and it
//!   pushes the frame again while the end is above the floor.
//!
//! The data words the dispatch lays out (slice 4) are `min` at `d` and the
//! counts past it at `d + 1`: `btsim::rep_data(min, max, Lazy)`'s figure,
//! `u64::MAX` for no bound, which a run never counts down (each `\R` moves
//! the position on). A `RepeatOne` with `max < min` takes `min` here where
//! `nrep_start` fails; the dispatch admits only `min <= max`.

use vstd::prelude::*;

use super::btnl::nl_b;
use super::btvalidate::{BtLayout, b_to_x, bc_x};
use super::check::Cond;
use super::op::{Op, Ops};

#[cfg(verus_keep_ghost)]
use super::btcert::{
    at_f, bd, chg_f, fcf, fu, fx2f, hd, lctx, lemma_at_f_split, lemma_b_hd, lemma_br, lok, lp,
    push_f, rep_pre, rs, same, ut_out,
};
#[cfg(verus_keep_ghost)]
use super::btcheck::{Facts, Shape};
#[cfg(verus_keep_ghost)]
use super::btnl::{lemma_nl_len, nl_head, nl_insns, nl_len, nl_lt, nl_ones, nl_t, nl_tail};
#[cfg(verus_keep_ghost)]
use super::btrun::lemma_at;
#[cfg(verus_keep_ghost)]
use super::btsim::{BtLay, b_to, bail_pc, bc, cbx, chg_insns, nsites, nv, push_insns, push_len};
#[cfg(verus_keep_ghost)]
use super::check::Insn;
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
use crate::vm::prog::RepeatMode;
// JS3' (slice 3).
#[cfg(verus_keep_ghost)]
use super::btnative::{
    Nx, Way, at_body, at_resume_rep, back_t, lemma_charges, lemma_moved_vars, lemma_way_after,
    rel_core, rep_t, run_t, way_ok, way_reads,
};
#[cfg(verus_keep_ghost)]
use super::btnl::{
    lemma_cmpb, lemma_nl_byte, lemma_nl_ones, lemma_nl_run, nl_byte, nl_pre, nl_uni,
};
#[cfg(verus_keep_ghost)]
use super::btrep::{
    kept_loop, kept_rep, lemma_rep_cont, lemma_rep_push, lemma_s_addreg, lemma_s_cbx, lemma_s_mov,
    lemma_s_subimm, lemma_s_subx2, lemma_vm_rep_cs, rep_args,
};
#[cfg(verus_keep_ghost)]
use super::btrun::{
    kept29, lemma_charge, lemma_s_add2, lemma_s_b, lemma_s_bc, lemma_s_cmp21, lemma_s_cmpreg,
    lemma_s_ldr, lemma_s_unit, lemma_then, place, regs_ok,
};
#[cfg(verus_keep_ghost)]
use super::btsim::{BMem, Bm, bt_code, chg_len, d0, data_at, exec_b, rep_data};
#[cfg(verus_keep_ghost)]
use super::btutf::{reads_ascii, reads_back};
#[cfg(verus_keep_ghost)]
use crate::vm::nlrep::{
    give_back_n, lemma_take_nl_bounds, lemma_take_nl_prefix, lemma_take_nl_split,
    lemma_take_nl_width, lf_after_cr, nl_rep, nrep_back, nrep_start, take_nl,
};
use crate::vm::prog::{Bsr, Inst, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    AttemptView, Choice, ChoiceC, Config, RepNext, give_back_spec, moved, push_lift, rep_choice,
    rep_want, vm_back_cs, vm_rep_cs, vm_run_cs,
};

verus! {

// ---- The templates ----

/// One loop of the run at its head `h`: `cbz x15` past it when the count
/// is spent, one `\R` failing to `fail`, the count down and the back edge.
pub(crate) open spec fn nlr_loop(h: int, fail: int, uni: bool) -> Seq<Insn> {
    let n = nl_len(uni);
    seq![cbx(h, 15, false, h + 3 + n)] + nl_insns(h + 1, fail, uni) + seq![
        Insn::SubImm { d: 15, n: 15, imm: 1 },
        b_to(h + 2 + n, h),
    ]
}

/// Between the loops: the floor into x14 (x15 is zero there), and the
/// counts past the minimum into x15.
pub(crate) open spec fn nlr_mid(d: u32) -> Seq<Insn> {
    seq![Insn::Mov { d: 17, s: 2 }, Insn::AddReg { d: 14, n: 17, m: 15 }, Insn::LdrBlk { t: 15, k: (d + 1) as u32 }]
}

/// After the run at `done`: a greedy repeat's frame, pushed when the end
/// is past the floor, then on to `nh`; a possessive one's branch on.
pub(crate) open spec fn nlr_tail(done: int, l: BtLay, st: int, nh: int, greedy: bool) -> Seq<Insn> {
    if greedy {
        let nx = done + 2 + push_len(l);
        seq![Insn::CmpReg { n: 2, m: 14 }, bc(done + 1, Cond::Ls, nx)] + push_insns(done + 2, st, l) + seq![b_to(nx, nh)]
    } else {
        seq![b_to(done, nh)]
    }
}

/// [`nlr_tail`]'s words.
pub(crate) open spec fn nlr_tail_len(l: BtLay, greedy: bool) -> int {
    if greedy {
        3 + push_len(l)
    } else {
        1
    }
}

/// Where the second loop's head is.
pub(crate) open spec fn nlr_h2(q: int, uni: bool) -> int {
    q + nl_len(uni) + 7
}

/// Where the run ends.
pub(crate) open spec fn nlr_done(q: int, uni: bool) -> int {
    q + 2 * nl_len(uni) + 10
}

/// The body's words.
pub(crate) open spec fn nlrep_len(l: BtLay, mode: RepeatMode, uni: bool) -> int {
    2 * nl_len(uni) + 10 + nlr_tail_len(l, mode == RepeatMode::Greedy)
}

/// The forward template of the greedy or possessive `RepeatOne` over `\R`
/// at `k` (at `q`; BT-R-rep): the minimum's count from block word `d`, the
/// loop of the minimum's `\R`s to the backtrack routine, the floor, the
/// loop of the counts past it, and a greedy repeat's frame.
#[verifier::opaque]
pub(crate) open spec fn nlrep_insns(q: int, l: BtLay, k: int, mode: RepeatMode, uni: bool) -> Seq<Insn> {
    let d = l.dw[k] as u32;
    seq![Insn::LdrBlk { t: 15, k: d }] + nlr_loop(q + 1, l.back, uni) + nlr_mid(d) + nlr_loop(
        nlr_h2(q, uni),
        nlr_done(q, uni),
        uni,
    ) + nlr_tail(nlr_done(q, uni), l, l.site[k], l.heads[k + 2], mode == RepeatMode::Greedy)
}

/// The resume's give-back at `q` ([`nlrep_res_insns`] past its charge), to
/// `cont` with no frame: bail at or below the floor, one unit back, on at
/// the floor; a CR before an LF given back goes too; then to `cont` at
/// the floor, else on to the push at `q + 15`.
pub(crate) open spec fn nlr_give(q: int, cont: int) -> Seq<Insn> {
    let pp = q + 13;
    seq![
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 1, Cond::Ls, bail_pc()),
        Insn::SubX2 { t: 2 },
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 4, Cond::Ls, cont),
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::CmpImm { n: 9, imm: 0x0a },
        bc(q + 7, Cond::Ne, pp),
        Insn::SubX2 { t: 2 },
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::CmpImm { n: 9, imm: 0x0d },
        bc(q + 11, Cond::Eq, pp),
        Insn::AddX2,
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 14, Cond::Ls, cont),
    ]
}

/// The resume's words.
pub(crate) open spec fn nlrep_res_len(l: BtLay) -> int {
    18 + push_len(l)
}

/// The resume template of the greedy `RepeatOne` over `\R` at `k`, at
/// `q0` (its site's resume): the step's charge, the give-back
/// ([`nlr_give`]), the frame again, and on to the head after the item.
#[verifier::opaque]
pub(crate) open spec fn nlrep_res_insns(q0: int, l: BtLay, k: int) -> Seq<Insn> {
    let q = q0 + 2;
    let cont = q + 15 + push_len(l);
    chg_insns(q0, 1) + nlr_give(q, cont) + push_insns(q + 15, l.site[k], l) + seq![b_to(cont, l.heads[k + 2])]
}

/// [`nlrep_insns`]'s parts, where they are, and its length.
pub(crate) proof fn lemma_nlrep_len(q: int, l: BtLay, k: int, mode: RepeatMode, uni: bool)
    requires
        0 <= nv(l),
    ensures
        nlr_loop(q + 1, l.back, uni).len() == nl_len(uni) + 3,
        nlr_loop(nlr_h2(q, uni), nlr_done(q, uni), uni).len() == nl_len(uni) + 3,
        nlr_tail(nlr_done(q, uni), l, l.site[k], l.heads[k + 2], mode == RepeatMode::Greedy).len() == nlr_tail_len(
            l,
            mode == RepeatMode::Greedy,
        ),
        nlrep_insns(q, l, k, mode, uni) == seq![Insn::LdrBlk { t: 15, k: l.dw[k] as u32 }] + nlr_loop(q + 1, l.back, uni)
            + nlr_mid(l.dw[k] as u32) + nlr_loop(nlr_h2(q, uni), nlr_done(q, uni), uni) + nlr_tail(
            nlr_done(q, uni),
            l,
            l.site[k],
            l.heads[k + 2],
            mode == RepeatMode::Greedy,
        ),
        nlrep_insns(q, l, k, mode, uni).len() == nlrep_len(l, mode, uni),
{
    reveal(nlrep_insns);
    lemma_nl_len(q + 2, l.back, uni);
    lemma_nl_len(nlr_h2(q, uni) + 1, nlr_done(q, uni), uni);
    super::btrun::lemma_snap_len(0, nv(l));
}

/// [`nlrep_res_insns`]'s parts and length.
pub(crate) proof fn lemma_nlrep_res_len(q0: int, l: BtLay, k: int)
    requires
        0 <= nv(l),
    ensures
        nlrep_res_insns(q0, l, k) == chg_insns(q0, 1) + nlr_give(q0 + 2, q0 + 17 + push_len(l)) + push_insns(
            q0 + 17,
            l.site[k],
            l,
        ) + seq![b_to(q0 + 17 + push_len(l), l.heads[k + 2])],
        nlrep_res_insns(q0, l, k).len() == nlrep_res_len(l),
        push_insns(q0 + 17, l.site[k], l).len() == push_len(l),
{
    reveal(nlrep_res_insns);
    super::btrun::lemma_snap_len(0, nv(l));
}

} // verus!

verus! {

// ---- JS1 and JS2: the facts ----

/// The facts of the lone `\R` template (`btnl::nl_insns`) inside a loop
/// of the run: `btnl::nl_f`'s, from the loop head's [`lp`].
#[verifier::opaque]
pub(crate) open spec fn nlp_f(uni: bool) -> Seq<Facts> {
    let s = lp();
    let o = ut_out(s);
    seq![s, fcf(s), nl_lt(s)] + same(nl_len(uni) - 9, fu(s)) + seq![o, fcf(o), nl_lt(o), fu(o), fu(o), fu(s)]
}

/// [`nlp_f`]'s length and its words.
pub(crate) proof fn lemma_nlp_f(uni: bool)
    ensures
        nlp_f(uni).len() == nl_len(uni),
        nlp_f(uni)[0] == lp(),
        nlp_f(uni)[1] == fcf(lp()),
        nlp_f(uni)[2] == nl_lt(lp()),
        forall|j: int| 3 <= j < nl_len(uni) - 6 ==> #[trigger] nlp_f(uni)[j] == fu(lp()),
        nlp_f(uni)[nl_len(uni) - 6] == ut_out(lp()),
        nlp_f(uni)[nl_len(uni) - 5] == fcf(ut_out(lp())),
        nlp_f(uni)[nl_len(uni) - 4] == nl_lt(ut_out(lp())),
        nlp_f(uni)[nl_len(uni) - 3] == fu(ut_out(lp())),
        nlp_f(uni)[nl_len(uni) - 2] == fu(ut_out(lp())),
        nlp_f(uni)[nl_len(uni) - 1] == fu(lp()),
{
    reveal(nlp_f);
    let s = lp();
    let o = ut_out(s);
    let a = seq![s, fcf(s), nl_lt(s)];
    let m = same(nl_len(uni) - 9, fu(s));
    let b = seq![o, fcf(o), nl_lt(o), fu(o), fu(o), fu(s)];
    assert(nlp_f(uni) == a + m + b);
    assert forall|j: int| 3 <= j < nl_len(uni) - 6 implies #[trigger] nlp_f(uni)[j] == fu(lp()) by {
        assert((a + m + b)[j] == m[j - 3]);
    }
}

/// What the lone template's certificate inside a loop takes at `q`: the
/// words and their facts, its failure target `fl` past it with the
/// backtrack routine's facts or the loop head's, and its end's facts the
/// count down's.
pub(crate) open spec fn nlp_cpre(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, fl: int, uni: bool) -> bool {
    &&& lctx(is, fs, sh, l)
    &&& 0 <= q
    &&& at_code(is, q, nl_insns(q, fl, uni))
    &&& at_f(fs, q, nlp_f(uni))
    &&& q + nl_len(uni) < is.len()
    &&& fs[q + nl_len(uni)] == ut_out(lp())
    &&& q + nl_len(uni) <= fl < is.len()
    &&& (fs[fl] == hd() || fs[fl] == lp())
}

/// The facts at word `j` of the lone template at `q`.
proof fn lemma_nlp_fs(fs: Seq<Facts>, q: int, uni: bool, j: int)
    requires
        at_f(fs, q, nlp_f(uni)),
        0 <= j < nl_len(uni),
    ensures
        fs[q + j] == nlp_f(uni)[j],
{
    lemma_nlp_f(uni);
}

/// The lone template's head and one-unit compares inside a loop are
/// certified.
#[verifier::spinoff_prover]
proof fn lemma_nlp_cert_head(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, fl: int, uni: bool)
    requires
        nlp_cpre(is, fs, sh, l, q, fl, uni),
    ensures
        forall|x: int| q <= x < nl_t(q, uni) ==> #[trigger] lok(is, fs, sh, x),
{
    let t = nl_t(q, uni);
    lemma_nl_len(q, fl, uni);
    lemma_nlp_f(uni);
    let all = nl_insns(q, fl, uni);
    let hd_ = nl_head(q, fl, t + 1);
    let o = nl_ones(q + 5, uni, t + 7);
    assert forall|j: int| 0 <= j < nl_len(uni) implies #[trigger] is[q + j] == all[j] by {
        lemma_at(is, q, all, j);
    }
    assert forall|j: int| 0 <= j < 5 implies #[trigger] all[j] == hd_[j] by {}
    assert forall|j: int| 5 <= j < t - q implies #[trigger] all[j] == o[j - 5] by {}
    assert forall|j: int| 0 <= j < nl_len(uni) implies #[trigger] fs[q + j] == nlp_f(uni)[j] by {
        lemma_nlp_fs(fs, q, uni, j);
    }
    lemma_nlp_fs(fs, q, uni, t + 1 - q);
    lemma_nlp_fs(fs, q, uni, t + 7 - q);
    lemma_br(q + 1, fl);
    lemma_br(q + 4, t + 1);
    assert(is[q + 0] == hd_[0] && is[q + 1] == hd_[1] && is[q + 2] == hd_[2] && is[q + 3] == hd_[3] && is[q + 4] == hd_[4]);
    assert(fs[q + 0] == lp() && fs[q + 1] == fcf(lp()) && fs[q + 2] == nl_lt(lp()));
    assert(fs[q + 3] == fu(lp()) && fs[q + 4] == fu(lp()) && fs[q + 5] == fu(lp()));
    assert(fs[t + 1] == fu(lp()) && fs[t + 7] == fu(lp()));
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 1));
    assert(lok(is, fs, sh, q + 2));
    assert(lok(is, fs, sh, q + 3));
    assert(lok(is, fs, sh, q + 4));
    assert forall|x: int| q + 5 <= x < t implies #[trigger] lok(is, fs, sh, x) by {
        lemma_nlp_fs(fs, q, uni, x - q);
        lemma_nlp_fs(fs, q, uni, x + 1 - q);
        assert(is[q + (x - q)] == o[x - q - 5]);
        if (x - q - 5) % 2 == 1 {
            lemma_br(x, t + 7);
        }
    }
    assert forall|x: int| q <= x < t implies #[trigger] lok(is, fs, sh, x) by {
        if x < q + 5 {
            assert(x == q || x == q + 1 || x == q + 2 || x == q + 3 || x == q + 4);
        }
    }
}

/// The lone template's tail inside a loop is certified.
#[verifier::spinoff_prover]
proof fn lemma_nlp_cert_tail(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, fl: int, uni: bool)
    requires
        nlp_cpre(is, fs, sh, l, q, fl, uni),
    ensures
        forall|x: int| nl_t(q, uni) <= x < q + nl_len(uni) ==> #[trigger] lok(is, fs, sh, x),
{
    let t = nl_t(q, uni);
    let e = q + nl_len(uni);
    assert(e == t + 8);
    lemma_nl_len(q, fl, uni);
    lemma_nlp_f(uni);
    let all = nl_insns(q, fl, uni);
    let tl = nl_tail(t, fl);
    assert forall|j: int| 0 <= j < 8 implies #[trigger] is[t + j] == tl[j] by {
        lemma_at(is, q, all, t - q + j);
        assert(all[t - q + j] == tl[j]);
    }
    let d = t - q;
    lemma_nlp_fs(fs, q, uni, d);
    lemma_nlp_fs(fs, q, uni, d + 1);
    lemma_nlp_fs(fs, q, uni, d + 2);
    lemma_nlp_fs(fs, q, uni, d + 3);
    lemma_nlp_fs(fs, q, uni, d + 4);
    lemma_nlp_fs(fs, q, uni, d + 5);
    lemma_nlp_fs(fs, q, uni, d + 6);
    lemma_nlp_fs(fs, q, uni, d + 7);
    assert(fs[t] == fu(lp()));
    assert(fs[t + 1] == fu(lp()));
    assert(fs[t + 2] == ut_out(lp()));
    assert(fs[t + 3] == fcf(ut_out(lp())));
    assert(fs[t + 4] == nl_lt(ut_out(lp())));
    assert(fs[t + 5] == fu(ut_out(lp())));
    assert(fs[t + 6] == fu(ut_out(lp())));
    assert(fs[t + 7] == fu(lp()));
    lemma_br(t, fl);
    lemma_br(t + 3, e);
    lemma_br(t + 6, e);
    assert(is[t + 0] == tl[0] && is[t + 1] == tl[1] && is[t + 2] == tl[2] && is[t + 3] == tl[3]);
    assert(is[t + 4] == tl[4] && is[t + 5] == tl[5] && is[t + 6] == tl[6] && is[t + 7] == tl[7]);
    assert(lok(is, fs, sh, t));
    assert(lok(is, fs, sh, t + 1));
    assert(lok(is, fs, sh, t + 2));
    assert(lok(is, fs, sh, t + 3));
    assert(lok(is, fs, sh, t + 4));
    assert(lok(is, fs, sh, t + 5));
    assert(lok(is, fs, sh, t + 6));
    assert(lok(is, fs, sh, t + 7));
    assert forall|x: int| t <= x < e implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == t || x == t + 1 || x == t + 2 || x == t + 3 || x == t + 4 || x == t + 5 || x == t + 6 || x == t + 7);
    }
}

/// The lone template inside a loop at `q` is certified.
pub(crate) proof fn lemma_nlp_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, fl: int, uni: bool)
    requires
        nlp_cpre(is, fs, sh, l, q, fl, uni),
    ensures
        forall|x: int| q <= x < q + nl_len(uni) ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_nlp_cert_head(is, fs, sh, l, q, fl, uni);
    lemma_nlp_cert_tail(is, fs, sh, l, q, fl, uni);
}

/// The facts of a loop of the run ([`nlr_loop`]): the head's [`lp`], the
/// lone template's, and the count down's and the back edge's past it.
pub(crate) open spec fn nlr_loop_f(uni: bool) -> Seq<Facts> {
    seq![lp()] + nlp_f(uni) + seq![ut_out(lp()), ut_out(lp())]
}

/// A loop of the run at its head `h` is certified, given the facts at its
/// end (the loop head's) and at `fail`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_nlr_loop_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, h: int, fl: int, uni: bool)
    requires
        lctx(is, fs, sh, l),
        0 <= h,
        at_code(is, h, nlr_loop(h, fl, uni)),
        at_f(fs, h, nlr_loop_f(uni)),
        h + nl_len(uni) + 3 <= fl < is.len(),
        fs[h + nl_len(uni) + 3] == lp(),
        fs[fl] == hd() || fs[fl] == lp(),
    ensures
        nlr_loop(h, fl, uni).len() == nl_len(uni) + 3,
        nlr_loop_f(uni).len() == nl_len(uni) + 3,
        forall|x: int| h <= x < h + nl_len(uni) + 3 ==> #[trigger] lok(is, fs, sh, x),
{
    let n = nl_len(uni);
    let a = seq![cbx(h, 15, false, h + 3 + n)];
    let m = nl_insns(h + 1, fl, uni);
    let b = seq![Insn::SubImm { d: 15, n: 15, imm: 1 }, b_to(h + 2 + n, h)];
    let fa = seq![lp()];
    let fm = nlp_f(uni);
    let fb = seq![ut_out(lp()), ut_out(lp())];
    lemma_nl_len(h + 1, fl, uni);
    lemma_nlp_f(uni);
    lemma_at_code_split(is, h, a + m, b);
    lemma_at_code_split(is, h, a, m);
    lemma_at_f_split(fs, h, fa + fm, fb);
    lemma_at_f_split(fs, h, fa, fm);
    lemma_at(is, h, a, 0);
    lemma_at(is, h + 1 + n, b, 0);
    lemma_at(is, h + 1 + n, b, 1);
    assert(fs[h + 0] == fa[0]);
    assert(fs[h + 1 + 0] == fm[0]);
    assert(fs[h + 1 + n + 0] == fb[0] && fs[h + 1 + n + 1] == fb[1]);
    lemma_br(h, h + 3 + n);
    lemma_br(h + 2 + n, h);
    assert(lok(is, fs, sh, h));
    lemma_nlp_cert(is, fs, sh, l, h + 1, fl, uni);
    assert(lok(is, fs, sh, h + 1 + n));
    assert(lok(is, fs, sh, h + 2 + n));
    assert forall|x: int| h <= x < h + n + 3 implies #[trigger] lok(is, fs, sh, x) by {
        if x == h {
        } else if x < h + 1 + n {
        } else {
            assert(x == h + 1 + n || x == h + 2 + n);
        }
    }
}

/// The facts of the words after the run at `done` ([`nlr_tail`]): a
/// greedy repeat's compare, its push from [`lp`], and [`hd`] on; a
/// possessive one's [`lp`].
pub(crate) open spec fn nlr_tail_f(l: BtLay, greedy: bool) -> Seq<Facts> {
    if greedy {
        seq![lp(), fx2f(lp())] + push_f(l, lp()) + seq![hd()]
    } else {
        seq![lp()]
    }
}

/// The facts of the body ([`nlrep_insns`]) from [`bd`].
#[verifier::opaque]
pub(crate) open spec fn nlrep_f(l: BtLay, mode: RepeatMode, uni: bool) -> Seq<Facts> {
    seq![bd()] + nlr_loop_f(uni) + seq![lp(), lp(), lp()] + nlr_loop_f(uni) + nlr_tail_f(l, mode == RepeatMode::Greedy)
}

/// What the body's proof takes of its layout: [`lctx`]'s, its data words,
/// site and next head ([`rep_pre`]), the code and its facts.
pub(crate) open spec fn nlrep_cpre(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q: int, mode: RepeatMode, uni: bool) -> bool {
    &&& lctx(is, fs, sh, l)
    &&& mode != RepeatMode::Lazy
    &&& 0 <= k
    &&& at_code(is, q, nlrep_insns(q, l, k, mode, uni))
    &&& at_f(fs, q, nlrep_f(l, mode, uni))
    // A possessive repeat has no site (`l.site[k] == -1`) and its tail
    // pushes no frame, so its premise names 0, as `btcert::lemma_body_rep`.
    &&& rep_pre(fs, sh, l, q, nlrep_len(l, mode, uni), l.dw[k], if mode == RepeatMode::Greedy {
        l.site[k]
    } else {
        0
    }, l.heads[k + 2])
}

/// A possessive repeat's body premise holds with no site (`l.site[k] ==
/// -1`, as `btsim::inst_ok` lays it out): [`nlrep_cpre`] asks
/// [`rep_pre`] of site 0 there, never of `l.site[k]`.
proof fn lemma_nlrep_cpre_possessive(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q: int, uni: bool)
    requires
        lctx(is, fs, sh, l),
        0 <= k < l.dw.len(),
        l.site[k] == -1,
        at_code(is, q, nlrep_insns(q, l, k, RepeatMode::Possessive, uni)),
        at_f(fs, q, nlrep_f(l, RepeatMode::Possessive, uni)),
        rep_pre(fs, sh, l, q, nlrep_len(l, RepeatMode::Possessive, uni), l.dw[k], 0, l.heads[k + 2]),
    ensures
        nlrep_cpre(is, fs, sh, l, k, q, RepeatMode::Possessive, uni),
{
}

/// The body's parts at their places, with their facts.
#[verifier::spinoff_prover]
proof fn lemma_nlrep_layout(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q: int, mode: RepeatMode, uni: bool)
    requires
        nlrep_cpre(is, fs, sh, l, k, q, mode, uni),
    ensures
        ({
            let n = nl_len(uni);
            let d = l.dw[k] as u32;
            let h2 = nlr_h2(q, uni);
            let done = nlr_done(q, uni);
            let greedy = mode == RepeatMode::Greedy;
            &&& is[q] == (Insn::LdrBlk { t: 15, k: d }) && fs[q] == bd()
            &&& at_code(is, q + 1, nlr_loop(q + 1, l.back, uni)) && at_f(fs, q + 1, nlr_loop_f(uni))
            &&& is[q + n + 4] == (Insn::Mov { d: 17, s: 2 }) && is[q + n + 5] == (Insn::AddReg { d: 14, n: 17, m: 15 })
            &&& is[q + n + 6] == (Insn::LdrBlk { t: 15, k: (d + 1) as u32 })
            &&& fs[q + n + 4] == lp() && fs[q + n + 5] == lp() && fs[q + n + 6] == lp()
            &&& at_code(is, h2, nlr_loop(h2, done, uni)) && at_f(fs, h2, nlr_loop_f(uni))
            &&& at_code(is, done, nlr_tail(done, l, l.site[k], l.heads[k + 2], greedy))
            &&& at_f(fs, done, nlr_tail_f(l, greedy))
            &&& fs[h2] == lp() && fs[done] == lp() && fs[q + 1] == lp()
            &&& nlr_tail_f(l, greedy).len() == nlr_tail_len(l, greedy)
            &&& nlrep_f(l, mode, uni).len() == nlrep_len(l, mode, uni)
        }),
{
    let n = nl_len(uni);
    let d = l.dw[k] as u32;
    let h2 = nlr_h2(q, uni);
    let done = nlr_done(q, uni);
    let greedy = mode == RepeatMode::Greedy;
    let a = seq![Insn::LdrBlk { t: 15, k: d }];
    let l1 = nlr_loop(q + 1, l.back, uni);
    let m = nlr_mid(d);
    let l2 = nlr_loop(h2, done, uni);
    let tl = nlr_tail(done, l, l.site[k], l.heads[k + 2], greedy);
    let fa = seq![bd()];
    let fl1 = nlr_loop_f(uni);
    let fm = seq![lp(), lp(), lp()];
    let ft = nlr_tail_f(l, greedy);
    lemma_nlrep_len(q, l, k, mode, uni);
    lemma_nlp_f(uni);
    reveal(nlrep_f);
    super::btrun::lemma_snap_len(0, nv(l));
    assert(nlrep_f(l, mode, uni) == fa + fl1 + fm + fl1 + ft);
    lemma_at_code_split(is, q, a + l1 + m + l2, tl);
    lemma_at_code_split(is, q, a + l1 + m, l2);
    lemma_at_code_split(is, q, a + l1, m);
    lemma_at_code_split(is, q, a, l1);
    lemma_at_f_split(fs, q, fa + fl1 + fm + fl1, ft);
    lemma_at_f_split(fs, q, fa + fl1 + fm, fl1);
    lemma_at_f_split(fs, q, fa + fl1, fm);
    lemma_at_f_split(fs, q, fa, fl1);
    lemma_at(is, q, a, 0);
    assert(fs[q + 0] == fa[0]);
    lemma_at(is, q + n + 4, m, 0);
    lemma_at(is, q + n + 4, m, 1);
    lemma_at(is, q + n + 4, m, 2);
    assert(fs[q + n + 4 + 0] == fm[0] && fs[q + n + 4 + 1] == fm[1] && fs[q + n + 4 + 2] == fm[2]);
    assert(fs[q + 1 + 0] == fl1[0]);
    assert(fs[h2 + 0] == fl1[0]);
    assert(fs[done + 0] == ft[0]);
}

/// The body's first word, the words between its loops, and a possessive
/// repeat's branch on are certified.
#[verifier::spinoff_prover]
proof fn lemma_nlrep_cert_mid(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q: int, mode: RepeatMode, uni: bool)
    requires
        nlrep_cpre(is, fs, sh, l, k, q, mode, uni),
    ensures
        lok(is, fs, sh, q),
        forall|x: int| q + nl_len(uni) + 4 <= x < nlr_h2(q, uni) ==> #[trigger] lok(is, fs, sh, x),
        mode != RepeatMode::Greedy ==> lok(is, fs, sh, nlr_done(q, uni)),
{
    let n = nl_len(uni);
    let done = nlr_done(q, uni);
    lemma_nlrep_layout(is, fs, sh, l, k, q, mode, uni);
    lemma_nlrep_len(q, l, k, mode, uni);
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + n + 4));
    assert(lok(is, fs, sh, q + n + 5));
    assert(lok(is, fs, sh, q + n + 6));
    assert forall|x: int| q + n + 4 <= x < nlr_h2(q, uni) implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == q + n + 4 || x == q + n + 5 || x == q + n + 6);
    }
    if mode != RepeatMode::Greedy {
        let tl = nlr_tail(done, l, l.site[k], l.heads[k + 2], false);
        lemma_at(is, done, tl, 0);
        assert(fs[done + 0] == nlr_tail_f(l, false)[0]);
        lemma_br(done, l.heads[k + 2]);
        assert(lok(is, fs, sh, done));
    }
}

/// A greedy repeat's words after its run are certified.
#[verifier::spinoff_prover]
proof fn lemma_nlrep_cert_push(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q: int, uni: bool)
    requires
        nlrep_cpre(is, fs, sh, l, k, q, RepeatMode::Greedy, uni),
    ensures
        forall|x: int| nlr_done(q, uni) <= x < q + nlrep_len(l, RepeatMode::Greedy, uni) ==> #[trigger] lok(is, fs, sh, x),
{
    let done = nlr_done(q, uni);
    let st = l.site[k];
    let nh = l.heads[k + 2];
    let nx = done + 2 + push_len(l);
    lemma_nlrep_layout(is, fs, sh, l, k, q, RepeatMode::Greedy, uni);
    lemma_nlrep_len(q, l, k, RepeatMode::Greedy, uni);
    super::btrun::lemma_snap_len(0, nv(l));
    let c = seq![Insn::CmpReg { n: 2, m: 14 }, bc(done + 1, Cond::Ls, nx)];
    let pu = push_insns(done + 2, st, l);
    let e = seq![b_to(nx, nh)];
    let fc_ = seq![lp(), fx2f(lp())];
    let fp = push_f(l, lp());
    let fe = seq![hd()];
    assert(nlr_tail(done, l, st, nh, true) == c + pu + e);
    lemma_at_code_split(is, done, c + pu, e);
    lemma_at_code_split(is, done, c, pu);
    lemma_at_f_split(fs, done, fc_ + fp, fe);
    lemma_at_f_split(fs, done, fc_, fp);
    lemma_at(is, done, c, 0);
    lemma_at(is, done, c, 1);
    lemma_at(is, nx, e, 0);
    assert(fs[done + 0] == fc_[0] && fs[done + 1] == fc_[1]);
    assert(fs[done + 2 + 0] == fp[0]);
    assert(fs[nx + 0] == fe[0]);
    lemma_br(done + 1, nx);
    assert(lok(is, fs, sh, done));
    assert(lok(is, fs, sh, done + 1));
    super::btcert::lemma_push(is, fs, sh, l, done + 2, st, lp());
    lemma_b_hd(is, fs, sh, l, nx, nh, hd());
    assert forall|x: int| done <= x < q + nlrep_len(l, RepeatMode::Greedy, uni) implies #[trigger] lok(is, fs, sh, x) by {
        if x < done + 2 {
            assert(x == done || x == done + 1);
        } else if x < nx {
        } else {
            assert(x == nx);
        }
    }
}

/// The body of a greedy or possessive `RepeatOne` over `\R` at `q` from
/// [`bd`] is certified (JS1, JS2): every word in the profile, in bounds
/// under its facts, keeping them along each edge; its two back edges are
/// taken only after a `\R` moved the position on.
pub(crate) proof fn lemma_nlrep_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q: int, mode: RepeatMode, uni: bool)
    requires
        nlrep_cpre(is, fs, sh, l, k, q, mode, uni),
    ensures
        nlrep_f(l, mode, uni).len() == nlrep_insns(q, l, k, mode, uni).len(),
        forall|x: int| q <= x < q + nlrep_insns(q, l, k, mode, uni).len() ==> #[trigger] lok(is, fs, sh, x),
{
    let n = nl_len(uni);
    let h2 = nlr_h2(q, uni);
    let done = nlr_done(q, uni);
    lemma_nlrep_layout(is, fs, sh, l, k, q, mode, uni);
    lemma_nlrep_len(q, l, k, mode, uni);
    lemma_nlr_loop_cert(is, fs, sh, l, q + 1, l.back, uni);
    lemma_nlr_loop_cert(is, fs, sh, l, h2, done, uni);
    lemma_nlrep_cert_mid(is, fs, sh, l, k, q, mode, uni);
    if mode == RepeatMode::Greedy {
        lemma_nlrep_cert_push(is, fs, sh, l, k, q, uni);
    }
    assert forall|x: int| q <= x < q + nlrep_insns(q, l, k, mode, uni).len() implies #[trigger] lok(is, fs, sh, x) by {
        if x == q {
        } else if x < q + n + 4 {
        } else if x < h2 {
        } else if x < done {
        } else {
        }
    }
}

/// The give-back's facts ([`nlr_give`]) from [`bd`]: the position above
/// the floor past the bail test, in the window past the give-back, above
/// the floor again past the floor test, the unit in w9 through the CRLF
/// test, and [`bd`] at the push's test.
pub(crate) open spec fn nlr_give_f() -> Seq<Facts> {
    let lt = Facts { lt: true, ..bd() };
    let g = Facts { lt: true, nz: true, ..bd() };
    let g9 = Facts { b9: true, ..g };
    let h9 = Facts { lt: true, b9: true, ..bd() };
    seq![bd(), fx2f(bd()), Facts { nz: true, ..bd() }, lt, fx2f(lt), g, g9, g9, g9, h9, h9, h9, h9, bd(), fx2f(bd())]
}

/// The resume's facts ([`nlrep_res_insns`]) from [`rs`].
#[verifier::opaque]
pub(crate) open spec fn nlrep_res_f(l: BtLay) -> Seq<Facts> {
    chg_f(1, rs()) + nlr_give_f() + push_f(l, bd()) + seq![rs()]
}

/// The give-back at `q` is certified.
#[verifier::spinoff_prover]
proof fn lemma_nlr_give_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, cont: int)
    requires
        lctx(is, fs, sh, l),
        8 <= q && q + 15 < cont < is.len(),
        at_code(is, q, nlr_give(q, cont)),
        at_f(fs, q, nlr_give_f()),
        fs[q + 15] == bd() && fs[cont] == rs(),
    ensures
        forall|x: int| q <= x < q + 15 ==> #[trigger] lok(is, fs, sh, x),
{
    let t = nlr_give(q, cont);
    let ft = nlr_give_f();
    lemma_br(q + 1, bail_pc());
    lemma_br(q + 4, cont);
    lemma_br(q + 7, q + 13);
    lemma_br(q + 11, q + 13);
    lemma_br(q + 14, cont);
    assert forall|j: int| 0 <= j < 15 implies is[q + j] == t[j] && fs[q + j] == ft[j] by {
        lemma_at(is, q, t, j);
    }
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 1));
    assert(lok(is, fs, sh, q + 2));
    assert(lok(is, fs, sh, q + 3));
    assert(lok(is, fs, sh, q + 4));
    assert(lok(is, fs, sh, q + 5));
    assert(lok(is, fs, sh, q + 6));
    assert(lok(is, fs, sh, q + 7));
    assert(lok(is, fs, sh, q + 8));
    assert(lok(is, fs, sh, q + 9));
    assert(lok(is, fs, sh, q + 10));
    assert(lok(is, fs, sh, q + 11));
    assert(lok(is, fs, sh, q + 12));
    assert(lok(is, fs, sh, q + 13));
    assert(lok(is, fs, sh, q + 14));
    assert forall|x: int| q <= x < q + 15 implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == q || x == q + 1 || x == q + 2 || x == q + 3 || x == q + 4 || x == q + 5 || x == q + 6 || x == q + 7
            || x == q + 8 || x == q + 9 || x == q + 10 || x == q + 11 || x == q + 12 || x == q + 13 || x == q + 14);
    }
}

/// What the resume's proof takes: [`lctx`]'s, its place past the
/// backtrack routine, its site, the code and its facts, and its
/// continuation's head with [`hd`].
pub(crate) open spec fn nlrep_res_cpre(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q0: int) -> bool {
    &&& lctx(is, fs, sh, l)
    &&& l.back < q0
    &&& 0 <= l.site[k] < 0x400
    &&& at_code(is, q0, nlrep_res_insns(q0, l, k))
    &&& at_f(fs, q0, nlrep_res_f(l))
    &&& q0 + nlrep_res_len(l) <= is.len()
    &&& 0 <= l.heads[k + 2] < is.len()
    &&& fs[l.heads[k + 2]] == hd()
}

/// The resume template of a greedy `RepeatOne` over `\R` at `q0` is
/// certified (JS1, JS2): its charge pays for the position's moves back
/// and for the branch on.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_nlrep_res_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q0: int)
    requires
        nlrep_res_cpre(is, fs, sh, l, k, q0),
    ensures
        nlrep_res_f(l).len() == nlrep_res_insns(q0, l, k).len(),
        nlrep_res_f(l)[0] == rs(),
        forall|x: int| q0 <= x < q0 + nlrep_res_insns(q0, l, k).len() ==> #[trigger] lok(is, fs, sh, x),
{
    let q = q0 + 2;
    let cont = q + 15 + push_len(l);
    let st = l.site[k];
    let nh = l.heads[k + 2];
    lemma_nlrep_res_len(q0, l, k);
    reveal(nlrep_res_f);
    let ch = chg_insns(q0, 1);
    let gv = nlr_give(q, cont);
    let pu = push_insns(q + 15, st, l);
    let e = seq![b_to(cont, nh)];
    let fch = chg_f(1, rs());
    let fg = nlr_give_f();
    let fp = push_f(l, bd());
    let fe = seq![rs()];
    lemma_at_code_split(is, q0, ch + gv + pu, e);
    lemma_at_code_split(is, q0, ch + gv, pu);
    lemma_at_code_split(is, q0, ch, gv);
    lemma_at_f_split(fs, q0, fch + fg + fp, fe);
    lemma_at_f_split(fs, q0, fch + fg, fp);
    lemma_at_f_split(fs, q0, fch, fg);
    assert(fs[q + 0] == fg[0]);
    assert(fs[q + 15 + 0] == fp[0]);
    assert(fs[cont + 0] == fe[0]);
    super::btcert::lemma_chg(is, fs, sh, l, q0, 1, rs());
    lemma_nlr_give_cert(is, fs, sh, l, q, cont);
    super::btcert::lemma_push(is, fs, sh, l, q + 15, st, bd());
    lemma_at(is, cont, e, 0);
    lemma_b_hd(is, fs, sh, l, cont, nh, rs());
    assert forall|x: int| q0 <= x < q0 + nlrep_res_insns(q0, l, k).len() implies #[trigger] lok(is, fs, sh, x) by {
        if x < q {
        } else if x < q + 15 {
        } else if x < cont {
        } else {
            assert(x == cont);
        }
    }
}

} // verus!

verus! {

// ---- JS7 ----

/// A loop of the run carries no value of the pattern's: the lone
/// template's newline constants, the count's register.
proof fn lemma_nlr_loop_lowered(h: int, fail: int, uni: bool, c: super::btenc::Ctx)
    ensures
        super::btlowered::lowered(nlr_loop(h, fail, uni), c),
{
    let n = nl_len(uni);
    let a = seq![cbx(h, 15, false, h + 3 + n)];
    let m = nl_insns(h + 1, fail, uni);
    let b = seq![Insn::SubImm { d: 15, n: 15, imm: 1 }, b_to(h + 2 + n, h)];
    assert(super::btlowered::lowered(a, c));
    super::btnl::lemma_nl_lowered(h + 1, fail, uni, c);
    assert(super::btlowered::lowered(b, c));
    super::btlowered::lemma_cat(a, m, c);
    super::btlowered::lemma_cat(a + m, b, c);
}

/// JS7 of the body: the newline units (`templates::cmp_const`), and a
/// greedy repeat's push its site id, below the layout's site count.
pub(crate) proof fn lemma_nlrep_lowered(q: int, l: BtLay, k: int, mode: RepeatMode, uni: bool)
    requires
        nsites(l) <= 1023,
        mode == RepeatMode::Greedy ==> 0 <= l.site[k] < nsites(l),
    ensures
        super::btlowered::lowered(nlrep_insns(q, l, k, mode, uni), super::btlowered::cx(l)),
{
    let c = super::btlowered::cx(l);
    let d = l.dw[k] as u32;
    let done = nlr_done(q, uni);
    let greedy = mode == RepeatMode::Greedy;
    reveal(nlrep_insns);
    let a = seq![Insn::LdrBlk { t: 15, k: d }];
    let l1 = nlr_loop(q + 1, l.back, uni);
    let m = nlr_mid(d);
    let l2 = nlr_loop(nlr_h2(q, uni), done, uni);
    let tl = nlr_tail(done, l, l.site[k], l.heads[k + 2], greedy);
    assert(super::btlowered::lowered(a, c));
    lemma_nlr_loop_lowered(q + 1, l.back, uni, c);
    assert(super::btlowered::lowered(m, c));
    lemma_nlr_loop_lowered(nlr_h2(q, uni), done, uni, c);
    if greedy {
        let nx = done + 2 + push_len(l);
        let c0 = seq![Insn::CmpReg { n: 2, m: 14 }, bc(done + 1, Cond::Ls, nx)];
        let pu = push_insns(done + 2, l.site[k], l);
        let e = seq![b_to(nx, l.heads[k + 2])];
        assert(super::btlowered::lowered(c0, c));
        super::btlowered::lemma_push(done + 2, l.site[k], l);
        assert(super::btlowered::lowered(e, c));
        super::btlowered::lemma_cat(c0, pu, c);
        super::btlowered::lemma_cat(c0 + pu, e, c);
    } else {
        assert(super::btlowered::lowered(tl, c));
    }
    super::btlowered::lemma_cat(a, l1, c);
    super::btlowered::lemma_cat(a + l1, m, c);
    super::btlowered::lemma_cat(a + l1 + m, l2, c);
    super::btlowered::lemma_cat(a + l1 + m + l2, tl, c);
}

/// JS7 of the resume: the newline units LF and CR, and its push's site
/// id.
pub(crate) proof fn lemma_nlrep_res_lowered(q0: int, l: BtLay, k: int)
    requires
        nsites(l) <= 1023,
        0 <= l.site[k] < nsites(l),
    ensures
        super::btlowered::lowered(nlrep_res_insns(q0, l, k), super::btlowered::cx(l)),
{
    let c = super::btlowered::cx(l);
    let q = q0 + 2;
    let cont = q + 15 + push_len(l);
    reveal(nlrep_res_insns);
    let ch = chg_insns(q0, 1);
    let gv = nlr_give(q, cont);
    let pu = push_insns(q + 15, l.site[k], l);
    let e = seq![b_to(cont, l.heads[k + 2])];
    assert(super::btlowered::lowered(ch, c));
    assert(super::btlowered::lowered(gv, c));
    super::btlowered::lemma_push(q + 15, l.site[k], l);
    assert(super::btlowered::lowered(e, c));
    super::btlowered::lemma_cat(ch, gv, c);
    super::btlowered::lemma_cat(ch + gv, pu, c);
    super::btlowered::lemma_cat(ch + gv + pu, e, c);
}

} // verus!

verus! {

// ---- The flags rule ----

/// A loop of the run at `h` keeps the flags rule (`op::aflags_in`): its
/// `cbz` goes past it, the lone template's branches to `fail` and to its
/// end, and the back edge to the loop's `cbz`.
#[verifier::spinoff_prover]
proof fn lemma_nlr_loop_flags(is: Seq<Insn>, h: int, fail: int, uni: bool)
    requires
        is.len() <= super::btenc::MAX_WORDS,
        0 <= h,
        at_code(is, h, nlr_loop(h, fail, uni)),
        super::emit::flags::lab(is, fail),
        super::emit::flags::lab(is, h + nl_len(uni) + 3),
    ensures
        super::op::aflags_in(is, h, h + nl_len(uni) + 3),
{
    let n = nl_len(uni);
    let a = seq![cbx(h, 15, false, h + 3 + n)];
    let m = nl_insns(h + 1, fail, uni);
    let b = seq![Insn::SubImm { d: 15, n: 15, imm: 1 }, b_to(h + 2 + n, h)];
    lemma_nl_len(h + 1, fail, uni);
    lemma_at_code_split(is, h, a + m, b);
    lemma_at_code_split(is, h, a, m);
    lemma_at(is, h, a, 0);
    lemma_at(is, h + 1 + n, b, 0);
    lemma_at(is, h + 1 + n, b, 1);
    assert(super::emit::flags::lab(is, h + 1 + n));
    super::btnl::lemma_nl_flags(is, h + 1, fail, uni);
    super::emit::lemma_f19(h, h + 3 + n);
    super::emit::lemma_f26(h + 2 + n, h);
    lemma_br(h, h + 3 + n);
    lemma_br(h + 2 + n, h);
    assert(super::op::aflag_at(is, h));
    assert(super::op::aflag_at(is, h + 1 + n));
    assert(super::op::aflag_at(is, h + 2 + n));
    assert forall|x: int| h <= x < h + n + 3 implies #[trigger] super::op::aflag_at(is, x) by {
        if x == h {
        } else if x < h + 1 + n {
        } else {
            assert(x == h + 1 + n || x == h + 2 + n);
        }
    }
}

/// The words after the run at `done` ([`nlr_tail`]) keep the flags rule,
/// and start at a landing word.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_nlr_tail_flags(is: Seq<Insn>, done: int, l: BtLay, st: int, nh: int, greedy: bool)
    requires
        super::btemit::flags::bx(is),
        1 <= nv(l),
        0 <= done,
        super::emit::flags::lab(is, nh),
        at_code(is, done, nlr_tail(done, l, st, nh, greedy)),
    ensures
        nlr_tail(done, l, st, nh, greedy).len() == nlr_tail_len(l, greedy),
        super::op::aflags_in(is, done, done + nlr_tail_len(l, greedy)),
        super::op::land(is[done]),
{
    let tl = nlr_tail(done, l, st, nh, greedy);
    super::btrun::lemma_snap_len(0, nv(l));
    lemma_at(is, done, tl, 0);
    if greedy {
        let nx = done + 2 + push_len(l);
        let c0 = seq![Insn::CmpReg { n: 2, m: 14 }, bc(done + 1, Cond::Ls, nx)];
        let pu = push_insns(done + 2, st, l);
        let e = seq![b_to(nx, nh)];
        assert(tl == c0 + pu + e);
        lemma_at_code_split(is, done, c0 + pu, e);
        lemma_at_code_split(is, done, c0, pu);
        lemma_at(is, done, c0, 1);
        lemma_at(is, nx, e, 0);
        super::btemit::flags::lemma_push(is, done + 2, st, l);
        super::emit::lemma_f19(done + 1, nx);
        super::emit::lemma_f26(nx, nh);
        assert(super::op::aflag_at(is, done));
        assert(super::op::aflag_at(is, done + 1));
        assert(super::op::aflag_at(is, nx));
        assert forall|x: int| done <= x < done + nlr_tail_len(l, greedy) implies #[trigger] super::op::aflag_at(is, x) by {
            if x < done + 2 {
                assert(x == done || x == done + 1);
            } else if x < nx {
            } else {
                assert(x == nx);
            }
        }
    } else {
        super::emit::lemma_f26(done, nh);
        assert(super::op::aflag_at(is, done));
    }
}

/// The body ([`nlrep_insns`]) keeps the flags rule, on to its end, and
/// starts at a landing word.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_nlrep_flags(is: Seq<Insn>, q: int, l: BtLay, k: int, mode: RepeatMode, uni: bool)
    requires
        super::btemit::flags::bctx(is, l),
        1 <= nv(l),
        0 <= q,
        0 <= k,
        k + 2 < l.heads.len(),
        l.chg[k + 2] > 0,
        at_code(is, q, nlrep_insns(q, l, k, mode, uni)),
    ensures
        super::op::aflags_in(is, q, q + nlrep_insns(q, l, k, mode, uni).len()),
        super::op::land(is[q]),
{
    let n = nl_len(uni);
    let d = l.dw[k] as u32;
    let h2 = nlr_h2(q, uni);
    let done = nlr_done(q, uni);
    let greedy = mode == RepeatMode::Greedy;
    let nh = l.heads[k + 2];
    lemma_nlrep_len(q, l, k, mode, uni);
    let a = seq![Insn::LdrBlk { t: 15, k: d }];
    let l1 = nlr_loop(q + 1, l.back, uni);
    let m = nlr_mid(d);
    let l2 = nlr_loop(h2, done, uni);
    let tl = nlr_tail(done, l, l.site[k], nh, greedy);
    lemma_at_code_split(is, q, a + l1 + m + l2, tl);
    lemma_at_code_split(is, q, a + l1 + m, l2);
    lemma_at_code_split(is, q, a + l1, m);
    lemma_at_code_split(is, q, a, l1);
    lemma_at(is, q, a, 0);
    lemma_at(is, q + n + 4, m, 0);
    lemma_at(is, q + n + 4, m, 1);
    lemma_at(is, q + n + 4, m, 2);
    assert(super::emit::flags::lab(is, nh));
    assert(super::emit::flags::lab(is, q + n + 4));
    lemma_nlr_tail_flags(is, done, l, l.site[k], nh, greedy);
    assert(super::emit::flags::lab(is, done));
    lemma_nlr_loop_flags(is, q + 1, l.back, uni);
    lemma_nlr_loop_flags(is, h2, done, uni);
    assert(super::op::aflag_at(is, q));
    assert(super::op::aflag_at(is, q + n + 4));
    assert(super::op::aflag_at(is, q + n + 5));
    assert(super::op::aflag_at(is, q + n + 6));
    assert forall|x: int| q <= x < q + nlrep_len(l, mode, uni) implies #[trigger] super::op::aflag_at(is, x) by {
        if x == q {
        } else if x < q + n + 4 {
        } else if x < h2 {
            assert(x == q + n + 4 || x == q + n + 5 || x == q + n + 6);
        } else if x < done {
        } else {
        }
    }
}

/// The resume ([`nlrep_res_insns`]) keeps the flags rule, on to its end,
/// and starts at a landing word (its charge).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_nlrep_res_flags(is: Seq<Insn>, q0: int, l: BtLay, k: int)
    requires
        super::btemit::flags::bctx(is, l),
        1 <= nv(l),
        0 <= q0,
        0 <= k,
        k + 2 < l.heads.len(),
        l.chg[k + 2] > 0,
        at_code(is, q0, nlrep_res_insns(q0, l, k)),
    ensures
        super::op::aflags_in(is, q0, q0 + nlrep_res_insns(q0, l, k).len()),
        super::op::land(is[q0]),
{
    let q = q0 + 2;
    let cont = q + 15 + push_len(l);
    let nh = l.heads[k + 2];
    lemma_nlrep_res_len(q0, l, k);
    let ch = chg_insns(q0, 1);
    let gv = nlr_give(q, cont);
    let pu = push_insns(q + 15, l.site[k], l);
    let e = seq![b_to(cont, nh)];
    lemma_at_code_split(is, q0, ch + gv + pu, e);
    lemma_at_code_split(is, q0, ch + gv, pu);
    lemma_at_code_split(is, q0, ch, gv);
    super::btemit::flags::lemma_chg(is, q0, 1);
    super::btemit::flags::lemma_push(is, q + 15, l.site[k], l);
    lemma_at(is, cont, e, 0);
    assert(super::emit::flags::lab(is, nh));
    assert forall|j: int| 0 <= j < 15 implies #[trigger] is[q + j] == gv[j] by {
        lemma_at(is, q, gv, j);
    }
    super::emit::lemma_f19(q + 1, bail_pc());
    super::emit::lemma_f19(q + 4, cont);
    super::emit::lemma_f19(q + 7, q + 13);
    super::emit::lemma_f19(q + 11, q + 13);
    super::emit::lemma_f19(q + 14, cont);
    super::emit::lemma_f26(cont, nh);
    assert(is[q + 13] == gv[13]);
    assert(is[q + 15] is AddImm);
    assert forall|x: int| q <= x < q + 15 implies #[trigger] super::op::aflag_at(is, x) by {
        assert(is[q + (x - q)] == gv[x - q]);
        if x > q {
            assert(is[q + (x - 1 - q)] == gv[x - 1 - q]);
        }
    }
    assert(super::op::aflag_at(is, cont));
    assert forall|x: int| q0 <= x < q0 + nlrep_res_len(l) implies #[trigger] super::op::aflag_at(is, x) by {
        if x < q {
        } else if x < q + 15 {
        } else if x < cont {
        } else {
            assert(x == cont);
        }
    }
}

} // verus!

verus! {

// ---- JS3': the premise ----

/// `btsim::inst_ok` of a `RepeatOne` over `\R` at `k` (slice 4): greedy
/// or possessive, the minimum at most the maximum, no bail class, its
/// data words (the minimum, and [`rep_data`]'s `Lazy` figure of the
/// counts past it), and a site exactly when it is greedy.
pub(crate) open spec fn nlrep_ok(p: Program<u8>, l: BtLay, k: int) -> bool {
    let (min, max, mode) = rep_args(p.insts@[k]);
    &&& mode != RepeatMode::Lazy
    &&& min <= max
    &&& !l.bail
    &&& data_at(l, l.dw[k], min as int)
    &&& data_at(l, l.dw[k] + 1, rep_data(min, max, RepeatMode::Lazy))
    &&& if mode == RepeatMode::Possessive {
        l.site[k] == -1
    } else {
        0 <= l.site[k] < nsites(l)
    }
}

/// [`nlrep_code`] of a `RepeatOne` over `\R` from [`bt_code`] (slice 4):
/// `inst_ok`'s [`nlrep_ok`], its body (`body_insns`' arm), its site's
/// resume (`resume_insns`' arm) and the head after its item charging.
pub(crate) proof fn lemma_nlrep_code(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int)
    requires
        bt_code(is, p, l),
        0 <= k < p.insts@.len(),
        p.insts@[k] is RepeatOne,
        p.insts@[k + 1] is AnyNewline,
    ensures
        nlrep_code(is, p, l, k),
{
    reveal(super::btsim::inst_ok);
    assert(super::btsim::inst_ok(p, l, k));
    super::btnative::lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    assert(super::btsim::goes_to(p.insts@[k], k, k + 2));
    if rep_args(p.insts@[k]).2 == RepeatMode::Greedy {
        let s = l.site[k];
        assert(l.sitek[s] == k);
        assert(at_code(is, l.res[s], super::btsim::resume_insns(p, l, l.sitek[s])));
        reveal(super::btsim::resume_insns);
    }
}

/// What the dispatch (slice 4) gives of the greedy or possessive
/// `RepeatOne` over `\R` at `k` from [`bt_code`]: its item after it, the
/// minimum at most the maximum, no bail class, its data words
/// ([`rep_data`] of the counts past the minimum, `Lazy`'s figure), the
/// body past its head's charge, a greedy repeat's site and resume
/// template, and the head after its item charging.
pub(crate) open spec fn nlrep_code(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int) -> bool {
    let (min, max, mode) = rep_args(p.insts@[k]);
    let q = l.heads[k] + chg_len(l.chg[k]);
    &&& 0 <= k
    &&& k + 2 < p.insts@.len()
    &&& p.insts@[k] is RepeatOne
    &&& p.insts@[k + 1] is AnyNewline
    &&& mode != RepeatMode::Lazy
    &&& min <= max
    &&& !l.bail
    &&& l.chg[k + 2] > 0
    &&& data_at(l, l.dw[k], min as int)
    &&& data_at(l, l.dw[k] + 1, rep_data(min, max, RepeatMode::Lazy))
    &&& at_code(is, q, nlrep_insns(q, l, k, mode, nl_uni(p)))
    &&& (mode == RepeatMode::Possessive) == (l.site[k] == -1)
    &&& mode == RepeatMode::Greedy ==> 0 <= l.site[k] < nsites(l) && l.sitek[l.site[k]] == k && at_code(
        is,
        l.res[l.site[k]],
        nlrep_res_insns(l.res[l.site[k]], l, k),
    )
}

// ---- JS3': the run of `\R`s ----

/// The lone template at `q` (`btnl::lemma_nl_run`), with the position
/// kept where no `\R` starts: the second loop fails to the run's end.
proof fn lemma_nlp_run(is: Seq<Insn>, c: Bm, mem: BMem, q: int, back: int, uni: bool) -> (r: (nat, Bm))
    requires
        nl_pre(is, c, mem, q, back, uni),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept29(r.1, c),
        r.1.m.pc == match nl_byte(mem.subj, uni, c.m.x[2]) {
            Some(_) => q + nl_len(uni),
            None => back,
        },
        r.1.m.x[2] == match nl_byte(mem.subj, uni, c.m.x[2]) {
            Some(e) => e,
            None => c.m.x[2],
        },
{
    if nl_byte(mem.subj, uni, c.m.x[2]) is Some {
        return lemma_nl_run(is, c, mem, q, back, uni);
    }
    let t = nl_t(q, uni);
    let x2 = c.m.x[2];
    let s = mem.subj;
    lemma_nl_len(q, back, uni);
    let hd = nl_head(q, back, t + 1);
    let o = nl_ones(q + 5, uni, t + 7);
    let tl = nl_tail(t, back);
    lemma_at_code_split(is, q, hd, o + tl);
    lemma_at_code_split(is, q + 5, o, tl);
    assert(q + 5 + o.len() == t);
    lemma_at(is, q, hd, 0);
    lemma_at(is, q, hd, 1);
    lemma_s_cmp21(is, c, mem);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_bc(is, c1, mem, Cond::Hs, back);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    if x2 >= s.len() {
        return (2, c2);
    }
    lemma_at(is, q, hd, 2);
    lemma_at(is, q, hd, 3);
    lemma_at(is, q, hd, 4);
    lemma_s_unit(is, c2, mem);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    let c5 = lemma_cmpb(is, c3, mem, 0x0d, Cond::Eq, t + 1);
    lemma_then(is, c, c3, c5, mem, 3, 2);
    let (j, c6) = lemma_nl_ones(is, c5, mem, q + 5, uni, t + 7);
    lemma_then(is, c, c5, c6, mem, 5, j);
    lemma_at(is, t, tl, 0);
    lemma_s_b(is, c6, mem, back);
    let d = exec_b(is, c6, mem, 1)->0;
    lemma_then(is, c, c6, d, mem, 5 + j, 1);
    ((5 + j + 1) as nat, d)
}

/// A loop of the run at its head `h` ([`nlr_loop`]), the count `w` in
/// x15: the run of at most `w` `\R`s from the position (`take_nl`), to
/// the loop's end when it took `w`, else to `fail`, with the position at
/// the run's end and the counts left in x15 either way.
pub(crate) proof fn lemma_nlr_run(is: Seq<Insn>, c: Bm, mem: BMem, h: int, fail: int, bsr: Bsr, w: nat) -> (r: (nat, Bm))
    requires
        at_code(is, h, nlr_loop(h, fail, bsr == Bsr::Unicode)),
        c.m.pc == h,
        c.m.x[15] == w,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] <= c.m.x[1],
        c.m.x[1] < 0x8000_0000_0000_0000,
        place(h + 3 + nl_len(bsr == Bsr::Unicode)),
        place(fail),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept_loop(r.1, c),
        ({
            let t = take_nl(mem.subj, false, bsr, c.m.x[2], w);
            &&& r.1.m.x[2] == t.1
            &&& r.1.m.x[15] == w - t.0
            &&& r.1.m.pc == if t.0 == w {
                h + 3 + nl_len(bsr == Bsr::Unicode)
            } else {
                fail
            }
        }),
    decreases w,
{
    let uni = bsr == Bsr::Unicode;
    let n = nl_len(uni);
    let x2 = c.m.x[2];
    let s = mem.subj;
    let a = seq![cbx(h, 15, false, h + 3 + n)];
    let u = nl_insns(h + 1, fail, uni);
    let b = seq![Insn::SubImm { d: 15, n: 15, imm: 1 }, b_to(h + 2 + n, h)];
    lemma_nl_len(h + 1, fail, uni);
    lemma_at_code_split(is, h, a + u, b);
    lemma_at_code_split(is, h, a, u);
    lemma_at(is, h, a, 0);
    lemma_s_cbx(is, c, mem, 15, false, h + 3 + n);
    let c1 = exec_b(is, c, mem, 1)->0;
    reveal_with_fuel(take_nl, 2);
    if w == 0 {
        return (1, c1);
    }
    lemma_nl_byte(s, bsr, x2);
    let (j, d) = lemma_nlp_run(is, c1, mem, h + 1, fail, uni);
    lemma_then(is, c, c1, d, mem, 1, j);
    match nl_byte(s, uni, x2) {
        None => ((1 + j) as nat, d),
        Some(e) => {
            lemma_at(is, h + 1 + n, b, 0);
            lemma_s_subimm(is, d, mem, 15, 15, 1);
            let d1 = exec_b(is, d, mem, 1)->0;
            lemma_at(is, h + 1 + n, b, 1);
            lemma_s_b(is, d1, mem, h);
            let d2 = exec_b(is, d1, mem, 1)->0;
            lemma_then(is, c, d, d1, mem, (1 + j) as nat, 1);
            lemma_then(is, c, d1, d2, mem, (1 + j + 1) as nat, 1);
            let (j3, f2) = lemma_nlr_run(is, d2, mem, h, fail, bsr, (w - 1) as nat);
            lemma_then(is, c, d2, f2, mem, (j + 3) as nat, j3);
            ((j + 3 + j3) as nat, f2)
        },
    }
}

/// Two runs that want more `\R`s than the window from `x` holds are the
/// same run.
proof fn lemma_take_nl_long(s: Seq<u8>, bsr: Bsr, x: int, a: nat, b: nat)
    requires
        0 <= x <= s.len(),
        s.len() - x < a,
        s.len() - x < b,
    ensures
        take_nl(s, false, bsr, x, a) == take_nl(s, false, bsr, x, b),
{
    if a <= b {
        lemma_take_nl_width(s, false, bsr, x, b);
        lemma_take_nl_prefix(s, false, bsr, x, a, b);
    } else {
        lemma_take_nl_width(s, false, bsr, x, a);
        lemma_take_nl_prefix(s, false, bsr, x, b, a);
    }
}

/// `nrep_start`'s run in the body's two parts: the minimum's run `a`
/// falls short exactly when the whole run does, and else the run of the
/// counts past the minimum (block word `d + 1`) from where `a` ends ends
/// where the whole run does (`lemma_take_nl_split`; an unbounded repeat's
/// `u64::MAX` and `usize::MAX - min` both outrun the window).
pub(crate) proof fn lemma_nlrep_take(s: Seq<u8>, bsr: Bsr, pos: int, min: u32, max: u32, mode: RepeatMode)
    requires
        min <= max,
        mode != RepeatMode::Lazy,
        0 <= pos <= s.len(),
        s.len() < usize::MAX,
        s.len() < 0x8000_0000_0000_0000,
    ensures
        ({
            let a = take_nl(s, false, bsr, pos, min as nat);
            let run = take_nl(s, false, bsr, pos, rep_want(min, max, mode));
            &&& a.0 <= min
            &&& (a.0 < min) == (run.0 < min)
            &&& a.0 == min ==> pos <= a.1 <= s.len()
            &&& pos <= run.1 <= s.len()
            &&& a.0 == min ==> take_nl(s, false, bsr, a.1, rep_data(min, max, RepeatMode::Lazy) as nat).1 == run.1
        }),
{
    let want = rep_want(min, max, mode);
    let a = take_nl(s, false, bsr, pos, min as nat);
    lemma_take_nl_bounds(s, false, bsr, pos, min as nat);
    lemma_take_nl_width(s, false, bsr, pos, min as nat);
    assert(min <= want);
    lemma_take_nl_prefix(s, false, bsr, pos, min as nat, want);
    lemma_take_nl_bounds(s, false, bsr, pos, want);
    lemma_take_nl_width(s, false, bsr, pos, want);
    if a.0 == min {
        lemma_take_nl_split(s, false, bsr, pos, min as nat, want);
        if max == u32::MAX {
            assert(a.1 - pos >= min);
            lemma_take_nl_long(s, bsr, a.1, (want - min) as nat, rep_data(min, max, RepeatMode::Lazy) as nat);
        }
    }
}

// ---- JS3': the spec's steps ----

/// `vm_run_cs`'s step at a `RepeatOne`, by `nrep_start` (a `\R` one's
/// too, #1859).
pub(crate) proof fn lemma_vm_nlrep(p: Program<u8>, l: BtLay, v: AttemptView<u8>, mem: BMem, cfg: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is RepeatOne,
        // BT-X-rep (#2292): a `\X` repeat steps by `xrep_start`.
        !crate::vm::xrep::xg_rep(p, cfg.pc),
    ensures
        ({
            let (min, max, mode) = rep_args(p.insts@[cfg.pc]);
            run_t(p, l, v, mem, cfg, st, f) == rep_t(
                p,
                l,
                v,
                mem,
                cfg,
                nrep_start(p, v.s, cfg.pc, cfg.pos, min, max, mode),
                st,
                (f - 1) as nat,
            )
        }),
{
    reveal_with_fuel(crate::vm::spec_csm::vm_run_csm, 1);
    reveal_with_fuel(crate::vm::spec_csm::vm_back_csm, 1);
    reveal_with_fuel(crate::vm::spec_csm::vm_rep_csm, 1);
}

/// `vm_back_cs` onto a repeat's choice point: `nrep_back`'s step.
pub(crate) proof fn lemma_vm_back_nlrep(
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    mem: BMem,
    st: Seq<ChoiceC>,
    x: Config,
    aux: int,
    f: nat,
)
    requires
        f >= 1,
        // VS-vlb: no retry (`vm_back_cs`'s retry arm).
        !crate::vm::spec_vlb::retry_x(p, x),
        // BT-X-rep (#2292): a `\X` repeat backtracks by `xrep_back`.
        !crate::vm::xrep::xg_rep(p, x.pc),
    ensures
        back_t(p, l, v, mem, st.push(ChoiceC::Rep(x, aux)), f) == rep_t(
            p,
            l,
            v,
            mem,
            x,
            nrep_back(p, v.s, x.pc, x.pos, aux),
            st,
            (f - 1) as nat,
        ),
{
    reveal_with_fuel(crate::vm::spec_csm::vm_run_csm, 1);
    reveal_with_fuel(crate::vm::spec_csm::vm_back_csm, 1);
    reveal_with_fuel(crate::vm::spec_csm::vm_rep_csm, 1);
    let s2 = st.push(ChoiceC::Rep(x, aux));
    assert(s2.drop_last() =~= st);
    assert(s2.last() == ChoiceC::Rep(x, aux));
}

// ---- JS3': the body ----

/// The body's parts at their places (code only).
pub(crate) proof fn lemma_nlrep_parts(is: Seq<Insn>, q: int, l: BtLay, k: int, mode: RepeatMode, uni: bool)
    requires
        at_code(is, q, nlrep_insns(q, l, k, mode, uni)),
        1 <= nv(l),
    ensures
        ({
            let n = nl_len(uni);
            let d = l.dw[k] as u32;
            let h2 = nlr_h2(q, uni);
            let done = nlr_done(q, uni);
            let nh = l.heads[k + 2];
            &&& is[q] == (Insn::LdrBlk { t: 15, k: d })
            &&& at_code(is, q + 1, nlr_loop(q + 1, l.back, uni))
            &&& at_code(is, q + n + 4, nlr_mid(d))
            &&& at_code(is, h2, nlr_loop(h2, done, uni))
            &&& mode == RepeatMode::Greedy ==> ({
                let nx = done + 2 + push_len(l);
                &&& at_code(is, done, seq![Insn::CmpReg { n: 2, m: 14 }, bc(done + 1, Cond::Ls, nx)])
                &&& at_code(is, done + 2, push_insns(done + 2, l.site[k], l))
                &&& at_code(is, nx, seq![b_to(nx, nh)])
            })
            &&& mode != RepeatMode::Greedy ==> at_code(is, done, seq![b_to(done, nh)])
            &&& q + nlrep_len(l, mode, uni) <= is.len()
        }),
{
    let n = nl_len(uni);
    let d = l.dw[k] as u32;
    let h2 = nlr_h2(q, uni);
    let done = nlr_done(q, uni);
    let greedy = mode == RepeatMode::Greedy;
    let a = seq![Insn::LdrBlk { t: 15, k: d }];
    let l1 = nlr_loop(q + 1, l.back, uni);
    let m = nlr_mid(d);
    let l2 = nlr_loop(h2, done, uni);
    let tl = nlr_tail(done, l, l.site[k], l.heads[k + 2], greedy);
    lemma_nlrep_len(q, l, k, mode, uni);
    lemma_at_code_split(is, q, a + l1 + m + l2, tl);
    lemma_at_code_split(is, q, a + l1 + m, l2);
    lemma_at_code_split(is, q, a + l1, m);
    lemma_at_code_split(is, q, a, l1);
    lemma_at(is, q, a, 0);
    super::btrun::lemma_snap_len(0, nv(l));
    if greedy {
        let nx = done + 2 + push_len(l);
        let t1 = seq![Insn::CmpReg { n: 2, m: 14 }, bc(done + 1, Cond::Ls, nx)];
        let pp = push_insns(done + 2, l.site[k], l);
        assert(tl == t1 + pp + seq![b_to(nx, l.heads[k + 2])]);
        lemma_at_code_split(is, done, t1 + pp, seq![b_to(nx, l.heads[k + 2])]);
        lemma_at_code_split(is, done, t1, pp);
    }
}

/// The body's run at `q` up to its tail: the minimum from block word `d`,
/// its loop of `\R`s (`take_nl` of `min`), short of it to `back`; else the
/// floor where it ended into x14, the counts past it from `d + 1`, and
/// their loop from the floor, to the run's end `done` either way.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_nlrep_run(is: Seq<Insn>, c: Bm, mem: BMem, l: BtLay, k: int, q: int, mode: RepeatMode, bsr: Bsr, min: u32, w2: int) -> (r: (
    nat,
    Bm,
))
    requires
        at_code(is, q, nlrep_insns(q, l, k, mode, bsr == Bsr::Unicode)),
        1 <= nv(l),
        is.len() < 0x4_0000,
        place(l.back),
        c.m.pc == q,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] <= c.m.x[1],
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= l.dw[k] < 0x1000,
        l.dw[k] + 1 < c.blk.len(),
        c.blk[l.dw[k]] == min as int,
        c.blk[l.dw[k] + 1] == w2,
        0 <= w2 < 0x1_0000_0000_0000_0000,
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept_rep(r.1, c),
        ({
            let a = take_nl(mem.subj, false, bsr, c.m.x[2], min as nat);
            &&& r.1.m.pc == if a.0 < min {
                l.back
            } else {
                nlr_done(q, bsr == Bsr::Unicode)
            }
            &&& a.0 == min ==> r.1.m.x[14] == a.1 && r.1.m.x[2] == take_nl(mem.subj, false, bsr, a.1, w2 as nat).1
        }),
{
    let uni = bsr == Bsr::Unicode;
    let n = nl_len(uni);
    let d = l.dw[k] as u32;
    let h2 = nlr_h2(q, uni);
    let done = nlr_done(q, uni);
    let s = mem.subj;
    let pos = c.m.x[2];
    lemma_nlrep_parts(is, q, l, k, mode, uni);
    lemma_nlrep_len(q, l, k, mode, uni);
    assert(d as int == l.dw[k]);
    lemma_s_ldr(is, c, mem, 15, d);
    let c1 = exec_b(is, c, mem, 1)->0;
    let (j1, c2) = lemma_nlr_run(is, c1, mem, q + 1, l.back, bsr, min as nat);
    lemma_then(is, c, c1, c2, mem, 1, j1);
    let a = take_nl(s, false, bsr, pos, min as nat);
    lemma_take_nl_bounds(s, false, bsr, pos, min as nat);
    if a.0 < min {
        assert(kept_rep(c2, c));
        return ((1 + j1) as nat, c2);
    }
    let m = nlr_mid(d);
    lemma_at(is, q + n + 4, m, 0);
    lemma_s_mov(is, c2, mem, 17, 2);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_at(is, q + n + 4, m, 1);
    lemma_s_addreg(is, c3, mem, 14, 17, 15);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_at(is, q + n + 4, m, 2);
    assert((d + 1) as u32 as int == l.dw[k] + 1);
    lemma_s_ldr(is, c4, mem, 15, (d + 1) as u32);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, (1 + j1) as nat, 1);
    lemma_then(is, c, c3, c4, mem, (2 + j1) as nat, 1);
    lemma_then(is, c, c4, c5, mem, (3 + j1) as nat, 1);
    assert(c5.m.x[14] == a.1);
    let (j2, c6) = lemma_nlr_run(is, c5, mem, h2, done, bsr, w2 as nat);
    lemma_then(is, c, c5, c6, mem, (4 + j1) as nat, j2);
    assert(kept_rep(c6, c));
    ((4 + j1 + j2) as nat, c6)
}

/// The body of a greedy or possessive `RepeatOne` over `\R` (past its
/// head's charge) steps as `vm_run_cs` does (JS3'): `nrep_start`'s run,
/// short of the minimum to the backtrack routine; else on after the item
/// at the run's end, a greedy repeat with `rep_choice`'s frame (the end,
/// the floor) when the end is past the floor.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_nlrep_go(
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
        nlrep_code(is, p, l, cfg.pc),
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
{
    hide(super::btnative::stack_enc);
    let k = cfg.pc;
    let q = c.m.pc;
    let pos = cfg.pos;
    let s = v.s;
    let (min, max, mode) = rep_args(p.insts@[k]);
    let uni = nl_uni(p);
    let bsr = p.bsr;
    lemma_charges(p, l, k);
    let dw = l.dw[k];
    let w2 = rep_data(min, max, RepeatMode::Lazy);
    assert(c.blk[d0(l) + (dw - d0(l))] == l.data[dw - d0(l)]);
    assert(c.blk[d0(l) + (dw + 1 - d0(l))] == l.data[dw + 1 - d0(l)]);
    let (j0, c1) = lemma_nlrep_run(is, c, mem, l, k, q, mode, bsr, min, w2);
    lemma_nlrep_parts(is, q, l, k, mode, uni);
    let f1 = (f - 1) as nat;
    let t = run_t(p, l, v, mem, cfg, st, f);
    lemma_vm_nlrep(p, l, v, mem, cfg, st, f);
    lemma_nlrep_take(s, bsr, pos, min, max, mode);
    let r = nrep_start(p, s, k, pos, min, max, mode);
    lemma_vm_rep_cs(p, l, v, mem, cfg, r, st, f1);
    assert(nl_rep(p, k));
    assert(rel_core(c1, mem, p, l, v, st));
    let a = take_nl(s, false, bsr, pos, min as nat);
    if a.0 < min {
        assert(r == RepNext::Fail);
        return Way { j: j0, e: c1, nx: Nx::Back(st, f1) };
    }
    let run = take_nl(s, false, bsr, pos, rep_want(min, max, mode));
    let floor = a.1;
    let ch = rep_choice(k, run.1, floor, min, max, mode);
    assert(r == RepNext::Go(run.1, ch));
    let cfg2 = moved(cfg, k + 2, run.1);
    lemma_moved_vars(c.blk, l, cfg, k + 2, run.1);
    let done = nlr_done(q, uni);
    if mode == RepeatMode::Greedy {
        let nx = done + 2 + push_len(l);
        let t1 = seq![Insn::CmpReg { n: 2, m: 14 }, bc(done + 1, Cond::Ls, nx)];
        lemma_at(is, done, t1, 0);
        lemma_s_cmpreg(is, c1, mem, 2, 14);
        let c2 = exec_b(is, c1, mem, 1)->0;
        lemma_at(is, done, t1, 1);
        lemma_s_bc(is, c2, mem, Cond::Ls, nx);
        let c3 = exec_b(is, c2, mem, 1)->0;
        lemma_then(is, c, c1, c2, mem, j0, 1);
        lemma_then(is, c, c2, c3, mem, j0 + 1, 1);
        assert(rel_core(c3, mem, p, l, v, st));
        if run.1 <= floor {
            assert(ch is None);
            let w2 = lemma_rep_cont(is, mem, p, l, v, c3, st, k, cfg2, f1);
            return lemma_way_after(is, mem, p, l, v, c, c3, j0 + 2, w2, t);
        }
        let y = moved(cfg, k, run.1);
        lemma_moved_vars(c.blk, l, cfg, k, run.1);
        let (jp, c4) = lemma_rep_push(is, mem, p, l, v, c3, st, k, y, floor, done + 2);
        lemma_then(is, c, c3, c4, mem, j0 + 2, jp);
        if c4.m.pc == bail_pc() {
            return Way { j: j0 + 2 + jp, e: c4, nx: Nx::Bail };
        }
        let st2 = st.push(ChoiceC::Rep(y, floor));
        assert(push_lift(st, ch, cfg) == st2);
        let w2 = lemma_rep_cont(is, mem, p, l, v, c4, st2, k, cfg2, f1);
        lemma_way_after(is, mem, p, l, v, c, c4, j0 + 2 + jp, w2, t)
    } else {
        assert(ch is None);
        let w2 = lemma_rep_cont(is, mem, p, l, v, c1, st, k, cfg2, f1);
        lemma_way_after(is, mem, p, l, v, c, c1, j0, w2, t)
    }
}

// ---- JS3': the resume ----

/// The give-back at `q` ([`nlr_give`]) from the run's end `pos` in x2
/// and its floor `aux` in x14: to the bail exit at or below the floor;
/// else one unit back, and the CR of a CRLF too (`lf_after_cr`), to
/// `cont` at or below the floor, else on to the push at `q + 15`.
#[verifier::spinoff_prover]
proof fn lemma_nlr_give_run(is: Seq<Insn>, c: Bm, mem: BMem, q: int, cont: int) -> (r: (nat, Bm))
    requires
        at_code(is, q, nlr_give(q, cont)),
        c.m.pc == q,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] <= c.m.x[1],
        place(q + 15),
        place(cont),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept29(r.1, c),
        c.m.x[2] <= c.m.x[14] ==> r.1.m.pc == bail_pc(),
        c.m.x[2] > c.m.x[14] ==> ({
            let b = c.m.x[2] - 1;
            let g = if lf_after_cr(mem.subj, c.m.x[14], b) {
                b - 1
            } else {
                b
            };
            &&& r.1.m.x[2] == g
            &&& r.1.m.pc == if g <= c.m.x[14] {
                cont
            } else {
                q + 15
            }
        }),
{
    let gv = nlr_give(q, cont);
    let pos = c.m.x[2];
    let aux = c.m.x[14];
    let s = mem.subj;
    let pp = q + 13;
    lemma_at(is, q, gv, 0);
    lemma_s_cmpreg(is, c, mem, 2, 14);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_at(is, q, gv, 1);
    lemma_s_bc(is, c1, mem, Cond::Ls, bail_pc());
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    if pos <= aux {
        return (2, c2);
    }
    let b = pos - 1;
    lemma_at(is, q, gv, 2);
    lemma_s_subx2(is, c2, mem);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_at(is, q, gv, 3);
    lemma_s_cmpreg(is, c3, mem, 2, 14);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_at(is, q, gv, 4);
    lemma_s_bc(is, c4, mem, Cond::Ls, cont);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    lemma_then(is, c, c3, c4, mem, 3, 1);
    lemma_then(is, c, c4, c5, mem, 4, 1);
    if b <= aux {
        return (5, c5);
    }
    lemma_at(is, q, gv, 5);
    lemma_s_unit(is, c5, mem);
    let c6 = exec_b(is, c5, mem, 1)->0;
    lemma_then(is, c, c5, c6, mem, 5, 1);
    lemma_at(is, q, gv, 6);
    lemma_at(is, q, gv, 7);
    let c8 = lemma_cmpb(is, c6, mem, 0x0a, Cond::Ne, pp);
    lemma_then(is, c, c6, c8, mem, 6, 2);
    // The push's test: `b`, or the CR before it, against the floor.
    lemma_at(is, q, gv, 13);
    lemma_at(is, q, gv, 14);
    if s[b] != 0x0a {
        assert(!lf_after_cr(s, aux, b));
        lemma_s_cmpreg(is, c8, mem, 2, 14);
        let c9 = exec_b(is, c8, mem, 1)->0;
        lemma_s_bc(is, c9, mem, Cond::Ls, cont);
        let c10 = exec_b(is, c9, mem, 1)->0;
        lemma_then(is, c, c8, c9, mem, 8, 1);
        lemma_then(is, c, c9, c10, mem, 9, 1);
        return (10, c10);
    }
    lemma_at(is, q, gv, 8);
    lemma_s_subx2(is, c8, mem);
    let c9 = exec_b(is, c8, mem, 1)->0;
    lemma_at(is, q, gv, 9);
    lemma_s_unit(is, c9, mem);
    let c10 = exec_b(is, c9, mem, 1)->0;
    lemma_then(is, c, c8, c9, mem, 8, 1);
    lemma_then(is, c, c9, c10, mem, 9, 1);
    lemma_at(is, q, gv, 10);
    lemma_at(is, q, gv, 11);
    let c12 = lemma_cmpb(is, c10, mem, 0x0d, Cond::Eq, pp);
    lemma_then(is, c, c10, c12, mem, 10, 2);
    let (j, c13) = if s[b - 1] == 0x0d {
        assert(lf_after_cr(s, aux, b));
        (12nat, c12)
    } else {
        assert(!lf_after_cr(s, aux, b));
        lemma_at(is, q, gv, 12);
        lemma_s_add2(is, c12, mem);
        let c13 = exec_b(is, c12, mem, 1)->0;
        lemma_then(is, c, c12, c13, mem, 12, 1);
        (13nat, c13)
    };
    assert(c13.m.pc == pp);
    lemma_s_cmpreg(is, c13, mem, 2, 14);
    let c14 = exec_b(is, c13, mem, 1)->0;
    lemma_s_bc(is, c14, mem, Cond::Ls, cont);
    let c15 = exec_b(is, c14, mem, 1)->0;
    lemma_then(is, c, c13, c14, mem, j, 1);
    lemma_then(is, c, c14, c15, mem, j + 1, 1);
    ((j + 2) as nat, c15)
}

/// `nrep_back`'s greedy arm for a `\R` repeat outside UTF mode: stuck at
/// or below the floor, else on at the give-back (one unit, and the CR of
/// a CRLF too), with the frame again while above the floor.
proof fn lemma_nrep_back_nl(p: Program<u8>, s: Seq<u8>, k: int, pos: int, aux: int)
    requires
        crate::vm::nlrep::nl_vm(p, k),
        !p.utf,
        p.insts@[k] matches Inst::RepeatOne { mode, .. } && mode == RepeatMode::Greedy,
        0 <= aux,
        pos <= s.len(),
    ensures
        pos <= aux ==> nrep_back(p, s, k, pos, aux) == RepNext::Stuck,
        pos > aux ==> ({
            let b = pos - 1;
            let g = if lf_after_cr(s, aux, b) {
                b - 1
            } else {
                b
            };
            nrep_back(p, s, k, pos, aux) == RepNext::Go(
                g,
                if g > aux {
                    Some(Choice::Rep(k, g, aux))
                } else {
                    None
                },
            )
        }),
{
    if pos > aux {
        assert(give_back_spec(p, s, Inst::Any, pos, aux) == Some(pos - 1));
        assert(give_back_n(p, s, p.insts@[k + 1], pos, aux) == Some(
            if lf_after_cr(s, aux, pos - 1) {
                pos - 2
            } else {
                pos - 1
            },
        ));
    }
}

/// The resume template of a greedy `RepeatOne` over `\R` steps as
/// `vm_back_cs` does onto its frame (JS3'): its charge, then
/// `nrep_back`'s give-back (`give_back_n`), stuck to the bail exit at or
/// below the floor, else on after the item with the frame again while
/// above the floor.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_nlrep_resume(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    st: Seq<ChoiceC>,
    x: Config,
    aux: int,
    f: nat,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        at_resume_rep(c, mem, p, l, v, st, x, aux, f),
        nlrep_code(is, p, l, x.pc),
    ensures
        way_ok(is, mem, p, l, v, c, w, back_t(p, l, v, mem, st.push(ChoiceC::Rep(x, aux)), f)),
        l.bail ==> way_reads(p, v, w, reads_back(p, v, st.push(ChoiceC::Rep(x, aux)), f)),
{
    hide(super::btnative::stack_enc);
    let k = x.pc;
    let pos = x.pos;
    let (min, max, mode) = rep_args(p.insts@[k]);
    assert(mode == RepeatMode::Greedy);
    let sidx = l.site[k];
    let q0 = l.res[sidx];
    let q = q0 + 2;
    let cont = q + 15 + push_len(l);
    lemma_nlrep_res_len(q0, l, k);
    let ch = chg_insns(q0, 1);
    let gv = nlr_give(q, cont);
    let pp = push_insns(q + 15, sidx, l);
    let z = seq![b_to(cont, l.heads[k + 2])];
    lemma_at_code_split(is, q0, ch + gv + pp, z);
    lemma_at_code_split(is, q0, ch + gv, pp);
    lemma_at_code_split(is, q0, ch, gv);
    let t = back_t(p, l, v, mem, st.push(ChoiceC::Rep(x, aux)), f);
    let (j1, c1) = lemma_charge(is, c, mem, q0, 1);
    if c1.m.pc == bail_pc() {
        return Way { j: j1, e: c1, nx: Nx::Bail };
    }
    let f1 = (f - 1) as nat;
    crate::vm::spec_vlb::lemma_rep_not_retry(p, x.pc);
    lemma_vm_back_nlrep(p, l, v, mem, st, x, aux, f);
    assert(rel_core(c1, mem, p, l, v, st));
    let (j2, c2) = lemma_nlr_give_run(is, c1, mem, q, cont);
    lemma_then(is, c, c1, c2, mem, j1, j2);
    assert(crate::vm::nlrep::nl_vm(p, k));
    lemma_nrep_back_nl(p, v.s, k, pos, aux);
    let rb = nrep_back(p, v.s, k, pos, aux);
    if pos <= aux {
        return Way { j: j1 + j2, e: c2, nx: Nx::Bail };
    }
    let g = c2.m.x[2];
    let chb = if g > aux {
        Some(Choice::Rep(k, g, aux))
    } else {
        None
    };
    assert(rb == RepNext::Go(g, chb));
    lemma_vm_rep_cs(p, l, v, mem, x, rb, st, f1);
    let cfg2 = moved(x, k + 2, g);
    lemma_moved_vars(c.blk, l, x, k + 2, g);
    assert(rel_core(c2, mem, p, l, v, st));
    if g <= aux {
        let w2 = lemma_rep_cont(is, mem, p, l, v, c2, st, k, cfg2, f1);
        return lemma_way_after(is, mem, p, l, v, c, c2, j1 + j2, w2, t);
    }
    let y = moved(x, k, g);
    lemma_moved_vars(c.blk, l, x, k, g);
    let (jp, c3) = lemma_rep_push(is, mem, p, l, v, c2, st, k, y, aux, q + 15);
    lemma_then(is, c, c2, c3, mem, j1 + j2, jp);
    if c3.m.pc == bail_pc() {
        return Way { j: j1 + j2 + jp, e: c3, nx: Nx::Bail };
    }
    let st2 = st.push(ChoiceC::Rep(y, aux));
    assert(push_lift(st, chb, x) == st2);
    let w2 = lemma_rep_cont(is, mem, p, l, v, c3, st2, k, cfg2, f1);
    lemma_way_after(is, mem, p, l, v, c, c3, j1 + j2 + jp, w2, t)
}

} // verus!

verus! {

// ---- The dispatch (slice 4) ----

/// The body's facts are its words', and start with [`bd`].
pub(crate) proof fn lemma_nlrep_f_len(q: int, l: BtLay, k: int, mode: RepeatMode, uni: bool)
    requires
        1 <= nv(l),
    ensures
        nlrep_f(l, mode, uni).len() == nlrep_insns(q, l, k, mode, uni).len(),
        nlrep_f(l, mode, uni)[0] == bd(),
{
    lemma_nlrep_len(q, l, k, mode, uni);
    lemma_nlp_f(uni);
    reveal(nlrep_f);
    super::btrun::lemma_snap_len(0, nv(l));
}

/// `btcert::lemma_body_eq`'s line for a `\R` repeat: its body and its
/// facts are this module's.
pub(crate) proof fn lemma_body_nlrep_eq(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is RepeatOne,
        p.insts@[k + 1] is AnyNewline,
        1 <= nv(l),
    ensures
        super::btsim::body_insns(p, l, k, q) == nlrep_insns(q, l, k, rep_args(p.insts@[k]).2, nl_uni(p)),
        super::btcert::body_f(p, l, k) == nlrep_f(l, rep_args(p.insts@[k]).2, nl_uni(p)),
        super::btcert::body_f(p, l, k).len() == super::btsim::body_insns(p, l, k, q).len(),
        super::btcert::body_f(p, l, k).len() > 0 && super::btcert::body_f(p, l, k)[0] == bd(),
{
    reveal(super::btcert::body_f);
    lemma_nlrep_f_len(q, l, k, rep_args(p.insts@[k]).2, nl_uni(p));
    lemma_nlrep_len(q, l, k, rep_args(p.insts@[k]).2, nl_uni(p));
}

/// A `\R` repeat's body at `q` is certified (`btcert::lemma_body`'s arm).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_nlrep_cert(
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
        p.insts@[k] is RepeatOne,
        p.insts@[k + 1] is AnyNewline,
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    let mode = rep_args(p.insts@[k]).2;
    let uni = nl_uni(p);
    lemma_body_nlrep_eq(p, l, k, q);
    assert(nlrep_ok(p, l, k)) by {
        reveal(super::btsim::inst_ok);
    }
    assert(super::btsim::goes_to(p.insts@[k], k, k + 2));
    assert(k + 2 < p.insts@.len()) by {
        reveal(super::btsim::inst_ok);
    }
    assert(super::btcert::hd_at(fs, l, k + 2));
    lemma_nlrep_len(q, l, k, mode, uni);
    lemma_nlrep_cert(is, fs, sh, l, k, q, mode, uni);
}

/// A `\R` repeat's resume template at `q` is certified
/// (`btcert::lemma_res`'s arm).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_res_nlrep(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int)
    requires
        lctx(is, fs, sh, l),
        super::btcert::rres_pre(is, fs, l, p, k, q),
        p.insts@[k + 1] is AnyNewline,
    ensures
        super::btcert::res_f(p, l, k).len() == super::btsim::resume_insns(p, l, k).len() >= 1,
        super::btcert::res_f(p, l, k)[0] == rs(),
        forall|x: int| q <= x < q + super::btsim::resume_insns(p, l, k).len() ==> #[trigger] lok(is, fs, sh, x),
{
    assert(super::btsim::resume_insns(p, l, k) == nlrep_res_insns(q, l, k)) by {
        reveal(super::btsim::resume_insns);
    }
    assert(super::btcert::res_f(p, l, k) == nlrep_res_f(l)) by {
        reveal(super::btcert::res_f);
    }
    lemma_nlrep_res_len(q, l, k);
    lemma_nlrep_res_cert(is, fs, sh, l, k, q);
}

} // verus!

verus! {

// ---- The emitter's builders, checks and lengths (slice 4) ----

/// `btcert::lemma_res_f_len` for a `\R` repeat: the resume's facts are
/// its words', and start with `rs`.
pub(crate) proof fn lemma_res_f_len_nlrep(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is RepeatOne,
        p.insts@[k + 1] is AnyNewline,
        0 <= nv(l),
    ensures
        super::btcert::res_f(p, l, k).len() == super::btsim::resume_insns(p, l, k).len(),
        super::btcert::res_f(p, l, k).len() > 0 ==> super::btcert::res_f(p, l, k)[0] == rs(),
{
    reveal(super::btsim::resume_insns);
    reveal(super::btcert::res_f);
    reveal(nlrep_res_f);
    lemma_nlrep_res_len(l.res[l.site[k]], l, k);
    super::btrun::lemma_snap_len(0, nv(l));
}

/// `vm::bt::bt_scan`'s admission of the `RepeatOne` over `\R` at `i`:
/// greedy or possessive, its minimum at most its maximum
/// (`nlrep::nl_rep_ok`; [`nlrep_ok`]'s `min <= max`), in either mode and
/// under either `\R` convention: in UTF mode the wide view's
/// `RepeatOne<NlWide>` gets code (BT-R-rep-utf, `btnlu2::nlrepw_ok`;
/// under `PCRE2_BSR_ANYCRLF` with this module's body, `btnlu2::nlrepv_insns`).
pub(crate) fn nlrep_scan_x<U>(p: &Program<U>, i: usize) -> (r: bool)
    requires
        i + 1 < p.insts@.len(),
        p.insts@[i as int] is RepeatOne,
        p.insts@[i + 1] is AnyNewline,
    ensures
        r ==> crate::vm::nlrep::nl_rep_ok(*p, i as int),
{
    let _n = p.insts.len();
    match p.insts[i] {
        Inst::RepeatOne { min, max, mode } => !matches!(mode, RepeatMode::Lazy) && min <= max,
        _ => false,
    }
}

/// The instruction at `k` is a `RepeatOne` over `\R`.
pub(crate) fn nlrep_at_x(p: &Program<u8>, k: usize) -> (r: bool)
    requires
        k < p.insts@.len(),
    ensures
        r == (p.insts@[k as int] is RepeatOne && k + 1 < p.insts@.len() && p.insts@[k + 1] is AnyNewline),
{
    matches!(p.insts[k], Inst::RepeatOne { .. }) && p.insts.len() - k > 1 && matches!(p.insts[k + 1], Inst::AnyNewline)
}

/// `btsim::inst_ok` of a `RepeatOne` over `\R` at `k`: [`nlrep_ok`],
/// computed.
pub(crate) fn nlrep_inst_ok_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is RepeatOne,
        k + 1 < p.insts@.len(),
        p.insts@[k + 1] is AnyNewline,
    ensures
        r == super::btsim::inst_ok(*p, l.lay(), k as int),
{
    proof {
        reveal(super::btsim::inst_ok);
    }
    let ghost lay = l.lay();
    let n = p.insts.len();
    let site = l.site[k];
    assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
    let none = site == u32::MAX;
    let site_ok = site != u32::MAX && (site as usize) < l.sitek.len();
    assert(site_ok == (0 <= lay.site[k as int] < nsites(lay)));
    match p.insts[k] {
        Inst::RepeatOne { min, max, mode } => {
            k + 2 < n && !matches!(mode, RepeatMode::Lazy) && min <= max && !l.bail && super::btvalidate::data_at_x(
                l,
                l.dw[k],
                min as u64,
            ) && super::btvalidate::data_at_x(l, l.dw[k] + 1, super::btvalidate::rep_data_x(min, max, RepeatMode::Lazy))
                && if matches!(mode, RepeatMode::Possessive) {
                none
            } else {
                site_ok
            }
        },
        _ => false,
    }
}

/// `btvalidate::tmpl_len` of a `RepeatOne` over `\R` at `k`: its charge,
/// then [`nlrep_len`].
pub(crate) fn nlrep_tmpl_len_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is RepeatOne,
        k + 1 < p.insts@.len(),
        p.insts@[k + 1] is AnyNewline,
    ensures
        r as int == super::btvalidate::tmpl_len(*p, l.lay(), k as int),
        r <= 0x10000,
{
    let ghost lay = l.lay();
    assert(lay.chg[k as int] == l.chg@[k as int] as int);
    let c: usize = if l.chg[k] > 0 {
        2
    } else {
        0
    };
    let n: usize = if matches!(p.bsr, Bsr::Unicode) {
        21
    } else {
        15
    };
    let push = 11 + 2 * (super::btvalidate::nv_x(l) as usize);
    let t: usize = match p.insts[k] {
        Inst::RepeatOne { mode, .. } => if matches!(mode, RepeatMode::Greedy) {
            3 + push
        } else {
            1
        },
        _ => 1,
    };
    c + 2 * n + 10 + t
}

/// `btvalidate::resume_len` of a `RepeatOne` over `\R` at `k`:
/// [`nlrep_res_len`].
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub(crate) fn nlrep_res_len_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is RepeatOne,
        k + 1 < p.insts@.len(),
        p.insts@[k + 1] is AnyNewline,
    ensures
        r as int == super::btvalidate::resume_len(*p, l.lay(), k as int),
        r <= 0x1000,
{
    18 + 11 + 2 * (super::btvalidate::nv_x(l) as usize)
}

/// `btvalidate::lemma_tmpl_len` for a `RepeatOne` over `\R`.
pub(crate) proof fn lemma_tmpl_len_nlrep(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is RepeatOne,
        p.insts@[k + 1] is AnyNewline,
        0 <= nv(l),
    ensures
        super::btsim::tmpl(p, l, k).len() == super::btvalidate::tmpl_len(p, l, k),
{
    reveal(super::btsim::tmpl);
    lemma_nlrep_len(l.heads[k] + chg_len(l.chg[k]), l, k, rep_args(p.insts@[k]).2, nl_uni(p));
}

/// Appends [`nlr_loop`] at `h` to `out`.
fn nlr_loop_b(out: &mut Ops, h: usize, fail: usize, uni: bool)
    requires
        h < 0x0800_0800,
        fail < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + nlr_loop(h as int, fail as int, uni),
{
    let ghost s0 = old(out)@;
    let n: usize = if uni {
        21
    } else {
        15
    };
    out.push(super::btvalidate::cbx_x(h, 15, false, h + 3 + n));
    let ghost o1 = out@;
    nl_b(out, h + 1, fail, uni);
    let ghost o2 = out@;
    out.push(Op::SubImm { d: 15, n: 15, imm: 1 });
    out.push(b_to_x(h + 2 + n, h));
    assert(n as int == nl_len(uni));
    assert(out@ =~= s0 + nlr_loop(h as int, fail as int, uni));
}

/// Appends [`nlr_tail`] at `done` to `out`: a greedy repeat's frame of
/// site `site`, then on to `nh`.
pub(crate) fn nlr_tail_b(out: &mut Ops, done: usize, l: &BtLayout, site: u32, nh: usize, greedy: bool)
    requires
        done < 0x0800_1000,
        nh < 0x0800_0000,
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        l.fb < 0x1000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + nlr_tail(done as int, l.lay(), site as int, nh as int, greedy),
{
    let ghost s0 = old(out)@;
    if greedy {
        let nx = done + 2 + 11 + 2 * (super::btvalidate::nv_x(l) as usize);
        out.push(Op::CmpReg { n: 2, m: 14 });
        out.push(bc_x(done + 1, Cond::Ls, nx));
        super::btvalidate::push_b(out, done + 2, site, l);
        out.push(b_to_x(nx, nh));
    } else {
        out.push(b_to_x(done, nh));
    }
    assert(out@ =~= s0 + nlr_tail(done as int, l.lay(), site as int, nh as int, greedy));
}

/// `btsim::inst_ok` of a `RepeatOne` over `\R`: [`nlrep_ok`], revealed
/// here alone so that its callers do not carry `inst_ok`'s other arms.
pub(crate) proof fn lemma_nlrep_ok_of(p: Program<u8>, l: BtLay, k: int)
    requires
        super::btsim::inst_ok(p, l, k),
        p.insts@[k] is RepeatOne,
        p.insts@[k + 1] is AnyNewline,
    ensures
        nlrep_ok(p, l, k),
        k + 2 < p.insts@.len(),
{
    reveal(super::btsim::inst_ok);
}

/// Appends [`nlrep_insns`]' words at `q` to `out`, from its parts' operands:
/// block word `d`, the backtrack routine `back`, the site `site`, the
/// next head `nh`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn nlrep_seq_b(out: &mut Ops, q: usize, d: u32, uni: bool, greedy: bool, site: u32, nh: usize, l: &BtLayout)
    requires
        q < 0x0800_0010,
        d < 0x1000,
        nh < 0x0800_0000,
        l.back < 0x1000_0000,
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        l.fb < 0x1000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + (seq![Insn::LdrBlk { t: 15, k: d }] + nlr_loop(q + 1, l.back as int, uni) + nlr_mid(d)
            + nlr_loop(nlr_h2(q as int, uni), nlr_done(q as int, uni), uni) + nlr_tail(
            nlr_done(q as int, uni),
            l.lay(),
            site as int,
            nh as int,
            greedy,
        )),
{
    let ghost s0 = old(out)@;
    let n: usize = if uni {
        21
    } else {
        15
    };
    assert(n as int == nl_len(uni));
    let h2 = q + n + 7;
    let done = q + 2 * n + 10;
    out.push(Op::LoadBlk { t: 15, k: d });
    let ghost o0 = out@;
    nlr_loop_b(out, q + 1, l.back, uni);
    let ghost o1 = out@;
    out.push(Op::Mov { d: 17, s: 2 });
    out.push(Op::AddReg { d: 14, n: 17, m: 15 });
    out.push(Op::LoadBlk { t: 15, k: d + 1 });
    let ghost o2 = out@;
    assert(o2 =~= o1 + nlr_mid(d));
    nlr_loop_b(out, h2, done, uni);
    let ghost o3 = out@;
    nlr_tail_b(out, done, l, site, nh, greedy);
    assert(out@ =~= s0 + (seq![Insn::LdrBlk { t: 15, k: d }] + nlr_loop(q + 1, l.back as int, uni) + nlr_mid(d)
        + nlr_loop(nlr_h2(q as int, uni), nlr_done(q as int, uni), uni) + nlr_tail(
        nlr_done(q as int, uni),
        l.lay(),
        site as int,
        nh as int,
        greedy,
    )));
}

/// Appends the body of the `RepeatOne` over `\R` at `k` at `q` to `out`
/// (`btvalidate::tmpl_b`'s arm): [`nlrep_insns`], stated as
/// `body_insns`.
pub(crate) fn nlrep_body_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is RepeatOne,
        k + 1 < p.insts@.len(),
        p.insts@[k + 1] is AnyNewline,
        super::btsim::inst_ok(*p, l.lay(), k as int),
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + super::btsim::body_insns(*p, l.lay(), k as int, q as int),
{
    let ghost lay = l.lay();
    proof {
        lemma_nlrep_ok_of(*p, lay, k as int);
    }
    let mode = match p.insts[k] {
        Inst::RepeatOne { mode, .. } => mode,
        _ => RepeatMode::Greedy,
    };
    let uni = matches!(p.bsr, Bsr::Unicode);
    let d = l.dw[k];
    assert(lay.dw[k as int] == d as int);
    let nh = l.heads[k + 2];
    assert(lay.heads[k + 2] == nh as int);
    let greedy = matches!(mode, RepeatMode::Greedy);
    let site = l.site[k];
    if greedy {
        assert(lay.site[k as int] == site as int);
    }
    nlrep_seq_b(out, q, d, uni, greedy, site, nh, l);
    proof {
        lemma_nlrep_len(q as int, lay, k as int, mode, uni);
    }
}

/// Appends the resume template of the greedy `RepeatOne` over `\R` at
/// `k`, of site `site`, at `q` to `out` (`btvalidate::resume_b`'s arm):
/// [`nlrep_res_insns`], stated as `resume_insns`.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub(crate) fn nlrep_res_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, site: u32, q: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] super::btsim::inst_ok(*p, l.lay(), j),
        l.site@[k as int] < l.res@.len(),
        site == l.site@[k as int],
        q == l.res@[site as int],
        p.insts@[k as int] is RepeatOne,
        k + 1 < p.insts@.len(),
        p.insts@[k + 1] is AnyNewline,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + super::btsim::resume_insns(*p, l.lay(), k as int),
{
    let ghost start = old(out)@;
    let ghost lay = l.lay();
    assert(lay.site[k as int] == site as int);
    assert(lay.res[site as int] == q as int);
    assert(super::btsim::inst_ok(*p, lay, k as int));
    proof {
        reveal(super::btsim::inst_ok);
    }
    let nh = l.heads[k + 2];
    assert(lay.heads[k + 2] == nh as int);
    let plen = 11 + 2 * (super::btvalidate::nv_x(l) as usize);
    super::btvalidate::chg_b(out, q, 1);
    let ghost o1 = out@;
    let q2 = q + 2;
    let cont = q2 + 15 + plen;
    out.push(Op::CmpReg { n: 2, m: 14 });
    out.push(bc_x(q2 + 1, Cond::Ls, 4));
    out.push(Op::PrevPos { t: 2 });
    out.push(Op::CmpReg { n: 2, m: 14 });
    out.push(bc_x(q2 + 4, Cond::Ls, cont));
    out.push(Op::LoadUnit { t: 9, m: 2 });
    out.push(Op::CmpWImm { n: 9, imm: 0x0a });
    out.push(bc_x(q2 + 7, Cond::Ne, q2 + 13));
    out.push(Op::PrevPos { t: 2 });
    out.push(Op::LoadUnit { t: 9, m: 2 });
    out.push(Op::CmpWImm { n: 9, imm: 0x0d });
    out.push(bc_x(q2 + 11, Cond::Eq, q2 + 13));
    out.push(Op::IncPos);
    out.push(Op::CmpReg { n: 2, m: 14 });
    out.push(bc_x(q2 + 14, Cond::Ls, cont));
    let ghost o2 = out@;
    assert(o2 =~= o1 + nlr_give(q2 as int, cont as int));
    super::btvalidate::push_b(out, q2 + 15, site, l);
    out.push(b_to_x(cont, nh));
    proof {
        reveal(super::btsim::resume_insns);
        reveal(nlrep_res_insns);
    }
    assert(out@ =~= start + super::btsim::resume_insns(*p, lay, k as int));
}

} // verus!
