//! BT-X-rep (#2292): native backtracking code for a `\X` repeat
//! (`RepeatOne<ExtGrapheme>`, `vm::xrep::xg_rep`), proved against the
//! state model's steps (`vm::xrep::xrep_start`, `xrep_back`; the
//! static-boundary runs' arms since S2, `vm::spec_xrep_cs`;
//! verus/theorems/JIT-UTF-xgrep.md).
//!
//! Outside UTF mode a cluster is a CR LF pair or one unit (BT-X,
//! `btxg::lemma_xg_byte`), so a greedy repeat's give-back, the backward
//! walk `cluster::xback`, is one unit back and the CR of a CR LF too
//! above the repeat's floor ([`lemma_xback_byte`]): `nlrep::give_back_n`'s
//! rule, which BT-R-rep's resume (`btnlrep::nlr_give`) runs, but for the
//! window's floor (block word `B_FLOOR`): the walk reads no unit below
//! it, and where no character ends at the position (at or below it) it
//! steps back over continuation units as `exec::back_char` does. The
//! resume therefore bails at or below the window's floor and keeps the
//! LF alone where the CR is below it.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btcert::{
    at_f, bd, chg_f, fcf, fu, fx2f, hd, lctx, lemma_at_f_split, lemma_b_hd, lemma_br, lok, lp,
    push_f, rep_pre, rs, ut_out,
};
#[cfg(verus_keep_ghost)]
use super::btcheck::{Facts, Shape, sub};
use super::btenc::B_FLOOR;
#[cfg(verus_keep_ghost)]
use super::btnative::{
    Nx, Way, at_body, at_resume_rep, back_t, lemma_charges, lemma_moved_vars, lemma_way_after,
    rel_core, rep_t, run_t, way_ok, way_reads,
};
#[cfg(verus_keep_ghost)]
use super::btnl::{lemma_cmpb, nl_lt};
#[cfg(verus_keep_ghost)]
use super::btnlrep::{nlr_mid, nlr_tail, nlr_tail_f, nlr_tail_len};
#[cfg(verus_keep_ghost)]
use super::btrep::{
    kept_loop, kept_rep, lemma_rep_cont, lemma_rep_push, lemma_s_addreg, lemma_s_cbx, lemma_s_mov,
    lemma_s_subimm, lemma_s_subx2, lemma_vm_rep_cs, rep_args,
};
#[cfg(verus_keep_ghost)]
use super::btrun::{
    kept29, lemma_at, lemma_charge, lemma_s_add2, lemma_s_b, lemma_s_bc, lemma_s_cmp21,
    lemma_s_cmpreg, lemma_s_ldr, lemma_s_unit, lemma_then, place, regs_ok,
};
#[cfg(verus_keep_ghost)]
use super::btsim::{
    BMem, Bm, BtLay, b_to, b3_pc, bail_pc, bc, bt_code, cbx, chg_insns, chg_len, d0, data_at,
    exec_b, nsites, nv, push_insns, push_len, rep_data,
};
#[cfg(verus_keep_ghost)]
use super::btutf::{reads_ascii, reads_back};
use super::btvalidate::{BtLayout, b_to_x, bc_x};
#[cfg(verus_keep_ghost)]
use super::btxg::{
    lemma_gb_unit, lemma_xg_byte, lemma_xg_len, lemma_xg_run, xg_byte, xg_insns, xg_pre, xg_reads,
};
use super::check::Cond;
#[cfg(verus_keep_ghost)]
use super::check::{Insn, m64};
use super::op::{Op, Ops};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
#[cfg(verus_keep_ghost)]
#[cfg(verus_keep_ghost)]
use crate::vm::cluster::{char_end, gb_of, joins_spec, xback, xback_loop};
#[cfg(verus_keep_ghost)]
use crate::vm::nlrep::lf_after_cr;
use crate::vm::prog::{Inst, Program, RepeatMode};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    AttemptView, Choice, ChoiceC, Config, RepNext, moved, push_lift, rep_choice, rep_max, rep_want,
};
#[cfg(verus_keep_ghost)]
use crate::vm::xrep::{
    give_back_x, lemma_take_xg_bounds, lemma_take_xg_len, lemma_take_xg_prefix,
    lemma_take_xg_split, take_xg, xg_rep, xrep_back, xrep_start,
};
#[cfg(verus_keep_ghost)]
use cg_pcre2_unicode::props::GraphemeBreak;

verus! {

// ---- The give-back over bytes ----

/// Where a greedy `\X` run from `fl` gives back to from `pos` outside
/// UTF mode, as the backward walk does (`cluster::xback`), in a window
/// whose floor `wf` is below `pos`: one unit back, and the CR of a CR LF
/// too where it is above the run's floor and in the window (the walk
/// reads no unit below `wf`).
pub(crate) proof fn lemma_xback_byte(s: Seq<u8>, wf: int, fl: int, pos: int)
    requires
        0 <= wf < pos,
        fl < pos <= s.len(),
    ensures
        xback(s, wf, false, fl, pos) == if lf_after_cr(s, fl, pos - 1) && wf < pos - 1 {
            pos - 2
        } else {
            pos - 1
        },
{
    reveal(crate::vm::spec::char_before_spec);
    let c1 = s[pos - 1];
    lemma_gb_unit(c1);
    let g1 = gb_of(c1 as u32);
    assert(char_end(s, wf, false, pos) == Some((c1 as u32, 1int)));
    if pos - 1 <= fl {
        return;
    }
    let x = pos - 1;
    assert(g1 != GraphemeBreak::RegionalIndicator);
    reveal_with_fuel(xback_loop, 2);
    assert(xback(s, wf, false, fl, pos) == xback_loop(s, wf, false, fl, x, g1, None));
    if x <= wf {
        assert(char_end(s, wf, false, x) is None);
        return;
    }
    let c0 = s[x - 1];
    lemma_gb_unit(c0);
    let g0 = gb_of(c0 as u32);
    assert(char_end(s, wf, false, x) == Some((c0 as u32, 1int)));
    super::btxg::lemma_joins_lat(g0, g1);
    if c0 == 0x0d && c1 == 0x0a {
        assert(joins_spec(g0, g1));
        assert(g0 == GraphemeBreak::Cr);
        if x - 1 > fl {
            let y = x - 1;
            assert(xback_loop(s, wf, false, fl, x, g1, None) == xback_loop(s, wf, false, fl, y, GraphemeBreak::Cr, None));
            if y > wf {
                let cm = s[y - 1];
                lemma_gb_unit(cm);
                assert(char_end(s, wf, false, y) == Some((cm as u32, 1int)));
                super::btxg::lemma_joins_lat(gb_of(cm as u32), GraphemeBreak::Cr);
            } else {
                assert(char_end(s, wf, false, y) is None);
            }
            assert(xback_loop(s, wf, false, fl, y, GraphemeBreak::Cr, None) == y);
        }
    } else {
        assert(!joins_spec(g0, g1));
    }
}

/// `xrep_back`'s greedy arm for a `\X` repeat outside UTF mode: stuck at
/// or below the repeat's floor `aux`, else, from a position past the
/// window's floor `wf`, on one cluster back ([`lemma_xback_byte`]) with
/// the frame again while above the floor. `btnlrep::lemma_nrep_back_nl`'s
/// statement, with the window's floor.
pub(crate) proof fn lemma_xrep_back_byte(p: Program<u8>, s: Seq<u8>, wf: int, k: int, pos: int, aux: int)
    requires
        xg_rep(p, k),
        !p.utf,
        p.insts@[k] matches Inst::RepeatOne { mode, .. } && mode == RepeatMode::Greedy,
        0 <= wf,
        pos <= s.len(),
    ensures
        pos <= aux ==> xrep_back(p, s, wf, k, pos, aux) == RepNext::Stuck,
        pos > aux && pos > wf ==> ({
            let b = pos - 1;
            let g = if lf_after_cr(s, aux, b) && wf < b {
                b - 1
            } else {
                b
            };
            xrep_back(p, s, wf, k, pos, aux) == RepNext::Go(
                g,
                if g > aux {
                    Some(Choice::Rep(k, g, aux))
                } else {
                    None
                },
            )
        }),
{
    if pos > aux && pos > wf {
        lemma_xback_byte(s, wf, aux, pos);
        assert(give_back_x(p, s, wf, p.insts@[k + 1], pos, aux) == Some(xback(s, wf, false, aux, pos)));
    }
}

} // verus!

verus! {

// ---- The UTF bridge (BT-X-rep-utf, #2319) ----

/// What a run of at most `want` clusters from `pos` reads that UTF mode
/// could decide otherwise: each try's `btxg::xg_reads`, the one that finds
/// no cluster included. The run is taken outside UTF mode ([`xg_byte`]).
pub(crate) open spec fn xrun_reads(s: Seq<u8>, pos: int, want: nat) -> bool
    decreases want,
{
    if want == 0 {
        true
    } else {
        xg_reads(s, pos) && match xg_byte(s, pos) {
            Some(e) => xrun_reads(s, e, (want - 1) as nat),
            None => true,
        }
    }
}

/// A shorter run reads less: [`xrun_reads`] of `want` holds of every
/// `w <= want`.
pub(crate) proof fn lemma_xrun_reads_le(s: Seq<u8>, pos: int, want: nat, w: nat)
    requires
        xrun_reads(s, pos, want),
        w <= want,
    ensures
        xrun_reads(s, pos, w),
    decreases w,
{
    if w > 0 {
        if let Some(e) = xg_byte(s, pos) {
            lemma_xrun_reads_le(s, e, (want - 1) as nat, (w - 1) as nat);
        }
    }
}

/// A run that stops short of `m` clusters reads, whatever more it wants,
/// what it reads wanting `m`: it stopped where no cluster starts.
pub(crate) proof fn lemma_xrun_reads_short(s: Seq<u8>, wf: int, pos: int, m: nat, want: nat)
    requires
        xrun_reads(s, pos, m),
        m <= want,
        take_xg(s, wf, false, pos, m).0 < m,
    ensures
        xrun_reads(s, pos, want),
    decreases m,
{
    reveal_with_fuel(take_xg, 1);
    lemma_xg_byte(s, wf, pos);
    if let Some(e) = xg_byte(s, pos) {
        lemma_xrun_reads_short(s, wf, e, (m - 1) as nat, (want - 1) as nat);
    }
}

/// The reads of a run of `m` clusters that took them all, then of `w`
/// more from its end, are the reads of the run of `m + w`.
pub(crate) proof fn lemma_xrun_reads_join(s: Seq<u8>, wf: int, pos: int, m: nat, w: nat)
    requires
        xrun_reads(s, pos, m),
        take_xg(s, wf, false, pos, m).0 == m,
        xrun_reads(s, take_xg(s, wf, false, pos, m).1, w),
    ensures
        xrun_reads(s, pos, m + w),
    decreases m,
{
    reveal_with_fuel(take_xg, 1);
    if m > 0 {
        lemma_xg_byte(s, wf, pos);
        let e = xg_byte(s, pos)->0;
        lemma_xrun_reads_join(s, wf, e, (m - 1) as nat, w);
        assert((m - 1) as nat + w + 1 == m + w);
    }
}

/// Two runs that want more clusters than the window from `x` holds read
/// the same: every cluster is at least one unit.
pub(crate) proof fn lemma_xrun_reads_long(s: Seq<u8>, x: int, a: nat, b: nat)
    requires
        0 <= x <= s.len(),
        s.len() - x < a,
        s.len() - x < b,
    ensures
        xrun_reads(s, x, a) == xrun_reads(s, x, b),
    decreases a,
{
    if let Some(e) = xg_byte(s, x) {
        lemma_xrun_reads_long(s, e, (a - 1) as nat, (b - 1) as nat);
    }
}

/// The reads of the body's two loops with the bail class are the reads
/// of the repeat's run (greedy or possessive): short of the minimum, the
/// minimum's loop's; else the minimum's and the second loop's, which
/// wants the counts past it (`rep_data`'s figure).
pub(crate) proof fn lemma_xgrep_reads(s: Seq<u8>, wf: int, pos: int, min: u32, max: u32, mode: RepeatMode)
    requires
        min <= max,
        mode != RepeatMode::Lazy,
        0 <= pos <= s.len(),
        s.len() < usize::MAX,
        s.len() < 0x8000_0000_0000_0000,
        xrun_reads(s, pos, min as nat),
    ensures
        ({
            let a = take_xg(s, wf, false, pos, min as nat);
            &&& a.0 < min ==> xrun_reads(s, pos, rep_want(min, max, mode))
            &&& a.0 == min && xrun_reads(s, a.1, rep_data(min, max, RepeatMode::Lazy) as nat) ==> xrun_reads(
                s,
                pos,
                rep_want(min, max, mode),
            )
        }),
{
    let want = rep_want(min, max, mode);
    let a = take_xg(s, wf, false, pos, min as nat);
    let w2 = rep_data(min, max, RepeatMode::Lazy) as nat;
    lemma_take_xg_bounds(s, wf, false, pos, min as nat);
    lemma_take_xg_len(s, wf, false, pos, min as nat);
    assert(min <= want);
    if a.0 < min {
        lemma_xrun_reads_short(s, wf, pos, min as nat, want);
    } else if a.0 == min && xrun_reads(s, a.1, w2) {
        if max == u32::MAX {
            assert(a.1 <= s.len());
            assert(a.1 - pos >= min);
            lemma_xrun_reads_long(s, a.1, w2, (want - min) as nat);
            lemma_xrun_reads_join(s, wf, pos, min as nat, (want - min) as nat);
        } else {
            assert(w2 == max - min);
            lemma_xrun_reads_join(s, wf, pos, min as nat, w2);
        }
    }
}

/// The bridge for a run of clusters: where every unit the run reads is
/// below 0x80 ([`xrun_reads`]), the run in UTF mode takes the clusters it
/// takes outside it (`btxg::lemma_xg_mode` at each).
pub(crate) proof fn lemma_take_xg_mode(s: Seq<u8>, wf: int, pos: int, want: nat)
    requires
        xrun_reads(s, pos, want),
    ensures
        take_xg(s, wf, true, pos, want) == take_xg(s, wf, false, pos, want),
    decreases want,
{
    reveal_with_fuel(take_xg, 1);
    if want > 0 {
        super::btxg::lemma_xg_mode(s, wf, pos);
        lemma_xg_byte(s, wf, pos);
        if let Some(e) = xg_byte(s, pos) {
            lemma_take_xg_mode(s, wf, e, (want - 1) as nat);
        }
    }
}

/// What the give-back from `pos` with the repeat's floor `fl` reads that
/// UTF mode could decide otherwise, past the window's floor `wf`: the unit
/// before `pos`, and the one before that where it is above both floors (a
/// wide Prepend before it, or a wide character ending there, would join or
/// decode otherwise).
pub(crate) open spec fn xgb_reads(s: Seq<u8>, wf: int, fl: int, pos: int) -> bool {
    &&& wf < pos && fl < pos ==> 0 < pos <= s.len() && s[pos - 1] < 0x80
    &&& wf < pos - 1 && fl < pos - 1 ==> s[pos - 2] < 0x80
}

/// What backtracking onto a `\X` repeat's choice point `Rep(x, aux)` of
/// `q` reads that UTF mode could decide otherwise: a greedy one's
/// give-back from above its floor, past the window's floor
/// ([`xgb_reads`]); a lazy one's next cluster (`btxg::xg_reads`).
pub(crate) open spec fn xback_reads(q: Program<u8>, v: AttemptView<u8>, x: Config, aux: int) -> bool {
    if super::btutf::greedy_at(q, x.pc) {
        x.pos > aux ==> 0 <= v.floor < x.pos && xgb_reads(v.s, v.floor, aux, x.pos)
    } else {
        xg_reads(v.s, x.pos)
    }
}

/// No property joins a CR before it: no row of `GB_TABLE` has CR's bit.
pub(crate) proof fn lemma_joins_cr(g: GraphemeBreak)
    ensures
        !joins_spec(g, GraphemeBreak::Cr),
{
    assert(GraphemeBreak::Cr as u32 == 0);
    let r = crate::vm::cluster::gb_row(g);
    let b = g as u32;
    // Every row is an or of single bits, none of them bit 0.
    assert(r & 1u32 == 0) by {
        assert(GraphemeBreak::Lf as u32 == 1);
        assert(GraphemeBreak::Extend as u32 == 3);
        assert(GraphemeBreak::Prepend as u32 == 4);
        assert(GraphemeBreak::SpacingMark as u32 == 5);
        assert(GraphemeBreak::L as u32 == 6);
        assert(GraphemeBreak::V as u32 == 7);
        assert(GraphemeBreak::T as u32 == 8);
        assert(GraphemeBreak::Lv as u32 == 9);
        assert(GraphemeBreak::Lvt as u32 == 10);
        assert(GraphemeBreak::RegionalIndicator as u32 == 11);
        assert(GraphemeBreak::Other as u32 == 12);
        assert(GraphemeBreak::Zwj as u32 == 13);
        assert(GraphemeBreak::ExtendedPictographic as u32 == 14);
        let e = (1u32 << 3u32) | (1u32 << 5u32) | (1u32 << 13u32);
        assert(e & 1u32 == 0) by (bit_vector)
            requires e == (1u32 << 3u32) | (1u32 << 5u32) | (1u32 << 13u32);
        assert((1u32 << 1u32) & 1u32 == 0) by (bit_vector);
        assert(0u32 & 1u32 == 0) by (bit_vector);
        assert((1u32 << 11u32) & 1u32 == 0) by (bit_vector);
        assert((e | (1u32 << 14u32)) & 1u32 == 0) by (bit_vector)
            requires e == (1u32 << 3u32) | (1u32 << 5u32) | (1u32 << 13u32);
        assert((e | (1u32 << 8u32)) & 1u32 == 0) by (bit_vector)
            requires e == (1u32 << 3u32) | (1u32 << 5u32) | (1u32 << 13u32);
        assert((e | (1u32 << 7u32) | (1u32 << 8u32)) & 1u32 == 0) by (bit_vector)
            requires e == (1u32 << 3u32) | (1u32 << 5u32) | (1u32 << 13u32);
        assert((e | ((1u32 << 6u32) | (1u32 << 7u32) | (1u32 << 9u32) | (1u32 << 10u32))) & 1u32 == 0) by (bit_vector)
            requires e == (1u32 << 3u32) | (1u32 << 5u32) | (1u32 << 13u32);
        assert((e | (1u32 << 4u32) | (1u32 << 6u32) | (1u32 << 7u32) | (1u32 << 8u32) | (1u32 << 9u32) | (1u32 << 10u32)
            | (1u32 << 12u32) | (1u32 << 11u32)) & 1u32 == 0) by (bit_vector)
            requires e == (1u32 << 3u32) | (1u32 << 5u32) | (1u32 << 13u32);
    }
    assert(crate::vm::cluster::gb_bit(GraphemeBreak::Cr) == 1u32) by {
        assert(1u32 << 0u32 == 1u32) by (bit_vector);
    }
}

/// The bridge for the give-back: past the window's floor, where the units
/// it reads are below 0x80 ([`xgb_reads`]), the backward walk in UTF mode
/// steps back where it steps outside it ([`lemma_xback_byte`]): the
/// characters it reads decode alone, only a CR LF of them joins, and
/// nothing joins a CR before it ([`lemma_joins_cr`]).
pub(crate) proof fn lemma_xback_mode(s: Seq<u8>, wf: int, fl: int, pos: int)
    requires
        0 <= wf < pos,
        fl < pos <= s.len(),
        xgb_reads(s, wf, fl, pos),
    ensures
        xback(s, wf, true, fl, pos) == xback(s, wf, false, fl, pos),
{
    reveal(crate::vm::spec::char_before_spec);
    lemma_xback_byte(s, wf, fl, pos);
    let c1 = s[pos - 1];
    lemma_gb_unit(c1);
    let g1 = gb_of(c1 as u32);
    assert(char_end(s, wf, true, pos) == Some((c1 as u32, 1int)));
    if pos - 1 <= fl {
        return;
    }
    let x = pos - 1;
    assert(g1 != GraphemeBreak::RegionalIndicator);
    reveal_with_fuel(xback_loop, 2);
    assert(xback(s, wf, true, fl, pos) == xback_loop(s, wf, true, fl, x, g1, None));
    if x <= wf {
        assert(char_end(s, wf, true, x) is None);
        return;
    }
    let c0 = s[x - 1];
    lemma_gb_unit(c0);
    let g0 = gb_of(c0 as u32);
    assert(char_end(s, wf, true, x) == Some((c0 as u32, 1int)));
    super::btxg::lemma_joins_lat(g0, g1);
    if c0 == 0x0d && c1 == 0x0a {
        assert(joins_spec(g0, g1));
        if x - 1 > fl {
            let y = x - 1;
            assert(xback_loop(s, wf, true, fl, x, g1, None) == xback_loop(s, wf, true, fl, y, GraphemeBreak::Cr, None));
            if let Some((pv, plen)) = char_end(s, wf, true, y) {
                lemma_joins_cr(gb_of(pv));
            }
            assert(xback_loop(s, wf, true, fl, y, GraphemeBreak::Cr, None) == y);
        }
    } else {
        assert(!joins_spec(g0, g1));
    }
}

/// `xrep_start` of a `\X` repeat in UTF mode is its step outside it, where
/// the run's reads are below 0x80 ([`lemma_take_xg_mode`]).
pub(crate) proof fn lemma_xrep_start_mode(
    p: Program<u8>,
    s: Seq<u8>,
    wf: int,
    k: int,
    pos: int,
    min: u32,
    max: u32,
    mode: RepeatMode,
)
    requires
        xg_rep(p, k),
        xrun_reads(s, pos, rep_want(min, max, mode)),
        xrun_reads(s, pos, min as nat),
    ensures
        xrep_start(p, s, wf, k, pos, min, max, mode) == xrep_start(
            super::btsim::nonutf(p),
            s,
            wf,
            k,
            pos,
            min,
            max,
            mode,
        ),
{
    let q = super::btsim::nonutf(p);
    assert(q.insts == p.insts);
    if !p.utf {
        assert(q == p);
        return;
    }
    lemma_take_xg_mode(s, wf, pos, rep_want(min, max, mode));
    lemma_take_xg_mode(s, wf, pos, min as nat);
}

/// `xrep_back` of a `\X` repeat in UTF mode is its step outside it, past
/// the window's floor: a greedy one's where the give-back's reads are
/// below 0x80 ([`lemma_xback_mode`]), a lazy one's where its next
/// cluster's are (`btxg::lemma_xg_mode`).
pub(crate) proof fn lemma_xrep_back_mode(p: Program<u8>, s: Seq<u8>, wf: int, k: int, pos: int, aux: int)
    requires
        xg_rep(p, k),
        0 <= wf,
        super::btutf::greedy_at(p, k) ==> (pos > aux ==> wf < pos && xgb_reads(s, wf, aux, pos)),
        !super::btutf::greedy_at(p, k) ==> xg_reads(s, pos),
    ensures
        xrep_back(p, s, wf, k, pos, aux) == xrep_back(super::btsim::nonutf(p), s, wf, k, pos, aux),
{
    let q = super::btsim::nonutf(p);
    assert(q.insts == p.insts);
    if !p.utf {
        assert(q == p);
        return;
    }
    if super::btutf::greedy_at(p, k) {
        if pos > aux {
            lemma_xback_mode(s, wf, aux, pos);
        }
    } else {
        super::btxg::lemma_xg_mode(s, wf, pos);
    }
}

/// The cut at a fragment's end `f` (`btcut`, #835) keeps a run of
/// clusters from `pos`, at most `f`, whose reads are below 0x80: the unit
/// at `f`, if any, is not, so every cluster the run takes ends by `f`
/// and ends there in the cut window too, with the same reads.
pub(crate) proof fn lemma_take_xg_cut(s: Seq<u8>, wf: int, f: int, pos: int, want: nat)
    requires
        0 <= f <= s.len(),
        f < s.len() ==> s[f] >= 0x80,
        pos <= f,
        xrun_reads(s, pos, want),
    ensures
        xrun_reads(s.subrange(0, f), pos, want),
        take_xg(s.subrange(0, f), wf, false, pos, want) == take_xg(s, wf, false, pos, want),
        take_xg(s, wf, false, pos, want).1 <= f,
    decreases want,
{
    reveal_with_fuel(take_xg, 1);
    let c = s.subrange(0, f);
    if want == 0 {
        return;
    }
    lemma_xg_byte(s, wf, pos);
    lemma_xg_byte(c, wf, pos);
    if 0 <= pos && pos < s.len() {
        assert(s[pos] < 0x80);
        assert(pos < f);
        assert(c[pos] == s[pos]);
        if pos + 1 < s.len() {
            assert(s[pos + 1] < 0x80);
            assert(pos + 1 < f || f == s.len());
            if pos + 1 < f {
                assert(c[pos + 1] == s[pos + 1]);
            }
        }
        if f == s.len() {
            assert(c =~= s);
        }
        assert(xg_byte(c, pos) == xg_byte(s, pos));
        assert(xg_reads(c, pos));
        if let Some(e) = xg_byte(s, pos) {
            lemma_take_xg_cut(s, wf, f, e, (want - 1) as nat);
        }
    } else {
        assert(xg_byte(c, pos) is None);
    }
}

/// [`lemma_take_xg_cut`] for a `\X` repeat's step outside UTF mode
/// (`xrep_start`): the same in the window cut at `f`, its places by `f`,
/// and its reads there too.
pub(crate) proof fn lemma_xrep_start_cut(
    q: Program<u8>,
    s: Seq<u8>,
    wf: int,
    f: int,
    k: int,
    pos: int,
    min: u32,
    max: u32,
    mode: RepeatMode,
)
    requires
        !q.utf,
        xg_rep(q, k),
        0 <= f <= s.len(),
        f < s.len() ==> s[f] >= 0x80,
        pos <= f,
        xrun_reads(s, pos, rep_want(min, max, mode)),
        xrun_reads(s, pos, min as nat),
    ensures
        xrun_reads(s.subrange(0, f), pos, rep_want(min, max, mode)),
        xrun_reads(s.subrange(0, f), pos, min as nat),
        xrep_start(q, s.subrange(0, f), wf, k, pos, min, max, mode) == xrep_start(q, s, wf, k, pos, min, max, mode),
        super::btutf::rep_le(xrep_start(q, s, wf, k, pos, min, max, mode), f),
{
    lemma_take_xg_cut(s, wf, f, pos, rep_want(min, max, mode));
    lemma_take_xg_cut(s, wf, f, pos, min as nat);
    lemma_take_xg_bounds(s, wf, false, pos, min as nat);
    lemma_take_xg_bounds(s, wf, false, pos, rep_want(min, max, mode));
}

/// Backtracking onto a `\X` repeat's choice point `Rep(x, aux)` of `q`
/// outside UTF mode, `x.pos` at most `f`, whose reads are below 0x80
/// (`xback_reads`), is the same in the view cut at `f`, keeps its places
/// by `f`, and reads the same there: a greedy give-back reads only below
/// the position ([`lemma_xback_byte`]), a lazy next cluster ends by `f`.
pub(crate) proof fn lemma_xrep_back_cut(q: Program<u8>, v: AttemptView<u8>, f: int, x: Config, aux: int)
    requires
        !q.utf,
        xg_rep(q, x.pc),
        super::btcut::cut_fits(v, f),
        x.pos <= f,
        xback_reads(q, v, x, aux),
    ensures
        xback_reads(q, crate::vm::spec::cut_view(v, f), x, aux),
        xrep_back(q, crate::vm::spec::cut_view(v, f).s, v.floor, x.pc, x.pos, aux) == xrep_back(
            q,
            v.s,
            v.floor,
            x.pc,
            x.pos,
            aux,
        ),
        super::btutf::rep_le(xrep_back(q, v.s, v.floor, x.pc, x.pos, aux), f),
{
    let w = crate::vm::spec::cut_view(v, f);
    let s = v.s;
    let c = w.s;
    assert(c == s.subrange(0, f));
    if super::btutf::greedy_at(q, x.pc) {
        if x.pos > aux {
            let pos = x.pos;
            assert(c[pos - 1] == s[pos - 1]);
            if v.floor < pos - 1 && aux < pos - 1 {
                assert(c[pos - 2] == s[pos - 2]);
            }
            lemma_xrep_back_byte(q, s, v.floor, x.pc, pos, aux);
            lemma_xrep_back_byte(q, c, v.floor, x.pc, pos, aux);
            if pos - 1 >= 1 {
                assert(c[pos - 2] == s[pos - 2]);
            }
            assert(crate::vm::nlrep::lf_after_cr(c, aux, pos - 1) == crate::vm::nlrep::lf_after_cr(s, aux, pos - 1));
        }
    } else {
        let pos = x.pos;
        lemma_xg_byte(s, v.floor, pos);
        lemma_xg_byte(c, v.floor, pos);
        if 0 <= pos && pos < s.len() {
            assert(s[pos] < 0x80);
            assert(pos < f);
            assert(c[pos] == s[pos]);
            if pos + 1 < s.len() {
                assert(s[pos + 1] < 0x80);
                assert(pos + 1 < f || f == s.len());
                if pos + 1 < f {
                    assert(c[pos + 1] == s[pos + 1]);
                }
            }
            if f == s.len() {
                assert(c =~= s);
            }
            assert(xg_byte(c, pos) == xg_byte(s, pos));
        } else {
            assert(xg_byte(c, pos) is None);
        }
        assert(xg_reads(c, pos));
    }
}

/// `btcut::lemma_run_cut`'s step at a `\X` repeat of `q` (outside UTF
/// mode): `vm_run_c` has none, so it is stuck in both views; the reads
/// are those of its answer `xrep_start`, the same in the cut view, whose
/// places are by `f` ([`lemma_xrep_start_cut`]).
pub(crate) proof fn lemma_xrep_cut(
    q: Program<u8>,
    v: AttemptView<u8>,
    f: int,
    c: Config,
    stack: Seq<ChoiceC>,
    fuel: nat,
    min: u32,
    max: u32,
    mode: RepeatMode,
)
    requires
        super::btcut::cut_ok(q, v, f),
        c.pos <= f,
        fuel >= 1,
        q.insts@[c.pc] == (Inst::RepeatOne { min, max, mode }),
        xg_rep(q, c.pc),
        reads_ascii(q, v, c, stack, fuel),
    ensures
        crate::vm::spec::vm_run_c(q, crate::vm::spec::cut_view(v, f), c, stack, fuel) == crate::vm::spec::vm_run_c(
            q,
            v,
            c,
            stack,
            fuel,
        ),
        super::btutf::reads_rep(q, v, c, xrep_start(q, v.s, v.floor, c.pc, c.pos, min, max, mode), stack, (fuel - 1) as nat),
        super::btutf::rep_le(xrep_start(q, v.s, v.floor, c.pc, c.pos, min, max, mode), f),
        super::btutf::reads_rep(
            q,
            crate::vm::spec::cut_view(v, f),
            c,
            xrep_start(q, v.s, v.floor, c.pc, c.pos, min, max, mode),
            stack,
            (fuel - 1) as nat,
        ) ==> reads_ascii(q, crate::vm::spec::cut_view(v, f), c, stack, fuel),
{
    let w = crate::vm::spec::cut_view(v, f);
    reveal_with_fuel(crate::vm::spec::vm_run_c, 1);
    reveal_with_fuel(crate::vm::spec::vm_rep_c, 1);
    super::btutf::lemma_reads_xrep(q, v, c, stack, fuel, min, max, mode);
    super::btutf::lemma_reads_xrep(q, w, c, stack, fuel, min, max, mode);
    lemma_xrep_start_cut(q, v.s, v.floor, f, c.pc, c.pos, min, max, mode);
    crate::vm::xrep::lemma_xg_rep_not_local(q, c.pc);
    assert(crate::vm::spec::rep_start(q, v.s, c.pc, c.pos, min, max, mode) is Stuck);
    assert(crate::vm::spec::rep_start(q, w.s, c.pc, c.pos, min, max, mode) is Stuck);
    let g = (fuel - 1) as nat;
    assert(crate::vm::spec::vm_rep_c(q, v, c, RepNext::Stuck, stack, g) is None);
    assert(crate::vm::spec::vm_rep_c(q, w, c, RepNext::Stuck, stack, g) is None);
    assert(crate::vm::spec::vm_run_c(q, v, c, stack, fuel) == crate::vm::spec::vm_rep_c(
        q,
        v,
        c,
        crate::vm::spec::rep_start(q, v.s, c.pc, c.pos, min, max, mode),
        stack,
        g,
    ));
    assert(crate::vm::spec::vm_run_c(q, w, c, stack, fuel) == crate::vm::spec::vm_rep_c(
        q,
        w,
        c,
        crate::vm::spec::rep_start(q, w.s, c.pc, c.pos, min, max, mode),
        stack,
        g,
    ));
}

/// `btcut::lemma_back_cut`'s step onto a `\X` repeat's choice point
/// `Rep(x, aux)` of `q` (outside UTF mode): stuck in both views, as at its
/// start; the reads are those of its answer `xrep_back`, the same in the
/// cut view, whose places are by `f` ([`lemma_xrep_back_cut`]).
pub(crate) proof fn lemma_xback_cut(
    q: Program<u8>,
    v: AttemptView<u8>,
    f: int,
    stack: Seq<ChoiceC>,
    fuel: nat,
    x: Config,
    aux: int,
)
    requires
        super::btcut::cut_ok(q, v, f),
        fuel >= 1,
        stack.len() > 0,
        stack.last() == ChoiceC::Rep(x, aux),
        x.pos <= f,
        xg_rep(q, x.pc),
        reads_back(q, v, stack, fuel),
    ensures
        crate::vm::spec::vm_back_c(q, crate::vm::spec::cut_view(v, f), stack, fuel) == crate::vm::spec::vm_back_c(
            q,
            v,
            stack,
            fuel,
        ),
        super::btutf::reads_rep(q, v, x, xrep_back(q, v.s, v.floor, x.pc, x.pos, aux), stack.drop_last(), (fuel - 1) as nat),
        super::btutf::rep_le(xrep_back(q, v.s, v.floor, x.pc, x.pos, aux), f),
        super::btutf::reads_rep(
            q,
            crate::vm::spec::cut_view(v, f),
            x,
            xrep_back(q, v.s, v.floor, x.pc, x.pos, aux),
            stack.drop_last(),
            (fuel - 1) as nat,
        ) ==> reads_back(q, crate::vm::spec::cut_view(v, f), stack, fuel),
{
    let w = crate::vm::spec::cut_view(v, f);
    reveal_with_fuel(crate::vm::spec::vm_back_c, 1);
    reveal_with_fuel(crate::vm::spec::vm_rep_c, 1);
    super::btutf::lemma_reads_xback(q, v, stack, fuel, x, aux);
    super::btutf::lemma_reads_xback(q, w, stack, fuel, x, aux);
    lemma_xrep_back_cut(q, v, f, x, aux);
    crate::vm::xrep::lemma_xg_rep_not_local(q, x.pc);
    assert(crate::vm::spec::rep_back(q, v.s, x.pc, x.pos, aux) is Stuck);
    assert(crate::vm::spec::rep_back(q, w.s, x.pc, x.pos, aux) is Stuck);
    let g = (fuel - 1) as nat;
    assert(crate::vm::spec::vm_rep_c(q, v, x, RepNext::Stuck, stack.drop_last(), g) is None);
    assert(crate::vm::spec::vm_rep_c(q, w, x, RepNext::Stuck, stack.drop_last(), g) is None);
    assert(!crate::vm::spec_vlb::retry_x(q, x));
}

/// A `\X` repeat's steps outside UTF mode keep the places at or past `m`
/// (`btutf::rep_ge`): the run ends at or past where it starts, its
/// minimum's end (a greedy frame's floor) too; a greedy give-back from
/// above its floor `aux`, at least `m`, past the window's floor, ends at
/// or above `aux`; a lazy one's next cluster ends past the position.
pub(crate) proof fn lemma_xrep_ge(
    p: Program<u8>,
    s: Seq<u8>,
    wf: int,
    k: int,
    pos: int,
    aux: int,
    min: u32,
    max: u32,
    mode: RepeatMode,
    m: int,
)
    requires
        xg_rep(p, k),
        p.insts@[k] == (Inst::RepeatOne { min, max, mode }),
        0 <= wf,
        pos >= m,
    ensures
        super::btutf::rep_ge(p, xrep_start(super::btsim::nonutf(p), s, wf, k, pos, min, max, mode), m),
        (super::btutf::greedy_at(p, k) ==> aux >= m && (pos > aux ==> wf < pos && pos <= s.len())) ==> super::btutf::rep_ge(
            p,
            xrep_back(super::btsim::nonutf(p), s, wf, k, pos, aux),
            m,
        ),
{
    let q = super::btsim::nonutf(p);
    assert(q.insts == p.insts);
    lemma_take_xg_bounds(s, wf, false, pos, rep_want(min, max, mode));
    lemma_take_xg_bounds(s, wf, false, pos, min as nat);
    crate::vm::xrep::lemma_cluster_end_within(s, wf, false, pos);
    if super::btutf::greedy_at(p, k) && aux >= m && wf < pos && pos > aux && pos <= s.len() {
        lemma_xrep_back_byte(q, s, wf, k, pos, aux);
    }
}

} // verus!

verus! {

// ---- The body ----

/// One loop of the run at its head `h`: `cbz x15` past it when the count
/// is spent, one `\X` ([`xg_insns`] outside UTF mode) failing to `fail`,
/// the count down and the back edge. `btnlrep::nlr_loop` with `\X` as its
/// item.
pub(crate) open spec fn xgr_loop(h: int, fail: int) -> Seq<Insn> {
    seq![cbx(h, 15, false, h + 15)] + xg_insns(h + 1, fail, false) + seq![
        Insn::SubImm { d: 15, n: 15, imm: 1 },
        b_to(h + 14, h),
    ]
}

/// Where the second loop's head is.
pub(crate) open spec fn xgr_h2(q: int) -> int {
    q + 19
}

/// Where the run ends.
pub(crate) open spec fn xgr_done(q: int) -> int {
    q + 34
}

/// The body's words: with the bail class (UTF mode, BT-X-rep-utf, #2319)
/// its loops are [`xgr_loop_u`]'s.
pub(crate) open spec fn xgrep_len(l: BtLay, mode: RepeatMode) -> int {
    if mode == RepeatMode::Lazy {
        if l.bail {
            xgrl_len_u(l)
        } else {
            xgrl_len(l)
        }
    } else if l.bail {
        52 + nlr_tail_len(l, mode == RepeatMode::Greedy)
    } else {
        34 + nlr_tail_len(l, mode == RepeatMode::Greedy)
    }
}

/// The forward template of the greedy or possessive `RepeatOne` over `\X`
/// at `k` (at `q`) outside UTF mode: the minimum's count from block word
/// `d`, the loop of the minimum's clusters to the backtrack routine, the
/// floor ([`nlr_mid`]), the loop of the counts past it, and a greedy
/// repeat's frame ([`nlr_tail`]). `btnlrep::nlrep_insns`'s shape. A lazy
/// one's is [`xgrl_insns`]; with the bail class (UTF mode, BT-X-rep-utf,
/// #2319) they are [`xgrep_insns_u`] and [`xgrl_insns_u`].
#[verifier::opaque]
pub(crate) open spec fn xgrep_insns(q: int, l: BtLay, k: int, mode: RepeatMode) -> Seq<Insn> {
    let d = l.dw[k] as u32;
    if l.bail {
        if mode == RepeatMode::Lazy {
            xgrl_insns_u(q, l, k)
        } else {
            xgrep_insns_u(q, l, k, mode)
        }
    } else if mode == RepeatMode::Lazy {
        xgrl_insns(q, l, k)
    } else {
        seq![Insn::LdrBlk { t: 15, k: d }] + xgr_loop(q + 1, l.back) + nlr_mid(d) + xgr_loop(xgr_h2(q), xgr_done(q))
            + nlr_tail(xgr_done(q), l, l.site[k], l.heads[k + 2], mode == RepeatMode::Greedy)
    }
}

/// [`xgrep_insns`]'s parts and its length.
pub(crate) proof fn lemma_xgrep_len(q: int, l: BtLay, k: int, mode: RepeatMode)
    requires
        0 <= nv(l),
    ensures
        xgr_loop(q + 1, l.back).len() == 15,
        xgr_loop(xgr_h2(q), xgr_done(q)).len() == 15,
        nlr_tail(xgr_done(q), l, l.site[k], l.heads[k + 2], mode == RepeatMode::Greedy).len() == nlr_tail_len(
            l,
            mode == RepeatMode::Greedy,
        ),
        !l.bail && mode != RepeatMode::Lazy ==> xgrep_insns(q, l, k, mode) == seq![
            Insn::LdrBlk { t: 15, k: l.dw[k] as u32 },
        ] + xgr_loop(q + 1, l.back) + nlr_mid(l.dw[k] as u32) + xgr_loop(xgr_h2(q), xgr_done(q)) + nlr_tail(
            xgr_done(q),
            l,
            l.site[k],
            l.heads[k + 2],
            mode == RepeatMode::Greedy,
        ),
        !l.bail && mode == RepeatMode::Lazy ==> xgrep_insns(q, l, k, mode) == xgrl_insns(q, l, k),
        l.bail && mode != RepeatMode::Lazy ==> xgrep_insns(q, l, k, mode) == xgrep_insns_u(q, l, k, mode),
        l.bail && mode == RepeatMode::Lazy ==> xgrep_insns(q, l, k, mode) == xgrl_insns_u(q, l, k),
        xgrep_insns(q, l, k, mode).len() == xgrep_len(l, mode),
{
    reveal(xgrep_insns);
    lemma_xg_len(q + 2, l.back, false);
    lemma_xg_len(xgr_h2(q) + 1, xgr_done(q), false);
    super::btrun::lemma_snap_len(0, nv(l));
    if mode == RepeatMode::Lazy {
        lemma_xgrl_len(q, l, k);
        lemma_xgrl_len_u(q, l, k);
    } else {
        lemma_xgrep_len_u(q, l, k, mode);
    }
}

// ---- The lazy form ----

/// Where a lazy body's frame is pushed.
pub(crate) open spec fn xgrl_pp(q: int) -> int {
    q + 18
}

/// Where a lazy body goes on.
pub(crate) open spec fn xgrl_nx(q: int, l: BtLay) -> int {
    q + 18 + push_len(l)
}

/// A lazy body's words.
pub(crate) open spec fn xgrl_len(l: BtLay) -> int {
    19 + push_len(l)
}

/// The forward template of the lazy `RepeatOne` over `\X` at `k` (at
/// `q`) outside UTF mode: the minimum's count from block word `d`, the
/// loop of the minimum's clusters to the backtrack routine, the counts
/// past it from `d + 1` into x14, past the frame when there are none,
/// the frame, and on. `btsim::rep_insns`'s lazy shape with [`xgr_loop`]
/// as its run.
pub(crate) open spec fn xgrl_insns(q: int, l: BtLay, k: int) -> Seq<Insn> {
    let d = l.dw[k] as u32;
    let nx = xgrl_nx(q, l);
    seq![Insn::LdrBlk { t: 15, k: d }] + xgr_loop(q + 1, l.back) + seq![
        Insn::LdrBlk { t: 14, k: (d + 1) as u32 },
        cbx(q + 17, 14, false, nx),
    ] + push_insns(xgrl_pp(q), l.site[k], l) + seq![b_to(nx, l.heads[k + 2])]
}

/// [`xgrl_insns`]'s length.
pub(crate) proof fn lemma_xgrl_len(q: int, l: BtLay, k: int)
    requires
        0 <= nv(l),
    ensures
        xgr_loop(q + 1, l.back).len() == 15,
        push_insns(xgrl_pp(q), l.site[k], l).len() == push_len(l),
        xgrl_insns(q, l, k).len() == xgrl_len(l),
{
    lemma_xg_len(q + 2, l.back, false);
    super::btrun::lemma_snap_len(0, nv(l));
}

/// What the dispatch gives of a `RepeatOne` over `\X` at `k` from
/// `bt_code`, over a program outside UTF mode (a UTF program's code is
/// built for its non-UTF copy, `btsim::nonutf`, with the bail class):
/// its item after it, the minimum at most the maximum, its data words,
/// the body past its head's charge (the bail forms where `l.bail`,
/// BT-X-rep-utf), a greedy or lazy repeat's site and resume template
/// (likewise), and the head after its item charging.
/// `btnlrep::nlrep_code`'s shape.
pub(crate) open spec fn xgrep_code(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int) -> bool {
    let (min, max, mode) = rep_args(p.insts@[k]);
    let q = l.heads[k] + chg_len(l.chg[k]);
    &&& 0 <= k
    &&& k + 2 < p.insts@.len()
    &&& p.insts@[k] is RepeatOne
    &&& p.insts@[k + 1] is ExtGrapheme
    &&& !p.utf
    &&& min <= max
    &&& l.chg[k + 2] > 0
    &&& data_at(l, l.dw[k], min as int)
    &&& data_at(l, l.dw[k] + 1, rep_data(min, max, RepeatMode::Lazy))
    &&& at_code(is, q, xgrep_insns(q, l, k, mode))
    &&& (mode == RepeatMode::Possessive) == (l.site[k] == -1)
    &&& mode == RepeatMode::Greedy ==> 0 <= l.site[k] < nsites(l) && l.sitek[l.site[k]] == k && at_code(
        is,
        l.res[l.site[k]],
        if l.bail {
            xgrg_res_insns_u(l.res[l.site[k]], l, k)
        } else {
            xgrg_res_insns(l.res[l.site[k]], l, k)
        },
    )
    // The lazy form (part 2): its site's resume is `xgrl_res_insns`
    // (`xgrl_res_insns_u` with the bail class, BT-X-rep-utf).
    &&& mode == RepeatMode::Lazy ==> 0 <= l.site[k] < nsites(l) && l.sitek[l.site[k]] == k && at_code(
        is,
        l.res[l.site[k]],
        if l.bail {
            xgrl_res_insns_u(l.res[l.site[k]], l, k, max != u32::MAX)
        } else {
            xgrl_res_insns(l.res[l.site[k]], l, k, max != u32::MAX)
        },
    )
}

// ---- JS3': the run of clusters ----

/// The lone template at `q` outside UTF mode (`btxg::lemma_xg_run`), with
/// the position kept where no cluster starts: the second loop fails to
/// the run's end.
pub(crate) proof fn lemma_xgp_run(is: Seq<Insn>, c: Bm, mem: BMem, q: int, back: int) -> (r: (nat, Bm))
    requires
        xg_pre(is, c, mem, q, back, false),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept29(r.1, c),
        r.1.m.pc == match xg_byte(mem.subj, c.m.x[2]) {
            Some(_) => q + 12,
            None => back,
        },
        r.1.m.x[2] == match xg_byte(mem.subj, c.m.x[2]) {
            Some(e) => e,
            None => c.m.x[2],
        },
{
    if xg_byte(mem.subj, c.m.x[2]) is Some {
        return lemma_xg_run(is, c, mem, q, back, false);
    }
    let t = xg_insns(q, back, false);
    reveal(xg_insns);
    lemma_at(is, q, t, 0);
    lemma_at(is, q, t, 1);
    lemma_s_cmp21(is, c, mem);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_bc(is, c1, mem, Cond::Hs, back);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    (2, c2)
}

/// A loop of the run at its head `h` ([`xgr_loop`]), the count `w` in
/// x15: the run of at most `w` clusters from the position (`take_xg`), to
/// the loop's end when it took `w`, else to `fail`, with the position at
/// the run's end and the counts left in x15 either way.
pub(crate) proof fn lemma_xgr_run(is: Seq<Insn>, c: Bm, mem: BMem, h: int, fail: int, wf: int, w: nat) -> (r: (nat, Bm))
    requires
        at_code(is, h, xgr_loop(h, fail)),
        c.m.pc == h,
        c.m.x[15] == w,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] <= c.m.x[1],
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= h,
        place(h + 15),
        place(fail),
        place(b3_pc()),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept_loop(r.1, c),
        ({
            let t = take_xg(mem.subj, wf, false, c.m.x[2], w);
            &&& r.1.m.x[2] == t.1
            &&& r.1.m.x[15] == w - t.0
            &&& r.1.m.pc == if t.0 == w {
                h + 15
            } else {
                fail
            }
        }),
    decreases w,
{
    let x2 = c.m.x[2];
    let s = mem.subj;
    let a = seq![cbx(h, 15, false, h + 15)];
    let u = xg_insns(h + 1, fail, false);
    let b = seq![Insn::SubImm { d: 15, n: 15, imm: 1 }, b_to(h + 14, h)];
    lemma_xg_len(h + 1, fail, false);
    lemma_at_code_split(is, h, a + u, b);
    lemma_at_code_split(is, h, a, u);
    lemma_at(is, h, a, 0);
    lemma_s_cbx(is, c, mem, 15, false, h + 15);
    let c1 = exec_b(is, c, mem, 1)->0;
    reveal_with_fuel(take_xg, 2);
    if w == 0 {
        return (1, c1);
    }
    lemma_xg_byte(s, wf, x2);
    let (j, d) = lemma_xgp_run(is, c1, mem, h + 1, fail);
    lemma_then(is, c, c1, d, mem, 1, j);
    match xg_byte(s, x2) {
        None => ((1 + j) as nat, d),
        Some(e) => {
            lemma_at(is, h + 13, b, 0);
            lemma_s_subimm(is, d, mem, 15, 15, 1);
            let d1 = exec_b(is, d, mem, 1)->0;
            lemma_at(is, h + 13, b, 1);
            lemma_s_b(is, d1, mem, h);
            let d2 = exec_b(is, d1, mem, 1)->0;
            lemma_then(is, c, d, d1, mem, (1 + j) as nat, 1);
            lemma_then(is, c, d1, d2, mem, (1 + j + 1) as nat, 1);
            let (j3, f2) = lemma_xgr_run(is, d2, mem, h, fail, wf, (w - 1) as nat);
            lemma_then(is, c, d2, f2, mem, (j + 3) as nat, j3);
            ((j + 3 + j3) as nat, f2)
        },
    }
}

/// One loop of the run with the bail class (UTF mode, BT-X-rep-utf,
/// #2319) at its head `h`: [`xgr_loop`] with `btxg::xg_insns`'s bail
/// form (21 words), which takes the bail exit at a unit it reads at or
/// above 0x80.
pub(crate) open spec fn xgr_loop_u(h: int, fail: int) -> Seq<Insn> {
    seq![cbx(h, 15, false, h + 24)] + xg_insns(h + 1, fail, true) + seq![
        Insn::SubImm { d: 15, n: 15, imm: 1 },
        b_to(h + 23, h),
    ]
}

/// The bail form of `\X` at `q` where no cluster starts (at or past the
/// end): to `back`, the position kept.
proof fn lemma_xgp_run_u(is: Seq<Insn>, c: Bm, mem: BMem, q: int, back: int) -> (r: (nat, Bm))
    requires
        xg_pre(is, c, mem, q, back, true),
        xg_byte(mem.subj, c.m.x[2]) is None,
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept29(r.1, c),
        r.1.m.pc == back,
        r.1.m.x[2] == c.m.x[2],
{
    let t = xg_insns(q, back, true);
    reveal(xg_insns);
    lemma_at(is, q, t, 0);
    lemma_at(is, q, t, 1);
    lemma_s_cmp21(is, c, mem);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_bc(is, c1, mem, Cond::Hs, back);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    (2, c2)
}

/// [`lemma_xgr_run`] with the bail class: where a unit a try reads is at
/// or above 0x80 (not [`xrun_reads`]), the loop takes the bail exit;
/// else it runs as outside UTF mode, to the loop's end (`h + 24`) when it
/// took `w` clusters, else to `fail`.
pub(crate) proof fn lemma_xgr_run_u(is: Seq<Insn>, c: Bm, mem: BMem, h: int, fail: int, wf: int, w: nat) -> (r: (nat, Bm))
    requires
        at_code(is, h, xgr_loop_u(h, fail)),
        c.m.pc == h,
        c.m.x[15] == w,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] <= c.m.x[1],
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= h,
        place(h + 24),
        place(fail),
        place(b3_pc()),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept_loop(r.1, c),
        !xrun_reads(mem.subj, c.m.x[2], w) ==> r.1.m.pc == b3_pc(),
        xrun_reads(mem.subj, c.m.x[2], w) ==> ({
            let t = take_xg(mem.subj, wf, false, c.m.x[2], w);
            &&& r.1.m.x[2] == t.1
            &&& r.1.m.x[15] == w - t.0
            &&& r.1.m.pc == if t.0 == w {
                h + 24
            } else {
                fail
            }
        }),
    decreases w,
{
    let x2 = c.m.x[2];
    let s = mem.subj;
    let a = seq![cbx(h, 15, false, h + 24)];
    let u = xg_insns(h + 1, fail, true);
    let b = seq![Insn::SubImm { d: 15, n: 15, imm: 1 }, b_to(h + 23, h)];
    lemma_xg_len(h + 1, fail, true);
    lemma_at_code_split(is, h, a + u, b);
    lemma_at_code_split(is, h, a, u);
    lemma_at(is, h, a, 0);
    lemma_s_cbx(is, c, mem, 15, false, h + 24);
    let c1 = exec_b(is, c, mem, 1)->0;
    reveal_with_fuel(take_xg, 2);
    if w == 0 {
        return (1, c1);
    }
    lemma_xg_byte(s, wf, x2);
    if xg_byte(s, x2) is None {
        let (j, d) = lemma_xgp_run_u(is, c1, mem, h + 1, fail);
        lemma_then(is, c, c1, d, mem, 1, j);
        return ((1 + j) as nat, d);
    }
    let (j, d) = lemma_xg_run(is, c1, mem, h + 1, fail, true);
    lemma_then(is, c, c1, d, mem, 1, j);
    if super::btxg::xg_bails(s, x2, true) {
        assert(!xg_reads(s, x2));
        return ((1 + j) as nat, d);
    }
    let e = xg_byte(s, x2)->0;
    lemma_at(is, h + 22, b, 0);
    lemma_s_subimm(is, d, mem, 15, 15, 1);
    let d1 = exec_b(is, d, mem, 1)->0;
    lemma_at(is, h + 22, b, 1);
    lemma_s_b(is, d1, mem, h);
    let d2 = exec_b(is, d1, mem, 1)->0;
    lemma_then(is, c, d, d1, mem, (1 + j) as nat, 1);
    lemma_then(is, c, d1, d2, mem, (1 + j + 1) as nat, 1);
    let (j3, f2) = lemma_xgr_run_u(is, d2, mem, h, fail, wf, (w - 1) as nat);
    lemma_then(is, c, d2, f2, mem, (j + 3) as nat, j3);
    ((j + 3 + j3) as nat, f2)
}

/// Where the bail form's second loop's head is.
pub(crate) open spec fn xgru_h2(q: int) -> int {
    q + 28
}

/// Where the bail form's run ends.
pub(crate) open spec fn xgru_done(q: int) -> int {
    q + 52
}

/// The forward template of the greedy or possessive `RepeatOne` over `\X`
/// at `k` (at `q`) with the bail class (UTF mode, BT-X-rep-utf, #2319):
/// [`xgrep_insns`]'s shape with [`xgr_loop_u`] for its loops.
#[verifier::opaque]
pub(crate) open spec fn xgrep_insns_u(q: int, l: BtLay, k: int, mode: RepeatMode) -> Seq<Insn> {
    let d = l.dw[k] as u32;
    seq![Insn::LdrBlk { t: 15, k: d }] + xgr_loop_u(q + 1, l.back) + nlr_mid(d) + xgr_loop_u(xgru_h2(q), xgru_done(q))
        + nlr_tail(xgru_done(q), l, l.site[k], l.heads[k + 2], mode == RepeatMode::Greedy)
}

/// [`xgrep_insns_u`]'s length and its loops'.
pub(crate) proof fn lemma_xgrep_len_u(q: int, l: BtLay, k: int, mode: RepeatMode)
    requires
        0 <= nv(l),
    ensures
        xgr_loop_u(q + 1, l.back).len() == 24,
        xgr_loop_u(xgru_h2(q), xgru_done(q)).len() == 24,
        xgrep_insns_u(q, l, k, mode).len() == 52 + nlr_tail_len(l, mode == RepeatMode::Greedy),
{
    reveal(xgrep_insns_u);
    lemma_xg_len(q + 2, l.back, true);
    lemma_xg_len(xgru_h2(q) + 1, xgru_done(q), true);
    super::btrun::lemma_snap_len(0, nv(l));
}

/// [`xgrep_insns_u`]'s parts and its length.
pub(crate) proof fn lemma_xgrep_parts_u(is: Seq<Insn>, q: int, l: BtLay, k: int, mode: RepeatMode)
    requires
        at_code(is, q, xgrep_insns_u(q, l, k, mode)),
        1 <= nv(l),
    ensures
        ({
            let d = l.dw[k] as u32;
            let h2 = xgru_h2(q);
            let done = xgru_done(q);
            let nh = l.heads[k + 2];
            &&& is[q] == (Insn::LdrBlk { t: 15, k: d })
            &&& at_code(is, q + 1, xgr_loop_u(q + 1, l.back))
            &&& at_code(is, q + 25, nlr_mid(d))
            &&& at_code(is, h2, xgr_loop_u(h2, done))
            &&& mode == RepeatMode::Greedy ==> ({
                let nx = done + 2 + push_len(l);
                &&& at_code(is, done, seq![Insn::CmpReg { n: 2, m: 14 }, bc(done + 1, Cond::Ls, nx)])
                &&& at_code(is, done + 2, push_insns(done + 2, l.site[k], l))
                &&& at_code(is, nx, seq![b_to(nx, nh)])
            })
            &&& mode != RepeatMode::Greedy ==> at_code(is, done, seq![b_to(done, nh)])
            &&& q + 52 + nlr_tail_len(l, mode == RepeatMode::Greedy) <= is.len()
        }),
{
    reveal(xgrep_insns_u);
    let d = l.dw[k] as u32;
    let h2 = xgru_h2(q);
    let done = xgru_done(q);
    let greedy = mode == RepeatMode::Greedy;
    let a = seq![Insn::LdrBlk { t: 15, k: d }];
    let l1 = xgr_loop_u(q + 1, l.back);
    let m = nlr_mid(d);
    let l2 = xgr_loop_u(h2, done);
    let tl = nlr_tail(done, l, l.site[k], l.heads[k + 2], greedy);
    lemma_xg_len(q + 2, l.back, true);
    lemma_xg_len(h2 + 1, done, true);
    super::btrun::lemma_snap_len(0, nv(l));
    assert(tl.len() == nlr_tail_len(l, greedy));
    lemma_at_code_split(is, q, a + l1 + m + l2, tl);
    lemma_at_code_split(is, q, a + l1 + m, l2);
    lemma_at_code_split(is, q, a + l1, m);
    lemma_at_code_split(is, q, a, l1);
    lemma_at(is, q, a, 0);
    if greedy {
        let nx = done + 2 + push_len(l);
        let t1 = seq![Insn::CmpReg { n: 2, m: 14 }, bc(done + 1, Cond::Ls, nx)];
        let pp = push_insns(done + 2, l.site[k], l);
        assert(tl == t1 + pp + seq![b_to(nx, l.heads[k + 2])]);
        lemma_at_code_split(is, done, t1 + pp, seq![b_to(nx, l.heads[k + 2])]);
        lemma_at_code_split(is, done, t1, pp);
    }
}

/// [`lemma_xgrep_run`] with the bail class ([`xgrep_insns_u`]): the bail
/// exit where a try of the minimum's loop reads a unit at or above 0x80,
/// or, past the minimum, a try of the second loop does; else as outside
/// UTF mode, to `back` short of the minimum and to the run's end
/// otherwise.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_xgrep_run_u(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    l: BtLay,
    k: int,
    q: int,
    mode: RepeatMode,
    wf: int,
    min: u32,
    w2: int,
) -> (r: (nat, Bm))
    requires
        at_code(is, q, xgrep_insns_u(q, l, k, mode)),
        1 <= nv(l),
        is.len() < 0x4_0000,
        0 <= q,
        place(l.back),
        place(b3_pc()),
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
            let a = take_xg(mem.subj, wf, false, c.m.x[2], min as nat);
            &&& !xrun_reads(mem.subj, c.m.x[2], min as nat) ==> r.1.m.pc == b3_pc()
            &&& xrun_reads(mem.subj, c.m.x[2], min as nat) && a.0 < min ==> r.1.m.pc == l.back
            &&& xrun_reads(mem.subj, c.m.x[2], min as nat) && a.0 == min ==> ({
                &&& !xrun_reads(mem.subj, a.1, w2 as nat) ==> r.1.m.pc == b3_pc()
                &&& xrun_reads(mem.subj, a.1, w2 as nat) ==> r.1.m.pc == xgru_done(q) && r.1.m.x[14] == a.1
                    && r.1.m.x[2] == take_xg(mem.subj, wf, false, a.1, w2 as nat).1
            })
        }),
{
    let d = l.dw[k] as u32;
    let h2 = xgru_h2(q);
    let done = xgru_done(q);
    let s = mem.subj;
    let pos = c.m.x[2];
    lemma_xgrep_parts_u(is, q, l, k, mode);
    assert(d as int == l.dw[k]);
    lemma_s_ldr(is, c, mem, 15, d);
    let c1 = exec_b(is, c, mem, 1)->0;
    let (j1, c2) = lemma_xgr_run_u(is, c1, mem, q + 1, l.back, wf, min as nat);
    lemma_then(is, c, c1, c2, mem, 1, j1);
    let a = take_xg(s, wf, false, pos, min as nat);
    lemma_take_xg_bounds(s, wf, false, pos, min as nat);
    if !xrun_reads(s, pos, min as nat) || a.0 < min {
        assert(kept_rep(c2, c));
        return ((1 + j1) as nat, c2);
    }
    let m = nlr_mid(d);
    lemma_at(is, q + 25, m, 0);
    lemma_s_mov(is, c2, mem, 17, 2);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_at(is, q + 25, m, 1);
    lemma_s_addreg(is, c3, mem, 14, 17, 15);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_at(is, q + 25, m, 2);
    assert((d + 1) as u32 as int == l.dw[k] + 1);
    lemma_s_ldr(is, c4, mem, 15, (d + 1) as u32);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, (1 + j1) as nat, 1);
    lemma_then(is, c, c3, c4, mem, (2 + j1) as nat, 1);
    lemma_then(is, c, c4, c5, mem, (3 + j1) as nat, 1);
    assert(c5.m.x[14] == a.1);
    let (j2, c6) = lemma_xgr_run_u(is, c5, mem, h2, done, wf, w2 as nat);
    lemma_then(is, c, c5, c6, mem, (4 + j1) as nat, j2);
    assert(kept_rep(c6, c));
    ((4 + j1 + j2) as nat, c6)
}

/// Two runs that want more clusters than the window from `x` holds are
/// the same run.
proof fn lemma_take_xg_long(s: Seq<u8>, wf: int, x: int, a: nat, b: nat)
    requires
        0 <= x <= s.len(),
        s.len() - x < a,
        s.len() - x < b,
    ensures
        take_xg(s, wf, false, x, a) == take_xg(s, wf, false, x, b),
{
    lemma_take_xg_len(s, wf, false, x, a);
    lemma_take_xg_len(s, wf, false, x, b);
    lemma_take_xg_bounds(s, wf, false, x, a);
    lemma_take_xg_bounds(s, wf, false, x, b);
    if a <= b {
        lemma_take_xg_prefix(s, wf, false, x, a, b);
    } else {
        lemma_take_xg_prefix(s, wf, false, x, b, a);
    }
}

/// `xrep_start`'s run in the body's two parts: the minimum's run `a`
/// falls short exactly when the whole run does, and else the run of the
/// counts past the minimum (block word `d + 1`) from where `a` ends ends
/// where the whole run does (`btnlrep::lemma_nlrep_take`'s statement).
pub(crate) proof fn lemma_xgrep_take(s: Seq<u8>, wf: int, pos: int, min: u32, max: u32, mode: RepeatMode)
    requires
        min <= max,
        mode != RepeatMode::Lazy,
        0 <= pos <= s.len(),
        s.len() < usize::MAX,
        s.len() < 0x8000_0000_0000_0000,
    ensures
        ({
            let a = take_xg(s, wf, false, pos, min as nat);
            let run = take_xg(s, wf, false, pos, rep_want(min, max, mode));
            &&& a.0 <= min
            &&& (a.0 < min) == (run.0 < min)
            &&& a.0 == min ==> pos <= a.1 <= s.len()
            &&& pos <= run.1 <= s.len()
            &&& a.0 == min ==> take_xg(s, wf, false, a.1, rep_data(min, max, RepeatMode::Lazy) as nat).1 == run.1
        }),
{
    let want = rep_want(min, max, mode);
    let a = take_xg(s, wf, false, pos, min as nat);
    lemma_take_xg_bounds(s, wf, false, pos, min as nat);
    lemma_take_xg_len(s, wf, false, pos, min as nat);
    assert(min <= want);
    lemma_take_xg_prefix(s, wf, false, pos, min as nat, want);
    lemma_take_xg_bounds(s, wf, false, pos, want);
    lemma_take_xg_len(s, wf, false, pos, want);
    if a.0 == min {
        lemma_take_xg_split(s, wf, false, pos, min as nat, want);
        if max == u32::MAX {
            assert(a.1 - pos >= min);
            lemma_take_xg_long(s, wf, a.1, (want - min) as nat, rep_data(min, max, RepeatMode::Lazy) as nat);
        }
    }
}

/// `vm_run_cs`'s step (`run_t`'s `vm_run_csm`) at a `\X` repeat: by
/// `xrep_start` with the window's floor (S2, `spec_xrep_cs`).
pub(crate) proof fn lemma_vm_xgrep(p: Program<u8>, l: BtLay, v: AttemptView<u8>, mem: BMem, cfg: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= cfg.pc < p.insts@.len(),
        xg_rep(p, cfg.pc),
    ensures
        ({
            let (min, max, mode) = rep_args(p.insts@[cfg.pc]);
            run_t(p, l, v, mem, cfg, st, f) == rep_t(
                p,
                l,
                v,
                mem,
                cfg,
                xrep_start(p, v.s, v.floor, cfg.pc, cfg.pos, min, max, mode),
                st,
                (f - 1) as nat,
            )
        }),
{
    reveal_with_fuel(crate::vm::spec_csm::vm_run_csm, 1);
    reveal_with_fuel(crate::vm::spec_csm::vm_back_csm, 1);
    reveal_with_fuel(crate::vm::spec_csm::vm_rep_csm, 1);
}

} // verus!

verus! {

// ---- JS3': the body ----

/// The body's parts at their places (code only).
pub(crate) proof fn lemma_xgrep_parts(is: Seq<Insn>, q: int, l: BtLay, k: int, mode: RepeatMode)
    requires
        at_code(is, q, xgrep_insns(q, l, k, mode)),
        mode != RepeatMode::Lazy,
        !l.bail,
        1 <= nv(l),
    ensures
        ({
            let d = l.dw[k] as u32;
            let h2 = xgr_h2(q);
            let done = xgr_done(q);
            let nh = l.heads[k + 2];
            &&& is[q] == (Insn::LdrBlk { t: 15, k: d })
            &&& at_code(is, q + 1, xgr_loop(q + 1, l.back))
            &&& at_code(is, q + 16, nlr_mid(d))
            &&& at_code(is, h2, xgr_loop(h2, done))
            &&& mode == RepeatMode::Greedy ==> ({
                let nx = done + 2 + push_len(l);
                &&& at_code(is, done, seq![Insn::CmpReg { n: 2, m: 14 }, bc(done + 1, Cond::Ls, nx)])
                &&& at_code(is, done + 2, push_insns(done + 2, l.site[k], l))
                &&& at_code(is, nx, seq![b_to(nx, nh)])
            })
            &&& mode != RepeatMode::Greedy ==> at_code(is, done, seq![b_to(done, nh)])
            &&& q + xgrep_len(l, mode) <= is.len()
        }),
{
    let d = l.dw[k] as u32;
    let h2 = xgr_h2(q);
    let done = xgr_done(q);
    let greedy = mode == RepeatMode::Greedy;
    let a = seq![Insn::LdrBlk { t: 15, k: d }];
    let l1 = xgr_loop(q + 1, l.back);
    let m = nlr_mid(d);
    let l2 = xgr_loop(h2, done);
    let tl = nlr_tail(done, l, l.site[k], l.heads[k + 2], greedy);
    lemma_xgrep_len(q, l, k, mode);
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
/// its loop of clusters (`take_xg` of `min`), short of it to `back`; else
/// the floor where it ended into x14, the counts past it from `d + 1`,
/// and their loop from the floor, to the run's end `done` either way.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_xgrep_run(is: Seq<Insn>, c: Bm, mem: BMem, l: BtLay, k: int, q: int, mode: RepeatMode, wf: int, min: u32, w2: int) -> (r: (
    nat,
    Bm,
))
    requires
        at_code(is, q, xgrep_insns(q, l, k, mode)),
        1 <= nv(l),
        mode != RepeatMode::Lazy,
        !l.bail,
        is.len() < 0x4_0000,
        0 <= q,
        place(l.back),
        place(b3_pc()),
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
            let a = take_xg(mem.subj, wf, false, c.m.x[2], min as nat);
            &&& r.1.m.pc == if a.0 < min {
                l.back
            } else {
                xgr_done(q)
            }
            &&& a.0 == min ==> r.1.m.x[14] == a.1 && r.1.m.x[2] == take_xg(mem.subj, wf, false, a.1, w2 as nat).1
        }),
{
    let d = l.dw[k] as u32;
    let h2 = xgr_h2(q);
    let done = xgr_done(q);
    let s = mem.subj;
    let pos = c.m.x[2];
    lemma_xgrep_parts(is, q, l, k, mode);
    lemma_xgrep_len(q, l, k, mode);
    assert(d as int == l.dw[k]);
    lemma_s_ldr(is, c, mem, 15, d);
    let c1 = exec_b(is, c, mem, 1)->0;
    let (j1, c2) = lemma_xgr_run(is, c1, mem, q + 1, l.back, wf, min as nat);
    lemma_then(is, c, c1, c2, mem, 1, j1);
    let a = take_xg(s, wf, false, pos, min as nat);
    lemma_take_xg_bounds(s, wf, false, pos, min as nat);
    if a.0 < min {
        assert(kept_rep(c2, c));
        return ((1 + j1) as nat, c2);
    }
    let m = nlr_mid(d);
    lemma_at(is, q + 16, m, 0);
    lemma_s_mov(is, c2, mem, 17, 2);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_at(is, q + 16, m, 1);
    lemma_s_addreg(is, c3, mem, 14, 17, 15);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_at(is, q + 16, m, 2);
    assert((d + 1) as u32 as int == l.dw[k] + 1);
    lemma_s_ldr(is, c4, mem, 15, (d + 1) as u32);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, (1 + j1) as nat, 1);
    lemma_then(is, c, c3, c4, mem, (2 + j1) as nat, 1);
    lemma_then(is, c, c4, c5, mem, (3 + j1) as nat, 1);
    assert(c5.m.x[14] == a.1);
    let (j2, c6) = lemma_xgr_run(is, c5, mem, h2, done, wf, w2 as nat);
    lemma_then(is, c, c5, c6, mem, (4 + j1) as nat, j2);
    assert(kept_rep(c6, c));
    ((4 + j1 + j2) as nat, c6)
}

/// The body of a greedy or possessive `RepeatOne` over `\X` outside UTF
/// mode (past its head's charge) steps as `vm_run_cs` does (JS3'):
/// `xrep_start`'s run, short of the minimum to the backtrack routine;
/// else on after the item at the run's end, a greedy repeat with
/// `rep_choice`'s frame (the end, the floor) when the end is past the
/// floor. `btnlrep::lemma_nlrep_go`'s proof.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_xgrep_go(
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
        xgrep_code(is, p, l, cfg.pc),
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
{
    hide(super::btnative::stack_enc);
    if l.bail {
        // With the bail class (UTF mode, BT-X-rep-utf, #2319).
        let k = cfg.pc;
        let mode = rep_args(p.insts@[k]).2;
        lemma_xgrep_len(l.heads[k] + chg_len(l.chg[k]), l, k, mode);
        if mode == RepeatMode::Lazy {
            return lemma_xgrl_go_u(is, mem, p, l, v, c, cfg, st, f);
        }
        return lemma_xgrep_go_u(is, mem, p, l, v, c, cfg, st, f);
    }
    if rep_args(p.insts@[cfg.pc]).2 == RepeatMode::Lazy {
        // The lazy form (part 2).
        return lemma_xgrl_go(is, mem, p, l, v, c, cfg, st, f);
    }
    let k = cfg.pc;
    let q = c.m.pc;
    let pos = cfg.pos;
    let s = v.s;
    let wf = v.floor;
    let (min, max, mode) = rep_args(p.insts@[k]);
    lemma_charges(p, l, k);
    let dw = l.dw[k];
    let w2 = rep_data(min, max, RepeatMode::Lazy);
    assert(c.blk[d0(l) + (dw - d0(l))] == l.data[dw - d0(l)]);
    assert(c.blk[d0(l) + (dw + 1 - d0(l))] == l.data[dw + 1 - d0(l)]);
    let (j0, c1) = lemma_xgrep_run(is, c, mem, l, k, q, mode, wf, min, w2);
    lemma_xgrep_parts(is, q, l, k, mode);
    let f1 = (f - 1) as nat;
    let t = run_t(p, l, v, mem, cfg, st, f);
    assert(xg_rep(p, k));
    lemma_vm_xgrep(p, l, v, mem, cfg, st, f);
    lemma_xgrep_take(s, wf, pos, min, max, mode);
    let r = xrep_start(p, s, wf, k, pos, min, max, mode);
    lemma_vm_rep_cs(p, l, v, mem, cfg, r, st, f1);
    assert(rel_core(c1, mem, p, l, v, st));
    let a = take_xg(s, wf, false, pos, min as nat);
    if a.0 < min {
        assert(r == RepNext::Fail);
        return Way { j: j0, e: c1, nx: Nx::Back(st, f1) };
    }
    let run = take_xg(s, wf, false, pos, rep_want(min, max, mode));
    let floor = a.1;
    let ch = rep_choice(k, run.1, floor, min, max, mode);
    assert(r == RepNext::Go(run.1, ch));
    let cfg2 = moved(cfg, k + 2, run.1);
    lemma_moved_vars(c.blk, l, cfg, k + 2, run.1);
    let done = xgr_done(q);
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

/// What the dispatch will give of the greedy or possessive `RepeatOne`
/// over `\X` at `k` with the bail class (UTF mode, BT-X-rep-utf, #2319):
/// [`xgrep_code`]'s body facts with [`xgrep_insns_u`] and `l.bail`.
pub(crate) open spec fn xgrep_code_u(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int) -> bool {
    let (min, max, mode) = rep_args(p.insts@[k]);
    let q = l.heads[k] + chg_len(l.chg[k]);
    &&& 0 <= k
    &&& k + 2 < p.insts@.len()
    &&& p.insts@[k] is RepeatOne
    &&& p.insts@[k + 1] is ExtGrapheme
    &&& !p.utf
    &&& mode != RepeatMode::Lazy
    &&& min <= max
    &&& l.bail
    &&& l.chg[k + 2] > 0
    &&& data_at(l, l.dw[k], min as int)
    &&& data_at(l, l.dw[k] + 1, rep_data(min, max, RepeatMode::Lazy))
    &&& at_code(is, q, xgrep_insns_u(q, l, k, mode))
    &&& (mode == RepeatMode::Possessive) == (l.site[k] == -1)
    &&& mode == RepeatMode::Greedy ==> 0 <= l.site[k] < nsites(l) && l.sitek[l.site[k]] == k
}

/// [`lemma_xgrep_go`] with the bail class: the bail exit (`Nx::B3`) where
/// a cluster read reads a unit at or above 0x80; else as outside UTF
/// mode, and the reads of where it lands give the repeat's
/// (`btutf::lemma_reads_xrep`, [`lemma_xgrep_reads`]).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_xgrep_go_u(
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
        xgrep_code_u(is, p, l, cfg.pc),
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
{
    hide(super::btnative::stack_enc);
    let k = cfg.pc;
    let q = c.m.pc;
    let pos = cfg.pos;
    let s = v.s;
    let wf = v.floor;
    let (min, max, mode) = rep_args(p.insts@[k]);
    assert(p.insts@[k] == (Inst::RepeatOne { min, max, mode }));
    lemma_charges(p, l, k);
    let dw = l.dw[k];
    let w2 = rep_data(min, max, RepeatMode::Lazy);
    assert(c.blk[d0(l) + (dw - d0(l))] == l.data[dw - d0(l)]);
    assert(c.blk[d0(l) + (dw + 1 - d0(l))] == l.data[dw + 1 - d0(l)]);
    let (j0, c1) = lemma_xgrep_run_u(is, c, mem, l, k, q, mode, wf, min, w2);
    lemma_xgrep_parts_u(is, q, l, k, mode);
    let f1 = (f - 1) as nat;
    let t = run_t(p, l, v, mem, cfg, st, f);
    assert(xg_rep(p, k));
    lemma_vm_xgrep(p, l, v, mem, cfg, st, f);
    lemma_xgrep_take(s, wf, pos, min, max, mode);
    super::btutf::lemma_reads_xrep(p, v, cfg, st, f, min, max, mode);
    let r = xrep_start(p, s, wf, k, pos, min, max, mode);
    lemma_vm_rep_cs(p, l, v, mem, cfg, r, st, f1);
    super::btutf::lemma_reads_rep_c(p, v, cfg, r, st, f1);
    let a = take_xg(s, wf, false, pos, min as nat);
    if !xrun_reads(s, pos, min as nat) || (a.0 == min && !xrun_reads(s, a.1, w2 as nat)) {
        return Way { j: j0, e: c1, nx: Nx::B3 };
    }
    lemma_xgrep_reads(s, wf, pos, min, max, mode);
    assert(rel_core(c1, mem, p, l, v, st));
    if a.0 < min {
        assert(r == RepNext::Fail);
        return Way { j: j0, e: c1, nx: Nx::Back(st, f1) };
    }
    let run = take_xg(s, wf, false, pos, rep_want(min, max, mode));
    let floor = a.1;
    let ch = rep_choice(k, run.1, floor, min, max, mode);
    assert(r == RepNext::Go(run.1, ch));
    let cfg2 = moved(cfg, k + 2, run.1);
    lemma_moved_vars(c.blk, l, cfg, k + 2, run.1);
    let done = xgru_done(q);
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

} // verus!

verus! {

// ---- The resume ----

/// The resume's give-back at `q` ([`xgrep_res_insns`] past its charge),
/// to `cont` with no frame: bail at or below the repeat's floor (x14) or
/// the window's (block word `B_FLOOR`); one unit back; on at the floor;
/// a CR before an LF given back goes too where it is in the window; then
/// to `cont` at the floor, else on to the push at `q + 21`.
/// `btnlrep::nlr_give` with the window floor's two tests.
pub(crate) open spec fn xgr_give(q: int, cont: int) -> Seq<Insn> {
    let pp = q + 19;
    seq![
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 1, Cond::Ls, bail_pc()),
        Insn::LdrBlk { t: 11, k: B_FLOOR },
        Insn::CmpReg { n: 2, m: 11 },
        bc(q + 4, Cond::Ls, bail_pc()),
        Insn::SubX2 { t: 2 },
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 7, Cond::Ls, cont),
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::CmpImm { n: 9, imm: 0x0a },
        bc(q + 10, Cond::Ne, pp),
        Insn::LdrBlk { t: 11, k: B_FLOOR },
        Insn::CmpReg { n: 2, m: 11 },
        bc(q + 13, Cond::Ls, pp),
        Insn::SubX2 { t: 2 },
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::CmpImm { n: 9, imm: 0x0d },
        bc(q + 17, Cond::Eq, pp),
        Insn::AddX2,
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 20, Cond::Ls, cont),
    ]
}

/// The resume's words.
pub(crate) open spec fn xgrg_res_len(l: BtLay) -> int {
    24 + push_len(l)
}

/// The resume template of the greedy `RepeatOne` over `\X` at `k`, at
/// `q0` (its site's resume), outside UTF mode: the step's charge, the
/// give-back ([`xgr_give`]), the frame again, and on to the head after
/// the item. (Opaque through [`xgrep_res_insns`].)
pub(crate) open spec fn xgrg_res_insns(q0: int, l: BtLay, k: int) -> Seq<Insn> {
    let q = q0 + 2;
    let cont = q + 21 + push_len(l);
    chg_insns(q0, 1) + xgr_give(q, cont) + push_insns(q + 21, l.site[k], l) + seq![b_to(cont, l.heads[k + 2])]
}

/// The resume template of the `RepeatOne` over `\X` at `k` of `p`, at
/// `q0`: a lazy one's ([`xgrl_res_insns`], bounded or not), else a greedy
/// one's ([`xgrg_res_insns`]): [`xgrep_res_of`] its instruction, so that
/// it reads only the instructions of `p` (the same outside UTF mode).
pub(crate) open spec fn xgrep_res_insns(p: Program<u8>, q0: int, l: BtLay, k: int) -> Seq<Insn> {
    xgrep_res_of(p.insts@[k], q0, l, k)
}

/// [`xgrep_res_insns`] of the repeat `inst` at `k`.
#[verifier::opaque]
pub(crate) open spec fn xgrep_res_of(inst: Inst, q0: int, l: BtLay, k: int) -> Seq<Insn> {
    let (min, max, mode) = rep_args(inst);
    if mode == RepeatMode::Lazy {
        if l.bail {
            xgrl_res_insns_u(q0, l, k, max != u32::MAX)
        } else {
            xgrl_res_insns(q0, l, k, max != u32::MAX)
        }
    } else if l.bail {
        xgrg_res_insns_u(q0, l, k)
    } else {
        xgrg_res_insns(q0, l, k)
    }
}

/// The resume's words, by its mode and the bail class.
pub(crate) open spec fn xgrep_res_len(p: Program<u8>, l: BtLay, k: int) -> int {
    let (min, max, mode) = rep_args(p.insts@[k]);
    if mode == RepeatMode::Lazy {
        if l.bail {
            xgrl_res_len_u(l, max != u32::MAX)
        } else {
            xgrl_res_len(l, max != u32::MAX)
        }
    } else if l.bail {
        xgrg_res_len_u(l)
    } else {
        xgrg_res_len(l)
    }
}

/// [`xgrep_res_insns`]'s length, and its form by its mode.
pub(crate) proof fn lemma_xgrep_res_len(p: Program<u8>, q0: int, l: BtLay, k: int)
    requires
        0 <= nv(l),
    ensures
        xgrep_res_insns(p, q0, l, k).len() == xgrep_res_len(p, l, k),
        !l.bail && rep_args(p.insts@[k]).2 == RepeatMode::Lazy ==> xgrep_res_insns(p, q0, l, k) == xgrl_res_insns(
            q0,
            l,
            k,
            rep_args(p.insts@[k]).1 != u32::MAX,
        ),
        !l.bail && rep_args(p.insts@[k]).2 != RepeatMode::Lazy ==> xgrep_res_insns(p, q0, l, k) == xgrg_res_insns(
            q0,
            l,
            k,
        ),
        l.bail && rep_args(p.insts@[k]).2 == RepeatMode::Lazy ==> xgrep_res_insns(p, q0, l, k) == xgrl_res_insns_u(
            q0,
            l,
            k,
            rep_args(p.insts@[k]).1 != u32::MAX,
        ),
        l.bail && rep_args(p.insts@[k]).2 != RepeatMode::Lazy ==> xgrep_res_insns(p, q0, l, k) == xgrg_res_insns_u(
            q0,
            l,
            k,
        ),
{
    reveal(xgrep_res_of);
    lemma_xgrg_res_len(q0, l, k);
    lemma_xgrl_res_len(q0, l, k, rep_args(p.insts@[k]).1 != u32::MAX);
    lemma_xgrg_res_len_u(q0, l, k);
    lemma_xgrl_res_len_u(q0, l, k, rep_args(p.insts@[k]).1 != u32::MAX);
}

/// [`xgrg_res_insns`]'s parts and length.
pub(crate) proof fn lemma_xgrg_res_len(q0: int, l: BtLay, k: int)
    requires
        0 <= nv(l),
    ensures
        xgrg_res_insns(q0, l, k) == chg_insns(q0, 1) + xgr_give(q0 + 2, q0 + 23 + push_len(l)) + push_insns(
            q0 + 23,
            l.site[k],
            l,
        ) + seq![b_to(q0 + 23 + push_len(l), l.heads[k + 2])],
        xgrg_res_insns(q0, l, k).len() == xgrg_res_len(l),
        push_insns(q0 + 23, l.site[k], l).len() == push_len(l),
{
    super::btrun::lemma_snap_len(0, nv(l));
}

/// Every register but the position, x9 and x11 kept, and the block and
/// frames.
pub(crate) open spec fn kept_g(d: Bm, c: Bm) -> bool {
    &&& regs_ok(d.m)
    &&& forall|r: int| 0 <= r < 32 && r != 2 && r != 9 && r != 11 ==> #[trigger] d.m.x[r] == c.m.x[r]
    &&& d.blk == c.blk
    &&& d.fr == c.fr
}

/// Where the give-back from `pos` to the repeat's floor `aux`, in a
/// window with floor `wf`, ends outside UTF mode: one unit back, and the
/// CR of a CR LF too above `aux` and `wf` ([`lemma_xback_byte`]).
pub(crate) open spec fn xg_give(s: Seq<u8>, wf: int, aux: int, pos: int) -> int {
    if lf_after_cr(s, aux, pos - 1) && wf < pos - 1 {
        pos - 2
    } else {
        pos - 1
    }
}

/// The give-back at `q` ([`xgr_give`]) from the run's end `pos` in x2
/// and the floor in x14: the bail exit at or below the floor or the
/// window's floor; else [`xg_give`]'s position, to `cont` at or below the
/// floor, else on to the push at `q + 21`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_xgr_give_run(is: Seq<Insn>, c: Bm, mem: BMem, q: int, cont: int) -> (r: (nat, Bm))
    requires
        at_code(is, q, xgr_give(q, cont)),
        c.m.pc == q,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] <= c.m.x[1],
        0 <= B_FLOOR < c.blk.len(),
        0 <= c.blk[B_FLOOR as int] < m64(),
        place(q + 21),
        place(cont),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept_g(r.1, c),
        c.m.x[2] <= c.m.x[14] || c.m.x[2] <= c.blk[B_FLOOR as int] ==> r.1.m.pc == bail_pc(),
        c.m.x[2] > c.m.x[14] && c.m.x[2] > c.blk[B_FLOOR as int] ==> ({
            let g = xg_give(mem.subj, c.blk[B_FLOOR as int], c.m.x[14], c.m.x[2]);
            &&& r.1.m.x[2] == g
            &&& r.1.m.pc == if g <= c.m.x[14] {
                cont
            } else {
                q + 21
            }
        }),
{
    let gv = xgr_give(q, cont);
    let pos = c.m.x[2];
    let aux = c.m.x[14];
    let wf = c.blk[B_FLOOR as int];
    let s = mem.subj;
    let pp = q + 19;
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
    lemma_at(is, q, gv, 2);
    lemma_s_ldr(is, c2, mem, 11, B_FLOOR);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_at(is, q, gv, 3);
    lemma_s_cmpreg(is, c3, mem, 2, 11);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_at(is, q, gv, 4);
    lemma_s_bc(is, c4, mem, Cond::Ls, bail_pc());
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    lemma_then(is, c, c3, c4, mem, 3, 1);
    lemma_then(is, c, c4, c5, mem, 4, 1);
    if pos <= wf {
        return (5, c5);
    }
    let b = pos - 1;
    lemma_at(is, q, gv, 5);
    lemma_s_subx2(is, c5, mem);
    let c6 = exec_b(is, c5, mem, 1)->0;
    lemma_at(is, q, gv, 6);
    lemma_s_cmpreg(is, c6, mem, 2, 14);
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_at(is, q, gv, 7);
    lemma_s_bc(is, c7, mem, Cond::Ls, cont);
    let c8 = exec_b(is, c7, mem, 1)->0;
    lemma_then(is, c, c5, c6, mem, 5, 1);
    lemma_then(is, c, c6, c7, mem, 6, 1);
    lemma_then(is, c, c7, c8, mem, 7, 1);
    if b <= aux {
        return (8, c8);
    }
    lemma_at(is, q, gv, 8);
    lemma_s_unit(is, c8, mem);
    let c9 = exec_b(is, c8, mem, 1)->0;
    lemma_then(is, c, c8, c9, mem, 8, 1);
    lemma_at(is, q, gv, 9);
    lemma_at(is, q, gv, 10);
    let c11 = lemma_cmpb(is, c9, mem, 0x0a, Cond::Ne, pp);
    lemma_then(is, c, c9, c11, mem, 9, 2);
    // The push's test: `b`, or the CR before it, against the floor.
    lemma_at(is, q, gv, 19);
    lemma_at(is, q, gv, 20);
    let (j, c12): (nat, Bm) = if s[b] != 0x0a {
        assert(!lf_after_cr(s, aux, b));
        (11nat, c11)
    } else {
        lemma_at(is, q, gv, 11);
        lemma_s_ldr(is, c11, mem, 11, B_FLOOR);
        let d1 = exec_b(is, c11, mem, 1)->0;
        lemma_at(is, q, gv, 12);
        lemma_s_cmpreg(is, d1, mem, 2, 11);
        let d2 = exec_b(is, d1, mem, 1)->0;
        lemma_at(is, q, gv, 13);
        lemma_s_bc(is, d2, mem, Cond::Ls, pp);
        let d3 = exec_b(is, d2, mem, 1)->0;
        lemma_then(is, c, c11, d1, mem, 11, 1);
        lemma_then(is, c, d1, d2, mem, 12, 1);
        lemma_then(is, c, d2, d3, mem, 13, 1);
        if b <= wf {
            (14nat, d3)
        } else {
            lemma_at(is, q, gv, 14);
            lemma_s_subx2(is, d3, mem);
            let d4 = exec_b(is, d3, mem, 1)->0;
            lemma_at(is, q, gv, 15);
            lemma_s_unit(is, d4, mem);
            let d5 = exec_b(is, d4, mem, 1)->0;
            lemma_then(is, c, d3, d4, mem, 14, 1);
            lemma_then(is, c, d4, d5, mem, 15, 1);
            lemma_at(is, q, gv, 16);
            lemma_at(is, q, gv, 17);
            let d7 = lemma_cmpb(is, d5, mem, 0x0d, Cond::Eq, pp);
            lemma_then(is, c, d5, d7, mem, 16, 2);
            if s[b - 1] == 0x0d {
                assert(lf_after_cr(s, aux, b));
                (18nat, d7)
            } else {
                assert(!lf_after_cr(s, aux, b));
                lemma_at(is, q, gv, 18);
                lemma_s_add2(is, d7, mem);
                let d8 = exec_b(is, d7, mem, 1)->0;
                lemma_then(is, c, d7, d8, mem, 18, 1);
                (19nat, d8)
            }
        }
    };
    assert(c12.m.pc == pp);
    assert(c12.m.x[2] == xg_give(s, wf, aux, pos));
    lemma_s_cmpreg(is, c12, mem, 2, 14);
    let c13 = exec_b(is, c12, mem, 1)->0;
    lemma_s_bc(is, c13, mem, Cond::Ls, cont);
    let c14 = exec_b(is, c13, mem, 1)->0;
    lemma_then(is, c, c12, c13, mem, j, 1);
    lemma_then(is, c, c13, c14, mem, j + 1, 1);
    ((j + 2) as nat, c14)
}

/// The give-back with the bail class (UTF mode, BT-X-rep-utf, #2319) at
/// `q`, to `cont` with no frame: [`xgr_give`]'s tests, with the bail exit
/// where the unit before the position, or the one before that above the
/// window's floor and the repeat's, is at or above 0x80 (where
/// [`xgb_reads`] fails). 29 words; on to the push at `q + 29`.
pub(crate) open spec fn xgr_give_u(q: int, cont: int) -> Seq<Insn> {
    let pp = q + 27;
    seq![
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 1, Cond::Ls, bail_pc()),
        Insn::LdrBlk { t: 11, k: B_FLOOR },
        Insn::CmpReg { n: 2, m: 11 },
        bc(q + 4, Cond::Ls, bail_pc()),
        Insn::SubX2 { t: 2 },
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::CmpImm { n: 9, imm: 0x80 },
        bc(q + 8, Cond::Hs, b3_pc()),
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 10, Cond::Ls, cont),
        Insn::CmpReg { n: 2, m: 11 },
        bc(q + 12, Cond::Ls, pp),
        Insn::CmpImm { n: 9, imm: 0x0a },
        bc(q + 14, Cond::Ne, q + 22),
        Insn::SubX2 { t: 2 },
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::CmpImm { n: 9, imm: 0x80 },
        bc(q + 18, Cond::Hs, b3_pc()),
        Insn::CmpImm { n: 9, imm: 0x0d },
        bc(q + 20, Cond::Eq, pp),
        b_to(q + 21, q + 26),
        Insn::SubX2 { t: 2 },
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::CmpImm { n: 9, imm: 0x80 },
        bc(q + 25, Cond::Hs, b3_pc()),
        Insn::AddX2,
        Insn::CmpReg { n: 2, m: 14 },
        bc(q + 28, Cond::Ls, cont),
    ]
}

/// `cmp w9, #0x80; b.hs to` at `c`'s position, x9 a byte: to `to` where
/// it is at or above 0x80, else on, the registers kept.
proof fn lemma_hs80(is: Seq<Insn>, c: Bm, mem: BMem, to: int) -> (d: Bm)
    requires
        0 <= c.m.pc,
        c.m.pc + 1 < is.len(),
        is[c.m.pc] == (Insn::CmpImm { n: 9, imm: 0x80 }),
        is[c.m.pc + 1] == bc(c.m.pc + 1, Cond::Hs, to),
        regs_ok(c.m),
        c.m.x[9] < 256,
        place(c.m.pc + 1),
        place(to),
    ensures
        exec_b(is, c, mem, 2) == Some(d),
        d.m.x == c.m.x,
        regs_ok(d.m),
        d.blk == c.blk && d.fr == c.fr,
        d.m.pc == if c.m.x[9] >= 0x80 {
            to
        } else {
            c.m.pc + 2
        },
{
    super::btxg::lemma_s_cmp9_80(is, c, mem);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_bc(is, c1, mem, Cond::Hs, to);
    let d = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, d, mem, 1, 1);
    d
}

/// [`lemma_xgr_give_run`] with the bail class ([`xgr_give_u`]): the bail
/// exit at or below the floor or the window's floor, as there; past both,
/// the bail exit where [`xgb_reads`] fails, else [`xg_give`]'s position,
/// to `cont` at or below the floor, else on to the push at `q + 29`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_xgr_give_run_u(is: Seq<Insn>, c: Bm, mem: BMem, q: int, cont: int) -> (r: (nat, Bm))
    requires
        at_code(is, q, xgr_give_u(q, cont)),
        c.m.pc == q,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] <= c.m.x[1],
        0 <= B_FLOOR < c.blk.len(),
        0 <= c.blk[B_FLOOR as int] < m64(),
        0 <= q,
        place(q + 29),
        place(cont),
        place(b3_pc()),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept_g(r.1, c),
        c.m.x[2] <= c.m.x[14] || c.m.x[2] <= c.blk[B_FLOOR as int] ==> r.1.m.pc == bail_pc(),
        c.m.x[2] > c.m.x[14] && c.m.x[2] > c.blk[B_FLOOR as int] ==> ({
            let g = xg_give(mem.subj, c.blk[B_FLOOR as int], c.m.x[14], c.m.x[2]);
            &&& !xgb_reads(mem.subj, c.blk[B_FLOOR as int], c.m.x[14], c.m.x[2]) ==> r.1.m.pc == b3_pc()
            &&& xgb_reads(mem.subj, c.blk[B_FLOOR as int], c.m.x[14], c.m.x[2]) ==> r.1.m.x[2] == g && r.1.m.pc == if g
                <= c.m.x[14] {
                cont
            } else {
                q + 29
            }
        }),
{
    let gv = xgr_give_u(q, cont);
    let pos = c.m.x[2];
    let aux = c.m.x[14];
    let wf = c.blk[B_FLOOR as int];
    let s = mem.subj;
    let pp = q + 27;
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
    lemma_at(is, q, gv, 2);
    lemma_s_ldr(is, c2, mem, 11, B_FLOOR);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_at(is, q, gv, 3);
    lemma_s_cmpreg(is, c3, mem, 2, 11);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_at(is, q, gv, 4);
    lemma_s_bc(is, c4, mem, Cond::Ls, bail_pc());
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    lemma_then(is, c, c3, c4, mem, 3, 1);
    lemma_then(is, c, c4, c5, mem, 4, 1);
    if pos <= wf {
        return (5, c5);
    }
    let b = pos - 1;
    lemma_at(is, q, gv, 5);
    lemma_s_subx2(is, c5, mem);
    let c6 = exec_b(is, c5, mem, 1)->0;
    lemma_at(is, q, gv, 6);
    lemma_s_unit(is, c6, mem);
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_then(is, c, c5, c6, mem, 5, 1);
    lemma_then(is, c, c6, c7, mem, 6, 1);
    lemma_at(is, q, gv, 7);
    lemma_at(is, q, gv, 8);
    let c9 = lemma_hs80(is, c7, mem, b3_pc());
    lemma_then(is, c, c7, c9, mem, 7, 2);
    if s[b] >= 0x80 {
        return (9, c9);
    }
    lemma_at(is, q, gv, 9);
    lemma_s_cmpreg(is, c9, mem, 2, 14);
    let c10 = exec_b(is, c9, mem, 1)->0;
    lemma_at(is, q, gv, 10);
    lemma_s_bc(is, c10, mem, Cond::Ls, cont);
    let c11 = exec_b(is, c10, mem, 1)->0;
    lemma_then(is, c, c9, c10, mem, 9, 1);
    lemma_then(is, c, c10, c11, mem, 10, 1);
    if b <= aux {
        return (11, c11);
    }
    lemma_at(is, q, gv, 11);
    lemma_s_cmpreg(is, c11, mem, 2, 11);
    let c12 = exec_b(is, c11, mem, 1)->0;
    lemma_at(is, q, gv, 12);
    lemma_s_bc(is, c12, mem, Cond::Ls, pp);
    let c13 = exec_b(is, c12, mem, 1)->0;
    lemma_then(is, c, c11, c12, mem, 11, 1);
    lemma_then(is, c, c12, c13, mem, 12, 1);
    lemma_at(is, q, gv, 27);
    lemma_at(is, q, gv, 28);
    let (j, d0): (nat, Bm) = if b <= wf {
        assert(!lf_after_cr(s, aux, b) || !(wf < b));
        (13nat, c13)
    } else {
        lemma_at(is, q, gv, 13);
        lemma_at(is, q, gv, 14);
        let c15 = lemma_cmpb(is, c13, mem, 0x0a, Cond::Ne, q + 22);
        lemma_then(is, c, c13, c15, mem, 13, 2);
        if s[b] != 0x0a {
            assert(!lf_after_cr(s, aux, b));
            lemma_at(is, q, gv, 22);
            lemma_s_subx2(is, c15, mem);
            let e1 = exec_b(is, c15, mem, 1)->0;
            lemma_at(is, q, gv, 23);
            lemma_s_unit(is, e1, mem);
            let e2 = exec_b(is, e1, mem, 1)->0;
            lemma_then(is, c, c15, e1, mem, 15, 1);
            lemma_then(is, c, e1, e2, mem, 16, 1);
            lemma_at(is, q, gv, 24);
            lemma_at(is, q, gv, 25);
            let e4 = lemma_hs80(is, e2, mem, b3_pc());
            lemma_then(is, c, e2, e4, mem, 17, 2);
            if s[b - 1] >= 0x80 {
                return (19, e4);
            }
            lemma_at(is, q, gv, 26);
            lemma_s_add2(is, e4, mem);
            let e5 = exec_b(is, e4, mem, 1)->0;
            lemma_then(is, c, e4, e5, mem, 19, 1);
            (20nat, e5)
        } else {
            lemma_at(is, q, gv, 15);
            lemma_s_subx2(is, c15, mem);
            let e1 = exec_b(is, c15, mem, 1)->0;
            lemma_at(is, q, gv, 16);
            lemma_s_unit(is, e1, mem);
            let e2 = exec_b(is, e1, mem, 1)->0;
            lemma_then(is, c, c15, e1, mem, 15, 1);
            lemma_then(is, c, e1, e2, mem, 16, 1);
            lemma_at(is, q, gv, 17);
            lemma_at(is, q, gv, 18);
            let e4 = lemma_hs80(is, e2, mem, b3_pc());
            lemma_then(is, c, e2, e4, mem, 17, 2);
            if s[b - 1] >= 0x80 {
                return (19, e4);
            }
            lemma_at(is, q, gv, 19);
            lemma_at(is, q, gv, 20);
            let e6 = lemma_cmpb(is, e4, mem, 0x0d, Cond::Eq, pp);
            lemma_then(is, c, e4, e6, mem, 19, 2);
            if s[b - 1] == 0x0d {
                assert(lf_after_cr(s, aux, b));
                (21nat, e6)
            } else {
                assert(!lf_after_cr(s, aux, b));
                lemma_at(is, q, gv, 21);
                lemma_s_b(is, e6, mem, q + 26);
                let e7 = exec_b(is, e6, mem, 1)->0;
                lemma_then(is, c, e6, e7, mem, 21, 1);
                lemma_at(is, q, gv, 26);
                lemma_s_add2(is, e7, mem);
                let e8 = exec_b(is, e7, mem, 1)->0;
                lemma_then(is, c, e7, e8, mem, 22, 1);
                (23nat, e8)
            }
        }
    };
    assert(xgb_reads(s, wf, aux, pos));
    assert(d0.m.pc == pp);
    assert(d0.m.x[2] == xg_give(s, wf, aux, pos));
    lemma_s_cmpreg(is, d0, mem, 2, 14);
    let d1 = exec_b(is, d0, mem, 1)->0;
    lemma_s_bc(is, d1, mem, Cond::Ls, cont);
    let d2 = exec_b(is, d1, mem, 1)->0;
    lemma_then(is, c, d0, d1, mem, j, 1);
    lemma_then(is, c, d1, d2, mem, j + 1, 1);
    ((j + 2) as nat, d2)
}

} // verus!

verus! {

// ---- JS3': the resume's step ----

/// `vm_back_cs` (`back_t`'s `vm_back_csm`) onto a `\X` repeat's choice
/// point: `xrep_back`'s step with the window's floor (S2,
/// `spec_xrep_cs::cs_rep_back`).
pub(crate) proof fn lemma_vm_back_xgrep(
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
        !crate::vm::spec_vlb::retry_x(p, x),
        xg_rep(p, x.pc),
    ensures
        back_t(p, l, v, mem, st.push(ChoiceC::Rep(x, aux)), f) == rep_t(
            p,
            l,
            v,
            mem,
            x,
            xrep_back(p, v.s, v.floor, x.pc, x.pos, aux),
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

/// The resume template of a greedy `RepeatOne` over `\X` outside UTF
/// mode steps as `vm_back_cs` does onto its frame (JS3'): its charge,
/// then `xrep_back`'s give-back (`xback`, [`lemma_xrep_back_byte`]),
/// stuck to the bail exit at or below the floor, the bail exit at or
/// below the window's floor, else on after the item with the frame again
/// while above the floor.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_xgrep_resume(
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
        xgrep_code(is, p, l, x.pc),
    ensures
        way_ok(is, mem, p, l, v, c, w, back_t(p, l, v, mem, st.push(ChoiceC::Rep(x, aux)), f)),
        l.bail ==> way_reads(p, v, w, reads_back(p, v, st.push(ChoiceC::Rep(x, aux)), f)),
{
    hide(super::btnative::stack_enc);
    if l.bail {
        // With the bail class (UTF mode, BT-X-rep-utf, #2319).
        let k = x.pc;
        let mode = rep_args(p.insts@[k]).2;
        lemma_xgrep_len(l.heads[k] + chg_len(l.chg[k]), l, k, mode);
        if mode == RepeatMode::Lazy {
            return lemma_xgrl_resume_u(is, mem, p, l, v, c, st, x, aux, f);
        }
        assert(mode == RepeatMode::Greedy);
        return lemma_xgrep_resume_u(is, mem, p, l, v, c, st, x, aux, f);
    }
    if rep_args(p.insts@[x.pc]).2 == RepeatMode::Lazy {
        // The lazy form (part 2).
        return lemma_xgrl_resume(is, mem, p, l, v, c, st, x, aux, f);
    }
    let k = x.pc;
    let pos = x.pos;
    let (min, max, mode) = rep_args(p.insts@[k]);
    assert(mode == RepeatMode::Greedy);
    let sidx = l.site[k];
    let q0 = l.res[sidx];
    let q = q0 + 2;
    let cont = q + 21 + push_len(l);
    lemma_xgrg_res_len(q0, l, k);
    let ch = chg_insns(q0, 1);
    let gv = xgr_give(q, cont);
    let pp = push_insns(q + 21, sidx, l);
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
    lemma_vm_back_xgrep(p, l, v, mem, st, x, aux, f);
    assert(rel_core(c1, mem, p, l, v, st));
    let (j2, c2) = lemma_xgr_give_run(is, c1, mem, q, cont);
    lemma_then(is, c, c1, c2, mem, j1, j2);
    let wf = v.floor;
    assert(c1.blk[B_FLOOR as int] == wf);
    lemma_xrep_back_byte(p, v.s, wf, k, pos, aux);
    let rb = xrep_back(p, v.s, wf, k, pos, aux);
    if pos <= aux || pos <= wf {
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
    let (jp, c3) = lemma_rep_push(is, mem, p, l, v, c2, st, k, y, aux, q + 21);
    lemma_then(is, c, c2, c3, mem, j1 + j2, jp);
    if c3.m.pc == bail_pc() {
        return Way { j: j1 + j2 + jp, e: c3, nx: Nx::Bail };
    }
    let st2 = st.push(ChoiceC::Rep(y, aux));
    assert(push_lift(st, chb, x) == st2);
    let w2 = lemma_rep_cont(is, mem, p, l, v, c3, st2, k, cfg2, f1);
    lemma_way_after(is, mem, p, l, v, c, c3, j1 + j2 + jp, w2, t)
}

/// The greedy resume's words with the bail class.
pub(crate) open spec fn xgrg_res_len_u(l: BtLay) -> int {
    32 + push_len(l)
}

/// The resume template of the greedy `RepeatOne` over `\X` at `k`, at
/// `q0`, with the bail class (UTF mode, BT-X-rep-utf, #2319):
/// [`xgrg_res_insns`] with [`xgr_give_u`] for its give-back.
pub(crate) open spec fn xgrg_res_insns_u(q0: int, l: BtLay, k: int) -> Seq<Insn> {
    let q = q0 + 2;
    let cont = q + 29 + push_len(l);
    chg_insns(q0, 1) + xgr_give_u(q, cont) + push_insns(q + 29, l.site[k], l) + seq![b_to(cont, l.heads[k + 2])]
}

/// [`xgrg_res_insns_u`]'s length and its push's.
pub(crate) proof fn lemma_xgrg_res_len_u(q0: int, l: BtLay, k: int)
    requires
        0 <= nv(l),
    ensures
        xgrg_res_insns_u(q0, l, k).len() == xgrg_res_len_u(l),
        push_insns(q0 + 31, l.site[k], l).len() == push_len(l),
{
    super::btrun::lemma_snap_len(0, nv(l));
}

/// [`xgrep_code_u`] with a greedy repeat's resume at its site.
pub(crate) open spec fn xgrep_code_ur(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int) -> bool {
    &&& xgrep_code_u(is, p, l, k)
    &&& rep_args(p.insts@[k]).2 == RepeatMode::Greedy
    &&& at_code(is, l.res[l.site[k]], xgrg_res_insns_u(l.res[l.site[k]], l, k))
}

/// [`lemma_xgrep_resume`] with the bail class: the bail exit (`Nx::B3`)
/// where the give-back reads a unit at or above 0x80; else as outside
/// UTF mode, and the reads of where it lands give the frame's
/// (`btutf::lemma_reads_xback`).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_xgrep_resume_u(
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
        xgrep_code_ur(is, p, l, x.pc),
    ensures
        way_ok(is, mem, p, l, v, c, w, back_t(p, l, v, mem, st.push(ChoiceC::Rep(x, aux)), f)),
        way_reads(p, v, w, reads_back(p, v, st.push(ChoiceC::Rep(x, aux)), f)),
{
    hide(super::btnative::stack_enc);
    let k = x.pc;
    let pos = x.pos;
    let (min, max, mode) = rep_args(p.insts@[k]);
    assert(mode == RepeatMode::Greedy);
    let sidx = l.site[k];
    let q0 = l.res[sidx];
    let q = q0 + 2;
    let cont = q + 29 + push_len(l);
    lemma_xgrg_res_len_u(q0, l, k);
    let ch = chg_insns(q0, 1);
    let gv = xgr_give_u(q, cont);
    let pp = push_insns(q + 29, sidx, l);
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
    lemma_vm_back_xgrep(p, l, v, mem, st, x, aux, f);
    super::btutf::lemma_reads_xback(p, v, st.push(ChoiceC::Rep(x, aux)), f, x, aux);
    assert(st.push(ChoiceC::Rep(x, aux)).drop_last() =~= st);
    assert(rel_core(c1, mem, p, l, v, st));
    let (j2, c2) = lemma_xgr_give_run_u(is, c1, mem, q, cont);
    lemma_then(is, c, c1, c2, mem, j1, j2);
    let wf = v.floor;
    assert(c1.blk[B_FLOOR as int] == wf);
    lemma_xrep_back_byte(p, v.s, wf, k, pos, aux);
    let rb = xrep_back(p, v.s, wf, k, pos, aux);
    super::btutf::lemma_reads_rep_c(p, v, x, rb, st, f1);
    if pos <= aux || pos <= wf {
        return Way { j: j1 + j2, e: c2, nx: Nx::Bail };
    }
    if !xgb_reads(v.s, wf, aux, pos) {
        return Way { j: j1 + j2, e: c2, nx: Nx::B3 };
    }
    assert(p.insts@[k] == (Inst::RepeatOne { min, max, mode }));
    assert(super::btutf::greedy_at(p, k));
    assert(0 <= wf);
    assert(xback_reads(p, v, x, aux));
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
    let (jp, c3) = lemma_rep_push(is, mem, p, l, v, c2, st, k, y, aux, q + 29);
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

// ---- The lazy form: its resume ----

/// A bounded lazy resume's count down at `q`, to `cont` with none left.
pub(crate) open spec fn xgrl_cnt(q: int, bounded: bool, cont: int) -> Seq<Insn> {
    if bounded {
        seq![Insn::SubImm { d: 14, n: 14, imm: 1 }, cbx(q + 1, 14, false, cont)]
    } else {
        seq![]
    }
}

/// Where a lazy resume at `q0` pushes its frame.
pub(crate) open spec fn xgrl_p0(q0: int, bounded: bool) -> int {
    q0 + 15 + if bounded {
        2int
    } else {
        0int
    }
}

/// A lazy resume's words.
pub(crate) open spec fn xgrl_res_len(l: BtLay, bounded: bool) -> int {
    16 + (if bounded {
        2int
    } else {
        0int
    }) + push_len(l)
}

/// The resume template of the lazy `RepeatOne` over `\X` at `k`, at `q0`
/// (its site's resume), outside UTF mode: the step's charge, the bail
/// exit with no counts left, one more cluster ([`xg_insns`]) failing to
/// the backtrack routine, a bounded repeat's count down ([`xgrl_cnt`]),
/// the frame again while counts are left, and on to the head after the
/// item. `btsim::resume_insns`' lazy shape with `\X` as its item.
/// (Opaque through [`xgrep_res_insns`].)
pub(crate) open spec fn xgrl_res_insns(q0: int, l: BtLay, k: int, bounded: bool) -> Seq<Insn> {
    let q = q0 + 2;
    let p0 = xgrl_p0(q0, bounded);
    let cont = p0 + push_len(l);
    chg_insns(q0, 1) + seq![cbx(q, 14, false, bail_pc())] + xg_insns(q + 1, l.back, false) + xgrl_cnt(
        q + 13,
        bounded,
        cont,
    ) + push_insns(p0, l.site[k], l) + seq![b_to(cont, l.heads[k + 2])]
}

/// [`xgrl_res_insns`]'s length and its parts' lengths.
pub(crate) proof fn lemma_xgrl_res_len(q0: int, l: BtLay, k: int, bounded: bool)
    requires
        0 <= nv(l),
    ensures
        xg_insns(q0 + 3, l.back, false).len() == 12,
        xgrl_cnt(q0 + 15, bounded, xgrl_p0(q0, bounded) + push_len(l)).len() == if bounded {
            2int
        } else {
            0int
        },
        push_insns(xgrl_p0(q0, bounded), l.site[k], l).len() == push_len(l),
        xgrl_res_insns(q0, l, k, bounded).len() == xgrl_res_len(l, bounded),
{
    lemma_xg_len(q0 + 3, l.back, false);
    super::btrun::lemma_snap_len(0, nv(l));
}

/// The parts of a lazy resume at their places.
proof fn lemma_xgrl_res_parts(is: Seq<Insn>, q0: int, l: BtLay, k: int, bounded: bool)
    requires
        at_code(is, q0, xgrl_res_insns(q0, l, k, bounded)),
        0 <= nv(l),
    ensures
        ({
            let q = q0 + 2;
            let p0 = xgrl_p0(q0, bounded);
            let cont = p0 + push_len(l);
            &&& at_code(is, q0, chg_insns(q0, 1))
            &&& is[q] == cbx(q, 14, false, bail_pc())
            &&& at_code(is, q + 1, xg_insns(q + 1, l.back, false))
            &&& at_code(is, q + 13, xgrl_cnt(q + 13, bounded, cont))
            &&& at_code(is, p0, push_insns(p0, l.site[k], l))
            &&& at_code(is, cont, seq![b_to(cont, l.heads[k + 2])])
            &&& q0 + xgrl_res_len(l, bounded) <= is.len()
        }),
{
    let q = q0 + 2;
    let p0 = xgrl_p0(q0, bounded);
    let cont = p0 + push_len(l);
    let ch = chg_insns(q0, 1);
    let h = seq![cbx(q, 14, false, bail_pc())];
    let u = xg_insns(q + 1, l.back, false);
    let n = xgrl_cnt(q + 13, bounded, cont);
    let pp = push_insns(p0, l.site[k], l);
    let z = seq![b_to(cont, l.heads[k + 2])];
    lemma_xgrl_res_len(q0, l, k, bounded);
    lemma_at_code_split(is, q0, ch + h + u + n + pp, z);
    lemma_at_code_split(is, q0, ch + h + u + n, pp);
    lemma_at_code_split(is, q0, ch + h + u, n);
    lemma_at_code_split(is, q0, ch + h, u);
    lemma_at_code_split(is, q0, ch, h);
    lemma_at(is, q, h, 0);
}

/// The resume template of a lazy `RepeatOne` over `\X` outside UTF mode
/// steps as `vm_back_cs` does onto its frame (JS3'): its charge, the bail
/// exit with no counts left, then `xrep_back`'s lazy arm: one more
/// cluster (`cluster_end`, `btxg::lemma_xg_byte`), backtracking where none
/// starts, else on after the item with the frame of the counts left
/// while there are any (`btrep::lazy_more`).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_xgrl_resume(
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
        xgrep_code(is, p, l, x.pc),
        rep_args(p.insts@[x.pc]).2 == RepeatMode::Lazy,
        !l.bail,
    ensures
        way_ok(is, mem, p, l, v, c, w, back_t(p, l, v, mem, st.push(ChoiceC::Rep(x, aux)), f)),
        l.bail ==> way_reads(p, v, w, reads_back(p, v, st.push(ChoiceC::Rep(x, aux)), f)),
{
    hide(super::btnative::stack_enc);
    let k = x.pc;
    let pos = x.pos;
    let s = v.s;
    let wf = v.floor;
    let (min, max, mode) = rep_args(p.insts@[k]);
    let bounded = max != u32::MAX;
    let sidx = l.site[k];
    let q0 = l.res[sidx];
    let q = q0 + 2;
    let p0 = xgrl_p0(q0, bounded);
    let cont = p0 + push_len(l);
    lemma_xgrl_res_parts(is, q0, l, k, bounded);
    lemma_xgrl_res_len(q0, l, k, bounded);
    let t = back_t(p, l, v, mem, st.push(ChoiceC::Rep(x, aux)), f);
    let (j1, c1) = lemma_charge(is, c, mem, q0, 1);
    if c1.m.pc == bail_pc() {
        return Way { j: j1, e: c1, nx: Nx::Bail };
    }
    let f1 = (f - 1) as nat;
    crate::vm::spec_vlb::lemma_rep_not_retry(p, x.pc);
    lemma_vm_back_xgrep(p, l, v, mem, st, x, aux, f);
    assert(rel_core(c1, mem, p, l, v, st));
    lemma_s_cbx(is, c1, mem, 14, false, bail_pc());
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, j1, 1);
    if c1.m.x[14] == 0 {
        return Way { j: j1 + 1, e: c2, nx: Nx::Bail };
    }
    // `xrep_back`'s lazy arm: the next cluster.
    lemma_xg_byte(s, wf, pos);
    let (j2, d) = lemma_xg_run(is, c2, mem, q + 1, l.back, false);
    lemma_then(is, c, c2, d, mem, j1 + 1, j2);
    let rb = xrep_back(p, s, wf, k, pos, aux);
    lemma_vm_rep_cs(p, l, v, mem, x, rb, st, f1);
    assert(rel_core(d, mem, p, l, v, st));
    match xg_byte(s, pos) {
        None => {
            assert(rb == RepNext::Fail);
            Way { j: j1 + 1 + j2, e: d, nx: Nx::Back(st, f1) }
        },
        Some(e) => {
            assert(aux >= 1);
            let more = super::btrep::lazy_more(aux);
            let chb = super::btrep::lazy_ch(k, e, aux);
            assert(rb == RepNext::Go(e, chb));
            let cfg2 = moved(x, k + 2, e);
            lemma_moved_vars(c.blk, l, x, k + 2, e);
            let y = moved(x, k, e);
            lemma_moved_vars(c.blk, l, x, k, e);
            let j3 = j1 + 1 + j2;
            let (j4, d2): (nat, Bm) = if bounded {
                let n = xgrl_cnt(q + 13, bounded, cont);
                lemma_at(is, q + 13, n, 0);
                lemma_s_subimm(is, d, mem, 14, 14, 1);
                let d1 = exec_b(is, d, mem, 1)->0;
                lemma_at(is, q + 13, n, 1);
                lemma_s_cbx(is, d1, mem, 14, false, cont);
                let d2 = exec_b(is, d1, mem, 1)->0;
                lemma_then(is, c, d, d1, mem, j3, 1);
                lemma_then(is, c, d1, d2, mem, j3 + 1, 1);
                (2nat, d2)
            } else {
                (0nat, d)
            };
            assert(rel_core(d2, mem, p, l, v, st));
            if more == 0 {
                assert(chb is None);
                assert(d2.m.pc == cont);
                let w2 = lemma_rep_cont(is, mem, p, l, v, d2, st, k, cfg2, f1);
                return lemma_way_after(is, mem, p, l, v, c, d2, j3 + j4, w2, run_t(p, l, v, mem, cfg2, st, f1));
            }
            assert(d2.m.pc == p0);
            let (jp, d3) = lemma_rep_push(is, mem, p, l, v, d2, st, k, y, more, p0);
            lemma_then(is, c, d2, d3, mem, j3 + j4, jp);
            if d3.m.pc == bail_pc() {
                return Way { j: j3 + j4 + jp, e: d3, nx: Nx::Bail };
            }
            let st2 = st.push(ChoiceC::Rep(y, more));
            assert(push_lift(st, chb, x) == st2);
            let w2 = lemma_rep_cont(is, mem, p, l, v, d3, st2, k, cfg2, f1);
            lemma_way_after(is, mem, p, l, v, c, d3, j3 + j4 + jp, w2, t)
        },
    }
}

/// Where a lazy resume with the bail class at `q0` pushes its frame.
pub(crate) open spec fn xgrl_p0_u(q0: int, bounded: bool) -> int {
    q0 + 24 + if bounded {
        2int
    } else {
        0int
    }
}

/// The resume template of the lazy `RepeatOne` over `\X` at `k`, at
/// `q0`, with the bail class (UTF mode, BT-X-rep-utf, #2319):
/// [`xgrl_res_insns`] with `btxg::xg_insns`'s bail form for its cluster.
pub(crate) open spec fn xgrl_res_insns_u(q0: int, l: BtLay, k: int, bounded: bool) -> Seq<Insn> {
    let q = q0 + 2;
    let p0 = xgrl_p0_u(q0, bounded);
    let cont = p0 + push_len(l);
    chg_insns(q0, 1) + seq![cbx(q, 14, false, bail_pc())] + xg_insns(q + 1, l.back, true) + xgrl_cnt(
        q + 22,
        bounded,
        cont,
    ) + push_insns(p0, l.site[k], l) + seq![b_to(cont, l.heads[k + 2])]
}

/// A lazy resume's words with the bail class.
pub(crate) open spec fn xgrl_res_len_u(l: BtLay, bounded: bool) -> int {
    25 + (if bounded {
        2int
    } else {
        0int
    }) + push_len(l)
}

/// [`xgrl_res_insns_u`]'s length and its parts' lengths.
pub(crate) proof fn lemma_xgrl_res_len_u(q0: int, l: BtLay, k: int, bounded: bool)
    requires
        0 <= nv(l),
    ensures
        xg_insns(q0 + 3, l.back, true).len() == 21,
        xgrl_cnt(q0 + 24, bounded, xgrl_p0_u(q0, bounded) + push_len(l)).len() == if bounded {
            2int
        } else {
            0int
        },
        push_insns(xgrl_p0_u(q0, bounded), l.site[k], l).len() == push_len(l),
        xgrl_res_insns_u(q0, l, k, bounded).len() == xgrl_res_len_u(l, bounded),
{
    lemma_xg_len(q0 + 3, l.back, true);
    super::btrun::lemma_snap_len(0, nv(l));
}

/// [`xgrl_res_insns_u`]'s parts.
proof fn lemma_xgrl_res_parts_u(is: Seq<Insn>, q0: int, l: BtLay, k: int, bounded: bool)
    requires
        at_code(is, q0, xgrl_res_insns_u(q0, l, k, bounded)),
        0 <= nv(l),
    ensures
        ({
            let q = q0 + 2;
            let p0 = xgrl_p0_u(q0, bounded);
            let cont = p0 + push_len(l);
            &&& at_code(is, q0, chg_insns(q0, 1))
            &&& is[q] == cbx(q, 14, false, bail_pc())
            &&& at_code(is, q + 1, xg_insns(q + 1, l.back, true))
            &&& at_code(is, q + 22, xgrl_cnt(q + 22, bounded, cont))
            &&& at_code(is, p0, push_insns(p0, l.site[k], l))
            &&& at_code(is, cont, seq![b_to(cont, l.heads[k + 2])])
        }),
{
    let q = q0 + 2;
    let p0 = xgrl_p0_u(q0, bounded);
    let cont = p0 + push_len(l);
    let ch = chg_insns(q0, 1);
    let h = seq![cbx(q, 14, false, bail_pc())];
    let u = xg_insns(q + 1, l.back, true);
    let n = xgrl_cnt(q + 22, bounded, cont);
    let pp = push_insns(p0, l.site[k], l);
    let z = seq![b_to(cont, l.heads[k + 2])];
    lemma_xg_len(q + 1, l.back, true);
    super::btrun::lemma_snap_len(0, nv(l));
    assert(pp.len() == push_len(l));
    lemma_at_code_split(is, q0, ch + h + u + n + pp, z);
    lemma_at_code_split(is, q0, ch + h + u + n, pp);
    lemma_at_code_split(is, q0, ch + h + u, n);
    lemma_at_code_split(is, q0, ch + h, u);
    lemma_at_code_split(is, q0, ch, h);
    lemma_at(is, q, h, 0);
}

/// [`xgrep_code_ul`] with its site's resume.
pub(crate) open spec fn xgrep_code_ulr(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int) -> bool {
    &&& xgrep_code_ul(is, p, l, k)
    &&& at_code(is, l.res[l.site[k]], xgrl_res_insns_u(l.res[l.site[k]], l, k, rep_args(p.insts@[k]).1 != u32::MAX))
}

/// [`lemma_xgrl_resume`] with the bail class: the bail exit (`Nx::B3`)
/// where the next cluster reads a unit at or above 0x80; else as outside
/// UTF mode, and the reads of where it lands give the frame's
/// (`btutf::lemma_reads_xback`: a lazy frame reads its next cluster).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_xgrl_resume_u(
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
        xgrep_code_ulr(is, p, l, x.pc),
    ensures
        way_ok(is, mem, p, l, v, c, w, back_t(p, l, v, mem, st.push(ChoiceC::Rep(x, aux)), f)),
        way_reads(p, v, w, reads_back(p, v, st.push(ChoiceC::Rep(x, aux)), f)),
{
    hide(super::btnative::stack_enc);
    let k = x.pc;
    let pos = x.pos;
    let s = v.s;
    let wf = v.floor;
    let (min, max, mode) = rep_args(p.insts@[k]);
    assert(p.insts@[k] == (Inst::RepeatOne { min, max, mode }));
    let bounded = max != u32::MAX;
    let sidx = l.site[k];
    let q0 = l.res[sidx];
    let q = q0 + 2;
    let p0 = xgrl_p0_u(q0, bounded);
    let cont = p0 + push_len(l);
    lemma_xgrl_res_parts_u(is, q0, l, k, bounded);
    let t = back_t(p, l, v, mem, st.push(ChoiceC::Rep(x, aux)), f);
    let (j1, c1) = lemma_charge(is, c, mem, q0, 1);
    if c1.m.pc == bail_pc() {
        return Way { j: j1, e: c1, nx: Nx::Bail };
    }
    let f1 = (f - 1) as nat;
    crate::vm::spec_vlb::lemma_rep_not_retry(p, x.pc);
    lemma_vm_back_xgrep(p, l, v, mem, st, x, aux, f);
    super::btutf::lemma_reads_xback(p, v, st.push(ChoiceC::Rep(x, aux)), f, x, aux);
    assert(st.push(ChoiceC::Rep(x, aux)).drop_last() =~= st);
    assert(!super::btutf::greedy_at(p, k));
    assert(rel_core(c1, mem, p, l, v, st));
    lemma_s_cbx(is, c1, mem, 14, false, bail_pc());
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, j1, 1);
    if c1.m.x[14] == 0 {
        return Way { j: j1 + 1, e: c2, nx: Nx::Bail };
    }
    // `xrep_back`'s lazy arm: the next cluster.
    lemma_xg_byte(s, wf, pos);
    let (j2, d) = lemma_xg_run(is, c2, mem, q + 1, l.back, true);
    lemma_then(is, c, c2, d, mem, j1 + 1, j2);
    let rb = xrep_back(p, s, wf, k, pos, aux);
    super::btutf::lemma_reads_rep_c(p, v, x, rb, st, f1);
    if super::btxg::xg_bails(s, pos, true) {
        return Way { j: j1 + 1 + j2, e: d, nx: Nx::B3 };
    }
    lemma_vm_rep_cs(p, l, v, mem, x, rb, st, f1);
    assert(rel_core(d, mem, p, l, v, st));
    match xg_byte(s, pos) {
        None => {
            assert(rb == RepNext::Fail);
            Way { j: j1 + 1 + j2, e: d, nx: Nx::Back(st, f1) }
        },
        Some(e) => {
            assert(aux >= 1);
            let more = super::btrep::lazy_more(aux);
            let chb = super::btrep::lazy_ch(k, e, aux);
            assert(rb == RepNext::Go(e, chb));
            let cfg2 = moved(x, k + 2, e);
            lemma_moved_vars(c.blk, l, x, k + 2, e);
            let y = moved(x, k, e);
            lemma_moved_vars(c.blk, l, x, k, e);
            let j3 = j1 + 1 + j2;
            let (j4, d2): (nat, Bm) = if bounded {
                let n = xgrl_cnt(q + 22, bounded, cont);
                lemma_at(is, q + 22, n, 0);
                lemma_s_subimm(is, d, mem, 14, 14, 1);
                let d1 = exec_b(is, d, mem, 1)->0;
                lemma_at(is, q + 22, n, 1);
                lemma_s_cbx(is, d1, mem, 14, false, cont);
                let d2 = exec_b(is, d1, mem, 1)->0;
                lemma_then(is, c, d, d1, mem, j3, 1);
                lemma_then(is, c, d1, d2, mem, j3 + 1, 1);
                (2nat, d2)
            } else {
                (0nat, d)
            };
            assert(rel_core(d2, mem, p, l, v, st));
            assert(d2.blk == c.blk && d2.m.x[2] == e && super::check::w32(d2.m.x[8]) <= f1);
            if more == 0 {
                assert(d2.m.pc == cont);
            } else {
                assert(d2.m.pc == p0);
                assert(super::btnative::rep_word(p.insts@[k], more, d2.m.x[14]));
            }
            lemma_xgrl_res_tail_u(is, mem, p, l, v, c, d2, st, x, aux, f, e, j3 + j4)
        },
    }
}

/// [`lemma_xgrl_resume_u`] past its cluster and a bounded repeat's count
/// down, at `d2` after `j` steps: on after the item with no counts left,
/// else the frame again and on.
#[verifier::spinoff_prover]
proof fn lemma_xgrl_res_tail_u(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    d2: Bm,
    st: Seq<ChoiceC>,
    x: Config,
    aux: int,
    f: nat,
    e: int,
    j: nat,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        at_resume_rep(c, mem, p, l, v, st, x, aux, f),
        xgrep_code_ulr(is, p, l, x.pc),
        xg_byte(v.s, x.pos) == Some(e),
        !super::btxg::xg_bails(v.s, x.pos, true),
        aux >= 1,
        f >= 1,
        exec_b(is, c, mem, j) == Some(d2),
        rel_core(d2, mem, p, l, v, st),
        d2.blk == c.blk,
        d2.m.x[2] == e,
        super::check::w32(d2.m.x[8]) <= f - 1,
        super::btrep::lazy_more(aux) == 0 ==> d2.m.pc == xgrl_p0_u(
            l.res[l.site[x.pc]],
            rep_args(p.insts@[x.pc]).1 != u32::MAX,
        ) + push_len(l),
        super::btrep::lazy_more(aux) != 0 ==> d2.m.pc == xgrl_p0_u(
            l.res[l.site[x.pc]],
            rep_args(p.insts@[x.pc]).1 != u32::MAX,
        ) && super::btnative::rep_word(p.insts@[x.pc], super::btrep::lazy_more(aux), d2.m.x[14]),
    ensures
        way_ok(is, mem, p, l, v, c, w, back_t(p, l, v, mem, st.push(ChoiceC::Rep(x, aux)), f)),
        way_reads(p, v, w, reads_back(p, v, st.push(ChoiceC::Rep(x, aux)), f)),
{
    hide(super::btnative::stack_enc);
    let k = x.pc;
    let pos = x.pos;
    let s = v.s;
    let wf = v.floor;
    let (min, max, mode) = rep_args(p.insts@[k]);
    assert(p.insts@[k] == (Inst::RepeatOne { min, max, mode }));
    let bounded = max != u32::MAX;
    let sidx = l.site[k];
    let q0 = l.res[sidx];
    let p0 = xgrl_p0_u(q0, bounded);
    let cont = p0 + push_len(l);
    lemma_xgrl_res_parts_u(is, q0, l, k, bounded);
    let t = back_t(p, l, v, mem, st.push(ChoiceC::Rep(x, aux)), f);
    let f1 = (f - 1) as nat;
    crate::vm::spec_vlb::lemma_rep_not_retry(p, x.pc);
    lemma_vm_back_xgrep(p, l, v, mem, st, x, aux, f);
    super::btutf::lemma_reads_xback(p, v, st.push(ChoiceC::Rep(x, aux)), f, x, aux);
    assert(st.push(ChoiceC::Rep(x, aux)).drop_last() =~= st);
    assert(!super::btutf::greedy_at(p, k));
    lemma_xg_byte(s, wf, pos);
    let rb = xrep_back(p, s, wf, k, pos, aux);
    super::btutf::lemma_reads_rep_c(p, v, x, rb, st, f1);
    lemma_vm_rep_cs(p, l, v, mem, x, rb, st, f1);
    let more = super::btrep::lazy_more(aux);
    let chb = super::btrep::lazy_ch(k, e, aux);
    assert(rb == RepNext::Go(e, chb));
    let cfg2 = moved(x, k + 2, e);
    lemma_moved_vars(c.blk, l, x, k + 2, e);
    let y = moved(x, k, e);
    lemma_moved_vars(c.blk, l, x, k, e);
    if more == 0 {
        assert(chb is None);
        let w2 = lemma_rep_cont(is, mem, p, l, v, d2, st, k, cfg2, f1);
        return lemma_way_after(is, mem, p, l, v, c, d2, j, w2, run_t(p, l, v, mem, cfg2, st, f1));
    }
    let (jp, d3) = lemma_rep_push(is, mem, p, l, v, d2, st, k, y, more, p0);
    lemma_then(is, c, d2, d3, mem, j, jp);
    if d3.m.pc == bail_pc() {
        return Way { j: j + jp, e: d3, nx: Nx::Bail };
    }
    let st2 = st.push(ChoiceC::Rep(y, more));
    assert(push_lift(st, chb, x) == st2);
    let w2 = lemma_rep_cont(is, mem, p, l, v, d3, st2, k, cfg2, f1);
    lemma_way_after(is, mem, p, l, v, c, d3, j + jp, w2, t)
}

// ---- The lazy form: its body's step ----

/// The body of a lazy `RepeatOne` over `\X` outside UTF mode (past its
/// head's charge) steps as `vm_run_cs` does (JS3'): `xrep_start`'s run of
/// the minimum's clusters, short of it to the backtrack routine; else on
/// after the item at the run's end, with `rep_choice`'s frame of the
/// counts past the minimum when there are any.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_xgrl_go(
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
        xgrep_code(is, p, l, cfg.pc),
        rep_args(p.insts@[cfg.pc]).2 == RepeatMode::Lazy,
        !l.bail,
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
{
    hide(super::btnative::stack_enc);
    let k = cfg.pc;
    let q = c.m.pc;
    let pos = cfg.pos;
    let s = v.s;
    let wf = v.floor;
    let (min, max, mode) = rep_args(p.insts@[k]);
    lemma_charges(p, l, k);
    let dw = l.dw[k];
    let d = dw as u32;
    let w2 = rep_data(min, max, RepeatMode::Lazy);
    assert(c.blk[d0(l) + (dw - d0(l))] == l.data[dw - d0(l)]);
    assert(c.blk[d0(l) + (dw + 1 - d0(l))] == l.data[dw + 1 - d0(l)]);
    lemma_xgrep_len(q, l, k, mode);
    let nx = xgrl_nx(q, l);
    let a0 = seq![Insn::LdrBlk { t: 15, k: d }];
    let l1 = xgr_loop(q + 1, l.back);
    let m = seq![Insn::LdrBlk { t: 14, k: (d + 1) as u32 }, cbx(q + 17, 14, false, nx)];
    let pp = push_insns(xgrl_pp(q), l.site[k], l);
    let z = seq![b_to(nx, l.heads[k + 2])];
    lemma_xgrl_len(q, l, k);
    lemma_at_code_split(is, q, a0 + l1 + m + pp, z);
    lemma_at_code_split(is, q, a0 + l1 + m, pp);
    lemma_at_code_split(is, q, a0 + l1, m);
    lemma_at_code_split(is, q, a0, l1);
    lemma_at(is, q, a0, 0);
    assert(d as int == dw);
    lemma_s_ldr(is, c, mem, 15, d);
    let c1 = exec_b(is, c, mem, 1)->0;
    let (j1, c2) = lemma_xgr_run(is, c1, mem, q + 1, l.back, wf, min as nat);
    lemma_then(is, c, c1, c2, mem, 1, j1);
    let f1 = (f - 1) as nat;
    let t = run_t(p, l, v, mem, cfg, st, f);
    assert(xg_rep(p, k));
    lemma_vm_xgrep(p, l, v, mem, cfg, st, f);
    let r = xrep_start(p, s, wf, k, pos, min, max, mode);
    lemma_vm_rep_cs(p, l, v, mem, cfg, r, st, f1);
    let a = take_xg(s, wf, false, pos, min as nat);
    lemma_take_xg_bounds(s, wf, false, pos, min as nat);
    assert(rep_want(min, max, mode) == min as nat);
    assert(rel_core(c2, mem, p, l, v, st));
    if a.0 < min {
        assert(r == RepNext::Fail);
        return Way { j: (1 + j1) as nat, e: c2, nx: Nx::Back(st, f1) };
    }
    let ch = rep_choice(k, a.1, a.1, min, max, mode);
    assert(r == RepNext::Go(a.1, ch));
    let cfg2 = moved(cfg, k + 2, a.1);
    lemma_moved_vars(c.blk, l, cfg, k + 2, a.1);
    lemma_at(is, q + 16, m, 0);
    assert((d + 1) as u32 as int == dw + 1);
    lemma_s_ldr(is, c2, mem, 14, (d + 1) as u32);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_at(is, q + 16, m, 1);
    lemma_s_cbx(is, c3, mem, 14, false, nx);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, (1 + j1) as nat, 1);
    lemma_then(is, c, c3, c4, mem, (2 + j1) as nat, 1);
    assert(rel_core(c4, mem, p, l, v, st));
    let j0 = (3 + j1) as nat;
    if w2 == 0 {
        assert(ch is None);
        let wc = lemma_rep_cont(is, mem, p, l, v, c4, st, k, cfg2, f1);
        return lemma_way_after(is, mem, p, l, v, c, c4, j0, wc, t);
    }
    // Counts are left past the minimum: `min < usize::MAX`, as the run
    // took `min` clusters, each at least a unit.
    lemma_take_xg_len(s, wf, false, pos, min as nat);
    assert(a.1 <= s.len());
    assert(min < usize::MAX);
    assert(rep_max(max) > min);
    let aux = if rep_max(max) == usize::MAX {
        usize::MAX as int
    } else {
        rep_max(max) - min
    };
    assert(ch == Some(Choice::Rep(k, a.1, aux)));
    let y = moved(cfg, k, a.1);
    lemma_moved_vars(c.blk, l, cfg, k, a.1);
    let (jp, c5) = lemma_rep_push(is, mem, p, l, v, c4, st, k, y, aux, xgrl_pp(q));
    lemma_then(is, c, c4, c5, mem, j0, jp);
    if c5.m.pc == bail_pc() {
        return Way { j: j0 + jp, e: c5, nx: Nx::Bail };
    }
    let st2 = st.push(ChoiceC::Rep(y, aux));
    assert(push_lift(st, ch, cfg) == st2);
    let wc = lemma_rep_cont(is, mem, p, l, v, c5, st2, k, cfg2, f1);
    lemma_way_after(is, mem, p, l, v, c, c5, j0 + jp, wc, t)
}

/// Where a lazy body with the bail class goes on.
pub(crate) open spec fn xgrl_nx_u(q: int, l: BtLay) -> int {
    q + 27 + push_len(l)
}

/// The forward template of the lazy `RepeatOne` over `\X` at `k` (at `q`)
/// with the bail class (UTF mode, BT-X-rep-utf, #2319): [`xgrl_insns`]
/// with [`xgr_loop_u`] for its loop.
pub(crate) open spec fn xgrl_insns_u(q: int, l: BtLay, k: int) -> Seq<Insn> {
    let d = l.dw[k] as u32;
    let nx = xgrl_nx_u(q, l);
    seq![Insn::LdrBlk { t: 15, k: d }] + xgr_loop_u(q + 1, l.back) + seq![
        Insn::LdrBlk { t: 14, k: (d + 1) as u32 },
        cbx(q + 26, 14, false, nx),
    ] + push_insns(q + 27, l.site[k], l) + seq![b_to(nx, l.heads[k + 2])]
}

/// A lazy body's words with the bail class.
pub(crate) open spec fn xgrl_len_u(l: BtLay) -> int {
    28 + push_len(l)
}

/// [`xgrl_insns_u`]'s length.
pub(crate) proof fn lemma_xgrl_len_u(q: int, l: BtLay, k: int)
    requires
        0 <= nv(l),
    ensures
        xgr_loop_u(q + 1, l.back).len() == 24,
        push_insns(q + 27, l.site[k], l).len() == push_len(l),
        xgrl_insns_u(q, l, k).len() == xgrl_len_u(l),
{
    lemma_xg_len(q + 2, l.back, true);
    super::btrun::lemma_snap_len(0, nv(l));
}

/// What the dispatch will give of the lazy `RepeatOne` over `\X` at `k`
/// with the bail class: [`xgrep_code_u`]'s facts with [`xgrl_insns_u`].
pub(crate) open spec fn xgrep_code_ul(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int) -> bool {
    let (min, max, mode) = rep_args(p.insts@[k]);
    let q = l.heads[k] + chg_len(l.chg[k]);
    &&& 0 <= k
    &&& k + 2 < p.insts@.len()
    &&& p.insts@[k] is RepeatOne
    &&& p.insts@[k + 1] is ExtGrapheme
    &&& !p.utf
    &&& mode == RepeatMode::Lazy
    &&& min <= max
    &&& l.bail
    &&& l.chg[k + 2] > 0
    &&& data_at(l, l.dw[k], min as int)
    &&& data_at(l, l.dw[k] + 1, rep_data(min, max, RepeatMode::Lazy))
    &&& at_code(is, q, xgrl_insns_u(q, l, k))
    &&& 0 <= l.site[k] < nsites(l) && l.sitek[l.site[k]] == k
}

/// [`lemma_xgrl_go`] with the bail class: the bail exit (`Nx::B3`) where
/// a try of the minimum's loop reads a unit at or above 0x80; else as
/// outside UTF mode, and the reads of where it lands give the repeat's
/// (`btutf::lemma_reads_xrep`: a lazy run wants its minimum).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_xgrl_go_u(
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
        xgrep_code_ul(is, p, l, cfg.pc),
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
{
    hide(super::btnative::stack_enc);
    let k = cfg.pc;
    let q = c.m.pc;
    let pos = cfg.pos;
    let s = v.s;
    let wf = v.floor;
    let (min, max, mode) = rep_args(p.insts@[k]);
    assert(p.insts@[k] == (Inst::RepeatOne { min, max, mode }));
    lemma_charges(p, l, k);
    let dw = l.dw[k];
    let d = dw as u32;
    let w2 = rep_data(min, max, RepeatMode::Lazy);
    assert(c.blk[d0(l) + (dw - d0(l))] == l.data[dw - d0(l)]);
    assert(c.blk[d0(l) + (dw + 1 - d0(l))] == l.data[dw + 1 - d0(l)]);
    let nx = xgrl_nx_u(q, l);
    let a0 = seq![Insn::LdrBlk { t: 15, k: d }];
    let l1 = xgr_loop_u(q + 1, l.back);
    let m = seq![Insn::LdrBlk { t: 14, k: (d + 1) as u32 }, cbx(q + 26, 14, false, nx)];
    let pp = push_insns(q + 27, l.site[k], l);
    let z = seq![b_to(nx, l.heads[k + 2])];
    lemma_xg_len(q + 2, l.back, true);
    super::btrun::lemma_snap_len(0, nv(l));
    assert(pp.len() == push_len(l));
    lemma_at_code_split(is, q, a0 + l1 + m + pp, z);
    lemma_at_code_split(is, q, a0 + l1 + m, pp);
    lemma_at_code_split(is, q, a0 + l1, m);
    lemma_at_code_split(is, q, a0, l1);
    lemma_at(is, q, a0, 0);
    assert(d as int == dw);
    lemma_s_ldr(is, c, mem, 15, d);
    let c1 = exec_b(is, c, mem, 1)->0;
    let (j1, c2) = lemma_xgr_run_u(is, c1, mem, q + 1, l.back, wf, min as nat);
    lemma_then(is, c, c1, c2, mem, 1, j1);
    let f1 = (f - 1) as nat;
    let t = run_t(p, l, v, mem, cfg, st, f);
    assert(xg_rep(p, k));
    lemma_vm_xgrep(p, l, v, mem, cfg, st, f);
    super::btutf::lemma_reads_xrep(p, v, cfg, st, f, min, max, mode);
    let r = xrep_start(p, s, wf, k, pos, min, max, mode);
    lemma_vm_rep_cs(p, l, v, mem, cfg, r, st, f1);
    super::btutf::lemma_reads_rep_c(p, v, cfg, r, st, f1);
    let a = take_xg(s, wf, false, pos, min as nat);
    lemma_take_xg_bounds(s, wf, false, pos, min as nat);
    assert(rep_want(min, max, mode) == min as nat);
    if !xrun_reads(s, pos, min as nat) {
        return Way { j: (1 + j1) as nat, e: c2, nx: Nx::B3 };
    }
    assert(rel_core(c2, mem, p, l, v, st));
    if a.0 < min {
        assert(r == RepNext::Fail);
        return Way { j: (1 + j1) as nat, e: c2, nx: Nx::Back(st, f1) };
    }
    let ch = rep_choice(k, a.1, a.1, min, max, mode);
    assert(r == RepNext::Go(a.1, ch));
    let cfg2 = moved(cfg, k + 2, a.1);
    lemma_moved_vars(c.blk, l, cfg, k + 2, a.1);
    lemma_at(is, q + 25, m, 0);
    assert((d + 1) as u32 as int == dw + 1);
    lemma_s_ldr(is, c2, mem, 14, (d + 1) as u32);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_at(is, q + 25, m, 1);
    lemma_s_cbx(is, c3, mem, 14, false, nx);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, (1 + j1) as nat, 1);
    lemma_then(is, c, c3, c4, mem, (2 + j1) as nat, 1);
    assert(rel_core(c4, mem, p, l, v, st));
    let j0 = (3 + j1) as nat;
    if w2 == 0 {
        assert(ch is None);
        let wc = lemma_rep_cont(is, mem, p, l, v, c4, st, k, cfg2, f1);
        return lemma_way_after(is, mem, p, l, v, c, c4, j0, wc, t);
    }
    lemma_take_xg_len(s, wf, false, pos, min as nat);
    assert(a.1 <= s.len());
    assert(min < usize::MAX);
    assert(rep_max(max) > min);
    let aux = if rep_max(max) == usize::MAX {
        usize::MAX as int
    } else {
        rep_max(max) - min
    };
    assert(ch == Some(Choice::Rep(k, a.1, aux)));
    let y = moved(cfg, k, a.1);
    lemma_moved_vars(c.blk, l, cfg, k, a.1);
    let (jp, c5) = lemma_rep_push(is, mem, p, l, v, c4, st, k, y, aux, q + 27);
    lemma_then(is, c, c4, c5, mem, j0, jp);
    if c5.m.pc == bail_pc() {
        return Way { j: j0 + jp, e: c5, nx: Nx::Bail };
    }
    let st2 = st.push(ChoiceC::Rep(y, aux));
    assert(push_lift(st, ch, cfg) == st2);
    let wc = lemma_rep_cont(is, mem, p, l, v, c5, st2, k, cfg2, f1);
    lemma_way_after(is, mem, p, l, v, c, c5, j0 + jp, wc, t)
}

} // verus!

verus! {

// ---- JS1 and JS2: the body's facts ----

/// The facts of the lone `\X` template (`btxg::xg_insns` outside UTF
/// mode) inside a loop of the run: `btxg::xg_f`'s, from the loop head's
/// [`lp`].
pub(crate) open spec fn xgp_f() -> Seq<Facts> {
    let s = lp();
    let o = ut_out(s);
    seq![s, fcf(s), nl_lt(s), fu(s), fu(s), fu(s), o, fcf(o), nl_lt(o), fu(o), fu(o), fu(s)]
}

/// The lone template inside a loop at `q` is certified: its failure
/// target `fl` past it with the backtrack routine's facts or the loop
/// head's, its end's facts the count down's.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_xgp_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, fl: int)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        at_code(is, q, xg_insns(q, fl, false)),
        at_f(fs, q, xgp_f()),
        q + 12 < is.len(),
        fs[q + 12] == ut_out(lp()),
        q + 12 <= fl < is.len(),
        fs[fl] == hd() || fs[fl] == lp(),
    ensures
        forall|x: int| q <= x < q + 12 ==> #[trigger] lok(is, fs, sh, x),
{
    reveal(xg_insns);
    let t = xg_insns(q, fl, false);
    let ft = xgp_f();
    assert forall|j: int| 0 <= j < 12 implies #[trigger] is[q + j] == t[j] && fs[q + j] == ft[j] by {
        lemma_at(is, q, t, j);
    }
    lemma_br(q + 1, fl);
    lemma_br(q + 4, q + 11);
    lemma_br(q + 7, q + 12);
    lemma_br(q + 10, q + 12);
    assert(is[q + 0] == t[0] && is[q + 1] == t[1] && is[q + 2] == t[2] && is[q + 3] == t[3]);
    assert(is[q + 4] == t[4] && is[q + 5] == t[5] && is[q + 6] == t[6] && is[q + 7] == t[7]);
    assert(is[q + 8] == t[8] && is[q + 9] == t[9] && is[q + 10] == t[10] && is[q + 11] == t[11]);
    assert(fs[q + 0] == ft[0] && fs[q + 1] == ft[1] && fs[q + 2] == ft[2] && fs[q + 3] == ft[3]);
    assert(fs[q + 4] == ft[4] && fs[q + 5] == ft[5] && fs[q + 6] == ft[6] && fs[q + 7] == ft[7]);
    assert(fs[q + 8] == ft[8] && fs[q + 9] == ft[9] && fs[q + 10] == ft[10] && fs[q + 11] == ft[11]);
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
    assert forall|x: int| q <= x < q + 12 implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == q || x == q + 1 || x == q + 2 || x == q + 3 || x == q + 4 || x == q + 5 || x == q + 6 || x == q + 7
            || x == q + 8 || x == q + 9 || x == q + 10 || x == q + 11);
    }
}

/// The facts of a loop of the run ([`xgr_loop`]): the head's [`lp`], the
/// lone template's, and the count down's and the back edge's past it.
pub(crate) open spec fn xgr_loop_f() -> Seq<Facts> {
    seq![lp()] + xgp_f() + seq![ut_out(lp()), ut_out(lp())]
}

/// A loop of the run at its head `h` is certified, given the facts at its
/// end (the loop head's) and at `fail`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_xgr_loop_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, h: int, fl: int)
    requires
        lctx(is, fs, sh, l),
        0 <= h,
        at_code(is, h, xgr_loop(h, fl)),
        at_f(fs, h, xgr_loop_f()),
        h + 15 <= fl < is.len(),
        fs[h + 15] == lp(),
        fs[fl] == hd() || fs[fl] == lp(),
    ensures
        xgr_loop(h, fl).len() == 15,
        xgr_loop_f().len() == 15,
        forall|x: int| h <= x < h + 15 ==> #[trigger] lok(is, fs, sh, x),
{
    let a = seq![cbx(h, 15, false, h + 15)];
    let m = xg_insns(h + 1, fl, false);
    let b = seq![Insn::SubImm { d: 15, n: 15, imm: 1 }, b_to(h + 14, h)];
    let fa = seq![lp()];
    let fm = xgp_f();
    let fb = seq![ut_out(lp()), ut_out(lp())];
    lemma_xg_len(h + 1, fl, false);
    lemma_at_code_split(is, h, a + m, b);
    lemma_at_code_split(is, h, a, m);
    lemma_at_f_split(fs, h, fa + fm, fb);
    lemma_at_f_split(fs, h, fa, fm);
    lemma_at(is, h, a, 0);
    lemma_at(is, h + 13, b, 0);
    lemma_at(is, h + 13, b, 1);
    assert(fs[h + 0] == fa[0]);
    assert(fs[h + 1 + 0] == fm[0]);
    assert(fs[h + 13 + 0] == fb[0] && fs[h + 13 + 1] == fb[1]);
    lemma_br(h, h + 15);
    lemma_br(h + 14, h);
    assert(lok(is, fs, sh, h));
    lemma_xgp_cert(is, fs, sh, l, h + 1, fl);
    assert(lok(is, fs, sh, h + 13));
    assert(lok(is, fs, sh, h + 14));
    assert forall|x: int| h <= x < h + 15 implies #[trigger] lok(is, fs, sh, x) by {
        if x == h {
        } else if x < h + 13 {
        } else {
            assert(x == h + 13 || x == h + 14);
        }
    }
}

/// The facts of the lone template's bail form (`btxg::xg_insns` with the
/// bail class) inside a loop of the run: `btxg::xg_f(true)`'s, from the
/// loop head's [`lp`].
pub(crate) open spec fn xgp_f_u() -> Seq<Facts> {
    let s = lp();
    let o = ut_out(s);
    seq![
        s, fcf(s), nl_lt(s), fu(s), fu(s), fu(s), fu(s), fu(s),
        o, fcf(o), nl_lt(o), fu(o), fu(o), fu(o), o,
        fu(s), o, fcf(o), nl_lt(o), fu(o), fu(o),
    ]
}

/// [`lemma_xgp_cert`] for the bail form, its first eleven words.
#[verifier::spinoff_prover]
proof fn lemma_xgp_cert_u1(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, fl: int)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        at_code(is, q, xg_insns(q, fl, true)),
        at_f(fs, q, xgp_f_u()),
        q + 21 < is.len(),
        fs[q + 21] == ut_out(lp()),
        q + 21 <= fl < is.len(),
        fs[fl] == hd() || fs[fl] == lp(),
    ensures
        forall|x: int| q <= x < q + 11 ==> #[trigger] lok(is, fs, sh, x),
{
    reveal(xg_insns);
    let t = xg_insns(q, fl, true);
    let ft = xgp_f_u();
    assert forall|j: int| 0 <= j < 21 implies #[trigger] is[q + j] == t[j] && fs[q + j] == ft[j] by {
        lemma_at(is, q, t, j);
    }
    lemma_br(q + 1, fl);
    lemma_br(q + 4, b3_pc());
    lemma_br(q + 6, q + 15);
    lemma_br(q + 9, q + 21);
    assert(is[q + 0] == t[0] && is[q + 1] == t[1] && is[q + 2] == t[2] && is[q + 3] == t[3]);
    assert(is[q + 4] == t[4] && is[q + 5] == t[5] && is[q + 6] == t[6] && is[q + 7] == t[7]);
    assert(is[q + 8] == t[8] && is[q + 9] == t[9] && is[q + 10] == t[10]);
    assert(fs[q + 0] == ft[0] && fs[q + 1] == ft[1] && fs[q + 2] == ft[2] && fs[q + 3] == ft[3]);
    assert(fs[q + 4] == ft[4] && fs[q + 5] == ft[5] && fs[q + 6] == ft[6] && fs[q + 7] == ft[7]);
    assert(fs[q + 8] == ft[8] && fs[q + 9] == ft[9] && fs[q + 10] == ft[10] && fs[q + 11] == ft[11]);
    assert(fs[q + 15] == ft[15]);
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
    assert forall|x: int| q <= x < q + 11 implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == q || x == q + 1 || x == q + 2 || x == q + 3 || x == q + 4 || x == q + 5 || x == q + 6 || x == q + 7
            || x == q + 8 || x == q + 9 || x == q + 10);
    }
}

/// [`lemma_xgp_cert`] for the bail form, its last ten words.
#[verifier::spinoff_prover]
proof fn lemma_xgp_cert_u2(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, fl: int)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        at_code(is, q, xg_insns(q, fl, true)),
        at_f(fs, q, xgp_f_u()),
        q + 21 < is.len(),
        fs[q + 21] == ut_out(lp()),
        q + 21 <= fl < is.len(),
    ensures
        forall|x: int| q + 11 <= x < q + 21 ==> #[trigger] lok(is, fs, sh, x),
{
    reveal(xg_insns);
    let t = xg_insns(q, fl, true);
    let ft = xgp_f_u();
    assert forall|j: int| 0 <= j < 21 implies #[trigger] is[q + j] == t[j] && fs[q + j] == ft[j] by {
        lemma_at(is, q, t, j);
    }
    lemma_br(q + 12, q + 19);
    lemma_br(q + 14, q + 21);
    lemma_br(q + 17, q + 21);
    lemma_br(q + 20, b3_pc());
    assert(is[q + 11] == t[11] && is[q + 12] == t[12] && is[q + 13] == t[13] && is[q + 14] == t[14]);
    assert(is[q + 15] == t[15] && is[q + 16] == t[16] && is[q + 17] == t[17] && is[q + 18] == t[18]);
    assert(is[q + 19] == t[19] && is[q + 20] == t[20]);
    assert(fs[q + 11] == ft[11] && fs[q + 12] == ft[12] && fs[q + 13] == ft[13] && fs[q + 14] == ft[14]);
    assert(fs[q + 15] == ft[15] && fs[q + 16] == ft[16] && fs[q + 17] == ft[17] && fs[q + 18] == ft[18]);
    assert(fs[q + 19] == ft[19] && fs[q + 20] == ft[20]);
    assert(lok(is, fs, sh, q + 11));
    assert(lok(is, fs, sh, q + 12));
    assert(lok(is, fs, sh, q + 13));
    assert(lok(is, fs, sh, q + 14));
    assert(lok(is, fs, sh, q + 15));
    assert(lok(is, fs, sh, q + 16));
    assert(lok(is, fs, sh, q + 17));
    assert(lok(is, fs, sh, q + 18));
    assert(lok(is, fs, sh, q + 19));
    assert(lok(is, fs, sh, q + 20));
    assert forall|x: int| q + 11 <= x < q + 21 implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == q + 11 || x == q + 12 || x == q + 13 || x == q + 14 || x == q + 15 || x == q + 16 || x == q + 17
            || x == q + 18 || x == q + 19 || x == q + 20);
    }
}

/// The facts of a loop of the run with the bail class ([`xgr_loop_u`]).
pub(crate) open spec fn xgr_loop_f_u() -> Seq<Facts> {
    seq![lp()] + xgp_f_u() + seq![ut_out(lp()), ut_out(lp())]
}

/// [`lemma_xgr_loop_cert`] for the loop with the bail class
/// ([`xgr_loop_u`]).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_xgr_loop_cert_u(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, h: int, fl: int)
    requires
        lctx(is, fs, sh, l),
        0 <= h,
        at_code(is, h, xgr_loop_u(h, fl)),
        at_f(fs, h, xgr_loop_f_u()),
        h + 24 <= fl < is.len(),
        fs[h + 24] == lp(),
        fs[fl] == hd() || fs[fl] == lp(),
    ensures
        xgr_loop_u(h, fl).len() == 24,
        xgr_loop_f_u().len() == 24,
        forall|x: int| h <= x < h + 24 ==> #[trigger] lok(is, fs, sh, x),
{
    let a = seq![cbx(h, 15, false, h + 24)];
    let m = xg_insns(h + 1, fl, true);
    let b = seq![Insn::SubImm { d: 15, n: 15, imm: 1 }, b_to(h + 23, h)];
    let fa = seq![lp()];
    let fm = xgp_f_u();
    let fb = seq![ut_out(lp()), ut_out(lp())];
    lemma_xg_len(h + 1, fl, true);
    lemma_at_code_split(is, h, a + m, b);
    lemma_at_code_split(is, h, a, m);
    lemma_at_f_split(fs, h, fa + fm, fb);
    lemma_at_f_split(fs, h, fa, fm);
    lemma_at(is, h, a, 0);
    lemma_at(is, h + 22, b, 0);
    lemma_at(is, h + 22, b, 1);
    assert(fs[h + 0] == fa[0]);
    assert(fs[h + 1 + 0] == fm[0]);
    assert(fs[h + 22 + 0] == fb[0] && fs[h + 22 + 1] == fb[1]);
    lemma_br(h, h + 24);
    lemma_br(h + 23, h);
    assert(lok(is, fs, sh, h));
    lemma_xgp_cert_u1(is, fs, sh, l, h + 1, fl);
    lemma_xgp_cert_u2(is, fs, sh, l, h + 1, fl);
    assert(lok(is, fs, sh, h + 22));
    assert(lok(is, fs, sh, h + 23));
    assert forall|x: int| h <= x < h + 24 implies #[trigger] lok(is, fs, sh, x) by {
        if x == h {
        } else if x < h + 22 {
        } else {
            assert(x == h + 22 || x == h + 23);
        }
    }
}

/// The facts of the body ([`xgrep_insns`]) from [`bd`].
#[verifier::opaque]
pub(crate) open spec fn xgrep_f(l: BtLay, mode: RepeatMode) -> Seq<Facts> {
    if l.bail {
        // With the bail class (UTF mode, BT-X-rep-utf, #2319).
        if mode == RepeatMode::Lazy {
            xgrl_f_u(l)
        } else {
            xgrep_f_u(l, mode)
        }
    } else if mode == RepeatMode::Lazy {
        xgrl_f(l)
    } else {
        seq![bd()] + xgr_loop_f() + seq![lp(), lp(), lp()] + xgr_loop_f() + nlr_tail_f(l, mode == RepeatMode::Greedy)
    }
}

/// The facts of a lazy body ([`xgrl_insns`]) from [`bd`]: the loop's,
/// then the counts' load and test, the frame from [`lp`], and the
/// branch on with [`hd`] (`btcert::rep_f`'s lazy shape).
pub(crate) open spec fn xgrl_f(l: BtLay) -> Seq<Facts> {
    seq![bd()] + xgr_loop_f() + seq![lp(), lp()] + push_f(l, lp()) + seq![hd()]
}

/// What the body's proof takes of its layout: [`lctx`]'s, its data words,
/// site and next head ([`rep_pre`]), the code and its facts.
pub(crate) open spec fn xgrep_cpre(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q: int, mode: RepeatMode) -> bool {
    &&& lctx(is, fs, sh, l)
    &&& mode != RepeatMode::Lazy
    &&& !l.bail
    &&& 0 <= k
    &&& at_code(is, q, xgrep_insns(q, l, k, mode))
    &&& at_f(fs, q, xgrep_f(l, mode))
    &&& rep_pre(fs, sh, l, q, xgrep_len(l, mode), l.dw[k], if mode == RepeatMode::Greedy {
        l.site[k]
    } else {
        0
    }, l.heads[k + 2])
}

/// The body's parts at their places, with their facts.
#[verifier::spinoff_prover]
proof fn lemma_xgrep_layout(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q: int, mode: RepeatMode)
    requires
        xgrep_cpre(is, fs, sh, l, k, q, mode),
    ensures
        ({
            let d = l.dw[k] as u32;
            let h2 = xgr_h2(q);
            let done = xgr_done(q);
            let greedy = mode == RepeatMode::Greedy;
            &&& is[q] == (Insn::LdrBlk { t: 15, k: d }) && fs[q] == bd()
            &&& at_code(is, q + 1, xgr_loop(q + 1, l.back)) && at_f(fs, q + 1, xgr_loop_f())
            &&& is[q + 16] == (Insn::Mov { d: 17, s: 2 }) && is[q + 17] == (Insn::AddReg { d: 14, n: 17, m: 15 })
            &&& is[q + 18] == (Insn::LdrBlk { t: 15, k: (d + 1) as u32 })
            &&& fs[q + 16] == lp() && fs[q + 17] == lp() && fs[q + 18] == lp()
            &&& at_code(is, h2, xgr_loop(h2, done)) && at_f(fs, h2, xgr_loop_f())
            &&& at_code(is, done, nlr_tail(done, l, l.site[k], l.heads[k + 2], greedy))
            &&& at_f(fs, done, nlr_tail_f(l, greedy))
            &&& fs[h2] == lp() && fs[done] == lp() && fs[q + 1] == lp()
            &&& nlr_tail_f(l, greedy).len() == nlr_tail_len(l, greedy)
            &&& xgrep_f(l, mode).len() == xgrep_len(l, mode)
        }),
{
    let d = l.dw[k] as u32;
    let h2 = xgr_h2(q);
    let done = xgr_done(q);
    let greedy = mode == RepeatMode::Greedy;
    let a = seq![Insn::LdrBlk { t: 15, k: d }];
    let l1 = xgr_loop(q + 1, l.back);
    let m = nlr_mid(d);
    let l2 = xgr_loop(h2, done);
    let tl = nlr_tail(done, l, l.site[k], l.heads[k + 2], greedy);
    let fa = seq![bd()];
    let fl1 = xgr_loop_f();
    let fm = seq![lp(), lp(), lp()];
    let ft = nlr_tail_f(l, greedy);
    lemma_xgrep_len(q, l, k, mode);
    reveal(xgrep_f);
    super::btrun::lemma_snap_len(0, nv(l));
    assert(xgrep_f(l, mode) == fa + fl1 + fm + fl1 + ft);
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
    lemma_at(is, q + 16, m, 0);
    lemma_at(is, q + 16, m, 1);
    lemma_at(is, q + 16, m, 2);
    assert(fs[q + 16 + 0] == fm[0] && fs[q + 16 + 1] == fm[1] && fs[q + 16 + 2] == fm[2]);
    assert(fs[q + 1 + 0] == fl1[0]);
    assert(fs[h2 + 0] == fl1[0]);
    assert(fs[done + 0] == ft[0]);
}

/// The body's first word, the words between its loops, and a possessive
/// repeat's branch on are certified.
#[verifier::spinoff_prover]
proof fn lemma_xgrep_cert_mid(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q: int, mode: RepeatMode)
    requires
        xgrep_cpre(is, fs, sh, l, k, q, mode),
    ensures
        lok(is, fs, sh, q),
        forall|x: int| q + 16 <= x < xgr_h2(q) ==> #[trigger] lok(is, fs, sh, x),
        mode != RepeatMode::Greedy ==> lok(is, fs, sh, xgr_done(q)),
{
    let done = xgr_done(q);
    lemma_xgrep_layout(is, fs, sh, l, k, q, mode);
    lemma_xgrep_len(q, l, k, mode);
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 16));
    assert(lok(is, fs, sh, q + 17));
    assert(lok(is, fs, sh, q + 18));
    assert forall|x: int| q + 16 <= x < xgr_h2(q) implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == q + 16 || x == q + 17 || x == q + 18);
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
proof fn lemma_xgrep_cert_push(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q: int)
    requires
        xgrep_cpre(is, fs, sh, l, k, q, RepeatMode::Greedy),
    ensures
        forall|x: int| xgr_done(q) <= x < q + xgrep_len(l, RepeatMode::Greedy) ==> #[trigger] lok(is, fs, sh, x),
{
    let done = xgr_done(q);
    let st = l.site[k];
    let nh = l.heads[k + 2];
    let nx = done + 2 + push_len(l);
    lemma_xgrep_layout(is, fs, sh, l, k, q, RepeatMode::Greedy);
    lemma_xgrep_len(q, l, k, RepeatMode::Greedy);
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
    assert forall|x: int| done <= x < q + xgrep_len(l, RepeatMode::Greedy) implies #[trigger] lok(is, fs, sh, x) by {
        if x < done + 2 {
            assert(x == done || x == done + 1);
        } else if x < nx {
        } else {
            assert(x == nx);
        }
    }
}

/// The body of a greedy or possessive `RepeatOne` over `\X` at `q` from
/// [`bd`] is certified (JS1, JS2): every word in the profile, in bounds
/// under its facts, keeping them along each edge; its two back edges are
/// taken only after a cluster moved the position on.
pub(crate) proof fn lemma_xgrep_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q: int, mode: RepeatMode)
    requires
        xgrep_cpre(is, fs, sh, l, k, q, mode),
    ensures
        xgrep_f(l, mode).len() == xgrep_insns(q, l, k, mode).len(),
        forall|x: int| q <= x < q + xgrep_insns(q, l, k, mode).len() ==> #[trigger] lok(is, fs, sh, x),
{
    let h2 = xgr_h2(q);
    let done = xgr_done(q);
    lemma_xgrep_layout(is, fs, sh, l, k, q, mode);
    lemma_xgrep_len(q, l, k, mode);
    lemma_xgr_loop_cert(is, fs, sh, l, q + 1, l.back);
    lemma_xgr_loop_cert(is, fs, sh, l, h2, done);
    lemma_xgrep_cert_mid(is, fs, sh, l, k, q, mode);
    if mode == RepeatMode::Greedy {
        lemma_xgrep_cert_push(is, fs, sh, l, k, q);
    }
    assert forall|x: int| q <= x < q + xgrep_insns(q, l, k, mode).len() implies #[trigger] lok(is, fs, sh, x) by {
        if x == q {
        } else if x < q + 16 {
        } else if x < h2 {
        } else if x < done {
        } else {
        }
    }
}

// ---- JS1 and JS2: the resume's facts ----

/// The give-back's facts ([`xgr_give`]) from [`bd`]: `btnlrep::nlr_give_f`'s,
/// with the window floor's tests in the facts of the words around them.
pub(crate) open spec fn xgr_give_f() -> Seq<Facts> {
    let n = Facts { nz: true, ..bd() };
    let lt = Facts { lt: true, ..bd() };
    let g = Facts { lt: true, nz: true, ..bd() };
    let g9 = Facts { b9: true, ..g };
    let h9 = Facts { lt: true, b9: true, ..bd() };
    seq![
        bd(), fx2f(bd()), n, n, fx2f(n), n, lt, fx2f(lt), g, g9, g9, g9, g9, fx2f(g9), g9, h9, h9, h9, h9, bd(), fx2f(bd()),
    ]
}

/// The greedy resume's facts ([`xgrg_res_insns`]) from [`rs`].
pub(crate) open spec fn xgrg_res_f(l: BtLay) -> Seq<Facts> {
    chg_f(1, rs()) + xgr_give_f() + push_f(l, bd()) + seq![rs()]
}

/// The resume's facts ([`xgrep_res_insns`]) by its mode.
pub(crate) open spec fn xgrep_res_f(p: Program<u8>, l: BtLay, k: int) -> Seq<Facts> {
    xgrep_res_f_of(p.insts@[k], l, k)
}

/// [`xgrep_res_f`] of the repeat `inst` at `k`.
#[verifier::opaque]
pub(crate) open spec fn xgrep_res_f_of(inst: Inst, l: BtLay, k: int) -> Seq<Facts> {
    let (min, max, mode) = rep_args(inst);
    if mode == RepeatMode::Lazy {
        if l.bail {
            xgrl_res_f_u(l, max != u32::MAX)
        } else {
            xgrl_res_f(l, max != u32::MAX)
        }
    } else if l.bail {
        xgrg_res_f_u(l)
    } else {
        xgrg_res_f(l)
    }
}

/// The give-back at `q` is certified.
#[verifier::spinoff_prover]
proof fn lemma_xgr_give_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, cont: int)
    requires
        lctx(is, fs, sh, l),
        8 <= q && q + 21 < cont < is.len(),
        at_code(is, q, xgr_give(q, cont)),
        at_f(fs, q, xgr_give_f()),
        fs[q + 21] == bd() && fs[cont] == rs(),
    ensures
        forall|x: int| q <= x < q + 21 ==> #[trigger] lok(is, fs, sh, x),
{
    let t = xgr_give(q, cont);
    let ft = xgr_give_f();
    lemma_br(q + 1, bail_pc());
    lemma_br(q + 4, bail_pc());
    lemma_br(q + 7, cont);
    lemma_br(q + 10, q + 19);
    lemma_br(q + 13, q + 19);
    lemma_br(q + 17, q + 19);
    lemma_br(q + 20, cont);
    assert forall|j: int| 0 <= j < 21 implies is[q + j] == t[j] && fs[q + j] == ft[j] by {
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
    assert(lok(is, fs, sh, q + 15));
    assert(lok(is, fs, sh, q + 16));
    assert(lok(is, fs, sh, q + 17));
    assert(lok(is, fs, sh, q + 18));
    assert(lok(is, fs, sh, q + 19));
    assert(lok(is, fs, sh, q + 20));
    assert forall|x: int| q <= x < q + 21 implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == q || x == q + 1 || x == q + 2 || x == q + 3 || x == q + 4 || x == q + 5 || x == q + 6 || x == q + 7
            || x == q + 8 || x == q + 9 || x == q + 10 || x == q + 11 || x == q + 12 || x == q + 13 || x == q + 14
            || x == q + 15 || x == q + 16 || x == q + 17 || x == q + 18 || x == q + 19 || x == q + 20);
    }
}

/// The give-back's facts with the bail class ([`xgr_give_u`]) from
/// [`bd`]: [`xgr_give_f`]'s, each unit's load from the position below
/// the end and kept a byte through its 0x80 test.
pub(crate) open spec fn xgr_give_f_u() -> Seq<Facts> {
    let n = Facts { nz: true, ..bd() };
    let lt = Facts { lt: true, ..bd() };
    let g = Facts { lt: true, nz: true, ..bd() };
    let g9 = Facts { b9: true, ..g };
    let h9 = Facts { lt: true, b9: true, ..bd() };
    seq![
        bd(), fx2f(bd()), n, n, fx2f(n), n, lt, h9, h9, h9, fx2f(h9), g9, fx2f(g9), g9, g9,
        g9, h9, h9, h9, h9, h9, h9, g9, h9, h9, h9, h9, bd(), fx2f(bd()),
    ]
}

/// The give-back with the bail class at `q` is certified, its first
/// fifteen words.
#[verifier::spinoff_prover]
proof fn lemma_xgr_give_cert_u1(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, cont: int)
    requires
        lctx(is, fs, sh, l),
        8 <= q && q + 29 < cont < is.len(),
        at_code(is, q, xgr_give_u(q, cont)),
        at_f(fs, q, xgr_give_f_u()),
        fs[q + 29] == bd() && fs[cont] == rs(),
    ensures
        forall|x: int| q <= x < q + 15 ==> #[trigger] lok(is, fs, sh, x),
{
    let t = xgr_give_u(q, cont);
    let ft = xgr_give_f_u();
    lemma_br(q + 1, bail_pc());
    lemma_br(q + 4, bail_pc());
    lemma_br(q + 8, b3_pc());
    lemma_br(q + 10, cont);
    lemma_br(q + 12, q + 27);
    lemma_br(q + 14, q + 22);
    assert forall|j: int| 0 <= j < 29 implies is[q + j] == t[j] && fs[q + j] == ft[j] by {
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

/// The give-back with the bail class at `q` is certified, its last
/// fourteen words.
#[verifier::spinoff_prover]
proof fn lemma_xgr_give_cert_u2(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, cont: int)
    requires
        lctx(is, fs, sh, l),
        8 <= q && q + 29 < cont < is.len(),
        at_code(is, q, xgr_give_u(q, cont)),
        at_f(fs, q, xgr_give_f_u()),
        fs[q + 29] == bd() && fs[cont] == rs(),
    ensures
        forall|x: int| q + 15 <= x < q + 29 ==> #[trigger] lok(is, fs, sh, x),
{
    let t = xgr_give_u(q, cont);
    let ft = xgr_give_f_u();
    lemma_br(q + 18, b3_pc());
    lemma_br(q + 20, q + 27);
    lemma_br(q + 21, q + 26);
    lemma_br(q + 25, b3_pc());
    lemma_br(q + 28, cont);
    assert forall|j: int| 0 <= j < 29 implies is[q + j] == t[j] && fs[q + j] == ft[j] by {
        lemma_at(is, q, t, j);
    }
    assert(lok(is, fs, sh, q + 15));
    assert(lok(is, fs, sh, q + 16));
    assert(lok(is, fs, sh, q + 17));
    assert(lok(is, fs, sh, q + 18));
    assert(lok(is, fs, sh, q + 19));
    assert(lok(is, fs, sh, q + 20));
    assert(lok(is, fs, sh, q + 21));
    assert(lok(is, fs, sh, q + 22));
    assert(lok(is, fs, sh, q + 23));
    assert(lok(is, fs, sh, q + 24));
    assert(lok(is, fs, sh, q + 25));
    assert(lok(is, fs, sh, q + 26));
    assert(lok(is, fs, sh, q + 27));
    assert(lok(is, fs, sh, q + 28));
    assert forall|x: int| q + 15 <= x < q + 29 implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == q + 15 || x == q + 16 || x == q + 17 || x == q + 18 || x == q + 19 || x == q + 20 || x == q + 21
            || x == q + 22 || x == q + 23 || x == q + 24 || x == q + 25 || x == q + 26 || x == q + 27 || x == q + 28);
    }
}

/// What the resume's proof takes: [`lctx`]'s, its place past the
/// backtrack routine, its site, the code and its facts, and its
/// continuation's head with [`hd`].
pub(crate) open spec fn xgrep_res_cpre(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q0: int) -> bool {
    &&& lctx(is, fs, sh, l)
    &&& l.back < q0
    &&& 0 <= l.site[k] < 0x400
    &&& at_code(is, q0, xgrg_res_insns(q0, l, k))
    &&& at_f(fs, q0, xgrg_res_f(l))
    &&& q0 + xgrg_res_len(l) <= is.len()
    &&& 0 <= l.heads[k + 2] < is.len()
    &&& fs[l.heads[k + 2]] == hd()
}

/// The resume template of a greedy `RepeatOne` over `\X` at `q0` is
/// certified (JS1, JS2): its charge pays for the position's moves back
/// and for the branch on.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_xgrep_res_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q0: int)
    requires
        xgrep_res_cpre(is, fs, sh, l, k, q0),
    ensures
        xgrg_res_f(l).len() == xgrg_res_insns(q0, l, k).len(),
        xgrg_res_f(l)[0] == rs(),
        forall|x: int| q0 <= x < q0 + xgrg_res_insns(q0, l, k).len() ==> #[trigger] lok(is, fs, sh, x),
{
    let q = q0 + 2;
    let cont = q + 21 + push_len(l);
    let st = l.site[k];
    let nh = l.heads[k + 2];
    lemma_xgrg_res_len(q0, l, k);
    let ch = chg_insns(q0, 1);
    let gv = xgr_give(q, cont);
    let pu = push_insns(q + 21, st, l);
    let e = seq![b_to(cont, nh)];
    let fch = chg_f(1, rs());
    let fg = xgr_give_f();
    let fp = push_f(l, bd());
    let fe = seq![rs()];
    lemma_at_code_split(is, q0, ch + gv + pu, e);
    lemma_at_code_split(is, q0, ch + gv, pu);
    lemma_at_code_split(is, q0, ch, gv);
    lemma_at_f_split(fs, q0, fch + fg + fp, fe);
    lemma_at_f_split(fs, q0, fch + fg, fp);
    lemma_at_f_split(fs, q0, fch, fg);
    assert(fs[q + 0] == fg[0]);
    assert(fs[q + 21 + 0] == fp[0]);
    assert(fs[cont + 0] == fe[0]);
    super::btcert::lemma_chg(is, fs, sh, l, q0, 1, rs());
    lemma_xgr_give_cert(is, fs, sh, l, q, cont);
    super::btcert::lemma_push(is, fs, sh, l, q + 21, st, bd());
    lemma_at(is, cont, e, 0);
    lemma_b_hd(is, fs, sh, l, cont, nh, rs());
    assert forall|x: int| q0 <= x < q0 + xgrg_res_insns(q0, l, k).len() implies #[trigger] lok(is, fs, sh, x) by {
        if x < q {
        } else if x < q + 21 {
        } else if x < cont {
        } else {
            assert(x == cont);
        }
    }
}

// ---- JS1 and JS2: the lazy form's facts ----

/// What a lazy body's proof takes of its layout: [`lctx`]'s, its data
/// words, site and next head ([`rep_pre`]), the code and its facts.
pub(crate) open spec fn xgrl_cpre(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q: int) -> bool {
    &&& lctx(is, fs, sh, l)
    &&& 0 <= k
    &&& at_code(is, q, xgrl_insns(q, l, k))
    &&& at_f(fs, q, xgrl_f(l))
    &&& rep_pre(fs, sh, l, q, xgrl_len(l), l.dw[k], l.site[k], l.heads[k + 2])
}

/// The body of a lazy `RepeatOne` over `\X` at `q` from [`bd`] is
/// certified (JS1, JS2): its loop's back edge is taken only after a
/// cluster moved the position on, and the rest goes forward.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_xgrl_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q: int)
    requires
        xgrl_cpre(is, fs, sh, l, k, q),
    ensures
        xgrl_f(l).len() == xgrl_insns(q, l, k).len(),
        forall|x: int| q <= x < q + xgrl_insns(q, l, k).len() ==> #[trigger] lok(is, fs, sh, x),
{
    let d = l.dw[k] as u32;
    let nx = xgrl_nx(q, l);
    let st = l.site[k];
    let nh = l.heads[k + 2];
    lemma_xgrl_len(q, l, k);
    super::btrun::lemma_snap_len(0, nv(l));
    let a0 = seq![Insn::LdrBlk { t: 15, k: d }];
    let l1 = xgr_loop(q + 1, l.back);
    let m = seq![Insn::LdrBlk { t: 14, k: (d + 1) as u32 }, cbx(q + 17, 14, false, nx)];
    let pp = push_insns(xgrl_pp(q), st, l);
    let z = seq![b_to(nx, nh)];
    let fa = seq![bd()];
    let fl1 = xgr_loop_f();
    let fm = seq![lp(), lp()];
    let fp = push_f(l, lp());
    let fz = seq![hd()];
    assert(xgrl_f(l) == fa + fl1 + fm + fp + fz);
    lemma_at_code_split(is, q, a0 + l1 + m + pp, z);
    lemma_at_code_split(is, q, a0 + l1 + m, pp);
    lemma_at_code_split(is, q, a0 + l1, m);
    lemma_at_code_split(is, q, a0, l1);
    lemma_at_f_split(fs, q, fa + fl1 + fm + fp, fz);
    lemma_at_f_split(fs, q, fa + fl1 + fm, fp);
    lemma_at_f_split(fs, q, fa + fl1, fm);
    lemma_at_f_split(fs, q, fa, fl1);
    lemma_at(is, q, a0, 0);
    lemma_at(is, q + 16, m, 0);
    lemma_at(is, q + 16, m, 1);
    lemma_at(is, nx, z, 0);
    assert(fs[q + 0] == fa[0]);
    assert(fs[q + 1 + 0] == fl1[0]);
    assert(fs[q + 16 + 0] == fm[0] && fs[q + 16 + 1] == fm[1]);
    assert(fs[xgrl_pp(q) + 0] == fp[0]);
    assert(fs[nx + 0] == fz[0]);
    assert(lok(is, fs, sh, q));
    lemma_xgr_loop_cert(is, fs, sh, l, q + 1, l.back);
    assert(lok(is, fs, sh, q + 16));
    lemma_br(q + 17, nx);
    assert(lok(is, fs, sh, q + 17));
    super::btcert::lemma_push(is, fs, sh, l, xgrl_pp(q), st, lp());
    lemma_b_hd(is, fs, sh, l, nx, nh, hd());
    assert forall|x: int| q <= x < q + xgrl_insns(q, l, k).len() implies #[trigger] lok(is, fs, sh, x) by {
        if x == q {
        } else if x < q + 16 {
        } else if x < xgrl_pp(q) {
            assert(x == q + 16 || x == q + 17);
        } else if x < nx {
        } else {
            assert(x == nx);
        }
    }
}

/// The lone template (outside UTF mode) at `q` past the backtrack
/// routine, its facts from [`bd`] (`btxg::xg_f`): certified as
/// `btxg::lemma_xg_cert` certifies it before the routine; its branch back
/// to the routine is taken with the credit fallen.
#[verifier::spinoff_prover]
proof fn lemma_xgl_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        lctx(is, fs, sh, l),
        8 <= q,
        at_code(is, q, xg_insns(q, l.back, false)),
        at_f(fs, q, super::btxg::xg_f(false)),
        q + 12 < is.len(),
        sub(fs[q + 12], bd()),
    ensures
        forall|x: int| q <= x < q + 12 ==> #[trigger] lok(is, fs, sh, x),
{
    reveal(xg_insns);
    reveal(super::btxg::xg_f);
    let t = xg_insns(q, l.back, false);
    let ft = super::btxg::xg_f(false);
    assert forall|j: int| 0 <= j < 12 implies #[trigger] is[q + j] == t[j] && fs[q + j] == ft[j] by {
        lemma_at(is, q, t, j);
    }
    lemma_br(q + 1, l.back);
    lemma_br(q + 4, q + 11);
    lemma_br(q + 7, q + 12);
    lemma_br(q + 10, q + 12);
    assert(is[q + 0] == t[0] && is[q + 1] == t[1] && is[q + 2] == t[2] && is[q + 3] == t[3]);
    assert(is[q + 4] == t[4] && is[q + 5] == t[5] && is[q + 6] == t[6] && is[q + 7] == t[7]);
    assert(is[q + 8] == t[8] && is[q + 9] == t[9] && is[q + 10] == t[10] && is[q + 11] == t[11]);
    assert(fs[q + 0] == ft[0] && fs[q + 1] == ft[1] && fs[q + 2] == ft[2] && fs[q + 3] == ft[3]);
    assert(fs[q + 4] == ft[4] && fs[q + 5] == ft[5] && fs[q + 6] == ft[6] && fs[q + 7] == ft[7]);
    assert(fs[q + 8] == ft[8] && fs[q + 9] == ft[9] && fs[q + 10] == ft[10] && fs[q + 11] == ft[11]);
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
    assert forall|x: int| q <= x < q + 12 implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == q || x == q + 1 || x == q + 2 || x == q + 3 || x == q + 4 || x == q + 5 || x == q + 6 || x == q + 7
            || x == q + 8 || x == q + 9 || x == q + 10 || x == q + 11);
    }
}

/// A lazy resume's facts ([`xgrl_res_insns`]) from [`rs`]: the charge's,
/// the counts' test from [`bd`], the lone template's (`btxg::xg_f`), the
/// count down's, the frame from [`bd`], the branch on.
pub(crate) open spec fn xgrl_res_f(l: BtLay, bounded: bool) -> Seq<Facts> {
    chg_f(1, rs()) + seq![bd()] + super::btxg::xg_f(false) + (if bounded {
        seq![bd(), bd()]
    } else {
        seq![]
    }) + push_f(l, bd()) + seq![rs()]
}

/// The resume template of a lazy `RepeatOne` over `\X` at `q0` is
/// certified (JS1, JS2): its charge pays for the cluster it moves on by
/// and for the branch on.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_xgrl_res_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q0: int, bounded: bool)
    requires
        lctx(is, fs, sh, l),
        l.back < q0,
        0 <= l.site[k] < 0x400,
        at_code(is, q0, xgrl_res_insns(q0, l, k, bounded)),
        at_f(fs, q0, xgrl_res_f(l, bounded)),
        q0 + xgrl_res_len(l, bounded) <= is.len(),
        0 <= l.heads[k + 2] < is.len(),
        fs[l.heads[k + 2]] == hd(),
    ensures
        xgrl_res_f(l, bounded).len() == xgrl_res_insns(q0, l, k, bounded).len(),
        xgrl_res_f(l, bounded)[0] == rs(),
        forall|x: int| q0 <= x < q0 + xgrl_res_insns(q0, l, k, bounded).len() ==> #[trigger] lok(is, fs, sh, x),
{
    let q = q0 + 2;
    let p0 = xgrl_p0(q0, bounded);
    let cont = p0 + push_len(l);
    let st = l.site[k];
    let nh = l.heads[k + 2];
    lemma_xgrl_res_len(q0, l, k, bounded);
    super::btxg::lemma_xg_f(false);
    super::btrun::lemma_snap_len(0, nv(l));
    let ch = chg_insns(q0, 1);
    let h = seq![cbx(q, 14, false, bail_pc())];
    let u = xg_insns(q + 1, l.back, false);
    let n = xgrl_cnt(q + 13, bounded, cont);
    let pu = push_insns(p0, st, l);
    let e = seq![b_to(cont, nh)];
    let fch = chg_f(1, rs());
    let fh = seq![bd()];
    let fu_ = super::btxg::xg_f(false);
    let fnn = if bounded {
        seq![bd(), bd()]
    } else {
        seq![]
    };
    let fp = push_f(l, bd());
    let fe = seq![rs()];
    assert(xgrl_res_f(l, bounded) == fch + fh + fu_ + fnn + fp + fe);
    lemma_at_code_split(is, q0, ch + h + u + n + pu, e);
    lemma_at_code_split(is, q0, ch + h + u + n, pu);
    lemma_at_code_split(is, q0, ch + h + u, n);
    lemma_at_code_split(is, q0, ch + h, u);
    lemma_at_code_split(is, q0, ch, h);
    lemma_at_f_split(fs, q0, fch + fh + fu_ + fnn + fp, fe);
    lemma_at_f_split(fs, q0, fch + fh + fu_ + fnn, fp);
    lemma_at_f_split(fs, q0, fch + fh + fu_, fnn);
    lemma_at_f_split(fs, q0, fch + fh, fu_);
    lemma_at_f_split(fs, q0, fch, fh);
    assert(fs[q + 0] == fh[0]);
    assert(fs[q + 1 + 0] == fu_[0]);
    assert(fs[p0 + 0] == fp[0]);
    assert(fs[cont + 0] == fe[0]);
    super::btcert::lemma_chg(is, fs, sh, l, q0, 1, rs());
    lemma_at(is, q, h, 0);
    lemma_br(q, bail_pc());
    assert(lok(is, fs, sh, q));
    lemma_xgl_cert(is, fs, sh, l, q + 1);
    if bounded {
        lemma_at(is, q + 13, n, 0);
        lemma_at(is, q + 13, n, 1);
        assert(fs[q + 13 + 0] == fnn[0] && fs[q + 13 + 1] == fnn[1]);
        lemma_br(q + 14, cont);
        assert(lok(is, fs, sh, q + 13));
        assert(lok(is, fs, sh, q + 14));
    }
    super::btcert::lemma_push(is, fs, sh, l, p0, st, bd());
    lemma_at(is, cont, e, 0);
    lemma_b_hd(is, fs, sh, l, cont, nh, rs());
    assert forall|x: int| q0 <= x < q0 + xgrl_res_insns(q0, l, k, bounded).len() implies #[trigger] lok(is, fs, sh, x) by {
        if x < q {
        } else if x == q {
        } else if x < q + 13 {
        } else if x < p0 {
            assert(bounded && (x == q + 13 || x == q + 14));
        } else if x < cont {
        } else {
            assert(x == cont);
        }
    }
}

// ---- JS1 and JS2 with the bail class (UTF mode, BT-X-rep-utf, #2319) ----

/// The facts of the body with the bail class ([`xgrep_insns_u`]) from
/// [`bd`]: [`xgrep_f`]'s with [`xgr_loop_f_u`] for its loops.
pub(crate) open spec fn xgrep_f_u(l: BtLay, mode: RepeatMode) -> Seq<Facts> {
    seq![bd()] + xgr_loop_f_u() + seq![lp(), lp(), lp()] + xgr_loop_f_u() + nlr_tail_f(l, mode == RepeatMode::Greedy)
}

/// What the body's proof with the bail class takes: [`xgrep_cpre`]'s with
/// [`xgrep_insns_u`] and [`xgrep_f_u`].
pub(crate) open spec fn xgrep_cpre_u(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q: int, mode: RepeatMode) -> bool {
    &&& lctx(is, fs, sh, l)
    &&& mode != RepeatMode::Lazy
    &&& 0 <= k
    &&& at_code(is, q, xgrep_insns_u(q, l, k, mode))
    &&& at_f(fs, q, xgrep_f_u(l, mode))
    &&& rep_pre(fs, sh, l, q, 52 + nlr_tail_len(l, mode == RepeatMode::Greedy), l.dw[k], if mode == RepeatMode::Greedy {
        l.site[k]
    } else {
        0
    }, l.heads[k + 2])
}

/// The bail form's parts at their places, with their facts.
#[verifier::spinoff_prover]
proof fn lemma_xgrep_layout_u(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q: int, mode: RepeatMode)
    requires
        xgrep_cpre_u(is, fs, sh, l, k, q, mode),
    ensures
        ({
            let d = l.dw[k] as u32;
            let h2 = xgru_h2(q);
            let done = xgru_done(q);
            let greedy = mode == RepeatMode::Greedy;
            &&& is[q] == (Insn::LdrBlk { t: 15, k: d }) && fs[q] == bd()
            &&& at_code(is, q + 1, xgr_loop_u(q + 1, l.back)) && at_f(fs, q + 1, xgr_loop_f_u())
            &&& is[q + 25] == (Insn::Mov { d: 17, s: 2 }) && is[q + 26] == (Insn::AddReg { d: 14, n: 17, m: 15 })
            &&& is[q + 27] == (Insn::LdrBlk { t: 15, k: (d + 1) as u32 })
            &&& fs[q + 25] == lp() && fs[q + 26] == lp() && fs[q + 27] == lp()
            &&& at_code(is, h2, xgr_loop_u(h2, done)) && at_f(fs, h2, xgr_loop_f_u())
            &&& at_code(is, done, nlr_tail(done, l, l.site[k], l.heads[k + 2], greedy))
            &&& at_f(fs, done, nlr_tail_f(l, greedy))
            &&& fs[h2] == lp() && fs[done] == lp() && fs[q + 1] == lp()
            &&& nlr_tail_f(l, greedy).len() == nlr_tail_len(l, greedy)
            &&& xgrep_f_u(l, mode).len() == 52 + nlr_tail_len(l, greedy)
            &&& xgrep_insns_u(q, l, k, mode).len() == 52 + nlr_tail_len(l, greedy)
        }),
{
    let d = l.dw[k] as u32;
    let h2 = xgru_h2(q);
    let done = xgru_done(q);
    let greedy = mode == RepeatMode::Greedy;
    let a = seq![Insn::LdrBlk { t: 15, k: d }];
    let l1 = xgr_loop_u(q + 1, l.back);
    let m = nlr_mid(d);
    let l2 = xgr_loop_u(h2, done);
    let tl = nlr_tail(done, l, l.site[k], l.heads[k + 2], greedy);
    let fa = seq![bd()];
    let fl1 = xgr_loop_f_u();
    let fm = seq![lp(), lp(), lp()];
    let ft = nlr_tail_f(l, greedy);
    lemma_xgrep_len_u(q, l, k, mode);
    reveal(xgrep_insns_u);
    super::btrun::lemma_snap_len(0, nv(l));
    assert(xgrep_insns_u(q, l, k, mode) == a + l1 + m + l2 + tl);
    assert(xgrep_f_u(l, mode) == fa + fl1 + fm + fl1 + ft);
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
    lemma_at(is, q + 25, m, 0);
    lemma_at(is, q + 25, m, 1);
    lemma_at(is, q + 25, m, 2);
    assert(fs[q + 25 + 0] == fm[0] && fs[q + 25 + 1] == fm[1] && fs[q + 25 + 2] == fm[2]);
    assert(fs[q + 1 + 0] == fl1[0]);
    assert(fs[h2 + 0] == fl1[0]);
    assert(fs[done + 0] == ft[0]);
}

/// The bail form's first word, the words between its loops, and a
/// possessive repeat's branch on are certified.
#[verifier::spinoff_prover]
proof fn lemma_xgrep_cert_mid_u(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q: int, mode: RepeatMode)
    requires
        xgrep_cpre_u(is, fs, sh, l, k, q, mode),
    ensures
        lok(is, fs, sh, q),
        forall|x: int| q + 25 <= x < xgru_h2(q) ==> #[trigger] lok(is, fs, sh, x),
        mode != RepeatMode::Greedy ==> lok(is, fs, sh, xgru_done(q)),
{
    let done = xgru_done(q);
    lemma_xgrep_layout_u(is, fs, sh, l, k, q, mode);
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 25));
    assert(lok(is, fs, sh, q + 26));
    assert(lok(is, fs, sh, q + 27));
    assert forall|x: int| q + 25 <= x < xgru_h2(q) implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == q + 25 || x == q + 26 || x == q + 27);
    }
    if mode != RepeatMode::Greedy {
        let tl = nlr_tail(done, l, l.site[k], l.heads[k + 2], false);
        lemma_at(is, done, tl, 0);
        assert(fs[done + 0] == nlr_tail_f(l, false)[0]);
        lemma_br(done, l.heads[k + 2]);
        assert(lok(is, fs, sh, done));
    }
}

/// A greedy repeat's words after its run, with the bail class, are
/// certified.
#[verifier::spinoff_prover]
proof fn lemma_xgrep_cert_push_u(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q: int)
    requires
        xgrep_cpre_u(is, fs, sh, l, k, q, RepeatMode::Greedy),
    ensures
        forall|x: int| xgru_done(q) <= x < q + 52 + nlr_tail_len(l, true) ==> #[trigger] lok(is, fs, sh, x),
{
    let done = xgru_done(q);
    let st = l.site[k];
    let nh = l.heads[k + 2];
    let nx = done + 2 + push_len(l);
    lemma_xgrep_layout_u(is, fs, sh, l, k, q, RepeatMode::Greedy);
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
    assert forall|x: int| done <= x < q + 52 + nlr_tail_len(l, true) implies #[trigger] lok(is, fs, sh, x) by {
        if x < done + 2 {
            assert(x == done || x == done + 1);
        } else if x < nx {
        } else {
            assert(x == nx);
        }
    }
}

/// The body of a greedy or possessive `RepeatOne` over `\X` with the bail
/// class at `q` from [`bd`] is certified (JS1, JS2), as
/// [`lemma_xgrep_cert`] certifies it outside UTF mode.
pub(crate) proof fn lemma_xgrep_cert_u(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q: int, mode: RepeatMode)
    requires
        xgrep_cpre_u(is, fs, sh, l, k, q, mode),
    ensures
        xgrep_f_u(l, mode).len() == xgrep_insns_u(q, l, k, mode).len(),
        forall|x: int| q <= x < q + xgrep_insns_u(q, l, k, mode).len() ==> #[trigger] lok(is, fs, sh, x),
{
    let h2 = xgru_h2(q);
    let done = xgru_done(q);
    lemma_xgrep_layout_u(is, fs, sh, l, k, q, mode);
    lemma_xgr_loop_cert_u(is, fs, sh, l, q + 1, l.back);
    lemma_xgr_loop_cert_u(is, fs, sh, l, h2, done);
    lemma_xgrep_cert_mid_u(is, fs, sh, l, k, q, mode);
    if mode == RepeatMode::Greedy {
        lemma_xgrep_cert_push_u(is, fs, sh, l, k, q);
    }
    assert forall|x: int| q <= x < q + xgrep_insns_u(q, l, k, mode).len() implies #[trigger] lok(is, fs, sh, x) by {
        if x == q {
        } else if x < q + 25 {
        } else if x < h2 {
        } else if x < done {
        } else {
        }
    }
}

/// The facts of a lazy body with the bail class ([`xgrl_insns_u`]):
/// [`xgrl_f`]'s with [`xgr_loop_f_u`].
pub(crate) open spec fn xgrl_f_u(l: BtLay) -> Seq<Facts> {
    seq![bd()] + xgr_loop_f_u() + seq![lp(), lp()] + push_f(l, lp()) + seq![hd()]
}

/// The body of a lazy `RepeatOne` over `\X` with the bail class at `q`
/// from [`bd`] is certified (JS1, JS2), as [`lemma_xgrl_cert`] certifies
/// it outside UTF mode.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_xgrl_cert_u(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q: int)
    requires
        lctx(is, fs, sh, l),
        0 <= k,
        at_code(is, q, xgrl_insns_u(q, l, k)),
        at_f(fs, q, xgrl_f_u(l)),
        rep_pre(fs, sh, l, q, xgrl_len_u(l), l.dw[k], l.site[k], l.heads[k + 2]),
    ensures
        xgrl_f_u(l).len() == xgrl_insns_u(q, l, k).len(),
        forall|x: int| q <= x < q + xgrl_insns_u(q, l, k).len() ==> #[trigger] lok(is, fs, sh, x),
{
    let d = l.dw[k] as u32;
    let nx = xgrl_nx_u(q, l);
    let st = l.site[k];
    let nh = l.heads[k + 2];
    lemma_xgrl_len_u(q, l, k);
    super::btrun::lemma_snap_len(0, nv(l));
    let a0 = seq![Insn::LdrBlk { t: 15, k: d }];
    let l1 = xgr_loop_u(q + 1, l.back);
    let m = seq![Insn::LdrBlk { t: 14, k: (d + 1) as u32 }, cbx(q + 26, 14, false, nx)];
    let pp = push_insns(q + 27, st, l);
    let z = seq![b_to(nx, nh)];
    let fa = seq![bd()];
    let fl1 = xgr_loop_f_u();
    let fm = seq![lp(), lp()];
    let fp = push_f(l, lp());
    let fz = seq![hd()];
    assert(xgrl_f_u(l) == fa + fl1 + fm + fp + fz);
    assert(xgrl_insns_u(q, l, k) == a0 + l1 + m + pp + z);
    lemma_at_code_split(is, q, a0 + l1 + m + pp, z);
    lemma_at_code_split(is, q, a0 + l1 + m, pp);
    lemma_at_code_split(is, q, a0 + l1, m);
    lemma_at_code_split(is, q, a0, l1);
    lemma_at_f_split(fs, q, fa + fl1 + fm + fp, fz);
    lemma_at_f_split(fs, q, fa + fl1 + fm, fp);
    lemma_at_f_split(fs, q, fa + fl1, fm);
    lemma_at_f_split(fs, q, fa, fl1);
    lemma_at(is, q, a0, 0);
    lemma_at(is, q + 25, m, 0);
    lemma_at(is, q + 25, m, 1);
    lemma_at(is, nx, z, 0);
    assert(fs[q + 0] == fa[0]);
    assert(fs[q + 1 + 0] == fl1[0]);
    assert(fs[q + 25 + 0] == fm[0] && fs[q + 25 + 1] == fm[1]);
    assert(fs[q + 27 + 0] == fp[0]);
    assert(fs[nx + 0] == fz[0]);
    assert(lok(is, fs, sh, q));
    lemma_xgr_loop_cert_u(is, fs, sh, l, q + 1, l.back);
    assert(lok(is, fs, sh, q + 25));
    lemma_br(q + 26, nx);
    assert(lok(is, fs, sh, q + 26));
    super::btcert::lemma_push(is, fs, sh, l, q + 27, st, lp());
    lemma_b_hd(is, fs, sh, l, nx, nh, hd());
    assert forall|x: int| q <= x < q + xgrl_insns_u(q, l, k).len() implies #[trigger] lok(is, fs, sh, x) by {
        if x == q {
        } else if x < q + 25 {
        } else if x < q + 27 {
            assert(x == q + 25 || x == q + 26);
        } else if x < nx {
        } else {
            assert(x == nx);
        }
    }
}

/// The greedy resume's facts with the bail class ([`xgrg_res_insns_u`])
/// from [`rs`].
pub(crate) open spec fn xgrg_res_f_u(l: BtLay) -> Seq<Facts> {
    chg_f(1, rs()) + xgr_give_f_u() + push_f(l, bd()) + seq![rs()]
}

/// The resume template of a greedy `RepeatOne` over `\X` with the bail
/// class at `q0` is certified (JS1, JS2), as [`lemma_xgrep_res_cert`]
/// certifies it outside UTF mode.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_xgrep_res_cert_u(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q0: int)
    requires
        lctx(is, fs, sh, l),
        l.back < q0,
        0 <= l.site[k] < 0x400,
        at_code(is, q0, xgrg_res_insns_u(q0, l, k)),
        at_f(fs, q0, xgrg_res_f_u(l)),
        q0 + xgrg_res_len_u(l) <= is.len(),
        0 <= l.heads[k + 2] < is.len(),
        fs[l.heads[k + 2]] == hd(),
    ensures
        xgrg_res_f_u(l).len() == xgrg_res_insns_u(q0, l, k).len(),
        xgrg_res_f_u(l)[0] == rs(),
        forall|x: int| q0 <= x < q0 + xgrg_res_insns_u(q0, l, k).len() ==> #[trigger] lok(is, fs, sh, x),
{
    let q = q0 + 2;
    let cont = q + 29 + push_len(l);
    let st = l.site[k];
    let nh = l.heads[k + 2];
    lemma_xgrg_res_len_u(q0, l, k);
    super::btrun::lemma_snap_len(0, nv(l));
    let ch = chg_insns(q0, 1);
    let gv = xgr_give_u(q, cont);
    let pu = push_insns(q + 29, st, l);
    let e = seq![b_to(cont, nh)];
    let fch = chg_f(1, rs());
    let fg = xgr_give_f_u();
    let fp = push_f(l, bd());
    let fe = seq![rs()];
    assert(gv.len() == 29);
    assert(fg.len() == 29);
    assert(xgrg_res_insns_u(q0, l, k) == ch + gv + pu + e);
    lemma_at_code_split(is, q0, ch + gv + pu, e);
    lemma_at_code_split(is, q0, ch + gv, pu);
    lemma_at_code_split(is, q0, ch, gv);
    lemma_at_f_split(fs, q0, fch + fg + fp, fe);
    lemma_at_f_split(fs, q0, fch + fg, fp);
    lemma_at_f_split(fs, q0, fch, fg);
    assert(fs[q + 0] == fg[0]);
    assert(fs[q + 29 + 0] == fp[0]);
    assert(fs[cont + 0] == fe[0]);
    super::btcert::lemma_chg(is, fs, sh, l, q0, 1, rs());
    lemma_xgr_give_cert_u1(is, fs, sh, l, q, cont);
    lemma_xgr_give_cert_u2(is, fs, sh, l, q, cont);
    super::btcert::lemma_push(is, fs, sh, l, q + 29, st, bd());
    lemma_at(is, cont, e, 0);
    lemma_b_hd(is, fs, sh, l, cont, nh, rs());
    assert forall|x: int| q0 <= x < q0 + xgrg_res_insns_u(q0, l, k).len() implies #[trigger] lok(is, fs, sh, x) by {
        if x < q {
        } else if x < q + 29 {
        } else if x < cont {
        } else {
            assert(x == cont);
        }
    }
}

/// The lone template's bail form (UTF mode) at `q` past the backtrack
/// routine, its facts from [`bd`] (`btxg::xg_f(true)`), its first eleven
/// words: [`lemma_xgl_cert`] with the bail class.
#[verifier::spinoff_prover]
proof fn lemma_xgl_cert_u1(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        lctx(is, fs, sh, l),
        8 <= q,
        at_code(is, q, xg_insns(q, l.back, true)),
        at_f(fs, q, super::btxg::xg_f(true)),
        q + 21 < is.len(),
        sub(fs[q + 21], bd()),
    ensures
        forall|x: int| q <= x < q + 11 ==> #[trigger] lok(is, fs, sh, x),
{
    reveal(xg_insns);
    reveal(super::btxg::xg_f);
    let t = xg_insns(q, l.back, true);
    let ft = super::btxg::xg_f(true);
    assert forall|j: int| 0 <= j < 21 implies #[trigger] is[q + j] == t[j] && fs[q + j] == ft[j] by {
        lemma_at(is, q, t, j);
    }
    lemma_br(q + 1, l.back);
    lemma_br(q + 4, b3_pc());
    lemma_br(q + 6, q + 15);
    lemma_br(q + 9, q + 21);
    assert(is[q + 0] == t[0] && is[q + 1] == t[1] && is[q + 2] == t[2] && is[q + 3] == t[3]);
    assert(is[q + 4] == t[4] && is[q + 5] == t[5] && is[q + 6] == t[6] && is[q + 7] == t[7]);
    assert(is[q + 8] == t[8] && is[q + 9] == t[9] && is[q + 10] == t[10]);
    assert(fs[q + 0] == ft[0] && fs[q + 1] == ft[1] && fs[q + 2] == ft[2] && fs[q + 3] == ft[3]);
    assert(fs[q + 4] == ft[4] && fs[q + 5] == ft[5] && fs[q + 6] == ft[6] && fs[q + 7] == ft[7]);
    assert(fs[q + 8] == ft[8] && fs[q + 9] == ft[9] && fs[q + 10] == ft[10] && fs[q + 11] == ft[11]);
    assert(fs[q + 15] == ft[15]);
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
    assert forall|x: int| q <= x < q + 11 implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == q || x == q + 1 || x == q + 2 || x == q + 3 || x == q + 4 || x == q + 5 || x == q + 6 || x == q + 7
            || x == q + 8 || x == q + 9 || x == q + 10);
    }
}

/// [`lemma_xgl_cert_u1`]'s last ten words.
#[verifier::spinoff_prover]
proof fn lemma_xgl_cert_u2(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        lctx(is, fs, sh, l),
        8 <= q,
        at_code(is, q, xg_insns(q, l.back, true)),
        at_f(fs, q, super::btxg::xg_f(true)),
        q + 21 < is.len(),
        sub(fs[q + 21], bd()),
    ensures
        forall|x: int| q + 11 <= x < q + 21 ==> #[trigger] lok(is, fs, sh, x),
{
    reveal(xg_insns);
    reveal(super::btxg::xg_f);
    let t = xg_insns(q, l.back, true);
    let ft = super::btxg::xg_f(true);
    assert forall|j: int| 0 <= j < 21 implies #[trigger] is[q + j] == t[j] && fs[q + j] == ft[j] by {
        lemma_at(is, q, t, j);
    }
    lemma_br(q + 12, q + 19);
    lemma_br(q + 14, q + 21);
    lemma_br(q + 17, q + 21);
    lemma_br(q + 20, b3_pc());
    assert(is[q + 11] == t[11] && is[q + 12] == t[12] && is[q + 13] == t[13] && is[q + 14] == t[14]);
    assert(is[q + 15] == t[15] && is[q + 16] == t[16] && is[q + 17] == t[17] && is[q + 18] == t[18]);
    assert(is[q + 19] == t[19] && is[q + 20] == t[20]);
    assert(fs[q + 11] == ft[11] && fs[q + 12] == ft[12] && fs[q + 13] == ft[13] && fs[q + 14] == ft[14]);
    assert(fs[q + 15] == ft[15] && fs[q + 16] == ft[16] && fs[q + 17] == ft[17] && fs[q + 18] == ft[18]);
    assert(fs[q + 19] == ft[19] && fs[q + 20] == ft[20]);
    assert(lok(is, fs, sh, q + 11));
    assert(lok(is, fs, sh, q + 12));
    assert(lok(is, fs, sh, q + 13));
    assert(lok(is, fs, sh, q + 14));
    assert(lok(is, fs, sh, q + 15));
    assert(lok(is, fs, sh, q + 16));
    assert(lok(is, fs, sh, q + 17));
    assert(lok(is, fs, sh, q + 18));
    assert(lok(is, fs, sh, q + 19));
    assert(lok(is, fs, sh, q + 20));
    assert forall|x: int| q + 11 <= x < q + 21 implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == q + 11 || x == q + 12 || x == q + 13 || x == q + 14 || x == q + 15 || x == q + 16 || x == q + 17
            || x == q + 18 || x == q + 19 || x == q + 20);
    }
}

/// A lazy resume's facts with the bail class ([`xgrl_res_insns_u`]):
/// [`xgrl_res_f`]'s with `btxg::xg_f(true)` for its cluster.
pub(crate) open spec fn xgrl_res_f_u(l: BtLay, bounded: bool) -> Seq<Facts> {
    chg_f(1, rs()) + seq![bd()] + super::btxg::xg_f(true) + (if bounded {
        seq![bd(), bd()]
    } else {
        seq![]
    }) + push_f(l, bd()) + seq![rs()]
}

/// The resume template of a lazy `RepeatOne` over `\X` with the bail
/// class at `q0` is certified (JS1, JS2), as [`lemma_xgrl_res_cert`]
/// certifies it outside UTF mode.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_xgrl_res_cert_u(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, k: int, q0: int, bounded: bool)
    requires
        lctx(is, fs, sh, l),
        l.back < q0,
        0 <= l.site[k] < 0x400,
        at_code(is, q0, xgrl_res_insns_u(q0, l, k, bounded)),
        at_f(fs, q0, xgrl_res_f_u(l, bounded)),
        q0 + xgrl_res_len_u(l, bounded) <= is.len(),
        0 <= l.heads[k + 2] < is.len(),
        fs[l.heads[k + 2]] == hd(),
    ensures
        xgrl_res_f_u(l, bounded).len() == xgrl_res_insns_u(q0, l, k, bounded).len(),
        xgrl_res_f_u(l, bounded)[0] == rs(),
        forall|x: int| q0 <= x < q0 + xgrl_res_insns_u(q0, l, k, bounded).len() ==> #[trigger] lok(is, fs, sh, x),
{
    let q = q0 + 2;
    let p0 = xgrl_p0_u(q0, bounded);
    let cont = p0 + push_len(l);
    let st = l.site[k];
    let nh = l.heads[k + 2];
    lemma_xgrl_res_len_u(q0, l, k, bounded);
    super::btxg::lemma_xg_f(true);
    super::btrun::lemma_snap_len(0, nv(l));
    let ch = chg_insns(q0, 1);
    let h = seq![cbx(q, 14, false, bail_pc())];
    let u = xg_insns(q + 1, l.back, true);
    let n = xgrl_cnt(q + 22, bounded, cont);
    let pu = push_insns(p0, st, l);
    let e = seq![b_to(cont, nh)];
    let fch = chg_f(1, rs());
    let fh = seq![bd()];
    let fu_ = super::btxg::xg_f(true);
    let fnn = if bounded {
        seq![bd(), bd()]
    } else {
        seq![]
    };
    let fp = push_f(l, bd());
    let fe = seq![rs()];
    assert(xgrl_res_f_u(l, bounded) == fch + fh + fu_ + fnn + fp + fe);
    lemma_at_code_split(is, q0, ch + h + u + n + pu, e);
    lemma_at_code_split(is, q0, ch + h + u + n, pu);
    lemma_at_code_split(is, q0, ch + h + u, n);
    lemma_at_code_split(is, q0, ch + h, u);
    lemma_at_code_split(is, q0, ch, h);
    lemma_at_f_split(fs, q0, fch + fh + fu_ + fnn + fp, fe);
    lemma_at_f_split(fs, q0, fch + fh + fu_ + fnn, fp);
    lemma_at_f_split(fs, q0, fch + fh + fu_, fnn);
    lemma_at_f_split(fs, q0, fch + fh, fu_);
    lemma_at_f_split(fs, q0, fch, fh);
    assert(fs[q + 0] == fh[0]);
    assert(fs[q + 1 + 0] == fu_[0]);
    assert(fs[p0 + 0] == fp[0]);
    assert(fs[cont + 0] == fe[0]);
    super::btcert::lemma_chg(is, fs, sh, l, q0, 1, rs());
    lemma_at(is, q, h, 0);
    lemma_br(q, bail_pc());
    assert(lok(is, fs, sh, q));
    lemma_xgl_cert_u1(is, fs, sh, l, q + 1);
    lemma_xgl_cert_u2(is, fs, sh, l, q + 1);
    if bounded {
        lemma_at(is, q + 22, n, 0);
        lemma_at(is, q + 22, n, 1);
        assert(fs[q + 22 + 0] == fnn[0] && fs[q + 22 + 1] == fnn[1]);
        lemma_br(q + 23, cont);
        assert(lok(is, fs, sh, q + 22));
        assert(lok(is, fs, sh, q + 23));
    }
    super::btcert::lemma_push(is, fs, sh, l, p0, st, bd());
    lemma_at(is, cont, e, 0);
    lemma_b_hd(is, fs, sh, l, cont, nh, rs());
    assert forall|x: int| q0 <= x < q0 + xgrl_res_insns_u(q0, l, k, bounded).len() implies #[trigger] lok(is, fs, sh, x) by {
        if x < q {
        } else if x == q {
        } else if x < q + 22 {
        } else if x < p0 {
            assert(bounded && (x == q + 22 || x == q + 23));
        } else if x < cont {
        } else {
            assert(x == cont);
        }
    }
}

// ---- JS7 ----

/// A loop of the run carries no value of the pattern's: the lone
/// template's CR, LF (and 0x80), the count's register.
proof fn lemma_xgr_loop_lowered(h: int, fail: int, c: super::btenc::Ctx)
    ensures
        super::btlowered::lowered(xgr_loop(h, fail), c),
{
    let a = seq![cbx(h, 15, false, h + 15)];
    let m = xg_insns(h + 1, fail, false);
    let b = seq![Insn::SubImm { d: 15, n: 15, imm: 1 }, b_to(h + 14, h)];
    assert(super::btlowered::lowered(a, c));
    super::btxg::lemma_xg_lowered(h + 1, fail, false, c);
    assert(super::btlowered::lowered(b, c));
    super::btlowered::lemma_cat(a, m, c);
    super::btlowered::lemma_cat(a + m, b, c);
}

/// [`lemma_xgr_loop_lowered`] for the loop with the bail class
/// ([`xgr_loop_u`]): the lone template's CR, LF and 0x80
/// (`btxg::lemma_xg_lowered`), the count's register.
pub(crate) proof fn lemma_xgr_loop_u_lowered(h: int, fail: int, c: super::btenc::Ctx)
    ensures
        super::btlowered::lowered(xgr_loop_u(h, fail), c),
{
    let a = seq![cbx(h, 15, false, h + 24)];
    let m = xg_insns(h + 1, fail, true);
    let b = seq![Insn::SubImm { d: 15, n: 15, imm: 1 }, b_to(h + 23, h)];
    assert(super::btlowered::lowered(a, c));
    super::btxg::lemma_xg_lowered(h + 1, fail, true, c);
    assert(super::btlowered::lowered(b, c));
    super::btlowered::lemma_cat(a, m, c);
    super::btlowered::lemma_cat(a + m, b, c);
}

/// JS7 of the give-back with the bail class ([`xgr_give_u`]): CR and LF
/// (`templates::cmp_const`) and 0x80 (`templates::wide_unit`).
pub(crate) proof fn lemma_xgr_give_u_lowered(q: int, cont: int, c: super::btenc::Ctx)
    ensures
        super::btlowered::lowered(xgr_give_u(q, cont), c),
{
    assert(super::templates::cmp_const(0x0d) && super::templates::cmp_const(0x0a));
    assert(super::templates::wide_unit(0x80));
    assert(super::btlowered::lowered(xgr_give_u(q, cont), c));
}

/// JS7 of the body: CR and LF (`templates::cmp_const`), and a greedy
/// repeat's push its site id, below the layout's site count.
pub(crate) proof fn lemma_xgrep_lowered(q: int, l: BtLay, k: int, mode: RepeatMode)
    requires
        nsites(l) <= 1023,
        mode != RepeatMode::Possessive ==> 0 <= l.site[k] < nsites(l),
    ensures
        super::btlowered::lowered(xgrep_insns(q, l, k, mode), super::btlowered::cx(l)),
{
    let c = super::btlowered::cx(l);
    let d = l.dw[k] as u32;
    let done = xgr_done(q);
    let greedy = mode == RepeatMode::Greedy;
    reveal(xgrep_insns);
    if l.bail {
        // With the bail class (UTF mode, BT-X-rep-utf, #2319).
        lemma_xgrep_lowered_u(q, l, k, mode);
        return;
    }
    if mode == RepeatMode::Lazy {
        // The lazy form (part 2): the loop's, the counts' block word, and
        // its push's site id.
        let nx = xgrl_nx(q, l);
        let a = seq![Insn::LdrBlk { t: 15, k: d }];
        let l1 = xgr_loop(q + 1, l.back);
        let m = seq![Insn::LdrBlk { t: 14, k: (d + 1) as u32 }, cbx(q + 17, 14, false, nx)];
        let pu = push_insns(xgrl_pp(q), l.site[k], l);
        let e = seq![b_to(nx, l.heads[k + 2])];
        assert(super::btlowered::lowered(a, c));
        lemma_xgr_loop_lowered(q + 1, l.back, c);
        assert(super::btlowered::lowered(m, c));
        super::btlowered::lemma_push(xgrl_pp(q), l.site[k], l);
        assert(super::btlowered::lowered(e, c));
        super::btlowered::lemma_cat(a, l1, c);
        super::btlowered::lemma_cat(a + l1, m, c);
        super::btlowered::lemma_cat(a + l1 + m, pu, c);
        super::btlowered::lemma_cat(a + l1 + m + pu, e, c);
        assert(xgrl_insns(q, l, k) == a + l1 + m + pu + e);
        return;
    }
    let a = seq![Insn::LdrBlk { t: 15, k: d }];
    let l1 = xgr_loop(q + 1, l.back);
    let m = nlr_mid(d);
    let l2 = xgr_loop(xgr_h2(q), done);
    let tl = nlr_tail(done, l, l.site[k], l.heads[k + 2], greedy);
    assert(super::btlowered::lowered(a, c));
    lemma_xgr_loop_lowered(q + 1, l.back, c);
    assert(super::btlowered::lowered(m, c));
    lemma_xgr_loop_lowered(xgr_h2(q), done, c);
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

/// JS7 of the resume: LF and CR, the window floor's block word, and its
/// push's site id.
pub(crate) proof fn lemma_xgrg_res_lowered(q0: int, l: BtLay, k: int)
    requires
        nsites(l) <= 1023,
        0 <= l.site[k] < nsites(l),
    ensures
        super::btlowered::lowered(xgrg_res_insns(q0, l, k), super::btlowered::cx(l)),
{
    let c = super::btlowered::cx(l);
    let q = q0 + 2;
    let cont = q + 21 + push_len(l);
    let ch = chg_insns(q0, 1);
    let gv = xgr_give(q, cont);
    let pu = push_insns(q + 21, l.site[k], l);
    let e = seq![b_to(cont, l.heads[k + 2])];
    assert(super::btlowered::lowered(ch, c));
    assert(super::btlowered::lowered(gv, c));
    super::btlowered::lemma_push(q + 21, l.site[k], l);
    assert(super::btlowered::lowered(e, c));
    super::btlowered::lemma_cat(ch, gv, c);
    super::btlowered::lemma_cat(ch + gv, pu, c);
    super::btlowered::lemma_cat(ch + gv + pu, e, c);
}

/// JS7 of a lazy resume: the lone template's CR and LF, and its push's
/// site id.
pub(crate) proof fn lemma_xgrl_res_lowered(q0: int, l: BtLay, k: int, bounded: bool)
    requires
        nsites(l) <= 1023,
        0 <= l.site[k] < nsites(l),
    ensures
        super::btlowered::lowered(xgrl_res_insns(q0, l, k, bounded), super::btlowered::cx(l)),
{
    let c = super::btlowered::cx(l);
    let q = q0 + 2;
    let p0 = xgrl_p0(q0, bounded);
    let cont = p0 + push_len(l);
    let ch = chg_insns(q0, 1);
    let h = seq![cbx(q, 14, false, bail_pc())];
    let u = xg_insns(q + 1, l.back, false);
    let n = xgrl_cnt(q + 13, bounded, cont);
    let pu = push_insns(p0, l.site[k], l);
    let e = seq![b_to(cont, l.heads[k + 2])];
    assert(super::btlowered::lowered(ch, c));
    assert(super::btlowered::lowered(h, c));
    super::btxg::lemma_xg_lowered(q + 1, l.back, false, c);
    assert(super::btlowered::lowered(n, c));
    super::btlowered::lemma_push(p0, l.site[k], l);
    assert(super::btlowered::lowered(e, c));
    super::btlowered::lemma_cat(ch, h, c);
    super::btlowered::lemma_cat(ch + h, u, c);
    super::btlowered::lemma_cat(ch + h + u, n, c);
    super::btlowered::lemma_cat(ch + h + u + n, pu, c);
    super::btlowered::lemma_cat(ch + h + u + n + pu, e, c);
}

/// JS7 of the resume of the `RepeatOne` over `\X` at `k` of `p`, by its
/// mode (`btlowered::lemma_res`'s arm).
pub(crate) proof fn lemma_xgrep_res_lowered(p: Program<u8>, q0: int, l: BtLay, k: int)
    requires
        nsites(l) <= 1023,
        0 <= l.site[k] < nsites(l),
    ensures
        super::btlowered::lowered(xgrep_res_insns(p, q0, l, k), super::btlowered::cx(l)),
{
    reveal(xgrep_res_of);
    if rep_args(p.insts@[k]).2 == RepeatMode::Lazy {
        if l.bail {
            lemma_xgrl_res_lowered_u(q0, l, k, rep_args(p.insts@[k]).1 != u32::MAX);
        } else {
            lemma_xgrl_res_lowered(q0, l, k, rep_args(p.insts@[k]).1 != u32::MAX);
        }
    } else if l.bail {
        lemma_xgrg_res_lowered_u(q0, l, k);
    } else {
        lemma_xgrg_res_lowered(q0, l, k);
    }
}

/// JS7 of the body with the bail class ([`xgrep_insns_u`],
/// [`xgrl_insns_u`]): its loops' CR, LF and 0x80
/// ([`lemma_xgr_loop_u_lowered`]), its block words, and its push's site
/// id.
pub(crate) proof fn lemma_xgrep_lowered_u(q: int, l: BtLay, k: int, mode: RepeatMode)
    requires
        nsites(l) <= 1023,
        mode != RepeatMode::Possessive ==> 0 <= l.site[k] < nsites(l),
    ensures
        mode == RepeatMode::Lazy ==> super::btlowered::lowered(xgrl_insns_u(q, l, k), super::btlowered::cx(l)),
        mode != RepeatMode::Lazy ==> super::btlowered::lowered(xgrep_insns_u(q, l, k, mode), super::btlowered::cx(l)),
{
    let c = super::btlowered::cx(l);
    let d = l.dw[k] as u32;
    let done = xgru_done(q);
    let greedy = mode == RepeatMode::Greedy;
    if mode == RepeatMode::Lazy {
        let nx = xgrl_nx_u(q, l);
        let a = seq![Insn::LdrBlk { t: 15, k: d }];
        let l1 = xgr_loop_u(q + 1, l.back);
        let m = seq![Insn::LdrBlk { t: 14, k: (d + 1) as u32 }, cbx(q + 26, 14, false, nx)];
        let pu = push_insns(q + 27, l.site[k], l);
        let e = seq![b_to(nx, l.heads[k + 2])];
        assert(super::btlowered::lowered(a, c));
        lemma_xgr_loop_u_lowered(q + 1, l.back, c);
        assert(super::btlowered::lowered(m, c));
        super::btlowered::lemma_push(q + 27, l.site[k], l);
        assert(super::btlowered::lowered(e, c));
        super::btlowered::lemma_cat(a, l1, c);
        super::btlowered::lemma_cat(a + l1, m, c);
        super::btlowered::lemma_cat(a + l1 + m, pu, c);
        super::btlowered::lemma_cat(a + l1 + m + pu, e, c);
        assert(xgrl_insns_u(q, l, k) == a + l1 + m + pu + e);
        return;
    }
    reveal(xgrep_insns_u);
    let a = seq![Insn::LdrBlk { t: 15, k: d }];
    let l1 = xgr_loop_u(q + 1, l.back);
    let m = nlr_mid(d);
    let l2 = xgr_loop_u(xgru_h2(q), done);
    let tl = nlr_tail(done, l, l.site[k], l.heads[k + 2], greedy);
    assert(super::btlowered::lowered(a, c));
    lemma_xgr_loop_u_lowered(q + 1, l.back, c);
    assert(super::btlowered::lowered(m, c));
    lemma_xgr_loop_u_lowered(xgru_h2(q), done, c);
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

/// JS7 of the greedy resume with the bail class: the give-back's
/// ([`lemma_xgr_give_u_lowered`]), and its push's site id.
pub(crate) proof fn lemma_xgrg_res_lowered_u(q0: int, l: BtLay, k: int)
    requires
        nsites(l) <= 1023,
        0 <= l.site[k] < nsites(l),
    ensures
        super::btlowered::lowered(xgrg_res_insns_u(q0, l, k), super::btlowered::cx(l)),
{
    let c = super::btlowered::cx(l);
    let q = q0 + 2;
    let cont = q + 29 + push_len(l);
    let ch = chg_insns(q0, 1);
    let gv = xgr_give_u(q, cont);
    let pu = push_insns(q + 29, l.site[k], l);
    let e = seq![b_to(cont, l.heads[k + 2])];
    assert(super::btlowered::lowered(ch, c));
    lemma_xgr_give_u_lowered(q, cont, c);
    super::btlowered::lemma_push(q + 29, l.site[k], l);
    assert(super::btlowered::lowered(e, c));
    super::btlowered::lemma_cat(ch, gv, c);
    super::btlowered::lemma_cat(ch + gv, pu, c);
    super::btlowered::lemma_cat(ch + gv + pu, e, c);
}

/// JS7 of a lazy resume with the bail class: the lone template's CR, LF
/// and 0x80, and its push's site id.
pub(crate) proof fn lemma_xgrl_res_lowered_u(q0: int, l: BtLay, k: int, bounded: bool)
    requires
        nsites(l) <= 1023,
        0 <= l.site[k] < nsites(l),
    ensures
        super::btlowered::lowered(xgrl_res_insns_u(q0, l, k, bounded), super::btlowered::cx(l)),
{
    let c = super::btlowered::cx(l);
    let q = q0 + 2;
    let p0 = xgrl_p0_u(q0, bounded);
    let cont = p0 + push_len(l);
    let ch = chg_insns(q0, 1);
    let h = seq![cbx(q, 14, false, bail_pc())];
    let u = xg_insns(q + 1, l.back, true);
    let n = xgrl_cnt(q + 22, bounded, cont);
    let pu = push_insns(p0, l.site[k], l);
    let e = seq![b_to(cont, l.heads[k + 2])];
    assert(super::btlowered::lowered(ch, c));
    assert(super::btlowered::lowered(h, c));
    super::btxg::lemma_xg_lowered(q + 1, l.back, true, c);
    assert(super::btlowered::lowered(n, c));
    super::btlowered::lemma_push(p0, l.site[k], l);
    assert(super::btlowered::lowered(e, c));
    super::btlowered::lemma_cat(ch, h, c);
    super::btlowered::lemma_cat(ch + h, u, c);
    super::btlowered::lemma_cat(ch + h + u, n, c);
    super::btlowered::lemma_cat(ch + h + u + n, pu, c);
    super::btlowered::lemma_cat(ch + h + u + n + pu, e, c);
}

// ---- The flags rule ----

/// A loop of the run at `h` keeps the flags rule (`op::aflags_in`): its
/// `cbz` goes past it, the lone template's branches to `fail`, to the
/// bail exit and to its end, and the back edge to the loop's `cbz`.
#[verifier::spinoff_prover]
proof fn lemma_xgr_loop_flags(is: Seq<Insn>, h: int, fail: int)
    requires
        is.len() <= super::btenc::MAX_WORDS,
        0 <= h,
        0 <= fail,
        at_code(is, h, xgr_loop(h, fail)),
        super::emit::flags::lab(is, fail),
        super::emit::flags::lab(is, b3_pc()),
        super::emit::flags::lab(is, h + 15),
    ensures
        super::op::aflags_in(is, h, h + 15),
{
    let a = seq![cbx(h, 15, false, h + 15)];
    let m = xg_insns(h + 1, fail, false);
    let b = seq![Insn::SubImm { d: 15, n: 15, imm: 1 }, b_to(h + 14, h)];
    lemma_xg_len(h + 1, fail, false);
    lemma_at_code_split(is, h, a + m, b);
    lemma_at_code_split(is, h, a, m);
    lemma_at(is, h, a, 0);
    lemma_at(is, h + 13, b, 0);
    lemma_at(is, h + 13, b, 1);
    assert(super::emit::flags::lab(is, h + 13));
    super::btxg::lemma_xg_flags(is, h + 1, fail, false);
    super::emit::lemma_f19(h, h + 15);
    super::emit::lemma_f26(h + 14, h);
    lemma_br(h, h + 15);
    lemma_br(h + 14, h);
    assert(super::op::aflag_at(is, h));
    assert(super::op::aflag_at(is, h + 13));
    assert(super::op::aflag_at(is, h + 14));
    assert forall|x: int| h <= x < h + 15 implies #[trigger] super::op::aflag_at(is, x) by {
        if x == h {
        } else if x < h + 13 {
        } else {
            assert(x == h + 13 || x == h + 14);
        }
    }
}

/// [`lemma_xgr_loop_flags`] for the loop with the bail class
/// ([`xgr_loop_u`]): the lone template's bail form keeps the rule
/// (`btxg::lemma_xg_flags`), its branches to the bail exit included.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_xgr_loop_u_flags(is: Seq<Insn>, h: int, fail: int)
    requires
        is.len() <= super::btenc::MAX_WORDS,
        0 <= h,
        0 <= fail,
        at_code(is, h, xgr_loop_u(h, fail)),
        super::emit::flags::lab(is, fail),
        super::emit::flags::lab(is, b3_pc()),
        super::emit::flags::lab(is, h + 24),
    ensures
        super::op::aflags_in(is, h, h + 24),
{
    let a = seq![cbx(h, 15, false, h + 24)];
    let m = xg_insns(h + 1, fail, true);
    let b = seq![Insn::SubImm { d: 15, n: 15, imm: 1 }, b_to(h + 23, h)];
    lemma_xg_len(h + 1, fail, true);
    lemma_at_code_split(is, h, a + m, b);
    lemma_at_code_split(is, h, a, m);
    lemma_at(is, h, a, 0);
    lemma_at(is, h + 22, b, 0);
    lemma_at(is, h + 22, b, 1);
    assert(super::emit::flags::lab(is, h + 22));
    super::btxg::lemma_xg_flags(is, h + 1, fail, true);
    super::emit::lemma_f19(h, h + 24);
    super::emit::lemma_f26(h + 23, h);
    lemma_br(h, h + 24);
    lemma_br(h + 23, h);
    assert(super::op::aflag_at(is, h));
    assert(super::op::aflag_at(is, h + 22));
    assert(super::op::aflag_at(is, h + 23));
    assert forall|x: int| h <= x < h + 24 implies #[trigger] super::op::aflag_at(is, x) by {
        if x == h {
        } else if x < h + 22 {
        } else {
            assert(x == h + 22 || x == h + 23);
        }
    }
}

/// The give-back with the bail class ([`xgr_give_u`]) at `q` keeps the
/// flags rule, given labels at its branches' targets past it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_xgr_give_u_flags(is: Seq<Insn>, q: int, cont: int)
    requires
        is.len() <= super::btenc::MAX_WORDS,
        0 <= q,
        q + 29 <= cont,
        at_code(is, q, xgr_give_u(q, cont)),
        super::emit::flags::lab(is, bail_pc()),
        super::emit::flags::lab(is, b3_pc()),
        super::emit::flags::lab(is, cont),
    ensures
        super::op::aflags_in(is, q, q + 29),
{
    let gv = xgr_give_u(q, cont);
    assert forall|j: int| 0 <= j < 29 implies #[trigger] is[q + j] == gv[j] by {
        lemma_at(is, q, gv, j);
    }
    super::emit::lemma_f19(q + 1, bail_pc());
    super::emit::lemma_f19(q + 4, bail_pc());
    super::emit::lemma_f19(q + 8, b3_pc());
    super::emit::lemma_f19(q + 10, cont);
    super::emit::lemma_f19(q + 12, q + 27);
    super::emit::lemma_f19(q + 14, q + 22);
    super::emit::lemma_f19(q + 18, b3_pc());
    super::emit::lemma_f19(q + 20, q + 27);
    super::emit::lemma_f26(q + 21, q + 26);
    super::emit::lemma_f19(q + 25, b3_pc());
    super::emit::lemma_f19(q + 28, cont);
    assert(is[q + 22] == gv[22] && is[q + 26] == gv[26] && is[q + 27] == gv[27]);
    assert forall|x: int| q <= x < q + 29 implies #[trigger] super::op::aflag_at(is, x) by {
        assert(is[q + (x - q)] == gv[x - q]);
        if x > q {
            assert(is[q + (x - 1 - q)] == gv[x - 1 - q]);
        }
    }
}

/// The body ([`xgrep_insns`]) keeps the flags rule, on to its end, and
/// starts at a landing word.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_xgrep_flags(is: Seq<Insn>, q: int, l: BtLay, k: int, mode: RepeatMode)
    requires
        super::btemit::flags::bctx(is, l),
        1 <= nv(l),
        0 <= q,
        0 <= k,
        k + 2 < l.heads.len(),
        l.chg[k + 2] > 0,
        at_code(is, q, xgrep_insns(q, l, k, mode)),
    ensures
        super::op::aflags_in(is, q, q + xgrep_insns(q, l, k, mode).len()),
        super::op::land(is[q]),
{
    let d = l.dw[k] as u32;
    let h2 = xgr_h2(q);
    let done = xgr_done(q);
    let greedy = mode == RepeatMode::Greedy;
    let nh = l.heads[k + 2];
    lemma_xgrep_len(q, l, k, mode);
    if l.bail {
        // With the bail class (UTF mode, BT-X-rep-utf, #2319).
        if mode == RepeatMode::Lazy {
            lemma_xgrl_flags_u(is, q, l, k);
        } else {
            lemma_xgrep_flags_u(is, q, l, k, mode);
        }
        return;
    }
    if mode == RepeatMode::Lazy {
        lemma_xgrl_flags(is, q, l, k);
        return;
    }
    let a = seq![Insn::LdrBlk { t: 15, k: d }];
    let l1 = xgr_loop(q + 1, l.back);
    let m = nlr_mid(d);
    let l2 = xgr_loop(h2, done);
    let tl = nlr_tail(done, l, l.site[k], nh, greedy);
    lemma_at_code_split(is, q, a + l1 + m + l2, tl);
    lemma_at_code_split(is, q, a + l1 + m, l2);
    lemma_at_code_split(is, q, a + l1, m);
    lemma_at_code_split(is, q, a, l1);
    lemma_at(is, q, a, 0);
    lemma_at(is, q + 16, m, 0);
    lemma_at(is, q + 16, m, 1);
    lemma_at(is, q + 16, m, 2);
    assert(super::emit::flags::lab(is, nh));
    assert(super::emit::flags::lab(is, q + 16));
    super::btnlrep::lemma_nlr_tail_flags(is, done, l, l.site[k], nh, greedy);
    assert(super::emit::flags::lab(is, done));
    lemma_xgr_loop_flags(is, q + 1, l.back);
    lemma_xgr_loop_flags(is, h2, done);
    assert(super::op::aflag_at(is, q));
    assert(super::op::aflag_at(is, q + 16));
    assert(super::op::aflag_at(is, q + 17));
    assert(super::op::aflag_at(is, q + 18));
    assert forall|x: int| q <= x < q + xgrep_len(l, mode) implies #[trigger] super::op::aflag_at(is, x) by {
        if x == q {
        } else if x < q + 16 {
        } else if x < h2 {
            assert(x == q + 16 || x == q + 17 || x == q + 18);
        } else if x < done {
        } else {
        }
    }
}

/// A lazy body ([`xgrl_insns`]) keeps the flags rule, on to its end, and
/// starts at a landing word.
#[verifier::spinoff_prover]
proof fn lemma_xgrl_flags(is: Seq<Insn>, q: int, l: BtLay, k: int)
    requires
        super::btemit::flags::bctx(is, l),
        1 <= nv(l),
        0 <= q,
        0 <= k,
        k + 2 < l.heads.len(),
        l.chg[k + 2] > 0,
        at_code(is, q, xgrl_insns(q, l, k)),
    ensures
        super::op::aflags_in(is, q, q + xgrl_insns(q, l, k).len()),
        super::op::land(is[q]),
{
    let d = l.dw[k] as u32;
    let nh = l.heads[k + 2];
    let nx = xgrl_nx(q, l);
    let p0 = xgrl_pp(q);
    lemma_xgrl_len(q, l, k);
    let a = seq![Insn::LdrBlk { t: 15, k: d }];
    let l1 = xgr_loop(q + 1, l.back);
    let m = seq![Insn::LdrBlk { t: 14, k: (d + 1) as u32 }, cbx(q + 17, 14, false, nx)];
    let pu = push_insns(p0, l.site[k], l);
    let e = seq![b_to(nx, nh)];
    lemma_at_code_split(is, q, a + l1 + m + pu, e);
    lemma_at_code_split(is, q, a + l1 + m, pu);
    lemma_at_code_split(is, q, a + l1, m);
    lemma_at_code_split(is, q, a, l1);
    lemma_at(is, q, a, 0);
    lemma_at(is, q + 16, m, 0);
    lemma_at(is, q + 16, m, 1);
    lemma_at(is, nx, e, 0);
    assert(super::emit::flags::lab(is, nh));
    assert(super::emit::flags::lab(is, q + 16));
    assert(super::emit::flags::lab(is, nx));
    super::btemit::flags::lemma_push(is, p0, l.site[k], l);
    lemma_xgr_loop_flags(is, q + 1, l.back);
    super::emit::lemma_f19(q + 17, nx);
    super::emit::lemma_f26(nx, nh);
    lemma_br(q + 17, nx);
    lemma_br(nx, nh);
    assert(super::op::aflag_at(is, q));
    assert(super::op::aflag_at(is, q + 16));
    assert(super::op::aflag_at(is, q + 17));
    assert(super::op::aflag_at(is, nx));
    assert forall|x: int| q <= x < q + xgrl_len(l) implies #[trigger] super::op::aflag_at(is, x) by {
        if x == q {
        } else if x < q + 16 {
        } else if x < p0 {
            assert(x == q + 16 || x == q + 17);
        } else if x < nx {
        } else {
            assert(x == nx);
        }
    }
}

/// A lazy resume ([`xgrl_res_insns`]) keeps the flags rule, on to its
/// end, and starts at a landing word (its charge).
#[verifier::spinoff_prover]
proof fn lemma_xgrl_res_flags(is: Seq<Insn>, q0: int, l: BtLay, k: int, bounded: bool)
    requires
        super::btemit::flags::bctx(is, l),
        1 <= nv(l),
        0 <= q0,
        0 <= k,
        k + 2 < l.heads.len(),
        l.chg[k + 2] > 0,
        at_code(is, q0, xgrl_res_insns(q0, l, k, bounded)),
    ensures
        super::op::aflags_in(is, q0, q0 + xgrl_res_insns(q0, l, k, bounded).len()),
        super::op::land(is[q0]),
{
    let q = q0 + 2;
    let p0 = xgrl_p0(q0, bounded);
    let cont = p0 + push_len(l);
    let nh = l.heads[k + 2];
    lemma_xgrl_res_parts(is, q0, l, k, bounded);
    lemma_xgrl_res_len(q0, l, k, bounded);
    super::btemit::flags::lemma_chg(is, q0, 1);
    super::btemit::flags::lemma_push(is, p0, l.site[k], l);
    let e = seq![b_to(cont, nh)];
    lemma_at(is, cont, e, 0);
    assert(super::emit::flags::lab(is, nh));
    assert(super::emit::flags::lab(is, cont));
    assert(super::emit::flags::lab(is, q + 13)) by {
        if bounded {
            lemma_at(is, q + 13, xgrl_cnt(q + 13, bounded, cont), 0);
        }
    }
    super::btxg::lemma_xg_flags(is, q + 1, l.back, false);
    super::emit::lemma_f19(q, bail_pc());
    lemma_br(q, bail_pc());
    super::emit::lemma_f26(cont, nh);
    lemma_br(cont, nh);
    assert(super::op::aflag_at(is, q));
    if bounded {
        let n = xgrl_cnt(q + 13, bounded, cont);
        lemma_at(is, q + 13, n, 0);
        lemma_at(is, q + 13, n, 1);
        super::emit::lemma_f19(q + 14, cont);
        lemma_br(q + 14, cont);
        assert(super::op::aflag_at(is, q + 13));
        assert(super::op::aflag_at(is, q + 14));
    }
    assert(super::op::aflag_at(is, cont));
    assert forall|x: int| q0 <= x < q0 + xgrl_res_len(l, bounded) implies #[trigger] super::op::aflag_at(is, x) by {
        if x < q {
        } else if x == q {
        } else if x < q + 13 {
        } else if x < p0 {
            assert(bounded && (x == q + 13 || x == q + 14));
        } else if x < cont {
        } else {
            assert(x == cont);
        }
    }
}

/// The resume of the `RepeatOne` over `\X` at `k` of `p`
/// ([`xgrep_res_insns`]) keeps the flags rule, on to its end, and starts
/// at a landing word (`btemit::flags::lemma_res`'s arm).
pub(crate) proof fn lemma_xgrep_res_flags(is: Seq<Insn>, p: Program<u8>, q0: int, l: BtLay, k: int)
    requires
        super::btemit::flags::bctx(is, l),
        1 <= nv(l),
        0 <= q0,
        0 <= k,
        k + 2 < l.heads.len(),
        l.chg[k + 2] > 0,
        at_code(is, q0, xgrep_res_insns(p, q0, l, k)),
    ensures
        super::op::aflags_in(is, q0, q0 + xgrep_res_insns(p, q0, l, k).len()),
        super::op::land(is[q0]),
{
    lemma_xgrep_res_len(p, q0, l, k);
    if rep_args(p.insts@[k]).2 == RepeatMode::Lazy {
        if l.bail {
            lemma_xgrl_res_flags_u(is, q0, l, k, rep_args(p.insts@[k]).1 != u32::MAX);
        } else {
            lemma_xgrl_res_flags(is, q0, l, k, rep_args(p.insts@[k]).1 != u32::MAX);
        }
    } else if l.bail {
        lemma_xgrg_res_flags_u(is, q0, l, k);
    } else {
        lemma_xgrg_res_flags(is, q0, l, k);
    }
}

/// The body with the bail class ([`xgrep_insns_u`]) keeps the flags rule,
/// on to its end, and starts at a landing word.
#[verifier::spinoff_prover]
proof fn lemma_xgrep_flags_u(is: Seq<Insn>, q: int, l: BtLay, k: int, mode: RepeatMode)
    requires
        super::btemit::flags::bctx(is, l),
        1 <= nv(l),
        0 <= q,
        0 <= k,
        k + 2 < l.heads.len(),
        l.chg[k + 2] > 0,
        mode != RepeatMode::Lazy,
        at_code(is, q, xgrep_insns_u(q, l, k, mode)),
    ensures
        super::op::aflags_in(is, q, q + xgrep_insns_u(q, l, k, mode).len()),
        super::op::land(is[q]),
{
    let d = l.dw[k] as u32;
    let h2 = xgru_h2(q);
    let done = xgru_done(q);
    let greedy = mode == RepeatMode::Greedy;
    let nh = l.heads[k + 2];
    lemma_xgrep_len_u(q, l, k, mode);
    reveal(xgrep_insns_u);
    let a = seq![Insn::LdrBlk { t: 15, k: d }];
    let l1 = xgr_loop_u(q + 1, l.back);
    let m = nlr_mid(d);
    let l2 = xgr_loop_u(h2, done);
    let tl = nlr_tail(done, l, l.site[k], nh, greedy);
    assert(xgrep_insns_u(q, l, k, mode) == a + l1 + m + l2 + tl);
    lemma_at_code_split(is, q, a + l1 + m + l2, tl);
    lemma_at_code_split(is, q, a + l1 + m, l2);
    lemma_at_code_split(is, q, a + l1, m);
    lemma_at_code_split(is, q, a, l1);
    lemma_at(is, q, a, 0);
    lemma_at(is, q + 25, m, 0);
    lemma_at(is, q + 25, m, 1);
    lemma_at(is, q + 25, m, 2);
    assert(super::emit::flags::lab(is, nh));
    assert(super::emit::flags::lab(is, q + 25));
    super::btnlrep::lemma_nlr_tail_flags(is, done, l, l.site[k], nh, greedy);
    assert(super::emit::flags::lab(is, done));
    lemma_xgr_loop_u_flags(is, q + 1, l.back);
    lemma_xgr_loop_u_flags(is, h2, done);
    assert(super::op::aflag_at(is, q));
    assert(super::op::aflag_at(is, q + 25));
    assert(super::op::aflag_at(is, q + 26));
    assert(super::op::aflag_at(is, q + 27));
    assert forall|x: int| q <= x < q + 52 + nlr_tail_len(l, greedy) implies #[trigger] super::op::aflag_at(is, x) by {
        if x == q {
        } else if x < q + 25 {
        } else if x < h2 {
            assert(x == q + 25 || x == q + 26 || x == q + 27);
        } else if x < done {
        } else {
        }
    }
}

/// A lazy body with the bail class ([`xgrl_insns_u`]) keeps the flags
/// rule, on to its end, and starts at a landing word.
#[verifier::spinoff_prover]
proof fn lemma_xgrl_flags_u(is: Seq<Insn>, q: int, l: BtLay, k: int)
    requires
        super::btemit::flags::bctx(is, l),
        1 <= nv(l),
        0 <= q,
        0 <= k,
        k + 2 < l.heads.len(),
        l.chg[k + 2] > 0,
        at_code(is, q, xgrl_insns_u(q, l, k)),
    ensures
        super::op::aflags_in(is, q, q + xgrl_insns_u(q, l, k).len()),
        super::op::land(is[q]),
{
    let d = l.dw[k] as u32;
    let nh = l.heads[k + 2];
    let nx = xgrl_nx_u(q, l);
    let p0 = q + 27;
    lemma_xgrl_len_u(q, l, k);
    let a = seq![Insn::LdrBlk { t: 15, k: d }];
    let l1 = xgr_loop_u(q + 1, l.back);
    let m = seq![Insn::LdrBlk { t: 14, k: (d + 1) as u32 }, cbx(q + 26, 14, false, nx)];
    let pu = push_insns(p0, l.site[k], l);
    let e = seq![b_to(nx, nh)];
    assert(xgrl_insns_u(q, l, k) == a + l1 + m + pu + e);
    lemma_at_code_split(is, q, a + l1 + m + pu, e);
    lemma_at_code_split(is, q, a + l1 + m, pu);
    lemma_at_code_split(is, q, a + l1, m);
    lemma_at_code_split(is, q, a, l1);
    lemma_at(is, q, a, 0);
    lemma_at(is, q + 25, m, 0);
    lemma_at(is, q + 25, m, 1);
    lemma_at(is, nx, e, 0);
    assert(super::emit::flags::lab(is, nh));
    assert(super::emit::flags::lab(is, q + 25));
    assert(super::emit::flags::lab(is, nx));
    super::btemit::flags::lemma_push(is, p0, l.site[k], l);
    lemma_xgr_loop_u_flags(is, q + 1, l.back);
    super::emit::lemma_f19(q + 26, nx);
    super::emit::lemma_f26(nx, nh);
    lemma_br(q + 26, nx);
    lemma_br(nx, nh);
    assert(super::op::aflag_at(is, q));
    assert(super::op::aflag_at(is, q + 25));
    assert(super::op::aflag_at(is, q + 26));
    assert(super::op::aflag_at(is, nx));
    assert forall|x: int| q <= x < q + xgrl_len_u(l) implies #[trigger] super::op::aflag_at(is, x) by {
        if x == q {
        } else if x < q + 25 {
        } else if x < p0 {
            assert(x == q + 25 || x == q + 26);
        } else if x < nx {
        } else {
            assert(x == nx);
        }
    }
}

/// A lazy resume with the bail class ([`xgrl_res_insns_u`]) keeps the
/// flags rule, on to its end, and starts at a landing word (its charge).
#[verifier::spinoff_prover]
proof fn lemma_xgrl_res_flags_u(is: Seq<Insn>, q0: int, l: BtLay, k: int, bounded: bool)
    requires
        super::btemit::flags::bctx(is, l),
        1 <= nv(l),
        0 <= q0,
        0 <= k,
        k + 2 < l.heads.len(),
        l.chg[k + 2] > 0,
        at_code(is, q0, xgrl_res_insns_u(q0, l, k, bounded)),
    ensures
        super::op::aflags_in(is, q0, q0 + xgrl_res_insns_u(q0, l, k, bounded).len()),
        super::op::land(is[q0]),
{
    let q = q0 + 2;
    let p0 = xgrl_p0_u(q0, bounded);
    let cont = p0 + push_len(l);
    let nh = l.heads[k + 2];
    lemma_xgrl_res_parts_u(is, q0, l, k, bounded);
    lemma_xgrl_res_len_u(q0, l, k, bounded);
    super::btemit::flags::lemma_chg(is, q0, 1);
    super::btemit::flags::lemma_push(is, p0, l.site[k], l);
    let e = seq![b_to(cont, nh)];
    lemma_at(is, cont, e, 0);
    assert(super::emit::flags::lab(is, nh));
    assert(super::emit::flags::lab(is, cont));
    assert(super::emit::flags::lab(is, q + 22)) by {
        if bounded {
            lemma_at(is, q + 22, xgrl_cnt(q + 22, bounded, cont), 0);
        }
    }
    super::btxg::lemma_xg_flags(is, q + 1, l.back, true);
    super::emit::lemma_f19(q, bail_pc());
    lemma_br(q, bail_pc());
    super::emit::lemma_f26(cont, nh);
    lemma_br(cont, nh);
    assert(super::op::aflag_at(is, q));
    if bounded {
        let n = xgrl_cnt(q + 22, bounded, cont);
        lemma_at(is, q + 22, n, 0);
        lemma_at(is, q + 22, n, 1);
        super::emit::lemma_f19(q + 23, cont);
        lemma_br(q + 23, cont);
        assert(super::op::aflag_at(is, q + 22));
        assert(super::op::aflag_at(is, q + 23));
    }
    assert(super::op::aflag_at(is, cont));
    assert forall|x: int| q0 <= x < q0 + xgrl_res_len_u(l, bounded) implies #[trigger] super::op::aflag_at(is, x) by {
        if x < q {
        } else if x == q {
        } else if x < q + 22 {
        } else if x < p0 {
            assert(bounded && (x == q + 22 || x == q + 23));
        } else if x < cont {
        } else {
            assert(x == cont);
        }
    }
}

/// The greedy resume with the bail class ([`xgrg_res_insns_u`]) keeps
/// the flags rule, on to its end, and starts at a landing word (its
/// charge).
#[verifier::spinoff_prover]
proof fn lemma_xgrg_res_flags_u(is: Seq<Insn>, q0: int, l: BtLay, k: int)
    requires
        super::btemit::flags::bctx(is, l),
        1 <= nv(l),
        0 <= q0,
        0 <= k,
        k + 2 < l.heads.len(),
        l.chg[k + 2] > 0,
        at_code(is, q0, xgrg_res_insns_u(q0, l, k)),
    ensures
        super::op::aflags_in(is, q0, q0 + xgrg_res_insns_u(q0, l, k).len()),
        super::op::land(is[q0]),
{
    let q = q0 + 2;
    let cont = q + 29 + push_len(l);
    let nh = l.heads[k + 2];
    lemma_xgrg_res_len_u(q0, l, k);
    let ch = chg_insns(q0, 1);
    let gv = xgr_give_u(q, cont);
    let pu = push_insns(q + 29, l.site[k], l);
    let e = seq![b_to(cont, nh)];
    assert(xgrg_res_insns_u(q0, l, k) == ch + gv + pu + e);
    lemma_at_code_split(is, q0, ch + gv + pu, e);
    lemma_at_code_split(is, q0, ch + gv, pu);
    lemma_at_code_split(is, q0, ch, gv);
    super::btemit::flags::lemma_chg(is, q0, 1);
    super::btemit::flags::lemma_push(is, q + 29, l.site[k], l);
    lemma_at(is, cont, e, 0);
    assert(super::emit::flags::lab(is, nh));
    assert(super::emit::flags::lab(is, cont));
    lemma_xgr_give_u_flags(is, q, cont);
    super::emit::lemma_f26(cont, nh);
    lemma_br(cont, nh);
    assert(super::op::aflag_at(is, cont));
    assert forall|x: int| q0 <= x < q0 + xgrg_res_len_u(l) implies #[trigger] super::op::aflag_at(is, x) by {
        if x < q {
        } else if x < q + 29 {
        } else if x < cont {
        } else {
            assert(x == cont);
        }
    }
}

/// The greedy resume ([`xgrg_res_insns`]) keeps the flags rule, on to its end,
/// and starts at a landing word (its charge).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_xgrg_res_flags(is: Seq<Insn>, q0: int, l: BtLay, k: int)
    requires
        super::btemit::flags::bctx(is, l),
        1 <= nv(l),
        0 <= q0,
        0 <= k,
        k + 2 < l.heads.len(),
        l.chg[k + 2] > 0,
        at_code(is, q0, xgrg_res_insns(q0, l, k)),
    ensures
        super::op::aflags_in(is, q0, q0 + xgrg_res_insns(q0, l, k).len()),
        super::op::land(is[q0]),
{
    let q = q0 + 2;
    let cont = q + 21 + push_len(l);
    let nh = l.heads[k + 2];
    lemma_xgrg_res_len(q0, l, k);
    let ch = chg_insns(q0, 1);
    let gv = xgr_give(q, cont);
    let pu = push_insns(q + 21, l.site[k], l);
    let e = seq![b_to(cont, nh)];
    lemma_at_code_split(is, q0, ch + gv + pu, e);
    lemma_at_code_split(is, q0, ch + gv, pu);
    lemma_at_code_split(is, q0, ch, gv);
    super::btemit::flags::lemma_chg(is, q0, 1);
    super::btemit::flags::lemma_push(is, q + 21, l.site[k], l);
    lemma_at(is, cont, e, 0);
    assert(super::emit::flags::lab(is, nh));
    assert forall|j: int| 0 <= j < 21 implies #[trigger] is[q + j] == gv[j] by {
        lemma_at(is, q, gv, j);
    }
    super::emit::lemma_f19(q + 1, bail_pc());
    super::emit::lemma_f19(q + 4, bail_pc());
    super::emit::lemma_f19(q + 7, cont);
    super::emit::lemma_f19(q + 10, q + 19);
    super::emit::lemma_f19(q + 13, q + 19);
    super::emit::lemma_f19(q + 17, q + 19);
    super::emit::lemma_f19(q + 20, cont);
    super::emit::lemma_f26(cont, nh);
    assert(is[q + 19] == gv[19]);
    assert(is[q + 21] is AddImm);
    assert forall|x: int| q <= x < q + 21 implies #[trigger] super::op::aflag_at(is, x) by {
        assert(is[q + (x - q)] == gv[x - q]);
        if x > q {
            assert(is[q + (x - 1 - q)] == gv[x - 1 - q]);
        }
    }
    assert(super::op::aflag_at(is, cont));
    assert forall|x: int| q0 <= x < q0 + xgrg_res_len(l) implies #[trigger] super::op::aflag_at(is, x) by {
        if x < q {
        } else if x < q + 21 {
        } else if x < cont {
        } else {
            assert(x == cont);
        }
    }
}

} // verus!

verus! {

// ---- The emitter's builders ----

/// Appends [`xgr_loop`] at `h` to `out`, [`xgr_loop_u`] with the bail
/// class `u`.
fn xgr_loop_b(out: &mut Ops, h: usize, fail: usize, u: bool)
    requires
        h < 0x0800_0800,
        fail < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + if u {
            xgr_loop_u(h as int, fail as int)
        } else {
            xgr_loop(h as int, fail as int)
        },
{
    let ghost s0 = old(out)@;
    let n: usize = if u {
        24
    } else {
        15
    };
    out.push(super::btvalidate::cbx_x(h, 15, false, h + n));
    super::btxg::xg_b(out, h + 1, fail, u);
    out.push(Op::SubImm { d: 15, n: 15, imm: 1 });
    out.push(b_to_x(h + n - 1, h));
    proof {
        if u {
            assert(out@ =~= s0 + xgr_loop_u(h as int, fail as int));
        } else {
            assert(out@ =~= s0 + xgr_loop(h as int, fail as int));
        }
    }
}

/// Appends [`xgrep_insns_u`]' words at `q` to `out`, from its parts'
/// operands: block word `d`, the site `site`, the next head `nh`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn xgrep_seq_bu(out: &mut Ops, q: usize, d: u32, greedy: bool, site: u32, nh: usize, l: &BtLayout)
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
        final(out)@ == old(out)@ + (seq![Insn::LdrBlk { t: 15, k: d }] + xgr_loop_u(q + 1, l.back as int) + nlr_mid(d)
            + xgr_loop_u(xgru_h2(q as int), xgru_done(q as int)) + nlr_tail(
            xgru_done(q as int),
            l.lay(),
            site as int,
            nh as int,
            greedy,
        )),
{
    let ghost s0 = old(out)@;
    let h2 = q + 28;
    let done = q + 52;
    out.push(Op::LoadBlk { t: 15, k: d });
    xgr_loop_b(out, q + 1, l.back, true);
    let ghost o1 = out@;
    out.push(Op::Mov { d: 17, s: 2 });
    out.push(Op::AddReg { d: 14, n: 17, m: 15 });
    out.push(Op::LoadBlk { t: 15, k: d + 1 });
    let ghost o2 = out@;
    assert(o2 =~= o1 + nlr_mid(d));
    xgr_loop_b(out, h2, done, true);
    super::btnlrep::nlr_tail_b(out, done, l, site, nh, greedy);
    assert(out@ =~= s0 + (seq![Insn::LdrBlk { t: 15, k: d }] + xgr_loop_u(q + 1, l.back as int) + nlr_mid(d)
        + xgr_loop_u(xgru_h2(q as int), xgru_done(q as int)) + nlr_tail(
        xgru_done(q as int),
        l.lay(),
        site as int,
        nh as int,
        greedy,
    )));
}

/// Appends [`xgrl_insns_u`]' words at `q` to `out`.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub(crate) fn xgrl_seq_bu(out: &mut Ops, q: usize, d: u32, site: u32, nh: usize, l: &BtLayout, k: Ghost<int>)
    requires
        q < 0x0800_0010,
        d < 0x1000,
        nh < 0x0800_0000,
        l.back < 0x1000_0000,
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        l.fb < 0x1000,
        d == l.lay().dw[k@] as u32,
        site as int == l.lay().site[k@],
        nh as int == l.lay().heads[k@ + 2],
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + xgrl_insns_u(q as int, l.lay(), k@),
{
    let ghost s0 = old(out)@;
    let plen = 11 + 2 * (super::btvalidate::nv_x(l) as usize);
    let nx = q + 27 + plen;
    assert(nx as int == xgrl_nx_u(q as int, l.lay()));
    out.push(Op::LoadBlk { t: 15, k: d });
    xgr_loop_b(out, q + 1, l.back, true);
    out.push(Op::LoadBlk { t: 14, k: d + 1 });
    out.push(super::btvalidate::cbx_x(q + 26, 14, false, nx));
    super::btvalidate::push_b(out, q + 27, site, l);
    out.push(b_to_x(nx, nh));
    assert(out@ =~= s0 + xgrl_insns_u(q as int, l.lay(), k@));
}

/// Appends [`xgrl_res_insns_u`] at `q0` to `out`: the resume of the lazy
/// repeat of site `site` whose next head is `nh`, with the bail class.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub(crate) fn xgrl_res_bu(out: &mut Ops, q0: usize, site: u32, nh: usize, bounded: bool, l: &BtLayout, k: Ghost<int>)
    requires
        q0 < 0x0800_0000,
        nh < 0x0800_0000,
        l.back < 0x1000_0000,
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        l.fb < 0x1000,
        site as int == l.lay().site[k@],
        nh as int == l.lay().heads[k@ + 2],
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + xgrl_res_insns_u(q0 as int, l.lay(), k@, bounded),
{
    let ghost s0 = old(out)@;
    let ghost lay = l.lay();
    let plen = 11 + 2 * (super::btvalidate::nv_x(l) as usize);
    let q = q0 + 2;
    let p0: usize = if bounded {
        q0 + 26
    } else {
        q0 + 24
    };
    let cont = p0 + plen;
    assert(p0 as int == xgrl_p0_u(q0 as int, bounded));
    assert(cont as int == xgrl_p0_u(q0 as int, bounded) + push_len(lay));
    super::btvalidate::chg_b(out, q0, 1);
    out.push(super::btvalidate::cbx_x(q, 14, false, 4));
    super::btxg::xg_b(out, q + 1, l.back, true);
    let ghost o1 = out@;
    if bounded {
        out.push(Op::SubImm { d: 14, n: 14, imm: 1 });
        out.push(super::btvalidate::cbx_x(q + 23, 14, false, cont));
    }
    let ghost o2 = out@;
    assert(o2 =~= o1 + xgrl_cnt(q + 22, bounded, cont as int));
    super::btvalidate::push_b(out, p0, site, l);
    out.push(b_to_x(cont, nh));
    assert(out@ =~= s0 + xgrl_res_insns_u(q0 as int, lay, k@, bounded));
}

/// Appends [`xgrg_res_insns_u`] at `q0` to `out`: the resume of the
/// greedy repeat of site `site` whose next head is `nh`, with the bail
/// class.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub(crate) fn xgrg_res_bu(out: &mut Ops, q0: usize, site: u32, nh: usize, l: &BtLayout, k: Ghost<int>)
    requires
        q0 < 0x0800_0000,
        nh < 0x0800_0000,
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        l.fb < 0x1000,
        site as int == l.lay().site[k@],
        nh as int == l.lay().heads[k@ + 2],
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + xgrg_res_insns_u(q0 as int, l.lay(), k@),
{
    let ghost s0 = old(out)@;
    let ghost lay = l.lay();
    let plen = 11 + 2 * (super::btvalidate::nv_x(l) as usize);
    super::btvalidate::chg_b(out, q0, 1);
    let ghost o1 = out@;
    let q2 = q0 + 2;
    let cont = q2 + 29 + plen;
    assert(cont as int == q2 + 29 + push_len(lay));
    xgr_give_bu(out, q2, cont);
    let ghost o2 = out@;
    assert(o2 =~= o1 + xgr_give_u(q2 as int, cont as int));
    super::btvalidate::push_b(out, q2 + 29, site, l);
    out.push(b_to_x(cont, nh));
    assert(out@ =~= s0 + xgrg_res_insns_u(q0 as int, lay, k@));
}

/// Appends [`xgr_give_u`] at `q` to `out`.
pub(crate) fn xgr_give_bu(out: &mut Ops, q: usize, cont: usize)
    requires
        q + 29 < 0x4000_0000,
        cont < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + xgr_give_u(q as int, cont as int),
{
    let ghost s0 = old(out)@;
    let pp = q + 27;
    out.push(Op::CmpReg { n: 2, m: 14 });
    out.push(bc_x(q + 1, Cond::Ls, 4));
    out.push(Op::LoadBlk { t: 11, k: B_FLOOR });
    out.push(Op::CmpReg { n: 2, m: 11 });
    out.push(bc_x(q + 4, Cond::Ls, 4));
    out.push(Op::PrevPos { t: 2 });
    out.push(Op::LoadUnit { t: 9, m: 2 });
    out.push(Op::CmpWImm { n: 9, imm: 0x80 });
    out.push(bc_x(q + 8, Cond::Hs, 6));
    out.push(Op::CmpReg { n: 2, m: 14 });
    out.push(bc_x(q + 10, Cond::Ls, cont));
    out.push(Op::CmpReg { n: 2, m: 11 });
    out.push(bc_x(q + 12, Cond::Ls, pp));
    out.push(Op::CmpWImm { n: 9, imm: 0x0a });
    out.push(bc_x(q + 14, Cond::Ne, q + 22));
    out.push(Op::PrevPos { t: 2 });
    out.push(Op::LoadUnit { t: 9, m: 2 });
    out.push(Op::CmpWImm { n: 9, imm: 0x80 });
    out.push(bc_x(q + 18, Cond::Hs, 6));
    out.push(Op::CmpWImm { n: 9, imm: 0x0d });
    out.push(bc_x(q + 20, Cond::Eq, pp));
    out.push(b_to_x(q + 21, q + 26));
    out.push(Op::PrevPos { t: 2 });
    out.push(Op::LoadUnit { t: 9, m: 2 });
    out.push(Op::CmpWImm { n: 9, imm: 0x80 });
    out.push(bc_x(q + 25, Cond::Hs, 6));
    out.push(Op::IncPos);
    out.push(Op::CmpReg { n: 2, m: 14 });
    out.push(bc_x(q + 28, Cond::Ls, cont));
    proof {
        assert(b3_pc() == 6);
    }
    assert(out@ =~= s0 + xgr_give_u(q as int, cont as int));
}

/// Appends [`xgrep_insns`]' words at `q` to `out`, from its parts'
/// operands: block word `d`, the site `site`, the next head `nh`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn xgrep_seq_b(out: &mut Ops, q: usize, d: u32, greedy: bool, site: u32, nh: usize, l: &BtLayout)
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
        final(out)@ == old(out)@ + (seq![Insn::LdrBlk { t: 15, k: d }] + xgr_loop(q + 1, l.back as int) + nlr_mid(d)
            + xgr_loop(xgr_h2(q as int), xgr_done(q as int)) + nlr_tail(
            xgr_done(q as int),
            l.lay(),
            site as int,
            nh as int,
            greedy,
        )),
{
    let ghost s0 = old(out)@;
    let h2 = q + 19;
    let done = q + 34;
    out.push(Op::LoadBlk { t: 15, k: d });
    xgr_loop_b(out, q + 1, l.back, false);
    let ghost o1 = out@;
    out.push(Op::Mov { d: 17, s: 2 });
    out.push(Op::AddReg { d: 14, n: 17, m: 15 });
    out.push(Op::LoadBlk { t: 15, k: d + 1 });
    let ghost o2 = out@;
    assert(o2 =~= o1 + nlr_mid(d));
    xgr_loop_b(out, h2, done, false);
    super::btnlrep::nlr_tail_b(out, done, l, site, nh, greedy);
    assert(out@ =~= s0 + (seq![Insn::LdrBlk { t: 15, k: d }] + xgr_loop(q + 1, l.back as int) + nlr_mid(d) + xgr_loop(
        xgr_h2(q as int),
        xgr_done(q as int),
    ) + nlr_tail(xgr_done(q as int), l.lay(), site as int, nh as int, greedy)));
}

/// Appends [`xgrl_insns`]' words at `q` to `out`, from its parts'
/// operands: block word `d`, the site `site`, the next head `nh`.
pub(crate) fn xgrl_seq_b(out: &mut Ops, q: usize, d: u32, site: u32, nh: usize, l: &BtLayout)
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
        final(out)@ == old(out)@ + (seq![Insn::LdrBlk { t: 15, k: d }] + xgr_loop(q + 1, l.back as int) + seq![
            Insn::LdrBlk { t: 14, k: (d + 1) as u32 },
            cbx(q + 17, 14, false, xgrl_nx(q as int, l.lay())),
        ] + push_insns(xgrl_pp(q as int), site as int, l.lay()) + seq![b_to(xgrl_nx(q as int, l.lay()), nh as int)]),
{
    let ghost s0 = old(out)@;
    let plen = 11 + 2 * (super::btvalidate::nv_x(l) as usize);
    let nx = q + 18 + plen;
    assert(nx as int == xgrl_nx(q as int, l.lay()));
    out.push(Op::LoadBlk { t: 15, k: d });
    xgr_loop_b(out, q + 1, l.back, false);
    out.push(Op::LoadBlk { t: 14, k: d + 1 });
    out.push(super::btvalidate::cbx_x(q + 17, 14, false, nx));
    super::btvalidate::push_b(out, q + 18, site, l);
    out.push(b_to_x(nx, nh));
    assert(out@ =~= s0 + (seq![Insn::LdrBlk { t: 15, k: d }] + xgr_loop(q + 1, l.back as int) + seq![
        Insn::LdrBlk { t: 14, k: (d + 1) as u32 },
        cbx(q + 17, 14, false, xgrl_nx(q as int, l.lay())),
    ] + push_insns(xgrl_pp(q as int), site as int, l.lay()) + seq![b_to(xgrl_nx(q as int, l.lay()), nh as int)]));
}

/// Appends [`xgrl_res_insns`] at `q0` to `out`: the resume of the lazy
/// repeat of site `site` whose next head is `nh`.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub(crate) fn xgrl_res_b(out: &mut Ops, q0: usize, site: u32, nh: usize, bounded: bool, l: &BtLayout, k: Ghost<int>)
    requires
        q0 < 0x0800_0000,
        nh < 0x0800_0000,
        l.back < 0x1000_0000,
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        l.fb < 0x1000,
        site as int == l.lay().site[k@],
        nh as int == l.lay().heads[k@ + 2],
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + xgrl_res_insns(q0 as int, l.lay(), k@, bounded),
{
    let ghost s0 = old(out)@;
    let ghost lay = l.lay();
    let plen = 11 + 2 * (super::btvalidate::nv_x(l) as usize);
    let q = q0 + 2;
    let p0: usize = if bounded {
        q0 + 17
    } else {
        q0 + 15
    };
    let cont = p0 + plen;
    assert(p0 as int == xgrl_p0(q0 as int, bounded));
    assert(cont as int == xgrl_p0(q0 as int, bounded) + push_len(lay));
    super::btvalidate::chg_b(out, q0, 1);
    out.push(super::btvalidate::cbx_x(q, 14, false, 4));
    super::btxg::xg_b(out, q + 1, l.back, false);
    let ghost o1 = out@;
    if bounded {
        out.push(Op::SubImm { d: 14, n: 14, imm: 1 });
        out.push(super::btvalidate::cbx_x(q + 14, 14, false, cont));
    }
    let ghost o2 = out@;
    assert(o2 =~= o1 + xgrl_cnt(q + 13, bounded, cont as int));
    super::btvalidate::push_b(out, p0, site, l);
    out.push(b_to_x(cont, nh));
    assert(out@ =~= s0 + xgrl_res_insns(q0 as int, lay, k@, bounded));
}

/// Appends [`xgr_give`] at `q` to `out`.
pub(crate) fn xgr_give_b(out: &mut Ops, q: usize, cont: usize)
    requires
        q + 21 < 0x4000_0000,
        cont < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + xgr_give(q as int, cont as int),
{
    let ghost s0 = old(out)@;
    out.push(Op::CmpReg { n: 2, m: 14 });
    out.push(bc_x(q + 1, Cond::Ls, 4));
    out.push(Op::LoadBlk { t: 11, k: B_FLOOR });
    out.push(Op::CmpReg { n: 2, m: 11 });
    out.push(bc_x(q + 4, Cond::Ls, 4));
    out.push(Op::PrevPos { t: 2 });
    out.push(Op::CmpReg { n: 2, m: 14 });
    out.push(bc_x(q + 7, Cond::Ls, cont));
    out.push(Op::LoadUnit { t: 9, m: 2 });
    out.push(Op::CmpWImm { n: 9, imm: 0x0a });
    out.push(bc_x(q + 10, Cond::Ne, q + 19));
    out.push(Op::LoadBlk { t: 11, k: B_FLOOR });
    out.push(Op::CmpReg { n: 2, m: 11 });
    out.push(bc_x(q + 13, Cond::Ls, q + 19));
    out.push(Op::PrevPos { t: 2 });
    out.push(Op::LoadUnit { t: 9, m: 2 });
    out.push(Op::CmpWImm { n: 9, imm: 0x0d });
    out.push(bc_x(q + 17, Cond::Eq, q + 19));
    out.push(Op::IncPos);
    out.push(Op::CmpReg { n: 2, m: 14 });
    out.push(bc_x(q + 20, Cond::Ls, cont));
    assert(out@ =~= s0 + xgr_give(q as int, cont as int));
}

} // verus!

verus! {

// ---- The dispatch ----

/// `btsim::inst_ok` of a `RepeatOne` over `\X` at `k`:
/// `btnlrep::nlrep_ok`'s data words and site, a lazy repeat's too. It
/// reads no mode (`btsim::bt_code_u`): with the bail class (a UTF
/// program, whose code is checked against `btsim::nonutf`'s,
/// BT-X-rep-utf, #2319) the templates are the bail forms.
pub(crate) open spec fn xgrep_ok(p: Program<u8>, l: BtLay, k: int) -> bool {
    let (min, max, mode) = rep_args(p.insts@[k]);
    &&& min <= max
    &&& data_at(l, l.dw[k], min as int)
    &&& data_at(l, l.dw[k] + 1, rep_data(min, max, RepeatMode::Lazy))
    &&& if mode == RepeatMode::Possessive {
        l.site[k] == -1
    } else {
        0 <= l.site[k] < nsites(l)
    }
}

/// [`xgrep_code`] of a `RepeatOne` over `\X` from [`bt_code`]: `inst_ok`'s
/// [`xgrep_ok`], its body, its site's resume and the head after its item
/// charging.
pub(crate) proof fn lemma_xgrep_code(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int)
    requires
        bt_code(is, p, l),
        0 <= k < p.insts@.len(),
        p.insts@[k] is RepeatOne,
        p.insts@[k + 1] is ExtGrapheme,
    ensures
        xgrep_code(is, p, l, k),
{
    reveal(super::btsim::inst_ok);
    assert(super::btsim::inst_ok(p, l, k));
    super::btnative::lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    assert(super::btsim::goes_to(p.insts@[k], k, k + 2));
    if rep_args(p.insts@[k]).2 != RepeatMode::Possessive {
        let s = l.site[k];
        assert(l.sitek[s] == k);
        assert(at_code(is, l.res[s], super::btsim::resume_insns(p, l, l.sitek[s])));
        reveal(super::btsim::resume_insns);
        reveal(xgrep_res_of);
    }
}

/// The body's facts are its words', and start with [`bd`].
pub(crate) proof fn lemma_xgrep_f_len(q: int, l: BtLay, k: int, mode: RepeatMode)
    requires
        1 <= nv(l),
    ensures
        xgrep_f(l, mode).len() == xgrep_insns(q, l, k, mode).len(),
        xgrep_f(l, mode)[0] == bd(),
{
    lemma_xgrep_len(q, l, k, mode);
    reveal(xgrep_f);
    super::btrun::lemma_snap_len(0, nv(l));
    lemma_xgrl_len(q, l, k);
    lemma_xgrl_len_u(q, l, k);
    lemma_xgrep_len_u(q, l, k, mode);
}

/// `btcert::lemma_body_eq`'s line for a `\X` repeat: its body and its
/// facts are this module's.
pub(crate) proof fn lemma_body_xgrep_eq(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is RepeatOne,
        p.insts@[k + 1] is ExtGrapheme,
        1 <= nv(l),
    ensures
        super::btsim::body_insns(p, l, k, q) == xgrep_insns(q, l, k, rep_args(p.insts@[k]).2),
        super::btcert::body_f(p, l, k) == xgrep_f(l, rep_args(p.insts@[k]).2),
        super::btcert::body_f(p, l, k).len() == super::btsim::body_insns(p, l, k, q).len(),
        super::btcert::body_f(p, l, k).len() > 0 && super::btcert::body_f(p, l, k)[0] == bd(),
{
    reveal(super::btcert::body_f);
    lemma_xgrep_f_len(q, l, k, rep_args(p.insts@[k]).2);
    lemma_xgrep_len(q, l, k, rep_args(p.insts@[k]).2);
}

/// A `\X` repeat's body at `q` is certified (`btcert::lemma_body`'s arm).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_xgrep_cert(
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
        p.insts@[k + 1] is ExtGrapheme,
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    let mode = rep_args(p.insts@[k]).2;
    lemma_body_xgrep_eq(p, l, k, q);
    assert(xgrep_ok(p, l, k)) by {
        reveal(super::btsim::inst_ok);
    }
    assert(super::btsim::goes_to(p.insts@[k], k, k + 2));
    assert(k + 2 < p.insts@.len()) by {
        reveal(super::btsim::inst_ok);
    }
    assert(super::btcert::hd_at(fs, l, k + 2));
    lemma_xgrep_len(q, l, k, mode);
    if l.bail {
        // With the bail class (UTF mode, BT-X-rep-utf, #2319).
        reveal(xgrep_f);
        if mode == RepeatMode::Lazy {
            lemma_xgrl_len_u(q, l, k);
            lemma_xgrl_cert_u(is, fs, sh, l, k, q);
        } else {
            lemma_xgrep_len_u(q, l, k, mode);
            lemma_xgrep_cert_u(is, fs, sh, l, k, q, mode);
        }
    } else if mode == RepeatMode::Lazy {
        // The lazy form (part 2).
        reveal(xgrep_f);
        lemma_xgrl_len(q, l, k);
        lemma_xgrl_cert(is, fs, sh, l, k, q);
    } else {
        lemma_xgrep_cert(is, fs, sh, l, k, q, mode);
    }
}

/// A `\X` repeat's resume template at `q` is certified
/// (`btcert::lemma_res`'s arm).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_res_xgrep(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int)
    requires
        lctx(is, fs, sh, l),
        super::btcert::rres_pre(is, fs, l, p, k, q),
        p.insts@[k + 1] is ExtGrapheme,
    ensures
        super::btcert::res_f(p, l, k).len() == super::btsim::resume_insns(p, l, k).len() >= 1,
        super::btcert::res_f(p, l, k)[0] == rs(),
        forall|x: int| q <= x < q + super::btsim::resume_insns(p, l, k).len() ==> #[trigger] lok(is, fs, sh, x),
{
    assert(super::btsim::resume_insns(p, l, k) == xgrep_res_insns(p, q, l, k)) by {
        reveal(super::btsim::resume_insns);
    }
    assert(super::btcert::res_f(p, l, k) == xgrep_res_f(p, l, k)) by {
        reveal(super::btcert::res_f);
    }
    reveal(xgrep_res_of);
    reveal(xgrep_res_f_of);
    let (min, max, mode) = rep_args(p.insts@[k]);
    if l.bail {
        // With the bail class (UTF mode, BT-X-rep-utf, #2319).
        if mode == RepeatMode::Lazy {
            lemma_xgrl_res_len_u(q, l, k, max != u32::MAX);
            lemma_xgrl_res_cert_u(is, fs, sh, l, k, q, max != u32::MAX);
        } else {
            lemma_xgrg_res_len_u(q, l, k);
            lemma_xgrep_res_cert_u(is, fs, sh, l, k, q);
        }
    } else if mode == RepeatMode::Lazy {
        // The lazy form (part 2).
        lemma_xgrl_res_len(q, l, k, max != u32::MAX);
        lemma_xgrl_res_cert(is, fs, sh, l, k, q, max != u32::MAX);
    } else {
        lemma_xgrg_res_len(q, l, k);
        lemma_xgrep_res_cert(is, fs, sh, l, k, q);
    }
}

/// `btcert::lemma_res_f_len` for a `\X` repeat: the resume's facts are
/// its words', and start with `rs`.
pub(crate) proof fn lemma_res_f_len_xgrep(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is RepeatOne,
        p.insts@[k + 1] is ExtGrapheme,
        0 <= nv(l),
    ensures
        super::btcert::res_f(p, l, k).len() == super::btsim::resume_insns(p, l, k).len(),
        super::btcert::res_f(p, l, k).len() > 0 ==> super::btcert::res_f(p, l, k)[0] == rs(),
{
    reveal(super::btsim::resume_insns);
    reveal(super::btcert::res_f);
    reveal(xgrep_res_f_of);
    reveal(xgrep_res_of);
    lemma_xgrg_res_len(l.res[l.site[k]], l, k);
    lemma_xgrl_res_len(l.res[l.site[k]], l, k, rep_args(p.insts@[k]).1 != u32::MAX);
    lemma_xgrg_res_len_u(l.res[l.site[k]], l, k);
    lemma_xgrl_res_len_u(l.res[l.site[k]], l, k, rep_args(p.insts@[k]).1 != u32::MAX);
    super::btxg::lemma_xg_f(false);
    super::btxg::lemma_xg_f(true);
    super::btrun::lemma_snap_len(0, nv(l));
}

/// `btsim::inst_ok` of a `RepeatOne` over `\X`: [`xgrep_ok`], revealed
/// here alone.
pub(crate) proof fn lemma_xgrep_ok_of(p: Program<u8>, l: BtLay, k: int)
    requires
        super::btsim::inst_ok(p, l, k),
        p.insts@[k] is RepeatOne,
        p.insts@[k + 1] is ExtGrapheme,
    ensures
        xgrep_ok(p, l, k),
        k + 2 < p.insts@.len(),
{
    reveal(super::btsim::inst_ok);
}

/// `btvalidate::lemma_tmpl_len` for a `RepeatOne` over `\X`.
pub(crate) proof fn lemma_tmpl_len_xgrep(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is RepeatOne,
        p.insts@[k + 1] is ExtGrapheme,
        0 <= nv(l),
    ensures
        super::btsim::tmpl(p, l, k).len() == super::btvalidate::tmpl_len(p, l, k),
{
    reveal(super::btsim::tmpl);
    lemma_xgrep_len(l.heads[k] + chg_len(l.chg[k]), l, k, rep_args(p.insts@[k]).2);
}

} // verus!

verus! {

// ---- The emitter's checks, lengths and builders of the dispatch ----

/// `vm::bt::bt_scan`'s admission of the `RepeatOne` over `\X` at `i`:
/// greedy, possessive or lazy, its minimum at most its maximum; in UTF
/// mode too (BT-X-rep-utf, #2319), whose code is the bail forms'.
pub(crate) fn xgrep_scan_x<U>(p: &Program<U>, i: usize) -> (r: bool)
    requires
        i + 1 < p.insts@.len(),
        p.insts@[i as int] is RepeatOne,
        p.insts@[i + 1] is ExtGrapheme,
{
    match p.insts[i] {
        Inst::RepeatOne { min, max, .. } => min <= max,
        _ => false,
    }
}

/// The instruction at `k` is a `RepeatOne` over `\X`.
pub(crate) fn xgrep_at_x(p: &Program<u8>, k: usize) -> (r: bool)
    requires
        k < p.insts@.len(),
    ensures
        r == (p.insts@[k as int] is RepeatOne && k + 1 < p.insts@.len() && p.insts@[k + 1] is ExtGrapheme),
{
    matches!(p.insts[k], Inst::RepeatOne { .. }) && p.insts.len() - k > 1 && matches!(p.insts[k + 1], Inst::ExtGrapheme)
}

/// `btsim::inst_ok` of a `RepeatOne` over `\X` at `k`: [`xgrep_ok`],
/// computed.
pub(crate) fn xgrep_inst_ok_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is RepeatOne,
        k + 1 < p.insts@.len(),
        p.insts@[k + 1] is ExtGrapheme,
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
            k + 2 < n && min <= max && super::btvalidate::data_at_x(l, l.dw[k], min as u64) && super::btvalidate::data_at_x(
                l,
                l.dw[k] + 1,
                super::btvalidate::rep_data_x(min, max, RepeatMode::Lazy),
            ) && if matches!(mode, RepeatMode::Possessive) {
                none
            } else {
                site_ok
            }
        },
        _ => false,
    }
}

/// `btvalidate::tmpl_len` of a `RepeatOne` over `\X` at `k`: its charge,
/// then [`xgrep_len`].
pub(crate) fn xgrep_tmpl_len_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is RepeatOne,
        k + 1 < p.insts@.len(),
        p.insts@[k + 1] is ExtGrapheme,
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
    let push = 11 + 2 * (super::btvalidate::nv_x(l) as usize);
    // With the bail class (BT-X-rep-utf) each loop is 9 words longer.
    let u: usize = if l.bail {
        9
    } else {
        0
    };
    match p.insts[k] {
        // The lazy form (part 2).
        Inst::RepeatOne { mode: RepeatMode::Lazy, .. } => return c + 19 + u + push,
        _ => {},
    }
    let t: usize = match p.insts[k] {
        Inst::RepeatOne { mode, .. } => if matches!(mode, RepeatMode::Greedy) {
            3 + push
        } else {
            1
        },
        _ => 1,
    };
    c + 34 + 2 * u + t
}

/// `btvalidate::resume_len` of a `RepeatOne` over `\X` at `k`:
/// [`xgrep_res_len`].
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub(crate) fn xgrep_res_len_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is RepeatOne,
        k + 1 < p.insts@.len(),
        p.insts@[k + 1] is ExtGrapheme,
    ensures
        r as int == super::btvalidate::resume_len(*p, l.lay(), k as int),
        r <= 0x1000,
{
    let push = 11 + 2 * (super::btvalidate::nv_x(l) as usize);
    // With the bail class (BT-X-rep-utf) the cluster and the give-back
    // are 9 and 8 words longer.
    let (u, g): (usize, usize) = if l.bail {
        (9, 8)
    } else {
        (0, 0)
    };
    match p.insts[k] {
        // The lazy form (part 2).
        Inst::RepeatOne { max, mode: RepeatMode::Lazy, .. } => if max != u32::MAX {
            18 + u + push
        } else {
            16 + u + push
        },
        _ => 24 + g + push,
    }
}

/// Appends the body of the `RepeatOne` over `\X` at `k` at `q` to `out`
/// (`btvalidate::tmpl_b`'s arm): [`xgrep_insns`], stated as
/// `body_insns`.
pub(crate) fn xgrep_body_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is RepeatOne,
        k + 1 < p.insts@.len(),
        p.insts@[k + 1] is ExtGrapheme,
        super::btsim::inst_ok(*p, l.lay(), k as int),
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + super::btsim::body_insns(*p, l.lay(), k as int, q as int),
{
    let ghost lay = l.lay();
    proof {
        lemma_xgrep_ok_of(*p, lay, k as int);
    }
    let mode = match p.insts[k] {
        Inst::RepeatOne { mode, .. } => mode,
        _ => RepeatMode::Greedy,
    };
    let d = l.dw[k];
    assert(lay.dw[k as int] == d as int);
    let nh = l.heads[k + 2];
    assert(lay.heads[k + 2] == nh as int);
    let greedy = matches!(mode, RepeatMode::Greedy);
    let site = l.site[k];
    if !matches!(mode, RepeatMode::Possessive) {
        assert(lay.site[k as int] == site as int);
    }
    if l.bail {
        // With the bail class (UTF mode, BT-X-rep-utf, #2319).
        if matches!(mode, RepeatMode::Lazy) {
            xgrl_seq_bu(out, q, d, site, nh, l, Ghost(k as int));
        } else {
            xgrep_seq_bu(out, q, d, greedy, site, nh, l);
            proof {
                reveal(xgrep_insns_u);
            }
        }
        proof {
            lemma_xgrep_len(q as int, lay, k as int, mode);
        }
        return;
    }
    if matches!(mode, RepeatMode::Lazy) {
        // The lazy form (part 2).
        xgrl_seq_b(out, q, d, site, nh, l);
        proof {
            lemma_xgrep_len(q as int, lay, k as int, mode);
        }
        return;
    }
    xgrep_seq_b(out, q, d, greedy, site, nh, l);
    proof {
        lemma_xgrep_len(q as int, lay, k as int, mode);
    }
}

/// Appends the resume template of the greedy `RepeatOne` over `\X` at
/// `k`, of site `site`, at `q` to `out` (`btvalidate::resume_b`'s arm):
/// [`xgrep_res_insns`], stated as `resume_insns`.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub(crate) fn xgrep_res_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, site: u32, q: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] super::btsim::inst_ok(*p, l.lay(), j),
        l.site@[k as int] < l.res@.len(),
        site == l.site@[k as int],
        q == l.res@[site as int],
        p.insts@[k as int] is RepeatOne,
        k + 1 < p.insts@.len(),
        p.insts@[k + 1] is ExtGrapheme,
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
    let (lazy, bounded) = match p.insts[k] {
        Inst::RepeatOne { max, mode, .. } => (matches!(mode, RepeatMode::Lazy), max != u32::MAX),
        _ => (false, false),
    };
    if l.bail {
        // With the bail class (UTF mode, BT-X-rep-utf, #2319).
        if lazy {
            xgrl_res_bu(out, q, site, nh, bounded, l, Ghost(k as int));
        } else {
            xgrg_res_bu(out, q, site, nh, l, Ghost(k as int));
        }
        proof {
            reveal(super::btsim::resume_insns);
            reveal(xgrep_res_of);
        }
        assert(out@ =~= start + super::btsim::resume_insns(*p, lay, k as int));
        return;
    }
    if lazy {
        // The lazy form (part 2).
        xgrl_res_b(out, q, site, nh, bounded, l, Ghost(k as int));
        proof {
            reveal(super::btsim::resume_insns);
            reveal(xgrep_res_of);
        }
        assert(out@ =~= start + super::btsim::resume_insns(*p, lay, k as int));
        return;
    }
    let plen = 11 + 2 * (super::btvalidate::nv_x(l) as usize);
    super::btvalidate::chg_b(out, q, 1);
    let ghost o1 = out@;
    let q2 = q + 2;
    let cont = q2 + 21 + plen;
    xgr_give_b(out, q2, cont);
    let ghost o2 = out@;
    assert(o2 =~= o1 + xgr_give(q2 as int, cont as int));
    super::btvalidate::push_b(out, q2 + 21, site, l);
    out.push(b_to_x(cont, nh));
    proof {
        reveal(super::btsim::resume_insns);
        reveal(xgrep_res_of);
    }
    assert(out@ =~= start + super::btsim::resume_insns(*p, lay, k as int));
}

} // verus!
