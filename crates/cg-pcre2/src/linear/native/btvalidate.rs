//! JS3''s checker side for the backtracking profile: the code the encoder
//! emitted for a VM program is the code [`btsim::bt_code`] describes,
//! checked from the decoded words, the program and the class map
//! ([`validate_bt`]). With `btsim::lemma_bt_native`, a validated
//! program's native attempt answers as `vm_run_c`.
//!
//! [`validate_bt`] computes the layout itself: each instruction's site
//! and data words, each local item's class sets (checked against the
//! item, unit by unit, so the class map refines it), then each template's
//! length and from those the heads, the backtrack routine's place and the
//! resume templates'. It then rebuilds every template from the program and
//! the layout as operations (each builder is proved to push operations
//! whose aarch64 lowering is its `btsim` spec, the emitter's code) and
//! compares it with the decoded code. Nothing it computes is trusted: what
//! the layout says is checked against the program, and what the templates
//! say against the code.

// Word indexes and offsets are below `MAX_WORDS`, block words below 4096,
// classes below 256 and sites below 0x400.
#![allow(
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    clippy::cast_possible_wrap
)]
// Verus states what a `match` returns where `matches!` would hide it, and
// specifies `Vec::push` (the prologue is pushed word by word, not `vec!`).
#![allow(
    clippy::manual_range_contains,
    clippy::match_like_matches_macro,
    clippy::vec_init_then_push
)]

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btcheck::{Facts, Shape, cert_bt};
use super::btcheck::{check_decoded_bt, decode_words_bt};
use super::btenc::{
    B_AT, B_END, B_ENDANCHORED, B_FLOOR, B_HI, B_NOTBOL, B_NOTEMPTY, B_NOTEMPTY_ATSTART, B_NOTEOL,
    B_OFFSET, B_UNSET, B_ZERO, BtCode, MAX_WORDS, V0, charges, look_c_x, look_g_x, look1_x,
    vm_sizes,
};
#[cfg(verus_keep_ghost)]
use super::btlook::look_len;
#[cfg(verus_keep_ghost)]
use super::btscope::vscope;
#[cfg(verus_keep_ghost)]
use super::btsim::{
    BtLay, anchor_insns, anchor_len, b_to, back_insns, bc, bchk, bk, body_insns, bt_code,
    bt_code_u, cbw, cbx, chain_insns, charges_ok, chg_insns, chg_len, cls_insns, cls_len, count_eq,
    ctl_insns, d0, data_at, disp_insns, disp_tree, entry_pc, falls, fill_insns, fold_apart,
    fold_is, fold_ok, goes_to, gset, head0_pc, in_b, inst_ok, item_ok, item_units,
    lemma_code_nonutf, look_at_insns, look_insns, lunits_insns, lut_insns, match_insns, next_insns,
    next_pc, nl_unit, nonutf, nsites, nv, pa_len, peek_insns, peeks, pk_insns, pk_tail, pkw,
    pro_calls, probe_at, probe_before, prologue_insns, props_ok, push_insns, push_len, reads_nl,
    ref_insns, ref_len, ref_loop_insns, refi_insns, refi_len, rep_data, rep_insns, restore_insns,
    resume_insns, scal_insns, sets_ok, skip_insns, skip_len, skip_ok, skip_rej, snap_insns, srej,
    start_insns, state_insns, store_insns, straight, stub_insns, stub_len, stub_pc, takes,
    tests_ok, tmpl, trail_insns, unit_ok, units_insns, unset_ok, ut_insns, ut_len, vec_len, vec_ok,
    vin, vs_insns, vscan_insns, vscan2_insns, vstart, wb_insns, wb_len, zed_insns,
};
use super::btsim::{DISP_CHAIN_MAX, bk_x};
#[cfg(verus_keep_ghost)]
use super::btsim::{
    bscan_insns, refi_loop_insns, repush_insns, vend_insns, verb_insns, verb_ok, verb_res_insns,
};
#[cfg(verus_keep_ghost)]
use super::btsim::{cgrp_insns, clist_insns, cond_groups, cond_insns, cond_len, cond_ok};
#[cfg(verus_keep_ghost)]
use super::btsim::{count_insns, count_len, count_max, count_res, incr_cap, incr_insns};
#[cfg(verus_keep_ghost)]
use super::btsim::{disp_chain, disp_len};
#[cfg(verus_keep_ghost)]
use super::btsim::{
    gbehind_insns, gmove_insns, group_insns, group_ok, look1_insns, look1_part, mark_res_insns,
    marks_ok, scan_insns,
};
#[cfg(verus_keep_ghost)]
use super::btsim::{ref_groups, reflist_insns, reflist_len, reflist_ok, rsel_insns, rsel_len};
use super::check::{Cond, Insn};
#[cfg(verus_keep_ghost)]
use super::op::a64;
use super::op::{Op, Ops};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, rel19, rel26};
use super::validate::at_ops_exec;
use crate::vm::prog::{Anchor, Class, Condition, Inst, LookKind, Newline, Program, RepeatMode};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{VerbKind, count_inst, ctx_ok, no_cond, no_count, no_verb, plain, verb_kind};
#[cfg(verus_keep_ghost)]
use crate::vm::verify::{class_member, in_props, in_ranges, prop_spec};

verus! {

broadcast use super::btsim::lemma_bchk_len, super::btsim::lemma_bk, super::btsim::lemma_vs_len;

/// The layout [`validate_bt`] finds and checks ([`BtLay`] is its view):
/// each instruction's head word, the backtrack routine's, each site's
/// resume template, each instruction's site (`u32::MAX` for none) and
/// first data word, each site's instruction, each local item's class sets
/// per unit test, the class map and its classes, the variables, the VM's
/// frame and trail bytes, the program's data words (the block's from `V0`
/// plus the variables), and each instruction's charge and the calls
/// charged ahead for it ([`BtLay`]'s `chg` and `pre`).
#[derive(Debug)]
pub struct BtLayout {
    pub heads: Vec<usize>,
    pub back: usize,
    pub res: Vec<usize>,
    pub site: Vec<u32>,
    pub sitek: Vec<usize>,
    pub dw: Vec<u32>,
    pub ins: Vec<Vec<Vec<bool>>>,
    pub cls: Vec<u8>,
    pub ncl: u32,
    pub nslots: u32,
    pub nregs: u32,
    pub fb: u32,
    pub ub: u32,
    pub data: Vec<u64>,
    pub chg: Vec<u32>,
    pub pre: Vec<u32>,
    /// The next start's skip: whether each class may start a match
    /// (`btenc::skip_classes`), empty for none.
    pub skip: Vec<bool>,
    /// The bail class: the map's last class holds every unit at or above
    /// 0x80 and no other, and each unit test, probe and skip read bails on it
    /// (`btsim::bchk`).
    pub bail: bool,
    /// The skip scans 16 units a step for the units of one range, `vlo` and
    /// the `vspan` after it (`btsim::vec_ok`), as its classes take; with
    /// `vec2`, of two ranges, the second `vlo2` and the `vspan2` after it.
    pub vec: bool,
    pub vlo: u8,
    pub vspan: u8,
    pub vec2: bool,
    pub vlo2: u8,
    pub vspan2: u8,
    /// The first mark's site and the first lookaround mark's (BT-group):
    /// the groups' marks have the last sites, atomic groups' first.
    pub m0: u32,
    pub l0: u32,
    /// The first call's site and the first return's (BT-recurse): the
    /// calls' sites are `c0..e0`, the returns' `e0..m0`, past every
    /// ordinary site and before the groups' marks.
    pub c0: u32,
    pub e0: u32,
    /// The context map of a program with a verb (BT-verbs,
    /// `btscope::ctx_map`), empty otherwise.
    pub ctx: Vec<i64>,
    /// The program has a verb (BT-verbs): a context map, no bail class and
    /// no skip.
    pub verbs: bool,
    /// The fold table (BT-ref-i): the tables' lower-case map, which a
    /// caseless backreference compares its units through.
    pub fold: Vec<u8>,
    /// The program has a non-atomic lookaround (BT-napl, `btnapl`).
    pub napl: bool,
    /// The program sets a mark (BT-mark): the mark variable after the
    /// match start, and `B_LAST` past the variables (`btsim::vmark`,
    /// `btsim::blast`). False for every layout until BT-mark's templates.
    pub mark: bool,
    /// The program's lookarounds scan a substring (BT-scs, `btscs`): the
    /// x12 stub, the view guard and the scs templates. `layout_base` sets
    /// it for the admission's programs (`btscs::scs_x`).
    pub scs: bool,
    /// The program has a recursion's instruction (BT-link): the call
    /// link's word past the variables (`btsim::blink`).
    pub rec: bool,
}

impl BtLayout {
    /// The layout as the spec sees it.
    pub(crate) open spec fn lay(&self) -> BtLay {
        BtLay {
            heads: self.heads@.map_values(|h: usize| h as int),
            back: self.back as int,
            res: self.res@.map_values(|h: usize| h as int),
            site: self.site@.map_values(|s: u32| if s == u32::MAX { -1int } else { s as int }),
            sitek: self.sitek@.map_values(|h: usize| h as int),
            dw: self.dw@.map_values(|d: u32| d as int),
            ins: self.ins@.map_values(|v: Vec<Vec<bool>>| v@.map_values(|w: Vec<bool>| w@)),
            cls: self.cls@,
            ncl: self.ncl as int,
            nslots: self.nslots as int,
            nregs: self.nregs as int,
            fb: self.fb as int,
            ub: self.ub as int,
            data: self.data@.map_values(|d: u64| d as int),
            chg: self.chg@.map_values(|c: u32| c as int),
            pre: self.pre@.map_values(|c: u32| c as int),
            skip: self.skip@,
            bail: self.bail,
            vec: self.vec,
            vlo: self.vlo as int,
            vspan: self.vspan as int,
            vec2: self.vec2,
            vlo2: self.vlo2 as int,
            vspan2: self.vspan2 as int,
            m0: self.m0 as int,
            l0: self.l0 as int,
            c0: self.c0 as int,
            e0: self.e0 as int,
            ctx: super::btscope::ctx_view(self.ctx@),
            verbs: self.verbs,
            fold: self.fold@,
            napl: self.napl,
            scs: self.scs,
            mark: self.mark,
            rec: self.rec,
        }
    }

    /// The sizes the builders index by, and every place below 2^30.
    pub(crate) open spec fn sized(&self, p: Program<u8>) -> bool {
        let n = p.insts@.len();
        &&& 1 <= n < 0x1000
        &&& self.chg@.len() == n && self.pre@.len() == n
        &&& forall|k: int| 0 <= k < n ==> (#[trigger] self.chg@[k]) < 0x1000
        &&& self.heads@.len() == n && self.site@.len() == n && self.dw@.len() == n && self.ins@.len() == n
        &&& self.res@.len() == self.sitek@.len() && self.sitek@.len() <= 1023
        &&& forall|k: int| 0 <= k < n ==> (#[trigger] self.heads@[k]) < 0x0800_0000
        &&& forall|s: int| 0 <= s < self.res@.len() ==> (#[trigger] self.res@[s]) < 0x0800_0000
        &&& forall|k: int| 0 <= k < n ==> (#[trigger] self.dw@[k]) < 0x1000
        &&& forall|k: int| 0 <= k < n ==> #[trigger] self.site@[k] == u32::MAX || self.site@[k] < 1023
        &&& self.back < 0x1000_0000
        &&& 1 <= self.ncl <= 256
        &&& self.nslots <= super::btenc::MAX_VARS && self.nregs <= super::btenc::MAX_VARS && self.nslots
            + self.nregs + 1 <= super::btenc::MAX_VARS
        &&& self.mark ==> self.nslots + self.nregs + 2 <= super::btenc::MAX_VARS
        &&& self.fb < 0x1000 && self.ub < 0x1000
        &&& forall|k: int, j: int|
            0 <= k < n && 0 <= j < self.ins@[k]@.len() ==> (#[trigger] self.ins@[k]@[j])@.len() == self.ncl
    }
}

// ---- Branch fields ----

/// [`rel19`], for words below 2^30.
pub(crate) fn rel19_bt(from: usize, to: usize) -> (r: u32)
    requires
        from < 0x4000_0000,
        to < 0x4000_0000,
    ensures
        r == rel19(from as int, to as int),
{
    if to >= from {
        let d = (to - from) % 0x8_0000;
        d as u32
    } else {
        let a = from - to;
        let m = a % 0x8_0000;
        assert((-(a as int)) % 0x8_0000 == if m == 0 {
            0int
        } else {
            0x8_0000 - m as int
        }) by (nonlinear_arith)
            requires
                m as int == (a as int) % 0x8_0000,
                a > 0,
        ;
        if m == 0 {
            0
        } else {
            (0x8_0000 - m) as u32
        }
    }
}

/// [`rel26`], for words below 2^30.
fn rel26_bt(from: usize, to: usize) -> (r: u32)
    requires
        from < 0x4000_0000,
        to < 0x4000_0000,
    ensures
        r == rel26(from as int, to as int),
{
    if to >= from {
        let d = (to - from) % 0x400_0000;
        d as u32
    } else {
        let a = from - to;
        let m = a % 0x400_0000;
        assert((-(a as int)) % 0x400_0000 == if m == 0 {
            0int
        } else {
            0x400_0000 - m as int
        }) by (nonlinear_arith)
            requires
                m as int == (a as int) % 0x400_0000,
                a > 0,
        ;
        if m == 0 {
            0
        } else {
            (0x400_0000 - m) as u32
        }
    }
}

/// [`pro_calls`], computed.
pub(crate) fn pro_calls_x(l: &BtLayout) -> (r: Op)
    ensures
        a64(r) == pro_calls(l.lay()),
        r is LoadBlk,
{
    if l.skip.len() == 0 && !super::btscs::scs_flag(l) && !l.rec {
        Op::LoadBlk { t: 8, k: 0 }
    } else {
        Op::LoadBlk { t: 13, k: 1 }
    }
}

/// [`entry_pc`], computed.
pub(crate) fn entry_x(l: &BtLayout) -> (r: usize)
    requires
        l.back < 0x1000_0000,
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        l.sitek@.len() <= 1023,
    ensures
        r as int == entry_pc(l.lay()),
        r < 0x1000_2000,
{
    if l.skip.len() == 0 && !super::btscs::scs_flag(l) && !l.rec {
        8
    } else {
        let dl = disp_len_x(l.sitek.len());
        assert(nsites(l.lay()) == l.sitek@.len() && dl == disp_len(l.lay()));
        l.back + 11 + 2 * (nv_x(l) as usize) + dl
    }
}

/// [`b_to`].
pub(crate) fn b_to_x(from: usize, to: usize) -> (r: Op)
    requires
        from < 0x4000_0000,
        to < 0x4000_0000,
    ensures
        a64(r) == b_to(from as int, to as int),
        r is Jump,
{
    Op::Jump { imm: rel26_bt(from, to) }
}

/// [`bc`].
pub(crate) fn bc_x(from: usize, cond: Cond, to: usize) -> (r: Op)
    requires
        from < 0x4000_0000,
        to < 0x4000_0000,
    ensures
        a64(r) == bc(from as int, cond, to as int),
        r is Br,
{
    Op::Br { cond, imm: rel19_bt(from, to) }
}

/// [`cbw`].
fn cbw_x(from: usize, r: u32, nz: bool, to: usize) -> (i: Op)
    requires
        from < 0x4000_0000,
        to < 0x4000_0000,
    ensures
        a64(i) == cbw(from as int, r, nz, to as int),
        i is BrW,
{
    Op::BrW { r, nz, imm: rel19_bt(from, to) }
}

/// [`cbx`].
pub(crate) fn cbx_x(from: usize, r: u32, nz: bool, to: usize) -> (i: Op)
    requires
        from < 0x4000_0000,
        to < 0x4000_0000,
    ensures
        a64(i) == cbx(from as int, r, nz, to as int),
        i is BrX,
{
    Op::BrX { r, nz, imm: rel19_bt(from, to) }
}

// ---- The template builders ----

/// [`count_eq`] of `true` over `0..n`.
fn count_true(ins: &Vec<bool>, n: u32) -> (r: u32)
    requires
        n <= ins@.len(),
        n <= 256,
    ensures
        r as int == count_eq(ins@, true, 0, n as int),
        r <= n,
{
    let mut r: u32 = 0;
    let mut c: u32 = n;
    while c > 0
        invariant
            c <= n <= ins@.len(),
            n <= 256,
            r as int == count_eq(ins@, true, c as int, n as int),
            r <= n - c,
        decreases c,
    {
        c -= 1;
        if ins[c as usize] {
            r += 1;
        }
    }
    r
}

/// Appends [`chain_insns`] from `pc` over `0..n` to `out`; returns the
/// word after it.
fn chain_b(out: &mut Ops, pc: usize, ins: &Vec<bool>, take: bool, n: u32, to: usize) -> (r: usize)
    requires
        n <= ins@.len(),
        n <= 256,
        pc < 0x3000_1000,
        to < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + chain_insns(pc as int, ins@, take, 0, n as int, to as int),
        r <= pc + 512,
        final(out)@.len() == old(out)@.len() + (r - pc),
{
    let ghost start = old(out)@;
    let mut c: u32 = 0;
    let mut q = pc;
    while c < n
        invariant
            out.low(),
            n <= ins@.len(),
            n <= 256,
            c <= n,
            pc <= q <= pc + 2 * c,
            pc < 0x3000_1000,
            out@.len() == start.len() + (q - pc),
            to < 0x4000_0000,
            out@ + chain_insns(q as int, ins@, take, c as int, n as int, to as int) == start + chain_insns(
                pc as int,
                ins@,
                take,
                0,
                n as int,
                to as int,
            ),
        decreases n - c,
    {
        let ghost before = out@;
        if ins[c as usize] == take {
            let a = Op::CmpWImm { n: 9, imm: c };
            let b = bc_x(q + 1, Cond::Eq, to);
            out.push(a);
            out.push(b);
            assert(out@ =~= before + seq![a64(a), a64(b)]);
            assert(chain_insns(q as int, ins@, take, c as int, n as int, to as int) == seq![a64(a), a64(b)] + chain_insns(
                q + 2,
                ins@,
                take,
                c + 1,
                n as int,
                to as int,
            ));
            assert(before + chain_insns(q as int, ins@, take, c as int, n as int, to as int) =~= out@ + chain_insns(
                q + 2,
                ins@,
                take,
                c + 1,
                n as int,
                to as int,
            ));
            q += 2;
        }
        c += 1;
    }
    assert(chain_insns(q as int, ins@, take, n as int, n as int, to as int) == Seq::<Insn>::empty());
    assert(out@ =~= start + chain_insns(pc as int, ins@, take, 0, n as int, to as int));
    q
}

/// Appends [`ut_insns`] at `q` to `out`.
/// Appends [`bchk`] at `pc` to `out`: the bail class's compare and branch
/// when `bb`.
fn bchk_b(out: &mut Ops, pc: usize, n: u32, bb: bool)
    requires
        n <= 256,
        bb ==> 1 <= n,
        pc < 0x3000_1000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + bchk(pc as int, n as int, bb),
{
    let ghost start = old(out)@;
    reveal(bchk);
    if bb {
        out.push(Op::CmpWImm { n: 9, imm: n - 1 });
        out.push(bc_x(pc + 1, Cond::Eq, 6));
    }
    assert(out@ =~= start + bchk(pc as int, n as int, bb));
}

#[verifier::spinoff_prover]
pub(crate) fn ut_b(out: &mut Ops, q: usize, ins: &Vec<bool>, n: u32, bb: bool, fail: usize)
    requires
        n <= ins@.len(),
        1 <= n <= 256,
        q < 0x3000_0000,
        fail < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + ut_insns(q as int, ins@, n as int, bb, fail as int),
        final(out)@.len() <= old(out)@.len() + 520,
{
    let ghost start = old(out)@;
    reveal(ut_insns);
    let k = count_true(ins, n);
    let a0 = Op::CmpPosLen;
    let a1 = bc_x(q + 1, Cond::Hs, fail);
    if k >= n {
        out.push(a0);
        out.push(a1);
        out.push(Op::IncPos);
        assert(out@ =~= start + ut_insns(q as int, ins@, n as int, bb, fail as int));
    } else {
        let take = k <= n - k;
        assert(take == takes(ins@, n as int));
        let m = if take {
            k
        } else {
            n - k
        };
        let h = q + 4 + bk_x(bb);
        let ok = h + 2 * (m as usize) + if take {
            1
        } else {
            0
        };
        out.push(a0);
        out.push(a1);
        out.push(Op::LoadUnit { t: 9, m: 2 });
        out.push(Op::LoadTable { t: 9, b: 5 });
        bchk_b(out, q + 4, n, bb);
        let ghost mid = out@;
        let _ = chain_b(
            out,
            h,
            ins,
            take,
            n,
            if take {
                ok
            } else {
                fail
            },
        );
        let ghost mid2 = out@;
        if take {
            out.push(b_to_x(ok - 1, fail));
        }
        out.push(Op::IncPos);
        let ghost spec_t = ut_insns(q as int, ins@, n as int, bb, fail as int);
        assert(out@ =~= start + spec_t);
    }
}

/// [`nl_unit`].
pub(crate) fn nl_unit_x(nl: Newline) -> (r: u32)
    ensures
        r as int == nl_unit(nl),
{
    match nl {
        Newline::Lf => 10,
        Newline::Cr => 13,
        Newline::Nul => 0,
        _ => 256,
    }
}

/// [`reads_nl`].
fn reads_nl_x(a: Anchor) -> (r: bool)
    ensures
        r == reads_nl(a),
{
    match a {
        Anchor::SubjectEndOrNewline | Anchor::CircMultiline { .. } | Anchor::DollarMultiline => true,
        Anchor::Dollar { endonly } => !endonly,
        _ => false,
    }
}

/// [`props_ok`]: each property item's operand is one the tables take.
pub(crate) fn props_ok_x(c: &Class) -> (r: bool)
    ensures
        r == props_ok(*c),
{
    let mut j = 0;
    while j < c.props.len()
        invariant
            j <= c.props@.len(),
            forall|i: int| 0 <= i < j ==> crate::vm::unicode::operand_ok(#[trigger] c.props@[i].prop),
        decreases c.props@.len() - j,
    {
        if !crate::vm::unicode::operand_known(c.props[j].prop) {
            return false;
        }
        j += 1;
    }
    true
}

/// [`class_member`] of a class whose property items decide ([`props_ok`]):
/// the bitmap, the ranges, then each property ([`crate::vm::unicode::prop_holds`]).
pub(crate) fn class_has(c: &Class, u: u32) -> (r: bool)
    requires
        props_ok(*c),
    ensures
        r == class_member(*c, u),
{
    let mut hit = false;
    let mut j = 0;
    while j < c.ranges.len()
        invariant
            j <= c.ranges@.len(),
            hit == exists|i: int| 0 <= i < j && #[trigger] c.ranges@[i].0 <= u && u <= c.ranges@[i].1,
        decreases c.ranges@.len() - j,
    {
        let (lo, hi) = c.ranges[j];
        proof {
            if lo <= u && u <= hi {
                assert(0 <= j < j + 1 && c.ranges@[j as int].0 <= u && u <= c.ranges@[j as int].1);
            }
            if !(lo <= u && u <= hi) && !hit {
                assert forall|i: int| 0 <= i < j + 1 implies !(#[trigger] c.ranges@[i].0 <= u && u <= c.ranges@[i].1) by {
                    if i < j {
                    }
                }
            }
        }
        if lo <= u && u <= hi {
            hit = true;
        }
        j += 1;
    }
    proof {
        assert(hit == in_ranges(c.ranges@, u));
    }
    let mut in_p = false;
    let mut k = 0;
    while k < c.props.len()
        invariant
            props_ok(*c),
            k <= c.props@.len(),
            in_p == exists|i: int| 0 <= i < k && #[trigger] prop_spec(c.props@[i], u),
        decreases c.props@.len() - k,
    {
        let b = match crate::vm::unicode::prop_holds(&c.props[k], u) {
            Ok(b) => b,
            Err(_) => {
                proof {
                    assert(crate::vm::unicode::operand_ok(c.props@[k as int].prop));
                }
                return false;
            },
        };
        proof {
            if b {
                assert(0 <= k < k + 1 && prop_spec(c.props@[k as int], u));
            }
            if !b && !in_p {
                assert forall|i: int| 0 <= i < k + 1 implies !#[trigger] prop_spec(c.props@[i], u) by {
                    if i < k {
                    }
                }
            }
        }
        if b {
            in_p = true;
        }
        k += 1;
    }
    proof {
        assert(in_p == in_props(c.props@, u));
    }
    (c.bit(u) || hit || in_p) != c.negated
}

/// [`unit_ok`] for an item [`item_ok`] admits.
pub(crate) fn unit_ok_x(p: &Program<u8>, inst: Inst, j: usize, u: u32) -> (r: bool)
    requires
        tests_ok(*p, inst),
        (j as int) < item_units(*p, inst),
        u < 256,
    ensures
        r == unit_ok(*p, inst, j as int, u as int),
{
    match inst {
        Inst::Char(c) => u == c,
        Inst::CharCaseless(a, b) => u == a || u == b,
        Inst::NotChar(c) => u != c,
        Inst::NotCharCaseless(a, b) => u != a && u != b,
        Inst::Any | Inst::AnyUnit => true,
        Inst::AnyNotNewline => u != nl_unit_x(p.newline),
        Inst::Class(i) => class_has(&p.classes[i as usize], u),
        Inst::Literal(i) => u == p.literals[i as usize][j] as u32,
        Inst::WordBoundary { .. } => p.tables.is_word(u as u8),
        Inst::Assert(_) => u == nl_unit_x(p.newline),
        Inst::Prop { prop, negated } => super::btprop::prop_unit_x(prop, negated, u),
        Inst::PropWide { prop, negated } => u < 0x80 && super::btprop::prop_unit_x(prop, negated, u),
        _ => false,
    }
}

/// [`item_ok`].
pub(crate) fn item_ok_x(p: &Program<u8>, inst: Inst, lit: bool) -> (r: bool)
    ensures
        r == item_ok(*p, inst, lit),
{
    match inst {
        Inst::Char(_) | Inst::CharCaseless(_, _) | Inst::NotChar(_) | Inst::NotCharCaseless(_, _) | Inst::Any
        | Inst::AnyUnit => true,
        Inst::AnyNotNewline => nl_unit_x(p.newline) < 256,
        Inst::Class(i) => (i as usize) < p.classes.len() && props_ok_x(&p.classes[i as usize]),
        Inst::Literal(i) => lit && (i as usize) < p.literals.len() && 1 <= p.literals[i as usize].len()
            && p.literals[i as usize].len() <= 64,
        Inst::Prop { .. } => super::btprop::prop_item_x(inst),
        _ => false,
    }
}

/// [`item_units`] for an item [`item_ok`] admits.
pub(crate) fn item_units_x(p: &Program<u8>, inst: Inst) -> (r: usize)
    requires
        tests_ok(*p, inst),
    ensures
        r as int == item_units(*p, inst),
        1 <= r <= 64,
{
    match inst {
        Inst::Literal(i) => p.literals[i as usize].len(),
        _ => 1,
    }
}

/// Whether `inst` is a local item no unit passes as its first unit test
/// (BT-nounit, #1717): in UTF mode its code bails at every unit at or
/// above 0x80 it reads and fails on the rest. A route only
/// (`vm::bt::any_no_unit_x`): nothing a contract says depends on it.
pub(crate) fn no_unit_x(p: &Program<u8>, inst: Inst) -> bool {
    if !item_ok_x(p, inst, true) {
        return false;
    }
    let mut u: u32 = 0;
    while u < 256
        invariant
            tests_ok(*p, inst),
            0 < item_units(*p, inst),
        decreases 256 - u,
    {
        if unit_ok_x(p, inst, 0, u) {
            return false;
        }
        u += 1;
    }
    true
}

/// The view [`BtLayout::lay`] takes of a local item's class sets.
pub(crate) open spec fn sets_view(v: Vec<Vec<bool>>) -> Seq<Seq<bool>> {
    v@.map_values(|w: Vec<bool>| w@)
}

/// The class map `cls` refines the unit tests of `inst`: two units of one
/// class pass or fail each test together.
pub(crate) open spec fn refines(p: Program<u8>, inst: Inst, cls: Seq<u8>) -> bool {
    forall|j: int, u: int, v: int|
        #![trigger unit_ok(p, inst, j, u), unit_ok(p, inst, j, v)]
        0 <= j < item_units(p, inst) && 0 <= u < 256 && 0 <= v < 256 && cls[u] == cls[v] ==> unit_ok(p, inst, j, u)
            == unit_ok(p, inst, j, v)
}

/// [`refines`] but for the units of the bail class (the last of `n`, with
/// `bail`): what a map with one refines, the other units keeping theirs.
pub(crate) open spec fn refines_b(p: Program<u8>, inst: Inst, cls: Seq<u8>, n: int, bail: bool) -> bool {
    forall|j: int, u: int, v: int|
        #![trigger unit_ok(p, inst, j, u), unit_ok(p, inst, j, v)]
        0 <= j < item_units(p, inst) && 0 <= u < 256 && 0 <= v < 256 && cls[u] == cls[v] && !(bail && cls[u] as int == n - 1)
            ==> unit_ok(p, inst, j, u) == unit_ok(p, inst, j, v)
}

/// `sets` are `inst`'s class sets over the map `cls` of `n` classes, as
/// [`item_sets_x`] builds them: one per unit test, and a class is in a
/// test's set when one of its units passes the test.
pub(crate) open spec fn sets_of(p: Program<u8>, inst: Inst, cls: Seq<u8>, n: int, bail: bool, sets: Seq<Seq<bool>>) -> bool {
    &&& sets.len() == item_units(p, inst)
    &&& forall|j: int| 0 <= j < sets.len() ==> (#[trigger] sets[j]).len() == n
    &&& forall|j: int, c: int|
        0 <= j < sets.len() && 0 <= c < n ==> #[trigger] sets[j][c] == (!(bail && c == n - 1) && exists|u: int|
            0 <= u < 256 && cls[u] as int == c && #[trigger] unit_ok(p, inst, j, u))
}

/// Sets built from a map that refines the item are the item's
/// ([`sets_ok`]).
pub(crate) proof fn lemma_sets_ok(p: Program<u8>, l: BtLay, inst: Inst, sets: Seq<Seq<bool>>)
    requires
        l.cls.len() == 256,
        forall|u: int| 0 <= u < 256 ==> (#[trigger] l.cls[u] as int) < l.ncl,
        refines_b(p, inst, l.cls, l.ncl, l.bail),
        sets_of(p, inst, l.cls, l.ncl, l.bail, sets),
    ensures
        sets_ok(p, l, inst, sets),
{
    assert forall|j: int, u: int| 0 <= j < sets.len() && 0 <= u < 256 && !in_b(l, u) implies #[trigger] unit_ok(
        p,
        inst,
        j,
        u,
    ) == sets[j][l.cls[u] as int] by {
        let c = l.cls[u] as int;
        assert(sets[j][c] == exists|v: int| 0 <= v < 256 && l.cls[v] as int == c && #[trigger] unit_ok(p, inst, j, v));
        if unit_ok(p, inst, j, u) {
            assert(0 <= u < 256 && l.cls[u] as int == c && unit_ok(p, inst, j, u));
        } else if sets[j][c] {
            let v = choose|v: int| 0 <= v < 256 && l.cls[v] as int == c && #[trigger] unit_ok(p, inst, j, v);
            assert(unit_ok(p, inst, j, v) == unit_ok(p, inst, j, u));
        }
    }
    if l.bail {
        assert((l.cls[0] as int) < l.ncl);
        assert forall|j: int| 0 <= j < sets.len() implies !(#[trigger] sets[j])[l.ncl - 1] by {
            assert(sets[j][l.ncl - 1] == (!(l.bail && l.ncl - 1 == l.ncl - 1) && exists|u: int|
                0 <= u < 256 && l.cls[u] as int == l.ncl - 1 && #[trigger] unit_ok(p, inst, j, u)));
        }
    }
}

/// BT-nounit (#1717): the class set of a unit test no unit passes is
/// empty, so its code fails on every unit (`btemit::class_map` takes such
/// a test; `btutf::lemma_no_unit_utf` is UTF mode's answer below 0x80).
pub(crate) proof fn lemma_sets_empty(
    p: Program<u8>,
    inst: Inst,
    cls: Seq<u8>,
    n: int,
    bail: bool,
    sets: Seq<Seq<bool>>,
    j: int,
)
    requires
        sets_of(p, inst, cls, n, bail, sets),
        0 <= j < sets.len(),
        forall|u: int| 0 <= u < 256 ==> !#[trigger] unit_ok(p, inst, j, u),
    ensures
        forall|c: int| 0 <= c < n ==> !#[trigger] sets[j][c],
{
}

/// The class sets of each unit test of the local item `inst`, from the
/// class map `cls` of `n` classes: a class is in a test's set when one of
/// its units passes the test.
fn item_sets_x(p: &Program<u8>, inst: Inst, cls: &Vec<u8>, n: u32, bail: bool) -> (r: Vec<Vec<bool>>)
    requires
        tests_ok(*p, inst),
        cls@.len() == 256,
        1 <= n <= 256,
        forall|u: int| 0 <= u < 256 ==> (#[trigger] cls@[u] as int) < n,
    ensures
        r@.len() == item_units(*p, inst),
        forall|j: int| 0 <= j < r@.len() ==> (#[trigger] r@[j])@.len() == n,
        sets_of(*p, inst, cls@, n as int, bail, sets_view(r)),
{
    let units = item_units_x(p, inst);
    let mut sets: Vec<Vec<bool>> = Vec::new();
    let mut j = 0;
    while j < units
        invariant
            tests_ok(*p, inst),
            units as int == item_units(*p, inst),
            cls@.len() == 256,
            1 <= n <= 256,
            forall|u: int| 0 <= u < 256 ==> (#[trigger] cls@[u] as int) < n,
            j <= units,
            sets@.len() == j,
            forall|q: int| 0 <= q < sets@.len() ==> (#[trigger] sets@[q])@.len() == n,
            forall|q: int, c: int|
                0 <= q < j && 0 <= c < n ==> #[trigger] sets@[q]@[c] == (!(bail && c == n - 1) && exists|u: int|
                    0 <= u < 256 && cls@[u] as int == c && #[trigger] unit_ok(*p, inst, q, u)),
        decreases units - j,
    {
        let mut s: Vec<bool> = Vec::new();
        while s.len() < n as usize
            invariant
                s@.len() <= n,
                forall|c: int| 0 <= c < s@.len() ==> !#[trigger] s@[c],
            decreases n - s@.len(),
        {
            s.push(false);
        }
        let mut u: u32 = 0;
        while u < 256
            invariant
                tests_ok(*p, inst),
                (j as int) < item_units(*p, inst),
                cls@.len() == 256,
                forall|w: int| 0 <= w < 256 ==> (#[trigger] cls@[w] as int) < n,
                s@.len() == n,
                u <= 256,
                forall|c: int|
                    0 <= c < n ==> #[trigger] s@[c] == exists|w: int|
                        0 <= w < u && cls@[w] as int == c && #[trigger] unit_ok(*p, inst, j as int, w),
            decreases 256 - u,
        {
            let ghost before = s@;
            let ok = unit_ok_x(p, inst, j, u);
            if ok {
                s.set(cls[u as usize] as usize, true);
            }
            proof {
                assert forall|c: int| 0 <= c < n implies #[trigger] s@[c] == exists|w: int|
                    0 <= w < u + 1 && cls@[w] as int == c && #[trigger] unit_ok(*p, inst, j as int, w) by {
                    if ok && c == cls@[u as int] as int {
                        assert(0 <= u < u + 1 && cls@[u as int] as int == c && unit_ok(*p, inst, j as int, u as int));
                    } else {
                        assert(s@[c] == before[c]);
                        if exists|w: int| 0 <= w < u + 1 && cls@[w] as int == c && #[trigger] unit_ok(*p, inst, j as int, w) {
                            let w = choose|w: int| 0 <= w < u + 1 && cls@[w] as int == c && #[trigger] unit_ok(*p, inst, j as int, w);
                            assert(w != u);
                        }
                    }
                }
            }
            u += 1;
        }
        let ghost full = s@;
        if bail {
            s.set((n - 1) as usize, false);
        }
        assert forall|c: int| 0 <= c < n implies #[trigger] s@[c] == (!(bail && c == n - 1) && exists|w: int|
            0 <= w < 256 && cls@[w] as int == c && #[trigger] unit_ok(*p, inst, j as int, w)) by {
            if !(bail && c == n - 1) {
                assert(s@[c] == full[c]);
            }
        }
        sets.push(s);
        j += 1;
    }
    proof {
        let sv = sets_view(sets);
        assert forall|q: int, c: int| 0 <= q < sv.len() && 0 <= c < n implies #[trigger] sv[q][c] == (!(bail && c == n - 1) && exists|u: int|
            0 <= u < 256 && cls@[u] as int == c && #[trigger] unit_ok(*p, inst, q, u)) by {
            assert(sv[q] == sets@[q]@);
        }
    }
    sets
}

/// [`sets_ok`]: the class map refines every unit test of `inst`.
fn sets_ok_x(p: &Program<u8>, l: &BtLayout, inst: Inst, sets: &Vec<Vec<bool>>) -> (r: bool)
    requires
        tests_ok(*p, inst),
        l.cls@.len() == 256,
        forall|u: int| 0 <= u < 256 ==> (#[trigger] l.cls@[u] as int) < l.ncl,
    ensures
        r == sets_ok(*p, l.lay(), inst, sets_view(*sets)),
{
    let ghost sv = sets_view(*sets);
    let units = item_units_x(p, inst);
    if sets.len() != units {
        return false;
    }
    let mut j = 0;
    while j < units
        invariant
            tests_ok(*p, inst),
            units as int == item_units(*p, inst),
            sets@.len() == units,
            sv == sets_view(*sets),
            l.cls@.len() == 256,
            forall|u: int| 0 <= u < 256 ==> (#[trigger] l.cls@[u] as int) < l.ncl,
            j <= units,
            forall|q: int| 0 <= q < j ==> (#[trigger] sv[q]).len() == l.ncl,
            forall|q: int, u: int|
                0 <= q < j && 0 <= u < 256 && !in_b(l.lay(), u) ==> #[trigger] unit_ok(*p, inst, q, u) == sv[q][l.cls@[u] as int],
            l.bail ==> forall|q: int| 0 <= q < j ==> !(#[trigger] sv[q])[l.ncl - 1],
        decreases units - j,
    {
        if sets[j].len() != l.ncl as usize {
            proof {
                assert(sv[j as int].len() != l.lay().ncl);
            }
            return false;
        }
        let mut u: u32 = 0;
        while u < 256
            invariant
                tests_ok(*p, inst),
                (j as int) < item_units(*p, inst),
                units as int == item_units(*p, inst),
                sets@.len() == units,
                sv == sets_view(*sets),
                sets@[j as int]@.len() == l.ncl,
                l.cls@.len() == 256,
                forall|u: int| 0 <= u < 256 ==> (#[trigger] l.cls@[u] as int) < l.ncl,
                j < units,
                forall|q: int| 0 <= q < j ==> (#[trigger] sv[q]).len() == l.ncl,
                forall|q: int, w: int|
                    0 <= q < j && 0 <= w < 256 && !in_b(l.lay(), w) ==> #[trigger] unit_ok(*p, inst, q, w) == sv[q][l.cls@[w] as int],
                l.bail ==> forall|q: int| 0 <= q < j ==> !(#[trigger] sv[q])[l.ncl - 1],
                forall|w: int| 0 <= w < u && !in_b(l.lay(), w) ==> #[trigger] unit_ok(*p, inst, j as int, w) == sv[j as int][l.cls@[w] as int],
                u <= 256,
            decreases 256 - u,
        {
            if !(l.bail && l.cls[u as usize] as u32 == l.ncl - 1) && unit_ok_x(p, inst, j, u) != sets[j][l.cls[u as usize] as usize] {
                proof {
                    assert(!sets_ok(*p, l.lay(), inst, sv)) by {
                        assert(!(unit_ok(*p, inst, j as int, u as int) == sv[j as int][l.cls@[u as int] as int]));
                    }
                }
                return false;
            }
            u += 1;
        }
        assert((l.cls@[0] as int) < l.ncl);
        if l.bail && sets[j][(l.ncl - 1) as usize] {
            proof {
                assert(!sets_ok(*p, l.lay(), inst, sv)) by {
                    assert(sv[j as int][l.ncl - 1]);
                }
            }
            return false;
        }
        j += 1;
    }
    proof {
        assert(sv.len() == item_units(*p, inst));
        assert(l.lay().cls == l.cls@);
        assert(l.lay().ncl == l.ncl as int);
        assert(l.lay().bail == l.bail);
    }
    true
}

/// [`ut_insns`] starts with the bound's compare, not a `bti`.
proof fn lemma_ut_first(q: int, ins: Seq<bool>, n: int, bb: bool, fail: int)
    ensures
        ut_insns(q, ins, n, bb, fail).len() > 0,
        ut_insns(q, ins, n, bb, fail)[0] is CmpX2X1,
{
    reveal(ut_insns);
}

/// Appends [`units_insns`] at `q` over the class sets `sets` to `out`.
fn units_b(out: &mut Ops, q: usize, sets: &Vec<Vec<bool>>, n: u32, bb: bool, fail: usize)
    requires
        1 <= n <= 256,
        forall|j: int| 0 <= j < sets@.len() ==> (#[trigger] sets@[j])@.len() == n,
        sets@.len() <= 64,
        q < 0x1000_0000,
        fail < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + units_insns(q as int, sets_view(*sets), 0, n as int, bb, fail as int),
        final(out)@.len() <= old(out)@.len() + 520 * 64,
{
    let ghost start = old(out)@;
    let ghost sv = sets_view(*sets);
    let mut j = 0;
    let mut pc = q;
    while j < sets.len()
        invariant
            out.low(),
            1 <= n <= 256,
            forall|i: int| 0 <= i < sets@.len() ==> (#[trigger] sets@[i])@.len() == n,
            sets@.len() <= 64,
            sv == sets_view(*sets),
            j <= sets@.len(),
            q <= pc <= q + 520 * j,
            q < 0x1000_0000,
            fail < 0x4000_0000,
            out@.len() == start.len() + (pc - q),
            out@ + units_insns(pc as int, sv, j as int, n as int, bb, fail as int) == start + units_insns(
                q as int,
                sv,
                0,
                n as int,
                bb,
                fail as int,
            ),
        decreases sets@.len() - j,
    {
        let ghost before = out@;
        let mut t: Ops = Ops::new();
        ut_b(&mut t, pc, &sets[j], n, bb, fail);
        assert(sv[j as int] == sets@[j as int]@);
        assert(t@ =~= ut_insns(pc as int, sv[j as int], n as int, bb, fail as int));
        proof {
            lemma_ut_first(pc as int, sv[j as int], n as int, bb, fail as int);
            t.lemma_body();
        }
        let tl = t.len();
        let ghost tv = t@;
        out.append(t);
        assert(units_insns(pc as int, sv, j as int, n as int, bb, fail as int) == tv + units_insns(
            pc + tl,
            sv,
            j + 1,
            n as int,
            bb,
            fail as int,
        ));
        assert(before + units_insns(pc as int, sv, j as int, n as int, bb, fail as int) =~= out@ + units_insns(
            pc + tl,
            sv,
            j + 1,
            n as int,
            bb,
            fail as int,
        ));
        pc += tl;
        j += 1;
    }
    assert(units_insns(pc as int, sv, j as int, n as int, bb, fail as int) == Seq::<Insn>::empty());
    assert(out@ =~= start + units_insns(q as int, sv, 0, n as int, bb, fail as int));
}

/// Appends [`trail_insns`] at `q` to `out`.
fn trail_b(out: &mut Ops, q: usize, l: &BtLayout)
    requires
        q < 0x3000_0000,
        l.ub < 0x1000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + trail_insns(q as int, l.lay()),
{
    let ghost start = old(out)@;
    out.push(Op::CmpReg { n: 6, m: 4 });
    out.push(bc_x(q + 1, Cond::Eq, q + 4));
    out.push(Op::ChargeHeap { imm: l.ub });
    out.push(bc_x(q + 3, Cond::Lo, 4));
    assert(out@ =~= start + trail_insns(q as int, l.lay()));
}

/// Appends [`snap_insns`] over `0..nv` to `out`.
pub(crate) fn snap_b(out: &mut Ops, nv: u32)
    requires
        nv <= super::btenc::MAX_VARS + 1,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + snap_insns(0, nv as int),
{
    let ghost start = old(out)@;
    let mut j: u32 = 0;
    while j < nv
        invariant
            out.low(),
            j <= nv <= super::btenc::MAX_VARS + 1,
            out@ + snap_insns(j as int, nv as int) == start + snap_insns(0, nv as int),
        decreases nv - j,
    {
        let ghost before = out@;
        let a = Op::LoadBlk { t: 11, k: V0 + j };
        let b = Op::StoreFrame { t: 11, k: 4 + j };
        out.push(a);
        out.push(b);
        assert(snap_insns(j as int, nv as int) == seq![a64(a), a64(b)] + snap_insns(j + 1, nv as int));
        assert(before + snap_insns(j as int, nv as int) =~= out@ + snap_insns(j + 1, nv as int));
        j += 1;
    }
    assert(out@ =~= start + snap_insns(0, nv as int));
}

/// Appends [`restore_insns`] over `0..nv` to `out`.
fn restore_b(out: &mut Ops, nv: u32)
    requires
        nv <= super::btenc::MAX_VARS + 1,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + restore_insns(0, nv as int),
{
    let ghost start = old(out)@;
    let mut j: u32 = 0;
    while j < nv
        invariant
            out.low(),
            j <= nv <= super::btenc::MAX_VARS + 1,
            out@ + restore_insns(j as int, nv as int) == start + restore_insns(0, nv as int),
        decreases nv - j,
    {
        let ghost before = out@;
        let a = Op::LoadFrame { t: 11, k: 4 + j };
        let b = Op::StoreBlk { t: 11, k: V0 + j };
        out.push(a);
        out.push(b);
        assert(restore_insns(j as int, nv as int) == seq![a64(a), a64(b)] + restore_insns(j + 1, nv as int));
        assert(before + restore_insns(j as int, nv as int) =~= out@ + restore_insns(j + 1, nv as int));
        j += 1;
    }
    assert(out@ =~= start + restore_insns(0, nv as int));
}

/// The variables.
pub(crate) fn nv_x(l: &BtLayout) -> (r: u32)
    requires
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
    ensures
        r as int == nv(l.lay()),
        1 <= r <= super::btenc::MAX_VARS + 1,
        !l.mark ==> r <= super::btenc::MAX_VARS,
{
    if l.mark {
        l.nslots + l.nregs + 2
    } else {
        l.nslots + l.nregs + 1
    }
}

/// The call link's block word ([`btsim::blink`], BT-link).
pub(crate) fn blink_x(l: &BtLayout) -> (r: u32)
    requires
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
    ensures
        r as int == super::btsim::blink(l.lay()),
        r < 0x1000,
{
    let nv = nv_x(l);
    if l.mark {
        V0 + nv + 1
    } else {
        V0 + nv
    }
}

/// The first data word ([`btsim::d0`]): past the variables, `B_LAST` with
/// the mark's words, and the call link's word with recursion (BT-link).
pub(crate) fn d0_x(l: &BtLayout) -> (r: u32)
    requires
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
    ensures
        r as int == super::btsim::d0(l.lay()),
        r <= 0x1000,
{
    let b = blink_x(l);
    if l.rec {
        b + 1
    } else {
        b
    }
}

/// The match start's block word ([`vstart`]).
pub(crate) fn vstart_x(l: &BtLayout) -> (r: u32)
    requires
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
    ensures
        r as int == vstart(l.lay()),
        V0 <= r < V0 + super::btenc::MAX_VARS,
{
    V0 + l.nslots + l.nregs
}

/// Appends [`chg_insns`] at `q` for `c` calls to `out`.
pub(crate) fn chg_b(out: &mut Ops, q: usize, c: u32)
    requires
        q < 0x3000_0000,
        c < 0x1000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + chg_insns(q as int, c as int),
        final(out)@.len() == old(out)@.len() + chg_len(c as int),
{
    let ghost start = old(out)@;
    if c > 0 {
        out.push(Op::ChargeCalls { imm: c });
        out.push(bc_x(q + 1, Cond::Lo, 4));
    }
    assert(out@ =~= start + chg_insns(q as int, c as int));
}

/// Appends [`push_insns`] at `q` for site `s` to `out`.
pub(crate) fn push_b(out: &mut Ops, q: usize, s: u32, l: &BtLayout)
    requires
        q < 0x3000_0000,
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        l.fb < 0x1000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + push_insns(q as int, s as int, l.lay()),
        final(out)@.len() == old(out)@.len() + push_len(l.lay()),
{
    let ghost start = old(out)@;
    let nv = nv_x(l);
    out.push(Op::AddImm { d: 16, n: 6, imm: 8 * (4 + nv) });
    out.push(Op::CmpReg { n: 16, m: 7 });
    out.push(bc_x(q + 2, Cond::Hi, 4));
    out.push(Op::StoreFrame { t: 13, k: 3 });
    out.push(Op::ChargeHeap { imm: l.fb });
    out.push(bc_x(q + 5, Cond::Lo, 4));
    out.push(Op::SetW { t: 11, imm: s });
    out.push(Op::StoreFrame { t: 11, k: 0 });
    out.push(Op::StoreFrame { t: 2, k: 1 });
    out.push(Op::StoreFrame { t: 14, k: 2 });
    let ghost mid = out@;
    snap_b(out, nv);
    out.push(Op::Mov { d: 6, s: 16 });
    proof {
        lemma_snap_len(0, nv as int);
    }
    assert(out@ =~= start + push_insns(q as int, s as int, l.lay()));
}

/// [`snap_insns`]'s words.
proof fn lemma_snap_len(j: int, nv: int)
    requires
        0 <= j <= nv,
    ensures
        snap_insns(j, nv).len() == 2 * (nv - j),
    decreases nv - j,
{
    if j < nv {
        lemma_snap_len(j + 1, nv);
    }
}

/// Appends [`match_insns`] at `q` to `out`.
fn match_b(out: &mut Ops, q: usize, l: &BtLayout)
    requires
        q < 0x3000_0000,
        l.back < 0x4000_0000,
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + match_insns(q as int, l.lay()),
{
    let ghost start = old(out)@;
    let vs = vstart_x(l);
    let nonempty = q + 11;
    let ends = q + 15;
    out.push(Op::LoadBlk { t: 11, k: vs });
    out.push(Op::CmpReg { n: 2, m: 11 });
    out.push(bc_x(q + 2, Cond::Ne, nonempty));
    out.push(Op::LoadBlk { t: 11, k: B_NOTEMPTY });
    out.push(cbw_x(q + 4, 11, true, l.back));
    out.push(Op::LoadBlk { t: 11, k: B_NOTEMPTY_ATSTART });
    out.push(cbw_x(q + 6, 11, false, nonempty));
    out.push(Op::LoadBlk { t: 15, k: B_OFFSET });
    out.push(Op::LoadBlk { t: 11, k: vs });
    out.push(Op::CmpReg { n: 11, m: 15 });
    out.push(bc_x(q + 10, Cond::Eq, l.back));
    out.push(Op::LoadBlk { t: 11, k: B_ENDANCHORED });
    out.push(cbw_x(q + 12, 11, false, ends));
    out.push(Op::CmpPosLen);
    out.push(bc_x(q + 14, Cond::Ne, l.back));
    out.push(Op::StoreBlk { t: 2, k: B_END });
    out.push(Op::SetW { t: 0, imm: 1 });
    out.push(Op::Ret);
    assert(out@ =~= start + match_insns(q as int, l.lay()));
}

/// [`ut_len`].
pub(crate) fn ut_len_x(ins: &Vec<bool>, n: u32, bb: bool) -> (r: usize)
    requires
        n <= ins@.len(),
        1 <= n <= 256,
    ensures
        r as int == ut_len(ins@, n as int, bb),
        r <= 520,
{
    let mut t: Ops = Ops::new();
    ut_b(&mut t, 0, ins, n, bb, 0);
    assert(t@ =~= ut_insns(0, ins@, n as int, bb, 0));
    t.len()
}

/// What the builders need of the `RepeatOne` at `k`: the layout's sizes,
/// its item after it, the item's class set, and a site where it pushes.
pub(crate) open spec fn rep_pre(p: Program<u8>, l: &BtLayout, k: int, mode: RepeatMode) -> bool {
    &&& l.sized(p)
    &&& 0 <= k
    &&& k + 2 < p.insts@.len()
    &&& l.ins@[k + 1]@.len() >= 1
    &&& mode != RepeatMode::Possessive ==> l.site@[k] != u32::MAX
}

/// `a + (b + c)` is `(a + b) + c`.
proof fn lemma_assoc(a: Seq<Insn>, b: Seq<Insn>, c: Seq<Insn>)
    ensures
        a + (b + c) == (a + b) + c,
{
    assert(a + (b + c) =~= (a + b) + c);
}

/// `s + ((((a + b) + c) + d) + e)` is `((((s + a) + b) + c) + d) + e`.
proof fn lemma_cat5(s: Seq<Insn>, a: Seq<Insn>, b: Seq<Insn>, c: Seq<Insn>, d: Seq<Insn>, e: Seq<Insn>)
    ensures
        s + ((((a + b) + c) + d) + e) == ((((s + a) + b) + c) + d) + e,
{
    lemma_assoc(s, (((a + b) + c) + d), e);
    lemma_assoc(s, ((a + b) + c), d);
    lemma_assoc(s, (a + b), c);
    lemma_assoc(s, a, b);
}

/// Appends [`pk_tail`] at `q` to `out`; its words, [`pkw`].
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn pk_tail_b(out: &mut Ops, q: usize, n: u32, bb: bool, pk: bool) -> (r: usize)
    requires
        1 <= n <= 256,
        q < 0x2000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + pk_tail(q as int, n as int, bb, pk),
        r as int == pkw(n as int, bb, pk),
        r <= 7,
{
    let ghost s0 = old(out)@;
    if pk {
        out.push(Op::CmpPosLen);
        out.push(bc_x(q + 1, Cond::Hs, q + 5));
        out.push(Op::LoadUnit { t: 9, m: 2 });
        out.push(Op::CmpWImm { n: 9, imm: 0x80 });
        out.push(bc_x(q + 4, Cond::Hs, 6));
        assert(out@ =~= s0 + pk_tail(q as int, n as int, bb, pk));
        5
    } else {
        assert(out@ =~= s0 + pk_tail(q as int, n as int, bb, pk));
        0
    }
}

/// [`pkw`], computed.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn pkw_x(n: u32, bb: bool, pk: bool) -> (r: usize)
    ensures
        r as int == pkw(n as int, bb, pk),
        r <= 7,
{
    if pk {
        5
    } else {
        0
    }
}

/// Whether the item at `k` [`peeks`], computed.
fn peeks_x(p: &Program<u8>, bb: bool, k: usize) -> (r: bool)
    requires
        k < p.insts@.len(),
    ensures
        r == peeks(p.insts@[k as int], bb),
{
    bb && matches!(p.insts[k], Inst::Any | Inst::AnyNotNewline)
}

/// A repeat's run loop at `h` with `pk`'s peek after it: the words
/// [`rep_insns`] has from its loop head to its floor or counts.
pub(crate) open spec fn loop_pk(h: int, ins: Seq<bool>, n: int, bb: bool, fail: int, pk: bool) -> Seq<Insn> {
    let u = ut_len(ins, n, bb);
    seq![cbx(h, 15, false, h + 3 + u)] + ut_insns(h + 1, ins, n, bb, fail) + seq![
        Insn::SubImm { d: 15, n: 15, imm: 1 },
        b_to(h + 2 + u, h),
    ] + pk_tail(h + 3 + u, n, bb, pk)
}

/// Appends [`loop_pk`] at `h` to `out`; its words.
#[verifier::spinoff_prover]
fn loop_b(out: &mut Ops, h: usize, ins: &Vec<bool>, n: u32, bb: bool, fail: usize, pk: bool) -> (r: usize)
    requires
        n <= ins@.len(),
        1 <= n <= 256,
        h < 0x1800_0000,
        fail < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + loop_pk(h as int, ins@, n as int, bb, fail as int, pk),
        r as int == 3 + ut_len(ins@, n as int, bb) + pkw(n as int, bb, pk),
        r <= 530,
{
    let ghost s0 = old(out)@;
    let u = ut_len_x(ins, n, bb);
    let i0 = cbx_x(h, 15, false, h + 3 + u);
    out.push(i0);
    let ghost o0 = out@;
    ut_b(out, h + 1, ins, n, bb, fail);
    let ghost o1 = out@;
    let i1 = Op::SubImm { d: 15, n: 15, imm: 1 };
    let i2 = b_to_x(h + 2 + u, h);
    out.push(i1);
    out.push(i2);
    let ghost o2 = out@;
    let z = pk_tail_b(out, h + 3 + u, n, bb, pk);
    assert(out@ =~= s0 + loop_pk(h as int, ins@, n as int, bb, fail as int, pk));
    3 + u + z
}

/// A lazy repeat's words past its run at `t0` ([`rep_insns`]): the counts
/// past the minimum, the frame, the branch on at `nx`.
pub(crate) open spec fn lz_post(t0: int, d: u32, nx: int, site: int, l: BtLay, nh: int) -> Seq<Insn> {
    seq![Insn::LdrBlk { t: 14, k: d }, cbx(t0 + 1, 14, false, nx)] + push_insns(t0 + 2, site, l) + seq![b_to(nx, nh)]
}

/// Appends [`lz_post`] at `t0` to `out`.
#[verifier::spinoff_prover]
fn lz_post_b(out: &mut Ops, t0: usize, d: u32, nx: usize, site: u32, l: &BtLayout, nh: usize)
    requires
        t0 < 0x2000_0000,
        nx < 0x4000_0000,
        nh < 0x4000_0000,
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        l.fb < 0x1000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + lz_post(t0 as int, d, nx as int, site as int, l.lay(), nh as int),
{
    let ghost s0 = old(out)@;
    out.push(Op::LoadBlk { t: 14, k: d });
    out.push(cbx_x(t0 + 1, 14, false, nx));
    let ghost o1 = out@;
    push_b(out, t0 + 2, site, l);
    out.push(b_to_x(nx, nh));
    assert(out@ =~= s0 + lz_post(t0 as int, d, nx as int, site as int, l.lay(), nh as int));
}

/// [`rep_lazy_b`]'s words: the minimum's load, then [`loop_pk`] and
/// [`lz_post`], are [`rep_insns`].
#[verifier::spinoff_prover]
proof fn lemma_lz_out(s0: Seq<Insn>, o0: Seq<Insn>, o1: Seq<Insn>, o2: Seq<Insn>, q: int, l: BtLay, k: int, pk: bool, d: u32)
    requires
        d as int == l.dw[k],
        0 <= l.dw[k] < 0x1000,
        o0 == s0 + seq![Insn::LdrBlk { t: 15, k: d }],
        o1 == o0 + loop_pk(q + 1, l.ins[k + 1][0], l.ncl, l.bail, l.back, pk),
        o2 == o1 + lz_post(
            q + 4 + ut_len(l.ins[k + 1][0], l.ncl, l.bail) + pkw(l.ncl, l.bail, pk),
            (d + 1) as u32,
            q + 6 + ut_len(l.ins[k + 1][0], l.ncl, l.bail) + pkw(l.ncl, l.bail, pk) + push_len(l),
            l.site[k],
            l,
            l.heads[k + 2],
        ),
    ensures
        o2 == s0 + rep_insns(q, l, k, RepeatMode::Lazy, pk),
{
    assert(o2 =~= s0 + rep_insns(q, l, k, RepeatMode::Lazy, pk));
}

/// Appends [`rep_insns`] at `q` for the lazy `RepeatOne` at `k` to `out`.
#[verifier::spinoff_prover]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn rep_lazy_b(out: &mut Ops, q: usize, p: &Program<u8>, l: &BtLayout, k: usize)
    requires
        rep_pre(*p, l, k as int, RepeatMode::Lazy),
        q < 0x1000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + rep_insns(
            q as int,
            l.lay(),
            k as int,
            RepeatMode::Lazy,
            peeks(p.insts@[k + 1], l.lay().bail),
        ),
{
    let ghost s0 = old(out)@;
    let ghost lay = l.lay();
    let d = l.dw[k];
    let ins = &l.ins[k + 1][0];
    assert(lay.ins[k + 1][0] == ins@);
    let u0 = ut_len_x(ins, l.ncl, l.bail);
    let pk = peeks_x(p, l.bail, k + 1);
    let ln = u0 + pkw_x(l.ncl, l.bail, pk);
    let next_head = l.heads[k + 2];
    let plen = 11 + 2 * (nv_x(l) as usize);
    let site = l.site[k];
    assert(lay.site[k as int] == site as int);
    assert(lay.dw[k as int] == d as int);
    assert(lay.heads[k + 2] == next_head as int);
    let nx = q + 6 + ln + plen;
    out.push(Op::LoadBlk { t: 15, k: d });
    let ghost o0 = out@;
    assert(o0 =~= s0 + seq![Insn::LdrBlk { t: 15, k: d }]);
    loop_b(out, q + 1, ins, l.ncl, l.bail, l.back, pk);
    let ghost o1 = out@;
    lz_post_b(out, q + 4 + ln, d + 1, nx, site, l, next_head);
    proof {
        lemma_lz_out(s0, o0, o1, out@, q as int, lay, k as int, pk, d);
    }
}

/// A greedy or possessive repeat's words past its run at `t0`
/// ([`rep_insns`]): the floor test, a greedy repeat's frame, the branch on
/// at `nx`.
pub(crate) open spec fn go_post(t0: int, d: u32, back: int, greedy: bool, nx: int, site: int, l: BtLay, nh: int) -> Seq<Insn> {
    seq![
        Insn::LdrBlk { t: 15, k: d },
        Insn::AddReg { d: 14, n: 17, m: 15 },
        Insn::CmpReg { n: 2, m: 14 },
        bc(t0 + 3, Cond::Lo, back),
    ] + (if greedy {
        seq![bc(t0 + 4, Cond::Ls, nx)] + push_insns(t0 + 5, site, l)
    } else {
        Seq::<Insn>::empty()
    }) + seq![b_to(nx, nh)]
}

/// Appends [`go_post`] at `t0` to `out`.
#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments)]
fn go_post_b(out: &mut Ops, t0: usize, d: u32, greedy: bool, nx: usize, site: u32, l: &BtLayout, nh: usize)
    requires
        t0 < 0x2000_0000,
        nx < 0x4000_0000,
        nh < 0x4000_0000,
        l.back < 0x1000_0000,
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        l.fb < 0x1000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + go_post(t0 as int, d, l.back as int, greedy, nx as int, site as int, l.lay(), nh as int),
{
    let ghost s0 = old(out)@;
    out.push(Op::LoadBlk { t: 15, k: d });
    out.push(Op::AddReg { d: 14, n: 17, m: 15 });
    out.push(Op::CmpReg { n: 2, m: 14 });
    out.push(bc_x(t0 + 3, Cond::Lo, l.back));
    let ghost o1 = out@;
    if greedy {
        out.push(bc_x(t0 + 4, Cond::Ls, nx));
        push_b(out, t0 + 5, site, l);
    }
    let ghost g = if greedy {
        seq![bc(t0 as int + 4, Cond::Ls, nx as int)] + push_insns(t0 as int + 5, site as int, l.lay())
    } else {
        Seq::<Insn>::empty()
    };
    assert(out@ =~= o1 + g);
    out.push(b_to_x(nx, nh));
    assert(out@ =~= s0 + go_post(t0 as int, d, l.back as int, greedy, nx as int, site as int, l.lay(), nh as int));
}

/// [`rep_insns`] of a greedy or possessive repeat, in the parts
/// [`rep_go_b`] appends.
#[verifier::spinoff_prover]
proof fn lemma_go_eq(q: int, l: BtLay, k: int, mode: RepeatMode, pk: bool)
    requires
        mode != RepeatMode::Lazy,
    ensures
        ({
            let d = l.dw[k] as u32;
            let ins = l.ins[k + 1][0];
            let u0 = ut_len(ins, l.ncl, l.bail);
            let ln = u0 + pkw(l.ncl, l.bail, pk);
            let done = q + 5 + ln;
            let greedy = mode == RepeatMode::Greedy;
            let nx = if greedy {
                q + 10 + ln + push_len(l)
            } else {
                q + 9 + ln
            };
            rep_insns(q, l, k, mode, pk) == seq![Insn::Mov { d: 17, s: 2 }, Insn::LdrBlk { t: 15, k: (d + 1) as u32 }]
                + loop_pk(q + 2, ins, l.ncl, l.bail, done, pk) + go_post(done, d, l.back, greedy, nx, l.site[k], l, l.heads[k + 2])
        }),
{
    let d = l.dw[k] as u32;
    let ins = l.ins[k + 1][0];
    let u0 = ut_len(ins, l.ncl, l.bail);
    let ln = u0 + pkw(l.ncl, l.bail, pk);
    let done = q + 5 + ln;
    let greedy = mode == RepeatMode::Greedy;
    let nx = if greedy {
        q + 10 + ln + push_len(l)
    } else {
        q + 9 + ln
    };
    assert(rep_insns(q, l, k, mode, pk) =~= seq![Insn::Mov { d: 17, s: 2 }, Insn::LdrBlk { t: 15, k: (d + 1) as u32 }]
        + loop_pk(q + 2, ins, l.ncl, l.bail, done, pk) + go_post(done, d, l.back, greedy, nx, l.site[k], l, l.heads[k + 2]));
}

/// Appends [`rep_insns`] at `q` for the greedy or possessive `RepeatOne`
/// at `k` to `out`.
#[verifier::spinoff_prover]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn rep_go_b(out: &mut Ops, q: usize, p: &Program<u8>, l: &BtLayout, k: usize, mode: RepeatMode)
    requires
        rep_pre(*p, l, k as int, mode),
        mode != RepeatMode::Lazy,
        q < 0x1000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + rep_insns(q as int, l.lay(), k as int, mode, peeks(p.insts@[k + 1], l.lay().bail)),
{
    let ghost s0 = old(out)@;
    let ghost lay = l.lay();
    let d = l.dw[k];
    let ins = &l.ins[k + 1][0];
    assert(lay.ins[k + 1][0] == ins@);
    let pk = peeks_x(p, l.bail, k + 1);
    let next_head = l.heads[k + 2];
    let plen = 11 + 2 * (nv_x(l) as usize);
    let site = l.site[k];
    assert(lay.dw[k as int] == d as int);
    assert(lay.heads[k + 2] == next_head as int);
    let u0 = ut_len_x(ins, l.ncl, l.bail);
    let ln = u0 + pkw_x(l.ncl, l.bail, pk);
    let done = q + 5 + ln;
    let greedy = matches!(mode, RepeatMode::Greedy);
    let nx = if greedy {
        q + 10 + ln + plen
    } else {
        q + 9 + ln
    };
    out.push(Op::Mov { d: 17, s: 2 });
    out.push(Op::LoadBlk { t: 15, k: d + 1 });
    let ghost o0 = out@;
    assert(o0 =~= s0 + seq![Insn::Mov { d: 17, s: 2 }, Insn::LdrBlk { t: 15, k: (d + 1) as u32 }]);
    loop_b(out, q + 2, ins, l.ncl, l.bail, done, pk);
    let ghost o1 = out@;
    if greedy {
        assert(lay.site[k as int] == site as int);
    }
    go_post_b(out, done, d, greedy, nx, site, l, next_head);
    proof {
        lemma_go_out(s0, o0, o1, out@, q as int, lay, k as int, mode, pk, done as int, nx as int, d, site as int);
    }
}

/// [`rep_go_b`]'s words: the run start and maximum, then [`loop_pk`] and
/// [`go_post`], are [`rep_insns`].
#[verifier::spinoff_prover]
proof fn lemma_go_out(
    s0: Seq<Insn>,
    o0: Seq<Insn>,
    o1: Seq<Insn>,
    o2: Seq<Insn>,
    q: int,
    l: BtLay,
    k: int,
    mode: RepeatMode,
    pk: bool,
    done: int,
    nx: int,
    d: u32,
    site: int,
)
    requires
        mode != RepeatMode::Lazy,
        d as int == l.dw[k],
        0 <= l.dw[k] < 0x1000,
        done == q + 5 + ut_len(l.ins[k + 1][0], l.ncl, l.bail) + pkw(l.ncl, l.bail, pk),
        nx == if mode == RepeatMode::Greedy {
            done + 5 + push_len(l)
        } else {
            done + 4
        },
        mode == RepeatMode::Greedy ==> site == l.site[k],
        o0 == s0 + seq![Insn::Mov { d: 17, s: 2 }, Insn::LdrBlk { t: 15, k: (d + 1) as u32 }],
        o1 == o0 + loop_pk(q + 2, l.ins[k + 1][0], l.ncl, l.bail, done, pk),
        o2 == o1 + go_post(done, d, l.back, mode == RepeatMode::Greedy, nx, site, l, l.heads[k + 2]),
    ensures
        o2 == s0 + rep_insns(q, l, k, mode, pk),
{
    lemma_go_eq(q, l, k, mode, pk);
    let greedy = mode == RepeatMode::Greedy;
    assert(go_post(done, d, l.back, greedy, nx, site, l, l.heads[k + 2]) =~= go_post(done, d, l.back, greedy, nx, l.site[k], l, l.heads[k + 2]));
    assert(o2 =~= s0 + rep_insns(q, l, k, mode, pk));
}

/// Appends [`store_insns`] at `q` (a load `pre` of `t` from block word
/// `pk`, when `pre`) to `out`.
fn store_b(out: &mut Ops, q: usize, pre: bool, pk: u32, t: u32, k: u32, l: &BtLayout)
    requires
        q < 0x2000_0000,
        l.ub < 0x1000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + store_insns(
            q as int,
            if pre {
                seq![Insn::LdrBlk { t: 11, k: pk }]
            } else {
                seq![]
            },
            t,
            k as int,
            l.lay(),
        ),
{
    let ghost start = old(out)@;
    let mut at = q + 1;
    if pre {
        out.push(Op::LoadBlk { t: 11, k: pk });
        at = q + 2;
    }
    out.push(Op::StoreBlk { t, k });
    trail_b(out, at, l);
    assert(out@ =~= start + store_insns(
        q as int,
        if pre {
            seq![Insn::LdrBlk { t: 11, k: pk }]
        } else {
            seq![]
        },
        t,
        k as int,
        l.lay(),
    ));
}

/// What the template builders need: the layout's sizes, every instruction
/// one layer 1 encodes, and instruction `k` in the program.
pub(crate) open spec fn tmpl_pre(p: Program<u8>, l: &BtLayout, k: int) -> bool {
    &&& l.sized(p)
    &&& 0 <= k < p.insts@.len()
    &&& p.captures <= super::btenc::MAX_CAPS
    &&& forall|q: int| 0 <= q < p.insts@.len() ==> #[trigger] inst_ok(p, l.lay(), q)
}

/// Appends [`ctl_insns`] for the control item at `k` to `out`.
#[verifier::spinoff_prover]
fn ctl_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        tmpl_pre(*p, l, k as int),
        p.insts@[k as int] is Split || p.insts@[k as int] is Jump || p.insts@[k as int] is Fail
            || p.insts@[k as int] is Callout,
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + ctl_insns(*p, l.lay(), k as int, q as int),
{
    let ghost start = old(out)@;
    let ghost lay = l.lay();
    let site = l.site[k];
    assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
    assert(inst_ok(*p, lay, k as int));
    reveal(inst_ok);
    match p.insts[k] {
        Inst::Split { first, .. } => {
            assert(site != u32::MAX);
            push_b(out, q, site, l);
            if first as usize != k + 1 {
                let plen = 11 + 2 * (nv_x(l) as usize);
                assert(lay.heads[first as int] == l.heads@[first as int] as int);
                out.push(b_to_x(q + plen, l.heads[first as usize]));
            }
            assert(out@ =~= start + ctl_insns(*p, lay, k as int, q as int));
        },
        Inst::Jump(t) => {
            if t as usize != k + 1 {
                assert(lay.heads[t as int] == l.heads@[t as int] as int);
                out.push(b_to_x(q, l.heads[t as usize]));
            }
            assert(out@ =~= start + ctl_insns(*p, lay, k as int, q as int));
        },
        // A callout point (BT-callout-nop, #1831): no words.
        Inst::Callout(_) => {
            assert(out@ =~= start + ctl_insns(*p, lay, k as int, q as int));
        },
        _ => {
            out.push(b_to_x(q, l.back));
            assert(out@ =~= start + ctl_insns(*p, lay, k as int, q as int));
        },
    }
}

/// Appends [`state_insns`] for the state item at `k` to `out`.
#[verifier::spinoff_prover]
fn state_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        tmpl_pre(*p, l, k as int),
        p.insts@[k as int] is SetStart || p.insts@[k as int] is Save || p.insts@[k as int] is Capture
            || p.insts@[k as int] is RegSavePos || p.insts@[k as int] is RegSet,
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + state_insns(*p, l.lay(), k as int, q as int),
{
    let ghost start = old(out)@;
    let ghost lay = l.lay();
    let vreg = V0 + l.nslots;
    assert(inst_ok(*p, lay, k as int));
    reveal(inst_ok);
    match p.insts[k] {
        Inst::Save(j) => {
            store_b(out, q, false, 0, 2, V0 + j, l);
        },
        Inst::Capture { group, reg } => {
            store_b(out, q, true, vreg + reg, 11, V0 + 2 * group, l);
            store_b(out, q + 6, false, 0, 2, V0 + 2 * group + 1, l);
        },
        Inst::RegSavePos { reg } => {
            store_b(out, q, false, 0, 2, vreg + reg, l);
        },
        Inst::RegSet { reg, .. } => {
            assert(lay.dw[k as int] == l.dw@[k as int] as int);
            store_b(out, q, true, l.dw[k], 11, vreg + reg, l);
        },
        _ => {
            store_b(out, q, false, 0, 2, vstart_x(l), l);
        },
    }
    assert(out@ =~= start + state_insns(*p, lay, k as int, q as int));
}

/// Appends [`ref_insns`] for a backreference to group `g` at `q` to `out`.
/// The unit loop is [`ref_loop_b`]'s, and this runs on a prover of its
/// own: the module's shared query moves its figure with every function
/// beside it (BT-accept took it from 15.0M to 16.7M).
#[verifier::spinoff_prover]
fn ref_b(out: &mut Ops, q: usize, l: &BtLayout, g: u32, unset: bool)
    requires
        q < 0x0800_1000,
        l.back < 0x4000_0000,
        g <= super::btenc::MAX_CAPS,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + ref_insns(q as int, l.lay(), g as int, unset),
{
    let ghost start = old(out)@;
    let sb = V0 + 2 * g;
    // The slots' unset tests (`btsim::ref_u`): also in a layout that
    // narrows the view, where an unset slot backtracks (#2097).
    let uu = unset || l.scs;
    let u: usize = if uu {
        4
    } else {
        0
    };
    let lp = q + 10 + u;
    let w: usize = if l.bail {
        3
    } else {
        0
    };
    let end = lp + 13 + w;
    let ut = if unset {
        end
    } else {
        l.back
    };
    out.push(Op::LoadBlk { t: 15, k: sb });
    out.push(Op::LoadBlk { t: 14, k: sb + 1 });
    if uu {
        out.push(Op::AddImm { d: 11, n: 15, imm: 1 });
        out.push(cbx_x(q + 3, 11, false, ut));
        out.push(Op::AddImm { d: 11, n: 14, imm: 1 });
        out.push(cbx_x(q + 5, 11, false, ut));
    }
    out.push(Op::CmpReg { n: 14, m: 1 });
    // An end past the window bails in a layout that narrows the view
    // (`btsim::ref_x`, #2097).
    let x = if l.scs {
        4
    } else {
        l.back
    };
    out.push(bc_x(q + 3 + u, Cond::Hi, x));
    out.push(Op::CmpReg { n: 15, m: 14 });
    out.push(bc_x(q + 5 + u, Cond::Hi, l.back));
    // The length check (`btsim::ref_fit_insns`).
    out.push(Op::AddReg { d: 11, n: 14, m: 2 });
    out.push(Op::AddReg { d: 10, n: 1, m: 15 });
    out.push(Op::CmpReg { n: 11, m: 10 });
    out.push(bc_x(q + 9 + u, Cond::Hi, l.back));
    ref_loop_b(out, lp, l);
    assert(out@ =~= start + ref_insns(q as int, l.lay(), g as int, unset));
}

/// Appends [`ref_loop_insns`] at `lp` to `out` ([`ref_b`]'s loop, on a
/// prover of its own), with the bail check on the unit that matched
/// (#835).
#[verifier::spinoff_prover]
fn ref_loop_b(out: &mut Ops, lp: usize, l: &BtLayout)
    requires
        lp < 0x0800_1020,
        l.back < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + ref_loop_insns(lp as int, l.lay()),
{
    let ghost start = old(out)@;
    let w: usize = if l.bail {
        3
    } else {
        0
    };
    let end = lp + 13 + w;
    out.push(Op::CmpReg { n: 15, m: 14 });
    out.push(bc_x(lp + 1, Cond::Hs, end));
    out.push(Op::CmpPosLen);
    out.push(bc_x(lp + 3, Cond::Hs, l.back));
    out.push(Op::CmpReg { n: 15, m: 1 });
    out.push(bc_x(lp + 5, Cond::Hs, l.back));
    out.push(Op::LoadUnit { t: 10, m: 2 });
    out.push(Op::LoadUnit { t: 11, m: 15 });
    out.push(Op::CmpTemps);
    out.push(bc_x(lp + 9, Cond::Ne, l.back));
    if l.bail {
        // The bail check on the unit that matched (#835).
        out.push(Op::LoadUnit { t: 9, m: 2 });
        out.push(Op::CmpWImm { n: 9, imm: 0x80 });
        out.push(bc_x(lp + 12, Cond::Hs, 6));
    }
    out.push(Op::IncPos);
    out.push(Op::AddImm { d: 15, n: 15, imm: 1 });
    out.push(b_to_x(lp + 12 + w, lp));
    assert(out@ =~= start + ref_loop_insns(lp as int, l.lay()));
}

/// Appends [`refi_insns`] for a caseless backreference to group `g` at
/// `q` to `out` (BT-ref-i).
fn refi_b(out: &mut Ops, q: usize, l: &BtLayout, g: u32, unset: bool)
    requires
        q < 0x0800_1000,
        l.back < 0x4000_0000,
        g <= super::btenc::MAX_CAPS,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + refi_insns(q as int, l.lay(), g as int, unset),
{
    let ghost start = old(out)@;
    let sb = V0 + 2 * g;
    let u: usize = if unset {
        4
    } else {
        0
    };
    let lp = q + 6 + u;
    let w: usize = if l.bail {
        15
    } else {
        0
    };
    let end = lp + 17 + w;
    out.push(Op::LoadBlk { t: 15, k: sb });
    out.push(Op::LoadBlk { t: 14, k: sb + 1 });
    if unset {
        out.push(Op::AddImm { d: 11, n: 15, imm: 1 });
        out.push(cbx_x(q + 3, 11, false, end));
        out.push(Op::AddImm { d: 11, n: 14, imm: 1 });
        out.push(cbx_x(q + 5, 11, false, end));
    }
    out.push(Op::CmpReg { n: 14, m: 1 });
    out.push(bc_x(q + 3 + u, Cond::Hi, l.back));
    out.push(Op::CmpReg { n: 15, m: 14 });
    out.push(bc_x(q + 5 + u, Cond::Hi, l.back));
    refi_loop_b(out, lp, l);
    assert(out@ =~= start + refi_insns(q as int, l.lay(), g as int, unset));
}

/// Appends [`refi_loop_insns`] at `lp` to `out` (BT-ref-i), with the bail
/// class's check of both units (BT-ref-iU).
fn refi_loop_b(out: &mut Ops, lp: usize, l: &BtLayout)
    requires
        lp < 0x0800_1020,
        l.back < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + refi_loop_insns(lp as int, l.lay()),
{
    let ghost start = old(out)@;
    let w: usize = if l.bail {
        15
    } else {
        0
    };
    let end = lp + 17 + w;
    out.push(Op::CmpReg { n: 15, m: 14 });
    out.push(bc_x(lp + 1, Cond::Hs, end));
    out.push(Op::CmpPosLen);
    out.push(bc_x(lp + 3, Cond::Hs, l.back));
    out.push(Op::CmpReg { n: 15, m: 1 });
    out.push(bc_x(lp + 5, Cond::Hs, l.back));
    if l.bail {
        // The bail check on the pair (BT-ref-iU, #1440): the group's unit
        // at or above 0x80, or the subject's against `K`, `k`, `S`, `s`.
        out.push(Op::LoadUnit { t: 9, m: 15 });
        out.push(Op::CmpWImm { n: 9, imm: 0x80 });
        out.push(bc_x(lp + 8, Cond::Hs, 6));
        out.push(Op::LoadUnit { t: 9, m: 2 });
        out.push(Op::CmpWImm { n: 9, imm: 0x80 });
        out.push(bc_x(lp + 11, Cond::Lo, lp + 21));
        out.push(Op::LoadUnit { t: 9, m: 15 });
        out.push(Op::CmpWImm { n: 9, imm: 0x4b });
        out.push(bc_x(lp + 14, Cond::Eq, 6));
        out.push(Op::CmpWImm { n: 9, imm: 0x6b });
        out.push(bc_x(lp + 16, Cond::Eq, 6));
        out.push(Op::CmpWImm { n: 9, imm: 0x53 });
        out.push(bc_x(lp + 18, Cond::Eq, 6));
        out.push(Op::CmpWImm { n: 9, imm: 0x73 });
        out.push(bc_x(lp + 20, Cond::Eq, 6));
    }
    out.push(Op::LoadUnit { t: 10, m: 2 });
    out.push(Op::LoadUnit { t: 11, m: 15 });
    out.push(Op::AddImm { d: 10, n: 10, imm: super::btcheck::FOLD });
    out.push(Op::LoadTable { t: 10, b: 5 });
    out.push(Op::AddImm { d: 11, n: 11, imm: super::btcheck::FOLD });
    out.push(Op::LoadTable { t: 11, b: 5 });
    out.push(Op::CmpTemps);
    out.push(bc_x(lp + 13 + w, Cond::Ne, l.back));
    out.push(Op::IncPos);
    out.push(Op::AddImm { d: 15, n: 15, imm: 1 });
    out.push(b_to_x(lp + 16 + w, lp));
    assert(out@ =~= start + refi_loop_insns(lp as int, l.lay()));
}

/// [`fold_ok`]: the layout's fold table is the program's tables'
/// lower-case map, outside UCP mode.
pub(crate) fn fold_ok_x(p: &Program<u8>, l: &BtLayout) -> (r: bool)
    ensures
        r == fold_ok(*p, l.lay()),
{
    if p.ucp || l.fold.len() != 256 {
        return false;
    }
    let mut u: usize = 0;
    while u < 256
        invariant
            u <= 256,
            l.fold@.len() == 256,
            forall|j: int| 0 <= j < u ==> #[trigger] l.fold@[j] == p.tables@[crate::tables::LCC_OFFSET + j],
        decreases 256 - u,
    {
        if l.fold[u] != p.tables.lower(u as u8) {
            return false;
        }
        u += 1;
    }
    !l.bail || fold_apart_x(&l.fold)
}

/// [`fold_apart`]: the fold table `f` keeps the units below 0x80 and
/// those at or above it apart (#1440).
fn fold_apart_x(f: &Vec<u8>) -> (r: bool)
    requires
        f@.len() == 256,
    ensures
        r == fold_apart(f@),
{
    let mut u: usize = 0;
    while u < 256
        invariant
            u <= 256,
            f@.len() == 256,
            forall|j: int| 0 <= j < u ==> (#[trigger] f@[j] < 0x80) == (j < 0x80),
        decreases 256 - u,
    {
        if (f[u] < 0x80) != (u < 0x80) {
            return false;
        }
        u += 1;
    }
    true
}


/// [`cls_len`].
fn cls_len_x(ins: &Vec<bool>, n: u32) -> (r: usize)
    requires
        n <= ins@.len(),
        n <= 256,
    ensures
        r as int == cls_len(ins@, n as int),
        r <= 513,
{
    let k = count_true(ins, n);
    proof {
        super::btrun::lemma_count_split(ins@, 0, n as int);
    }
    let take = k <= n - k;
    assert(take == takes(ins@, n as int));
    let m = if take {
        k
    } else {
        n - k
    };
    (2 * m + 1) as usize
}

/// Appends [`cls_insns`] at `pc` to `out`.
fn cls_b(out: &mut Ops, pc: usize, ins: &Vec<bool>, n: u32, yes: usize, no: usize)
    requires
        n <= ins@.len(),
        n <= 256,
        pc < 0x3000_0000,
        yes < 0x4000_0000,
        no < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + cls_insns(pc as int, ins@, n as int, yes as int, no as int),
{
    let ghost start = old(out)@;
    let k = count_true(ins, n);
    let take = k <= n - k;
    assert(take == takes(ins@, n as int));
    let e = chain_b(
        out,
        pc,
        ins,
        take,
        n,
        if take {
            yes
        } else {
            no
        },
    );
    out.push(
        b_to_x(
            e,
            if take {
                no
            } else {
                yes
            },
        ),
    );
    assert(out@ =~= start + cls_insns(pc as int, ins@, n as int, yes as int, no as int));
}

/// Appends [`probe_at`] at `q` to `out`.
#[allow(clippy::too_many_arguments)]
fn probe_at_b(out: &mut Ops, q: usize, ins: &Vec<bool>, n: u32, bb: bool, end: usize, yes: usize, no: usize)
    requires
        n <= ins@.len(),
        n <= 256,
        bb ==> 1 <= n,
        q < 0x2000_0000,
        end < 0x4000_0000,
        yes < 0x4000_0000,
        no < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + probe_at(q as int, ins@, n as int, bb, end as int, yes as int, no as int),
{
    let ghost start = old(out)@;
    reveal(probe_at);
    out.push(Op::CmpPosLen);
    out.push(bc_x(q + 1, Cond::Hs, end));
    out.push(Op::LoadUnit { t: 9, m: 2 });
    out.push(Op::LoadTable { t: 9, b: 5 });
    bchk_b(out, q + 4, n, bb);
    cls_b(out, q + 4 + bk_x(bb), ins, n, yes, no);
    assert(out@ =~= start + probe_at(q as int, ins@, n as int, bb, end as int, yes as int, no as int));
}

/// Appends [`probe_before`] at `q` to `out`.
fn probe_before_b(out: &mut Ops, q: usize, ins: &Vec<bool>, n: u32, bb: bool, yes: usize, no: usize)
    requires
        n <= ins@.len(),
        n <= 256,
        bb ==> 1 <= n,
        q < 0x2000_0000,
        yes < 0x4000_0000,
        no < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + probe_before(q as int, ins@, n as int, bb, yes as int, no as int),
{
    let ghost start = old(out)@;
    reveal(probe_before);
    out.push(Op::SubImm { d: 15, n: 2, imm: 1 });
    out.push(Op::CmpReg { n: 15, m: 1 });
    out.push(bc_x(q + 2, Cond::Hs, 4));
    out.push(Op::LoadUnit { t: 9, m: 15 });
    out.push(Op::LoadTable { t: 9, b: 5 });
    bchk_b(out, q + 5, n, bb);
    cls_b(out, q + 5 + bk_x(bb), ins, n, yes, no);
    assert(out@ =~= start + probe_before(q as int, ins@, n as int, bb, yes as int, no as int));
}

/// Appends [`zed_insns`] at `q` to `out`.
fn zed_b(out: &mut Ops, q: usize, ins: &Vec<bool>, n: u32, bb: bool, e: usize, back: usize)
    requires
        n <= ins@.len(),
        n <= 256,
        bb ==> 1 <= n,
        q < 0x1000_0000,
        e < 0x4000_0000,
        back < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + zed_insns(q as int, ins@, n as int, bb, e as int, back as int),
{
    let ghost start = old(out)@;
    out.push(Op::CmpPosLen);
    out.push(bc_x(q + 1, Cond::Eq, e));
    out.push(Op::AddImm { d: 15, n: 2, imm: 1 });
    out.push(Op::CmpReg { n: 15, m: 1 });
    out.push(bc_x(q + 4, Cond::Ne, back));
    probe_at_b(out, q + 5, ins, n, bb, back, e, back);
    assert(out@ =~= start + zed_insns(q as int, ins@, n as int, bb, e as int, back as int));
}

/// [`anchor_len`].
fn anchor_len_x(a: Anchor, ins: &Vec<bool>, n: u32, bb: bool) -> (r: usize)
    requires
        n <= ins@.len(),
        n <= 256,
    ensures
        r as int == anchor_len(a, ins@, n as int, bb),
        r <= 600,
{
    // A probe's class test and its bail class's compare.
    let c = cls_len_x(ins, n) + bk_x(bb);
    match a {
        Anchor::SubjectStart => 1,
        Anchor::SubjectEnd => 2,
        Anchor::MatchStart => 3,
        Anchor::Circ => 3,
        Anchor::Dollar { endonly } => if endonly {
            4
        } else {
            2 + 5 + 4 + c
        },
        Anchor::SubjectEndOrNewline => 5 + 4 + c,
        Anchor::DollarMultiline => 4 + c + 2,
        Anchor::CircMultiline { alt_circumflex } => 4 + (if alt_circumflex {
            0
        } else if bb {
            7
        } else {
            2
        }) + 5 + c,
    }
}

/// [`anchor_b`] for the anchors that read no newline: `\A`, `\z`, `\G`,
/// `^` and `$` with `PCRE2_DOLLAR_ENDONLY`.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn anchor_plain_b(out: &mut Ops, q: usize, l: &BtLayout, a: Anchor, ins: &Vec<bool>)
    requires
        q < 0x0800_0010,
        l.back < 0x1000_0000,
        l.ncl <= ins@.len(),
        l.ncl <= 256,
        a is SubjectStart || a is SubjectEnd || a is MatchStart || a is Circ || (a matches Anchor::Dollar { endonly }
            && endonly),
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + anchor_insns(q as int, l.lay(), a, ins@),
{
    let ghost start = old(out)@;
    let ghost lay = l.lay();
    let back = l.back;
    match a {
        Anchor::SubjectStart => {
            out.push(cbx_x(q, 2, true, back));
        },
        Anchor::SubjectEnd => {
            out.push(Op::CmpPosLen);
            out.push(bc_x(q + 1, Cond::Ne, back));
        },
        Anchor::MatchStart => {
            out.push(Op::LoadBlk { t: 11, k: B_OFFSET });
            out.push(Op::CmpReg { n: 2, m: 11 });
            out.push(bc_x(q + 2, Cond::Ne, back));
        },
        Anchor::Circ => {
            out.push(cbx_x(q, 2, true, back));
            out.push(Op::LoadBlk { t: 11, k: B_NOTBOL });
            out.push(cbw_x(q + 2, 11, true, back));
        },
        _ => {
            out.push(Op::LoadBlk { t: 11, k: B_NOTEOL });
            out.push(cbw_x(q + 1, 11, true, back));
            out.push(Op::CmpPosLen);
            out.push(bc_x(q + 3, Cond::Ne, back));
        },
    }
    assert(out@ =~= start + anchor_insns(q as int, lay, a, ins@));
}

/// [`anchor_b`] for `\Z` and `$` without `PCRE2_DOLLAR_ENDONLY`.
fn anchor_zed_b(out: &mut Ops, q: usize, l: &BtLayout, a: Anchor, ins: &Vec<bool>)
    requires
        q < 0x0800_0010,
        l.back < 0x1000_0000,
        l.ncl <= ins@.len(),
        l.ncl <= 256,
        l.bail ==> 1 <= l.ncl,
        a is SubjectEndOrNewline || (a matches Anchor::Dollar { endonly } && !endonly),
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + anchor_insns(q as int, l.lay(), a, ins@),
{
    let ghost start = old(out)@;
    let ghost lay = l.lay();
    let n = l.ncl;
    let bb = l.bail;
    let back = l.back;
    let e = q + anchor_len_x(a, ins, n, bb);
    if let Anchor::Dollar { .. } = a {
        out.push(Op::LoadBlk { t: 11, k: B_NOTEOL });
        out.push(cbw_x(q + 1, 11, true, back));
        zed_b(out, q + 2, ins, n, bb, e, back);
    } else {
        zed_b(out, q, ins, n, bb, e, back);
    }
    assert(out@ =~= start + anchor_insns(q as int, lay, a, ins@));
}

/// [`anchor_b`] for multiline `^` and `$`.
fn anchor_ml_b(out: &mut Ops, q: usize, l: &BtLayout, a: Anchor, ins: &Vec<bool>)
    requires
        q < 0x0800_0010,
        l.back < 0x1000_0000,
        l.ncl <= ins@.len(),
        l.ncl <= 256,
        l.bail ==> 1 <= l.ncl,
        a is DollarMultiline || a is CircMultiline,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + anchor_insns(q as int, l.lay(), a, ins@),
{
    let ghost start = old(out)@;
    let ghost lay = l.lay();
    let n = l.ncl;
    let bb = l.bail;
    let back = l.back;
    let e = q + anchor_len_x(a, ins, n, bb);
    let c = cls_len_x(ins, n) + bk_x(bb);
    if let Anchor::CircMultiline { alt_circumflex } = a {
        out.push(cbx_x(q, 2, true, q + 4));
        out.push(Op::LoadBlk { t: 11, k: B_NOTBOL });
        out.push(cbw_x(q + 2, 11, true, back));
        out.push(b_to_x(q + 3, e));
        let a2: usize = if alt_circumflex {
            0
        } else {
            2
        };
        if !alt_circumflex {
            out.push(Op::CmpPosLen);
            out.push(bc_x(q + 5, Cond::Eq, back));
        }
        // Multiline `^`'s peek (`btsim::cml_pk`, #835).
        let w = if !alt_circumflex && bb {
            pk_tail_b(out, q + 4 + a2, n, bb, true)
        } else {
            0
        };
        probe_before_b(out, q + 4 + a2 + w, ins, n, bb, e, back);
    } else {
        let at_end = q + 4 + c;
        probe_at_b(out, q, ins, n, bb, at_end, e, back);
        out.push(Op::LoadBlk { t: 11, k: B_NOTEOL });
        out.push(cbw_x(at_end + 1, 11, true, back));
    }
    assert(out@ =~= start + anchor_insns(q as int, lay, a, ins@));
}

/// Appends [`anchor_insns`] for the anchor `a` at `q` to `out`.
fn anchor_b(out: &mut Ops, q: usize, l: &BtLayout, a: Anchor, ins: &Vec<bool>)
    requires
        q < 0x0800_0010,
        l.back < 0x1000_0000,
        l.ncl <= ins@.len(),
        l.ncl <= 256,
        l.bail ==> 1 <= l.ncl,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + anchor_insns(q as int, l.lay(), a, ins@),
{
    match a {
        Anchor::SubjectEndOrNewline => anchor_zed_b(out, q, l, a, ins),
        Anchor::Dollar { endonly } => if endonly {
            anchor_plain_b(out, q, l, a, ins)
        } else {
            anchor_zed_b(out, q, l, a, ins)
        },
        Anchor::DollarMultiline | Anchor::CircMultiline { .. } => anchor_ml_b(out, q, l, a, ins),
        _ => anchor_plain_b(out, q, l, a, ins),
    }
}

/// Appends [`wb_insns`] for `\b` (`\B` when `neg`) at `q` to `out`.
#[verifier::spinoff_prover]
fn wb_b(out: &mut Ops, q: usize, l: &BtLayout, neg: bool, ins: &Vec<bool>)
    requires
        q < 0x0800_0010,
        l.back < 0x1000_0000,
        l.ncl <= ins@.len(),
        l.ncl <= 256,
        l.bail ==> 1 <= l.ncl,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + wb_insns(q as int, l.lay(), neg, ins@),
{
    let ghost start = old(out)@;
    let ghost lay = l.lay();
    let n = l.ncl;
    let bb = l.bail;
    let back = l.back;
    let c = cls_len_x(ins, n) + bk_x(bb);
    let bw = q + 3 + 5 + c;
    let bn = bw + 4 + c;
    let e = bn + 4 + c;
    let rne = if neg {
        back
    } else {
        e
    };
    let req = if neg {
        e
    } else {
        back
    };
    let ghost hd = seq![
        Insn::LdrBlk { t: 11, k: B_FLOOR },
        Insn::CmpReg { n: 2, m: 11 },
        bc(q + 2, Cond::Ls, bn as int),
    ];
    let ghost pb = probe_before(q + 3, ins@, n as int, bb, bw as int, bn as int);
    let ghost pw = probe_at(bw as int, ins@, n as int, bb, rne as int, req as int, rne as int);
    let ghost pn = probe_at(bn as int, ins@, n as int, bb, req as int, rne as int, req as int);
    out.push(Op::LoadBlk { t: 11, k: B_FLOOR });
    out.push(Op::CmpReg { n: 2, m: 11 });
    out.push(bc_x(q + 2, Cond::Ls, bn));
    assert(out@ =~= start + hd);
    probe_before_b(out, q + 3, ins, n, bb, bw, bn);
    probe_at_b(out, bw, ins, n, bb, rne, req, rne);
    probe_at_b(out, bn, ins, n, bb, req, rne, req);
    assert(out@ == start + hd + pb + pw + pn);
    assert(wb_insns(q as int, lay, neg, ins@) == hd + pb + pw + pn);
    assert(start + hd + pb + pw + pn =~= start + (hd + pb + pw + pn));
}

/// Appends the body ([`body_insns`]) of a backreference's, an anchor's or a
/// word boundary's template for instruction `k` to `out`, past its head's
/// charge ([`tmpl_b`]'s arms that read the subject around the position).
fn look_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.captures <= super::btenc::MAX_CAPS,
        forall|q: int| 0 <= q < p.insts@.len() ==> #[trigger] inst_ok(*p, l.lay(), q),
        p.insts@[k as int] is Backref || p.insts@[k as int] is Assert || p.insts@[k as int] is WordBoundary,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + body_insns(
            *p,
            l.lay(),
            k as int,
            l.lay().heads[k as int] + chg_len(l.lay().chg[k as int]),
        ),
{
    let ghost lay = l.lay();
    let h = l.heads[k];
    assert(lay.heads[k as int] == h as int);
    let c = l.chg[k];
    assert(lay.chg[k as int] == c as int);
    let q = if c > 0 {
        h + 2
    } else {
        h
    };
    assert(inst_ok(*p, lay, k as int));
    proof {
        reveal(inst_ok);
    }
    match p.insts[k] {
        Inst::Backref { group, caseless } => {
            if caseless {
                refi_b(out, q, l, group, p.compile_options & crate::options::MATCH_UNSET_BACKREF != 0)
            } else {
                ref_b(out, q, l, group, p.compile_options & crate::options::MATCH_UNSET_BACKREF != 0)
            }
        },
        Inst::Assert(a) => {
            assert(lay.ins[k as int] == sets_view(l.ins@[k as int]));
            assert(l.ins@[k as int]@.len() == 1);
            anchor_b(out, q, l, a, &l.ins[k][0])
        },
        Inst::WordBoundary { negated } => {
            assert(lay.ins[k as int] == sets_view(l.ins@[k as int]));
            assert(l.ins@[k as int]@.len() == 1);
            wb_b(out, q, l, negated, &l.ins[k][0])
        },
        _ => {},
    }
}

/// Appends [`lut_insns`] at `q` to `out`.
fn lut_b(out: &mut Ops, q: usize, ins: &Vec<bool>, n: u32, bb: bool, fail: usize)
    requires
        n <= ins@.len(),
        1 <= n <= 256,
        q < 0x3000_0000,
        fail < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + lut_insns(q as int, ins@, n as int, bb, fail as int),
        final(out)@.len() <= old(out)@.len() + 520,
{
    let ghost start = old(out)@;
    let k = count_true(ins, n);
    if k >= n {
        let a1 = bc_x(q + 1, Cond::Hs, fail);
        out.push(Op::CmpReg { n: 15, m: 1 });
        out.push(a1);
        out.push(Op::AddImm { d: 15, n: 15, imm: 1 });
        proof {
            reveal(lut_insns);
        }
        assert(out@ =~= start + lut_insns(q as int, ins@, n as int, bb, fail as int));
    } else {
        lut_chain_b(out, q, ins, n, bb, fail, k);
    }
}

/// [`lut_b`] for a class some unit is outside of (`k`, the units in it,
/// below `n`): the load, the bail compare and the chain of compares. Apart
/// from [`lut_b`], each part appended by a helper of its own and on its
/// own prover, so that the query stays small and does not move with its
/// neighbours: `lut_b` in one piece took 4.6M to 5.5M in the module's
/// shared query here, 21.8M on the arm64 CI runner and 22.3M alone; this
/// takes 3.5M (BT-accept).
#[verifier::spinoff_prover]
fn lut_chain_b(out: &mut Ops, q: usize, ins: &Vec<bool>, n: u32, bb: bool, fail: usize, k: u32)
    requires
        n <= ins@.len(),
        1 <= n <= 256,
        q < 0x3000_0000,
        fail < 0x4000_0000,
        k as int == count_eq(ins@, true, 0, n as int),
        k < n,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + lut_insns(q as int, ins@, n as int, bb, fail as int),
        final(out)@.len() <= old(out)@.len() + 520,
{
    hide(chain_insns);
    hide(count_eq);
    let ghost start = old(out)@;
    let take = k <= n - k;
    assert(take == takes(ins@, n as int));
    let m = if take {
        k
    } else {
        n - k
    };
    let h = q + 4 + bk_x(bb);
    let ok = h + 2 * (m as usize) + if take {
        1
    } else {
        0
    };
    let to = if take {
        ok
    } else {
        fail
    };
    let ghost hd = lut_hd(q as int, fail as int);
    let ghost bc4 = bchk(q + 4, n as int, bb);
    let ghost ch = chain_insns(h as int, ins@, take, 0, n as int, to as int);
    let ghost tl = lut_tl(take, ok as int, fail as int);
    lut_hd_b(out, q, fail);
    let ghost o1 = out@;
    bchk_b(out, q + 4, n, bb);
    let ghost o2 = out@;
    let _r = chain_b(out, h, ins, take, n, to);
    let ghost o3 = out@;
    lut_tl_b(out, take, ok, fail);
    proof {
        assert(o1 == start + hd);
        assert(o2 == o1 + bc4);
        assert(o3 == o2 + ch);
        assert(out@ == o3 + tl);
        assert(_r <= h + 512);
        assert(ch.len() == _r - h);
        vstd::seq_lib::lemma_concat_associative(start, hd, bc4);
        vstd::seq_lib::lemma_concat_associative(start, hd + bc4, ch);
        vstd::seq_lib::lemma_concat_associative(start, hd + bc4 + ch, tl);
        lemma_lut_parts(q as int, ins@, n as int, bb, fail as int, take, ok as int);
    }
}

/// [`lut_insns`]' first four words: the window's compare and the unit's
/// load and class.
spec fn lut_hd(q: int, fail: int) -> Seq<Insn> {
    seq![
        Insn::CmpReg { n: 15, m: 1 },
        bc(q + 1, Cond::Hs, fail),
        Insn::LdrbSubject { t: 9, m: 15 },
        Insn::LdrbTable { t: 9, b: 5 },
    ]
}

/// [`lut_insns`]' last words after the chain: the jump past the fail
/// exit when the chain takes the class's units, and the position's step.
spec fn lut_tl(take: bool, ok: int, fail: int) -> Seq<Insn> {
    (if take {
        seq![b_to(ok - 1, fail)]
    } else {
        seq![]
    }) + seq![Insn::AddImm { d: 15, n: 15, imm: 1 }]
}

/// Appends [`lut_hd`] to `out`.
fn lut_hd_b(out: &mut Ops, q: usize, fail: usize)
    requires
        q < 0x3000_0000,
        fail < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + lut_hd(q as int, fail as int),
{
    let ghost start = old(out)@;
    let a1 = bc_x(q + 1, Cond::Hs, fail);
    out.push(Op::CmpReg { n: 15, m: 1 });
    out.push(a1);
    out.push(Op::LoadUnit { t: 9, m: 15 });
    out.push(Op::LoadTable { t: 9, b: 5 });
    assert(out@ =~= start + lut_hd(q as int, fail as int));
}

/// Appends [`lut_tl`] to `out`.
fn lut_tl_b(out: &mut Ops, take: bool, ok: usize, fail: usize)
    requires
        1 <= ok < 0x4000_0000,
        fail < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + lut_tl(take, ok as int, fail as int),
{
    let ghost start = old(out)@;
    if take {
        out.push(b_to_x(ok - 1, fail));
    }
    out.push(Op::AddImm { d: 15, n: 15, imm: 1 });
    assert(out@ =~= start + lut_tl(take, ok as int, fail as int));
}

/// [`lut_insns`] of a class some unit is outside of, in the parts
/// [`lut_chain_b`] appends.
proof fn lemma_lut_parts(q: int, ins: Seq<bool>, n: int, bb: bool, fail: int, take: bool, ok: int)
    requires
        count_eq(ins, true, 0, n) < n,
        take == takes(ins, n),
        ok == q + 4 + bk(bb) + 2 * (if take {
            count_eq(ins, true, 0, n)
        } else {
            n - count_eq(ins, true, 0, n)
        }) + if take {
            1int
        } else {
            0int
        },
    ensures
        lut_insns(q, ins, n, bb, fail) == lut_hd(q, fail) + bchk(q + 4, n, bb) + chain_insns(
            q + 4 + bk(bb),
            ins,
            take,
            0,
            n,
            if take {
                ok
            } else {
                fail
            },
        ) + lut_tl(take, ok, fail),
{
    reveal(lut_insns);
    let a = lut_hd(q, fail) + bchk(q + 4, n, bb) + chain_insns(
        q + 4 + bk(bb),
        ins,
        take,
        0,
        n,
        if take {
            ok
        } else {
            fail
        },
    );
    let tb = if take {
        seq![b_to(ok - 1, fail)]
    } else {
        seq![]
    };
    vstd::seq_lib::lemma_concat_associative(a, tb, seq![Insn::AddImm { d: 15, n: 15, imm: 1 }]);
}

/// [`lut_insns`] starts with the window's compare, not a `bti`.
proof fn lemma_lut_first(q: int, ins: Seq<bool>, n: int, bb: bool, fail: int)
    ensures
        lut_insns(q, ins, n, bb, fail).len() > 0,
        lut_insns(q, ins, n, bb, fail)[0] is CmpReg,
{
    reveal(lut_insns);
}

/// Appends [`lunits_insns`] at `q` over the class sets `sets` to `out`.
pub(crate) fn lunits_b(out: &mut Ops, q: usize, sets: &Vec<Vec<bool>>, n: u32, bb: bool, fail: usize)
    requires
        1 <= n <= 256,
        forall|j: int| 0 <= j < sets@.len() ==> (#[trigger] sets@[j])@.len() == n,
        sets@.len() <= 64,
        q < 0x1000_0000,
        fail < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + lunits_insns(q as int, sets_view(*sets), 0, n as int, bb, fail as int),
        final(out)@.len() <= old(out)@.len() + 520 * 64,
{
    let ghost start = old(out)@;
    let ghost sv = sets_view(*sets);
    let mut j = 0;
    let mut pc = q;
    while j < sets.len()
        invariant
            out.low(),
            1 <= n <= 256,
            forall|i: int| 0 <= i < sets@.len() ==> (#[trigger] sets@[i])@.len() == n,
            sets@.len() <= 64,
            sv == sets_view(*sets),
            j <= sets@.len(),
            q <= pc <= q + 520 * j,
            q < 0x1000_0000,
            fail < 0x4000_0000,
            out@.len() == start.len() + (pc - q),
            out@ + lunits_insns(pc as int, sv, j as int, n as int, bb, fail as int) == start + lunits_insns(
                q as int,
                sv,
                0,
                n as int,
                bb,
                fail as int,
            ),
        decreases sets@.len() - j,
    {
        let ghost before = out@;
        let mut t: Ops = Ops::new();
        lut_b(&mut t, pc, &sets[j], n, bb, fail);
        assert(sv[j as int] == sets@[j as int]@);
        assert(t@ =~= lut_insns(pc as int, sv[j as int], n as int, bb, fail as int));
        proof {
            lemma_lut_first(pc as int, sv[j as int], n as int, bb, fail as int);
            t.lemma_body();
        }
        let tl = t.len();
        let ghost tv = t@;
        out.append(t);
        assert(lunits_insns(pc as int, sv, j as int, n as int, bb, fail as int) == tv + lunits_insns(
            pc + tl,
            sv,
            j + 1,
            n as int,
            bb,
            fail as int,
        ));
        assert(before + lunits_insns(pc as int, sv, j as int, n as int, bb, fail as int) =~= out@ + lunits_insns(
            pc + tl,
            sv,
            j + 1,
            n as int,
            bb,
            fail as int,
        ));
        pc += tl;
        j += 1;
    }
    assert(lunits_insns(pc as int, sv, j as int, n as int, bb, fail as int) == Seq::<Insn>::empty());
    assert(out@ =~= start + lunits_insns(q as int, sv, 0, n as int, bb, fail as int));
}

/// [`gset`] of the map's `n` classes, built.
pub(crate) fn gset_x(n: u32) -> (r: Vec<bool>)
    requires
        1 <= n <= 256,
    ensures
        r@ == gset(n as int),
{
    let mut v: Vec<bool> = Vec::new();
    let mut c: u32 = 0;
    while c < n
        invariant
            c <= n <= 256,
            v@.len() == c,
            forall|i: int| 0 <= i < c ==> v@[i] == (i != n - 1),
        decreases n - c,
    {
        v.push(c != n - 1);
        c += 1;
    }
    assert(v@ =~= gset(n as int));
    v
}

/// Appends [`look_at_insns`] at `q` to `out`.
fn look_at_b(out: &mut Ops, q: usize, behind: Option<u32>, no: usize, n: u32, bb: bool, w: bool)
    requires
        1 <= n <= 256,
        q < 0x0800_0010,
        no < 0x4000_0000,
        behind matches Some(len) ==> len < 0x1000 && (bb && w ==> len <= super::btlookn::LOOKN_MAX),
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + look_at_insns(q as int, behind, no as int, n as int, bb, w),
        final(out)@.len() <= old(out)@.len() + 6 + 520 * 64,
{
    proof { reveal(look_at_insns); }
    let ghost start = old(out)@;
    match behind {
        Some(len) => {
            out.push(Op::LoadBlk { t: 11, k: B_FLOOR });
            out.push(Op::SubImm { d: 15, n: 2, imm: len });
            out.push(Op::CmpReg { n: 11, m: 15 });
            out.push(bc_x(q + 3, Cond::Hi, no));
            if bb && w {
                super::btlookn::wguard_b(out, q + 4, len, n, no);
            } else if bb {
                out.push(Op::SubImm { d: 15, n: 2, imm: 1 });
                let g = gset_x(n);
                lut_b(out, q + 5, &g, n, true, no);
                out.push(Op::SubImm { d: 15, n: 2, imm: len });
            }
        },
        None => {
            out.push(Op::AddImm { d: 15, n: 2, imm: 0 });
        },
    }
    assert(out@ =~= start + look_at_insns(q as int, behind, no as int, n as int, bb, w));
}

/// Appends the body ([`look_insns`]) of a one-step lookaround's template,
/// or of its `LookEnd`'s, for instruction `k` at `q` to `out`.
#[verifier::spinoff_prover]
pub(crate) fn look1_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] inst_ok(*p, l.lay(), j),
        p.insts@[k as int] is LookStart || p.insts@[k as int] is LookEnd,
        look1_part(*p, k as int),
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + look_insns(*p, l.lay(), k as int, q as int),
{
    let ghost lay = l.lay();
    let ghost start = old(out)@;
    assert(inst_ok(*p, lay, k as int));
    proof {
        reveal(inst_ok);
    }
    match p.insts[k] {
        Inst::LookStart { look, .. } => {
            assert(inst_ok(*p, lay, k + 1));
            assert(lay.ins[k + 1] == sets_view(l.ins@[k + 1]));
            let cont = l.heads[k + 3];
            assert(lay.heads[k + 3] == cont as int);
            let (ok, no) = if look.negated {
                (l.back, cont)
            } else {
                (cont, l.back)
            };
            let behind = match look.kind {
                LookKind::Behind { max, .. } => Some(max),
                _ => None,
            };
            let s0 = out.len();
            let w = super::btlookn::look1_wide_x(p, k);
            look_at_b(out, q, behind, no, l.ncl, l.bail, w);
            assert(out@ =~= start + look_at_insns(q as int, behind, no as int, lay.ncl, lay.bail, w));
            let at = q + (out.len() - s0);
            let b0 = out.len();
            lunits_b(out, at, &l.ins[k + 1], l.ncl, l.bail, no);
            let e = at + (out.len() - b0);
            out.push(b_to_x(e, ok));
            assert(out@ =~= start + look_insns(*p, lay, k as int, q as int));
        },
        _ => {
            out.push(b_to_x(q, 4));
            assert(out@ =~= start + look_insns(*p, lay, k as int, q as int));
        },
    }
}

/// Appends [`scan_insns`] at `q` to `out`.
fn scan_b(out: &mut Ops, q: usize, l: &BtLayout, t: u32)
    requires
        q < 0x0800_0010,
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + scan_insns(q as int, l.lay(), t as int),
{
    let ghost start = old(out)@;
    let nv = nv_x(l);
    out.push(Op::SubImm { d: 16, n: 6, imm: 8 * (4 + nv) });
    out.push(Op::CmpReg { n: 16, m: 4 });
    out.push(bc_x(q + 2, Cond::Lo, 4));
    out.push(Op::Mov { d: 6, s: 16 });
    out.push(Op::LoadFrame { t: 9, k: 0 });
    out.push(Op::CmpWImm { n: 9, imm: t });
    out.push(bc_x(q + 6, Cond::Lo, q));
    assert(out@ =~= start + scan_insns(q as int, l.lay(), t as int));
}

// ---- Verbs (BT-verbs) ----

/// Appends [`bscan_insns`] at `q` to `out`.
fn bscan_b(out: &mut Ops, q: usize, l: &BtLayout, t: u32)
    requires
        q < 0x0800_0010,
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + bscan_insns(q as int, l.lay(), t as int),
{
    let ghost start = old(out)@;
    let nv = nv_x(l);
    out.push(Op::SubImm { d: 16, n: 6, imm: 8 * (4 + nv) });
    out.push(Op::CmpReg { n: 16, m: 4 });
    out.push(bc_x(q + 2, Cond::Lo, 4));
    out.push(Op::Mov { d: 6, s: 16 });
    out.push(Op::LoadFrame { t: 9, k: 0 });
    out.push(Op::CmpWImm { n: 9, imm: t });
    out.push(bc_x(q + 6, Cond::Ne, q));
    assert(out@ =~= start + bscan_insns(q as int, l.lay(), t as int));
}

/// Appends [`repush_insns`] at `q` to `out`.
fn repush_b(out: &mut Ops, q: usize, l: &BtLayout)
    requires
        q < 0x0800_0100,
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + repush_insns(q as int, l.lay()),
{
    let ghost start = old(out)@;
    let nv = nv_x(l);
    out.push(Op::AddImm { d: 16, n: 6, imm: 8 * (4 + nv) });
    out.push(Op::CmpReg { n: 16, m: 7 });
    out.push(bc_x(q + 2, Cond::Hi, 4));
    out.push(Op::Mov { d: 6, s: 16 });
    assert(out@ =~= start + repush_insns(q as int, l.lay()));
}

/// Appends [`vend_insns`] at `q` to `out`.
fn vend_b(out: &mut Ops, q: usize, skip: bool, dw: u32)
    requires
        q < 0x0800_0100,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + vend_insns(q as int, skip, dw as int),
{
    let ghost start = old(out)@;
    if skip {
        out.push(Op::StoreBlk { t: 2, k: B_END });
        out.push(Op::LoadBlk { t: 11, k: dw });
        out.push(Op::StoreBlk { t: 11, k: B_AT });
        out.push(b_to_x(q + 3, 2));
    } else {
        out.push(Op::LoadBlk { t: 11, k: dw });
        out.push(Op::StoreBlk { t: 11, k: B_AT });
        out.push(b_to_x(q + 2, 2));
    }
    assert(out@ =~= start + vend_insns(q as int, skip, dw as int));
}

/// Appends [`verb_insns`] for instruction `k` at `q` to `out`.
fn verb_b(out: &mut Ops, _p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        l.sized(*_p),
        k < _p.insts@.len(),
        forall|j: int| 0 <= j < _p.insts@.len() ==> #[trigger] inst_ok(*_p, l.lay(), j),
        _p.insts@[k as int] is Verb,
        !crate::vm::spec::accept_at(*_p, k as int),
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + verb_insns(*_p, l.lay(), k as int, q as int),
{
    let ghost lay = l.lay();
    let ghost start = old(out)@;
    assert(inst_ok(*_p, lay, k as int));
    proof {
        reveal(inst_ok);
        reveal(verb_insns);
    }
    assert(verb_ok(*_p, lay, k as int) || super::btskipn::skipn_ok(*_p, lay, k as int));
    let nh = l.heads[k + 1];
    assert(lay.heads[k + 1] == nh as int);
    if super::btscope::mark_name_x(_p, k) {
        // BT-mark part 3: the mark's store (`btsim::mark_insns`), then
        // the push.
        let n: u32 = match _p.insts[k] {
            Inst::Verb { name: Some(n), .. } => n,
            _ => 0,
        };
        assert(crate::vm::spec::mark_name(*_p, k as int) == Some(n));
        assert(l.mark);
        let nv = nv_x(l);
        let w = (d0_x(l) as u64 + n as u64) as u32;
        store_b(out, q, true, w, 11, V0 + l.nslots + l.nregs + 1, l);
        out.push(Op::StoreBlk { t: 11, k: V0 + nv });
        let ghost m = out@;
        assert(m =~= start + super::btsim::mark_insns(*_p, lay, k as int, q as int));
        // BT-recurse-then (#2423): the link's load before the push.
        verb_push_b(out, q + 7, l.site[k], nh, l);
        assert(out@ =~= start + verb_insns(*_p, lay, k as int, q as int));
    } else {
        verb_push_b(out, q, l.site[k], nh, l);
        assert(out@ =~= start + verb_insns(*_p, lay, k as int, q as int));
    }
}

/// Appends [`verb_b`]'s push from `q` (BT-recurse-then, #2423): the
/// link's load ([`lk_ld`](super::btsim::lk_ld)), the push of site `s` and
/// the branch to `h`. On its own, so that [`verb_b`]'s context stays
/// small (rlimit headroom on the arm64 verus check).
fn verb_push_b(out: &mut Ops, q: usize, s: u32, h: usize, l: &BtLayout)
    requires
        q < 0x0800_0020,
        h < 0x4000_0000,
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        l.fb < 0x1000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + super::btsim::lk_ld(l.lay()) + push_insns(
            q as int + super::btsim::rk(l.lay()),
            s as int,
            l.lay(),
        ) + seq![b_to(q as int + super::btsim::rk(l.lay()) + push_len(l.lay()), h as int)],
{
    let ghost start = old(out)@;
    let r = rk_x(l);
    lk_ld_b(out, l);
    push_b(out, q + r, s, l);
    out.push(b_to_x(q + r + 11 + 2 * (nv_x(l) as usize), h));
    assert(out@ =~= start + super::btsim::lk_ld(l.lay()) + push_insns(
        q as int + super::btsim::rk(l.lay()),
        s as int,
        l.lay(),
    ) + seq![b_to(q as int + super::btsim::rk(l.lay()) + push_len(l.lay()), h as int)]);
}

/// Appends [`verb_res_insns`] for the verb at `k` at `q` to `out`.
fn verb_res_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        verb_ok(*p, l.lay(), k as int),
        q < 0x0800_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + verb_res_insns(*p, l.lay(), k as int, q as int),
{
    let ghost lay = l.lay();
    let ghost start = old(out)@;
    let vk = super::btscope::verb_kind_mx(p, k);
    chg_b(out, q, 1);
    if vk == 5 || vk == 6 || vk == 7 {
        out.push(b_to_x(q + 2, l.back));
    } else {
        let s = super::btscope::vscope_mx(p, &l.ctx, k);
        if s >= 0 {
            let su = s as usize;
            assert(lay.dw[k as int] == s as int);
            assert(lay.site[su as int] == l.site@[su as int] as int);
            bscan_b(out, q + 2, l, l.site[su]);
            // BT-recurse-then (#2423): the link back from the boundary's
            // frame.
            let rr = 2 * rk_x(l);
            lk_rl_b(out, l);
            repush_b(out, q + 9 + rr, l);
            out.push(b_to_x(q + 13 + rr, l.back));
        } else if super::btrecurse::has_rec_x(p) {
            // BT-recurse-v: the open call's mark, as a `GroupEnd`'s scan
            // finds it.
            let ghost s1 = out@;
            out.push(Op::LoadBlk { t: 15, k: B_ZERO });
            out.push(Op::LoadBlk { t: 14, k: B_ZERO });
            out.push(Op::SubImm { d: 14, n: 14, imm: 1 });
            assert(out@ =~= s1 + super::btsim::vlv_insns());
            super::btrecurse::round_b(out, l, q + 5, q + 27);
            repush_b(out, q + 22, l);
            out.push(b_to_x(q + 26, l.back));
            vend_b(out, q + 27, vk == 3, l.dw[k]);
            assert(out@ =~= s1 + super::btsim::vrec_insns(q + 2, lay, vk == 3, lay.dw[k as int]));
        } else {
            vend_b(out, q + 2, vk == 3, l.dw[k]);
        }
    }
    assert(out@ =~= start + verb_res_insns(*p, lay, k as int, q as int));
}

/// [`verb_ok`], checked.
fn verb_ok_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
    ensures
        r == verb_ok(*p, l.lay(), k as int),
{
    let ghost lay = l.lay();
    let n = p.insts.len();
    let vk = super::btscope::verb_kind_mx(p, k);
    let site = l.site[k];
    assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
    let site_ok = site != u32::MAX && (site as usize) < l.sitek.len();
    if !(k + 1 < n && vk != 0 && l.verbs && l.ctx.len() == n && site_ok) {
        return false;
    }
    // BT-mark part 3: a mark-setting verb's name in its data word, in a
    // layout with the mark's words.
    if super::btscope::mark_name_x(p, k) {
        let nm: u32 = match p.insts[k] {
            Inst::Verb { name: Some(nm), .. } => nm,
            _ => 0,
        };
        assert(crate::vm::spec::mark_name(*p, k as int) == Some(nm));
        if !l.mark {
            return false;
        }
        let d = d0_x(l);
        if d as u64 + nm as u64 >= 0x1000 || !data_at_x(l, d + nm, nm as u64) {
            return false;
        }
    }
    if vk == 5 || vk == 6 || vk == 7 {
        return true;
    }
    let s = super::btscope::vscope_mx(p, &l.ctx, k);
    if s >= 0 {
        let su = s as usize;
        let ss = l.site[su];
        assert(lay.site[su as int] == if ss == u32::MAX { -1int } else { ss as int });
        l.dw[k] as i64 == s && ss != u32::MAX && (ss as usize) < l.sitek.len()
    } else {
        proof {
            super::btscope::lemma_vk_code(crate::vm::spec::verb_kind_m(*p, k as int));
        }
        data_at_x(l, l.dw[k], 0x8000_0000_0000_0000u64 + vk as u64) && (!super::btrecurse::has_rec_x(p) || (l.c0
            <= l.e0 && l.e0 < l.m0 && l.m0 <= 255 && (l.m0 as usize) <= l.sitek.len()))
    }
}

// ---- (*ACCEPT) (BT-accept) ----

use super::btenc::accept_x;

/// Whether `p` has an unnamed `(*ACCEPT)` (BT-accept): its layout is one
/// with verbs, whose answers are stated over `vm_run_cv`.
pub(crate) fn has_accept_x(p: &Program<u8>) -> (r: bool)
    ensures
        r == !crate::vm::spec::no_accept(*p),
{
    let mut k = 0;
    while k < p.insts.len()
        invariant
            k <= p.insts@.len(),
            forall|j: int| 0 <= j < k ==> !#[trigger] crate::vm::spec::accept_at(*p, j),
        decreases p.insts@.len() - k,
    {
        if accept_x(p, k) {
            return true;
        }
        k += 1;
    }
    false
}

/// Whether `p` has a script run's check (BT-sr) or a `\X` (BT-X): not
/// `spec::plain`, so laid out as a verb program is, its answers over
/// `vm_run_cv` ([`layout_base`]).
pub(crate) fn has_sr_x(p: &Program<u8>) -> (r: bool)
    ensures
        r == !(crate::vm::spec::no_sr(*p) && crate::vm::spec::no_xg(*p)),
{
    let mut k = 0;
    while k < p.insts.len()
        invariant
            k <= p.insts@.len(),
            forall|j: int| 0 <= j < k ==> !#[trigger] crate::vm::spec::sr_at(*p, j),
            forall|j: int| 0 <= j < k ==> !#[trigger] crate::vm::spec::xg_at(*p, j),
        decreases p.insts@.len() - k,
    {
        if matches!(p.insts[k], Inst::ScriptRun { .. } | Inst::ExtGrapheme) {
            proof {
                assert(crate::vm::spec::sr_at(*p, k as int) || crate::vm::spec::xg_at(*p, k as int));
            }
            return true;
        }
        k += 1;
    }
    false
}

/// The innermost `LookStart` whose body holds instruction `k`
/// (`spec::look_encl`), or `k` itself when none does: the data word of an
/// `(*ACCEPT)` at `k` (`btsim::accept_ok`).
pub(crate) fn encl_x(p: &Program<u8>, k: usize) -> (r: usize)
    requires
        k < p.insts@.len(),
    ensures
        r <= k,
        r == k ==> forall|s: int| !#[trigger] crate::vm::spec::look_encl(*p, s, k as int),
        r < k ==> crate::vm::spec::look_encl(*p, r as int, k as int),
{
    let mut r = k;
    let mut s = 0;
    while s < k
        invariant
            s <= k < p.insts@.len(),
            r == k || (r < s && crate::vm::spec::look_encl(*p, r as int, k as int)),
            r == k ==> forall|t: int| 0 <= t < s ==> !#[trigger] crate::vm::spec::look_encl(*p, t, k as int),
        decreases k - s,
    {
        if let Inst::LookStart { end, .. } = p.insts[s] {
            if k < end as usize {
                r = s;
            }
        }
        s += 1;
    }
    r
}

/// [`super::btsim::accept_ok`], checked.
fn accept_ok_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
    ensures
        r == super::btsim::accept_ok(*p, l.lay(), k as int),
{
    let ghost lay = l.lay();
    let n = p.insts.len();
    let site = l.site[k];
    assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
    proof {
        reveal(super::btsim::acc_norec);
    }
    if !(site == u32::MAX && l.verbs) {
        return false;
    }
    let rec = super::btrecurse::has_rec_x(p);
    let j = l.dw[k] as usize;
    assert(lay.dw[k as int] == j as int);
    if j == k {
        proof {
            reveal(super::btsim::no_encl);
        }
        return encl_x(p, k) == k && (!rec || acc_rec_ok_x(p, l));
    }
    if rec {
        return false;
    }
    if j >= n || !super::btnapla::acc_look_ok_x(p, l, j) {
        return false;
    }
    let sj = l.site[j];
    assert(lay.site[j as int] == if sj == u32::MAX { -1int } else { sj as int });
    match p.insts[j] {
        Inst::LookStart { end, cond_no, .. } => {
            j < k && k < (end as usize) && sj != u32::MAX && (sj as usize) < l.sitek.len() && (l.l0 as usize)
                < l.sitek.len() && l.sitek.len() <= 0xff && (end as usize) + 1 < n && match cond_no {
                Some(t) => j < (t as usize) && (t as usize) < n,
                None => true,
            }
        },
        _ => false,
    }
}

/// [`super::btsim::acc_rec_ok`], checked (BT-accept-rec, #1771): one pass
/// over the calls' sites.
fn acc_rec_ok_x(p: &Program<u8>, l: &BtLayout) -> (r: bool)
    requires
        l.sized(*p),
    ensures
        r == super::btsim::acc_rec_ok(*p, l.lay()),
{
    let ghost lay = l.lay();
    let n = p.insts.len();
    let ns = l.sitek.len();
    assert(lay.sitek.len() == ns);
    if !(l.c0 < l.e0 && l.e0 < l.m0 && (l.m0 as usize) <= ns && l.m0 <= 255) {
        return false;
    }
    let k0 = l.sitek[l.c0 as usize];
    assert(lay.sitek[lay.c0] == k0 as int);
    if k0 >= n {
        assert(crate::vm::spec::accept_ret(*p, k0 as int) == -1);
        return false;
    }
    let r = match super::btchain::accept_ret_x(p, k0) {
        Some(r) => r,
        None => return false,
    };
    assert(super::btsim::acc_tgt(*p, lay) == r as int);
    assert(lay.chg[r as int] == l.chg@[r as int] as int);
    if l.chg[r] == 0 {
        return false;
    }
    let mut s = l.c0 as usize;
    while s < l.e0 as usize
        invariant
            lay == l.lay(),
            n == p.insts@.len(),
            ns == l.sitek@.len() == lay.sitek.len(),
            l.c0 as usize <= s <= l.e0 as usize,
            (l.e0 as usize) <= ns,
            super::btsim::acc_tgt(*p, lay) == r as int,
            forall|t: int| lay.c0 <= t < s ==> #[trigger] crate::vm::spec::accept_ret(*p, lay.sitek[t]) == r as int,
        decreases l.e0 as usize - s,
    {
        let ks = l.sitek[s];
        assert(lay.sitek[s as int] == ks as int);
        let ok = ks < n && match super::btchain::accept_ret_x(p, ks) {
            Some(e) => e == r,
            None => false,
        };
        if !ok {
            proof {
                reveal(super::btsim::acc_rets);
                assert(lay.c0 <= s < lay.e0);
                assert(crate::vm::spec::accept_ret(*p, lay.sitek[s as int]) != r as int);
            }
            return false;
        }
        s += 1;
    }
    proof {
        reveal(super::btsim::acc_rets);
    }
    true
}

/// The words of an `(*ACCEPT)`'s template (`btsim::accept_insns`): 60 at
/// the top level in a program with recursion (BT-accept-rec,
/// `btsim::acc_rec_insns`).
pub(crate) open spec fn acc_len(p: Program<u8>, l: BtLay, k: int) -> int {
    let j = l.dw[k];
    if j == k {
        if super::btsim::acc_norec(p) {
            23
        } else {
            60
        }
    } else if p.insts@[j] matches Inst::LookStart { look, cond_no, .. } && look.negated && cond_no is None {
        10
    } else {
        15
    }
}

/// [`acc_len`], computed.
fn acc_len_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        super::btsim::accept_ok(*p, l.lay(), k as int),
    ensures
        r as int == acc_len(*p, l.lay(), k as int),
{
    let ghost lay = l.lay();
    let j = l.dw[k] as usize;
    assert(lay.dw[k as int] == j as int);
    if j == k {
        proof {
            reveal(super::btsim::acc_norec);
        }
        return if super::btrecurse::has_rec_x(p) {
            60
        } else {
            23
        };
    }
    if j < p.insts.len() {
        if let Inst::LookStart { look, cond_no: None, .. } = p.insts[j] {
            if look.negated {
                return 10;
            }
        }
    }
    15
}

/// Appends a `Verb`'s body at `q` to `out`: [`accept_b`]'s for an
/// `(*ACCEPT)`, else [`verb_b`]'s. Apart from [`tmpl_b`], whose query the
/// `(*ACCEPT)` arm made larger and less stable (BT-accept).
fn verb_any_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] inst_ok(*p, l.lay(), j),
        p.insts@[k as int] is Verb,
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + super::btsim::body_insns(*p, l.lay(), k as int, q as int),
{
    if accept_x(p, k) {
        proof {
            assert(inst_ok(*p, l.lay(), k as int));
            reveal(inst_ok);
        }
        accept_b(out, p, l, k, q)
    } else {
        verb_b(out, p, l, k, q)
    }
}

/// Appends `btsim::accept_insns` for the `(*ACCEPT)` at `k` at `q` to
/// `out`.
#[verifier::spinoff_prover]
fn accept_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        super::btsim::accept_ok(*p, l.lay(), k as int),
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + super::btsim::accept_insns(*p, l.lay(), k as int, q as int),
{
    let ghost lay = l.lay();
    let ghost start = old(out)@;
    let j = l.dw[k] as usize;
    assert(lay.dw[k as int] == j as int);
    if j == k && super::btrecurse::has_rec_x(p) {
        // BT-accept-rec (`btsim::acc_rec_insns`): the open call's mark,
        // as a `GroupEnd`'s scan finds it, and its call's return; with
        // none, every frame back and the match test.
        proof {
            reveal(super::btsim::acc_norec);
        }
        assert(super::btsim::acc_rec_ok(*p, lay));
        let k0 = l.sitek[l.c0 as usize];
        assert(lay.sitek[lay.c0] == k0 as int);
        assert(k0 < p.insts.len());
        let r = match super::btchain::accept_ret_x(p, k0) {
            Some(r) => r,
            None => {
                // `acc_rec_ok`: the call's group's end is in the program.
                proof {
                    assert(false);
                }
                return;
            },
        };
        assert(r as int == super::btsim::acc_tgt(*p, lay));
        assert(lay.heads[r as int] == l.heads@[r as int] as int);
        out.push(Op::LoadBlk { t: 15, k: B_ZERO });
        out.push(Op::LoadBlk { t: 14, k: B_ZERO });
        out.push(Op::SubImm { d: 14, n: 14, imm: 1 });
        assert(out@ =~= start + super::btsim::vlv_insns());
        super::btrecurse::round_b(out, l, q + 3, q + 25);
        repush_b(out, q + 20, l);
        out.push(b_to_x(q + 24, l.heads[r]));
        out.push(Op::LoadBlk { t: 15, k: B_ZERO });
        out.push(Op::SubImm { d: 15, n: 15, imm: 1 });
        super::btrecurse::repush_loop_b(out, q + 27, l, q + 37);
        acc_top_b(out, l, q + 37);
        proof {
            reveal(super::btsim::acc_rec_insns);
        }
        assert(out@ =~= start + super::btsim::accept_insns(*p, lay, k as int, q as int));
        return;
    }
    if j == k {
        proof {
            reveal(super::btsim::acc_norec);
        }
        acc_top_b(out, l, q);
        assert(out@ =~= start + super::btsim::accept_insns(*p, lay, k as int, q as int));
        return;
    }
    let sj = l.site[j];
    assert(lay.site[j as int] == sj as int);
    scan_b(out, q, l, super::btnapla::acc_t_x(l));
    out.push(Op::CmpWImm { n: 9, imm: sj });
    out.push(bc_x(q + 8, Cond::Ne, 4));
    let (neg, cnd, end) = match p.insts[j] {
        Inst::LookStart { look, cond_no, end } => (look.negated, cond_no, end),
        _ => (false, None, 0),
    };
    if neg && cnd.is_none() {
        out.push(b_to_x(q + 9, l.back));
    } else {
        let to = match cnd {
            Some(t) if neg => {
                assert(lay.heads[t as int] == l.heads@[t as int] as int);
                l.heads[t as usize]
            },
            _ => {
                assert(lay.heads[end as int + 1] == l.heads@[end as int + 1] as int);
                l.heads[end as usize + 1]
            },
        };
        out.push(Op::LoadFrame { t: 11, k: 4 + l.nslots + l.nregs });
        out.push(Op::StoreBlk { t: 11, k: vstart_x(l) });
        out.push(Op::LoadFrame { t: 2, k: 1 });
        out.push(Op::CmpPosLen);
        out.push(bc_x(q + 13, Cond::Hi, 4));
        out.push(b_to_x(q + 14, to));
    }
    assert(out@ =~= start + super::btsim::accept_insns(*p, lay, k as int, q as int));
}

/// Appends `btsim::acc_top_insns` at `q` to `out`.
fn acc_top_b(out: &mut Ops, l: &BtLayout, q: usize)
    requires
        q < 0x0800_0100,
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        l.back < 0x1000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + super::btsim::acc_top_insns(q as int, l.lay()),
{
    let ghost start = old(out)@;
    let ghost lay = l.lay();
    {
        let vs = vstart_x(l);
        let nonempty = q + 11;
        let ends = q + 15;
        out.push(Op::LoadBlk { t: 11, k: vs });
        out.push(Op::CmpReg { n: 2, m: 11 });
        out.push(bc_x(q + 2, Cond::Ne, nonempty));
        out.push(Op::LoadBlk { t: 11, k: B_NOTEMPTY });
        out.push(cbw_x(q + 4, 11, true, l.back));
        out.push(Op::LoadBlk { t: 11, k: B_NOTEMPTY_ATSTART });
        out.push(cbw_x(q + 6, 11, false, nonempty));
        out.push(Op::LoadBlk { t: 15, k: B_OFFSET });
        out.push(Op::LoadBlk { t: 11, k: vs });
        out.push(Op::CmpReg { n: 11, m: 15 });
        out.push(bc_x(q + 10, Cond::Eq, l.back));
        out.push(Op::LoadBlk { t: 11, k: B_ENDANCHORED });
        out.push(cbw_x(q + 12, 11, false, ends));
        out.push(Op::CmpPosLen);
        out.push(bc_x(q + 14, Cond::Ne, q + 18));
        out.push(Op::StoreBlk { t: 2, k: B_END });
        out.push(Op::SetW { t: 0, imm: 1 });
        out.push(Op::Ret);
        // The drain (`btsim::drain_insns`).
        out.push(Op::SubImm { d: 16, n: 6, imm: 8 * (4 + nv_x(l)) });
        out.push(Op::CmpReg { n: 16, m: 4 });
        out.push(bc_x(q + 20, Cond::Lo, l.back));
        out.push(Op::Mov { d: 6, s: 16 });
        out.push(b_to_x(q + 22, q + 18));
    }
    assert(out@ =~= start + super::btsim::acc_top_insns(q as int, lay));
}

/// Whether `p` has a conditional group (BT-cond): its layout is one with
/// verbs, whose answers are stated over `vm_run_cv`.
fn has_cond_x(p: &Program<u8>) -> (r: bool)
    ensures
        r == !no_cond(*p),
{
    let mut k = 0;
    while k < p.insts.len()
        invariant
            k <= p.insts@.len(),
            forall|j: int| 0 <= j < k ==> !(#[trigger] p.insts@[j] is Cond),
        decreases p.insts@.len() - k,
    {
        if matches!(p.insts[k], Inst::Cond { .. }) {
            return true;
        }
        k += 1;
    }
    false
}

/// [`cond_ok`] (BT-cond).
pub(crate) fn cond_ok_x(p: &Program<u8>, cond: Condition) -> (r: bool)
    ensures
        r == cond_ok(*p, cond),
{
    match cond {
        Condition::Group(g) => {
            assert(cond_groups(*p, cond) =~= seq![g]);
            assert(cond_groups(*p, cond)[0] == g);
            assert(cond_groups(*p, cond).len() == 1);
            g <= p.captures
        },
        Condition::GroupList(i) => {
            if i as usize >= p.lists.len() {
                return false;
            }
            let gs = &p.lists[i as usize];
            let ghost cg = cond_groups(*p, cond);
            assert(cg == gs@);
            if gs.len() < 1 || gs.len() > 8 {
                return false;
            }
            let mut j = 0;
            while j < gs.len()
                invariant
                    j <= gs@.len(),
                    cg == gs@,
                    cg == cond_groups(*p, cond),
                    forall|t: int| 0 <= t < j ==> #[trigger] gs@[t] <= p.captures,
                decreases gs@.len() - j,
            {
                if gs[j] > p.captures {
                    assert(!(cg[j as int] <= p.captures));
                    return false;
                }
                j += 1;
            }
            assert(forall|t: int| 0 <= t < cg.len() ==> #[trigger] cg[t] <= p.captures);
            true
        },
        _ => false,
    }
}

/// The groups a condition [`cond_ok`] tests (BT-cond): their count.
fn cond_count_x(p: &Program<u8>, cond: Condition) -> (r: usize)
    requires
        cond_ok(*p, cond),
    ensures
        r as int == cond_groups(*p, cond).len(),
        1 <= r <= 8,
{
    match cond {
        Condition::GroupList(i) => p.lists[i as usize].len(),
        _ => 1,
    }
}

/// Appends [`cgrp_insns`] for group `g` at `a` to `out` (BT-cond).
pub(crate) fn cgrp_b(out: &mut Ops, a: usize, g: u32, last: bool, yes: usize, no: usize)
    requires
        a < 0x0800_1000,
        yes < 0x0800_1000,
        no < 0x1000_0000,
        g <= super::btenc::MAX_CAPS,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + cgrp_insns(a as int, g as int, last, yes as int, no as int),
{
    let ghost start = old(out)@;
    let sb = V0 + 2 * g;
    let skip = if last {
        no
    } else {
        a + 6
    };
    out.push(Op::LoadBlk { t: 15, k: sb });
    out.push(Op::AddImm { d: 11, n: 15, imm: 1 });
    out.push(cbx_x(a + 2, 11, false, skip));
    out.push(Op::LoadBlk { t: 14, k: sb + 1 });
    out.push(Op::AddImm { d: 11, n: 14, imm: 1 });
    if last {
        out.push(cbx_x(a + 5, 11, false, no));
    } else {
        out.push(cbx_x(a + 5, 11, true, yes));
    }
    assert(out@ =~= start + cgrp_insns(a as int, g as int, last, yes as int, no as int));
}

/// Appends [`cond_insns`] for the condition at `k` at `q` to `out`
/// (BT-cond): each group's test, six words a group.
#[verifier::spinoff_prover]
fn cond_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        tmpl_pre(*p, l, k as int),
        p.insts@[k as int] is Cond,
        !crate::vm::spec::cond_r_inst(p.insts@[k as int]),
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + cond_insns(*p, l.lay(), k as int, q as int),
{
    let ghost start = old(out)@;
    let ghost lay = l.lay();
    assert(inst_ok(*p, lay, k as int));
    reveal(inst_ok);
    if let Inst::Cond { cond, no } = p.insts[k] {
        let ghost gs = cond_groups(*p, cond);
        let m = cond_count_x(p, cond);
        let yes = q + 6 * m;
        assert(lay.heads[no as int] == l.heads@[no as int] as int);
        let nh = l.heads[no as usize];
        let mut i: usize = 0;
        while i < m
            invariant
                i <= m == gs.len(),
                1 <= m <= 8,
                cond_ok(*p, cond),
                p.captures <= super::btenc::MAX_CAPS,
                gs == cond_groups(*p, cond),
                yes == q + 6 * m,
                q < 0x0800_0010,
                nh < 0x0800_0000,
                out.low(),
                out@ + clist_insns(q + 6 * i, gs, i as int, yes as int, nh as int) == start + clist_insns(
                    q as int,
                    gs,
                    0,
                    yes as int,
                    nh as int,
                ),
            decreases m - i,
        {
            let g = match cond {
                Condition::GroupList(li) => p.lists[li as usize][i],
                Condition::Group(g) => g,
                _ => 0,
            };
            assert(g == gs[i as int]);
            assert(gs[i as int] <= p.captures);
            let ghost before = out@;
            let ghost a = q + 6 * i;
            cgrp_b(out, q + 6 * i, g, i + 1 == m, yes, nh);
            assert(clist_insns(a, gs, i as int, yes as int, nh as int) == cgrp_insns(
                a,
                g as int,
                i == gs.len() - 1,
                yes as int,
                nh as int,
            ) + clist_insns(a + 6, gs, i + 1, yes as int, nh as int));
            assert(out@ + clist_insns(q + 6 * (i + 1), gs, i + 1, yes as int, nh as int) =~= before
                + clist_insns(a, gs, i as int, yes as int, nh as int));
            i += 1;
        }
        assert(clist_insns(q + 6 * m, gs, m as int, yes as int, nh as int) =~= Seq::<Insn>::empty());
        assert(out@ =~= start + cond_insns(*p, lay, k as int, q as int));
    }
}

/// [`reflist_ok`] (BT-reflist).
fn reflist_ok_x(p: &Program<u8>, list: u32) -> (r: bool)
    ensures
        r == reflist_ok(*p, list),
{
    if list as usize >= p.lists.len() {
        return false;
    }
    let gs = &p.lists[list as usize];
    let ghost rg = ref_groups(*p, list);
    assert(rg == gs@);
    if gs.len() < 1 || gs.len() > 8 {
        return false;
    }
    let mut j = 0;
    while j < gs.len()
        invariant
            j <= gs@.len(),
            rg == gs@,
            rg == ref_groups(*p, list),
            forall|t: int| 0 <= t < j ==> #[trigger] gs@[t] <= p.captures,
        decreases gs@.len() - j,
    {
        if gs[j] > p.captures {
            assert(!(rg[j as int] <= p.captures));
            return false;
        }
        j += 1;
    }
    assert(forall|t: int| 0 <= t < rg.len() ==> #[trigger] rg[t] <= p.captures);
    true
}

/// [`inst_ok`] of the duplicate-name reference at `k` (BT-reflist).
fn reflist_inst_ok_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is BackrefList,
    ensures
        r == inst_ok(*p, l.lay(), k as int),
{
    reveal(inst_ok);
    let ghost lay = l.lay();
    let site = l.site[k];
    assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
    let none = site == u32::MAX;
    match p.insts[k] {
        // A caseless one through the fold table (BT-reflist-i).
        Inst::BackrefList { list, caseless } => none && reflist_ok_x(p, list) && (!caseless || fold_ok_x(p, l)),
        _ => false,
    }
}

/// A duplicate-name reference's template's words ([`reflist_len`],
/// BT-reflist), computed.
fn reflist_len_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: usize)
    requires
        k < p.insts@.len(),
        p.insts@[k as int] matches Inst::BackrefList { list, .. } && reflist_ok(*p, list),
    ensures
        r as int == if p.insts@[k as int]->BackrefList_caseless {
            super::btreflisti::reflisti_len(
                ref_groups(*p, p.insts@[k as int]->BackrefList_list).len() as int,
                unset_ok(*p),
                l.lay().bail,
            )
        } else {
            reflist_len(
                ref_groups(*p, p.insts@[k as int]->BackrefList_list).len() as int,
                super::btsim::ref_u(l.lay(), unset_ok(*p)),
                l.lay().bail,
            )
        },
        r <= 100,
{
    match p.insts[k] {
        Inst::BackrefList { list, caseless } => {
            let m = p.lists[list as usize].len();
            assert(ref_groups(*p, list).len() == m);
            // A caseless one's last template is BT-ref-i's (BT-reflist-i).
            6 * (m - 1) + ref_len_x(p, l, caseless)
        },
        _ => 0,
    }
}

/// Appends [`reflist_insns`] for the duplicate-name reference at `k` at
/// `q` to `out` (BT-reflist): each group's test but the last's, six words
/// a group ([`cgrp_b`]), then the last group's backreference ([`ref_b`]).
#[verifier::spinoff_prover]
fn reflist_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        tmpl_pre(*p, l, k as int),
        p.insts@[k as int] is BackrefList,
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + body_insns(*p, l.lay(), k as int, q as int),
{
    // BT-refu-wide: a `BackrefList` reads none of `inst_ok`'s
    // `BackrefWide` arm, nor its `PropWide` arm (BT-propw).
    hide(super::btrefw::refw_ok);
    hide(super::btpropw::pw_ok);
    // The last group's template is `ref_b`'s, named whole: nothing here
    // reads its words (#2097 grew it by the unset tests under BT-scs).
    hide(super::btsim::ref_insns);
    let ghost start = old(out)@;
    let ghost lay = l.lay();
    assert(inst_ok(*p, lay, k as int));
    reveal(inst_ok);
    if let Inst::BackrefList { list, caseless } = p.insts[k] {
        let gs = &p.lists[list as usize];
        let ghost g = ref_groups(*p, list);
        assert(g == gs@);
        let m = gs.len();
        let r0 = q + 6 * (m - 1);
        let yes = r0 + 2;
        let mut i: usize = 0;
        while i + 1 < m
            invariant
                1 <= m <= 8,
                m == g.len(),
                g == gs@,
                i < m,
                reflist_ok(*p, list),
                g == ref_groups(*p, list),
                p.captures <= super::btenc::MAX_CAPS,
                r0 == q + 6 * (m - 1),
                yes == r0 + 2,
                q < 0x0800_0010,
                out.low(),
                out@ + rsel_insns(q + 6 * i, g, i as int, yes as int) == start + rsel_insns(q as int, g, 0, yes as int),
            decreases m - i,
        {
            let ghost before = out@;
            let ghost a = q + 6 * i;
            assert(g[i as int] <= p.captures);
            cgrp_b(out, q + 6 * i, gs[i], false, yes, q + 6 * i + 6);
            assert(rsel_insns(a, g, i as int, yes as int) == cgrp_insns(a, g[i as int] as int, false, yes as int, a + 6)
                + rsel_insns(a + 6, g, i + 1, yes as int));
            assert(out@ + rsel_insns(q + 6 * (i + 1), g, i + 1, yes as int) =~= before + rsel_insns(
                a,
                g,
                i as int,
                yes as int,
            ));
            i += 1;
        }
        assert(rsel_insns(q + 6 * i, g, i as int, yes as int) =~= Seq::<Insn>::empty());
        assert(out@ =~= start + rsel_insns(q as int, g, 0, yes as int));
        assert(g[m - 1] <= p.captures);
        if caseless {
            // A caseless one: BT-ref-i's template for the last group
            // (BT-reflist-i).
            refi_b(out, r0, l, gs[m - 1], p.compile_options & crate::options::MATCH_UNSET_BACKREF != 0);
            proof {
                super::btreflisti::lemma_reflisti_len(q as int, lay, g, unset_ok(*p));
                assert(r0 as int == q + rsel_len(m as int));
            }
            assert(out@ =~= start + super::btreflisti::reflisti_insns(q as int, lay, g, unset_ok(*p)));
        } else {
            ref_b(out, r0, l, gs[m - 1], p.compile_options & crate::options::MATCH_UNSET_BACKREF != 0);
            assert(out@ =~= start + reflist_insns(q as int, lay, g, unset_ok(*p)));
        }
    }
}

/// Whether `p` has a counted group's test or an empty-iteration check
/// (BT-count): its layout is one with verbs, whose answers are stated
/// over `vm_run_cv`.
fn has_count_x(p: &Program<u8>) -> (r: bool)
    ensures
        r == !no_count(*p),
{
    let mut k = 0;
    while k < p.insts.len()
        invariant
            k <= p.insts@.len(),
            forall|j: int| 0 <= j < k ==> !count_inst(#[trigger] p.insts@[j]),
        decreases p.insts@.len() - k,
    {
        if matches!(p.insts[k], Inst::Repeat { .. } | Inst::NullCheck { .. }) {
            proof {
                assert(count_inst(p.insts@[k as int]));
            }
            return true;
        }
        k += 1;
    }
    false
}

/// Appends [`count_insns`] for the counted group's test or the
/// empty-iteration check at `k` at `q` to `out` (BT-count).
#[verifier::spinoff_prover]
fn count_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        tmpl_pre(*p, l, k as int),
        p.insts@[k as int] is Repeat || p.insts@[k as int] is NullCheck,
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + count_insns(*p, l.lay(), k as int, q as int),
{
    let ghost start = old(out)@;
    let ghost lay = l.lay();
    let vreg = V0 + l.nslots;
    assert(inst_ok(*p, lay, k as int));
    reveal(inst_ok);
    match p.insts[k] {
        Inst::Repeat { reg, greedy, exit, .. } => {
            let site = l.site[k];
            assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
            assert(site != u32::MAX);
            assert(lay.dw[k as int] == l.dw@[k as int] as int);
            assert(lay.heads[k + 1] == l.heads@[k + 1] as int);
            assert(lay.heads[exit as int] == l.heads@[exit as int] as int);
            let d = l.dw[k];
            let eh = l.heads[exit as usize];
            out.push(Op::LoadBlk { t: 11, k: vreg + reg });
            out.push(Op::LoadBlk { t: 15, k: d });
            out.push(Op::CmpReg { n: 11, m: 15 });
            out.push(bc_x(q + 3, Cond::Lo, l.heads[k + 1]));
            out.push(Op::LoadBlk { t: 15, k: d + 1 });
            out.push(Op::CmpReg { n: 11, m: 15 });
            out.push(bc_x(q + 6, Cond::Hs, eh));
            push_b(out, q + 7, site, l);
            if !greedy {
                let plen = 11 + 2 * (nv_x(l) as usize);
                out.push(b_to_x(q + 7 + plen, eh));
            }
            assert(out@ =~= start + count_insns(*p, lay, k as int, q as int));
        },
        Inst::NullCheck { reg, exit } => {
            assert(lay.heads[exit as int] == l.heads@[exit as int] as int);
            out.push(Op::LoadBlk { t: 11, k: vreg + reg });
            out.push(Op::CmpReg { n: 2, m: 11 });
            out.push(bc_x(q + 2, Cond::Eq, l.heads[exit as usize]));
            assert(out@ =~= start + count_insns(*p, lay, k as int, q as int));
        },
        _ => {},
    }
}

/// Appends [`incr_insns`] for the `RegIncr` at `k` at `q` to `out`
/// (BT-count).
#[verifier::spinoff_prover]
fn incr_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        tmpl_pre(*p, l, k as int),
        p.insts@[k as int] is RegIncr,
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + incr_insns(*p, l.lay(), k as int, q as int),
{
    let ghost start = old(out)@;
    let ghost lay = l.lay();
    let vreg = V0 + l.nslots;
    assert(inst_ok(*p, lay, k as int));
    reveal(inst_ok);
    if let Inst::RegIncr { reg } = p.insts[k] {
        assert(lay.dw[k as int] == l.dw@[k as int] as int);
        out.push(Op::LoadBlk { t: 11, k: vreg + reg });
        out.push(Op::LoadBlk { t: 15, k: l.dw[k] });
        out.push(Op::CmpReg { n: 11, m: 15 });
        out.push(bc_x(q + 3, Cond::Hs, 4));
        out.push(Op::AddImm { d: 11, n: 11, imm: 1 });
        let ghost mid = out@;
        store_b(out, q + 5, false, 0, 11, vreg + reg, l);
        assert(store_insns(q + 4, seq![Insn::AddImm { d: 11, n: 11, imm: 1 }], 11, (vreg + reg) as int, lay)
            =~= seq![Insn::AddImm { d: 11, n: 11, imm: 1 }] + store_insns(q + 5, seq![], 11, (vreg + reg) as int, lay));
        assert(out@ =~= start + incr_insns(*p, lay, k as int, q as int));
    }
}

/// Appends `btsim::sr_insns` for the script run's check at `k` at `q`
/// to `out` (BT-sr): the run's start from its register into x11, then the
/// unit loop with its charge.
fn sr_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        tmpl_pre(*p, l, k as int),
        p.insts@[k as int] is ScriptRun,
        !l.bail,
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + body_insns(*p, l.lay(), k as int, q as int),
{
    let ghost start = old(out)@;
    let ghost lay = l.lay();
    let vreg = V0 + l.nslots;
    assert(inst_ok(*p, lay, k as int));
    reveal(inst_ok);
    if let Inst::ScriptRun { reg } = p.insts[k] {
        out.push(Op::LoadBlk { t: 11, k: vreg + reg });
        out.push(Op::CmpReg { n: 2, m: 11 });
        out.push(bc_x(q + 2, Cond::Ls, q + 7));
        chg_b(out, q + 3, 1);
        out.push(Op::AddImm { d: 11, n: 11, imm: 1 });
        out.push(b_to_x(q + 6, q + 1));
        proof {
            reveal(super::btsim::sr_insns);
        }
        assert(out@ =~= start + super::btsim::sr_insns(q as int, lay, reg as int));
    }
}

/// Whether `p` has a verb the state model runs (`spec::verb_kind`).
fn has_verb_x(p: &Program<u8>) -> (r: bool)
    ensures
        r == !no_verb(*p),
{
    let mut k = 0;
    while k < p.insts.len()
        invariant
            k <= p.insts@.len(),
            forall|j: int| 0 <= j < k ==> #[trigger] verb_kind(*p, j) is None,
        decreases p.insts@.len() - k,
    {
        if super::btscope::verb_kind_x(p, k) != 0 {
            return true;
        }
        k += 1;
    }
    false
}

/// Whether `p` has a mark-setting verb (BT-mark part 3,
/// `spec::mark_name`).
pub(crate) fn has_mark_x(p: &Program<u8>) -> (r: bool)
    ensures
        r == !crate::vm::spec::no_mark(*p),
{
    let mut k = 0;
    while k < p.insts.len()
        invariant
            k <= p.insts@.len(),
            forall|j: int| 0 <= j < k ==> #[trigger] crate::vm::spec::mark_name(*p, j) is None,
        decreases p.insts@.len() - k,
    {
        if super::btscope::mark_name_x(p, k) {
            return true;
        }
        k += 1;
    }
    false
}

/// Whether a program with a mark-setting verb is one `btsim::mark_lay`
/// admits (BT-mark part 3): outside UTF mode with no bail class, or with
/// it a `btutf_mark::mark_u` program with no recursion (BT-verbs-mu); no
/// variable-length lookbehind and no `(*ACCEPT)`, and with room for the
/// mark's two words past `nslots + nregs + 1` variables. Recursion is
/// taken since BT-mark-rec (#2328): its call link's word is a block word
/// past the variables (`btsim::blink`, `btsim::d0`), not a variable, so
/// the room asked here is the same.
#[verifier::spinoff_prover]
fn mark_ok_x(p: &Program<u8>, bail: bool, nslots: u32, nregs: u32) -> (r: bool)
    requires
        nslots + nregs + 1 <= super::btenc::MAX_VARS,
    ensures
        r ==> {
            // BT-verbs-mu: with the bail class, a program of
            // `btutf_mark::mark_u` (recursion beside it since
            // BT-verbs-mur, #2463).
            &&& bail ==> super::btutf_mark::mark_u(*p) && crate::vm::spec::one_skip_name(*p)
            &&& !bail ==> !p.utf && nonutf(*p) == *p
            &&& crate::vm::spec_vlb::no_vlb(*p)
            &&& crate::vm::spec::no_accept(*p)
            &&& nslots + nregs + 3 <= super::btenc::MAX_VARS
        },
{
    if (bail && !super::btutf_mark::mark_u_x(p)) || (!bail && p.utf)
        || super::btvlb::any_vlb_x(p) || has_accept_x(p) || nslots + nregs + 3 > super::btenc::MAX_VARS {
        return false;
    }
    proof {
        assert forall|k: int| 0 <= k < p.insts@.len() implies !#[trigger] crate::vm::spec_vlb::look_v_at(*p, k) by {
            crate::vm::spec_vlb::lemma_vlb_hid(*p, k);
        }
        if !bail {
            assert(nonutf(*p) == *p);
        }
    }
    true
}

/// A layout with no non-atomic lookaround's flag and no script run's, of
/// a program [`mark_ok_x`] admits with the layout's bail class, is
/// `btsim::mark_lay`'s (BT-mark part 3, BT-verbs-mu).
proof fn lemma_mark_lay_of(p: Program<u8>, l: BtLay)
    requires
        l.bail ==> super::btutf_mark::mark_u(p) && crate::vm::spec::one_skip_name(p) && l.verbs,
        !l.bail ==> nonutf(p) == p,
        !l.napl,
        !l.scs,
        crate::vm::spec_vlb::no_vlb(p),
        crate::vm::spec::no_accept(p),
    ensures
        super::btsim::mark_lay(p, l),
{
    super::btutf_mark::lemma_mark_lay_u(p);
}

/// [`super::btsim::rk`], computed.
pub(crate) fn rk_x(l: &BtLayout) -> (r: usize)
    ensures
        r as int == super::btsim::rk(l.lay()),
        r <= 1,
{
    if l.rec {
        1
    } else {
        0
    }
}

/// Appends [`super::btsim::lk_ld`] to `out` (BT-link S2).
pub(crate) fn lk_ld_b(out: &mut Ops, l: &BtLayout)
    requires
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + super::btsim::lk_ld(l.lay()),
{
    let ghost start = old(out)@;
    if l.rec {
        out.push(Op::LoadBlk { t: 14, k: blink_x(l) });
    }
    assert(out@ =~= start + super::btsim::lk_ld(l.lay()));
}

/// Appends [`super::btsim::lk_rl`] to `out` (BT-link S2).
pub(crate) fn lk_rl_b(out: &mut Ops, l: &BtLayout)
    requires
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + super::btsim::lk_rl(l.lay()),
{
    let ghost start = old(out)@;
    if l.rec {
        out.push(Op::LoadFrame { t: 11, k: 2 });
        out.push(Op::StoreBlk { t: 11, k: blink_x(l) });
    }
    assert(out@ =~= start + super::btsim::lk_rl(l.lay()));
}

/// Appends [`group_insns`] for instruction `k` at `q` to `out` (BT-group).
pub(crate) fn group_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] inst_ok(*p, l.lay(), j),
        p.insts@[k as int] is AtomicStart || p.insts@[k as int] is AtomicEnd || ((p.insts@[k as int] is LookStart
            || p.insts@[k as int] is LookEnd) && !look1_part(*p, k as int)),
        p.insts@[k as int] is LookStart || !super::btnapl::own_n(*p, l.lay(), k as int),
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + group_insns(*p, l.lay(), k as int, q as int),
{
    let ghost lay = l.lay();
    let ghost start = old(out)@;
    assert(inst_ok(*p, lay, k as int));
    proof {
        reveal(inst_ok);
    }
    // BT-napl: a non-atomic lookaround's start is laid out as a group's.
    assert(group_ok(*p, lay, k as int) || super::btnapl::start_ok(*p, lay, k as int));
    let nh = l.heads[k + 1];
    assert(lay.heads[k + 1] == nh as int);
    // BT-link S2: a recursion layout's link load before a mark's push,
    // and its reload past an end's scan.
    match p.insts[k] {
        Inst::AtomicStart => {
            group_start_b(out, l, q, l.site[k], nh);
            assert(out@ =~= start + group_insns(*p, lay, k as int, q as int));
        },
        Inst::AtomicEnd => {
            group_aend_b(out, l, q, nh);
            assert(out@ =~= start + group_insns(*p, lay, k as int, q as int));
        },
        Inst::LookStart { look, .. } => {
            match look.kind {
                LookKind::Behind { .. } => group_behind_b(out, p, l, k, q),
                _ => {
                    group_start_b(out, l, q, l.site[k], nh);
                    assert(out@ =~= start + group_insns(*p, lay, k as int, q as int));
                },
            }
        },
        _ => group_end_b(out, p, l, k, q),
    }
}

/// [`group_b`]'s `AtomicEnd`: the scan, the link's reload (BT-link S2),
/// the site's check, the branch on.
fn group_aend_b(out: &mut Ops, l: &BtLayout, q: usize, nh: usize)
    requires
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        1 <= l.l0,
        q < 0x0800_0010,
        nh < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + scan_insns(q as int, l.lay(), l.m0 as int) + super::btsim::lk_rl(l.lay()) + seq![
            Insn::CmpImm { n: 9, imm: (l.lay().l0 - 1) as u32 },
            super::btsim::bc(q as int + 8 + 2 * super::btsim::rk(l.lay()), Cond::Hi, 4),
            super::btsim::b_to(q as int + 9 + 2 * super::btsim::rk(l.lay()), nh as int),
        ],
{
    let ghost start = old(out)@;
    let r = rk_x(l);
    scan_b(out, q, l, l.m0);
    lk_rl_b(out, l);
    out.push(Op::CmpWImm { n: 9, imm: l.l0 - 1 });
    out.push(bc_x(q + 8 + 2 * r, Cond::Hi, 4));
    out.push(b_to_x(q + 9 + 2 * r, nh));
    assert(out@ =~= start + scan_insns(q as int, l.lay(), l.m0 as int) + super::btsim::lk_rl(l.lay()) + seq![
        Insn::CmpImm { n: 9, imm: (l.lay().l0 - 1) as u32 },
        super::btsim::bc(q as int + 8 + 2 * r as int, Cond::Hi, 4),
        super::btsim::b_to(q as int + 9 + 2 * r as int, nh as int),
    ]);
}

/// [`group_b`] for a lookbehind's start. On a prover of its own: its
/// share read 68.2% in a full local run once BT-mark part 3 lifted the
/// mark layout's gates.
#[verifier::spinoff_prover]
fn group_behind_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        group_ok(*p, l.lay(), k as int) || super::btnapl::start_ok(*p, l.lay(), k as int),
        p.insts@[k as int] matches Inst::LookStart { look, .. } && look.kind is Behind,
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + group_insns(*p, l.lay(), k as int, q as int),
{
    // BT-link S2: the push's words are `group_tail_b`'s and
    // `group_wide_b`'s (headroom). `group_insns`'s words come from
    // `lemma_behind_insns` (#2300).
    hide(push_insns);
    hide(group_insns);
    let ghost lay = l.lay();
    let ghost start = old(out)@;
    let nh = l.heads[k + 1];
    assert(lay.heads[k + 1] == nh as int);
    match p.insts[k] {
        Inst::LookStart { look, end, cond_no } => {
            match look.kind {
                LookKind::Behind { max, .. } => {
                    let e1 = end as usize + 1;
                    assert(lay.heads[e1 as int] == l.heads@[e1 as int] as int);
                    let no = if look.negated {
                        l.heads[e1]
                    } else {
                        match cond_no {
                            // A positive assertion condition's "no" branch
                            // (BT-look-cond).
                            Some(t) => {
                                assert(lay.heads[t as int] == l.heads@[t as int] as int);
                                l.heads[t as usize]
                            },
                            None => l.back,
                        }
                    };
                    assert(no as int == super::btsim::gno(*p, lay, k as int));
                    out.push(Op::LoadBlk { t: 11, k: B_FLOOR });
                    out.push(Op::SubImm { d: 15, n: 2, imm: max });
                    out.push(Op::CmpReg { n: 11, m: 15 });
                    out.push(bc_x(q + 3, Cond::Hi, no));
                    out.push(Op::CmpReg { n: 15, m: 1 });
                    out.push(bc_x(q + 5, Cond::Hi, no));
                    let ghost g = out@;
                    assert(g =~= start + gbehind_insns(q as int, max, no as int));
                    if l.bail && max > 0 {
                        // BT-lbu-c: the wide guard (`btsim::gwide`).
                        group_wide_b(out, l, q, max, no, l.site[k], nh);
                    } else {
                        group_tail_b(out, l, q + 6, l.site[k], nh);
                    }
                    assert(lay.site[k as int] == l.site@[k as int] as int);
                    proof {
                        // The words of `group_insns`'s lookbehind arm on a
                        // prover of their own (rlimit headroom, #2300).
                        lemma_behind_insns(*p, lay, k as int, q as int, max, no as int, start, g, out@);
                    }
                    assert(out@ =~= start + group_insns(*p, lay, k as int, q as int));
                },
                _ => {},
            }
        },
        _ => {},
    }
}

/// [`group_behind_b`]'s words, `o`, past the check's words at `g` from
/// `start`, are [`group_insns`] of the lookbehind's start of length `max`
/// at `k`, whose body cannot start at `no`: the wide guard when there is
/// one (`btsim::gwide`), the push, the move and the branch on.
#[verifier::spinoff_prover]
proof fn lemma_behind_insns(
    p: Program<u8>,
    lay: super::btsim::BtLay,
    k: int,
    q: int,
    max: u32,
    no: int,
    start: Seq<Insn>,
    g: Seq<Insn>,
    o: Seq<Insn>,
)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] matches Inst::LookStart { look, .. } && look.kind matches LookKind::Behind { max: m, .. } && m
            == max,
        no == super::btsim::gno(p, lay, k),
        g == start + super::btsim::gbehind_insns(q, max, no),
        super::btsim::gwide(lay, max) ==> o == g + super::btlookn::wguard_insns(q + 6, max, lay.ncl, no)
            + super::btsim::lk_ld(lay) + push_insns(
            q + 6 + super::btlookn::wguard_len(max as int, lay.ncl) + super::btsim::rk(lay),
            lay.site[k],
            lay,
        ) + gmove_insns(
            q + 6 + super::btlookn::wguard_len(max as int, lay.ncl) + super::btsim::rk(lay) + push_len(lay),
        ) + seq![
            super::btsim::b_to(
                q + 6 + super::btlookn::wguard_len(max as int, lay.ncl) + super::btsim::rk(lay) + push_len(lay) + 5,
                lay.heads[k + 1],
            ),
        ],
        !super::btsim::gwide(lay, max) ==> o == g + super::btsim::lk_ld(lay) + push_insns(
            q + 6 + super::btsim::rk(lay),
            lay.site[k],
            lay,
        ) + gmove_insns(q + 6 + super::btsim::rk(lay) + push_len(lay)) + seq![
            super::btsim::b_to(q + 6 + super::btsim::rk(lay) + push_len(lay) + 5, lay.heads[k + 1]),
        ],
    ensures
        o == start + group_insns(p, lay, k, q),
{
    hide(push_insns);
    reveal(super::btsim::gwide_insns);
    assert(o =~= start + group_insns(p, lay, k, q));
}

/// [`group_behind_b`]'s push, move and branch on, from `o` (BT-lbu-c;
/// BT-link S2: after the link's load).
fn group_tail_b(out: &mut Ops, l: &BtLayout, o: usize, site: u32, nh: usize)
    requires
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        l.fb < 0x1000,
        o < 0x0800_0010 + 0x8000,
        nh < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + super::btsim::lk_ld(l.lay()) + push_insns(
            o as int + super::btsim::rk(l.lay()),
            site as int,
            l.lay(),
        ) + gmove_insns(o as int + super::btsim::rk(l.lay()) + push_len(l.lay())) + seq![
            super::btsim::b_to(o as int + super::btsim::rk(l.lay()) + push_len(l.lay()) + 5, nh as int),
        ],
{
    let ghost start = old(out)@;
    let r = rk_x(l);
    lk_ld_b(out, l);
    push_b(out, o + r, site, l);
    let p0 = o + r + 11 + 2 * (nv_x(l) as usize);
    out.push(Op::AddImm { d: 11, n: 15, imm: 0 });
    out.push(Op::StoreBlk { t: 11, k: B_END });
    out.push(Op::LoadBlk { t: 2, k: B_END });
    out.push(Op::CmpPosLen);
    out.push(bc_x(p0 + 4, Cond::Hi, 4));
    out.push(b_to_x(p0 + 5, nh));
    assert(out@ =~= start + super::btsim::lk_ld(l.lay()) + push_insns(o as int + r as int, site as int, l.lay())
        + gmove_insns(o as int + r as int + push_len(l.lay())) + seq![
        super::btsim::b_to(o as int + r as int + push_len(l.lay()) + 5, nh as int),
    ]);
}

/// [`group_b`]'s start of an atomic group or a lookahead: the link's
/// load (BT-link S2), the push, the branch to the body.
fn group_start_b(out: &mut Ops, l: &BtLayout, q: usize, site: u32, nh: usize)
    requires
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        l.fb < 0x1000,
        q < 0x0800_0010,
        nh < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + super::btsim::lk_ld(l.lay()) + push_insns(
            q as int + super::btsim::rk(l.lay()),
            site as int,
            l.lay(),
        ) + seq![super::btsim::b_to(q as int + super::btsim::rk(l.lay()) + push_len(l.lay()), nh as int)],
{
    let ghost start = old(out)@;
    let r = rk_x(l);
    lk_ld_b(out, l);
    push_b(out, q + r, site, l);
    out.push(b_to_x(q + r + 11 + 2 * (nv_x(l) as usize), nh));
    assert(out@ =~= start + super::btsim::lk_ld(l.lay()) + push_insns(q as int + r as int, site as int, l.lay())
        + seq![super::btsim::b_to(q as int + r as int + push_len(l.lay()), nh as int)]);
}

/// [`group_behind_b`]'s wide guard at `q + 6` (BT-lbu-c,
/// `btlookn::wguard_insns`), then its push, move and branch on.
fn group_wide_b(out: &mut Ops, l: &BtLayout, q: usize, max: u32, no: usize, site: u32, nh: usize)
    requires
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        l.fb < 0x1000,
        1 <= l.ncl <= 256,
        max <= super::btlookn::LOOKN_MAX,
        q < 0x0800_0010,
        no < 0x4000_0000,
        nh < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + super::btlookn::wguard_insns(q as int + 6, max, l.ncl as int, no as int)
            + super::btsim::lk_ld(l.lay()) + push_insns(
            q as int + 6 + super::btlookn::wguard_len(max as int, l.ncl as int) + super::btsim::rk(l.lay()),
            site as int,
            l.lay(),
        ) + gmove_insns(
            q as int + 6 + super::btlookn::wguard_len(max as int, l.ncl as int) + super::btsim::rk(l.lay()) + push_len(
                l.lay(),
            ),
        ) + seq![
            super::btsim::b_to(
                q as int + 6 + super::btlookn::wguard_len(max as int, l.ncl as int) + super::btsim::rk(l.lay())
                    + push_len(l.lay()) + 5,
                nh as int,
            ),
        ],
{
    let g = gset_x(l.ncl);
    let u = ut_len_c(&g, l.ncl, true);
    proof {
        super::btlookn::lemma_wguard(q as int + 6, max, l.ncl as int, no as int);
    }
    assert((max as int) * (u as int) <= 32 * 520) by (nonlinear_arith)
        requires
            max <= 32,
            u <= 520,
    ;
    super::btlookn::wguard_b(out, q + 6, max, l.ncl, no);
    group_tail_b(out, l, q + 6 + 2 + (max as usize) * u, site, nh);
}

/// [`group_b`] for a group lookaround's `LookEnd`.
fn group_end_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        group_ok(*p, l.lay(), k as int),
        p.insts@[k as int] is LookEnd,
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + group_insns(*p, l.lay(), k as int, q as int),
{
    let ghost lay = l.lay();
    let ghost start = old(out)@;
    scan_b(out, q, l, l.l0);
    // BT-link S2: the link's reload from the mark.
    lk_rl_b(out, l);
    let q2 = q + 2 * rk_x(l);
    gend_tail_b(out, p, l, k, q2);
    proof {
        let a = scan_insns(q as int, lay, l.l0 as int);
        let b = super::btsim::lk_rl(lay);
        let t = gend_tail(*p, lay, k as int, q2 as int);
        lemma_gend_split(*p, lay, k as int, q as int);
        vstd::seq_lib::lemma_concat_associative(start, a, b);
        vstd::seq_lib::lemma_concat_associative(start, a + b, t);
    }
}

/// [`group_end_b`]'s words past the link's reload, at `q` (the template's
/// start plus the reload's words): the site's check, then on as
/// [`group_insns`]' `LookEnd` arm goes. Its own function (BT-link S2
/// headroom): beside the reload's words of either length, the whole
/// template's equality took `group_end_b` to 74.3% of its rlimit.
spec fn gend_tail(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    let j = l.dw[k];
    let s = seq![Insn::CmpImm { n: 9, imm: l.site[j] as u32 }, super::btsim::bc(q + 8, Cond::Ne, super::btsim::bail_pc())];
    if p.insts@[j] matches Inst::LookStart { cond_no, .. } && cond_no is Some {
        s + super::btsim::cend_insns(q + 9, l, super::btsim::ctgt(p, l, j))
    } else if p.insts@[j] matches Inst::LookStart { look, .. } && look.negated {
        s + seq![super::btsim::b_to(q + 9, l.back)]
    } else {
        s + seq![
            Insn::FrLdr { t: 2, k: 1 },
            Insn::CmpX2X1,
            super::btsim::bc(q + 11, Cond::Hi, super::btsim::bail_pc()),
            super::btsim::b_to(q + 12, l.heads[k + 1]),
        ]
    }
}

/// [`group_insns`]' `LookEnd` arm is the scan, the link's reload and
/// [`gend_tail`] past them.
proof fn lemma_gend_split(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is LookEnd,
    ensures
        group_insns(p, l, k, q) == scan_insns(q, l, l.l0 as int) + super::btsim::lk_rl(l) + gend_tail(
            p,
            l,
            k,
            q + 2 * super::btsim::rk(l),
        ),
{
    let j = l.dw[k];
    let q2 = q + 2 * super::btsim::rk(l);
    let a = scan_insns(q, l, l.l0 as int) + super::btsim::lk_rl(l);
    let s = seq![Insn::CmpImm { n: 9, imm: l.site[j] as u32 }, super::btsim::bc(q2 + 8, Cond::Ne, super::btsim::bail_pc())];
    let x = if p.insts@[j] matches Inst::LookStart { cond_no, .. } && cond_no is Some {
        super::btsim::cend_insns(q2 + 9, l, super::btsim::ctgt(p, l, j))
    } else if p.insts@[j] matches Inst::LookStart { look, .. } && look.negated {
        seq![super::btsim::b_to(q2 + 9, l.back)]
    } else {
        seq![
            Insn::FrLdr { t: 2, k: 1 },
            Insn::CmpX2X1,
            super::btsim::bc(q2 + 11, Cond::Hi, super::btsim::bail_pc()),
            super::btsim::b_to(q2 + 12, l.heads[k + 1]),
        ]
    };
    assert(gend_tail(p, l, k, q2) == s + x);
    assert(group_insns(p, l, k, q) == (a + s) + x);
    vstd::seq_lib::lemma_concat_associative(a, s, x);
}

/// [`group_end_b`]'s [`gend_tail`] at `q` to `out`.
fn gend_tail_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        group_ok(*p, l.lay(), k as int),
        p.insts@[k as int] is LookEnd,
        q < 0x0800_0012,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + gend_tail(*p, l.lay(), k as int, q as int),
{
    let ghost lay = l.lay();
    let ghost start = old(out)@;
    let nh = l.heads[k + 1];
    assert(lay.heads[k + 1] == nh as int);
    {
        {
            let j = l.dw[k] as usize;
            assert(lay.dw[k as int] == j as int);
            let sj = l.site[j];
            assert(lay.site[j as int] == sj as int);
            out.push(Op::CmpWImm { n: 9, imm: sj });
            out.push(bc_x(q + 8, Cond::Ne, 4));
            let (neg, cnd) = match p.insts[j] {
                Inst::LookStart { look, cond_no, .. } => (look.negated, cond_no),
                _ => (false, None),
            };
            if let Some(t) = cnd {
                // An assertion condition (BT-look-cond, `cend_insns`).
                let to = if neg {
                    assert(lay.heads[t as int] == l.heads@[t as int] as int);
                    l.heads[t as usize]
                } else {
                    nh
                };
                out.push(Op::LoadFrame { t: 11, k: 4 + l.nslots + l.nregs });
                out.push(Op::StoreBlk { t: 11, k: vstart_x(l) });
                out.push(Op::LoadFrame { t: 2, k: 1 });
                out.push(Op::CmpPosLen);
                out.push(bc_x(q + 13, Cond::Hi, 4));
                out.push(b_to_x(q + 14, to));
            } else if neg {
                out.push(b_to_x(q + 9, l.back));
            } else {
                out.push(Op::LoadFrame { t: 2, k: 1 });
                out.push(Op::CmpPosLen);
                out.push(bc_x(q + 11, Cond::Hi, 4));
                out.push(b_to_x(q + 12, nh));
            }
            assert(out@ =~= start + gend_tail(*p, lay, k as int, q as int));
        }
    }
}

/// [`tmpl_b`]'s recursion condition arm (BT-cond-R), out of line: every
/// call has a site (its `rec_ok`), and the condition is `condr_ok`, both
/// from `inst_ok`, which this function alone unfolds. Beside BT-prop's
/// arms the unfolding inside `tmpl_b` took it to 54.3% of its rlimit.
#[verifier::spinoff_prover]
fn condr_arm_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        crate::vm::spec::cond_r_inst(p.insts@[k as int]),
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] inst_ok(*p, l.lay(), j),
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + super::btsim::condr_insns(*p, l.lay(), k as int, q as int),
{
    let ghost lay = l.lay();
    assert forall|j: int| 0 <= j < p.insts@.len() && p.insts@[j] is Recurse implies lay.site[j] >= 0 by {
        assert(inst_ok(*p, lay, j));
        reveal(inst_ok);
    }
    proof {
        assert(inst_ok(*p, lay, k as int));
        reveal(inst_ok);
    }
    super::btcondr::condr_b(out, p, l, k, q);
}

/// Appends a `RepeatOne`'s [`rep_insns`] at `q` to `out` (not a `\R`
/// repeat's). On a prover of its own, apart from [`tmpl_b`] (BT-mark part
/// 2 headroom: its `inst_ok` facts beside the dispatch).
#[verifier::spinoff_prover]
fn rep_one_b(out: &mut Ops, q: usize, p: &Program<u8>, l: &BtLayout, k: usize, mode: RepeatMode)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] matches Inst::RepeatOne { mode: m, .. } && m == mode,
        p.captures <= super::btenc::MAX_CAPS,
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] inst_ok(*p, l.lay(), j),
        q < 0x1000_0000,
        !(k + 1 < p.insts@.len() && p.insts@[k + 1] is AnyNewline),
        !(k + 1 < p.insts@.len() && p.insts@[k + 1] is NlWide),
        !(k + 1 < p.insts@.len() && p.insts@[k + 1] is ExtGrapheme),
        !(k + 1 < p.insts@.len() && super::btreplit::rlit_at(*p, k as int)),
        !(k + 1 < p.insts@.len() && super::btpropwr::pwrep_at(*p, k as int)),
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + rep_insns(q as int, l.lay(), k as int, mode, peeks(p.insts@[k + 1], l.lay().bail)),
        k + 1 < p.insts@.len() && !(p.insts@[k + 1] is AnyNewline) && !super::btreplit::rlit_at(*p, k as int)
            && !super::btpropwr::pwrep_at(*p, k as int),
{
    let ghost lay = l.lay();
    proof {
        reveal(inst_ok);
    }
    assert(inst_ok(*p, lay, k as int));
    assert(k + 1 < p.insts@.len());
    assert(inst_ok(*p, lay, k + 1));
    assert(lay.ins[k + 1] == sets_view(l.ins@[k + 1]));
    assert(l.ins@[k + 1]@.len() == 1);
    if matches!(mode, RepeatMode::Lazy) {
        rep_lazy_b(out, q, p, l, k);
    } else {
        rep_go_b(out, q, p, l, k, mode);
    }
}

/// Appends [`tmpl`] for instruction `k` to `out` (at its head). On a
/// prover of its own: on #1701's tree, beside BT-ref-iU's longer loop, the
/// module's shared query put it at 83.0% of its rlimit.
#[verifier::spinoff_prover]
pub(crate) fn tmpl_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.captures <= super::btenc::MAX_CAPS,
        forall|q: int| 0 <= q < p.insts@.len() ==> #[trigger] inst_ok(*p, l.lay(), q),
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + tmpl(*p, l.lay(), k as int),
{
    // BT-napl: its guard is `btnapl::grp_b`'s to read. The lookarounds'
    // facts and the property checks are no longer hidden: each `hide`
    // adds a case to every fuel query of the function, which cost more
    // than their definitions once `lemma_tmpl_words` and
    // `lemma_tmpl_body` took the template's words (rlimit headroom,
    // #2308).
    hide(super::btnapl::own_n);
    let ghost lay = l.lay();
    let ghost start = old(out)@;
    let h = l.heads[k];
    assert(lay.heads[k as int] == h as int);
    let c = l.chg[k];
    assert(lay.chg[k as int] == c as int);
    chg_b(out, h, c);
    let ghost mid = out@;
    let q = if c > 0 {
        h + 2
    } else {
        h
    };
    assert(inst_ok(*p, lay, k as int));
    proof {
        lemma_tmpl_body(*p, lay, k as int, q as int);
    }
    match p.insts[k] {
        Inst::Split { .. } | Inst::Jump(_) | Inst::Fail | Inst::Callout(_) => ctl_b(out, p, l, k, q),
        Inst::Match => match_b(out, q, l),
        Inst::SetStart | Inst::Save(_) | Inst::Capture { .. } | Inst::RegSavePos { .. } | Inst::RegSet { .. } => {
            state_b(out, p, l, k, q)
        },
        Inst::Backref { .. } | Inst::Assert(_) | Inst::WordBoundary { .. } => look_b(out, p, l, k),
        // A duplicate-name reference (BT-reflist).
        Inst::BackrefList { .. } => reflist_b(out, p, l, k, q),
        // A lone `\R` (BT-R).
        Inst::AnyNewline => super::btnl::nl_body_b(out, p, l, k, q),
        // The native view's `LiteralAlt` (BT-wide).
        Inst::LiteralAlt { .. } => super::btwide::lalt_body_b(out, p, l, k, q),
        Inst::BackrefWide { .. } => super::btrefw::refw_body_b(out, p, l, k, q),
        // The native view's `AnyWide` (BT-wany).
        Inst::AnyWide { .. } => super::btwany::wany_body_b(out, p, l, k, q),
        // The native view's `NlWide` (BT-R-utf).
        Inst::NlWide => super::btnlu::nlw_body_b(out, p, l, k, q),
        Inst::PropWide { .. } => super::btpropw::pw_body_b(out, p, l, k, q),
        // A lone `\X` (BT-X).
        Inst::ExtGrapheme => super::btxg::xg_body_b(out, p, l, k, q),
        Inst::AnyNotNewline if super::btcrlf::crlf_item_x(p, k) => super::btcrlf::crlf_body_b(out, p, l, k, q),
        // A lookaround's or a group's part, BT-napl's templates among them,
        // on a prover of its own.
        Inst::LookStart { .. } | Inst::LookEnd => super::btnapl::grp_b(out, p, l, k, q),
        Inst::Verb { .. } => verb_any_b(out, p, l, k, q),
        Inst::Cond { cond, .. } => if matches!(
            cond,
            Condition::Recursion | Condition::RecursionGroup(_) | Condition::RecursionList(_)
        ) {
            // A recursion condition (BT-cond-R).
            assert(crate::vm::spec::cond_r_inst(p.insts@[k as int]));
            condr_arm_b(out, p, l, k, q);
        } else {
            cond_b(out, p, l, k, q)
        },
        Inst::Repeat { .. } | Inst::NullCheck { .. } => count_b(out, p, l, k, q),
        Inst::RegIncr { .. } => incr_b(out, p, l, k, q),
        // A call and a called group's end (BT-recurse).
        Inst::Recurse { .. } => super::btrecurse::rec_call_b(out, p, l, k, q),
        Inst::GroupEnd { .. } => super::btrecurse::rec_end_b(out, p, l, k, q),
        // A script run's check (BT-sr).
        Inst::ScriptRun { .. } => if l.bail { super::btsru::sru_b(out, p, l, k, q) } else { sr_b(out, p, l, k, q) },
        // A `\R` repeat (BT-R-rep).
        Inst::RepeatOne { .. } if super::btnlrep::nlrep_at_x(p, k) => super::btnlrep::nlrep_body_b(out, p, l, k, q),
        // A repeat of the view's UTF `\R` (BT-R-rep-utf).
        Inst::RepeatOne { .. } if super::btnlu2::nlrepw_at_x(p, k) => super::btnlu2::nlrepw_body_b(out, p, l, k, q),
        // A `\X` repeat (BT-X-rep).
        Inst::RepeatOne { .. } if super::btxgrep::xgrep_at_x(p, k) => super::btxgrep::xgrep_body_b(out, p, l, k, q),
        // A repeated literal (BT-rep-lit).
        Inst::RepeatOne { .. } if super::btreplit::rlit_at_x(p, k) => super::btreplit::rlit_body_b(out, p, l, k, q),
        // A possessive UTF property repeat (BT-propw).
        Inst::RepeatOne { .. } if super::btpropwr::pwrep_at_x(p, k) => super::btpropwr::pwrep_body_tb(out, p, l, k, q),
        Inst::AtomicStart | Inst::AtomicEnd => super::btnapl::grp_b(out, p, l, k, q),
        Inst::RepeatOne { mode, .. } => rep_one_b(out, q, p, l, k, mode),
        _ => {
            proof {
                reveal(inst_ok);
            }
            assert(lay.ins[k as int] == sets_view(l.ins@[k as int]));
            let b0 = out.len();
            // A narrow item's tests without the bail compare (BT-narrow).
            let bb = super::btnarrow::ibail_x(p, l.bail, k);
            units_b(out, q, &l.ins[k], l.ncl, bb, l.back);
            let ghost u = units_insns(q as int, lay.ins[k as int], 0, l.ncl as int, bb, l.back as int);
            if l.bail && matches!(p.insts[k], Inst::Any | Inst::AnyNotNewline) {
                // `.`'s peek (#835).
                let qk = q + (out.len() - b0);
                assert(qk as int == q + u.len());
                proof {
                    lemma_pk_len(p.insts@[k as int], qk as int, l.ncl as int, l.bail);
                }
                pk_tail_b(out, qk, l.ncl, l.bail, true);
                assert(pk_insns(p.insts@[k as int], qk as int, l.ncl as int, l.bail) == peek_insns(
                    qk as int,
                    l.ncl as int,
                    l.bail,
                ));
            } else {
                assert(pk_insns(p.insts@[k as int], q + u.len(), l.ncl as int, l.bail) =~= Seq::<Insn>::empty());
                assert(out@ =~= mid + u + pk_insns(p.insts@[k as int], q + u.len(), l.ncl as int, l.bail));
            }
            assert(out@ =~= mid + (u + pk_insns(p.insts@[k as int], q + u.len(), l.ncl as int, l.bail)));
        },
    }
    assert(out@ == mid + body_insns(*p, lay, k as int, q as int));
    proof {
        // `tmpl`'s words on a prover of their own (rlimit headroom,
        // #2308).
        lemma_tmpl_words(*p, lay, k as int, q as int, start, mid, out@);
    }
}

/// [`tmpl_b`]'s words: the head's charge, `mid` past it from `start`,
/// then the body at `q`, are [`tmpl`].
#[verifier::spinoff_prover]
proof fn lemma_tmpl_words(
    p: Program<u8>,
    lay: super::btsim::BtLay,
    k: int,
    q: int,
    start: Seq<Insn>,
    mid: Seq<Insn>,
    o: Seq<Insn>,
)
    requires
        mid == start + chg_insns(lay.heads[k], lay.chg[k]),
        q == lay.heads[k] + chg_len(lay.chg[k]),
        o == mid + body_insns(p, lay, k, q),
    ensures
        o == start + tmpl(p, lay, k),
{
    reveal(tmpl);
    assert(o =~= start + tmpl(p, lay, k));
}

/// An instruction whose template's body is [`body_insns`]' last case, a
/// local item's unit tests and peek (`crlf` the program's CRLF newline).
pub(crate) open spec fn tmpl_item(i: Inst, crlf: bool) -> bool {
    match i {
        Inst::Split { .. }
        | Inst::Jump(_)
        | Inst::Fail
        | Inst::Callout(_)
        | Inst::Match
        | Inst::SetStart
        | Inst::Save(_)
        | Inst::Capture { .. }
        | Inst::RegSavePos { .. }
        | Inst::RegSet { .. }
        | Inst::RepeatOne { .. }
        | Inst::Backref { .. }
        | Inst::BackrefList { .. }
        | Inst::Assert(_)
        | Inst::WordBoundary { .. }
        | Inst::LookStart { .. }
        | Inst::LookEnd
        | Inst::AtomicStart
        | Inst::AtomicEnd
        | Inst::Verb { .. }
        | Inst::Cond { .. }
        | Inst::Repeat { .. }
        | Inst::NullCheck { .. }
        | Inst::RegIncr { .. }
        | Inst::Recurse { .. }
        | Inst::GroupEnd { .. }
        | Inst::AnyNewline
        | Inst::ScriptRun { .. }
        | Inst::LiteralAlt { .. }
        | Inst::BackrefWide { .. }
        | Inst::AnyWide { .. }
        | Inst::NlWide
        | Inst::PropWide { .. }
        | Inst::ExtGrapheme => false,
        Inst::AnyNotNewline => !crlf,
        _ => true,
    }
}

/// [`body_insns`] of instruction `k` at `q` for the builders of
/// [`tmpl_b`] that give their own words rather than it.
#[verifier::spinoff_prover]
proof fn lemma_tmpl_body(p: Program<u8>, l: super::btsim::BtLay, k: int, q: int)
    ensures
        p.insts@[k] is Split || p.insts@[k] is Jump || p.insts@[k] is Fail || p.insts@[k] is Callout ==> body_insns(
            p,
            l,
            k,
            q,
        ) == ctl_insns(p, l, k, q),
        p.insts@[k] is Match ==> body_insns(p, l, k, q) == match_insns(q, l),
        p.insts@[k] is SetStart || p.insts@[k] is Save || p.insts@[k] is Capture || p.insts@[k] is RegSavePos
            || p.insts@[k] is RegSet ==> body_insns(p, l, k, q) == state_insns(p, l, k, q),
        p.insts@[k] is Cond && crate::vm::spec::cond_r_inst(p.insts@[k]) ==> body_insns(p, l, k, q)
            == super::btsim::condr_insns(p, l, k, q),
        p.insts@[k] is Cond && !crate::vm::spec::cond_r_inst(p.insts@[k]) ==> body_insns(p, l, k, q) == cond_insns(
            p,
            l,
            k,
            q,
        ),
        p.insts@[k] is Repeat || p.insts@[k] is NullCheck ==> body_insns(p, l, k, q) == count_insns(p, l, k, q),
        p.insts@[k] is RegIncr ==> body_insns(p, l, k, q) == incr_insns(p, l, k, q),
        p.insts@[k] is Recurse ==> body_insns(p, l, k, q) == super::btrecurse::call_insns(p, l, k, q),
        p.insts@[k] is GroupEnd ==> body_insns(p, l, k, q) == super::btrecurse::end_insns(p, l, k, q),
        p.insts@[k] is RepeatOne && !(p.insts@[k + 1] is AnyNewline) && !(p.insts@[k + 1] is NlWide)
            && !(p.insts@[k + 1] is ExtGrapheme) && !super::btreplit::rlit_at(p, k) && !super::btpropwr::pwrep_at(p, k)
            ==> body_insns(p, l, k, q) == rep_insns(q, l, k, p.insts@[k]->RepeatOne_mode, peeks(p.insts@[k + 1], l.bail)),
        tmpl_item(p.insts@[k], super::btcrlf::crlf_at(p)) ==> body_insns(p, l, k, q) == ({
            let u = units_insns(q, l.ins[k], 0, l.ncl, super::btnarrow::ibail(p, l, k), l.back);
            u + pk_insns(p.insts@[k], q + u.len(), l.ncl, l.bail)
        }),
{
}

/// Appends [`resume_insns`] for the site at instruction `k` to `out`.
#[verifier::spinoff_prover]
pub(crate) fn resume_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        forall|q: int| 0 <= q < p.insts@.len() ==> #[trigger] inst_ok(*p, l.lay(), q),
        l.site@[k as int] < l.res@.len(),
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + resume_insns(*p, l.lay(), k as int),
{
    let ghost start = old(out)@;
    let ghost lay = l.lay();
    let site = l.site[k];
    assert(lay.site[k as int] == site as int);
    let q = l.res[site as usize];
    assert(lay.res[site as int] == q as int);
    match p.insts[k] {
        Inst::Split { second, .. } => {
            assert(inst_ok(*p, lay, k as int));
            reveal(inst_ok);
            reveal(resume_insns);
            out.push(b_to_x(q, l.heads[second as usize]));
            assert(out@ =~= start + resume_insns(*p, lay, k as int));
        },
        // A counted group's test's choice point (BT-count): its other way.
        Inst::Repeat { greedy, exit, .. } => {
            assert(inst_ok(*p, lay, k as int));
            reveal(inst_ok);
            reveal(resume_insns);
            let t = if greedy {
                exit as usize
            } else {
                k + 1
            };
            assert(t as int == count_res(p.insts@[k as int], k as int));
            assert(lay.heads[t as int] == l.heads@[t as int] as int);
            out.push(b_to_x(q, l.heads[t]));
            assert(out@ =~= start + resume_insns(*p, lay, k as int));
        },
        // A `\R` repeat (BT-R-rep).
        Inst::RepeatOne { .. } if super::btnlrep::nlrep_at_x(p, k) => super::btnlrep::nlrep_res_b(out, p, l, k, site, q),
        // A repeat of the view's UTF `\R` (BT-R-rep-utf).
        Inst::RepeatOne { .. } if super::btnlu2::nlrepw_at_x(p, k) => super::btnlu2::nlrepw_res_b(out, p, l, k, site, q),
        // A `\X` repeat (BT-X-rep).
        Inst::RepeatOne { .. } if super::btxgrep::xgrep_at_x(p, k) => super::btxgrep::xgrep_res_b(out, p, l, k, site, q),
        // A repeated literal (BT-rep-lit).
        Inst::RepeatOne { .. } if super::btreplit::rlit_at_x(p, k) => super::btreplit::rlit_res_b(out, p, l, k, site, q),
        Inst::RepeatOne { mode, .. } => if matches!(mode, RepeatMode::Lazy) {
            resume_lazy_b(out, p, l, k, site, q)
        } else {
            resume_greedy_b(out, p, l, k, site, q)
        },
        // A verb's frame (BT-verbs, `verb_res_insns`).
        Inst::Verb { .. } => {
            assert(inst_ok(*p, lay, k as int));
            reveal(inst_ok);
            reveal(resume_insns);
            if super::btskipn::skip_named_x(p, k) {
                // BT-skipname.
                super::btskipn::skipn_res_b(out, p, l, k, q);
            } else {
                verb_res_b(out, p, l, k, q);
            }
            assert(out@ =~= start + resume_insns(*p, lay, k as int));
        },
        // A group's mark (BT-group, `mark_res_insns`).
        Inst::AtomicStart | Inst::LookStart { .. } => {
            assert(inst_ok(*p, lay, k as int));
            reveal(inst_ok);
            reveal(resume_insns);
            let (neg, cnd) = match p.insts[k] {
                Inst::LookStart { look, cond_no, .. } => (look.negated, cond_no.is_some()),
                _ => (false, false),
            };
            if neg {
                if let Inst::LookStart { end, .. } = p.insts[k] {
                    if !look1_x(p, k) {
                        proof {
                            if super::btnapl::napl_at(*p, lay, k as int) {
                                assert(super::btnapl::start_ok(*p, lay, k as int));
                            } else {
                                assert(group_ok(*p, lay, k as int));
                            }
                        }
                    }
                    let e1 = end as usize + 1;
                    if e1 < l.heads.len() {
                        assert(lay.heads[e1 as int] == l.heads@[e1 as int] as int);
                        out.push(b_to_x(q, l.heads[e1]));
                    }
                }
            } else if cnd {
                // A positive assertion condition's "no" branch
                // (BT-look-cond).
                if let Inst::LookStart { cond_no: Some(t), .. } = p.insts[k] {
                    if (t as usize) < l.heads.len() {
                        assert(lay.heads[t as int] == l.heads@[t as int] as int);
                        out.push(b_to_x(q, l.heads[t as usize]));
                    }
                }
            } else {
                chg_b(out, q, 1);
                out.push(b_to_x(q + 2, l.back));
            }
            assert(out@ =~= start + resume_insns(*p, lay, k as int));
        },
        // A call's or a return's mark (BT-recurse): dropped, a charged
        // step, as `spec::vm_back_cv`'s `Rec` arm.
        Inst::Recurse { .. } | Inst::GroupEnd { .. } => {
            reveal(resume_insns);
            chg_b(out, q, 1);
            // BT-link: the frame's word 2 back into the call link.
            let lk = blink_x(l);
            out.push(Op::AddImm { d: 11, n: 14, imm: 0 });
            out.push(Op::StoreBlk { t: 11, k: lk });
            out.push(b_to_x(q + 4, l.back));
            assert(out@ =~= start + resume_insns(*p, lay, k as int));
        },
        // A closed marker's frame (BT-napl), the restore site's (BT-scs).
        Inst::LookEnd | Inst::Match => {
            reveal(resume_insns);
            super::btnapl::lres_b(out, p, l, k, q);
            assert(out@ =~= start + resume_insns(*p, lay, k as int));
        },
        _ => {
            reveal(resume_insns);
            assert(resume_insns(*p, lay, k as int) == Seq::<Insn>::empty());
            assert(out@ =~= start + resume_insns(*p, lay, k as int));
        },
    }
}

/// [`resume_insns`] of a lazy `RepeatOne`.
proof fn lemma_resume_lazy(p: Program<u8>, l: BtLay, k: int)
    requires
        p.insts@[k] matches Inst::RepeatOne { mode, .. } && mode == RepeatMode::Lazy,
        !(p.insts@[k + 1] is AnyNewline),
        !(p.insts@[k + 1] is NlWide),
        !(p.insts@[k + 1] is ExtGrapheme),
    ensures
        resume_insns(p, l, k) == ({
            let q = l.res[l.site[k]];
            let max = p.insts@[k]->RepeatOne_max;
            chg_insns(q, 1) + {
                let q = q + 2;
                let ins = l.ins[k + 1][0];
                let u = ut_len(ins, l.ncl, l.bail);
                let pk = peeks(p.insts@[k + 1], l.bail);
                let ln = u + pkw(l.ncl, l.bail, pk);
                let bounded = max != u32::MAX;
                let p0 = q + 1 + ln + if bounded {
                    2int
                } else {
                    0int
                };
                let cont = p0 + push_len(l);
                seq![cbx(q, 14, false, super::btsim::bail_pc())] + ut_insns(q + 1, ins, l.ncl, l.bail, l.back) + pk_tail(q + 1 + u, l.ncl, l.bail, pk) + (if bounded {
                    seq![Insn::SubImm { d: 14, n: 14, imm: 1 }, cbx(q + 2 + ln, 14, false, cont)]
                } else {
                    seq![]
                }) + push_insns(p0, l.site[k], l) + seq![b_to(cont, l.heads[k + 2])]
            }
        }),
{
    reveal(resume_insns);
}

/// [`resume_b`] for the lazy `RepeatOne` at `k`, of site `site`, whose
/// resume template starts at `q`.
#[verifier::spinoff_prover]
fn resume_lazy_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, site: u32, q: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        forall|q: int| 0 <= q < p.insts@.len() ==> #[trigger] inst_ok(*p, l.lay(), q),
        l.site@[k as int] < l.res@.len(),
        site == l.site@[k as int],
        q == l.res@[site as int],
        p.insts@[k as int] matches Inst::RepeatOne { mode, .. } && mode == RepeatMode::Lazy,
        !(k + 1 < p.insts@.len() && p.insts@[k + 1] is AnyNewline),
        !(k + 1 < p.insts@.len() && p.insts@[k + 1] is NlWide),
        !(k + 1 < p.insts@.len() && p.insts@[k + 1] is ExtGrapheme),
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + resume_insns(*p, l.lay(), k as int),
{
    let ghost start = old(out)@;
    let ghost lay = l.lay();
    let max = match p.insts[k] {
        Inst::RepeatOne { max, .. } => max,
        _ => return,
    };
    assert(lay.site[k as int] == site as int);
    assert(lay.res[site as int] == q as int);
    assert(inst_ok(*p, lay, k as int));
    reveal(inst_ok);
    assert(inst_ok(*p, lay, k + 1));
    assert(lay.ins[k + 1] == sets_view(l.ins@[k + 1]));
    assert(l.ins@[k + 1]@.len() == 1);
    let ins = &l.ins[k + 1][0];
    assert(lay.ins[k + 1][0] == ins@);
    let u0 = ut_len_x(ins, l.ncl, l.bail);
    let pk = peeks_x(p, l.bail, k + 1);
    let zz = pkw_x(l.ncl, l.bail, pk);
    let ln = u0 + zz;
    let plen = 11 + 2 * (nv_x(l) as usize);
    let ghost q0: int = q as int;
    chg_b(out, q, 1);
    let ghost o1 = out@;
    let q = q + 2;
    let bounded = max != u32::MAX;
    let p0 = q + 1 + ln + if bounded {
        2
    } else {
        0
    };
    let cont = p0 + plen;
    out.push(cbx_x(q, 14, false, 4));
    let ghost o2 = out@;
    assert(o2 =~= o1 + seq![cbx(q as int, 14, false, super::btsim::bail_pc())]);
    ut_b(out, q + 1, ins, l.ncl, l.bail, l.back);
    let ghost o3 = out@;
    pk_tail_b(out, q + 1 + u0, l.ncl, l.bail, pk);
    let ghost o4 = out@;
    if bounded {
        out.push(Op::SubImm { d: 14, n: 14, imm: 1 });
        out.push(cbx_x(q + 2 + ln, 14, false, cont));
    }
    let ghost o5 = out@;
    let ghost bd: Seq<Insn> = if bounded {
        seq![Insn::SubImm { d: 14, n: 14, imm: 1 }, cbx(q as int + 2 + ln, 14, false, cont as int)]
    } else {
        seq![]
    };
    assert(o5 =~= o4 + bd);
    push_b(out, p0, site, l);
    let ghost o6 = out@;
    out.push(b_to_x(cont, l.heads[k + 2]));
    assert(out@ =~= o6 + seq![b_to(cont as int, lay.heads[k + 2])]);
    proof {
        lemma_res_lz_out(*p, lay, k as int, start, o1, o2, o3, o4, o5, o6, out@, q0, bd);
    }
}

/// [`resume_lazy_b`]'s words, in the parts it appends, are [`resume_insns`].
#[verifier::spinoff_prover]
proof fn lemma_res_lz_out(
    p: Program<u8>,
    l: BtLay,
    k: int,
    s0: Seq<Insn>,
    o1: Seq<Insn>,
    o2: Seq<Insn>,
    o3: Seq<Insn>,
    o4: Seq<Insn>,
    o5: Seq<Insn>,
    o6: Seq<Insn>,
    o7: Seq<Insn>,
    q0: int,
    bd: Seq<Insn>,
)
    requires
        p.insts@[k] matches Inst::RepeatOne { mode, .. } && mode == RepeatMode::Lazy,
        !(p.insts@[k + 1] is AnyNewline),
        !(p.insts@[k + 1] is NlWide),
        !(p.insts@[k + 1] is ExtGrapheme),
        q0 == l.res[l.site[k]],
        ({
            let q = q0 + 2;
            let max = p.insts@[k]->RepeatOne_max;
            let ins = l.ins[k + 1][0];
            let u = ut_len(ins, l.ncl, l.bail);
            let pk = peeks(p.insts@[k + 1], l.bail);
            let ln = u + pkw(l.ncl, l.bail, pk);
            let bounded = max != u32::MAX;
            let p0 = q + 1 + ln + if bounded {
                2int
            } else {
                0int
            };
            let cont = p0 + push_len(l);
            &&& o1 == s0 + chg_insns(q0, 1)
            &&& o2 == o1 + seq![cbx(q, 14, false, super::btsim::bail_pc())]
            &&& o3 == o2 + ut_insns(q + 1, ins, l.ncl, l.bail, l.back)
            &&& o4 == o3 + pk_tail(q + 1 + u, l.ncl, l.bail, pk)
            &&& bd == (if bounded {
                seq![Insn::SubImm { d: 14, n: 14, imm: 1 }, cbx(q + 2 + ln, 14, false, cont)]
            } else {
                seq![]
            })
            &&& o5 == o4 + bd
            &&& o6 == o5 + push_insns(p0, l.site[k], l)
            &&& o7 == o6 + seq![b_to(cont, l.heads[k + 2])]
        }),
    ensures
        o7 == s0 + resume_insns(p, l, k),
{
    lemma_resume_lazy(p, l, k);
    assert(o7 =~= s0 + resume_insns(p, l, k));
}

/// [`resume_b`] for the greedy `RepeatOne` at `k`, of site `site`, whose
/// resume template starts at `q`.
#[verifier::spinoff_prover]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn resume_greedy_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, site: u32, q: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        forall|q: int| 0 <= q < p.insts@.len() ==> #[trigger] inst_ok(*p, l.lay(), q),
        l.site@[k as int] < l.res@.len(),
        site == l.site@[k as int],
        q == l.res@[site as int],
        p.insts@[k as int] matches Inst::RepeatOne { mode, .. } && mode != RepeatMode::Lazy,
        !(k + 1 < p.insts@.len() && p.insts@[k + 1] is AnyNewline),
        !(k + 1 < p.insts@.len() && p.insts@[k + 1] is NlWide),
        !(k + 1 < p.insts@.len() && p.insts@[k + 1] is ExtGrapheme),
        !(k + 1 < p.insts@.len() && super::btreplit::rlit_at(*p, k as int)),
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + resume_insns(*p, l.lay(), k as int),
{
    let ghost start = old(out)@;
    let ghost lay = l.lay();
    assert(lay.site[k as int] == site as int);
    assert(lay.res[site as int] == q as int);
    assert(inst_ok(*p, lay, k as int));
    reveal(inst_ok);
    reveal(resume_insns);
    let plen = 11 + 2 * (nv_x(l) as usize);
    chg_b(out, q, 1);
    let q = q + 2;
    let cont = q + 5 + plen;
    out.push(Op::CmpReg { n: 2, m: 14 });
    out.push(bc_x(q + 1, Cond::Ls, 4));
    out.push(Op::PrevPos { t: 2 });
    out.push(Op::CmpReg { n: 2, m: 14 });
    out.push(bc_x(q + 4, Cond::Ls, cont));
    push_b(out, q + 5, site, l);
    out.push(b_to_x(cont, l.heads[k + 2]));
    assert(out@ =~= start + resume_insns(*p, lay, k as int));
}

/// Appends [`skip_insns`] at `q` to `out`; returns its words
/// ([`skip_len`]).
fn skip_b(out: &mut Ops, q: usize, l: &BtLayout) -> (r: usize)
    requires
        q < 0x2000_1000,
        l.skip@.len() == 0 || l.skip@.len() == l.ncl,
        1 <= l.ncl <= 256,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + skip_insns(q as int, l.lay()),
        r as int == skip_len(l.lay()),
        r <= 545,
{
    let ghost start = old(out)@;
    let ghost lay = l.lay();
    if l.skip.len() == 0 {
        assert(out@ =~= start + skip_insns(q as int, lay));
        return 0;
    }
    out.push(Op::LoadBlk { t: 11, k: B_HI });
    let t = if l.vec {
        if l.vec2 {
            vscan2_b(out, q + 1);
            q + 20
        } else {
            vscan_b(out, q + 1);
            q + 16
        }
    } else {
        q + 1
    };
    let ghost vs = vs_insns(q + 1, lay);
    proof {
        reveal(vs_insns);
    }
    assert(t as int == q + 1 + vec_len(lay));
    assert(out@ =~= start + seq![Insn::LdrBlk { t: 11, k: B_HI }] + vs);
    let rej = scal_b(out, t, l);
    assert(rej >= q);
    assert(skip_insns(q as int, lay) =~= seq![Insn::LdrBlk { t: 11, k: B_HI }] + vs + scal_insns(t as int, lay));
    assert(out@ =~= start + skip_insns(q as int, lay));
    assert(skip_rej(0, lay) == skip_rej(q as int, lay) - q);
    rej - q + 6
}

/// Appends [`vscan_insns`] at `q` to `out`.
pub(crate) fn vscan_b(out: &mut Ops, q: usize)
    requires
        q < 0x2000_1100,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + vscan_insns(q as int),
{
    let ghost start = old(out)@;
    out.push(Op::VConstPair { k: 0 });
    out.push(Op::UnitsLeft);
    out.push(Op::CmpLeft16);
    out.push(bc_x(q + 3, Cond::Lo, q + 15));
    out.push(Op::VLoad);
    out.push_vl(Op::VRange { k: 0, exit: true });
    out.push_vl(Op::VMaskNarrow);
    out.push(cbx_x(q + 9, 10, true, q + 12));
    out.push(Op::AddPos16);
    out.push(b_to_x(q + 11, q + 1));
    out.push_vl(Op::VFirst);
    assert(out@ =~= start + vscan_insns(q as int));
}

/// Appends [`vscan2_insns`] at `q` to `out`.
fn vscan2_b(out: &mut Ops, q: usize)
    requires
        q < 0x2000_1100,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + vscan2_insns(q as int),
{
    let ghost start = old(out)@;
    out.push(Op::VConstPair { k: 0 });
    out.push(Op::VConstPair { k: 1 });
    out.push(Op::UnitsLeft);
    out.push(Op::CmpLeft16);
    out.push(bc_x(q + 4, Cond::Lo, q + 19));
    out.push(Op::VLoad);
    out.push_vl(Op::VRange { k: 0, exit: true });
    out.push_vl(Op::VRange { k: 1, exit: true });
    out.push_vl(Op::VMaskNarrow);
    out.push(cbx_x(q + 13, 10, true, q + 16));
    out.push(Op::AddPos16);
    out.push(b_to_x(q + 15, q + 2));
    out.push_vl(Op::VFirst);
    assert(out@ =~= start + vscan2_insns(q as int));
}

/// Appends [`scal_insns`] at `t` to `out`; returns where it steps over a
/// rejected start ([`srej`]).
#[verifier::spinoff_prover]
fn scal_b(out: &mut Ops, t: usize, l: &BtLayout) -> (r: usize)
    requires
        t < 0x2000_1100,
        l.skip@.len() == l.ncl,
        1 <= l.ncl <= 256,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + scal_insns(t as int, l.lay()),
        r as int == srej(t as int, l.lay()),
        r >= t + 4,
        r <= t + 524,
{
    let ghost start = old(out)@;
    let ghost lay = l.lay();
    let n = l.ncl;
    let k = count_true(&l.skip, n);
    let take = k <= n - k;
    assert(take == takes(lay.skip, n as int));
    let m = if take {
        k
    } else {
        n - k
    };
    let h = t + 4;
    let rej = h + 2 * (m as usize) + if take {
        0
    } else {
        1
    };
    assert(rej as int == srej(t as int, lay));
    let go = rej + 2;
    let mut t1: Ops = Ops::new();
    t1.push(Op::CmpPosLen);
    t1.push(bc_x(t + 1, Cond::Hs, 2));
    t1.push(Op::LoadUnit { t: 9, m: 2 });
    t1.push(Op::LoadTable { t: 9, b: 5 });
    // Piece by piece, as `scal_insns` is built.
    let ghost p1 = seq![
        Insn::CmpX2X1,
        bc(t + 1, Cond::Hs, 2),
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::LdrbTable { t: 9, b: 5 },
    ];
    assert(t1@ =~= p1);
    out.append(t1);
    let target = if take {
        go
    } else {
        rej
    };
    let _ = chain_b(out, h, &l.skip, take, n, target);
    let ghost ch = chain_insns(h as int, l.skip@, take, 0, n as int, target as int);
    assert(out@ == start + p1 + ch);
    let mut t2: Ops = Ops::new();
    if !take {
        t2.push(b_to_x(rej - 1, go));
    }
    t2.push(Op::IncPos);
    t2.push(b_to_x(rej + 1, t));
    t2.push(Op::CmpReg { n: 2, m: 11 });
    t2.push(bc_x(go + 1, Cond::Hi, 2));
    t2.push(Op::ChargeCalls { imm: 1 });
    t2.push(bc_x(go + 3, Cond::Lo, 4));
    let ghost tl = (if take {
        seq![]
    } else {
        seq![b_to(rej - 1, go as int)]
    }) + seq![
        Insn::AddX2,
        b_to(rej + 1, t as int),
        Insn::CmpReg { n: 2, m: 11 },
        bc(go + 1, Cond::Hi, 2),
        Insn::SubsW8 { imm: 1 },
        bc(go + 3, Cond::Lo, 4),
    ];
    assert(t2@ =~= tl);
    out.append(t2);
    assert(out@ == start + p1 + ch + tl);
    assert(lay.skip == l.skip@ && lay.ncl == n as int && lay.bail == l.bail);
    proof {
        lemma_scal_parts(t as int, lay, take, rej as int);
    }
    assert(out@ =~= start + scal_insns(t as int, lay));
    rej
}

/// [`scal_insns`] in the pieces [`scal_b`] appends: the bound and the
/// unit's class, the class chain, and the tail.
#[verifier::spinoff_prover]
proof fn lemma_scal_parts(t: int, l: BtLay, take: bool, rej: int)
    requires
        take == takes(l.skip, l.ncl),
        rej == srej(t, l),
    ensures
        scal_insns(t, l) == seq![
            Insn::CmpX2X1,
            bc(t + 1, Cond::Hs, 2),
            Insn::LdrbSubject { t: 9, m: 2 },
            Insn::LdrbTable { t: 9, b: 5 },
        ] + chain_insns(
            t + 4,
            l.skip,
            take,
            0,
            l.ncl,
            if take {
                rej + 2
            } else {
                rej
            },
        ) + ((if take {
            seq![]
        } else {
            seq![b_to(rej - 1, rej + 2)]
        }) + seq![
            Insn::AddX2,
            b_to(rej + 1, t),
            Insn::CmpReg { n: 2, m: 11 },
            bc(rej + 3, Cond::Hi, 2),
            Insn::SubsW8 { imm: 1 },
            bc(rej + 5, Cond::Lo, 4),
        ]),
{
}

/// Appends [`next_insns`] at `q` to `out`.
fn next_b(out: &mut Ops, q: usize, l: &BtLayout)
    requires
        q < 0x2000_0000,
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        l.mark ==> l.nslots + l.nregs + 2 <= super::btenc::MAX_VARS,
        l.skip@.len() == 0 || l.skip@.len() == l.ncl,
        1 <= l.ncl <= 256,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + next_insns(q as int, l.lay()),
{
    let ghost start = old(out)@;
    let ghost lay = l.lay();
    out.push(Op::LoadBlk { t: 11, k: B_AT });
    out.push(Op::LoadBlk { t: 15, k: B_HI });
    out.push(Op::CmpReg { n: 11, m: 15 });
    out.push(bc_x(q + 3, Cond::Hs, 2));
    out.push(Op::ChargeCalls { imm: 1 });
    out.push(bc_x(q + 5, Cond::Lo, 4));
    out.push(Op::LoadBlk { t: 2, k: B_AT });
    out.push(Op::CmpPosLen);
    out.push(bc_x(q + 8, Cond::Hs, 2));
    out.push(Op::IncPos);
    let ghost pre = out@;
    let sk = skip_b(out, q + 10, l);
    let ghost mid = out@;
    let rq = q + 10 + sk;
    let sr = if l.bail && l.skip.len() == 0 {
        out.push(Op::StoreBlk { t: 2, k: B_AT });
        out.push(Op::CmpPosLen);
        out.push(bc_x(rq + 2, Cond::Hs, rq + 7));
        out.push(Op::LoadUnit { t: 9, m: 2 });
        out.push(Op::LoadTable { t: 9, b: 5 });
        out.push(Op::CmpWImm { n: 9, imm: l.ncl - 1 });
        out.push(bc_x(rq + 6, Cond::Eq, 6));
        7
    } else {
        0
    };
    let ghost mid2 = out@;
    assert(mid2 =~= mid + super::btsim::sread_insns(rq as int, lay));
    start_b(out, rq + sr, l);
    assert(out@ =~= start + next_insns(q as int, lay));
}

/// Appends [`start_insns`] at `q` to `out`.
fn start_b(out: &mut Ops, q: usize, l: &BtLayout)
    requires
        q < 0x2000_1000,
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        l.mark ==> l.nslots + l.nregs + 2 <= super::btenc::MAX_VARS,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + start_insns(q as int, l.lay()),
{
    let ghost start = old(out)@;
    let ghost lay = l.lay();
    let nslots = l.nslots;
    let nregs = l.nregs;
    out.push(Op::StoreBlk { t: 2, k: B_AT });
    out.push(Op::StoreBlk { t: 2, k: V0 + nslots + nregs });
    out.push(Op::LoadBlk { t: 11, k: B_UNSET });
    let ghost a = out@;
    let mut j: u32 = 0;
    while j < nslots
        invariant
            out.low(),
            j <= nslots,
            nslots == l.nslots,
            nslots + nregs + 1 <= super::btenc::MAX_VARS,
            out@ =~= a + fill_insns(V0 as int, j as int),
        decreases nslots - j,
    {
        out.push(Op::StoreBlk { t: 11, k: V0 + j });
        assert(out@ =~= a + fill_insns(V0 as int, (j + 1) as int));
        j += 1;
    }
    // BT-mark part 3: the mark, unset as the slots are.
    let ghost a1 = out@;
    let mk: usize = if l.mark {
        out.push(Op::StoreBlk { t: 11, k: V0 + nslots + nregs + 1 });
        1
    } else {
        0
    };
    assert(out@ =~= a1 + fill_insns(super::btsim::vmark(lay), super::btsim::mk(lay)));
    out.push(Op::LoadBlk { t: 11, k: B_ZERO });
    let ghost b = out@;
    let mut j: u32 = 0;
    while j < nregs
        invariant
            out.low(),
            j <= nregs,
            nslots == l.nslots,
            nregs == l.nregs,
            nslots + nregs + 1 <= super::btenc::MAX_VARS,
            out@ =~= b + fill_insns(V0 + nslots, j as int),
        decreases nregs - j,
    {
        out.push(Op::StoreBlk { t: 11, k: V0 + nslots + j });
        assert(out@ =~= b + fill_insns(V0 + nslots, (j + 1) as int));
        j += 1;
    }
    out.push(b_to_x(q + 4 + nslots as usize + nregs as usize + mk, 10));
    assert(vstart(lay) == V0 + nslots + nregs);
    assert(out@ =~= start + start_insns(q as int, lay));
}

/// Appends [`super::btrun::back_head`] to `out`, `nq` the next start.
fn back_head_b(out: &mut Ops, l: &BtLayout, nq: usize)
    requires
        l.back < 0x1000_0000,
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        nq < 0x2000_0000,
        // BT-scs: no frame left goes to `btsim::back_nx`.
        nq as int == super::btsim::back_nx(l.lay()),
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + super::btrun::back_head(l.lay()),
{
    let ghost start = old(out)@;
    let q = l.back;
    let nv = nv_x(l);
    out.push(Op::SubImm { d: 16, n: 6, imm: 8 * (4 + nv) });
    out.push(Op::CmpReg { n: 16, m: 4 });
    out.push(bc_x(q + 2, Cond::Lo, nq));
    out.push(Op::Mov { d: 6, s: 16 });
    out.push(Op::LoadFrame { t: 2, k: 1 });
    out.push(Op::CmpPosLen);
    out.push(bc_x(q + 6, Cond::Hi, 4));
    out.push(Op::LoadFrame { t: 13, k: 3 });
    out.push(Op::LoadFrame { t: 14, k: 2 });
    assert(out@ =~= start + super::btrun::back_head(l.lay()));
}

/// Appends [`disp_tree`] from `pc` over the sites `lo..hi`, a miss
/// going to `x`, to `out`. Each call halves `hi - lo`, so over 1023
/// sites the recursion is at most 11 calls deep.
fn disp_tree_b(out: &mut Ops, l: &BtLayout, pc: usize, lo: usize, hi: usize, x: usize)
    requires
        lo <= hi <= l.res@.len() == l.sitek@.len() <= 1023,
        forall|s: int| 0 <= s < l.res@.len() ==> (#[trigger] l.res@[s]) < 0x4000_0000,
        pc + 4 * (hi - lo) < 0x4000_0000,
        x < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + disp_tree(pc as int, lo as int, hi as int, x as int, l.lay()),
    decreases hi - lo,
{
    let ghost lay = l.lay();
    let ghost start = old(out)@;
    if lo >= hi {
        out.push(b_to_x(pc, x));
        assert(out@ =~= start + disp_tree(pc as int, lo as int, hi as int, x as int, lay));
        return;
    }
    let mid = (lo + hi) / 2;
    let left = pc + 4 * (hi - mid);
    let a = Op::CmpWImm { n: 9, imm: mid as u32 };
    let b = bc_x(pc + 1, Cond::Eq, l.res[mid]);
    let c = bc_x(pc + 2, Cond::Lo, left);
    assert(lay.res[mid as int] == l.res@[mid as int] as int);
    out.push(a);
    out.push(b);
    out.push(c);
    let ghost h = out@;
    disp_tree_b(out, l, pc + 3, mid + 1, hi, x);
    let ghost r = out@;
    disp_tree_b(out, l, left, lo, mid, x);
    assert(disp_tree(pc as int, lo as int, hi as int, x as int, lay) == seq![a64(a), a64(b), a64(c)] + disp_tree(
        pc + 3,
        mid + 1,
        hi as int,
        x as int,
        lay,
    ) + disp_tree(left as int, lo as int, mid as int, x as int, lay));
    assert(out@ =~= start + disp_tree(pc as int, lo as int, hi as int, x as int, lay));
}

/// Appends [`disp_insns`] from `dq` over every site to `out`.
fn disp_b(out: &mut Ops, l: &BtLayout, dq: usize)
    requires
        l.res@.len() == l.sitek@.len() <= 1023,
        forall|s: int| 0 <= s < l.res@.len() ==> (#[trigger] l.res@[s]) < 0x4000_0000,
        dq < 0x1000_0400,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + disp_insns(dq as int, l.lay()),
{
    let ns = l.res.len();
    assert(nsites(l.lay()) == ns);
    if ns <= DISP_CHAIN_MAX {
        disp_chain_b(out, l, dq);
    } else {
        disp_tree_b(out, l, dq, 0, ns, dq + disp_len_x(ns));
    }
}

/// [`disp_len`] for `ns` sites.
pub(crate) fn disp_len_x(ns: usize) -> (r: usize)
    requires
        ns <= 1023,
    ensures
        forall|l: BtLay| nsites(l) == ns ==> r as int == #[trigger] disp_len(l),
        r <= 4 * ns + 1,
{
    if ns <= DISP_CHAIN_MAX {
        2 * ns
    } else {
        4 * ns + 1
    }
}

/// Appends [`disp_chain`] from `dq` over every site to `out`.
fn disp_chain_b(out: &mut Ops, l: &BtLayout, dq: usize)
    requires
        l.res@.len() == l.sitek@.len() <= 1023,
        forall|s: int| 0 <= s < l.res@.len() ==> (#[trigger] l.res@[s]) < 0x4000_0000,
        dq < 0x1000_0400,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + disp_chain(dq as int, 0, l.lay()),
{
    let ghost lay = l.lay();
    let ghost mid = old(out)@;
    let ns = l.res.len();
    let mut s: usize = 0;
    let mut pc = dq;
    while s < ns
        invariant
            out.low(),
            ns == l.res@.len() == l.sitek@.len(),
            ns <= 1023,
            lay == l.lay(),
            forall|s: int| 0 <= s < l.res@.len() ==> (#[trigger] l.res@[s]) < 0x4000_0000,
            s <= ns,
            pc == dq + 2 * s,
            dq < 0x1000_0400,
            out@ + disp_chain(pc as int, s as int, lay) == mid + disp_chain(dq as int, 0, lay),
        decreases ns - s,
    {
        let ghost before = out@;
        let a = Op::CmpWImm { n: 9, imm: s as u32 };
        let b = bc_x(pc + 1, Cond::Eq, l.res[s]);
        assert(lay.res[s as int] == l.res@[s as int] as int);
        out.push(a);
        out.push(b);
        assert(disp_chain(pc as int, s as int, lay) == seq![a64(a), a64(b)] + disp_chain(pc + 2, s + 1, lay));
        assert(before + disp_chain(pc as int, s as int, lay) =~= out@ + disp_chain(pc + 2, s + 1, lay));
        pc += 2;
        s += 1;
    }
    assert(disp_chain(pc as int, s as int, lay) == Seq::<Insn>::empty());
    assert(out@ =~= mid + disp_chain(dq as int, 0, lay));
}

/// Appends [`back_insns`] to `out`: [`super::btrun::lemma_back_split`]'s
/// pieces, each from its own function.
#[verifier::spinoff_prover]
pub(crate) fn back_b(out: &mut Ops, l: &BtLayout)
    requires
        l.skip@.len() == 0 || l.skip@.len() == l.ncl,
        1 <= l.ncl <= 256,
        l.back < 0x1000_0000,
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        l.mark ==> l.nslots + l.nregs + 2 <= super::btenc::MAX_VARS,
        l.res@.len() == l.sitek@.len() <= 1023,
        forall|s: int| 0 <= s < l.res@.len() ==> (#[trigger] l.res@[s]) < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + back_insns(l.lay()),
{
    let ghost start = old(out)@;
    let ghost lay = l.lay();
    proof {
        super::btrun::lemma_back_split(lay);
    }
    let q = l.back;
    let nv = nv_x(l);
    let dq = q + 10 + 2 * (nv as usize);
    let ns = l.res.len();
    let dl = disp_len_x(ns);
    assert(nsites(lay) == ns && dl == disp_len(lay));
    let sp = dq + dl + 1;
    // BT-scs: a layout that narrows the view has the x12 stub and the
    // next start's guard (`btsim::stub_insns`, `btsim::back_nx`).
    let scs = super::btscs::scs_flag(l);
    let nq = if scs {
        sp + 9
    } else if l.skip.len() == 0 && !l.rec {
        sp
    } else if l.rec && l.skip.len() == 0 {
        // BT-link S2: a call's charge and the link's zero too.
        sp + 7
    } else if l.rec {
        // BT-link S2: the link's zero too.
        sp + 5
    } else {
        sp + 3
    };
    assert(sp == stub_pc(lay) && nq == next_pc(lay));
    let bn = if scs {
        nq - 2
    } else {
        nq
    };
    back_head_b(out, l, bn);
    restore_b(out, nv);
    out.push(Op::LoadFrame { t: 9, k: 0 });
    disp_b(out, l, dq);
    out.push(b_to_x(dq + dl, 4));
    assert(nsites(lay) == ns);
    stub_b(out, sp, nq, l);
    next_b(out, nq, l);
    assert(out@ =~= start + back_insns(lay));
}

/// [`falls`].
pub(crate) fn falls_x(p: &Program<u8>, k: usize) -> (r: bool)
    requires
        k < p.insts@.len(),
        p.insts@.len() <= 4096,
    ensures
        r == falls(*p, k as int),
{
    match p.insts[k] {
        Inst::Split { first, .. } => first as usize == k + 1,
        Inst::Jump(t) => t as usize == k + 1,
        Inst::Repeat { greedy, .. } => greedy,
        Inst::Fail | Inst::Match | Inst::RepeatOne { .. } | Inst::LookStart { .. } | Inst::LookEnd
        | Inst::AtomicStart | Inst::AtomicEnd | Inst::Verb { .. } | Inst::Recurse { .. } | Inst::GroupEnd { .. } =>
            false,
        _ => true,
    }
}

/// [`rep_data`].
pub(crate) fn rep_data_x(min: u32, max: u32, mode: RepeatMode) -> (r: u64)
    ensures
        r as int == rep_data(min, max, mode),
{
    if max == u32::MAX {
        u64::MAX
    } else if matches!(mode, RepeatMode::Lazy) {
        if max > min {
            (max - min) as u64
        } else {
            0
        }
    } else {
        max as u64
    }
}

/// [`count_max`] (BT-count).
fn count_max_x(max: u32) -> (r: u64)
    ensures
        r as int == count_max(max),
{
    if max == u32::MAX {
        u64::MAX
    } else {
        max as u64
    }
}

/// [`incr_cap`] (BT-count).
const INCR_CAP: u64 = 0x7FFF_FFFF_FFFF_FFFF;

/// [`data_at`].
pub(crate) fn data_at_x(l: &BtLayout, b: u32, w: u64) -> (r: bool)
    requires
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        b <= 0x1000,
    ensures
        r == data_at(l.lay(), b as int, w as int),
{
    let d = d0_x(l);
    if b < d || (b - d) as usize >= l.data.len() {
        return false;
    }
    l.data[(b - d) as usize] == w
}

/// [`group_ok`] (BT-group), checked from the layout's sites, mark bounds
/// and a `LookEnd`'s data word.
fn group_ok_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
    ensures
        r == group_ok(*p, l.lay(), k as int),
{
    let ghost lay = l.lay();
    let n = p.insts.len();
    let ns = l.sitek.len();
    assert(nsites(lay) == ns);
    // BT-lbu, BT-atomic-u: the bail class only with no verbs, but for an
    // atomic group (BT-atomic-u-cv), a lookaround group's start and end
    // (BT-look-cond-u S1) and, since S2a, any but a lookbehind condition's.
    let bail_ok = !l.bail || !matches!(p.insts[k], Inst::LookStart { look: crate::vm::prog::Look { kind: LookKind::Behind { .. }, .. }, cond_no: Some(_), .. });
    if k + 1 >= n || !bail_ok || l.m0 > l.l0 || l.l0 as usize > ns || l.l0 >= 0x100 {
        return false;
    }
    let site = l.site[k];
    assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
    let none = site == u32::MAX;
    let site_ok = site != u32::MAX && (site as usize) < ns;
    match p.insts[k] {
        Inst::AtomicStart => site_ok,
        Inst::AtomicEnd => none && l.m0 < l.l0,
        Inst::LookStart { look, end, cond_no } => (look_g_x(p, k) || look_c_x(p, k)) && site_ok && (end as usize) + 1
            < n && match look.kind {
            LookKind::Behind { max, .. } => max < 0x1000 && (!l.bail || max <= super::btlookn::LOOKN_MAX),
            _ => true,
        } && match cond_no {
            // An assertion condition (BT-look-cond): its "no" branch past
            // it and a layout with verbs (BT-look-cond-v: verbs anywhere
            // beside it).
            Some(t) => k < t as usize && (t as usize) < n && l.verbs,
            None => true,
        },
        Inst::LookEnd => {
            let j = l.dw[k] as usize;
            if !none || j >= k || !(look_g_x(p, j) || look_c_x(p, j)) {
                return false;
            }
            let sj = l.site[j];
            assert(lay.site[j as int] == if sj == u32::MAX { -1int } else { sj as int });
            match p.insts[j] {
                Inst::LookStart { end, cond_no, .. } => end as usize == k && sj != u32::MAX && (sj as usize) < ns && (l.l0
                    as usize) < ns && match cond_no {
                    Some(t) => (t as usize) < n,
                    None => true,
                },
                _ => false,
            }
        },
        _ => false,
    }
}

/// Instruction `k` is one [`inst_ok`] sends to `group_ok`: an atomic
/// group's start or end, or a lookaround's that is not a one-step one.
fn group_inst_x(p: &Program<u8>, k: usize) -> (r: bool)
    requires
        k < p.insts@.len(),
    ensures
        r == (p.insts@[k as int] is AtomicStart || p.insts@[k as int] is AtomicEnd || p.insts@[k as int] is LookStart
            && !crate::vm::spec::look1_at(*p, k as int) || p.insts@[k as int] is LookEnd && !(k >= 2
            && crate::vm::spec::look1_at(*p, k as int - 2))),
{
    match p.insts[k] {
        Inst::AtomicStart | Inst::AtomicEnd => true,
        Inst::LookStart { .. } => !look1_x(p, k),
        Inst::LookEnd => !(k >= 2 && look1_x(p, k - 2)),
        _ => false,
    }
}

/// [`inst_ok`] of a verb at `k`, on its own (BT-look-cond-v): an
/// `(*ACCEPT)`'s `accept_ok`, else `verb_ok`.
fn verb_inst_ok_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is Verb,
    ensures
        r == inst_ok(*p, l.lay(), k as int),
{
    reveal(inst_ok);
    if accept_x(p, k) {
        accept_ok_x(p, l, k)
    } else if super::btskipn::skip_named_x(p, k) {
        // BT-skipname.
        super::btskipn::skipn_ok_x(p, l, k)
    } else {
        verb_ok_x(p, l, k)
    }
}

/// [`inst_ok`] of a group's start or end at `k` ([`group_inst_x`]), on
/// its own (BT-look-cond-v): `group_ok`.
fn group_inst_ok_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is AtomicStart || p.insts@[k as int] is AtomicEnd || p.insts@[k as int] is LookStart
            && !crate::vm::spec::look1_at(*p, k as int) || p.insts@[k as int] is LookEnd && !(k >= 2
            && crate::vm::spec::look1_at(*p, k as int - 2)),
    ensures
        r == inst_ok(*p, l.lay(), k as int),
{
    reveal(inst_ok);
    // BT-napl: an end with its template, a non-atomic lookaround's start
    // (BT-scs: or a scan_substring's).
    if super::btnapl::napl_at_x(p, l, k) || (matches!(p.insts[k], Inst::LookStart { .. }) && super::btscs::own_s_x(
        p,
        l,
        k,
    )) {
        return super::btnapl::start_ok_x(p, l, k);
    }
    if super::btnapl::own_n_x(p, l, k) {
        return super::btnapl::end_ok_x(p, l, k);
    }
    group_ok_x(p, l, k)
}

/// [`inst_ok`] of a script run's check at `k` (BT-sr): its register,
/// something past it, a layout with verbs and no bail class, and no site.
fn sr_inst_ok_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is ScriptRun,
    ensures
        r == inst_ok(*p, l.lay(), k as int),
{
    reveal(inst_ok);
    let ghost lay = l.lay();
    let site = l.site[k];
    assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
    let none = site == u32::MAX;
    match p.insts[k] {
        Inst::ScriptRun { reg } => reg < l.nregs && k + 1 < p.insts.len() && l.verbs && none,
        _ => false,
    }
}

/// [`inst_ok`] at a callout point (BT-callout-nop, #1831), on its own:
/// something past it, a layout with verbs (with or without the bail
/// class, BT-callout-u), and no site.
fn co_inst_ok_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is Callout,
    ensures
        r == inst_ok(*p, l.lay(), k as int),
{
    reveal(inst_ok);
    let ghost lay = l.lay();
    let site = l.site[k];
    assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
    k + 1 < p.insts.len() && l.verbs && site == u32::MAX
}

/// [`inst_ok`], checked from the layout's site, data words and class sets.
fn inst_ok_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        l.cls@.len() == 256,
        forall|u: int| 0 <= u < 256 ==> (#[trigger] l.cls@[u] as int) < l.ncl,
    ensures
        r == inst_ok(*p, l.lay(), k as int),
{
    // A call's and a called group's end's (BT-recurse), on their own.
    if matches!(p.insts[k], Inst::Recurse { .. } | Inst::GroupEnd { .. }) {
        return super::btrecurse::rec_inst_ok_x(p, l, k);
    }
    // A script run's check's (BT-sr), on its own too.
    if matches!(p.insts[k], Inst::ScriptRun { .. }) {
        return sr_inst_ok_x(p, l, k);
    }
    // A callout point's (BT-callout-nop), on its own too.
    if matches!(p.insts[k], Inst::Callout(_)) {
        return co_inst_ok_x(p, l, k);
    }
    // A verb's and a group's start's or end's, on their own too
    // (BT-look-cond-v).
    if matches!(p.insts[k], Inst::Verb { .. }) {
        return verb_inst_ok_x(p, l, k);
    }
    if group_inst_x(p, k) {
        return group_inst_ok_x(p, l, k);
    }
    // A backreference's, on its own for rlimit headroom (BT-ref-iU's
    // fold table condition).
    if matches!(p.insts[k], Inst::Backref { .. }) {
        return ref_inst_ok_x(p, l, k);
    }
    // A lone `\R`'s (BT-R).
    if matches!(p.insts[k], Inst::AnyNewline) {
        return super::btnl::nl_inst_ok_x(p, l, k);
    }
    // The native view's `LiteralAlt`'s (BT-wide).
    if matches!(p.insts[k], Inst::LiteralAlt { .. }) {
        return super::btwide::lalt_inst_ok_x(p, l, k);
    }
    if matches!(p.insts[k], Inst::BackrefWide { .. }) {
        return super::btrefw::refw_inst_ok_x(p, l, k);
    }
    // The native view's `AnyWide`'s (BT-wany).
    if matches!(p.insts[k], Inst::AnyWide { .. }) {
        return super::btwany::wany_inst_ok_x(p, l, k);
    }
    // The native view's `NlWide`'s (BT-R-utf).
    if matches!(p.insts[k], Inst::NlWide) {
        return super::btnlu::nlw_inst_ok_x(p, l, k);
    }
    if matches!(p.insts[k], Inst::PropWide { .. }) {
        return super::btpropw::pw_inst_ok_x(p, l, k);
    }
    // A lone `\X`'s (BT-X).
    if matches!(p.insts[k], Inst::ExtGrapheme) {
        return super::btxg::xg_inst_ok_x(p, l, k);
    }
    if super::btcrlf::crlf_item_x(p, k) {
        return super::btcrlf::crlf_inst_ok_x(p, l, k);
    }
    // A duplicate-name reference's (BT-reflist).
    if matches!(p.insts[k], Inst::BackrefList { .. }) {
        return reflist_inst_ok_x(p, l, k);
    }
    reveal(inst_ok);
    let ghost lay = l.lay();
    let n = p.insts.len();
    let site = l.site[k];
    assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
    let none = site == u32::MAX;
    let site_ok = site != u32::MAX && (site as usize) < l.sitek.len();
    assert(site_ok == (0 <= lay.site[k as int] < nsites(lay)));
    match p.insts[k] {
        Inst::Split { first, second } => (first as usize) < n && (second as usize) < n && site_ok,
        Inst::Jump(t) => (t as usize) < n && none,
        Inst::Fail | Inst::SetStart => none,
        // BT-scs: the restore site's instruction.
        Inst::Match => none || super::btscs::rsite_at_x(p, l, k),
        Inst::Save(j) => j < l.nslots && none,
        Inst::Capture { group, reg } => reg < l.nregs && group <= p.captures && none,
        Inst::RegSavePos { reg } => reg < l.nregs && none,
        Inst::RegSet { reg, value } => reg < l.nregs && data_at_x(l, l.dw[k], value as u64) && none,
        Inst::Backref { .. } => false,
        Inst::Assert(_) | Inst::WordBoundary { .. } => sets_inst_ok_x(p, l, k),
        Inst::LookStart { look, .. } => {
            if !look1_x(p, k) {
                return group_inst_ok_x(p, l, k);
            }
            let short = match look.kind {
                LookKind::Behind { max, .. } => max < 0x1000 && (!l.bail || 1 <= max) && (!l.bail || k + 2 >= n
                    || !super::btlookn::look1_wide_x(p, k) || max <= super::btlookn::LOOKN_MAX),
                _ => true,
            };
            // BT-look1-dot (#2377): with the bail class, `.` only in a
            // lookahead.
            k + 3 < n && none && short && (!l.bail || matches!(look.kind, LookKind::Ahead) || !matches!(
                p.insts[k + 1],
                Inst::Any | Inst::AnyNotNewline
            ))
        },
        Inst::LookEnd => if k >= 2 && look1_x(p, k - 2) {
            none
        } else {
            group_inst_ok_x(p, l, k)
        },
        // BT-skipname: `verb_inst_ok_x`'s, so that this context does not
        // carry `btskipn::skipn_ok`.
        Inst::Verb { .. } => verb_inst_ok_x(p, l, k),
        Inst::Cond { cond, no } => (cond_ok_x(p, cond) || (super::btcondr::condr_ok_x(p, l, cond) && k < (no as usize)))
            && (no as usize) < n && none,
        // A duplicate-name reference (BT-reflist, BT-reflist-i).
        Inst::BackrefList { .. } => reflist_inst_ok_x(p, l, k),
        // A counted group's test, an empty-iteration check, a count's
        // increment (BT-count) and a repeated item.
        Inst::Repeat { .. } | Inst::NullCheck { .. } | Inst::RegIncr { .. } | Inst::RepeatOne { .. } => rep_inst_ok_x(
            p,
            l,
            k,
        ),
        // A call and a called group's end (BT-recurse).
        Inst::Recurse { .. } | Inst::GroupEnd { .. } => false,
        Inst::AtomicStart | Inst::AtomicEnd => group_inst_ok_x(p, l, k),
        _ => sets_inst_ok_x(p, l, k),
    }
}

/// [`inst_ok`] of the counted group's test, empty-iteration check or
/// count's increment (BT-count), or the repeated item at `k`, on its own
/// for rlimit headroom.
fn rep_inst_ok_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is Repeat || p.insts@[k as int] is NullCheck || p.insts@[k as int] is RegIncr
            || p.insts@[k as int] is RepeatOne,
    ensures
        r == inst_ok(*p, l.lay(), k as int),
{
    reveal(inst_ok);
    let ghost lay = l.lay();
    let n = p.insts.len();
    let site = l.site[k];
    assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
    let none = site == u32::MAX;
    let site_ok = site != u32::MAX && (site as usize) < l.sitek.len();
    assert(site_ok == (0 <= lay.site[k as int] < nsites(lay)));
    match p.insts[k] {
        Inst::Repeat { reg, min, max, exit, .. } => reg < l.nregs && k + 1 < n && (exit as usize) < n && data_at_x(
            l,
            l.dw[k],
            min as u64,
        ) && data_at_x(l, l.dw[k] + 1, count_max_x(max)) && site_ok,
        Inst::NullCheck { reg, exit } => reg < l.nregs && (exit as usize) < n && none,
        Inst::RegIncr { reg } => reg < l.nregs && data_at_x(l, l.dw[k], INCR_CAP) && none,
        // A `\R` repeat (BT-R-rep).
        Inst::RepeatOne { .. } if super::btnlrep::nlrep_at_x(p, k) => super::btnlrep::nlrep_inst_ok_x(p, l, k),
        // A repeat of the view's UTF `\R` (BT-R-rep-utf).
        Inst::RepeatOne { .. } if super::btnlu2::nlrepw_at_x(p, k) => super::btnlu2::nlrepw_inst_ok_x(p, l, k),
        // A `\X` repeat (BT-X-rep).
        Inst::RepeatOne { .. } if super::btxgrep::xgrep_at_x(p, k) => super::btxgrep::xgrep_inst_ok_x(p, l, k),
        // A repeated literal (BT-rep-lit).
        Inst::RepeatOne { .. } if super::btreplit::rlit_at_x(p, k) => super::btreplit::rlit_inst_ok_x(p, l, k),
        // A possessive UTF property repeat (BT-propw).
        Inst::RepeatOne { .. } if super::btpropwr::pwrep_at_x(p, k) => super::btpropwr::pwrep_inst_ok_x(p, l, k),
        Inst::RepeatOne { min, max, mode } => {
            k + 2 < n && item_ok_x(p, p.insts[k + 1], false) && data_at_x(l, l.dw[k], min as u64) && data_at_x(
                l,
                l.dw[k] + 1,
                rep_data_x(min, max, mode),
            ) && if matches!(mode, RepeatMode::Possessive) {
                none
            } else {
                site_ok
            }
        },
        _ => false,
    }
}

/// [`inst_ok`] of the anchor, word boundary or local item at `k`, from its
/// class sets, on its own for rlimit headroom.
fn sets_inst_ok_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        l.cls@.len() == 256,
        forall|u: int| 0 <= u < 256 ==> (#[trigger] l.cls@[u] as int) < l.ncl,
        !(p.insts@[k as int] is Split || p.insts@[k as int] is Jump || p.insts@[k as int] is Fail
            || p.insts@[k as int] is Match || p.insts@[k as int] is SetStart || p.insts@[k as int] is Save
            || p.insts@[k as int] is Capture || p.insts@[k as int] is RegSavePos || p.insts@[k as int] is RegSet
            || p.insts@[k as int] is Backref || p.insts@[k as int] is LookStart || p.insts@[k as int] is LookEnd
            || p.insts@[k as int] is Verb || p.insts@[k as int] is Cond || p.insts@[k as int] is Repeat
            || p.insts@[k as int] is NullCheck || p.insts@[k as int] is RegIncr || p.insts@[k as int] is Recurse
            || p.insts@[k as int] is GroupEnd || p.insts@[k as int] is AtomicStart || p.insts@[k as int] is AtomicEnd
            || p.insts@[k as int] is RepeatOne || p.insts@[k as int] is BackrefList || p.insts@[k as int] is AnyNewline
            || p.insts@[k as int] is ScriptRun || p.insts@[k as int] is Callout
            || p.insts@[k as int] is LiteralAlt || p.insts@[k as int] is BackrefWide || p.insts@[k as int] is AnyWide
            || p.insts@[k as int] is NlWide || p.insts@[k as int] is PropWide
            || p.insts@[k as int] is ExtGrapheme),
        !super::btcrlf::crlf_inst(*p, p.insts@[k as int]),
    ensures
        r == inst_ok(*p, l.lay(), k as int),
{
    reveal(inst_ok);
    let ghost lay = l.lay();
    let site = l.site[k];
    assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
    let none = site == u32::MAX;
    match p.insts[k] {
        Inst::Assert(a) => {
            if reads_nl_x(a) && nl_unit_x(p.newline) >= 256 {
                return false;
            }
            assert(lay.ins[k as int] == sets_view(l.ins@[k as int]));
            sets_ok_x(p, l, p.insts[k], &l.ins[k]) && none
        },
        Inst::WordBoundary { .. } => {
            assert(lay.ins[k as int] == sets_view(l.ins@[k as int]));
            sets_ok_x(p, l, p.insts[k], &l.ins[k]) && none
        },
        inst => {
            if !item_ok_x(p, inst, true) {
                return false;
            }
            assert(lay.ins[k as int] == sets_view(l.ins@[k as int]));
            sets_ok_x(p, l, inst, &l.ins[k]) && none
        },
    }
}

/// [`inst_ok`] of the backreference at `k`.
fn ref_inst_ok_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is Backref,
    ensures
        r == inst_ok(*p, l.lay(), k as int),
{
    reveal(inst_ok);
    let ghost lay = l.lay();
    let site = l.site[k];
    assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
    let none = site == u32::MAX;
    match p.insts[k] {
        Inst::Backref { group, caseless } => group <= p.captures && none && (!caseless || fold_ok_x(p, l) || super::btfoldu::foldu_lay_x(p, l)),
        _ => false,
    }
}

/// The sites and data words of `p`'s instructions and each local item's
/// class sets, as `btenc::encode` lays them out (nothing here is trusted:
/// [`inst_ok_x`] checks it). `None` for an instruction layer 1 does not
/// encode or a table index past the program's.
fn plan(p: &Program<u8>, cls: &Vec<u8>, ncl: u32, bail: bool, nv: u32, ctx: &Vec<i64>) -> (r: Option<
    (Vec<u32>, Vec<usize>, Vec<u32>, Vec<Vec<Vec<bool>>>, Vec<u64>),
>)
    requires
        cls@.len() == 256,
        1 <= ncl <= 256,
        1 <= nv <= super::btenc::MAX_VARS + 3,
        p.insts@.len() < 0x1000,
        forall|u: int| 0 <= u < 256 ==> (#[trigger] cls@[u] as int) < ncl,
    ensures
        r matches Some((site, sitek, dw, ins, data)) ==> {
            &&& site@.len() == p.insts@.len() && dw@.len() == p.insts@.len() && ins@.len() == p.insts@.len()
            &&& sitek@.len() <= 1023
            &&& forall|k: int| 0 <= k < p.insts@.len() ==> #[trigger] site@[k] == u32::MAX || site@[k] < 1023
            &&& forall|k: int| 0 <= k < p.insts@.len() ==> (#[trigger] dw@[k]) < 0x1000
            &&& forall|k: int, j: int|
                0 <= k < p.insts@.len() && 0 <= j < ins@[k]@.len() ==> (#[trigger] ins@[k]@[j])@.len() == ncl
            &&& data@.len() <= 0x1000 - 30
            &&& V0 + nv + data@.len() <= 0x1000
            &&& forall|k: int|
                0 <= k < p.insts@.len() && #[trigger] tests_ok(*p, p.insts@[k]) ==> sets_of(*p, p.insts@[k], cls@, ncl as int, bail, sets_view(ins@[k]))
            &&& sites_agree(site@, sitek@, p.insts@.len() as int)
            &&& marks_order(*p, sitek@, sitek@.len() as int, sitek@.len() as int)
            &&& forall|s: int|
                0 <= s < sitek@.len() ==> !(p.insts@[#[trigger] sitek@[s] as int] is Recurse) && !(
                p.insts@[sitek@[s] as int] is GroupEnd)
        },
{
    let n = p.insts.len();
    let d0 = V0 + nv;
    // The data words a template may take: below the block's 0x1000
    // words with the variables (BT-vars), and at most 0x1000 - 32 as
    // with 16 variables.
    let cap: usize = if d0 >= 30 {
        (0x1000 - 2 - d0) as usize
    } else {
        0x1000 - 32
    };
    let mut site: Vec<u32> = Vec::new();
    let mut sitek: Vec<usize> = Vec::new();
    let mut dw: Vec<u32> = Vec::new();
    let mut ins: Vec<Vec<Vec<bool>>> = Vec::new();
    let mut data: Vec<u64> = Vec::new();
    // BT-mark part 3: a program with a mark-setting verb has its verb
    // names' indices first, so that name `n`'s data word is `d0 + n`
    // (`btsim::mark_insns`, which `verb_ok_x` checks).
    if has_mark_x(p) {
        let nn = p.verb_names.len();
        while data.len() < nn
            invariant
                data@.len() <= cap,
                cap <= 0x1000 - 32,
                d0 + cap + 2 <= 0x1000,
                d0 == V0 + nv,
            decreases nn - data@.len(),
        {
            if data.len() >= cap {
                return None;
            }
            data.push(data.len() as u64);
        }
    }
    let mut k = 0;
    while k < n
        invariant
            n == p.insts@.len(),
            n < 0x1000,
            k <= n,
            cls@.len() == 256,
            1 <= ncl <= 256,
            d0 == V0 + nv,
            1 <= nv <= super::btenc::MAX_VARS + 3,
            site@.len() == k && dw@.len() == k && ins@.len() == k,
            sitek@.len() <= 1023,
            forall|q: int| 0 <= q < k ==> #[trigger] site@[q] == u32::MAX || site@[q] < 1023,
            forall|q: int| 0 <= q < k ==> (#[trigger] dw@[q]) < 0x1000,
            forall|q: int, j: int| 0 <= q < k && 0 <= j < ins@[q]@.len() ==> (#[trigger] ins@[q]@[j])@.len() == ncl,
            data@.len() <= 0x1000 - 30,
            cap <= 0x1000 - 32,
            d0 + cap + 2 <= 0x1000,
            d0 + data@.len() <= 0x1000,
            forall|u: int| 0 <= u < 256 ==> (#[trigger] cls@[u] as int) < ncl,
            forall|q: int|
                0 <= q < k && #[trigger] tests_ok(*p, p.insts@[q]) ==> sets_of(*p, p.insts@[q], cls@, ncl as int, bail, sets_view(ins@[q])),
            sites_agree(site@, sitek@, k as int),
            marks_order(*p, sitek@, sitek@.len() as int, sitek@.len() as int),
            forall|s: int|
                0 <= s < sitek@.len() ==> !(p.insts@[#[trigger] sitek@[s] as int] is Recurse) && !(
                p.insts@[sitek@[s] as int] is GroupEnd),
        decreases n - k,
    {
        let inst = p.insts[k];
        let mut s = u32::MAX;
        let mut w: u32 = 0;
        let mut sets: Vec<Vec<bool>> = Vec::new();
        let pushes = match inst {
            // A counted group's test's choice point (BT-count) too.
            Inst::Split { .. } | Inst::Repeat { .. } => true,
            Inst::RepeatOne { mode, .. } => !matches!(mode, RepeatMode::Possessive),
            Inst::Verb { .. } => super::btscope::verb_kind_mx(p, k) != 0 || super::btskipn::skip_named_x(p, k),
            _ => false,
        };
        if pushes {
            if sitek.len() >= 1023 {
                return None;
            }
            s = sitek.len() as u32;
            let ghost sitek0 = sitek@;
            sitek.push(k);
            proof {
                // A Split's or a RepeatOne's site: no group's mark.
                assert(sitek@ == sitek0.push(k));
                assert forall|t: int| 0 <= t < sitek@.len() implies !(p.insts@[#[trigger] sitek@[t] as int] is AtomicStart)
                    && !(p.insts@[sitek@[t] as int] is LookStart) && !(p.insts@[sitek@[t] as int] is Recurse) && !(
                    p.insts@[sitek@[t] as int] is GroupEnd) by {
                    if t < sitek0.len() {
                        assert(sitek@[t] == sitek0[t]);
                    }
                }
            }
        }
        match inst {
            Inst::RegSet { value, .. } => {
                if data.len() >= cap {
                    return None;
                }
                w = d0 + data.len() as u32;
                data.push(value as u64);
            },
            Inst::RepeatOne { min, max, mode } => {
                if data.len() >= cap {
                    return None;
                }
                w = d0 + data.len() as u32;
                // A repeated literal's minimum's units (BT-rep-lit).
                data.push(super::btreplit::rlit_min_x(p, k, min));
                // A `\R` repeat's counts past its minimum, `Lazy`'s
                // figure (BT-R-rep, `btnlrep::nlrep_ok`; BT-R-rep-utf,
                // `btnlu2::nlrepw_ok`). So a possessive UTF property
                // repeat's (BT-propw).
                // So a `\X` repeat's (BT-X-rep).
                let dm = if super::btnlrep::nlrep_at_x(p, k) || super::btnlu2::nlrepw_at_x(p, k)
                    || super::btpropwr::pwrep_at_x(p, k) || super::btxgrep::xgrep_at_x(p, k) {
                    RepeatMode::Lazy
                } else {
                    mode
                };
                data.push(rep_data_x(min, max, dm));
            },
            // A counted group's test (BT-count): its minimum, then its
            // maximum (`btsim::count_max`).
            Inst::Repeat { min, max, .. } => {
                if data.len() >= cap {
                    return None;
                }
                w = d0 + data.len() as u32;
                data.push(min as u64);
                data.push(count_max_x(max));
            },
            // A count's increment (BT-count): the count it bails at
            // (`btsim::incr_cap`).
            Inst::RegIncr { .. } => {
                if data.len() >= cap {
                    return None;
                }
                w = d0 + data.len() as u32;
                data.push(INCR_CAP);
            },
            Inst::NullCheck { .. } => {},
            // A recursion's instruction (BT-recurse): its site comes from
            // `btrecurse::rec_sites`.
            Inst::Recurse { .. } | Inst::GroupEnd { .. } => {},
            Inst::Split { .. } | Inst::Jump(_) | Inst::Fail | Inst::Match | Inst::SetStart | Inst::Save(_)
            | Inst::Capture { .. } | Inst::RegSavePos { .. } | Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::AnyNewline | Inst::LiteralAlt { .. } | Inst::BackrefWide { .. } | Inst::AnyWide { .. } | Inst::NlWide | Inst::ExtGrapheme
            | Inst::LookStart { .. } | Inst::LookEnd | Inst::AtomicStart | Inst::AtomicEnd | Inst::Cond { .. } => {},
            // A script run's check (BT-sr): no site, data word or set.
            Inst::ScriptRun { .. } => {},
            // A callout point (BT-callout-nop, #1831): no site, data word
            // or set.
            Inst::Callout(_) => {},
            // A verb (BT-verbs): a cutting one's boundary's instruction, or
            // with none its code (`btsim::vcode`) as a data word.
            Inst::Verb { .. } => {
                // The run with marks' kind (BT-mark part 3): a named
                // cutting verb's is its unnamed kind's.
                let vk = super::btscope::verb_kind_mx(p, k);
                // An `(*ACCEPT)` (BT-accept): the innermost lookaround
                // around it, or itself with none (`btsim::accept_ok`).
                if vk == 0 && accept_x(p, k) {
                    w = encl_x(p, k) as u32;
                } else if vk == 0 && super::btskipn::skip_named_x(p, k) {
                    // BT-skipname: the code of `(*SKIP)` as its data word.
                    if data.len() >= cap {
                        return None;
                    }
                    w = d0 + data.len() as u32;
                    data.push(0x8000_0000_0000_0003u64);
                } else if vk == 0 {
                    return None;
                }
                if 1 <= vk && vk <= 4 {
                    let sc = if ctx.len() == n {
                        super::btscope::vscope_mx(p, ctx, k)
                    } else {
                        -1
                    };
                    if sc >= 0 {
                        w = sc as u32;
                    } else {
                        if data.len() >= cap {
                            return None;
                        }
                        w = d0 + data.len() as u32;
                        data.push(0x8000_0000_0000_0000u64 + vk as u64);
                    }
                }
            },
            Inst::Assert(_) | Inst::WordBoundary { .. } => {
                sets = item_sets_x(p, inst, cls, ncl, bail);
            },
            Inst::PropWide { .. } => {
                if !super::btpropw::pw_tested_x(inst) {
                    return None;
                }
                sets = item_sets_x(p, inst, cls, ncl, bail);
            },
            Inst::AnyNotNewline if super::btcrlf::crlf_item_x(p, k) => {},
            _ => {
                if !item_ok_x(p, inst, true) {
                    return None;
                }
                sets = item_sets_x(p, inst, cls, ncl, bail);
            },
        }
        let ghost site0 = site@;
        site.push(s);
        dw.push(w);
        ins.push(sets);
        proof {
            assert(site@ == site0.push(s));
        }
        k += 1;
    }
    Some((site, sitek, dw, ins, data))
}

/// The groups' marks' sites (BT-group), past [`plan`]'s: each
/// `AtomicStart`'s, then each lookaround's the state model runs as a group
/// (`spec::look_g_at`), whose `LookEnd`'s data word names it. Returns the
/// first mark's site and the first lookaround mark's (`BtLay`'s `m0` and
/// `l0`); `None` past 255 sites. The two passes give [`marks_ok`]'s order
/// by proof ([`marks_order`]): [`plan`]'s sites are no group's mark, the
/// first pass's are the `AtomicStart`s and the second's the `LookStart`s.
fn mark_sites(p: &Program<u8>, site: &mut Vec<u32>, sitek: &mut Vec<usize>, dw: &mut Vec<u32>) -> (r: Option<(u32, u32)>)
    requires
        old(site)@.len() == p.insts@.len() && old(dw)@.len() == p.insts@.len(),
        p.insts@.len() <= 4096,
        old(sitek)@.len() <= 1023,
        forall|k: int| 0 <= k < p.insts@.len() ==> #[trigger] old(site)@[k] == u32::MAX || old(site)@[k] < 1023,
        forall|k: int| 0 <= k < p.insts@.len() ==> (#[trigger] old(dw)@[k]) < 0x1000,
        sites_agree(old(site)@, old(sitek)@, p.insts@.len() as int),
        marks_order(*p, old(sitek)@, old(sitek)@.len() as int, old(sitek)@.len() as int),
    ensures
        final(site)@.len() == p.insts@.len() && final(dw)@.len() == p.insts@.len(),
        final(sitek)@.len() <= 1023,
        forall|k: int| 0 <= k < p.insts@.len() ==> #[trigger] final(site)@[k] == u32::MAX || final(site)@[k] < 1023,
        forall|k: int| 0 <= k < p.insts@.len() ==> (#[trigger] final(dw)@[k]) < 0x1000,
        sites_agree(final(site)@, final(sitek)@, p.insts@.len() as int),
        r matches Some((m0, l0)) ==> marks_order(*p, final(sitek)@, m0 as int, l0 as int),
{
    let n = p.insts.len();
    let mut pass: u32 = 0;
    let mut m0: u32 = 0;
    let mut l0: u32 = 0;
    while pass < 2
        invariant
            n == p.insts@.len(),
            n <= 4096,
            site@.len() == n && dw@.len() == n,
            sitek@.len() <= 1023,
            forall|k: int| 0 <= k < n ==> #[trigger] site@[k] == u32::MAX || site@[k] < 1023,
            forall|k: int| 0 <= k < n ==> (#[trigger] dw@[k]) < 0x1000,
            sites_agree(site@, sitek@, n as int),
            pass <= 2,
            pass == 0 ==> marks_order(*p, sitek@, sitek@.len() as int, sitek@.len() as int),
            pass == 1 ==> marks_order(*p, sitek@, m0 as int, sitek@.len() as int),
            pass == 2 ==> marks_order(*p, sitek@, m0 as int, l0 as int),
        decreases 2 - pass,
    {
        if pass == 0 {
            m0 = sitek.len() as u32;
        } else {
            l0 = sitek.len() as u32;
        }
        let mut k = 0;
        while k < n
            invariant
                n == p.insts@.len(),
                n <= 4096,
                k <= n,
                site@.len() == n && dw@.len() == n,
                sitek@.len() <= 1023,
                forall|q: int| 0 <= q < n ==> #[trigger] site@[q] == u32::MAX || site@[q] < 1023,
                forall|q: int| 0 <= q < n ==> (#[trigger] dw@[q]) < 0x1000,
                sites_agree(site@, sitek@, n as int),
                pass < 2,
                pass == 0 ==> marks_order(*p, sitek@, m0 as int, sitek@.len() as int),
                pass == 1 ==> marks_order(*p, sitek@, m0 as int, l0 as int),
            decreases n - k,
        {
            let mark = if pass == 0 {
                matches!(p.insts[k], Inst::AtomicStart)
            } else {
                // A lookaround run as a group, or an assertion condition
                // (BT-look-cond), or a non-atomic one (BT-napl).
                // BT-vlb: or a variable-length lookbehind. BT-scs: or a
                // scan_substring.
                look_g_x(p, k) || look_c_x(p, k) || super::btnapl::look_n_x(p, k) || super::btvlb::look_v_x(p, k)
                    || super::btscs::scs_at_x(p, k)
            };
            if mark {
                if sitek.len() >= 255 || site[k] != u32::MAX {
                    return None;
                }
                let s = sitek.len() as u32;
                let ghost site0 = site@;
                let ghost sitek0 = sitek@;
                site.set(k, s);
                sitek.push(k);
                proof {
                    assert forall|t: int| 0 <= t < sitek@.len() implies (#[trigger] sitek@[t] as int) < n && site@[sitek@[t] as int]
                        == t as u32 by {
                        if t < sitek0.len() {
                            assert(sitek@[t] == sitek0[t]);
                            assert(sitek0[t] as int != k as int);
                        }
                    }
                    assert forall|q: int| 0 <= q < n implies #[trigger] site@[q] == u32::MAX || ((site@[q] as int)
                        < sitek@.len() && sitek@[site@[q] as int] == q as usize) by {
                        if q != k as int {
                            assert(site@[q] == site0[q]);
                        }
                    }
                    // The first pass's mark is an `AtomicStart`, the
                    // second's a `LookStart` (`spec::look_g_at`).
                    assert(sitek@ == sitek0.push(k));
                    assert(sitek@[sitek0.len() as int] == k);
                    let lim = if pass == 0 { sitek@.len() as int } else { l0 as int };
                    assert forall|t: int| 0 <= t < sitek@.len() implies ((t >= m0 as int) == (
                    p.insts@[#[trigger] sitek@[t] as int] is AtomicStart || p.insts@[sitek@[t] as int] is LookStart)) && ((t
                        >= lim) == (p.insts@[sitek@[t] as int] is LookStart)) by {
                        if t < sitek0.len() {
                            assert(sitek@[t] == sitek0[t]);
                        }
                    }
                }
                if pass == 1 {
                    if let Inst::LookStart { end, .. } = p.insts[k] {
                        if (end as usize) < n {
                            dw.set(end as usize, k as u32);
                        }
                    }
                }
            }
            k += 1;
        }
        pass += 1;
    }
    Some((m0, l0))
}

/// [`marks_ok`], checked: the sites from `m0` on are the groups' starts,
/// from `l0` on the lookarounds'. Only [`check_bt_program`], the tests'
/// oracle, runs it: [`layout_base`] has the order by proof
/// ([`mark_sites`]).
fn marks_ok_x(p: &Program<u8>, l: &BtLayout) -> (r: bool)
    requires
        l.sized(*p),
        forall|s: int| 0 <= s < l.sitek@.len() ==> (#[trigger] l.sitek@[s] as int) < p.insts@.len(),
    ensures
        r ==> marks_ok(*p, l.lay()),
{
    let ghost lay = l.lay();
    let ns = l.sitek.len();
    if !super::btrecurse::recs_ok_x(p, l) {
        return false;
    }
    if l.m0 > l.l0 || l.l0 as usize > ns {
        return false;
    }
    let mut s = 0;
    while s < ns
        invariant
            ns == l.sitek@.len() == nsites(lay),
            ns <= 1023,
            lay == l.lay(),
            s <= ns,
            0 <= lay.m0 <= lay.l0 <= nsites(lay),
            forall|s: int| 0 <= s < l.sitek@.len() ==> (#[trigger] l.sitek@[s] as int) < p.insts@.len(),
            forall|t: int|
                0 <= t < s ==> ((t >= lay.m0) == (p.insts@[#[trigger] lay.sitek[t]] is AtomicStart
                    || p.insts@[lay.sitek[t]] is LookStart)) && ((t >= lay.l0) == (p.insts@[lay.sitek[t]] is LookStart)),
        decreases ns - s,
    {
        let k = l.sitek[s];
        assert(lay.sitek[s as int] == k as int);
        let start = matches!(p.insts[k], Inst::AtomicStart | Inst::LookStart { .. });
        let look = matches!(p.insts[k], Inst::LookStart { .. });
        assert(start == (p.insts@[lay.sitek[s as int]] is AtomicStart || p.insts@[lay.sitek[s as int]] is LookStart));
        assert(look == (p.insts@[lay.sitek[s as int]] is LookStart));
        assert(((s as u32) >= l.m0) == (s as int >= lay.m0));
        assert(((s as u32) >= l.l0) == (s as int >= lay.l0));
        if ((s as u32) >= l.m0) != start || ((s as u32) >= l.l0) != look {
            assert(!marks_ok(*p, lay)) by {
                assert(0 <= s < nsites(lay));
            }
            return false;
        }
        s += 1;
    }
    true
}

/// The sites of the first `k` instructions agree both ways (`plan`'s):
/// each site names an earlier instruction that names it, and each
/// instruction's site, but none, names it.
pub(crate) open spec fn sites_agree(site: Seq<u32>, sitek: Seq<usize>, k: int) -> bool {
    &&& site.len() == k
    &&& forall|s: int| 0 <= s < sitek.len() ==> (#[trigger] sitek[s] as int) < k && site[sitek[s] as int] == s as u32
    &&& forall|q: int|
        0 <= q < k ==> #[trigger] site[q] == u32::MAX || ((site[q] as int) < sitek.len() && sitek[site[q] as int] == q as usize)
}

/// [`marks_ok`] over the sites `sitek` with marks from `m0` on and
/// lookaround marks from `l0` on, before the layout is built
/// ([`plan`]'s with `m0 == l0 == sitek.len()`, [`mark_sites`]').
pub(crate) open spec fn marks_order(p: Program<u8>, sitek: Seq<usize>, m0: int, l0: int) -> bool {
    &&& 0 <= m0 <= l0 <= sitek.len()
    &&& forall|s: int|
        0 <= s < sitek.len() ==> ((s >= m0) == (p.insts@[#[trigger] sitek[s] as int] is AtomicStart
            || p.insts@[sitek[s] as int] is LookStart)) && ((s >= l0) == (p.insts@[sitek[s] as int] is LookStart))
}

/// [`sites_agree`] as the layout's view states it ([`sites_ok_x`]'s).
pub(crate) proof fn lemma_sites_lay(p: Program<u8>, l: &BtLayout)
    requires
        l.sized(p),
        sites_agree(l.site@, l.sitek@, p.insts@.len() as int),
    ensures
        forall|s: int|
            0 <= s < nsites(l.lay()) ==> 0 <= #[trigger] l.lay().sitek[s] < p.insts@.len() && l.lay().site[l.lay().sitek[s]]
                == s,
        forall|k: int|
            0 <= k < p.insts@.len() ==> #[trigger] l.lay().site[k] == -1 || (0 <= l.lay().site[k] < nsites(l.lay())
                && l.lay().sitek[l.lay().site[k]] == k),
{
    let lay = l.lay();
    assert forall|s: int| 0 <= s < nsites(lay) implies 0 <= #[trigger] lay.sitek[s] < p.insts@.len() && lay.site[lay.sitek[s]] == s by {
        assert(lay.sitek[s] == l.sitek@[s] as int);
        let k = l.sitek@[s] as int;
        assert(l.site@[k] == s as u32);
    }
    assert forall|k: int| 0 <= k < p.insts@.len() implies #[trigger] lay.site[k] == -1 || (0 <= lay.site[k] < nsites(lay)
        && lay.sitek[lay.site[k]] == k) by {
        let s = l.site@[k];
        if s != u32::MAX {
            assert(lay.sitek[s as int] == l.sitek@[s as int] as int);
        }
    }
}

/// The layout's sites agree both ways: each site names an instruction
/// that names it, and each instruction's site names it.
pub(crate) fn sites_ok_x(p: &Program<u8>, l: &BtLayout) -> (r: bool)
    requires
        l.sized(*p),
    ensures
        r ==> forall|s: int|
            0 <= s < nsites(l.lay()) ==> 0 <= #[trigger] l.lay().sitek[s] < p.insts@.len() && l.lay().site[l.lay().sitek[s]]
                == s,
        r ==> forall|k: int|
            0 <= k < p.insts@.len() ==> #[trigger] l.lay().site[k] == -1 || (0 <= l.lay().site[k] < nsites(l.lay())
                && l.lay().sitek[l.lay().site[k]] == k),
{
    let ghost lay = l.lay();
    let n = p.insts.len();
    let ns = l.sitek.len();
    let mut s = 0;
    while s < ns
        invariant
            l.sized(*p),
            lay == l.lay(),
            n == p.insts@.len(),
            ns == l.sitek@.len(),
            s <= ns,
            forall|t: int| 0 <= t < s ==> 0 <= #[trigger] lay.sitek[t] < n && lay.site[lay.sitek[t]] == t,
        decreases ns - s,
    {
        let k = l.sitek[s];
        if k >= n || l.site[k] as usize != s {
            return false;
        }
        assert(lay.sitek[s as int] == k as int);
        assert(lay.site[k as int] == s as int);
        s += 1;
    }
    let mut k = 0;
    while k < n
        invariant
            l.sized(*p),
            lay == l.lay(),
            n == p.insts@.len(),
            ns == l.sitek@.len(),
            k <= n,
            forall|q: int|
                0 <= q < k ==> #[trigger] lay.site[q] == -1 || (0 <= lay.site[q] < nsites(lay) && lay.sitek[lay.site[q]]
                    == q),
        decreases n - k,
    {
        let s = l.site[k];
        if s != u32::MAX && ((s as usize) >= ns || l.sitek[s as usize] != k) {
            return false;
        }
        assert(lay.site[k as int] == if s == u32::MAX { -1int } else { s as int });
        k += 1;
    }
    true
}

/// [`place_x`]'s templates' lengths: a layout that differs from `a` only
/// in its places has each template [`tmpl_len`] long, `a`'s lengths. On a
/// prover of its own, so that `place_x` does not carry the templates
/// (BT-ref-iU's longer caseless template took `place_x` past its rlimit).
#[verifier::spinoff_prover]
proof fn lemma_place_tmpl_len(p: Program<u8>, a: BtLay, b: BtLay)
    requires
        b == (BtLay { heads: b.heads, back: b.back, res: b.res, ..a }),
        1 <= b.ncl <= 256,
        0 <= nv(b),
        forall|q: int| 0 <= q < p.insts@.len() ==> #[trigger] inst_ok(p, b, q),
    ensures
        forall|q: int| 0 <= q < p.insts@.len() ==> #[trigger] tmpl(p, b, q).len() == tmpl_len(p, a, q),
{
    assert forall|q: int| 0 <= q < p.insts@.len() implies #[trigger] tmpl(p, b, q).len() == tmpl_len(p, a, q) by {
        lemma_tmpl_len(p, b, q);
        super::btrecurse::lemma_len_same(p, a, b);
        super::btnarrow::lemma_ibail_eq(p, b, a, q);
        assert(tmpl_len(p, b, q) == tmpl_len(p, a, q));
    }
}

/// Each template's length, and from them the heads, the backtrack
/// routine's place and the resume templates', set in `l`: `false` when
/// the code would pass `MAX_WORDS`. The lengths are computed from the
/// layout's sizes ([`tmpl_len`], [`back_len`], [`resume_len`]), so the
/// places are where the templates built with them land.
#[verifier::spinoff_prover]
pub(crate) fn place_x(p: &Program<u8>, l: &mut BtLayout) -> (r: bool)
    requires
        old(l).sized(*p),
        old(l).skip@.len() == 0 || old(l).skip@.len() == old(l).ncl,
        p.captures <= super::btenc::MAX_CAPS,
        forall|q: int| 0 <= q < p.insts@.len() ==> #[trigger] inst_ok(*p, old(l).lay(), q),
        sites_agree(old(l).site@, old(l).sitek@, p.insts@.len() as int),
    ensures
        r ==> final(l).sized(*p),
        r ==> final(l).heads@[0] == 10,
        r ==> forall|q: int| 0 <= q < p.insts@.len() ==> #[trigger] inst_ok(*p, final(l).lay(), q),
        r ==> forall|q: int|
            0 <= q < p.insts@.len() - 1 ==> #[trigger] final(l).lay().heads[q + 1] == final(l).lay().heads[q] + tmpl(
                *p,
                final(l).lay(),
                q,
            ).len(),
        r ==> final(l).lay().back == final(l).lay().heads[p.insts@.len() - 1] + tmpl(
            *p,
            final(l).lay(),
            p.insts@.len() - 1,
        ).len(),
        r ==> forall|q: int|
            0 <= q < p.insts@.len() && #[trigger] final(l).lay().site[q] != -1 ==> final(l).lay().res[final(l).lay().site[q]]
                == res_at(*p, final(l).lay(), q),
        r ==> res_at(*p, final(l).lay(), p.insts@.len() as int) <= MAX_WORDS,
        final(l).cls@ == old(l).cls@,
        final(l).ncl == old(l).ncl,
        final(l).bail == old(l).bail,
        final(l).data@ == old(l).data@,
        final(l).nslots == old(l).nslots,
        final(l).nregs == old(l).nregs,
        final(l).mark == old(l).mark,
        final(l).rec == old(l).rec,
        final(l).scs == old(l).scs,
        final(l).fb == old(l).fb,
        final(l).ub == old(l).ub,
        final(l).skip@ == old(l).skip@,
        final(l).site@ == old(l).site@,
        final(l).chg@ == old(l).chg@,
        final(l).pre@ == old(l).pre@,
        final(l).sitek@ == old(l).sitek@,
        final(l).vec == old(l).vec,
        final(l).vlo == old(l).vlo,
        final(l).vspan == old(l).vspan,
        final(l).vec2 == old(l).vec2,
        final(l).vlo2 == old(l).vlo2,
        final(l).vspan2 == old(l).vspan2,
        final(l).m0 == old(l).m0,
        final(l).l0 == old(l).l0,
        final(l).c0 == old(l).c0,
        final(l).e0 == old(l).e0,
        final(l).ctx@ == old(l).ctx@,
        final(l).verbs == old(l).verbs,
        final(l).dw@ == old(l).dw@,
        final(l).fold@ == old(l).fold@,
        final(l).lay().sitek == old(l).lay().sitek,
        // BT-napl: the flag.
        final(l).napl == old(l).napl,
{
    // The lengths are `tmpl_len_x`'s and `lemma_place_tmpl_len`'s: this
    // proof does not unfold them (BT-ref-iU beside BT-accept took it past
    // its rlimit).
    hide(tmpl_len);
    // Nor whether the program recurses, which only a verb's resume length
    // reads (headroom, BT-link S2: open, its quantifier took this past its
    // rlimit).
    hide(crate::vm::spec::no_recurse);
    // Nor the resume and backtrack routine's lengths, which `res_at`
    // unfolds at each site (`resume_len_x`, `back_len_x` and
    // `lemma_resume_len_back` give what this reads; headroom, BT-link S2).
    hide(resume_len);
    hide(back_len);
    let ghost lay0 = l.lay();
    let n = p.insts.len();
    let ns = l.sitek.len();
    let mut heads: Vec<usize> = Vec::new();
    let mut at: usize = 10;
    let mut k = 0;
    while k < n
        invariant
            l.sized(*p),
            l.lay() == lay0,
            n == p.insts@.len(),
            forall|q: int| 0 <= q < n ==> #[trigger] inst_ok(*p, lay0, q),
            k <= n,
            heads@.len() == k,
            at <= MAX_WORDS,
            k == 0 ==> at == 10,
            k > 0 ==> heads@[0] == 10,
            k > 0 ==> at == heads@[k - 1] + tmpl_len(*p, lay0, k - 1),
            p.captures <= super::btenc::MAX_CAPS,
            forall|q: int| 0 <= q < k ==> (#[trigger] heads@[q]) <= MAX_WORDS,
            forall|q: int| 0 <= q && q + 1 < k ==> #[trigger] heads@[q + 1] == heads@[q] + tmpl_len(*p, lay0, q),
        decreases n - k,
    {
        heads.push(at);
        let t = tmpl_len_x(p, l, k);
        if t > MAX_WORDS - at {
            return false;
        }
        at += t;
        k += 1;
    }
    let back = at;
    let b = back_len_x(l);
    if b > MAX_WORDS - at {
        return false;
    }
    at += b;
    let mut res: Vec<usize> = Vec::new();
    while res.len() < ns
        invariant
            res@.len() <= ns,
            forall|s: int| 0 <= s < res@.len() ==> (#[trigger] res@[s]) <= MAX_WORDS,
        decreases ns - res@.len(),
    {
        res.push(0);
    }
    let ghost lay1 = BtLay { back: back as int, ..lay0 };
    assert(back_len(lay1) == back_len(lay0)) by {
        reveal(back_len);
    }
    let mut k = 0;
    while k < n
        invariant
            lay1 == (BtLay { back: back as int, ..lay0 }),
            l.sized(*p),
            l.lay() == lay0,
            n == p.insts@.len(),
            forall|q: int| 0 <= q < n ==> #[trigger] inst_ok(*p, lay0, q),
            sites_agree(l.site@, l.sitek@, n as int),
            res@.len() == ns == l.sitek@.len() == l.res@.len(),
            k <= n,
            at <= MAX_WORDS,
            at == res_at(*p, lay1, k as int),
            forall|s: int| 0 <= s < res@.len() ==> (#[trigger] res@[s]) <= MAX_WORDS,
            forall|q: int|
                0 <= q < k && #[trigger] lay0.site[q] != -1 ==> res@[lay0.site[q]] as int == res_at(*p, lay1, q),
        decreases n - k,
    {
        let s = l.site[k];
        assert(lay0.site[k as int] == if s == u32::MAX { -1int } else { s as int });
        if s != u32::MAX {
            if s as usize >= ns {
                return false;
            }
            let ghost r0 = res@;
            res.set(s as usize, at);
            proof {
                assert forall|q: int| 0 <= q < k + 1 && #[trigger] lay0.site[q] != -1 implies res@[lay0.site[q]] as int
                    == res_at(*p, lay1, q) by {
                    if q < k {
                        assert(lay0.site[q] != s as int) by {
                            assert(l.sitek@[s as int] == k);
                            assert(l.sitek@[l.site@[q] as int] == q as usize);
                        }
                    }
                }
            }
            let t = resume_len_x(p, l, k);
            if t > MAX_WORDS - at {
                return false;
            }
            at += t;
        }
        proof {
            lemma_resume_len_back(*p, lay0, back as int, k as int);
            assert(lay1.site == lay0.site);
            assert(res_at(*p, lay1, k + 1) == res_at(*p, lay1, k as int) + if lay1.site[k as int] != -1 {
                resume_len(*p, lay1, k as int)
            } else {
                0int
            });
        }
        k += 1;
    }
    l.heads = heads;
    l.back = back;
    l.res = res;
    let ghost lay = l.lay();
    assert forall|q: int| 0 <= q < n implies #[trigger] inst_ok(*p, lay, q) by {
        assert(inst_ok(*p, lay0, q));
        lemma_inst_ok_places(*p, lay0, lay, q);
    }
    proof {
        assert(lay == (BtLay { heads: lay.heads, back: lay.back, res: lay.res, ..lay0 }));
        lemma_place_tmpl_len(*p, lay0, lay);
        assert forall|q: int| 0 <= q && q + 1 < n implies #[trigger] lay.heads[q + 1] == lay.heads[q] + tmpl(*p, lay, q).len() by {
            assert(lay.heads[q + 1] == heads@[q + 1] as int);
            assert(lay.heads[q] == heads@[q] as int);
        }
        assert(lay.heads[n - 1] == heads@[n - 1] as int);
        assert forall|q: int| 0 <= q <= n implies #[trigger] res_at(*p, lay, q) == res_at(*p, lay1, q) by {
            lemma_res_at_same(*p, lay, lay1, q);
        }
        assert forall|q: int| 0 <= q < n && #[trigger] lay.site[q] != -1 implies lay.res[lay.site[q]] == res_at(*p, lay, q) by {
            assert(lay.site[q] == lay0.site[q]);
            assert(lay.res[lay.site[q]] == res@[lay.site[q]] as int);
        }
    }
    true
}

/// [`res_at`] reads the layout's sizes and its backtrack routine's place,
/// not the other places.
proof fn lemma_res_at_same(p: Program<u8>, a: BtLay, b: BtLay, k: int)
    requires
        a.back == b.back,
        a.site == b.site,
        a.sitek == b.sitek,
        a.ins == b.ins,
        a.ncl == b.ncl,
        a.bail == b.bail,
        a.nslots == b.nslots,
        a.nregs == b.nregs,
        a.skip == b.skip,
        a.vec == b.vec,
        a.vec2 == b.vec2,
        a.res.len() == b.res.len(),
        a.ctx == b.ctx,
        // BT-vlb: a `LookEnd`'s site's resume reads the data words.
        a.dw == b.dw,
        // BT-mark: the variables.
        a.mark == b.mark,
        // BT-link: the call link's words.
        a.rec == b.rec,
        // BT-scs: the entry's stub (`btsim::stub_len`).
        a.scs == b.scs,
    ensures
        res_at(p, a, k) == res_at(p, b, k),
    decreases k,
{
    if k > 0 {
        lemma_res_at_same(p, a, b, k - 1);
    }
}

// ---- Template lengths, from the layout's sizes ----

/// The words of the unit tests `j..` of a local item's class sets.
pub(crate) open spec fn units_len(sets: Seq<Seq<bool>>, j: int, n: int, bb: bool) -> int
    decreases sets.len() - j,
{
    if j >= sets.len() || j < 0 {
        0
    } else {
        ut_len(sets[j], n, bb) + units_len(sets, j + 1, n, bb)
    }
}

/// [`units_insns`]' words are [`units_len`].
proof fn lemma_units_len(q: int, sets: Seq<Seq<bool>>, j: int, n: int, bb: bool, fail: int)
    requires
        0 <= n,
    ensures
        units_insns(q, sets, j, n, bb, fail).len() == units_len(sets, j, n, bb),
    decreases sets.len() - j,
{
    if 0 <= j < sets.len() {
        super::btrep::lemma_ut_len(q, sets[j], n, bb, fail);
        let t = ut_insns(q, sets[j], n, bb, fail);
        lemma_units_len(q + t.len(), sets, j + 1, n, bb, fail);
    }
}

/// The words of instruction `k`'s template ([`tmpl`]), from the layout's
/// sizes: none of its places.
pub(crate) open spec fn tmpl_len(p: Program<u8>, l: BtLay, k: int) -> int {
    let push = push_len(l);
    chg_len(l.chg[k]) + match p.insts@[k] {
        Inst::Split { first, .. } => push + if first as int != k + 1 {
            1int
        } else {
            0int
        },
        Inst::Jump(t) => if t as int != k + 1 {
            1int
        } else {
            0int
        },
        Inst::Fail => 1,
        // A callout point (BT-callout-nop, #1831): no words.
        Inst::Callout(_) => 0,
        Inst::Match => 18,
        Inst::Capture { .. } => 11,
        Inst::RegSet { .. } => 6,
        Inst::SetStart | Inst::Save(_) | Inst::RegSavePos { .. } => 5,
        // A `\R` repeat (BT-R-rep).
        Inst::RepeatOne { mode, .. } if p.insts@[k + 1] is AnyNewline => super::btnlrep::nlrep_len(l, mode, super::btnl::nl_uni(p)),
        // A repeat of the view's UTF `\R` (BT-R-rep-utf).
        Inst::RepeatOne { mode, .. } if p.insts@[k + 1] is NlWide => super::btnlu2::nlrepv_len(l, mode, super::btnl::nl_uni(p)),
        // A `\X` repeat (BT-X-rep).
        Inst::RepeatOne { mode, .. } if p.insts@[k + 1] is ExtGrapheme => super::btxgrep::xgrep_len(l, mode),
        // A repeated literal (BT-rep-lit).
        Inst::RepeatOne { mode, .. } if super::btreplit::rlit_at(p, k) => super::btreplit::rlit_len(l, mode, super::btreplit::rlit_lit(p, k).len() as int),
        // A possessive UTF property repeat (BT-propw).
        Inst::RepeatOne { .. } if super::btpropwr::pwrep_at(p, k) => super::btpropwr::pwr_len(l.ins[k + 1][0], l.ncl, super::btpropwr::pwrep_set(p, k)),
        Inst::RepeatOne { mode, .. } => {
            let ln = ut_len(l.ins[k + 1][0], l.ncl, l.bail) + pkw(l.ncl, l.bail, peeks(p.insts@[k + 1], l.bail));
            if mode == RepeatMode::Lazy {
                7 + ln + push
            } else if mode == RepeatMode::Greedy {
                11 + ln + push
            } else {
                10 + ln
            }
        },
        Inst::Backref { caseless, .. } => if caseless {
            refi_len(unset_ok(p), l.bail)
        } else {
            ref_len(super::btsim::ref_u(l, unset_ok(p)), l.bail)
        },
        Inst::BackrefList { list, caseless } => if caseless {
            super::btreflisti::reflisti_len(ref_groups(p, list).len() as int, unset_ok(p), l.bail)
        } else {
            reflist_len(ref_groups(p, list).len() as int, super::btsim::ref_u(l, unset_ok(p)), l.bail)
        },
        Inst::Assert(a) => anchor_len(a, l.ins[k][0], l.ncl, l.bail),
        Inst::WordBoundary { .. } => wb_len(l.ins[k][0], l.ncl, l.bail),
        Inst::LookStart { look, .. } => if look1_part(p, k) {
            look_len(look, l.ins[k + 1], l.ncl, l.bail, super::btlookn::look1_wide(p, k))
        } else if super::btnapl::own_n(p, l, k) {
            super::btnapl::end_len(p, l, k)
        } else {
            group_len(p, l, k)
        },
        Inst::LookEnd => if look1_part(p, k) {
            1
        } else if super::btnapl::own_n(p, l, k) {
            super::btnapl::end_len(p, l, k)
        } else {
            group_len(p, l, k)
        },
        Inst::Verb { .. } => if crate::vm::spec::accept_at(p, k) {
            acc_len(p, l, k)
        } else {
            // BT-mark part 3: a mark-setting verb's store first;
            // BT-recurse-then: the link's load before the push.
            super::btsim::mark_len(p, k) + super::btsim::rk(l) + 1 + push_len(l)
        },
        // A condition on the capture state (BT-cond), or on the innermost
        // recursion (BT-cond-R).
        Inst::Cond { cond, .. } => if crate::vm::spec::cond_r_inst(p.insts@[k]) {
            super::btsim::condr_len(super::btsim::condr_calls(p, cond).len() as int)
        } else {
            cond_len(cond_groups(p, cond).len() as int)
        },
        // A counted group's test, an empty-iteration check and a count's
        // increment (BT-count).
        Inst::Repeat { .. } | Inst::NullCheck { .. } => count_len(p.insts@[k], l),
        Inst::RegIncr { .. } => 10,
        // A call and a called group's end (BT-recurse).
        Inst::Recurse { .. } => super::btrecurse::call_len(l),
        Inst::GroupEnd { group } => super::btrecurse::end_len(p, l, group),
        // A script run's check (BT-sr).
        Inst::ScriptRun { .. } => if l.bail { 13 } else { 7 },
        Inst::AtomicStart | Inst::AtomicEnd => if super::btnapl::own_n(p, l, k) {
            super::btnapl::end_len(p, l, k)
        } else {
            group_len(p, l, k)
        },
        // A lone `\R` (BT-R).
        Inst::AnyNewline => super::btnl::nl_len(super::btnl::nl_uni(p)),
        // The native view's `LiteralAlt` (BT-wide).
        Inst::LiteralAlt { first, count } => super::btwide::lalt_len(p.literals@, first, count),
        Inst::BackrefWide { .. } => super::btrefw::refw_blen(p, k),
        Inst::AnyWide { nl } => super::btwany::wany_n_len(nl, p.newline),
        Inst::NlWide => super::btnlu::nlw_len(super::btnlu::nlw_uni(p)),
        Inst::PropWide { .. } => super::btpropw::pw_blen(p, l, k),
        Inst::ExtGrapheme => super::btxg::xg_len(l.bail),
        Inst::AnyNotNewline if super::btcrlf::crlf_at(p) => super::btcrlf::crlf_len(),
        _ => units_len(l.ins[k], 0, l.ncl, super::btnarrow::ibail(p, l, k)) + pk_len(p.insts@[k], l.bail),
    }
}

/// The words of a group's start or end ([`group_insns`], BT-group).
pub(crate) open spec fn group_len(p: Program<u8>, l: BtLay, k: int) -> int {
    // BT-link S2: a recursion layout's link load before a mark's push
    // (one word), and its reload past an end's scan (two).
    let r = super::btsim::rk(l);
    match p.insts@[k] {
        Inst::AtomicEnd => 10 + 2 * r,
        Inst::LookStart { look, .. } => if look.kind is Behind {
            // BT-lbu-c: with the wide guard (`btsim::gwide`).
            if super::btsim::gwide(l, look.kind->Behind_max) {
                12 + super::btlookn::wguard_len(look.kind->Behind_max as int, l.ncl) + r + push_len(l)
            } else {
                12 + r + push_len(l)
            }
        } else {
            1 + r + push_len(l)
        },
        Inst::LookEnd => if p.insts@[l.dw[k]] matches Inst::LookStart { cond_no, .. } && cond_no is Some {
            15 + 2 * r
        } else if p.insts@[l.dw[k]] matches Inst::LookStart { look, .. } && look.negated {
            10 + 2 * r
        } else {
            13 + 2 * r
        },
        _ => 1 + r + push_len(l),
    }
}

/// [`group_insns`]' words are [`group_len`].
pub(crate) proof fn lemma_group_len(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        0 <= nv(l),
        0 <= l.ncl,
    ensures
        p.insts@[k] is AtomicStart || p.insts@[k] is AtomicEnd || p.insts@[k] is LookStart || p.insts@[k] is LookEnd
            ==> group_insns(p, l, k, q).len() == group_len(p, l, k),
{
    if p.insts@[k] matches Inst::LookStart { look, .. } && (look.kind matches LookKind::Behind { max, .. }
        && super::btsim::gwide(l, max)) {
        // BT-lbu-c: the wide guard's words.
        lemma_group_len_w(p, l, k, q);
    } else {
        lemma_snap_len(0, nv(l));
        let r = super::btsim::rk(l);
        assert(push_insns(q + r, l.site[k], l).len() == push_len(l));
        assert(push_insns(q + 6 + r, l.site[k], l).len() == push_len(l));
        assert(super::btsim::lk_ld(l).len() == r);
        assert(super::btsim::lk_rl(l).len() == 2 * r);
    }
}

/// [`lemma_group_len`] for a lookbehind group's start with the wide guard
/// (BT-lbu-c, `btsim::gwide`).
#[verifier::spinoff_prover]
proof fn lemma_group_len_w(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        0 <= nv(l),
        0 <= l.ncl,
        p.insts@[k] matches Inst::LookStart { look, .. } && (look.kind matches LookKind::Behind { max, .. }
            && super::btsim::gwide(l, max)),
    ensures
        group_insns(p, l, k, q).len() == group_len(p, l, k),
{
    reveal(super::btsim::gwide_insns);
    lemma_snap_len(0, nv(l));
    let max = p.insts@[k]->LookStart_look.kind->Behind_max;
    let no = super::btsim::gno(p, l, k);
    let w = super::btlookn::wguard_len(max as int, l.ncl);
    super::btlookn::lemma_wguard(q + 6, max, l.ncl, no);
    let r = super::btsim::rk(l);
    assert(push_insns(q + 6 + w + r, l.site[k], l).len() == push_len(l));
    assert(super::btsim::lk_ld(l).len() == r);
}

/// The words after a local item's unit tests ([`pk_insns`]): a peek's 7, or
/// none.
pub(crate) open spec fn pk_len(inst: Inst, bb: bool) -> int {
    if peeks(inst, bb) {
        5
    } else {
        0
    }
}

/// [`pk_insns`]' words are [`pk_len`].
pub(crate) proof fn lemma_pk_len(inst: Inst, q: int, n: int, bb: bool)
    requires
        0 <= n,
    ensures
        pk_insns(inst, q, n, bb).len() == pk_len(inst, bb),
{
}

/// [`tmpl`]'s words are [`tmpl_len`].
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_tmpl_len(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        1 <= l.ncl <= 256,
        0 <= nv(l),
        inst_ok(p, l, k),
    ensures
        tmpl(p, l, k).len() == tmpl_len(p, l, k),
{
    match p.insts@[k] {
        // A `\R` repeat (BT-R-rep).
        Inst::RepeatOne { .. } if p.insts@[k + 1] is AnyNewline => super::btnlrep::lemma_tmpl_len_nlrep(p, l, k),
        // A repeat of the view's UTF `\R` (BT-R-rep-utf).
        Inst::RepeatOne { .. } if p.insts@[k + 1] is NlWide => super::btnlu2::lemma_tmpl_len_nlrepw(p, l, k),
        // A `\X` repeat (BT-X-rep).
        Inst::RepeatOne { .. } if p.insts@[k + 1] is ExtGrapheme => super::btxgrep::lemma_tmpl_len_xgrep(p, l, k),
        // A repeated literal (BT-rep-lit).
        Inst::RepeatOne { .. } if super::btreplit::rlit_at(p, k) => super::btreplit::lemma_tmpl_len_rlit(p, l, k),
        // A possessive UTF property repeat (BT-propw).
        Inst::RepeatOne { .. } if super::btpropwr::pwrep_at(p, k) => super::btpropwr::lemma_tmpl_len_pwr(p, l, k),
        Inst::RepeatOne { .. } => lemma_tmpl_len_rep(p, l, k),
        Inst::Assert(_) | Inst::WordBoundary { .. } => lemma_tmpl_len_look(p, l, k),
        Inst::LookStart { .. } | Inst::LookEnd => {
            reveal(tmpl);
            if look1_part(p, k) {
                super::btlook::lemma_look_len(p, l, k, l.heads[k] + chg_len(l.chg[k]));
            } else {
                super::btnapl::lemma_end_len(p, l, k, l.heads[k] + chg_len(l.chg[k]));
                lemma_group_len(p, l, k, l.heads[k] + chg_len(l.chg[k]));
            }
        },
        Inst::AtomicStart | Inst::AtomicEnd => {
            reveal(tmpl);
            super::btnapl::lemma_end_len(p, l, k, l.heads[k] + chg_len(l.chg[k]));
            lemma_group_len(p, l, k, l.heads[k] + chg_len(l.chg[k]));
        },
        Inst::Verb { .. } => {
            reveal(tmpl);
            lemma_snap_len(0, nv(l));
            if crate::vm::spec::accept_at(p, k) {
                let q = l.heads[k] + chg_len(l.chg[k]);
                super::btsim::lemma_acc_rec_len(q, l, l.heads[super::btsim::acc_tgt(p, l)]);
                assert(super::btsim::accept_insns(p, l, k, q).len() == acc_len(p, l, k));
            } else {
                let q = l.heads[k] + chg_len(l.chg[k]);
                super::btsim::lemma_verb_insns(p, l, k, q);
            }
        },
        Inst::Cond { cond, no } => {
            reveal(tmpl);
            let q = l.heads[k] + chg_len(l.chg[k]);
            if crate::vm::spec::cond_r_inst(p.insts@[k]) {
                super::btsim::lemma_condr_len(p, l, k, q);
            } else {
                let gs = cond_groups(p, cond);
                super::btcond::lemma_clist_len(q, gs, 0, q + cond_len(gs.len() as int), l.heads[no as int]);
            }
        },
        Inst::Repeat { .. } | Inst::NullCheck { .. } | Inst::RegIncr { .. } => lemma_tmpl_len_count(p, l, k),
        Inst::Recurse { .. } | Inst::GroupEnd { .. } => {
            reveal(tmpl);
            reveal(inst_ok);
            super::btrecurse::lemma_rec_len(p, l, k, l.heads[k] + chg_len(l.chg[k]));
        },
        Inst::ScriptRun { reg } => {
            reveal(tmpl);
            super::btsr::lemma_sr_len(l.heads[k] + chg_len(l.chg[k]), l, reg as int);
            super::btsru::lemma_sru_len(l.heads[k] + chg_len(l.chg[k]), l, reg as int);
        },
        Inst::Split { .. } | Inst::Jump(_) | Inst::Fail | Inst::Match | Inst::SetStart | Inst::Save(_)
        | Inst::Capture { .. } | Inst::RegSavePos { .. } | Inst::RegSet { .. } | Inst::Callout(_) => lemma_tmpl_len_ctl(p, l, k),
        Inst::Backref { .. } => lemma_tmpl_len_ref(p, l, k),
        Inst::BackrefList { .. } => lemma_tmpl_len_reflist(p, l, k),
        Inst::AnyNewline => super::btnl::lemma_tmpl_len_nl(p, l, k),
        Inst::LiteralAlt { .. } => super::btwide::lemma_tmpl_len_lalt(p, l, k),
        Inst::BackrefWide { .. } => super::btrefw::lemma_tmpl_len_refw(p, l, k),
        Inst::AnyWide { .. } => super::btwany::lemma_tmpl_len_wany(p, l, k),
        Inst::NlWide => super::btnlu::lemma_tmpl_len_nlw(p, l, k),
        Inst::PropWide { .. } => super::btpropw::lemma_tmpl_len_pw(p, l, k),
        Inst::ExtGrapheme => super::btxg::lemma_tmpl_len_xg(p, l, k),
        Inst::AnyNotNewline if super::btcrlf::crlf_at(p) => super::btcrlf::lemma_tmpl_len_crlf(p, l, k),
        _ => lemma_tmpl_len_rest(p, l, k),
    }
}

/// [`lemma_tmpl_len`] for a duplicate-name reference (BT-reflist).
#[verifier::spinoff_prover]
proof fn lemma_tmpl_len_reflist(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is BackrefList,
    ensures
        tmpl(p, l, k).len() == tmpl_len(p, l, k),
{
    reveal(tmpl);
    let q = l.heads[k] + chg_len(l.chg[k]);
    super::btref::lemma_reflist_len(q, l, ref_groups(p, p.insts@[k]->BackrefList_list), unset_ok(p));
    super::btreflisti::lemma_reflisti_len(q, l, ref_groups(p, p.insts@[k]->BackrefList_list), unset_ok(p));
}

/// [`lemma_tmpl_len`] for a repeat.
#[verifier::spinoff_prover]
proof fn lemma_tmpl_len_rep(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is RepeatOne,
        !(p.insts@[k + 1] is AnyNewline),
        !(p.insts@[k + 1] is NlWide),
        !(p.insts@[k + 1] is ExtGrapheme),
        !super::btreplit::rlit_at(p, k),
        !super::btpropwr::pwrep_at(p, k),
        1 <= l.ncl <= 256,
        0 <= nv(l),
        inst_ok(p, l, k),
    ensures
        tmpl(p, l, k).len() == tmpl_len(p, l, k),
{
    reveal(tmpl);
    reveal(inst_ok);
    lemma_snap_len(0, nv(l));
    let q = l.heads[k] + chg_len(l.chg[k]);
    match p.insts@[k] {
        Inst::RepeatOne { mode, .. } => {
            let ins = l.ins[k + 1][0];
            let pk = peeks(p.insts@[k + 1], l.bail);
            let u = ut_len(ins, l.ncl, l.bail);
            if mode == RepeatMode::Lazy {
                super::btrep::lemma_ut_len(q + 2, ins, l.ncl, l.bail, l.back);
                super::btcert::lemma_pk_tail_len(q + 4 + u, l.ncl, l.bail, pk);
            } else {
                let done = q + 5 + u + pkw(l.ncl, l.bail, pk);
                super::btrep::lemma_ut_len(q + 3, ins, l.ncl, l.bail, done);
                super::btcert::lemma_pk_tail_len(q + 5 + u, l.ncl, l.bail, pk);
            }
        },
        _ => {},
    }
}

/// [`lemma_tmpl_len`] for an anchor or a word boundary.
#[verifier::spinoff_prover]
proof fn lemma_tmpl_len_look(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is Assert || p.insts@[k] is WordBoundary,
        1 <= l.ncl <= 256,
        0 <= nv(l),
    ensures
        tmpl(p, l, k).len() == tmpl_len(p, l, k),
{
    reveal(tmpl);
    let q = l.heads[k] + chg_len(l.chg[k]);
    match p.insts@[k] {
        Inst::Assert(a) => super::btanchor::lemma_anchor_len(q, l, l.ins[k][0], a),
        Inst::WordBoundary { negated } => super::btanchor::lemma_wb_len(q, l, l.ins[k][0], negated),
        _ => {},
    }
}

/// [`lemma_tmpl_len`] for every other instruction.
#[verifier::spinoff_prover]
proof fn lemma_tmpl_len_rest(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        super::btcert::local_inst(p.insts@[k]),
        !super::btcrlf::crlf_inst(p, p.insts@[k]),
        1 <= l.ncl <= 256,
        0 <= nv(l),
        inst_ok(p, l, k),
    ensures
        tmpl(p, l, k).len() == tmpl_len(p, l, k),
{
    reveal(tmpl);
    reveal(inst_ok);
    let q = l.heads[k] + chg_len(l.chg[k]);
    let bb = super::btnarrow::ibail(p, l, k);
    lemma_units_len(q, l.ins[k], 0, l.ncl, bb, l.back);
    lemma_pk_len(p.insts@[k], q + units_insns(q, l.ins[k], 0, l.ncl, bb, l.back).len(), l.ncl, l.bail);
}

/// [`lemma_tmpl_len`] for a control, match or state item (split from
/// [`lemma_tmpl_len_rest`] for its rlimit, BT-cond; a backreference's is
/// [`lemma_tmpl_len_ref`]).
#[verifier::spinoff_prover]
proof fn lemma_tmpl_len_ctl(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is Split || p.insts@[k] is Jump || p.insts@[k] is Fail || p.insts@[k] is Match || p.insts@[k] is SetStart
            || p.insts@[k] is Save || p.insts@[k] is Capture || p.insts@[k] is RegSavePos || p.insts@[k] is RegSet
            || p.insts@[k] is Callout,
        1 <= l.ncl <= 256,
        0 <= nv(l),
        inst_ok(p, l, k),
    ensures
        tmpl(p, l, k).len() == tmpl_len(p, l, k),
{
    reveal(tmpl);
    reveal(inst_ok);
    lemma_snap_len(0, nv(l));
}

/// [`lemma_tmpl_len`] for a backreference (split from
/// [`lemma_tmpl_len_ctl`], whose share the longer caseless template
/// raised).
#[verifier::spinoff_prover]
proof fn lemma_tmpl_len_ref(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is Backref,
    ensures
        tmpl(p, l, k).len() == tmpl_len(p, l, k),
{
    reveal(tmpl);
    let q = l.heads[k] + chg_len(l.chg[k]);
    match p.insts@[k] {
        Inst::Backref { group, caseless } => if caseless {
            lemma_refi_len(q, l, group as int, unset_ok(p));
        },
        _ => {},
    }
}

/// [`refi_insns`]' words are [`refi_len`].
proof fn lemma_refi_len(q: int, l: BtLay, g: int, unset: bool)
    ensures
        refi_insns(q, l, g, unset).len() == refi_len(unset, l.bail),
{
    let lp = q + 6 + if unset {
        4int
    } else {
        0int
    };
    assert(refi_loop_insns(lp, l).len() == 17 + super::btsim::rliw(l.bail));
}

/// [`lemma_tmpl_len`] for a counted group's test, an empty-iteration
/// check or a count's increment (BT-count).
#[verifier::spinoff_prover]
proof fn lemma_tmpl_len_count(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is Repeat || p.insts@[k] is NullCheck || p.insts@[k] is RegIncr,
        0 <= nv(l),
    ensures
        tmpl(p, l, k).len() == tmpl_len(p, l, k),
{
    reveal(tmpl);
    lemma_snap_len(0, nv(l));
}

/// The words of the resume template of the site at instruction `k`
/// ([`resume_insns`]), from the layout's sizes.
pub(crate) open spec fn resume_len(p: Program<u8>, l: BtLay, k: int) -> int {
    match p.insts@[k] {
        Inst::Split { .. } | Inst::Repeat { .. } => 1,
        // A call's or a return's mark (BT-recurse): a charged step back,
        // the call link restored first (BT-link).
        Inst::Recurse { .. } | Inst::GroupEnd { .. } => 5,
        // A `\R` repeat (BT-R-rep).
        Inst::RepeatOne { .. } if p.insts@[k + 1] is AnyNewline => super::btnlrep::nlrep_res_len(l),
        // A repeat of the view's UTF `\R` (BT-R-rep-utf).
        Inst::RepeatOne { .. } if p.insts@[k + 1] is NlWide => super::btnlu2::nlrepw_res_len(l),
        // A `\X` repeat (BT-X-rep).
        Inst::RepeatOne { .. } if p.insts@[k + 1] is ExtGrapheme => super::btxgrep::xgrep_res_len(p, l, k),
        // A repeated literal (BT-rep-lit).
        Inst::RepeatOne { .. } if super::btreplit::rlit_at(p, k) => super::btreplit::rlit_res_len(l, super::btreplit::rlit_lit(p, k).len() as int),
        // A closed marker's frame (BT-napl, `btnapl::closed_res_insns`).
        Inst::LookEnd | Inst::Match => super::btnapl::lres_len(p, l, k),
        Inst::RepeatOne { max, mode, .. } => {
            let ln = ut_len(l.ins[k + 1][0], l.ncl, l.bail) + pkw(l.ncl, l.bail, peeks(p.insts@[k + 1], l.bail));
            if mode == RepeatMode::Lazy {
                4 + ln + (if max != u32::MAX {
                    2int
                } else {
                    0int
                }) + push_len(l)
            } else {
                8 + push_len(l)
            }
        },
        // A group's mark (BT-group, `mark_res_insns`).
        // A verb's frame (BT-verbs, `verb_res_insns`).
        Inst::Verb { .. } => {
            let vk = crate::vm::spec::verb_kind_m(p, k);
            if crate::vm::spec::skip_named(p, k) is Some {
                // BT-skipname (`btskipn::skipn_res_insns`).
                super::btskipn::skipn_res_len(p, l, k)
            } else if vk == Some(VerbKind::Branch) || vk == Some(VerbKind::GroupEnd) || vk == Some(VerbKind::Mark) {
                3
            } else if super::btscope::vscope_m(p, l.ctx, k) >= 0 {
                // BT-recurse-then: the link's reload (`btsim::lk_rl`).
                14 + 2 * super::btsim::rk(l)
            } else if !crate::vm::spec::no_recurse(p) {
                // BT-recurse-v (`btsim::vrec_insns`).
                if vk == Some(VerbKind::Skip) {
                    31
                } else {
                    30
                }
            } else if vk == Some(VerbKind::Skip) {
                6
            } else {
                5
            }
        },
        Inst::AtomicStart => 3,
        Inst::LookStart { look, cond_no, .. } => if look.negated || cond_no is Some {
            1
        } else {
            3
        },
        _ => 0,
    }
}

/// [`resume_len`] does not read the backtrack routine's place, on a
/// prover of its own for [`place_x`]'s loop (BT-recurse-v).
proof fn lemma_resume_len_back(p: Program<u8>, l0: BtLay, back: int, k: int)
    ensures
        resume_len(p, BtLay { back, ..l0 }, k) == resume_len(p, l0, k),
{
}

/// A verb's resume template's words ([`verb_res_insns`]) are
/// [`resume_len`]'s, for a verb that is not a `(*SKIP:NAME)`.
#[verifier::spinoff_prover]
proof fn lemma_verb_res_len(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= nv(l),
        p.insts@[k] is Verb,
        crate::vm::spec::skip_named(p, k) is None,
    ensures
        verb_res_insns(p, l, k, q).len() == resume_len(p, l, k),
{
    lemma_snap_len(0, nv(l));
}

/// [`resume_insns`]' words are [`resume_len`]. On a prover of its own
/// (BT-grp-ur, #2149: 38.2% of its rlimit in the module's process after
/// `vm::bt::utf_looks`' change on 215e6bed; 14.4% here on 5dcd1cbb,
/// where main's shared process gives it 17.3%).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_resume_len(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= nv(l),
        0 <= l.ncl,
    ensures
        resume_insns(p, l, k).len() == resume_len(p, l, k),
{
    // A verb's frame's, on a prover of its own (BT-recurse-then, #2423:
    // its scoped arm's link reload took this lemma from 47% to 71% of
    // its rlimit).
    hide(verb_res_insns);
    reveal(resume_insns);
    if p.insts@[k] is Verb && crate::vm::spec::skip_named(p, k) is None {
        lemma_verb_res_len(p, l, k, l.res[l.site[k]]);
    }
    lemma_snap_len(0, nv(l));
    // BT-napl, BT-vlb: a `LookEnd`'s site's.
    super::btnapl::lemma_lres_len(p, l, k, l.res[l.site[k]]);
    let q = l.res[l.site[k]] + 2;
    // A `\R` repeat (BT-R-rep).
    super::btnlrep::lemma_nlrep_res_len(l.res[l.site[k]], l, k);
    // A repeat of the view's UTF `\R` (BT-R-rep-utf).
    super::btnlu2::lemma_nlrepw_res_len(l.res[l.site[k]], l, k);
    // A `\X` repeat (BT-X-rep).
    super::btxgrep::lemma_xgrep_res_len(p, l.res[l.site[k]], l, k);
    // A repeated literal (BT-rep-lit).
    super::btreplit::lemma_rlit_res_len(l.res[l.site[k]], l, k, super::btreplit::rlit_lit(p, k).len() as int);
    super::btskipn::lemma_skipn_res_len(p, l, k, l.res[l.site[k]]);
    if p.insts@[k] is RepeatOne {
        super::btrep::lemma_ut_len(q + 1, l.ins[k + 1][0], l.ncl, l.bail, l.back);
        let u = ut_len(l.ins[k + 1][0], l.ncl, l.bail);
        super::btcert::lemma_pk_tail_len(q + 1 + u, l.ncl, l.bail, peeks(p.insts@[k + 1], l.bail));
    }
}

/// The words of the backtrack routine ([`back_insns`]), from the
/// layout's sizes.
pub(crate) open spec fn back_len(l: BtLay) -> int {
    26 + 2 * nv(l) + disp_len(l) + stub_len(l) + skip_len(l) + super::btsim::sread_len(l) + l.nslots + l.nregs
        + super::btsim::mk(l)
}

/// Appends [`stub_insns`] at `sp` to `out`, `nq` the next start.
fn stub_b(out: &mut Ops, sp: usize, nq: usize, l: &BtLayout)
    requires
        sp < 0x1000_2000,
        sp as int == stub_pc(l.lay()),
        nq as int == next_pc(l.lay()),
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + stub_insns(sp as int, l.lay()),
{
    let ghost start = old(out)@;
    if super::btscs::scs_flag(l) {
        // BT-scs: the x12 stub, then the next start's guard.
        let to = if l.skip.len() == 0 {
            10
        } else {
            nq + 10
        };
        super::btscs::x12_stub_b(out, sp, to);
        super::btscs::scs_guard_b(out, sp + 7);
    } else if l.skip.len() > 0 || l.rec {
        let to = if l.skip.len() == 0 {
            10
        } else {
            nq + 10
        };
        out.push(Op::LoadBlk { t: 8, k: 0 });
        out.push(Op::LoadBlk { t: 13, k: 1 });
        if l.rec && l.skip.len() == 0 {
            // BT-link S2: a call's charge and the link's zero
            // (`btsim::lz_insns`), back to the first template.
            out.push(Op::ChargeCalls { imm: 1 });
            out.push(bc_x(sp + 3, Cond::Lo, 4));
            out.push(Op::LoadBlk { t: 11, k: super::btenc::B_ZERO });
            out.push(Op::StoreBlk { t: 11, k: blink_x(l) });
            out.push(b_to_x(sp + 6, to));
        } else if l.rec {
            // BT-link S2: the link's zero (`btsim::lz_insns`).
            out.push(Op::LoadBlk { t: 11, k: super::btenc::B_ZERO });
            out.push(Op::StoreBlk { t: 11, k: blink_x(l) });
            out.push(b_to_x(sp + 4, to));
        } else {
            out.push(b_to_x(sp + 2, to));
        }
    }
    assert(out@ =~= start + stub_insns(sp as int, l.lay()));
}

/// [`back_insns`]' words are [`back_len`].
pub(crate) proof fn lemma_back_len(l: BtLay)
    requires
        0 <= l.nslots,
        0 <= l.nregs,
        0 <= l.ncl,
    ensures
        back_insns(l).len() == back_len(l),
{
    reveal(back_insns);
    let dq = l.back + 10 + 2 * nv(l);
    super::btrun::lemma_restore_len(0, nv(l));
    super::btrun::lemma_disp_len(dq, l);
    let q = next_pc(l);
    if l.skip.len() > 0 {
        super::btskip::lemma_skip_len(q + 10, l);
    }
    super::btscs::lemma_x12_stub_len(stub_pc(l), super::btsim::stub_to(l));
    assert(super::btsim::sread_insns(q + 10 + skip_len(l), l).len() == super::btsim::sread_len(l));
}

/// Where the resume templates of the sites at instructions `k..` start:
/// past the backtrack routine and the earlier sites' templates, in
/// instruction order.
pub(crate) open spec fn res_at(p: Program<u8>, l: BtLay, k: int) -> int
    decreases k,
{
    if k <= 0 {
        l.back + back_len(l)
    } else {
        res_at(p, l, k - 1) + if l.site[k - 1] != -1 {
            resume_len(p, l, k - 1)
        } else {
            0int
        }
    }
}

/// [`ut_len`], computed.
fn ut_len_c(ins: &Vec<bool>, n: u32, bb: bool) -> (r: usize)
    requires
        n <= ins@.len(),
        1 <= n <= 256,
    ensures
        r as int == ut_len(ins@, n as int, bb),
        r <= 520,
{
    reveal(ut_insns);
    let k = count_true(ins, n);
    proof {
        super::btrun::lemma_count_split(ins@, 0, n as int);
    }
    if k >= n {
        return 3;
    }
    let take = k <= n - k;
    assert(take == takes(ins@, n as int));
    let m = if take {
        k
    } else {
        n - k
    };
    let b = bk_x(bb) as u32;
    proof {
        let h = 4 + b;
        let ok = h + 2 * m + if take {
            1int
        } else {
            0int
        };
        super::btrun::lemma_chain_len(h, ins@, take, 0, n as int, if take {
            ok
        } else {
            0
        });
    }
    (5 + b + 2 * m + if take {
        1
    } else {
        0
    }) as usize
}

/// [`units_len`] of `sets` from 0, computed.
fn units_len_c(sets: &Vec<Vec<bool>>, n: u32, bb: bool) -> (r: usize)
    requires
        sets@.len() <= 64,
        1 <= n <= 256,
        forall|q: int| 0 <= q < sets@.len() ==> (#[trigger] sets@[q])@.len() == n,
    ensures
        r as int == units_len(sets_view(*sets), 0, n as int, bb),
        r <= 520 * 64,
{
    let mut j = sets.len();
    let mut acc: usize = 0;
    while j > 0
        invariant
            j <= sets@.len() <= 64,
            1 <= n <= 256,
            forall|q: int| 0 <= q < sets@.len() ==> (#[trigger] sets@[q])@.len() == n,
            acc as int == units_len(sets_view(*sets), j as int, n as int, bb),
            acc <= 520 * (sets@.len() - j),
        decreases j,
    {
        j -= 1;
        assert(sets_view(*sets)[j as int] == sets@[j as int]@);
        acc += ut_len_c(&sets[j], n, bb);
    }
    acc
}

/// A backreference's template's words ([`ref_len`], or [`refi_len`] for a
/// caseless one), computed.
fn ref_len_x(p: &Program<u8>, l: &BtLayout, caseless: bool) -> (r: usize)
    ensures
        r as int == if caseless {
            refi_len(unset_ok(*p), l.lay().bail)
        } else {
            ref_len(super::btsim::ref_u(l.lay(), unset_ok(*p)), l.lay().bail)
        },
{
    let unset = p.compile_options & crate::options::MATCH_UNSET_BACKREF != 0;
    if caseless {
        (if unset {
            27
        } else {
            23
        }) + if l.bail {
            15
        } else {
            0
        }
    } else {
        (if unset || l.scs {
            27
        } else {
            23
        }) + if l.bail {
            3
        } else {
            0
        }
    }
}

/// [`tmpl_len`], computed.
#[verifier::spinoff_prover]
fn tmpl_len_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        forall|q: int| 0 <= q < p.insts@.len() ==> #[trigger] inst_ok(*p, l.lay(), q),
    ensures
        r as int == tmpl_len(*p, l.lay(), k as int),
        r <= 0x10000,
{
    // A condition's (BT-cond), on its own: its arm in this function's
    // context took it to 86% of its rlimit.
    if let Inst::Cond { cond, .. } = p.insts[k] {
        return cond_tmpl_len_x(p, l, k, cond);
    }
    // A counted group's (BT-count), on its own too.
    if matches!(p.insts[k], Inst::Repeat { .. } | Inst::NullCheck { .. } | Inst::RegIncr { .. }) {
        return count_tmpl_len_x(p, l, k);
    }
    // A call's and a called group's end's (BT-recurse): the head's
    // charge, then its words.
    if matches!(p.insts[k], Inst::Recurse { .. } | Inst::GroupEnd { .. }) {
        return rec_tmpl_len_x(p, l, k);
    }
    // A lone `\R`'s (BT-R).
    if matches!(p.insts[k], Inst::AnyNewline) {
        return super::btnl::nl_tmpl_len_x(p, l, k);
    }
    // A `\R` repeat's (BT-R-rep).
    if super::btnlrep::nlrep_at_x(p, k) {
        return super::btnlrep::nlrep_tmpl_len_x(p, l, k);
    }
    // A repeat of the view's UTF `\R`'s (BT-R-rep-utf).
    if super::btnlu2::nlrepw_at_x(p, k) {
        return super::btnlu2::nlrepw_tmpl_len_x(p, l, k);
    }
    // A `\X` repeat's (BT-X-rep).
    if super::btxgrep::xgrep_at_x(p, k) {
        return super::btxgrep::xgrep_tmpl_len_x(p, l, k);
    }
    // A repeated literal's (BT-rep-lit).
    if super::btreplit::rlit_at_x(p, k) {
        return super::btreplit::rlit_tmpl_len_x(p, l, k);
    }
    // A possessive UTF property repeat's (BT-propw).
    if super::btpropwr::pwrep_at_x(p, k) {
        proof {
            super::btpropwr::lemma_pwrep_ok_of(*p, l.lay(), k as int);
        }
        return super::btpropwr::pwrep_tmpl_len_x(p, l, k);
    }
    // The native view's `LiteralAlt`'s (BT-wide).
    if matches!(p.insts[k], Inst::LiteralAlt { .. }) {
        return super::btwide::lalt_tmpl_len_x(p, l, k);
    }
    if matches!(p.insts[k], Inst::BackrefWide { .. }) {
        return super::btrefw::refw_tmpl_len_x(p, l, k);
    }
    if matches!(p.insts[k], Inst::AnyWide { .. }) {
        return super::btwany::wany_tmpl_len_x(p, l, k);
    }
    if matches!(p.insts[k], Inst::NlWide) {
        return super::btnlu::nlw_tmpl_len_x(p, l, k);
    }
    if matches!(p.insts[k], Inst::PropWide { .. }) {
        return super::btpropw::pw_tmpl_len_x(p, l, k);
    }
    if matches!(p.insts[k], Inst::ExtGrapheme) {
        return super::btxg::xg_tmpl_len_x(p, l, k);
    }
    if super::btcrlf::crlf_item_x(p, k) {
        return super::btcrlf::crlf_tmpl_len_x(p, l, k);
    }
    // A duplicate-name reference's (BT-reflist), on its own.
    if matches!(p.insts[k], Inst::BackrefList { .. }) {
        return reflist_tmpl_len_x(p, l, k);
    }
    // A script run's check's (BT-sr).
    if matches!(p.insts[k], Inst::ScriptRun { .. }) {
        return sr_tmpl_len_x(p, l, k);
    }
    // A backreference's, an anchor's, a lookaround's, a verb's and an
    // atomic group's, on their own.
    if matches!(
        p.insts[k],
        Inst::Backref { .. } | Inst::Assert(_) | Inst::WordBoundary { .. } | Inst::LookStart { .. } | Inst::LookEnd
            | Inst::Verb { .. } | Inst::AtomicStart | Inst::AtomicEnd
    ) {
        return look_tmpl_len_x(p, l, k);
    }
    reveal(inst_ok);
    let ghost lay = l.lay();
    assert(lay.chg[k as int] == l.chg@[k as int] as int);
    assert(inst_ok(*p, lay, k as int));
    assert(l.ins@.len() == p.insts@.len());
    let c: usize = if l.chg[k] > 0 {
        2
    } else {
        0
    };
    let push = 11 + 2 * (nv_x(l) as usize);
    let b: usize = match p.insts[k] {
        Inst::Split { first, .. } => push + if first as usize != k + 1 {
            1
        } else {
            0
        },
        Inst::Jump(t) => if t as usize != k + 1 {
            1
        } else {
            0
        },
        Inst::Fail => 1,
        // A callout point (BT-callout-nop, #1831): no words.
        Inst::Callout(_) => 0,
        Inst::Match => 18,
        Inst::Capture { .. } => 11,
        Inst::RegSet { .. } => 6,
        Inst::SetStart | Inst::Save(_) | Inst::RegSavePos { .. } => 5,
        Inst::RepeatOne { mode, .. } => {
            assert(inst_ok(*p, lay, k as int));
            assert(inst_ok(*p, lay, k + 1));
            assert(lay.ins[k + 1] == sets_view(l.ins@[k + 1]));
            assert(l.ins@[k + 1]@.len() == 1);
            let pk = peeks_x(p, l.bail, k + 1);
            let ln = ut_len_c(&l.ins[k + 1][0], l.ncl, l.bail) + pkw_x(l.ncl, l.bail, pk);
            match mode {
                RepeatMode::Lazy => 7 + ln + push,
                RepeatMode::Greedy => 11 + ln + push,
                RepeatMode::Possessive => 10 + ln,
            }
        },
        _ => {
            assert(lay.ins[k as int] == sets_view(l.ins@[k as int]));
            let acc = units_len_c(&l.ins[k], l.ncl, super::btnarrow::ibail_x(p, l.bail, k));
            acc + if l.bail && matches!(p.insts[k], Inst::Any | Inst::AnyNotNewline) {
                5
            } else {
                0
            }
        },
    };
    c + b
}

/// [`tmpl_len`] of a backreference, an anchor, a lookaround's part, a
/// verb or an atomic group's part at `k`, on its own (BT-recurse: the
/// recursion's arms took [`tmpl_len_x`] past its rlimit).
#[verifier::spinoff_prover]
fn look_tmpl_len_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        forall|q: int| 0 <= q < p.insts@.len() ==> #[trigger] inst_ok(*p, l.lay(), q),
        p.insts@[k as int] is Backref || p.insts@[k as int] is Assert || p.insts@[k as int] is WordBoundary
            || p.insts@[k as int] is LookStart || p.insts@[k as int] is LookEnd || p.insts@[k as int] is Verb
            || p.insts@[k as int] is AtomicStart || p.insts@[k as int] is AtomicEnd,
    ensures
        r as int == tmpl_len(*p, l.lay(), k as int),
        r <= 0x10000,
{
    reveal(inst_ok);
    let ghost lay = l.lay();
    assert(lay.chg[k as int] == l.chg@[k as int] as int);
    assert(inst_ok(*p, lay, k as int));
    assert(l.ins@.len() == p.insts@.len());
    let c: usize = if l.chg[k] > 0 {
        2
    } else {
        0
    };
    let b: usize = match p.insts[k] {
        Inst::Backref { caseless, .. } => ref_len_x(p, l, caseless),
        Inst::Assert(a) => {
            assert(lay.ins[k as int] == sets_view(l.ins@[k as int]));
            assert(l.ins@[k as int]@.len() == 1);
            anchor_len_x(a, &l.ins[k][0], l.ncl, l.bail)
        },
        Inst::WordBoundary { .. } => {
            assert(lay.ins[k as int] == sets_view(l.ins@[k as int]));
            assert(l.ins@[k as int]@.len() == 1);
            let cl = cls_len_x(&l.ins[k][0], l.ncl) + bk_x(l.bail);
            3 + (5 + cl) + 2 * (4 + cl)
        },
        Inst::LookStart { .. } if !look1_x(p, k) => if super::btnapl::own_n_x(p, l, k) {
            super::btnapl::end_len_x(p, l, k)
        } else {
            group_len_x(p, l, k)
        },
        Inst::LookEnd if !(k >= 2 && look1_x(p, k - 2)) => if super::btnapl::own_n_x(p, l, k) {
            super::btnapl::end_len_x(p, l, k)
        } else {
            group_len_x(p, l, k)
        },
        Inst::Verb { .. } => if accept_x(p, k) {
            acc_len_x(p, l, k)
        } else if super::btscope::mark_name_x(p, k) {
            // BT-mark part 3: the mark's store (`btsim::mark_len`);
            // BT-recurse-then: the link's load (`btsim::lk_ld`).
            19 + rk_x(l) + 2 * (nv_x(l) as usize)
        } else {
            12 + rk_x(l) + 2 * (nv_x(l) as usize)
        },
        Inst::AtomicStart | Inst::AtomicEnd => if super::btnapl::own_n_x(p, l, k) {
            super::btnapl::end_len_x(p, l, k)
        } else {
            group_len_x(p, l, k)
        },
        Inst::LookStart { look, .. } => {
            assert(inst_ok(*p, lay, k + 1));
            assert(lay.ins[k + 1] == sets_view(l.ins@[k + 1]));
            let at: usize = match look.kind {
                LookKind::Behind { max, .. } => if l.bail && super::btlookn::look1_wide_x(p, k) {
                    // The wide guard (BT-look1-un): at most `LOOKN_MAX` unit tests.
                    let g = gset_x(l.ncl);
                    let u = ut_len_c(&g, l.ncl, true);
                    assert(max <= 32 && u <= 520);
                    assert((max as int) * (u as int) <= 32 * 520) by (nonlinear_arith)
                        requires
                            max <= 32,
                            u <= 520,
                    ;
                    6 + (max as usize) * u
                } else if l.bail {
                    let g = gset_x(l.ncl);
                    6 + ut_len_c(&g, l.ncl, true)
                } else {
                    4
                },
                _ => 1,
            };
            at + units_len_c(&l.ins[k + 1], l.ncl, l.bail) + 1
        },
        _ => 1,
    };
    c + b
}

/// [`tmpl_len`] of the duplicate-name reference at `k` (BT-reflist): its
/// charge, then its words ([`reflist_len`]).
fn reflist_tmpl_len_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        inst_ok(*p, l.lay(), k as int),
        p.insts@[k as int] is BackrefList,
    ensures
        r as int == tmpl_len(*p, l.lay(), k as int),
        r <= 0x10000,
{
    let ghost lay = l.lay();
    assert(lay.chg[k as int] == l.chg@[k as int] as int);
    proof {
        reveal(inst_ok);
    }
    let c: usize = if l.chg[k] > 0 {
        2
    } else {
        0
    };
    c + reflist_len_x(p, l, k)
}

/// [`tmpl_len`] of the counted group's test, the empty-iteration check
/// or the count's increment at `k` (BT-count): its charge, then its
/// words ([`count_len`]; ten for an increment).
fn count_tmpl_len_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is Repeat || p.insts@[k as int] is NullCheck || p.insts@[k as int] is RegIncr,
    ensures
        r as int == tmpl_len(*p, l.lay(), k as int),
        r <= 0x10000,
{
    let ghost lay = l.lay();
    assert(lay.chg[k as int] == l.chg@[k as int] as int);
    let c: usize = if l.chg[k] > 0 {
        2
    } else {
        0
    };
    let push = 11 + 2 * (nv_x(l) as usize);
    let b: usize = match p.insts[k] {
        Inst::Repeat { greedy, .. } => 7 + push + if greedy {
            0
        } else {
            1
        },
        Inst::NullCheck { .. } => 3,
        _ => 10,
    };
    c + b
}

/// [`tmpl_len`] of the script run's check at `k` (BT-sr): its charge,
/// then its seven words.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn sr_tmpl_len_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is ScriptRun,
    ensures
        r as int == tmpl_len(*p, l.lay(), k as int),
        r <= 0x10000,
{
    let ghost lay = l.lay();
    assert(lay.chg[k as int] == l.chg@[k as int] as int);
    let c: usize = if l.chg[k] > 0 {
        2
    } else {
        0
    };
    c + if l.bail { 13 } else { 7 }
}

/// [`tmpl_len`] of the call or the called group's end at `k`
/// (BT-recurse): its charge, then its words.
#[verifier::spinoff_prover]
fn rec_tmpl_len_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is Recurse || p.insts@[k as int] is GroupEnd,
        forall|q: int| 0 <= q < p.insts@.len() ==> #[trigger] inst_ok(*p, l.lay(), q),
    ensures
        r as int == tmpl_len(*p, l.lay(), k as int),
        r <= 0x10000,
{
    let ghost lay = l.lay();
    assert(lay.chg[k as int] == l.chg@[k as int] as int);
    assert(inst_ok(*p, lay, k as int));
    reveal(inst_ok);
    let c: usize = if l.chg[k] > 0 {
        2
    } else {
        0
    };
    match p.insts[k] {
        Inst::GroupEnd { group } => c + super::btrecurse::rec_end_len_x(p, l, group),
        _ => c + super::btrecurse::rec_call_len_x(l),
    }
}

/// [`tmpl_len`] of the condition at `k` (BT-cond): its charge, then six
/// words a group.
fn cond_tmpl_len_x(p: &Program<u8>, l: &BtLayout, k: usize, cond: Condition) -> (r: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] matches Inst::Cond { cond: c, .. } && c == cond,
        inst_ok(*p, l.lay(), k as int),
    ensures
        r as int == tmpl_len(*p, l.lay(), k as int),
        r <= 0x10000,
{
    proof {
        reveal(inst_ok);
    }
    let ghost lay = l.lay();
    assert(lay.chg[k as int] == l.chg@[k as int] as int);
    let c: usize = if l.chg[k] > 0 {
        2
    } else {
        0
    };
    // A recursion condition's (BT-cond-R): at most 63 calls (`condr_ok`).
    if matches!(cond, Condition::Recursion | Condition::RecursionGroup(_) | Condition::RecursionList(_)) {
        let cs = super::btcondr::condr_calls_x(p, cond);
        return c + 12 + 2 * cs.len();
    }
    c + 6 * cond_count_x(p, cond)
}

/// [`group_len`], computed (BT-group).
pub(crate) fn group_len_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        inst_ok(*p, l.lay(), k as int),
        p.insts@[k as int] is AtomicStart || p.insts@[k as int] is AtomicEnd || ((p.insts@[k as int] is LookStart
            || p.insts@[k as int] is LookEnd) && !look1_part(*p, k as int)),
        p.insts@[k as int] is LookStart || !super::btnapl::own_n(*p, l.lay(), k as int),
    ensures
        r as int == group_len(*p, l.lay(), k as int),
        // BT-lbu-c: the wide guard takes a lookbehind group past 0x1000;
        // without the bail class there is none (BT-napl's starts).
        r <= 0x8000,
        !l.lay().bail ==> r <= 0x1000,
{
    let ghost lay = l.lay();
    proof {
        reveal(inst_ok);
    }
    assert(group_ok(*p, lay, k as int) || super::btnapl::start_ok(*p, lay, k as int));
    // BT-link S2: the link's load with each push, its reload with each
    // end.
    let r = rk_x(l);
    let push = 11 + 2 * (nv_x(l) as usize) + r;
    match p.insts[k] {
        Inst::LookStart { look, .. } => match look.kind {
            LookKind::Behind { max, .. } => if l.bail && max > 0 {
                // BT-lbu-c: the wide guard, at most `LOOKN_MAX` unit tests.
                let g = gset_x(l.ncl);
                let u = ut_len_c(&g, l.ncl, true);
                proof {
                    super::btlookn::lemma_wguard(0, max, l.ncl as int, 0);
                }
                assert(max <= 32 && u <= 520);
                assert((max as int) * (u as int) <= 32 * 520) by (nonlinear_arith)
                    requires
                        max <= 32,
                        u <= 520,
                ;
                12 + 2 + (max as usize) * u + push
            } else {
                12 + push
            },
            _ => 1 + push,
        },
        Inst::LookEnd => {
            let j = l.dw[k] as usize;
            assert(lay.dw[k as int] == j as int);
            let (neg, cnd) = match p.insts[j] {
                Inst::LookStart { look, cond_no, .. } => (look.negated, cond_no.is_some()),
                _ => (false, false),
            };
            if cnd {
                15 + 2 * r
            } else if neg {
                10 + 2 * r
            } else {
                13 + 2 * r
            }
        },
        Inst::AtomicEnd => 10 + 2 * r,
        _ => 1 + push,
    }
}

/// [`resume_len`], computed.
fn resume_len_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        forall|q: int| 0 <= q < p.insts@.len() ==> #[trigger] inst_ok(*p, l.lay(), q),
        // A site's: no `(*ACCEPT)`'s (BT-accept).
        l.site@[k as int] != u32::MAX,
    ensures
        r as int == resume_len(*p, l.lay(), k as int),
        r <= 0x1000,
{
    // A `\R` repeat's (BT-R-rep).
    if super::btnlrep::nlrep_at_x(p, k) {
        return super::btnlrep::nlrep_res_len_x(p, l, k);
    }
    // A repeat of the view's UTF `\R`'s (BT-R-rep-utf).
    if super::btnlu2::nlrepw_at_x(p, k) {
        return super::btnlu2::nlrepw_res_len_x(p, l, k);
    }
    // A `\X` repeat's (BT-X-rep).
    if super::btxgrep::xgrep_at_x(p, k) {
        return super::btxgrep::xgrep_res_len_x(p, l, k);
    }
    // A repeated literal's (BT-rep-lit).
    if super::btreplit::rlit_at_x(p, k) {
        return super::btreplit::rlit_res_len_x(p, l, k);
    }
    reveal(inst_ok);
    let ghost lay = l.lay();
    assert(inst_ok(*p, lay, k as int));
    assert(l.ins@.len() == p.insts@.len());
    let push = 11 + 2 * (nv_x(l) as usize);
    match p.insts[k] {
        Inst::Split { .. } | Inst::Repeat { .. } => 1,
        // A call's or a return's mark (BT-recurse): a charged step back,
        // the call link restored first (BT-link).
        Inst::Recurse { .. } | Inst::GroupEnd { .. } => 5,
        // A closed marker's frame (BT-napl, `btnapl::closed_res_insns`).
        Inst::LookEnd | Inst::Match => super::btnapl::lres_len_x(p, l, k),
        Inst::RepeatOne { max, mode, .. } => {
            assert(inst_ok(*p, lay, k + 1));
            assert(item_ok(*p, p.insts@[k + 1], false));
            assert(sets_ok(*p, lay, p.insts@[k + 1], lay.ins[k + 1]));
            assert(lay.ins[k + 1] == sets_view(l.ins@[k + 1]));
            assert(l.ins@[k + 1]@.len() == 1);
            if matches!(mode, RepeatMode::Lazy) {
                let pk = peeks_x(p, l.bail, k + 1);
                let ln = ut_len_c(&l.ins[k + 1][0], l.ncl, l.bail) + pkw_x(l.ncl, l.bail, pk);
                4 + ln + (if max != u32::MAX {
                    2
                } else {
                    0
                }) + push
            } else {
                8 + push
            }
        },
        // A verb's frame (BT-verbs, `verb_res_insns`).
        Inst::Verb { .. } => {
            if super::btskipn::skip_named_x(p, k) {
                // BT-skipname (`btskipn::skipn_res_insns`).
                return super::btskipn::skipn_res_len_x(p, l, k);
            }
            assert(verb_ok(*p, lay, k as int));
            let vk = super::btscope::verb_kind_mx(p, k);
            if vk == 5 || vk == 6 || vk == 7 {
                3
            } else if super::btscope::vscope_mx(p, &l.ctx, k) >= 0 {
                // BT-recurse-then: the link's reload (`btsim::lk_rl`).
                14 + 2 * rk_x(l)
            } else if super::btrecurse::has_rec_x(p) {
                // BT-recurse-v (`btsim::vrec_insns`).
                if vk == 3 {
                    31
                } else {
                    30
                }
            } else if vk == 3 {
                6
            } else {
                5
            }
        },
        Inst::AtomicStart => 3,
        Inst::LookStart { look, cond_no, .. } => if look.negated || cond_no.is_some() {
            1
        } else {
            3
        },
        _ => 0,
    }
}

/// [`back_len`], computed. On a prover of its own (headroom, BT-link S2).
#[verifier::spinoff_prover]
fn back_len_x(l: &BtLayout) -> (r: usize)
    requires
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        l.res@.len() == l.sitek@.len() <= 1023,
        l.skip@.len() == 0 || l.skip@.len() == l.ncl,
        1 <= l.ncl <= 256,
    ensures
        r as int == back_len(l.lay()),
        r <= 0x2000,
{
    // `back_len` and the layout's view are opaque here: what this
    // computes is `back_len`, by `lemma_back_len_x`, on a prover of its own
    // (rlimit headroom, #2308).
    hide(back_len);
    hide(BtLayout::lay);
    proof {
        lemma_back_len_x(l);
    }
    let nv = nv_x(l) as usize;
    let skip = if l.skip.len() == 0 {
        0
    } else {
        let n = l.ncl;
        let k = count_true(&l.skip, n);
        let take = k <= n - k;
        let m = if take {
            k
        } else {
            n - k
        };
        (11 + 2 * m + if take {
            0
        } else {
            1
        }) as usize + if l.vec {
            if l.vec2 {
                19
            } else {
                15
            }
        } else {
            0
        } + 3
    };
    let sread: usize = if l.bail && l.skip.len() == 0 {
        7
    } else {
        0
    };
    // BT-mark part 3: the next start unsets the mark too.
    let mk: usize = if l.mark {
        1
    } else {
        0
    };
    // BT-scs: the x12 stub and the next start's guard in place of the
    // skip's stub (`btsim::stub_len`).
    // BT-link S2: a recursion layout's stub, with the link's zero
    // (`btsim::lz_insns`).
    let stub: usize = if !super::btscs::scs_flag(l) {
        if !l.rec {
            0
        } else if l.skip.len() == 0 {
            7
        } else {
            2
        }
    } else if l.skip.len() == 0 {
        9
    } else {
        6
    };
    let dl: usize = if l.sitek.len() <= DISP_CHAIN_MAX {
        2 * l.sitek.len()
    } else {
        4 * l.sitek.len() + 1
    };
    26 + 2 * nv + dl + skip + sread + l.nslots as usize + l.nregs as usize + stub + mk
}

/// [`back_len`] in [`back_len_x`]'s terms: the layout's fields, the
/// variables (`nv`), the classes the skip takes counted
/// (`count_eq`), the scs flag; and its bound.
#[verifier::spinoff_prover]
proof fn lemma_back_len_x(l: &BtLayout)
    requires
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        l.sitek@.len() <= 1023,
        l.skip@.len() == 0 || l.skip@.len() == l.ncl,
        1 <= l.ncl <= 256,
    ensures
        ({
            let n = l.ncl as int;
            let k = count_eq(l.skip@, true, 0, n);
            let take = k <= n - k;
            let m = if take {
                k
            } else {
                n - k
            };
            let skip = if l.skip@.len() == 0 {
                0
            } else {
                11 + 2 * m + (if take {
                    0int
                } else {
                    1int
                }) + (if l.vec {
                    if l.vec2 {
                        19int
                    } else {
                        15int
                    }
                } else {
                    0int
                }) + 3
            };
            let sread = if l.bail && l.skip@.len() == 0 {
                7int
            } else {
                0int
            };
            let mk = if l.mark {
                1int
            } else {
                0int
            };
            let stub = if !l.lay().scs {
                if !l.rec {
                    0int
                } else if l.skip@.len() == 0 {
                    7int
                } else {
                    2int
                }
            } else if l.skip@.len() == 0 {
                9int
            } else {
                6int
            };
            back_len(l.lay()) == 26 + 2 * nv(l.lay()) + (if l.sitek@.len() <= DISP_CHAIN_MAX as int {
                2 * l.sitek@.len()
            } else {
                4 * l.sitek@.len() + 1
            }) as int + skip + sread + l.nslots + l.nregs
                + stub + mk
        }),
        back_len(l.lay()) <= 0x2000,
{
    let n = l.ncl as int;
    super::btrun::lemma_count_split(l.skip@, 0, n);
}

/// The layout's charges are `btenc::charges`' blocks, and its calls
/// charged ahead `pre_x`'s ([`charges_ok`]).
proof fn lemma_charges_ok(p: Program<u8>, l: &BtLayout)
    requires
        super::btenc::blocks_ok(p, l.chg@),
        l.pre@.len() == l.chg@.len(),
        forall|k: int|
            0 <= k < l.chg@.len() ==> 1 <= #[trigger] l.pre@[k] && (l.chg@[k] > 0 ==> l.pre@[k] == l.chg@[k]) && (l.chg@[k]
                == 0 ==> k >= 1 && l.pre@[k] == l.pre@[k - 1] - 1),
    ensures
        charges_ok(p, l.lay()),
{
    reveal(charges_ok);
    let lay = l.lay();
    assert forall|k: int| 0 <= k < p.insts@.len() implies 0 <= #[trigger] lay.chg[k] < 0x1000 && 1 <= lay.pre[k] && (lay.chg[k]
        > 0 ==> lay.pre[k] == lay.chg[k]) && (lay.chg[k] == 0 ==> k >= 1 && straight(p.insts@[k - 1]) && lay.pre[k]
        == lay.pre[k - 1] - 1) by {
        assert(lay.chg[k] == l.chg@[k] as int);
        assert(lay.pre[k] == l.pre@[k] as int);
        if k >= 1 {
            assert(lay.pre[k - 1] == l.pre@[k - 1] as int);
        }
    }
    assert forall|j: int, k: int|
        0 <= j < p.insts@.len() && 0 <= k < p.insts@.len() && #[trigger] goes_to(p.insts@[j], j, k) implies lay.chg[k] > 0 by {
        assert(lay.chg[k] == l.chg@[k] as int);
    }
    if p.insts@.len() >= 1 {
        assert(lay.chg[0] == l.chg@[0] as int);
    }
}

/// [`straight`].
fn straight_x(inst: Inst) -> (r: bool)
    ensures
        r == straight(inst),
{
    match inst {
        Inst::Split { .. } | Inst::Jump(_) | Inst::Fail | Inst::Match | Inst::RepeatOne { .. } | Inst::Backref { .. }
        | Inst::BackrefList { .. } | Inst::LookStart { .. } | Inst::LookEnd | Inst::AtomicStart | Inst::AtomicEnd
        | Inst::Verb { .. } | Inst::Cond { .. } | Inst::Repeat { .. } | Inst::NullCheck { .. } | Inst::Recurse { .. }
        | Inst::GroupEnd { .. } | Inst::ScriptRun { .. } | Inst::Callout(_) | Inst::BackrefWide { .. } => false,
        _ => true,
    }
}

/// What [`pre_x`] asks of the blocks `btenc::blocks_ok` gives
/// (BT-mark-rec, #2328: a lemma of its own, so that `layout_base`
/// carries `blocks_ok` unread).
proof fn lemma_blocks_pre(p: Program<u8>, chg: Seq<u32>)
    requires
        super::btenc::blocks_ok(p, chg),
    ensures
        chg.len() >= 1 ==> chg[0] > 0,
        forall|k: int|
            0 <= k < chg.len() && #[trigger] chg[k] > 0 ==> k + chg[k] <= chg.len() && (k + chg[k] == chg.len() || chg[k
                + chg[k]] > 0) && forall|i: int| 1 <= i < chg[k] ==> #[trigger] chg[k + i] == 0,
{
}

/// The calls charged ahead for each instruction and the rest of its block
/// (`BtLay`'s `pre`), from the charges `btenc::charges` cuts the program
/// into blocks with: a head's charge at the head, one less at each
/// instruction after it in its block.
#[verifier::spinoff_prover]
fn pre_x(chg: &Vec<u32>) -> (r: Vec<u32>)
    requires
        chg@.len() >= 1 ==> chg@[0] > 0,
        forall|k: int|
            0 <= k < chg@.len() && #[trigger] chg@[k] > 0 ==> k + chg@[k] <= chg@.len() && (k + chg@[k] == chg@.len()
                || chg@[k + chg@[k]] > 0) && forall|i: int| 1 <= i < chg@[k] ==> #[trigger] chg@[k + i] == 0,
    ensures
        r@.len() == chg@.len(),
        forall|k: int|
            0 <= k < chg@.len() ==> 1 <= #[trigger] r@[k] && (chg@[k] > 0 ==> r@[k] == chg@[k]) && (chg@[k] == 0 ==> k
                >= 1 && r@[k] == r@[k - 1] - 1),
{
    let n = chg.len();
    let mut pre: Vec<u32> = Vec::with_capacity(n);
    let mut k = 0;
    while k < n
        invariant
            k <= n == chg@.len(),
            pre@.len() == k,
            chg@.len() >= 1 ==> chg@[0] > 0,
            forall|q: int|
                0 <= q < chg@.len() && #[trigger] chg@[q] > 0 ==> q + chg@[q] <= chg@.len() && (q + chg@[q] == chg@.len()
                    || chg@[q + chg@[q]] > 0) && forall|i: int| 1 <= i < chg@[q] ==> #[trigger] chg@[q + i] == 0,
            forall|q: int|
                0 <= q < k ==> 1 <= #[trigger] pre@[q] && (chg@[q] > 0 ==> pre@[q] == chg@[q]) && (chg@[q] == 0 ==> q
                    >= 1 && pre@[q] == pre@[q - 1] - 1),
            forall|q: int|
                0 <= q < k ==> q + #[trigger] pre@[q] <= n && (q + pre@[q] == n || chg@[q + pre@[q]] > 0) && forall|i: int|
                    1 <= i < pre@[q] ==> #[trigger] chg@[q + i] == 0,
        decreases n - k,
    {
        let v = if chg[k] > 0 {
            chg[k]
        } else if k > 0 && pre[k - 1] > 0 {
            pre[k - 1] - 1
        } else {
            0
        };
        proof {
            if chg@[k as int] == 0 {
                assert(k > 0);
                let a = pre@[k - 1];
                assert(1 <= a);
                if a == 1 {
                    assert((k - 1) + a == k);
                }
                assert(a >= 2);
                assert forall|i: int| 1 <= i < a - 1 implies #[trigger] chg@[k + i] == 0 by {
                    assert(chg@[(k - 1) + (i + 1)] == 0);
                }
            }
        }
        pre.push(v);
        k += 1;
    }
    pre
}

/// [`charges_ok`], checked.
pub(crate) fn charges_ok_x(p: &Program<u8>, l: &BtLayout) -> (r: bool)
    requires
        l.sized(*p),
    ensures
        r ==> charges_ok(*p, l.lay()),
{
    reveal(charges_ok);
    let ghost lay = l.lay();
    let n = p.insts.len();
    if l.chg[0] == 0 {
        return false;
    }
    let mut k = 0;
    while k < n
        invariant
            l.sized(*p),
            lay == l.lay(),
            n == p.insts@.len(),
            k <= n,
            forall|q: int|
                0 <= q < k ==> 0 <= #[trigger] lay.chg[q] < 0x1000 && 1 <= lay.pre[q] && (lay.chg[q] > 0 ==> lay.pre[q]
                    == lay.chg[q]) && (lay.chg[q] == 0 ==> q >= 1 && straight(p.insts@[q - 1]) && lay.pre[q] == lay.pre[q
                    - 1] - 1),
        decreases n - k,
    {
        let c = l.chg[k];
        let v = l.pre[k];
        assert(lay.chg[k as int] == c as int && lay.pre[k as int] == v as int);
        if v == 0 || (c > 0 && v != c) {
            return false;
        }
        if c == 0 {
            if k == 0 || !straight_x(p.insts[k - 1]) || l.pre[k - 1] == 0 || v != l.pre[k - 1] - 1 {
                return false;
            }
            assert(lay.pre[k - 1] == l.pre@[k - 1] as int);
        }
        k += 1;
    }
    let mut j = 0;
    while j < n
        invariant
            l.sized(*p),
            lay == l.lay(),
            n == p.insts@.len(),
            j <= n,
            forall|a: int, b: int|
                0 <= a < j && 0 <= b < n && #[trigger] goes_to(p.insts@[a], a, b) ==> lay.chg[b] > 0,
        decreases n - j,
    {
        let ok = match p.insts[j] {
            Inst::Jump(t) => (t as usize) >= n || l.chg[t as usize] > 0,
            Inst::Split { first, second } => ((first as usize) >= n || l.chg[first as usize] > 0) && ((second as usize)
                >= n || l.chg[second as usize] > 0),
            Inst::RepeatOne { .. } => j + 2 >= n || l.chg[j + 2] > 0,
            Inst::Cond { no, .. } => (no as usize) >= n || l.chg[no as usize] > 0,
            Inst::Repeat { exit, .. } => ((exit as usize) >= n || l.chg[exit as usize] > 0) && (j + 1 >= n || l.chg[j
                + 1] > 0),
            Inst::NullCheck { exit, .. } => (exit as usize) >= n || l.chg[exit as usize] > 0,
            Inst::LookStart { end, cond_no, .. } => (j + 3 >= n || l.chg[j + 3] > 0) && ((end as usize) >= n - 1
                || l.chg[end as usize + 1] > 0) && match cond_no {
                // An assertion condition's "no" branch (BT-look-cond).
                Some(t) => (t as usize) >= n || l.chg[t as usize] > 0,
                None => true,
            },
            // A call's group (BT-recurse).
            Inst::Recurse { target, .. } => (target as usize) >= n || l.chg[target as usize] > 0,
            _ => true,
        };
        if !ok {
            return false;
        }
        assert forall|b: int| 0 <= b < n && #[trigger] goes_to(p.insts@[j as int], j as int, b) implies lay.chg[b] > 0 by {
            assert(lay.chg[b] == l.chg@[b] as int);
        }
        j += 1;
    }
    assert(lay.chg[0] == l.chg@[0] as int);
    true
}

/// The code `is` holds each instruction's template at its head, one
/// after the other.
fn tmpls_ok_x(is: &Vec<Insn>, p: &Program<u8>, l: &BtLayout) -> (r: bool)
    requires
        l.sized(*p),
        p.captures <= super::btenc::MAX_CAPS,
        forall|q: int| 0 <= q < p.insts@.len() ==> #[trigger] inst_ok(*p, l.lay(), q),
    ensures
        r ==> forall|q: int|
            0 <= q < p.insts@.len() ==> 0 <= #[trigger] l.lay().heads[q] < is@.len() && at_code(
                is@,
                l.lay().heads[q],
                tmpl(*p, l.lay(), q),
            ),
        r ==> forall|q: int|
            0 <= q < p.insts@.len() - 1 ==> #[trigger] l.lay().heads[q + 1] == l.lay().heads[q] + tmpl(*p, l.lay(), q).len(),
{
    let ghost lay = l.lay();
    let n = p.insts.len();
    let mut k = 0;
    while k < n
        invariant
            l.sized(*p),
            l.lay() == lay,
            n == p.insts@.len(),
            p.captures <= super::btenc::MAX_CAPS,
            forall|q: int| 0 <= q < n ==> #[trigger] inst_ok(*p, lay, q),
            k <= n,
            forall|q: int|
                0 <= q < k ==> 0 <= #[trigger] lay.heads[q] < is@.len() && at_code(is@, lay.heads[q], tmpl(*p, lay, q)),
            forall|q: int| 0 <= q < k && q < n - 1 ==> #[trigger] lay.heads[q + 1] == lay.heads[q] + tmpl(*p, lay, q).len(),
        decreases n - k,
    {
        let mut t: Ops = Ops::new();
        tmpl_b(&mut t, p, l, k);
        assert(t@ =~= tmpl(*p, lay, k as int));
        let h = l.heads[k];
        assert(lay.heads[k as int] == h as int);
        if h >= is.len() || !at_ops_exec(is, h, &t) {
            return false;
        }
        if k + 1 < n {
            if l.heads[k + 1] != h + t.len() {
                return false;
            }
            assert(lay.heads[k + 1] == l.heads@[k + 1] as int);
        }
        k += 1;
    }
    true
}

/// The code `is` holds each site's resume template at its place, and each
/// site's instruction names it.
fn resumes_ok_x(is: &Vec<Insn>, p: &Program<u8>, l: &BtLayout) -> (r: bool)
    requires
        l.sized(*p),
        forall|q: int| 0 <= q < p.insts@.len() ==> #[trigger] inst_ok(*p, l.lay(), q),
    ensures
        r ==> forall|s: int|
            0 <= s < nsites(l.lay()) ==> 0 <= #[trigger] l.lay().res[s] < is@.len() && at_code(
                is@,
                l.lay().res[s],
                resume_insns(*p, l.lay(), l.lay().sitek[s]),
            ),
{
    let ghost lay = l.lay();
    let n = p.insts.len();
    let ns = l.sitek.len();
    let mut s = 0;
    while s < ns
        invariant
            l.sized(*p),
            l.lay() == lay,
            n == p.insts@.len(),
            ns == l.sitek@.len() == l.res@.len(),
            forall|q: int| 0 <= q < n ==> #[trigger] inst_ok(*p, lay, q),
            s <= ns,
            forall|t: int|
                0 <= t < s ==> 0 <= #[trigger] lay.res[t] < is@.len() && at_code(is@, lay.res[t], resume_insns(*p, lay, lay.sitek[t])),
        decreases ns - s,
    {
        let k = l.sitek[s];
        if k >= n || l.site[k] as usize != s {
            return false;
        }
        assert(lay.sitek[s as int] == k as int);
        let mut t: Ops = Ops::new();
        resume_b(&mut t, p, l, k);
        assert(t@ =~= resume_insns(*p, lay, k as int));
        let r = l.res[s];
        assert(lay.res[s as int] == r as int);
        if r >= is.len() || !at_ops_exec(is, r, &t) {
            return false;
        }
        s += 1;
    }
    true
}

/// The map `cls` of `n` classes has the bail class: its last holds every
/// unit at or above 0x80 and no other.
pub(crate) open spec fn bail_map(cls: Seq<u8>, n: int) -> bool {
    2 <= n && forall|u: int| 0 <= u < 256 ==> ((#[trigger] cls[u] as int == n - 1) <==> u >= 0x80)
}

/// [`bail_map`], checked.
fn bail_map_x(cls: &Vec<u8>, n: u32) -> (r: bool)
    requires
        cls@.len() == 256,
        1 <= n <= 256,
    ensures
        r == bail_map(cls@, n as int),
{
    if n < 2 {
        return false;
    }
    let mut u: usize = 0;
    while u < 256
        invariant
            cls@.len() == 256,
            2 <= n <= 256,
            u <= 256,
            forall|v: int| 0 <= v < u ==> ((#[trigger] cls@[v] as int == n - 1) <==> v >= 0x80),
        decreases 256 - u,
    {
        if (cls[u] as u32 == n - 1) != (u >= 0x80) {
            return false;
        }
        u += 1;
    }
    true
}

/// The layout of `p` with the class map `classes` of `ncl` classes, every
/// place 0 (for [`place_x`]): each instruction's site and data words and
/// each local item's class sets ([`sets_of`]), nothing checked against
/// the program yet ([`layout_x`], [`layout_e`]). A program with a verb
/// keeps the context map `ctx` it is handed, which its caller built
/// (`vm::bt::bt_covered`, `btscope::ctx_of`); one of another length
/// refuses the program. On a prover of its own (BT-grp-ur, #2149:
/// `vm::bt::utf_looks`' shorter clause took it from 16.9% to 49.0% of
/// its rlimit in the module's process on 215e6bed; 34.1% here on
/// 5dcd1cbb, where main's shared process gives it 34.2%).
#[verifier::spinoff_prover]
fn layout_base(p: &Program<u8>, classes: &Vec<u8>, ncl: u32, bail: bool, ctx: Vec<i64>) -> (r: Option<BtLayout>)
    requires
        super::btscope::ctx_given(*p, ctx@),
    ensures
        r matches Some(l) ==> {
            &&& charges_ok(*p, l.lay())
            &&& l.sized(*p)
            &&& p.captures <= super::btenc::MAX_CAPS && p.regs <= super::btenc::MAX_VARS
            &&& l.nslots == 2 * (p.captures + 1) && l.nregs == p.regs
            // BT-mark part 3: a layout with the mark's words is
            // `btsim::mark_lay`'s.
            &&& l.mark ==> super::btsim::mark_lay(*p, l.lay())
            // BT-link: the call link's word in a program with recursion.
            &&& l.rec == !crate::vm::spec::no_recurse(*p)
            &&& l.cls@ == classes@
            &&& l.cls@.len() == 256
            &&& forall|u: int| 0 <= u < 256 ==> (#[trigger] l.cls@[u] as int) < l.ncl
            &&& l.bail == bail
            &&& l.ncl == ncl
            &&& bail ==> bail_map(l.cls@, l.ncl as int)
            &&& l.data@.len() <= 0x1000 - 30
            &&& super::btsim::d0(l.lay()) + l.data@.len() <= 0x1000
            &&& skip_ok(*p, l.lay())
            &&& vec_ok(l.lay())
            &&& l.skip@.len() == 0 || l.skip@.len() == l.ncl
            &&& sites_agree(l.site@, l.sitek@, p.insts@.len() as int)
            &&& marks_ok(*p, l.lay())
            &&& l.verbs ==> ctx_ok(*p, l.lay().ctx) && l.skip@.len() == 0 && (p.utf ==> l.bail) && (l.bail ==> super::btsim::bail_nv(
                *p,
            ))
            &&& !l.verbs ==> plain(*p) && crate::vm::spec::no_nl(*p)
            // BT-napl: the flag, for a program `spec::vm_run_cs` steps a
            // non-atomic lookaround of; in UTF mode only one `napl_u`
            // admits (lookaheads, no verb, no recursion; #2365).
            // A layout that narrows the view (BT-scs) has the flag too,
            // for a `spec_scs::scs_prog` program.
            &&& l.napl ==> (l.lay().scs || crate::vm::spec_napl::napl_prog(*p)) && (l.lay().scs ==> crate::vm::spec_scs::scs_u(*p)) && crate::vm::spec_napl::napl_u(*p)
            // BT-scs: the flag, for its admission's programs but for the
            // backtrack routine's place (`btscs::scs_adm0`).
            &&& l.lay().scs ==> super::btscs::scs_adm0(*p, l.lay())
            &&& fold_is(*p, l.lay())
            &&& forall|k: int|
                0 <= k < p.insts@.len() && #[trigger] tests_ok(*p, p.insts@[k]) ==> sets_of(
                    *p,
                    p.insts@[k],
                    l.cls@,
                    l.ncl as int,
                    l.bail,
                    sets_view(l.ins@[k]),
                )
        },
{
    // BT-mark part 3: `lemma_mark_lay_of` gives `mark_lay` where the
    // layout is built.
    hide(super::btsim::mark_lay);
    // BT-propw headroom: the property's unit tests are carried, not read.
    hide(super::btpropw::pw_tested);
    // BT-mark-rec (#2328) headroom: the charges' blocks are carried to
    // `lemma_charges_ok`, not read (their quantifiers took 31.6G of the
    // profile's cost with a mark's words beside the link's).
    hide(super::btenc::blocks_ok);
    let n = p.insts.len();
    if n == 0 || n >= 0x1000 || p.captures > super::btenc::MAX_CAPS || p.regs > super::btenc::MAX_VARS {
        return None;
    }
    let nslots = 2 * (p.captures + 1);
    let nregs = p.regs;
    if nslots + nregs + 1 > super::btenc::MAX_VARS {
        return None;
    }
    let nv = nslots + nregs + 1;
    // BT-mark part 3: a program with a mark-setting verb is laid out with
    // the mark's words (`btsim::vmark`, `btsim::blast`), for a program
    // `btsim::mark_lay` admits: outside UTF mode, with no bail class, no
    // variable-length lookbehind and no `(*ACCEPT)` (and, since
    // BT-mark-rec, #2328, beside recursion: `layout_base` takes a verb
    // beside recursion only as `btrecurse::rec_alone` does).
    // BT-skipname-nomark (#2310): and so is one with a `(*SKIP:NAME)`
    // (`btskipn::skipn_ok`, the mark route `btskipn::mk`).
    let mark = has_mark_x(p) || super::btskipn::any_skip_named_x(p);
    if mark && !mark_ok_x(p, bail, nslots, nregs) {
        return None;
    }
    // The data words start past the variables and, with the mark's words,
    // `B_LAST` (`btsim::d0`).
    // BT-link: and, in a program with recursion, the call link's word
    // (`btsim::blink`).
    let rec = super::btrecurse::has_rec_x(p);
    let dv0 = if mark {
        nv + 2
    } else {
        nv
    };
    let dv = if rec {
        dv0 + 1
    } else {
        dv0
    };
    let (fb, ub) = match vm_sizes() {
        Some(s) => s,
        None => return None,
    };
    if classes.len() != 256 || ncl == 0 || ncl > 256 {
        return None;
    }
    let mut cls: Vec<u8> = Vec::new();
    let mut u = 0;
    while u < 256
        invariant
            classes@.len() == 256,
            1 <= ncl <= 256,
            u <= 256,
            cls@.len() == u,
            cls@ =~= classes@.subrange(0, u as int),
            forall|v: int| 0 <= v < u ==> (#[trigger] cls@[v] as int) < ncl,
        decreases 256 - u,
    {
        if classes[u] as u32 >= ncl {
            return None;
        }
        cls.push(classes[u]);
        u += 1;
    }
    // The bail class: the last, holding every unit at or above 0x80 and no
    // other.
    if bail && !bail_map_x(&cls, ncl) {
        return None;
    }
    // A program with a verb (BT-verbs): no skip, and a context map
    // (`btscope::ctx_map`, built by the caller and handed here). So does
    // one with a condition (BT-cond), whose answers are stated over
    // `vm_run_cv` as a verb program's are, and one with a counted group's
    // test or an empty-iteration check (BT-count), and one with an
    // assertion condition (BT-look-cond). In UTF mode only with the bail
    // class, and with it no verb or `(*ACCEPT)` unless every one is
    // `btutf::verbs_ur_x`'s (BT-verbs-u, BT-accept-u, BT-verbs-ur): conditions and counted groups
    // (BT-u-cv). So does one with a script run's check
    // (BT-sr) or a `\X` (BT-X), and one with a callout point
    // (BT-callout-nop, #1831) or a repeat of the view's `NlWide`
    // (BT-R-rep-utf, #1783).
    // A mark-setting verb is a verb (BT-mark part 3).
    // (`mark` and `rec` above: BT-link S2 headroom, one call each.)
    let vb = has_verb_x(p) || mark;
    let acc = has_accept_x(p);
    let verbs = vb || has_cond_x(p) || has_count_x(p) || rec
        || super::btenc::has_look_c_x(p) || acc || crate::vm::spec_nl::has_nl_x(p) || crate::vm::spec_napl::has_na_x(p)
        || has_sr_x(p) || crate::vm::spec_nl::has_co_x(p) || crate::vm::spec_nl::has_nlw_x(p);
    let ctx: Vec<i64> = if verbs {
        // BT-verbs-u: with the bail class, only the verbs of
        // `btutf::verbs_u`, or only unnamed `(*ACCEPT)`s (BT-accept-u
        // S2), or unnamed cutting verbs and `(*ACCEPT)`s beside recursion
        // (BT-verbs-ur, `btutf::verbs_rv`): `btutf::verbs_ur`.
        // BT-verbs-mu: or a program with a mark-setting verb or a
        // `(*SKIP:NAME)` that `mark_ok_x` took with the bail class
        // (`btutf_mark::mark_u`).
        if (p.utf && !bail) || (bail && (acc || vb) && !mark && !super::btutf::verbs_ur_x(p)) || ctx.len() != n {
            return None;
        }
        proof {
            reveal(super::btsim::bail_nv);
            assert(bail ==> super::btsim::bail_nv(*p));
        }
        ctx
    } else {
        Vec::new()
    };
    // BT-napl: a program with a non-atomic lookaround the state model
    // steps (`spec_napl::napl_prog`); in UTF mode (BT-napl-u part c) one
    // whose lookbehinds read alike in both modes (`spec_napl::napl_u`).
    // BT-mark part 3: none in a layout with the mark's words.
    let napl0 = !mark && super::btnapl::napl_u_x(p) && !rec && !super::btenc::has_look_c_x(p)
        && super::btnapl::napl_x(p) && super::btnapl::napl_verbs_x(p) && (!acc || super::btnapla::acc_n_x(p));
    proof {
        if napl0 {
            reveal(crate::vm::spec_napl::napl_prog);
        }
    }
    // BT-scs: a program with a scan_substring its admission takes
    // (`btscs::scs_x`), without the mark's words (BT-mark part 3's
    // `lemma_mark_lay_of`), and with the bail class only in UTF mode,
    // where `spec_scs::scs_u` asks no verb of any kind (BT-scs-u route,
    // #2380; a group lookbehind since BT-scs-lbg-u, #2396). Its layout has
    // BT-napl's flag too, for the closed spans.
    let scs = !mark && !napl0 && (!bail || p.utf) && super::btscs::scs_x(p);
    let napl = napl0 || scs;
    let (mut site, mut sitek, mut dw, ins, data) = match plan(p, &cls, ncl, bail, dv, &ctx) {
        Some(x) => x,
        None => return None,
    };
    // BT-scs: the restore site (`btscs::rsite`), just before the closed
    // one.
    if scs && !super::btscs::restore_site(p, &mut site, &mut sitek) {
        return None;
    }
    // BT-napl: the closed site (`btnapl::csite`), the last before the
    // calls'.
    if napl && !super::btnapl::closed_site(p, &mut site, &mut sitek) {
        return None;
    }
    // BT-vlb: the retry sites, ordinary ones (below the marks').
    if !super::btvlb::retry_sites(p, &mut site, &mut sitek) {
        return None;
    }
    // A program with recursion (BT-recurse) has no verb but unnamed
    // `(*COMMIT)`, `(*PRUNE)` and `(*SKIP)` that no negative lookaround or
    // assertion condition encloses, and unnamed `(*THEN)` that no
    // lookaround encloses in a program with no `ThenBranch` marker
    // (BT-recurse-v, `spec::rv_verbs`): such
    // a verb's boundary stops at the open call (`spec::verb_boundary`),
    // which its resume template finds and fails (`btsim::vrec_insns`).
    // Atomic groups and group lookarounds are taken beside it
    // (BT-recurse-cut): their cut is balanced under the chain map
    // (`levels::lemma_lv_close`).
    // BT-recurse-then (#2423): or, with no bail class, a program of
    // `spec_rt::rt_ok` over the map (`btrecurse::rec_adm`).
    if rec && !super::btrecurse::rec_alone_x(p) && (bail || ctx.len() != p.insts.len() || p.insts.len() >= 0x1000
        || !super::btrecurse::rt_ok_x(p, &ctx)) {
        return None;
    }
    // The calls' and the returns' sites (BT-recurse), before the marks.
    let ghost sitek0 = sitek@;
    let (c0, e0) = match super::btrecurse::rec_sites(p, &mut site, &mut sitek) {
        Some(x) => x,
        None => return None,
    };
    proof {
        // The calls' and the returns' sites are no group's marks.
        assert forall|s: int| 0 <= s < sitek@.len() implies ((s >= sitek@.len()) == (
        p.insts@[#[trigger] sitek@[s] as int] is AtomicStart || p.insts@[sitek@[s] as int] is LookStart)) && ((s
            >= sitek@.len()) == (p.insts@[sitek@[s] as int] is LookStart)) by {
            if s < sitek0.len() {
                assert(sitek@[s] == sitek0[s]);
                assert(marks_order(*p, sitek0, sitek0.len() as int, sitek0.len() as int));
            } else {
                assert(c0 <= s);
            }
        }
        assert(marks_order(*p, sitek@, sitek@.len() as int, sitek@.len() as int));
    }
    // The groups' marks have the last sites (BT-group).
    let (m0, l0) = match mark_sites(p, &mut site, &mut sitek, &mut dw) {
        Some(x) => x,
        None => return None,
    };
    let ns = sitek.len();
    let mut heads: Vec<usize> = Vec::new();
    while heads.len() < n
        invariant
            heads@.len() <= n,
            forall|k: int| 0 <= k < heads@.len() ==> #[trigger] heads@[k] == 0,
        decreases n - heads@.len(),
    {
        heads.push(0);
    }
    let mut res: Vec<usize> = Vec::new();
    while res.len() < ns
        invariant
            res@.len() <= ns,
            forall|s: int| 0 <= s < res@.len() ==> #[trigger] res@[s] == 0,
        decreases ns - res@.len(),
    {
        res.push(0);
    }
    let chg = charges(p);
    proof {
        // What `pre_x` asks of the blocks (`blocks_ok` is hidden above).
        lemma_blocks_pre(*p, chg@);
    }
    let pre = pre_x(&chg);
    let skip = if verbs {
        Vec::new()
    } else {
        super::btenc::skip_bail(p, super::btenc::skip_classes(p, &cls, ncl), ncl, bail)
    };
    let (vec, vlo, vspan, vec2, vlo2, vspan2) = vec_of(&cls, &skip, bail);
    let l = BtLayout {
        heads,
        back: 0,
        res,
        site,
        sitek,
        dw,
        ins,
        cls,
        ncl,
        nslots,
        nregs,
        fb,
        ub,
        data,
        chg,
        pre,
        skip,
        bail,
        vec,
        vlo,
        vspan,
        vec2,
        vlo2,
        vspan2,
        m0,
        l0,
        c0,
        e0,
        ctx,
        verbs,
        fold: fold_of(p),
        napl,
        // BT-mark part 3: a program with a mark-setting verb has the mark's
        // words.
        mark,
        // BT-scs: the admission's (above).
        scs,
        // BT-link: a program with recursion has the call link's word.
        rec,
    };
    proof {
        if mark {
            lemma_mark_lay_of(*p, l.lay());
        }
    }
    assert(vec_ok(l.lay()));
    assert(l.sized(*p));
    // The calls' and the returns' sites (BT-recurse), checked once the
    // marks are placed.
    proof {
        assert forall|s: int| 0 <= s < l.sitek@.len() implies (#[trigger] l.sitek@[s] as int) < p.insts@.len() by {}
    }
    if !super::btrecurse::recs_ok_x(p, &l) {
        return None;
    }
    proof {
        lemma_charges_ok(*p, &l);
        // The marks' order, from `mark_sites`' (BT-group).
        let lay = l.lay();
        assert(marks_order(*p, l.sitek@, m0 as int, l0 as int));
        assert forall|s: int| 0 <= s < nsites(lay) implies ((s >= lay.m0) == (p.insts@[#[trigger] lay.sitek[s]] is AtomicStart
            || p.insts@[lay.sitek[s]] is LookStart)) && ((s >= lay.l0) == (p.insts@[lay.sitek[s]] is LookStart)) by {
            assert(lay.sitek[s] == l.sitek@[s] as int);
        }
        assert(marks_ok(*p, lay));
        // BT-scs: a scan_substring is a non-atomic lookaround, so the
        // program is laid out with verbs and no skip.
        if scs {
            super::btscs::lemma_scs_na(*p);
            assert(verbs);
            reveal(super::btscs::scs_adm0);
            assert(super::btscs::scs_adm0(*p, lay));
        }
    }
    Some(l)
}


/// The fold table of `p` (BT-ref-i): its tables' lower-case map, which
/// `btsim::fold_ok` asks of a layout with a caseless backreference.
pub(crate) fn fold_of(p: &Program<u8>) -> (r: Vec<u8>)
    ensures
        r@.len() == 256,
        !p.ucp ==> forall|u: int| 0 <= u < 256 ==> #[trigger] r@[u] == p.tables@[crate::tables::LCC_OFFSET + u],
        p.ucp ==> super::btfoldu::foldu_tab(r@),
{
    // Under UCP, Unicode caseless equality's table (BT-ref-iu).
    if p.ucp {
        return super::btfoldu::foldu_of();
    }
    let mut r: Vec<u8> = Vec::with_capacity(256);
    let mut u: usize = 0;
    while u < 256
        invariant
            u <= 256,
            r@.len() == u,
            forall|j: int| 0 <= j < u ==> #[trigger] r@[j] == p.tables@[crate::tables::LCC_OFFSET + j],
        decreases 256 - u,
    {
        r.push(p.tables.lower(u as u8));
        u += 1;
    }
    r
}

/// [`vec_ok`] reads only the skip, the class map, the bail class and the
/// range.
pub(crate) proof fn lemma_vec_ok_same(a: BtLay, b: BtLay)
    requires
        vec_ok(a),
        a.skip == b.skip,
        a.cls == b.cls,
        a.bail == b.bail,
        a.vec == b.vec,
        a.vlo == b.vlo,
        a.vspan == b.vspan,
        a.vec2 == b.vec2,
        a.vlo2 == b.vlo2,
        a.vspan2 == b.vspan2,
    ensures
        vec_ok(b),
{
    if b.vec {
        assert forall|u: int| 0 <= u < 256 implies #[trigger] vin(b, u) == b.skip[b.cls[u] as int] by {
            assert(vin(a, u) == a.skip[a.cls[u] as int]);
        }
    }
}

/// The next start's vector skip for the skip `skip` over the class map
/// `cls`: when the units whose class the skip takes are one range, its
/// first unit and the span after it; when they are two, also the second's
/// (`btsim::vec_ok`); none with a bail class, no skip, or more ranges.
#[allow(clippy::type_complexity)]
pub(crate) fn vec_of(cls: &Vec<u8>, skip: &Vec<bool>, bail: bool) -> (r: (bool, u8, u8, bool, u8, u8))
    requires
        cls@.len() == 256,
        skip@.len() > 0 ==> forall|u: int| 0 <= u < 256 ==> (#[trigger] cls@[u] as int) < skip@.len(),
    ensures
        r.3 ==> r.0,
        r.0 ==> !bail && skip@.len() > 0 && forall|u: int|
            0 <= u < 256 ==> (((u - r.1 as int) % 256 <= r.2 as int) || (r.3 && (u - r.4 as int) % 256 <= r.5 as int))
                == skip@[#[trigger] cls@[u] as int],
{
    if bail || skip.len() == 0 {
        return (false, 0, 0, false, 0, 0);
    }
    // The first and the last unit the skip takes.
    let mut lo: usize = 256;
    let mut hi: usize = 0;
    let mut u: usize = 0;
    while u < 256
        invariant
            cls@.len() == 256,
            forall|v: int| 0 <= v < 256 ==> (#[trigger] cls@[v] as int) < skip@.len(),
            u <= 256,
            lo <= 256,
            hi < 256,
            lo < 256 ==> lo <= hi < u && skip@[cls@[lo as int] as int] && skip@[cls@[hi as int] as int],
            lo == 256 ==> forall|v: int| 0 <= v < u ==> !skip@[#[trigger] cls@[v] as int],
            lo < 256 ==> forall|v: int| 0 <= v < lo ==> !skip@[#[trigger] cls@[v] as int],
            lo < 256 ==> forall|v: int| hi < v < u ==> !skip@[#[trigger] cls@[v] as int],
        decreases 256 - u,
    {
        if skip[cls[u] as usize] {
            if lo == 256 {
                lo = u;
            }
            hi = u;
        }
        u += 1;
    }
    if lo == 256 {
        return (false, 0, 0, false, 0, 0);
    }
    // The first unit between them the skip does not take, if any.
    let mut g = lo;
    while g <= hi && skip[cls[g] as usize]
        invariant
            cls@.len() == 256,
            forall|v: int| 0 <= v < 256 ==> (#[trigger] cls@[v] as int) < skip@.len(),
            lo <= g <= hi + 1,
            lo <= hi < 256,
            forall|v: int| lo <= v < g ==> skip@[#[trigger] cls@[v] as int],
        decreases hi + 1 - g,
    {
        g += 1;
    }
    if g > hi {
        // One range.
        let vlo = lo as u8;
        let vspan = (hi - lo) as u8;
        proof {
            assert forall|v: int| 0 <= v < 256 implies (((v - vlo as int) % 256 <= vspan as int) || (false && (v - 0int) % 256
                <= 0int)) == skip@[#[trigger] cls@[v] as int] by {
                if v >= lo {
                    assert((v - lo) % 256 == v - lo);
                } else {
                    assert((v - lo) % 256 == v - lo + 256);
                }
            }
        }
        return (true, vlo, vspan, false, 0, 0);
    }
    // The gap, to the next unit the skip takes (the last, `hi`, at the
    // latest).
    let mut g2 = g + 1;
    while !skip[cls[g2] as usize]
        invariant
            cls@.len() == 256,
            forall|v: int| 0 <= v < 256 ==> (#[trigger] cls@[v] as int) < skip@.len(),
            lo < g < g2 <= hi < 256,
            skip@[cls@[hi as int] as int],
            !skip@[cls@[g as int] as int],
            forall|v: int| g <= v < g2 ==> !skip@[#[trigger] cls@[v] as int],
        decreases hi - g2,
    {
        g2 += 1;
    }
    // The second range: every unit to the last taken.
    let mut u = g2;
    while u <= hi
        invariant
            cls@.len() == 256,
            forall|v: int| 0 <= v < 256 ==> (#[trigger] cls@[v] as int) < skip@.len(),
            g2 <= u <= hi + 1,
            hi < 256,
            forall|v: int| g2 <= v < u ==> skip@[#[trigger] cls@[v] as int],
        decreases hi + 1 - u,
    {
        if !skip[cls[u] as usize] {
            return (false, 0, 0, false, 0, 0);
        }
        u += 1;
    }
    let vlo = lo as u8;
    let vspan = (g - 1 - lo) as u8;
    let vlo2 = g2 as u8;
    let vspan2 = (hi - g2) as u8;
    proof {
        assert forall|v: int| 0 <= v < 256 implies (((v - vlo as int) % 256 <= vspan as int) || (true && (v - vlo2 as int)
            % 256 <= vspan2 as int)) == skip@[#[trigger] cls@[v] as int] by {
            if v >= lo {
                assert((v - lo) % 256 == v - lo);
            } else {
                assert((v - lo) % 256 == v - lo + 256);
            }
            if v >= g2 {
                assert((v - g2) % 256 == v - g2);
            } else {
                assert((v - g2) % 256 == v - g2 + 256);
            }
        }
    }
    (true, vlo, vspan, true, vlo2, vspan2)
}

/// The layout of `p` with its class map from `code`, every place 0 (for
/// [`place_x`]): each instruction's site and data words and each local
/// item's class sets, each instruction checked against them
/// ([`inst_ok`]).
pub(crate) fn layout_x(p: &Program<u8>, classes: &Vec<u8>, ncl: u32, bail: bool, ctx: Vec<i64>) -> (r: Option<BtLayout>)
    requires
        super::btscope::ctx_given(*p, ctx@),
    ensures
        r matches Some(l) ==> {
            &&& sites_agree(l.site@, l.sitek@, p.insts@.len() as int)
            &&& l.sized(*p)
            &&& p.captures <= super::btenc::MAX_CAPS && p.regs <= super::btenc::MAX_VARS
            &&& l.nslots == 2 * (p.captures + 1) && l.nregs == p.regs
            // BT-mark part 3: a layout with the mark's words is
            // `btsim::mark_lay`'s.
            &&& l.mark ==> super::btsim::mark_lay(*p, l.lay())
            // BT-link: the call link's word in a program with recursion.
            &&& l.rec == !crate::vm::spec::no_recurse(*p)
            &&& l.cls@.len() == 256
            &&& forall|u: int| 0 <= u < 256 ==> (#[trigger] l.cls@[u] as int) < l.ncl
            &&& l.bail == bail
            &&& bail ==> bail_map(l.cls@, l.ncl as int)
            &&& l.data@.len() <= 0x1000 - 30
            &&& super::btsim::d0(l.lay()) + l.data@.len() <= 0x1000
            &&& skip_ok(*p, l.lay())
            &&& vec_ok(l.lay())
            &&& l.skip@.len() == 0 || l.skip@.len() == l.ncl
            &&& forall|q: int| 0 <= q < p.insts@.len() ==> #[trigger] inst_ok(*p, l.lay(), q)
            &&& marks_ok(*p, l.lay())
            &&& l.verbs ==> ctx_ok(*p, l.lay().ctx) && l.skip@.len() == 0 && (p.utf ==> l.bail) && (l.bail ==> super::btsim::bail_nv(
                *p,
            ))
            &&& !l.verbs ==> plain(*p) && crate::vm::spec::no_nl(*p)
            // BT-napl's flag (`layout_base`).
            &&& l.napl ==> (l.lay().scs || crate::vm::spec_napl::napl_prog(*p)) && (l.lay().scs ==> crate::vm::spec_scs::scs_u(*p)) && crate::vm::spec_napl::napl_u(*p)
            // BT-scs's (`layout_base`).
            &&& l.lay().scs ==> super::btscs::scs_adm0(*p, l.lay())
        },
{
    let l = match layout_base(p, classes, ncl, bail, ctx) {
        Some(l) => l,
        None => return None,
    };
    let n = p.insts.len();
    let mut k = 0;
    while k < n
        invariant
            l.sized(*p),
            n == p.insts@.len(),
            sites_agree(l.site@, l.sitek@, p.insts@.len() as int),
            l.cls@.len() == 256,
            forall|u: int| 0 <= u < 256 ==> (#[trigger] l.cls@[u] as int) < l.ncl,
            k <= n,
            forall|q: int| 0 <= q < k ==> #[trigger] inst_ok(*p, l.lay(), q),
        decreases n - k,
    {
        if !inst_ok_x(p, &l, k) {
            return None;
        }
        k += 1;
    }
    Some(l)
}

/// [`layout_x`] for a class map that refines every unit test of `p`
/// (`btemit::class_map`'s): each class set is the item's by
/// [`lemma_sets_ok`], so only the operands are checked ([`inst_ok_e`]).
pub(crate) fn layout_e(p: &Program<u8>, classes: &Vec<u8>, ncl: u32, bail: bool, ctx: Vec<i64>) -> (r: Option<BtLayout>)
    requires
        super::btscope::ctx_given(*p, ctx@),
        forall|k: int| 0 <= k < p.insts@.len() && #[trigger] tests_ok(*p, p.insts@[k]) ==> refines_b(*p, p.insts@[k], classes@, ncl as int, bail),
    ensures
        r matches Some(l) ==> {
            &&& l.cls@ == classes@
            &&& charges_ok(*p, l.lay())
            &&& sites_agree(l.site@, l.sitek@, p.insts@.len() as int)
            &&& l.sized(*p)
            &&& p.captures <= super::btenc::MAX_CAPS && p.regs <= super::btenc::MAX_VARS
            &&& l.nslots == 2 * (p.captures + 1) && l.nregs == p.regs
            // BT-mark part 3: a layout with the mark's words is
            // `btsim::mark_lay`'s.
            &&& l.mark ==> super::btsim::mark_lay(*p, l.lay())
            // BT-link: the call link's word in a program with recursion.
            &&& l.rec == !crate::vm::spec::no_recurse(*p)
            &&& l.cls@.len() == 256
            &&& forall|u: int| 0 <= u < 256 ==> (#[trigger] l.cls@[u] as int) < l.ncl
            &&& l.bail == bail
            &&& bail ==> bail_map(l.cls@, l.ncl as int)
            &&& l.data@.len() <= 0x1000 - 30
            &&& super::btsim::d0(l.lay()) + l.data@.len() <= 0x1000
            &&& skip_ok(*p, l.lay())
            &&& vec_ok(l.lay())
            &&& l.skip@.len() == 0 || l.skip@.len() == l.ncl
            &&& forall|q: int| 0 <= q < p.insts@.len() ==> #[trigger] inst_ok(*p, l.lay(), q)
            &&& marks_ok(*p, l.lay())
            &&& l.verbs ==> ctx_ok(*p, l.lay().ctx) && l.skip@.len() == 0 && (p.utf ==> l.bail) && (l.bail ==> super::btsim::bail_nv(
                *p,
            ))
            &&& !l.verbs ==> plain(*p) && crate::vm::spec::no_nl(*p)
            // BT-napl's flag (`layout_base`).
            &&& l.napl ==> (l.lay().scs || crate::vm::spec_napl::napl_prog(*p)) && (l.lay().scs ==> crate::vm::spec_scs::scs_u(*p)) && crate::vm::spec_napl::napl_u(*p)
            // BT-scs's (`layout_base`).
            &&& l.lay().scs ==> super::btscs::scs_adm0(*p, l.lay())
            &&& fold_is(*p, l.lay())
        },
{
    let l = match layout_base(p, classes, ncl, bail, ctx) {
        Some(l) => l,
        None => return None,
    };
    let n = p.insts.len();
    let mut k = 0;
    while k < n
        invariant
            l.sized(*p),
            n == p.insts@.len(),
            l.cls@ == classes@,
            fold_is(*p, l.lay()),
            sites_agree(l.site@, l.sitek@, p.insts@.len() as int),
            charges_ok(*p, l.lay()),
            l.cls@.len() == 256,
            forall|u: int| 0 <= u < 256 ==> (#[trigger] l.cls@[u] as int) < l.ncl,
            forall|q: int| 0 <= q < p.insts@.len() && #[trigger] tests_ok(*p, p.insts@[q]) ==> refines_b(*p, p.insts@[q], classes@, ncl as int, bail),
            forall|q: int|
                0 <= q < p.insts@.len() && #[trigger] tests_ok(*p, p.insts@[q]) ==> sets_of(
                    *p,
                    p.insts@[q],
                    l.cls@,
                    l.ncl as int,
                    l.bail,
                    sets_view(l.ins@[q]),
                ),
            k <= n,
            l.bail == bail,
            l.ncl == ncl,
            forall|q: int| 0 <= q < k ==> #[trigger] inst_ok(*p, l.lay(), q),
        decreases n - k,
    {
        if !inst_ok_e(p, &l, k) {
            return None;
        }
        k += 1;
    }
    Some(l)
}

/// [`inst_ok`] of instruction `k`, its class sets known to be the item's
/// ([`sets_of`] over a map that [`refines`] it): only the operands are
/// checked. On a prover of its own: with BT-sr's arms it rose past its
/// rlimit share in the module's shared one.
#[verifier::spinoff_prover]
fn inst_ok_e(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        l.cls@.len() == 256,
        forall|u: int| 0 <= u < 256 ==> (#[trigger] l.cls@[u] as int) < l.ncl,
        tests_ok(*p, p.insts@[k as int]) ==> refines_b(*p, p.insts@[k as int], l.cls@, l.ncl as int, l.bail) && sets_of(
            *p,
            p.insts@[k as int],
            l.cls@,
            l.ncl as int,
            l.bail,
            sets_view(l.ins@[k as int]),
        ),
        fold_is(*p, l.lay()),
    ensures
        r ==> inst_ok(*p, l.lay(), k as int),
{
    // A call's and a called group's end's (BT-recurse), on their own.
    if matches!(p.insts[k], Inst::Recurse { .. } | Inst::GroupEnd { .. }) {
        return super::btrecurse::rec_inst_ok_x(p, l, k);
    }
    // A lone `\R`'s (BT-R).
    if matches!(p.insts[k], Inst::AnyNewline) {
        return super::btnl::nl_inst_ok_x(p, l, k);
    }
    // A script run's check's (BT-sr), on its own too.
    if matches!(p.insts[k], Inst::ScriptRun { .. }) {
        return sr_inst_ok_x(p, l, k);
    }
    // A callout point's (BT-callout-nop), on its own too.
    if matches!(p.insts[k], Inst::Callout(_)) {
        return co_inst_ok_x(p, l, k);
    }
    // The native view's `LiteralAlt`'s (BT-wide).
    if matches!(p.insts[k], Inst::LiteralAlt { .. }) {
        return super::btwide::lalt_inst_ok_x(p, l, k);
    }
    if matches!(p.insts[k], Inst::BackrefWide { .. }) {
        return super::btrefw::refw_inst_ok_x(p, l, k);
    }
    // The native view's `AnyWide`'s (BT-wany).
    if matches!(p.insts[k], Inst::AnyWide { .. }) {
        return super::btwany::wany_inst_ok_x(p, l, k);
    }
    // The native view's `NlWide`'s (BT-R-utf).
    if matches!(p.insts[k], Inst::NlWide) {
        return super::btnlu::nlw_inst_ok_x(p, l, k);
    }
    if matches!(p.insts[k], Inst::PropWide { .. }) {
        return super::btpropw::pw_inst_ok_x(p, l, k);
    }
    // A lone `\X`'s (BT-X).
    if matches!(p.insts[k], Inst::ExtGrapheme) {
        return super::btxg::xg_inst_ok_x(p, l, k);
    }
    if super::btcrlf::crlf_item_x(p, k) {
        return super::btcrlf::crlf_inst_ok_x(p, l, k);
    }
    // A repeated literal's (BT-rep-lit), on its own too.
    if super::btreplit::rlit_at_x(p, k) {
        return super::btreplit::rlit_inst_ok_x(p, l, k);
    }
    // A possessive UTF property repeat's (BT-propw), on its own too.
    if super::btpropwr::pwrep_at_x(p, k) {
        return super::btpropwr::pwrep_inst_ok_x(p, l, k);
    }
    // A `Match`'s (BT-scs: the restore site), on its own too.
    if matches!(p.insts[k], Inst::Match) {
        return super::btscs::match_inst_ok_x(p, l, k);
    }
    inst_ok_core(p, l, k)
}

/// [`inst_ok_e`] at the instructions it does not send to a module's own
/// check. On a prover of its own: beside BT-wany's dispatch and VS-vlb-u's
/// `look_v_at` it went past its rlimit share in `inst_ok_e`'s.
#[verifier::spinoff_prover]
fn inst_ok_core(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        l.cls@.len() == 256,
        forall|u: int| 0 <= u < 256 ==> (#[trigger] l.cls@[u] as int) < l.ncl,
        tests_ok(*p, p.insts@[k as int]) ==> refines_b(*p, p.insts@[k as int], l.cls@, l.ncl as int, l.bail) && sets_of(
            *p,
            p.insts@[k as int],
            l.cls@,
            l.ncl as int,
            l.bail,
            sets_view(l.ins@[k as int]),
        ),
        fold_is(*p, l.lay()),
        !(p.insts@[k as int] is Recurse || p.insts@[k as int] is GroupEnd || p.insts@[k as int] is AnyNewline
            || p.insts@[k as int] is ScriptRun || p.insts@[k as int] is Callout || p.insts@[k as int] is LiteralAlt
            || p.insts@[k as int] is BackrefWide || p.insts@[k as int] is AnyWide || p.insts@[k as int] is NlWide
            || p.insts@[k as int] is PropWide
            || p.insts@[k as int] is Match || p.insts@[k as int] is ExtGrapheme),
        !(k + 1 < p.insts@.len() && super::btreplit::rlit_at(*p, k as int)),
        !(k + 1 < p.insts@.len() && super::btpropwr::pwrep_at(*p, k as int)),
    ensures
        r ==> inst_ok(*p, l.lay(), k as int),
{
    // BT-propw: no `PropWide` here.
    hide(super::btpropw::pw_ok);
    reveal(inst_ok);
    let ghost lay = l.lay();
    let n = p.insts.len();
    let site = l.site[k];
    assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
    let none = site == u32::MAX;
    let site_ok = site != u32::MAX && (site as usize) < l.sitek.len();
    assert(site_ok == (0 <= lay.site[k as int] < nsites(lay)));
    proof {
        assert(lay.cls == l.cls@);
        assert(lay.ncl == l.ncl as int);
        if tests_ok(*p, p.insts@[k as int]) {
            assert(lay.ins[k as int] == sets_view(l.ins@[k as int]));
            lemma_sets_ok(*p, lay, p.insts@[k as int], lay.ins[k as int]);
        }
    }
    match p.insts[k] {
        Inst::Split { first, second } => (first as usize) < n && (second as usize) < n && site_ok,
        Inst::Jump(t) => (t as usize) < n && none,
        Inst::Fail | Inst::SetStart => none,
        // BT-scs: the restore site's instruction, checked above.
        Inst::Match => false,
        Inst::Save(j) => j < l.nslots && none,
        Inst::Capture { group, reg } => reg < l.nregs && group <= p.captures && none,
        Inst::RegSavePos { reg } => reg < l.nregs && none,
        Inst::RegSet { reg, value } => reg < l.nregs && data_at_x(l, l.dw[k], value as u64) && none,
        // The fold table is the tables' map by construction (`fold_is`,
        // from `layout_base`), so only the admission is tested, and with
        // the bail class that it keeps ASCII apart (#1440); under UCP it
        // is `btfoldu::foldu_of`'s by proof (BT-ref-iu).
        Inst::Backref { group, caseless } => group <= p.captures && none && (!caseless || (!p.ucp && (!l.bail
            || fold_apart_x(&l.fold))) || super::btfoldu::foldu_lay_e(p, l)),
        Inst::Assert(a) => !(reads_nl_x(a) && nl_unit_x(p.newline) >= 256) && none,
        Inst::WordBoundary { .. } => none,
        Inst::LookStart { look, .. } => {
            if !look1_x(p, k) {
                return group_inst_ok_x(p, l, k);
            }
            let short = match look.kind {
                LookKind::Behind { max, .. } => max < 0x1000 && (!l.bail || 1 <= max) && (!l.bail || k + 2 >= n
                    || !super::btlookn::look1_wide_x(p, k) || max <= super::btlookn::LOOKN_MAX),
                _ => true,
            };
            // BT-look1-dot (#2377): with the bail class, `.` only in a
            // lookahead.
            k + 3 < n && none && short && (!l.bail || matches!(look.kind, LookKind::Ahead) || !matches!(
                p.insts[k + 1],
                Inst::Any | Inst::AnyNotNewline
            ))
        },
        Inst::LookEnd => if k >= 2 && look1_x(p, k - 2) {
            none
        } else {
            group_inst_ok_x(p, l, k)
        },
        // BT-skipname: `verb_inst_ok_x`'s, so that this context does not
        // carry `btskipn::skipn_ok`.
        Inst::Verb { .. } => verb_inst_ok_x(p, l, k),
        Inst::Cond { cond, no } => (cond_ok_x(p, cond) || (super::btcondr::condr_ok_x(p, l, cond) && k < (no as usize)))
            && (no as usize) < n && none,
        // A duplicate-name reference (BT-reflist, BT-reflist-i).
        Inst::BackrefList { .. } => reflist_inst_ok_x(p, l, k),
        // A counted group's test, an empty-iteration check and a count's
        // increment (BT-count).
        Inst::Repeat { reg, min, max, exit, .. } => reg < l.nregs && k + 1 < n && (exit as usize) < n && data_at_x(
            l,
            l.dw[k],
            min as u64,
        ) && data_at_x(l, l.dw[k] + 1, count_max_x(max)) && site_ok,
        Inst::NullCheck { reg, exit } => reg < l.nregs && (exit as usize) < n && none,
        Inst::RegIncr { reg } => reg < l.nregs && data_at_x(l, l.dw[k], INCR_CAP) && none,
        // A call and a called group's end (BT-recurse), and a script
        // run's check (BT-sr): checked above.
        Inst::Recurse { .. } | Inst::GroupEnd { .. } | Inst::ScriptRun { .. } => false,
        // A `\R` repeat (BT-R-rep).
        Inst::RepeatOne { .. } if super::btnlrep::nlrep_at_x(p, k) => super::btnlrep::nlrep_inst_ok_x(p, l, k),
        // A repeat of the view's UTF `\R` (BT-R-rep-utf).
        Inst::RepeatOne { .. } if super::btnlu2::nlrepw_at_x(p, k) => super::btnlu2::nlrepw_inst_ok_x(p, l, k),
        // A `\X` repeat (BT-X-rep).
        Inst::RepeatOne { .. } if super::btxgrep::xgrep_at_x(p, k) => super::btxgrep::xgrep_inst_ok_x(p, l, k),
        Inst::AtomicStart | Inst::AtomicEnd => group_inst_ok_x(p, l, k),
        Inst::RepeatOne { min, max, mode } => {
            k + 2 < n && item_ok_x(p, p.insts[k + 1], false) && data_at_x(l, l.dw[k], min as u64) && data_at_x(
                l,
                l.dw[k] + 1,
                rep_data_x(min, max, mode),
            ) && if matches!(mode, RepeatMode::Possessive) {
                none
            } else {
                site_ok
            }
        },
        inst => item_ok_x(p, inst, true) && none,
    }
}

/// The code `is` is the encoder's for `p` with class map `code.classes` of
/// `code.nclasses` classes ([`bt_code`]): the layout, when it is. On a
/// prover of its own: beside VS-prop's arms (#1817) and BT-cond-R's it
/// went past its rlimit share in the shared one.
#[verifier::spinoff_prover]
pub(crate) fn validate_bt(is: &Vec<Insn>, p: &Program<u8>, code: &BtCode) -> (r: Option<BtLayout>)
    ensures
        r matches Some(l) ==> bt_code_u(is@, *p, l.lay()) && l.sized(*p),
{
    let n = p.insts.len();
    if is.len() > MAX_WORDS {
        return None;
    }
    // The oracle builds the context map itself (`btscope::ctx_of`).
    let mut l = match layout_x(p, &code.classes, code.nclasses, code.bail, super::btscope::ctx_of(p)) {
        Some(l) => l,
        None => return None,
    };
    let ghost lay0 = l.lay();
    if !place_x(p, &mut l) {
        return None;
    }
    let ghost lay = l.lay();
    proof {
        lemma_vec_ok_same(lay0, lay);
        // BT-scs: the backtrack routine after the last template.
        if lay.scs {
            super::btscs::lemma_scs_adm0_same(*p, lay0, lay);
            super::btscs::lemma_scs_adm_of(*p, lay);
        }
    }
    // The code: the prologue, each template at its head, the backtrack
    // routine and each resume template.
    let mut pro: Ops = Ops::new();
    pro.push(Op::Entry);
    pro.push(b_to_x(1, entry_x(&l)));
    pro.push(Op::SetW { t: 0, imm: 0 });
    pro.push(Op::Ret);
    pro.push(Op::SetW { t: 0, imm: 2 });
    pro.push(Op::Ret);
    pro.push(Op::SetW { t: 0, imm: 3 });
    pro.push(Op::Ret);
    pro.push(pro_calls_x(&l));
    pro.push(Op::LoadBlk { t: 13, k: 1 });
    assert(pro@ =~= prologue_insns(lay));
    if !at_ops_exec(is, 0, &pro) || !tmpls_ok_x(is, p, &l) || falls_x(p, n - 1) {
        return None;
    }
    let mut t: Ops = Ops::new();
    back_b(&mut t, &l);
    assert(t@ =~= back_insns(lay));
    if l.back >= is.len() || !at_ops_exec(is, l.back, &t) || !resumes_ok_x(is, p, &l) || !sites_ok_x(p, &l)
        || !charges_ok_x(p, &l) {
        return None;
    }
    proof {
        assert forall|j: int| 0 <= j < lay.data.len() implies 0 <= #[trigger] lay.data[j] < 0x1_0000_0000_0000_0000 by {
            assert(lay.data[j] == l.data@[j] as int);
        }
        assert forall|u: int| 0 <= u < 256 implies (#[trigger] lay.cls[u] as int) < lay.ncl by {
            assert(lay.cls[u] == l.cls@[u]);
        }
        assert(lay.heads[0] == 10);
        if lay.bail {
            assert(bail_map(l.cls@, l.ncl as int));
            assert forall|u: int| 0 <= u < 256 implies (#[trigger] in_b(lay, u) <==> u >= 0x80) by {
                assert(lay.cls[u] == l.cls@[u]);
            }
        }
        assert forall|s: int| 0 <= s < nsites(lay) implies 0 <= #[trigger] lay.sitek[s] < n && lay.site[lay.sitek[s]] == s
            && 0 <= lay.res[s] < is@.len() && at_code(is@, lay.res[s], resume_insns(*p, lay, lay.sitek[s])) by {
            assert(0 <= lay.res[s] < is@.len());
        }
        reveal(super::btsim::lay_nc);
        crate::vm::spec_nl::lemma_nl_free(*p);
    }
    Some(l)
}

/// [`inst_ok`] reads no place: two layouts that differ only in their
/// heads, backtrack routine and resume templates agree on it. On a
/// prover of its own (BT-scs: 72.6% of its rlimit in the shared one).
#[verifier::spinoff_prover]
proof fn lemma_inst_ok_places(p: Program<u8>, a: BtLay, b: BtLay, k: int)
    requires
        inst_ok(p, a, k),
        a.site == b.site,
        a.sitek == b.sitek,
        a.dw == b.dw,
        a.ins == b.ins,
        a.cls == b.cls,
        a.ncl == b.ncl,
        a.bail == b.bail,
        a.nslots == b.nslots,
        a.nregs == b.nregs,
        a.data == b.data,
        a.m0 == b.m0,
        a.l0 == b.l0,
        a.c0 == b.c0,
        a.e0 == b.e0,
        a.ctx == b.ctx,
        a.verbs == b.verbs,
        a.fold == b.fold,
        // An `(*ACCEPT)` beside recursion reads its group's end's charge
        // (BT-accept-rec, `btsim::acc_rec_ok`).
        a.chg == b.chg,
        // BT-napl: the flag.
        a.napl == b.napl,
        // BT-mark: the variables and the data's place.
        a.mark == b.mark,
        // BT-link: the call link's words.
        a.rec == b.rec,
        a.scs == b.scs,
    ensures
        inst_ok(p, b, k),
{
    // Headroom (BT-link S2 beside BT-R-rep-utf): a repeat's and the rest,
    // each on a prover of its own.
    if p.insts@[k] is RepeatOne {
        lemma_inst_ok_places_rep(p, a, b, k);
    } else {
        lemma_inst_ok_places_other(p, a, b, k);
    }
}

/// [`lemma_inst_ok_places`] for a `RepeatOne`.
#[verifier::spinoff_prover]
proof fn lemma_inst_ok_places_rep(p: Program<u8>, a: BtLay, b: BtLay, k: int)
    requires
        inst_ok(p, a, k),
        p.insts@[k] is RepeatOne,
        a.site == b.site,
        a.sitek == b.sitek,
        a.dw == b.dw,
        a.ins == b.ins,
        a.cls == b.cls,
        a.ncl == b.ncl,
        a.bail == b.bail,
        a.nslots == b.nslots,
        a.nregs == b.nregs,
        a.data == b.data,
        a.m0 == b.m0,
        a.l0 == b.l0,
        a.c0 == b.c0,
        a.e0 == b.e0,
        a.ctx == b.ctx,
        a.verbs == b.verbs,
        a.fold == b.fold,
        a.chg == b.chg,
        a.napl == b.napl,
        a.mark == b.mark,
        a.rec == b.rec,
        a.scs == b.scs,
    ensures
        inst_ok(p, b, k),
{
    reveal(inst_ok);
    reveal(super::btrecurse::rec_refused);
    let inst = p.insts@[k];
    if item_ok(p, inst, true) {
        assert(sets_ok(p, a, inst, a.ins[k]) == sets_ok(p, b, inst, b.ins[k]));
    }
    if crate::vm::spec::accept_at(p, k) {
        reveal(super::btsim::acc_rets);
        assert(super::btsim::acc_rets(p, a) == super::btsim::acc_rets(p, b));
    }
    // A possessive UTF property repeat's item (BT-propw).
    if super::btpropwr::pwrep_at(p, k) {
        super::btpropw::lemma_pw_big(p, a, k + 1);
        super::btpropw::lemma_pw_big(p, b, k + 1);
    }
}

/// [`lemma_inst_ok_places`] for anything but a `RepeatOne`.
#[verifier::spinoff_prover]
proof fn lemma_inst_ok_places_other(p: Program<u8>, a: BtLay, b: BtLay, k: int)
    requires
        inst_ok(p, a, k),
        !(p.insts@[k] is RepeatOne),
        a.site == b.site,
        a.sitek == b.sitek,
        a.dw == b.dw,
        a.ins == b.ins,
        a.cls == b.cls,
        a.ncl == b.ncl,
        a.bail == b.bail,
        a.nslots == b.nslots,
        a.nregs == b.nregs,
        a.data == b.data,
        a.m0 == b.m0,
        a.l0 == b.l0,
        a.c0 == b.c0,
        a.e0 == b.e0,
        a.ctx == b.ctx,
        a.verbs == b.verbs,
        a.fold == b.fold,
        a.chg == b.chg,
        a.napl == b.napl,
        a.mark == b.mark,
        a.rec == b.rec,
        a.scs == b.scs,
    ensures
        inst_ok(p, b, k),
{
    reveal(inst_ok);
    reveal(super::btrecurse::rec_refused);
    let inst = p.insts@[k];
    if item_ok(p, inst, true) {
        assert(sets_ok(p, a, inst, a.ins[k]) == sets_ok(p, b, inst, b.ins[k]));
    }
    if crate::vm::spec::accept_at(p, k) {
        reveal(super::btsim::acc_rets);
        assert(super::btsim::acc_rets(p, a) == super::btsim::acc_rets(p, b));
    }
    if inst is PropWide {
        super::btpropw::lemma_pw_big(p, a, k);
        super::btpropw::lemma_pw_big(p, b, k);
    }
}

// [`bt_code`] is of the program outside UTF mode, so it cannot say which
// lookarounds a UTF program has; `bt_program_code` states it beside.
#[cfg(verus_keep_ghost)]
pub(crate) use crate::vm::bt::{utf_looks, utf_unlooked};
pub(crate) use crate::vm::bt::utf_looks_x;

/// What `bt_program_code` states of a UTF program's lookarounds beside
/// its code: the ones [`utf_looks`] admits, and without the bail class
/// none ([`utf_unlooked`]).
pub(crate) open spec fn utf_looks_ok(p: Program<u8>, bail: bool) -> bool {
    &&& utf_looks(p)
    &&& !bail ==> utf_unlooked(p)
}

/// [`utf_unlooked`], checked: [`check_bt_program`]'s, the emitter's
/// without the bail class, and the tests' filter before they call
/// `btemit::emit` on a corpus program.
pub(crate) fn utf_unlooked_x(p: &Program<u8>) -> (r: bool)
    ensures
        r == utf_unlooked(*p),
{
    if !p.utf {
        return true;
    }
    let mut k = 0;
    while k < p.insts.len()
        invariant
            k <= p.insts@.len(),
            p.utf,
            forall|j: int| 0 <= j < k ==> !(#[trigger] p.insts@[j] is LookStart) && !(p.insts@[j] is AtomicStart) && !(p.insts@[j] is AtomicEnd) && super::btutf::no_refi(p.insts@[j]),
        decreases p.insts@.len() - k,
    {
        if matches!(
            p.insts[k],
            Inst::LookStart { .. } | Inst::AtomicStart | Inst::AtomicEnd | Inst::Backref { caseless: true, .. } | Inst::BackrefList {
                caseless: true,
                ..
            } | Inst::BackrefCaseless { .. }
        ) {
            return false;
        }
        k += 1;
    }
    // Nor a condition or a counted group (BT-u-cv): their bridge is the
    // read set's, with the bail class.
    !crate::vm::bt::has_verb(p)
}

/// The words `ws` are certified for the layout `sh` ([`cert_bt`]: JS1 and
/// JS2) and are the encoder's code for `p` with the layout `l`
/// ([`bt_code`]), and `sh` is the layout's: a frame of the fixed words and
/// the variables, the block's words to the data's end, stores in the
/// result and variable words. What [`check_bt_program`] accepts; closed
/// because `bt_code` is the crate's.
pub closed spec fn bt_program_code(ws: Seq<u32>, p: Program<u8>, sh: Shape, l: BtLayout) -> bool {
    &&& exists|is: Seq<Insn>, fs: Seq<Facts>| cert_bt(ws, is, fs, sh) && bt_code(is, nonutf(p), l.lay())
    &&& utf_looks_ok(p, l.lay().bail)
    &&& sh.fw as int == 4 + nv(l.lay())
    &&& sh.bw as int == d0(l.lay()) + l.lay().data.len()
    &&& sh.slo == B_END
    &&& sh.shi as int == d0(l.lay())
    // BT-scs: a layout that narrows the view holds the whole length in
    // x12 (`btcheck::Shape`'s flag; the C side's NOTEOL premise is
    // `btcall::lemma_bt_native`'s).
    &&& l.lay().scs ==> sh.x12
    // BT-verbs-mu: a layout with the mark's words is `btsim::mark_lay`'s
    // for the program itself, so a UTF one has the bail class.
    &&& l.lay().mark ==> super::btsim::mark_lay(p, l.lay())
}

/// [`bt_program_code`]'s certified instructions, for the call's proof
/// (`btcall::lemma_bt_native`).
pub(crate) proof fn lemma_bt_program_code(ws: Seq<u32>, p: Program<u8>, sh: Shape, l: BtLayout)
    requires
        bt_program_code(ws, p, sh, l),
    ensures
        exists|is: Seq<Insn>, fs: Seq<Facts>| cert_bt(ws, is, fs, sh) && bt_code(is, nonutf(p), l.lay()),
        utf_looks_ok(p, l.lay().bail),
        l.lay().scs ==> sh.x12,
{
    reveal(bt_program_code);
}

/// [`bt_program_code`] of certified code `is` that is the encoder's for
/// `p` with the layout `l`, and a shape that is the layout's (the
/// emitter's, `btemit::emit`).
pub(crate) proof fn lemma_make_bt_program_code(ws: Seq<u32>, is: Seq<Insn>, fs: Seq<Facts>, p: Program<u8>, sh: Shape, l: BtLayout)
    requires
        cert_bt(ws, is, fs, sh),
        bt_code_u(is, p, l.lay()),
        sh.fw as int == 4 + nv(l.lay()),
        sh.bw as int == d0(l.lay()) + l.lay().data.len(),
        sh.slo == B_END,
        sh.shi as int == d0(l.lay()),
        utf_looks_ok(p, l.lay().bail),
        l.lay().scs ==> sh.x12,
    ensures
        bt_program_code(ws, p, sh, l),
        bt_program_insns(ws, is, p, sh, l),
{
    lemma_code_nonutf(is, p, l.lay());
    reveal(bt_program_code);
}

/// [`bt_program_code`] with its instructions named: the words `ws` are
/// the certified instructions `is`, which are the encoder's code for `p`
/// with the layout `l`. What the emitter knows of the operations it
/// placed (`btemit::emit`), so a theorem about one run of those
/// operations needs no other instruction sequence the words could be.
pub(crate) closed spec fn bt_program_insns(ws: Seq<u32>, is: Seq<Insn>, p: Program<u8>, sh: Shape, l: BtLayout) -> bool {
    &&& exists|fs: Seq<Facts>| cert_bt(ws, is, fs, sh)
    &&& bt_code(is, nonutf(p), l.lay())
    &&& utf_looks_ok(p, l.lay().bail)
    &&& sh.fw as int == 4 + nv(l.lay())
    &&& sh.bw as int == d0(l.lay()) + l.lay().data.len()
    &&& sh.slo == B_END
    &&& sh.shi as int == d0(l.lay())
    // BT-scs, as [`bt_program_code`].
    &&& l.lay().scs ==> sh.x12
    // BT-verbs-mu: a layout with the mark's words is `btsim::mark_lay`'s
    // for the program itself, so a UTF one has the bail class.
    &&& l.lay().mark ==> super::btsim::mark_lay(p, l.lay())
}

/// [`bt_program_insns`] opened: its instructions are certified and the
/// encoder's, and [`bt_program_code`] holds.
pub(crate) proof fn lemma_bt_program_insns(ws: Seq<u32>, is: Seq<Insn>, p: Program<u8>, sh: Shape, l: BtLayout)
    requires
        bt_program_insns(ws, is, p, sh, l),
    ensures
        exists|fs: Seq<Facts>| cert_bt(ws, is, fs, sh),
        bt_code(is, nonutf(p), l.lay()),
        bt_program_code(ws, p, sh, l),
        utf_looks_ok(p, l.lay().bail),
        l.lay().scs ==> sh.x12,
        sh.slo == B_END,
        l.lay().mark ==> super::btsim::mark_lay(p, l.lay()),
{
    reveal(bt_program_code);
}

/// [`bt_program_code`]'s instructions named: some instructions the words
/// are, of which [`bt_program_insns`] holds.
pub(crate) proof fn lemma_bt_program_code_insns(ws: Seq<u32>, p: Program<u8>, sh: Shape, l: BtLayout)
    requires
        bt_program_code(ws, p, sh, l),
    ensures
        exists|is: Seq<Insn>| bt_program_insns(ws, is, p, sh, l),
{
    reveal(bt_program_code);
    let (is, fs) = choose|is: Seq<Insn>, fs: Seq<Facts>| cert_bt(ws, is, fs, sh) && bt_code(is, nonutf(p), l.lay());
    assert(bt_program_insns(ws, is, p, sh, l));
}

/// [`check_decoded_bt`] and [`validate_bt`] over the words `ws`: the
/// layout when [`bt_program_code`] holds of it.
pub fn check_bt_program(ws: &[u32], p: &Program<u8>, code: &BtCode) -> (r: Option<BtLayout>)
    ensures
        r matches Some(l) ==> bt_program_code(ws@, *p, code.shape, l),
{
    let is = match decode_words_bt(ws) {
        Some(is) => is,
        None => return None,
    };
    if !check_decoded_bt(ws, &is, code.shape) {
        return None;
    }
    let l = match validate_bt(&is, p, code) {
        Some(l) => l,
        None => return None,
    };
    if !utf_looks_x(p) || (!l.bail && !utf_unlooked_x(p)) || super::btrecurse::has_rec_x(p) {
        return None;
    }
    // The marks' order, which `layout_base` has by proof (`mark_sites`),
    // checked again here as the tests' oracle over the corpus.
    proof {
        assert forall|s: int| 0 <= s < l.sitek@.len() implies (#[trigger] l.sitek@[s] as int) < p.insts@.len() by {
            assert(l.lay().sitek[s] == l.sitek@[s] as int);
        }
    }
    if !marks_ok_x(p, &l) {
        return None;
    }
    let nv = nv_x(&l);
    // BT-mark part 3: the data, and the stores' range, end past `B_LAST`
    // in a layout with the mark's words (`btsim::d0`).
    let d0w = d0_x(&l);
    let sh = code.shape;
    if sh.fw != 4 + nv || sh.slo != B_END || sh.shi != d0w || l.data.len() > 0x1000 || sh.bw as usize != d0w as usize
        + l.data.len() || (super::btscs::scs_flag(&l) && !sh.x12) {
        return None;
    }
    proof {
        let fs = choose|fs: Seq<Facts>| cert_bt(ws@, is@, fs, code.shape);
        lemma_code_nonutf(is@, *p, l.lay());
        assert(cert_bt(ws@, is@, fs, code.shape) && bt_code(is@, nonutf(*p), l.lay()));
        assert(l.lay().data.len() == l.data@.len());
        reveal(bt_program_code);
    }
    Some(l)
}

} // verus!
