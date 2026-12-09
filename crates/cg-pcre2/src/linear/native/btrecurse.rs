//! The backtracking profile's templates for recursion (BT-recurse, #1515,
//! docs/jit.md section 3.5): a call (`Recurse`) pushes its mark, the
//! caller's state (`spec::ChoiceC::Rec`), and goes into the group; a
//! called group's end (`GroupEnd`) finds the innermost open recursion as
//! `spec::rec_open` reads the stack and, when it is a call into the
//! group, returns from it as `spec::ret_step` and `spec::ret_config` say.
//!
//! - A call ([`call_insns`]): its charge ([`call_cost_l`],
//!   `spec::call_cost`), its frame pushed on its site, `b` to the group.
//! - A `GroupEnd` ([`end_insns`], BT-link S3, #2231): the call link's
//!   load ([`link_insns`]: the innermost open call's frame end from block
//!   word `btsim::blink`, checked against the frames' bounds and
//!   alignment, then the frame's site into x9). With none open, on past
//!   the `GroupEnd`; else a compare tree over the sites of the calls into
//!   the group, on past the `GroupEnd` when none is the call's (a call
//!   into another group). For a call into the group: the link into x14,
//!   the return's mark pushed (its snapshot is the state at the
//!   `GroupEnd`), the link's load again, the tree to call `j`'s return:
//!   the caller's variables restored from its frame but the return list's
//!   slots and the match start ([`ret_vars`], `spec::ret_config`), the
//!   link put back from the frame's aux word, the return's charge
//!   ([`ret_cost_l`]) and `b` past the call. No frame is popped.
//! - A call's or a return's mark's resume template: a charged step back
//!   (`spec::vm_back_cv`'s `Rec` arm), an atomic group mark's words.
//!
//! Sites: the calls' are `c0..e0`, the returns' `e0..m0`, past every
//! ordinary site and before the groups' marks ([`rec_sites`]), so a
//! scan of the stack ([`scan_round`], a verb's resume beside recursion
//! and `(*ACCEPT)`'s) tells a site's kind by two compares.
//!
//! Every form is one `check::wf_bt` already has. The certificate is
//! `btreccert`'s (JS1, JS2, and JS7), the run equations `btrecrun`'s
//! (JS3', against `spec::vm_run_cs`'s recursion arms). Only programs whose
//! verbs are unnamed `(*COMMIT)`, `(*PRUNE)` and `(*SKIP)` that no
//! negative lookaround or assertion condition encloses, and unnamed
//! `(*THEN)` that no lookaround encloses in a program with no
//! `ThenBranch` marker (`spec::rv_then`, BT-recurse-v's second slice),
//! are laid out
//! ([`rec_alone`], [`recs_ok`], `spec::rv_verbs`; BT-recurse-v, #1702:
//! such a verb's resume fails the open call, `btsim::vrec_insns`; the
//! first slice kept every verb out, and atomic groups and lookarounds
//! until BT-recurse-cut, #1643), and `vm::bt::bt_scan` admits them with a
//! chain map (`btchain`).

use vstd::prelude::*;

use super::btenc::V0;
#[cfg(verus_keep_ghost)]
use super::btsim::{
    BtLay, b_to, bail_pc, bc, blink, cbx, chg_insns, fsb_l, nsites, nv, push_insns, push_len,
};
use super::btvalidate::{BtLayout, b_to_x, bc_x, blink_x, cbx_x, nv_x, push_b};
use super::check::Cond;
#[cfg(verus_keep_ghost)]
use super::check::Insn;
#[cfg(verus_keep_ghost)]
use super::op::a64;
use super::op::{Op, Ops};
use crate::vm::prog::{Inst, Program, Verb};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{in_list, returns_list};

verus! {

// ---- The templates (spec) ----

/// The fuel a call into `group` takes (`spec::call_cost`), over a
/// layout's slots and registers.
pub(crate) open spec fn call_cost_l(l: BtLay, group: u32) -> int {
    l.nslots + l.nregs + group + 10
}

/// The fuel a return with `list` takes (`spec::ret_cost`).
pub(crate) open spec fn ret_cost_l(l: BtLay, list: Seq<u32>) -> int {
    l.nslots + l.nregs + 4 * list.len() + 2
}

/// The return list of a call's `returns` (`spec::returns_list`), empty
/// past the program's lists (which [`rec_ok`] refuses).
pub(crate) open spec fn rec_list(p: Program<u8>, returns: Option<u32>) -> Seq<u32> {
    match returns_list(p, returns) {
        Some(s) => s,
        None => Seq::empty(),
    }
}

/// The variables `j..` a return with `list` restores (`spec::ret_config`):
/// the slots outside the list's groups, and every register; never the
/// match start.
pub(crate) open spec fn ret_vars(l: BtLay, list: Seq<u32>, j: int) -> Seq<int>
    decreases l.nslots + l.nregs - j,
{
    if j >= l.nslots + l.nregs || j < 0 {
        Seq::empty()
    } else {
        (if j >= l.nslots || !in_list(list, j / 2) {
            seq![j]
        } else {
            Seq::empty()
        }) + ret_vars(l, list, j + 1)
    }
}

/// The calls into `group` at `k..`, in the program's order.
pub(crate) open spec fn calls_into(p: Program<u8>, group: u32, k: int) -> Seq<int>
    decreases p.insts@.len() - k,
{
    if k >= p.insts@.len() || k < 0 {
        Seq::empty()
    } else {
        (if p.insts@[k] matches Inst::Recurse { group: g, .. } && g == group {
            seq![k]
        } else {
            Seq::empty()
        }) + calls_into(p, group, k + 1)
    }
}

/// The return list of the call at `j`.
pub(crate) open spec fn list_at(p: Program<u8>, j: int) -> Seq<u32> {
    match p.insts@[j] {
        Inst::Recurse { returns, .. } => rec_list(p, returns),
        _ => Seq::empty(),
    }
}

/// Whether the layout refuses a recursion's instruction outright: never,
/// since BT-u-rec takes the bail class too. Opaque, so that [`rec_ok`]
/// keeps the shape it had when it refused the bail class
/// (`!l.bail && ..`): with that guard simply gone, the proofs that unfold
/// `btsim::inst_ok` for other instructions took far more of their rlimit
/// (`btverb::lemma_resume_bound` 25% to 78%, `btrep::lemma_resume_lazy_on`
/// past 65%); with this term they are back near main's figures.
/// [`rec_ok_x`] and the lemmas that compare two layouts or programs
/// reveal it.
#[verifier::opaque]
pub(crate) open spec fn rec_refused(p: Program<u8>, l: BtLay) -> bool {
    false
}

/// What the layout asks of a recursion's instruction at `k` (BT-recurse):
/// a call's site among the calls' (`c0..e0`), its group in the program,
/// its return list one of the program's, both charges an immediate; a
/// `GroupEnd`'s site among the returns' (`e0..m0`), fewer than 64 calls
/// into its group. With the bail class too (BT-u-rec): neither reads a
/// unit ([`rec_refused`] is false).
pub(crate) open spec fn rec_ok(p: Program<u8>, l: BtLay, k: int) -> bool {
    let n = p.insts@.len() as int;
    let s = l.site[k];
    // BT-link: the layout has the call link's word.
    !rec_refused(p, l) && l.rec && match p.insts@[k] {
        Inst::Recurse { group, target, returns } => {
            &&& (target as int) < n && k + 1 < n
            &&& 0 <= l.c0 <= s < l.e0
            &&& call_cost_l(l, group) < 0x1000
            &&& returns_list(p, returns) is Some
            &&& ret_cost_l(l, rec_list(p, returns)) < 0x1000
        },
        Inst::GroupEnd { group } => {
            &&& k + 1 < n
            &&& 0 <= l.c0 <= l.e0 <= s < l.m0 <= nsites(l)
            &&& l.m0 <= 255
            &&& calls_into(p, group, 0).len() < 64
        },
        _ => false,
    }
}

/// The calls' and the returns' sites' order (BT-recurse): `c0..e0` are
/// the calls', `e0..m0` the returns'.
/// Over the layout's sites, bounds, context map and bail flag only
/// ([`recs_at`]), so that a layout placed again keeps it.
pub(crate) open spec fn recs_ok(p: Program<u8>, l: BtLay) -> bool {
    recs_at(p, l.sitek, l.c0, l.e0, l.m0, l.ctx, l.bail)
}

/// The verbs beside recursion (BT-recurse-v, BT-recurse-then): no
/// [`rec_cut`] verb ([`rec_alone`]), or, outside UTF mode (a layout with
/// no bail class, `btemit::emit_layout`), a program of `spec_rt::rt_ok`
/// over the context map: scoped `(*THEN)`s and their markers, calls made
/// outside every context (#2423).
pub(crate) open spec fn rec_adm(p: Program<u8>, ctx: Seq<int>, bail: bool) -> bool {
    rec_alone(p) || (!bail && crate::vm::spec_rt::rt_ok(p, ctx))
}

/// [`recs_ok`] over the sites `sitek`; opaque, so that the proofs that
/// unfold the code (`btsim::marks_ok`) do not carry its quantifier.
#[verifier::opaque]
pub(crate) open spec fn recs_at(p: Program<u8>, sitek: Seq<int>, c0: int, e0: int, m0: int, ctx: Seq<int>, bail: bool) -> bool {
    &&& !crate::vm::spec::no_recurse(p) ==> rec_adm(p, ctx, bail)
    // BT-link S2: and no variable-length lookbehind beside recursion
    // (the route's refusal too, `vm::bt`'s `vb && rec`).
    &&& !crate::vm::spec::no_recurse(p) ==> rec_vfree(p)
    &&& 0 <= c0 <= e0 <= m0
    &&& forall|s: int|
        0 <= s < sitek.len() ==> ((c0 <= s < e0) == (p.insts@[#[trigger] sitek[s]] is Recurse)) && ((e0 <= s < m0)
            == (p.insts@[sitek[s]] is GroupEnd))
}

/// [`recs_ok`], checked: every site in `c0..e0` a call's and every site
/// in `e0..m0` a `GroupEnd`'s, and no other.
pub(crate) fn recs_ok_x(p: &Program<u8>, l: &BtLayout) -> (r: bool)
    requires
        forall|s: int| 0 <= s < l.sitek@.len() ==> (#[trigger] l.sitek@[s] as int) < p.insts@.len(),
    ensures
        r ==> recs_ok(*p, l.lay()),
{
    let ghost lay = l.lay();
    reveal(recs_at);
    assert(lay.sitek.len() == l.sitek@.len());
    if has_rec_x(p) {
        // BT-recurse-then (#2423): or a program of `spec_rt::rt_ok`
        // outside UTF mode.
        let adm = rec_alone_x(p) || (!l.bail && l.ctx.len() == p.insts.len() && p.insts.len() < 0x1000 && rt_ok_x(
            p,
            &l.ctx,
        ));
        if !adm || !rec_vfree_x(p) {
            return false;
        }
    }
    if l.c0 > l.e0 || l.e0 > l.m0 {
        return false;
    }
    let ns = l.sitek.len();
    let mut s = 0;
    while s < ns
        invariant
            ns == l.sitek@.len() == lay.sitek.len(),
            lay == l.lay(),
            s <= ns,
            0 <= lay.c0 <= lay.e0 <= lay.m0,
            forall|s: int| 0 <= s < l.sitek@.len() ==> (#[trigger] l.sitek@[s] as int) < p.insts@.len(),
            forall|t: int|
                0 <= t < s ==> ((lay.c0 <= t < lay.e0) == (p.insts@[#[trigger] lay.sitek[t]] is Recurse)) && ((lay.e0
                    <= t < lay.m0) == (p.insts@[lay.sitek[t]] is GroupEnd)),
        decreases ns - s,
    {
        let k = l.sitek[s];
        assert(lay.sitek[s as int] == k as int);
        let call = matches!(p.insts[k], Inst::Recurse { .. });
        let end = matches!(p.insts[k], Inst::GroupEnd { .. });
        let ic = l.c0 as usize <= s && s < l.e0 as usize;
        let ie = l.e0 as usize <= s && s < l.m0 as usize;
        if call != ic || end != ie {
            proof {
                reveal(recs_at);
                let t = s as int;
                assert(0 <= t < lay.sitek.len());
                assert(call == (p.insts@[lay.sitek[t]] is Recurse));
                assert(end == (p.insts@[lay.sitek[t]] is GroupEnd));
                assert(ic == (lay.c0 <= t < lay.e0));
                assert(ie == (lay.e0 <= t < lay.m0));
            }
            return false;
        }
        s += 1;
    }
    true
}

/// A call's template at `q` past its head's charge: its charge, the call
/// link into x14 (BT-link: the frame keeps the parent's link in word 2),
/// its frame pushed on its site, the new frame's end (x16) stored as the
/// link, `b` to the group.
pub(crate) open spec fn call_insns(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    match p.insts@[k] {
        Inst::Recurse { group, target, .. } => chg_insns(q, call_cost_l(l, group)) + seq![
            Insn::LdrBlk { t: 14, k: blink(l) as u32 },
        ] + push_insns(q + 3, l.site[k], l) + seq![
            Insn::StrBlk { t: 16, k: blink(l) as u32 },
            b_to(q + 4 + push_len(l), l.heads[target as int]),
        ],
        _ => Seq::empty(),
    }
}

/// A call's words.
pub(crate) open spec fn call_len(l: BtLay) -> int {
    5 + push_len(l)
}

/// The repush loop at `q`: while x15 is not x14 (`cmp x15, x14; b.eq
/// done`), a charged call puts the next frame above the top back (`add
/// x16, x6, #FS; cmp x16, x7; b.hi BAIL; mov x6, x16`, no store), x15 one
/// down, and round again.
pub(crate) open spec fn repush_loop(q: int, l: BtLay, done: int) -> Seq<Insn> {
    seq![
        Insn::CmpReg { n: 15, m: 14 },
        bc(q + 1, Cond::Eq, done),
        Insn::SubsW8 { imm: 1 },
        bc(q + 3, Cond::Lo, bail_pc()),
        Insn::AddImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 7 },
        bc(q + 6, Cond::Hi, bail_pc()),
        Insn::Mov { d: 6, s: 16 },
        Insn::SubImm { d: 15, n: 15, imm: 1 },
        b_to(q + 9, q),
    ]
}

/// The restore of the variables `vs[i..]` from the frame at x16.
pub(crate) open spec fn restore_vars(vs: Seq<int>, i: int) -> Seq<Insn>
    decreases vs.len() - i,
{
    if i >= vs.len() || i < 0 {
        Seq::empty()
    } else {
        seq![Insn::FrLdr { t: 11, k: (4 + vs[i]) as u32 }, Insn::StrBlk { t: 11, k: (V0 + vs[i]) as u32 }]
            + restore_vars(vs, i + 1)
    }
}

/// The return from the call at `j`, at `at`: the restore, the call's
/// frame's word 2 (its parent's link) stored as the link (BT-link), the
/// return's charge and `b` past the call. x16 is at the call's frame
/// (the link's load, [`link_insns`]).
pub(crate) open spec fn ret_insns(p: Program<u8>, l: BtLay, j: int, at: int) -> Seq<Insn> {
    let list = list_at(p, j);
    let vs = ret_vars(l, list, 0);
    let u = at + 2 * vs.len() + 2;
    restore_vars(vs, 0) + seq![
        Insn::FrLdr { t: 11, k: 2 },
        Insn::StrBlk { t: 11, k: blink(l) as u32 },
        Insn::SubsW8 { imm: ret_cost_l(l, list) as u32 },
        bc(u + 1, Cond::Lo, bail_pc()),
        b_to(u + 2, l.heads[j + 1]),
    ]
}

/// A return's words.
pub(crate) open spec fn ret_len(p: Program<u8>, l: BtLay, j: int) -> int {
    2 * ret_vars(l, list_at(p, j), 0).len() + 5int
}

/// The returns from the calls `cs[i..]`, the first at `at`.
pub(crate) open spec fn rets_insns(p: Program<u8>, l: BtLay, cs: Seq<int>, i: int, at: int) -> Seq<Insn>
    decreases cs.len() - i,
{
    if i >= cs.len() || i < 0 {
        Seq::empty()
    } else {
        ret_insns(p, l, cs[i], at) + rets_insns(p, l, cs, i + 1, at + ret_len(p, l, cs[i]))
    }
}

/// The returns' words from `cs[i..]`.
pub(crate) open spec fn rets_len(p: Program<u8>, l: BtLay, cs: Seq<int>, i: int) -> int
    decreases cs.len() - i,
{
    if i >= cs.len() || i < 0 {
        0
    } else {
        ret_len(p, l, cs[i]) + rets_len(p, l, cs, i + 1)
    }
}

/// The compare tree over the calls `cs[i..]` at `at`: each call's site,
/// to its return at `rj` on.
pub(crate) open spec fn tree_insns(p: Program<u8>, l: BtLay, cs: Seq<int>, i: int, at: int, rj: int) -> Seq<Insn>
    decreases cs.len() - i,
{
    if i >= cs.len() || i < 0 {
        Seq::empty()
    } else {
        seq![Insn::CmpImm { n: 9, imm: l.site[cs[i]] as u32 }, bc(at + 1, Cond::Eq, rj)] + tree_insns(
            p,
            l,
            cs,
            i + 1,
            at + 2,
            rj + ret_len(p, l, cs[i]),
        )
    }
}

/// The scan's round at `d`: a pop (to `none` with no frame left) that
/// reads the site; an ordinary site's or a group mark's round ends there,
/// a return's mark raises the level, a call's ends the scan at `d + 17`
/// with no level left or lowers it.
pub(crate) open spec fn scan_round(d: int, l: BtLay, none: int) -> Seq<Insn> {
    seq![
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(d + 2, Cond::Lo, none),
        Insn::Mov { d: 6, s: 16 },
        Insn::SubImm { d: 14, n: 14, imm: 1 },
        Insn::FrLdr { t: 9, k: 0 },
        Insn::CmpImm { n: 9, imm: l.c0 as u32 },
        bc(d + 7, Cond::Lo, d),
        Insn::CmpImm { n: 9, imm: l.e0 as u32 },
        bc(d + 9, Cond::Lo, d + 14),
        Insn::CmpImm { n: 9, imm: (l.m0 - 1) as u32 },
        bc(d + 11, Cond::Hi, d),
        Insn::AddImm { d: 15, n: 15, imm: 1 },
        b_to(d + 13, d),
        cbx(d + 14, 15, false, d + 17),
        Insn::SubImm { d: 15, n: 15, imm: 1 },
        b_to(d + 16, d),
    ]
}

/// The call link's load at `q` (BT-link S3): x16 from the link's word;
/// with no open call (0, not above the region's base) to `none`; the
/// open call's frame end at most the limit and word-aligned, else the
/// bail exit; x16 one frame down, at the call's frame, in the region;
/// its site into x9 (the checker's facts `g4`, `le7`, `a9`, `al16`, `lk`
/// and `fx`, BT-link S1).
pub(crate) open spec fn link_insns(q: int, l: BtLay, none: int) -> Seq<Insn> {
    seq![
        Insn::LdrBlk { t: 16, k: blink(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 2, Cond::Ls, none),
        Insn::CmpReg { n: 16, m: 7 },
        bc(q + 4, Cond::Hi, bail_pc()),
        Insn::AndX9X16,
        cbx(q + 6, 9, true, bail_pc()),
        Insn::SubImm { d: 16, n: 16, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 9, Cond::Lo, bail_pc()),
        Insn::FrLdr { t: 9, k: 0 },
    ]
}

/// The link's load's words.
pub(crate) open spec fn link_len() -> int {
    11
}

/// Where a `GroupEnd`'s template at `q` over `m` calls into its group
/// pushes the return's mark: past the link's load, the first compare and
/// its `b` past the `GroupEnd`.
pub(crate) open spec fn end_r(q: int, m: int) -> int {
    q + 12 + 2 * m
}

/// Where a `GroupEnd`'s template at `q` over `m` calls has its returns.
pub(crate) open spec fn end_r0(l: BtLay, q: int, m: int) -> int {
    end_r(q, m) + 1 + push_len(l) + 12 + 2 * m
}

/// A `GroupEnd`'s template at `q` past its head's charge (see the module's
/// doc): the link's load (to the next head with no open call), a compare
/// over the calls into the group to the return's path, else `b` to the
/// next head. The return's path: the link into x14, the return's mark
/// pushed, the link's load again (the push moved x16), the compare tree
/// to the call's return (else the bail exit), the returns.
pub(crate) open spec fn end_insns(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    match p.insts@[k] {
        Inst::GroupEnd { group } => {
            let cs = calls_into(p, group, 0);
            let m = cs.len() as int;
            let nx = l.heads[k + 1];
            let r = end_r(q, m);
            let a = r + 1 + push_len(l);
            let t2 = a + 11;
            let r0 = end_r0(l, q, m);
            link_insns(q, l, nx) + super::btsim::ctree_insns(l, cs, 0, q + 11, r) + seq![b_to(q + 11 + 2 * m, nx)]
                + seq![Insn::LdrBlk { t: 14, k: blink(l) as u32 }] + push_insns(r + 1, l.site[k], l) + link_insns(
                a,
                l,
                bail_pc(),
            ) + tree_insns(p, l, cs, 0, t2, r0) + seq![b_to(t2 + 2 * m, bail_pc())] + rets_insns(p, l, cs, 0, r0)
        },
        _ => Seq::empty(),
    }
}

/// A `GroupEnd`'s words.
pub(crate) open spec fn end_len(p: Program<u8>, l: BtLay, group: u32) -> int {
    let cs = calls_into(p, group, 0);
    push_len(l) + 25 + 4 * cs.len() + rets_len(p, l, cs, 0)
}

/// The template of the recursion's instruction at `k` at `q`.
pub(crate) open spec fn rec_insns(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    match p.insts@[k] {
        Inst::Recurse { .. } => call_insns(p, l, k, q),
        _ => end_insns(p, l, k, q),
    }
}

/// The resume template of a call's or a return's mark at `q`: a charged
/// step, the frame's word 2 (which the backtrack routine left in x14)
/// stored as the call link (BT-link), then back.
pub(crate) open spec fn rec_res_insns(l: BtLay, q: int) -> Seq<Insn> {
    chg_insns(q, 1) + seq![
        Insn::AddImm { d: 11, n: 14, imm: 0 },
        Insn::StrBlk { t: 11, k: blink(l) as u32 },
        b_to(q + 4, l.back),
    ]
}

/// No variable-length lookbehind (`btvlb::vlb_at`) in `p` (BT-link S2):
/// a program with recursion has none, so no lookbehind's retry or cut
/// meets the call link.
pub(crate) open spec fn rec_vfree(p: Program<u8>) -> bool {
    forall|k: int| 0 <= k < p.insts@.len() ==> !#[trigger] super::btvlb::vlb_at(p, k)
}

/// [`rec_vfree`], checked.
pub(crate) fn rec_vfree_x(p: &Program<u8>) -> (r: bool)
    ensures
        r == rec_vfree(*p),
{
    let n = p.insts.len();
    let mut k = 0;
    while k < n
        invariant
            n == p.insts@.len(),
            k <= n,
            forall|j: int| 0 <= j < k ==> !#[trigger] super::btvlb::vlb_at(*p, j),
        decreases n - k,
    {
        if super::btvlb::vlb_at_x(p, k) {
            return false;
        }
        k += 1;
    }
    true
}

/// A layout with the call link's word has no variable-length lookbehind
/// (BT-link S2, [`rec_vfree`]).
pub(crate) proof fn lemma_rec_vfree(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int)
    requires
        super::btsim::bt_code(is, p, l),
        l.rec,
        0 <= k < p.insts@.len(),
    ensures
        !super::btvlb::vlb_at(p, k),
{
    assert(super::btsim::bt_code_u(is, p, l));
    assert(super::btsim::marks_ok(p, l));
    assert(recs_ok(p, l));
    reveal(recs_at);
}

// ---- The builders ----

/// Whether `p` has a recursion's instruction (BT-recurse): its layout is
/// one with verbs, whose answers are stated over `vm_run_cv`.
pub(crate) fn has_rec_x(p: &Program<u8>) -> (r: bool)
    ensures
        r == !crate::vm::spec::no_recurse(*p),
{
    let mut k = 0;
    while k < p.insts.len()
        invariant
            k <= p.insts@.len(),
            forall|j: int| 0 <= j < k ==> !crate::vm::spec::recurse_inst(#[trigger] p.insts@[j]),
        decreases p.insts@.len() - k,
    {
        if matches!(p.insts[k], Inst::Recurse { .. } | Inst::GroupEnd { .. }) {
            proof {
                assert(crate::vm::spec::recurse_inst(p.insts@[k as int]));
            }
            return true;
        }
        k += 1;
    }
    false
}

/// A verb BT-recurse keeps out of a program with recursion: since
/// BT-recurse-v, one `spec::rv_verb` does not admit (the `(*THEN)`
/// markers, a `(*THEN)` inside a lookaround or in a program with a
/// marker, another verb inside a negative lookaround or an assertion
/// condition, a named verb, `(*ACCEPT)`). Atomic groups and the
/// lookarounds the state model runs as groups are taken beside recursion
/// since BT-recurse-cut's first slice: their marks are frames whose sites
/// are past the recursion's (`rec_sites`), which a `GroupEnd`'s scan
/// steps over as `spec::rec_open` does, and their cut keeps the run's
/// levels balanced under the chain map (`levels::lemma_lv_close`). An
/// unnamed `(*ACCEPT)` is taken beside recursion since BT-accept-rec
/// (#1771): it has no choice point, and outside every lookaround it
/// returns through the open call (`btsim::acc_rec_insns`); the layout
/// refuses one inside a lookaround (`btsim::accept_ok`). A
/// `(*MARK:NAME)` is taken beside recursion since BT-mark-rec (#2328,
/// `spec::mark_only`): it does not cut, and its mark word sits below the
/// link word, outside what a call saves and a return restores
/// ([`ret_vars`]), so a mark set inside a call is kept past its return
/// as `spec::ret_config` keeps it. A `(*SKIP:NAME)` is taken beside
/// recursion since BT-skipname-rec (#2329): its resume template bails at
/// a call's or a return's frame and at its mark cuts as a cutting verb
/// with no scope does here (`btskipn::skipn_res_insns`).
pub(crate) open spec fn rec_cut<U>(p: Program<U>, k: int) -> bool {
    &&& p.insts@[k] is Verb
    &&& !crate::vm::spec::rv_verb(p, k)
    &&& !crate::vm::spec::accept_at(p, k)
    &&& crate::vm::spec::mark_only(p, k) is None
    &&& crate::vm::spec::skip_named(p, k) is None
}

/// A program with no [`rec_cut`] instruction (BT-recurse): each verb's
/// boundary is the open call's mark (`spec::lemma_rv_boundary`, the scan
/// a `GroupEnd`'s template runs), so its run with the static boundaries
/// is its run with verbs (`spec::lemma_run_cs_nv`).
pub(crate) open spec fn rec_alone<U>(p: Program<U>) -> bool {
    forall|k: int| 0 <= k < p.insts@.len() ==> !#[trigger] rec_cut(p, k)
}

/// [`recs_ok`] reads only the instructions of the program.
pub(crate) proof fn lemma_recs_same(p: Program<u8>, q: Program<u8>, l: BtLay)
    requires
        p.insts == q.insts,
    ensures
        recs_ok(p, l) == recs_ok(q, l),
{
    reveal(recs_at);
    assert(crate::vm::spec::no_recurse(q) == crate::vm::spec::no_recurse(p));
    assert(p.insts@ == q.insts@);
    assert forall|k: int| 0 <= k < p.insts@.len() implies #[trigger] rec_cut(q, k) == rec_cut(p, k) by {
        lemma_rv_same(p, q, k);
        assert(p.insts@[k] == q.insts@[k]);
    }
    if rec_alone(p) {
        assert forall|k: int| 0 <= k < q.insts@.len() implies !#[trigger] rec_cut(q, k) by {
            assert(rec_cut(q, k) == rec_cut(p, k));
        }
    }
    if rec_alone(q) {
        assert forall|k: int| 0 <= k < p.insts@.len() implies !#[trigger] rec_cut(p, k) by {
            assert(rec_cut(q, k) == rec_cut(p, k));
        }
    }
    assert(rec_alone(q) == rec_alone(p));
    // BT-link S2: `vlb_at` reads only the instructions.
    assert forall|k: int| 0 <= k < p.insts@.len() implies #[trigger] super::btvlb::vlb_at(q, k)
        == super::btvlb::vlb_at(p, k) by {
        let np = super::btsim::nonutf(p);
        let nq = super::btsim::nonutf(q);
        assert(np.insts@ == nq.insts@);
        assert(!np.utf && !nq.utf);
        assert(crate::vm::spec_vlb::look_v_at(np, k) == crate::vm::spec_vlb::look_v_at(nq, k));
    }
    if rec_vfree(p) {
        assert forall|k: int| 0 <= k < q.insts@.len() implies !#[trigger] super::btvlb::vlb_at(q, k) by {
            assert(super::btvlb::vlb_at(q, k) == super::btvlb::vlb_at(p, k));
        }
    }
    if rec_vfree(q) {
        assert forall|k: int| 0 <= k < p.insts@.len() implies !#[trigger] super::btvlb::vlb_at(p, k) by {
            assert(super::btvlb::vlb_at(q, k) == super::btvlb::vlb_at(p, k));
        }
    }
    assert(rec_vfree(q) == rec_vfree(p));
    // BT-recurse-then (#2423): `spec_rt::rt_ok` reads the instructions
    // and the map only.
    lemma_rt_same(p, q, l.ctx);
    assert(rec_adm(p, l.ctx, l.bail) == rec_adm(q, l.ctx, l.bail));
}

/// `spec_rt::rt_ok` reads only the instructions of the program
/// (BT-recurse-then, #2423).
pub(crate) proof fn lemma_rt_same(p: Program<u8>, q: Program<u8>, ctx: Seq<int>)
    requires
        p.insts == q.insts,
    ensures
        crate::vm::spec_rt::rt_ok(p, ctx) == crate::vm::spec_rt::rt_ok(q, ctx),
{
    assert(p.insts@ == q.insts@);
    assert forall|k: int| 0 <= k < p.insts@.len() implies #[trigger] crate::vm::spec_rt::rt_at(p, ctx, k)
        == crate::vm::spec_rt::rt_at(q, ctx, k) by {
        lemma_rv_same(p, q, k);
        assert(crate::vm::spec::verb_kind(p, k) == crate::vm::spec::verb_kind(q, k));
        assert(p.insts@[k] == q.insts@[k]);
        super::btsim::lemma_then_scope_same(p, q, ctx, ctx[k]);
        if let Inst::Recurse { target, .. } = p.insts@[k] {
            super::btsim::lemma_at_ctx_same(p, q, ctx, -1, target as int);
        }
    }
    if crate::vm::spec_rt::rt_ok(p, ctx) {
        assert forall|k: int| 0 <= k < q.insts@.len() implies #[trigger] crate::vm::spec_rt::rt_at(q, ctx, k) by {
            assert(crate::vm::spec_rt::rt_at(p, ctx, k));
        }
    }
    if crate::vm::spec_rt::rt_ok(q, ctx) {
        assert forall|k: int| 0 <= k < p.insts@.len() implies #[trigger] crate::vm::spec_rt::rt_at(p, ctx, k) by {
            assert(crate::vm::spec_rt::rt_at(q, ctx, k));
        }
    }
}

/// `spec::rv_verb` reads only the instructions of the program.
proof fn lemma_rv_same(p: Program<u8>, q: Program<u8>, k: int)
    requires
        p.insts == q.insts,
    ensures
        crate::vm::spec::rv_verb(p, k) == crate::vm::spec::rv_verb(q, k),
{
    assert(crate::vm::spec::verb_kind(p, k) == crate::vm::spec::verb_kind(q, k));
    if crate::vm::spec::rv_free(p, k) {
        assert forall|s: int| 0 <= s < q.insts@.len() implies (#[trigger] q.insts@[s] matches Inst::LookStart {
            look,
            end,
            cond_no,
        } ==> (s < k < end as int ==> !look.negated && cond_no is None)) by {
            assert(p.insts@[s] == q.insts@[s]);
        }
    }
    if crate::vm::spec::rv_free(q, k) {
        assert forall|s: int| 0 <= s < p.insts@.len() implies (#[trigger] p.insts@[s] matches Inst::LookStart {
            look,
            end,
            cond_no,
        } ==> (s < k < end as int ==> !look.negated && cond_no is None)) by {
            assert(p.insts@[s] == q.insts@[s]);
        }
    }
    lemma_rv_then_same(p, q, k);
    lemma_rv_then_same(q, p, k);
}

/// `spec::rv_then` reads only the instructions of the program.
proof fn lemma_rv_then_same(p: Program<u8>, q: Program<u8>, k: int)
    requires
        p.insts == q.insts,
    ensures
        crate::vm::spec::rv_then(p, k) ==> crate::vm::spec::rv_then(q, k),
{
    if crate::vm::spec::rv_then(p, k) {
        assert forall|s: int| 0 <= s < q.insts@.len() implies (#[trigger] q.insts@[s] matches Inst::LookStart {
            end,
            ..
        } ==> !(s < k <= end as int)) by {
            assert(p.insts@[s] == q.insts@[s]);
        }
        assert forall|t: int| 0 <= t < q.insts@.len() implies #[trigger] crate::vm::spec::verb_kind(q, t) != Some(
            crate::vm::spec::VerbKind::Branch,
        ) by {
            assert(crate::vm::spec::verb_kind(p, t) == crate::vm::spec::verb_kind(q, t));
        }
    }
}

/// A program with recursion that [`recs_ok`] admits is a [`rec_adm`]
/// one: no [`rec_cut`] verb, or (BT-recurse-then, #2423) outside UTF
/// mode a program of `spec_rt::rt_ok`.
pub(crate) proof fn lemma_rec_split(p: Program<u8>, l: BtLay)
    requires
        recs_ok(p, l),
        !crate::vm::spec::no_recurse(p),
    ensures
        rec_alone(p) || (!l.bail && crate::vm::spec_rt::rt_ok(p, l.ctx)),
{
    reveal(recs_at);
}

/// A program of `spec_rt::rt_ok` has no named verb (BT-recurse-then):
/// each verb is one `spec::verb_kind` names.
pub(crate) proof fn lemma_rt_unnamed<U>(p: Program<U>, ctx: Seq<int>, k: int)
    requires
        crate::vm::spec_rt::rt_ok(p, ctx),
        0 <= k < p.insts@.len(),
    ensures
        crate::vm::spec::mark_name(p, k) is None,
        crate::vm::spec::skip_named(p, k) is None,
        !crate::vm::spec::accept_at(p, k),
{
    assert(crate::vm::spec_rt::rt_at(p, ctx, k));
}

/// A program with recursion and no [`rec_cut`] verb has only the verbs
/// `spec::rv_verbs` admits (BT-recurse-v).
pub(crate) proof fn lemma_rec_rv(p: Program<u8>, l: BtLay)
    requires
        recs_ok(p, l),
        !crate::vm::spec::no_recurse(p),
        rec_alone(p),
    ensures
        crate::vm::spec::rv_verbs(p),
{
    assert forall|k: int| 0 <= k < p.insts@.len() && #[trigger] crate::vm::spec::verb_kind(p, k) is Some implies crate::vm::spec::rv_verb(
        p,
        k,
    ) by {
        assert(!rec_cut(p, k));
        assert(p.insts@[k] is Verb);
    }
}

/// A verb beside recursion that sets a mark is a `(*MARK:NAME)`
/// (BT-mark-rec, #2328): a named `(*COMMIT)`, `(*PRUNE)` or `(*THEN)`
/// is a [`rec_cut`] one, so any other verb sets none; a program of
/// `spec_rt::rt_ok` has no named verb at all (BT-recurse-then).
pub(crate) proof fn lemma_rec_named(p: Program<u8>, l: BtLay, k: int)
    requires
        recs_ok(p, l),
        !crate::vm::spec::no_recurse(p),
        0 <= k < p.insts@.len(),
        crate::vm::spec::verb_kind_m(p, k) is Some,
        crate::vm::spec::verb_kind_m(p, k) != Some(crate::vm::spec::VerbKind::Mark),
    ensures
        crate::vm::spec::mark_name(p, k) is None,
{
    lemma_rec_split(p, l);
    if rec_alone(p) {
        assert(!rec_cut(p, k));
    } else {
        lemma_rt_unnamed(p, l.ctx, k);
    }
}

/// The verbs of a program with recursion (BT-mark-rec, #2328), as
/// `spec_csm_rv::lemma_run_csm_rv` asks of them: each unnamed one is one
/// `spec::rv_verb` admits and each that sets a mark is a `(*MARK:NAME)`
/// (`spec::mark_only`), both because no instruction is a [`rec_cut`]
/// one. A `(*SKIP:NAME)` may sit beside recursion since #2329 (the
/// layout's no lookaround then, `btskipn::lemma_skip_no_look`).
pub(crate) proof fn lemma_rec_marks(p: Program<u8>, l: BtLay)
    requires
        recs_ok(p, l),
        !crate::vm::spec::no_recurse(p),
        // BT-recurse-then (#2423): a program that sets a mark or has a
        // `(*SKIP:NAME)`, which no `spec_rt::rt_ok` program does.
        super::btskipn::mk(p),
    ensures
        crate::vm::spec::rv_verbs(p),
        forall|k: int|
            0 <= k < p.insts@.len() && #[trigger] crate::vm::spec::mark_name(p, k) is Some
                ==> crate::vm::spec::mark_only(p, k) is Some,
{
    lemma_rec_split(p, l);
    if !rec_alone(p) {
        assert(crate::vm::spec::no_mark(p)) by {
            assert forall|k: int| 0 <= k < p.insts@.len() implies #[trigger] crate::vm::spec::mark_name(p, k) is None by {
                lemma_rt_unnamed(p, l.ctx, k);
            }
        }
        assert(crate::vm::spec::no_skip_name(p)) by {
            assert forall|k: int| 0 <= k < p.insts@.len() implies #[trigger] crate::vm::spec::skip_named(p, k) is None by {
                lemma_rt_unnamed(p, l.ctx, k);
            }
        }
        assert(false);
    }
    lemma_rec_rv(p, l);
    assert forall|k: int|
        0 <= k < p.insts@.len() && #[trigger] crate::vm::spec::mark_name(p, k) is Some implies crate::vm::spec::mark_only(
        p,
        k,
    ) is Some by {
        assert(!rec_cut(p, k));
    }
}

/// Whether no negative lookaround and no assertion condition encloses
/// the instruction at `k` (`spec::rv_free`, BT-recurse-v).
pub(crate) fn rv_free_x<U>(p: &Program<U>, k: usize) -> (r: bool)
    ensures
        r == crate::vm::spec::rv_free(*p, k as int),
{
    let mut s = 0;
    while s < p.insts.len()
        invariant
            s <= p.insts@.len(),
            forall|t: int|
                0 <= t < s ==> (#[trigger] p.insts@[t] matches Inst::LookStart { look, end, cond_no } ==> (t < k < end as int
                    ==> !look.negated && cond_no is None)),
        decreases p.insts@.len() - s,
    {
        if let Inst::LookStart { look, end, cond_no } = p.insts[s] {
            if s < k && k < end as usize && (look.negated || cond_no.is_some()) {
                return false;
            }
        }
        s += 1;
    }
    true
}

/// Whether no lookaround encloses the instruction at `k` and `p` has no
/// `ThenBranch` marker (`spec::rv_then`, BT-recurse-v's second slice).
pub(crate) fn rv_then_x<U>(p: &Program<U>, k: usize) -> (r: bool)
    ensures
        r == crate::vm::spec::rv_then(*p, k as int),
{
    let mut s = 0;
    while s < p.insts.len()
        invariant
            s <= p.insts@.len(),
            forall|t: int|
                0 <= t < s ==> (#[trigger] p.insts@[t] matches Inst::LookStart { end, .. } ==> !(t < k <= end as int)),
            forall|t: int| 0 <= t < s ==> #[trigger] crate::vm::spec::verb_kind(*p, t) != Some(crate::vm::spec::VerbKind::Branch),
        decreases p.insts@.len() - s,
    {
        match p.insts[s] {
            Inst::LookStart { end, .. } => {
                if s < k && k <= end as usize {
                    return false;
                }
            },
            Inst::Verb { verb: Verb::ThenBranch, name } => {
                if name.is_none() {
                    proof {
                        assert(crate::vm::spec::verb_kind(*p, s as int) == Some(crate::vm::spec::VerbKind::Branch));
                    }
                    return false;
                }
            },
            _ => {},
        }
        s += 1;
    }
    true
}

/// Whether `p` has no [`rec_cut`] verb ([`rec_alone`], BT-recurse-cut,
/// BT-recurse-v): what its recursion's templates may meet on the stack is
/// ordinary frames, verbs' frames, recursion's marks and the groups'
/// marks. It runs [`rv_free_x`] or [`rv_then_x`], one pass over the
/// program, per verb, so its cost is the program's length times its
/// verbs'; `vm::bt::bt_scan`
/// calls it only for programs of at most 0x1000 instructions, and the
/// layout's [`recs_ok_x`] only for programs `bt_scan` took.
pub(crate) fn rec_alone_x<U>(p: &Program<U>) -> (r: bool)
    ensures
        r == rec_alone(*p),
{
    let mut k = 0;
    while k < p.insts.len()
        invariant
            k <= p.insts@.len(),
            forall|j: int| 0 <= j < k ==> !#[trigger] rec_cut(*p, j),
        decreases p.insts@.len() - k,
    {
        if let Inst::Verb { verb, name } = p.insts[k] {
            let cut = match verb {
                Verb::Commit | Verb::Prune => name.is_some() || !rv_free_x(p, k),
                // A `(*SKIP:NAME)` (BT-skipname-rec, #2329).
                Verb::Skip => name.is_none() && !rv_free_x(p, k),
                Verb::Then => name.is_some() || !rv_then_x(p, k),
                // An unnamed `(*ACCEPT)` (BT-accept-rec).
                Verb::Accept => name.is_some(),
                // A `(*MARK:NAME)` (BT-mark-rec, #2328, `spec::mark_only`).
                Verb::Mark => name.is_none(),
                _ => true,
            };
            if cut {
                proof {
                    assert(rec_cut(*p, k as int));
                }
                return false;
            }
        }
        k += 1;
    }
    true
}

/// Whether `spec_rt::rt_at` holds at `k` over the context map `ctx`
/// (BT-recurse-then, #2423): true only where it does.
fn rt_at_x<U>(p: &Program<U>, ctx: &Vec<i64>, k: usize) -> (r: bool)
    requires
        ctx@.len() == p.insts@.len(),
        p.insts@.len() < 0x1000,
        k < p.insts@.len(),
    ensures
        r ==> crate::vm::spec_rt::rt_at(*p, super::btscope::ctx_view(ctx@), k as int),
{
    let ghost cv = super::btscope::ctx_view(ctx@);
    proof {
        assert(cv[k as int] == ctx@[k as int] as int);
    }
    match p.insts[k] {
        Inst::Jump(_) | Inst::Split { .. } | Inst::Fail | Inst::Match | Inst::Assert(_) | Inst::WordBoundary { .. }
        | Inst::UcpWordBoundary { .. } | Inst::GroupEnd { .. } => true,
        Inst::Recurse { target, .. } => ctx[k] == -1 && super::btscope::at_ctx_x(p, ctx, -1, target as i64),
        Inst::Verb { verb, name } => {
            if name.is_some() {
                return false;
            }
            match verb {
                Verb::Commit | Verb::Prune | Verb::Skip => rv_free_x(p, k),
                Verb::Then => rv_then_x(p, k) || super::btscope::then_scope_x(p, ctx, ctx[k]) >= 0,
                Verb::ThenBranch | Verb::ThenGroupEnd => true,
                _ => false,
            }
        },
        Inst::RegSet { .. } | Inst::RegIncr { .. } | Inst::RegSavePos { .. } | Inst::Save(_) | Inst::Capture { .. }
        | Inst::SetStart => true,
        _ => super::btnapl::local_x(p.insts[k]),
    }
}

/// Whether `spec_rt::rt_ok` holds over the context map `ctx`
/// (BT-recurse-then, #2423): true only where it does. One pass, each
/// call's and each `(*THEN)`'s check a walk of at most the program.
pub(crate) fn rt_ok_x<U>(p: &Program<U>, ctx: &Vec<i64>) -> (r: bool)
    requires
        ctx@.len() == p.insts@.len(),
        p.insts@.len() < 0x1000,
    ensures
        r ==> crate::vm::spec_rt::rt_ok(*p, super::btscope::ctx_view(ctx@)),
{
    let mut k = 0;
    while k < p.insts.len()
        invariant
            k <= p.insts@.len(),
            ctx@.len() == p.insts@.len(),
            p.insts@.len() < 0x1000,
            forall|j: int| 0 <= j < k ==> #[trigger] crate::vm::spec_rt::rt_at(*p, super::btscope::ctx_view(ctx@), j),
        decreases p.insts@.len() - k,
    {
        if !rt_at_x(p, ctx, k) {
            return false;
        }
        k += 1;
    }
    true
}

/// The calls' and the returns' sites (BT-recurse), past [`plan`]'s and
/// before the groups' marks: each `Recurse`'s, then each `GroupEnd`'s.
/// Returns the first call's site and the first return's (`c0`, `e0`);
/// `None` past 255 sites.
pub(crate) fn rec_sites(p: &Program<u8>, site: &mut Vec<u32>, sitek: &mut Vec<usize>) -> (r: Option<(u32, u32)>)
    requires
        old(site)@.len() == p.insts@.len(),
        p.insts@.len() <= 4096,
        old(sitek)@.len() <= 1023,
        forall|k: int| 0 <= k < p.insts@.len() ==> #[trigger] old(site)@[k] == u32::MAX || old(site)@[k] < 1023,
        super::btvalidate::sites_agree(old(site)@, old(sitek)@, p.insts@.len() as int),
        forall|s: int|
            0 <= s < old(sitek)@.len() ==> !(p.insts@[#[trigger] old(sitek)@[s] as int] is Recurse) && !(
            p.insts@[old(sitek)@[s] as int] is GroupEnd),
    ensures
        final(site)@.len() == p.insts@.len(),
        final(sitek)@.len() <= 1023,
        final(sitek)@.len() >= old(sitek)@.len(),
        forall|s: int| 0 <= s < old(sitek)@.len() ==> #[trigger] final(sitek)@[s] == old(sitek)@[s],
        forall|k: int| 0 <= k < p.insts@.len() ==> #[trigger] final(site)@[k] == u32::MAX || final(site)@[k] < 1023,
        super::btvalidate::sites_agree(final(site)@, final(sitek)@, p.insts@.len() as int),
        r matches Some((c0, e0)) ==> {
            &&& c0 as int == old(sitek)@.len() && c0 <= e0 && e0 as int <= final(sitek)@.len()
            &&& forall|s: int|
                0 <= s < final(sitek)@.len() ==> ((c0 <= s < e0) == (p.insts@[#[trigger] final(sitek)@[s] as int] is Recurse))
                    && ((e0 <= s < final(sitek)@.len()) == (p.insts@[final(sitek)@[s] as int] is GroupEnd))
        },
{
    let n = p.insts.len();
    let ghost s0 = sitek@;
    let c0 = sitek.len() as u32;
    let mut e0 = c0;
    let mut pass: u32 = 0;
    while pass < 2
        invariant
            n == p.insts@.len(),
            n <= 4096,
            site@.len() == n,
            sitek@.len() <= 1023,
            s0 == old(sitek)@,
            s0.len() <= sitek@.len(),
            c0 as int == s0.len(),
            forall|s: int| 0 <= s < s0.len() ==> #[trigger] sitek@[s] == s0[s],
            forall|s: int|
                0 <= s < s0.len() ==> !(p.insts@[#[trigger] s0[s] as int] is Recurse) && !(p.insts@[s0[s] as int] is GroupEnd),
            forall|q: int| 0 <= q < n ==> #[trigger] site@[q] == u32::MAX || site@[q] < 1023,
            super::btvalidate::sites_agree(site@, sitek@, n as int),
            pass <= 2,
            c0 <= e0,
            pass == 0 ==> e0 == c0 && sitek@.len() == s0.len(),
            pass >= 1 ==> e0 as int <= sitek@.len(),
            forall|s: int|
                s0.len() <= s < sitek@.len() ==> ((s < e0 || pass == 1) == (p.insts@[#[trigger] sitek@[s] as int] is Recurse))
                    && ((s >= e0 && pass == 2) == (p.insts@[sitek@[s] as int] is GroupEnd)),
        decreases 2 - pass,
    {
        if pass == 1 {
            e0 = sitek.len() as u32;
        }
        let mut k = 0;
        while k < n
            invariant
                n == p.insts@.len(),
                n <= 4096,
                k <= n,
                site@.len() == n,
                sitek@.len() <= 1023,
                s0 == old(sitek)@,
                s0.len() <= sitek@.len(),
                c0 as int == s0.len(),
                forall|s: int| 0 <= s < s0.len() ==> #[trigger] sitek@[s] == s0[s],
                forall|s: int|
                    0 <= s < s0.len() ==> !(p.insts@[#[trigger] s0[s] as int] is Recurse) && !(p.insts@[s0[s] as int] is GroupEnd),
                forall|q: int| 0 <= q < n ==> #[trigger] site@[q] == u32::MAX || site@[q] < 1023,
                super::btvalidate::sites_agree(site@, sitek@, n as int),
                pass < 2,
                c0 <= e0,
                pass == 0 ==> e0 == c0,
                pass == 1 ==> e0 as int <= sitek@.len(),
                forall|s: int|
                    s0.len() <= s < sitek@.len() ==> ((s < e0 || pass == 0) == (p.insts@[#[trigger] sitek@[s] as int] is Recurse))
                        && ((s >= e0 && pass == 1) == (p.insts@[sitek@[s] as int] is GroupEnd)),
            decreases n - k,
        {
            let mine = if pass == 0 {
                matches!(p.insts[k], Inst::Recurse { .. })
            } else {
                matches!(p.insts[k], Inst::GroupEnd { .. })
            };
            if mine {
                if sitek.len() >= 255 || site[k] != u32::MAX {
                    return None;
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
                    assert forall|q: int| 0 <= q < n implies #[trigger] site@[q] == u32::MAX || ((site@[q] as int)
                        < sitek@.len() && sitek@[site@[q] as int] == q as usize) by {
                        if q != k as int {
                            assert(site@[q] == site0[q]);
                        }
                    }
                    assert forall|t: int| 0 <= t < s0.len() implies #[trigger] sitek@[t] == s0[t] by {
                        assert(sitek@[t] == sitek0[t]);
                    }
                    assert forall|t: int|
                        s0.len() <= t < sitek@.len() implies ((t < e0 || pass == 0) == (
                        p.insts@[#[trigger] sitek@[t] as int] is Recurse)) && ((t >= e0 && pass == 1) == (
                        p.insts@[sitek@[t] as int] is GroupEnd)) by {
                        if t < sitek0.len() {
                            assert(sitek@[t] == sitek0[t]);
                        }
                    }
                }
            }
            k += 1;
        }
        pass += 1;
    }
    Some((c0, e0))
}

/// [`call_cost_l`].
pub(crate) fn call_cost_x(l: &BtLayout, group: u32) -> (r: u64)
    requires
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
    ensures
        r as int == call_cost_l(l.lay(), group),
{
    l.nslots as u64 + l.nregs as u64 + group as u64 + 10
}

/// [`returns_list`]: the list, or `None` past the program's lists.
fn ret_list_x(p: &Program<u8>, returns: Option<u32>) -> (r: Option<Vec<u32>>)
    ensures
        r is Some == returns_list(*p, returns) is Some,
        r matches Some(v) ==> v@ == rec_list(*p, returns),
{
    match returns {
        None => Some(Vec::new()),
        Some(i) => if (i as usize) < p.lists.len() {
            Some(p.lists[i as usize].clone())
        } else {
            None
        },
    }
}

/// [`in_list`].
fn in_list_x(list: &Vec<u32>, g: u32) -> (r: bool)
    ensures
        r == in_list(list@, g as int),
{
    let mut i = 0;
    while i < list.len()
        invariant
            i <= list@.len(),
            forall|j: int| 0 <= j < i ==> list@[j] != g,
        decreases list.len() - i,
    {
        if list[i] == g {
            proof {
                assert(list@[i as int] as int == g as int);
            }
            return true;
        }
        i += 1;
    }
    proof {
        assert forall|j: int| 0 <= j < list@.len() implies list@[j] as int != g as int by {}
    }
    false
}

/// [`ret_cost_l`].
fn ret_cost_x(l: &BtLayout, list: &Vec<u32>) -> (r: u64)
    requires
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        list@.len() < 0x1000_0000,
    ensures
        r as int == ret_cost_l(l.lay(), list@),
{
    l.nslots as u64 + l.nregs as u64 + 4 * list.len() as u64 + 2
}

/// [`ret_vars`] from 0.
fn ret_vars_x(l: &BtLayout, list: &Vec<u32>) -> (r: Vec<u32>)
    requires
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
    ensures
        r@.len() == ret_vars(l.lay(), list@, 0).len(),
        r@.len() <= super::btenc::MAX_VARS,
        forall|i: int| 0 <= i < r@.len() ==> #[trigger] r@[i] as int == ret_vars(l.lay(), list@, 0)[i] && r@[i] < super::btenc::MAX_VARS,
{
    let ghost lay = l.lay();
    let mut v: Vec<u32> = Vec::new();
    let mut j: u32 = 0;
    let end = l.nslots + l.nregs;
    while j < end
        invariant
            lay == l.lay(),
            end as int == lay.nslots + lay.nregs,
            end < super::btenc::MAX_VARS,
            j <= end,
            v@.len() <= j,
            v@.len() + ret_vars(lay, list@, j as int).len() == ret_vars(lay, list@, 0).len(),
            forall|i: int| 0 <= i < v@.len() ==> #[trigger] v@[i] as int == ret_vars(lay, list@, 0)[i] && v@[i] < super::btenc::MAX_VARS,
            forall|i: int|
                0 <= i < ret_vars(lay, list@, j as int).len() ==> #[trigger] ret_vars(lay, list@, j as int)[i]
                    == ret_vars(lay, list@, 0)[v@.len() + i],
        decreases end - j,
    {
        let ghost rest = ret_vars(lay, list@, j as int + 1);
        let keep = j >= l.nslots || !in_list_x(list, j / 2);
        assert(lay.nslots == l.nslots as int && lay.nregs == l.nregs as int);
        assert((j / 2) as int == j as int / 2);
        assert(keep == (j as int >= lay.nslots || !in_list(list@, j as int / 2)));
        assert(ret_vars(lay, list@, j as int) == (if keep {
            seq![j as int]
        } else {
            Seq::<int>::empty()
        }) + rest);
        if keep {
            proof {
                assert(ret_vars(lay, list@, j as int)[0] == j as int);
                assert forall|i: int| 0 <= i < rest.len() implies #[trigger] rest[i] == ret_vars(lay, list@, 0)[v@.len()
                    + 1 + i] by {
                    assert(rest[i] == ret_vars(lay, list@, j as int)[i + 1]);
                }
            }
            v.push(j);
        } else {
            proof {
                assert(ret_vars(lay, list@, j as int) =~= rest);
            }
        }
        j += 1;
    }
    proof {
        assert(ret_vars(lay, list@, end as int).len() == 0);
    }
    v
}

/// [`calls_into`] from 0.
pub(crate) fn calls_into_x(p: &Program<u8>, group: u32) -> (r: Vec<usize>)
    requires
        p.insts@.len() <= 4096,
    ensures
        r@.len() == calls_into(*p, group, 0).len(),
        forall|i: int| 0 <= i < r@.len() ==> #[trigger] r@[i] as int == calls_into(*p, group, 0)[i],
        forall|i: int| 0 <= i < r@.len() ==> (#[trigger] r@[i] as int) < p.insts@.len(),
{
    let n = p.insts.len();
    let mut v: Vec<usize> = Vec::new();
    let mut k = 0;
    while k < n
        invariant
            n == p.insts@.len() <= 4096,
            k <= n,
            v@.len() + calls_into(*p, group, k as int).len() == calls_into(*p, group, 0).len(),
            forall|i: int| 0 <= i < v@.len() ==> #[trigger] v@[i] as int == calls_into(*p, group, 0)[i],
            forall|i: int| 0 <= i < v@.len() ==> (#[trigger] v@[i] as int) < n,
            forall|i: int|
                0 <= i < calls_into(*p, group, k as int).len() ==> #[trigger] calls_into(*p, group, k as int)[i]
                    == calls_into(*p, group, 0)[v@.len() + i],
        decreases n - k,
    {
        let ghost rest = calls_into(*p, group, k as int + 1);
        let mine = match p.insts[k] {
            Inst::Recurse { group: g, .. } => g == group,
            _ => false,
        };
        assert(calls_into(*p, group, k as int) == (if mine {
            seq![k as int]
        } else {
            Seq::<int>::empty()
        }) + rest);
        if mine {
            proof {
                assert(calls_into(*p, group, k as int)[0] == k as int);
                assert forall|i: int| 0 <= i < rest.len() implies #[trigger] rest[i] == calls_into(*p, group, 0)[v@.len() + 1
                    + i] by {
                    assert(rest[i] == calls_into(*p, group, k as int)[i + 1]);
                }
            }
            v.push(k);
        } else {
            proof {
                assert(calls_into(*p, group, k as int) =~= rest);
            }
        }
        k += 1;
    }
    proof {
        assert(calls_into(*p, group, n as int).len() == 0);
    }
    v
}

/// [`rec_ok`].
pub(crate) fn rec_ok_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
    ensures
        r == rec_ok(*p, l.lay(), k as int),
{
    proof {
        reveal(rec_refused);
    }
    let ghost lay = l.lay();
    let n = p.insts.len();
    let s = l.site[k];
    assert(lay.site[k as int] == if s == u32::MAX { -1int } else { s as int });
    if !l.rec {
        return false;
    }
    match p.insts[k] {
        Inst::Recurse { group, target, returns } => {
            if !((target as usize) < n && k + 1 < n && s != u32::MAX && l.c0 <= s && s < l.e0 && call_cost_x(l, group)
                < 0x1000) {
                return false;
            }
            match ret_list_x(p, returns) {
                Some(list) => {
                    if list.len() >= 0x1000 {
                        return false;
                    }
                    ret_cost_x(l, &list) < 0x1000
                },
                None => false,
            }
        },
        Inst::GroupEnd { group } => {
            if !(k + 1 < n && s != u32::MAX && l.c0 <= l.e0 && l.e0 <= s && s < l.m0 && l.m0 <= 255 && (l.m0 as usize)
                <= l.sitek.len()) {
                return false;
            }
            let cs = calls_into_x(p, group);
            cs.len() < 64
        },
        _ => false,
    }
}

/// `btsim::inst_ok` of the recursion's instruction at `k`.
pub(crate) fn rec_inst_ok_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is Recurse || p.insts@[k as int] is GroupEnd,
    ensures
        r == super::btsim::inst_ok(*p, l.lay(), k as int),
{
    reveal(super::btsim::inst_ok);
    let ghost lay = l.lay();
    let site = l.site[k];
    assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
    let site_ok = site != u32::MAX && (site as usize) < l.sitek.len();
    assert(site_ok == (0 <= lay.site[k as int] < nsites(lay)));
    site_ok && rec_ok_x(p, l, k)
}

/// [`call_len`] past the head's charge.
pub(crate) fn rec_call_len_x(l: &BtLayout) -> (r: usize)
    requires
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
    ensures
        r as int == call_len(l.lay()),
{
    5 + 11 + 2 * (nv_x(l) as usize)
}

/// [`ret_len`] of a call with `list`.
fn rec_ret_len_x(l: &BtLayout, list: &Vec<u32>) -> (r: usize)
    requires
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
    ensures
        r as int == 2 * ret_vars(l.lay(), list@, 0).len() + 5,
        r <= 2 * super::btenc::MAX_VARS + 5,
{
    2 * ret_vars_x(l, list).len() + 5
}

/// [`end_len`] of a `GroupEnd` of `group` past its head's charge.
pub(crate) fn rec_end_len_x(p: &Program<u8>, l: &BtLayout, group: u32) -> (r: usize)
    requires
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        p.insts@.len() <= 4096,
        calls_into(*p, group, 0).len() < 64,
    ensures
        r as int == end_len(*p, l.lay(), group),
        r <= 0x10000 - 2,
{
    let ghost lay = l.lay();
    let cs = calls_into_x(p, group);
    let ghost csv = calls_into(*p, group, 0);
    proof {
        lemma_calls_into(*p, group, 0);
    }
    let mut len = 11 + 2 * (nv_x(l) as usize) + 25 + 4 * cs.len();
    let mut j = 0;
    while j < cs.len()
        invariant
            lay == l.lay(),
            cs@.len() == csv.len() < 64,
            forall|i: int| 0 <= i < cs@.len() ==> #[trigger] cs@[i] as int == csv[i],
            forall|i: int| 0 <= i < cs@.len() ==> (#[trigger] cs@[i] as int) < p.insts@.len(),
            forall|i: int| 0 <= i < csv.len() ==> #[trigger] p.insts@[csv[i]] is Recurse,
            j <= cs@.len(),
            l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
            len + rets_len(*p, lay, csv, j as int) == end_len(*p, lay, group),
            // 2 * MAX_VARS + 5 words a return (`rec_ret_len_x`).
            len <= 11 + 2 * super::btenc::MAX_VARS + 25 + 256 + 995 * j,
        decreases cs.len() - j,
    {
        let c = cs[j];
        assert(c as int == csv[j as int]);
        let rl = ret_len_at_x(p, l, c);
        len += rl;
        j += 1;
    }
    len
}

/// [`ret_len`] of the call at `c`.
fn ret_len_at_x(p: &Program<u8>, l: &BtLayout, c: usize) -> (r: usize)
    requires
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        c < p.insts@.len(),
        p.insts@[c as int] is Recurse,
    ensures
        r as int == ret_len(*p, l.lay(), c as int),
        5 <= r <= 2 * super::btenc::MAX_VARS + 5,
{
    match p.insts[c] {
        Inst::Recurse { returns, .. } => match ret_list_x(p, returns) {
            Some(list) => {
                assert(list@ == list_at(*p, c as int));
                rec_ret_len_x(l, &list)
            },
            None => {
                let e: Vec<u32> = Vec::new();
                assert(e@ =~= list_at(*p, c as int));
                rec_ret_len_x(l, &e)
            },
        },
        _ => 5,
    }
}

/// [`calls_into`] from `k` lists calls into `group` at `k` or past it.
pub(crate) proof fn lemma_calls_into(p: Program<u8>, group: u32, k: int)
    requires
        0 <= k,
    ensures
        forall|i: int|
            0 <= i < calls_into(p, group, k).len() ==> k <= #[trigger] calls_into(p, group, k)[i] < p.insts@.len()
                && p.insts@[calls_into(p, group, k)[i]] is Recurse && p.insts@[calls_into(p, group, k)[i]]->Recurse_group
                == group,
    decreases p.insts@.len() - k,
{
    if k < p.insts@.len() {
        lemma_calls_into(p, group, k + 1);
        let rest = calls_into(p, group, k + 1);
        let c = calls_into(p, group, k);
        assert forall|i: int| 0 <= i < c.len() implies k <= #[trigger] c[i] < p.insts@.len() && p.insts@[c[i]] is Recurse
            && p.insts@[c[i]]->Recurse_group == group by {
            if c.len() > rest.len() {
                if i > 0 {
                    assert(c[i] == rest[i - 1]);
                }
            } else {
                assert(c =~= rest);
                assert(c[i] == rest[i]);
            }
        }
    }
}

/// [`ret_vars`] lists variables below the slots and registers, from `j`.
pub(crate) proof fn lemma_ret_vars(l: BtLay, list: Seq<u32>, j: int)
    requires
        0 <= j,
    ensures
        ret_vars(l, list, j).len() <= if l.nslots + l.nregs - j > 0 { l.nslots + l.nregs - j } else { 0 },
        forall|i: int|
            0 <= i < ret_vars(l, list, j).len() ==> j <= #[trigger] ret_vars(l, list, j)[i] < l.nslots + l.nregs,
    decreases l.nslots + l.nregs - j,
{
    if j < l.nslots + l.nregs {
        lemma_ret_vars(l, list, j + 1);
        let rest = ret_vars(l, list, j + 1);
        let c = ret_vars(l, list, j);
        assert forall|i: int| 0 <= i < c.len() implies j <= #[trigger] c[i] < l.nslots + l.nregs by {
            if c.len() > rest.len() {
                if i > 0 {
                    assert(c[i] == rest[i - 1]);
                }
            } else {
                assert(c =~= rest);
            }
        }
    }
}

/// Appends [`repush_loop`] at `q` to `out`.
pub(crate) fn repush_loop_b(out: &mut Ops, q: usize, l: &BtLayout, done: usize)
    requires
        q < 0x1000_0000,
        done < 0x1000_0000,
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + repush_loop(q as int, l.lay(), done as int),
{
    let ghost start = old(out)@;
    let fs = 8 * (4 + nv_x(l));
    out.push(Op::CmpReg { n: 15, m: 14 });
    out.push(bc_x(q + 1, Cond::Eq, done));
    out.push(Op::ChargeCalls { imm: 1 });
    out.push(bc_x(q + 3, Cond::Lo, 4));
    out.push(Op::AddImm { d: 16, n: 6, imm: fs });
    out.push(Op::CmpReg { n: 16, m: 7 });
    out.push(bc_x(q + 6, Cond::Hi, 4));
    out.push(Op::Mov { d: 6, s: 16 });
    out.push(Op::SubImm { d: 15, n: 15, imm: 1 });
    out.push(b_to_x(q + 9, q));
    assert(out@ =~= start + repush_loop(q as int, l.lay(), done as int));
}

/// Appends a call's template ([`call_insns`]) at `q` (past its head's
/// charge) to `out`.
pub(crate) fn rec_call_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        super::btvalidate::tmpl_pre(*p, l, k as int),
        p.insts@[k as int] is Recurse,
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + call_insns(*p, l.lay(), k as int, q as int),
{
    let ghost start = old(out)@;
    let ghost lay = l.lay();
    assert(super::btsim::inst_ok(*p, lay, k as int));
    reveal(super::btsim::inst_ok);
    if let Inst::Recurse { group, target, .. } = p.insts[k] {
        assert(rec_ok(*p, lay, k as int));
        let site = l.site[k];
        assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
        assert(lay.heads[target as int] == l.heads@[target as int] as int);
        let c = call_cost_x(l, group) as u32;
        out.push(Op::ChargeCalls { imm: c });
        out.push(bc_x(q + 1, Cond::Lo, 4));
        let ghost mid = out@;
        assert(mid =~= start + chg_insns(q as int, call_cost_l(lay, group)));
        // BT-link: the parent's link into x14 before the push, the new
        // frame's end into the link after it.
        let lk = blink_x(l);
        out.push(Op::LoadBlk { t: 14, k: lk });
        push_b(out, q + 3, site, l);
        out.push(Op::StoreBlk { t: 16, k: lk });
        out.push(b_to_x(q + 4 + 11 + 2 * (nv_x(l) as usize), l.heads[target as usize]));
        assert(out@ =~= start + call_insns(*p, lay, k as int, q as int));
    }
}

/// Appends [`restore_vars`] of `vs` to `out`.
fn restore_vars_b(out: &mut Ops, vs: &Vec<u32>, Ghost(sv): Ghost<Seq<int>>)
    requires
        vs@.len() == sv.len(),
        forall|i: int| 0 <= i < vs@.len() ==> #[trigger] vs@[i] as int == sv[i] && vs@[i] < super::btenc::MAX_VARS,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + restore_vars(sv, 0),
{
    let ghost start = old(out)@;
    let mut i = 0;
    while i < vs.len()
        invariant
            out.low(),
            vs@.len() == sv.len(),
            forall|j: int| 0 <= j < vs@.len() ==> #[trigger] vs@[j] as int == sv[j] && vs@[j] < super::btenc::MAX_VARS,
            i <= vs@.len(),
            out@ + restore_vars(sv, i as int) == start + restore_vars(sv, 0),
        decreases vs.len() - i,
    {
        let ghost before = out@;
        let a = Op::LoadFrame { t: 11, k: 4 + vs[i] };
        let b = Op::StoreBlk { t: 11, k: V0 + vs[i] };
        out.push(a);
        out.push(b);
        assert(restore_vars(sv, i as int) == seq![a64(a), a64(b)] + restore_vars(sv, i + 1));
        assert(before + restore_vars(sv, i as int) =~= out@ + restore_vars(sv, i + 1));
        i += 1;
    }
    assert(restore_vars(sv, i as int) =~= Seq::<Insn>::empty());
    assert(out@ =~= start + restore_vars(sv, 0));
}

/// Appends the return from the call at `j` ([`ret_insns`]) at `at`.
fn ret_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, j: usize, at: usize)
    requires
        l.sized(*p),
        j + 1 < p.insts@.len(),
        p.insts@[j as int] matches Inst::Recurse { returns, .. } && returns_list(*p, returns) is Some && ret_cost_l(
            l.lay(),
            rec_list(*p, returns),
        ) < 0x1000,
        at < 0x0900_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + ret_insns(*p, l.lay(), j as int, at as int),
{
    let ghost start = old(out)@;
    let ghost lay = l.lay();
    if let Inst::Recurse { returns, .. } = p.insts[j] {
        if let Some(list) = ret_list_x(p, returns) {
            assert(list@ == list_at(*p, j as int));
            let vs = ret_vars_x(l, &list);
            let ghost sv = ret_vars(lay, list@, 0);
            restore_vars_b(out, &vs, Ghost(sv));
            // BT-link: the call's parent's link from its frame's word 2.
            out.push(Op::LoadFrame { t: 11, k: 2 });
            out.push(Op::StoreBlk { t: 11, k: blink_x(l) });
            let u = at + 2 * vs.len() + 2;
            assert(lay.heads[j + 1] == l.heads@[j + 1] as int);
            proof {
                assert(list@.len() < 0x1000) by {
                    assert(ret_cost_l(lay, list@) < 0x1000);
                }
            }
            out.push(Op::ChargeCalls { imm: ret_cost_x(l, &list) as u32 });
            out.push(bc_x(u + 1, Cond::Lo, 4));
            out.push(b_to_x(u + 2, l.heads[j + 1]));
            assert(out@ =~= start + ret_insns(*p, lay, j as int, at as int));
        }
    }
}

/// What [`rec_end_b`] reads of `btsim::inst_ok` at a `GroupEnd` and at
/// the calls into its group: [`rec_ok`] of each. A lemma of its own, so
/// that the builder's context does not hold `inst_ok`'s every arm (with
/// BT-cond-R's and BT-R's beside BT-recurse's, the builder went past its
/// rlimit when it revealed `inst_ok` itself).
proof fn lemma_end_ok(p: Program<u8>, lay: BtLay, k: int, group: u32)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] == (Inst::GroupEnd { group }),
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] super::btsim::inst_ok(p, lay, j),
    ensures
        rec_ok(p, lay, k),
        forall|i: int|
            0 <= i < calls_into(p, group, 0).len() ==> 0 <= #[trigger] calls_into(p, group, 0)[i] < p.insts@.len()
                && rec_ok(p, lay, calls_into(p, group, 0)[i]) && p.insts@[calls_into(p, group, 0)[i]] is Recurse
                && lay.site[calls_into(p, group, 0)[i]] >= 0,
{
    reveal(super::btsim::inst_ok);
    assert(super::btsim::inst_ok(p, lay, k));
    let csv = calls_into(p, group, 0);
    lemma_calls_into(p, group, 0);
    assert forall|i: int| 0 <= i < csv.len() implies 0 <= #[trigger] csv[i] < p.insts@.len() && rec_ok(p, lay, csv[i])
        && p.insts@[csv[i]] is Recurse && lay.site[csv[i]] >= 0 by {
        assert(super::btsim::inst_ok(p, lay, csv[i]));
    }
}

/// Appends a `GroupEnd`'s template ([`end_insns`]) at `q` (past its head's
/// charge) to `out`.
#[verifier::spinoff_prover]
pub(crate) fn rec_end_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        super::btvalidate::tmpl_pre(*p, l, k as int),
        p.insts@[k as int] is GroupEnd,
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + end_insns(*p, l.lay(), k as int, q as int),
{
    // Headroom (#2231: past 65% on aarch64): the template's two paths
    // are built by [`end_on_b`] and [`end_ret_b`], and this context
    // holds every template opaque; [`lemma_end_parts`] joins them.
    hide(end_insns);
    hide(link_insns);
    hide(push_insns);
    hide(super::btsim::ctree_insns);
    hide(tree_insns);
    hide(rets_insns);
    let ghost start = old(out)@;
    let ghost lay = l.lay();
    let group = match p.insts[k] {
        Inst::GroupEnd { group } => group,
        _ => 0,
    };
    let ghost csv = calls_into(*p, group, 0);
    proof {
        lemma_end_ok(*p, lay, k as int, group);
    }
    let cs = calls_into_x(p, group);
    let m = cs.len();
    let site = l.site[k];
    assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
    assert(lay.heads[k + 1] == l.heads@[k + 1] as int);
    let nx = l.heads[k + 1];
    let r = q + 12 + 2 * m;
    // The link's load, the compare to the return's path, else on.
    end_on_b(out, l, &cs, Ghost(csv), q, nx);
    let ghost s2 = out@;
    // The return's path: its mark, the link's load again, the tree.
    end_ret_b(out, p, l, &cs, Ghost(csv), r, site);
    proof {
        assert(push_insns(r + 1, site as int, lay) == push_insns(r + 1, lay.site[k as int], lay)) by {
            reveal(push_insns);
            if site == u32::MAX {
                assert(push_insns(r + 1, site as int, lay) =~= push_insns(r + 1, lay.site[k as int], lay));
            }
        }
        let a = r + 1 + push_len(lay);
        let t2 = a + 11;
        let r0 = t2 + 2 * m + 1;
        assert(r == end_r(q as int, m as int));
        assert(r0 == end_r0(lay, q as int, m as int));
        let a1 = link_insns(q as int, lay, nx as int);
        let a2 = super::btsim::ctree_insns(lay, csv, 0, q + 11, r as int) + seq![b_to(q + 11 + 2 * m, nx as int)];
        let a3 = seq![Insn::LdrBlk { t: 14, k: blink(lay) as u32 }] + push_insns(r + 1, lay.site[k as int], lay);
        let a4 = link_insns(a, lay, bail_pc());
        let a5 = tree_insns(*p, lay, csv, 0, t2, r0) + seq![b_to(t2 + 2 * m, bail_pc())];
        let a6 = rets_insns(*p, lay, csv, 0, r0);
        lemma_end_parts(*p, lay, k as int, q as int, group);
        lemma_cat_on_ret(start, a1, a2, a3, a4, a5, a6);
    }
}

/// [`rec_end_b`]'s path on: the link's load, the compare over the calls
/// to the return's path at `end_r`, else `b` to the next head `nx`.
#[verifier::spinoff_prover]
fn end_on_b(out: &mut Ops, l: &BtLayout, cs: &Vec<usize>, Ghost(csv): Ghost<Seq<int>>, q: usize, nx: usize)
    requires
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        cs@.len() == csv.len() < 64,
        forall|i: int| 0 <= i < cs@.len() ==> #[trigger] cs@[i] as int == csv[i],
        forall|i: int| 0 <= i < csv.len() ==> 0 <= #[trigger] csv[i] < l.site@.len() && l.lay().site[csv[i]] >= 0,
        q < 0x0800_0010,
        nx < 0x0800_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + link_insns(q as int, l.lay(), nx as int) + (super::btsim::ctree_insns(
            l.lay(),
            csv,
            0,
            q + 11,
            end_r(q as int, cs@.len() as int),
        ) + seq![b_to(q + 11 + 2 * cs@.len(), nx as int)]),
{
    hide(link_insns);
    hide(super::btsim::ctree_insns);
    let ghost start = old(out)@;
    let m = cs.len();
    let r = q + 12 + 2 * m;
    link_b(out, l, q, nx);
    let ghost s1 = out@;
    ctree_b_at(out, l, cs, Ghost(csv), q + 11, r);
    out.push(b_to_x(q + 11 + 2 * m, nx));
    proof {
        let a2 = super::btsim::ctree_insns(l.lay(), csv, 0, q + 11, r as int) + seq![b_to(q + 11 + 2 * m, nx as int)];
        assert(out@ =~= s1 + a2);
    }
}

/// [`rec_end_b`]'s return path from `r`: the link into x14, the return's
/// mark for `site`, the link's load again, the compare tree to the call's
/// return (else the bail exit), the returns.
#[verifier::spinoff_prover]
fn end_ret_b(
    out: &mut Ops,
    p: &Program<u8>,
    l: &BtLayout,
    cs: &Vec<usize>,
    Ghost(csv): Ghost<Seq<int>>,
    r: usize,
    site: u32,
)
    requires
        l.sized(*p),
        cs@.len() == csv.len() < 64,
        forall|i: int| 0 <= i < cs@.len() ==> #[trigger] cs@[i] as int == csv[i],
        forall|i: int| 0 <= i < csv.len() ==> 0 <= #[trigger] csv[i] < p.insts@.len() && rec_ok(*p, l.lay(), csv[i])
            && p.insts@[csv[i]] is Recurse,
        r < 0x0800_0100,
        old(out).low(),
    ensures
        final(out).low(),
        ({
            let lay = l.lay();
            let m = cs@.len() as int;
            let a = r + 1 + push_len(lay);
            let t2 = a + 11;
            let r0 = t2 + 2 * m + 1;
            final(out)@ == old(out)@ + (seq![Insn::LdrBlk { t: 14, k: blink(lay) as u32 }] + push_insns(
                r + 1,
                site as int,
                lay,
            )) + link_insns(a, lay, bail_pc()) + (tree_insns(*p, lay, csv, 0, t2, r0) + seq![
                b_to(t2 + 2 * m, bail_pc()),
            ]) + rets_insns(*p, lay, csv, 0, r0)
        }),
{
    hide(link_insns);
    hide(push_insns);
    hide(tree_insns);
    hide(rets_insns);
    let ghost start = old(out)@;
    let ghost lay = l.lay();
    let m = cs.len();
    let nv = nv_x(l) as usize;
    let a = r + 12 + 2 * nv;
    let t2 = a + 11;
    let r0 = t2 + 2 * m + 1;
    out.push(Op::LoadBlk { t: 14, k: blink_x(l) });
    push_b(out, r + 1, site, l);
    let ghost s3 = out@;
    link_b(out, l, a, 4);
    let ghost s4 = out@;
    tree_b(out, p, l, cs, Ghost(csv), t2, r0);
    out.push(b_to_x(t2 + 2 * m, 4));
    let ghost s5 = out@;
    rets_b(out, p, l, cs, Ghost(csv), r0);
    proof {
        let a3 = seq![Insn::LdrBlk { t: 14, k: blink(lay) as u32 }] + push_insns(r + 1, site as int, lay);
        let a5 = tree_insns(*p, lay, csv, 0, t2 as int, r0 as int) + seq![b_to(t2 + 2 * m, bail_pc())];
        assert(s3 =~= start + a3);
        assert(s5 =~= s4 + a5);
        assert(a as int == r + 1 + push_len(lay));
    }
}

/// The two paths appended one after the other are the six pieces.
proof fn lemma_cat_on_ret(
    s: Seq<Insn>,
    a: Seq<Insn>,
    b: Seq<Insn>,
    c: Seq<Insn>,
    d: Seq<Insn>,
    e: Seq<Insn>,
    f: Seq<Insn>,
)
    ensures
        s + a + b + (c + d + e + f) == s + (a + b + c + d + e + f),
        s + (a + b) == s + a + b,
{
    assert(s + a + b + (c + d + e + f) =~= s + (a + b + c + d + e + f));
    assert(s + (a + b) =~= s + a + b);
}

/// [`ctree_insns`](super::btsim::ctree_insns)'s builder, as
/// [`rec_end_b`] needs it.
fn ctree_b_at(out: &mut Ops, l: &BtLayout, cs: &Vec<usize>, Ghost(csv): Ghost<Seq<int>>, at: usize, yes: usize)
    requires
        cs@.len() == csv.len() < 64,
        forall|i: int| 0 <= i < cs@.len() ==> #[trigger] cs@[i] as int == csv[i],
        forall|i: int| 0 <= i < csv.len() ==> 0 <= #[trigger] csv[i] < l.site@.len() && l.lay().site[csv[i]] >= 0,
        at < 0x0810_0000,
        yes < 0x0810_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + super::btsim::ctree_insns(l.lay(), csv, 0, at as int, yes as int),
{
    super::btcondr::ctree_b(out, l, cs, Ghost(csv), at, yes);
}

/// [`end_insns`] piece by piece, as [`rec_end_b`] appends them.
proof fn lemma_end_parts(p: Program<u8>, l: BtLay, k: int, q: int, group: u32)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] == (Inst::GroupEnd { group }),
    ensures
        ({
            let cs = calls_into(p, group, 0);
            let m = cs.len() as int;
            let nx = l.heads[k + 1];
            let r = end_r(q, m);
            let a = r + 1 + push_len(l);
            let t2 = a + 11;
            let r0 = end_r0(l, q, m);
            end_insns(p, l, k, q) == link_insns(q, l, nx) + (super::btsim::ctree_insns(l, cs, 0, q + 11, r) + seq![
                b_to(q + 11 + 2 * m, nx),
            ]) + (seq![Insn::LdrBlk { t: 14, k: blink(l) as u32 }] + push_insns(r + 1, l.site[k], l)) + link_insns(
                a,
                l,
                bail_pc(),
            ) + (tree_insns(p, l, cs, 0, t2, r0) + seq![b_to(t2 + 2 * m, bail_pc())]) + rets_insns(p, l, cs, 0, r0)
        }),
{
    let cs = calls_into(p, group, 0);
    let m = cs.len() as int;
    let nx = l.heads[k + 1];
    let r = end_r(q, m);
    let a = r + 1 + push_len(l);
    let t2 = a + 11;
    let r0 = end_r0(l, q, m);
    let a1 = link_insns(q, l, nx);
    let a2 = super::btsim::ctree_insns(l, cs, 0, q + 11, r) + seq![b_to(q + 11 + 2 * m, nx)];
    let a3 = seq![Insn::LdrBlk { t: 14, k: blink(l) as u32 }] + push_insns(r + 1, l.site[k], l);
    let a4 = link_insns(a, l, bail_pc());
    let a5 = tree_insns(p, l, cs, 0, t2, r0) + seq![b_to(t2 + 2 * m, bail_pc())];
    let a6 = rets_insns(p, l, cs, 0, r0);
    assert(end_insns(p, l, k, q) =~= a1 + a2 + a3 + a4 + a5 + a6);
}

/// Appends the call link's load ([`link_insns`]) at `q`, to `none` with
/// no open call, to `out`.
pub(crate) fn link_b(out: &mut Ops, l: &BtLayout, q: usize, none: usize)
    requires
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        q < 0x0810_0000,
        none < 0x0810_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + link_insns(q as int, l.lay(), none as int),
{
    let ghost s = old(out)@;
    let fs = 8 * (4 + nv_x(l));
    out.push(Op::LoadBlk { t: 16, k: blink_x(l) });
    out.push(Op::CmpReg { n: 16, m: 4 });
    out.push(bc_x(q + 2, Cond::Ls, none));
    out.push(Op::CmpReg { n: 16, m: 7 });
    out.push(bc_x(q + 4, Cond::Hi, 4));
    out.push(Op::FrameAlign);
    out.push(cbx_x(q + 6, 9, true, 4));
    out.push(Op::SubImm { d: 16, n: 16, imm: fs });
    out.push(Op::CmpReg { n: 16, m: 4 });
    out.push(bc_x(q + 9, Cond::Lo, 4));
    out.push(Op::LoadFrame { t: 9, k: 0 });
    assert(out@ =~= s + link_insns(q as int, l.lay(), none as int));
}

/// Appends the scan's round at `d` (to `none` with no frame left) to
/// `out`.
pub(crate) fn round_b(out: &mut Ops, l: &BtLayout, d: usize, none: usize)
    requires
        l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS,
        1 <= l.m0,
        d < 0x0810_0010,
        none < 0x0810_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + scan_round(d as int, l.lay(), none as int),
{
    let ghost lay = l.lay();
    let fs = 8 * (4 + nv_x(l));
    let found = d + 17;
    let ghost s2 = out@;
    out.push(Op::SubImm { d: 16, n: 6, imm: fs });
    out.push(Op::CmpReg { n: 16, m: 4 });
    out.push(bc_x(d + 2, Cond::Lo, none));
    out.push(Op::Mov { d: 6, s: 16 });
    out.push(Op::SubImm { d: 14, n: 14, imm: 1 });
    out.push(Op::LoadFrame { t: 9, k: 0 });
    out.push(Op::CmpWImm { n: 9, imm: l.c0 });
    out.push(bc_x(d + 7, Cond::Lo, d));
    out.push(Op::CmpWImm { n: 9, imm: l.e0 });
    out.push(bc_x(d + 9, Cond::Lo, d + 14));
    out.push(Op::CmpWImm { n: 9, imm: l.m0 - 1 });
    out.push(bc_x(d + 11, Cond::Hi, d));
    out.push(Op::AddImm { d: 15, n: 15, imm: 1 });
    out.push(b_to_x(d + 13, d));
    out.push(cbx_x(d + 14, 15, false, found));
    out.push(Op::SubImm { d: 15, n: 15, imm: 1 });
    out.push(b_to_x(d + 16, d));
    assert(out@ =~= s2 + scan_round(d as int, lay, none as int));
}

/// Appends [`tree_insns`] over the calls `cs` at `found`, their returns
/// from `rj0`, to `out`.
fn tree_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, cs: &Vec<usize>, Ghost(csv): Ghost<Seq<int>>, found: usize, rj0: usize)
    requires
        l.sized(*p),
        cs@.len() == csv.len() < 64,
        forall|i: int| 0 <= i < cs@.len() ==> #[trigger] cs@[i] as int == csv[i],
        forall|i: int| 0 <= i < csv.len() ==> 0 <= #[trigger] csv[i] < p.insts@.len() && rec_ok(*p, l.lay(), csv[i])
            && p.insts@[csv[i]] is Recurse,
        found < 0x0810_0000,
        rj0 < 0x0810_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + tree_insns(*p, l.lay(), csv, 0, found as int, rj0 as int),
{
    let ghost lay = l.lay();
    let ghost s3 = old(out)@;
    let mut rj = rj0;
    let mut j = 0;
    while j < cs.len()
        invariant
            out.low(),
            lay == l.lay(),
            l.sized(*p),
            cs@.len() == csv.len() < 64,
            forall|i: int| 0 <= i < cs@.len() ==> #[trigger] cs@[i] as int == csv[i],
            forall|i: int| 0 <= i < csv.len() ==> 0 <= #[trigger] csv[i] < p.insts@.len() && rec_ok(*p, lay, csv[i])
                && p.insts@[csv[i]] is Recurse,
            j <= cs@.len(),
            found < 0x0810_0000,
            rj <= rj0 + 1006 * j,
            rj0 < 0x0810_0000,
            out@ + tree_insns(*p, lay, csv, j as int, found + 2 * j, rj as int) == s3 + tree_insns(
                *p,
                lay,
                csv,
                0,
                found as int,
                rj0 as int,
            ),
        decreases cs.len() - j,
    {
        let ghost before = out@;
        let c = cs[j];
        assert(c as int == csv[j as int]);
        assert(rec_ok(*p, lay, c as int));
        let sc = l.site[c];
        assert(lay.site[c as int] == if sc == u32::MAX { -1int } else { sc as int });
        let a = Op::CmpWImm { n: 9, imm: sc };
        let b = bc_x(found + 2 * j + 1, Cond::Eq, rj);
        out.push(a);
        out.push(b);
        let rl = ret_len_at_x(p, l, c);
        assert(tree_insns(*p, lay, csv, j as int, found + 2 * j, rj as int) == seq![a64(a), a64(b)] + tree_insns(
            *p,
            lay,
            csv,
            j + 1,
            found + 2 * j + 2,
            rj + rl,
        ));
        assert(before + tree_insns(*p, lay, csv, j as int, found + 2 * j, rj as int) =~= out@ + tree_insns(
            *p,
            lay,
            csv,
            j + 1,
            found + 2 * (j + 1),
            rj + rl,
        ));
        rj += rl;
        j += 1;
    }
    assert(tree_insns(*p, lay, csv, j as int, found + 2 * j, rj as int) =~= Seq::<Insn>::empty());
    assert(out@ =~= s3 + tree_insns(*p, lay, csv, 0, found as int, rj0 as int));
}

/// Appends [`rets_insns`] over the calls `cs` from `at0` to `out`.
fn rets_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, cs: &Vec<usize>, Ghost(csv): Ghost<Seq<int>>, at0: usize)
    requires
        l.sized(*p),
        cs@.len() == csv.len() < 64,
        forall|i: int| 0 <= i < cs@.len() ==> #[trigger] cs@[i] as int == csv[i],
        forall|i: int| 0 <= i < csv.len() ==> 0 <= #[trigger] csv[i] < p.insts@.len() && rec_ok(*p, l.lay(), csv[i])
            && p.insts@[csv[i]] is Recurse,
        at0 < 0x0810_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + rets_insns(*p, l.lay(), csv, 0, at0 as int),
{
    let ghost lay = l.lay();
    let ghost s5 = old(out)@;
    let mut at = at0;
    let mut j = 0;
    while j < cs.len()
        invariant
            out.low(),
            lay == l.lay(),
            l.sized(*p),
            cs@.len() == csv.len() < 64,
            forall|i: int| 0 <= i < cs@.len() ==> #[trigger] cs@[i] as int == csv[i],
            forall|i: int| 0 <= i < csv.len() ==> 0 <= #[trigger] csv[i] < p.insts@.len() && rec_ok(*p, lay, csv[i])
                && p.insts@[csv[i]] is Recurse,
            j <= cs@.len(),
            at <= at0 + 1006 * j,
            at0 < 0x0810_0000,
            out@ + rets_insns(*p, lay, csv, j as int, at as int) == s5 + rets_insns(*p, lay, csv, 0, at0 as int),
        decreases cs.len() - j,
    {
        let ghost before = out@;
        let c = cs[j];
        assert(c as int == csv[j as int]);
        assert(rec_ok(*p, lay, c as int));
        ret_b(out, p, l, c, at);
        let rl = ret_len_at_x(p, l, c);
        assert(before + rets_insns(*p, lay, csv, j as int, at as int) =~= out@ + rets_insns(
            *p,
            lay,
            csv,
            j + 1,
            at + rl,
        ));
        at += rl;
        j += 1;
    }
    assert(rets_insns(*p, lay, csv, j as int, at as int) =~= Seq::<Insn>::empty());
}

// ---- Lengths ----

/// [`restore_vars`]' words.
pub(crate) proof fn lemma_restore_len(vs: Seq<int>, i: int)
    requires
        0 <= i <= vs.len(),
    ensures
        restore_vars(vs, i).len() == 2 * (vs.len() - i),
    decreases vs.len() - i,
{
    if i < vs.len() {
        lemma_restore_len(vs, i + 1);
    }
}

/// [`ret_insns`]' words are [`ret_len`].
pub(crate) proof fn lemma_ret_len(p: Program<u8>, l: BtLay, j: int, at: int)
    ensures
        ret_insns(p, l, j, at).len() == ret_len(p, l, j),
{
    lemma_restore_len(ret_vars(l, list_at(p, j), 0), 0);
}

/// [`rets_insns`]' words are [`rets_len`].
pub(crate) proof fn lemma_rets_len(p: Program<u8>, l: BtLay, cs: Seq<int>, i: int, at: int)
    requires
        0 <= i <= cs.len(),
    ensures
        rets_insns(p, l, cs, i, at).len() == rets_len(p, l, cs, i),
    decreases cs.len() - i,
{
    if i < cs.len() {
        lemma_ret_len(p, l, cs[i], at);
        lemma_rets_len(p, l, cs, i + 1, at + ret_len(p, l, cs[i]));
    }
}

/// [`tree_insns`]' words: two a call.
pub(crate) proof fn lemma_tree_len(p: Program<u8>, l: BtLay, cs: Seq<int>, i: int, at: int, rj: int)
    requires
        0 <= i <= cs.len(),
    ensures
        tree_insns(p, l, cs, i, at, rj).len() == 2 * (cs.len() - i),
    decreases cs.len() - i,
{
    if i < cs.len() {
        lemma_tree_len(p, l, cs, i + 1, at + 2, rj + ret_len(p, l, cs[i]));
    }
}

/// A recursion's template's words, past its head's charge at `q`, are
/// [`call_len`] or [`end_len`].
pub(crate) proof fn lemma_rec_len(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is Recurse || p.insts@[k] is GroupEnd,
        0 <= nv(l),
    ensures
        p.insts@[k] is Recurse ==> rec_insns(p, l, k, q).len() == call_len(l),
        p.insts@[k] matches Inst::GroupEnd { group } ==> rec_insns(p, l, k, q).len() == end_len(p, l, group),
{
    super::btrun::lemma_snap_len(0, nv(l));
    match p.insts@[k] {
        Inst::GroupEnd { group } => {
            let cs = calls_into(p, group, 0);
            let m = cs.len() as int;
            let r0 = end_r0(l, q, m);
            let t2 = r0 - 2 * m - 1;
            super::btsim::lemma_ctree_len(l, cs, 0, q + 11, end_r(q, m));
            lemma_tree_len(p, l, cs, 0, t2, r0);
            lemma_rets_len(p, l, cs, 0, r0);
        },
        _ => {},
    }
}

/// [`rets_len`] reads only the layout's slots and registers.
proof fn lemma_rets_len_same(p: Program<u8>, a: BtLay, b: BtLay, cs: Seq<int>, i: int)
    requires
        a.nslots == b.nslots,
        a.nregs == b.nregs,
        0 <= i <= cs.len(),
    ensures
        rets_len(p, a, cs, i) == rets_len(p, b, cs, i),
    decreases cs.len() - i,
{
    if i < cs.len() {
        lemma_ret_vars_same(a, b, list_at(p, cs[i]), 0);
        lemma_rets_len_same(p, a, b, cs, i + 1);
    }
}

/// [`ret_vars`] reads only the layout's slots and registers.
proof fn lemma_ret_vars_same(a: BtLay, b: BtLay, list: Seq<u32>, j: int)
    requires
        a.nslots == b.nslots,
        a.nregs == b.nregs,
    ensures
        ret_vars(a, list, j) == ret_vars(b, list, j),
    decreases a.nslots + a.nregs - j,
{
    if 0 <= j < a.nslots + a.nregs {
        lemma_ret_vars_same(a, b, list, j + 1);
    }
}

/// A `GroupEnd`'s words, piece by piece: the link's load, the first
/// compare and its `b` on, the link into x14 and the return's mark's
/// push, the link's load again, the compare tree and its `b` to the bail
/// exit, and the returns.
pub(crate) proof fn lemma_end_code(is: Seq<Insn>, l: BtLay, p: Program<u8>, k: int, q: int, group: u32)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] == (Inst::GroupEnd { group }),
        1 <= nv(l),
        super::sim::at_code(is, q, rec_insns(p, l, k, q)),
    ensures
        ({
            let cs = calls_into(p, group, 0);
            let m = cs.len() as int;
            let nx = l.heads[k + 1];
            let r = end_r(q, m);
            let a = r + 1 + push_len(l);
            let t2 = a + 11;
            let r0 = end_r0(l, q, m);
            &&& super::sim::at_code(is, q, link_insns(q, l, nx))
            &&& super::sim::at_code(is, q + 11, super::btsim::ctree_insns(l, cs, 0, q + 11, r))
            &&& super::sim::at_code(is, q + 11 + 2 * m, seq![b_to(q + 11 + 2 * m, nx)])
            &&& super::sim::at_code(is, r, seq![Insn::LdrBlk { t: 14, k: blink(l) as u32 }])
            &&& super::sim::at_code(is, r + 1, push_insns(r + 1, l.site[k], l))
            &&& super::sim::at_code(is, a, link_insns(a, l, bail_pc()))
            &&& super::sim::at_code(is, t2, tree_insns(p, l, cs, 0, t2, r0))
            &&& super::sim::at_code(is, t2 + 2 * m, seq![b_to(t2 + 2 * m, bail_pc())])
            &&& super::sim::at_code(is, r0, rets_insns(p, l, cs, 0, r0))
            &&& rec_insns(p, l, k, q).len() == r0 + rets_len(p, l, cs, 0) - q
            &&& push_insns(r + 1, l.site[k], l).len() == push_len(l)
            &&& r0 == t2 + 2 * m + 1
        }),
{
    super::btrun::lemma_snap_len(0, nv(l));
    let cs = calls_into(p, group, 0);
    let m = cs.len() as int;
    let nx = l.heads[k + 1];
    let r = end_r(q, m);
    let a = r + 1 + push_len(l);
    let t2 = a + 11;
    let r0 = end_r0(l, q, m);
    let a1 = link_insns(q, l, nx);
    let ct = super::btsim::ctree_insns(l, cs, 0, q + 11, r);
    let b1 = seq![b_to(q + 11 + 2 * m, nx)];
    let ld = seq![Insn::LdrBlk { t: 14, k: blink(l) as u32 }];
    let pu = push_insns(r + 1, l.site[k], l);
    let a4 = link_insns(a, l, bail_pc());
    let tr = tree_insns(p, l, cs, 0, t2, r0);
    let b2 = seq![b_to(t2 + 2 * m, bail_pc())];
    let rt = rets_insns(p, l, cs, 0, r0);
    super::btsim::lemma_ctree_len(l, cs, 0, q + 11, r);
    lemma_tree_len(p, l, cs, 0, t2, r0);
    lemma_rets_len(p, l, cs, 0, r0);
    assert(rec_insns(p, l, k, q) == a1 + ct + b1 + ld + pu + a4 + tr + b2 + rt);
    super::sim::lemma_at_code_split(is, q, a1 + ct + b1 + ld + pu + a4 + tr + b2, rt);
    super::sim::lemma_at_code_split(is, q, a1 + ct + b1 + ld + pu + a4 + tr, b2);
    super::sim::lemma_at_code_split(is, q, a1 + ct + b1 + ld + pu + a4, tr);
    super::sim::lemma_at_code_split(is, q, a1 + ct + b1 + ld + pu, a4);
    super::sim::lemma_at_code_split(is, q, a1 + ct + b1 + ld, pu);
    super::sim::lemma_at_code_split(is, q, a1 + ct + b1, ld);
    super::sim::lemma_at_code_split(is, q, a1 + ct, b1);
    super::sim::lemma_at_code_split(is, q, a1, ct);
}

/// [`calls_into`] reads only the instructions.
pub(crate) proof fn lemma_calls_same(p: Program<u8>, q: Program<u8>, g: u32, k: int)
    requires
        p.insts == q.insts,
    ensures
        calls_into(p, g, k) == calls_into(q, g, k),
    decreases p.insts@.len() - k,
{
    if 0 <= k < p.insts@.len() {
        lemma_calls_same(p, q, g, k + 1);
    }
}

/// [`rets_len`] reads only the instructions and the lists.
proof fn lemma_rets_len_prog(p: Program<u8>, q: Program<u8>, l: BtLay, cs: Seq<int>, i: int)
    requires
        p.insts == q.insts,
        p.lists == q.lists,
    ensures
        rets_len(p, l, cs, i) == rets_len(q, l, cs, i),
    decreases cs.len() - i,
{
    if 0 <= i < cs.len() {
        assert(list_at(p, cs[i]) == list_at(q, cs[i]));
        lemma_rets_len_prog(p, q, l, cs, i + 1);
    }
}

/// [`tree_insns`] reads only the instructions and the lists.
proof fn lemma_tree_prog(p: Program<u8>, q: Program<u8>, l: BtLay, cs: Seq<int>, i: int, at: int, rj: int)
    requires
        p.insts == q.insts,
        p.lists == q.lists,
    ensures
        tree_insns(p, l, cs, i, at, rj) == tree_insns(q, l, cs, i, at, rj),
    decreases cs.len() - i,
{
    if 0 <= i < cs.len() {
        assert(list_at(p, cs[i]) == list_at(q, cs[i]));
        lemma_tree_prog(p, q, l, cs, i + 1, at + 2, rj + ret_len(p, l, cs[i]));
    }
}

/// [`rets_insns`] reads only the instructions and the lists.
proof fn lemma_rets_prog(p: Program<u8>, q: Program<u8>, l: BtLay, cs: Seq<int>, i: int, at: int)
    requires
        p.insts == q.insts,
        p.lists == q.lists,
    ensures
        rets_insns(p, l, cs, i, at) == rets_insns(q, l, cs, i, at),
    decreases cs.len() - i,
{
    if 0 <= i < cs.len() {
        assert(list_at(p, cs[i]) == list_at(q, cs[i]));
        lemma_rets_prog(p, q, l, cs, i + 1, at + ret_len(p, l, cs[i]));
    }
}

/// A recursion's template and what the layout asks of it read only the
/// instructions and the lists, not the mode (`btsim::nonutf`).
pub(crate) proof fn lemma_rec_prog(p: Program<u8>, q: Program<u8>, l: BtLay, k: int, at: int)
    requires
        p.insts == q.insts,
        p.lists == q.lists,
        0 <= k < p.insts@.len(),
    ensures
        rec_insns(p, l, k, at) == rec_insns(q, l, k, at),
        rec_ok(p, l, k) == rec_ok(q, l, k),
{
    reveal(rec_refused);
    match p.insts@[k] {
        Inst::GroupEnd { group } => {
            lemma_calls_same(p, q, group, 0);
            let cs = calls_into(p, group, 0);
            let m = cs.len() as int;
            let r0 = end_r0(l, at, m);
            let t2 = r0 - 2 * m - 1;
            lemma_tree_prog(p, q, l, cs, 0, t2, r0);
            lemma_rets_prog(p, q, l, cs, 0, r0);
        },
        Inst::Recurse { returns, .. } => {
            assert(returns_list(p, returns) == returns_list(q, returns));
        },
        _ => {},
    }
}

/// A recursion's template's words ([`call_len`], [`end_len`]) read only
/// the layout's slots and registers (and, BT-mark, its mark's word).
pub(crate) proof fn lemma_len_same(p: Program<u8>, a: BtLay, b: BtLay)
    requires
        a.nslots == b.nslots,
        a.nregs == b.nregs,
        a.mark == b.mark,
    ensures
        call_len(a) == call_len(b),
        forall|g: u32| #[trigger] end_len(p, a, g) == end_len(p, b, g),
{
    assert forall|g: u32| #[trigger] end_len(p, a, g) == end_len(p, b, g) by {
        lemma_rets_len_same(p, a, b, calls_into(p, g, 0), 0);
    }
}

} // verus!
