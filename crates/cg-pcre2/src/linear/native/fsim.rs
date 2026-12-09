//! JS3 for a find program (JF1): an unanchored search's code, the start
//! scan and at most [`FIND_TRIES`](super::FIND_TRIES) anchored searches
//! with the path set back between them, answers as the IR's unanchored
//! driver ([`spec::ir_find`](super::spec::ir_find)).
//!
//! The code is the anchored program's blocks, unchanged, whose return is
//! the try's end ([`tryend_insns`]) instead of `mov x0, x6; ret`, behind a
//! driver: `bti c; movz w13, #tries`, the scan ([`Find::scan`]'s run, with
//! the run templates and their simulations, `sim::lemma_run` and
//! `vsim::lemma_vrun`), the start-of-line gate (`sim::sline_insns`), and
//! the try ([`try_insns`]).

// `FindLay` is ghost: it exists only in proofs.
#![allow(missing_debug_implementations)]

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::check::{Cond, Insn};
#[cfg(verus_keep_ghost)]
use super::check::{Mach, m64, simm, w32};
#[cfg(verus_keep_ghost)]
use super::sim::{
    Cm, Mem, at_code, bit, code_pre, enc, exec_c, fits, lemma_at_code_split, lemma_exec_one,
    lemma_exec_split, lemma_rel19, lemma_rel26, lemma_s_add, lemma_s_b, lemma_s_bcond,
    lemma_s_cmp_imm, lemma_s_cmp_len, lemma_s_ldrb_subj, lemma_s_mov_x0, lemma_turn, mem_ok, mv,
    one, reach_ret, reach_ret_get, rel, rel19, rel26, run_ok, sane, sline_insns, step_c, turn_pre,
};
#[cfg(verus_keep_ghost)]
use super::spec;
#[cfg(verus_keep_ghost)]
use super::spec::{
    IrState, class_at, edge_from, edge_spec, ir_run, ir_search, ir_start, ir_turn, run_end,
};
#[cfg(verus_keep_ghost)]
use super::{Block, Edge, Find, LOOK_START_LINE, Program};
#[cfg(verus_keep_ghost)]
use crate::linear::onepass::looks_spec;

verus! {

/// The try's end's path resets: `str x6, [x4, #8k]` for each slot `k`
/// from `k` on that `resets` names.
pub(crate) open spec fn reset_insns(resets: u32, k: int) -> Seq<Insn>
    decreases 32 - k,
{
    if k >= 32 || k < 0 {
        seq![]
    } else if bit(resets, k) {
        seq![Insn::StrPath { t: 6, k: k as u32 }] + reset_insns(resets, k + 1)
    } else {
        reset_insns(resets, k + 1)
    }
}

/// The try's end at `r`: to the hit's return when the try matched (x6 not
/// all ones); else the path set back, one try paid for, the position back
/// to the try's start, to the miss's return when that was the end, else
/// one on, to the resume's return when no try is left, else back to the
/// scan at word 2. `hit` is the word after it.
pub(crate) open spec fn tryend_insns(resets: u32, r: int) -> Seq<Insn> {
    let l = reset_insns(resets, 0).len() as int;
    let q = r + 2 + l;
    let hit = q + 7;
    seq![Insn::CmnX6, Insn::BCond { cond: Cond::Ne, imm: rel19(r + 1, hit) }] + reset_insns(resets, 0) + seq![
        Insn::SubW13,
        Insn::MovX2X12,
        Insn::CmpX2X1,
        Insn::BCond { cond: Cond::Hs, imm: rel19(q + 3, hit + 3) },
        Insn::AddX2,
        Insn::CbW { r: 13, nz: false, imm: rel19(q + 5, hit + 6) },
        Insn::B { imm: rel26(q + 6, 2) },
    ]
}

/// The three returns after the try's end (at `hit`): the match, its start
/// in path slot 0; no match, slot 0 all ones; and the resume, slot 0 the
/// first position not tried.
pub(crate) open spec fn exits_insns() -> Seq<Insn> {
    seq![
        Insn::StrPath { t: 12, k: 0 },
        Insn::MovX0X6,
        Insn::Ret,
        Insn::StrPath { t: 6, k: 0 },
        Insn::MovX0X6,
        Insn::Ret,
        Insn::MovX12X2,
        Insn::StrPath { t: 12, k: 0 },
        Insn::MovX0X6,
        Insn::Ret,
    ]
}

/// A try at `q`: its start in x12, then the start block.
pub(crate) open spec fn try_insns(q: int, head: int) -> Seq<Insn> {
    seq![Insn::MovX12X2, Insn::B { imm: rel26(q + 1, head) }]
}

/// Where the start-of-line gate fails, at `q`: on to the unit after the
/// next newline, and back to the scan; to `end` at the subject's end.
pub(crate) open spec fn skip_insns(q: int, nl: u8, end: int) -> Seq<Insn> {
    seq![
        Insn::CmpX2X1,
        Insn::BCond { cond: Cond::Hs, imm: rel19(q + 1, end) },
        Insn::LdrbSubject { t: 10, m: 2 },
        Insn::AddX2,
        Insn::CmpImm { n: 10, imm: nl as u32 },
        Insn::BCond { cond: Cond::Ne, imm: rel19(q + 5, q) },
        Insn::B { imm: rel26(q + 6, 2) },
    ]
}

/// Where a find program's parts are: the try's end `r`, the scan's
/// unit-at-a-time head `h`, end `end`, loop back `next` and leaving unit
/// `step`, the try `tried`, and the gate's skip `skip`.
// Only proofs construct it; the build erases ghost code.
#[allow(dead_code)]
pub(crate) ghost struct FindLay {
    pub(crate) r: int,
    pub(crate) h: int,
    pub(crate) end: int,
    pub(crate) next: int,
    pub(crate) step: int,
    pub(crate) tried: int,
    pub(crate) skip: int,
}

/// What a find program's code must be for JS3: the driver's parts at
/// their places, every block's code with the try's end as its return
/// (`code_pre`, as the anchored program's), and no store to a path slot
/// the try's end does not set back.
pub(crate) open spec fn native_find_code(
    is: Seq<Insn>,
    p: Program,
    f: Find,
    tries: u32,
    heads: Seq<int>,
    lay: Seq<(int, int, int)>,
    fl: FindLay,
) -> bool {
    let hst = heads[p.start as int];
    let hit = fl.r + tryend_insns(f.resets, fl.r).len();
    &&& 4 <= is.len() <= 0x7C00
    &&& p.wf()
    &&& super::find_ok(p, f)
    &&& 1 <= tries <= 15
    &&& heads.len() == p.blocks@.len()
    &&& 0 <= hst < is.len()
    &&& is[0] == Insn::Bti
    &&& is[1] == Insn::MovzW13 { imm: tries }
    &&& (fl.h == 2 || super::vsim::vec_ok(is, p, f.scan, 2, fl.h))
    &&& run_ok(is, p, f.scan, fl.h, fl.end, fl.next, fl.step)
    &&& 0 <= fl.step < is.len() && 0 <= fl.end < is.len()
    &&& f.line ==> at_code(is, fl.step, sline_insns(fl.step, p.newline, fl.skip)) && fl.tried == fl.step + 5 && at_code(
        is,
        fl.skip,
        skip_insns(fl.skip, p.newline, fl.end),
    )
    &&& !f.line ==> fl.tried == fl.step
    &&& at_code(is, fl.tried, try_insns(fl.tried, hst))
    &&& f.at_end ==> at_code(is, fl.end, try_insns(fl.end, hst))
    &&& !f.at_end ==> at_code(is, fl.end, seq![Insn::B { imm: rel26(fl.end, hit + 3) }])
    &&& 2 <= fl.r
    &&& at_code(is, fl.r, tryend_insns(f.resets, fl.r))
    &&& at_code(is, hit, exits_insns())
    &&& lay.len() == p.blocks@.len()
    &&& forall|b: int|
        0 <= b < p.blocks@.len() && 0 <= heads[b] < is.len() ==> #[trigger] code_pre(is, p, heads, fl.r, b, lay[b].0, lay[b].1, lay[b].2)
    &&& forall|pc: int| 0 <= pc < is.len() ==> resets_cover(f.resets, #[trigger] is[pc])
    &&& forall|pc: int| 0 <= pc < is.len() ==> super::check::wf(#[trigger] is[pc])
    &&& fits(f.resets, p.width_spec() as int)
}

/// `i` is no store to a path slot but one `resets` names.
pub(crate) open spec fn resets_cover(resets: u32, i: Insn) -> bool {
    match i {
        Insn::StrX2 { b, k } => b == 4 ==> bit(resets, k as int),
        Insn::StrPath { k, .. } => bit(resets, k as int),
        _ => true,
    }
}


/// What an unanchored search of `p` from a position answers (JF1): the
/// leftmost match at `q` with its end and output slots, no match, or no
/// match before `q`, the first position not tried.
// Only proofs construct it; the build erases ghost code.
#[allow(dead_code)]
pub(crate) ghost enum Fd {
    Hit { q: int, e: usize, out: Seq<usize> },
    Miss,
    Resume { q: int },
}

/// Position `q` is one the find code skips without a try ([`Find`]): its
/// unit's class is in the scan's run, it is not at a line start under the
/// line gate, or it is the end and the start block has no end record.
pub(crate) open spec fn gated(p: Program, f: Find, s: Seq<u8>, q: int) -> bool {
    if q == s.len() {
        !f.at_end
    } else {
        &&& 0 <= q < s.len()
        &&& f.scan.run@.contains(class_at(p, s, q)) || (f.line && q > 0 && s[q - 1] != p.newline)
    }
}

/// The IR's unanchored driver (JF1): from `pos`, skip the gated positions,
/// and search each other one ([`ir_search`]) until one matches; after `k`
/// searches that fail, give back the next position.
pub(crate) open spec fn ir_find(p: Program, f: Find, s: Seq<u8>, pos: int, out0: Seq<usize>, k: nat) -> Fd
    decreases s.len() + 1 - pos,
{
    if pos < 0 || pos > s.len() {
        Fd::Miss
    } else if gated(p, f, s, pos) {
        ir_find(p, f, s, pos + 1, out0, k)
    } else {
        match ir_search(p, s, pos, out0) {
            Some((Some(e), o)) => Fd::Hit { q: pos, e, out: o },
            _ => if pos == s.len() {
                Fd::Miss
            } else if k <= 1 {
                Fd::Resume { q: pos + 1 }
            } else {
                ir_find(p, f, s, pos + 1, out0, (k - 1) as nat)
            },
        }
    }
}

/// The edge of every class of a block whose edges all need a start of line
/// (or stop) needs one too.
pub(crate) proof fn lemma_line_edge(b: Block, c: u8, i: int)
    requires
        super::line_edge(b.default),
        forall|j: int| 0 <= j < b.arms@.len() ==> super::line_edge(#[trigger] b.arms@[j].1),
    ensures
        super::line_edge(edge_from(b, c, i)),
    decreases b.arms@.len() - i,
{
    if 0 <= i < b.arms@.len() && !b.arms@[i].0@.contains(c) {
        lemma_line_edge(b, c, i + 1);
    }
}

/// A gated position's search finds no match and leaves the output slots.
pub(crate) proof fn lemma_gated_fails(p: Program, f: Find, s: Seq<u8>, q: int, out0: Seq<usize>)
    requires
        p.wf(),
        super::find_ok(p, f),
        0 <= q <= s.len(),
        gated(p, f, s, q),
    ensures
        ir_search(p, s, q, out0) == Some((None::<usize>, out0)),
{
    let st = ir_start(p, q, out0);
    let b0 = p.blocks@[p.start as int];
    assert(super::block_wf(b0, p.blocks@.len() as int));
    assert((s.len() - q + 1) as nat >= 1);
    if q < s.len() {
        let c = class_at(p, s, q);
        if f.scan.run@.contains(c) {
            assert(b0.record is None && !b0.run@.contains(c) && edge_spec(b0, c) is Stop);
            assert(run_end(p, b0, s, q) == q);
        } else {
            assert(f.line && q > 0 && s[q - 1] != p.newline);
            assert(b0.run@.len() == 0);
            assert(!b0.run@.contains(c));
            assert(run_end(p, b0, s, q) == q);
            lemma_line_edge(b0, c, 0);
            match edge_spec(b0, c) {
                Edge::Go { looks, .. } => {
                    assert(looks & LOOK_START_LINE != 0);
                    assert(looks != 0) by (bit_vector)
                        requires
                            looks & 4u8 != 0,
                    ;
                    assert(!looks_spec(looks, s, q, p.newline));
                },
                Edge::Stop => {},
            }
        }
    } else {
        assert(b0.end is None);
        assert(run_end(p, b0, s, q) == q);
    }
    assert(ir_turn(p, s, st) == Err::<IrState, (Option<usize>, Seq<usize>)>((None::<usize>, out0)));
}

/// A search that has found a match keeps one.
pub(crate) proof fn lemma_run_some(p: Program, s: Seq<u8>, st: IrState, fuel: nat)
    requires
        st.found is Some,
        ir_run(p, s, st, fuel) is Some,
    ensures
        (ir_run(p, s, st, fuel)->0).0 is Some,
    decreases fuel,
{
    if let Ok(nx) = ir_turn(p, s, st) {
        lemma_run_some(p, s, nx, (fuel - 1) as nat);
    }
}

/// A search that ends with no match leaves the output slots as they were.
pub(crate) proof fn lemma_run_none(p: Program, s: Seq<u8>, st: IrState, fuel: nat)
    requires
        st.found is None,
        ir_run(p, s, st, fuel) matches Some((None, _)),
    ensures
        (ir_run(p, s, st, fuel)->0).1 == st.out,
    decreases fuel,
{
    if let Ok(nx) = ir_turn(p, s, st) {
        if nx.found is Some {
            lemma_run_some(p, s, nx, (fuel - 1) as nat);
        } else {
            lemma_run_none(p, s, nx, (fuel - 1) as nat);
        }
    }
}

/// `ir_find` answers as the first position from `pos` whose search
/// matches: every one before a hit or a resume finds no match, and on a
/// miss none to the end does.
pub(crate) proof fn lemma_find_leftmost(p: Program, f: Find, s: Seq<u8>, pos: int, out0: Seq<usize>, k: nat)
    requires
        p.wf(),
        super::find_ok(p, f),
        0 <= pos,
        k >= 1,
    ensures
        match ir_find(p, f, s, pos, out0, k) {
            Fd::Hit { q, e, out } => pos <= q <= s.len() && ir_search(p, s, q, out0) == Some((Some(e), out)) && forall|r: int|
                pos <= r < q ==> #[trigger] ir_search(p, s, r, out0) matches Some((None, _)),
            Fd::Miss => forall|r: int| pos <= r <= s.len() ==> #[trigger] ir_search(p, s, r, out0) matches Some((None, _)),
            Fd::Resume { q } => pos < q <= s.len() && forall|r: int|
                pos <= r < q ==> #[trigger] ir_search(p, s, r, out0) matches Some((None, _)),
        },
    decreases s.len() + 1 - pos,
{
    if pos > s.len() {
        return;
    }
    spec::lemma_fuel_enough(p, s, ir_start(p, pos, out0));
    if gated(p, f, s, pos) {
        lemma_gated_fails(p, f, s, pos, out0);
        lemma_find_leftmost(p, f, s, pos + 1, out0, k);
    } else {
        match ir_search(p, s, pos, out0) {
            Some((Some(e), o)) => {},
            _ => {
                if pos < s.len() && k > 1 {
                    lemma_find_leftmost(p, f, s, pos + 1, out0, (k - 1) as nat);
                }
            },
        }
    }
}


/// `cmn x6, #1`'s step: the flags compare x6 with `2^64 - 1`.
pub(crate) proof fn lemma_s_cmn(c: Cm, mem: Mem)
    requires
        c.m.x.len() == 32,
    ensures
        step_c(c, Insn::CmnX6, mem) == Some(mv(c, c.m.pc + 1, c.m.x, c.m.x[6], m64() - 1)),
{
    reveal(step_c);
}

/// `mov x12, x2`'s step.
pub(crate) proof fn lemma_s_mov12(c: Cm, mem: Mem)
    requires
        c.m.x.len() == 32,
    ensures
        step_c(c, Insn::MovX12X2, mem) == Some(mv(c, c.m.pc + 1, c.m.x.update(12, c.m.x[2]), c.m.fa, c.m.fb)),
{
    reveal(step_c);
}

/// `mov x2, x12`'s step.
pub(crate) proof fn lemma_s_mov2(c: Cm, mem: Mem)
    requires
        c.m.x.len() == 32,
    ensures
        step_c(c, Insn::MovX2X12, mem) == Some(mv(c, c.m.pc + 1, c.m.x.update(2, c.m.x[12]), c.m.fa, c.m.fb)),
{
    reveal(step_c);
}

/// `movz w13, #imm`'s step.
pub(crate) proof fn lemma_s_movz13(c: Cm, imm: u32, mem: Mem)
    requires
        c.m.x.len() == 32,
    ensures
        step_c(c, Insn::MovzW13 { imm }, mem) == Some(mv(c, c.m.pc + 1, c.m.x.update(13, imm as int), c.m.fa, c.m.fb)),
{
    reveal(step_c);
}

/// `sub w13, w13, #1`'s step from a small x13 above 0.
pub(crate) proof fn lemma_s_sub13(c: Cm, mem: Mem)
    requires
        c.m.x.len() == 32,
        0 < c.m.x[13] <= 15,
    ensures
        step_c(c, Insn::SubW13, mem) == Some(mv(c, c.m.pc + 1, c.m.x.update(13, c.m.x[13] - 1), c.m.fa, c.m.fb)),
{
    reveal(step_c);
    assert(w32(c.m.x[13]) == c.m.x[13]);
}

/// `cbz w13` / `cbnz w13`'s step.
pub(crate) proof fn lemma_s_cb13(c: Cm, nz: bool, imm: u32, mem: Mem)
    requires
        c.m.x.len() == 32,
        0 <= c.m.x[13] <= 15,
    ensures
        step_c(c, Insn::CbW { r: 13, nz, imm }, mem) == Some(
            mv(c, if (c.m.x[13] != 0) == nz { c.m.pc + simm(imm, 19) } else { c.m.pc + 1 }, c.m.x, c.m.fa, c.m.fb),
        ),
{
    reveal(step_c);
    assert(w32(c.m.x[13]) == c.m.x[13]);
}

/// `str xT, [x4, #8k]`'s step: path slot `k` gets xT.
pub(crate) proof fn lemma_s_strpath(c: Cm, t: u32, k: u32, mem: Mem)
    requires
        c.m.x.len() == 32,
        t == 6 || t == 12,
    ensures
        step_c(c, Insn::StrPath { t, k }, mem) == Some(
            Cm { m: Mach { pc: c.m.pc + 1, ..c.m }, path: c.path.update(k as int, c.m.x[t as int] as usize), ..c },
        ),
{
    reveal(step_c);
}

/// A run of code whose path stores all set slots `resets` names leaves
/// every other slot, and the path's length, as they were.
pub(crate) proof fn lemma_path_frame(is: Seq<Insn>, c: Cm, mem: Mem, k: nat, resets: u32, j: int)
    requires
        forall|pc: int| 0 <= pc < is.len() ==> resets_cover(resets, #[trigger] is[pc]),
        forall|pc: int| 0 <= pc < is.len() ==> super::check::wf(#[trigger] is[pc]),
        0 <= j < c.path.len(),
        !bit(resets, j),
        exec_c(is, c, mem, k) is Some,
    ensures
        exec_c(is, c, mem, k)->0.path[j] == c.path[j],
        exec_c(is, c, mem, k)->0.path.len() == c.path.len(),
    decreases k,
{
    if k > 0 && 0 <= c.m.pc < is.len() {
        let i = is[c.m.pc];
        assert(resets_cover(resets, i));
        assert(super::check::wf(i));
        if let Some(n) = step_c(c, i, mem) {
            reveal(step_c);
            assert(n.path.len() == c.path.len());
            match i {
                Insn::StrX2 { b, k: kk } => {
                    if b == 4 {
                        assert(kk as int != j);
                        assert(n.path == c.path.update(kk as int, c.m.x[2] as usize));
                    } else {
                        assert(n.path == c.path);
                    }
                },
                Insn::StrPath { t, k: kk } => {
                    assert(kk as int != j);
                    assert(n.path == c.path.update(kk as int, c.m.x[t as int] as usize));
                },
                Insn::StrSlot { .. } => assert(n.path == c.path),
                _ => assert(n.path == c.path),
            }
            assert(n.path[j] == c.path[j]);
            lemma_path_frame(is, n, mem, (k - 1) as nat, resets, j);
        }
    }
}

/// The path slots `resets` names from `k` on get `v`.
pub(crate) open spec fn reset_from(path: Seq<usize>, resets: u32, v: usize, k: int) -> Seq<usize> {
    Seq::new(path.len(), |j: int| if k <= j && bit(resets, j) { v } else { path[j] })
}

/// The resets' simulation: each slot they name gets x6.
pub(crate) proof fn lemma_resets(is: Seq<Insn>, c: Cm, mem: Mem, resets: u32, k: int)
    requires
        c.m.x.len() == 32,
        0 <= k <= 32,
        c.path.len() <= 32,
        fits(resets, c.path.len() as int),
        at_code(is, c.m.pc, reset_insns(resets, k)),
    ensures
        exec_c(is, c, mem, reset_insns(resets, k).len() as nat) matches Some(d) && d.m.pc == c.m.pc + reset_insns(resets, k).len()
            && d.m == (Mach { pc: d.m.pc, ..c.m }) && d.out == c.out && d.v == c.v && d.path == reset_from(c.path, resets, c.m.x[6] as usize, k),
    decreases 32 - k,
{
    if k >= 32 {
        assert(reset_from(c.path, resets, c.m.x[6] as usize, k) =~= c.path);
    } else if bit(resets, k) {
        let t = reset_insns(resets, k);
        let tail = reset_insns(resets, k + 1);
        assert(t == seq![Insn::StrPath { t: 6, k: k as u32 }] + tail);
        lemma_at_code_split(is, c.m.pc, seq![Insn::StrPath { t: 6, k: k as u32 }], tail);
        assert(is[c.m.pc + 0] == t[0] && c.m.pc + 0 == c.m.pc);
        lemma_s_strpath(c, 6, k as u32, mem);
        let c1 = one(is, c, mem);
        lemma_resets(is, c1, mem, resets, k + 1);
        lemma_exec_one(is, c, mem, tail.len() as nat);
        assert(reset_from(c1.path, resets, c.m.x[6] as usize, k + 1) =~= reset_from(c.path, resets, c.m.x[6] as usize, k));
    } else {
        lemma_resets(is, c, mem, resets, k + 1);
        assert(reset_from(c.path, resets, c.m.x[6] as usize, k + 1) =~= reset_from(c.path, resets, c.m.x[6] as usize, k));
    }
}

/// [`super::sim::lemma_search`] with the return at `ret`: from a state
/// standing for `st`, code whose blocks all meet `code_pre` with that
/// return reaches it with the match and output `ir_run` gives.
pub(crate) proof fn lemma_search_r(
    is: Seq<Insn>,
    p: Program,
    mem: Mem,
    heads: Seq<int>,
    lay: Seq<(int, int, int)>,
    ret: int,
    st: IrState,
    c: Cm,
    fuel: nat,
)
    requires
        mem_ok(mem, p),
        lay.len() == p.blocks@.len(),
        heads.len() == p.blocks@.len(),
        forall|b: int| 0 <= b < p.blocks@.len() && 0 <= heads[b] < is.len() ==> #[trigger] code_pre(is, p, heads, ret, b, lay[b].0, lay[b].1, lay[b].2),
        sane(c, mem),
        rel(c, st, heads),
        0 <= c.m.pc < is.len(),
        ir_run(p, mem.subj, st, fuel) is Some,
    ensures
        ({
            let (f, o) = ir_run(p, mem.subj, st, fuel)->0;
            reach_ret(is, c, mem, ret, enc(f), o)
        }),
    decreases fuel,
{
    let b = st.b;
    assert(0 <= b < p.blocks@.len());
    assert(code_pre(is, p, heads, ret, b, lay[b].0, lay[b].1, lay[b].2));
    assert(turn_pre(is, p, mem, heads, ret, b, lay[b].0, lay[b].1, lay[b].2));
    lemma_turn(is, p, mem, st, c, heads, ret, lay[b].0, lay[b].1, lay[b].2);
    match ir_turn(p, mem.subj, st) {
        Err((f, o)) => {},
        Ok(nx) => {
            let j = choose|j: nat| #[trigger] exec_c(is, c, mem, j) matches Some(e) && rel(e, nx, heads) && sane(e, mem) && 0 <= e.m.pc < is.len()
                && (forall|r: int| 0 <= r < 32 && r != 2 && r != 6 && r != 8 && r != 9 && r != 10 && r != 11 ==> #[trigger] e.m.x[r] == c.m.x[r]);
            let d = exec_c(is, c, mem, j)->0;
            lemma_search_r(is, p, mem, heads, lay, ret, nx, d, (fuel - 1) as nat);
            let (f, o) = ir_run(p, mem.subj, nx, (fuel - 1) as nat)->0;
            let (k, e) = reach_ret_get(is, d, mem, ret, enc(f), o);
            lemma_exec_split(is, c, mem, j, k);
            assert(exec_c(is, c, mem, j + k) == Some(e));
        },
    }
}


/// The path a search starts with: every slot unset.
pub(crate) open spec fn unset_path(n: nat) -> Seq<usize> {
    Seq::new(n, |j: int| usize::MAX)
}

/// The code returns from `c` with `r`, the answer of a search whose output
/// slots were `out0`: x0 the match's end (all ones for none), path slot 0
/// its start (all ones for no match, the first position not tried for a
/// resume), and the output slots.
pub(crate) open spec fn find_done(is: Seq<Insn>, c: Cm, mem: Mem, r: Fd, out0: Seq<usize>) -> bool {
    exists|k: nat| #[trigger] exec_c(is, c, mem, k) matches Some(d) && 0 <= d.m.pc < is.len() && is[d.m.pc] == Insn::Ret && match r {
        Fd::Hit { q, e, out } => d.m.x[0] == e as int && d.path[0] as int == q && d.out == out,
        Fd::Miss => d.m.x[0] == usize::MAX as int && d.path[0] == usize::MAX && d.out == out0,
        Fd::Resume { q } => d.m.x[0] == usize::MAX as int && d.path[0] as int == q && d.out == out0,
    }
}

/// Returning after some steps is returning.
pub(crate) proof fn lemma_done_after(is: Seq<Insn>, c: Cm, d: Cm, mem: Mem, j: nat, r: Fd, out0: Seq<usize>)
    requires
        exec_c(is, c, mem, j) == Some(d),
        find_done(is, d, mem, r, out0),
    ensures
        find_done(is, c, mem, r, out0),
{
    let k = choose|k: nat| #[trigger] exec_c(is, d, mem, k) matches Some(e) && 0 <= e.m.pc < is.len() && is[e.m.pc] == Insn::Ret && match r {
        Fd::Hit { q, e: x, out } => e.m.x[0] == x as int && e.path[0] as int == q && e.out == out,
        Fd::Miss => e.m.x[0] == usize::MAX as int && e.path[0] == usize::MAX && e.out == out0,
        Fd::Resume { q } => e.m.x[0] == usize::MAX as int && e.path[0] as int == q && e.out == out0,
    };
    lemma_exec_split(is, c, mem, j, k);
    assert(exec_c(is, c, mem, j + k) == exec_c(is, d, mem, k));
}

/// The returns' simulation from `hit + w`, `w` 0 (the match), 3 (none) or
/// 6 (the resume): x0 gets x6, and path slot 0 x12, x6 or x2.
pub(crate) proof fn lemma_exit(is: Seq<Insn>, c: Cm, mem: Mem, hit: int, w: int)
    requires
        c.m.x.len() == 32,
        c.path.len() > 0,
        at_code(is, hit, exits_insns()),
        w == 0 || w == 3 || w == 6,
        c.m.pc == hit + w,
    ensures
        exists|k: nat| #[trigger] exec_c(is, c, mem, k) matches Some(d) && 0 <= d.m.pc < is.len() && is[d.m.pc] == Insn::Ret
            && d.m.x[0] == c.m.x[6] && d.out == c.out && d.path[0] == (if w == 0 {
                c.m.x[12] as usize
            } else if w == 3 {
                c.m.x[6] as usize
            } else {
                c.m.x[2] as usize
            }),
{
    let t = exits_insns();
    assert(is[hit + 0] == t[0] && is[hit + 1] == t[1] && is[hit + 2] == t[2] && is[hit + 3] == t[3] && is[hit + 4] == t[4]);
    assert(is[hit + 5] == t[5] && is[hit + 6] == t[6] && is[hit + 7] == t[7] && is[hit + 8] == t[8] && is[hit + 9] == t[9]);
    let mut c0 = c;
    if w == 6 {
        lemma_s_mov12(c, mem);
        c0 = one(is, c, mem);
        lemma_exec_one(is, c, mem, 2);
    }
    let tt: u32 = if w == 3 { 6 } else { 12 };
    lemma_s_strpath(c0, tt, 0, mem);
    let c1 = one(is, c0, mem);
    lemma_s_mov_x0(c1, mem);
    let c2 = one(is, c1, mem);
    lemma_exec_one(is, c0, mem, 1);
    lemma_exec_one(is, c1, mem, 0);
    if w == 6 {
        assert(exec_c(is, c, mem, 3) == Some(c2));
        assert(c2.path[0] == c.m.x[2] as usize);
    } else {
        assert(exec_c(is, c, mem, 2) == Some(c2));
    }
}


/// A state at the scan (word 2) standing for the unanchored search at
/// `pos` with `k` tries left: no match yet, the path unset, the output
/// slots `out0`.
pub(crate) open spec fn scan_state(d: Cm, mem: Mem, pos: int, k: int, out0: Seq<usize>) -> bool {
    &&& d.m.pc == 2
    &&& sane(d, mem)
    &&& d.m.x[2] == pos
    &&& d.m.x[6] == usize::MAX as int
    &&& d.path == unset_path(mem.slots)
    &&& d.out == out0
    &&& d.m.x[13] == k
    &&& 1 <= k <= 15
}

/// The code reaches a [`scan_state`] from `c`.
pub(crate) open spec fn reach_scan(is: Seq<Insn>, c: Cm, mem: Mem, pos: int, k: int, out0: Seq<usize>) -> bool {
    exists|j: nat| #[trigger] exec_c(is, c, mem, j) matches Some(d) && scan_state(d, mem, pos, k, out0)
}

/// The try's end's simulation, at `r` after a try at `q` with `k` tries
/// left that ended with `found` and output slots `o`: to the match's
/// return; else, the path set back and one try paid, to no match's return
/// at the end, the resume's when no try is left, or the scan one on.
pub(crate) proof fn lemma_tryend(
    is: Seq<Insn>,
    resets: u32,
    mem: Mem,
    c: Cm,
    r: int,
    q: int,
    k: int,
    found: Option<usize>,
    o: Seq<usize>,
    out0: Seq<usize>,
)
    requires
        4 <= is.len() <= 0x7C00,
        2 <= r,
        at_code(is, r, tryend_insns(resets, r)),
        at_code(is, r + tryend_insns(resets, r).len(), exits_insns()),
        c.m.pc == r,
        c.m.x.len() == 32,
        forall|j: int| 0 <= j < 32 ==> 0 <= #[trigger] c.m.x[j] < m64(),
        c.m.x[1] == mem.subj.len(),
        mem.subj.len() < usize::MAX,
        usize::MAX as int == m64() - 1,
        c.m.x[6] == enc(found),
        found matches Some(e) ==> e <= mem.subj.len(),
        c.out == o,
        out0.len() == mem.slots,
        c.m.x[12] == q,
        0 <= q <= mem.subj.len(),
        c.m.x[13] == k,
        1 <= k <= 15,
        c.path.len() == mem.slots,
        mem.slots == 16 || mem.slots == 32,
        fits(resets, mem.slots as int),
        forall|j: int| 0 <= j < mem.slots && !bit(resets, j) ==> c.path[j] == usize::MAX,
        found is None ==> o == out0,
    ensures
        found matches Some(e) ==> find_done(is, c, mem, Fd::Hit { q, e, out: o }, out0),
        found is None && q == mem.subj.len() ==> find_done(is, c, mem, Fd::Miss, out0),
        found is None && q < mem.subj.len() && k == 1 ==> find_done(is, c, mem, Fd::Resume { q: q + 1 }, out0),
        found is None && q < mem.subj.len() && k > 1 ==> reach_scan(is, c, mem, q + 1, k - 1, out0),
{
    let t = tryend_insns(resets, r);
    let rs = reset_insns(resets, 0);
    let l = rs.len() as int;
    let q0 = r + 2 + l;
    let hit = q0 + 7;
    lemma_reset_len(resets, 0);
    let a = seq![Insn::CmnX6, Insn::BCond { cond: Cond::Ne, imm: rel19(r + 1, hit) }];
    let b = seq![
        Insn::SubW13,
        Insn::MovX2X12,
        Insn::CmpX2X1,
        Insn::BCond { cond: Cond::Hs, imm: rel19(q0 + 3, hit + 3) },
        Insn::AddX2,
        Insn::CbW { r: 13, nz: false, imm: rel19(q0 + 5, hit + 6) },
        Insn::B { imm: rel26(q0 + 6, 2) },
    ];
    assert(t == a + rs + b);
    lemma_at_code_split(is, r, a + rs, b);
    lemma_at_code_split(is, r, a, rs);
    assert(t.len() == l + 9);
    lemma_rel19(r + 1, hit);
    lemma_rel19(q0 + 3, hit + 3);
    lemma_rel19(q0 + 5, hit + 6);
    lemma_rel26(q0 + 6, 2);
    assert(is[r + 0] == a[0] && r + 0 == r && is[r + 1] == a[1]);
    // cmn x6, #1; b.ne hit
    lemma_s_cmn(c, mem);
    let c1 = one(is, c, mem);
    lemma_s_bcond(c1, Cond::Ne, rel19(r + 1, hit), mem);
    let c2 = one(is, c1, mem);
    lemma_exec_one(is, c, mem, 1);
    lemma_exec_one(is, c1, mem, 0);
    assert(exec_c(is, c, mem, 2) == Some(c2));
    if let Some(e) = found {
        assert(c2.m.pc == hit);
        lemma_exit(is, c2, mem, hit, 0);
        let kk = choose|kk: nat| #[trigger] exec_c(is, c2, mem, kk) matches Some(d) && 0 <= d.m.pc < is.len() && is[d.m.pc] == Insn::Ret
            && d.m.x[0] == c2.m.x[6] && d.out == c2.out && d.path[0] == c2.m.x[12] as usize;
        lemma_exec_split(is, c, mem, 2, kk);
        assert(exec_c(is, c, mem, 2 + kk) == exec_c(is, c2, mem, kk));
        return;
    }
    assert(c2.m.pc == r + 2);
    // The resets: every slot they name gets x6, all ones.
    lemma_resets(is, c2, mem, resets, 0);
    let c3 = exec_c(is, c2, mem, l as nat)->0;
    lemma_exec_split(is, c, mem, 2, l as nat);
    assert(c3.path =~= unset_path(mem.slots)) by {
        assert forall|j: int| 0 <= j < mem.slots implies c3.path[j] == usize::MAX by {
            if !bit(resets, j) {
            }
        }
    }
    assert(c3.m.pc == q0);
    assert(is[q0 + 0] == b[0] && q0 + 0 == q0);
    assert(is[q0 + 1] == b[1] && is[q0 + 2] == b[2] && is[q0 + 3] == b[3] && is[q0 + 4] == b[4] && is[q0 + 5] == b[5]
        && is[q0 + 6] == b[6]);
    // sub w13, w13, #1; mov x2, x12; cmp x2, x1; b.hs miss
    lemma_s_sub13(c3, mem);
    let c4 = one(is, c3, mem);
    lemma_s_mov2(c4, mem);
    let c5 = one(is, c4, mem);
    lemma_s_cmp_len(c5, mem);
    let c6 = one(is, c5, mem);
    lemma_s_bcond(c6, Cond::Hs, rel19(q0 + 3, hit + 3), mem);
    let c7 = one(is, c6, mem);
    lemma_exec_one(is, c3, mem, 3);
    lemma_exec_one(is, c4, mem, 2);
    lemma_exec_one(is, c5, mem, 1);
    lemma_exec_one(is, c6, mem, 0);
    assert(exec_c(is, c3, mem, 4) == Some(c7));
    lemma_exec_split(is, c, mem, 2 + l as nat, 4);
    assert(exec_c(is, c, mem, (2 + l + 4) as nat) == Some(c7));
    assert(c7.m.x[2] == q && c7.m.x[13] == k - 1 && c7.m.x[6] == usize::MAX as int);
    if q == mem.subj.len() {
        assert(c7.m.pc == hit + 3);
        lemma_exit(is, c7, mem, hit, 3);
        let kk = choose|kk: nat| #[trigger] exec_c(is, c7, mem, kk) matches Some(d) && 0 <= d.m.pc < is.len() && is[d.m.pc] == Insn::Ret
            && d.m.x[0] == c7.m.x[6] && d.out == c7.out && d.path[0] == c7.m.x[6] as usize;
        assert(find_done(is, c7, mem, Fd::Miss, out0)) by {
            assert(exec_c(is, c7, mem, kk) matches Some(d) && 0 <= d.m.pc < is.len() && is[d.m.pc] == Insn::Ret
                && d.m.x[0] == usize::MAX as int && d.path[0] == usize::MAX && d.out == out0);
        }
        lemma_done_after(is, c, c7, mem, (2 + l + 4) as nat, Fd::Miss, out0);
        return;
    }
    // add x2, x2, #1; cbz w13, resume; b scan
    assert(c7.m.pc == q0 + 4);
    lemma_s_add(c7, mem);
    let c8 = one(is, c7, mem);
    lemma_s_cb13(c8, false, rel19(q0 + 5, hit + 6), mem);
    let c9 = one(is, c8, mem);
    lemma_exec_one(is, c7, mem, 1);
    lemma_exec_one(is, c8, mem, 0);
    assert(exec_c(is, c7, mem, 2) == Some(c9));
    lemma_exec_split(is, c, mem, (2 + l + 4) as nat, 2);
    assert(exec_c(is, c, mem, (2 + l + 6) as nat) == Some(c9));
    assert(c9.m.x[2] == q + 1);
    if k == 1 {
        assert(c9.m.pc == hit + 6);
        lemma_exit(is, c9, mem, hit, 6);
        let kk = choose|kk: nat| #[trigger] exec_c(is, c9, mem, kk) matches Some(d) && 0 <= d.m.pc < is.len() && is[d.m.pc] == Insn::Ret
            && d.m.x[0] == c9.m.x[6] && d.out == c9.out && d.path[0] == c9.m.x[2] as usize;
        assert(find_done(is, c9, mem, Fd::Resume { q: q + 1 }, out0)) by {
            assert(exec_c(is, c9, mem, kk) matches Some(d) && 0 <= d.m.pc < is.len() && is[d.m.pc] == Insn::Ret
                && d.m.x[0] == usize::MAX as int && d.path[0] as int == q + 1 && d.out == out0);
        }
        lemma_done_after(is, c, c9, mem, (2 + l + 6) as nat, Fd::Resume { q: q + 1 }, out0);
        return;
    }
    assert(c9.m.pc == q0 + 6);
    lemma_s_b(c9, rel26(q0 + 6, 2), mem);
    let c10 = one(is, c9, mem);
    lemma_exec_one(is, c9, mem, 0);
    lemma_exec_split(is, c, mem, (2 + l + 6) as nat, 1);
    assert(exec_c(is, c, mem, (2 + l + 7) as nat) == Some(c10));
    assert(scan_state(c10, mem, q + 1, k - 1, out0));
}


/// The resets are at most 32 words.
pub(crate) proof fn lemma_reset_len(resets: u32, k: int)
    requires
        0 <= k <= 32,
    ensures
        reset_insns(resets, k).len() <= 32 - k,
    decreases 32 - k,
{
    if k < 32 {
        lemma_reset_len(resets, k + 1);
    }
}


/// A search's match ends within the subject.
pub(crate) proof fn lemma_run_found_le(p: Program, s: Seq<u8>, st: IrState, fuel: nat)
    requires
        p.wf(),
        0 <= st.b < p.blocks@.len(),
        0 <= st.pos <= s.len(),
        st.found matches Some(e) ==> e <= s.len(),
        ir_run(p, s, st, fuel) is Some,
    ensures
        (ir_run(p, s, st, fuel)->0).0 matches Some(e) ==> e <= s.len(),
    decreases fuel,
{
    let blk = p.blocks@[st.b];
    spec::lemma_run_end(p, blk, s, st.pos);
    spec::lemma_edge_wf(blk, class_at(p, s, run_end(p, blk, s, st.pos)), 0, p.blocks@.len() as int);
    assert(super::block_wf(blk, p.blocks@.len() as int));
    if let Ok(nx) = ir_turn(p, s, st) {
        lemma_run_found_le(p, s, nx, (fuel - 1) as nat);
    }
}

/// A try at `q` (the try code at `t`, from a state like a [`scan_state`]
/// at `q` but at `t`): the start block's search at `q`, then the try's end
/// ([`lemma_tryend`]), with the answer `ir_search` gives there.
pub(crate) proof fn lemma_try(
    is: Seq<Insn>,
    p: Program,
    f: Find,
    tries: u32,
    heads: Seq<int>,
    lay: Seq<(int, int, int)>,
    fl: FindLay,
    mem: Mem,
    c: Cm,
    t: int,
    q: int,
    k: int,
    out0: Seq<usize>,
)
    requires
        native_find_code(is, p, f, tries, heads, lay, fl),
        mem_ok(mem, p),
        mem.subj.len() < usize::MAX,
        usize::MAX as int == m64() - 1,
        at_code(is, t, try_insns(t, heads[p.start as int])),
        c.m.pc == t,
        sane(c, mem),
        c.m.x[2] == q,
        0 <= q <= mem.subj.len(),
        c.m.x[6] == usize::MAX as int,
        c.path == unset_path(mem.slots),
        c.out == out0,
        c.m.x[13] == k,
        1 <= k <= 15,
    ensures
        ({
            let (fnd, o) = ir_search(p, mem.subj, q, out0)->0;
            &&& fnd matches Some(e) ==> find_done(is, c, mem, Fd::Hit { q, e, out: o }, out0)
            &&& fnd is None && q == mem.subj.len() ==> find_done(is, c, mem, Fd::Miss, out0)
            &&& fnd is None && q < mem.subj.len() && k == 1 ==> find_done(is, c, mem, Fd::Resume { q: q + 1 }, out0)
            &&& fnd is None && q < mem.subj.len() && k > 1 ==> reach_scan(is, c, mem, q + 1, k - 1, out0)
        }),
{
    let s = mem.subj;
    let hst = heads[p.start as int];
    let tt = try_insns(t, hst);
    assert(is[t + 0] == tt[0] && t + 0 == t && is[t + 1] == tt[1]);
    lemma_rel26(t + 1, hst);
    // mov x12, x2; b start
    lemma_s_mov12(c, mem);
    let c1 = one(is, c, mem);
    lemma_s_b(c1, rel26(t + 1, hst), mem);
    let c2 = one(is, c1, mem);
    lemma_exec_one(is, c, mem, 1);
    lemma_exec_one(is, c1, mem, 0);
    assert(exec_c(is, c, mem, 2) == Some(c2));
    let st = ir_start(p, q, out0);
    assert(c2.path =~= st.path);
    assert(rel(c2, st, heads));
    assert(sane(c2, mem));
    let fuel = (s.len() - q + 1) as nat;
    spec::lemma_fuel_enough(p, s, st);
    lemma_search_r(is, p, mem, heads, lay, fl.r, st, c2, fuel);
    let (fnd, o) = ir_search(p, s, q, out0)->0;
    let (j, d) = reach_ret_get(is, c2, mem, fl.r, enc(fnd), o);
    lemma_exec_split(is, c, mem, 2, j);
    assert(exec_c(is, c, mem, 2 + j) == Some(d));
    // The path: every slot the try's end does not set back is still unset.
    assert forall|jj: int| 0 <= jj < mem.slots && !bit(f.resets, jj) implies d.path[jj] == usize::MAX by {
        lemma_path_frame(is, c2, mem, j, f.resets, jj);
    }
    lemma_path_len(is, c2, mem, j);
    lemma_run_found_le(p, s, st, fuel);
    if fnd is None {
        lemma_run_none(p, s, st, fuel);
    }
    assert(d.m.x[12] == q && d.m.x[13] == k && d.m.x[1] == s.len());
    lemma_tryend(is, f.resets, mem, d, fl.r, q, k, fnd, o, out0);
    if let Some(e) = fnd {
        lemma_done_after(is, c, d, mem, 2 + j, Fd::Hit { q, e, out: o }, out0);
    } else if q == s.len() {
        lemma_done_after(is, c, d, mem, 2 + j, Fd::Miss, out0);
    } else if k == 1 {
        lemma_done_after(is, c, d, mem, 2 + j, Fd::Resume { q: q + 1 }, out0);
    } else {
        let jj = choose|jj: nat| #[trigger] exec_c(is, d, mem, jj) matches Some(e) && scan_state(e, mem, q + 1, k - 1, out0);
        lemma_exec_split(is, c, mem, 2 + j, jj);
        assert(exec_c(is, c, mem, 2 + j + jj) == exec_c(is, d, mem, jj));
    }
}


/// A run of code keeps the path's length.
pub(crate) proof fn lemma_path_len(is: Seq<Insn>, c: Cm, mem: Mem, k: nat)
    requires
        forall|pc: int| 0 <= pc < is.len() ==> super::check::wf(#[trigger] is[pc]),
        exec_c(is, c, mem, k) is Some,
    ensures
        exec_c(is, c, mem, k)->0.path.len() == c.path.len(),
    decreases k,
{
    if k > 0 && 0 <= c.m.pc < is.len() {
        if let Some(n) = step_c(c, is[c.m.pc], mem) {
            reveal(step_c);
            assert(super::check::wf(is[c.m.pc]));
            assert(n.path.len() == c.path.len());
            lemma_path_len(is, n, mem, (k - 1) as nat);
        }
    }
}

/// `q` is not at a line start: after a unit that is not the newline.
pub(crate) open spec fn off_line(s: Seq<u8>, q: int, nl: u8) -> bool {
    0 < q <= s.len() && s[q - 1] != nl
}

/// `d`, reached by the start-of-line gate's skip from `c` (which skipped
/// from `e`), is at the scan past the next newline, or at the scan's end
/// at the subject's end, every position from `e` to its position off a
/// line start, with the rest of `c` kept.
pub(crate) open spec fn skipped(d: Cm, c: Cm, mem: Mem, e: int, end: int, nl: u8) -> bool {
    let s = mem.subj;
    &&& (d.m.pc == 2 && e < d.m.x[2] <= s.len()) || (d.m.pc == end && d.m.x[2] == s.len())
    &&& forall|q: int| e <= q < d.m.x[2] ==> off_line(s, q, nl)
    &&& sane(d, mem)
    &&& d.out == c.out
    &&& d.path == c.path
    &&& forall|r: int| 0 <= r < 32 && r != 2 && r != 10 ==> #[trigger] d.m.x[r] == c.m.x[r]
}

/// The start-of-line gate's skip, at `q`: from a position `x2` off a line
/// start, every position on to the next newline is off one too, and the
/// code goes on at the scan just past it, or at the end.
pub(crate) proof fn lemma_skip(is: Seq<Insn>, mem: Mem, c: Cm, q: int, nl: u8, end: int, e: int)
    requires
        is.len() <= 0x7C00,
        at_code(is, q, skip_insns(q, nl, end)),
        0 <= end < is.len(),
        c.m.pc == q,
        sane(c, mem),
        e <= c.m.x[2],
        forall|r: int| e <= r <= c.m.x[2] ==> off_line(mem.subj, r, nl),
    ensures
        exists|j: nat| #[trigger] exec_c(is, c, mem, j) matches Some(d) && skipped(d, c, mem, e, end, nl),
    decreases mem.subj.len() - c.m.x[2],
{
    let s = mem.subj;
    let t = skip_insns(q, nl, end);
    assert(is[q + 0] == t[0] && q + 0 == q && is[q + 1] == t[1] && is[q + 2] == t[2] && is[q + 3] == t[3]);
    assert(is[q + 4] == t[4] && is[q + 5] == t[5] && is[q + 6] == t[6]);
    lemma_rel19(q + 1, end);
    lemma_rel19(q + 5, q);
    lemma_rel26(q + 6, 2);
    let cur = c.m.x[2];
    assert(0 <= cur < m64());
    lemma_s_cmp_len(c, mem);
    let c1 = one(is, c, mem);
    lemma_s_bcond(c1, Cond::Hs, rel19(q + 1, end), mem);
    let c2 = one(is, c1, mem);
    lemma_exec_one(is, c, mem, 1);
    lemma_exec_one(is, c1, mem, 0);
    assert(exec_c(is, c, mem, 2) == Some(c2));
    if cur >= s.len() {
        assert(skipped(c2, c, mem, e, end, nl));
        return;
    }
    lemma_s_ldrb_subj(c2, 10, 2, mem);
    let c3 = one(is, c2, mem);
    lemma_s_add(c3, mem);
    let c4 = one(is, c3, mem);
    lemma_s_cmp_imm(c4, 10, nl as u32, mem);
    let c5 = one(is, c4, mem);
    lemma_s_bcond(c5, Cond::Ne, rel19(q + 5, q), mem);
    let c6 = one(is, c5, mem);
    lemma_exec_one(is, c2, mem, 3);
    lemma_exec_one(is, c3, mem, 2);
    lemma_exec_one(is, c4, mem, 1);
    lemma_exec_one(is, c5, mem, 0);
    assert(exec_c(is, c2, mem, 4) == Some(c6));
    lemma_exec_split(is, c, mem, 2, 4);
    assert(exec_c(is, c, mem, 6) == Some(c6));
    assert(w32(c4.m.x[10]) == s[cur] as int);
    assert(c6.m.x[2] == cur + 1);
    if s[cur] != nl {
        assert(c6.m.pc == q);
        assert(sane(c6, mem));
        assert forall|r: int| e <= r <= c6.m.x[2] implies off_line(s, r, nl) by {
            if r == cur + 1 {
            }
        }
        lemma_skip(is, mem, c6, q, nl, end, e);
        let j = choose|j: nat| #[trigger] exec_c(is, c6, mem, j) matches Some(d) && skipped(d, c6, mem, e, end, nl);
        lemma_exec_split(is, c, mem, 6, j);
        assert(exec_c(is, c, mem, 6 + j) == exec_c(is, c6, mem, j));
        let d = exec_c(is, c6, mem, j)->0;
        assert(skipped(d, c, mem, e, end, nl));
    } else {
        assert(c6.m.pc == q + 6);
        lemma_s_b(c6, rel26(q + 6, 2), mem);
        let c7 = one(is, c6, mem);
        lemma_exec_one(is, c6, mem, 0);
        lemma_exec_split(is, c, mem, 6, 1);
        assert(exec_c(is, c, mem, 7) == Some(c7));
        assert(skipped(c7, c, mem, e, end, nl));
    }
}


/// The positions in a run, from where it starts to where it ends, have
/// their unit's class in it.
pub(crate) proof fn lemma_run_end_in(p: Program, b: Block, s: Seq<u8>, pos: int, q: int)
    requires
        0 <= pos <= q < run_end(p, b, s, pos),
    ensures
        b.run@.contains(class_at(p, s, q)),
    decreases s.len() - pos,
{
    if pos < q {
        lemma_run_end_in(p, b, s, pos + 1, q);
    }
}

/// Skipping gated positions changes nothing `ir_find` answers.
pub(crate) proof fn lemma_find_skip(p: Program, f: Find, s: Seq<u8>, a: int, b: int, out0: Seq<usize>, k: nat)
    requires
        0 <= a <= b <= s.len() + 1,
        forall|q: int| a <= q < b ==> gated(p, f, s, q),
    ensures
        ir_find(p, f, s, a, out0, k) == ir_find(p, f, s, b, out0, k),
    decreases b - a,
{
    if a < b {
        lemma_find_skip(p, f, s, a + 1, b, out0, k);
    }
}

/// A state at `pc` like a [`scan_state`] there.
pub(crate) open spec fn like(d: Cm, mem: Mem, pos: int, k: int, out0: Seq<usize>) -> bool {
    &&& sane(d, mem)
    &&& d.m.x[2] == pos
    &&& d.m.x[6] == usize::MAX as int
    &&& d.path == unset_path(mem.slots)
    &&& d.out == out0
    &&& d.m.x[13] == k
    &&& 1 <= k <= 15
}

/// What the scan's end code does (at `fl.end`, the position the end): a
/// try there when the start block has an end record, else no match.
pub(crate) proof fn lemma_at_end(
    is: Seq<Insn>,
    p: Program,
    f: Find,
    tries: u32,
    heads: Seq<int>,
    lay: Seq<(int, int, int)>,
    fl: FindLay,
    mem: Mem,
    d: Cm,
    k: int,
    out0: Seq<usize>,
)
    requires
        native_find_code(is, p, f, tries, heads, lay, fl),
        mem_ok(mem, p),
        mem.subj.len() < usize::MAX,
        usize::MAX as int == m64() - 1,
        d.m.pc == fl.end,
        like(d, mem, mem.subj.len() as int, k, out0),
    ensures
        find_done(is, d, mem, ir_find(p, f, mem.subj, mem.subj.len() as int, out0, k as nat), out0),
{
    let s = mem.subj;
    let len = s.len() as int;
    let hit = fl.r + tryend_insns(f.resets, fl.r).len();
    if f.at_end {
        assert(!gated(p, f, s, len));
        lemma_try(is, p, f, tries, heads, lay, fl, mem, d, fl.end, len, k, out0);
    } else {
        assert(gated(p, f, s, len));
        assert(ir_find(p, f, s, len, out0, k as nat) == ir_find(p, f, s, len + 1, out0, k as nat));
        lemma_rel26(fl.end, hit + 3);
        assert(is[fl.end + 0] == (seq![Insn::B { imm: rel26(fl.end, hit + 3) }])[0] && fl.end + 0 == fl.end);
        lemma_s_b(d, rel26(fl.end, hit + 3), mem);
        let d1 = one(is, d, mem);
        lemma_exec_one(is, d, mem, 0);
        assert(d1.m.pc == hit + 3);
        lemma_exit(is, d1, mem, hit, 3);
        let kk = choose|kk: nat| #[trigger] exec_c(is, d1, mem, kk) matches Some(e) && 0 <= e.m.pc < is.len() && is[e.m.pc] == Insn::Ret
            && e.m.x[0] == d1.m.x[6] && e.out == d1.out && e.path[0] == d1.m.x[6] as usize;
        assert(find_done(is, d1, mem, Fd::Miss, out0)) by {
            assert(exec_c(is, d1, mem, kk) matches Some(e) && 0 <= e.m.pc < is.len() && is[e.m.pc] == Insn::Ret
                && e.m.x[0] == usize::MAX as int && e.path[0] == usize::MAX && e.out == out0);
        }
        lemma_done_after(is, d, d1, mem, 1, Fd::Miss, out0);
    }
}

/// A try at a position `e` the scan leaves (not gated), at `t`: the answer
/// `ir_find` gives there, or the scan one on with a try fewer, which it
/// answers as.
pub(crate) proof fn lemma_try_at(
    is: Seq<Insn>,
    p: Program,
    f: Find,
    tries: u32,
    heads: Seq<int>,
    lay: Seq<(int, int, int)>,
    fl: FindLay,
    mem: Mem,
    d: Cm,
    t: int,
    e: int,
    k: int,
    out0: Seq<usize>,
)
    requires
        native_find_code(is, p, f, tries, heads, lay, fl),
        mem_ok(mem, p),
        mem.subj.len() < usize::MAX,
        usize::MAX as int == m64() - 1,
        at_code(is, t, try_insns(t, heads[p.start as int])),
        d.m.pc == t,
        like(d, mem, e, k, out0),
        0 <= e < mem.subj.len(),
        !gated(p, f, mem.subj, e),
    ensures
        find_done(is, d, mem, ir_find(p, f, mem.subj, e, out0, k as nat), out0) || (reach_scan(is, d, mem, e + 1, k - 1, out0)
            && ir_find(p, f, mem.subj, e, out0, k as nat) == ir_find(p, f, mem.subj, e + 1, out0, (k - 1) as nat)),
{
    spec::lemma_fuel_enough(p, mem.subj, ir_start(p, e, out0));
    lemma_try(is, p, f, tries, heads, lay, fl, mem, d, t, e, k, out0);
    let (fnd, o) = ir_search(p, mem.subj, e, out0)->0;
    match fnd {
        Some(x) => assert(ir_find(p, f, mem.subj, e, out0, k as nat) == (Fd::Hit { q: e, e: x, out: o })),
        None => {
            if k == 1 {
                assert(ir_find(p, f, mem.subj, e, out0, k as nat) == (Fd::Resume { q: e + 1 }));
            } else {
                assert(ir_find(p, f, mem.subj, e, out0, k as nat) == ir_find(p, f, mem.subj, e + 1, out0, (k - 1) as nat));
            }
        },
    }
}

/// JS3 for the unanchored driver's loop: from a [`scan_state`] at `pos`
/// with `k` tries left, the code returns what `ir_find` answers.
pub(crate) proof fn lemma_scan(
    is: Seq<Insn>,
    p: Program,
    f: Find,
    tries: u32,
    heads: Seq<int>,
    lay: Seq<(int, int, int)>,
    fl: FindLay,
    mem: Mem,
    c: Cm,
    pos: int,
    k: int,
    out0: Seq<usize>,
)
    requires
        native_find_code(is, p, f, tries, heads, lay, fl),
        mem_ok(mem, p),
        mem.subj.len() < usize::MAX,
        usize::MAX as int == m64() - 1,
        scan_state(c, mem, pos, k, out0),
    ensures
        find_done(is, c, mem, ir_find(p, f, mem.subj, pos, out0, k as nat), out0),
    decreases mem.subj.len() + 1 - pos,
{
    let s = mem.subj;
    let len = s.len() as int;
    assert(p.classes@.len() == 256);
    super::vsim::lemma_vrun(is, p, f.scan, mem, c, 2, fl.h, fl.end, fl.next, fl.step);
    let e = run_end(p, f.scan, s, pos);
    spec::lemma_run_end(p, f.scan, s, pos);
    assert forall|q: int| pos <= q < e implies gated(p, f, s, q) by {
        lemma_run_end_in(p, f.scan, s, pos, q);
    }
    lemma_find_skip(p, f, s, pos, e, out0, k as nat);
    if e >= len {
        let (j1, d1) = super::sim::reach_at_get(is, c, mem, fl.end, e);
        assert(like(d1, mem, len, k, out0));
        lemma_at_end(is, p, f, tries, heads, lay, fl, mem, d1, k, out0);
        lemma_done_after(is, c, d1, mem, j1, ir_find(p, f, s, len, out0, k as nat), out0);
        return;
    }
    let (j1, d1) = super::sim::reach_at_get(is, c, mem, fl.step, e);
    assert(like(d1, mem, e, k, out0));
    super::sim::lemma_run_end_leaves(p, f.scan, s, pos);
    assert(!f.scan.run@.contains(class_at(p, s, e)));
    let mut t = fl.step;
    let mut d = d1;
    let mut j = j1;
    if f.line {
        lemma_rel19(fl.step + 4, fl.skip);
        super::sim::lemma_sline(is, d1, mem, fl.step, p.newline, fl.skip);
        let ok = e == 0 || s[e - 1] == p.newline;
        if ok {
            let (j2, d2) = super::sim::reach_get(is, d1, mem, fl.step + 5);
            lemma_exec_split(is, c, mem, j1, j2);
            t = fl.tried;
            d = d2;
            j = j1 + j2;
        } else {
            let (j2, d2) = super::sim::reach_get(is, d1, mem, fl.skip);
            lemma_exec_split(is, c, mem, j1, j2);
            assert(off_line(s, e, p.newline));
            lemma_skip(is, mem, d2, fl.skip, p.newline, fl.end, e);
            let j3 = choose|j3: nat| #[trigger] exec_c(is, d2, mem, j3) matches Some(d3) && skipped(d3, d2, mem, e, fl.end, p.newline);
            let d3 = exec_c(is, d2, mem, j3)->0;
            lemma_exec_split(is, c, mem, j1 + j2, j3);
            assert(exec_c(is, c, mem, j1 + j2 + j3) == Some(d3));
            let r = d3.m.x[2];
            assert forall|q: int| e <= q < r implies gated(p, f, s, q) by {
                assert(off_line(s, q, p.newline));
            }
            lemma_find_skip(p, f, s, e, r, out0, k as nat);
            assert(like(d3, mem, r, k, out0));
            if d3.m.pc == 2 {
                lemma_scan(is, p, f, tries, heads, lay, fl, mem, d3, r, k, out0);
            } else {
                lemma_at_end(is, p, f, tries, heads, lay, fl, mem, d3, k, out0);
            }
            lemma_done_after(is, c, d3, mem, j1 + j2 + j3, ir_find(p, f, s, r, out0, k as nat), out0);
            return;
        }
    }
    assert(!gated(p, f, s, e));
    assert(t == fl.tried);
    lemma_try_at(is, p, f, tries, heads, lay, fl, mem, d, t, e, k, out0);
    if find_done(is, d, mem, ir_find(p, f, s, e, out0, k as nat), out0) {
        lemma_done_after(is, c, d, mem, j, ir_find(p, f, s, e, out0, k as nat), out0);
    } else {
        let jj = choose|jj: nat| #[trigger] exec_c(is, d, mem, jj) matches Some(n) && scan_state(n, mem, e + 1, k - 1, out0);
        let n = exec_c(is, d, mem, jj)->0;
        lemma_scan(is, p, f, tries, heads, lay, fl, mem, n, e + 1, k - 1, out0);
        lemma_exec_split(is, c, mem, j, jj);
        assert(exec_c(is, c, mem, j + jj) == Some(n));
        lemma_done_after(is, c, n, mem, j + jj, ir_find(p, f, s, e + 1, out0, (k - 1) as nat), out0);
    }
}


/// What a find program's return says of a search from `at` with output
/// slots `out0`, as the driver reads it: x0 the end and path slot 0 the
/// start of the leftmost match, every earlier position's search failing;
/// or no match (x0 and slot 0 all ones), none from `at` to the end
/// matching; or a resume (x0 all ones, slot 0 the position), none before
/// it matching. The output slots are the match's, or `out0`.
pub(crate) open spec fn find_answer(p: Program, s: Seq<u8>, at: int, out0: Seq<usize>, x0: int, first: usize, out: Seq<usize>) -> bool {
    if x0 != usize::MAX as int {
        &&& at <= first <= s.len()
        &&& ir_search(p, s, first as int, out0) == Some((Some(x0 as usize), out))
        &&& forall|r: int| at <= r < first ==> #[trigger] ir_search(p, s, r, out0) matches Some((None, _))
    } else if first == usize::MAX {
        &&& out == out0
        &&& forall|r: int| at <= r <= s.len() ==> #[trigger] ir_search(p, s, r, out0) matches Some((None, _))
    } else {
        &&& out == out0
        &&& at < first <= s.len()
        &&& forall|r: int| at <= r < first ==> #[trigger] ir_search(p, s, r, out0) matches Some((None, _))
    }
}

/// JS3 for a find program (JF1): its code, run from the entry on a
/// subject, a start `at` and fresh slot arrays, returns the leftmost match
/// by tries ([`find_answer`]), as `ir_find` finds it (`lemma_scan`,
/// `lemma_find_leftmost`), on a 64-bit target.
pub(crate) proof fn lemma_native_find(
    is: Seq<Insn>,
    p: Program,
    f: Find,
    tries: u32,
    heads: Seq<int>,
    lay: Seq<(int, int, int)>,
    fl: FindLay,
    mem: Mem,
    c0: Cm,
)
    requires
        native_find_code(is, p, f, tries, heads, lay, fl),
        mem_ok(mem, p),
        mem.subj.len() < usize::MAX,
        usize::MAX as int == m64() - 1,
        sane(c0, mem),
        c0.m.pc == 0,
        c0.m.x[6] == usize::MAX as int,
        c0.path == unset_path(mem.slots),
    ensures
        exists|k: nat| #[trigger] exec_c(is, c0, mem, k) matches Some(d) && 0 <= d.m.pc < is.len() && is[d.m.pc] == Insn::Ret
            && find_answer(p, mem.subj, c0.m.x[2], c0.out, d.m.x[0], d.path[0], d.out),
{
    let s = mem.subj;
    let at = c0.m.x[2];
    let out0 = c0.out;
    // bti c; movz w13, #tries
    reveal(step_c);
    let c1 = one(is, c0, mem);
    lemma_exec_one(is, c0, mem, 1);
    assert(c1.m.pc == 1 && c1.m.x == c0.m.x && c1.out == c0.out && c1.path == c0.path);
    lemma_s_movz13(c1, tries, mem);
    let c2 = one(is, c1, mem);
    lemma_exec_one(is, c1, mem, 0);
    assert(exec_c(is, c0, mem, 2) == Some(c2));
    assert(scan_state(c2, mem, at, tries as int, out0));
    lemma_scan(is, p, f, tries, heads, lay, fl, mem, c2, at, tries as int, out0);
    let r = ir_find(p, f, s, at, out0, tries as nat);
    lemma_done_after(is, c0, c2, mem, 2, r, out0);
    lemma_find_leftmost(p, f, s, at, out0, tries as nat);
    let k = choose|k: nat| #[trigger] exec_c(is, c0, mem, k) matches Some(d) && 0 <= d.m.pc < is.len() && is[d.m.pc] == Insn::Ret && match r {
        Fd::Hit { q, e, out } => d.m.x[0] == e as int && d.path[0] as int == q && d.out == out,
        Fd::Miss => d.m.x[0] == usize::MAX as int && d.path[0] == usize::MAX && d.out == out0,
        Fd::Resume { q } => d.m.x[0] == usize::MAX as int && d.path[0] as int == q && d.out == out0,
    };
    let d = exec_c(is, c0, mem, k)->0;
    match r {
        Fd::Hit { q, e, out } => {
            assert(e <= s.len()) by {
                lemma_run_found_le(p, s, ir_start(p, q, out0), (s.len() - q + 1) as nat);
            }
        },
        _ => {},
    }
    assert(find_answer(p, s, at, out0, d.m.x[0], d.path[0], d.out));
}

} // verus!
