//! JS3' for the backtracking profile, its first lemmas (BT1b-ii,
//! docs/jit.md section 3.9): runs of the code with memory
//! ([`btsim::exec_b`](super::btsim::exec_b)) as the checker's runs, what
//! they may write, and the unit tests and local items against the VM
//! spec's `local_item_spec`.
//!
//! - [`lemma_exec_run`]: a run with memory is a run of the checker's
//!   model (`check::run`) reading the values it loads, so JS1 and JS2
//!   hold of it.
//! - [`lemma_bt_stores`]: a run of certified code from the entry writes
//!   no block word outside the store range the certificate bounds
//!   (`Shape::slo..shi`: the result and the variables), and keeps the
//!   block's and the frame region's sizes. A bail, then, leaves nothing a
//!   caller reads but those words.
//! - [`lemma_ut`] and [`lemma_item`]: a unit test goes on past the unit
//!   exactly when the unit's class is in its set, and a local item's
//!   tests go on to the template's end exactly where `local_item_spec`
//!   says the item ends, else to the item's fail target; with the bail
//!   class, a unit of it read first goes to the bail exit instead
//!   ([`ut_bail`], [`units_bail`]).

// `Bm` and `BMem` are ghost: they exist only in proofs.
#![allow(missing_debug_implementations)]

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btcheck::{BtEnv, Facts, Shape, cert_bt, entry_bt, lemma_cert_bt_safe, safe_bt};
#[cfg(verus_keep_ghost)]
use super::btenc::{
    B_AT, B_END, B_ENDANCHORED, B_FLOOR, B_HI, B_NOTBOL, B_NOTEMPTY, B_NOTEMPTY_ATSTART, B_NOTEOL,
    B_OFFSET, B_UNSET, B_ZERO, V0,
};
#[cfg(verus_keep_ghost)]
use super::btsim::{
    BMem, Bm, BtLay, b_to, b3_pc, back_insns, bail_pc, bc, bchk, bk, chain_insns, chg_insns,
    count_eq, d0, disp_chain, disp_insns, disp_is_chain, disp_len, disp_tree, exec_b, fill_insns,
    fsb_l, head0_pc, in_b, inst_ok, item_ok, item_units, loaded_b, match_insns, next_insns,
    next_pc, nl_unit, nomatch_pc, nsites, nv, prologue_insns, push_insns, push_len, restore_insns,
    sets_ok, skip_insns, skip_len, snap_insns, start_insns, state_insns, step_b, store_insns,
    takes, trail_insns, unit_ok, units_insns, ut_insns, vstart,
};
#[cfg(verus_keep_ghost)]
use super::check::{Cond, Insn, Mach, m64, run, simm, step, target, w32};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split, lemma_rel19, lemma_rel26, rel19, rel26};
#[cfg(verus_keep_ghost)]
use crate::vm::prog::{Inst, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{AttemptView, Config, match_ok, state_inst, state_step, state_view};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    char_at_spec, literal_spec, local_item_spec, newline_at_spec, next_char_end_spec,
};

verus! {

broadcast use super::btsim::lemma_bchk_len, super::btsim::lemma_bk, super::btsim::lemma_vs_len;

// ---- Runs ----

/// Running `j` steps, then `k`, is running `j + k`.
pub(crate) proof fn lemma_exec_b_split(is: Seq<Insn>, c: Bm, mem: BMem, j: nat, k: nat)
    ensures
        exec_b(is, c, mem, j + k) == match exec_b(is, c, mem, j) {
            None => None,
            Some(d) => exec_b(is, d, mem, k),
        },
    decreases j,
{
    if j > 0 && 0 <= c.m.pc < is.len() {
        if let Some(n) = step_b(c, is[c.m.pc], mem) {
            lemma_exec_b_split(is, n, mem, (j - 1) as nat, k);
            assert((j - 1) as nat + k == (j + k - 1) as nat);
        }
    }
}

/// One step of a run: the instruction at the program counter, when it is
/// in the code.
pub(crate) proof fn lemma_exec_b_one(is: Seq<Insn>, c: Bm, mem: BMem)
    ensures
        exec_b(is, c, mem, 1) == if 0 <= c.m.pc < is.len() {
            step_b(c, is[c.m.pc], mem)
        } else {
            None
        },
{
    reveal_with_fuel(exec_b, 2);
}

/// The last step of a run of `k + 1` steps is from where `k` steps lead.
pub(crate) proof fn lemma_exec_b_last(is: Seq<Insn>, c: Bm, mem: BMem, k: nat)
    ensures
        exec_b(is, c, mem, k + 1) == match exec_b(is, c, mem, k) {
            None => None,
            Some(p) => if 0 <= p.m.pc < is.len() {
                step_b(p, is[p.m.pc], mem)
            } else {
                None
            },
        },
{
    lemma_exec_b_split(is, c, mem, k, 1);
    if let Some(p) = exec_b(is, c, mem, k) {
        lemma_exec_b_one(is, p, mem);
    }
}

/// The values a run's first `n` steps load, step by step (0 where a step
/// loads none, or past the run's end).
pub(crate) open spec fn loads_b(is: Seq<Insn>, c: Bm, mem: BMem, n: nat) -> Seq<int> {
    Seq::new(
        n,
        |i: int|
            match exec_b(is, c, mem, i as nat) {
                Some(d) => if 0 <= d.m.pc < is.len() {
                    loaded_b(d, is[d.m.pc], mem)
                } else {
                    0
                },
                None => 0,
            },
    )
}

/// A run with memory is a run of the checker's model reading the values
/// it loads ([`loads_b`]).
pub(crate) proof fn lemma_exec_run(is: Seq<Insn>, c: Bm, mem: BMem, k: nat, n: nat)
    requires
        k <= n,
        exec_b(is, c, mem, k) is Some,
    ensures
        run(is, c.m, loads_b(is, c, mem, n), k) == Some(exec_b(is, c, mem, k)->0.m),
    decreases k,
{
    if k > 0 {
        let j = (k - 1) as nat;
        lemma_exec_b_last(is, c, mem, j);
        assert(exec_b(is, c, mem, j) is Some);
        lemma_exec_run(is, c, mem, j, n);
        let p = exec_b(is, c, mem, j)->0;
        assert(0 <= p.m.pc < is.len());
        assert(loads_b(is, c, mem, n)[j as int] == loaded_b(p, is[p.m.pc], mem));
        reveal(step_b);
        assert(j + 1 == k);
    }
}

// ---- What a run writes ----

/// The memory a run starts with has the sizes the caller allocated: the
/// block's words, and enough frame words for the region (S-jit-5's
/// premise, `btcheck::premise`, places it).
pub(crate) open spec fn sized_b(c: Bm, mem: BMem, e: BtEnv, sh: Shape) -> bool {
    &&& c.blk.len() == sh.bw
    &&& mem.frames == e.frames
    &&& 8 * c.fr.len() >= e.limit - e.frames
}

/// What a run from `c` keeps of the memory: the sizes, and every block
/// word outside `slo..shi`.
pub(crate) open spec fn stores_ok(d: Bm, c: Bm, sh: Shape) -> bool {
    &&& d.blk.len() == c.blk.len()
    &&& d.fr.len() == c.fr.len()
    &&& forall|j: int| 0 <= j < c.blk.len() && !(sh.slo <= j < sh.shi) ==> #[trigger] d.blk[j] == c.blk[j]
}

/// A step that is in bounds ([`safe_bt`]) keeps what [`stores_ok`] says
/// of the memory.
proof fn lemma_store_step(p: Bm, d: Bm, i: Insn, mem: BMem, e: BtEnv, sh: Shape)
    requires
        step_b(p, i, mem) == Some(d),
        safe_bt(p.m, i, e, sh),
        p.blk.len() == sh.bw,
        mem.frames == e.frames,
        8 * p.fr.len() >= e.limit - e.frames,
        0 < sh.fw,
    ensures
        stores_ok(d, p, sh),
{
    reveal(step_b);
    if let Insn::FrStr { k, .. } = i {
        let b = p.m.x[6];
        let w = (b - e.frames) / 8 + k as int;
        assert(0 <= (b - e.frames) / 8) by (nonlinear_arith)
            requires
                b >= e.frames,
        ;
        assert(8 * w <= b - e.frames + 8 * k) by (nonlinear_arith)
            requires
                w == (b - e.frames) / 8 + k as int,
                b >= e.frames,
        ;
        assert(8 * w < 8 * p.fr.len());
        assert(w < p.fr.len());
    }
}

/// [`lemma_bt_stores`]: a run's `k` steps from the entry keep
/// [`stores_ok`].
pub(crate) proof fn lemma_bt_stores(
    ws: Seq<u32>,
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    e: BtEnv,
    c0: Bm,
    mem: BMem,
    k: nat,
)
    requires
        cert_bt(ws, is, fs, sh),
        entry_bt(c0.m, e),
        sized_b(c0, mem, e, sh),
        exec_b(is, c0, mem, k) is Some,
    ensures
        stores_ok(exec_b(is, c0, mem, k)->0, c0, sh),
    decreases k,
{
    if k == 0 {
        assert(exec_b(is, c0, mem, 0) == Some(c0));
    } else {
        let j = (k - 1) as nat;
        lemma_exec_b_last(is, c0, mem, j);
        lemma_bt_stores(ws, is, fs, sh, e, c0, mem, j);
        let p = exec_b(is, c0, mem, j)->0;
        let d = exec_b(is, c0, mem, k)->0;
        assert(0 <= p.m.pc < is.len());
        lemma_exec_run(is, c0, mem, j, j);
        lemma_cert_bt_safe(ws, is, fs, sh, e, c0.m, loads_b(is, c0, mem, j), j);
        assert(j + 1 == k);
        lemma_store_step(p, d, is[p.m.pc], mem, e, sh);
    }
}

// ---- A view of the subject (BT-send) ----

/// `i`'s subject accesses from `m` are below the current end x1: a unit's
/// load at `x[r]`, the vector skip's 16 units at x2.
pub(crate) open spec fn below_end(m: Mach, i: Insn) -> bool {
    match i {
        Insn::LdrbSubject { m: r, .. } => 0 <= m.x[r as int] < m.x[1],
        Insn::LdrQ => 0 <= m.x[2] && m.x[2] + 16 <= m.x[1],
        _ => true,
    }
}

/// `v` is `w` with its subject cut to a prefix: the memory of a view
/// whose subject ends before the window's.
pub(crate) open spec fn view_mem(w: BMem, v: BMem) -> bool {
    &&& v.subj.len() <= w.subj.len()
    &&& v.subj == w.subj.subrange(0, v.subj.len() as int)
    &&& v.cls == w.cls
    &&& v.vk == w.vk
    &&& v.fold == w.fold
    &&& v.frames == w.frames
}

/// One step reads the subject only below x1, so it runs alike over the
/// window and over a view at least that long.
proof fn lemma_step_b_view(c: Bm, i: Insn, w: BMem, v: BMem)
    requires
        view_mem(w, v),
        below_end(c.m, i),
        c.m.x[1] <= v.subj.len(),
    ensures
        step_b(c, i, w) == step_b(c, i, v),
{
    reveal(step_b);
    let x = c.m.x;
    if let Insn::LdrbSubject { m: r, .. } = i {
        assert(w.subj[x[r as int]] == v.subj[x[r as int]]);
    }
    if i is LdrQ {
        assert(w.subj.subrange(x[2], x[2] + 16) =~= v.subj.subrange(x[2], x[2] + 16));
    }
    assert(loaded_b(c, i, w) == loaded_b(c, i, v));
    assert(super::btsim::vregs_b(c, i, w) == super::btsim::vregs_b(c, i, v));
}

/// A run over the window is the run over a view of it ([`view_mem`]) for
/// as long as every step reads the subject below x1 ([`below_end`]) and
/// x1 is within the view: BT-scs's bridge from the hardware's memory,
/// the whole window, to a scanned group's body, whose subject ends at the
/// group's end.
pub(crate) proof fn lemma_exec_b_view(is: Seq<Insn>, c: Bm, w: BMem, v: BMem, k: nat)
    requires
        view_mem(w, v),
        forall|j: nat| j < k ==> view_ok(is, #[trigger] exec_b(is, c, w, j), v),
    ensures
        exec_b(is, c, w, k) == exec_b(is, c, v, k),
    decreases k,
{
    if k > 0 && 0 <= c.m.pc < is.len() {
        assert(exec_b(is, c, w, 0) == Some(c));
        assert(view_ok(is, exec_b(is, c, w, 0), v));
        lemma_step_b_view(c, is[c.m.pc], w, v);
        if let Some(n) = step_b(c, is[c.m.pc], w) {
            assert forall|j: nat| j < (k - 1) as nat implies view_ok(is, #[trigger] exec_b(is, n, w, j), v) by {
                assert(exec_b(is, c, w, j + 1) == exec_b(is, n, w, j));
                assert(view_ok(is, exec_b(is, c, w, j + 1), v));
            }
            lemma_exec_b_view(is, n, w, v, (k - 1) as nat);
        }
    }
}

/// A state of a run, if any, reads the subject below x1, and x1 is within
/// the view `v`.
pub(crate) open spec fn view_ok(is: Seq<Insn>, o: Option<Bm>, v: BMem) -> bool {
    match o {
        Some(d) => 0 <= d.m.pc < is.len() ==> below_end(d.m, is[d.m.pc]) && d.m.x[1] <= v.subj.len(),
        None => true,
    }
}

/// The instruction `i` reads the subject below `n`, if at all (BT-view):
/// the load at `x[r]`, the vector skip's 16 units at x2. Unlike
/// [`below_end`] it does not read x1, so a step that puts back a longer
/// end in x1 and loads nothing meets it.
pub(crate) open spec fn loads_below(m: Mach, i: Insn, n: int) -> bool {
    match i {
        Insn::LdrbSubject { m: r, .. } => 0 <= m.x[r as int] < n,
        Insn::LdrQ => 0 <= m.x[2] && m.x[2] + 16 <= n,
        _ => true,
    }
}

/// A state of a run, if any, reads the subject within the view memory
/// `v` ([`loads_below`] its length).
pub(crate) open spec fn load_ok(is: Seq<Insn>, o: Option<Bm>, v: BMem) -> bool {
    match o {
        Some(d) => 0 <= d.m.pc < is.len() ==> loads_below(d.m, is[d.m.pc], v.subj.len() as int),
        None => true,
    }
}

/// The first `j` states of the run from `c` over the view memory `mv`
/// read the subject within it (BT-view): what BT-scs shows of a
/// template's step at a narrowed view, up to its landing, to discharge
/// [`btnative::scs_sim`](super::btnative::scs_sim).
pub(crate) open spec fn loads_in(is: Seq<Insn>, c: Bm, mv: BMem, j: nat) -> bool {
    forall|i: nat| i < j ==> load_ok(is, #[trigger] exec_b(is, c, mv, i), mv)
}

/// One step that reads the subject within the view `v` runs alike over
/// the window and over the view, whatever x1 holds.
proof fn lemma_step_b_in(c: Bm, i: Insn, w: BMem, v: BMem)
    requires
        view_mem(w, v),
        loads_below(c.m, i, v.subj.len() as int),
    ensures
        step_b(c, i, w) == step_b(c, i, v),
{
    reveal(step_b);
    let x = c.m.x;
    if let Insn::LdrbSubject { m: r, .. } = i {
        assert(w.subj[x[r as int]] == v.subj[x[r as int]]);
    }
    if i is LdrQ {
        assert(w.subj.subrange(x[2], x[2] + 16) =~= v.subj.subrange(x[2], x[2] + 16));
    }
    assert(loaded_b(c, i, w) == loaded_b(c, i, v));
    assert(super::btsim::vregs_b(c, i, w) == super::btsim::vregs_b(c, i, v));
}

/// A run over a view's memory `mv` whose states read the subject within
/// the view ([`loads_in`]) is the run over the window `wm` (BT-view), for
/// a step proved over a view: a step that puts back a longer end in x1
/// and branches to its landing without a load past the view's end
/// meets it.
pub(crate) proof fn lemma_way_loads(is: Seq<Insn>, c: Bm, wm: BMem, mv: BMem, j: nat, e: Bm)
    requires
        view_mem(wm, mv),
        exec_b(is, c, mv, j) == Some(e),
        loads_in(is, c, mv, j),
    ensures
        exec_b(is, c, wm, j) == Some(e),
    decreases j,
{
    if j > 0 {
        assert(exec_b(is, c, mv, 0) == Some(c));
        assert(load_ok(is, exec_b(is, c, mv, 0), mv));
        if 0 <= c.m.pc < is.len() {
            lemma_step_b_in(c, is[c.m.pc], wm, mv);
            if let Some(n) = step_b(c, is[c.m.pc], mv) {
                assert forall|i: nat| i < (j - 1) as nat implies load_ok(is, #[trigger] exec_b(is, n, mv, i), mv) by {
                    assert(exec_b(is, c, mv, i + 1) == exec_b(is, n, mv, i));
                    assert(load_ok(is, exec_b(is, c, mv, i + 1), mv));
                }
                assert(exec_b(is, c, mv, j) == exec_b(is, n, mv, (j - 1) as nat));
                assert(exec_b(is, c, wm, j) == exec_b(is, n, wm, (j - 1) as nat));
                lemma_way_loads(is, n, wm, mv, (j - 1) as nat, e);
            }
        }
    }
}

/// Every state a run of certified code reaches from the entry reads the
/// subject below x1 ([`below_end`], from JS1's `safe_bt`), and x1 is at
/// most the whole length: what [`lemma_exec_b_view`] asks of a run, but
/// that x1 be within the view, which BT-scs's guards give.
pub(crate) proof fn lemma_bt_below_end(
    ws: Seq<u32>,
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    e: BtEnv,
    c0: Bm,
    mem: BMem,
    j: nat,
)
    requires
        cert_bt(ws, is, fs, sh),
        entry_bt(c0.m, e),
        exec_b(is, c0, mem, j) is Some,
    ensures
        ({
            let p = exec_b(is, c0, mem, j)->0;
            0 <= p.m.pc < is.len() && below_end(p.m, is[p.m.pc]) && p.m.x[1] <= e.len
        }),
{
    lemma_exec_run(is, c0, mem, j, j);
    lemma_cert_bt_safe(ws, is, fs, sh, e, c0.m, loads_b(is, c0, mem, j), j);
    let p = exec_b(is, c0, mem, j)->0;
    assert(0 <= p.m.x[2] < m64());
    if let Insn::LdrbSubject { m: r, .. } = is[p.m.pc] {
        assert(0 <= p.m.x[r as int] < m64());
    }
}

// ---- Unit tests and local items ----

/// The registers are 64-bit.
pub(crate) open spec fn regs_ok(m: Mach) -> bool {
    &&& m.x.len() == 32
    &&& forall|r: int| 0 <= r < 32 ==> 0 <= #[trigger] m.x[r] < m64()
}

/// `d` is `c` but for the position, x9 (the unit and its class) and the
/// flags: what a unit test writes.
pub(crate) open spec fn kept29(d: Bm, c: Bm) -> bool {
    &&& regs_ok(d.m)
    &&& forall|r: int| 0 <= r < 32 && r != 2 && r != 9 ==> #[trigger] d.m.x[r] == c.m.x[r]
    &&& d.blk == c.blk
    &&& d.fr == c.fr
}

/// From `c` the code reaches `to` with the position at `pos`, writing
/// only what a unit test writes.
pub(crate) open spec fn reach29(is: Seq<Insn>, c: Bm, mem: BMem, to: int, pos: int) -> bool {
    exists|k: nat| #[trigger] exec_b(is, c, mem, k) matches Some(d) && d.m.pc == to && d.m.x[2] == pos && kept29(d, c)
}

/// [`reach29`] with the position anywhere.
pub(crate) open spec fn reach29_any(is: Seq<Insn>, c: Bm, mem: BMem, to: int) -> bool {
    exists|k: nat| #[trigger] exec_b(is, c, mem, k) matches Some(d) && d.m.pc == to && kept29(d, c)
}

/// The run's state `k` steps on, when it is [`kept29`] of `c`, reaching
/// `to` at `pos` from there is reaching it from `c`.
proof fn lemma_reach29_after(is: Seq<Insn>, c: Bm, d: Bm, mem: BMem, k: nat, to: int, pos: int)
    requires
        exec_b(is, c, mem, k) == Some(d),
        kept29(d, c),
        reach29(is, d, mem, to, pos),
    ensures
        reach29(is, c, mem, to, pos),
{
    let j = choose|j: nat| #[trigger] exec_b(is, d, mem, j) matches Some(e) && e.m.pc == to && e.m.x[2] == pos && kept29(e, d);
    lemma_exec_b_split(is, c, mem, k, j);
    let e = exec_b(is, d, mem, j)->0;
    assert(exec_b(is, c, mem, k + j) == Some(e));
}

/// [`lemma_reach29_after`] for [`reach29_any`].
proof fn lemma_reach29_any_after(is: Seq<Insn>, c: Bm, d: Bm, mem: BMem, k: nat, to: int)
    requires
        exec_b(is, c, mem, k) == Some(d),
        kept29(d, c),
        reach29_any(is, d, mem, to),
    ensures
        reach29_any(is, c, mem, to),
{
    let j = choose|j: nat| #[trigger] exec_b(is, d, mem, j) matches Some(e) && e.m.pc == to && kept29(e, d);
    lemma_exec_b_split(is, c, mem, k, j);
    let e = exec_b(is, d, mem, j)->0;
    assert(exec_b(is, c, mem, k + j) == Some(e));
}

/// `c` reaches where it is.
proof fn lemma_reach29_here(is: Seq<Insn>, c: Bm, mem: BMem)
    requires
        regs_ok(c.m),
    ensures
        reach29(is, c, mem, c.m.pc, c.m.x[2]),
        reach29_any(is, c, mem, c.m.pc),
{
    assert(exec_b(is, c, mem, 0) == Some(c));
}

/// What a unit test reads: the subject (the attempt's window) at x2 below
/// x1, and the class map, 256 bytes of classes below `n`.
pub(crate) open spec fn ut_mem(c: Bm, mem: BMem, n: int) -> bool {
    &&& regs_ok(c.m)
    &&& c.m.x[1] == mem.subj.len()
    &&& c.m.x[2] <= c.m.x[1]
    &&& mem.cls.len() == 256
    &&& forall|u: int| 0 <= u < 256 ==> (#[trigger] mem.cls[u] as int) < n
}

/// Places in the code: a branch from one to another is in range.
pub(crate) open spec fn place(t: int) -> bool {
    0 <= t < 0x4_0000
}

/// `is` holds `t[j]` at `q + j`.
pub(crate) proof fn lemma_at(is: Seq<Insn>, q: int, t: Seq<Insn>, j: int)
    requires
        at_code(is, q, t),
        0 <= j < t.len(),
    ensures
        is[q + j] == t[j],
        0 <= q + j < is.len(),
{
}

/// A step of an instruction that writes no memory: the machine's step,
/// the memory kept.
pub(crate) proof fn lemma_s(is: Seq<Insn>, c: Bm, mem: BMem, i: Insn)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == i,
        !(i is StrBlk || i is FrStr),
        !super::btsim::vec_b(i),
    ensures
        exec_b(is, c, mem, 1) == match step(c.m, i, loaded_b(c, i, mem)) {
            None => None,
            Some(m) => Some(Bm { m, ..c }),
        },
{
    reveal(step_b);
    lemma_exec_b_one(is, c, mem);
}

/// `cmp x2, x1`.
pub(crate) proof fn lemma_s_cmp21(is: Seq<Insn>, c: Bm, mem: BMem)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == Insn::CmpX2X1,
    ensures
        exec_b(is, c, mem, 1) == Some(Bm { m: Mach { fa: c.m.x[2], fb: c.m.x[1], pc: c.m.pc + 1, ..c.m }, ..c }),
{
    lemma_s(is, c, mem, Insn::CmpX2X1);
}

/// `cmp w9, #imm` with x9 below 0x400 (a unit or a site).
pub(crate) proof fn lemma_s_cmp9(is: Seq<Insn>, c: Bm, mem: BMem, imm: u32)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == (Insn::CmpImm { n: 9, imm }),
        regs_ok(c.m),
        c.m.x[9] < 0x400,
    ensures
        exec_b(is, c, mem, 1) == Some(Bm { m: Mach { fa: c.m.x[9], fb: imm as int, pc: c.m.pc + 1, ..c.m }, ..c }),
{
    lemma_s(is, c, mem, Insn::CmpImm { n: 9, imm });
    vstd::arithmetic::div_mod::lemma_small_mod(c.m.x[9] as nat, 0x1_0000_0000nat);
}

/// `b.cond to`, in range.
pub(crate) proof fn lemma_s_bc(is: Seq<Insn>, c: Bm, mem: BMem, cond: Cond, to: int)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == (Insn::BCond { cond, imm: rel19(c.m.pc, to) }),
        place(c.m.pc),
        place(to),
    ensures
        exec_b(is, c, mem, 1) == Some(
            Bm {
                m: Mach {
                    pc: if super::check::taken(c.m, Insn::BCond { cond, imm: rel19(c.m.pc, to) }) {
                        to
                    } else {
                        c.m.pc + 1
                    },
                    ..c.m
                },
                ..c
            },
        ),
{
    lemma_rel19(c.m.pc, to);
    lemma_s(is, c, mem, Insn::BCond { cond, imm: rel19(c.m.pc, to) });
}

/// `b to`, in range.
pub(crate) proof fn lemma_s_b(is: Seq<Insn>, c: Bm, mem: BMem, to: int)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == (Insn::B { imm: rel26(c.m.pc, to) }),
        place(c.m.pc),
        place(to),
    ensures
        exec_b(is, c, mem, 1) == Some(Bm { m: Mach { pc: to, ..c.m }, ..c }),
{
    lemma_rel26(c.m.pc, to);
    lemma_s(is, c, mem, Insn::B { imm: rel26(c.m.pc, to) });
}

/// `ldrb w9, [x0, x2]` below the length: the unit.
pub(crate) proof fn lemma_s_unit(is: Seq<Insn>, c: Bm, mem: BMem)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == (Insn::LdrbSubject { t: 9, m: 2 }),
        regs_ok(c.m),
        c.m.x[2] < mem.subj.len(),
    ensures
        exec_b(is, c, mem, 1) == Some(
            Bm { m: Mach { x: c.m.x.update(9, mem.subj[c.m.x[2]] as int), pc: c.m.pc + 1, ..c.m }, ..c },
        ),
{
    lemma_s(is, c, mem, Insn::LdrbSubject { t: 9, m: 2 });
    vstd::arithmetic::div_mod::lemma_small_mod(mem.subj[c.m.x[2]] as nat, 256nat);
}

/// `ldrb w9, [x5, x9]` with x9 a byte: its class.
pub(crate) proof fn lemma_s_class(is: Seq<Insn>, c: Bm, mem: BMem)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == (Insn::LdrbTable { t: 9, b: 5 }),
        regs_ok(c.m),
        0 <= c.m.x[9] < mem.cls.len(),
    ensures
        exec_b(is, c, mem, 1) == Some(
            Bm { m: Mach { x: c.m.x.update(9, mem.cls[c.m.x[9]] as int), pc: c.m.pc + 1, ..c.m }, ..c },
        ),
{
    lemma_s(is, c, mem, Insn::LdrbTable { t: 9, b: 5 });
    vstd::arithmetic::div_mod::lemma_small_mod(mem.cls[c.m.x[9]] as nat, 256nat);
}

/// `add x2, x2, #1` below the length.
pub(crate) proof fn lemma_s_add2(is: Seq<Insn>, c: Bm, mem: BMem)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == Insn::AddX2,
        regs_ok(c.m),
        c.m.x[2] < c.m.x[1],
    ensures
        exec_b(is, c, mem, 1) == Some(Bm { m: Mach { x: c.m.x.update(2, c.m.x[2] + 1), pc: c.m.pc + 1, ..c.m }, ..c }),
{
    lemma_s(is, c, mem, Insn::AddX2);
    vstd::arithmetic::div_mod::lemma_small_mod((c.m.x[2] + 1) as nat, m64() as nat);
}

/// One step, [`kept29`] of `c`, then a reach from there, is a reach from
/// `c`.
proof fn lemma_r1(is: Seq<Insn>, c: Bm, d: Bm, mem: BMem, to: int, pos: int)
    requires
        exec_b(is, c, mem, 1) == Some(d),
        kept29(d, c),
        reach29(is, d, mem, to, pos),
    ensures
        reach29(is, c, mem, to, pos),
{
    lemma_reach29_after(is, c, d, mem, 1, to, pos);
}

/// The compares of a unit test's chain ([`chain_insns`]): with the class
/// `w` in x9, to `to` when a compare of `c..n` is `w`'s (`ins[w] ==
/// take`), else past the chain.
pub(crate) proof fn lemma_chain(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    pc: int,
    ins: Seq<bool>,
    take: bool,
    cc: int,
    n: int,
    to: int,
)
    requires
        at_code(is, pc, chain_insns(pc, ins, take, cc, n, to)),
        c.m.pc == pc,
        regs_ok(c.m),
        0 <= cc <= n <= 256,
        ins.len() == n,
        c.m.x[9] < n,
        place(pc),
        place(pc + chain_insns(pc, ins, take, cc, n, to).len()),
        place(to),
    ensures
        cc <= c.m.x[9] && ins[c.m.x[9]] == take ==> reach29(is, c, mem, to, c.m.x[2]),
        !(cc <= c.m.x[9] && ins[c.m.x[9]] == take) ==> reach29(
            is,
            c,
            mem,
            pc + chain_insns(pc, ins, take, cc, n, to).len(),
            c.m.x[2],
        ),
        // BT-scs: with x1 kept up to the landing (main's (A)).
        cc <= c.m.x[9] && ins[c.m.x[9]] == take ==> super::btscs::reach29x(is, c, mem, to, c.m.x[2]),
        !(cc <= c.m.x[9] && ins[c.m.x[9]] == take) ==> super::btscs::reach29x(
            is,
            c,
            mem,
            pc + chain_insns(pc, ins, take, cc, n, to).len(),
            c.m.x[2],
        ),
    decreases n - cc,
{
    let w = c.m.x[9];
    if cc >= n {
        lemma_reach29_here(is, c, mem);
        super::btscs::lemma_r29x_here(is, c, mem);
    } else if ins[cc] == take {
        let tail = chain_insns(pc + 2, ins, take, cc + 1, n, to);
        let a = seq![Insn::CmpImm { n: 9, imm: cc as u32 }, Insn::BCond { cond: Cond::Eq, imm: rel19(pc + 1, to) }];
        assert(chain_insns(pc, ins, take, cc, n, to) == a + tail);
        lemma_at_code_split(is, pc, a, tail);
        lemma_at(is, pc, a, 0);
        lemma_at(is, pc, a, 1);
        lemma_s_cmp9(is, c, mem, cc as u32);
        let c1 = exec_b(is, c, mem, 1)->0;
        lemma_s_bc(is, c1, mem, Cond::Eq, to);
        let c2 = exec_b(is, c1, mem, 1)->0;
        assert(kept29(c1, c));
        assert(kept29(c2, c1));
        if w == cc {
            assert(c2.m.pc == to);
            lemma_reach29_here(is, c2, mem);
            super::btscs::lemma_r29x_here(is, c2, mem);
        } else {
            assert(c2.m.pc == pc + 2);
            lemma_chain(is, c2, mem, pc + 2, ins, take, cc + 1, n, to);
        }
        if cc <= w && ins[w] == take {
            lemma_r1(is, c1, c2, mem, to, c.m.x[2]);
            lemma_r1(is, c, c1, mem, to, c.m.x[2]);
            super::btscs::lemma_r1x(is, c1, c2, mem, to, c.m.x[2]);
            super::btscs::lemma_r1x(is, c, c1, mem, to, c.m.x[2]);
        } else {
            lemma_r1(is, c1, c2, mem, pc + 2 + tail.len(), c.m.x[2]);
            lemma_r1(is, c, c1, mem, pc + 2 + tail.len(), c.m.x[2]);
            super::btscs::lemma_r1x(is, c1, c2, mem, pc + 2 + tail.len(), c.m.x[2]);
            super::btscs::lemma_r1x(is, c, c1, mem, pc + 2 + tail.len(), c.m.x[2]);
        }
    } else {
        assert(chain_insns(pc, ins, take, cc, n, to) == chain_insns(pc, ins, take, cc + 1, n, to));
        lemma_chain(is, c, mem, pc, ins, take, cc + 1, n, to);
    }
}

/// [`chain_insns`]'s words: two per class compared.
pub(crate) proof fn lemma_chain_len(pc: int, ins: Seq<bool>, take: bool, cc: int, n: int, to: int)
    requires
        0 <= cc <= n,
    ensures
        chain_insns(pc, ins, take, cc, n, to).len() == 2 * count_eq(ins, take, cc, n),
    decreases n - cc,
{
    if cc < n {
        if ins[cc] == take {
            lemma_chain_len(pc + 2, ins, take, cc + 1, n, to);
        } else {
            lemma_chain_len(pc, ins, take, cc + 1, n, to);
        }
    }
}

/// The classes counted either way make all of them.
pub(crate) proof fn lemma_count_split(ins: Seq<bool>, cc: int, n: int)
    requires
        0 <= cc <= n,
    ensures
        count_eq(ins, true, cc, n) + count_eq(ins, false, cc, n) == n - cc,
        0 <= count_eq(ins, true, cc, n) <= n - cc,
    decreases n - cc,
{
    if cc < n {
        lemma_count_split(ins, cc + 1, n);
    }
}

/// Every class of `cc..n` counted is every class in.
pub(crate) proof fn lemma_count_all(ins: Seq<bool>, cc: int, n: int, w: int)
    requires
        0 <= cc <= w < n,
        count_eq(ins, true, cc, n) >= n - cc,
    ensures
        ins[w],
    decreases n - cc,
{
    lemma_count_split(ins, cc + 1, n);
    if cc < w {
        if !ins[cc] {
            assert(count_eq(ins, true, cc, n) == count_eq(ins, true, cc + 1, n));
        }
        lemma_count_all(ins, cc + 1, n, w);
    } else if !ins[cc] {
        assert(count_eq(ins, true, cc, n) == count_eq(ins, true, cc + 1, n));
    }
}

/// Whether the unit test of the class set `ins` passes at `c`'s position:
/// a unit is left and its class is in the set.
pub(crate) open spec fn ut_pass(c: Bm, mem: BMem, ins: Seq<bool>) -> bool {
    c.m.x[2] < c.m.x[1] && ins[mem.cls[mem.subj[c.m.x[2]] as int] as int]
}

/// The unit at `c`'s position is of the bail class (`n - 1`, with `bb`).
pub(crate) open spec fn ut_bail(c: Bm, mem: BMem, n: int, bb: bool) -> bool {
    bb && c.m.x[2] < c.m.x[1] && mem.cls[mem.subj[c.m.x[2]] as int] as int == n - 1
}

/// The unit test at `q` ([`ut_insns`]) of a set without the bail class: to
/// the bail exit at a unit of it ([`ut_bail`]); else past the unit to the
/// template's end when it passes ([`ut_pass`]), else to `fail` with the
/// position where it was.
pub(crate) proof fn lemma_ut(is: Seq<Insn>, c: Bm, mem: BMem, q: int, ins: Seq<bool>, n: int, bb: bool, fail: int)
    requires
        at_code(is, q, ut_insns(q, ins, n, bb, fail)),
        c.m.pc == q,
        ut_mem(c, mem, n),
        1 <= n <= 256,
        ins.len() == n,
        bb ==> !ins[n - 1],
        place(q),
        place(q + ut_insns(q, ins, n, bb, fail).len()),
        place(fail),
    ensures
        ut_bail(c, mem, n, bb) ==> reach29_any(is, c, mem, b3_pc()),
        !ut_bail(c, mem, n, bb) && ut_pass(c, mem, ins) ==> reach29(is, c, mem, q + ut_insns(q, ins, n, bb, fail).len(), c.m.x[2] + 1),
        !ut_bail(c, mem, n, bb) && !ut_pass(c, mem, ins) ==> reach29(is, c, mem, fail, c.m.x[2]),
        // BT-scs: with x1 kept up to the landing (main's (A)).
        ut_bail(c, mem, n, bb) ==> super::btscs::reach29x_any(is, c, mem, b3_pc()),
        !ut_bail(c, mem, n, bb) && ut_pass(c, mem, ins) ==> super::btscs::reach29x(
            is,
            c,
            mem,
            q + ut_insns(q, ins, n, bb, fail).len(),
            c.m.x[2] + 1,
        ),
        !ut_bail(c, mem, n, bb) && !ut_pass(c, mem, ins) ==> super::btscs::reach29x(is, c, mem, fail, c.m.x[2]),
{
    reveal(ut_insns);
    let x2 = c.m.x[2];
    let t = ut_insns(q, ins, n, bb, fail);
    let k = count_eq(ins, true, 0, n);
    lemma_count_split(ins, 0, n);
    // `cmp x2, x1; b.hs fail`.
    lemma_at(is, q, t, 0);
    lemma_at(is, q, t, 1);
    assert(t[0] == Insn::CmpX2X1);
    assert(t[1] == Insn::BCond { cond: Cond::Hs, imm: rel19(q + 1, fail) });
    lemma_s_cmp21(is, c, mem);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_bc(is, c1, mem, Cond::Hs, fail);
    let c2 = exec_b(is, c1, mem, 1)->0;
    assert(kept29(c1, c) && kept29(c2, c1) && kept29(c2, c));
    if x2 >= c.m.x[1] {
        assert(c2.m.pc == fail);
        lemma_reach29_here(is, c2, mem);
        lemma_r1(is, c1, c2, mem, fail, x2);
        lemma_r1(is, c, c1, mem, fail, x2);
        super::btscs::lemma_r29x_here(is, c2, mem);
        super::btscs::lemma_r1x(is, c1, c2, mem, fail, x2);
        super::btscs::lemma_r1x(is, c, c1, mem, fail, x2);
        return;
    }
    assert(c2.m.pc == q + 2);
    if k >= n {
        if bb {
            lemma_count_all(ins, 0, n, n - 1);
        }
        lemma_ut_all(is, c2, mem, q, ins, n, bb, fail);
    } else {
        lemma_ut_chain(is, c2, mem, q, ins, n, bb, fail);
    }
    assert(ut_bail(c2, mem, n, bb) == ut_bail(c, mem, n, bb));
    if ut_bail(c, mem, n, bb) {
        lemma_then(is, c, c1, c2, mem, 1, 1);
        lemma_reach29_any_after(is, c, c2, mem, 2, b3_pc());
        super::btscs::lemma_x1_more(is, c, mem, 1, c1);
        super::btscs::lemma_r29x_any_after(is, c, c2, mem, 2, b3_pc());
        return;
    }
    let to = if ut_pass(c, mem, ins) {
        q + t.len()
    } else {
        fail
    };
    let pos = if ut_pass(c, mem, ins) {
        x2 + 1
    } else {
        x2
    };
    assert(ut_pass(c2, mem, ins) == ut_pass(c, mem, ins));
    lemma_r1(is, c1, c2, mem, to, pos);
    lemma_r1(is, c, c1, mem, to, pos);
    super::btscs::lemma_r1x(is, c1, c2, mem, to, pos);
    super::btscs::lemma_r1x(is, c, c1, mem, to, pos);
}

/// [`lemma_ut`] past its bound check, for a set of every class: `add x2`.
proof fn lemma_ut_all(is: Seq<Insn>, c: Bm, mem: BMem, q: int, ins: Seq<bool>, n: int, bb: bool, fail: int)
    requires
        at_code(is, q, ut_insns(q, ins, n, bb, fail)),
        c.m.pc == q + 2,
        ut_mem(c, mem, n),
        c.m.x[2] < c.m.x[1],
        1 <= n <= 256,
        ins.len() == n,
        count_eq(ins, true, 0, n) >= n,
    ensures
        ut_pass(c, mem, ins),
        reach29(is, c, mem, q + ut_insns(q, ins, n, bb, fail).len(), c.m.x[2] + 1),
        // BT-scs: with x1 kept up to the landing (main's (A)).
        super::btscs::reach29x(is, c, mem, q + ut_insns(q, ins, n, bb, fail).len(), c.m.x[2] + 1),
{
    reveal(ut_insns);
    let t = ut_insns(q, ins, n, bb, fail);
    lemma_at(is, q, t, 2);
    assert(t[2] == Insn::AddX2 && t.len() == 3);
    lemma_s_add2(is, c, mem);
    let c1 = exec_b(is, c, mem, 1)->0;
    assert(kept29(c1, c));
    let u = mem.subj[c.m.x[2]] as int;
    lemma_count_all(ins, 0, n, mem.cls[u] as int);
    lemma_reach29_here(is, c1, mem);
    lemma_r1(is, c, c1, mem, q + 3, c.m.x[2] + 1);
    super::btscs::lemma_r29x_here(is, c1, mem);
    super::btscs::lemma_r1x(is, c, c1, mem, q + 3, c.m.x[2] + 1);
}

/// [`lemma_ut`] past its bound check, for a set of some classes: the
/// unit, its class, the chain of compares, then on or to `fail`.
proof fn lemma_ut_chain(is: Seq<Insn>, c: Bm, mem: BMem, q: int, ins: Seq<bool>, n: int, bb: bool, fail: int)
    requires
        at_code(is, q, ut_insns(q, ins, n, bb, fail)),
        c.m.pc == q + 2,
        ut_mem(c, mem, n),
        c.m.x[2] < c.m.x[1],
        1 <= n <= 256,
        ins.len() == n,
        count_eq(ins, true, 0, n) < n,
        bb ==> !ins[n - 1],
        place(q),
        place(q + ut_insns(q, ins, n, bb, fail).len()),
        place(fail),
    ensures
        ut_bail(c, mem, n, bb) ==> reach29_any(is, c, mem, b3_pc()),
        !ut_bail(c, mem, n, bb) && ut_pass(c, mem, ins) ==> reach29(is, c, mem, q + ut_insns(q, ins, n, bb, fail).len(), c.m.x[2] + 1),
        !ut_bail(c, mem, n, bb) && !ut_pass(c, mem, ins) ==> reach29(is, c, mem, fail, c.m.x[2]),
        // BT-scs: with x1 kept up to the landing (main's (A)).
        ut_bail(c, mem, n, bb) ==> super::btscs::reach29x_any(is, c, mem, b3_pc()),
        !ut_bail(c, mem, n, bb) && ut_pass(c, mem, ins) ==> super::btscs::reach29x(
            is,
            c,
            mem,
            q + ut_insns(q, ins, n, bb, fail).len(),
            c.m.x[2] + 1,
        ),
        !ut_bail(c, mem, n, bb) && !ut_pass(c, mem, ins) ==> super::btscs::reach29x(is, c, mem, fail, c.m.x[2]),
{
    reveal(ut_insns);
    let x2 = c.m.x[2];
    let t = ut_insns(q, ins, n, bb, fail);
    let k = count_eq(ins, true, 0, n);
    lemma_count_split(ins, 0, n);
    let take = takes(ins, n);
    let m = if take {
        k
    } else {
        n - k
    };
    let h = q + 4 + bk(bb);
    let ok = h + 2 * m + if take {
        1int
    } else {
        0int
    };
    let to = if take {
        ok
    } else {
        fail
    };
    let head = seq![
        Insn::CmpX2X1,
        Insn::BCond { cond: Cond::Hs, imm: rel19(q + 1, fail) },
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::LdrbTable { t: 9, b: 5 },
    ];
    let bc_ = bchk(q + 4, n, bb);
    let ch = chain_insns(h, ins, take, 0, n, to);
    let tl = (if take {
        seq![Insn::B { imm: rel26(ok - 1, fail) }]
    } else {
        seq![]
    }) + seq![Insn::AddX2];
    assert(t == head + bc_ + ch + tl);
    lemma_chain_len(h, ins, take, 0, n, to);
    assert(ch.len() == 2 * m);
    lemma_at_code_split(is, q, head + bc_ + ch, tl);
    lemma_at_code_split(is, q, head + bc_, ch);
    lemma_at_code_split(is, q, head, bc_);
    lemma_at(is, q, head, 2);
    lemma_at(is, q, head, 3);
    lemma_s_unit(is, c, mem);
    let c1 = exec_b(is, c, mem, 1)->0;
    let u = mem.subj[x2] as int;
    lemma_s_class(is, c1, mem);
    let c2 = exec_b(is, c1, mem, 1)->0;
    let w = mem.cls[u] as int;
    assert(c2.m.x[9] == w && c2.m.pc == q + 4 && 0 <= w < n);
    assert(kept29(c1, c) && kept29(c2, c1));
    // The bail class's compare: to the bail exit at a unit of it.
    let (jb, c3) = lemma_bchk(is, c2, mem, n, bb);
    if bb && w == n - 1 {
        lemma_reach29_here(is, c3, mem);
        lemma_reach29_any_after(is, c2, c3, mem, jb, b3_pc());
        lemma_then(is, c, c1, c2, mem, 1, 1);
        lemma_reach29_any_after(is, c, c2, mem, 2, b3_pc());
        super::btscs::lemma_r29x_here(is, c3, mem);
        super::btscs::lemma_r29x_any_after(is, c2, c3, mem, jb, b3_pc());
        super::btscs::lemma_x1_more(is, c, mem, 1, c1);
        super::btscs::lemma_r29x_any_after(is, c, c2, mem, 2, b3_pc());
        return;
    }
    lemma_chain(is, c3, mem, h, ins, take, 0, n, to);
    let end = h + 2 * m;
    let pass = ut_pass(c, mem, ins);
    assert(pass == ins[w]);
    let fin = if pass {
        q + t.len()
    } else {
        fail
    };
    let pos = if pass {
        x2 + 1
    } else {
        x2
    };
    if take {
        lemma_at(is, end, tl, 0);
        lemma_at(is, end, tl, 1);
        if pass {
            reach_add2(is, c3, mem, ok, q + t.len());
            super::btscs::lemma_reach_add2x(is, c3, mem, ok, q + t.len());
        } else {
            lemma_rel26(end, fail);
            reach_b(is, c3, mem, end, fail);
            super::btscs::lemma_reach_bx(is, c3, mem, end, fail);
        }
    } else {
        lemma_at(is, end, tl, 0);
        if pass {
            reach_add2(is, c3, mem, end, q + t.len());
            super::btscs::lemma_reach_add2x(is, c3, mem, end, q + t.len());
        }
    }
    lemma_reach29_after(is, c2, c3, mem, jb, fin, pos);
    lemma_r1(is, c1, c2, mem, fin, pos);
    lemma_r1(is, c, c1, mem, fin, pos);
    super::btscs::lemma_r29x_after(is, c2, c3, mem, jb, fin, pos);
    super::btscs::lemma_r1x(is, c1, c2, mem, fin, pos);
    super::btscs::lemma_r1x(is, c, c1, mem, fin, pos);
}

/// The class in w9 is the bail class (`n - 1`, with `bb`).
pub(crate) open spec fn bails9(c: Bm, n: int, bb: bool) -> bool {
    bb && c.m.x[9] == n - 1
}

/// The bail class's compare at `c`'s place ([`bchk`]) with a unit's class
/// in w9: to the bail exit when it is the bail class ([`bails9`]), else on
/// past it; the registers as they were.
pub(crate) proof fn lemma_bchk(is: Seq<Insn>, c: Bm, mem: BMem, n: int, bb: bool) -> (r: (nat, Bm))
    requires
        at_code(is, c.m.pc, bchk(c.m.pc, n, bb)),
        regs_ok(c.m),
        0 <= c.m.x[9] < 256,
        1 <= n <= 256,
        place(c.m.pc),
        place(c.m.pc + bk(bb)),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.m.pc == if bails9(c, n, bb) {
            b3_pc()
        } else {
            c.m.pc + bk(bb)
        },
        r.1.m.x == c.m.x,
        kept29(r.1, c),
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, c, mem, r.0),
{
    reveal(bchk);
    reveal(bk);
    if !bb {
        assert(exec_b(is, c, mem, 0) == Some(c));
        return (0, c);
    }
    let pc = c.m.pc;
    let t = bchk(pc, n, bb);
    lemma_at(is, pc, t, 0);
    lemma_at(is, pc, t, 1);
    lemma_s_cmp9(is, c, mem, (n - 1) as u32);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_bc(is, c1, mem, Cond::Eq, b3_pc());
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    super::btscs::lemma_x1_more(is, c, mem, 1, c1);
    (2, c2)
}

/// The peek at `q` (`btsim::peek_insns`): to `q + 5` at the window's end or
/// at a unit below 0x80 there, else to the bail exit; the registers but x9
/// kept.
pub(crate) proof fn lemma_peek_run(is: Seq<Insn>, c: Bm, mem: BMem, q: int, n: int, bb: bool) -> (r: (nat, Bm))
    requires
        at_code(is, q, super::btsim::peek_insns(q, n, bb)),
        c.m.pc == q,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        c.m.x[2] <= c.m.x[1],
        place(q),
        place(q + 5),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        r.1.m.pc == if c.m.x[2] < mem.subj.len() && mem.subj[c.m.x[2]] >= 0x80 {
            b3_pc()
        } else {
            q + 5
        },
        regs_ok(r.1.m),
        forall|i: int| 0 <= i < 32 && i != 9 ==> #[trigger] r.1.m.x[i] == c.m.x[i],
        r.1.blk == c.blk,
        r.1.fr == c.fr,
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, c, mem, r.0),
{
    let t = super::btsim::peek_insns(q, n, bb);
    lemma_at(is, q, t, 0);
    lemma_at(is, q, t, 1);
    lemma_at(is, q, t, 2);
    lemma_at(is, q, t, 3);
    lemma_at(is, q, t, 4);
    lemma_s_cmp21(is, c, mem);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_bc(is, c1, mem, Cond::Hs, q + 5);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    super::btscs::lemma_x1_more(is, c, mem, 1, c1);
    if c.m.x[2] >= c.m.x[1] {
        return (2, c2);
    }
    lemma_s_unit(is, c2, mem);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    lemma_s_cmp9(is, c3, mem, 0x80);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    lemma_s_bc(is, c4, mem, Cond::Hs, b3_pc());
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c4, c5, mem, 4, 1);
    super::btscs::lemma_x1_more(is, c, mem, 2, c2);
    super::btscs::lemma_x1_more(is, c, mem, 3, c3);
    super::btscs::lemma_x1_more(is, c, mem, 4, c4);
    (5, c5)
}

/// Reaching `at` (an `add x2, x2, #1`) at the position below the length,
/// the code reaches `at + 1` one unit on.
proof fn reach_add2(is: Seq<Insn>, c: Bm, mem: BMem, at: int, to: int)
    requires
        reach29(is, c, mem, at, c.m.x[2]),
        0 <= at < is.len(),
        is[at] == Insn::AddX2,
        to == at + 1,
        c.m.x[2] < c.m.x[1],
        regs_ok(c.m),
    ensures
        reach29(is, c, mem, to, c.m.x[2] + 1),
{
    reveal(step_b);
    let x2 = c.m.x[2];
    let j = choose|j: nat| #[trigger] exec_b(is, c, mem, j) matches Some(d) && d.m.pc == at && d.m.x[2] == x2 && kept29(d, c);
    let d = exec_b(is, c, mem, j)->0;
    lemma_exec_b_one(is, d, mem);
    lemma_exec_b_split(is, c, mem, j, 1);
    let e = exec_b(is, d, mem, 1)->0;
    assert(d.m.x[1] == c.m.x[1]);
    assert(e.m.x == d.m.x.update(2, x2 + 1)) by {
        vstd::arithmetic::div_mod::lemma_small_mod((x2 + 1) as nat, m64() as nat);
    }
    assert(kept29(e, c));
    assert(exec_b(is, c, mem, j + 1) == Some(e));
}

/// Reaching `at` (a `b to`), the code reaches `to`.
pub(crate) proof fn reach_b(is: Seq<Insn>, c: Bm, mem: BMem, at: int, to: int)
    requires
        reach29(is, c, mem, at, c.m.x[2]),
        0 <= at < is.len(),
        is[at] == (Insn::B { imm: rel26(at, to) }),
        simm(rel26(at, to), 26) == to - at,
    ensures
        reach29(is, c, mem, to, c.m.x[2]),
{
    reveal(step_b);
    let x2 = c.m.x[2];
    let j = choose|j: nat| #[trigger] exec_b(is, c, mem, j) matches Some(d) && d.m.pc == at && d.m.x[2] == x2 && kept29(d, c);
    let d = exec_b(is, c, mem, j)->0;
    lemma_exec_b_one(is, d, mem);
    lemma_exec_b_split(is, c, mem, j, 1);
    let e = exec_b(is, d, mem, 1)->0;
    assert(e.m.x == d.m.x && e.m.pc == to);
    assert(kept29(e, c));
    assert(exec_b(is, c, mem, j + 1) == Some(e));
}

/// The units `j..` of the local item `inst` all pass from `pos` of `s`:
/// each is in the window, and the item's `jj`th unit test takes it
/// ([`unit_ok`]).
pub(crate) open spec fn units_hold(p: Program<u8>, inst: Inst, s: Seq<u8>, pos: int, j: int) -> bool {
    forall|jj: int|
        j <= jj < item_units(p, inst) ==> 0 <= #[trigger] (pos + jj) < s.len() && unit_ok(p, inst, jj, s[pos + jj] as int)
}

/// Testing the units `j..` of the local item `inst` from `pos` of `s` in
/// turn, a unit of the bail class (`btsim::in_b`) comes before the window's
/// end and before any unit its test does not take: the tests reach the
/// bail exit.
pub(crate) open spec fn units_bail(p: Program<u8>, l: BtLay, inst: Inst, s: Seq<u8>, pos: int, j: int) -> bool
    decreases item_units(p, inst) - j,
{
    if 0 <= j < item_units(p, inst) && 0 <= pos + j < s.len() {
        if in_b(l, s[pos + j] as int) {
            true
        } else {
            unit_ok(p, inst, j, s[pos + j] as int) && units_bail(p, l, inst, s, pos, j + 1)
        }
    } else {
        false
    }
}

/// The unit tests `j..` of a local item that bail at the bail class
/// (`bb`, `btnarrow::ibail`; BT-narrow, #1936) reach the bail exit where
/// [`units_bail`] says; a narrow item's, without the bail compare, never.
pub(crate) open spec fn units_bail_i(p: Program<u8>, l: BtLay, bb: bool, inst: Inst, s: Seq<u8>, pos: int, j: int) -> bool {
    bb && units_bail(p, l, inst, s, pos, j)
}

/// No unit of the bail class passes any of `inst`'s unit tests: what a
/// narrow item's tests without the bail compare ask (BT-narrow,
/// `btnarrow::lemma_narrow_bail`). Opaque, so that its quantifier stays
/// out of `btnative::lemma_body_item`, which only passes it on.
#[verifier::opaque]
pub(crate) open spec fn bail_fails(p: Program<u8>, l: BtLay, inst: Inst) -> bool {
    forall|j: int, u: int|
        0 <= j < item_units(p, inst) && 0 <= u < 256 && #[trigger] in_b(l, u) ==> !#[trigger] unit_ok(p, inst, j, u)
}

/// The unit tests `j..` of a local item from `q` ([`units_insns`], the
/// position at `pos + j`), with the bail compare when `bb`: to the bail
/// exit where [`units_bail_i`] says; else to the tests' end `item_units`
/// units on when they all pass, else to `fail`.
proof fn lemma_units(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    inst: Inst,
    sets: Seq<Seq<bool>>,
    pos: int,
    j: int,
    q: int,
    bb: bool,
    fail: int,
)
    requires
        sets_ok(p, l, inst, sets),
        bb ==> l.bail,
        !bb ==> bail_fails(p, l, inst),
        at_code(is, q, units_insns(q, sets, j, l.ncl, bb, fail)),
        c.m.pc == q,
        c.m.x[2] == pos + j,
        0 <= j <= item_units(p, inst),
        ut_mem(c, mem, l.ncl),
        mem.cls == l.cls,
        1 <= l.ncl <= 256,
        place(q),
        place(q + units_insns(q, sets, j, l.ncl, bb, fail).len()),
        place(fail),
    ensures
        units_bail_i(p, l, bb, inst, mem.subj, pos, j) ==> reach29_any(is, c, mem, b3_pc()),
        !units_bail_i(p, l, bb, inst, mem.subj, pos, j) && units_hold(p, inst, mem.subj, pos, j) ==> reach29(
            is,
            c,
            mem,
            q + units_insns(q, sets, j, l.ncl, bb, fail).len(),
            pos + item_units(p, inst),
        ),
        !units_bail_i(p, l, bb, inst, mem.subj, pos, j) && !units_hold(p, inst, mem.subj, pos, j) ==> reach29_any(
            is,
            c,
            mem,
            fail,
        ),
        // BT-scs: with x1 kept up to the landing (main's (A)).
        units_bail_i(p, l, bb, inst, mem.subj, pos, j) ==> super::btscs::reach29x_any(is, c, mem, b3_pc()),
        !units_bail_i(p, l, bb, inst, mem.subj, pos, j) && units_hold(p, inst, mem.subj, pos, j)
            ==> super::btscs::reach29x(
            is,
            c,
            mem,
            q + units_insns(q, sets, j, l.ncl, bb, fail).len(),
            pos + item_units(p, inst),
        ),
        !units_bail_i(p, l, bb, inst, mem.subj, pos, j) && !units_hold(p, inst, mem.subj, pos, j)
            ==> super::btscs::reach29x_any(is, c, mem, fail),
    decreases item_units(p, inst) - j,
{
    reveal(bail_fails);
    if j >= sets.len() {
        lemma_reach29_here(is, c, mem);
        super::btscs::lemma_r29x_here(is, c, mem);
        assert(units_insns(q, sets, j, l.ncl, bb, fail).len() == 0);
        return;
    }
    let t = ut_insns(q, sets[j], l.ncl, bb, fail);
    let rest = units_insns(q + t.len(), sets, j + 1, l.ncl, bb, fail);
    assert(units_insns(q, sets, j, l.ncl, bb, fail) == t + rest);
    lemma_at_code_split(is, q, t, rest);
    assert(sets[j].len() == l.ncl);
    lemma_ut(is, c, mem, q, sets[j], l.ncl, bb, fail);
    let x2 = c.m.x[2];
    let s = mem.subj;
    // A unit of the bail class: the bail exit.
    if ut_bail(c, mem, l.ncl, bb) {
        assert(in_b(l, s[pos + j] as int));
        assert(units_bail(p, l, inst, s, pos, j));
        return;
    }
    // The test passes exactly when the unit does: a unit of the bail
    // class without the bail compare (a narrow item's) fails both.
    if x2 < c.m.x[1] {
        let u = s[x2] as int;
        assert(0 <= u < 256);
        if in_b(l, u) {
            assert(!bb);
            assert(!unit_ok(p, inst, j, u));
            assert(!sets[j][l.ncl - 1]);
        } else {
            assert(unit_ok(p, inst, j, u) == sets[j][l.cls[u] as int]);
        }
    }
    let pass = ut_pass(c, mem, sets[j]);
    assert(pass == (0 <= pos + j < s.len() && unit_ok(p, inst, j, s[pos + j] as int)));
    if pass {
        // BT-scs: the witness with x1 kept (`btscs::reach29x`).
        let jk = choose|k: nat|
            #[trigger] exec_b(is, c, mem, k) matches Some(d) && d.m.pc == q + t.len() && d.m.x[2] == x2 + 1 && kept29(d, c)
                && super::btscs::x1_kept(is, c, mem, k);
        let d = exec_b(is, c, mem, jk)->0;
        assert(ut_mem(d, mem, l.ncl));
        lemma_units(is, d, mem, p, l, inst, sets, pos, j + 1, q + t.len(), bb, fail);
        assert(!in_b(l, s[pos + j] as int));
        assert(units_bail(p, l, inst, s, pos, j) == units_bail(p, l, inst, s, pos, j + 1));
        if units_bail_i(p, l, bb, inst, s, pos, j) {
            lemma_reach29_any_after(is, c, d, mem, jk, b3_pc());
            super::btscs::lemma_r29x_any_after(is, c, d, mem, jk, b3_pc());
        } else if units_hold(p, inst, s, pos, j) {
            assert(units_hold(p, inst, s, pos, j + 1));
            lemma_reach29_after(is, c, d, mem, jk, q + t.len() + rest.len(), pos + item_units(p, inst));
            super::btscs::lemma_r29x_after(is, c, d, mem, jk, q + t.len() + rest.len(), pos + item_units(p, inst));
        } else {
            assert(!units_hold(p, inst, s, pos, j + 1));
            lemma_reach29_any_after(is, c, d, mem, jk, fail);
            super::btscs::lemma_r29x_any_after(is, c, d, mem, jk, fail);
        }
    } else {
        assert(!units_hold(p, inst, s, pos, j));
        assert(!units_bail_i(p, l, bb, inst, s, pos, j));
        // BT-scs: the witness with x1 kept (`btscs::reach29x`).
        let jk = choose|k: nat|
            #[trigger] exec_b(is, c, mem, k) matches Some(d) && d.m.pc == fail && d.m.x[2] == x2 && kept29(d, c)
                && super::btscs::x1_kept(is, c, mem, k);
        let d = exec_b(is, c, mem, jk)->0;
        lemma_reach29_here(is, d, mem);
        lemma_reach29_any_after(is, c, d, mem, jk, fail);
        super::btscs::lemma_r29x_here(is, d, mem);
        super::btscs::lemma_r29x_any_after(is, c, d, mem, jk, fail);
    }
}

/// `local_item_spec` of a local item layer 1 encodes, in an 8-bit
/// program outside UTF mode: the end `item_units` units on when the units
/// all pass ([`units_hold`]), else nothing.
pub(crate) proof fn lemma_item_spec(p: Program<u8>, inst: Inst, s: Seq<u8>, pos: int)
    requires
        item_ok(p, inst, true),
        !p.utf,
        0 <= pos,
    ensures
        local_item_spec(p, s, pos, inst) == if units_hold(p, inst, s, pos, 0) {
            Some(pos + item_units(p, inst))
        } else {
            None::<int>
        },
{
    reveal(char_at_spec);
    reveal(newline_at_spec);
    reveal(literal_spec);
    match inst {
        Inst::Literal(i) => {
            let lit = p.literals@[i as int]@;
            let n = lit.len() as int;
            if units_hold(p, inst, s, pos, 0) {
                assert(pos + (n - 1) < s.len());
                assert(s.subrange(pos, pos + n) =~= lit) by {
                    assert forall|jj: int| 0 <= jj < n implies s.subrange(pos, pos + n)[jj] == lit[jj] by {
                        assert(0 <= pos + jj < s.len() && unit_ok(p, inst, jj, s[pos + jj] as int));
                    }
                }
            } else if literal_spec(s, pos, lit) {
                assert(units_hold(p, inst, s, pos, 0)) by {
                    assert forall|jj: int| 0 <= jj < n implies 0 <= #[trigger] (pos + jj) < s.len() && unit_ok(
                        p,
                        inst,
                        jj,
                        s[pos + jj] as int,
                    ) by {
                        assert(s.subrange(pos, pos + n)[jj] == lit[jj]);
                    }
                }
            }
        },
        _ => {
            assert(item_units(p, inst) == 1);
            if units_hold(p, inst, s, pos, 0) {
                assert(0 <= pos + 0 < s.len());
            }
            if 0 <= pos < s.len() {
                assert(pos + 0 == pos);
            }
        },
    }
}

/// A local item's template at `q` ([`units_insns`] of its class sets,
/// with the bail compare when `bb`): to the bail exit where
/// [`units_bail_i`] says; else to the template's end where
/// `local_item_spec` says the item ends, and to `fail` where it says the
/// item fails.
pub(crate) proof fn lemma_item(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    inst: Inst,
    sets: Seq<Seq<bool>>,
    q: int,
    bb: bool,
    fail: int,
)
    requires
        item_ok(p, inst, true),
        !p.utf,
        sets_ok(p, l, inst, sets),
        bb ==> l.bail,
        !bb ==> bail_fails(p, l, inst),
        at_code(is, q, units_insns(q, sets, 0, l.ncl, bb, fail)),
        c.m.pc == q,
        ut_mem(c, mem, l.ncl),
        mem.cls == l.cls,
        1 <= l.ncl <= 256,
        place(q),
        place(q + units_insns(q, sets, 0, l.ncl, bb, fail).len()),
        place(fail),
    ensures
        units_bail_i(p, l, bb, inst, mem.subj, c.m.x[2], 0) ==> reach29_any(is, c, mem, b3_pc()),
        !units_bail_i(p, l, bb, inst, mem.subj, c.m.x[2], 0) ==> (local_item_spec(
            p,
            mem.subj,
            c.m.x[2],
            inst,
        ) matches Some(e) ==> reach29(is, c, mem, q + units_insns(q, sets, 0, l.ncl, bb, fail).len(), e)),
        !units_bail_i(p, l, bb, inst, mem.subj, c.m.x[2], 0) && local_item_spec(p, mem.subj, c.m.x[2], inst) is None
            ==> reach29_any(is, c, mem, fail),
        // BT-scs: with x1 kept up to the landing (main's (A)).
        units_bail_i(p, l, bb, inst, mem.subj, c.m.x[2], 0) ==> super::btscs::reach29x_any(is, c, mem, b3_pc()),
        !units_bail_i(p, l, bb, inst, mem.subj, c.m.x[2], 0) ==> (local_item_spec(
            p,
            mem.subj,
            c.m.x[2],
            inst,
        ) matches Some(e) ==> super::btscs::reach29x(is, c, mem, q + units_insns(q, sets, 0, l.ncl, bb, fail).len(), e)),
        !units_bail_i(p, l, bb, inst, mem.subj, c.m.x[2], 0) && local_item_spec(p, mem.subj, c.m.x[2], inst) is None
            ==> super::btscs::reach29x_any(is, c, mem, fail),
{
    lemma_item_spec(p, inst, mem.subj, c.m.x[2]);
    lemma_units(is, c, mem, p, l, inst, sets, c.m.x[2], 0, q, bb, fail);
}

// ---- Charges and the state items ----

/// `d` is `c` but for the registers `r` with `w(r)`, and the flags.
pub(crate) open spec fn kept_but(d: Mach, c: Mach, a: int, b: int) -> bool {
    &&& regs_ok(d)
    &&& forall|r: int| 0 <= r < 32 && r != a && r != b ==> #[trigger] d.x[r] == c.x[r]
}

/// A run of `k` steps from `c` to `d`, then `j` from `d` to `e`, is one of
/// `k + j` from `c` to `e`.
pub(crate) proof fn lemma_then(is: Seq<Insn>, c: Bm, d: Bm, e: Bm, mem: BMem, k: nat, j: nat)
    requires
        exec_b(is, c, mem, k) == Some(d),
        exec_b(is, d, mem, j) == Some(e),
    ensures
        exec_b(is, c, mem, k + j) == Some(e),
{
    lemma_exec_b_split(is, c, mem, k, j);
}

/// A charge of `cnt` calls at `q` ([`chg_insns`]): on past it with `cnt`
/// fewer calls in w8 when that many are left, else to the bail exit.
pub(crate) proof fn lemma_charge(is: Seq<Insn>, c: Bm, mem: BMem, q: int, cnt: int) -> (r: (nat, Bm))
    requires
        at_code(is, q, chg_insns(q, cnt)),
        0 < cnt < 0x1000,
        c.m.pc == q,
        regs_ok(c.m),
        place(q),
        place(q + 2),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 == 2,
        r.1.blk == c.blk && r.1.fr == c.fr,
        kept_but(r.1.m, c.m, 8, 8),
        w32(c.m.x[8]) >= cnt ==> r.1.m.pc == q + 2 && r.1.m.x[8] == w32(c.m.x[8]) - cnt,
        w32(c.m.x[8]) < cnt ==> r.1.m.pc == bail_pc(),
        // BT-scs: x1 is kept up to the landing (main's (A)), and nothing
        // loaded from the subject.
        super::btscs::x1_kept(is, c, mem, r.0),
        super::btscs::ld_free(is, c, mem, r.0),
{
    let t = chg_insns(q, cnt);
    lemma_at(is, q, t, 0);
    lemma_at(is, q, t, 1);
    let a = w32(c.m.x[8]);
    assert(0 <= a < 0x1_0000_0000);
    let v = (a - cnt) % 0x1_0000_0000;
    assert(0 <= v < 0x1_0000_0000);
    if a >= cnt {
        vstd::arithmetic::div_mod::lemma_small_mod((a - cnt) as nat, 0x1_0000_0000nat);
    }
    lemma_s(is, c, mem, Insn::SubsW8 { imm: cnt as u32 });
    reveal(super::check::step_bt);
    let c1 = exec_b(is, c, mem, 1)->0;
    assert(c1.m.x == c.m.x.update(8, v) && c1.m.fa == a && c1.m.fb == cnt && c1.m.pc == q + 1);
    assert(regs_ok(c1.m));
    lemma_s_bc(is, c1, mem, Cond::Lo, bail_pc());
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    super::btscs::lemma_x1_more(is, c, mem, 1, c1);
    super::btscs::lemma_ld_one(is, c, mem);
    super::btscs::lemma_ld_more(is, c, mem, 1, c1);
    (2, c2)
}

/// `str xT, [x3, #8k]` within the block.
pub(crate) proof fn lemma_s_str(is: Seq<Insn>, c: Bm, mem: BMem, t: u32, k: u32)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == (Insn::StrBlk { t, k }),
        t < 32,
    ensures
        exec_b(is, c, mem, 1) == Some(
            Bm { m: Mach { pc: c.m.pc + 1, ..c.m }, blk: c.blk.update(k as int, c.m.x[t as int]), ..c },
        ),
{
    reveal(step_b);
    reveal(super::check::step_bt);
    lemma_exec_b_one(is, c, mem);
}

/// `ldr x11, [x3, #8k]` of a 64-bit block word.
pub(crate) proof fn lemma_s_ldr(is: Seq<Insn>, c: Bm, mem: BMem, t: u32, k: u32)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == (Insn::LdrBlk { t, k }),
        t < 32,
        0 <= k < c.blk.len(),
        0 <= c.blk[k as int] < m64(),
    ensures
        exec_b(is, c, mem, 1) == Some(
            Bm { m: Mach { x: c.m.x.update(t as int, c.blk[k as int]), pc: c.m.pc + 1, ..c.m }, ..c },
        ),
{
    lemma_s(is, c, mem, Insn::LdrBlk { t, k });
    reveal(super::check::step_bt);
    vstd::arithmetic::div_mod::lemma_small_mod(c.blk[k as int] as nat, m64() as nat);
}

/// A variable write's trail charge at `q` ([`trail_insns`]): on past it,
/// or to the bail exit, writing only x13 and the flags.
pub(crate) proof fn lemma_trail(is: Seq<Insn>, c: Bm, mem: BMem, q: int, l: BtLay) -> (r: (nat, Bm))
    requires
        at_code(is, q, trail_insns(q, l)),
        c.m.pc == q,
        regs_ok(c.m),
        place(q + 4),
        0 <= l.ub < 0x1000,
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.blk == c.blk && r.1.fr == c.fr,
        kept_but(r.1.m, c.m, 13, 13),
        r.1.m.pc == q + 4 || r.1.m.pc == bail_pc(),
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, c, mem, r.0),
{
    let t = trail_insns(q, l);
    lemma_at(is, q, t, 0);
    lemma_at(is, q, t, 1);
    lemma_at(is, q, t, 2);
    lemma_at(is, q, t, 3);
    reveal(super::check::step_bt);
    lemma_s(is, c, mem, Insn::CmpReg { n: 6, m: 4 });
    let c1 = exec_b(is, c, mem, 1)->0;
    assert(c1.m.x == c.m.x && c1.m.pc == q + 1);
    lemma_s_bc(is, c1, mem, Cond::Eq, q + 4);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    super::btscs::lemma_x1_more(is, c, mem, 1, c1);
    if c2.m.pc == q + 4 {
        return (2, c2);
    }
    assert(c2.m.pc == q + 2);
    lemma_s(is, c2, mem, Insn::SubsX13 { imm: l.ub as u32 });
    let c3 = exec_b(is, c2, mem, 1)->0;
    let v = (c.m.x[13] - l.ub) % m64();
    assert(0 <= v < m64());
    assert(c3.m.x == c.m.x.update(13, v) && c3.m.pc == q + 3);
    assert(place(q + 3));
    lemma_s_bc(is, c3, mem, Cond::Lo, bail_pc());
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    lemma_then(is, c, c3, c4, mem, 3, 1);
    super::btscs::lemma_x1_more(is, c, mem, 2, c2);
    super::btscs::lemma_x1_more(is, c, mem, 3, c3);
    (4, c4)
}

/// A slot as the block holds it: its position, `u64::MAX` when unset.
pub(crate) open spec fn enc_slot(o: Option<int>) -> int {
    match o {
        Some(v) => v,
        None => u64::MAX as int,
    }
}

/// The mark as its variable holds it (BT-mark): `spec::Config::mark` is 0
/// for none, else a verb name's index plus one; the word is that index,
/// `u64::MAX` (`B_UNSET`'s value) for none.
pub(crate) open spec fn enc_mark(m: int) -> int {
    if m == 0 {
        u64::MAX as int
    } else {
        m - 1
    }
}

/// The block's variables hold `cfg`'s state: each slot ([`enc_slot`]),
/// each register and the match start, all below `2^63`, and in a program
/// that sets a mark, the mark ([`enc_mark`]).
pub(crate) open spec fn vars_enc(blk: Seq<int>, l: BtLay, cfg: Config) -> bool {
    &&& cfg.slots.len() == l.nslots
    &&& cfg.regs.len() == l.nregs
    &&& V0 + nv(l) <= blk.len()
    &&& forall|j: int| 0 <= j < l.nslots ==> #[trigger] blk[V0 + j] == enc_slot(cfg.slots[j])
    &&& forall|j: int| 0 <= j < l.nslots ==> (#[trigger] cfg.slots[j] matches Some(v) ==> 0 <= v < 0x8000_0000_0000_0000)
    &&& forall|r: int| 0 <= r < l.nregs ==> #[trigger] blk[V0 + l.nslots + r] == cfg.regs[r]
    &&& forall|r: int| 0 <= r < l.nregs ==> 0 <= #[trigger] cfg.regs[r] < 0x8000_0000_0000_0000
    &&& blk[vstart(l)] == cfg.start
    &&& 0 <= cfg.start < 0x8000_0000_0000_0000
    &&& l.mark ==> blk[super::btsim::vmark(l)] == enc_mark(cfg.mark) && 0 <= cfg.mark < 0x8000_0000_0000_0000
}

/// The block's words outside the variables are as in `b`.
pub(crate) open spec fn same_but_vars(a: Seq<int>, b: Seq<int>, l: BtLay) -> bool {
    &&& a.len() == b.len()
    &&& forall|j: int| 0 <= j < a.len() && !(V0 <= j < V0 + nv(l)) ==> #[trigger] a[j] == b[j]
}

/// The program's data words are in the block from `d0`.
pub(crate) open spec fn data_in(blk: Seq<int>, l: BtLay) -> bool {
    &&& d0(l) + l.data.len() <= blk.len()
    &&& forall|j: int| 0 <= j < l.data.len() ==> #[trigger] blk[d0(l) + j] == l.data[j]
}

/// A store's template at `q` ([`store_insns`] with no load first): block
/// word `k` gets `xT`, then the trail charge; on, or to the bail exit.
pub(crate) proof fn lemma_store(is: Seq<Insn>, c: Bm, mem: BMem, q: int, t: u32, k: int, l: BtLay) -> (r: (nat, Bm))
    requires
        at_code(is, q, store_insns(q, seq![], t, k, l)),
        c.m.pc == q,
        regs_ok(c.m),
        t < 32,
        0 <= k < 0x1000,
        place(q + 5),
        0 <= l.ub < 0x1000,
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.blk == c.blk.update(k, c.m.x[t as int]) && r.1.fr == c.fr,
        kept_but(r.1.m, c.m, 13, 13),
        r.1.m.pc == q + 5 || r.1.m.pc == bail_pc(),
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, c, mem, r.0),
{
    let s = store_insns(q, seq![], t, k, l);
    let a = seq![Insn::StrBlk { t, k: k as u32 }];
    let tr = trail_insns(q + 1, l);
    assert(s =~= a + tr);
    lemma_at_code_split(is, q, a, tr);
    lemma_at(is, q, a, 0);
    lemma_s_str(is, c, mem, t, k as u32);
    let c1 = exec_b(is, c, mem, 1)->0;
    assert(regs_ok(c1.m));
    let (j, c2) = lemma_trail(is, c1, mem, q + 1, l);
    lemma_then(is, c, c1, c2, mem, 1, j);
    super::btscs::lemma_x1_then(is, c, c1, mem, 1, j);
    (1 + j, c2)
}

/// [`lemma_store`] with a block word's load into x11 first.
proof fn lemma_store_ld(is: Seq<Insn>, c: Bm, mem: BMem, q: int, pk: int, k: int, l: BtLay) -> (r: (nat, Bm))
    requires
        at_code(is, q, store_insns(q, seq![Insn::LdrBlk { t: 11, k: pk as u32 }], 11, k, l)),
        c.m.pc == q,
        regs_ok(c.m),
        0 <= k < 0x1000,
        0 <= pk < c.blk.len(),
        pk < 0x1000,
        0 <= c.blk[pk] < m64(),
        place(q + 6),
        0 <= l.ub < 0x1000,
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.blk == c.blk.update(k, c.blk[pk]) && r.1.fr == c.fr,
        kept_but(r.1.m, c.m, 11, 13),
        r.1.m.pc == q + 6 || r.1.m.pc == bail_pc(),
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, c, mem, r.0),
{
    let ld = seq![Insn::LdrBlk { t: 11, k: pk as u32 }];
    let s = store_insns(q, ld, 11, k, l);
    let rest = store_insns(q + 1, seq![], 11, k, l);
    assert(s =~= ld + rest);
    lemma_at_code_split(is, q, ld, rest);
    lemma_at(is, q, ld, 0);
    lemma_s_ldr(is, c, mem, 11, pk as u32);
    let c1 = exec_b(is, c, mem, 1)->0;
    assert(regs_ok(c1.m));
    let (j, c2) = lemma_store(is, c1, mem, q + 1, 11, k, l);
    lemma_then(is, c, c1, c2, mem, 1, j);
    super::btscs::lemma_x1_then(is, c, c1, mem, 1, j);
    (1 + j, c2)
}

// ---- The match ----

/// The call's words of the block hold the attempt's view `v`: the start
/// offset, `NOTEMPTY`, `NOTEMPTY_ATSTART`, `ENDANCHORED`, `NOTBOL` and
/// `NOTEOL` as 1 or 0, the floor `\b` looks back to, and the words the
/// next start (BT-F) resets the variables from, an unset slot's and 0.
pub(crate) open spec fn call_words(blk: Seq<int>, v: AttemptView<u8>) -> bool {
    &&& V0 <= blk.len()
    &&& blk[B_UNSET as int] == u64::MAX as int
    &&& blk[B_ZERO as int] == 0
    &&& blk[B_OFFSET as int] == v.start_offset
    &&& 0 <= v.start_offset < m64()
    &&& blk[B_NOTEMPTY as int] == if v.notempty {
        1int
    } else {
        0int
    }
    &&& blk[B_NOTEMPTY_ATSTART as int] == if v.notempty_atstart {
        1int
    } else {
        0int
    }
    &&& blk[B_ENDANCHORED as int] == if v.endanchored {
        1int
    } else {
        0int
    }
    &&& blk[B_NOTBOL as int] == if v.notbol {
        1int
    } else {
        0int
    }
    // BT-scs: at the whole view and a scanned group's, whose NOTEOL is
    // off as the call's is (`btcall::scs_call`), so that a `$` in a
    // scanned body reads it (#2047).
    &&& (blk[B_NOTEOL as int] == 0 || blk[B_NOTEOL as int] == 1)
    &&& v.whole == v.s || v.in_scs ==> blk[B_NOTEOL as int] == if v.noteol {
        1int
    } else {
        0int
    }
    &&& blk[B_FLOOR as int] == v.floor
}

/// `cmp xN, xM`.
pub(crate) proof fn lemma_s_cmpreg(is: Seq<Insn>, c: Bm, mem: BMem, n: u32, m: u32)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == (Insn::CmpReg { n, m }),
    ensures
        exec_b(is, c, mem, 1) == Some(
            Bm { m: Mach { fa: c.m.x[n as int], fb: c.m.x[m as int], pc: c.m.pc + 1, ..c.m }, ..c },
        ),
{
    lemma_s(is, c, mem, Insn::CmpReg { n, m });
    reveal(super::check::step_bt);
}

/// `cbz wR, to` / `cbnz wR, to`, in range.
pub(crate) proof fn lemma_s_cbw(is: Seq<Insn>, c: Bm, mem: BMem, r: u32, nz: bool, to: int)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == (Insn::CbW { r, nz, imm: rel19(c.m.pc, to) }),
        place(c.m.pc),
        place(to),
    ensures
        exec_b(is, c, mem, 1) == Some(
            Bm {
                m: Mach {
                    pc: if (w32(c.m.x[r as int]) != 0) == nz {
                        to
                    } else {
                        c.m.pc + 1
                    },
                    ..c.m
                },
                ..c
            },
        ),
{
    lemma_rel19(c.m.pc, to);
    lemma_s(is, c, mem, Insn::CbW { r, nz, imm: rel19(c.m.pc, to) });
}

/// A flag word (0 or 1) read as w11.
pub(crate) proof fn lemma_w32_flag(v: int)
    requires
        v == 0 || v == 1,
    ensures
        (w32(v) != 0) == (v == 1),
{
}

/// The match template at `q` ([`match_insns`]): where `match_ok` takes the
/// position (the match start the block's variables hold), the end into
/// the result word, status 1 and its `ret`; else to the backtrack routine
/// with the state as it was.
pub(crate) proof fn lemma_match(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    q: int,
    l: BtLay,
    v: AttemptView<u8>,
    cfg: Config,
) -> (r: (nat, Bm))
    requires
        at_code(is, q, match_insns(q, l)),
        c.m.pc == q,
        regs_ok(c.m),
        c.m.x[1] == v.s.len(),
        c.m.x[2] == cfg.pos,
        vars_enc(c.blk, l, cfg),
        call_words(c.blk, v),
        nv(l) <= super::btenc::MAX_VARS,
        place(q),
        place(q + 18),
        place(l.back),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.fr == c.fr,
        r.1.m.x[2] == c.m.x[2],
        match_ok(state_view(v, cfg), cfg.pos) ==> r.1.m.pc == q + 17 && is[q + 17] == Insn::Ret && r.1.m.x[0] == 1
            && r.1.blk == c.blk.update(B_END as int, c.m.x[2]),
        !match_ok(state_view(v, cfg), cfg.pos) ==> r.1.m.pc == l.back && r.1.blk == c.blk && kept_but(
            r.1.m,
            c.m,
            11,
            15,
        ),
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, c, mem, r.0),
{
    let t = match_insns(q, l);
    assert forall|j: int| 0 <= j < 18 implies is[q + j] == #[trigger] t[j] by {
        lemma_at(is, q, t, j);
    }
    let x2 = c.m.x[2];
    let st = cfg.start;
    let vs = vstart(l);
    assert(0 <= vs < 0x1000 && vs < c.blk.len());
    // 0, 1, 2: the start against the position.
    lemma_s_ldr(is, c, mem, 11, vs as u32);
    let c1 = exec_b(is, c, mem, 1)->0;
    assert(c1.m.x[11] == st);
    lemma_s_cmpreg(is, c1, mem, 2, 11);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_s_bc(is, c2, mem, Cond::Ne, q + 11);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_then(is, c, c2, c3, mem, 2, 1);
    // BT-scs: no word of the match writes x1.
    super::btscs::lemma_x1_more(is, c, mem, 1, c1);
    super::btscs::lemma_x1_more(is, c, mem, 2, c2);
    let ne = v.notempty;
    let nas = v.notempty_atstart;
    let off = v.start_offset;
    let mut k: nat = 3;
    let mut d = c3;
    if x2 == st {
        // 3, 4: NOTEMPTY.
        lemma_s_ldr(is, d, mem, 11, B_NOTEMPTY);
        let d1 = exec_b(is, d, mem, 1)->0;
        lemma_w32_flag(c.blk[B_NOTEMPTY as int]);
        lemma_s_cbw(is, d1, mem, 11, true, l.back);
        let d2 = exec_b(is, d1, mem, 1)->0;
        lemma_then(is, c, d, d1, mem, k, 1);
        lemma_then(is, c, d1, d2, mem, k + 1, 1);
        super::btscs::lemma_x1_more(is, c, mem, k, d);
        super::btscs::lemma_x1_more(is, c, mem, k + 1, d1);
        if ne {
            assert(d2.m.pc == l.back);
            assert(!match_ok(state_view(v, cfg), cfg.pos));
            assert(kept_but(d2.m, c.m, 11, 15));
            return ((k + 2) as nat, d2);
        }
        // 5, 6: NOTEMPTY_ATSTART.
        lemma_s_ldr(is, d2, mem, 11, B_NOTEMPTY_ATSTART);
        let d3 = exec_b(is, d2, mem, 1)->0;
        lemma_w32_flag(c.blk[B_NOTEMPTY_ATSTART as int]);
        lemma_s_cbw(is, d3, mem, 11, false, q + 11);
        let d4 = exec_b(is, d3, mem, 1)->0;
        lemma_then(is, c, d2, d3, mem, k + 2, 1);
        lemma_then(is, c, d3, d4, mem, k + 3, 1);
        super::btscs::lemma_x1_more(is, c, mem, (k + 2) as nat, d2);
        super::btscs::lemma_x1_more(is, c, mem, (k + 3) as nat, d3);
        if nas {
            // 7 to 10: the start against the start offset.
            lemma_s_ldr(is, d4, mem, 15, B_OFFSET);
            let d5 = exec_b(is, d4, mem, 1)->0;
            lemma_s_ldr(is, d5, mem, 11, vs as u32);
            let d6 = exec_b(is, d5, mem, 1)->0;
            lemma_s_cmpreg(is, d6, mem, 11, 15);
            let d7 = exec_b(is, d6, mem, 1)->0;
            lemma_s_bc(is, d7, mem, Cond::Eq, l.back);
            let d8 = exec_b(is, d7, mem, 1)->0;
            lemma_then(is, c, d4, d5, mem, k + 4, 1);
            lemma_then(is, c, d5, d6, mem, k + 5, 1);
            lemma_then(is, c, d6, d7, mem, k + 6, 1);
            lemma_then(is, c, d7, d8, mem, k + 7, 1);
            super::btscs::lemma_x1_more(is, c, mem, (k + 4) as nat, d4);
            super::btscs::lemma_x1_more(is, c, mem, (k + 5) as nat, d5);
            super::btscs::lemma_x1_more(is, c, mem, (k + 6) as nat, d6);
            super::btscs::lemma_x1_more(is, c, mem, (k + 7) as nat, d7);
            if st == off {
                assert(d8.m.pc == l.back);
                assert(!match_ok(state_view(v, cfg), cfg.pos));
                assert(kept_but(d8.m, c.m, 11, 15));
                return ((k + 8) as nat, d8);
            }
            k = (k + 8) as nat;
            d = d8;
        } else {
            k = (k + 4) as nat;
            d = d4;
        }
    }
    assert(d.m.pc == q + 11);
    assert(exec_b(is, c, mem, k) == Some(d));
    assert(kept_but(d.m, c.m, 11, 15) && d.blk == c.blk && d.fr == c.fr && d.m.x[2] == x2);
    assert(!(st == x2 && (ne || (nas && st == off))));
    // 11, 12: ENDANCHORED.
    lemma_s_ldr(is, d, mem, 11, B_ENDANCHORED);
    let e1 = exec_b(is, d, mem, 1)->0;
    lemma_w32_flag(c.blk[B_ENDANCHORED as int]);
    lemma_s_cbw(is, e1, mem, 11, false, q + 15);
    let e2 = exec_b(is, e1, mem, 1)->0;
    lemma_then(is, c, d, e1, mem, k, 1);
    lemma_then(is, c, e1, e2, mem, k + 1, 1);
    super::btscs::lemma_x1_more(is, c, mem, k, d);
    super::btscs::lemma_x1_more(is, c, mem, k + 1, e1);
    let mut j: nat = (k + 2) as nat;
    let mut e = e2;
    if v.endanchored {
        // 13, 14: the window's end.
        lemma_s_cmp21(is, e2, mem);
        let e3 = exec_b(is, e2, mem, 1)->0;
        lemma_s_bc(is, e3, mem, Cond::Ne, l.back);
        let e4 = exec_b(is, e3, mem, 1)->0;
        lemma_then(is, c, e2, e3, mem, k + 2, 1);
        lemma_then(is, c, e3, e4, mem, k + 3, 1);
        super::btscs::lemma_x1_more(is, c, mem, (k + 2) as nat, e2);
        super::btscs::lemma_x1_more(is, c, mem, (k + 3) as nat, e3);
        if x2 != v.s.len() {
            assert(e4.m.pc == l.back);
            assert(!match_ok(state_view(v, cfg), cfg.pos));
            assert(kept_but(e4.m, c.m, 11, 15));
            return ((k + 4) as nat, e4);
        }
        j = (k + 4) as nat;
        e = e4;
    }
    assert(match_ok(state_view(v, cfg), cfg.pos));
    assert(e.m.pc == q + 15 && e.m.x[2] == x2 && e.blk == c.blk);
    assert(exec_b(is, c, mem, j) == Some(e));
    // 15, 16: the end, status 1.
    lemma_s_str(is, e, mem, 2, B_END);
    let f1 = exec_b(is, e, mem, 1)->0;
    lemma_s(is, f1, mem, Insn::Movz { t: 0, imm: 1 });
    let f2 = exec_b(is, f1, mem, 1)->0;
    lemma_then(is, c, e, f1, mem, j, 1);
    lemma_then(is, c, f1, f2, mem, j + 1, 1);
    super::btscs::lemma_x1_more(is, c, mem, j, e);
    super::btscs::lemma_x1_more(is, c, mem, j + 1, f1);
    assert(f2.m.pc == q + 17 && f2.m.x[0] == 1);
    ((j + 2) as nat, f2)
}

// ---- The state items ----

/// What a state item's template needs of the block and the program: the
/// variables hold `cfg`, the data words are the layout's, and the tables'
/// sizes are the program's.
pub(crate) open spec fn state_pre(c: Bm, p: Program<u8>, l: BtLay, cfg: Config) -> bool {
    &&& regs_ok(c.m)
    &&& c.m.x[2] == cfg.pos
    &&& 0 <= cfg.pos < 0x8000_0000_0000_0000
    &&& vars_enc(c.blk, l, cfg)
    &&& data_in(c.blk, l)
    &&& forall|j: int| 0 <= j < c.blk.len() ==> 0 <= #[trigger] c.blk[j] < m64()
    &&& l.nslots == 2 * (p.captures + 1)
    &&& l.nregs == p.regs as int
    &&& nv(l) <= super::btenc::MAX_VARS
    &&& d0(l) + l.data.len() <= 0x1000
    &&& 0 <= l.ub < 0x1000
}

/// A variable's word written: the block's words but the variables are
/// kept, and every word is still 64-bit.
pub(crate) proof fn lemma_var_write(blk: Seq<int>, l: BtLay, w: int, val: int)
    requires
        V0 <= w < V0 + nv(l),
        w < blk.len(),
        0 <= val < m64(),
        forall|j: int| 0 <= j < blk.len() ==> 0 <= #[trigger] blk[j] < m64(),
    ensures
        same_but_vars(blk.update(w, val), blk, l),
        forall|j: int| 0 <= j < blk.len() ==> 0 <= #[trigger] blk.update(w, val)[j] < m64(),
{
}

/// The state item at `k` (its template's body at `q`, [`state_insns`]):
/// past it with the variables holding `state_step`'s state, or to the
/// bail exit.
pub(crate) proof fn lemma_state(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    k: int,
    q: int,
    cfg: Config,
) -> (r: (nat, Bm))
    requires
        0 <= k < p.insts@.len(),
        inst_ok(p, l, k),
        state_inst(p.insts@[k]),
        // A count's increment has a template of its own (BT-count,
        // `btcount::lemma_body_incr`).
        !(p.insts@[k] is RegIncr),
        at_code(is, q, state_insns(p, l, k, q)),
        c.m.pc == q,
        state_pre(c, p, l, cfg),
        place(q),
        place(q + state_insns(p, l, k, q).len()),
    ensures
        regs_ok(r.1.m),
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.fr == c.fr,
        r.1.m.pc == bail_pc() || ({
            &&& r.1.m.pc == q + state_insns(p, l, k, q).len()
            &&& state_step(p.insts@[k], cfg) matches Some(n) && vars_enc(r.1.blk, l, n) && n.pc == cfg.pc + 1 && n.pos
                == cfg.pos
            &&& same_but_vars(r.1.blk, c.blk, l)
            &&& forall|j: int| 0 <= j < r.1.blk.len() ==> 0 <= #[trigger] r.1.blk[j] < m64()
            &&& r.1.m.x[2] == c.m.x[2]
            &&& kept_but(r.1.m, c.m, 11, 13)
        }),
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, c, mem, r.0),
        r.1.m.x[1] == c.m.x[1],
{
    reveal(inst_ok);
    let x2 = c.m.x[2];
    let vreg = V0 + l.nslots;
    let inst = p.insts@[k];
    match inst {
        Inst::Save(j) => {
            let w = V0 + j as int;
            let (n, d) = lemma_store(is, c, mem, q, 2, w, l);
            if d.m.pc != bail_pc() {
                let s2 = state_step(inst, cfg)->0;
                lemma_var_write(c.blk, l, w, x2);
                assert(vars_enc(d.blk, l, s2)) by {
                    assert(forall|i: int| 0 <= i < l.nslots ==> s2.slots[i] == if i == j as int {
                        Some(x2)
                    } else {
                        cfg.slots[i]
                    });
                }
            }
            (n, d)
        },
        Inst::RegSavePos { reg } => {
            let w = vreg + reg as int;
            let (n, d) = lemma_store(is, c, mem, q, 2, w, l);
            if d.m.pc != bail_pc() {
                let s2 = state_step(inst, cfg)->0;
                lemma_var_write(c.blk, l, w, x2);
                assert(vars_enc(d.blk, l, s2)) by {
                    assert(forall|i: int| 0 <= i < l.nregs ==> s2.regs[i] == if i == reg as int {
                        x2
                    } else {
                        cfg.regs[i]
                    });
                }
            }
            (n, d)
        },
        Inst::SetStart => {
            let w = vstart(l);
            let (n, d) = lemma_store(is, c, mem, q, 2, w, l);
            if d.m.pc != bail_pc() {
                lemma_var_write(c.blk, l, w, x2);
            }
            (n, d)
        },
        Inst::RegSet { reg, value } => {
            let w = vreg + reg as int;
            let pk = l.dw[k];
            assert(super::btsim::data_at(l, pk, value as int));
            let dj = pk - d0(l);
            assert(c.blk[d0(l) + dj] == l.data[dj]);
            assert(d0(l) + dj == pk);
            assert(c.blk[pk] == value as int);
            let (n, d) = lemma_store_ld(is, c, mem, q, pk, w, l);
            if d.m.pc != bail_pc() {
                let s2 = state_step(inst, cfg)->0;
                lemma_var_write(c.blk, l, w, value as int);
                assert(vars_enc(d.blk, l, s2)) by {
                    assert(forall|i: int| 0 <= i < l.nregs ==> s2.regs[i] == if i == reg as int {
                        value as int
                    } else {
                        cfg.regs[i]
                    });
                }
            }
            (n, d)
        },
        _ => {
            lemma_capture(is, c, mem, p, l, k, q, cfg)
        },
    }
}

/// [`lemma_state`] for a `Capture`: its group's start from its register,
/// then its end at the position, each a store with its trail charge.
proof fn lemma_capture(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    k: int,
    q: int,
    cfg: Config,
) -> (r: (nat, Bm))
    requires
        0 <= k < p.insts@.len(),
        inst_ok(p, l, k),
        p.insts@[k] is Capture,
        at_code(is, q, state_insns(p, l, k, q)),
        c.m.pc == q,
        state_pre(c, p, l, cfg),
        place(q),
        place(q + state_insns(p, l, k, q).len()),
    ensures
        regs_ok(r.1.m),
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.fr == c.fr,
        r.1.m.pc == bail_pc() || ({
            &&& r.1.m.pc == q + state_insns(p, l, k, q).len()
            &&& state_step(p.insts@[k], cfg) matches Some(n) && vars_enc(r.1.blk, l, n) && n.pc == cfg.pc + 1 && n.pos
                == cfg.pos
            &&& same_but_vars(r.1.blk, c.blk, l)
            &&& forall|j: int| 0 <= j < r.1.blk.len() ==> 0 <= #[trigger] r.1.blk[j] < m64()
            &&& r.1.m.x[2] == c.m.x[2]
            &&& kept_but(r.1.m, c.m, 11, 13)
        }),
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, c, mem, r.0),
        r.1.m.x[1] == c.m.x[1],
{
    reveal(inst_ok);
    let x2 = c.m.x[2];
    let vreg = V0 + l.nslots;
    if let Inst::Capture { group, reg } = p.insts@[k] {
        let g = group as int;
        let ws = V0 + 2 * g;
        let we = V0 + 2 * g + 1;
        let pk = vreg + reg as int;
        let a = store_insns(q, seq![Insn::LdrBlk { t: 11, k: pk as u32 }], 11, ws, l);
        let b = store_insns(q + 6, seq![], 2, we, l);
        assert(state_insns(p, l, k, q) == a + b);
        lemma_at_code_split(is, q, a, b);
        let rv = cfg.regs[reg as int];
        assert(c.blk[pk] == rv);
        let (n1, d1) = lemma_store_ld(is, c, mem, q, pk, ws, l);
        if d1.m.pc == bail_pc() {
            return (n1, d1);
        }
        lemma_var_write(c.blk, l, ws, rv);
        assert(regs_ok(d1.m));
        let (n2, d2) = lemma_store(is, d1, mem, q + 6, 2, we, l);
        lemma_then(is, c, d1, d2, mem, n1, n2);
        super::btscs::lemma_x1_then(is, c, d1, mem, n1, n2);
        if d2.m.pc != bail_pc() {
            lemma_var_write(d1.blk, l, we, x2);
            let s2 = state_step(p.insts@[k], cfg)->0;
            assert(d2.blk == c.blk.update(ws, rv).update(we, x2));
            assert(vars_enc(d2.blk, l, s2)) by {
                assert(forall|i: int| 0 <= i < l.nslots ==> s2.slots[i] == if i == 2 * g + 1 {
                    Some(x2)
                } else if i == 2 * g {
                    Some(rv)
                } else {
                    cfg.slots[i]
                });
            }
            assert(same_but_vars(d2.blk, c.blk, l));
        }
        (n1 + n2, d2)
    } else {
        (0, c)
    }
}

// ---- Frames ----

/// Where the frame region's words are: `x6` (or x16) is `b` frames'
/// words past the region's base, each a 64-bit word, with room for `b`
/// and `w` more words.
pub(crate) open spec fn fr_at(c: Bm, mem: BMem, reg: int, b: int, w: int) -> bool {
    &&& 0 <= b
    &&& c.m.x[reg] == mem.frames + 8 * b
    &&& b + w <= c.fr.len()
    &&& forall|i: int| 0 <= i < c.fr.len() ==> 0 <= #[trigger] c.fr[i] < m64()
}

/// The frame region word `[xR, #8k]` addresses, from `b` words past the
/// base, is `b + k`.
proof fn lemma_fr_word(mem: BMem, b: int, k: u32)
    requires
        0 <= b,
    ensures
        super::btsim::fr_word(mem, mem.frames + 8 * b, k) == b + k,
{
    assert((mem.frames + 8 * b - mem.frames) / 8 == b) by (nonlinear_arith)
        requires
            0 <= b,
    ;
}

/// The frame `push` writes at word `b`: the site, the position, the aux
/// word, the heap figure, then the variables from the block.
pub(crate) open spec fn push_fr(fr: Seq<int>, b: int, s: int, pos: int, aux: int, heap: int, blk: Seq<int>, nv: int) -> Seq<int> {
    Seq::new(
        fr.len(),
        |i: int|
            if i == b {
                s
            } else if i == b + 1 {
                pos
            } else if i == b + 2 {
                aux
            } else if i == b + 3 {
                heap
            } else if b + 4 <= i < b + 4 + nv {
                blk[V0 + (i - b - 4)]
            } else {
                fr[i]
            },
    )
}

/// The snapshot's words `j..nv` written over `fr` at frame word `b`.
pub(crate) open spec fn snap_fr(fr: Seq<int>, b: int, j: int, nv: int, blk: Seq<int>) -> Seq<int> {
    Seq::new(fr.len(), |i: int| if b + 4 + j <= i < b + 4 + nv { blk[V0 + (i - b - 4)] } else { fr[i] })
}

/// `str xT, [x6, #8k]` in the region.
pub(crate) proof fn lemma_s_frstr(is: Seq<Insn>, c: Bm, mem: BMem, t: u32, k: u32, b: int)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == (Insn::FrStr { t, k }),
        t < 32,
        0 <= b,
        c.m.x[6] == mem.frames + 8 * b,
    ensures
        exec_b(is, c, mem, 1) == Some(
            Bm { m: Mach { pc: c.m.pc + 1, ..c.m }, fr: c.fr.update(b + k, c.m.x[t as int]), ..c },
        ),
{
    reveal(step_b);
    reveal(super::check::step_bt);
    lemma_fr_word(mem, b, k);
    lemma_exec_b_one(is, c, mem);
}

/// `ldr xT, [x16, #8k]` in the region.
pub(crate) proof fn lemma_s_frldr(is: Seq<Insn>, c: Bm, mem: BMem, t: u32, k: u32, b: int)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == (Insn::FrLdr { t, k }),
        t < 32,
        0 <= b,
        c.m.x[16] == mem.frames + 8 * b,
        0 <= b + k < c.fr.len(),
        0 <= c.fr[b + k] < m64(),
    ensures
        exec_b(is, c, mem, 1) == Some(
            Bm { m: Mach { x: c.m.x.update(t as int, c.fr[b + k]), pc: c.m.pc + 1, ..c.m }, ..c },
        ),
{
    lemma_s(is, c, mem, Insn::FrLdr { t, k });
    reveal(super::check::step_bt);
    lemma_fr_word(mem, b, k);
    vstd::arithmetic::div_mod::lemma_small_mod(c.fr[b + k] as nat, m64() as nat);
}

/// The snapshot's words `j..nv` from `pc` ([`snap_insns`]): each variable
/// loaded into x11 and stored into the frame at x6.
pub(crate) proof fn lemma_snap(is: Seq<Insn>, c: Bm, mem: BMem, pc: int, j: int, nv: int, b: int) -> (r: (nat, Bm))
    requires
        at_code(is, pc, snap_insns(j, nv)),
        c.m.pc == pc,
        regs_ok(c.m),
        0 <= j <= nv <= super::btenc::MAX_VARS,
        fr_at(c, mem, 6, b, 4 + nv),
        V0 + nv <= c.blk.len(),
        forall|i: int| 0 <= i < c.blk.len() ==> 0 <= #[trigger] c.blk[i] < m64(),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.m.pc == pc + 2 * (nv - j),
        r.1.fr =~= snap_fr(c.fr, b, j, nv, c.blk),
        r.1.blk == c.blk,
        kept_but(r.1.m, c.m, 11, 11),
        // BT-scs: x1 is kept up to the landing (main's (A)), and nothing
        // loaded from the subject.
        super::btscs::x1_kept(is, c, mem, r.0),
        super::btscs::ld_free(is, c, mem, r.0),
    decreases nv - j,
{
    if j >= nv {
        assert(exec_b(is, c, mem, 0) == Some(c));
        return (0, c);
    }
    let a = seq![Insn::LdrBlk { t: 11, k: (V0 + j) as u32 }, Insn::FrStr { t: 11, k: (4 + j) as u32 }];
    let rest = snap_insns(j + 1, nv);
    assert(snap_insns(j, nv) == a + rest);
    lemma_at_code_split(is, pc, a, rest);
    lemma_at(is, pc, a, 0);
    lemma_at(is, pc, a, 1);
    lemma_s_ldr(is, c, mem, 11, (V0 + j) as u32);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_frstr(is, c1, mem, 11, (4 + j) as u32, b);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    assert(regs_ok(c2.m));
    assert(fr_at(c2, mem, 6, b, 4 + nv));
    let (n, d) = lemma_snap(is, c2, mem, pc + 2, j + 1, nv, b);
    lemma_then(is, c, c2, d, mem, 2, n);
    super::btscs::lemma_x1_more(is, c, mem, 1, c1);
    super::btscs::lemma_x1_then(is, c, c2, mem, 2, n);
    super::btscs::lemma_ld_one(is, c, mem);
    super::btscs::lemma_ld_more(is, c, mem, 1, c1);
    super::btscs::lemma_ld_then(is, c, c2, mem, 2, n);
    assert(d.fr =~= snap_fr(c.fr, b, j, nv, c.blk));
    ((2 + n) as nat, d)
}

/// [`snap_insns`]'s words.
pub(crate) proof fn lemma_snap_len(j: int, nv: int)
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

/// What a push needs: the frame top `b` frames' words past the region's
/// base, the limit in x7, and the region with room for it to the limit.
pub(crate) open spec fn push_pre(c: Bm, mem: BMem, l: BtLay, b: int) -> bool {
    &&& regs_ok(c.m)
    &&& fr_at(c, mem, 6, b, 0)
    &&& mem.frames <= c.m.x[6] <= c.m.x[7]
    &&& c.m.x[7] + 0x10000 < m64()
    &&& 8 * c.fr.len() >= c.m.x[7] - mem.frames
    &&& 1 <= nv(l) <= super::btenc::MAX_VARS
    &&& V0 + nv(l) <= c.blk.len()
    &&& forall|i: int| 0 <= i < c.blk.len() ==> 0 <= #[trigger] c.blk[i] < m64()
    &&& 0 <= l.fb < 0x1000
}

/// A push for site `s` at `q` ([`push_insns`]): the frame (the site, the
/// position, x14, the heap figure, the variables) at the top and the top
/// one frame on, or the bail exit when the region or the heap is full.
pub(crate) proof fn lemma_push(is: Seq<Insn>, c: Bm, mem: BMem, q: int, s: int, l: BtLay, b: int) -> (r: (nat, Bm))
    requires
        at_code(is, q, push_insns(q, s, l)),
        c.m.pc == q,
        push_pre(c, mem, l, b),
        0 <= s < 0x400,
        place(q),
        place(q + push_len(l)),
    ensures
        regs_ok(r.1.m),
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.blk == c.blk,
        r.1.m.pc == bail_pc() || ({
            &&& r.1.m.pc == q + push_len(l)
            &&& c.m.x[6] + fsb_l(l) <= c.m.x[7]
            &&& r.1.m.x[6] == c.m.x[6] + fsb_l(l)
            // BT-link S2: x16 left at the new top.
            &&& r.1.m.x[16] == r.1.m.x[6]
            &&& r.1.fr =~= push_fr(c.fr, b, s, c.m.x[2], c.m.x[14], c.m.x[13], c.blk, nv(l))
            &&& forall|i: int| 0 <= i < 32 && i != 6 && i != 11 && i != 13 && i != 16 ==> #[trigger] r.1.m.x[i] == c.m.x[i]
            &&& regs_ok(r.1.m)
        }),
        // BT-scs: x1 is kept up to the landing (main's (A)), and nothing
        // loaded from the subject.
        super::btscs::x1_kept(is, c, mem, r.0),
        r.1.m.x[1] == c.m.x[1],
        super::btscs::ld_free(is, c, mem, r.0),
{
    let t = push_insns(q, s, l);
    let fs = fsb_l(l);
    let nv = nv(l);
    let head = seq![
        Insn::AddImm { d: 16, n: 6, imm: fs as u32 },
        Insn::CmpReg { n: 16, m: 7 },
        bc(q + 2, Cond::Hi, bail_pc()),
        Insn::FrStr { t: 13, k: 3 },
        Insn::SubsX13 { imm: l.fb as u32 },
        bc(q + 5, Cond::Lo, bail_pc()),
        Insn::Movz { t: 11, imm: s as u32 },
        Insn::FrStr { t: 11, k: 0 },
        Insn::FrStr { t: 2, k: 1 },
        Insn::FrStr { t: 14, k: 2 },
    ];
    let sn = snap_insns(0, nv);
    let tl = seq![Insn::Mov { d: 6, s: 16 }];
    assert(t == head + sn + tl);
    lemma_at_code_split(is, q, head + sn, tl);
    lemma_at_code_split(is, q, head, sn);
    assert forall|j: int| 0 <= j < 10 implies is[q + j] == #[trigger] head[j] by {
        lemma_at(is, q, head, j);
    }
    reveal(super::check::step_bt);
    let x6 = c.m.x[6];
    // 0, 1, 2: room for the frame.
    lemma_s(is, c, mem, head[0]);
    vstd::arithmetic::div_mod::lemma_small_mod((x6 + fs) as nat, m64() as nat);
    let c1 = exec_b(is, c, mem, 1)->0;
    assert(c1.m.x == c.m.x.update(16, x6 + fs));
    lemma_s_cmpreg(is, c1, mem, 16, 7);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_s_bc(is, c2, mem, Cond::Hi, bail_pc());
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_then(is, c, c2, c3, mem, 2, 1);
    // BT-scs: no word of the push writes x1 or loads from the subject.
    super::btscs::lemma_x1_more(is, c, mem, 1, c1);
    super::btscs::lemma_x1_more(is, c, mem, 2, c2);
    super::btscs::lemma_ld_one(is, c, mem);
    super::btscs::lemma_ld_more(is, c, mem, 1, c1);
    super::btscs::lemma_ld_more(is, c, mem, 2, c2);
    if x6 + fs > c.m.x[7] {
        assert(c3.m.pc == bail_pc());
        return (3, c3);
    }
    // The room: the frame's words are in the region.
    assert(8 * (b + 4 + nv) == x6 + fs - mem.frames);
    assert(b + 4 + nv <= c.fr.len());
    // 3, 4, 5: the heap figure, and the frame's bytes charged.
    lemma_s_frstr(is, c3, mem, 13, 3, b);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_s(is, c4, mem, head[4]);
    let c5 = exec_b(is, c4, mem, 1)->0;
    let h = (c.m.x[13] - l.fb) % m64();
    assert(0 <= h < m64());
    assert(c5.m.x == c.m.x.update(16, x6 + fs).update(13, h));
    lemma_s_bc(is, c5, mem, Cond::Lo, bail_pc());
    let c6 = exec_b(is, c5, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    lemma_then(is, c, c4, c5, mem, 4, 1);
    lemma_then(is, c, c5, c6, mem, 5, 1);
    super::btscs::lemma_x1_more(is, c, mem, 3, c3);
    super::btscs::lemma_x1_more(is, c, mem, 4, c4);
    super::btscs::lemma_x1_more(is, c, mem, 5, c5);
    super::btscs::lemma_ld_more(is, c, mem, 3, c3);
    super::btscs::lemma_ld_more(is, c, mem, 4, c4);
    super::btscs::lemma_ld_more(is, c, mem, 5, c5);
    if c6.m.pc == bail_pc() {
        return (6, c6);
    }
    // 6 to 9: the site, the position, the aux word.
    lemma_s(is, c6, mem, head[6]);
    let c7 = exec_b(is, c6, mem, 1)->0;
    assert(c7.m.x == c6.m.x.update(11, s));
    lemma_s_frstr(is, c7, mem, 11, 0, b);
    let c8 = exec_b(is, c7, mem, 1)->0;
    lemma_s_frstr(is, c8, mem, 2, 1, b);
    let c9 = exec_b(is, c8, mem, 1)->0;
    lemma_s_frstr(is, c9, mem, 14, 2, b);
    let c10 = exec_b(is, c9, mem, 1)->0;
    lemma_then(is, c, c6, c7, mem, 6, 1);
    lemma_then(is, c, c7, c8, mem, 7, 1);
    lemma_then(is, c, c8, c9, mem, 8, 1);
    lemma_then(is, c, c9, c10, mem, 9, 1);
    assert(regs_ok(c10.m));
    assert(c10.fr == c.fr.update(b + 3, c.m.x[13]).update(b, s).update(b + 1, c.m.x[2]).update(b + 2, c.m.x[14]));
    assert(fr_at(c10, mem, 6, b, 4 + nv));
    // The snapshot, then the top.
    let (n, d) = lemma_snap(is, c10, mem, q + 10, 0, nv, b);
    lemma_then(is, c, c10, d, mem, 10, n);
    super::btscs::lemma_x1_more(is, c, mem, 6, c6);
    super::btscs::lemma_x1_more(is, c, mem, 7, c7);
    super::btscs::lemma_x1_more(is, c, mem, 8, c8);
    super::btscs::lemma_x1_more(is, c, mem, 9, c9);
    super::btscs::lemma_x1_then(is, c, c10, mem, 10, n);
    super::btscs::lemma_ld_more(is, c, mem, 6, c6);
    super::btscs::lemma_ld_more(is, c, mem, 7, c7);
    super::btscs::lemma_ld_more(is, c, mem, 8, c8);
    super::btscs::lemma_ld_more(is, c, mem, 9, c9);
    super::btscs::lemma_ld_then(is, c, c10, mem, 10, n);
    lemma_snap_len(0, nv);
    assert((head + sn).len() == 10 + 2 * nv);
    lemma_at(is, q + 10 + 2 * nv, tl, 0);
    lemma_s(is, d, mem, tl[0]);
    let e = exec_b(is, d, mem, 1)->0;
    lemma_then(is, c, d, e, mem, (10 + n) as nat, 1);
    super::btscs::lemma_x1_more(is, c, mem, (10 + n) as nat, d);
    super::btscs::lemma_ld_more(is, c, mem, (10 + n) as nat, d);
    assert(e.m.x[6] == x6 + fs);
    assert(e.m.x[16] == e.m.x[6]);
    assert(e.fr =~= push_fr(c.fr, b, s, c.m.x[2], c.m.x[14], c.m.x[13], c.blk, nv));
    assert(regs_ok(e.m));
    ((11 + n) as nat, e)
}

/// The block with the variables restored from the frame at word `b`.
pub(crate) open spec fn restore_blk(blk: Seq<int>, fr: Seq<int>, b: int, j: int, nv: int) -> Seq<int> {
    Seq::new(blk.len(), |i: int| if V0 + j <= i < V0 + nv { fr[b + 4 + (i - V0)] } else { blk[i] })
}

/// The restore's words `j..nv` from `pc` ([`restore_insns`]): each
/// variable loaded from the frame at x16 into x11 and stored into the
/// block.
proof fn lemma_restore(is: Seq<Insn>, c: Bm, mem: BMem, pc: int, j: int, nv: int, b: int) -> (r: (nat, Bm))
    requires
        at_code(is, pc, restore_insns(j, nv)),
        c.m.pc == pc,
        regs_ok(c.m),
        0 <= j <= nv <= super::btenc::MAX_VARS,
        fr_at(c, mem, 16, b, 4 + nv),
        V0 + nv <= c.blk.len(),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.m.pc == pc + 2 * (nv - j),
        r.1.blk =~= restore_blk(c.blk, c.fr, b, j, nv),
        r.1.fr == c.fr,
        kept_but(r.1.m, c.m, 11, 11),
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, c, mem, r.0),
    decreases nv - j,
{
    if j >= nv {
        assert(exec_b(is, c, mem, 0) == Some(c));
        return (0, c);
    }
    let a = seq![Insn::FrLdr { t: 11, k: (4 + j) as u32 }, Insn::StrBlk { t: 11, k: (V0 + j) as u32 }];
    let rest = restore_insns(j + 1, nv);
    assert(restore_insns(j, nv) == a + rest);
    lemma_at_code_split(is, pc, a, rest);
    lemma_at(is, pc, a, 0);
    lemma_at(is, pc, a, 1);
    lemma_s_frldr(is, c, mem, 11, (4 + j) as u32, b);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_str(is, c1, mem, 11, (V0 + j) as u32);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    assert(regs_ok(c2.m));
    let (n, d) = lemma_restore(is, c2, mem, pc + 2, j + 1, nv, b);
    lemma_then(is, c, c2, d, mem, 2, n);
    super::btscs::lemma_x1_more(is, c, mem, 1, c1);
    super::btscs::lemma_x1_then(is, c, c2, mem, 2, n);
    assert(d.blk =~= restore_blk(c.blk, c.fr, b, j, nv));
    ((2 + n) as nat, d)
}

/// The dispatch's search tree over the sites `lo..hi` from `pc`
/// ([`disp_tree`]), run: to the resume template of the site `w32(x9)`
/// when it is one of `lo..hi`, else (no compare is equal) to the miss
/// `x`.
proof fn lemma_tree_run(is: Seq<Insn>, c: Bm, mem: BMem, pc: int, lo: int, hi: int, x: int, l: BtLay) -> (r: (
    nat,
    Bm,
))
    requires
        at_code(is, pc, disp_tree(pc, lo, hi, x, l)),
        c.m.pc == pc,
        regs_ok(c.m),
        0 <= lo <= hi <= nsites(l) <= 1023,
        l.res.len() == nsites(l),
        forall|t: int| 0 <= t < nsites(l) ==> place(#[trigger] l.res[t]),
        place(pc),
        place(pc + 4 * (hi - lo)),
        place(x),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.blk == c.blk && r.1.fr == c.fr && r.1.m.x == c.m.x,
        lo <= w32(c.m.x[9]) < hi ==> r.1.m.pc == l.res[w32(c.m.x[9])],
        !(lo <= w32(c.m.x[9]) < hi) ==> r.1.m.pc == x,
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, c, mem, r.0),
    decreases hi - lo,
{
    let w = w32(c.m.x[9]);
    if hi <= lo {
        let a = seq![b_to(pc, x)];
        assert(disp_tree(pc, lo, hi, x, l) == a);
        lemma_at(is, pc, a, 0);
        lemma_s_b(is, c, mem, x);
        let c1 = exec_b(is, c, mem, 1)->0;
        assert(super::btscs::x1_kept(is, c, mem, 1));
        return (1, c1);
    }
    lemma_disp_node(is, pc, lo, hi, x, l);
    let mid = (lo + hi) / 2;
    let left = pc + 4 * (hi - mid);
    lemma_s(is, c, mem, Insn::CmpImm { n: 9, imm: mid as u32 });
    let c1 = exec_b(is, c, mem, 1)->0;
    assert(c1.m.fa == w && c1.m.fb == mid && c1.m.x == c.m.x && c1.m.pc == pc + 1);
    lemma_s_bc(is, c1, mem, Cond::Eq, l.res[mid]);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    assert(super::btscs::x1_kept(is, c, mem, 1));
    super::btscs::lemma_x1_more(is, c, mem, 1, c1);
    if w == mid {
        return (2, c2);
    }
    lemma_s_bc(is, c2, mem, Cond::Lo, left);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    super::btscs::lemma_x1_more(is, c, mem, 2, c2);
    if w < mid {
        assert(c3.m.pc == left);
        let (n, d) = lemma_tree_run(is, c3, mem, left, lo, mid, x, l);
        lemma_then(is, c, c3, d, mem, 3, n);
        super::btscs::lemma_x1_then(is, c, c3, mem, 3, n);
        ((3 + n) as nat, d)
    } else {
        assert(c3.m.pc == pc + 3);
        let (n, d) = lemma_tree_run(is, c3, mem, pc + 3, mid + 1, hi, x, l);
        lemma_then(is, c, c3, d, mem, 3, n);
        super::btscs::lemma_x1_then(is, c, c3, mem, 3, n);
        ((3 + n) as nat, d)
    }
}

/// The dispatch from `pc` ([`disp_insns`]), run: to the resume template
/// of the site `w32(x9)` when it is a site, else past the dispatch.
proof fn lemma_disp(is: Seq<Insn>, c: Bm, mem: BMem, pc: int, l: BtLay) -> (r: (nat, Bm))
    requires
        at_code(is, pc, disp_insns(pc, l)),
        c.m.pc == pc,
        regs_ok(c.m),
        nsites(l) <= 1023,
        l.res.len() == nsites(l),
        forall|t: int| 0 <= t < nsites(l) ==> place(#[trigger] l.res[t]),
        place(pc),
        place(pc + disp_len(l)),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.blk == c.blk && r.1.fr == c.fr && r.1.m.x == c.m.x,
        0 <= w32(c.m.x[9]) < nsites(l) ==> r.1.m.pc == l.res[w32(c.m.x[9])],
        !(0 <= w32(c.m.x[9]) < nsites(l)) ==> r.1.m.pc == pc + disp_len(l),
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, c, mem, r.0),
{
    if disp_is_chain(l) {
        lemma_dchain_run(is, c, mem, pc, 0, l)
    } else {
        lemma_tree_run(is, c, mem, pc, 0, nsites(l), pc + disp_len(l), l)
    }
}

/// The dispatch's chain over the sites `s..` from `pc` ([`disp_chain`]),
/// run: to the resume template of the site `w32(x9)` when it is one of
/// `s..`, else past the compares.
proof fn lemma_dchain_run(is: Seq<Insn>, c: Bm, mem: BMem, pc: int, s: int, l: BtLay) -> (r: (nat, Bm))
    requires
        at_code(is, pc, disp_chain(pc, s, l)),
        c.m.pc == pc,
        regs_ok(c.m),
        0 <= s <= nsites(l) <= 1023,
        l.res.len() == nsites(l),
        forall|t: int| 0 <= t < nsites(l) ==> place(#[trigger] l.res[t]),
        place(pc),
        place(pc + 2 * (nsites(l) - s)),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.blk == c.blk && r.1.fr == c.fr && r.1.m.x == c.m.x,
        s <= w32(c.m.x[9]) < nsites(l) ==> r.1.m.pc == l.res[w32(c.m.x[9])],
        !(s <= w32(c.m.x[9]) < nsites(l)) ==> r.1.m.pc == pc + 2 * (nsites(l) - s),
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, c, mem, r.0),
    decreases nsites(l) - s,
{
    if s >= nsites(l) {
        assert(exec_b(is, c, mem, 0) == Some(c));
        return (0, c);
    }
    let a = seq![Insn::CmpImm { n: 9, imm: s as u32 }, bc(pc + 1, Cond::Eq, l.res[s])];
    let rest = disp_chain(pc + 2, s + 1, l);
    assert(disp_chain(pc, s, l) == a + rest);
    lemma_at_code_split(is, pc, a, rest);
    lemma_at(is, pc, a, 0);
    lemma_at(is, pc, a, 1);
    lemma_s(is, c, mem, a[0]);
    let c1 = exec_b(is, c, mem, 1)->0;
    assert(c1.m.fa == w32(c.m.x[9]) && c1.m.fb == s && c1.m.x == c.m.x && c1.m.pc == pc + 1);
    lemma_s_bc(is, c1, mem, Cond::Eq, l.res[s]);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    super::btscs::lemma_x1_more(is, c, mem, 1, c1);
    if w32(c.m.x[9]) == s {
        return (2, c2);
    }
    let (n, d) = lemma_dchain_run(is, c2, mem, pc + 2, s + 1, l);
    lemma_then(is, c, c2, d, mem, 2, n);
    super::btscs::lemma_x1_then(is, c, c2, mem, 2, n);
    ((2 + n) as nat, d)
}

/// [`disp_chain`]'s words.
pub(crate) proof fn lemma_dchain_len(pc: int, s: int, l: BtLay)
    requires
        0 <= s <= nsites(l),
    ensures
        disp_chain(pc, s, l).len() == 2 * (nsites(l) - s),
    decreases nsites(l) - s,
{
    if s < nsites(l) {
        lemma_dchain_len(pc + 2, s + 1, l);
    }
}

/// The search tree's node at `pc` over `lo..hi`, not empty, in `is`: the
/// compare with the middle site, its `b.eq` and the `b.lo` to the tree
/// over `lo..mid`, the tree over `mid + 1..hi` after them, then the one
/// over `lo..mid`.
pub(crate) proof fn lemma_disp_node(is: Seq<Insn>, pc: int, lo: int, hi: int, x: int, l: BtLay)
    requires
        at_code(is, pc, disp_tree(pc, lo, hi, x, l)),
        lo < hi,
    ensures
        lo <= (lo + hi) / 2 < hi,
        pc + 3 <= pc + 4 * (hi - (lo + hi) / 2) <= pc + 4 * (hi - lo),
        is[pc] == (Insn::CmpImm { n: 9, imm: ((lo + hi) / 2) as u32 }),
        is[pc + 1] == bc(pc + 1, Cond::Eq, l.res[(lo + hi) / 2]),
        is[pc + 2] == bc(pc + 2, Cond::Lo, pc + 4 * (hi - (lo + hi) / 2)),
        at_code(is, pc + 3, disp_tree(pc + 3, (lo + hi) / 2 + 1, hi, x, l)),
        at_code(is, pc + 4 * (hi - (lo + hi) / 2), disp_tree(pc + 4 * (hi - (lo + hi) / 2), lo, (lo + hi) / 2, x, l)),
{
    let mid = (lo + hi) / 2;
    let left = pc + 4 * (hi - mid);
    let h = seq![Insn::CmpImm { n: 9, imm: mid as u32 }, bc(pc + 1, Cond::Eq, l.res[mid]), bc(pc + 2, Cond::Lo, left)];
    let rt = disp_tree(pc + 3, mid + 1, hi, x, l);
    let lt = disp_tree(left, lo, mid, x, l);
    lemma_tree_len(pc + 3, mid + 1, hi, x, l);
    assert(disp_tree(pc, lo, hi, x, l) == h + rt + lt);
    lemma_at_code_split(is, pc, h + rt, lt);
    lemma_at_code_split(is, pc, h, rt);
    lemma_at(is, pc, h, 0);
    lemma_at(is, pc, h, 1);
    lemma_at(is, pc, h, 2);
}

/// [`restore_insns`]'s words.
pub(crate) proof fn lemma_restore_len(j: int, nv: int)
    requires
        0 <= j <= nv,
    ensures
        restore_insns(j, nv).len() == 2 * (nv - j),
    decreases nv - j,
{
    if j < nv {
        lemma_restore_len(j + 1, nv);
    }
}

/// [`disp_tree`]'s words: three a site and one a miss.
pub(crate) proof fn lemma_tree_len(pc: int, lo: int, hi: int, x: int, l: BtLay)
    requires
        lo <= hi,
    ensures
        disp_tree(pc, lo, hi, x, l).len() == 4 * (hi - lo) + 1,
    decreases hi - lo,
{
    if lo < hi {
        let mid = (lo + hi) / 2;
        lemma_tree_len(pc + 3, mid + 1, hi, x, l);
        lemma_tree_len(pc + 4 * (hi - mid), lo, mid, x, l);
    }
}

/// [`disp_insns`]'s words.
pub(crate) proof fn lemma_disp_len(pc: int, l: BtLay)
    ensures
        disp_insns(pc, l).len() == disp_len(l),
        2 * nsites(l) <= disp_len(l) <= 4 * nsites(l) + 1,
{
    if disp_is_chain(l) {
        lemma_dchain_len(pc, 0, l);
    } else {
        lemma_tree_len(pc, 0, nsites(l), pc + disp_len(l), l);
    }
}

/// What the backtrack routine needs: the frame top `b` frames' words past
/// the region's base, at least 64 KiB past address 0 (`btcheck::premise`),
/// x4 the base, and the variables and resume templates in place.
pub(crate) open spec fn back_pre(c: Bm, mem: BMem, l: BtLay, b: int) -> bool {
    &&& regs_ok(c.m)
    &&& fr_at(c, mem, 6, b, 0)
    &&& c.m.x[4] == mem.frames
    &&& 0x10000 <= mem.frames
    &&& 1 <= nv(l) <= super::btenc::MAX_VARS
    &&& V0 + nv(l) <= c.blk.len()
    &&& nsites(l) <= 1023
    &&& l.res.len() == nsites(l)
    &&& forall|t: int| 0 <= t < nsites(l) ==> place(#[trigger] l.res[t])
    &&& place(l.back)
    &&& place(l.back + back_insns(l).len())
}

/// The backtrack routine's first words ([`back_insns`]): the pop's guard,
/// the top, the position bounded again, the heap figure and the aux word.
pub(crate) open spec fn back_head(l: BtLay) -> Seq<Insn> {
    let q = l.back;
    seq![
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 2, Cond::Lo, super::btsim::back_nx(l)),
        Insn::Mov { d: 6, s: 16 },
        Insn::FrLdr { t: 2, k: 1 },
        Insn::CmpX2X1,
        bc(q + 6, Cond::Hi, bail_pc()),
        Insn::FrLdr { t: 13, k: 3 },
        Insn::FrLdr { t: 14, k: 2 },
    ]
}

/// [`back_insns`] in the pieces [`lemma_back`] runs: the head, the
/// restore, the site's load, the dispatch, the bail, and the entry's stub
/// with the next start.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_back_split(l: BtLay)
    ensures
        back_insns(l) =~= back_head(l) + restore_insns(0, nv(l)) + seq![Insn::FrLdr { t: 9, k: 0 }] + disp_insns(
            l.back + 10 + 2 * nv(l),
            l,
        ) + seq![b_to(l.back + 10 + 2 * nv(l) + disp_len(l), bail_pc())] + (super::btsim::stub_insns(
            super::btsim::stub_pc(l),
            l,
        ) + next_insns(next_pc(l), l)),
{
    reveal(back_insns);
}

/// The pieces of [`lemma_back_split`] at their places in `is`, up to the
/// bail after the dispatch.
#[verifier::spinoff_prover]
proof fn lemma_back_code(is: Seq<Insn>, l: BtLay)
    requires
        at_code(is, l.back, back_insns(l)),
        nv(l) >= 0,
    ensures
        at_code(is, l.back, back_head(l)),
        at_code(is, l.back + 9, restore_insns(0, nv(l))),
        is[l.back + 9 + 2 * nv(l)] == (Insn::FrLdr { t: 9, k: 0 }),
        at_code(is, l.back + 10 + 2 * nv(l), disp_insns(l.back + 10 + 2 * nv(l), l)),
        is[l.back + 10 + 2 * nv(l) + disp_len(l)] == b_to(l.back + 10 + 2 * nv(l) + disp_len(l), bail_pc()),
        0 <= l.back + 10 + 2 * nv(l) + disp_len(l) < is.len(),
        l.back + 11 + 2 * nv(l) + disp_len(l) <= next_pc(l) <= l.back + back_insns(l).len(),
{
    lemma_back_split(l);
    let q = l.back;
    let nv = nv(l);
    let dq = q + 10 + 2 * nv;
    let head = back_head(l);
    let rs = restore_insns(0, nv);
    let ld9 = seq![Insn::FrLdr { t: 9, k: 0 }];
    let dp = disp_insns(dq, l);
    let tl = seq![b_to(dq + disp_len(l), bail_pc())];
    let nx = super::btsim::stub_insns(super::btsim::stub_pc(l), l) + next_insns(next_pc(l), l);
    lemma_restore_len(0, nv);
    lemma_disp_len(dq, l);
    lemma_at_code_split(is, q, head + rs + ld9 + dp + tl, nx);
    lemma_at_code_split(is, q, head + rs + ld9 + dp, tl);
    lemma_at_code_split(is, q, head + rs + ld9, dp);
    lemma_at_code_split(is, q, head + rs, ld9);
    lemma_at_code_split(is, q, head, rs);
    lemma_at(is, q + 9 + 2 * nv, ld9, 0);
    lemma_at(is, dq + disp_len(l), tl, 0);
}

/// The backtrack routine ([`back_insns`]): with no frame, to the no-match
/// exit; else the top frame popped (its position, aux word, heap figure
/// and variables restored) and on to its site's resume template, or the
/// bail exit for a position past the window or an unknown site.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_back(is: Seq<Insn>, c: Bm, mem: BMem, l: BtLay, b: int) -> (r: (nat, Bm))
    requires
        at_code(is, l.back, back_insns(l)),
        c.m.pc == l.back,
        back_pre(c, mem, l, b),
    ensures
        regs_ok(r.1.m),
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.fr == c.fr,
        b < 4 + nv(l) ==> r.1.m.pc == super::btsim::back_nx(l) && r.1.blk == c.blk && r.1.m.x[8] == c.m.x[8] && r.1.m.x[6] == c.m.x[6] && forall|i: int|
            0 <= i < 32 && i != 16 ==> #[trigger] r.1.m.x[i] == c.m.x[i],
        b >= 4 + nv(l) ==> r.1.m.pc == bail_pc() || ({
            let t = b - (4 + nv(l));
            &&& c.fr[t + 1] <= c.m.x[1]
            &&& w32(c.fr[t]) < nsites(l)
            &&& r.1.m.pc == l.res[w32(c.fr[t])]
            &&& r.1.m.x[6] == mem.frames + 8 * t
            &&& r.1.m.x[2] == c.fr[t + 1]
            &&& r.1.m.x[14] == c.fr[t + 2]
            &&& r.1.m.x[9] == c.fr[t]
            &&& r.1.blk =~= restore_blk(c.blk, c.fr, t, 0, nv(l))
            &&& regs_ok(r.1.m)
            &&& forall|i: int|
                0 <= i < 32 && i != 2 && i != 6 && i != 9 && i != 11 && i != 13 && i != 14 && i != 16
                    ==> #[trigger] r.1.m.x[i] == c.m.x[i]
        }),
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, c, mem, r.0),
        r.1.m.x[1] == c.m.x[1],
{
    lemma_back_code(is, l);
    let q = l.back;
    let nv = nv(l);
    let fw = 4 + nv;
    let fs = fsb_l(l);
    let dq = q + 10 + 2 * nv;
    let head = back_head(l);
    assert forall|j: int| 0 <= j < 9 implies is[q + j] == #[trigger] head[j] by {
        lemma_at(is, q, head, j);
    }
    reveal(super::check::step_bt);
    let x6 = c.m.x[6];
    // 0, 1, 2: a frame below the top?
    lemma_s(is, c, mem, head[0]);
    vstd::arithmetic::div_mod::lemma_small_mod((x6 - fs) as nat, m64() as nat);
    let c1 = exec_b(is, c, mem, 1)->0;
    assert(c1.m.x == c.m.x.update(16, x6 - fs));
    lemma_s_cmpreg(is, c1, mem, 16, 4);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_s_bc(is, c2, mem, Cond::Lo, super::btsim::back_nx(l));
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_then(is, c, c2, c3, mem, 2, 1);
    // BT-scs: no word of the routine writes x1.
    super::btscs::lemma_x1_more(is, c, mem, 1, c1);
    super::btscs::lemma_x1_more(is, c, mem, 2, c2);
    if b < fw {
        assert(x6 - fs < mem.frames);
        return (3, c3);
    }
    let t = b - fw;
    assert(x6 - fs == mem.frames + 8 * t);
    assert(fr_at(c3, mem, 16, t, fw));
    // 3 to 8: the top, the position (bounded again), the heap figure, the aux word.
    lemma_s(is, c3, mem, head[3]);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_s_frldr(is, c4, mem, 2, 1, t);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_s_cmp21(is, c5, mem);
    let c6 = exec_b(is, c5, mem, 1)->0;
    lemma_s_bc(is, c6, mem, Cond::Hi, bail_pc());
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    lemma_then(is, c, c4, c5, mem, 4, 1);
    lemma_then(is, c, c5, c6, mem, 5, 1);
    lemma_then(is, c, c6, c7, mem, 6, 1);
    super::btscs::lemma_x1_more(is, c, mem, 3, c3);
    super::btscs::lemma_x1_more(is, c, mem, 4, c4);
    super::btscs::lemma_x1_more(is, c, mem, 5, c5);
    super::btscs::lemma_x1_more(is, c, mem, 6, c6);
    if c.fr[t + 1] > c.m.x[1] {
        return (7, c7);
    }
    lemma_s_frldr(is, c7, mem, 13, 3, t);
    let c8 = exec_b(is, c7, mem, 1)->0;
    lemma_s_frldr(is, c8, mem, 14, 2, t);
    let c9 = exec_b(is, c8, mem, 1)->0;
    lemma_then(is, c, c7, c8, mem, 7, 1);
    lemma_then(is, c, c8, c9, mem, 8, 1);
    super::btscs::lemma_x1_more(is, c, mem, 7, c7);
    super::btscs::lemma_x1_more(is, c, mem, 8, c8);
    assert(regs_ok(c9.m));
    // The variables, then the site and the dispatch.
    let (n1, d1) = lemma_restore(is, c9, mem, q + 9, 0, nv, t);
    lemma_then(is, c, c9, d1, mem, 9, n1);
    super::btscs::lemma_x1_then(is, c, c9, mem, 9, n1);
    lemma_s_frldr(is, d1, mem, 9, 0, t);
    let d2 = exec_b(is, d1, mem, 1)->0;
    lemma_then(is, c, d1, d2, mem, (9 + n1) as nat, 1);
    super::btscs::lemma_x1_more(is, c, mem, (9 + n1) as nat, d1);
    assert(regs_ok(d2.m));
    let (n2, d3) = lemma_disp(is, d2, mem, dq, l);
    lemma_then(is, c, d2, d3, mem, (10 + n1) as nat, n2);
    super::btscs::lemma_x1_then(is, c, d2, mem, (10 + n1) as nat, n2);
    if w32(c.fr[t]) < nsites(l) {
        return ((10 + n1 + n2) as nat, d3);
    }
    lemma_s_b(is, d3, mem, bail_pc());
    let d4 = exec_b(is, d3, mem, 1)->0;
    lemma_then(is, c, d3, d4, mem, (10 + n1 + n2) as nat, 1);
    super::btscs::lemma_x1_more(is, c, mem, (10 + n1 + n2) as nat, d3);
    ((11 + n1 + n2) as nat, d4)
}


// ---- The next start (BT-F) ----

/// The next start ([`next_insns`]) is the backtrack routine's last part,
/// at [`next_pc`].
pub(crate) proof fn lemma_next_at(is: Seq<Insn>, l: BtLay)
    requires
        at_code(is, l.back, back_insns(l)),
        1 <= nv(l),
    ensures
        at_code(is, next_pc(l), next_insns(next_pc(l), l)),
        at_code(is, super::btsim::stub_pc(l), super::btsim::stub_insns(super::btsim::stub_pc(l), l)),
{
    reveal(back_insns);
    let q = l.back;
    let nv = nv(l);
    let fs = fsb_l(l);
    let dq = q + 10 + 2 * nv;
    let head = seq![
        Insn::SubImm { d: 16, n: 6, imm: fs as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 2, Cond::Lo, super::btsim::back_nx(l)),
        Insn::Mov { d: 6, s: 16 },
        Insn::FrLdr { t: 2, k: 1 },
        Insn::CmpX2X1,
        bc(q + 6, Cond::Hi, bail_pc()),
        Insn::FrLdr { t: 13, k: 3 },
        Insn::FrLdr { t: 14, k: 2 },
    ];
    let rs = restore_insns(0, nv);
    let ld9 = seq![Insn::FrLdr { t: 9, k: 0 }];
    let dp = disp_insns(dq, l);
    let tl = seq![b_to(dq + disp_len(l), bail_pc())];
    let nx = next_insns(next_pc(l), l);
    let sb = super::btsim::stub_insns(super::btsim::stub_pc(l), l);
    assert(back_insns(l) == head + rs + ld9 + dp + tl + sb + nx);
    lemma_restore_len(0, nv);
    lemma_disp_len(dq, l);
    lemma_at_code_split(is, q, head + rs + ld9 + dp + tl + sb, nx);
    lemma_at_code_split(is, q, head + rs + ld9 + dp + tl, sb);
    assert((head + rs + ld9 + dp + tl).len() == 11 + 2 * nv + disp_len(l));
    super::btscs::lemma_x12_stub_len(super::btsim::stub_pc(l), super::btsim::stub_to(l));
    assert(sb.len() == super::btsim::stub_len(l));
}

/// The stores [`fill_insns`]`(k0, n)` at `q`, from the `j`th on: the
/// words `k0 + j..k0 + n` get x11, nothing else changes but the place.
proof fn lemma_fill(is: Seq<Insn>, c: Bm, mem: BMem, q: int, k0: int, n: int, j: int) -> (r: (nat, Bm))
    requires
        at_code(is, q, fill_insns(k0, n)),
        0 <= j <= n,
        c.m.pc == q + j,
        0 <= k0,
        k0 + n <= 0x1000,
    ensures
        r.0 == n - j,
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.m == (Mach { pc: q + n, ..c.m }),
        r.1.fr == c.fr,
        r.1.blk == Seq::new(c.blk.len(), |i: int| if k0 + j <= i < k0 + n && i < c.blk.len() {
            c.m.x[11]
        } else {
            c.blk[i]
        }),
    decreases n - j,
{
    if j == n {
        assert(exec_b(is, c, mem, 0) == Some(c));
        assert(c.m == (Mach { pc: q + n, ..c.m }));
        assert(c.blk =~= Seq::new(c.blk.len(), |i: int| if k0 + j <= i < k0 + n && i < c.blk.len() {
            c.m.x[11]
        } else {
            c.blk[i]
        }));
        return (0, c);
    }
    lemma_at(is, q, fill_insns(k0, n), j);
    lemma_s_str(is, c, mem, 11, (k0 + j) as u32);
    let d = exec_b(is, c, mem, 1)->0;
    let (m, e) = lemma_fill(is, d, mem, q, k0, n, j + 1);
    lemma_then(is, c, d, e, mem, 1, m);
    assert(1 + m == n - j);
    assert(e.blk =~= Seq::new(c.blk.len(), |i: int| if k0 + j <= i < k0 + n && i < c.blk.len() {
        c.m.x[11]
    } else {
        c.blk[i]
    }));
    ((1 + m) as nat, e)
}

/// The block the next start leaves for the start `b`: the start in `B_AT`
/// and the match start, `blk[B_UNSET]` in the slots and `blk[B_ZERO]` in
/// the registers, and (BT-mark part 3) in a layout with the mark's words
/// `blk[B_UNSET]` in the mark.
pub(crate) open spec fn next_blk(blk: Seq<int>, l: BtLay, b: int) -> Seq<int> {
    Seq::new(blk.len(), |i: int| if i == B_AT as int || i == vstart(l) {
        b
    } else if V0 <= i < V0 + l.nslots || (l.mark && i == super::btsim::vmark(l)) {
        blk[B_UNSET as int]
    } else if V0 + l.nslots <= i < vstart(l) {
        blk[B_ZERO as int]
    } else {
        blk[i]
    })
}

/// The start the next start goes on to from the attempt's start `a`: one
/// on, or with a skip the first start from there the skip takes
/// (`btskip::skip_to`, the window's end `end` when none is).
pub(crate) open spec fn next_start(mem: BMem, l: BtLay, a: int, end: int) -> int {
    if l.skip.len() == 0 {
        a + 1
    } else {
        super::btskip::skip_to(mem, l.skip, a + 1, end)
    }
}

/// The next start `b` bails at its read ([`super::btsim::sread_insns`]):
/// a program that reads it, `b` below the window's end `end`, and its unit
/// of the bail class.
pub(crate) open spec fn sbail(mem: BMem, l: BtLay, b: int, end: int) -> bool {
    super::btsim::sreads(l) && 0 <= b < end && b < mem.subj.len() && mem.cls[mem.subj[b] as int] as int == l.ncl - 1
}

/// The calls the next start charges the attempt it goes on to: its own,
/// and with a skip its own again.
pub(crate) open spec fn next_cost(l: BtLay) -> int {
    if l.skip.len() == 0 {
        1
    } else {
        2
    }
}

/// The next start ([`next_insns`]) from `c`, `a` the start in `B_AT`:
/// with `a` at `B_HI`, the no-match exit; else with no call left, the
/// bail exit; with `a` at the window's end, the no-match exit; else on to
/// the start [`next_start`] says. With a skip, that start at the window's
/// end or past `B_HI` is the no-match exit, and no call left for it the
/// bail exit. Else the first template with the start there,
/// [`next_cost`] calls fewer, and the block [`next_blk`], nothing else
/// changed but x9, x10, x11, x15 and the flags.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_next(is: Seq<Insn>, c: Bm, mem: BMem, l: BtLay) -> (r: (nat, Bm))
    requires
        at_code(is, next_pc(l), next_insns(next_pc(l), l)),
        c.m.pc == next_pc(l),
        place(next_pc(l) + next_insns(next_pc(l), l).len()),
        regs_ok(c.m),
        2 <= l.nslots,
        0 <= l.nregs,
        nv(l) <= super::btenc::MAX_VARS,
        V0 + nv(l) <= c.blk.len(),
        forall|j: int| 0 <= j < c.blk.len() ==> 0 <= #[trigger] c.blk[j] < m64(),
        l.skip.len() > 0 || super::btsim::sreads(l) ==> {
            &&& c.m.x[1] == mem.subj.len()
            &&& mem.cls.len() == 256
            &&& forall|u: int| 0 <= u < 256 ==> (#[trigger] mem.cls[u] as int) < l.ncl
            &&& 1 <= l.ncl <= 256
        },
        l.skip.len() > 0 ==> {
            &&& l.skip.len() == l.ncl
            &&& super::btsim::vec_ok(l)
            &&& l.vec ==> mem.vk == super::btsim::vk_of(l) && mem.cls == l.cls
        },
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        regs_ok(r.1.m),
        r.1.fr == c.fr,
        l.skip.len() == 0 && r.1.m.pc == nomatch_pc() ==> r.1.blk == c.blk,
        ({
            let a = c.blk[B_AT as int];
            let hi = c.blk[B_HI as int];
            let end = c.m.x[1];
            let w = w32(c.m.x[8]);
            let b = next_start(mem, l, a, end);
            &&& a >= hi ==> r.1.m.pc == nomatch_pc()
            &&& a < hi && w < 1 ==> r.1.m.pc == bail_pc()
            &&& a < hi && w >= 1 && a >= end ==> r.1.m.pc == nomatch_pc()
            &&& a < hi && w >= 1 && a < end && l.skip.len() > 0 && (b >= end || b > hi) ==> r.1.m.pc == nomatch_pc()
            &&& a < hi && w >= 1 && a < end && l.skip.len() > 0 && b < end && b <= hi && w < 2 ==> r.1.m.pc
                == bail_pc()
            &&& a < hi && w >= 1 && a < end && sbail(mem, l, b, end) ==> r.1.m.pc == b3_pc() && r.1.blk == c.blk.update(B_AT as int, b)
            &&& a < hi && w >= next_cost(l) && a < end && (l.skip.len() == 0 || (b < end && b <= hi)) && !sbail(mem, l, b, end) ==> {
                &&& r.1.m.pc == head0_pc()
                &&& r.1.m.x[2] == b
                &&& r.1.m.x[8] == w - next_cost(l)
                &&& r.1.blk == next_blk(c.blk, l, b)
                &&& forall|i: int|
                    0 <= i < 32 && i != 2 && i != 8 && i != 9 && i != 10 && i != 11 && i != 15 ==> #[trigger] r.1.m.x[i] == c.m.x[i]
            }
        }),
{
    lemma_next_parts(is, l);
    let a = c.blk[B_AT as int];
    let (n0, c10) = lemma_next_pre(is, c, mem, l);
    if a >= c.blk[B_HI as int] || w32(c.m.x[8]) < 1 || a >= c.m.x[1] {
        return (n0, c10);
    }
    if l.skip.len() == 0 {
        let (n1, d) = lemma_next_plain(is, c10, mem, l);
        lemma_then(is, c, c10, d, mem, n0, n1);
        assert(next_blk(c10.blk, l, a + 1) == next_blk(c.blk, l, a + 1));
        return ((n0 + n1) as nat, d);
    }
    // The skip: on to the first start it takes, as the entry's stub goes.
    assert(super::btskip::skip_mem(c10, mem, l));
    let (n1, d) = lemma_entry_skip(is, c10, mem, l);
    lemma_then(is, c, c10, d, mem, n0, n1);
    ((n0 + n1) as nat, d)
}

/// [`lemma_next`] at the last start (BT-mark part 3): with the start in
/// `B_AT` at `B_HI`, the no-match exit, the block as it was, whatever
/// the skip.
pub(crate) proof fn lemma_next_hi(is: Seq<Insn>, c: Bm, mem: BMem, l: BtLay) -> (r: (nat, Bm))
    requires
        at_code(is, next_pc(l), next_insns(next_pc(l), l)),
        c.m.pc == next_pc(l),
        place(next_pc(l) + next_insns(next_pc(l), l).len()),
        regs_ok(c.m),
        V0 <= c.blk.len(),
        forall|j: int| 0 <= j < c.blk.len() ==> 0 <= #[trigger] c.blk[j] < m64(),
        l.skip.len() > 0 ==> l.skip.len() == l.ncl,
        c.blk[B_AT as int] >= c.blk[B_HI as int],
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        regs_ok(r.1.m),
        r.1.m.pc == nomatch_pc(),
        r.1.blk == c.blk,
{
    lemma_next_parts(is, l);
    lemma_next_pre(is, c, mem, l)
}

/// The next start's first ten words ([`next_insns`] at `q`): the start
/// against `B_HI`, its match call, the start against the window's end,
/// and the start one on.
pub(crate) open spec fn next_pre(q: int) -> Seq<Insn> {
    seq![
        Insn::LdrBlk { t: 11, k: B_AT },
        Insn::LdrBlk { t: 15, k: B_HI },
        Insn::CmpReg { n: 11, m: 15 },
        bc(q + 3, Cond::Hs, nomatch_pc()),
        Insn::SubsW8 { imm: 1 },
        bc(q + 5, Cond::Lo, bail_pc()),
        Insn::LdrBlk { t: 2, k: B_AT },
        Insn::CmpX2X1,
        bc(q + 8, Cond::Hs, nomatch_pc()),
        Insn::AddX2,
    ]
}

/// [`next_insns`]' parts in `is` past the first ten words
/// ([`next_pre`]) and the skip: the start's read and the set-up, with
/// the length that places them.
#[verifier::spinoff_prover]
proof fn lemma_next_parts(is: Seq<Insn>, l: BtLay)
    requires
        at_code(is, next_pc(l), next_insns(next_pc(l), l)),
        l.skip.len() > 0 ==> l.skip.len() == l.ncl,
    ensures
        ({
            let q = next_pc(l);
            let sq = q + 10;
            let rq = sq + skip_len(l);
            let tq = rq + super::btsim::sread_len(l);
            &&& at_code(is, rq, super::btsim::sread_insns(rq, l))
            &&& at_code(is, tq, start_insns(tq, l))
            &&& next_insns(q, l).len() == 10 + skip_len(l) + super::btsim::sread_len(l) + start_insns(tq, l).len()
        }),
{
    let q = next_pc(l);
    let nx = next_insns(q, l);
    let sq = q + 10;
    let rq = sq + skip_len(l);
    let pre = next_pre(q);
    let sk = skip_insns(sq, l);
    let sr = super::btsim::sread_insns(rq, l);
    let tq = rq + super::btsim::sread_len(l);
    let st = start_insns(tq, l);
    assert(nx == pre + sk + sr + st);
    if l.skip.len() > 0 {
        super::btskip::lemma_skip_len(sq, l);
    }
    assert(sk.len() == skip_len(l));
    assert(sr.len() == super::btsim::sread_len(l));
    lemma_at_code_split(is, q, pre + sk + sr, st);
    lemma_at_code_split(is, q, pre + sk, sr);
    lemma_at_code_split(is, q, pre, sk);
}

/// The next start's first ten words ([`next_pre`]) from `c`, `a` the
/// start in `B_AT`: with `a` at `B_HI`, the no-match exit; else with no
/// call left, the bail exit; with `a` at the window's end, the no-match
/// exit; else on past them with the start one on in x2 and a call fewer,
/// nothing else changed but x11, x15 and the flags.
#[verifier::spinoff_prover]
proof fn lemma_next_pre(is: Seq<Insn>, c: Bm, mem: BMem, l: BtLay) -> (r: (nat, Bm))
    requires
        at_code(is, next_pc(l), next_pre(next_pc(l))),
        c.m.pc == next_pc(l),
        place(next_pc(l) + 10),
        regs_ok(c.m),
        V0 <= c.blk.len(),
        forall|j: int| 0 <= j < c.blk.len() ==> 0 <= #[trigger] c.blk[j] < m64(),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        regs_ok(r.1.m),
        r.1.fr == c.fr,
        r.1.blk == c.blk,
        ({
            let a = c.blk[B_AT as int];
            let hi = c.blk[B_HI as int];
            let end = c.m.x[1];
            let w = w32(c.m.x[8]);
            &&& a >= hi ==> r.1.m.pc == nomatch_pc()
            &&& a < hi && w < 1 ==> r.1.m.pc == bail_pc()
            &&& a < hi && w >= 1 && a >= end ==> r.1.m.pc == nomatch_pc()
            &&& a < hi && w >= 1 && a < end ==> {
                &&& r.1.m.pc == next_pc(l) + 10
                &&& r.1.m.x[2] == a + 1
                &&& r.1.m.x[8] == w - 1
                &&& w32(r.1.m.x[8]) == w - 1
                &&& forall|i: int|
                    0 <= i < 32 && i != 2 && i != 8 && i != 11 && i != 15 ==> #[trigger] r.1.m.x[i] == c.m.x[i]
            }
        }),
{
    let q = next_pc(l);
    let pre = next_pre(q);
    assert forall|j: int| 0 <= j < 10 implies is[q + j] == #[trigger] pre[j] by {
        lemma_at(is, q, pre, j);
    }
    reveal(super::check::step_bt);
    let a = c.blk[B_AT as int];
    // 0 to 3: at the last start?
    lemma_s_ldr(is, c, mem, 11, B_AT);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_ldr(is, c1, mem, 15, B_HI);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_s_cmpreg(is, c2, mem, 11, 15);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_s_bc(is, c3, mem, Cond::Hs, nomatch_pc());
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_then(is, c, c2, c3, mem, 2, 1);
    lemma_then(is, c, c3, c4, mem, 3, 1);
    if a >= c.blk[B_HI as int] {
        return (4, c4);
    }
    // 4, 5: the next attempt's own match call.
    assert(chg_insns(q + 4, 1) == seq![Insn::SubsW8 { imm: 1 }, bc(q + 5, Cond::Lo, bail_pc())]);
    assert(at_code(is, q + 4, chg_insns(q + 4, 1))) by {
        assert(is[q + 4] == pre[4]);
        assert(is[q + 5] == pre[5]);
    }
    let (j0, c6) = lemma_charge(is, c4, mem, q + 4, 1);
    lemma_then(is, c, c4, c6, mem, 4, j0);
    if w32(c.m.x[8]) < 1 {
        return (6, c6);
    }
    // 6, 7, 8: the start back, at the window's end?
    lemma_s_ldr(is, c6, mem, 2, B_AT);
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_s_cmp21(is, c7, mem);
    let c8 = exec_b(is, c7, mem, 1)->0;
    lemma_s_bc(is, c8, mem, Cond::Hs, nomatch_pc());
    let c9 = exec_b(is, c8, mem, 1)->0;
    lemma_then(is, c, c6, c7, mem, 6, 1);
    lemma_then(is, c, c7, c8, mem, 7, 1);
    lemma_then(is, c, c8, c9, mem, 8, 1);
    if a >= c.m.x[1] {
        return (9, c9);
    }
    // 9: the start one on.
    lemma_s_add2(is, c9, mem);
    let c10 = exec_b(is, c9, mem, 1)->0;
    lemma_then(is, c, c9, c10, mem, 9, 1);
    assert(c10.m.x[2] == a + 1 && c10.m.pc == q + 10);
    vstd::arithmetic::div_mod::lemma_small_mod(c10.m.x[8] as nat, 0x1_0000_0000nat);
    assert(w32(c10.m.x[8]) == w32(c.m.x[8]) - 1);
    (10, c10)
}

/// The next start's tail with no skip, from `c` past its first ten words
/// ([`lemma_next_pre`]), the start `b` in x2 at most the window's end:
/// with the start's read ([`super::btsim::sread_insns`]) and `b` of the
/// bail class ([`sbail`]), the bail class's exit with `b` in `B_AT`; else
/// the first template with the start there and the block [`next_blk`],
/// nothing else changed but x9, x11 and the flags.
#[verifier::spinoff_prover]
proof fn lemma_next_plain(is: Seq<Insn>, c: Bm, mem: BMem, l: BtLay) -> (r: (nat, Bm))
    requires
        l.skip.len() == 0,
        at_code(is, next_pc(l) + 10, super::btsim::sread_insns(next_pc(l) + 10, l)),
        at_code(
            is,
            next_pc(l) + 10 + super::btsim::sread_len(l),
            start_insns(next_pc(l) + 10 + super::btsim::sread_len(l), l),
        ),
        0 <= next_pc(l),
        place(
            next_pc(l) + 10 + super::btsim::sread_len(l) + start_insns(
                next_pc(l) + 10 + super::btsim::sread_len(l),
                l,
            ).len(),
        ),
        c.m.pc == next_pc(l) + 10,
        regs_ok(c.m),
        0 <= c.m.x[2] <= c.m.x[1],
        2 <= l.nslots,
        0 <= l.nregs,
        nv(l) <= super::btenc::MAX_VARS,
        V0 + nv(l) <= c.blk.len(),
        forall|j: int| 0 <= j < c.blk.len() ==> 0 <= #[trigger] c.blk[j] < m64(),
        super::btsim::sreads(l) ==> {
            &&& c.m.x[1] == mem.subj.len()
            &&& mem.cls.len() == 256
            &&& forall|u: int| 0 <= u < 256 ==> (#[trigger] mem.cls[u] as int) < l.ncl
            &&& 1 <= l.ncl <= 256
        },
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        regs_ok(r.1.m),
        r.1.fr == c.fr,
        ({
            let b = c.m.x[2];
            let end = c.m.x[1];
            &&& sbail(mem, l, b, end) ==> r.1.m.pc == b3_pc() && r.1.blk == c.blk.update(B_AT as int, b)
            &&& !sbail(mem, l, b, end) ==> {
                &&& r.1.m.pc == head0_pc()
                &&& r.1.blk == next_blk(c.blk, l, b)
                &&& forall|i: int| 0 <= i < 32 && i != 9 && i != 11 ==> #[trigger] r.1.m.x[i] == c.m.x[i]
            }
        }),
{
    let rq = next_pc(l) + 10;
    let tq = rq + super::btsim::sread_len(l);
    let b = c.m.x[2];
    if super::btsim::sreads(l) {
        // The start's read: the bail class's exit, or on to the set-up.
        let (n1, c11) = lemma_sread(is, c, mem, l, rq);
        if sbail(mem, l, b, c.m.x[1]) {
            return (n1, c11);
        }
        let (n2, d) = lemma_start(is, c11, mem, l, tq);
        lemma_then(is, c, c11, d, mem, n1, n2);
        assert(next_blk(c11.blk, l, b) =~= next_blk(c.blk, l, b));
        return ((n1 + n2) as nat, d);
    }
    assert(tq == rq);
    lemma_start(is, c, mem, l, rq)
}

/// The entry's way into the next start's skip (`btsim::stub_insns`): from
/// `c` at the skip, the call's start in x2. With the start the skip stops
/// at ([`super::btskip::skip_to`] from x2), the no-match exit at the
/// window's end or past `B_HI`, the bail exit with no call left; else
/// the first template with the start there, a call fewer, and the block
/// [`next_blk`], nothing else changed but x9, x10, x11 and the flags.
pub(crate) proof fn lemma_entry_skip(is: Seq<Insn>, c: Bm, mem: BMem, l: BtLay) -> (r: (nat, Bm))
    requires
        at_code(is, next_pc(l), next_insns(next_pc(l), l)),
        c.m.pc == next_pc(l) + 10,
        place(next_pc(l) + next_insns(next_pc(l), l).len()),
        l.skip.len() > 0,
        super::btskip::skip_mem(c, mem, l),
        2 <= l.nslots,
        0 <= l.nregs,
        nv(l) <= super::btenc::MAX_VARS,
        V0 + nv(l) <= c.blk.len(),
        forall|j: int| 0 <= j < c.blk.len() ==> 0 <= #[trigger] c.blk[j] < m64(),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        regs_ok(r.1.m),
        r.1.fr == c.fr,
        ({
            let a = c.m.x[2];
            let hi = c.blk[B_HI as int];
            let end = c.m.x[1];
            let w = w32(c.m.x[8]);
            let b = super::btskip::skip_to(mem, l.skip, a, end);
            &&& b >= end || b > hi ==> r.1.m.pc == nomatch_pc()
            &&& b < end && b <= hi && w < 1 ==> r.1.m.pc == bail_pc()
            &&& b < end && b <= hi && w >= 1 ==> {
                &&& r.1.m.pc == head0_pc()
                &&& r.1.m.x[2] == b
                &&& r.1.m.x[8] == w - 1
                &&& r.1.blk == next_blk(c.blk, l, b)
                &&& forall|i: int| 0 <= i < 32 && i != 2 && i != 8 && i != 9 && i != 10 && i != 11 ==> #[trigger] r.1.m.x[i] == c.m.x[i]
            }
        }),
{
    let q = next_pc(l);
    let nx = next_insns(q, l);
    let sq = q + 10;
    let rq = sq + skip_len(l);
    let pre = seq![
        Insn::LdrBlk { t: 11, k: B_AT },
        Insn::LdrBlk { t: 15, k: B_HI },
        Insn::CmpReg { n: 11, m: 15 },
        bc(q + 3, Cond::Hs, nomatch_pc()),
        Insn::SubsW8 { imm: 1 },
        bc(q + 5, Cond::Lo, bail_pc()),
        Insn::LdrBlk { t: 2, k: B_AT },
        Insn::CmpX2X1,
        bc(q + 8, Cond::Hs, nomatch_pc()),
        Insn::AddX2,
    ];
    let sk = skip_insns(sq, l);
    let st = start_insns(rq, l);
    assert(super::btsim::sread_insns(rq, l) =~= seq![]);
    assert(nx == pre + sk + st);
    super::btskip::lemma_skip_len(sq, l);
    assert(sk.len() == skip_len(l));
    lemma_at_code_split(is, q, pre + sk, st);
    lemma_at_code_split(is, q, pre, sk);
    assert(0 <= B_HI < c.blk.len() && 0 <= c.blk[B_HI as int] < m64());
    let (n1, c11) = super::btskip::lemma_skip(is, c, mem, l, sq);
    let a = c.m.x[2];
    let b = super::btskip::skip_to(mem, l.skip, a, c.m.x[1]);
    if b >= c.m.x[1] || b > c.blk[B_HI as int] || w32(c.m.x[8]) < 1 {
        return (n1, c11);
    }
    vstd::arithmetic::div_mod::lemma_small_mod(c11.m.x[8] as nat, 0x1_0000_0000nat);
    let (n2, d) = lemma_start(is, c11, mem, l, rq);
    lemma_then(is, c, c11, d, mem, n1, n2);
    ((n1 + n2) as nat, d)
}

/// The next attempt's set-up at `q` ([`start_insns`]): the start in x2
/// stored in `B_AT` and the match start, the slots from `B_UNSET` and the
/// registers from `B_ZERO`, then the first template ([`next_blk`]),
/// nothing else changed but x11.
proof fn lemma_start(is: Seq<Insn>, c: Bm, mem: BMem, l: BtLay, q: int) -> (r: (nat, Bm))
    requires
        at_code(is, q, start_insns(q, l)),
        c.m.pc == q,
        place(q),
        place(q + start_insns(q, l).len()),
        regs_ok(c.m),
        2 <= l.nslots,
        0 <= l.nregs,
        nv(l) <= super::btenc::MAX_VARS,
        V0 + nv(l) <= c.blk.len(),
        forall|j: int| 0 <= j < c.blk.len() ==> 0 <= #[trigger] c.blk[j] < m64(),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        regs_ok(r.1.m),
        r.1.fr == c.fr,
        r.1.m.pc == head0_pc(),
        r.1.blk == next_blk(c.blk, l, c.m.x[2]),
        forall|i: int| 0 <= i < 32 && i != 11 ==> #[trigger] r.1.m.x[i] == c.m.x[i],
{
    let ns = l.nslots;
    let nr = l.nregs;
    let x2 = c.m.x[2];
    let pre = seq![
        Insn::StrBlk { t: 2, k: B_AT },
        Insn::StrBlk { t: 2, k: vstart(l) as u32 },
        Insn::LdrBlk { t: 11, k: B_UNSET },
    ];
    let mk = super::btsim::mk(l);
    let f1 = fill_insns(V0 as int, ns);
    let fm = fill_insns(super::btsim::vmark(l), mk);
    let z = seq![Insn::LdrBlk { t: 11, k: B_ZERO }];
    let f2 = fill_insns(V0 + ns, nr);
    let tl = seq![b_to(q + 4 + ns + nr + mk, head0_pc())];
    assert(start_insns(q, l) == pre + f1 + fm + z + f2 + tl);
    lemma_at_code_split(is, q, pre + f1 + fm + z + f2, tl);
    lemma_at_code_split(is, q, pre + f1 + fm + z, f2);
    lemma_at_code_split(is, q, pre + f1 + fm, z);
    lemma_at_code_split(is, q, pre + f1, fm);
    lemma_at_code_split(is, q, pre, f1);
    assert forall|j: int| 0 <= j < 3 implies is[q + j] == #[trigger] pre[j] by {
        lemma_at(is, q, pre, j);
    }
    reveal(super::check::step_bt);
    lemma_s_str(is, c, mem, 2, B_AT);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_str(is, c1, mem, 2, vstart(l) as u32);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_s_ldr(is, c2, mem, 11, B_UNSET);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_then(is, c, c2, c3, mem, 2, 1);
    // The slots, then the registers.
    let (n1, e1) = lemma_fill(is, c3, mem, q + 3, V0 as int, ns, 0);
    lemma_then(is, c, c3, e1, mem, 3, n1);
    // BT-mark part 3: the mark, unset as the slots are.
    let (nm, d1) = lemma_fill(is, e1, mem, q + 3 + ns, super::btsim::vmark(l), mk, 0);
    lemma_then(is, c, e1, d1, mem, (3 + n1) as nat, nm);
    lemma_at(is, q + 3 + ns + mk, z, 0);
    lemma_s_ldr(is, d1, mem, 11, B_ZERO);
    let d2 = exec_b(is, d1, mem, 1)->0;
    lemma_then(is, c, d1, d2, mem, (3 + n1 + nm) as nat, 1);
    let (n2, d3) = lemma_fill(is, d2, mem, q + 4 + ns + mk, V0 + ns, nr, 0);
    lemma_then(is, c, d2, d3, mem, (4 + n1 + nm) as nat, n2);
    lemma_at(is, q + 4 + ns + nr + mk, tl, 0);
    lemma_s_b(is, d3, mem, head0_pc());
    let d4 = exec_b(is, d3, mem, 1)->0;
    lemma_then(is, c, d3, d4, mem, (4 + n1 + nm + n2) as nat, 1);
    assert(d4.blk =~= next_blk(c.blk, l, x2));
    ((5 + n1 + nm + n2) as nat, d4)
}

/// The next start's read at `q` ([`super::btsim::sread_insns`]) from `c`,
/// the start `b` in x2 at most the window's end: `B_AT` gets `b`; then
/// with `b` below the end and its unit of the bail class, the bail
/// class's exit, else past the read, nothing else changed but x9 and the
/// flags.
pub(crate) proof fn lemma_sread(is: Seq<Insn>, c: Bm, mem: BMem, l: BtLay, q: int) -> (r: (nat, Bm))
    requires
        at_code(is, q, super::btsim::sread_insns(q, l)),
        super::btsim::sreads(l),
        c.m.pc == q,
        place(q),
        place(q + 7),
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        0 <= c.m.x[2] <= c.m.x[1],
        mem.cls.len() == 256,
        forall|u: int| 0 <= u < 256 ==> (#[trigger] mem.cls[u] as int) < l.ncl,
        1 <= l.ncl <= 256,
        B_AT < c.blk.len(),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        regs_ok(r.1.m),
        r.1.fr == c.fr,
        r.1.blk == c.blk.update(B_AT as int, c.m.x[2]),
        ({
            let b = c.m.x[2];
            if b < c.m.x[1] && mem.cls[mem.subj[b] as int] as int == l.ncl - 1 {
                r.1.m.pc == b3_pc()
            } else {
                &&& r.1.m.pc == q + 7
                &&& forall|i: int| 0 <= i < 32 && i != 9 ==> #[trigger] r.1.m.x[i] == c.m.x[i]
            }
        }),
{
    let t = super::btsim::sread_insns(q, l);
    assert forall|j: int| 0 <= j < 7 implies is[q + j] == #[trigger] t[j] by {
        lemma_at(is, q, t, j);
    }
    reveal(super::check::step_bt);
    let b = c.m.x[2];
    lemma_s_str(is, c, mem, 2, B_AT);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_cmp21(is, c1, mem);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_s_bc(is, c2, mem, Cond::Hs, q + 7);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_then(is, c, c2, c3, mem, 2, 1);
    if b >= c.m.x[1] {
        assert(c3.m.pc == q + 7);
        return (3, c3);
    }
    lemma_s_unit(is, c3, mem);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_s_class(is, c4, mem);
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    lemma_then(is, c, c4, c5, mem, 4, 1);
    assert(c5.m.x[9] == mem.cls[mem.subj[b] as int] as int);
    lemma_s_cmp9(is, c5, mem, (l.ncl - 1) as u32);
    let c6 = exec_b(is, c5, mem, 1)->0;
    lemma_s_bc(is, c6, mem, Cond::Eq, b3_pc());
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_then(is, c, c5, c6, mem, 5, 1);
    lemma_then(is, c, c6, c7, mem, 6, 1);
    (7, c7)
}

/// From the no-match exit a return reports status 0.
pub(crate) proof fn lemma_nomatch_ret(is: Seq<Insn>, l: BtLay, e: Bm, mem: BMem, m: nat, d: Bm)
    requires
        at_code(is, 0, prologue_insns(l)),
        e.m.pc == nomatch_pc(),
        exec_b(is, e, mem, m) == Some(d),
        regs_ok(e.m),
        0 <= d.m.pc < is.len() && is[d.m.pc] is Ret,
    ensures
        d.m.x[0] == 0,
{
    lemma_at(is, 0, prologue_insns(l), 2);
    lemma_at(is, 0, prologue_insns(l), 3);
    reveal(super::check::step_bt);
    if m == 0 {
        assert(exec_b(is, e, mem, 0) == Some(e));
    } else {
        lemma_s(is, e, mem, Insn::Movz { t: 0, imm: 0 });
        let e1 = exec_b(is, e, mem, 1)->0;
        assert(e1.m.pc == 3 && e1.m.x[0] == 0);
        lemma_exec_b_split(is, e, mem, 1, (m - 1) as nat);
        assert(1 + (m - 1) as nat == m);
        if m > 1 {
            lemma_exec_b_split(is, e1, mem, 1, (m - 2) as nat);
            lemma_exec_b_one(is, e1, mem);
            reveal(step_b);
            assert(1 + (m - 2) as nat == (m - 1) as nat);
        } else {
            assert(exec_b(is, e1, mem, 0) == Some(e1));
        }
    }
}

} // verus!
