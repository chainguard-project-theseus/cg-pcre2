//! BT-propw S2b (#2094, verus/theorems/JIT-UTF-propw.md): native
//! backtracking code for a possessive `RepeatOne` over the native view's
//! `PropWide` (`\p{Nd}*+(..)`, `^\pN{3,}+(.)`).
//!
//! - The body ([`pwr_insns`]) is `rep_start`'s possessive arm, as
//!   BT-R-rep's (`btnlrep::nlrep_insns`) is `nrep_start`'s: its first loop
//!   takes `min` items, each the lone template (`btpropw::pw_insns`)
//!   failing to the backtrack routine; its second takes at most the counts
//!   past the minimum (block word `d + 1`, `btsim::rep_data`'s `Lazy`
//!   figure), each failing to the loop's end with the position kept. The
//!   whole run is `take_run(.., rep_want)` split at `min`
//!   ([`lemma_pwr_take`]).
//! - The loops count in x14, as the item's template writes x2, x9 and
//!   x15 only (`btpropw::reach2915`).
//! - Each iteration charges one match call (`btsim::chg_insns`) before the
//!   item: the item's facts are a body's (`btcert::bd`, the credit
//!   fallen), so the loop's back edge is a back edge with the credit
//!   fallen (JS2), and the item's certificate is S2a's unchanged. The
//!   second loop's item fails forward, to the loop's end: the same
//!   certificate, over the layout with that end as its backtrack routine
//!   (`hd` facts there).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btpropw::exact;
use super::btvalidate::{BtLayout, b_to_x};
use super::op::{Op, Ops};
use crate::vm::prog::{Inst, Program, RepeatMode};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::ir::wf;

#[cfg(verus_keep_ghost)]
use super::btcert::{at_f, bd, chg_f, hd, lctx, lemma_at_f_split, lok, rep_pre};
#[cfg(verus_keep_ghost)]
use super::btcheck::{Facts, Shape};
#[cfg(verus_keep_ghost)]
use super::btnative::{
    Nx, Way, at_body, lemma_moved_vars, lemma_way_after, rel_core, run_t, way_ok,
};
#[cfg(verus_keep_ghost)]
use super::btpropw::{pw_at, pw_insns, pw_len, pw_set, reach2915};
#[cfg(verus_keep_ghost)]
use super::btrep::{lemma_rep_cont, lemma_vm_rep_cs, rep_args};
#[cfg(verus_keep_ghost)]
use super::btrep::{lemma_s_cbx, lemma_s_subimm};
#[cfg(verus_keep_ghost)]
use super::btrun::{lemma_at, lemma_s_b, lemma_s_ldr, lemma_then, place, regs_ok};
#[cfg(verus_keep_ghost)]
use super::btsim::{BMem, Bm, b_to, bail_pc, cbx, chg_insns, exec_b};
#[cfg(verus_keep_ghost)]
use super::btsim::{BtLay, bt_code, d0, data_at, rep_data};
#[cfg(verus_keep_ghost)]
use super::btwide::kept2915;
#[cfg(verus_keep_ghost)]
use super::check::{Insn, m64, w32};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
#[cfg(verus_keep_ghost)]
use crate::vm::prog::Property;
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    AttemptView, ChoiceC, Config, RepNext, moved, rep_choice, rep_local, rep_start, rep_want,
};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{local_item_spec, take_run};

verus! {

// ---- The templates ----

/// One loop at its head `h`: `cbz x14` past it when the count is spent,
/// the charge of one call, the item failing to `fail`, the count down and
/// the back edge.
#[verifier::opaque]
pub(crate) open spec fn pwr_loop(h: int, ins: Seq<bool>, n: int, set: spec_fn(u32) -> bool, fail: int) -> Seq<Insn> {
    let pl = pw_len(ins, n, set);
    seq![cbx(h, 14, false, h + pl + 5)] + chg_insns(h + 1, 1) + pw_insns(h + 3, ins, n, set, fail) + seq![
        Insn::SubImm { d: 14, n: 14, imm: 1 },
        b_to(h + pl + 4, h),
    ]
}

/// [`pwr_loop`]'s words.
pub(crate) open spec fn pwr_loop_len(ins: Seq<bool>, n: int, set: spec_fn(u32) -> bool) -> int {
    pw_len(ins, n, set) + 5
}

/// Where the second loop's head is.
pub(crate) open spec fn pwr_h2(q: int, pl: int) -> int {
    q + pl + 7
}

/// Where the run ends: the branch on.
pub(crate) open spec fn pwr_done(q: int, pl: int) -> int {
    q + 2 * pl + 12
}

/// The body's words.
pub(crate) open spec fn pwr_len(ins: Seq<bool>, n: int, set: spec_fn(u32) -> bool) -> int {
    2 * pw_len(ins, n, set) + 13
}

/// The forward template of the possessive `RepeatOne` over a `PropWide`
/// at `q` (BT-propw S2b): the minimum's count from block word `d`, the
/// loop of the minimum's items to the backtrack routine `back`, the
/// counts past it from `d + 1`, their loop to the run's end, and on to
/// `nh`.
#[verifier::opaque]
pub(crate) open spec fn pwr_insns(
    q: int,
    d: u32,
    ins: Seq<bool>,
    n: int,
    set: spec_fn(u32) -> bool,
    back: int,
    nh: int,
) -> Seq<Insn> {
    let pl = pw_len(ins, n, set);
    seq![Insn::LdrBlk { t: 14, k: d }] + pwr_loop(q + 1, ins, n, set, back) + seq![Insn::LdrBlk { t: 14, k: (d + 1) as u32 }]
        + pwr_loop(pwr_h2(q, pl), ins, n, set, pwr_done(q, pl)) + seq![b_to(pwr_done(q, pl), nh)]
}

/// [`pwr_loop`]'s parts and length.
pub(crate) proof fn lemma_pwr_loop_len(h: int, ins: Seq<bool>, n: int, set: spec_fn(u32) -> bool, fail: int)
    requires
        0 <= n,
    ensures
        pwr_loop(h, ins, n, set, fail).len() == pwr_loop_len(ins, n, set),
        chg_insns(h + 1, 1).len() == 2,
        pw_insns(h + 3, ins, n, set, fail).len() == pw_len(ins, n, set),
{
    reveal(pwr_loop);
    super::btpropw::lemma_pw_parts(h + 3, ins, n, set, fail);
}

/// [`pwr_insns`]' parts, where they are, and its length.
pub(crate) proof fn lemma_pwr_parts(
    is: Seq<Insn>,
    q: int,
    d: u32,
    ins: Seq<bool>,
    n: int,
    set: spec_fn(u32) -> bool,
    back: int,
    nh: int,
)
    requires
        0 <= n,
        at_code(is, q, pwr_insns(q, d, ins, n, set, back, nh)),
    ensures
        ({
            let pl = pw_len(ins, n, set);
            let h2 = pwr_h2(q, pl);
            let done = pwr_done(q, pl);
            &&& pwr_insns(q, d, ins, n, set, back, nh).len() == pwr_len(ins, n, set)
            &&& is[q] == (Insn::LdrBlk { t: 14, k: d })
            &&& at_code(is, q + 1, pwr_loop(q + 1, ins, n, set, back))
            &&& is[q + pl + 6] == (Insn::LdrBlk { t: 14, k: (d + 1) as u32 })
            &&& at_code(is, h2, pwr_loop(h2, ins, n, set, done))
            &&& at_code(is, done, seq![b_to(done, nh)])
            &&& q + pwr_len(ins, n, set) <= is.len()
        }),
{
    reveal(pwr_insns);
    let pl = pw_len(ins, n, set);
    let h2 = pwr_h2(q, pl);
    let done = pwr_done(q, pl);
    let a = seq![Insn::LdrBlk { t: 14, k: d }];
    let l1 = pwr_loop(q + 1, ins, n, set, back);
    let m = seq![Insn::LdrBlk { t: 14, k: (d + 1) as u32 }];
    let l2 = pwr_loop(h2, ins, n, set, done);
    let e = seq![b_to(done, nh)];
    lemma_pwr_loop_len(q + 1, ins, n, set, back);
    lemma_pwr_loop_len(h2, ins, n, set, done);
    assert(pwr_insns(q, d, ins, n, set, back, nh) == a + l1 + m + l2 + e);
    lemma_at_code_split(is, q, a + l1 + m + l2, e);
    lemma_at_code_split(is, q, a + l1 + m, l2);
    lemma_at_code_split(is, q, a + l1, m);
    lemma_at_code_split(is, q, a, l1);
    lemma_at(is, q, a, 0);
    lemma_at(is, q + 1 + l1.len(), m, 0);
}

// ---- JS3': the loop ----

/// `d` is `c` but for the position, x8 (a call charged per item, never
/// more calls than `c` had), x9, x14, x15 and the flags.
pub(crate) open spec fn kept_pwr(d: Bm, c: Bm) -> bool {
    &&& regs_ok(d.m)
    &&& forall|r: int| 0 <= r < 32 && r != 2 && r != 8 && r != 9 && r != 14 && r != 15 ==> #[trigger] d.m.x[r] == c.m.x[r]
    &&& w32(d.m.x[8]) <= w32(c.m.x[8])
    &&& d.blk == c.blk
    &&& d.fr == c.fr
}

/// The item's class set decides each unit below 0x80 as the property does.
pub(crate) open spec fn pwr_cls(ins: Seq<bool>, mem: BMem, prop: Property, negated: bool) -> bool {
    forall|u: int| 0 <= u < 0x80 ==> #[trigger] ins[mem.cls[u] as int] == crate::vm::spec_prop::prop_char(prop, negated, u as u32)
}

/// `d` is `c` but for the position, x9, x14, x15 and the flags.
pub(crate) open spec fn kept_it(d: Bm, c: Bm) -> bool {
    &&& regs_ok(d.m)
    &&& forall|r: int| 0 <= r < 32 && r != 2 && r != 9 && r != 14 && r != 15 ==> #[trigger] d.m.x[r] == c.m.x[r]
    &&& d.blk == c.blk
    &&& d.fr == c.fr
}

/// The loop's item at `h + 3`, then its count down and back edge: back to
/// `h` with the position past the character and one count fewer where the
/// item matches, else to `fail` with the position and the count kept.
#[verifier::spinoff_prover]
proof fn lemma_pwr_item(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    p: Program<u8>,
    h: int,
    ins: Seq<bool>,
    n: int,
    prop: Property,
    negated: bool,
    fail: int,
) -> (r: (nat, Bm))
    requires
        at_code(is, h, pwr_loop(h, ins, n, pw_set(prop, negated), fail)),
        c.m.pc == h + 3,
        1 <= c.m.x[14],
        super::btrun::ut_mem(c, mem, n),
        c.m.x[1] < 0x8000_0000_0000_0000,
        1 <= n <= 256,
        ins.len() == n,
        pwr_cls(ins, mem, prop, negated),
        0 <= h,
        place(h + pw_len(ins, n, pw_set(prop, negated)) + 5),
        place(fail),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        kept_it(r.1, c),
        match local_item_spec(p, mem.subj, c.m.x[2], Inst::PropWide { prop, negated }) {
            Some(e) => r.1.m.pc == h && r.1.m.x[2] == e && r.1.m.x[14] == c.m.x[14] - 1 && c.m.x[2] < e <= mem.subj.len(),
            None => r.1.m.pc == fail && r.1.m.x[2] == c.m.x[2] && r.1.m.x[14] == c.m.x[14],
        },
{
    let set = pw_set(prop, negated);
    let pl = pw_len(ins, n, set);
    let item = Inst::PropWide { prop, negated };
    let s = mem.subj;
    let x2 = c.m.x[2];
    let a = seq![cbx(h, 14, false, h + pl + 5)];
    let ch = chg_insns(h + 1, 1);
    let u = pw_insns(h + 3, ins, n, set, fail);
    let z = seq![Insn::SubImm { d: 14, n: 14, imm: 1 }, b_to(h + pl + 4, h)];
    lemma_pwr_loop_len(h, ins, n, set, fail);
    reveal(pwr_loop);
    assert(pwr_loop(h, ins, n, set, fail) == a + ch + u + z);
    lemma_at_code_split(is, h, a + ch + u, z);
    lemma_at_code_split(is, h, a + ch, u);
    assert(0 <= c.m.x[2]) by {
        assert(regs_ok(c.m));
    }
    super::btpropw::lemma_pw_run(is, c, mem, h + 3, ins, n, set, fail);
    super::btpropw::lemma_pw_at_step(p, ins, mem, x2, prop, negated);
    crate::vm::spec_propw::lemma_propw_moves(p, s, x2, item);
    match local_item_spec(p, s, x2, item) {
        None => {
            let k = choose|k: nat|
                #[trigger] exec_b(is, c, mem, k) matches Some(d) && k >= 1 && d.m.pc == fail && d.m.x[2] == x2 && kept2915(d, c);
            let d = exec_b(is, c, mem, k)->0;
            (k, d)
        },
        Some(e) => {
            let k = choose|k: nat|
                #[trigger] exec_b(is, c, mem, k) matches Some(d) && k >= 1 && d.m.pc == h + 3 + pl && d.m.x[2] == e && kept2915(d, c);
            let d = exec_b(is, c, mem, k)->0;
            lemma_at(is, h + 3 + pl, z, 0);
            assert(d.m.x[14] == c.m.x[14]);
            assert(d.m.x[14] < m64()) by {
                assert(regs_ok(d.m));
            }
            lemma_s_subimm(is, d, mem, 14, 14, 1);
            let d1 = exec_b(is, d, mem, 1)->0;
            lemma_at(is, h + 3 + pl, z, 1);
            lemma_s_b(is, d1, mem, h);
            let d2 = exec_b(is, d1, mem, 1)->0;
            lemma_then(is, c, d, d1, mem, k, 1);
            lemma_then(is, c, d1, d2, mem, k + 1, 1);
            assert(kept_it(d2, c));
            ((k + 2) as nat, d2)
        },
    }
}

/// The loop's first words: the test of the count and the charge.
proof fn lemma_pwr_loop_head(is: Seq<Insn>, h: int, ins: Seq<bool>, n: int, set: spec_fn(u32) -> bool, fail: int)
    requires
        0 <= n,
        at_code(is, h, pwr_loop(h, ins, n, set, fail)),
    ensures
        is[h] == cbx(h, 14, false, h + pw_len(ins, n, set) + 5),
        0 <= h < is.len(),
        at_code(is, h + 1, chg_insns(h + 1, 1)),
{
    let pl = pw_len(ins, n, set);
    let a = seq![cbx(h, 14, false, h + pl + 5)];
    let ch = chg_insns(h + 1, 1);
    let u = pw_insns(h + 3, ins, n, set, fail);
    let z = seq![Insn::SubImm { d: 14, n: 14, imm: 1 }, b_to(h + pl + 4, h)];
    lemma_pwr_loop_len(h, ins, n, set, fail);
    reveal(pwr_loop);
    assert(pwr_loop(h, ins, n, set, fail) == a + ch + u + z);
    lemma_at_code_split(is, h, a + ch + u, z);
    lemma_at_code_split(is, h, a + ch, u);
    lemma_at_code_split(is, h, a, ch);
    lemma_at(is, h, a, 0);
}

/// The loop at `h` ([`pwr_loop`]), the count `w` in x14: the item's run of
/// at most `w` from the position (`take_run`), to the loop's end when it
/// took `w`, else to `fail`, with the position at the run's end and x14
/// the counts left; or the bail exit, out of calls.
pub(crate) proof fn lemma_pwr_loop_run(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    p: Program<u8>,
    h: int,
    ins: Seq<bool>,
    n: int,
    prop: Property,
    negated: bool,
    fail: int,
    w: nat,
) -> (r: (nat, Bm))
    requires
        at_code(is, h, pwr_loop(h, ins, n, pw_set(prop, negated), fail)),
        c.m.pc == h,
        c.m.x[14] == w,
        super::btrun::ut_mem(c, mem, n),
        c.m.x[1] < 0x8000_0000_0000_0000,
        1 <= n <= 256,
        ins.len() == n,
        pwr_cls(ins, mem, prop, negated),
        0 <= h,
        place(h + pw_len(ins, n, pw_set(prop, negated)) + 5),
        place(fail),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        (r.1.m.pc == bail_pc() && regs_ok(r.1.m)) || ({
            let t = take_run(p, mem.subj, Inst::PropWide { prop, negated }, c.m.x[2], w);
            &&& kept_pwr(r.1, c)
            &&& r.1.m.x[2] == t.1
            &&& r.1.m.x[14] == w - t.0
            &&& r.1.m.pc == if t.0 == w {
                h + pw_len(ins, n, pw_set(prop, negated)) + 5
            } else {
                fail
            }
        }),
    decreases w,
{
    let set = pw_set(prop, negated);
    let pl = pw_len(ins, n, set);
    let out = h + pl + 5;
    let item = Inst::PropWide { prop, negated };
    let s = mem.subj;
    let x2 = c.m.x[2];
    lemma_pwr_loop_head(is, h, ins, n, set, fail);
    lemma_s_cbx(is, c, mem, 14, false, out);
    let c1 = exec_b(is, c, mem, 1)->0;
    reveal_with_fuel(take_run, 2);
    if w == 0 {
        assert(kept_pwr(c1, c));
        return (1, c1);
    }
    let (j1, c2) = super::btrun::lemma_charge(is, c1, mem, h + 1, 1);
    lemma_then(is, c, c1, c2, mem, 1, j1);
    if w32(c1.m.x[8]) < 1 {
        assert(c2.m.pc == bail_pc());
        return ((1 + j1) as nat, c2);
    }
    assert(w32(c2.m.x[8]) == w32(c.m.x[8]) - 1) by {
        vstd::arithmetic::div_mod::lemma_small_mod(c2.m.x[8] as nat, 0x1_0000_0000nat);
    }
    assert(super::btrun::ut_mem(c2, mem, n));
    let (k, d2) = lemma_pwr_item(is, c2, mem, p, h, ins, n, prop, negated, fail);
    lemma_then(is, c, c2, d2, mem, (1 + j1) as nat, k);
    let j2 = (1 + j1 + k) as nat;
    match local_item_spec(p, s, x2, item) {
        None => {
            assert(take_run(p, s, item, x2, w) == (0nat, x2));
            assert(kept_pwr(d2, c));
            (j2, d2)
        },
        Some(e) => {
            assert(super::btrun::ut_mem(d2, mem, n));
            let (j3, f2) = lemma_pwr_loop_run(is, d2, mem, p, h, ins, n, prop, negated, fail, (w - 1) as nat);
            lemma_then(is, c, d2, f2, mem, j2, j3);
            if f2.m.pc == bail_pc() && regs_ok(f2.m) {
                return ((j2 + j3) as nat, f2);
            }
            let tr = take_run(p, s, item, e, (w - 1) as nat);
            assert(take_run(p, s, item, x2, w) == ((tr.0 + 1) as nat, tr.1));
            assert(kept_pwr(f2, d2));
            assert(kept_it(d2, c2));
            assert(super::btrun::kept_but(c2.m, c1.m, 8, 8));
            assert forall|r: int| 0 <= r < 32 && r != 2 && r != 8 && r != 9 && r != 14 && r != 15 implies #[trigger] f2.m.x[r]
                == c.m.x[r] by {
                assert(f2.m.x[r] == d2.m.x[r]);
                assert(d2.m.x[r] == c2.m.x[r]);
                assert(c2.m.x[r] == c1.m.x[r]);
            }
            assert(w32(d2.m.x[8]) == w32(c2.m.x[8]));
            assert(kept_pwr(f2, c));
            ((j2 + j3) as nat, f2)
        },
    }
}

// ---- JS3': the run in two parts ----

/// A run of `m + r` that took its first `m` is the run of `r` from where
/// those end; one that did not is the run of `m`.
proof fn lemma_tk_split(p: Program<u8>, s: Seq<u8>, item: Inst, pos: int, m: nat, r: nat)
    requires
        item is PropWide,
    ensures
        ({
            let a = take_run(p, s, item, pos, m);
            let b = take_run(p, s, item, a.1, r);
            &&& a.0 <= m
            &&& a.0 == m ==> take_run(p, s, item, pos, m + r) == ((m + b.0) as nat, b.1)
            &&& a.0 < m ==> take_run(p, s, item, pos, m + r) == a
        }),
    decreases m,
{
    reveal_with_fuel(take_run, 2);
    if m > 0 {
        match local_item_spec(p, s, pos, item) {
            Some(e) => {
                lemma_tk_split(p, s, item, e, (m - 1) as nat, r);
                assert((m - 1 + r) as nat == (m + r - 1) as nat);
            },
            None => {},
        }
    }
}

/// A run from `x` ends by the window's end, past `x` by at least its
/// count, so it takes fewer than any want beyond the units left.
proof fn lemma_tk_bounds(p: Program<u8>, s: Seq<u8>, item: Inst, x: int, a: nat)
    requires
        item is PropWide,
        0 <= x <= s.len(),
    ensures
        x + take_run(p, s, item, x, a).0 <= take_run(p, s, item, x, a).1 <= s.len(),
        take_run(p, s, item, x, a).0 <= a,
    decreases a,
{
    reveal_with_fuel(take_run, 2);
    if a > 0 {
        crate::vm::spec_propw::lemma_propw_moves(p, s, x, item);
        match local_item_spec(p, s, x, item) {
            Some(e) => lemma_tk_bounds(p, s, item, e, (a - 1) as nat),
            None => {},
        }
    }
}

/// Two runs that want more than the units left from `x` are the same run.
proof fn lemma_tk_long(p: Program<u8>, s: Seq<u8>, item: Inst, x: int, a: nat, b: nat)
    requires
        item is PropWide,
        0 <= x <= s.len(),
        s.len() - x < a,
        s.len() - x < b,
    ensures
        take_run(p, s, item, x, a) == take_run(p, s, item, x, b),
    decreases a,
{
    reveal_with_fuel(take_run, 2);
    crate::vm::spec_propw::lemma_propw_moves(p, s, x, item);
    match local_item_spec(p, s, x, item) {
        Some(e) => lemma_tk_long(p, s, item, e, (a - 1) as nat, (b - 1) as nat),
        None => {},
    }
}

/// `rep_start`'s possessive run in the body's two parts: the minimum's
/// run `a` falls short exactly when the whole run does, and else the run
/// of the counts past the minimum (block word `d + 1`, `rep_data`'s
/// `Lazy` figure) from where `a` ends ends where the whole run does (an
/// unbounded repeat's `u64::MAX` and `usize::MAX - min` both outrun the
/// window).
proof fn lemma_pwr_take(p: Program<u8>, s: Seq<u8>, item: Inst, pos: int, min: u32, max: u32)
    requires
        item is PropWide,
        min <= max,
        0 <= pos <= s.len(),
        s.len() < 0x8000_0000_0000_0000,
        s.len() < usize::MAX,
    ensures
        ({
            let a = take_run(p, s, item, pos, min as nat);
            let want = crate::vm::spec::rep_want(min, max, crate::vm::prog::RepeatMode::Possessive);
            let run = take_run(p, s, item, pos, want);
            &&& a.0 <= min
            &&& (a.0 < min) == (run.0 < min)
            &&& pos <= a.1 <= s.len()
            &&& pos <= run.1 <= s.len()
            &&& a.0 == min ==> take_run(
                p,
                s,
                item,
                a.1,
                super::btsim::rep_data(min, max, crate::vm::prog::RepeatMode::Lazy) as nat,
            ).1 == run.1
        }),
{
    let want = crate::vm::spec::rep_want(min, max, crate::vm::prog::RepeatMode::Possessive);
    let a = take_run(p, s, item, pos, min as nat);
    let w2 = super::btsim::rep_data(min, max, crate::vm::prog::RepeatMode::Lazy);
    lemma_tk_bounds(p, s, item, pos, min as nat);
    lemma_tk_bounds(p, s, item, pos, want);
    assert(min <= want);
    let r = (want - min) as nat;
    lemma_tk_split(p, s, item, pos, min as nat, r);
    assert(min as nat + r == want);
    lemma_tk_bounds(p, s, item, a.1, r);
    if a.0 == min && max == u32::MAX {
        assert(a.1 >= pos + min);
        lemma_tk_long(p, s, item, a.1, r, w2 as nat);
    }
}

// ---- JS3': the body ----

/// The body's run at `q` up to its branch on: the minimum from block word
/// `d`, its loop (`take_run` of `min`), short of it to `back`; else the
/// counts past it from `d + 1` and their loop from where the minimum
/// ended, to the run's end `done` either way; or the bail exit, out of
/// calls.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_pwr_run(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    p: Program<u8>,
    q: int,
    d: u32,
    ins: Seq<bool>,
    n: int,
    prop: Property,
    negated: bool,
    back: int,
    nh: int,
    min: u32,
    w2: int,
) -> (r: (nat, Bm))
    requires
        at_code(is, q, pwr_insns(q, d, ins, n, pw_set(prop, negated), back, nh)),
        c.m.pc == q,
        super::btrun::ut_mem(c, mem, n),
        c.m.x[1] < 0x8000_0000_0000_0000,
        1 <= n <= 256,
        ins.len() == n,
        pwr_cls(ins, mem, prop, negated),
        0 <= q,
        place(q + pwr_len(ins, n, pw_set(prop, negated))),
        place(back),
        (d as int) + 1 < c.blk.len(),
        d < 0x1000,
        c.blk[d as int] == min as int,
        c.blk[d as int + 1] == w2,
        0 <= w2 < m64(),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        (r.1.m.pc == bail_pc() && regs_ok(r.1.m)) || ({
            let item = Inst::PropWide { prop, negated };
            let a = take_run(p, mem.subj, item, c.m.x[2], min as nat);
            &&& kept_pwr(r.1, c)
            &&& r.1.m.pc == if a.0 < min {
                back
            } else {
                pwr_done(q, pw_len(ins, n, pw_set(prop, negated)))
            }
            &&& a.0 == min ==> r.1.m.x[2] == take_run(p, mem.subj, item, a.1, w2 as nat).1
        }),
{
    let set = pw_set(prop, negated);
    let pl = pw_len(ins, n, set);
    let h2 = pwr_h2(q, pl);
    let done = pwr_done(q, pl);
    let item = Inst::PropWide { prop, negated };
    let s = mem.subj;
    let pos = c.m.x[2];
    lemma_pwr_parts(is, q, d, ins, n, set, back, nh);
    lemma_s_ldr(is, c, mem, 14, d);
    let c1 = exec_b(is, c, mem, 1)->0;
    let (j1, c2) = lemma_pwr_loop_run(is, c1, mem, p, q + 1, ins, n, prop, negated, back, min as nat);
    lemma_then(is, c, c1, c2, mem, 1, j1);
    if c2.m.pc == bail_pc() && regs_ok(c2.m) {
        return ((1 + j1) as nat, c2);
    }
    let a = take_run(p, s, item, pos, min as nat);
    if a.0 < min {
        assert(kept_pwr(c2, c));
        return ((1 + j1) as nat, c2);
    }
    assert(c2.m.pc == q + pl + 6);
    assert((d + 1) as u32 as int == d as int + 1);
    lemma_s_ldr(is, c2, mem, 14, (d + 1) as u32);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, (1 + j1) as nat, 1);
    lemma_tk_bounds(p, s, item, pos, min as nat);
    assert(super::btrun::ut_mem(c3, mem, n));
    let (j2, c4) = lemma_pwr_loop_run(is, c3, mem, p, h2, ins, n, prop, negated, done, w2 as nat);
    lemma_then(is, c, c3, c4, mem, (2 + j1) as nat, j2);
    if c4.m.pc == bail_pc() && regs_ok(c4.m) {
        return ((2 + j1 + j2) as nat, c4);
    }
    assert(kept_pwr(c4, c));
    ((2 + j1 + j2) as nat, c4)
}

// ---- JS3': the premise ----

/// The `RepeatOne` at `k` is a possessive one over a `PropWide`: the
/// dispatch's arm (BT-propw S2b).
pub(crate) open spec fn pwrep_at(p: Program<u8>, k: int) -> bool {
    &&& p.insts@[k] matches Inst::RepeatOne { mode, .. } && mode == RepeatMode::Possessive
    &&& p.insts@[k + 1] is PropWide
}

/// The property and its sense of the item of the `RepeatOne` at `k`.
pub(crate) open spec fn pwrep_set(p: Program<u8>, k: int) -> spec_fn(u32) -> bool {
    pw_set(p.insts@[k + 1]->PropWide_prop, p.insts@[k + 1]->PropWide_negated)
}

/// `btsim::inst_ok` of a possessive `RepeatOne` over a `PropWide` at `k`:
/// the minimum at most the maximum, its data words (the minimum, and
/// `rep_data`'s `Lazy` figure of the counts past it), no site, and the
/// item's own `inst_ok` arm (`btpropw::pw_ok`: its class set and size).
pub(crate) open spec fn pwrep_ok(p: Program<u8>, l: BtLay, k: int) -> bool {
    let (min, max, mode) = rep_args(p.insts@[k]);
    &&& min <= max
    &&& data_at(l, l.dw[k], min as int)
    &&& data_at(l, l.dw[k] + 1, rep_data(min, max, RepeatMode::Lazy))
    &&& l.site[k] == -1
    &&& !super::btutf::lazy_cut(p)
    &&& super::btpropw::pw_ok(p, l, k + 1)
    &&& pwr_len(l.ins[k + 1][0], l.ncl, pwrep_set(p, k)) + 2 <= 0x10000
}

/// The body of the possessive `RepeatOne` over a `PropWide` at `k` at `q`
/// (`btsim::body_insns`' arm).
pub(crate) open spec fn pwrep_body(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    pwr_insns(q, l.dw[k] as u32, l.ins[k + 1][0], l.ncl, pwrep_set(p, k), l.back, l.heads[k + 2])
}

/// What the dispatch gives of the possessive `RepeatOne` over a
/// `PropWide` at `k` from `bt_code`: [`pwrep_ok`], the body past its
/// head's charge, and the head after its item charging.
pub(crate) open spec fn pwrep_code(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int) -> bool {
    let q = l.heads[k] + super::btsim::chg_len(l.chg[k]);
    &&& 0 <= k
    &&& k + 2 < p.insts@.len()
    &&& pwrep_at(p, k)
    &&& pwrep_ok(p, l, k)
    &&& l.chg[k + 2] > 0
    &&& at_code(is, q, pwrep_body(p, l, k, q))
}

/// `btsim::inst_ok` of a possessive `RepeatOne` over a `PropWide`:
/// [`pwrep_ok`], revealed here alone.
pub(crate) proof fn lemma_pwrep_ok_of(p: Program<u8>, l: BtLay, k: int)
    requires
        super::btsim::inst_ok(p, l, k),
        pwrep_at(p, k),
    ensures
        pwrep_ok(p, l, k),
        k + 2 < p.insts@.len(),
{
    reveal(super::btsim::inst_ok);
}

/// [`pwrep_at`] and [`pwrep_ok`] read only the instructions and the
/// options of the program (so not its mode: `btsim::lemma_inst_nonutf_o`).
pub(crate) proof fn lemma_pwrep_nonutf(p: Program<u8>, l: BtLay, k: int)
    ensures
        pwrep_at(p, k) == pwrep_at(super::btsim::nonutf(p), k),
        pwrep_ok(p, l, k) == pwrep_ok(super::btsim::nonutf(p), l, k),
{
    let q = super::btsim::nonutf(p);
    super::btpropw::lemma_pw_body_same(p, q, l, k + 1);
    assert(pwrep_set(p, k) == pwrep_set(q, k));
}

/// [`pwrep_code`] of a possessive `RepeatOne` over a `PropWide` from
/// `bt_code`.
pub(crate) proof fn lemma_pwrep_code(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int)
    requires
        bt_code(is, p, l),
        0 <= k < p.insts@.len(),
        pwrep_at(p, k),
    ensures
        pwrep_code(is, p, l, k),
{
    assert(super::btsim::inst_ok(p, l, k));
    lemma_pwrep_ok_of(p, l, k);
    super::btnative::lemma_body_code(is, p, l, k);
    super::btnative::lemma_charges(p, l, k);
    assert(super::btsim::goes_to(p.insts@[k], k, k + 2));
}

// ---- JS3': the step ----

/// `run_t`'s step at a `RepeatOne` the spec covers: `rep_start`'s
/// (`btrep::lemma_vm_rep`'s statement).
proof fn lemma_vm_rep(p: Program<u8>, l: BtLay, v: AttemptView<u8>, mem: BMem, cfg: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is RepeatOne,
        rep_local(p, cfg.pc),
    ensures
        ({
            let (min, max, mode) = rep_args(p.insts@[cfg.pc]);
            run_t(p, l, v, mem, cfg, st, f) == super::btnative::rep_t(
                p,
                l,
                v,
                mem,
                cfg,
                rep_start(p, v.s, cfg.pc, cfg.pos, min, max, mode),
                st,
                (f - 1) as nat,
            )
        }),
{
    crate::vm::nlrep::lemma_local_not_nl(p, cfg.pc);
    reveal_with_fuel(crate::vm::spec_csm::vm_run_csm, 1);
    reveal_with_fuel(crate::vm::spec_csm::vm_back_csm, 1);
    reveal_with_fuel(crate::vm::spec_csm::vm_rep_csm, 1);
}

/// The body of a possessive `RepeatOne` over a `PropWide` (past its
/// head's charge) steps as `vm_run_cs` does (JS3'): `rep_start`'s run,
/// short of the minimum to the backtrack routine, else on after the item
/// at the run's end with no frame; or the bail exit, out of calls.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_pw_rep_go(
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
        pwrep_code(is, p, l, cfg.pc),
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
{
    hide(super::btnative::stack_enc);
    hide(super::btnative::rel_core);
    hide(super::btsim::bt_code_u);
    let k = cfg.pc;
    let pos = cfg.pos;
    let s = v.s;
    let (min, max, mode) = rep_args(p.insts@[k]);
    let item = p.insts@[k + 1];
    let w2 = rep_data(min, max, RepeatMode::Lazy);
    let (j0, c1) = lemma_pwr_body(is, mem, p, l, v, c, cfg, st, f);
    if c1.m.pc == bail_pc() && regs_ok(c1.m) {
        return Way { j: j0, e: c1, nx: Nx::Bail };
    }
    lemma_core_pwr(c, c1, mem, p, l, v, st);
    let f1 = (f - 1) as nat;
    let t = run_t(p, l, v, mem, cfg, st, f);
    lemma_pwr_spec(p, l, v, mem, cfg, st, f);
    let a = take_run(p, s, item, pos, min as nat);
    if a.0 < min {
        return Way { j: j0, e: c1, nx: Nx::Back(st, f1) };
    }
    let e = take_run(p, s, item, a.1, w2 as nat).1;
    let cfg2 = moved(cfg, k + 2, e);
    lemma_moved_vars(c.blk, l, cfg, k + 2, e);
    let w3 = lemma_rep_cont(is, mem, p, l, v, c1, st, k, cfg2, f1);
    lemma_way_after(is, mem, p, l, v, c, c1, j0, w3, t)
}

/// The spec's step at a possessive `RepeatOne` over a `PropWide`: short of
/// the minimum, backtracking; else on after the item at the end of the run
/// of the counts past the minimum from where it ended, with no frame.
#[verifier::spinoff_prover]
proof fn lemma_pwr_spec(p: Program<u8>, l: BtLay, v: AttemptView<u8>, mem: BMem, cfg: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= cfg.pc < 0x1000,
        cfg.pc + 2 < p.insts@.len(),
        pwrep_at(p, cfg.pc),
        crate::vm::unicode::operand_ok(p.insts@[cfg.pc + 1]->PropWide_prop),
        rep_args(p.insts@[cfg.pc]).0 <= rep_args(p.insts@[cfg.pc]).1,
        0 <= cfg.pos <= v.s.len(),
        v.s.len() < 0x8000_0000_0000_0000,
        v.s.len() < usize::MAX,
    ensures
        ({
            let (min, max, mode) = rep_args(p.insts@[cfg.pc]);
            let item = p.insts@[cfg.pc + 1];
            let a = take_run(p, v.s, item, cfg.pos, min as nat);
            let e = take_run(p, v.s, item, a.1, rep_data(min, max, RepeatMode::Lazy) as nat).1;
            &&& a.0 <= min
            &&& a.0 < min ==> run_t(p, l, v, mem, cfg, st, f) == super::btnative::back_t(p, l, v, mem, st, (f - 1) as nat)
            &&& a.0 == min ==> run_t(p, l, v, mem, cfg, st, f) == run_t(p, l, v, mem, moved(cfg, cfg.pc + 2, e), st, (f - 1) as nat)
            &&& a.0 == min ==> cfg.pos <= e <= v.s.len()
            &&& !super::btutf::lazy_cut(p) && a.0 < min ==> super::btutf::reads_ascii(p, v, cfg, st, f)
                == super::btutf::reads_back(p, v, st, (f - 1) as nat)
            &&& !super::btutf::lazy_cut(p) && a.0 == min ==> super::btutf::reads_ascii(p, v, cfg, st, f)
                == super::btutf::reads_ascii(p, v, moved(cfg, cfg.pc + 2, e), st, (f - 1) as nat)
        }),
{
    let k = cfg.pc;
    let pos = cfg.pos;
    let s = v.s;
    let (min, max, mode) = rep_args(p.insts@[k]);
    let item = p.insts@[k + 1];
    let f1 = (f - 1) as nat;
    crate::vm::spec::lemma_rep_local_is(p, k);
    reveal(crate::vm::spec_propw::propw_local);
    reveal(crate::vm::spec_prop::prop_ok);
    assert(crate::vm::spec_propw::propw_local(item));
    assert(crate::vm::spec::local_item(item));
    assert(crate::vm::spec::moves(p, item));
    assert(k + 2 <= usize::MAX);
    assert(p.insts@[k] is RepeatOne);
    assert(rep_local(p, k));
    lemma_vm_rep(p, l, v, mem, cfg, st, f);
    lemma_pwr_take(p, s, item, pos, min, max);
    reveal(crate::vm::spec::rep_quick_fail);
    reveal(crate::vm::spec::any_unit_spec);
    assert(!crate::vm::spec::rep_quick_fail(p, s, pos, min, item));
    let r = rep_start(p, s, k, pos, min, max, mode);
    lemma_vm_rep_cs(p, l, v, mem, cfg, r, st, f1);
    assert(p.insts@[k] == (Inst::RepeatOne { min, max, mode }));
    super::btutf::lemma_reads_rep(p, v, cfg, st, f, min, max, mode);
    super::btutf::lemma_reads_rep_c(p, v, cfg, r, st, f1);
    assert(super::btutf::pwrep_free(p, k));
    let a = take_run(p, s, item, pos, min as nat);
    if a.0 < min {
        assert(r == RepNext::Fail);
    } else {
        let run = take_run(p, s, item, pos, rep_want(min, max, mode));
        let ch = rep_choice(k, run.1, a.1, min, max, mode);
        assert(r == RepNext::Go(run.1, ch));
        assert(ch is None);
        assert(crate::vm::spec::push_lift(st, ch, cfg) == st);
    }
}

/// The body's run from [`at_body`]: [`lemma_pwr_run`] with its premises
/// from [`pwrep_code`] and the relation, which its end keeps.
#[verifier::spinoff_prover]
proof fn lemma_pwr_body(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
) -> (r: (nat, Bm))
    requires
        bt_code(is, p, l),
        at_body(c, mem, p, l, v, cfg, st, f),
        pwrep_code(is, p, l, cfg.pc),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        crate::vm::unicode::operand_ok(p.insts@[cfg.pc + 1]->PropWide_prop),
        rep_args(p.insts@[cfg.pc]).0 <= rep_args(p.insts@[cfg.pc]).1,
        v.s.len() < 0x8000_0000_0000_0000,
        v.s.len() < usize::MAX,
        cfg.pc < 0x1000,
        1 <= l.pre[cfg.pc],
        (r.1.m.pc == bail_pc() && regs_ok(r.1.m)) || ({
            let (min, max, mode) = rep_args(p.insts@[cfg.pc]);
            let item = p.insts@[cfg.pc + 1];
            let a = take_run(p, v.s, item, cfg.pos, min as nat);
            &&& kept_pwr(r.1, c)
            &&& a.0 < min ==> r.1.m.pc == l.back
            &&& a.0 == min ==> r.1.m.x[2] == take_run(p, v.s, item, a.1, rep_data(min, max, RepeatMode::Lazy) as nat).1
                && at_code(is, r.1.m.pc, seq![b_to(r.1.m.pc, l.heads[cfg.pc + 2])])
        }),
{
    hide(super::btsim::bt_code_u);
    hide(super::btnative::at_body);
    hide(pwrep_code);
    let k = cfg.pc;
    let q = c.m.pc;
    let (min, max, mode) = rep_args(p.insts@[k]);
    let item = p.insts@[k + 1];
    let prop = item->PropWide_prop;
    let negated = item->PropWide_negated;
    let set = pw_set(prop, negated);
    let ins = l.ins[k + 1][0];
    let n = l.ncl;
    let dw = l.dw[k];
    let w2 = rep_data(min, max, RepeatMode::Lazy);
    lemma_pwr_facts(is, mem, p, l, v, c, cfg, st, f);
    let (j0, c1) = lemma_pwr_run(is, c, mem, p, q, dw as u32, ins, n, prop, negated, l.back, l.heads[k + 2], min, w2);
    if c1.m.pc == bail_pc() && regs_ok(c1.m) {
        return (j0, c1);
    }
    lemma_pwr_done(is, q, dw as u32, ins, n, set, l.back, l.heads[k + 2]);
    (j0, c1)
}

/// The body's branch on, at the run's end.
#[verifier::spinoff_prover]
proof fn lemma_pwr_done(
    is: Seq<Insn>,
    q: int,
    d: u32,
    ins: Seq<bool>,
    n: int,
    set: spec_fn(u32) -> bool,
    back: int,
    nh: int,
)
    requires
        0 <= n,
        at_code(is, q, pwr_insns(q, d, ins, n, set, back, nh)),
    ensures
        at_code(is, pwr_done(q, pw_len(ins, n, set)), seq![b_to(pwr_done(q, pw_len(ins, n, set)), nh)]),
{
    lemma_pwr_parts(is, q, d, ins, n, set, back, nh);
}

/// What [`lemma_pwr_run`] takes, from [`bt_code`], [`at_body`] and
/// [`pwrep_code`].
#[verifier::spinoff_prover]
proof fn lemma_pwr_facts(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
)
    requires
        bt_code(is, p, l),
        at_body(c, mem, p, l, v, cfg, st, f),
        pwrep_code(is, p, l, cfg.pc),
    ensures
        ({
            let k = cfg.pc;
            let (min, max, mode) = rep_args(p.insts@[k]);
            let item = p.insts@[k + 1];
            let prop = item->PropWide_prop;
            let negated = item->PropWide_negated;
            let ins = l.ins[k + 1][0];
            let n = l.ncl;
            let d = l.dw[k] as u32;
            let q = c.m.pc;
            let w2 = rep_data(min, max, RepeatMode::Lazy);
            &&& at_code(is, q, pwr_insns(q, d, ins, n, pw_set(prop, negated), l.back, l.heads[k + 2]))
            &&& super::btrun::ut_mem(c, mem, n)
            &&& c.m.x[1] < 0x8000_0000_0000_0000
            &&& 1 <= n <= 256
            &&& ins.len() == n
            &&& pwr_cls(ins, mem, prop, negated)
            &&& 0 <= q
            &&& place(q + pwr_len(ins, n, pw_set(prop, negated)))
            &&& place(l.back)
            &&& (d as int) + 1 < c.blk.len()
            &&& d < 0x1000
            &&& d as int == l.dw[k]
            &&& c.blk[d as int] == min as int
            &&& c.blk[d as int + 1] == w2
            &&& 0 <= w2 < m64()
            &&& k < 0x1000
            &&& crate::vm::unicode::operand_ok(prop)
            &&& min <= max
            &&& v.s.len() < 0x8000_0000_0000_0000
            &&& v.s.len() < usize::MAX
            &&& mem.subj == v.s
            &&& c.m.x[2] == cfg.pos
            &&& item == Inst::PropWide { prop, negated }
            &&& 1 <= l.pre[k]
        }),
{
    hide(super::btnative::stack_enc);
    let k = cfg.pc;
    let q = c.m.pc;
    let (min, max, mode) = rep_args(p.insts@[k]);
    let item = p.insts@[k + 1];
    let prop = item->PropWide_prop;
    let negated = item->PropWide_negated;
    let set = pw_set(prop, negated);
    let ins = l.ins[k + 1][0];
    let n = l.ncl;
    super::btnative::lemma_charges(p, l, k);
    super::btpropw::lemma_pw_big(p, l, k + 1);
    let dw = l.dw[k];
    let w2 = rep_data(min, max, RepeatMode::Lazy);
    assert(c.blk[d0(l) + (dw - d0(l))] == l.data[dw - d0(l)]);
    assert(c.blk[d0(l) + (dw + 1 - d0(l))] == l.data[dw + 1 - d0(l)]);
    assert(pwr_cls(ins, mem, prop, negated));
    lemma_pwr_parts(is, q, dw as u32, ins, n, set, l.back, l.heads[k + 2]);
    assert(super::btenc::MAX_WORDS < 0x4_0000);
}

/// The relation holds past the body's run, which kept what it reads but
/// the calls left, fewer.
proof fn lemma_core_pwr(c: Bm, d: Bm, mem: BMem, p: Program<u8>, l: BtLay, v: AttemptView<u8>, st: Seq<ChoiceC>)
    requires
        rel_core(c, mem, p, l, v, st),
        kept_pwr(d, c),
    ensures
        rel_core(d, mem, p, l, v, st),
{
}

// ---- JS1 and JS2: the facts ----

/// The facts of a loop ([`pwr_loop`]): [`hd`] at its head and through the
/// charge, the item's from [`bd`] (the credit fallen), [`bd`] at the count
/// down and the back edge.
pub(crate) open spec fn pwr_loop_f(ins: Seq<bool>, n: int, set: spec_fn(u32) -> bool) -> Seq<Facts> {
    seq![hd()] + chg_f(1, hd()) + super::btpropw::pw_f(ins, n, set) + seq![bd(), bd()]
}

/// The facts of the body ([`pwr_insns`]) from [`bd`]: [`hd`] at the second
/// loop's count, which the first loop's test branches to, and at the
/// branch on, which the second loop's item fails to.
#[verifier::opaque]
pub(crate) open spec fn pwr_f(ins: Seq<bool>, n: int, set: spec_fn(u32) -> bool) -> Seq<Facts> {
    seq![bd()] + pwr_loop_f(ins, n, set) + seq![hd()] + pwr_loop_f(ins, n, set) + seq![hd()]
}

/// [`pwr_loop_f`]'s and [`pwr_f`]'s lengths.
pub(crate) proof fn lemma_pwr_f(ins: Seq<bool>, n: int, set: spec_fn(u32) -> bool)
    requires
        0 <= n,
    ensures
        pwr_loop_f(ins, n, set).len() == pwr_loop_len(ins, n, set),
        pwr_f(ins, n, set).len() == pwr_len(ins, n, set),
        pwr_f(ins, n, set) == seq![bd()] + pwr_loop_f(ins, n, set) + seq![hd()] + pwr_loop_f(ins, n, set) + seq![hd()],
        pwr_f(ins, n, set)[0] == bd(),
{
    reveal(pwr_f);
    super::btpropw::lemma_pw_f(ins, n, set);
}

/// A loop at `h` is certified (JS1, JS2), its item failing to the
/// backtrack routine of `lf` (the body's, or the run's end): the
/// charge, then the item's certificate, the count down, and the back edge
/// with the credit fallen.
#[verifier::spinoff_prover]
proof fn lemma_pwr_loop_cert(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    lf: BtLay,
    h: int,
    ins: Seq<bool>,
    n: int,
    set: spec_fn(u32) -> bool,
)
    requires
        lctx(is, fs, sh, lf),
        1 <= n <= 256,
        0 <= h,
        at_code(is, h, pwr_loop(h, ins, n, set, lf.back)),
        at_f(fs, h, pwr_loop_f(ins, n, set)),
        h + pwr_loop_len(ins, n, set) <= lf.back,
        fs[h + pwr_loop_len(ins, n, set)] == hd(),
    ensures
        forall|x: int| h <= x < h + pwr_loop_len(ins, n, set) ==> #[trigger] lok(is, fs, sh, x),
{
    // The item's words and facts stay folded (headroom; its part is
    // `lemma_pwr_loop_item`'s).
    hide(super::btpropw::pw_insns);
    hide(super::btpropw::pw_f);
    let pl = pw_len(ins, n, set);
    let out = h + pl + 5;
    let a = seq![cbx(h, 14, false, out)];
    let ch = chg_insns(h + 1, 1);
    let u = pw_insns(h + 3, ins, n, set, lf.back);
    let z = seq![Insn::SubImm { d: 14, n: 14, imm: 1 }, b_to(h + pl + 4, h)];
    lemma_pwr_loop_len(h, ins, n, set, lf.back);
    super::btpropw::lemma_pw_f(ins, n, set);
    reveal(pwr_loop);
    assert(pwr_loop(h, ins, n, set, lf.back) == a + ch + u + z);
    lemma_at_code_split(is, h, a + ch + u, z);
    lemma_at_code_split(is, h, a + ch, u);
    lemma_at_code_split(is, h, a, ch);
    let fa = seq![hd()];
    let fc = chg_f(1, hd());
    let fu = super::btpropw::pw_f(ins, n, set);
    let fz = seq![bd(), bd()];
    assert(pwr_loop_f(ins, n, set) == fa + fc + fu + fz);
    lemma_at_f_split(fs, h, fa + fc + fu, fz);
    lemma_at_f_split(fs, h, fa + fc, fu);
    lemma_at_f_split(fs, h, fa, fc);
    assert(fs[h + 0] == hd());
    assert(fs[h + 3 + 0] == bd());
    assert(fs[h + 3 + pl + 0] == bd() && fs[h + 3 + pl + 1] == bd());
    // The item (in a prover of its own, headroom).
    lemma_pwr_loop_item(is, fs, sh, lf, h, ins, n, set);
    // The charge.
    super::btcert::lemma_chg(is, fs, sh, lf, h + 1, 1, hd());
    // The test of the count.
    lemma_at(is, h, a, 0);
    super::btcert::lemma_br(h, out);
    assert(lok(is, fs, sh, h));
    // The count down and the back edge.
    lemma_at(is, h + 3 + pl, z, 0);
    assert(lok(is, fs, sh, h + 3 + pl));
    lemma_at(is, h + 3 + pl, z, 1);
    super::btcert::lemma_b_hd(is, fs, sh, lf, h + pl + 4, h, bd());
    assert forall|x: int| h <= x < h + pwr_loop_len(ins, n, set) implies #[trigger] lok(is, fs, sh, x) by {
        if x == h {
        } else if x < h + 3 {
        } else if x < h + 3 + pl {
        } else {
            assert(x == h + 3 + pl || x == h + pl + 4);
        }
    }
}

/// A loop's item at `h + 3` is certified ([`lemma_pwr_loop_cert`]'s part;
/// `btpropw::lemma_pw_cert`).
#[verifier::spinoff_prover]
proof fn lemma_pwr_loop_item(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    lf: BtLay,
    h: int,
    ins: Seq<bool>,
    n: int,
    set: spec_fn(u32) -> bool,
)
    requires
        lctx(is, fs, sh, lf),
        1 <= n <= 256,
        0 <= h,
        at_code(is, h, pwr_loop(h, ins, n, set, lf.back)),
        at_f(fs, h, pwr_loop_f(ins, n, set)),
        h + pwr_loop_len(ins, n, set) <= lf.back,
    ensures
        forall|x: int| h + 3 <= x < h + 3 + pw_len(ins, n, set) ==> #[trigger] lok(is, fs, sh, x),
{
    let pl = pw_len(ins, n, set);
    let a = seq![cbx(h, 14, false, h + pl + 5)];
    let ch = chg_insns(h + 1, 1);
    let u = pw_insns(h + 3, ins, n, set, lf.back);
    let z = seq![Insn::SubImm { d: 14, n: 14, imm: 1 }, b_to(h + pl + 4, h)];
    lemma_pwr_loop_len(h, ins, n, set, lf.back);
    super::btpropw::lemma_pw_f(ins, n, set);
    reveal(pwr_loop);
    assert(pwr_loop(h, ins, n, set, lf.back) == a + ch + u + z);
    lemma_at_code_split(is, h, a + ch + u, z);
    lemma_at_code_split(is, h, a + ch, u);
    let fa = seq![hd()];
    let fc = chg_f(1, hd());
    let fu = super::btpropw::pw_f(ins, n, set);
    let fz = seq![bd(), bd()];
    assert(pwr_loop_f(ins, n, set) == fa + fc + fu + fz);
    lemma_at_f_split(fs, h, fa + fc + fu, fz);
    lemma_at_f_split(fs, h, fa + fc, fu);
    assert(fs[h + 3 + pl + 0] == bd());
    super::btpropw::lemma_pw_cert(is, fs, sh, lf, h + 3, ins, n, set);
}

/// What the body's proof takes of its context: [`lctx`]'s, its data
/// words and next head ([`rep_pre`]), the code and its facts.
pub(crate) open spec fn pwr_cpre(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    q: int,
    d: u32,
    ins: Seq<bool>,
    n: int,
    set: spec_fn(u32) -> bool,
    nh: int,
) -> bool {
    &&& lctx(is, fs, sh, l)
    &&& 1 <= n <= 256
    &&& at_code(is, q, pwr_insns(q, d, ins, n, set, l.back, nh))
    &&& at_f(fs, q, pwr_f(ins, n, set))
    &&& rep_pre(fs, sh, l, q, pwr_len(ins, n, set), d as int, 0, nh)
}

/// The body's facts at their places.
#[verifier::spinoff_prover]
proof fn lemma_pwr_fs(fs: Seq<Facts>, q: int, ins: Seq<bool>, n: int, set: spec_fn(u32) -> bool)
    requires
        0 <= n,
        at_f(fs, q, pwr_f(ins, n, set)),
    ensures
        ({
            let pl = pw_len(ins, n, set);
            &&& fs[q] == bd()
            &&& at_f(fs, q + 1, pwr_loop_f(ins, n, set))
            &&& fs[q + pl + 6] == hd()
            &&& at_f(fs, pwr_h2(q, pl), pwr_loop_f(ins, n, set))
            &&& fs[pwr_done(q, pl)] == hd()
            &&& pwr_loop_len(ins, n, set) == pl + 5
        }),
{
    let pl = pw_len(ins, n, set);
    let ll = pwr_loop_len(ins, n, set);
    lemma_pwr_f(ins, n, set);
    let lp1 = pwr_loop_f(ins, n, set);
    let f0 = seq![bd()];
    let fm = seq![hd()];
    lemma_at_f_split(fs, q, f0 + lp1 + fm + lp1, fm);
    lemma_at_f_split(fs, q, f0 + lp1 + fm, lp1);
    lemma_at_f_split(fs, q, f0 + lp1, fm);
    lemma_at_f_split(fs, q, f0, lp1);
    assert(fs[q + 0] == bd());
    assert(fs[q + 1 + ll + 0] == hd());
    assert(fs[pwr_done(q, pl) + 0] == hd());
}

/// The body's two loads and its branch on are certified.
#[verifier::spinoff_prover]
proof fn lemma_pwr_ends_cert(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    q: int,
    d: u32,
    ins: Seq<bool>,
    n: int,
    set: spec_fn(u32) -> bool,
    nh: int,
)
    requires
        pwr_cpre(is, fs, sh, l, q, d, ins, n, set, nh),
    ensures
        lok(is, fs, sh, q),
        lok(is, fs, sh, q + pw_len(ins, n, set) + 6),
        lok(is, fs, sh, pwr_done(q, pw_len(ins, n, set))),
{
    let pl = pw_len(ins, n, set);
    let done = pwr_done(q, pl);
    lemma_pwr_parts(is, q, d, ins, n, set, l.back, nh);
    lemma_pwr_fs(fs, q, ins, n, set);
    assert(fs[q + 1] == hd()) by {
        assert(fs[q + 1 + 0] == pwr_loop_f(ins, n, set)[0]);
    }
    assert(fs[pwr_h2(q, pl)] == hd()) by {
        assert(fs[pwr_h2(q, pl) + 0] == pwr_loop_f(ins, n, set)[0]);
    }
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + pl + 6));
    lemma_at(is, done, seq![b_to(done, nh)], 0);
    super::btcert::lemma_b_hd(is, fs, sh, l, done, nh, hd());
}

/// The body at `q` from [`bd`] is certified (JS1, JS2): every word in the
/// profile, in bounds under its facts, keeping them along each edge; each
/// back edge is taken only after a call charged.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_pwr_cert(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    q: int,
    d: u32,
    ins: Seq<bool>,
    n: int,
    set: spec_fn(u32) -> bool,
    nh: int,
)
    requires
        pwr_cpre(is, fs, sh, l, q, d, ins, n, set, nh),
    ensures
        forall|x: int| q <= x < q + pwr_len(ins, n, set) ==> #[trigger] lok(is, fs, sh, x),
{
    let pl = pw_len(ins, n, set);
    let h2 = pwr_h2(q, pl);
    let done = pwr_done(q, pl);
    lemma_pwr_parts(is, q, d, ins, n, set, l.back, nh);
    lemma_pwr_fs(fs, q, ins, n, set);
    // The first loop, to the backtrack routine.
    lemma_pwr_loop_cert(is, fs, sh, l, q + 1, ins, n, set);
    // The second loop, to the run's end.
    let l2 = BtLay { back: done, ..l };
    assert(lctx(is, fs, sh, l2));
    lemma_pwr_loop_cert(is, fs, sh, l2, h2, ins, n, set);
    // The loads and the branch on.
    lemma_pwr_ends_cert(is, fs, sh, l, q, d, ins, n, set, nh);
    assert forall|x: int| q <= x < q + pwr_len(ins, n, set) implies #[trigger] lok(is, fs, sh, x) by {
        if x == q {
        } else if x < q + pl + 6 {
        } else if x == q + pl + 6 {
        } else if x < done {
        } else {
            assert(x == done);
        }
    }
}

/// [`pwr_insns`]' length.
pub(crate) proof fn lemma_pwr_len(q: int, d: u32, ins: Seq<bool>, n: int, set: spec_fn(u32) -> bool, back: int, nh: int)
    requires
        0 <= n,
    ensures
        pwr_insns(q, d, ins, n, set, back, nh).len() == pwr_len(ins, n, set),
{
    reveal(pwr_insns);
    let pl = pw_len(ins, n, set);
    lemma_pwr_loop_len(q + 1, ins, n, set, back);
    lemma_pwr_loop_len(pwr_h2(q, pl), ins, n, set, pwr_done(q, pl));
}

/// `btsim::body_insns` and `btcert::body_f` of a possessive `RepeatOne`
/// over a `PropWide` (their arms).
pub(crate) proof fn lemma_body_pwr_eq(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        pwrep_at(p, k),
        0 <= l.ncl,
    ensures
        super::btsim::body_insns(p, l, k, q) == pwrep_body(p, l, k, q),
        super::btcert::body_f(p, l, k) == pwr_f(l.ins[k + 1][0], l.ncl, pwrep_set(p, k)),
        super::btcert::body_f(p, l, k).len() == super::btsim::body_insns(p, l, k, q).len(),
        super::btcert::body_f(p, l, k).len() > 0 && super::btcert::body_f(p, l, k)[0] == bd(),
{
    reveal(super::btcert::body_f);
    assert(!super::btreplit::rlit_at(p, k));
    lemma_pwr_f(l.ins[k + 1][0], l.ncl, pwrep_set(p, k));
    lemma_pwr_len(q, l.dw[k] as u32, l.ins[k + 1][0], l.ncl, pwrep_set(p, k), l.back, l.heads[k + 2]);
}

/// `btvalidate::lemma_tmpl_len` for a possessive `RepeatOne` over a
/// `PropWide`.
pub(crate) proof fn lemma_tmpl_len_pwr(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        pwrep_at(p, k),
        0 <= l.ncl,
    ensures
        super::btsim::tmpl(p, l, k).len() == super::btvalidate::tmpl_len(p, l, k),
{
    reveal(super::btsim::tmpl);
    let h = l.heads[k];
    let c = l.chg[k];
    let q = h + super::btsim::chg_len(c);
    lemma_body_pwr_eq(p, l, k, q);
    assert(!super::btreplit::rlit_at(p, k));
    assert(!(p.insts@[k + 1] is AnyNewline));
    let ins = l.ins[k + 1][0];
    lemma_pwr_len(q, l.dw[k] as u32, ins, l.ncl, pwrep_set(p, k), l.back, l.heads[k + 2]);
    assert(super::btvalidate::tmpl_len(p, l, k) == super::btsim::chg_len(c) + pwr_len(ins, l.ncl, pwrep_set(p, k)));
    assert(super::btsim::chg_insns(h, c).len() == super::btsim::chg_len(c));
    assert(super::btsim::tmpl(p, l, k) == super::btsim::chg_insns(h, c) + super::btsim::body_insns(p, l, k, q));
}

/// The body of a possessive `RepeatOne` over a `PropWide` at `q` is
/// certified (`btcert::lemma_body`'s arm).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_pwr_cert(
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
        pwrep_at(p, k),
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_body_pwr_eq(p, l, k, q);
    lemma_pwrep_ok_of(p, l, k);
    assert(super::btsim::goes_to(p.insts@[k], k, k + 2));
    assert(super::btcert::hd_at(fs, l, k + 2));
    let d = l.dw[k];
    assert((d as u32) as int == d);
    let ins = l.ins[k + 1][0];
    let set = pwrep_set(p, k);
    lemma_pwr_len(q, d as u32, ins, l.ncl, set, l.back, l.heads[k + 2]);
    assert(pwr_cpre(is, fs, sh, l, q, d as u32, ins, l.ncl, set, l.heads[k + 2]));
    lemma_pwr_cert(is, fs, sh, l, q, d as u32, ins, l.ncl, set, l.heads[k + 2]);
}

// ---- JS7 ----

/// A loop carries no value of the pattern's but the item's
/// (`btpropw::lemma_pw_lowered`).
proof fn lemma_pwr_loop_lowered(h: int, ins: Seq<bool>, n: int, set: spec_fn(u32) -> bool, fail: int, c: super::btenc::Ctx)
    requires
        1 <= n <= c.classes,
        n <= 256,
    ensures
        super::btlowered::lowered(pwr_loop(h, ins, n, set, fail), c),
{
    let pl = pw_len(ins, n, set);
    let a = seq![cbx(h, 14, false, h + pl + 5)];
    let ch = chg_insns(h + 1, 1);
    let u = pw_insns(h + 3, ins, n, set, fail);
    let z = seq![Insn::SubImm { d: 14, n: 14, imm: 1 }, b_to(h + pl + 4, h)];
    reveal(pwr_loop);
    assert(super::btlowered::lowered(a, c));
    assert(super::btlowered::lowered(ch, c));
    super::btpropw::lemma_pw_lowered(h + 3, ins, n, set, fail, c);
    assert(super::btlowered::lowered(z, c));
    super::btlowered::lemma_cat(a, ch, c);
    super::btlowered::lemma_cat(a + ch, u, c);
    super::btlowered::lemma_cat(a + ch + u, z, c);
}

/// JS7 of the body: the item's (its class map's compares and the wide
/// test's units), and its data words' block offsets.
pub(crate) proof fn lemma_pwr_lowered(
    q: int,
    d: u32,
    ins: Seq<bool>,
    n: int,
    set: spec_fn(u32) -> bool,
    back: int,
    nh: int,
    c: super::btenc::Ctx,
)
    requires
        1 <= n <= c.classes,
        n <= 256,
    ensures
        super::btlowered::lowered(pwr_insns(q, d, ins, n, set, back, nh), c),
{
    reveal(pwr_insns);
    let pl = pw_len(ins, n, set);
    let a = seq![Insn::LdrBlk { t: 14, k: d }];
    let l1 = pwr_loop(q + 1, ins, n, set, back);
    let m = seq![Insn::LdrBlk { t: 14, k: (d + 1) as u32 }];
    let l2 = pwr_loop(pwr_h2(q, pl), ins, n, set, pwr_done(q, pl));
    let e = seq![b_to(pwr_done(q, pl), nh)];
    assert(super::btlowered::lowered(a, c));
    lemma_pwr_loop_lowered(q + 1, ins, n, set, back, c);
    assert(super::btlowered::lowered(m, c));
    lemma_pwr_loop_lowered(pwr_h2(q, pl), ins, n, set, pwr_done(q, pl), c);
    assert(super::btlowered::lowered(e, c));
    super::btlowered::lemma_cat(a, l1, c);
    super::btlowered::lemma_cat(a + l1, m, c);
    super::btlowered::lemma_cat(a + l1 + m, l2, c);
    super::btlowered::lemma_cat(a + l1 + m + l2, e, c);
}

// ---- The flags rule ----

/// A loop at `h` keeps the flags rule: its `cbz` goes past it, the
/// charge's branch to the bail exit, the item's to `fail` and to its end,
/// the back edge to the loop's `cbz`.
#[verifier::spinoff_prover]
proof fn lemma_pwr_loop_flags(is: Seq<Insn>, h: int, ins: Seq<bool>, n: int, set: spec_fn(u32) -> bool, fail: int)
    requires
        super::btemit::flags::bx(is),
        0 <= n,
        0 <= h,
        at_code(is, h, pwr_loop(h, ins, n, set, fail)),
        0 <= fail,
        super::emit::flags::lab(is, fail),
        super::emit::flags::lab(is, h + pw_len(ins, n, set) + 5),
    ensures
        super::op::aflags_in(is, h, h + pw_len(ins, n, set) + 5),
        super::op::land(is[h]),
{
    let pl = pw_len(ins, n, set);
    let out = h + pl + 5;
    let a = seq![cbx(h, 14, false, out)];
    let ch = chg_insns(h + 1, 1);
    let u = pw_insns(h + 3, ins, n, set, fail);
    let z = seq![Insn::SubImm { d: 14, n: 14, imm: 1 }, b_to(h + pl + 4, h)];
    lemma_pwr_loop_len(h, ins, n, set, fail);
    reveal(pwr_loop);
    assert(pwr_loop(h, ins, n, set, fail) == a + ch + u + z);
    lemma_at_code_split(is, h, a + ch + u, z);
    lemma_at_code_split(is, h, a + ch, u);
    lemma_at_code_split(is, h, a, ch);
    lemma_at(is, h, a, 0);
    lemma_at(is, h + 3 + pl, z, 0);
    lemma_at(is, h + 3 + pl, z, 1);
    assert(super::btenc::MAX_WORDS < 0x4_0000);
    assert(super::emit::flags::lab(is, h + 3 + pl));
    super::btpropw::lemma_pw_flags(is, h + 3, ins, n, set, fail);
    super::btemit::flags::lemma_chg(is, h + 1, 1);
    super::emit::lemma_f19(h, out);
    super::emit::lemma_f26(h + pl + 4, h);
    super::btcert::lemma_br(h, out);
    super::btcert::lemma_br(h + pl + 4, h);
    assert(super::op::aflag_at(is, h));
    assert(super::op::aflag_at(is, h + 3 + pl));
    assert(super::op::aflag_at(is, h + pl + 4));
    assert forall|x: int| h <= x < out implies #[trigger] super::op::aflag_at(is, x) by {
        if x == h {
        } else if x < h + 3 {
        } else if x < h + 3 + pl {
        } else {
            assert(x == h + 3 + pl || x == h + pl + 4);
        }
    }
}

/// The body keeps the flags rule, on to its end, and starts at a landing
/// word.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_pwr_flags(
    is: Seq<Insn>,
    q: int,
    d: u32,
    ins: Seq<bool>,
    n: int,
    set: spec_fn(u32) -> bool,
    back: int,
    nh: int,
)
    requires
        super::btemit::flags::bx(is),
        0 <= n,
        0 <= q,
        0 <= back,
        super::emit::flags::lab(is, back),
        super::emit::flags::lab(is, nh),
        at_code(is, q, pwr_insns(q, d, ins, n, set, back, nh)),
    ensures
        super::op::aflags_in(is, q, q + pwr_len(ins, n, set)),
        super::op::land(is[q]),
{
    let pl = pw_len(ins, n, set);
    let h2 = pwr_h2(q, pl);
    let done = pwr_done(q, pl);
    lemma_pwr_parts(is, q, d, ins, n, set, back, nh);
    assert(super::btenc::MAX_WORDS < 0x4_0000);
    lemma_at(is, done, seq![b_to(done, nh)], 0);
    assert(super::emit::flags::lab(is, done));
    assert(super::emit::flags::lab(is, q + pl + 6));
    lemma_pwr_loop_flags(is, q + 1, ins, n, set, back);
    lemma_pwr_loop_flags(is, h2, ins, n, set, done);
    super::emit::lemma_f26(done, nh);
    super::btcert::lemma_br(done, nh);
    assert(super::op::aflag_at(is, q));
    assert(super::op::aflag_at(is, q + pl + 6));
    assert(super::op::aflag_at(is, done));
    assert forall|x: int| q <= x < q + pwr_len(ins, n, set) implies #[trigger] super::op::aflag_at(is, x) by {
        if x == q {
        } else if x < q + pl + 6 {
        } else if x == q + pl + 6 {
        } else if x < done {
        } else {
            assert(x == done);
        }
    }
}

// ---- The emitter's builders, checks and lengths ----

/// Appends [`pwr_loop`] at `h` to `out`, the item's words `pl`.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
#[allow(clippy::too_many_arguments)]
fn pwr_loop_b(
    out: &mut Ops,
    ins: &Vec<bool>,
    n: u32,
    v: &[(u32, u32)],
    neg: bool,
    h: usize,
    fail: usize,
    pl: usize,
    Ghost(set): Ghost<spec_fn(u32) -> bool>,
)
    requires
        n <= ins@.len(),
        1 <= n <= 256,
        h < 0x1000_0000,
        pl <= 0x10000,
        fail < 0x4000_0000,
        wf(v@),
        exact(set, v@, neg),
        pl as int == pw_len(ins@, n as int, set),
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + pwr_loop(h as int, ins@, n as int, set, fail as int),
{
    let ghost s0 = old(out)@;
    out.push(super::btvalidate::cbx_x(h, 14, false, h + pl + 5));
    super::btvalidate::chg_b(out, h + 1, 1);
    super::btpropw::pw_b(out, ins, n, v, neg, h + 3, fail, Ghost(set));
    out.push(Op::SubImm { d: 14, n: 14, imm: 1 });
    out.push(b_to_x(h + pl + 4, h));
    proof {
        reveal(pwr_loop);
    }
    assert(out@ =~= s0 + pwr_loop(h as int, ins@, n as int, set, fail as int));
}

/// Appends [`pwr_insns`] at `q` to `out`, the item's words `pl`.
#[allow(clippy::too_many_arguments)]
fn pwr_b(
    out: &mut Ops,
    ins: &Vec<bool>,
    n: u32,
    v: &[(u32, u32)],
    neg: bool,
    q: usize,
    d: u32,
    back: usize,
    nh: usize,
    pl: usize,
    Ghost(set): Ghost<spec_fn(u32) -> bool>,
)
    requires
        n <= ins@.len(),
        1 <= n <= 256,
        q < 0x0800_0010,
        d < 0x1000,
        pl <= 0x10000,
        back < 0x1000_0000,
        nh < 0x1000_0000,
        wf(v@),
        exact(set, v@, neg),
        pl as int == pw_len(ins@, n as int, set),
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + pwr_insns(q as int, d, ins@, n as int, set, back as int, nh as int),
{
    let ghost s0 = old(out)@;
    let h2 = q + pl + 7;
    let done = q + 2 * pl + 12;
    out.push(Op::LoadBlk { t: 14, k: d });
    let ghost o1 = out@;
    pwr_loop_b(out, ins, n, v, neg, q + 1, back, pl, Ghost(set));
    let ghost o2 = out@;
    out.push(Op::LoadBlk { t: 14, k: d + 1 });
    let ghost o3 = out@;
    pwr_loop_b(out, ins, n, v, neg, h2, done, pl, Ghost(set));
    let ghost o4 = out@;
    out.push(b_to_x(done, nh));
    proof {
        reveal(pwr_insns);
    }
    assert(out@ =~= s0 + pwr_insns(q as int, d, ins@, n as int, set, back as int, nh as int));
}

/// The item's words ([`pw_len`]), computed, with its ranges.
fn pw_len_x(ins: &Vec<bool>, n: u32, v: &[(u32, u32)], neg: bool, Ghost(set): Ghost<spec_fn(u32) -> bool>) -> (r: usize)
    requires
        n <= ins@.len(),
        1 <= n <= 256,
        wf(v@),
        exact(set, v@, neg),
    ensures
        r as int == pw_len(ins@, n as int, set),
{
    let ul = super::btvalidate::ut_len_x(ins, n, false);
    let wl = super::btpropw::wide_len_x(v, neg, Ghost(set));
    6 + ul + wl
}

/// The `RepeatOne` at `k` is a possessive one over a `PropWide`
/// ([`pwrep_at`]), computed.
pub(crate) fn pwrep_at_x(p: &Program<u8>, k: usize) -> (r: bool)
    requires
        k < p.insts@.len(),
    ensures
        r == (k + 1 < p.insts@.len() && pwrep_at(*p, k as int)),
{
    matches!(p.insts[k], Inst::RepeatOne { mode: RepeatMode::Possessive, .. }) && p.insts.len() - k > 1 && matches!(
        p.insts[k + 1],
        Inst::PropWide { .. }
    )
}

/// [`pwrep_ok`], computed.
pub(crate) fn pwrep_ok_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k + 1 < p.insts@.len(),
        pwrep_at(*p, k as int),
    ensures
        r == pwrep_ok(*p, l.lay(), k as int),
{
    let ghost lay = l.lay();
    let site = l.site[k];
    assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
    if site != u32::MAX || p.compile_options & crate::options::MATCH_INVALID_UTF != 0 {
        return false;
    }
    match p.insts[k] {
        Inst::RepeatOne { min, max, .. } => {
            min <= max && super::btvalidate::data_at_x(l, l.dw[k], min as u64) && super::btvalidate::data_at_x(
                l,
                l.dw[k] + 1,
                super::btvalidate::rep_data_x(min, max, RepeatMode::Lazy),
            ) && super::btpropw::pw_ok_x(p, l, k + 1) && pwrep_blen_x(p, l, k) + 2 <= 0x10000
        },
        _ => false,
    }
}

/// The body's words ([`pwr_len`]) with its charge: `btvalidate::tmpl_len`'s
/// arm, computed, given [`pwrep_ok`].
pub(crate) fn pwrep_tmpl_len_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: usize)
    requires
        l.sized(*p),
        k + 1 < p.insts@.len(),
        pwrep_at(*p, k as int),
        pwrep_ok(*p, l.lay(), k as int),
    ensures
        r as int == super::btsim::chg_len(l.lay().chg[k as int]) + pwr_len(
            l.lay().ins[k + 1][0],
            l.lay().ncl,
            pwrep_set(*p, k as int),
        ),
        r <= 0x10000,
{
    let ghost lay = l.lay();
    assert(lay.chg[k as int] == l.chg@[k as int] as int);
    let bl = pwrep_blen_x(p, l, k);
    let c: usize = if l.chg[k] > 0 {
        2
    } else {
        0
    };
    c + bl
}

/// The body's words ([`pwr_len`]), computed, given the item's
/// `btpropw::pw_ok`.
fn pwrep_blen_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: usize)
    requires
        l.sized(*p),
        k + 1 < p.insts@.len(),
        pwrep_at(*p, k as int),
        super::btpropw::pw_ok(*p, l.lay(), k + 1),
    ensures
        r as int == pwr_len(l.lay().ins[k + 1][0], l.lay().ncl, pwrep_set(*p, k as int)),
        r <= 0x30000,
{
    let ghost lay = l.lay();
    proof {
        super::btpropw::lemma_pw_big(*p, lay, k + 1);
    }
    let (prop, negated) = match p.insts[k + 1] {
        Inst::PropWide { prop, negated } => (prop, negated),
        _ => {
            return 0;
        },
    };
    let ins = &l.ins[k + 1][0];
    assert(lay.ins[k + 1][0] == ins@);
    let v = match super::btpropw::pw_ranges_total(prop, negated) {
        Some(v) => v,
        None => {
            return 0;
        },
    };
    let pl = pw_len_x(ins, l.ncl, v.as_slice(), negated, Ghost(pw_set(prop, negated)));
    2 * pl + 13
}

/// Appends the body of the possessive `RepeatOne` over a `PropWide` at
/// `k` at `q` to `out` ([`pwrep_body`]; `btvalidate::tmpl_b`'s arm).
pub(crate) fn pwrep_body_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        l.sized(*p),
        k + 2 < p.insts@.len(),
        pwrep_at(*p, k as int),
        pwrep_ok(*p, l.lay(), k as int),
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + pwrep_body(*p, l.lay(), k as int, q as int),
{
    let ghost lay = l.lay();
    proof {
        super::btpropw::lemma_pw_big(*p, lay, k + 1);
    }
    let (prop, negated) = match p.insts[k + 1] {
        Inst::PropWide { prop, negated } => (prop, negated),
        _ => {
            return;
        },
    };
    let ins = &l.ins[k + 1][0];
    assert(lay.ins[k + 1][0] == ins@);
    let v = match super::btpropw::pw_ranges_total(prop, negated) {
        Some(v) => v,
        None => {
            return;
        },
    };
    let d = l.dw[k];
    assert(lay.dw[k as int] == d as int);
    let nh = l.heads[k + 2];
    assert(lay.heads[k + 2] == nh as int);
    let pl = pw_len_x(ins, l.ncl, v.as_slice(), negated, Ghost(pw_set(prop, negated)));
    pwr_b(out, ins, l.ncl, v.as_slice(), negated, q, d, l.back, nh, pl, Ghost(pw_set(prop, negated)));
}

/// `btsim::inst_ok` of a possessive `RepeatOne` over a `PropWide`,
/// computed (`btvalidate::inst_ok_x`'s arm).
pub(crate) fn pwrep_inst_ok_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k + 1 < p.insts@.len(),
        pwrep_at(*p, k as int),
    ensures
        r == super::btsim::inst_ok(*p, l.lay(), k as int),
{
    proof {
        reveal(super::btsim::inst_ok);
        assert(!super::btreplit::rlit_at(*p, k as int));
    }
    p.insts.len() - k > 2 && pwrep_ok_x(p, l, k)
}

/// The body of a possessive `RepeatOne` over a `PropWide`
/// (`btvalidate::tmpl_b`'s arm).
pub(crate) fn pwrep_body_tb(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        l.sized(*p),
        k + 1 < p.insts@.len(),
        pwrep_at(*p, k as int),
        super::btsim::inst_ok(*p, l.lay(), k as int),
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + super::btsim::body_insns(*p, l.lay(), k as int, q as int),
{
    proof {
        lemma_pwrep_ok_of(*p, l.lay(), k as int);
        assert(!super::btreplit::rlit_at(*p, k as int));
    }
    pwrep_body_b(out, p, l, k, q);
}

} // verus!
