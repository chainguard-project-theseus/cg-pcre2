//! The next start's skip (BT-F, `btsim::skip_insns`): the code that steps
//! over the starts whose unit the program's first unit test rejects, and
//! why an attempt from such a start fails.
//!
//! - [`lemma_skip`]: the skip's loop, from the start in x2, stops at
//!   [`skip_to`], the first start whose unit's class the skip takes (or
//!   the window's end), and goes to the no-match exit there or past the
//!   last start, else charges that attempt's own match call.
//! - [`lemma_rejected`]: the state model's attempt from a start the skip
//!   steps over fails within the steps of the writes before the first
//!   unit test and that test ([`lead_end`]); [`lemma_lead_fuel`]: no
//!   attempt ends in fewer, so a search whose credit covered an attempt
//!   covers each start the skip steps over.

// `Bm` and `BMem` are ghost: they exist only in proofs.
#![allow(missing_debug_implementations)]

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btenc::B_HI;
#[cfg(verus_keep_ghost)]
use super::btrun::{
    kept29, lemma_at, lemma_chain, lemma_chain_len, lemma_charge, lemma_count_split,
    lemma_item_spec, lemma_s_add2, lemma_s_b, lemma_s_bc, lemma_s_class, lemma_s_cmp21,
    lemma_s_cmpreg, lemma_s_ldr, lemma_s_unit, lemma_then, place, regs_ok, units_hold,
};
#[cfg(verus_keep_ghost)]
use super::btsim::{
    BMem, Bm, BtLay, ascii_class, ascii_led, b_to, bail_pc, bc, chain_insns, chg_insns, count_eq,
    exec_b, first_item, first_test, inst_ok, item_ok, item_units, lead_end, nomatch_pc, nonutf,
    scal_insns, skip_insns, skip_len, skip_rej, srej, takes, unit_ok, vec_len, vec_ok, vin, vk_of,
    vs_insns, write_inst,
};
#[cfg(verus_keep_ghost)]
use super::btutf::{item_reads, reads_ascii, reads_back, reads_rep, run_reads};
#[cfg(verus_keep_ghost)]
use super::check::{Cond, Insn, m64, w32};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
#[cfg(verus_keep_ghost)]
use crate::vm::prog::{Class, Inst, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    AttemptView, ChoiceC, Config, Found, RepNext, char_at_spec, lemma_ascii_read, literal_spec,
    local_item_spec, rep_local, rep_start, state_step, take_run, vm_back_c, vm_rep_c, vm_run_c,
};
#[cfg(verus_keep_ghost)]
use crate::vm::verify::{class_member, in_ranges};

verus! {

broadcast use super::btsim::lemma_vs_len;

/// Where the skip takes the start `x` ([`skip_insns`]): the first start
/// from `x` on, below the window's end `end`, whose unit's class the skip
/// takes; `end` (or `x`, past it) when there is none.
pub(crate) open spec fn skip_to(mem: BMem, skip: Seq<bool>, x: int, end: int) -> int
    decreases end - x,
{
    if x >= end {
        x
    } else if skip[mem.cls[mem.subj[x] as int] as int] {
        x
    } else {
        skip_to(mem, skip, x + 1, end)
    }
}

/// [`skip_to`] is at or past `x`, and every start from `x` to it has a
/// unit whose class the skip rejects.
pub(crate) proof fn lemma_skip_to(mem: BMem, skip: Seq<bool>, x: int, end: int)
    ensures
        x <= skip_to(mem, skip, x, end),
        x <= end ==> skip_to(mem, skip, x, end) <= end,
        forall|r: int| x <= r < skip_to(mem, skip, x, end) ==> r < end && !skip[mem.cls[mem.subj[r] as int] as int],
        skip_to(mem, skip, x, end) < end ==> skip[mem.cls[mem.subj[skip_to(mem, skip, x, end)] as int] as int],
    decreases end - x,
{
    if x < end && !skip[mem.cls[mem.subj[x] as int] as int] {
        lemma_skip_to(mem, skip, x + 1, end);
    }
}

/// What the skip reads: the window at x2 below x1, the class map, 256
/// classes below the skip's `ncl`, and with a vector scan its constants
/// past the class map.
pub(crate) open spec fn skip_mem(c: Bm, mem: BMem, l: BtLay) -> bool {
    &&& regs_ok(c.m)
    &&& c.m.x[1] == mem.subj.len()
    &&& c.m.x[2] <= c.m.x[1]
    &&& mem.cls.len() == 256
    &&& forall|u: int| 0 <= u < 256 ==> (#[trigger] mem.cls[u] as int) < l.ncl
    &&& l.skip.len() == l.ncl
    &&& 1 <= l.ncl <= 256
    &&& vec_ok(l)
    &&& l.vec ==> mem.vk == vk_of(l) && mem.cls == l.cls
}

/// Where the skip goes from the start `x` with the window's end `end`, the
/// last start `hi` and the calls `w`: with `b` the start it stops at
/// ([`skip_to`]), the no-match exit at the window's end or past the last
/// start, the bail exit with no call left, else the skip's end at `e`
/// with x2 at `b` and a call fewer; nothing else changed but x9, x10, x11
/// and the flags.
pub(crate) open spec fn skip_post(d: Bm, c: Bm, mem: BMem, l: BtLay, x: int, end: int, hi: int, w: int, e: int) -> bool {
    let b = skip_to(mem, l.skip, x, end);
    &&& b >= end || b > hi ==> d.m.pc == nomatch_pc()
    &&& b < end && b <= hi && w < 1 ==> d.m.pc == bail_pc()
    &&& b < end && b <= hi && w >= 1 ==> {
        &&& d.m.pc == e
        &&& d.m.x[2] == b
        &&& d.m.x[8] == w - 1
        &&& forall|i: int| 0 <= i < 32 && i != 2 && i != 8 && i != 9 && i != 10 && i != 11 ==> #[trigger] d.m.x[i] == c.m.x[i]
    }
}

/// [`skip_to`] from `x` is [`skip_to`] from `y` past it when every start
/// from `x` to `y` has a unit the skip rejects.
proof fn lemma_skip_to_eq(mem: BMem, skip: Seq<bool>, x: int, y: int, end: int)
    requires
        x <= y <= end,
        forall|r: int| #![trigger mem.subj[r]] x <= r < y ==> !skip[mem.cls[mem.subj[r] as int] as int],
    ensures
        skip_to(mem, skip, x, end) == skip_to(mem, skip, y, end),
    decreases y - x,
{
    if x < y {
        lemma_skip_to_eq(mem, skip, x + 1, y, end);
    }
}

/// The skip at `q` ([`skip_insns`]) from `c`, the start in x2: as
/// [`skip_post`] says, the last start `B_HI`.
pub(crate) proof fn lemma_skip(is: Seq<Insn>, c: Bm, mem: BMem, l: BtLay, q: int) -> (r: (nat, Bm))
    requires
        l.skip.len() > 0,
        at_code(is, q, skip_insns(q, l)),
        c.m.pc == q,
        skip_mem(c, mem, l),
        place(q),
        place(q + skip_len(l)),
        0 <= B_HI < c.blk.len(),
        0 <= c.blk[B_HI as int] < m64(),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        regs_ok(r.1.m),
        r.1.blk == c.blk,
        r.1.fr == c.fr,
        skip_post(r.1, c, mem, l, c.m.x[2], c.m.x[1], c.blk[B_HI as int], w32(c.m.x[8]), q + skip_len(l)),
{
    let tq = q + 1 + vec_len(l);
    let a = seq![Insn::LdrBlk { t: 11, k: B_HI }];
    let vs = vs_insns(q + 1, l);
    let sc = scal_insns(tq, l);
    lemma_skip_len(q, l);
    assert(skip_insns(q, l) == a + vs + sc);
    lemma_at_code_split(is, q, a + vs, sc);
    lemma_at_code_split(is, q, a, vs);
    lemma_at(is, q, a, 0);
    lemma_s_ldr(is, c, mem, 11, B_HI);
    let c1 = exec_b(is, c, mem, 1)->0;
    assert(regs_ok(c1.m));
    let mut c2 = c1;
    let mut j: nat = 1;
    if l.vec {
        let (k, d) = super::btvscan::lemma_vscan(is, c1, mem, l, q + 1);
        lemma_then(is, c, c1, d, mem, 1, k);
        c2 = d;
        j = (1 + k) as nat;
        assert forall|r: int| #![trigger mem.subj[r]] c.m.x[2] <= r < d.m.x[2] implies !l.skip[mem.cls[mem.subj[r] as int] as int] by {
            assert(!vin(l, mem.subj[r] as int));
            assert(0 <= mem.subj[r] < 256);
        }
        lemma_skip_to_eq(mem, l.skip, c.m.x[2], d.m.x[2], c.m.x[1]);
    }
    assert(exec_b(is, c, mem, j) == Some(c2));
    assert(skip_mem(c2, mem, l));
    let (k3, c3) = lemma_skip_loop(is, c2, mem, l, tq);
    lemma_then(is, c, c2, c3, mem, j, k3);
    assert(srej(tq, l) + 6 == q + skip_len(l));
    (j + k3, c3)
}

/// The skip's words are [`skip_len`], and its parts are where
/// [`skip_rej`] says.
pub(crate) proof fn lemma_skip_len(q: int, l: BtLay)
    requires
        l.skip.len() > 0,
        0 <= l.ncl,
    ensures
        skip_insns(q, l).len() == skip_len(l),
        skip_len(l) == skip_rej(q, l) - q + 6,
        skip_rej(q, l) >= q + 5 + vec_len(l),
        skip_len(l) <= 31 + 2 * l.ncl,
        scal_insns(q + 1 + vec_len(l), l).len() == srej(q + 1 + vec_len(l), l) + 6 - (q + 1 + vec_len(l)),
{
    let n = l.ncl;
    let take = takes(l.skip, n);
    let t = q + 1 + vec_len(l);
    let rej = srej(t, l);
    lemma_chain_len(t + 4, l.skip, take, 0, n, if take {
        rej + 2
    } else {
        rej
    });
    lemma_count_split(l.skip, 0, n);
}

/// The skip's per-unit loop from its head `t` ([`scal_insns`]), x11
/// holding the last start.
proof fn lemma_skip_loop(is: Seq<Insn>, c: Bm, mem: BMem, l: BtLay, t: int) -> (r: (nat, Bm))
    requires
        l.skip.len() > 0,
        at_code(is, t, scal_insns(t, l)),
        c.m.pc == t,
        skip_mem(c, mem, l),
        place(t),
        place(srej(t, l) + 6),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        regs_ok(r.1.m),
        r.1.blk == c.blk,
        r.1.fr == c.fr,
        skip_post(r.1, c, mem, l, c.m.x[2], c.m.x[1], c.m.x[11], w32(c.m.x[8]), srej(t, l) + 6),
    decreases c.m.x[1] - c.m.x[2],
{
    let tt = scal_insns(t, l);
    let n = l.ncl;
    let take = takes(l.skip, n);
    let rej = srej(t, l);
    let go = rej + 2;
    let x2 = c.m.x[2];
    let end = c.m.x[1];
    lemma_count_split(l.skip, 0, n);
    let to = if take {
        go
    } else {
        rej
    };
    let head = seq![
        Insn::CmpX2X1,
        bc(t + 1, Cond::Hs, nomatch_pc()),
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::LdrbTable { t: 9, b: 5 },
    ];
    let ch = chain_insns(t + 4, l.skip, take, 0, n, to);
    let bk = if take {
        seq![]
    } else {
        seq![b_to(rej - 1, go)]
    };
    let tl = seq![
        Insn::AddX2,
        b_to(rej + 1, t),
        Insn::CmpReg { n: 2, m: 11 },
        bc(go + 1, Cond::Hi, nomatch_pc()),
        Insn::SubsW8 { imm: 1 },
        bc(go + 3, Cond::Lo, bail_pc()),
    ];
    assert(tt == head + ch + bk + tl);
    lemma_chain_len(t + 4, l.skip, take, 0, n, to);
    assert(ch.len() == 2 * count_eq(l.skip, take, 0, n));
    lemma_at_code_split(is, t, head + ch + bk, tl);
    lemma_at_code_split(is, t, head + ch, bk);
    lemma_at_code_split(is, t, head, ch);
    assert(t + (head + ch + bk).len() == rej);
    lemma_at(is, t, tt, 0);
    lemma_at(is, t, tt, 1);
    lemma_s_cmp21(is, c, mem);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_bc(is, c1, mem, Cond::Hs, nomatch_pc());
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    if x2 >= end {
        return (2, c2);
    }
    // The unit and its class.
    lemma_at(is, t, tt, 2);
    lemma_at(is, t, tt, 3);
    lemma_s_unit(is, c2, mem);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_s_class(is, c3, mem);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    lemma_then(is, c, c3, c4, mem, 3, 1);
    let w = c4.m.x[9];
    assert(w == mem.cls[mem.subj[x2] as int] as int);
    assert(0 <= w < n);
    // The class compares: to `go` when the skip takes the class, else to
    // `rej`.
    lemma_chain(is, c4, mem, t + 4, l.skip, take, 0, n, to);
    let hit = l.skip[w];
    let after = if hit == take {
        to
    } else {
        t + 4 + ch.len()
    };
    let k5 = choose|k: nat|
        #[trigger] exec_b(is, c4, mem, k) matches Some(d) && d.m.pc == after && d.m.x[2] == x2 && kept29(d, c4);
    let c5 = exec_b(is, c4, mem, k5)->0;
    lemma_then(is, c, c4, c5, mem, 4, k5);
    let mut j = (4 + k5) as nat;
    let mut c6 = c5;
    if !take && hit {
        // Past the compares onto `b go`.
        lemma_at(is, t + (head + ch).len(), bk, 0);
        lemma_s_b(is, c5, mem, go);
        c6 = exec_b(is, c5, mem, 1)->0;
        lemma_then(is, c, c5, c6, mem, j, 1);
        j = j + 1;
    }
    assert(c6.m.x[2] == x2);
    assert(regs_ok(c6.m) && c6.blk == c.blk && c6.fr == c.fr);
    assert(forall|i: int| 0 <= i < 32 && i != 2 && i != 9 ==> #[trigger] c6.m.x[i] == c.m.x[i]);
    if hit {
        // `go`: past the last start, no match; else the attempt's call.
        assert(c6.m.pc == go);
        assert(skip_to(mem, l.skip, x2, end) == x2);
        lemma_at(is, rej, tl, 2);
        lemma_at(is, rej, tl, 3);
        lemma_s_cmpreg(is, c6, mem, 2, 11);
        let c7 = exec_b(is, c6, mem, 1)->0;
        lemma_s_bc(is, c7, mem, Cond::Hi, nomatch_pc());
        let c8 = exec_b(is, c7, mem, 1)->0;
        lemma_then(is, c, c6, c7, mem, j, 1);
        lemma_then(is, c, c7, c8, mem, j + 1, 1);
        if x2 > c.m.x[11] {
            return ((j + 2) as nat, c8);
        }
        assert(chg_insns(go + 2, 1) == seq![Insn::SubsW8 { imm: 1 }, bc(go + 3, Cond::Lo, bail_pc())]);
        assert(at_code(is, go + 2, chg_insns(go + 2, 1))) by {
            lemma_at(is, rej, tl, 4);
            lemma_at(is, rej, tl, 5);
        }
        let (j9, c9) = lemma_charge(is, c8, mem, go + 2, 1);
        lemma_then(is, c, c8, c9, mem, j + 2, j9);
        return ((j + 2 + j9) as nat, c9);
    }
    // `rej`: the start one on, and the loop's head again.
    assert(c6.m.pc == rej);
    lemma_at(is, rej, tl, 0);
    lemma_at(is, rej, tl, 1);
    lemma_s_add2(is, c6, mem);
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_s_b(is, c7, mem, t);
    let c8 = exec_b(is, c7, mem, 1)->0;
    lemma_then(is, c, c6, c7, mem, j, 1);
    lemma_then(is, c, c7, c8, mem, j + 1, 1);
    assert(skip_to(mem, l.skip, x2, end) == skip_to(mem, l.skip, x2 + 1, end));
    let (j10, c10) = lemma_skip_loop(is, c8, mem, l, t);
    lemma_then(is, c, c8, c10, mem, j + 2, j10);
    ((j + 2 + j10) as nat, c10)
}


// ---- Why a start the skip steps over fails ----

/// A run of `p` from `c`, among the writes before the first unit test
/// ([`lead_end`]), with no choice point, ends only with fuel for the
/// writes left and one step more.
pub(crate) proof fn lemma_lead_fuel(p: Program<u8>, v: AttemptView<u8>, c: Config, n: nat)
    requires
        0 <= c.pc <= lead_end(p, 0),
        lead_end(p, c.pc) == lead_end(p, 0),
        vm_run_c(p, v, c, Seq::<ChoiceC>::empty(), n) is Some,
    ensures
        n >= lead_end(p, 0) - c.pc + 1,
    decreases lead_end(p, 0) - c.pc,
{
    reveal_with_fuel(vm_run_c, 1);
    if c.pc < lead_end(p, 0) {
        assert(0 <= c.pc < p.insts@.len() && write_inst(p.insts@[c.pc]));
        let inst = p.insts@[c.pc];
        assert(state_step(inst, c) is Some);
        let m = state_step(inst, c)->0;
        assert(m.pc == c.pc + 1);
        assert(lead_end(p, c.pc + 1) == lead_end(p, c.pc));
        lemma_lead_fuel(p, v, m, (n - 1) as nat);
    }
}

/// An attempt of `p` (outside UTF mode, its instructions as layer 1
/// encodes them) from `c`, among the writes before the first unit test,
/// at a start whose unit the test rejects, or at the window's end, fails
/// with fuel for the writes left and the test.
pub(crate) proof fn lemma_rejected(p: Program<u8>, l: BtLay, v: AttemptView<u8>, c: Config)
    requires
        !p.utf,
        first_test(p),
        p.insts@.len() < 0x1000,
        forall|k: int| 0 <= k < p.insts@.len() ==> #[trigger] inst_ok(p, l, k),
        c.regs.len() == l.nregs,
        c.slots.len() == l.nslots,
        l.nslots == 2 * (p.captures + 1),
        0 <= c.pc <= lead_end(p, 0),
        lead_end(p, c.pc) == lead_end(p, 0),
        0 <= c.pos,
        c.pos >= v.s.len() || !unit_ok(p, first_item(p), 0, v.s[c.pos] as int),
    ensures
        vm_run_c(p, v, c, Seq::<ChoiceC>::empty(), (lead_end(p, 0) - c.pc + 1) as nat) == Some(None::<Found>),
    decreases lead_end(p, 0) - c.pc,
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
    let kk = lead_end(p, 0);
    if c.pc < kk {
        assert(0 <= c.pc < p.insts@.len() && write_inst(p.insts@[c.pc]));
        let inst = p.insts@[c.pc];
        assert(inst_ok(p, l, c.pc));
        reveal(inst_ok);
        assert(state_step(inst, c) is Some);
        let m = state_step(inst, c)->0;
        assert(m.pc == c.pc + 1 && m.pos == c.pos);
        assert(m.regs.len() == c.regs.len() && m.slots.len() == c.slots.len());
        assert(lead_end(p, c.pc + 1) == lead_end(p, c.pc));
        lemma_rejected(p, l, v, m);
        assert((kk - c.pc + 1) as nat - 1 == (kk - m.pc + 1) as nat);
        return;
    }
    let s = v.s;
    let pos = c.pos;
    let item = first_item(p);
    assert(c.pc == kk);
    // The test's first unit fails at the start: the item does not match.
    assert(item_ok(p, item, true));
    lemma_item_spec(p, item, s, pos);
    assert(item_units(p, item) >= 1);
    assert(!units_hold(p, item, s, pos, 0)) by {
        if units_hold(p, item, s, pos, 0) {
            assert(0 <= pos + 0 < s.len() && unit_ok(p, item, 0, s[pos + 0] as int));
        }
    }
    assert(local_item_spec(p, s, pos, item) is None);
    let st = Seq::<ChoiceC>::empty();
    assert(vm_back_c(p, v, st, 0) == Some(None::<Found>));
    assert(c.pc == kk && 0 <= kk < p.insts@.len());
    match p.insts@[kk] {
        Inst::RepeatOne { min, max, mode } => {
            assert(rep_local(p, kk)) by {
                reveal(rep_local);
            }
            reveal_with_fuel(take_run, 2);
            let want = crate::vm::spec::rep_want(min, max, mode);
            assert(take_run(p, s, item, pos, want).0 == 0);
            assert(take_run(p, s, item, pos, min as nat).0 == 0);
            assert(rep_start(p, s, kk, pos, min, max, mode) == RepNext::Fail);
            assert(vm_rep_c(p, v, c, RepNext::Fail, st, 0) == vm_back_c(p, v, st, 0));
            assert(vm_run_c(p, v, c, st, 1) == vm_rep_c(p, v, c, rep_start(p, s, kk, pos, min, max, mode), st, 0));
        },
        _ => {
            assert(p.insts@[kk] == item);
            assert(crate::vm::spec::local_item(item));
            assert(vm_run_c(p, v, c, st, 1) == vm_back_c(p, v, st, 0));
        },
    }
}

/// A class of ASCII characters ([`ascii_class`]) holds no character at or
/// above 0x80: no bit is set there, no range reaches it, and there is no
/// property or negation.
pub(crate) proof fn lemma_ascii_class(cl: Class, c: u32)
    requires
        ascii_class(cl),
        c >= 0x80,
    ensures
        !class_member(cl, c),
{
    assert(!cl.has_bit(c)) by {
        if c < 256 {
            assert(16 <= (c >> 3) && (c >> 3) < 32) by (bit_vector)
                requires
                    0x80 <= c && c < 256,
            ;
            let b = cl.bits[(c >> 3) as int];
            assert(b == 0);
            assert(b == 0 ==> b & (1u8 << (c & 7)) == 0) by (bit_vector);
        }
    }
    assert(!in_ranges(cl.ranges@, c)) by {
        if in_ranges(cl.ranges@, c) {
            let j = choose|j: int| 0 <= j < cl.ranges@.len() && #[trigger] cl.ranges@[j].0 <= c && c <= cl.ranges@[j].1;
            assert(cl.ranges@[j].1 < 0x80);
        }
    }
}

/// The first unit test of an ASCII-led program ([`ascii_led`]) passes no
/// unit at or above 0x80, outside UTF mode as in it.
pub(crate) proof fn lemma_led_units(p: Program<u8>, u: int)
    requires
        ascii_led(p),
        0x80 <= u < 256,
    ensures
        !unit_ok(p, first_item(p), 0, u),
{
    if let Inst::Class(i) = first_item(p) {
        lemma_ascii_class(p.classes@[i as int], u as u32);
    }
}

/// The first unit test of an ASCII-led program ([`ascii_led`]) fails in
/// UTF mode at a start whose unit is at or above 0x80, or at the window's
/// end: the character
/// read there is not below 0x80 (`vm::spec::lemma_ascii_read`), and the
/// item passes none that is not; a literal's first unit is below 0x80.
pub(crate) proof fn lemma_led_item(p: Program<u8>, s: Seq<u8>, pos: int)
    requires
        p.utf,
        ascii_led(nonutf(p)),
        0 <= pos <= s.len(),
        pos < s.len() ==> s[pos] >= 0x80,
    ensures
        local_item_spec(p, s, pos, first_item(nonutf(p))) is None,
{
    let item = first_item(nonutf(p));
    match item {
        Inst::Literal(i) => {
            let q = nonutf(p);
            assert(q.literals == p.literals);
            let lit = p.literals@[i as int]@;
            assert(1 <= lit.len() && lit[0] < 0x80);
            reveal(literal_spec);
            if literal_spec(s, pos, lit) {
                assert(s.subrange(pos, pos + lit.len())[0] == s[pos]);
            }
        },
        _ => {
            if let Some((c, n)) = char_at_spec(s, true, pos) {
                if c < 0x80 {
                    lemma_ascii_read(s, true, pos, c, n);
                } else if let Inst::Class(i) = item {
                    lemma_ascii_class(p.classes@[i as int], c);
                }
            }
        },
    }
}

/// An attempt of a UTF program from `c`, among the writes before its
/// first unit test, at a start whose unit is at or above 0x80, fails at
/// that test when the program is ASCII-led ([`ascii_led`],
/// [`lemma_led_item`]), within the steps the attempt of `nonutf(p)` from
/// `c` over the view `w` takes to end: the writes step the same in either
/// mode and over any view. At the window's end the test fails too (the
/// view cut at a fragment's end, #835).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_led_rejects(p: Program<u8>, v: AttemptView<u8>, w: AttemptView<u8>, c: Config, n: nat)
    requires
        p.utf,
        p.insts@.len() < 0x1000,
        ascii_led(nonutf(p)),
        0 <= c.pc <= lead_end(nonutf(p), 0),
        lead_end(nonutf(p), c.pc) == lead_end(nonutf(p), 0),
        0 <= c.pos <= v.s.len(),
        c.pos < v.s.len() ==> v.s[c.pos] >= 0x80,
        vm_run_c(nonutf(p), w, c, Seq::<ChoiceC>::empty(), n) is Some,
    ensures
        vm_run_c(p, v, c, Seq::<ChoiceC>::empty(), n) == Some(None::<Found>),
    decreases lead_end(nonutf(p), 0) - c.pc,
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
    let q = nonutf(p);
    let kk = lead_end(q, 0);
    let st = Seq::<ChoiceC>::empty();
    assert(n >= 1);
    let f = (n - 1) as nat;
    if c.pc < kk {
        assert(0 <= c.pc < q.insts@.len() && write_inst(q.insts@[c.pc]));
        let inst = q.insts@[c.pc];
        assert(p.insts@[c.pc] == inst);
        assert(state_step(inst, c) is Some);
        let m = state_step(inst, c)->0;
        assert(m.pc == c.pc + 1 && m.pos == c.pos);
        assert(lead_end(q, c.pc + 1) == lead_end(q, c.pc));
        assert(vm_run_c(q, w, c, st, n) == vm_run_c(q, w, m, st, f));
        lemma_led_rejects(p, v, w, m, f);
        assert(vm_run_c(p, v, c, st, n) == vm_run_c(p, v, m, st, f));
        return;
    }
    let item = first_item(q);
    lemma_led_item(p, v.s, c.pos);
    assert(vm_back_c(p, v, st, f) == Some(None::<Found>));
    assert(c.pc == kk && 0 <= kk < q.insts@.len());
    match q.insts@[kk] {
        Inst::RepeatOne { min, max, mode } => {
            assert(p.insts@[kk] == q.insts@[kk]);
            assert(p.insts@[kk + 1] == item);
            assert(rep_local(p, kk)) by {
                reveal(rep_local);
                assert(item_ok(q, item, false));
                assert(crate::vm::spec::moves(p, item));
            }
            reveal_with_fuel(take_run, 2);
            let want = crate::vm::spec::rep_want(min, max, mode);
            assert(take_run(p, v.s, item, c.pos, want).0 == 0);
            assert(rep_start(p, v.s, kk, c.pos, min, max, mode) == RepNext::Fail);
            assert(vm_rep_c(p, v, c, RepNext::Fail, st, f) == vm_back_c(p, v, st, f));
        },
        _ => {
            assert(p.insts@[kk] == item);
            assert(crate::vm::spec::local_item(item));
        },
    }
}

/// [`lemma_led_rejects`] for the run with verbs (`vm_run_cv`, BT-u-cv):
/// the writes and the first unit test step as in `vm_run_c`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_led_rejects_cv(p: Program<u8>, v: AttemptView<u8>, w: AttemptView<u8>, c: Config, n: nat)
    requires
        p.utf,
        p.insts@.len() < 0x1000,
        ascii_led(nonutf(p)),
        0 <= c.pc <= lead_end(nonutf(p), 0),
        lead_end(nonutf(p), c.pc) == lead_end(nonutf(p), 0),
        0 <= c.pos <= v.s.len(),
        c.pos < v.s.len() ==> v.s[c.pos] >= 0x80,
        crate::vm::spec::vm_run_cv(nonutf(p), w, c, Seq::<ChoiceC>::empty(), n) is Some,
    ensures
        crate::vm::spec::vm_run_cv(p, v, c, Seq::<ChoiceC>::empty(), n) == Some(crate::vm::spec::Ended::NoMatch),
    decreases lead_end(nonutf(p), 0) - c.pc,
{
    reveal_with_fuel(crate::vm::spec::vm_run_cv, 1);
    reveal_with_fuel(crate::vm::spec::vm_back_cv, 1);
    reveal_with_fuel(crate::vm::spec::vm_rep_cv, 1);
    let q = nonutf(p);
    let kk = lead_end(q, 0);
    let st = Seq::<ChoiceC>::empty();
    assert(n >= 1);
    let f = (n - 1) as nat;
    if c.pc < kk {
        assert(0 <= c.pc < q.insts@.len() && write_inst(q.insts@[c.pc]));
        let inst = q.insts@[c.pc];
        assert(p.insts@[c.pc] == inst);
        assert(state_step(inst, c) is Some);
        let m = state_step(inst, c)->0;
        assert(m.pc == c.pc + 1 && m.pos == c.pos);
        assert(lead_end(q, c.pc + 1) == lead_end(q, c.pc));
        assert(crate::vm::spec::vm_run_cv(q, w, c, st, n) == crate::vm::spec::vm_run_cv(q, w, m, st, f));
        lemma_led_rejects_cv(p, v, w, m, f);
        assert(crate::vm::spec::vm_run_cv(p, v, c, st, n) == crate::vm::spec::vm_run_cv(p, v, m, st, f));
        return;
    }
    let item = first_item(q);
    lemma_led_item(p, v.s, c.pos);
    assert(crate::vm::spec::vm_back_cv(p, v, st, f) == Some(crate::vm::spec::Ended::NoMatch));
    assert(c.pc == kk && 0 <= kk < q.insts@.len());
    match q.insts@[kk] {
        Inst::RepeatOne { min, max, mode } => {
            assert(p.insts@[kk] == q.insts@[kk]);
            assert(p.insts@[kk + 1] == item);
            assert(rep_local(p, kk)) by {
                reveal(rep_local);
                assert(item_ok(q, item, false));
                assert(crate::vm::spec::moves(p, item));
            }
            reveal_with_fuel(take_run, 2);
            let want = crate::vm::spec::rep_want(min, max, mode);
            assert(take_run(p, v.s, item, c.pos, want).0 == 0);
            assert(rep_start(p, v.s, kk, c.pos, min, max, mode) == RepNext::Fail);
            assert(crate::vm::spec::vm_rep_cv(p, v, c, RepNext::Fail, st, f) == crate::vm::spec::vm_back_cv(p, v, st, f));
        },
        _ => {
            assert(p.insts@[kk] == item);
            assert(crate::vm::spec::local_item(item));
        },
    }
}

/// The run [`lemma_rejected`] describes reads below 0x80
/// ([`reads_ascii`]) when the start's unit is: it reads only that unit,
/// the first unit test's, and the writes before read none.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rejected_reads(p: Program<u8>, l: BtLay, v: AttemptView<u8>, c: Config)
    requires
        !p.utf,
        first_test(p),
        p.insts@.len() < 0x1000,
        forall|k: int| 0 <= k < p.insts@.len() ==> #[trigger] inst_ok(p, l, k),
        c.regs.len() == l.nregs,
        c.slots.len() == l.nslots,
        l.nslots == 2 * (p.captures + 1),
        0 <= c.pc <= lead_end(p, 0),
        lead_end(p, c.pc) == lead_end(p, 0),
        0 <= c.pos,
        c.pos >= v.s.len() || !unit_ok(p, first_item(p), 0, v.s[c.pos] as int),
        c.pos >= v.s.len() || v.s[c.pos] < 0x80,
    ensures
        reads_ascii(p, v, c, Seq::<ChoiceC>::empty(), (lead_end(p, 0) - c.pc + 1) as nat),
    decreases lead_end(p, 0) - c.pc,
{
    reveal_with_fuel(reads_ascii, 1);
    reveal_with_fuel(reads_back, 1);
    reveal_with_fuel(reads_rep, 1);
    let kk = lead_end(p, 0);
    if c.pc < kk {
        assert(0 <= c.pc < p.insts@.len() && write_inst(p.insts@[c.pc]));
        let inst = p.insts@[c.pc];
        assert(inst_ok(p, l, c.pc));
        reveal(inst_ok);
        assert(state_step(inst, c) is Some);
        let m = state_step(inst, c)->0;
        assert(m.pc == c.pc + 1 && m.pos == c.pos);
        assert(m.regs.len() == c.regs.len() && m.slots.len() == c.slots.len());
        assert(lead_end(p, c.pc + 1) == lead_end(p, c.pc));
        lemma_rejected_reads(p, l, v, m);
        assert((kk - c.pc + 1) as nat - 1 == (kk - m.pc + 1) as nat);
        return;
    }
    let s = v.s;
    let pos = c.pos;
    let item = first_item(p);
    assert(c.pc == kk);
    assert(item_ok(p, item, true));
    lemma_item_spec(p, item, s, pos);
    assert(item_units(p, item) >= 1);
    assert(!units_hold(p, item, s, pos, 0)) by {
        if units_hold(p, item, s, pos, 0) {
            assert(0 <= pos + 0 < s.len() && unit_ok(p, item, 0, s[pos + 0] as int));
        }
    }
    assert(local_item_spec(p, s, pos, item) is None);
    assert(item_reads(p, s, pos, item));
    let st = Seq::<ChoiceC>::empty();
    assert(reads_back(p, v, st, 0));
    assert(c.pc == kk && 0 <= kk < p.insts@.len());
    match p.insts@[kk] {
        Inst::RepeatOne { min, max, mode } => {
            assert(rep_local(p, kk)) by {
                reveal(rep_local);
            }
            reveal_with_fuel(take_run, 2);
            reveal_with_fuel(run_reads, 2);
            let want = crate::vm::spec::rep_want(min, max, mode);
            assert(run_reads(p, s, item, pos, want));
            assert(take_run(p, s, item, pos, want).0 == 0);
            assert(take_run(p, s, item, pos, min as nat).0 == 0);
            assert(rep_start(p, s, kk, pos, min, max, mode) == RepNext::Fail);
            assert(reads_rep(p, v, c, RepNext::Fail, st, 0));
        },
        _ => {
            assert(p.insts@[kk] == item);
            assert(crate::vm::spec::local_item(item));
        },
    }
}

} // verus!
