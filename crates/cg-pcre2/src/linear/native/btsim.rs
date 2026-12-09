//! JS3' for the backtracking profile (docs/jit.md
//! section 3.9): the code [`btenc`](super::btenc) emits for a VM program
//! answers as the VM spec's state-model run, `vm_run_c`.
//!
//! The checker's memory-safety model (`check::step`) reads every loaded
//! value as arbitrary. Here the machine reads memory and writes it
//! ([`step_b`]): the subject and the class map, which the code only reads,
//! and the block's words and the frame region's words, which it reads
//! and writes. A run's answer can then be compared with `vm_run_c`.
//!
//! The comparison is translation validation, as JS3's is: [`bt_code`]
//! says that the code holds, at each VM instruction's head word, that
//! instruction's template ([`tmpl`]), with the backtrack routine
//! ([`back_insns`]) and each site's resume template ([`resume_insns`])
//! where the layout ([`BtLay`]) puts them. `btvalidate::validate_bt`
//! rebuilds every template from the program and proves `bt_code`.

// `BMem`, `Bm` and `BtLay` are ghost: they exist only in proofs.
#![allow(missing_debug_implementations)]

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btenc::{
    B_AT, B_END, B_ENDANCHORED, B_FLOOR, B_HI, B_NOTBOL, B_NOTEMPTY, B_NOTEMPTY_ATSTART, B_NOTEOL,
    B_OFFSET, B_UNSET, B_ZERO, MAX_WORDS, V0,
};
#[cfg(verus_keep_ghost)]
use super::btscope::{vk_code, vscope, vscope_m};
use super::check::Mach;
#[cfg(verus_keep_ghost)]
use super::check::{Cond, Insn, step};
#[cfg(verus_keep_ghost)]
use super::lanes::{
    and_lanes, clz64, cmhi_lanes, cmhs_lanes, le64, lew, orr_lanes, rbit64, shrn_lanes, sub_lanes,
    umaxv_lanes,
};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, rel19, rel26};
#[cfg(verus_keep_ghost)]
use super::vsim::vset;
#[cfg(verus_keep_ghost)]
use crate::vm::prog::{Anchor, Condition, Inst, LookKind, Newline, Program, RepeatMode};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    VerbKind, ctx_ok, look_g_at, look_gc_at, look1_at, no_cond, no_count, no_verb, plain,
    verb_kind, verb_kind_m, word_spec,
};
#[cfg(verus_keep_ghost)]
use crate::vm::verify::class_member;

verus! {

// ---- The memory model ----

/// What the code reads and never writes: the subject (the attempt's
/// window) and the class map; the 64 bytes past the class map (the
/// vector skip's ranges' constants, `ldp q16, q17, [x5, #256]` and `ldp
/// q18, q19, [x5, #288]`); and where the frame region starts, which
/// the frame forms' addresses are relative to. For the proofs only, as no
/// step reads them (BT-F): the start of the attempt the code runs, the
/// search's last start, and the calls the search started with.
#[allow(dead_code)]
pub(crate) ghost struct BMem {
    pub subj: Seq<u8>,
    pub cls: Seq<u8>,
    pub vk: Seq<u8>,
    /// The fold table past the vector constants (BT-ref-i): the tables'
    /// lower-case map, 256 bytes at `x5 + FOLD`.
    pub fold: Seq<u8>,
    pub frames: int,
    pub at: int,
    pub hi: int,
    pub k: int,
    /// The last mark the search carries into the attempt (BT-mark part
    /// 3): `vm_run_csm`'s `last`, the mark a no-match answer reports. No
    /// step reads it; the block's `B_LAST` word holds its encoding for a
    /// layout with marks.
    pub last: int,
}

/// A machine state with the words it reads and writes: the block's, by
/// index, and the frame region's, by index from its base, and
/// the vector registers.
#[allow(dead_code)]
pub(crate) ghost struct Bm {
    pub m: Mach,
    pub blk: Seq<int>,
    pub fr: Seq<int>,
    /// The vector registers, 16 lanes each (the vector skip).
    pub v: spec_fn(int) -> Seq<u8>,
}

/// The frame region word `[xB, #8k]` addresses, `b` the base register's
/// value.
pub(crate) open spec fn fr_word(mem: BMem, b: int, k: u32) -> int {
    (b - mem.frames) / 8 + k as int
}

/// The value `i` loads from `c`; 0 for an instruction that loads none.
pub(crate) open spec fn loaded_b(c: Bm, i: Insn, mem: BMem) -> int {
    let x = c.m.x;
    match i {
        Insn::LdrbSubject { m, .. } => mem.subj[x[m as int]] as int,
        Insn::LdrbTable { t, .. } => if t == 9 {
            mem.cls[x[t as int]] as int
        } else {
            mem.fold[x[t as int] - super::btcheck::FOLD] as int
        },
        Insn::LdrBlk { k, .. } => c.blk[k as int],
        Insn::FrLdr { k, .. } => c.fr[fr_word(mem, x[16], k)],
        Insn::FmovW10 => lew((c.v)(5)),
        Insn::FmovX10 => le64((c.v)(5)) as int,
        Insn::Rbit => rbit64(x[10] as u64) as int,
        Insn::Clz => clz64(x[10] as u64) as int,
        _ => 0,
    }
}

/// The vector registers after the vector form `i` from `c` (S-jit-2, as
/// `vsim::vregs` for the linear profile): `ldr q0, [x0, x2]` reads 16
/// subject units at x2, `ldp q(16 + 2k), q(17 + 2k), [x5, #256 + 32k]` range
/// `k`'s 32 bytes past the class map, and the rest write one register with their `lanes` function
/// of the registers they name.
pub(crate) open spec fn vregs_b(c: Bm, i: Insn, mem: BMem) -> spec_fn(int) -> Seq<u8> {
    let v = c.v;
    let x = c.m.x;
    match i {
        Insn::LdrQ => vset(v, 0, mem.subj.subrange(x[2], x[2] + 16)),
        Insn::LdpQCls { k } => vset(
            vset(v, 16 + 2 * k, mem.vk.subrange(32 * k, 32 * k + 16)),
            17 + 2 * k,
            mem.vk.subrange(32 * k + 16, 32 * k + 32),
        ),
        Insn::VSub { m } => vset(v, 1, sub_lanes(v(0), v(m as int))),
        Insn::VCmhs { i: d, n } => vset(v, d as int, cmhs_lanes(v(n as int), v(1))),
        Insn::VCmhi { i: d, m } => vset(v, d as int, cmhi_lanes(v(1), v(m as int))),
        Insn::Shrn => vset(v, 5, shrn_lanes(v(4))),
        Insn::VOrr => vset(v, 4, orr_lanes(v(4), v(1))),
        Insn::VAnd => vset(v, 4, and_lanes(v(4), v(1))),
        Insn::Umaxv => vset(v, 5, umaxv_lanes(v(4))),
        _ => v,
    }
}

/// The forms that write a vector register.
pub(crate) open spec fn vec_b(i: Insn) -> bool {
    i is LdrQ || i is LdpQCls || i is VSub || i is VCmhs || i is VCmhi || i is Shrn || i is VOrr || i is VAnd
        || i is Umaxv
}

/// `i` run from `c` with memory `mem` (S-jit-2 with memory, as JS3's
/// `sim::step_c`): the checker's [`step`] with the loaded value, and the
/// stores into the block and the frame region.
#[verifier::opaque]
pub(crate) open spec fn step_b(c: Bm, i: Insn, mem: BMem) -> Option<Bm> {
    match step(c.m, i, loaded_b(c, i, mem)) {
        None => None,
        Some(m) => {
            let x = c.m.x;
            Some(
                match i {
                    Insn::StrBlk { t, k } => Bm { m, blk: c.blk.update(k as int, x[t as int]), ..c },
                    Insn::FrStr { t, k } => Bm { m, fr: c.fr.update(fr_word(mem, x[6], k), x[t as int]), ..c },
                    _ => if vec_b(i) {
                        Bm { m, v: vregs_b(c, i, mem), ..c }
                    } else {
                        Bm { m, ..c }
                    },
                },
            )
        },
    }
}

/// A run reads none of the memory's ghost words (BT-F): two memories
/// with the same subject, class map and frame region run alike.
pub(crate) proof fn lemma_exec_b_mem(is: Seq<Insn>, c: Bm, m1: BMem, m2: BMem, k: nat)
    requires
        m1.subj == m2.subj,
        m1.cls == m2.cls,
        m1.vk == m2.vk,
        m1.fold == m2.fold,
        m1.frames == m2.frames,
    ensures
        exec_b(is, c, m1, k) == exec_b(is, c, m2, k),
    decreases k,
{
    if k > 0 && 0 <= c.m.pc < is.len() {
        reveal(step_b);
        assert(step_b(c, is[c.m.pc], m1) == step_b(c, is[c.m.pc], m2));
        if let Some(n) = step_b(c, is[c.m.pc], m1) {
            lemma_exec_b_mem(is, n, m1, m2, (k - 1) as nat);
        }
    }
}

/// `k` steps of the code `is` from `c`: `None` once it returns or leaves
/// the code.
pub(crate) open spec fn exec_b(is: Seq<Insn>, c: Bm, mem: BMem, k: nat) -> Option<Bm>
    decreases k,
{
    if k == 0 {
        Some(c)
    } else if 0 <= c.m.pc < is.len() {
        match step_b(c, is[c.m.pc], mem) {
            None => None,
            Some(n) => exec_b(is, n, mem, (k - 1) as nat),
        }
    } else {
        None
    }
}

// ---- The layout ----

/// Where the encoder put each part of the code, and what it knows of the
/// program: each instruction's head word, the backtrack routine's, each
/// site's resume template, each instruction's site (-1 for none) and data
/// word, each site's instruction, the class sets each unit test passes
/// (per instruction, per unit), the class map, the variables, the VM's
/// frame and trail bytes, the program's data words, and each instruction's
/// charge (`chg`, the calls its head charges, 0 for none) with the calls
/// charged ahead for it and the rest of its block (`pre`); and the next
/// start's skip (BT-F): whether a start whose unit is of each class may
/// match, empty for no skip; and whether the skip scans 16 units a
/// step for the units of one range, `vlo` and the `vspan` after it, as its
/// classes take, or with `vec2` of two, the second `vlo2` and `vspan2`.
/// The groups' marks (BT-group) have the last sites: those at or above
/// `m0` are marks, those at or above `l0` lookarounds' marks.
#[allow(dead_code)]
pub(crate) ghost struct BtLay {
    pub heads: Seq<int>,
    pub back: int,
    pub res: Seq<int>,
    pub site: Seq<int>,
    pub sitek: Seq<int>,
    pub dw: Seq<int>,
    pub ins: Seq<Seq<Seq<bool>>>,
    pub cls: Seq<u8>,
    pub ncl: int,
    pub nslots: int,
    pub nregs: int,
    pub fb: int,
    pub ub: int,
    pub data: Seq<int>,
    pub chg: Seq<int>,
    pub pre: Seq<int>,
    pub skip: Seq<bool>,
    pub bail: bool,
    pub vec: bool,
    pub vlo: int,
    pub vspan: int,
    pub vec2: bool,
    pub vlo2: int,
    pub vspan2: int,
    pub m0: int,
    pub l0: int,
    /// The first call's site and the first return's (BT-recurse): the
    /// calls' sites are `c0..e0`, the returns' `e0..m0`.
    pub c0: int,
    pub e0: int,
    pub ctx: Seq<int>,
    pub verbs: bool,
    pub fold: Seq<u8>,
    /// The program has a non-atomic lookaround (BT-napl, `btnapl`): its
    /// marks and closed markers are frames.
    pub napl: bool,
    /// The program's code narrows the subject view (BT-view, for BT-scs's
    /// scanned groups), under its admission (`btscs::scs_adm`).
    pub scs: bool,
    /// The program sets a mark (BT-mark, design-verbs 3.2): its variables
    /// end with the mark ([`vmark`]), and `B_LAST` ([`blast`]) follows
    /// them.
    pub mark: bool,
    /// The program has a recursion's instruction (BT-link): the call
    /// link's word ([`blink`]) follows the variables and `B_LAST`.
    pub rec: bool,
}

/// The call link's word (BT-link): one in a program with recursion, none
/// otherwise.
pub(crate) open spec fn rk(l: BtLay) -> int {
    if l.rec {
        1
    } else {
        0
    }
}

/// The call link's block word (BT-link, `btlink`): past the variables
/// and `B_LAST`, outside every snapshot, in a program with recursion.
pub(crate) open spec fn blink(l: BtLay) -> int {
    V0 + nv(l) + mk(l)
}

/// The mark's words (BT-mark): the mark variable and `B_LAST`, one each
/// in a program that sets a mark, none otherwise.
pub(crate) open spec fn mk(l: BtLay) -> int {
    if l.mark {
        1
    } else {
        0
    }
}

/// The variables: the slots, the registers, the match start and, in a
/// program that sets a mark, the mark.
pub(crate) open spec fn nv(l: BtLay) -> int {
    l.nslots + l.nregs + 1 + mk(l)
}

/// The block word of the match start.
pub(crate) open spec fn vstart(l: BtLay) -> int {
    V0 + l.nslots + l.nregs
}

/// The block word of the mark (BT-mark), the last variable of a program
/// that sets one.
pub(crate) open spec fn vmark(l: BtLay) -> int {
    V0 + l.nslots + l.nregs + 1
}

/// The no-match mark's word (`B_LAST`, BT-mark): past the variables,
/// outside every snapshot, in a program that sets a mark.
pub(crate) open spec fn blast(l: BtLay) -> int {
    V0 + nv(l)
}

/// The first data word: past the variables and, in a program that sets a
/// mark, `B_LAST`, and in a program with recursion, the call link's word
/// (BT-link).
pub(crate) open spec fn d0(l: BtLay) -> int {
    V0 + nv(l) + mk(l) + rk(l)
}

/// A frame's bytes.
pub(crate) open spec fn fsb_l(l: BtLay) -> int {
    8 * (4 + nv(l))
}

/// The sites.
pub(crate) open spec fn nsites(l: BtLay) -> int {
    l.sitek.len() as int
}

/// The exits and the prologue's places (`btenc::encode`'s entry).
pub(crate) open spec fn nomatch_pc() -> int {
    2
}

pub(crate) open spec fn bail_pc() -> int {
    4
}

/// The bail class's exit: status 3, the attempt at `B_AT` not decided.
pub(crate) open spec fn b3_pc() -> int {
    6
}

pub(crate) open spec fn start_pc() -> int {
    8
}

pub(crate) open spec fn head0_pc() -> int {
    10
}

// ---- The templates ----

/// `b` from `from` to `to`.
pub(crate) open spec fn b_to(from: int, to: int) -> Insn {
    Insn::B { imm: rel26(from, to) }
}

/// `b.cond` from `from` to `to`.
pub(crate) open spec fn bc(from: int, cond: Cond, to: int) -> Insn {
    Insn::BCond { cond, imm: rel19(from, to) }
}

/// `cbz wR` / `cbnz wR` from `from` to `to`.
pub(crate) open spec fn cbw(from: int, r: u32, nz: bool, to: int) -> Insn {
    Insn::CbW { r, nz, imm: rel19(from, to) }
}

/// `cbz xR` / `cbnz xR` from `from` to `to`.
pub(crate) open spec fn cbx(from: int, r: u32, nz: bool, to: int) -> Insn {
    Insn::CbX { r, nz, imm: rel19(from, to) }
}

/// The classes `c..n` with `ins[c] == take`.
pub(crate) open spec fn count_eq(ins: Seq<bool>, take: bool, c: int, n: int) -> int
    decreases n - c,
{
    if c >= n {
        0
    } else {
        (if ins[c] == take {
            1int
        } else {
            0int
        }) + count_eq(ins, take, c + 1, n)
    }
}

/// The compares of a unit test from `pc`: `cmp w9, #c; b.eq to` for each
/// class `c` of `c..n` with `ins[c] == take`.
pub(crate) open spec fn chain_insns(pc: int, ins: Seq<bool>, take: bool, c: int, n: int, to: int) -> Seq<Insn>
    decreases n - c,
{
    if c >= n {
        seq![]
    } else if ins[c] == take {
        seq![Insn::CmpImm { n: 9, imm: c as u32 }, bc(pc + 1, Cond::Eq, to)] + chain_insns(pc + 2, ins, take, c + 1, n, to)
    } else {
        chain_insns(pc, ins, take, c + 1, n, to)
    }
}

/// A unit test tests the classes in (else those out): the fewer.
pub(crate) open spec fn takes(ins: Seq<bool>, n: int) -> bool {
    count_eq(ins, true, 0, n) <= n - count_eq(ins, true, 0, n)
}

/// The bail class's compare at `pc` (the bail class: a UTF program's map
/// sends every unit at or above 0x80 to the last class, `n - 1`): to the
/// bail exit when the unit's class in w9 is it. Nothing without one.
/// Opaque, so the templates around it unfold without a case on `bb`; its
/// length is [`lemma_bchk_len`]'s.
#[verifier::opaque]
pub(crate) open spec fn bchk(pc: int, n: int, bb: bool) -> Seq<Insn> {
    if bb {
        seq![Insn::CmpImm { n: 9, imm: (n - 1) as u32 }, bc(pc + 1, Cond::Eq, b3_pc())]
    } else {
        seq![]
    }
}

/// The bail compare's words. Opaque as [`bchk`] is: within 0..=2
/// ([`lemma_bchk_len`]).
#[verifier::opaque]
pub(crate) open spec fn bk(bb: bool) -> int {
    if bb {
        2
    } else {
        0
    }
}

/// [`bchk`]'s length.
pub(crate) broadcast proof fn lemma_bchk_len(pc: int, n: int, bb: bool)
    ensures
        #[trigger] bchk(pc, n, bb).len() == bk(bb),
        0 <= bk(bb) <= 2,
{
    reveal(bchk);
    reveal(bk);
}

/// [`bk`] is 0 or 2.
pub(crate) broadcast proof fn lemma_bk(bb: bool)
    ensures
        0 <= #[trigger] bk(bb) <= 2,
{
    reveal(bk);
}

/// [`bk`], computed.
pub(crate) fn bk_x(bb: bool) -> (r: usize)
    ensures
        r as int == bk(bb),
        r <= 2,
{
    reveal(bk);
    if bb {
        2
    } else {
        0
    }
}

/// The unit test at `q` (`btenc::unit_test`) of the unit set whose
/// classes are `ins` (of the map's `n`): to `fail` at the window's end or
/// when the unit's class is not in `ins`, else on past the unit. A set of
/// every class reads no unit. With the bail class (`bb`), its compare
/// follows the unit's class ([`bchk`]).
#[verifier::opaque]
pub(crate) open spec fn ut_insns(q: int, ins: Seq<bool>, n: int, bb: bool, fail: int) -> Seq<Insn> {
    let k = count_eq(ins, true, 0, n);
    if k >= n {
        seq![Insn::CmpX2X1, bc(q + 1, Cond::Hs, fail), Insn::AddX2]
    } else {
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
        seq![
            Insn::CmpX2X1,
            bc(q + 1, Cond::Hs, fail),
            Insn::LdrbSubject { t: 9, m: 2 },
            Insn::LdrbTable { t: 9, b: 5 },
        ] + bchk(q + 4, n, bb) + chain_insns(
            h,
            ins,
            take,
            0,
            n,
            if take {
                ok
            } else {
                fail
            },
        ) + (if take {
            seq![b_to(ok - 1, fail)]
        } else {
            seq![]
        }) + seq![Insn::AddX2]
    }
}

/// The unit tests `j..` of a local item at `q`, each to `fail`.
pub(crate) open spec fn units_insns(q: int, sets: Seq<Seq<bool>>, j: int, n: int, bb: bool, fail: int) -> Seq<Insn>
    decreases sets.len() - j,
{
    if j >= sets.len() || j < 0 {
        seq![]
    } else {
        let t = ut_insns(q, sets[j], n, bb, fail);
        t + units_insns(q + t.len(), sets, j + 1, n, bb, fail)
    }
}

/// A one-step lookaround's unit test at `q` (`btenc::look_unit`): the
/// unit at the cursor x15, to `fail` at the window's end or when its class
/// is not in `ins` (of the map's `n`), else the cursor one on. The
/// position x2 does not move. With the bail class (`bb`, VS-look-U), its
/// compare follows the unit's class ([`bchk`]).
#[verifier::opaque]
pub(crate) open spec fn lut_insns(q: int, ins: Seq<bool>, n: int, bb: bool, fail: int) -> Seq<Insn> {
    let k = count_eq(ins, true, 0, n);
    if k >= n {
        seq![Insn::CmpReg { n: 15, m: 1 }, bc(q + 1, Cond::Hs, fail), Insn::AddImm { d: 15, n: 15, imm: 1 }]
    } else {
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
        seq![
            Insn::CmpReg { n: 15, m: 1 },
            bc(q + 1, Cond::Hs, fail),
            Insn::LdrbSubject { t: 9, m: 15 },
            Insn::LdrbTable { t: 9, b: 5 },
        ] + bchk(q + 4, n, bb) + chain_insns(
            h,
            ins,
            take,
            0,
            n,
            if take {
                ok
            } else {
                fail
            },
        ) + (if take {
            seq![b_to(ok - 1, fail)]
        } else {
            seq![]
        }) + seq![Insn::AddImm { d: 15, n: 15, imm: 1 }]
    }
}

/// A one-step lookaround's unit tests `j..` of its body at `q`, each to
/// `fail` ([`lut_insns`]).
pub(crate) open spec fn lunits_insns(q: int, sets: Seq<Seq<bool>>, j: int, n: int, bb: bool, fail: int) -> Seq<Insn>
    decreases sets.len() - j,
{
    if j >= sets.len() || j < 0 {
        seq![]
    } else {
        let t = lut_insns(q, sets[j], n, bb, fail);
        t + lunits_insns(q + t.len(), sets, j + 1, n, bb, fail)
    }
}

/// The class set of every class of the map's `n` but the last: with the
/// bail class, a unit test of it passes every unit below 0x80 and bails at
/// any other ([`look_at_insns`]' guard).
pub(crate) open spec fn gset(n: int) -> Seq<bool> {
    Seq::new(n as nat, |c: int| c != n - 1)
}

/// Where a one-step lookaround's body is read from, into x15 at `q`
/// (`btenc::lookaround`): the position for a lookahead; `len` units back
/// for a lookbehind, to `no` when that is below the block's floor word (a
/// position below `len` wraps x15 past the window, which the first unit
/// test sends to `no`). With the bail class (`bb`, a UTF program,
/// VS-look-U), a lookbehind first tests the unit before the position with
/// [`gset`]: a unit at or above 0x80 there bails, as the VM's walk back
/// over it may land elsewhere (`vm::spec::back_from`). With `w` (a body
/// `vm::spec::look1_utf_body` does not admit, BT-look1-un) the guard
/// tests every one of the `len` units before the position instead
/// (`btlookn::wguard_insns`).
/// Opaque, so a template's dispatch (`btvalidate::tmpl_b`, `btcert::lemma_body_some`)
/// does not unfold the guards; the lemmas of its own reveal it.
#[verifier::opaque]
pub(crate) open spec fn look_at_insns(q: int, behind: Option<u32>, no: int, n: int, bb: bool, w: bool) -> Seq<Insn> {
    match behind {
        Some(len) => seq![
            Insn::LdrBlk { t: 11, k: B_FLOOR },
            Insn::SubImm { d: 15, n: 2, imm: len },
            Insn::CmpReg { n: 11, m: 15 },
            bc(q + 3, Cond::Hi, no),
        ] + if bb {
            if w {
                super::btlookn::wguard_insns(q + 4, len, n, no)
            } else {
                seq![Insn::SubImm { d: 15, n: 2, imm: 1 }] + lut_insns(q + 5, gset(n), n, bb, no) + seq![
                    Insn::SubImm { d: 15, n: 2, imm: len },
                ]
            }
        } else {
            seq![]
        },
        None => seq![Insn::AddImm { d: 15, n: 2, imm: 0 }],
    }
}

/// The one-step lookaround (`spec::look1_at`) at `k`, at `q` past its
/// head's charge (`btenc::lookaround`): the body's unit tests
/// ([`lunits_insns`], its sets `l.ins[k + 1]`) from where
/// [`look_at_insns`] puts the cursor, then on to the instruction after its
/// `LookEnd` where the assertion holds, else to the backtrack routine. The
/// position does not move, and no frame is pushed. A `LookEnd`'s template
/// is the bail exit: only a branch into the lookaround's body reaches it,
/// and there `vm_run_c` has no answer.
pub(crate) open spec fn look_insns(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    if !look1_part(p, k) {
        // A lookaround the state model runs as a group (BT-group).
        group_insns(p, l, k, q)
    } else {
        look1_insns(p, l, k, q)
    }
}

/// The instruction at `k` is part of a one-step lookaround: its
/// `LookStart` or its `LookEnd`.
pub(crate) open spec fn look1_part(p: Program<u8>, k: int) -> bool {
    match p.insts@[k] {
        Inst::LookStart { .. } => look1_at(p, k),
        _ => k >= 2 && look1_at(p, k - 2),
    }
}

/// [`look_insns`] of a one-step lookaround.
pub(crate) open spec fn look1_insns(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    match p.insts@[k] {
        Inst::LookStart { look, .. } => {
            let cont = l.heads[k + 3];
            let (ok, no) = if look.negated {
                (l.back, cont)
            } else {
                (cont, l.back)
            };
            let behind = match look.kind {
                LookKind::Behind { max, .. } => Some(max),
                _ => None,
            };
            let a = look_at_insns(q, behind, no, l.ncl, l.bail, super::btlookn::look1_wide(p, k));
            let u = lunits_insns(q + a.len(), l.ins[k + 1], 0, l.ncl, l.bail, no);
            a + u + seq![b_to(q + a.len() + u.len(), ok)]
        },
        _ => seq![b_to(q, bail_pc())],
    }
}

// ---- Groups (BT-group) ----

/// The scan down the frame region for a group's mark at `q`
/// (`btenc::scan`): each step pops a frame (the pop guard, to the bail
/// exit with none left, and `mov x6, x16`), loads only its site and goes
/// on while the site is below `t`. The sites at or above [`BtLay`]'s `m0`
/// are marks, those at or above `l0` lookarounds' marks, so with `t` the
/// one or the other it stops at the topmost mark, or the topmost
/// lookaround's mark. The body's captures stay, as the VM's cut keeps
/// them, and x16 and x6 are left at the mark's frame: the stack cut to
/// below it.
pub(crate) open spec fn scan_insns(q: int, l: BtLay, t: int) -> Seq<Insn> {
    seq![
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 2, Cond::Lo, bail_pc()),
        Insn::Mov { d: 6, s: 16 },
        Insn::FrLdr { t: 9, k: 0 },
        Insn::CmpImm { n: 9, imm: t as u32 },
        bc(q + 6, Cond::Lo, q),
    ]
}

/// A scan's words.
pub(crate) open spec fn scan_len() -> int {
    7
}

/// Where a lookbehind group's body starts, at `q` (`btenc::group`): `len`
/// units back, into x15, to `no` when that is below the block's floor
/// word or, wrapping, past the window.
pub(crate) open spec fn gbehind_insns(q: int, len: u32, no: int) -> Seq<Insn> {
    seq![
        Insn::LdrBlk { t: 11, k: B_FLOOR },
        Insn::SubImm { d: 15, n: 2, imm: len },
        Insn::CmpReg { n: 11, m: 15 },
        bc(q + 3, Cond::Hi, no),
        Insn::CmpReg { n: 15, m: 1 },
        bc(q + 5, Cond::Hi, no),
    ]
}

/// A lookbehind group's start of length `max` that the wide guard checks
/// (BT-lbu-c, #1826): in UTF code (the bail class) and of a length above
/// zero, whose walk back in UTF mode steps over characters, which are
/// units where every unit it passes is below 0x80
/// (`vm::spec_lbu::lemma_behind_u_ascii`).
pub(crate) open spec fn gwide(l: BtLay, max: u32) -> bool {
    l.bail && max > 0
}

/// A lookbehind group's start with the wide guard (BT-lbu-c, [`gwide`]),
/// at `q`: the check ([`gbehind_insns`]), the guard over the `max` units
/// walked back (`btlookn::wguard_insns`), the push of the mark at
/// `site`, the move ([`gmove_insns`]) and the branch on to `h`. Opaque,
/// so that the proofs that unfold [`group_insns`] do not carry the
/// guard's words (a product of the length and a unit test's).
#[verifier::opaque]
pub(crate) open spec fn gwide_insns(q: int, max: u32, no: int, site: int, h: int, l: BtLay) -> Seq<Insn> {
    let o = 6 + super::btlookn::wguard_len(max as int, l.ncl);
    let p0 = q + o + rk(l) + push_len(l);
    gbehind_insns(q, max, no) + super::btlookn::wguard_insns(q + 6, max, l.ncl, no) + lk_ld(l) + push_insns(
        q + o + rk(l),
        site,
        l,
    ) + gmove_insns(p0) + seq![b_to(p0 + 5, h)]
}

/// BT-link S2: before a group's mark's push in a recursion layout, the
/// link into x14 (`ldr x14, [x3, #8L]`, [`blink`]), so the mark's word 2
/// keeps it. None otherwise.
pub(crate) open spec fn lk_ld(l: BtLay) -> Seq<Insn> {
    if l.rec {
        seq![Insn::LdrBlk { t: 14, k: blink(l) as u32 }]
    } else {
        seq![]
    }
}

/// BT-link S2: an `AtomicEnd`'s or a group `LookEnd`'s scan left x16 at
/// its mark's frame; in a recursion layout the link it kept back into
/// the block word (`ldr x11, [x16, #16]; str x11, [x3, #8L]`), as the
/// stack is cut below the mark. None otherwise.
pub(crate) open spec fn lk_rl(l: BtLay) -> Seq<Insn> {
    if l.rec {
        seq![Insn::FrLdr { t: 11, k: 2 }, Insn::StrBlk { t: 11, k: blink(l) as u32 }]
    } else {
        seq![]
    }
}

/// The position moved to x15 at `q`, through the result word `B_END`
/// (which only a match writes after it): `add x11, x15, #0; str x11;
/// ldr x2`, bounded again.
pub(crate) open spec fn gmove_insns(q: int) -> Seq<Insn> {
    seq![
        Insn::AddImm { d: 11, n: 15, imm: 0 },
        Insn::StrBlk { t: 11, k: B_END },
        Insn::LdrBlk { t: 2, k: B_END },
        Insn::CmpX2X1,
        bc(q + 4, Cond::Hi, bail_pc()),
    ]
}

/// A group's start or end at `k`, at `q` past its head's charge
/// (`btenc::group`, VS-group's `group_step`):
///
/// - `AtomicStart` pushes its mark (a frame of its site) and goes on.
/// - `AtomicEnd` scans for the topmost mark ([`scan_insns`] to `m0`),
///   bails unless it is an atomic group's (below `l0`), and goes on with
///   the stack cut below it.
/// - A lookaround's `LookStart` ([`vm::spec::look_g_at`]) pushes its mark
///   and goes on into its body; a lookbehind's first finds its body's
///   start ([`gbehind_insns`], to the backtrack routine for a positive
///   one and past its `LookEnd` for a negative one when it is not there)
///   and moves the position there after the push ([`gmove_insns`]).
/// - Its `LookEnd` (`dw[k]` names the `LookStart`) scans for the topmost
///   lookaround's mark ([`scan_insns`] to `l0`), bails unless it is its
///   `LookStart`'s, and cuts the stack below it; a positive lookaround goes
///   on at the mark's position, a negative one backtracks.
pub(crate) open spec fn group_insns(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    // BT-link S2: a recursion layout's mark keeps the link ([`lk_ld`]),
    // and an end puts it back from the mark ([`lk_rl`]) before the
    // site's check.
    let r = 2 * rk(l);
    match p.insts@[k] {
        Inst::AtomicStart => lk_ld(l) + push_insns(q + rk(l), l.site[k], l) + seq![
            b_to(q + rk(l) + push_len(l), l.heads[k + 1]),
        ],
        Inst::AtomicEnd => scan_insns(q, l, l.m0) + lk_rl(l) + seq![
            Insn::CmpImm { n: 9, imm: (l.l0 - 1) as u32 },
            bc(q + 8 + r, Cond::Hi, bail_pc()),
            b_to(q + 9 + r, l.heads[k + 1]),
        ],
        Inst::LookStart { look, .. } => match look.kind {
            LookKind::Behind { max, .. } => {
                let no = gno(p, l, k);
                if gwide(l, max) {
                    // BT-lbu-c: in UTF code, the wide guard over the units
                    // walked back before the push ([`gwide_insns`]).
                    gwide_insns(q, max, no, l.site[k], l.heads[k + 1], l)
                } else {
                    let p0 = q + 6 + rk(l) + push_len(l);
                    gbehind_insns(q, max, no) + lk_ld(l) + push_insns(q + 6 + rk(l), l.site[k], l) + gmove_insns(
                        p0,
                    ) + seq![b_to(p0 + 5, l.heads[k + 1])]
                }
            },
            _ => lk_ld(l) + push_insns(q + rk(l), l.site[k], l) + seq![
                b_to(q + rk(l) + push_len(l), l.heads[k + 1]),
            ],
        },
        Inst::LookEnd => {
            let j = l.dw[k];
            let s = scan_insns(q, l, l.l0) + lk_rl(l) + seq![
                Insn::CmpImm { n: 9, imm: l.site[j] as u32 },
                bc(q + 8 + r, Cond::Ne, bail_pc()),
            ];
            if p.insts@[j] matches Inst::LookStart { cond_no, .. } && cond_no is Some {
                // An assertion condition (BT-look-cond): the mark's match
                // start put back, then on at its position where the
                // matched body sends it.
                s + cend_insns(q + 9 + r, l, ctgt(p, l, j))
            } else if p.insts@[j] matches Inst::LookStart { look, .. } && look.negated {
                s + seq![b_to(q + 9 + r, l.back)]
            } else {
                s + seq![
                    Insn::FrLdr { t: 2, k: 1 },
                    Insn::CmpX2X1,
                    bc(q + 11 + r, Cond::Hi, bail_pc()),
                    b_to(q + 12 + r, l.heads[k + 1]),
                ]
            }
        },
        _ => seq![b_to(q, bail_pc())],
    }
}

/// The resume template of a group's mark at `q` (`btenc::resume_mark`):
/// a negative lookaround's body failed, so it holds, and the run goes on
/// past its `LookEnd` from the restored snapshot; an atomic group's or a
/// positive lookaround's failed, a step of its own (charged), and the
/// run backtracks on.
pub(crate) open spec fn mark_res_insns(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    match p.insts@[k] {
        Inst::LookStart { look, end, cond_no } => if look.negated {
            seq![b_to(q, l.heads[end as int + 1])]
        } else if cond_no is Some {
            // A positive assertion condition's body failed (BT-look-cond):
            // on to its "no" branch from the restored snapshot.
            seq![b_to(q, l.heads[cond_no->0 as int])]
        } else {
            chg_insns(q, 1) + seq![b_to(q + 2, l.back)]
        },
        _ => chg_insns(q, 1) + seq![b_to(q + 2, l.back)],
    }
}

/// Where a lookbehind group's start at `k` goes when its body cannot
/// start (too near the floor), as a failed body: a negative lookaround's
/// head past its `LookEnd`, a positive one's backtrack routine, a
/// positive assertion condition's "no" branch (BT-look-cond).
pub(crate) open spec fn gno(p: Program<u8>, l: BtLay, k: int) -> int {
    match p.insts@[k] {
        Inst::LookStart { look, end, cond_no } => if look.negated {
            l.heads[end as int + 1]
        } else {
            match cond_no {
                Some(t) => l.heads[t as int],
                None => l.back,
            }
        },
        _ => l.back,
    }
}

/// Where an assertion condition at `j` goes when its body matched
/// (BT-look-cond, `spec::cond_target`): a positive one's head past its
/// `LookEnd`, a negative one's "no" branch.
pub(crate) open spec fn ctgt(p: Program<u8>, l: BtLay, j: int) -> int {
    match p.insts@[j] {
        Inst::LookStart { look, end, cond_no } => if look.negated {
            match cond_no {
                Some(t) => l.heads[t as int],
                None => l.back,
            }
        } else {
            l.heads[end as int + 1]
        },
        _ => l.back,
    }
}

/// An assertion condition's `LookEnd` past its scan and site check, at
/// `q` (BT-look-cond): the match start the mark's frame snapshotted
/// put back (`ldr x11, [x16, #(4 + NS + NR)]; str x11, [x3, #start]`),
/// the mark's position loaded and bounded again, then on to `to`.
pub(crate) open spec fn cend_insns(q: int, l: BtLay, to: int) -> Seq<Insn> {
    seq![
        Insn::FrLdr { t: 11, k: (4 + l.nslots + l.nregs) as u32 },
        Insn::StrBlk { t: 11, k: vstart(l) as u32 },
        Insn::FrLdr { t: 2, k: 1 },
        Insn::CmpX2X1,
        bc(q + 4, Cond::Hi, bail_pc()),
        b_to(q + 5, to),
    ]
}

// ---- (*ACCEPT) (BT-accept) ----

/// An unnamed `(*ACCEPT)` at `k`, at `q` past its head's charge
/// (`btenc::accept`, `spec::accept_step` and `spec::accept_end`):
///
/// - With no lookaround around it (`dw[k]` is `k` itself, no
///   `LookStart`), the match test ([`acc_top_insns`]); in a program with
///   recursion (BT-accept-rec, #1771), first the scan for the open call's
///   mark, whose call it returns from ([`acc_rec_insns`]).
/// - Inside the lookaround `dw[k]` names, the scan for the topmost
///   lookaround's mark ([`scan_insns`] to `l0`), bailing unless it is that
///   lookaround's, the stack cut below it, as its `LookEnd`'s template
///   does; then a negative lookaround backtracks, and any other puts the
///   mark's match start back and goes on at the mark's position where a
///   matched body goes ([`cend_insns`] to [`ctgt`]): past its `LookEnd`,
///   or a negative condition's "no" branch.
pub(crate) open spec fn accept_insns(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    let j = l.dw[k];
    if j == k {
        if acc_norec(p) {
            acc_top_insns(q, l)
        } else {
            acc_rec_insns(q, l, l.heads[acc_tgt(p, l)])
        }
    } else {
        let s = scan_insns(q, l, super::btnapla::acc_t(l)) + seq![
            Insn::CmpImm { n: 9, imm: l.site[j] as u32 },
            bc(q + 8, Cond::Ne, bail_pc()),
        ];
        if p.insts@[j] matches Inst::LookStart { look, cond_no, .. } && look.negated && cond_no is None {
            s + seq![b_to(q + 9, l.back)]
        } else {
            s + cend_insns(q + 9, l, ctgt(p, l, j))
        }
    }
}

/// `(*ACCEPT)` at the top level at `q`: [`match_insns`]'s test, an empty
/// match `NOTEMPTY` or `NOTEMPTY_ATSTART` bars backtracking, but one short
/// of the window's end under `ENDANCHORED`, which ends the attempt with no
/// match (`spec::accept_end`), goes to the drain at `q + 18`
/// ([`drain_insns`], BT-accept-b, #1588): every frame popped, then the
/// backtrack routine, which with none left takes the next start.
pub(crate) open spec fn acc_top_insns(q: int, l: BtLay) -> Seq<Insn> {
    let vs = vstart(l) as u32;
    let nonempty = q + 11;
    let ends = q + 15;
    let drain = q + 18;
    seq![
        Insn::LdrBlk { t: 11, k: vs },
        Insn::CmpReg { n: 2, m: 11 },
        bc(q + 2, Cond::Ne, nonempty),
        Insn::LdrBlk { t: 11, k: B_NOTEMPTY },
        cbw(q + 4, 11, true, l.back),
        Insn::LdrBlk { t: 11, k: B_NOTEMPTY_ATSTART },
        cbw(q + 6, 11, false, nonempty),
        Insn::LdrBlk { t: 15, k: B_OFFSET },
        Insn::LdrBlk { t: 11, k: vs },
        Insn::CmpReg { n: 11, m: 15 },
        bc(q + 10, Cond::Eq, l.back),
        Insn::LdrBlk { t: 11, k: B_ENDANCHORED },
        cbw(q + 12, 11, false, ends),
        Insn::CmpX2X1,
        bc(q + 14, Cond::Ne, drain),
        Insn::StrBlk { t: 2, k: B_END },
        Insn::Movz { t: 0, imm: 1 },
        Insn::Ret,
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(drain + 2, Cond::Lo, l.back),
        Insn::Mov { d: 6, s: 16 },
        b_to(drain + 4, drain),
    ]
}

/// The drain at `q` (BT-accept-b, #1588): each step pops a frame (the pop
/// guard, to the backtrack routine with none left, and `mov x6, x16`)
/// and goes back, so the attempt ends with the frame region empty, as
/// the next start asks (`btnative::at_next`). The back edge is paid by
/// the pop. [`acc_top_insns`]'s last five words.
pub(crate) open spec fn drain_insns(q: int, l: BtLay) -> Seq<Insn> {
    seq![
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 2, Cond::Lo, l.back),
        Insn::Mov { d: 6, s: 16 },
        b_to(q + 4, q),
    ]
}

/// `(*ACCEPT)` at the top level in a program with recursion at `q`
/// (BT-accept-rec, #1771), as `spec::accept_step` reads the stack there:
/// `spec::accept_to` is the open call's mark (`spec::rec_open`), since no
/// lookaround encloses the verb. The level and the count
/// ([`vlv_insns`]), the scan's round (`btrecurse::scan_round`) at `q + 3`;
/// at the call's mark it found (`q + 20`) that frame put back on top
/// ([`repush_insns`]), the stack cut just above it, and on at `to`, the
/// called group's `GroupEnd` ([`acc_tgt`]), which returns; with none
/// (`q + 25`) every popped frame put back (`btrecurse::repush_loop`, as a
/// `GroupEnd`'s no-return path does) and the match test at `q + 37`
/// ([`acc_top_insns`]). Opaque, so that the proofs that unfold
/// `body_insns` do not carry its words ([`lemma_acc_rec_len`] gives their
/// count).
#[verifier::opaque]
pub(crate) open spec fn acc_rec_insns(q: int, l: BtLay, to: int) -> Seq<Insn> {
    vlv_insns() + super::btrecurse::scan_round(q + 3, l, q + 25) + repush_insns(q + 20, l) + seq![
        b_to(q + 24, to),
        Insn::LdrBlk { t: 15, k: B_ZERO },
        Insn::SubImm { d: 15, n: 15, imm: 1 },
    ] + super::btrecurse::repush_loop(q + 27, l, q + 37) + acc_top_insns(q + 37, l)
}

/// [`acc_rec_insns`]' words: 60.
pub(crate) proof fn lemma_acc_rec_len(q: int, l: BtLay, to: int)
    ensures
        acc_rec_insns(q, l, to).len() == 60,
{
    reveal(acc_rec_insns);
}

/// Where an `(*ACCEPT)` outside every lookaround returns from a call
/// (BT-accept-rec, #1771): the `GroupEnd` `spec::accept_ret` names for
/// the call on the first call's site, `c0`; [`acc_rets`] has every call's
/// the same.
pub(crate) open spec fn acc_tgt(p: Program<u8>, l: BtLay) -> int {
    crate::vm::spec::accept_ret(p, l.sitek[l.c0])
}

/// Every call's `spec::accept_ret` is [`acc_tgt`] (BT-accept-rec): the
/// calls' sites are `c0..e0` (`btrecurse::recs_ok`). Opaque, so that the
/// proofs that unfold `inst_ok` do not carry its quantifier.
#[verifier::opaque]
pub(crate) open spec fn acc_rets(p: Program<u8>, l: BtLay) -> bool {
    forall|s: int| l.c0 <= s < l.e0 ==> #[trigger] crate::vm::spec::accept_ret(p, l.sitek[s]) == acc_tgt(p, l)
}

/// What an `(*ACCEPT)` outside every lookaround needs in a program with
/// recursion (BT-accept-rec, #1771): a call's site at least, the scan's
/// compares with the recursion's sites (as `verb_ok`'s), every call's
/// return the same `GroupEnd` ([`acc_rets`]), a charged head.
pub(crate) open spec fn acc_rec_ok(p: Program<u8>, l: BtLay) -> bool {
    let r = acc_tgt(p, l);
    &&& 0 <= l.c0 < l.e0 < l.m0 <= nsites(l)
    &&& l.m0 <= 255
    &&& 0 <= r < p.insts@.len()
    &&& l.chg[r] > 0
    &&& acc_rets(p, l)
}

/// A program with an `(*ACCEPT)` has no recursion's instruction
/// (BT-accept): the stack holds no call's mark for `spec::accept_to` to
/// stop at. Beside a verb (BT-accept-b, #1588) its run with the context
/// map is its run with verbs (`spec::lemma_run_cs_start`, whose
/// `(*ACCEPT)` arm is `spec::lemma_run_cs_accept`). Opaque, as
/// [`lay_nc`]. Since BT-accept-rec (#1771) only an `(*ACCEPT)` inside a
/// lookaround asks for it ([`accept_ok`]); one outside every lookaround
/// in a program with recursion returns through the open call
/// ([`acc_rec_insns`]).
#[verifier::opaque]
pub(crate) open spec fn acc_norec(p: Program<u8>) -> bool {
    crate::vm::spec::no_recurse(p)
}

/// No `LookStart`'s body holds instruction `k` (`spec::look_encl`,
/// BT-accept). Opaque, so that the proofs that unfold `inst_ok` do not
/// carry its quantifier.
#[verifier::opaque]
pub(crate) open spec fn no_encl(p: Program<u8>, k: int) -> bool {
    forall|s: int| !#[trigger] crate::vm::spec::look_encl(p, s, k)
}

/// What an `(*ACCEPT)` at `k` needs (BT-accept, `inst_ok`'s arm): no site,
/// a layout for verbs; with no lookaround around it (`dw[k]` is `k`) none
/// encloses it (`spec::look_encl`), and in a program with recursion
/// [`acc_rec_ok`] (BT-accept-rec, #1771); else a program [`acc_norec`],
/// `dw[k]` one the state model runs (`spec::look_gc_at`) that encloses
/// it, with its site, its way on in the program, and the lookarounds'
/// sites.
pub(crate) open spec fn accept_ok(p: Program<u8>, l: BtLay, k: int) -> bool {
    let n = p.insts@.len() as int;
    let j = l.dw[k];
    &&& l.site[k] == -1
    &&& l.verbs
    &&& if j == k {
        &&& no_encl(p, k)
        &&& !acc_norec(p) ==> acc_rec_ok(p, l)
    } else {
        &&& acc_norec(p)
        &&& super::btnapla::acc_look_ok(p, l, j)
        &&& crate::vm::spec::look_encl(p, j, k)
        &&& 0 <= l.site[j] < nsites(l)
        &&& 0 <= l.l0 < nsites(l) <= 0xff
        &&& (p.insts@[j]->end as int) + 1 < n
        &&& p.insts@[j] matches Inst::LookStart { cond_no, .. } && (cond_no matches Some(t) ==> j < t < n)
    }
}

// ---- Verbs (BT-verbs) ----

/// What a cutting verb with no boundary leaves in `B_AT` when it ends the
/// attempt (BT-verbs): 2^63 plus its kind's code (`btscope::vk_code`), a
/// word no start is (a start is at most the window's length).
pub(crate) open spec fn vcode(k: Option<VerbKind>) -> int {
    0x8000_0000_0000_0000 + vk_code(k) as int
}

/// A verb's push at `q` (`btenc::verb`): its frame, on its own site, and
/// on to the next instruction, as `spec::vm_run_cs` pushes its choice
/// point. A mark-setting verb (BT-mark part 3, `spec::mark_name`) first
/// stores its mark ([`mark_insns`]), so that its frame's snapshot holds
/// the mark it set, as `spec_csm`'s step pushes `mark_set(cfg)`. In a
/// recursion layout the push first loads the call link ([`lk_ld`]), so
/// the frame's word 2 holds it as a group's mark's does (BT-recurse-then,
/// #2423: a scoped `(*THEN)`'s resume reloads it, [`verb_res_insns`]).
/// Opaque, so that the proofs that unfold every template ([`tmpl`]) do
/// not carry its two shapes; [`lemma_verb_insns`] gives its length.
#[verifier::opaque]
pub(crate) open spec fn verb_insns(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    if crate::vm::spec::mark_name(p, k) is Some {
        mark_insns(p, l, k, q) + lk_ld(l) + push_insns(q + 7 + rk(l), l.site[k], l) + seq![
            b_to(q + 7 + rk(l) + push_len(l), l.heads[k + 1]),
        ]
    } else {
        lk_ld(l) + push_insns(q + rk(l), l.site[k], l) + seq![b_to(q + rk(l) + push_len(l), l.heads[k + 1])]
    }
}

/// The words of a verb's mark store ([`mark_insns`]): 7 for a
/// mark-setting verb, else none.
pub(crate) open spec fn mark_len(p: Program<u8>, k: int) -> int {
    if crate::vm::spec::mark_name(p, k) is Some {
        7
    } else {
        0
    }
}

/// A mark-setting verb's store at `q` (BT-mark part 3, design-verbs
/// 3.2): its name's index, the data word at `d0 + n` ([`verb_ok`]), into
/// the mark variable ([`vmark`]) with the trail's charge, as a
/// `RegSet`'s value ([`store_insns`]), then into `B_LAST` ([`blast`]).
pub(crate) open spec fn mark_insns(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    mark_st(l, crate::vm::spec::mark_name(p, k)->0 as int, q)
}

/// [`verb_insns`]' words: the mark's store's, the link's load, the
/// push's and the branch.
pub(crate) proof fn lemma_verb_insns(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= nv(l),
    ensures
        verb_insns(p, l, k, q).len() == mark_len(p, k) + rk(l) + push_len(l) + 1,
{
    reveal(verb_insns);
    super::btrun::lemma_snap_len(0, nv(l));
}

/// [`mark_insns`] of the name `n` at `q`.
pub(crate) open spec fn mark_st(l: BtLay, n: int, q: int) -> Seq<Insn> {
    store_insns(q, seq![Insn::LdrBlk { t: 11, k: (d0(l) + n) as u32 }], 11, vmark(l), l) + seq![
        Insn::StrBlk { t: 11, k: blast(l) as u32 },
    ]
}

/// The scan for a verb's boundary at `q`: each step pops a frame (the pop
/// guard, to the bail exit with none left, and `mov x6, x16`), loads only
/// its site and goes on while it is not `s`, the boundary's site. The
/// frame of site `s` is left popped, x16 and x6 at it.
pub(crate) open spec fn bscan_insns(q: int, l: BtLay, s: int) -> Seq<Insn> {
    seq![
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 2, Cond::Lo, bail_pc()),
        Insn::Mov { d: 6, s: 16 },
        Insn::FrLdr { t: 9, k: 0 },
        Insn::CmpImm { n: 9, imm: s as u32 },
        bc(q + 6, Cond::Ne, q),
    ]
}

/// The boundary's frame put back on top at `q` after [`bscan_insns`]: the
/// push guard and `mov x6, x16`, no store (its words are still there).
pub(crate) open spec fn repush_insns(q: int, l: BtLay) -> Seq<Insn> {
    seq![
        Insn::AddImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 7 },
        bc(q + 2, Cond::Hi, bail_pc()),
        Insn::Mov { d: 6, s: 16 },
    ]
}

/// A cutting verb with no boundary ends the attempt at `q`: `(*SKIP)`
/// first stores its frame's position into `B_END`; its code (the data word
/// `dw`, [`vcode`]) into `B_AT`; then the no-match exit, status 0.
pub(crate) open spec fn vend_insns(q: int, skip: bool, dw: int) -> Seq<Insn> {
    if skip {
        seq![
            Insn::StrBlk { t: 2, k: B_END },
            Insn::LdrBlk { t: 11, k: dw as u32 },
            Insn::StrBlk { t: 11, k: B_AT },
            b_to(q + 3, nomatch_pc()),
        ]
    } else {
        seq![Insn::LdrBlk { t: 11, k: dw as u32 }, Insn::StrBlk { t: 11, k: B_AT }, b_to(q + 2, nomatch_pc())]
    }
}

/// The resume template of a verb's frame at `q` (`btenc::resume_verb`),
/// reached when backtracking pops it, a step of its own (charged), as
/// `spec::vm_back_cs`'s verb arm:
///
/// - a `ThenBranch` or `ThenGroupEnd` marker backtracks on;
/// - a cutting verb with a boundary ([`btscope::vscope`], whose
///   instruction is `dw[k]`) scans down to the boundary's frame
///   ([`bscan_insns`]), in a recursion layout reloads the call link from
///   its word 2 ([`lk_rl`], BT-recurse-then), puts it back on top
///   ([`repush_insns`]) and backtracks onto it;
/// - one with none ends the attempt ([`vend_insns`]);
/// - in a program with recursion, one with none (BT-recurse-v,
///   [`vrec_insns`]) scans for the open call's mark as a `GroupEnd`
///   does (`btrecurse::scan_round`, from level 0), puts it back on top
///   and backtracks onto it, and with none ends the attempt.
///
/// The kinds are the run with marks' (`spec::verb_kind_m`, BT-mark part
/// 3): a `(*MARK:NAME)` backtracks on as a marker does, and a named
/// cutting verb has its unnamed kind's resume ([`btscope::vscope_m`]).
pub(crate) open spec fn verb_res_insns(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    let vk = verb_kind_m(p, k);
    if vk == Some(VerbKind::Branch) || vk == Some(VerbKind::GroupEnd) || vk == Some(VerbKind::Mark) {
        chg_insns(q, 1) + seq![b_to(q + 2, l.back)]
    } else if vscope_m(p, l.ctx, k) >= 0 {
        chg_insns(q, 1) + bscan_insns(q + 2, l, l.site[l.dw[k]]) + lk_rl(l) + repush_insns(q + 9 + 2 * rk(l), l) + seq![
            b_to(q + 13 + 2 * rk(l), l.back),
        ]
    } else if !crate::vm::spec::no_recurse(p) {
        chg_insns(q, 1) + vrec_insns(q + 2, l, vk == Some(VerbKind::Skip), l.dw[k])
    } else {
        chg_insns(q, 1) + vend_insns(q + 2, vk == Some(VerbKind::Skip), l.dw[k])
    }
}

/// The level and the count for a verb's scan at `q` (BT-recurse-v): x15
/// (the level) 0, x14 minus one, as a called group's end's scan left them
/// past its pop before BT-link S3 (#2231).
pub(crate) open spec fn vlv_insns() -> Seq<Insn> {
    seq![
        Insn::LdrBlk { t: 15, k: B_ZERO },
        Insn::LdrBlk { t: 14, k: B_ZERO },
        Insn::SubImm { d: 14, n: 14, imm: 1 },
    ]
}

/// A cutting verb's resume with no scope in a program with recursion at
/// `q`, past its charge (BT-recurse-v): [`vlv_insns`], the scan's round
/// (`btrecurse::scan_round`) at `q + 3`; at the open call's mark it found
/// (`q + 20`) that frame put back on top ([`repush_insns`]) and on
/// backtracking onto it; with none (`q + 25`) the end of the attempt
/// ([`vend_insns`]).
pub(crate) open spec fn vrec_insns(q: int, l: BtLay, skip: bool, dw: int) -> Seq<Insn> {
    vlv_insns() + super::btrecurse::scan_round(q + 3, l, q + 25) + repush_insns(q + 20, l) + seq![b_to(q + 24, l.back)]
        + vend_insns(q + 25, skip, dw)
}

/// What a verb at `k` needs (BT-verbs, `inst_ok`'s arm): something after
/// it, an unnamed verb the state model runs, a layout for verbs
/// ([`bt_code_u`]'s `verbs`), its site; and for a cutting verb its
/// boundary's instruction in its data word, with a site, or with none the
/// data word holding its code ([`vcode`]). The kinds and scopes are the
/// run with marks' (BT-mark part 3, `spec::verb_kind_m`,
/// [`btscope::vscope_m`]); a mark-setting verb (`spec::mark_name`) is in
/// a layout with the mark's words, its name's index the data word at
/// `d0 + n` ([`mark_insns`]).
pub(crate) open spec fn verb_ok(p: Program<u8>, l: BtLay, k: int) -> bool {
    let vk = verb_kind_m(p, k);
    let s = vscope_m(p, l.ctx, k);
    &&& k + 1 < p.insts@.len()
    &&& vk is Some
    &&& l.verbs
    &&& l.ctx.len() == p.insts@.len()
    &&& 0 <= l.site[k] < nsites(l)
    &&& crate::vm::spec::mark_name(p, k) matches Some(n) ==> l.mark && d0(l) + n < 0x1000 && data_at(l, d0(l) + n, n as int)
    &&& !(vk == Some(VerbKind::Branch) || vk == Some(VerbKind::GroupEnd) || vk == Some(VerbKind::Mark)) ==> if s >= 0 {
        l.dw[k] == s && 0 <= l.site[s] < nsites(l)
    } else {
        &&& data_at(l, l.dw[k], vcode(vk))
        // BT-recurse-v: the scan's compares with the recursion's sites.
        &&& !crate::vm::spec::no_recurse(p) ==> 0 <= l.c0 <= l.e0 < l.m0 <= nsites(l) && l.m0 <= 255
    }
}

/// What a group's start or end at `k` needs (BT-group, `inst_ok`'s arm):
/// something after it, the bail class only in a layout with no verbs
/// (BT-lbu, BT-atomic-u) but for an atomic group's (BT-atomic-u-cv: its
/// step reads no unit), a lookaround group's `LookStart` and `LookEnd`
/// (`look_g_at`, BT-look-cond-u S1: `looks_same`) and, since S2a, any
/// but a lookbehind condition's, the mark sites' bounds, a start's
/// site, a lookaround the state model runs as a group
/// (`vm::spec::look_g_at`) with something after its `LookEnd` and a
/// lookbehind's length a 12-bit immediate, and a `LookEnd`'s `LookStart`
/// in its data word.
pub(crate) open spec fn group_ok(p: Program<u8>, l: BtLay, k: int) -> bool {
    let n = p.insts@.len() as int;
    &&& k + 1 < n
    // With the bail class: no lookbehind assertion condition, which UTF
    // mode's state model leaves out (`spec::look_c_at`); beside verbs
    // too an atomic group (BT-atomic-u-cv), a lookaround group in the
    // program's own mode (BT-look-cond-u S1) or a lookahead assertion
    // condition (S2a, `look_gc_at` below), its start or its end.
    &&& l.bail ==> !(p.insts@[k] matches Inst::LookStart { look, cond_no: Some(_), .. } && look.kind is Behind)
    &&& 0 <= l.m0 <= l.l0 <= nsites(l)
    &&& l.l0 < 0x100
    &&& match p.insts@[k] {
        Inst::AtomicStart => 0 <= l.site[k] < nsites(l),
        Inst::AtomicEnd => l.site[k] == -1 && l.m0 < l.l0,
        Inst::LookStart { look, end, cond_no } => look_gc_at(p, k) && 0 <= l.site[k] < nsites(l) && (end as int) + 1 < n
            && (look.kind matches LookKind::Behind { max, .. } ==> max < 0x1000 && (l.bail ==> max
            <= super::btlookn::LOOKN_MAX)) && (cond_no matches Some(t) ==> k
            < t < n && l.verbs),
        Inst::LookEnd => l.site[k] == -1 && 0 <= l.dw[k] < k && look_gc_at(p, l.dw[k]) && p.insts@[l.dw[k]]->end as int
            == k && 0 <= l.site[l.dw[k]] < nsites(l) && l.l0 < nsites(l) && (p.insts@[l.dw[k]] matches Inst::LookStart {
            cond_no: Some(t),
            ..
        } ==> t < n),
        _ => false,
    }
}

/// The groups' marks have the last sites (BT-group): a site is at or
/// above `m0` exactly when its instruction is a group's start, and at or
/// above `l0` when it is a lookaround's. Below `m0` the calls' sites are
/// `c0..e0` and the returns' `e0..m0` (BT-recurse,
/// `btrecurse::recs_ok`).
pub(crate) open spec fn marks_ok(p: Program<u8>, l: BtLay) -> bool {
    &&& super::btrecurse::recs_ok(p, l)
    &&& 0 <= l.m0 <= l.l0 <= nsites(l)
    &&& forall|s: int|
        0 <= s < nsites(l) ==> ((s >= l.m0) == (p.insts@[#[trigger] l.sitek[s]] is AtomicStart
            || p.insts@[l.sitek[s]] is LookStart)) && ((s >= l.l0) == (p.insts@[l.sitek[s]] is LookStart))
}

/// A variable write's trail charge at `q` (`btenc::trail`).
pub(crate) open spec fn trail_insns(q: int, l: BtLay) -> Seq<Insn> {
    seq![
        Insn::CmpReg { n: 6, m: 4 },
        bc(q + 1, Cond::Eq, q + 4),
        Insn::SubsX13 { imm: l.ub as u32 },
        bc(q + 3, Cond::Lo, bail_pc()),
    ]
}

/// The snapshot of the variables `j..nv` into the frame being pushed.
pub(crate) open spec fn snap_insns(j: int, nv: int) -> Seq<Insn>
    decreases nv - j,
{
    if j >= nv {
        seq![]
    } else {
        seq![Insn::LdrBlk { t: 11, k: (V0 + j) as u32 }, Insn::FrStr { t: 11, k: (4 + j) as u32 }] + snap_insns(j + 1, nv)
    }
}

/// The restore of the variables `j..nv` from the frame being popped.
pub(crate) open spec fn restore_insns(j: int, nv: int) -> Seq<Insn>
    decreases nv - j,
{
    if j >= nv {
        seq![]
    } else {
        seq![Insn::FrLdr { t: 11, k: (4 + j) as u32 }, Insn::StrBlk { t: 11, k: (V0 + j) as u32 }] + restore_insns(j + 1, nv)
    }
}

/// A frame push for site `s` at `q` (`btenc::push`).
pub(crate) open spec fn push_insns(q: int, s: int, l: BtLay) -> Seq<Insn> {
    seq![
        Insn::AddImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 7 },
        bc(q + 2, Cond::Hi, bail_pc()),
        Insn::FrStr { t: 13, k: 3 },
        Insn::SubsX13 { imm: l.fb as u32 },
        bc(q + 5, Cond::Lo, bail_pc()),
        Insn::Movz { t: 11, imm: s as u32 },
        Insn::FrStr { t: 11, k: 0 },
        Insn::FrStr { t: 2, k: 1 },
        Insn::FrStr { t: 14, k: 2 },
    ] + snap_insns(0, nv(l)) + seq![Insn::Mov { d: 6, s: 16 }]
}

/// A push's words.
pub(crate) open spec fn push_len(l: BtLay) -> int {
    11 + 2 * nv(l)
}

/// A push's words, wherever it is: for the proofs that `hide`
/// [`push_insns`] (BT-mark part 2) and need only its length.
pub(crate) proof fn lemma_push_insns_len(q: int, s: int, l: BtLay)
    requires
        1 <= nv(l),
    ensures
        push_insns(q, s, l).len() == push_len(l),
{
    super::btrun::lemma_snap_len(0, nv(l));
}

/// The charge of `c` match calls at `q` (`btenc::charge`): `subs w8, w8,
/// #c; b.lo` to the bail exit, nothing for 0.
pub(crate) open spec fn chg_insns(q: int, c: int) -> Seq<Insn> {
    if c > 0 {
        seq![Insn::SubsW8 { imm: c as u32 }, bc(q + 1, Cond::Lo, bail_pc())]
    } else {
        seq![]
    }
}

/// A charge's words.
pub(crate) open spec fn chg_len(c: int) -> int {
    if c > 0 {
        2
    } else {
        0
    }
}

/// The match template at `q` (`btenc::on_match`).
pub(crate) open spec fn match_insns(q: int, l: BtLay) -> Seq<Insn> {
    let vs = vstart(l) as u32;
    let nonempty = q + 11;
    let ends = q + 15;
    seq![
        Insn::LdrBlk { t: 11, k: vs },
        Insn::CmpReg { n: 2, m: 11 },
        bc(q + 2, Cond::Ne, nonempty),
        Insn::LdrBlk { t: 11, k: B_NOTEMPTY },
        cbw(q + 4, 11, true, l.back),
        Insn::LdrBlk { t: 11, k: B_NOTEMPTY_ATSTART },
        cbw(q + 6, 11, false, nonempty),
        Insn::LdrBlk { t: 15, k: B_OFFSET },
        Insn::LdrBlk { t: 11, k: vs },
        Insn::CmpReg { n: 11, m: 15 },
        bc(q + 10, Cond::Eq, l.back),
        Insn::LdrBlk { t: 11, k: B_ENDANCHORED },
        cbw(q + 12, 11, false, ends),
        Insn::CmpX2X1,
        bc(q + 14, Cond::Ne, l.back),
        Insn::StrBlk { t: 2, k: B_END },
        Insn::Movz { t: 0, imm: 1 },
        Insn::Ret,
    ]
}

/// The words of a unit test of `ins`.
pub(crate) open spec fn ut_len(ins: Seq<bool>, n: int, bb: bool) -> int {
    ut_insns(0, ins, n, bb, 0).len() as int
}

/// The words of a repeat item's peek ([`pk_tail`]): a [`peek_insns`]'s
/// with `pk`, else none.
pub(crate) open spec fn pkw(n: int, bb: bool, pk: bool) -> int {
    if pk {
        5
    } else {
        0
    }
}

/// A repeat item's peek at `q` with `pk` ([`peek_insns`]), else nothing:
/// where a repeat of `.` takes its last item without the loop's next test
/// reading the unit after it.
pub(crate) open spec fn pk_tail(q: int, n: int, bb: bool, pk: bool) -> Seq<Insn> {
    if pk {
        peek_insns(q, n, bb)
    } else {
        seq![]
    }
}

/// The forward template of the `RepeatOne` at `k` (at `q`), `mode` its
/// mode (`btenc::repeat`, then on after the item): the run of the item's
/// unit test, under the count in x15 from the block, then its floor or
/// its counts left, and its frame when it has counts to try. With `pk`
/// (the item [`peeks`]), the run that took all its counts peeks at the
/// unit after it.
pub(crate) open spec fn rep_insns(q: int, l: BtLay, k: int, mode: RepeatMode, pk: bool) -> Seq<Insn> {
    let d = l.dw[k] as u32;
    let ins = l.ins[k + 1][0];
    let u = ut_len(ins, l.ncl, l.bail);
    let ln = u + pkw(l.ncl, l.bail, pk);
    let next_head = l.heads[k + 2];
    if mode == RepeatMode::Lazy {
        let done = q + 4 + ln;
        let nx = q + 6 + ln + push_len(l);
        seq![Insn::LdrBlk { t: 15, k: d }, cbx(q + 1, 15, false, q + 4 + u)] + ut_insns(q + 2, ins, l.ncl, l.bail, l.back)
            + seq![Insn::SubImm { d: 15, n: 15, imm: 1 }, b_to(q + 3 + u, q + 1)] + pk_tail(q + 4 + u, l.ncl, l.bail, pk)
            + seq![Insn::LdrBlk { t: 14, k: (d + 1) as u32 }, cbx(q + 5 + ln, 14, false, nx)] + push_insns(
            q + 6 + ln,
            l.site[k],
            l,
        ) + seq![b_to(nx, next_head)]
    } else {
        let done = q + 5 + ln;
        let greedy = mode == RepeatMode::Greedy;
        let nx = if greedy {
            q + 10 + ln + push_len(l)
        } else {
            q + 9 + ln
        };
        seq![Insn::Mov { d: 17, s: 2 }, Insn::LdrBlk { t: 15, k: (d + 1) as u32 }, cbx(q + 2, 15, false, q + 5 + u)]
            + ut_insns(q + 3, ins, l.ncl, l.bail, done) + seq![Insn::SubImm { d: 15, n: 15, imm: 1 }, b_to(q + 4 + u, q + 2)]
            + pk_tail(q + 5 + u, l.ncl, l.bail, pk) + seq![
            Insn::LdrBlk { t: 15, k: d },
            Insn::AddReg { d: 14, n: 17, m: 15 },
            Insn::CmpReg { n: 2, m: 14 },
            bc(q + 8 + ln, Cond::Lo, l.back),
        ] + (if greedy {
            seq![bc(q + 9 + ln, Cond::Ls, nx)] + push_insns(q + 10 + ln, l.site[k], l)
        } else {
            seq![]
        }) + seq![b_to(nx, next_head)]
    }
}

/// The words a state item's store and trail charge take, at `q`: `pre`
/// (a load or none), the store of `t` to block word `k`, and the charge.
pub(crate) open spec fn store_insns(q: int, pre: Seq<Insn>, t: u32, k: int, l: BtLay) -> Seq<Insn> {
    pre + seq![Insn::StrBlk { t, k: k as u32 }] + trail_insns(q + pre.len() + 1, l)
}

/// Whether `p` matches an unset group's backreference empty
/// (`PCRE2_MATCH_UNSET_BACKREF`).
pub(crate) open spec fn unset_ok(p: Program<u8>) -> bool {
    p.compile_options & crate::options::MATCH_UNSET_BACKREF != 0
}

/// The words of a backreference's template ([`ref_insns`]).
pub(crate) open spec fn ref_len(unset: bool, bb: bool) -> int {
    (if unset {
        27int
    } else {
        23int
    }) + rlw(bb)
}

/// The words of a backreference loop's bail check ([`ref_loop_insns`]):
/// three with the bail class, else none.
pub(crate) open spec fn rlw(bb: bool) -> int {
    if bb {
        3
    } else {
        0
    }
}

/// The target of a backreference's end check (`cmp x14, x1; b.hi`): the
/// bail exit in a layout that narrows the view, else the backtrack
/// routine. At a scanned group's view a set group's text may lie past the
/// cut, which the state model reads from the whole subject
/// (`spec::ref_end_c`); bailing there leaves the answer to the VM (JS8),
/// and the loop still reads only below x1 (#2097). In such a layout an
/// unset group backtracks before it gets here ([`ref_u`]).
pub(crate) open spec fn ref_x(l: BtLay) -> int {
    if l.scs {
        bail_pc()
    } else {
        l.back
    }
}

/// Whether a backreference's template tests its slots for an unset
/// group (`u64::MAX`) before its end check: under
/// `PCRE2_MATCH_UNSET_BACKREF`, and in a layout that narrows the view,
/// where an unset group then backtracks, as the VM fails it
/// (`spec::ref_end_c`), instead of taking [`ref_x`]'s bail exit (#2097).
pub(crate) open spec fn ref_u(l: BtLay, unset: bool) -> bool {
    unset || l.scs
}

/// Where those tests ([`ref_u`]) send an unset slot: on past the
/// template under `PCRE2_MATCH_UNSET_BACKREF`, else the backtrack
/// routine.
pub(crate) open spec fn ref_ut(q: int, l: BtLay, unset: bool) -> int {
    if unset {
        q + ref_len(ref_u(l, unset), l.bail)
    } else {
        l.back
    }
}

/// The template of a case-sensitive backreference to group `g` at `q`
/// (`btenc::backref`): the group's start and end from its slots into x15
/// and x14; with [`ref_u`] (`PCRE2_MATCH_UNSET_BACKREF`, or a layout that
/// narrows the view), an unset slot (`u64::MAX`) goes to [`ref_ut`] at
/// once (on under `PCRE2_MATCH_UNSET_BACKREF`, else backtrack); an end
/// past the window goes to [`ref_x`] (backtrack, or the bail exit in a
/// layout that narrows the view, #2097) and a start past the end
/// backtracks. Then a span longer than the rest of the window backtracks
/// ([`ref_fit_insns`]). Then the unit loop from x15 to x14 against the
/// window at x2: at the end, on; out of window or a unit that differs,
/// backtrack; else x2 and x15 one on. The loop's back edge is taken only
/// after `add x2`, the advance JS2 admits.
pub(crate) open spec fn ref_insns(q: int, l: BtLay, g: int, unset: bool) -> Seq<Insn> {
    let sb = (V0 + 2 * g) as u32;
    let u = if ref_u(l, unset) {
        4int
    } else {
        0int
    };
    let lp = q + 10 + u;
    let ut = ref_ut(q, l, unset);
    seq![Insn::LdrBlk { t: 15, k: sb }, Insn::LdrBlk { t: 14, k: (sb + 1) as u32 }] + (if ref_u(l, unset) {
        seq![
            Insn::AddImm { d: 11, n: 15, imm: 1 },
            cbx(q + 3, 11, false, ut),
            Insn::AddImm { d: 11, n: 14, imm: 1 },
            cbx(q + 5, 11, false, ut),
        ]
    } else {
        seq![]
    }) + seq![
        Insn::CmpReg { n: 14, m: 1 },
        bc(q + 3 + u, Cond::Hi, ref_x(l)),
        Insn::CmpReg { n: 15, m: 14 },
        bc(q + 5 + u, Cond::Hi, l.back),
    ] + ref_fit_insns(q + 6 + u, l) + ref_loop_insns(lp, l)
}

/// A backreference's length check at `a` ([`ref_insns`]): backtrack when
/// the span is longer than the rest of the window, x14 - x15 > x1 - x2,
/// compared as sums (x11 = x14 + x2 against x10 = x1 + x15), as upstream's
/// `match_ref` checks the length before it compares.
pub(crate) open spec fn ref_fit_insns(a: int, l: BtLay) -> Seq<Insn> {
    seq![
        Insn::AddReg { d: 11, n: 14, m: 2 },
        Insn::AddReg { d: 10, n: 1, m: 15 },
        Insn::CmpReg { n: 11, m: 10 },
        bc(a + 3, Cond::Hi, l.back),
    ]
}

/// A backreference's unit loop at `lp` ([`ref_insns`]). With the bail
/// class, a unit that matched is read again into w9 and bails at or above
/// 0x80 (#835), so a copy the code takes reads below 0x80: the forms of
/// `.`'s peek ([`peek_insns`]), which JS1, JS2 and JS7 already admit.
pub(crate) open spec fn ref_loop_insns(lp: int, l: BtLay) -> Seq<Insn> {
    let w = rlw(l.bail);
    seq![
        Insn::CmpReg { n: 15, m: 14 },
        bc(lp + 1, Cond::Hs, lp + 13 + w),
        Insn::CmpX2X1,
        bc(lp + 3, Cond::Hs, l.back),
        Insn::CmpReg { n: 15, m: 1 },
        bc(lp + 5, Cond::Hs, l.back),
        Insn::LdrbSubject { t: 10, m: 2 },
        Insn::LdrbSubject { t: 11, m: 15 },
        Insn::CmpW10W11,
        bc(lp + 9, Cond::Ne, l.back),
    ] + (if l.bail {
        seq![Insn::LdrbSubject { t: 9, m: 2 }, Insn::CmpImm { n: 9, imm: 0x80 }, bc(lp + 12, Cond::Hs, b3_pc())]
    } else {
        seq![]
    }) + seq![Insn::AddX2, Insn::AddImm { d: 15, n: 15, imm: 1 }, b_to(lp + 12 + w, lp)]
}

/// The groups of the duplicate-name list `list` of `p` (BT-reflist): the
/// list's, none past the lists.
pub(crate) open spec fn ref_groups(p: Program<u8>, list: u32) -> Seq<u32> {
    if (list as int) < p.lists@.len() {
        p.lists@[list as int]@
    } else {
        seq![]
    }
}

/// A duplicate-name reference's list layer 1 encodes (BT-reflist): from
/// one to [`cond_max`] groups, each of the program's.
pub(crate) open spec fn reflist_ok(p: Program<u8>, list: u32) -> bool {
    let gs = ref_groups(p, list);
    &&& 1 <= gs.len() <= cond_max()
    &&& forall|i: int| 0 <= i < gs.len() ==> #[trigger] gs[i] <= p.captures
}

/// The tests of the groups `gs[i..]` but the last from `a` (BT-reflist),
/// six words each, BT-cond's ([`cgrp_insns`]): a group whose slots are
/// both set to `yes` with its span in x15 and x14, any other on to the
/// next test.
pub(crate) open spec fn rsel_insns(a: int, gs: Seq<u32>, i: int, yes: int) -> Seq<Insn>
    decreases gs.len() - i,
{
    if 0 <= i < gs.len() - 1 {
        cgrp_insns(a, gs[i] as int, false, yes, a + 6) + rsel_insns(a + 6, gs, i + 1, yes)
    } else {
        seq![]
    }
}

/// The words of a duplicate-name reference's group tests
/// ([`rsel_insns`]) over `m` groups: six a group but the last.
pub(crate) open spec fn rsel_len(m: int) -> int {
    if m >= 1 {
        6 * (m - 1)
    } else {
        0
    }
}

/// The words of a duplicate-name reference's template ([`reflist_insns`])
/// over `m` groups.
pub(crate) open spec fn reflist_len(m: int, unset: bool, bb: bool) -> int {
    rsel_len(m) + ref_len(unset, bb)
}

/// The template of a case-sensitive duplicate-name reference over the
/// groups `gs` at `q` (BT-reflist, upstream's `OP_DNREF`): the tests of
/// the groups but the last ([`rsel_insns`]); the first set one goes into
/// the last group's backreference template ([`ref_insns`]) past its two
/// loads, with its own span in x15 and x14; with none set, the last
/// group's template runs from its start. That is `spec::ref_first_c`'s
/// group, then `spec::ref_end_c`'s compare.
pub(crate) open spec fn reflist_insns(q: int, l: BtLay, gs: Seq<u32>, unset: bool) -> Seq<Insn> {
    let r = q + rsel_len(gs.len() as int);
    rsel_insns(q, gs, 0, r + 2) + ref_insns(r, l, gs.last() as int, unset)
}

/// The template of a script run's check naming register `r` at `q`
/// (BT-sr, outside UTF mode, where every run passes:
/// `script_run::lemma_sr_pass_8bit`): the run's start from the register
/// into x11, then a loop that charges one call for each unit from it to
/// the position (`spec::sr_cost`, a call for each character the VM's
/// check reads), to the bail exit when the calls run out, and on past the
/// template once x11 reaches the position. The loop's back edge is taken
/// only after the charge, which JS2 admits. Opaque, so that the other
/// bodies' proofs, which unfold `btcert::body_pre` and so [`body_insns`],
/// do not weigh its words (`btreccert::lemma_body_end` rose past its
/// rlimit share with it open).
#[verifier::opaque]
pub(crate) open spec fn sr_insns(q: int, l: BtLay, r: int) -> Seq<Insn> {
    seq![
        Insn::LdrBlk { t: 11, k: (V0 + l.nslots + r) as u32 },
        Insn::CmpReg { n: 2, m: 11 },
        bc(q + 2, Cond::Ls, q + 7),
    ] + chg_insns(q + 3, 1) + seq![Insn::AddImm { d: 11, n: 11, imm: 1 }, b_to(q + 6, q + 1)]
}

/// The words of a caseless backreference's template ([`refi_insns`],
/// BT-ref-i), with the bail class's check ([`rliw`], BT-ref-iU).
pub(crate) open spec fn refi_len(unset: bool, bb: bool) -> int {
    (if unset {
        10int
    } else {
        6int
    }) + 17 + rliw(bb)
}

/// The words of a caseless backreference loop's bail check
/// ([`refi_loop_insns`], BT-ref-iU): fifteen with the bail class, else
/// none.
pub(crate) open spec fn rliw(bb: bool) -> int {
    if bb {
        15
    } else {
        0
    }
}

/// The template of a caseless backreference to group `g` at `q`
/// (`btenc::backref`, BT-ref-i): [`ref_insns`]'s span checks, then the
/// unit loop of [`refi_loop_insns`], whose units are compared through the
/// fold table, after the bail class's check of both (BT-ref-iU).
pub(crate) open spec fn refi_insns(q: int, l: BtLay, g: int, unset: bool) -> Seq<Insn> {
    let sb = (V0 + 2 * g) as u32;
    let u = if unset {
        4int
    } else {
        0int
    };
    let lp = q + 6 + u;
    let end = q + refi_len(unset, l.bail);
    seq![Insn::LdrBlk { t: 15, k: sb }, Insn::LdrBlk { t: 14, k: (sb + 1) as u32 }] + (if unset {
        seq![
            Insn::AddImm { d: 11, n: 15, imm: 1 },
            cbx(q + 3, 11, false, end),
            Insn::AddImm { d: 11, n: 14, imm: 1 },
            cbx(q + 5, 11, false, end),
        ]
    } else {
        seq![]
    }) + seq![
        Insn::CmpReg { n: 14, m: 1 },
        bc(q + 3 + u, Cond::Hi, l.back),
        Insn::CmpReg { n: 15, m: 14 },
        bc(q + 5 + u, Cond::Hi, l.back),
    ] + refi_loop_insns(lp, l)
}

/// A caseless backreference's unit loop at `lp` ([`refi_insns`]): the
/// case-sensitive loop's bounds; with the bail class (a UTF program,
/// BT-ref-iU), the bail check of the pair ([`refi_bail_insns`]); then
/// each unit through the fold
/// table (`add xT, xT, #FOLD; ldrb wT, [x5, xT]`, the tables' lower-case
/// map past the class map) before the compare.
pub(crate) open spec fn refi_loop_insns(lp: int, l: BtLay) -> Seq<Insn> {
    let w = rliw(l.bail);
    refi_head_insns(lp, l) + (if l.bail {
        refi_bail_insns(lp + 6)
    } else {
        seq![]
    }) + refi_cmp_insns(lp + 6 + w, lp, l)
}

/// A caseless backreference loop's bounds at `lp` ([`refi_loop_insns`]):
/// the cursor at the span's end to the template's end, the position or
/// the cursor at the window's end to the backtrack routine.
pub(crate) open spec fn refi_head_insns(lp: int, l: BtLay) -> Seq<Insn> {
    seq![
        Insn::CmpReg { n: 15, m: 14 },
        bc(lp + 1, Cond::Hs, lp + 17 + rliw(l.bail)),
        Insn::CmpX2X1,
        bc(lp + 3, Cond::Hs, l.back),
        Insn::CmpReg { n: 15, m: 1 },
        bc(lp + 5, Cond::Hs, l.back),
    ]
}

/// The bail class's check of a caseless backreference's two units at `a`
/// (BT-ref-iU, [`refi_bails`]), each read into w9 (the forms of `.`'s
/// peek, [`peek_insns`]): the group's unit, at the cursor, to the bail
/// exit at or above 0x80; the subject's, at the position, on to the
/// compare below 0x80; else the group's unit again, to the bail exit when
/// it is `K`, `k`, `S` or `s`, whose caseless sets hold a character at or
/// above U+0080 (#1440). Any other ASCII unit against one at or above
/// 0x80 falls into the compare, whose fold table keeps the two apart
/// ([`fold_apart`]), so it backtracks.
pub(crate) open spec fn refi_bail_insns(a: int) -> Seq<Insn> {
    seq![
        Insn::LdrbSubject { t: 9, m: 15 },
        Insn::CmpImm { n: 9, imm: 0x80 },
        bc(a + 2, Cond::Hs, b3_pc()),
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::CmpImm { n: 9, imm: 0x80 },
        bc(a + 5, Cond::Lo, a + 15),
        Insn::LdrbSubject { t: 9, m: 15 },
        Insn::CmpImm { n: 9, imm: 0x4b },
        bc(a + 8, Cond::Eq, b3_pc()),
        Insn::CmpImm { n: 9, imm: 0x6b },
        bc(a + 10, Cond::Eq, b3_pc()),
        Insn::CmpImm { n: 9, imm: 0x53 },
        bc(a + 12, Cond::Eq, b3_pc()),
        Insn::CmpImm { n: 9, imm: 0x73 },
        bc(a + 14, Cond::Eq, b3_pc()),
    ]
}

/// `u` is `K`, `k`, `S` or `s`: the units below 0x80 whose caseless sets
/// hold a character at or above U+0080 (U+212A, U+017F;
/// `cg_pcre2_unicode::case::spec_ascii_caseless_set`).
pub(crate) open spec fn kkss(u: int) -> bool {
    u == 0x4b || u == 0x6b || u == 0x53 || u == 0x73
}

/// The pair of units at the position `pos` and the cursor `b` of `s` is
/// one the bail class's check sends to the bail exit
/// ([`refi_bail_insns`], BT-ref-iU): the group's at or above 0x80, or the
/// subject's at or above 0x80 against [`kkss`].
pub(crate) open spec fn refi_bails(s: Seq<u8>, pos: int, b: int) -> bool {
    s[b] >= 0x80 || (s[pos] >= 0x80 && kkss(s[b] as int))
}

/// The fold table `f` keeps the units below 0x80 and those at or above it
/// apart: each folds to one on its own side (#1440).
pub(crate) open spec fn fold_apart(f: Seq<u8>) -> bool {
    forall|u: int| 0 <= u < 256 ==> (#[trigger] f[u] < 0x80) == (u < 0x80)
}

/// A caseless backreference loop's compare at `a` ([`refi_loop_insns`],
/// the loop's head at `lp`): both units through the fold table, to the
/// backtrack routine when they differ, else both one on and back to the
/// head.
pub(crate) open spec fn refi_cmp_insns(a: int, lp: int, l: BtLay) -> Seq<Insn> {
    let fold = super::btcheck::FOLD;
    seq![
        Insn::LdrbSubject { t: 10, m: 2 },
        Insn::LdrbSubject { t: 11, m: 15 },
        Insn::AddImm { d: 10, n: 10, imm: fold },
        Insn::LdrbTable { t: 10, b: 5 },
        Insn::AddImm { d: 11, n: 11, imm: fold },
        Insn::LdrbTable { t: 11, b: 5 },
        Insn::CmpW10W11,
        bc(a + 7, Cond::Ne, l.back),
        Insn::AddX2,
        Insn::AddImm { d: 15, n: 15, imm: 1 },
        b_to(a + 10, lp),
    ]
}

/// A class test at `pc` (`btenc::class_test`): with a unit's class in
/// w9, to `yes` when the class is in `ins` (of the map's `n`), else to
/// `no`. `cmp w9, #c; b.eq` over the fewer of the classes in and out,
/// then `b` to the other place.
pub(crate) open spec fn cls_insns(pc: int, ins: Seq<bool>, n: int, yes: int, no: int) -> Seq<Insn> {
    let take = takes(ins, n);
    let ch = chain_insns(
        pc,
        ins,
        take,
        0,
        n,
        if take {
            yes
        } else {
            no
        },
    );
    ch + seq![
        b_to(
            pc + ch.len(),
            if take {
                no
            } else {
                yes
            },
        ),
    ]
}

/// A class test's words.
pub(crate) open spec fn cls_len(ins: Seq<bool>, n: int) -> int {
    2 * count_eq(ins, takes(ins, n), 0, n) + 1
}

/// A probe of the unit at the position at `q` (an anchor's or a word
/// boundary's): to `end` at the window's end, else to `yes` when the
/// unit's class is in `ins`, to `no` when not. The position does not
/// move.
#[verifier::opaque]
pub(crate) open spec fn probe_at(q: int, ins: Seq<bool>, n: int, bb: bool, end: int, yes: int, no: int) -> Seq<Insn> {
    seq![
        Insn::CmpX2X1,
        bc(q + 1, Cond::Hs, end),
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::LdrbTable { t: 9, b: 5 },
    ] + bchk(q + 4, n, bb) + cls_insns(q + 4 + bk(bb), ins, n, yes, no)
}

/// A probe's words.
pub(crate) open spec fn pa_len(ins: Seq<bool>, n: int, bb: bool) -> int {
    4 + bk(bb) + cls_len(ins, n)
}

/// A probe of the unit before the position at `q`, the position past 0:
/// that unit's index into x15 (`sub x15, x2, #1`), bounded by the window
/// (`cmp x15, x1; b.hs` the bail exit, never taken), then to `yes` when
/// its class is in `ins`, to `no` when not.
#[verifier::opaque]
pub(crate) open spec fn probe_before(q: int, ins: Seq<bool>, n: int, bb: bool, yes: int, no: int) -> Seq<Insn> {
    seq![
        Insn::SubImm { d: 15, n: 2, imm: 1 },
        Insn::CmpReg { n: 15, m: 1 },
        bc(q + 2, Cond::Hs, bail_pc()),
        Insn::LdrbSubject { t: 9, m: 15 },
        Insn::LdrbTable { t: 9, b: 5 },
    ] + bchk(q + 5, n, bb) + cls_insns(q + 5 + bk(bb), ins, n, yes, no)
}

/// A probe before's words.
pub(crate) open spec fn pb_len(ins: Seq<bool>, n: int, bb: bool) -> int {
    5 + bk(bb) + cls_len(ins, n)
}

/// The anchor `a` reads the newline convention: `\Z`, `$` (but with
/// `PCRE2_DOLLAR_ENDONLY`), and multiline `^` and `$`.
pub(crate) open spec fn reads_nl(a: Anchor) -> bool {
    match a {
        Anchor::SubjectEndOrNewline | Anchor::CircMultiline { .. } | Anchor::DollarMultiline => true,
        Anchor::Dollar { endonly } => !endonly,
        _ => false,
    }
}

/// `\Z`'s test at `q`, to `e` where it holds and `back` where not: at the
/// window's end, or one unit before it and that unit a newline.
pub(crate) open spec fn zed_insns(q: int, ins: Seq<bool>, n: int, bb: bool, e: int, back: int) -> Seq<Insn> {
    seq![
        Insn::CmpX2X1,
        bc(q + 1, Cond::Eq, e),
        Insn::AddImm { d: 15, n: 2, imm: 1 },
        Insn::CmpReg { n: 15, m: 1 },
        bc(q + 4, Cond::Ne, back),
    ] + probe_at(q + 5, ins, n, bb, back, e, back)
}

/// `\Z`'s test's words.
pub(crate) open spec fn zed_len(ins: Seq<bool>, n: int, bb: bool) -> int {
    5 + pa_len(ins, n, bb)
}

/// The words of the anchor `a`'s template, `ins` the classes of the
/// newline unit.
pub(crate) open spec fn anchor_len(a: Anchor, ins: Seq<bool>, n: int, bb: bool) -> int {
    match a {
        Anchor::SubjectStart => 1,
        Anchor::SubjectEnd => 2,
        Anchor::MatchStart => 3,
        Anchor::Circ => 3,
        Anchor::Dollar { endonly } => if endonly {
            4
        } else {
            2 + zed_len(ins, n, bb)
        },
        Anchor::SubjectEndOrNewline => zed_len(ins, n, bb),
        Anchor::DollarMultiline => pa_len(ins, n, bb) + 2,
        Anchor::CircMultiline { alt_circumflex } => 4 + (if alt_circumflex {
            0int
        } else {
            2int
        }) + pkw(n, bb, cml_pk(alt_circumflex, bb)) + pb_len(ins, n, bb),
    }
}

/// Multiline `^` without `PCRE2_ALT_CIRCUMFLEX` in a program with the bail
/// class peeks at the unit at its place past the start ([`peek_insns`],
/// #835): it holds nowhere at the window's end, so the window cut at a
/// fragment's end could answer otherwise at its place, unless the unit
/// there, at or above 0x80, bails.
pub(crate) open spec fn cml_pk(alt: bool, bb: bool) -> bool {
    !alt && bb
}

/// The template of the anchor `a` at `q` (`btenc::anchor`), `ins` the
/// classes of the newline unit (LF, CR or NUL), on to its end where the
/// anchor holds and to the backtrack routine where not; the position does
/// not move. `\A` and `^` test the position against 0 (`^` with the
/// block's `NOTBOL` word), `\z` against the window's end, `\G` against the
/// start offset; `$` reads the `NOTEOL` word, and `\Z` is the end or a
/// newline one unit before it; multiline `^` is the start or after a
/// newline (not at the end without `PCRE2_ALT_CIRCUMFLEX`), multiline `$`
/// before a newline or at the end.
pub(crate) open spec fn anchor_insns(q: int, l: BtLay, a: Anchor, ins: Seq<bool>) -> Seq<Insn> {
    let n = l.ncl;
    let bb = l.bail;
    let back = l.back;
    let e = q + anchor_len(a, ins, n, bb);
    match a {
        Anchor::SubjectStart => seq![cbx(q, 2, true, back)],
        Anchor::SubjectEnd => seq![Insn::CmpX2X1, bc(q + 1, Cond::Ne, back)],
        Anchor::MatchStart => seq![
            Insn::LdrBlk { t: 11, k: B_OFFSET },
            Insn::CmpReg { n: 2, m: 11 },
            bc(q + 2, Cond::Ne, back),
        ],
        Anchor::Circ => seq![cbx(q, 2, true, back), Insn::LdrBlk { t: 11, k: B_NOTBOL }, cbw(q + 2, 11, true, back)],
        Anchor::Dollar { endonly } => seq![Insn::LdrBlk { t: 11, k: B_NOTEOL }, cbw(q + 1, 11, true, back)] + if endonly {
            seq![Insn::CmpX2X1, bc(q + 3, Cond::Ne, back)]
        } else {
            zed_insns(q + 2, ins, n, bb, e, back)
        },
        Anchor::SubjectEndOrNewline => zed_insns(q, ins, n, bb, e, back),
        Anchor::DollarMultiline => {
            let at_end = q + pa_len(ins, n, bb);
            probe_at(q, ins, n, bb, at_end, e, back) + seq![
                Insn::LdrBlk { t: 11, k: B_NOTEOL },
                cbw(at_end + 1, 11, true, back),
            ]
        },
        Anchor::CircMultiline { alt_circumflex } => {
            let a2 = if alt_circumflex {
                0int
            } else {
                2int
            };
            seq![
                cbx(q, 2, true, q + 4),
                Insn::LdrBlk { t: 11, k: B_NOTBOL },
                cbw(q + 2, 11, true, back),
                b_to(q + 3, e),
            ] + (if alt_circumflex {
                seq![]
            } else {
                seq![Insn::CmpX2X1, bc(q + 5, Cond::Eq, back)]
            }) + pk_tail(q + 4 + a2, n, bb, cml_pk(alt_circumflex, bb)) + probe_before(
                q + 4 + a2 + pkw(n, bb, cml_pk(alt_circumflex, bb)),
                ins,
                n,
                bb,
                e,
                back,
            )
        },
    }
}

/// The words of a word boundary's template.
pub(crate) open spec fn wb_len(ins: Seq<bool>, n: int, bb: bool) -> int {
    3 + pb_len(ins, n, bb) + 2 * pa_len(ins, n, bb)
}

/// The template of `\b` (`\B` when `neg`) at `q` (`btenc::boundary`),
/// `ins` the classes of the word units by the program's tables: the unit
/// before the position is a word unit when the position is past the
/// block's floor word and that unit's class is in `ins`, the unit at it
/// when one is left and its class is; on to the end where the two differ
/// (are the same, for `\B`), else to the backtrack routine.
pub(crate) open spec fn wb_insns(q: int, l: BtLay, neg: bool, ins: Seq<bool>) -> Seq<Insn> {
    let n = l.ncl;
    let bb = l.bail;
    let back = l.back;
    let bw = q + 3 + pb_len(ins, n, bb);
    let bn = bw + pa_len(ins, n, bb);
    let e = bn + pa_len(ins, n, bb);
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
    seq![Insn::LdrBlk { t: 11, k: B_FLOOR }, Insn::CmpReg { n: 2, m: 11 }, bc(q + 2, Cond::Ls, bn)] + probe_before(
        q + 3,
        ins,
        n,
        bb,
        bw,
        bn,
    ) + probe_at(bw, ins, n, bb, rne, req, rne) + probe_at(bn, ins, n, bb, req, rne, req)
}

/// The groups a condition on the capture state tests (BT-cond): `(?(n)`'s
/// one, a duplicated name's list; none for any other condition.
pub(crate) open spec fn cond_groups(p: Program<u8>, cond: Condition) -> Seq<u32> {
    match cond {
        Condition::Group(g) => seq![g],
        Condition::GroupList(i) => if (i as int) < p.lists@.len() {
            p.lists@[i as int]@
        } else {
            seq![]
        },
        _ => seq![],
    }
}

/// The most groups a condition's template tests (BT-cond).
pub(crate) open spec fn cond_max() -> int {
    8
}

/// The test of group `g` at `a` in a condition's template (BT-cond,
/// `vm::recurse::group_set`): its start slot into x15, unset
/// (`u64::MAX`, so the add wraps to 0) on to `skip`; its end slot into
/// x14, unset on to `skip` for the `last` group, else set to `yes`.
/// Past the last group's test is `yes` too.
pub(crate) open spec fn cgrp_insns(a: int, g: int, last: bool, yes: int, no: int) -> Seq<Insn> {
    let sb = (V0 + 2 * g) as u32;
    let skip = if last {
        no
    } else {
        a + 6
    };
    seq![
        Insn::LdrBlk { t: 15, k: sb },
        Insn::AddImm { d: 11, n: 15, imm: 1 },
        cbx(a + 2, 11, false, skip),
        Insn::LdrBlk { t: 14, k: (sb + 1) as u32 },
        Insn::AddImm { d: 11, n: 14, imm: 1 },
        if last {
            cbx(a + 5, 11, false, no)
        } else {
            cbx(a + 5, 11, true, yes)
        },
    ]
}

/// The tests of the groups `gs[i..]` from `a` (BT-cond), six words each.
pub(crate) open spec fn clist_insns(a: int, gs: Seq<u32>, i: int, yes: int, no: int) -> Seq<Insn>
    decreases gs.len() - i,
{
    if 0 <= i < gs.len() {
        cgrp_insns(a, gs[i] as int, i == gs.len() - 1, yes, no) + clist_insns(a + 6, gs, i + 1, yes, no)
    } else {
        seq![]
    }
}

/// The words of a condition's template ([`cond_insns`]) testing `m`
/// groups.
pub(crate) open spec fn cond_len(m: int) -> int {
    6 * m
}

/// The template of the condition at `k` at `q` (BT-cond, `btemit`): the
/// first set group of [`cond_groups`] goes on to the next head (its "yes"
/// branch, past the template), none set to the head of its "no" branch.
/// The position, the state and the stack stay.
pub(crate) open spec fn cond_insns(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    match p.insts@[k] {
        Inst::Cond { cond, no } => {
            let gs = cond_groups(p, cond);
            clist_insns(q, gs, 0, q + cond_len(gs.len() as int), l.heads[no as int])
        },
        _ => seq![],
    }
}

/// A condition layer 1 encodes (BT-cond): one on the capture state
/// (`spec::cond_inst`) testing from one to [`cond_max`] groups, each of
/// the program's.
pub(crate) open spec fn cond_ok(p: Program<u8>, cond: Condition) -> bool {
    let gs = cond_groups(p, cond);
    &&& cond is Group || cond is GroupList
    &&& 1 <= gs.len() <= cond_max()
    &&& forall|i: int| 0 <= i < gs.len() ==> #[trigger] gs[i] <= p.captures
}

// ---- Recursion conditions (BT-cond-R, #1794) ----

/// The calls into the groups `gs[i..]`, each group's in the program's
/// order (BT-cond-R).
pub(crate) open spec fn calls_list(p: Program<u8>, gs: Seq<u32>, i: int) -> Seq<int>
    decreases gs.len() - i,
{
    if 0 <= i < gs.len() {
        super::btrecurse::calls_into(p, gs[i], 0) + calls_list(p, gs, i + 1)
    } else {
        Seq::empty()
    }
}

/// The calls whose mark, found as the innermost open call, makes a
/// recursion condition hold (BT-cond-R, `spec::cond_r_holds`): for
/// `(?(Rn)` the calls into group n, for `(?(R&name)` those into the
/// list's groups; none for `(?(R)`, which any call's mark makes hold, and
/// for any other condition.
pub(crate) open spec fn condr_calls(p: Program<u8>, cond: Condition) -> Seq<int> {
    match cond {
        Condition::RecursionGroup(n) => super::btrecurse::calls_into(p, n, 0),
        Condition::RecursionList(i) => if (i as int) < p.lists@.len() {
            calls_list(p, p.lists@[i as int]@, 0)
        } else {
            Seq::empty()
        },
        _ => Seq::empty(),
    }
}

/// The compare over the calls `cs[i..]` at `at` (BT-cond-R): each call's
/// site, to `yes` on a match.
pub(crate) open spec fn ctree_insns(l: BtLay, cs: Seq<int>, i: int, at: int, yes: int) -> Seq<Insn>
    decreases cs.len() - i,
{
    if 0 <= i < cs.len() {
        seq![Insn::CmpImm { n: 9, imm: l.site[cs[i]] as u32 }, bc(at + 1, Cond::Eq, yes)] + ctree_insns(
            l,
            cs,
            i + 1,
            at + 2,
            yes,
        )
    } else {
        Seq::empty()
    }
}

/// The words of a recursion condition's template ([`condr_insns`]) over
/// `m` calls' sites: the call link's load, the compare, its `b`.
pub(crate) open spec fn condr_len(m: int) -> int {
    12 + 2 * m
}

/// The template of the recursion condition at `k` at `q` (BT-cond-R,
/// #1794; BT-link S4, #2255), as `spec::cond_next_r` reads the stack: the
/// call link's load (`btrecurse::link_insns`) finds the innermost open
/// call's frame (`spec::rec_open`) in one load, and with no open call
/// goes to the head of the "no" branch. At the call's frame (`q + 11`,
/// its site in x9) the compare over [`condr_calls`]' sites
/// ([`ctree_insns`]) goes on past the template (the "yes" branch, the
/// next head, as [`cond_insns`]), and past it a `b` goes there too for
/// `(?(R)` and to the head of the "no" branch for any other. The
/// position, the state and the stack stay; only x9, x16 and the flags
/// move. Opaque, so that the proofs that unfold `body_insns` do not carry
/// its words ([`lemma_condr_len`] gives their count).
#[verifier::opaque]
pub(crate) open spec fn condr_insns(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    match p.insts@[k] {
        Inst::Cond { cond, no } => {
            let cs = condr_calls(p, cond);
            let nh = l.heads[no as int];
            let yes = q + condr_len(cs.len() as int);
            super::btrecurse::link_insns(q, l, nh) + ctree_insns(l, cs, 0, q + 11, yes) + seq![
                b_to(
                    q + 11 + 2 * cs.len(),
                    if cond is Recursion {
                        yes
                    } else {
                        nh
                    },
                ),
            ]
        },
        _ => Seq::empty(),
    }
}

/// [`calls_list`] reads the instructions only.
proof fn lemma_calls_list_same(p: Program<u8>, q: Program<u8>, gs: Seq<u32>, i: int)
    requires
        p.insts == q.insts,
    ensures
        calls_list(p, gs, i) == calls_list(q, gs, i),
    decreases gs.len() - i,
{
    if 0 <= i < gs.len() {
        super::btrecurse::lemma_calls_same(p, q, gs[i], 0);
        lemma_calls_list_same(p, q, gs, i + 1);
    }
}

/// A recursion condition's calls, check and words read the instructions
/// and the lists only (as [`lemma_tmpl_nonutf`] and
/// [`lemma_inst_nonutf`] need).
pub(crate) proof fn lemma_condr_same(p: Program<u8>, q: Program<u8>, l: BtLay, k: int, at: int)
    requires
        p.insts == q.insts,
        p.lists == q.lists,
        0 <= k < p.insts@.len(),
    ensures
        p.insts@[k] matches Inst::Cond { cond, .. } ==> condr_calls(p, cond) == condr_calls(q, cond)
            && condr_ok(p, l, cond) == condr_ok(q, l, cond),
        condr_insns(p, l, k, at) == condr_insns(q, l, k, at),
{
    reveal(condr_insns);
    if let Inst::Cond { cond, .. } = p.insts@[k] {
        match cond {
            Condition::RecursionGroup(n) => super::btrecurse::lemma_calls_same(p, q, n, 0),
            Condition::RecursionList(i) => if (i as int) < p.lists@.len() {
                lemma_calls_list_same(p, q, p.lists@[i as int]@, 0);
            },
            _ => {},
        }
        assert(crate::vm::spec::no_recurse(q) == crate::vm::spec::no_recurse(p));
    }
}

/// [`ctree_insns`]' words: two per call.
pub(crate) proof fn lemma_ctree_len(l: BtLay, cs: Seq<int>, i: int, at: int, yes: int)
    requires
        0 <= i <= cs.len(),
    ensures
        ctree_insns(l, cs, i, at, yes).len() == 2 * (cs.len() - i),
    decreases cs.len() - i,
{
    if i < cs.len() {
        lemma_ctree_len(l, cs, i + 1, at + 2, yes);
    }
}

/// [`condr_insns`]' words: [`condr_len`] of [`condr_calls`]' count.
pub(crate) proof fn lemma_condr_len(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is Cond,
    ensures
        condr_insns(p, l, k, q).len() == condr_len(condr_calls(p, p.insts@[k]->cond).len() as int),
{
    reveal(condr_insns);
    let cs = condr_calls(p, p.insts@[k]->cond);
    let yes = q + condr_len(cs.len() as int);
    lemma_ctree_len(l, cs, 0, q + 11, yes);
}

/// A recursion condition layer 1 encodes (BT-cond-R, #1794): one of the
/// three (`spec::cond_r_inst`), a list's in the program, in a program
/// with a recursion's instruction whose layout gives the calls' sites (as
/// [`acc_rec_ok`]'s) and the call link's word (`l.rec`, BT-link S4), at
/// most 63 calls compared (as a `GroupEnd`'s tree). With the bail class
/// too (BT-condR-u): the template reads no unit.
pub(crate) open spec fn condr_ok(p: Program<u8>, l: BtLay, cond: Condition) -> bool {
    &&& cond is Recursion || cond is RecursionGroup || (cond matches Condition::RecursionList(i) && (i as int)
        < p.lists@.len())
    &&& !crate::vm::spec::no_recurse(p)
    &&& l.rec
    &&& 0 <= l.c0 < l.e0 < l.m0 <= nsites(l)
    &&& l.m0 <= 255
    &&& condr_calls(p, cond).len() < 64
}

/// The data word a counted group's test (`Repeat`, BT-count) keeps past
/// its minimum: its maximum, `u64::MAX` for no bound, which no count
/// below `2^63` reaches.
pub(crate) open spec fn count_max(max: u32) -> int {
    if max == u32::MAX {
        u64::MAX as int
    } else {
        max as int
    }
}

/// The data word a `RegIncr` compares its count with (BT-count): a count
/// at or past it bails, so that every register stays below `2^63`
/// (`btnative::vars_fit`).
pub(crate) open spec fn incr_cap() -> int {
    0x7FFF_FFFF_FFFF_FFFF
}

/// Where the choice point a `Repeat` at `k` pushes resumes (BT-count,
/// `spec::count_next_c`): a greedy one's exit, a lazy one's body.
pub(crate) open spec fn count_res(inst: Inst, k: int) -> int {
    match inst {
        Inst::Repeat { greedy, exit, .. } => if greedy {
            exit as int
        } else {
            k + 1
        },
        _ => k + 1,
    }
}

/// The template of a counted group's test or an empty-iteration check
/// at `k` at `q` (BT-count, `spec::count_next_c`).
///
/// - `Repeat`: its count from its register into x11; below the minimum
///   (the data word `dw[k]`) on to the body, the next head; at or past
///   the maximum (`dw[k] + 1`, [`count_max`]) to the exit's head; else
///   its frame pushed for [`count_res`], then on to the body (greedy,
///   past the template) or to the exit's head (lazy).
/// - `NullCheck`: its register into x11, to the exit's head where it is
///   the position, else on to the next head.
pub(crate) open spec fn count_insns(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    let vreg = V0 + l.nslots;
    match p.insts@[k] {
        Inst::Repeat { reg, greedy, exit, .. } => {
            let d = l.dw[k];
            seq![
                Insn::LdrBlk { t: 11, k: (vreg + reg) as u32 },
                Insn::LdrBlk { t: 15, k: d as u32 },
                Insn::CmpReg { n: 11, m: 15 },
                bc(q + 3, Cond::Lo, l.heads[k + 1]),
                Insn::LdrBlk { t: 15, k: (d + 1) as u32 },
                Insn::CmpReg { n: 11, m: 15 },
                bc(q + 6, Cond::Hs, l.heads[exit as int]),
            ] + push_insns(q + 7, l.site[k], l) + (if greedy {
                seq![]
            } else {
                seq![b_to(q + 7 + push_len(l), l.heads[exit as int])]
            })
        },
        Inst::NullCheck { reg, exit } => seq![
            Insn::LdrBlk { t: 11, k: (vreg + reg) as u32 },
            Insn::CmpReg { n: 2, m: 11 },
            bc(q + 2, Cond::Eq, l.heads[exit as int]),
        ],
        _ => seq![],
    }
}

/// The words of [`count_insns`]: a `Repeat`'s tests, push and (lazy)
/// branch; a `NullCheck`'s three.
pub(crate) open spec fn count_len(inst: Inst, l: BtLay) -> int {
    match inst {
        Inst::Repeat { greedy, .. } => 7 + push_len(l) + if greedy {
            0int
        } else {
            1int
        },
        _ => 3,
    }
}

/// The template of a `RegIncr` at `k` at `q` (BT-count): its count into
/// x11, the bail exit at or past [`incr_cap`] (the data word `dw[k]`, in
/// x15), else one more stored back, with its trail charge.
pub(crate) open spec fn incr_insns(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    let vreg = V0 + l.nslots;
    match p.insts@[k] {
        Inst::RegIncr { reg } => seq![
            Insn::LdrBlk { t: 11, k: (vreg + reg) as u32 },
            Insn::LdrBlk { t: 15, k: l.dw[k] as u32 },
            Insn::CmpReg { n: 11, m: 15 },
            bc(q + 3, Cond::Hs, bail_pc()),
        ] + store_insns(q + 4, seq![Insn::AddImm { d: 11, n: 11, imm: 1 }], 11, vreg + reg, l),
        _ => seq![],
    }
}

/// The template of the control item (`Split`, `Jump`, `Fail`) at `k`, at
/// `q` past its head's charge: a `Split` pushes its second and goes to its
/// first, a `Jump` goes to its target, and `Fail` backtracks.
pub(crate) open spec fn ctl_insns(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    match p.insts@[k] {
        Inst::Split { first, .. } => push_insns(q, l.site[k], l) + (if first as int != k + 1 {
            seq![b_to(q + push_len(l), l.heads[first as int])]
        } else {
            seq![]
        }),
        Inst::Jump(t) => if t as int != k + 1 {
            seq![b_to(q, l.heads[t as int])]
        } else {
            seq![]
        },
        // A callout point (BT-callout-nop, #1831): no words, as a `Jump`
        // to the next instruction.
        Inst::Callout(_) => seq![],
        _ => seq![b_to(q, l.back)],
    }
}

/// The template of the state item at `k`, at `q` past its head's charge:
/// its stores into the variables, each with its trail charge.
pub(crate) open spec fn state_insns(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    let vreg = V0 + l.nslots;
    match p.insts@[k] {
        Inst::Save(j) => store_insns(q, seq![], 2, V0 + j, l),
        Inst::Capture { group, reg } => store_insns(
            q,
            seq![Insn::LdrBlk { t: 11, k: (vreg + reg) as u32 }],
            11,
            V0 + 2 * group,
            l,
        ) + store_insns(q + 6, seq![], 2, V0 + 2 * group + 1, l),
        Inst::RegSavePos { reg } => store_insns(q, seq![], 2, vreg + reg, l),
        Inst::RegSet { reg, .. } => store_insns(q, seq![Insn::LdrBlk { t: 11, k: l.dw[k] as u32 }], 11, vreg + reg, l),
        _ => store_insns(q, seq![], 2, vstart(l), l),
    }
}

/// `.` in a program with the bail class (#835): in UTF mode `.` steps over
/// the continuation units after its unit, so the code reads the unit after
/// the one it takes and bails at the bail class's ([`peek_insns`]).
pub(crate) open spec fn peeks(inst: Inst, bb: bool) -> bool {
    bb && (inst is Any || inst is AnyNotNewline)
}

/// The peek at `q` of the unit at the position (`btenc::peek`): on at
/// `q + 5` at the window's end or at a unit below 0x80, else the bail exit
/// (every unit at or above 0x80 is the bail class's). The position does not
/// move. `n` and `bb` are the map's, which it does not read.
pub(crate) open spec fn peek_insns(q: int, n: int, bb: bool) -> Seq<Insn> {
    seq![
        Insn::CmpX2X1,
        bc(q + 1, Cond::Hs, q + 5),
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::CmpImm { n: 9, imm: 0x80 },
        bc(q + 4, Cond::Hs, b3_pc()),
    ]
}

/// The words after a local item's unit tests at `q`: `inst`'s peek when it
/// [`peeks`], else none.
pub(crate) open spec fn pk_insns(inst: Inst, q: int, n: int, bb: bool) -> Seq<Insn> {
    if peeks(inst, bb) {
        peek_insns(q, n, bb)
    } else {
        seq![]
    }
}

/// The body of instruction `k`'s template at `q` (past its head's
/// charge), by its kind; a local item's for an instruction layer 1 does
/// not encode ([`inst_ok`] refuses it).
pub(crate) open spec fn body_insns(p: Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    match p.insts@[k] {
        Inst::Split { .. } | Inst::Jump(_) | Inst::Fail | Inst::Callout(_) => ctl_insns(p, l, k, q),
        Inst::Match => match_insns(q, l),
        Inst::SetStart | Inst::Save(_) | Inst::Capture { .. } | Inst::RegSavePos { .. } | Inst::RegSet { .. } =>
            state_insns(p, l, k, q),
        // A `\R` repeat's (BT-R-rep).
        Inst::RepeatOne { mode, .. } => if p.insts@[k + 1] is AnyNewline {
            super::btnlrep::nlrep_insns(q, l, k, mode, super::btnl::nl_uni(p))
        } else if p.insts@[k + 1] is NlWide {
            // A repeat of the view's UTF `\R` (BT-R-rep-utf).
            super::btnlu2::nlrepv_insns(q, l, k, mode, super::btnl::nl_uni(p))
        } else if p.insts@[k + 1] is ExtGrapheme {
            // A `\X` repeat's (BT-X-rep).
            super::btxgrep::xgrep_insns(q, l, k, mode)
        } else if super::btreplit::rlit_at(p, k) {
            // A repeated literal's (BT-rep-lit).
            super::btreplit::rlit_body(p, l, k, q)
        } else if super::btpropwr::pwrep_at(p, k) {
            // A possessive UTF property repeat's (BT-propw).
            super::btpropwr::pwrep_body(p, l, k, q)
        } else {
            rep_insns(q, l, k, mode, peeks(p.insts@[k + 1], l.bail))
        },
        Inst::Backref { group, caseless } => if caseless {
            refi_insns(q, l, group as int, unset_ok(p))
        } else {
            ref_insns(q, l, group as int, unset_ok(p))
        },
        // A duplicate-name reference (BT-reflist), caseless (BT-reflist-i).
        Inst::BackrefList { list, caseless } => if caseless {
            super::btreflisti::reflisti_insns(q, l, ref_groups(p, list), unset_ok(p))
        } else {
            reflist_insns(q, l, ref_groups(p, list), unset_ok(p))
        },
        Inst::Assert(a) => anchor_insns(q, l, a, l.ins[k][0]),
        Inst::WordBoundary { negated } => wb_insns(q, l, negated, l.ins[k][0]),
        // A group's end in a layout with a non-atomic lookaround (BT-napl).
        Inst::LookStart { .. } | Inst::LookEnd => if super::btnapl::own_n(p, l, k) {
            super::btnapl::end_insns(p, l, k, q)
        } else {
            look_insns(p, l, k, q)
        },
        Inst::AtomicStart | Inst::AtomicEnd => if super::btnapl::own_n(p, l, k) {
            super::btnapl::end_insns(p, l, k, q)
        } else {
            group_insns(p, l, k, q)
        },
        // An `(*ACCEPT)` (BT-accept), else a verb (BT-verbs).
        Inst::Verb { .. } => if crate::vm::spec::accept_at(p, k) {
            accept_insns(p, l, k, q)
        } else {
            verb_insns(p, l, k, q)
        },
        Inst::Cond { .. } => if crate::vm::spec::cond_r_inst(p.insts@[k]) {
            condr_insns(p, l, k, q)
        } else {
            cond_insns(p, l, k, q)
        },
        // A counted group's test, an empty-iteration check and a count's
        // increment (BT-count).
        Inst::Repeat { .. } | Inst::NullCheck { .. } => count_insns(p, l, k, q),
        Inst::RegIncr { .. } => incr_insns(p, l, k, q),
        // A call and a called group's end (BT-recurse).
        Inst::Recurse { .. } | Inst::GroupEnd { .. } => super::btrecurse::rec_insns(p, l, k, q),
        // A lone `\R` (BT-R).
        Inst::AnyNewline => super::btnl::nl_insns(q, l.back, super::btnl::nl_uni(p)),
        // A script run's check (BT-sr).
        Inst::ScriptRun { reg } => if l.bail { super::btsru::sru_insns(q, l, reg as int) } else { sr_insns(q, l, reg as int) },
        // The native view's `LiteralAlt` (BT-wide).
        Inst::LiteralAlt { .. } => super::btwide::lalt_body(p, l, k, q),
        Inst::BackrefWide { .. } => super::btrefw::refw_body(p, l, k, q),
        // The native view's `AnyWide` (BT-wany).
        Inst::AnyWide { .. } => super::btwany::wany_body(p, l, k, q),
        // The native view's `NlWide` (BT-R-utf).
        Inst::NlWide => super::btnlu::nlw_body(p, l, k, q),
        Inst::PropWide { .. } => super::btpropw::pw_body(p, l, k, q),
        // A lone `\X` (BT-X).
        Inst::ExtGrapheme => super::btxg::xg_insns(q, l.back, l.bail),
        Inst::AnyNotNewline if super::btcrlf::crlf_at(p) => super::btcrlf::crlf_insns(q, l.back),
        // A narrow item's tests have no bail compare (BT-narrow, #1936).
        _ => {
            let u = units_insns(q, l.ins[k], 0, l.ncl, super::btnarrow::ibail(p, l, k), l.back);
            u + pk_insns(p.insts@[k], q + u.len(), l.ncl, l.bail)
        },
    }
}

/// The template of instruction `k` of `p` at its head (`btenc::encode`'s
/// first pass): its charge, then its body.
#[verifier::opaque]
pub(crate) open spec fn tmpl(p: Program<u8>, l: BtLay, k: int) -> Seq<Insn> {
    let h = l.heads[k];
    chg_insns(h, l.chg[k]) + body_insns(p, l, k, h + chg_len(l.chg[k]))
}

/// Instruction `inst` goes on to the next one when it does not fail, inside
/// its block: a local item or a state item (`btenc::straight`). A
/// backreference ends its block, as a repeat does: its unit loop is a loop
/// head, so the code after it charges again before any back edge. A
/// one-step lookaround ends its block too: it goes on past its `LookEnd`.
/// So does a group's start or end (BT-group): a start pushes its mark,
/// which takes the block's call, and an end's scan is a loop. So does a
/// script run's check (BT-sr): its loop charges a call for each unit, so
/// the code after it charges again. So does a callout point
/// (BT-callout-nop, #1831), which has no words, as a `Jump` to the next
/// instruction has none: the next head charges, so an empty template
/// never sits inside a block.
pub(crate) open spec fn straight(inst: Inst) -> bool {
    !(inst is Split || inst is Jump || inst is Fail || inst is Match || inst is RepeatOne || inst is Backref
        || inst is BackrefList || inst is LookStart || inst is LookEnd || inst is AtomicStart || inst is AtomicEnd || inst is Verb
        || inst is Cond || inst is Repeat || inst is NullCheck || inst is Recurse || inst is GroupEnd
        || inst is ScriptRun || inst is Callout || inst is BackrefWide)
}

/// Instruction `inst` at `j` branches to `k`: a `Jump` to its target, a
/// `Split` to its two, a `RepeatOne` to its continuation, a one-step
/// lookaround past its `LookEnd`.
pub(crate) open spec fn goes_to(inst: Inst, j: int, k: int) -> bool {
    match inst {
        Inst::Jump(t) => t as int == k,
        Inst::Split { first, second } => first as int == k || second as int == k,
        Inst::RepeatOne { .. } => j + 2 == k,
        // A condition's "no" branch (BT-cond); its "yes" branch is the
        // next head, which charges as it follows one not straight.
        Inst::Cond { no, .. } => no as int == k,
        // A counted group's test's or an empty-iteration check's exit
        // (BT-count), and a counted group's body, where its choice point
        // may resume (its next head charges anyway, as it follows one
        // not straight).
        Inst::Repeat { exit, .. } => exit as int == k || j + 1 == k,
        Inst::NullCheck { exit, .. } => exit as int == k,
        // A call's group (BT-recurse); the instruction after a call, where
        // a return goes on, is a head as it follows one not straight.
        Inst::Recurse { target, .. } => target as int == k,
        // A group lookaround's negative side goes past its `LookEnd`
        // too (BT-group); for a one-step one that is `j + 3`. An
        // assertion condition's "no" branch (BT-look-cond).
        Inst::LookStart { end, cond_no, .. } => j + 3 == k || end as int + 1 == k || (cond_no matches Some(t) && t as int == k),
        _ => false,
    }
}

/// The charges pay for every step (VS8's fuel): the first instruction and
/// every one a branch goes to or that follows one not [`straight`]
/// charges, below 4096 calls; `pre[k]`, the calls charged ahead for `k`
/// and the rest of its block, is at least 1, its charge at a head and one
/// less than the one before it inside a block.
#[verifier::opaque]
pub(crate) open spec fn charges_ok(p: Program<u8>, l: BtLay) -> bool {
    let n = p.insts@.len() as int;
    &&& l.chg.len() == n && l.pre.len() == n
    &&& n >= 1 ==> l.chg[0] > 0
    &&& forall|k: int|
        0 <= k < n ==> 0 <= #[trigger] l.chg[k] < 0x1000 && 1 <= l.pre[k] && (l.chg[k] > 0 ==> l.pre[k] == l.chg[k])
            && (l.chg[k] == 0 ==> k >= 1 && straight(p.insts@[k - 1]) && l.pre[k] == l.pre[k - 1] - 1)
    &&& forall|j: int, k: int|
        0 <= j < n && 0 <= k < n && #[trigger] goes_to(p.insts@[j], j, k) ==> l.chg[k] > 0
}

/// The template of instruction `k` falls through to the next head.
pub(crate) open spec fn falls(p: Program<u8>, k: int) -> bool {
    match p.insts@[k] {
        Inst::Split { first, .. } => first as int == k + 1,
        Inst::Jump(t) => t as int == k + 1,
        // A lazy counted group's test ends with its branch to the exit
        // (BT-count).
        Inst::Repeat { greedy, .. } => greedy,
        Inst::Fail | Inst::Match | Inst::RepeatOne { .. } | Inst::LookStart { .. } | Inst::LookEnd
        | Inst::AtomicStart | Inst::AtomicEnd | Inst::Verb { .. } | Inst::Recurse { .. } | Inst::GroupEnd { .. } =>
            false,
        _ => true,
    }
}

/// The resume template of the site at instruction `k`, at `res[site]`
/// (`btenc::resume_repeat`, which first charges the step backtracking onto
/// a repeat's choice point is, or a `Split`'s branch to its second).
#[verifier::opaque]
pub(crate) open spec fn resume_insns(p: Program<u8>, l: BtLay, k: int) -> Seq<Insn> {
    let q = l.res[l.site[k]];
    match p.insts@[k] {
        Inst::Split { second, .. } => seq![b_to(q, l.heads[second as int])],
        // A counted group's test's choice point (BT-count): on at its
        // other way's head.
        Inst::Repeat { .. } => seq![b_to(q, l.heads[count_res(p.insts@[k], k)])],
        // A `\R` repeat's (BT-R-rep).
        Inst::RepeatOne { .. } if p.insts@[k + 1] is AnyNewline => super::btnlrep::nlrep_res_insns(q, l, k),
        // A repeat of the view's UTF `\R` (BT-R-rep-utf).
        Inst::RepeatOne { .. } if p.insts@[k + 1] is NlWide => super::btnlu2::nlrepw_res_insns(q, l, k),
        // A `\X` repeat's (BT-X-rep).
        Inst::RepeatOne { .. } if p.insts@[k + 1] is ExtGrapheme => super::btxgrep::xgrep_res_insns(p, q, l, k),
        // A repeated literal's (BT-rep-lit).
        Inst::RepeatOne { .. } if super::btreplit::rlit_at(p, k) => super::btreplit::rlit_res(p, l, k, q),
        Inst::RepeatOne { max, mode, .. } => chg_insns(q, 1) + {
            let q = q + 2;
            let ins = l.ins[k + 1][0];
            let u = ut_len(ins, l.ncl, l.bail);
            let pk = peeks(p.insts@[k + 1], l.bail);
            let ln = u + pkw(l.ncl, l.bail, pk);
            if mode == RepeatMode::Lazy {
                let bounded = max != u32::MAX;
                let p0 = q + 1 + ln + if bounded {
                    2int
                } else {
                    0int
                };
                let cont = p0 + push_len(l);
                seq![cbx(q, 14, false, bail_pc())] + ut_insns(q + 1, ins, l.ncl, l.bail, l.back) + pk_tail(
                    q + 1 + u,
                    l.ncl,
                    l.bail,
                    pk,
                ) + (if bounded {
                    seq![Insn::SubImm { d: 14, n: 14, imm: 1 }, cbx(q + 2 + ln, 14, false, cont)]
                } else {
                    seq![]
                }) + push_insns(p0, l.site[k], l) + seq![b_to(cont, l.heads[k + 2])]
            } else {
                let cont = q + 5 + push_len(l);
                seq![
                    Insn::CmpReg { n: 2, m: 14 },
                    bc(q + 1, Cond::Ls, bail_pc()),
                    Insn::SubX2 { t: 2 },
                    Insn::CmpReg { n: 2, m: 14 },
                    bc(q + 4, Cond::Ls, cont),
                ] + push_insns(q + 5, l.site[k], l) + seq![b_to(cont, l.heads[k + 2])]
            }
        },
        // A group's mark (BT-group).
        Inst::AtomicStart | Inst::LookStart { .. } => mark_res_insns(p, l, k, q),
        // A verb's frame (BT-verbs).
        // A `(*SKIP:NAME)`'s (BT-skipname, `btskipn`).
        Inst::Verb { .. } => if crate::vm::spec::skip_named(p, k) is Some {
            super::btskipn::skipn_res_insns(p, l, k, q)
        } else {
            verb_res_insns(p, l, k, q)
        },
        // A call's or a return's mark (BT-recurse).
        Inst::Recurse { .. } | Inst::GroupEnd { .. } => super::btrecurse::rec_res_insns(l, q),
        // A closed marker's frame (BT-napl), the restore site's (BT-scs).
        Inst::LookEnd | Inst::Match => super::btnapl::lres_insns(p, l, k, q),
        _ => seq![],
    }
}

/// The dispatch's search tree from `pc` over the sites `lo..hi`, a miss
/// going to `x`: none left, `b x`; else, at the middle site `mid`,
/// `cmp w9, #mid; b.eq` to its resume template, `b.lo` (unsigned) to the
/// tree over `lo..mid`, which lies past the tree over `mid + 1..hi` that
/// follows. `4 * (hi - lo) + 1` words (`btrun::lemma_disp_len`), and a
/// site id meets at most 10 of the compares (1023 sites).
pub(crate) open spec fn disp_tree(pc: int, lo: int, hi: int, x: int, l: BtLay) -> Seq<Insn>
    decreases hi - lo,
{
    if hi <= lo {
        seq![b_to(pc, x)]
    } else {
        let mid = (lo + hi) / 2;
        let left = pc + 4 * (hi - mid);
        seq![Insn::CmpImm { n: 9, imm: mid as u32 }, bc(pc + 1, Cond::Eq, l.res[mid]), bc(pc + 2, Cond::Lo, left)]
            + disp_tree(pc + 3, mid + 1, hi, x, l) + disp_tree(left, lo, mid, x, l)
    }
}

/// The most sites the dispatch compares in a chain ([`disp_chain`]);
/// above it, a search tree ([`disp_tree`]). The two run as many words on
/// average at 3 and 4 sites, and the tree fewer from 5; 4 keeps a 4-site
/// alternation that backtracks through every site on the chain (#2349).
pub(crate) const DISP_CHAIN_MAX: usize = 4;

/// The dispatch's chain from `pc` over the sites `s..`: `cmp w9, #s;
/// b.eq` to each site's resume template, a miss falling past it.
pub(crate) open spec fn disp_chain(pc: int, s: int, l: BtLay) -> Seq<Insn>
    decreases nsites(l) - s,
{
    if s >= nsites(l) || s < 0 {
        seq![]
    } else {
        seq![Insn::CmpImm { n: 9, imm: s as u32 }, bc(pc + 1, Cond::Eq, l.res[s])] + disp_chain(pc + 2, s + 1, l)
    }
}

/// Whether the dispatch is a chain ([`DISP_CHAIN_MAX`]).
pub(crate) open spec fn disp_is_chain(l: BtLay) -> bool {
    nsites(l) <= DISP_CHAIN_MAX as int
}

/// The dispatch's words: [`disp_chain`]'s `2n` or [`disp_tree`]'s
/// `4n + 1` over the `n` sites.
pub(crate) open spec fn disp_len(l: BtLay) -> int {
    if disp_is_chain(l) {
        2 * nsites(l)
    } else {
        4 * nsites(l) + 1
    }
}

/// The dispatch from `pc` over every site, a chain or a search tree
/// ([`disp_is_chain`]), a miss going past it, to the bail after it.
pub(crate) open spec fn disp_insns(pc: int, l: BtLay) -> Seq<Insn> {
    if disp_is_chain(l) {
        disp_chain(pc, 0, l)
    } else {
        disp_tree(pc, 0, nsites(l), pc + disp_len(l), l)
    }
}

/// Where the next start (BT-F, [`next_insns`]) is: past the backtrack
/// routine's dispatch and the entry's stub.
pub(crate) open spec fn next_pc(l: BtLay) -> int {
    stub_pc(l) + stub_len(l)
}

/// Where the entry's stub ([`stub_insns`]) is: past the backtrack
/// routine's dispatch.
pub(crate) open spec fn stub_pc(l: BtLay) -> int {
    l.back + 11 + 2 * nv(l) + disp_len(l)
}

/// The entry's stub's words: none without a skip (BT-link S2: nor
/// recursion); BT-scs: a layout that narrows the view has
/// `btscs::x12_stub_insns` and the next start's guard
/// (`btscs::scs_guard`).
pub(crate) open spec fn stub_len(l: BtLay) -> int {
    if l.scs {
        super::btscs::x12_stub_len() + 2
    } else if l.skip.len() == 0 && !l.rec {
        0
    } else {
        3 + lz_len(l)
    }
}

/// BT-link S2: a recursion layout's entry zeroes the call link's word
/// (`ldr x11, [x3, #B_ZERO]; str x11, [x3, #8L]`, [`blink`]): no call
/// is open at an attempt's first template. Without a skip, whose stub
/// goes back to the first template, a call's charge first
/// ([`chg_insns`]: the checker's rule for a branch back, JS2). None
/// otherwise.
pub(crate) open spec fn lz_insns(q: int, l: BtLay) -> Seq<Insn> {
    if !l.rec {
        seq![]
    } else if l.skip.len() == 0 {
        chg_insns(q, 1) + seq![Insn::LdrBlk { t: 11, k: B_ZERO }, Insn::StrBlk { t: 11, k: blink(l) as u32 }]
    } else {
        seq![Insn::LdrBlk { t: 11, k: B_ZERO }, Insn::StrBlk { t: 11, k: blink(l) as u32 }]
    }
}

/// [`lz_insns`]' words.
pub(crate) open spec fn lz_len(l: BtLay) -> int {
    if !l.rec {
        0
    } else if l.skip.len() == 0 {
        4
    } else {
        2
    }
}

/// Where the entry's stub goes: the first template, or with a skip the
/// next start's skip.
pub(crate) open spec fn stub_to(l: BtLay) -> int {
    if l.skip.len() == 0 {
        head0_pc()
    } else {
        next_pc(l) + 10
    }
}

/// The entry's stub at `q`, with a skip: the match calls and the heap
/// bytes from the block, and the next start's skip with the call's start
/// in x2, so the code finds the first start itself. BT-scs: a layout that
/// narrows the view copies the whole length into x12 first
/// (`btscs::x12_stub_insns`, to [`stub_to`]), and past it lies the guard
/// the backtrack routine goes to with no frame left
/// (`btscs::scs_guard`, [`back_nx`]; main's Q5 (a)). BT-link S2: a
/// recursion layout enters here with or without a skip: the calls and
/// the heap bytes, the link's zero ([`lz_insns`]), then [`stub_to`].
pub(crate) open spec fn stub_insns(q: int, l: BtLay) -> Seq<Insn> {
    if l.scs {
        super::btscs::x12_stub_insns(q, stub_to(l)) + super::btscs::scs_guard(q + super::btscs::x12_stub_len())
    } else if l.skip.len() == 0 && !l.rec {
        seq![]
    } else {
        seq![Insn::LdrBlk { t: 8, k: 0 }, Insn::LdrBlk { t: 13, k: 1 }] + lz_insns(q + 2, l) + seq![
            b_to(q + 2 + lz_len(l), stub_to(l)),
        ]
    }
}

/// Where the backtrack routine goes with no frame left: the next start,
/// or (BT-scs, main's Q5 (a)) for a layout that narrows the view its
/// guard just before it (`btscs::scs_guard`), which bails unless x1 is
/// x12, the whole length.
pub(crate) open spec fn back_nx(l: BtLay) -> int {
    if l.scs {
        next_pc(l) - 2
    } else {
        next_pc(l)
    }
}

/// Where the entry goes: the prologue's loads before the first template,
/// or with a skip (BT-scs: or a narrowed view; BT-link S2: or recursion)
/// the entry's stub.
pub(crate) open spec fn entry_pc(l: BtLay) -> int {
    if l.skip.len() == 0 && !l.scs && !l.rec {
        start_pc()
    } else {
        stub_pc(l)
    }
}

/// The block stores of `xT` into the words `k0..k0 + n`.
pub(crate) open spec fn fill_insns(k0: int, n: int) -> Seq<Insn> {
    Seq::new(n as nat, |j: int| Insn::StrBlk { t: 11, k: (k0 + j) as u32 })
}

/// The next start at `q` (BT-F, `btenc::encode`), where the backtrack
/// routine goes with no frame left: the attempt from the start in `B_AT`
/// failed. With the start at `B_HI`, no match; else it charges the next
/// attempt's own match call (none left: bail); with the start at the
/// window's end, no match; else the start one on, past the starts the
/// skip steps over ([`skip_insns`]), in `B_AT` and the match start, the
/// slots unset and the registers zero (`start_config`), and the first
/// template ([`start_insns`]).
pub(crate) open spec fn next_insns(q: int, l: BtLay) -> Seq<Insn> {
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
    ] + skip_insns(q + 10, l) + sread_insns(q + 10 + skip_len(l), l) + start_insns(q + 10 + skip_len(l) + sread_len(l), l)
}

/// Whether the next start reads its unit before its attempt
/// ([`sread_insns`]): a program with the bail class and no skip (a skip
/// takes the bail class or steps over it, `skip_ok`).
pub(crate) open spec fn sreads(l: BtLay) -> bool {
    l.bail && l.skip.len() == 0
}

/// The next start's read at `q` ([`sreads`], #835): the start in x2 into
/// `B_AT`; at the window's end nothing more, else its unit's class, and
/// the bail class's exit for the bail class. An attempt from a start
/// inside a character (a continuation unit, at or above 0x80) then never
/// answers, even one that would read no unit; with a skip, the skip stops
/// at such a unit only to bail there. Nothing without [`sreads`].
pub(crate) open spec fn sread_insns(q: int, l: BtLay) -> Seq<Insn> {
    if sreads(l) {
        seq![
            Insn::StrBlk { t: 2, k: B_AT },
            Insn::CmpX2X1,
            bc(q + 2, Cond::Hs, q + 7),
            Insn::LdrbSubject { t: 9, m: 2 },
            Insn::LdrbTable { t: 9, b: 5 },
            Insn::CmpImm { n: 9, imm: (l.ncl - 1) as u32 },
            bc(q + 6, Cond::Eq, b3_pc()),
        ]
    } else {
        seq![]
    }
}

/// [`sread_insns`]' words.
pub(crate) open spec fn sread_len(l: BtLay) -> int {
    if sreads(l) {
        7
    } else {
        0
    }
}

/// The next start's skip at `q` (BT-F, `btenc::encode`), with the start
/// one on in x2: nothing without a skip; else the last start into x11,
/// the vector scan ([`vscan_insns`]) when there is one, and the per-unit
/// loop ([`scal_insns`]): the starts whose unit's class the skip rejects
/// (the program's first unit test fails there, [`skip_ok`]) are stepped
/// over with no attempt, to the no-match exit at the window's end or past
/// the last start. The start found is charged its own match call again:
/// the loop's back edge gave up what the charge before it paid (JS2's
/// `paid`).
pub(crate) open spec fn skip_insns(q: int, l: BtLay) -> Seq<Insn> {
    if l.skip.len() == 0 {
        seq![]
    } else {
        seq![Insn::LdrBlk { t: 11, k: B_HI }] + vs_insns(q + 1, l) + scal_insns(q + 1 + vec_len(l), l)
    }
}

/// The skip's per-unit loop with its head at `t`: past the window's end,
/// no match; else the unit's class, the next start for a class the skip
/// rejects, and for one it takes, no match past the last start (x11),
/// else the attempt's call charged.
pub(crate) open spec fn scal_insns(t: int, l: BtLay) -> Seq<Insn> {
    let n = l.ncl;
    let take = takes(l.skip, n);
    let rej = srej(t, l);
    let go = rej + 2;
    seq![
        Insn::CmpX2X1,
        bc(t + 1, Cond::Hs, nomatch_pc()),
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::LdrbTable { t: 9, b: 5 },
    ] + chain_insns(
        t + 4,
        l.skip,
        take,
        0,
        n,
        if take {
            go
        } else {
            rej
        },
    ) + (if take {
        seq![]
    } else {
        seq![b_to(rej - 1, go)]
    }) + seq![
        Insn::AddX2,
        b_to(rej + 1, t),
        Insn::CmpReg { n: 2, m: 11 },
        bc(go + 1, Cond::Hi, nomatch_pc()),
        Insn::SubsW8 { imm: 1 },
        bc(go + 3, Cond::Lo, bail_pc()),
    ]
}

/// Where the per-unit loop with its head at `t` steps over a rejected
/// start (its `add x2`): past the bound, the unit's class and the class
/// compares.
pub(crate) open spec fn srej(t: int, l: BtLay) -> int {
    let n = l.ncl;
    let k = count_eq(l.skip, true, 0, n);
    let take = takes(l.skip, n);
    let m = if take {
        k
    } else {
        n - k
    };
    t + 4 + 2 * m + if take {
        0int
    } else {
        1int
    }
}

/// Where the skip at `q` steps over a rejected start: its per-unit loop's
/// ([`srej`]), past the last start's load and the vector scan.
pub(crate) open spec fn skip_rej(q: int, l: BtLay) -> int {
    srej(q + 1 + vec_len(l), l)
}

/// The skip's words.
pub(crate) open spec fn skip_len(l: BtLay) -> int {
    if l.skip.len() == 0 {
        0
    } else {
        skip_rej(0, l) + 6
    }
}

/// The vector scan's words in the skip: none without one.
pub(crate) open spec fn vec_len(l: BtLay) -> int {
    if l.vec {
        if l.vec2 {
            19
        } else {
            15
        }
    } else {
        0
    }
}

/// The skip's vector scan at `q` (the linear profile's idiom, `vsim`): the
/// range's constants from past the class map (v16 the first unit, v17 the
/// span, each in every lane), then while 16 units are left at the loop head
/// `q + 1`, a mask of those of the range, 16 on when none is, else on to
/// the first (`rbit; clz`), and the per-unit loop at `q + 15` either way.
pub(crate) open spec fn vscan_insns(q: int) -> Seq<Insn> {
    seq![
        Insn::LdpQCls { k: 0 },
        Insn::SubLen,
        Insn::CmpX10_16,
        bc(q + 3, Cond::Lo, q + 15),
        Insn::LdrQ,
        Insn::VSub { m: 16 },
        Insn::VCmhs { i: 4, n: 17 },
        Insn::Shrn,
        Insn::FmovX10,
        cbx(q + 9, 10, true, q + 12),
        Insn::AddX2By16,
        b_to(q + 11, q + 1),
        Insn::Rbit,
        Insn::Clz,
        Insn::AddX2Lsr,
    ]
}

/// [`vscan_insns`] for two ranges: both ranges' constants (v18 the second's
/// first unit, v19 its span, from past the first's), then the loop at
/// `q + 2` with the two ranges' masks or-ed (v4), and the per-unit loop at
/// `q + 19`.
pub(crate) open spec fn vscan2_insns(q: int) -> Seq<Insn> {
    seq![
        Insn::LdpQCls { k: 0 },
        Insn::LdpQCls { k: 1 },
        Insn::SubLen,
        Insn::CmpX10_16,
        bc(q + 4, Cond::Lo, q + 19),
        Insn::LdrQ,
        Insn::VSub { m: 16 },
        Insn::VCmhs { i: 4, n: 17 },
        Insn::VSub { m: 18 },
        Insn::VCmhs { i: 1, n: 19 },
        Insn::VOrr,
        Insn::Shrn,
        Insn::FmovX10,
        cbx(q + 13, 10, true, q + 16),
        Insn::AddX2By16,
        b_to(q + 15, q + 2),
        Insn::Rbit,
        Insn::Clz,
        Insn::AddX2Lsr,
    ]
}

/// The skip's vector scan at `q`: none, or for one range or two. Opaque,
/// so a template that holds the skip unfolds without the scan's words.
#[verifier::opaque]
pub(crate) open spec fn vs_insns(q: int, l: BtLay) -> Seq<Insn> {
    if !l.vec {
        seq![]
    } else if l.vec2 {
        vscan2_insns(q)
    } else {
        vscan_insns(q)
    }
}

/// [`vs_insns`]'s length.
pub(crate) broadcast proof fn lemma_vs_len(q: int, l: BtLay)
    ensures
        #[trigger] vs_insns(q, l).len() == vec_len(l),
{
    reveal(vs_insns);
}

/// Unit `u` is in the vector skip's range, or with two ranges in either.
pub(crate) open spec fn vin(l: BtLay, u: int) -> bool {
    (u - l.vlo) % 256 <= l.vspan || (l.vec2 && (u - l.vlo2) % 256 <= l.vspan2)
}

/// The vector skip, when there is one, scans exactly for the units whose
/// class the skip takes: a range of units or two, with no bail class.
pub(crate) open spec fn vec_ok(l: BtLay) -> bool {
    &&& l.vec2 ==> l.vec && 0 <= l.vlo2 < 256 && 0 <= l.vspan2 < 256
    &&& l.vec ==> {
        &&& l.skip.len() > 0
        &&& !l.bail
        &&& 0 <= l.vlo < 256 && 0 <= l.vspan < 256
        &&& forall|u: int| 0 <= u < 256 ==> #[trigger] vin(l, u) == l.skip[l.cls[u] as int]
    }
}

/// The 64 bytes past the class map hold the vector skip's constants: its
/// range's first unit, then its span, then the second range's, each 16
/// times.
pub(crate) open spec fn vk_of(l: BtLay) -> Seq<u8> {
    Seq::new(
        64,
        |j: int|
            if j < 16 {
                l.vlo as u8
            } else if j < 32 {
                l.vspan as u8
            } else if j < 48 {
                l.vlo2 as u8
            } else {
                l.vspan2 as u8
            },
    )
}

/// The next attempt's set-up at `q`: the start in `B_AT` and the match
/// start, the slots unset and the registers zero (`start_config`), and the
/// first template. In a layout with the mark's words (BT-mark part 3) the
/// mark is unset too, from `B_UNSET` as the slots are (`enc_mark(0)`).
pub(crate) open spec fn start_insns(q: int, l: BtLay) -> Seq<Insn> {
    seq![
        Insn::StrBlk { t: 2, k: B_AT },
        Insn::StrBlk { t: 2, k: vstart(l) as u32 },
        Insn::LdrBlk { t: 11, k: B_UNSET },
    ] + fill_insns(V0 as int, l.nslots) + fill_insns(vmark(l), mk(l)) + seq![Insn::LdrBlk { t: 11, k: B_ZERO }]
        + fill_insns(V0 + l.nslots, l.nregs) + seq![b_to(q + 4 + l.nslots + l.nregs + mk(l), head0_pc())]
}

/// An instruction that only writes variables: a slot, a register, a
/// capture or the match start.
pub(crate) open spec fn write_inst(inst: Inst) -> bool {
    inst is Save || inst is Capture || inst is RegSavePos || inst is RegSet || inst is SetStart
}

/// The first instruction of `p` from `k` on that is not a write.
pub(crate) open spec fn lead_end(p: Program<u8>, k: int) -> int
    decreases p.insts@.len() - k,
{
    if 0 <= k < p.insts@.len() && write_inst(p.insts@[k]) {
        lead_end(p, k + 1)
    } else {
        k
    }
}

/// The program's first unit test, past the writes every attempt starts
/// with: a local item layer 1 tests a unit at a time, or a `RepeatOne` of
/// one at least once (BT-F's skip).
pub(crate) open spec fn first_test(p: Program<u8>) -> bool {
    let k = lead_end(p, 0);
    &&& 0 <= k < p.insts@.len()
    &&& match p.insts@[k] {
        Inst::RepeatOne { min, .. } => min >= 1 && k + 1 < p.insts@.len() && item_ok(p, p.insts@[k + 1], false),
        _ => item_ok(p, p.insts@[k], true),
    }
}

/// That test's item: the repeat's, or the instruction itself.
pub(crate) open spec fn first_item(p: Program<u8>) -> Inst {
    let k = lead_end(p, 0);
    if p.insts@[k] is RepeatOne {
        p.insts@[k + 1]
    } else {
        p.insts@[k]
    }
}

/// A class that holds no character at or above 0x80: not negated, with no
/// property, every range below 0x80 and no bit set from 0x80 on.
pub(crate) open spec fn ascii_class(c: crate::vm::prog::Class) -> bool {
    &&& !c.negated
    &&& c.props@.len() == 0
    &&& forall|i: int| 0 <= i < c.ranges@.len() ==> (#[trigger] c.ranges@[i]).1 < 0x80
    &&& forall|b: int| 16 <= b < 32 ==> #[trigger] c.bits[b] == 0
}

/// The program is ASCII-led: its first unit test ([`first_test`]) passes
/// no character whose first unit is at or above 0x80 (an ASCII character
/// or pair, a class of ASCII characters, or a literal whose first unit is
/// ASCII). In UTF mode an attempt from a start whose unit is at or above
/// 0x80 then fails at that test (`btskip::lemma_led_rejects`), so the
/// skip need not take the bail class ([`skip_ok`]).
pub(crate) open spec fn ascii_led(p: Program<u8>) -> bool {
    &&& first_test(p)
    &&& match first_item(p) {
        Inst::Char(c) => c < 0x80,
        Inst::CharCaseless(a, b) => a < 0x80 && b < 0x80,
        Inst::Class(i) => (i as int) < p.classes@.len() && ascii_class(p.classes@[i as int]),
        Inst::Literal(i) => (i as int) < p.literals@.len() && 1 <= p.literals@[i as int]@.len() && p.literals@[i as int]@[0]
            < 0x80,
        _ => false,
    }
}

/// The next start's skip of `l` holds of `p`: none, or a flag per class,
/// set for every class holding a unit the program's first unit test
/// passes (a literal's first unit), so an attempt from a start whose unit
/// is of a class not set fails. With the bail class, the skip takes it
/// unless the program is ASCII-led ([`ascii_led`]).
pub(crate) open spec fn skip_ok(p: Program<u8>, l: BtLay) -> bool {
    l.skip.len() == 0 || (l.skip.len() == l.ncl && first_test(p) && (l.bail ==> l.skip[l.ncl - 1] || ascii_led(p)) && forall|u: int|
        0 <= u < 256 && #[trigger] unit_ok(p, first_item(p), 0, u) && !in_b(l, u) ==> l.skip[l.cls[u] as int])
}

/// The backtrack routine at `l.back` (`btenc::encode`): pop the top frame
/// (none: the next start), restore the position (bounded again), the heap
/// figure, the aux word and the variables, and dispatch on the site; an
/// unknown site bails.
#[verifier::opaque]
pub(crate) open spec fn back_insns(l: BtLay) -> Seq<Insn> {
    let q = l.back;
    let dq = q + 10 + 2 * nv(l);
    seq![
        Insn::SubImm { d: 16, n: 6, imm: fsb_l(l) as u32 },
        Insn::CmpReg { n: 16, m: 4 },
        bc(q + 2, Cond::Lo, back_nx(l)),
        Insn::Mov { d: 6, s: 16 },
        Insn::FrLdr { t: 2, k: 1 },
        Insn::CmpX2X1,
        bc(q + 6, Cond::Hi, bail_pc()),
        Insn::FrLdr { t: 13, k: 3 },
        Insn::FrLdr { t: 14, k: 2 },
    ] + restore_insns(0, nv(l)) + seq![Insn::FrLdr { t: 9, k: 0 }] + disp_insns(dq, l) + seq![
        b_to(dq + disp_len(l), bail_pc()),
    ] + stub_insns(stub_pc(l), l) + next_insns(next_pc(l), l)
}

/// The entry, the exits and the prologue (`btenc::encode`): `bti c; b`
/// to [`entry_pc`], no match (`movz w0, #0; ret`), bail (`movz w0, #2;
/// ret`), the bail class's bail (`movz w0, #3; ret`), and the match calls
/// ([`pro_calls`]) and heap bytes from the block before the first template.
pub(crate) open spec fn prologue_insns(l: BtLay) -> Seq<Insn> {
    seq![
        Insn::Bti,
        b_to(1, entry_pc(l)),
        Insn::Movz { t: 0, imm: 0 },
        Insn::Ret,
        Insn::Movz { t: 0, imm: 2 },
        Insn::Ret,
        Insn::Movz { t: 0, imm: 3 },
        Insn::Ret,
        pro_calls(l),
        Insn::LdrBlk { t: 13, k: 1 },
    ]
}

/// The prologue's load of the match calls, or with a skip (whose entry's
/// stub loads them, `stub_insns`) the heap bytes' again: no code reaches
/// it then, and a second load of the calls, still to be counted only at
/// the entry, would not certify.
pub(crate) open spec fn pro_calls(l: BtLay) -> Insn {
    if l.skip.len() == 0 && !l.scs && !l.rec {
        Insn::LdrBlk { t: 8, k: 0 }
    } else {
        Insn::LdrBlk { t: 13, k: 1 }
    }
}

// ---- What the templates rely on of the program ----

/// The unit of the newline convention `nl` when it is one unit (LF, CR
/// or NUL); 256 otherwise.
pub(crate) open spec fn nl_unit(nl: Newline) -> int {
    match nl {
        Newline::Lf => 10,
        Newline::Cr => 13,
        Newline::Nul => 0,
        _ => 256,
    }
}

/// Every property item of the class `c` has an operand the Unicode tables
/// take (`vm::unicode::operand_ok`), so that its membership is decided
/// (`vm::unicode::prop_holds` answers).
pub(crate) open spec fn props_ok(c: crate::vm::prog::Class) -> bool {
    forall|j: int| 0 <= j < c.props@.len() ==> crate::vm::unicode::operand_ok(#[trigger] c.props@[j].prop)
}

/// A local item layer 1 tests one unit at a time: a class (its properties
/// with operands the tables take, [`props_ok`]), `.` under a single-unit
/// newline, and the single-unit items; with `lit`, a literal of 1 to 64
/// units too.
pub(crate) open spec fn item_ok(p: Program<u8>, inst: Inst, lit: bool) -> bool {
    match inst {
        Inst::Char(_) | Inst::CharCaseless(_, _) | Inst::NotChar(_) | Inst::NotCharCaseless(_, _) | Inst::Any
        | Inst::AnyUnit => true,
        Inst::AnyNotNewline => nl_unit(p.newline) < 256,
        Inst::Class(i) => (i as int) < p.classes@.len() && props_ok(p.classes@[i as int]),
        Inst::Literal(i) => lit && (i as int) < p.literals@.len() && 1 <= p.literals@[i as int]@.len() <= 64,
        // BT-prop (#1792): a property whose operand converts.
        Inst::Prop { .. } => super::btprop::prop_item(inst),
        _ => false,
    }
}

/// The instructions whose unit tests [`sets_ok`] states: a local item
/// layer 1 tests one unit at a time, an anchor (the newline unit it may
/// test) and a word boundary (the word units by the program's tables);
/// a `PropWide` (BT-propw) too, its units below 0x80.
pub(crate) open spec fn tests_ok(p: Program<u8>, inst: Inst) -> bool {
    item_ok(p, inst, true) || inst is Assert || inst is WordBoundary || super::btpropw::pw_tested(inst)
}

/// Whether unit `u` passes the `j`th unit test of the local item `inst`
/// (a literal's `j`th unit; the item itself otherwise), of an anchor (it
/// is the newline unit) or of a word boundary (a word unit by the
/// program's tables).
pub(crate) open spec fn unit_ok(p: Program<u8>, inst: Inst, j: int, u: int) -> bool {
    match inst {
        Inst::Char(c) => u == c as int,
        Inst::CharCaseless(a, b) => u == a as int || u == b as int,
        Inst::NotChar(c) => u != c as int,
        Inst::NotCharCaseless(a, b) => u != a as int && u != b as int,
        Inst::Any | Inst::AnyUnit => true,
        Inst::AnyNotNewline => u != nl_unit(p.newline),
        Inst::Class(i) => class_member(p.classes@[i as int], u as u32),
        Inst::Literal(i) => u == p.literals@[i as int]@[j] as int,
        Inst::WordBoundary { .. } => word_spec(p.tables, u as u32),
        Inst::Assert(_) => u == nl_unit(p.newline),
        // BT-prop (#1792): the unit as a character (`spec_prop::prop_char`).
        Inst::Prop { prop, negated } => crate::vm::spec_prop::prop_char(prop, negated, u as u32),
        // BT-propw (#2094): a unit below 0x80 as a character; the template
        // reads the rest by immediates (`btpropw::pw_insns`).
        Inst::PropWide { prop, negated } => u < 0x80 && crate::vm::spec_prop::prop_char(prop, negated, u as u32),
        _ => false,
    }
}

/// The unit tests of a local item.
pub(crate) open spec fn item_units(p: Program<u8>, inst: Inst) -> int {
    match inst {
        Inst::Literal(i) => p.literals@[i as int]@.len() as int,
        _ => 1,
    }
}

/// The class sets `sets` are the item's unit tests over the class map:
/// one per unit test, of the map's classes, and a unit passes a test
/// exactly when its class is in the test's set (the map refines the
/// item).
pub(crate) open spec fn sets_ok(p: Program<u8>, l: BtLay, inst: Inst, sets: Seq<Seq<bool>>) -> bool {
    &&& sets.len() == item_units(p, inst)
    &&& forall|j: int| 0 <= j < sets.len() ==> (#[trigger] sets[j]).len() == l.ncl
    &&& forall|j: int, u: int|
        0 <= j < sets.len() && 0 <= u < 256 && !in_b(l, u) ==> #[trigger] unit_ok(p, inst, j, u) == sets[j][l.cls[u] as int]
    &&& l.bail ==> forall|j: int| 0 <= j < sets.len() ==> !(#[trigger] sets[j])[l.ncl - 1]
}

/// Unit `u` is of the bail class (none without one).
pub(crate) open spec fn in_b(l: BtLay, u: int) -> bool {
    l.bail && l.cls[u] as int == l.ncl - 1
}

/// The data word a `RepeatOne` keeps beside its minimum: a greedy or
/// possessive repeat's maximum, a lazy one's counts past the minimum
/// (`u64::MAX` for no bound either way).
pub(crate) open spec fn rep_data(min: u32, max: u32, mode: RepeatMode) -> int {
    if max == u32::MAX {
        u64::MAX as int
    } else if mode == RepeatMode::Lazy {
        if max > min {
            (max - min) as int
        } else {
            0
        }
    } else {
        max as int
    }
}

/// `l.data` holds `w` at block word `b`.
pub(crate) open spec fn data_at(l: BtLay, b: int, w: int) -> bool {
    d0(l) <= b < d0(l) + l.data.len() && l.data[b - d0(l)] == w
}

/// The layout's fold table is the program's tables' lower-case map
/// (`spec::lower_unit_spec`), and the program compares caseless
/// backreferences through it: not in UCP mode (BT-ref-i). With the bail
/// class (a UTF program's code, BT-ref-iU) the template bails at a pair
/// the table cannot decide ([`refi_bails`]) before it reads the table
/// ([`refi_loop_insns`]), and the table keeps the units below 0x80 and
/// those at or above it apart ([`fold_apart`], #1440).
pub(crate) open spec fn fold_ok(p: Program<u8>, l: BtLay) -> bool {
    &&& !p.ucp
    &&& l.fold.len() == 256
    &&& forall|u: int| 0 <= u < 256 ==> #[trigger] l.fold[u] == p.tables@[crate::tables::LCC_OFFSET + u]
    &&& l.bail ==> fold_apart(l.fold)
}

/// The layout's fold table is the program's tables' lower-case map: what
/// `btvalidate::layout_base` builds (`btvalidate::fold_of`) and every
/// later step keeps, so [`fold_ok`] asks only `!p.ucp` of a layout the
/// emitter made. Under UCP it is `btfoldu::foldu_of`'s table
/// (`btfoldu::foldu_tab`), which decides caseless equality by proof
/// (`btfoldu::lemma_foldu_part`, BT-ref-iu).
pub(crate) open spec fn fold_is(p: Program<u8>, l: BtLay) -> bool {
    &&& l.fold.len() == 256
    &&& !p.ucp ==> forall|u: int| 0 <= u < 256 ==> #[trigger] l.fold[u] == p.tables@[crate::tables::LCC_OFFSET + u]
    &&& p.ucp ==> super::btfoldu::foldu_tab(l.fold)
}

/// Instruction `k` of `p` is one layer 1 encodes, with its operands in
/// the tables, its site where it pushes, its data words, and the class
/// sets of a local item, of an anchor (one that reads the newline only
/// under a single-unit one) and of a word boundary.
#[verifier::opaque]
pub(crate) open spec fn inst_ok(p: Program<u8>, l: BtLay, k: int) -> bool {
    let n = p.insts@.len() as int;
    let site_ok = 0 <= l.site[k] < nsites(l);
    match p.insts@[k] {
        Inst::Split { first, second } => (first as int) < n && (second as int) < n && site_ok,
        Inst::Jump(t) => (t as int) < n && l.site[k] == -1,
        // A callout point (BT-callout-nop, #1831): something follows it,
        // in a layout with verbs (its answers over `vm_run_cv`); with the
        // bail class too, in UTF mode (BT-callout-u, #2282): it reads no
        // unit.
        Inst::Callout(_) => k + 1 < n && l.verbs && l.site[k] == -1,
        Inst::Fail | Inst::SetStart => l.site[k] == -1,
        // BT-scs: the restore site's instruction (`btscs::rsite_at`).
        Inst::Match => l.site[k] == -1 || super::btscs::rsite_at(p, l, k),
        Inst::Save(j) => (j as int) < l.nslots && l.site[k] == -1,
        Inst::Capture { group, reg } => (reg as int) < l.nregs && group <= p.captures && l.site[k] == -1,
        Inst::RegSavePos { reg } => (reg as int) < l.nregs && l.site[k] == -1,
        Inst::RegSet { reg, value } => (reg as int) < l.nregs && data_at(l, l.dw[k], value as int) && l.site[k] == -1,
        // A caseless one (BT-ref-i) outside UCP mode, its units compared
        // through the layout's fold table, the tables' own map, below 0x80
        // only with the bail class (BT-ref-iU); under UCP outside UTF mode
        // through Unicode caseless equality's table (BT-ref-iu, `btfoldu`).
        Inst::Backref { group, caseless } => group <= p.captures && l.site[k] == -1 && (caseless ==> fold_ok(p, l) || super::btfoldu::foldu_lay(p, l)),
        // A duplicate-name reference (BT-reflist); a caseless one through
        // the fold table outside UCP mode, as a caseless `Backref`
        // (BT-reflist-i).
        Inst::BackrefList { list, caseless } => reflist_ok(p, list) && l.site[k] == -1 && (caseless ==> fold_ok(p, l)),
        Inst::Assert(a) => (reads_nl(a) ==> nl_unit(p.newline) < 256) && sets_ok(p, l, p.insts@[k], l.ins[k]) && l.site[k]
            == -1,
        Inst::WordBoundary { .. } => sets_ok(p, l, p.insts@[k], l.ins[k]) && l.site[k] == -1,
        // A one-step lookaround (BT2a): its body's sets are the body's own
        // (`l.ins[k + 1]`, which the body's `inst_ok` checks), something
        // follows its `LookEnd`, and a lookbehind's length is a 12-bit
        // immediate, at least 1 with the bail class (whose guard reads the
        // unit before the position, `look_at_insns`), and within
        // `btlookn::LOOKN_MAX` with the wide guard (every unit it steps
        // back over, BT-look1-un, whose words it bounds). With the bail class
        // a lookbehind's body is not `.`, which in UTF mode reads past its
        // unit; a lookahead's may be (BT-look1-dot, #2377), as only whether
        // it matches is read (`btutf::look_body_reads`).
        Inst::LookStart { look, .. } => if look1_at(p, k) {
            k + 3 < n && l.site[k] == -1 && (look.kind matches LookKind::Behind { max, .. } ==> max < 0x1000 && (l.bail ==> 1 <= max) && (l.bail && super::btlookn::look1_wide(p, k) ==> max <= super::btlookn::LOOKN_MAX)) && (l.bail && !(look.kind is Ahead) ==> !(p.insts@[k + 1] is Any) && !(p.insts@[k + 1] is AnyNotNewline))
        } else if super::btnapl::napl_at(p, l, k) || super::btscs::own_s(p, l, k) {
            // A scan_substring's start too (BT-scs, `btnapl::start_ok`).
            super::btnapl::start_ok(p, l, k)
        } else {
            group_ok(p, l, k)
        },
        Inst::LookEnd => if k >= 2 && look1_at(p, k - 2) {
            l.site[k] == -1
        } else if super::btnapl::own_n(p, l, k) {
            super::btnapl::end_ok(p, l, k)
        } else {
            group_ok(p, l, k)
        },
        // A group's start or end (BT-group); an end in a layout with a
        // non-atomic lookaround (BT-napl).
        Inst::AtomicStart | Inst::AtomicEnd => if super::btnapl::own_n(p, l, k) {
            super::btnapl::end_ok(p, l, k)
        } else {
            group_ok(p, l, k)
        },
        // A verb (BT-verbs).
        Inst::Verb { .. } => if crate::vm::spec::accept_at(p, k) {
            accept_ok(p, l, k)
        } else if crate::vm::spec::skip_named(p, k) is Some {
            // A `(*SKIP:NAME)` (BT-skipname, `btskipn`).
            super::btskipn::skipn_ok(p, l, k)
        } else {
            verb_ok(p, l, k)
        },
        // A condition on the capture state (BT-cond), or on the innermost
        // recursion (BT-cond-R), whose "no" branch is past it.
        Inst::Cond { cond, no } => (cond_ok(p, cond) || (condr_ok(p, l, cond) && k < no as int)) && (no as int)
            < n && l.site[k] == -1,
        // A counted group's test, an empty-iteration check and a count's
        // increment (BT-count).
        Inst::Repeat { reg, min, max, exit, .. } => {
            &&& (reg as int) < l.nregs
            &&& k + 1 < n
            &&& (exit as int) < n
            &&& data_at(l, l.dw[k], min as int)
            &&& data_at(l, l.dw[k] + 1, count_max(max))
            &&& site_ok
        },
        Inst::NullCheck { reg, exit } => (reg as int) < l.nregs && (exit as int) < n && l.site[k] == -1,
        Inst::RegIncr { reg } => (reg as int) < l.nregs && data_at(l, l.dw[k], incr_cap()) && l.site[k] == -1,
        // A call and a called group's end (BT-recurse).
        Inst::Recurse { .. } | Inst::GroupEnd { .. } => site_ok && super::btrecurse::rec_ok(p, l, k),
        // A script run's check (BT-sr), in a layout with verbs (outside
        // UTF mode, its answers over `vm_run_cv`); with the bail class
        // in UTF mode (BT-sr-u, `btsru`).
        Inst::ScriptRun { reg } => (reg as int) < l.nregs && k + 1 < n && l.verbs && l.site[k] == -1,
        // A `\R` repeat (BT-R-rep).
        Inst::RepeatOne { .. } if p.insts@[k + 1] is AnyNewline => k + 2 < n && super::btnlrep::nlrep_ok(p, l, k),
        // A repeat of the view's UTF `\R` under either `\R` convention
        // (BT-R-rep-utf, `btnlu2`).
        Inst::RepeatOne { .. } if p.insts@[k + 1] is NlWide => k + 2 < n && super::btnlu2::nlrepw_ok(p, l, k),
        // A `\X` repeat outside UTF mode (BT-X-rep).
        Inst::RepeatOne { .. } if p.insts@[k + 1] is ExtGrapheme => k + 2 < n && super::btxgrep::xgrep_ok(p, l, k),
        // A repeated literal (BT-rep-lit).
        Inst::RepeatOne { .. } if super::btreplit::rlit_at(p, k) => k + 2 < n && super::btreplit::rlit_ok(p, l, k),
        // A possessive UTF property repeat (BT-propw).
        Inst::RepeatOne { .. } if super::btpropwr::pwrep_at(p, k) => k + 2 < n && super::btpropwr::pwrep_ok(p, l, k),
        Inst::RepeatOne { min, max, mode } => {
            &&& k + 2 < n
            &&& item_ok(p, p.insts@[k + 1], false)
            &&& data_at(l, l.dw[k], min as int)
            &&& data_at(l, l.dw[k] + 1, rep_data(min, max, mode))
            &&& if mode == RepeatMode::Possessive {
                l.site[k] == -1
            } else {
                site_ok
            }
        },
        // A lone `\R` (BT-R).
        Inst::AnyNewline => super::btnl::nl_ok(l, k),
        // The native view's `LiteralAlt` (BT-wide).
        Inst::LiteralAlt { .. } => super::btwide::lalt_ok(p, l, k),
        Inst::BackrefWide { .. } => super::btrefw::refw_ok(p, l, k),
        // The native view's `AnyWide` (BT-wany): `btwany::wany_ok`.
        Inst::AnyWide { nl } => super::btwany::wany_nl_ok(nl, p.newline) && l.site[k] == -1,
        // The native view's `NlWide` (BT-R-utf): `btnlu::nlw_ok`.
        Inst::NlWide => l.site[k] == -1,
        Inst::PropWide { .. } => super::btpropw::pw_ok(p, l, k),
        // A lone `\X` (BT-X).
        Inst::ExtGrapheme => super::btxg::xg_ok(l, k),
        Inst::AnyNotNewline if super::btcrlf::crlf_at(p) => super::btcrlf::crlf_ok(p, l, k),
        inst => item_ok(p, inst, true) && sets_ok(p, l, inst, l.ins[k]) && l.site[k] == -1,
    }
}

/// The code `is` is the encoder's for `p` with layout `l` (what
/// `btvalidate::validate_bt` proves): the program is one layer 1 encodes,
/// the prologue is at word 0, each instruction's template is at its head,
/// one after the other, and the last does not fall through; the backtrack
/// routine is at `l.back`; each site's resume template at `l.res`.
pub(crate) open spec fn bt_code(is: Seq<Insn>, p: Program<u8>, l: BtLay) -> bool {
    !p.utf && bt_code_u(is, p, l)
}

/// `p` outside UTF mode (BT-U): the program the code of a UTF program is
/// checked against, as no part of [`bt_code_u`] reads the mode.
pub(crate) open spec fn nonutf<U>(p: Program<U>) -> Program<U> {
    Program { utf: false, ..p }
}

/// [`bt_code_u`]'s bounds are layer 1's (BT-vars): a change of
/// `btenc::MAX_VARS` or `MAX_CAPS` fails here until they follow it.
proof fn lemma_max_vars()
    ensures
        super::btenc::MAX_VARS == 495,
        super::btenc::MAX_CAPS == 246,
{
}

/// [`bt_code`] but for the mode: what `btvalidate::validate_bt` proves of
/// a program in either mode.
pub(crate) open spec fn bt_code_u(is: Seq<Insn>, p: Program<u8>, l: BtLay) -> bool {
    let n = p.insts@.len() as int;
    &&& 1 <= n < 0x1000
    // `btenc::MAX_CAPS` and `MAX_VARS` as literals (`lemma_max_vars`):
    // the named constants here took `btrep::lemma_go_pre` and
    // `lemma_resume_lazy_on` past verus/RLIMIT's max-share.
    &&& p.captures <= 246 && p.regs <= 495
    // BT-mark part 3: a layout with the mark's words is [`mark_lay`]'s.
    &&& l.mark ==> mark_lay(p, l)
    // BT-link: a layout with the call link's word is a program's with
    // recursion, and one without it a program's with none.
    &&& l.rec == !crate::vm::spec::no_recurse(p)
    &&& l.nslots == 2 * (p.captures + 1) && l.nregs == p.regs as int && nv(l) <= 495
    &&& l.cls.len() == 256 && 1 <= l.ncl <= 256
    &&& forall|u: int| 0 <= u < 256 ==> (#[trigger] l.cls[u] as int) < l.ncl
    &&& l.bail ==> 2 <= l.ncl && forall|u: int| 0 <= u < 256 ==> (#[trigger] in_b(l, u) <==> u >= 0x80)
    &&& 0 <= l.fb < 0x1000 && 0 <= l.ub < 0x1000
    &&& d0(l) + l.data.len() <= 0x1000
    &&& forall|j: int| 0 <= j < l.data.len() ==> 0 <= #[trigger] l.data[j] < 0x1_0000_0000_0000_0000
    &&& is.len() <= MAX_WORDS
    &&& l.heads.len() == n && l.site.len() == n && l.dw.len() == n && l.ins.len() == n
    &&& l.res.len() == l.sitek.len() && l.sitek.len() <= 1023
    &&& at_code(is, 0, prologue_insns(l))
    &&& l.heads[0] == head0_pc()
    &&& forall|k: int| 0 <= k < n ==> #[trigger] inst_ok(p, l, k)
    &&& forall|k: int| 0 <= k < n ==> 0 <= #[trigger] l.heads[k] < is.len() && at_code(is, l.heads[k], tmpl(p, l, k))
    &&& forall|k: int| 0 <= k < n - 1 ==> #[trigger] l.heads[k + 1] == l.heads[k] + tmpl(p, l, k).len()
    &&& !falls(p, n - 1)
    &&& 0 <= l.back < is.len() && at_code(is, l.back, back_insns(l))
    &&& forall|s: int|
        0 <= s < nsites(l) ==> 0 <= #[trigger] l.sitek[s] < n && l.site[l.sitek[s]] == s && 0 <= l.res[s] < is.len()
            && at_code(is, l.res[s], resume_insns(p, l, l.sitek[s]))
    &&& forall|k: int| 0 <= k < n ==> #[trigger] l.site[k] == -1 || (0 <= l.site[k] < nsites(l) && l.sitek[l.site[k]] == k)
    &&& charges_ok(p, l)
    &&& skip_ok(p, l)
    &&& vec_ok(l)
    &&& marks_ok(p, l)
    // A layout with verbs in UTF mode has the bail class, and a layout
    // with verbs and the bail class has no verb but those of
    // `btutf::verbs_ua` (BT-verbs-u, BT-accept-u), or of `btutf::verbs_rv`
    // beside recursion (BT-verbs-ur) (`bail_nv`): beside them only
    // conditions, counted groups (BT-u-cv) and recursion's instructions
    // (BT-u-rec), whose steps read no unit (a group's instructions have
    // no bail class, `group_ok`); the verb templates read none either.
    &&& l.verbs ==> ctx_ok(p, l.ctx) && l.skip.len() == 0 && (p.utf ==> l.bail) && (l.bail ==> bail_nv(p))
    &&& !l.verbs ==> no_verb(p)
    // A layout with verbs is also every program with a condition
    // (BT-cond), a counted group's test or an empty-iteration check
    // (BT-count): its answers are stated over `vm_run_cv`, through the
    // context map. Opaque ([`lay_nc`]), so that the templates' proofs,
    // which unfold this, do not carry its quantifiers.
    &&& !l.verbs ==> lay_nc(p)
    // BT-napl: a layout with the flag is a program's whose lookarounds
    // `spec::vm_run_cs` steps as `spec_napl::napl_step`; in UTF mode
    // (BT-napl-u part c) one whose lookbehinds read alike in both modes
    // (`spec_napl::napl_u`).
    // A layout that narrows the view (BT-scs) has the flag for its closed
    // spans, and is a `spec_scs::scs_prog` program's instead.
    &&& l.napl ==> (l.scs || crate::vm::spec_napl::napl_prog(p)) && (l.scs ==> crate::vm::spec_scs::scs_u(p)) && crate::vm::spec_napl::napl_u(p)
    // BT-scs: a layout that narrows the view is its admission's
    // (`btscs::scs_adm`).
    &&& l.scs ==> super::btscs::scs_adm(p, l)
}

/// `spec::no_accept` and [`no_verb`], or `btutf::verbs_ua`, opaque for
/// [`bt_code_u`] (BT-u-cv): a layout with verbs and the bail class has
/// verbs, if any, that are unnamed cutting ones and `(*THEN)`'s markers
/// (BT-verbs-u, #1968, #1989), or (BT-accept-u, #2092) unnamed
/// `(*ACCEPT)`s, and then no recursion's instruction, or (BT-accept-u
/// S2, #2120) only unnamed `(*ACCEPT)`s, beside recursion too
/// (`btutf::acc_only`), or (BT-verbs-ur, #2171) unnamed cutting ones and
/// unnamed `(*ACCEPT)`s beside recursion too (`btutf::verbs_rv`). Opaque as
/// [`lay_nc`] is, so that the templates' proofs, which unfold the code,
/// do not carry its quantifiers.
#[verifier::opaque]
pub(crate) open spec fn bail_nv<U>(p: Program<U>) -> bool {
    (crate::vm::spec::no_accept(p) && no_verb(p)) || super::btutf::verbs_ua(p) || super::btutf::acc_only(p)
        || super::btutf::verbs_rv(p) || super::btutf_mark::mark_u(p)
}

/// [`no_cond`] and [`no_count`], opaque for [`bt_code_u`] (BT-cond,
/// BT-count): their quantifiers, open in every proof that unfolds the
/// code, took `btgroup::lemma_behind_on` past its rlimit on aarch64.
/// [`lemma_code_no_verb`] reveals it. A program with a recursion's
/// instruction (BT-recurse) is laid out with verbs too, and so is one
/// with a `\R` (BT-R), which `vm_run_c` does not step (`spec::no_nl`).
#[verifier::opaque]
pub(crate) open spec fn lay_nc<U>(p: Program<U>) -> bool {
    no_cond(p) && no_count(p) && crate::vm::spec::no_recurse(p) && crate::vm::spec::no_look_c(p)
        && crate::vm::spec::no_accept(p) && crate::vm::spec_nl::nl_free(p) && crate::vm::spec_napl::no_na(p)
}


/// A program with a skip has no verb (BT-verbs): a verb's outcome would
/// end the search, which the skip's proof does not follow. Nor a
/// condition (BT-cond), whose layout is one with verbs.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_skip_no_verb(is: Seq<Insn>, p: Program<u8>, l: BtLay)
    requires
        bt_code(is, p, l),
        l.skip.len() > 0,
    ensures
        no_verb(p),
        plain(p),
        crate::vm::spec::no_sr(p),
        crate::vm::spec::no_nl(p),
        crate::vm::nlrep::nlw_free(p),
        crate::vm::spec::no_co(p),
{
    lemma_code_no_verb(is, p, l);
}

/// A layout with no verbs is of a program with no verb (BT-verbs) and no
/// condition (BT-cond).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_code_no_verb(is: Seq<Insn>, p: Program<u8>, l: BtLay)
    requires
        bt_code(is, p, l),
        !l.verbs || l.skip.len() > 0,
    ensures
        !l.verbs,
        no_verb(p),
        plain(p),
        crate::vm::spec::no_sr(p),
        crate::vm::spec::no_nl(p),
        crate::vm::nlrep::nlw_free(p),
        crate::vm::spec::no_co(p),
{
    reveal(lay_nc);
    crate::vm::spec_nl::lemma_nl_free(p);
    // A callout point only in a layout with verbs (BT-callout-nop:
    // `inst_ok`'s arm).
    assert forall|k: int| 0 <= k < p.insts@.len() implies !#[trigger] crate::vm::spec::co_at(p, k) by {
        reveal(inst_ok);
        assert(inst_ok(p, l, k));
    }
    // Layer 1 encodes a script run's check only in a layout with verbs
    // (BT-sr: `inst_ok`'s arm), and no `\X` (`inst_ok`'s last case,
    // `item_ok`, refuses it).
    assert forall|k: int| 0 <= k < p.insts@.len() implies !#[trigger] crate::vm::spec::sr_at(p, k) by {
        reveal(inst_ok);
        assert(inst_ok(p, l, k));
    }
    assert forall|k: int| 0 <= k < p.insts@.len() implies !#[trigger] crate::vm::spec::xg_at(p, k) by {
        reveal(inst_ok);
        assert(inst_ok(p, l, k));
    }
    lemma_code_nlw_free(is, p, l);
}

/// VS-nlw-rep: code layer 1 encodes, in a layout with no verbs, is of a
/// program with no repeated `NlWide` (the repeat's `inst_ok`,
/// `btnlu2::nlrepw_ok`, asks a layout with verbs, BT-R-rep-utf).
pub(crate) proof fn lemma_code_nlw_free(is: Seq<Insn>, p: Program<u8>, l: BtLay)
    requires
        bt_code(is, p, l),
        !l.verbs,
    ensures
        crate::vm::nlrep::nlw_free(p),
{
    assert forall|k: int| 0 < k < p.insts@.len() implies !(#[trigger] p.insts@[k] is NlWide && p.insts@[k - 1] is RepeatOne) by {
        reveal(inst_ok);
        assert(inst_ok(p, l, k - 1));
    }
}

/// A layout with no verbs is of a program with no condition and no
/// counted group's test or empty-iteration check, from [`bt_code_u`] in
/// either mode ([`lay_nc`], BT-cond, BT-count).
pub(crate) proof fn lemma_code_u_nc(is: Seq<Insn>, p: Program<u8>, l: BtLay)
    requires
        bt_code_u(is, p, l),
        !l.verbs,
    ensures
        no_cond(p),
        no_count(p),
{
    reveal(lay_nc);
}

/// A layout with the mark's words (BT-mark part 3, [`bt_code_u`]): no
/// bail class, no non-atomic lookaround's frames, the view kept, and a
/// program outside UTF mode with no variable-length lookbehind and no
/// `(*ACCEPT)`. Open, so that a template's proof with one of those in
/// hand reads the layout as one with no mark's words. Recursion is taken
/// beside the mark's words since BT-mark-rec (#2328): the mark word sits
/// below the link word (`blink`), outside what a call saves and a return
/// restores (`btrecurse::ret_vars`), and a verb beside recursion is one
/// `btrecurse::rec_alone` admits, a `(*MARK:NAME)` among them. What the
/// search with marks asks besides (`spec_csm::ctx_marks`, `csm_ok`, and
/// `spec_csm::sk_csm` in place of `no_skip_name` since BT-skipname, for
/// `spec_csm::lemma_run_csm_start`) is BT-mark's route's (PR3), with the
/// checks that build it.
pub(crate) open spec fn mark_lay(p: Program<u8>, l: BtLay) -> bool {
    // BT-verbs-mu: with the bail class, a UTF program of
    // `btutf_mark::mark_u` (no lookaround, the instructions the read set
    // of the run with marks takes, whose `(*SKIP:NAME)`s name one mark)
    // laid out with verbs (recursion beside it since BT-verbs-mur,
    // #2463); without it, one outside UTF mode (recursion beside it
    // since BT-mark-rec). Opaque
    // (`btutf_mark::mark_lay_u`), for the proofs that unfold the code.
    &&& l.bail ==> super::btutf_mark::mark_lay_u(p) && l.verbs
    &&& !l.bail ==> nonutf(p) == p
    &&& !l.napl
    &&& !l.scs
    &&& crate::vm::spec_vlb::no_vlb(p)
    &&& crate::vm::spec::no_accept(p)
}

/// The code's program has no mark-setting verb but in a layout with the
/// mark's words (BT-mark part 3): `inst_ok`'s verb arm takes an unnamed
/// `(*ACCEPT)` (`spec::accept_at`) or a verb [`verb_ok`] admits, a
/// mark-setting one only with the mark's words. And a layout with the
/// mark's words has no template of BT-napl's or BT-vlb's
/// (`btnapl::own_n`, `btvlb::own_v`): no non-atomic lookaround's frames
/// and no variable-length lookbehind ([`mark_lay`]).
pub(crate) proof fn lemma_code_no_mark(is: Seq<Insn>, p: Program<u8>, l: BtLay)
    requires
        bt_code(is, p, l),
    ensures
        !l.mark ==> crate::vm::spec::no_mark(p),
        l.mark ==> forall|k: int| 0 <= k < p.insts@.len() ==> !#[trigger] super::btnapl::own_n(p, l, k),
        l.mark ==> forall|k: int| 0 <= k < p.insts@.len() ==> !#[trigger] super::btvlb::own_v(p, l, k),
{
    if !l.mark {
        assert forall|k: int| 0 <= k < p.insts@.len() implies #[trigger] crate::vm::spec::mark_name(p, k) is None by {
            reveal(inst_ok);
            assert(inst_ok(p, l, k));
        }
    } else {
        assert(nonutf(p) == p);
        assert forall|k: int| 0 <= k < p.insts@.len() implies !#[trigger] super::btvlb::own_v(p, l, k) by {
            if p.insts@[k] is LookStart {
                assert(!crate::vm::spec_vlb::look_v_at(p, k));
            } else if p.insts@[k] is LookEnd && 0 <= l.dw[k] < k {
                assert(!crate::vm::spec_vlb::look_v_at(p, l.dw[k]));
            }
        }
        assert forall|k: int| 0 <= k < p.insts@.len() implies !#[trigger] super::btnapl::own_n(p, l, k) by {
            assert(!super::btvlb::own_v(p, l, k));
        }
    }
}

/// No part of [`bt_code_u`] reads the mode: it holds of a program in UTF
/// mode exactly when [`bt_code`] holds of it outside ([`nonutf`]).
pub(crate) proof fn lemma_code_nonutf(is: Seq<Insn>, p: Program<u8>, l: BtLay)
    requires
        bt_code_u(is, p, l),
    ensures
        bt_code(is, nonutf(p), l),
{
    let q = nonutf(p);
    assert(q.insts == p.insts && q.classes == p.classes && q.literals == p.literals && q.newline == p.newline);
    if l.mark && !l.bail {
        // BT-mark part 3: a layout with the mark's words and no bail class
        // is of a program outside UTF mode (`mark_lay`).
        assert(q == p);
    } else if l.mark {
        // BT-verbs-mu: with the bail class, as a layout with verbs.
        lemma_code_nonutf_m(is, p, l);
    } else if l.scs {
        // BT-scs: a layout that narrows the view has verbs; outside UTF
        // mode `nonutf(p)` is `p` (BT-scs-u route, #2380).
        super::btscs::lemma_scs_verbs(p, l);
        if p.utf {
            lemma_code_nonutf_vs(is, p, l);
        } else {
            assert(q == p);
        }
    } else if l.verbs && !p.utf {
        // Outside UTF mode `nonutf(p)` is `p`.
        assert(q == p);
    } else if l.verbs {
        lemma_code_nonutf_v(is, p, l);
    } else {
        lemma_code_nonutf_nv(is, p, l);
    }
}

/// [`at_ctx`](crate::vm::spec::at_ctx) reads the instructions only.
pub(crate) proof fn lemma_at_ctx_same(p: Program<u8>, q: Program<u8>, ctx: Seq<int>, o: int, pc: int)
    requires
        p.insts == q.insts,
    ensures
        crate::vm::spec::at_ctx(p, ctx, o, pc) == crate::vm::spec::at_ctx(q, ctx, o, pc),
    decreases p.insts@.len() - pc,
{
    assert(verb_kind(p, pc) == verb_kind(q, pc));
    if 0 <= pc < p.insts@.len() && verb_kind(p, pc) == Some(VerbKind::GroupEnd) && 0 <= o < ctx.len() {
        lemma_at_ctx_same(p, q, ctx, ctx[o], pc + 1);
    }
}

/// The lookarounds of `p` the state model runs as groups are the same in
/// both modes (`spec::look_g_at`), and so are its assertion conditions
/// (`spec::look_c_at`, which outside UTF mode admits a lookbehind that
/// UTF mode does not; BT-look-cond-u S2a): the only parts of [`ctx_ok`],
/// [`inst_ok`], [`vscope`] and the resume templates that read the mode
/// (BT-look-cond-u S1). Opaque, so that the proofs it is handed to see
/// one atom ([`lemma_looks_same`] establishes it).
#[verifier::opaque]
pub(crate) open spec fn looks_same(p: Program<u8>) -> bool {
    forall|k: int|
        #![trigger look_g_at(p, k)]
        #![trigger look_g_at(nonutf(p), k)]
        #![trigger crate::vm::spec::look_c_at(p, k)]
        #![trigger crate::vm::spec::look_c_at(nonutf(p), k)]
        look_g_at(p, k) == look_g_at(nonutf(p), k) && crate::vm::spec::look_c_at(p, k) == crate::vm::spec::look_c_at(
            nonutf(p),
            k,
        )
}

/// [`ctx_ok`] of a context map of `p` holds of `nonutf(p)` where
/// [`looks_same`] holds (BT-u-cv, BT-look-cond-u S1): no other part of it
/// reads the mode, so each instruction's bodies and moves rules are the
/// same in both.
#[verifier::spinoff_prover]
proof fn lemma_ctx_ok_same(p: Program<u8>, ctx: Seq<int>)
    requires
        ctx_ok(p, ctx),
        looks_same(p),
    ensures
        ctx_ok(nonutf(p), ctx),
{
    let q = nonutf(p);
    let n = p.insts@.len() as int;
    reveal(looks_same);
    assert(q.insts == p.insts);
    assert forall|k: int| #[trigger] look_gc_at(q, k) == look_gc_at(p, k) by {
        assert(look_g_at(p, k) == look_g_at(q, k));
        assert(crate::vm::spec::look_c_at(p, k) == crate::vm::spec::look_c_at(q, k));
    }
    assert forall|s: int, k: int| #[trigger] crate::vm::spec::in_look_g(q, s, k) == crate::vm::spec::in_look_g(p, s, k) by {
        reveal(crate::vm::spec::in_look_g);
        assert(look_gc_at(q, s) == look_gc_at(p, s));
    }
    assert forall|o: int, pc: int| #[trigger] crate::vm::spec::at_ctx(q, ctx, o, pc) == crate::vm::spec::at_ctx(p, ctx, o, pc) by {
        lemma_at_ctx_same(p, q, ctx, o, pc);
    }
    assert forall|k: int| #[trigger] verb_kind(q, k) == verb_kind(p, k) by {}
    assert forall|k: int| 0 <= k < n implies #[trigger] crate::vm::spec::ctx_at(q, ctx, k) by {
        assert(crate::vm::spec::ctx_at(p, ctx, k));
        reveal(crate::vm::spec::ctx_bodies);
        reveal(crate::vm::spec::ctx_moves);
        assert(look_g_at(p, k) == look_g_at(q, k));
        assert(crate::vm::spec::look_c_at(p, k) == crate::vm::spec::look_c_at(q, k));
        assert(look1_at(p, k) == look1_at(q, k));
        let o = ctx[k];
        assert(look_gc_at(p, o) == look_gc_at(q, o));
        assert(crate::vm::spec::ctx_opener(p, o) == crate::vm::spec::ctx_opener(q, o));
        assert(crate::vm::spec::ctx_bodies(q, ctx, k));
        assert(crate::vm::spec::ctx_moves(q, ctx, k));
    }
}

/// With the bail class, in a layout with verbs, [`looks_same`] holds:
/// every `LookStart` is a one-step lookaround, the same in either mode,
/// or (BT-look-cond-u S1) a group in `p`'s own mode (`group_ok`), which
/// is one outside it too, a lookbehind's being within
/// `btlookn::LOOKN_MAX` either way, or (S2a) an assertion condition in
/// `p`'s own mode, a lookahead in UTF mode, which is one outside it too;
/// a `LookStart` that is a condition outside UTF mode alone is none of
/// these, so `group_ok` leaves it out.
#[verifier::spinoff_prover]
proof fn lemma_looks_same(p: Program<u8>, l: BtLay)
    requires
        l.bail,
        l.verbs,
        forall|k: int| 0 <= k < p.insts@.len() ==> #[trigger] inst_ok(p, l, k),
    ensures
        looks_same(p),
{
    let q = nonutf(p);
    let n = p.insts@.len() as int;
    reveal(inst_ok);
    reveal(looks_same);
    reveal(crate::vm::spec_lbu::behind_ok);
    assert(q.insts == p.insts);
    assert forall|k: int| look_g_at(p, k) == look_g_at(q, k) && crate::vm::spec::look_c_at(p, k) == crate::vm::spec::look_c_at(
        q,
        k,
    ) by {
        if 0 <= k < n && p.insts@[k] is LookStart {
            assert(inst_ok(p, l, k));
            // BT-vlb-u: a variable-length lookbehind is none in either mode.
            super::btvlb::lemma_bail_v1(p, l, k);
            assert(look1_at(q, k) == look1_at(p, k));
            if crate::vm::spec_scs::scs_at(p, k) {
                // BT-scs-u part b: a scan_substring is neither, in either
                // mode.
                crate::vm::spec_scs::lemma_scs_apart(p, k);
                crate::vm::spec_scs::lemma_scs_apart(q, k);
            } else if crate::vm::spec_napl::look_n_at(p, k) {
                // BT-napl-u part b: a non-atomic lookahead is neither, in
                // either mode.
                crate::vm::spec_napl::lemma_look_n_apart(p, k);
                crate::vm::spec_napl::lemma_look_n_apart(q, k);
            } else if !look1_at(p, k) && !super::btvlb::vlb_at(p, k) {
                assert(group_ok(p, l, k));
                assert(look_gc_at(p, k));
                crate::vm::spec::lemma_look_g_not_c(p, k);
                crate::vm::spec::lemma_look_g_not_c(q, k);
            }
        }
    }
}

/// [`lemma_code_nonutf`] for a layout with verbs in UTF mode (BT-u-cv):
/// it has the bail class, so no verb but `btutf::verbs_ua`'s, no
/// `(*ACCEPT)` beside recursion (BT-accept-u) and no assertion
/// condition, and the same lookaround groups
/// in either mode ([`lemma_looks_same`], BT-look-cond-u S1): its
/// conditions', counted groups', groups' and recursion's (BT-u-rec)
/// instructions read no mode, and its context map is the program's
/// outside UTF mode ([`lemma_ctx_ok_same`]).
#[verifier::spinoff_prover]
proof fn lemma_code_nonutf_v(is: Seq<Insn>, p: Program<u8>, l: BtLay)
    requires
        bt_code_u(is, p, l),
        l.verbs,
        p.utf,
        !l.mark,
        !l.scs,
    ensures
        bt_code(is, nonutf(p), l),
{
    let q = nonutf(p);
    let n = p.insts@.len() as int;
    super::btskipn::lemma_unmarked_no_skip(p, l);
    reveal(inst_ok);
    reveal(resume_insns);
    reveal(charges_ok);
    assert(l.bail);
    lemma_bail_nv_nonutf(p);
    assert(q.insts == p.insts && q.classes == p.classes && q.literals == p.literals && q.newline == p.newline);
    lemma_looks_same(p, l);
    if l.napl {
        // BT-napl-u part c: a UTF napl program's nonutf one is one too.
        crate::vm::spec_napl::lemma_napl_u_nonutf(p, q);
    }
    assert forall|k: int| 0 <= k < n implies #[trigger] inst_ok(q, l, k) by {
        assert(inst_ok(p, l, k));
        lemma_inst_nonutf(p, l, k);
    }
    lemma_ctx_ok_same(p, l.ctx);
    assert forall|k: int| 0 <= k < n implies #[trigger] tmpl(q, l, k) == tmpl(p, l, k) by {
        lemma_tmpl_nonutf(p, l, k);
    }
    // A `LookEnd`'s site's resume, the closed site's or (BT-vlb-u) a
    // variable-length lookbehind's retry resume, is the same in both
    // modes; a verb's scope is the same in both (BT-verbs-u).
    assert forall|k: int| 0 <= k < n implies #[trigger] resume_insns(q, l, k) == resume_insns(p, l, k) by {
        lemma_vscope_same(p, l, k);
        super::btvlb::lemma_no_v_lres(p, l, k, l.res[l.site[k]]);
    }
    assert(charges_ok(q, l) == charges_ok(p, l));
    super::btrecurse::lemma_recs_same(p, q, l);
    lemma_lead_same(p, q, 0);
    assert(skip_ok(q, l));
}

/// [`lemma_code_nonutf_v`] for a layout with the mark's words and the bail
/// class (BT-verbs-mu): its program is `btutf_mark::mark_u`'s (no
/// lookaround), which reads the instructions only, and its mark-setting
/// verbs' and `(*SKIP:NAME)`s' templates read the instructions and the
/// names only.
#[verifier::spinoff_prover]
proof fn lemma_code_nonutf_m(is: Seq<Insn>, p: Program<u8>, l: BtLay)
    requires
        bt_code_u(is, p, l),
        l.mark,
        l.bail,
    ensures
        bt_code(is, nonutf(p), l),
{
    let q = nonutf(p);
    let n = p.insts@.len() as int;
    reveal(inst_ok);
    reveal(resume_insns);
    reveal(charges_ok);
    assert(mark_lay(p, l));
    super::btutf_mark::lemma_mark_lay_u(p);
    super::btutf_mark::lemma_mark_lay_u(q);
    lemma_bail_nv_nonutf(p);
    super::btutf_mark::lemma_mark_u_nonutf(p);
    assert(q.insts == p.insts && q.classes == p.classes && q.literals == p.literals && q.newline == p.newline);
    lemma_looks_same(p, l);
    assert(crate::vm::spec_vlb::no_vlb(q)) by {
        reveal(crate::vm::spec_vlb::look_v_at);
        assert forall|k: int| 0 <= k < n implies !#[trigger] crate::vm::spec_vlb::look_v_at(q, k) by {
            assert(!(p.insts@[k] is LookStart));
            assert(!(q.insts@[k] is LookStart));
        }
    }
    assert(crate::vm::spec::no_accept(q)) by {
        assert forall|k: int| 0 <= k < n implies !#[trigger] crate::vm::spec::accept_at(q, k) by {
            assert(!crate::vm::spec::accept_at(p, k));
        }
    }
    assert(mark_lay(q, l));
    assert forall|k: int| 0 <= k < n implies #[trigger] inst_ok(q, l, k) by {
        assert(inst_ok(p, l, k));
        lemma_inst_nonutf(p, l, k);
    }
    lemma_ctx_ok_same(p, l.ctx);
    assert forall|k: int| 0 <= k < n implies #[trigger] tmpl(q, l, k) == tmpl(p, l, k) by {
        lemma_tmpl_nonutf(p, l, k);
    }
    assert forall|k: int| 0 <= k < n implies #[trigger] resume_insns(q, l, k) == resume_insns(p, l, k) by {
        lemma_res_nonutf_m(p, l, k);
    }
    assert(charges_ok(q, l) == charges_ok(p, l));
    super::btrecurse::lemma_recs_same(p, q, l);
    lemma_lead_same(p, q, 0);
    assert(skip_ok(q, l));
}

/// [`lemma_code_nonutf_m`]'s resume templates: the same in either mode.
/// A `(*SKIP:NAME)`'s scan (BT-verbs-mu) has the same sites, which read
/// the instructions and the names only
/// (`btutf_mark::lemma_sites_same`).
#[verifier::spinoff_prover]
proof fn lemma_res_nonutf_m(p: Program<u8>, l: BtLay, k: int)
    requires
        looks_same(p),
        0 <= k < p.insts@.len(),
    ensures
        resume_insns(nonutf(p), l, k) == resume_insns(p, l, k),
{
    let q = nonutf(p);
    reveal(resume_insns);
    lemma_vscope_same(p, l, k);
    super::btvlb::lemma_no_v_lres(p, l, k, l.res[l.site[k]]);
    assert(q.insts == p.insts && q.verb_names == p.verb_names);
    assert(q.insts@[k] == p.insts@[k]);
    if crate::vm::spec::skip_named(p, k) is Some {
        super::btutf_mark::lemma_sites_same(p, q, l.sitek, crate::vm::spec::skip_named(p, k)->0, nsites(l));
        assert(super::btskipn::skipn_sites(q, l, k) == super::btskipn::skipn_sites(p, l, k));
        reveal(super::btskipn::skipn_res_insns);
    } else if p.insts@[k] is Verb {
        assert(verb_kind_m(q, k) == verb_kind_m(p, k));
        assert(crate::vm::spec::no_recurse(q) == crate::vm::spec::no_recurse(p)) by {
            assert forall|j: int| 0 <= j < p.insts@.len() implies #[trigger] q.insts@[j] == p.insts@[j] by {}
        }
    }
}

/// [`lemma_code_nonutf_v`] for a layout that narrows the view (BT-scs-u
/// route, #2380): its program's lookbehinds read alike in both modes
/// (`spec_napl::napl_u`), so `nonutf(p)` is a `spec_scs::scs_prog` one
/// (`btscs::lemma_scs_u_prog`) of the same admission
/// (`btscs::lemma_scs_adm_nonutf`).
#[verifier::spinoff_prover]
proof fn lemma_code_nonutf_vs(is: Seq<Insn>, p: Program<u8>, l: BtLay)
    requires
        bt_code_u(is, p, l),
        l.verbs,
        p.utf,
        !l.mark,
        l.scs,
    ensures
        bt_code(is, nonutf(p), l),
{
    let q = nonutf(p);
    let n = p.insts@.len() as int;
    super::btskipn::lemma_unmarked_no_skip(p, l);
    reveal(inst_ok);
    reveal(resume_insns);
    reveal(charges_ok);
    assert(l.bail);
    lemma_bail_nv_nonutf(p);
    assert(q.insts == p.insts && q.classes == p.classes && q.literals == p.literals && q.newline == p.newline);
    lemma_looks_same(p, l);
    assert(l.napl) by {
        reveal(super::btscs::scs_adm);
    }
    super::btscs::lemma_scs_u_prog(p, l);
    assert forall|k: int| 0 <= k < n implies #[trigger] inst_ok(q, l, k) by {
        assert(inst_ok(p, l, k));
        lemma_inst_nonutf(p, l, k);
    }
    lemma_ctx_ok_same(p, l.ctx);
    assert forall|k: int| 0 <= k < n implies #[trigger] tmpl(q, l, k) == tmpl(p, l, k) by {
        lemma_tmpl_nonutf(p, l, k);
    }
    super::btscs::lemma_scs_adm_nonutf(p, l);
    assert forall|k: int| 0 <= k < n implies #[trigger] resume_insns(q, l, k) == resume_insns(p, l, k) by {
        lemma_vscope_same(p, l, k);
        super::btvlb::lemma_no_v_lres(p, l, k, l.res[l.site[k]]);
    }
    assert(charges_ok(q, l) == charges_ok(p, l));
    super::btrecurse::lemma_recs_same(p, q, l);
    lemma_lead_same(p, q, 0);
    assert(skip_ok(q, l));
}

/// [`tmpl`] does not read the mode, at `k` ([`lemma_code_nonutf_nv`],
/// [`lemma_code_nonutf_v`]), on a prover of its own: an `(*ACCEPT)`'s
/// template beside recursion reads its call's group's end through the
/// instructions ([`acc_tgt`], BT-accept-rec).
proof fn lemma_tmpl_nonutf(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        // BT-napl: a flagged layout's lookbehinds read alike in both
        // modes (BT-napl-u part c).
        !l.napl || crate::vm::spec_napl::napl_u(p),
    ensures
        tmpl(nonutf(p), l, k) == tmpl(p, l, k),
{
    if super::btscs::own_s(p, l, k) {
        // BT-scs-u route (#2380).
        lemma_tmpl_nonutf_s(p, l, k);
    } else if tmpl_g(p.insts@[k]) {
        lemma_tmpl_nonutf_g(p, l, k);
    } else {
        lemma_tmpl_nonutf_b(p, l, k);
    }
}

/// The instructions whose template `btnapl::own_n` dispatches
/// ([`lemma_tmpl_nonutf_g`]).
spec fn tmpl_g(inst: Inst) -> bool {
    inst is LookStart || inst is LookEnd || inst is AtomicStart || inst is AtomicEnd
}

/// [`lemma_tmpl_nonutf`] at a lookaround's or an atomic group's
/// instruction (BT-napl-u part c: on a prover of its own, as the napl
/// arms now run in UTF mode too).
#[verifier::spinoff_prover]
proof fn lemma_tmpl_nonutf_g(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        tmpl_g(p.insts@[k]),
        !l.napl || crate::vm::spec_napl::napl_u(p),
        !super::btscs::own_s(p, l, k),
    ensures
        tmpl(nonutf(p), l, k) == tmpl(p, l, k),
{
    hide(super::btscs::own_s);
    let q = nonutf(p);
    // No scan_substring's part here (a scan_substring's,
    // [`lemma_tmpl_nonutf_s`]).
    super::btscs::lemma_scs_nonutf(p, l, k);
    assert(!super::btscs::own_s(q, l, k));
    if l.napl {
        assert(super::btnapl::start_n(q, k) == super::btnapl::start_n(p, k) && look_g_at(q, k) == look_g_at(p, k)
            && super::btnaplg::gend_at(q, l, k) == super::btnaplg::gend_at(p, l, k)) by {
            assert(q.insts == p.insts);
            crate::vm::spec_napl::lemma_napl_u_same(p, q, k);
            crate::vm::spec_napl::lemma_napl_u_same(p, q, l.dw[k]);
        }
        super::btscs::lemma_scs_nonutf(p, l, k);
        super::btvlb::lemma_v_ok_nonutf(p, l, k);
        assert(super::btnapl::own_n(q, l, k) == super::btnapl::own_n(p, l, k));
    }
    reveal(tmpl);
    reveal(acc_norec);
    assert(q.insts == p.insts && q.classes == p.classes && q.literals == p.literals && q.newline == p.newline);
    super::btrecurse::lemma_rec_prog(p, q, l, k, l.heads[k] + chg_len(l.chg[k]));
    super::btlookn::lemma_wide_same(p, q, k);
    super::btnarrow::lemma_ibail_nonutf(p, l, k);
    lemma_condr_same(p, q, l, k, l.heads[k] + chg_len(l.chg[k]));
}

/// [`lemma_tmpl_nonutf`] at a scan_substring's `LookStart` or `LookEnd`
/// (`btscs::own_s`; BT-scs-u route, #2380): its template
/// (`btscs::body_s`) reads the scan_substring's groups only, which read no
/// mode (`btscs::lemma_scs_nonutf`).
#[verifier::spinoff_prover]
proof fn lemma_tmpl_nonutf_s(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        super::btscs::own_s(p, l, k),
    ensures
        tmpl(nonutf(p), l, k) == tmpl(p, l, k),
{
    let q = nonutf(p);
    let h = l.heads[k] + chg_len(l.chg[k]);
    super::btscs::lemma_scs_nonutf(p, l, k);
    assert(q.insts == p.insts && q.lists == p.lists && q.captures == p.captures);
    assert(super::btscs::scs_groups(q, k) == super::btscs::scs_groups(p, k));
    assert(super::btnapl::own_n(q, l, k) && super::btnapl::own_n(p, l, k));
    assert(super::btscs::own_s(q, l, k));
    assert(super::btscs::sstart_insns(q, l, k, h) == super::btscs::sstart_insns(p, l, k, h)) by {
        reveal(super::btscs::sstart_insns);
    }
    assert(super::btscs::body_s(q, l, k, h) == super::btscs::body_s(p, l, k, h));
    assert(super::btnapl::end_insns(q, l, k, h) == super::btnapl::end_insns(p, l, k, h));
    assert(body_insns(q, l, k, h) == body_insns(p, l, k, h));
    reveal(tmpl);
}

/// [`lemma_tmpl_nonutf`] at the other instructions.
#[verifier::spinoff_prover]
proof fn lemma_tmpl_nonutf_b(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        !tmpl_g(p.insts@[k]),
    ensures
        tmpl(nonutf(p), l, k) == tmpl(p, l, k),
{
    let q = nonutf(p);
    reveal(tmpl);
    reveal(acc_norec);
    assert(q.insts == p.insts && q.classes == p.classes && q.literals == p.literals && q.newline == p.newline);
    if p.insts@[k] is Verb {
        // BT-mark part 3: a verb's body reads the instructions only.
        reveal(verb_insns);
    }
    super::btrecurse::lemma_rec_prog(p, q, l, k, l.heads[k] + chg_len(l.chg[k]));
    super::btlookn::lemma_wide_same(p, q, k);
    super::btnarrow::lemma_ibail_nonutf(p, l, k);
    if p.insts@[k] is LiteralAlt {
        super::btwide::lemma_lalt_body(p, l, k);
        super::btwide::lemma_lalt_body(q, l, k);
    }
    if p.insts@[k] is BackrefWide {
        super::btrefw::lemma_refw_same(p, q, l, k);
    }
    if p.insts@[k] is AnyWide {
        super::btwany::lemma_wany_body(p, l, k);
        super::btwany::lemma_wany_body(q, l, k);
    }
    if p.insts@[k] is NlWide {
        super::btnlu::lemma_nlw_body(p, l, k);
        super::btnlu::lemma_nlw_body(q, l, k);
    }
    if p.insts@[k] is PropWide {
        super::btpropw::lemma_pw_body_same(p, q, l, k);
    }
    lemma_condr_same(p, q, l, k, l.heads[k] + chg_len(l.chg[k]));
    assert(crate::vm::spec::accept_at(q, k) == crate::vm::spec::accept_at(p, k));
    let c = l.sitek[l.c0];
    if 0 <= c < p.insts@.len() {
        if let Inst::Recurse { group, target, .. } = p.insts@[c] {
            lemma_end_from_same(p, q, target as int, group);
            lemma_end_from_same(p, q, 0, group);
        }
    }
    assert(acc_tgt(q, l) == acc_tgt(p, l));
    assert(acc_norec(q) == acc_norec(p));
}

/// `spec::accept_ret` reads the instructions only (BT-accept-u S2,
/// #2120).
pub(crate) proof fn lemma_accept_ret_same(p: Program<u8>, q: Program<u8>, pc: int)
    requires
        p.insts == q.insts,
    ensures
        crate::vm::spec::accept_ret(p, pc) == crate::vm::spec::accept_ret(q, pc),
{
    if 0 <= pc < p.insts@.len() {
        if let Inst::Recurse { group, target, .. } = p.insts@[pc] {
            lemma_end_from_same(p, q, target as int, group);
            lemma_end_from_same(p, q, 0, group);
        }
    }
}

/// `spec::end_from` reads the instructions only.
proof fn lemma_end_from_same(p: Program<u8>, q: Program<u8>, k: int, group: u32)
    requires
        p.insts == q.insts,
    ensures
        crate::vm::spec::end_from(p, k, group) == crate::vm::spec::end_from(q, k, group),
    decreases p.insts@.len() - k,
{
    if 0 <= k < p.insts@.len() && p.insts@[k] != (Inst::GroupEnd { group }) {
        lemma_end_from_same(p, q, k + 1, group);
    }
}

/// [`inst_ok`] does not read the mode, at `k` ([`lemma_code_nonutf_nv`]).
/// Split by instruction for headroom (BT-wany beside VS-vlb-u):
/// [`lemma_inst_nonutf_g`] at a lookaround's, an atomic group's, a
/// verb's or a condition's, [`lemma_inst_nonutf_o`] at the others.
proof fn lemma_inst_nonutf(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        inst_ok(p, l, k),
        // BT-verbs-u: with the bail class the same lookaround groups in
        // either mode and no assertion condition (BT-look-cond-u S1,
        // [`lemma_looks_same`]).
        !l.verbs || (l.bail && looks_same(p)),
    ensures
        inst_ok(nonutf(p), l, k),
{
    if inst_g(p.insts@[k]) {
        lemma_inst_nonutf_g(p, l, k);
    } else {
        lemma_inst_nonutf_o(p, l, k);
    }
}

/// The instructions [`lemma_inst_nonutf_g`] takes.
spec fn inst_g(inst: Inst) -> bool {
    inst is LookStart || inst is LookEnd || inst is AtomicStart || inst is AtomicEnd || inst is Verb || inst is Cond
}

/// [`lemma_inst_nonutf`] at a lookaround's, an atomic group's, a verb's or
/// a condition's instruction.
#[verifier::spinoff_prover]
proof fn lemma_inst_nonutf_g(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        inst_g(p.insts@[k]),
        inst_ok(p, l, k),
        !l.verbs || (l.bail && looks_same(p)),
    ensures
        inst_ok(nonutf(p), l, k),
{
    let q = nonutf(p);
    reveal(inst_ok);
    reveal(crate::vm::spec_lbu::behind_ok);
    if l.verbs && crate::vm::spec::accept_at(p, k) {
        // An `(*ACCEPT)` with the bail class (BT-accept-u): its
        // lookarounds, or beside recursion its calls' returns (S2), the
        // same in either mode.
        lemma_accept_ok_same(p, l, k);
    }
    assert(q.insts == p.insts && q.classes == p.classes && q.literals == p.literals && q.newline == p.newline);
    if l.verbs && verb_kind_m(p, k) is Some {
        // A verb (BT-verbs-u, BT-mark part 3): its scope is the same in
        // both modes, as no lookaround stops it in either.
        lemma_vscope_same(p, l, k);
    }
    super::btrecurse::lemma_rec_prog(p, q, l, k, 0);
    super::btlookn::lemma_wide_same(p, q, k);
    super::btrefw::lemma_refw_core_nonutf(p, k);
    lemma_condr_same(p, q, l, k, 0);
    lemma_sets_nonutf(p, l, k);
    // BT-vlb-u: a variable-length lookbehind's facts read no mode.
    super::btvlb::lemma_v_ok_nonutf(p, l, k);
    super::btskipn::lemma_skipn_ok_same(p, q, l, k);
    // BT-napl-u part c: nor a non-atomic lookahead's, under napl_u.
    if l.napl && crate::vm::spec_napl::napl_u(p) {
        super::btnapl::lemma_napl_ok_nonutf(p, l, k);
    }
}

/// [`lemma_inst_nonutf`] at the other instructions.
#[verifier::spinoff_prover]
proof fn lemma_inst_nonutf_o(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        !inst_g(p.insts@[k]),
        inst_ok(p, l, k),
        !l.verbs || (l.bail && looks_same(p)),
    ensures
        inst_ok(nonutf(p), l, k),
{
    // BT-scs: the scan_substring and napl arms stay folded (headroom).
    hide(super::btscs::own_s);
    hide(super::btscs::rsite_at);
    hide(super::btnapl::napl_at);
    hide(super::btnapl::own_n);
    hide(super::btnapl::start_ok);
    hide(super::btnapl::end_ok);
    // BT-propw: the possessive property repeat's arm stays folded too.
    hide(super::btpropwr::pwrep_ok);
    super::btpropwr::lemma_pwrep_nonutf(p, l, k);
    super::btscs::lemma_scs_nonutf(p, l, k);
    let q = nonutf(p);
    reveal(inst_ok);
    reveal(crate::vm::spec_lbu::behind_ok);
    // No `(*ACCEPT)`: not a verb's instruction.
    assert(!crate::vm::spec::accept_at(p, k));
    assert(q.insts == p.insts && q.classes == p.classes && q.literals == p.literals && q.newline == p.newline);
    if l.verbs && verb_kind(p, k) is Some {
        // An unnamed verb (BT-verbs-u): its scope is the same in both
        // modes, as no lookaround stops it in either.
        lemma_vscope_same(p, l, k);
    }
    super::btrecurse::lemma_rec_prog(p, q, l, k, 0);
    super::btlookn::lemma_wide_same(p, q, k);
    super::btrefw::lemma_refw_core_nonutf(p, k);
    lemma_condr_same(p, q, l, k, 0);
    lemma_sets_nonutf(p, l, k);
    super::btpropw::lemma_pw_body_same(p, q, l, k);
}

/// [`accept_ok`] holds of `nonutf(p)` (BT-accept-u, #2092): the
/// lookaround that encloses the `(*ACCEPT)`, one the state model runs
/// (`spec::look_gc_at`), is one outside UTF mode too, since `look_g_at`
/// and `look_c_at` ask more in UTF mode, never less ([`looks_same`] is
/// not needed); in a program with recursion (S2, #2120) none encloses it,
/// and [`acc_rec_ok`] reads the instructions and the layout
/// ([`lemma_accept_ret_same`]); the rest reads the instructions.
#[verifier::spinoff_prover]
proof fn lemma_accept_ok_same(p: Program<u8>, l: BtLay, k: int)
    requires
        crate::vm::spec::accept_at(p, k),
        accept_ok(p, l, k),
    ensures
        accept_ok(nonutf(p), l, k),
{
    let q = nonutf(p);
    let j = l.dw[k];
    assert(q.insts == p.insts);
    reveal(acc_norec);
    assert(acc_norec(q) == acc_norec(p));
    if j == k {
        reveal(no_encl);
        assert(no_encl(p, k));
        assert forall|s: int| !#[trigger] crate::vm::spec::look_encl(q, s, k) by {
            assert(!crate::vm::spec::look_encl(p, s, k));
            assert(q.insts@ == p.insts@);
        }
        assert(no_encl(q, k));
        if !acc_norec(p) {
            // BT-accept-u S2: every call's return is the same in either
            // mode.
            assert(acc_rec_ok(p, l));
            lemma_accept_ret_same(p, q, l.sitek[l.c0]);
            assert(acc_tgt(q, l) == acc_tgt(p, l));
            reveal(acc_rets);
            assert forall|s: int| l.c0 <= s < l.e0 implies #[trigger] crate::vm::spec::accept_ret(q, l.sitek[s]) == acc_tgt(
                q,
                l,
            ) by {
                lemma_accept_ret_same(p, q, l.sitek[s]);
            }
            assert(acc_rets(q, l));
            assert(acc_rec_ok(q, l));
        }
    } else {
        assert(look_g_at(p, j) ==> look_g_at(q, j));
        assert(crate::vm::spec::look_c_at(p, j) ==> crate::vm::spec::look_c_at(q, j));
        super::btnapla::lemma_acc_look_nonutf(p, l, j);
        assert(crate::vm::spec::look_encl(q, j, k));
    }
}

/// [`lemma_inst_nonutf`]'s item sets: an instruction's unit sets and
/// item units read no mode (on its own for headroom).
#[verifier::spinoff_prover]
proof fn lemma_sets_nonutf(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
    ensures
        item_units(nonutf(p), p.insts@[k]) == item_units(p, p.insts@[k]),
        sets_ok(p, l, p.insts@[k], l.ins[k]) ==> sets_ok(nonutf(p), l, p.insts@[k], l.ins[k]),
{
    let q = nonutf(p);
    let inst = p.insts@[k];
    assert(q.insts == p.insts && q.classes == p.classes && q.literals == p.literals && q.newline == p.newline);
    assert(q.tables == p.tables);
    assert(item_units(q, inst) == item_units(p, inst));
    if sets_ok(p, l, inst, l.ins[k]) {
        let sets = l.ins[k];
        assert forall|j: int, u: int| 0 <= j < sets.len() && 0 <= u < 256 && !in_b(l, u) implies #[trigger] unit_ok(q, inst, j, u)
            == sets[j][l.cls[u] as int] by {
            assert(unit_ok(p, inst, j, u) == sets[j][l.cls[u] as int]);
            assert(unit_ok(q, inst, j, u) == unit_ok(p, inst, j, u));
        }
        assert(sets_ok(q, l, inst, sets));
    }
}

/// [`bail_nv`] of `p` holds of `nonutf(p)` (BT-verbs-u: its verbs read
/// the instructions only).
proof fn lemma_bail_nv_nonutf(p: Program<u8>)
    requires
        bail_nv(p),
    ensures
        bail_nv(nonutf(p)),
{
    reveal(bail_nv);
    let q = nonutf(p);
    let n = p.insts@.len() as int;
    assert(q.insts == p.insts);
    if crate::vm::spec::no_accept(p) && no_verb(p) {
        assert forall|k: int| 0 <= k < q.insts@.len() implies #[trigger] verb_kind(q, k) is None by {
            assert(verb_kind(p, k) is None);
        }
        assert forall|k: int| 0 <= k < n implies !#[trigger] crate::vm::spec::accept_at(q, k) by {
            assert(!crate::vm::spec::accept_at(p, k));
        }
    } else if super::btutf::verbs_ua(p) {
        super::btutf::lemma_verbs_ua_insts(p, q);
    } else if super::btutf::verbs_rv(p) {
        // BT-verbs-ur: unnamed cutting verbs and `(*ACCEPT)`s beside
        // recursion.
        assert forall|k: int| 0 <= k < q.insts@.len() && #[trigger] q.insts@[k] is Verb implies verb_kind(q, k) is Some
            || crate::vm::spec::accept_at(q, k) by {
            assert(q.insts@[k] == p.insts@[k]);
            assert(verb_kind(p, k) is Some || crate::vm::spec::accept_at(p, k));
        }
    } else if super::btutf_mark::mark_u(p) {
        // BT-verbs-mu: it reads the instructions only.
        super::btutf_mark::lemma_mark_u_nonutf(p);
    } else {
        // BT-accept-u S2: only unnamed `(*ACCEPT)`s.
        assert forall|k: int| 0 <= k < q.insts@.len() && #[trigger] q.insts@[k] is Verb implies crate::vm::spec::accept_at(
            q,
            k,
        ) by {
            assert(q.insts@[k] == p.insts@[k]);
            assert(crate::vm::spec::accept_at(p, k));
        }
    }
}

/// A verb's scope ([`vscope`]) in a program of [`looks_same`] is the same
/// in both modes (BT-verbs-u, BT-look-cond-u S1): a `(*THEN)`'s reads the
/// instructions and the context map only, and the lookarounds that stop
/// a `(*COMMIT)`, `(*PRUNE)` or `(*SKIP)` are the same ([`lemma_scope_same`]).
proof fn lemma_vscope_same(p: Program<u8>, l: BtLay, k: int)
    requires
        looks_same(p),
    ensures
        vscope(nonutf(p), l.ctx, k) == vscope(p, l.ctx, k),
        vscope_m(nonutf(p), l.ctx, k) == vscope_m(p, l.ctx, k),
{
    let q = nonutf(p);
    assert(q.insts == p.insts);
    assert(verb_kind(q, k) == verb_kind(p, k));
    assert(verb_kind_m(q, k) == verb_kind_m(p, k));
    lemma_scope_same(p, k, false, k - 1);
    lemma_then_scope_same(p, q, l.ctx, l.ctx[k]);
}

/// `spec::scope_from` of a program of [`looks_same`] is the same in both
/// modes: the lookarounds that stop a verb (`spec::look_stops_c`) are.
proof fn lemma_scope_same(p: Program<u8>, pc: int, then: bool, s: int)
    requires
        looks_same(p),
    ensures
        crate::vm::spec::scope_from(nonutf(p), pc, then, s) == crate::vm::spec::scope_from(p, pc, then, s),
    decreases s + 1,
{
    if s >= 0 {
        let q = nonutf(p);
        reveal(looks_same);
        reveal(crate::vm::spec::look_stops_c);
        assert(q.insts == p.insts);
        assert(look_g_at(p, s) == look_g_at(q, s));
        assert(crate::vm::spec::look_stops_c(q, s, then) == crate::vm::spec::look_stops_c(p, s, then));
        lemma_scope_same(p, pc, then, s - 1);
    }
}

/// `spec::then_scope` reads the instructions and the context map only.
pub(crate) proof fn lemma_then_scope_same(p: Program<u8>, q: Program<u8>, ctx: Seq<int>, o: int)
    requires
        p.insts == q.insts,
    ensures
        crate::vm::spec::then_scope(p, ctx, o) == crate::vm::spec::then_scope(q, ctx, o),
    decreases o + 1,
{
    if 0 <= o < p.insts@.len() && o < ctx.len() && p.insts@[o] is AtomicStart && -1 <= ctx[o] < o {
        lemma_then_scope_same(p, q, ctx, ctx[o]);
    }
}

/// [`lemma_code_nonutf`] for a layout with no verbs (BT-look-cond: on its
/// own, as `inst_ok`'s group arm grew).
#[verifier::spinoff_prover]
proof fn lemma_code_nonutf_nv(is: Seq<Insn>, p: Program<u8>, l: BtLay)
    requires
        bt_code_u(is, p, l),
        !l.verbs,
        !l.mark,
        !l.scs,
    ensures
        bt_code(is, nonutf(p), l),
{
    let q = nonutf(p);
    let n = p.insts@.len() as int;
    reveal(inst_ok);
    reveal(resume_insns);
    reveal(charges_ok);
    // BT-napl: a layout with no verbs has no flag unless it narrows the
    // view (`lay_nc` has no non-atomic lookaround, which `napl_prog` has).
    if l.napl {
        reveal(lay_nc);
        crate::vm::spec_napl::lemma_no_na(p);
        crate::vm::spec_napl::lemma_no_napl_prog(p);
        assert(false);
    }
    assert(q.insts == p.insts && q.classes == p.classes && q.literals == p.literals && q.newline == p.newline);
    assert forall|k: int| 0 <= k < n implies #[trigger] inst_ok(q, l, k) by {
        assert(inst_ok(p, l, k));
        lemma_inst_nonutf(p, l, k);
    }
    assert(lay_nc(q)) by {
        reveal(lay_nc);
        assert(lay_nc(p));
        crate::vm::spec_nl::lemma_plain_nl_insts(p, q);
        // No assertion condition (BT-look-cond): a `LookStart` with its
        // "no" branch set is `inst_ok` only in a layout with verbs, so
        // there is none to become one outside UTF mode.
        assert forall|k: int| 0 <= k < n implies !#[trigger] crate::vm::spec::look_c_at(q, k) by {
            assert(inst_ok(q, l, k));
            crate::vm::spec::lemma_look_g_not_c(q, k);
        }
        // No `(*ACCEPT)` (BT-accept), whose layout is one with verbs.
        assert forall|k: int| 0 <= k < n implies !#[trigger] crate::vm::spec::accept_at(q, k) by {
            assert(!crate::vm::spec::accept_at(p, k));
        }
    }
    assert(no_verb(p) ==> no_verb(q)) by {
        if no_verb(p) {
            assert forall|k: int| 0 <= k < q.insts@.len() implies #[trigger] verb_kind(q, k) is None by {
                assert(verb_kind(p, k) is None);
            }
        }
    }
    assert forall|k: int| 0 <= k < n implies #[trigger] tmpl(q, l, k) == tmpl(p, l, k) by {
        lemma_tmpl_nonutf(p, l, k);
    }
    // BT-vlb: a layout with no verbs has no variable-length lookbehind
    // (`lay_nc`), so a `LookEnd`'s site's resume is the closed site's in
    // both modes.
    assert(lay_nc(p)) by {
        reveal(lay_nc);
    }
    reveal(lay_nc);
    super::btvlb::lemma_no_na_no_v(p);
    assert forall|k: int| 0 <= k < n implies #[trigger] resume_insns(q, l, k) == resume_insns(p, l, k) by {
        super::btvlb::lemma_no_v_lres(p, l, k, l.res[l.site[k]]);
        // No verb in a layout with no verbs (`verb_ok`), a named one
        // (BT-mark part 3) among them.
        if p.insts@[k] is Verb {
            assert(inst_ok(p, l, k));
        }
    }
    assert(charges_ok(q, l) == charges_ok(p, l));
    super::btrecurse::lemma_recs_same(p, q, l);
    lemma_lead_same(p, q, 0);
    if l.skip.len() > 0 {
        assert forall|u: int| 0 <= u < 256 && #[trigger] unit_ok(q, first_item(q), 0, u) && !in_b(l, u) implies l.skip[l.cls[u] as int] by {
            assert(unit_ok(q, first_item(q), 0, u) == unit_ok(p, first_item(p), 0, u));
        }
    }
    assert(skip_ok(q, l));
}

/// [`lead_end`] reads the instructions only.
proof fn lemma_lead_same(p: Program<u8>, q: Program<u8>, k: int)
    requires
        p.insts == q.insts,
    ensures
        lead_end(p, k) == lead_end(q, k),
    decreases p.insts@.len() - k,
{
    if 0 <= k < p.insts@.len() && write_inst(p.insts@[k]) {
        lemma_lead_same(p, q, k + 1);
    }
}

} // verus!
