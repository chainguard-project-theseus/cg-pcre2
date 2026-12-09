//! BT-look1-un (#1795, verus/theorems/JIT1-bt-look1-un.md): a one-step
//! lookbehind in UTF mode whose body `vm::spec::look1_utf_body` does not
//! admit (a literal of more units than characters, or any item longer
//! than one character) gets native backtracking code. The code is still
//! the code for `btutf::nonutf(p)` with the bail class; what changes is
//! the lookbehind's guard (`btsim::look_at_insns` with `w`):
//!
//! - [`wguard_insns`]: in place of the one unit before the position, every
//!   one of the `len` units before it is tested with `btsim::gset`, from
//!   `pos - len` up, and a unit at or above 0x80 bails. With every one of
//!   them below 0x80 the VM's character walk back lands `len` units back
//!   with `len` characters (`spec::lemma_back_ascii`), for any body
//!   ([`lemma_look1_wide_ascii`]), which is the read set's bridge
//!   (`btutf::look_reads`, `btutf::lemma_look1_view`).
//! - The guard is unrolled; [`LOOKN_MAX`] caps `len` (`btsim::inst_ok`,
//!   `btutf::look1_utf_at`), which keeps a template within 0x10000 words.
//! - The guard's proofs, one per theorem: its words ([`lemma_wguard`]),
//!   its run (JS3', [`lemma_wguard_run`] and [`lemma_behind_wide`]), its
//!   certificate (JS1/JS2, [`lemma_wguard_cert`]), the flags rule
//!   ([`lemma_wguard_flags`]) and what a pattern puts in its words (JS7,
//!   [`lemma_wguard_lowered`]); the emitter's builder ([`wguard_b`]) and
//!   the encoder's (`btenc::lookaround`).
//!
//! A true match of such a body bails (its own units are at or above
//! 0x80), so the code runs natively up to the first wide unit.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btcert::{at_f, bd, hd, lctx, lok, lunits_f};
#[cfg(verus_keep_ghost)]
use super::btcheck::{Facts, Shape, sub};
#[cfg(verus_keep_ghost)]
use super::btlook::{creach, creach_any, kc, lbail, lpass};
#[cfg(verus_keep_ghost)]
use super::btnative::{Nx, Way, at_body, bail_high, way_ok, way_reads};
#[cfg(verus_keep_ghost)]
use super::btrun::{place, regs_ok};
#[cfg(verus_keep_ghost)]
use super::btsim::{
    BMem, Bm, BtLay, b3_pc, bt_code, exec_b, gset, in_b, look_at_insns, lunits_insns, ut_len,
};
#[cfg(verus_keep_ghost)]
use super::btvalidate::units_len;
#[cfg(verus_keep_ghost)]
use super::check::{Insn, m64};
use super::op::{Op, Ops};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
use crate::vm::exec::CodeUnit;
use crate::vm::prog::{Inst, LookKind, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    AttemptView, ChoiceC, Config, back_from, local_item_spec, look1_at, look1_holds, look1_utf_body,
};

verus! {

/// The longest lookbehind, in units, whose guard tests every unit
/// ([`wguard_insns`]): the guard is unrolled.
pub(crate) const LOOKN_MAX: u32 = 32;

/// `len` copies of [`gset`]: the guard's unit tests.
pub(crate) open spec fn gsets(len: int, n: int) -> Seq<Seq<bool>> {
    Seq::new(len as nat, |j: int| gset(n))
}

/// The one-step lookbehind at `k` of `p` takes the wide guard: its body
/// is one `spec::look1_utf_body` does not admit. Only the bail class
/// reads it (`btsim::look_at_insns`).
/// Opaque: `btsim::inst_ok` names it, and its literal's quantifier
/// would weigh every proof that reveals `inst_ok`; [`lemma_wide_same`]
/// carries it between programs with the same instructions and literals.
#[verifier::opaque]
pub(crate) open spec fn look1_wide(p: Program<u8>, k: int) -> bool {
    &&& p.insts@[k] matches Inst::LookStart { look, .. }
    &&& look.kind matches LookKind::Behind { max, .. }
    &&& !look1_utf_body(p, p.insts@[k + 1], max as int)
}

/// [`look1_wide`] reads the instructions and the literals only.
pub(crate) proof fn lemma_wide_same(p: Program<u8>, q: Program<u8>, k: int)
    requires
        p.insts == q.insts,
        p.literals == q.literals,
    ensures
        look1_wide(p, k) == look1_wide(q, k),
{
    reveal(look1_wide);
}

/// Without [`look1_wide`] a lookbehind's body is one
/// `spec::look1_utf_body` admits.
pub(crate) proof fn lemma_not_wide(p: Program<u8>, k: int)
    requires
        !look1_wide(p, k),
        p.insts@[k] matches Inst::LookStart { look, .. } && look.kind is Behind,
    ensures
        look1_utf_body(p, p.insts@[k + 1], p.insts@[k]->LookStart_look.kind->Behind_max as int),
{
    reveal(look1_wide);
}

/// The wide guard at `g` (`btsim::look_at_insns`, past the floor check):
/// `sub x15, x2, #len`, the unit test of [`gset`] at each of the `len`
/// units before the position (to `no` past the window, to the bail exit
/// at a unit at or above 0x80), then `sub x15, x2, #len` again.
#[verifier::opaque]
pub(crate) open spec fn wguard_insns(g: int, len: u32, n: int, no: int) -> Seq<Insn> {
    seq![Insn::SubImm { d: 15, n: 2, imm: len }] + lunits_insns(g + 1, gsets(len as int, n), 0, n, true, no) + seq![
        Insn::SubImm { d: 15, n: 2, imm: len },
    ]
}

/// [`wguard_insns`]' words.
pub(crate) open spec fn wguard_len(len: int, n: int) -> int {
    2 + len * ut_len(gset(n), n, true)
}

/// The units from `pos - m` to before `pos` are below 0x80: what the
/// wide guard reads (`btutf::look_reads`).
pub(crate) open spec fn ascii_back(s: Seq<u8>, pos: int, m: int) -> bool {
    forall|j: int| pos - m <= j < pos ==> 0 <= j < s.len() && (#[trigger] s[j]) < 0x80
}

/// [`units_len`] of [`gsets`] from `j`.
proof fn lemma_gsets_units(len: int, n: int, j: int)
    requires
        0 <= j <= len,
    ensures
        units_len(gsets(len, n), j, n, true) == (len - j) * ut_len(gset(n), n, true),
    decreases len - j,
{
    let u = ut_len(gset(n), n, true);
    if j < len {
        lemma_gsets_units(len, n, j + 1);
        assert(gsets(len, n).len() == len);
        assert(gsets(len, n)[j] == gset(n));
        assert(units_len(gsets(len, n), j, n, true) == u + units_len(gsets(len, n), j + 1, n, true));
        let x = units_len(gsets(len, n), j, n, true);
        let y = units_len(gsets(len, n), j + 1, n, true);
        assert(x == (len - j) * u) by (nonlinear_arith)
            requires
                x == u + y,
                y == (len - (j + 1)) * u,
        ;
    } else {
        assert(gsets(len, n).len() == len);
        assert(units_len(gsets(len, n), j, n, true) == 0);
        assert((len - j) * u == 0) by (nonlinear_arith)
            requires
                len - j == 0,
        ;
    }
}

/// [`wguard_insns`] unfolded, and its words.
pub(crate) proof fn lemma_wguard(g: int, len: u32, n: int, no: int)
    requires
        0 <= n,
    ensures
        wguard_insns(g, len, n, no) == seq![Insn::SubImm { d: 15, n: 2, imm: len }] + lunits_insns(
            g + 1,
            gsets(len as int, n),
            0,
            n,
            true,
            no,
        ) + seq![Insn::SubImm { d: 15, n: 2, imm: len }],
        lunits_insns(g + 1, gsets(len as int, n), 0, n, true, no).len() == len * ut_len(gset(n), n, true),
        wguard_insns(g, len, n, no).len() == wguard_len(len as int, n),
        0 <= ut_len(gset(n), n, true),
{
    reveal(wguard_insns);
    super::btlook::lemma_lunits_len(g + 1, gsets(len as int, n), 0, n, true, no);
    lemma_gsets_units(len as int, n, 0);
    super::btlook::lemma_lut_len(0, gset(n), n, true, 0);
}

// ---- The builders ----

/// Whether every unit of `lit` is below 0x80 (moved from `vm::bt`).
fn ascii_units_x<U: CodeUnit>(lit: &Vec<U>) -> (r: bool)
    ensures
        r == forall|j: int| 0 <= j < lit@.len() ==> (#[trigger] lit@[j]).spec_value() < 0x80,
{
    let mut j = 0;
    while j < lit.len()
        invariant
            j <= lit@.len(),
            forall|jj: int| 0 <= jj < j ==> (#[trigger] lit@[jj]).spec_value() < 0x80,
        decreases lit@.len() - j,
    {
        if lit[j].value() >= 0x80 {
            return false;
        }
        j += 1;
    }
    true
}

/// [`look1_utf_body`], checked.
pub(crate) fn look1_utf_body_x<U: CodeUnit>(p: &Program<U>, body: &Inst, max: u32) -> (r: bool)
    ensures
        r == look1_utf_body(*p, *body, max as int),
{
    match body {
        Inst::Literal(li) => {
            let ix = *li as usize;
            if ix >= p.literals.len() {
                return false;
            }
            let lit = &p.literals[ix];
            if lit.len() != max as usize {
                return false;
            }
            ascii_units_x(lit)
        },
        Inst::Char(_) | Inst::CharCaseless(..) | Inst::NotChar(_) | Inst::NotCharCaseless(..) | Inst::Any
        | Inst::AnyUnit | Inst::Class(_) | Inst::AnyNotNewline => max == 1,
        _ => false,
    }
}

/// [`look1_wide`], checked.
pub(crate) fn look1_wide_x(p: &Program<u8>, k: usize) -> (r: bool)
    requires
        k + 2 < p.insts@.len(),
    ensures
        r == look1_wide(*p, k as int),
{
    proof {
        reveal(look1_wide);
    }
    match &p.insts[k] {
        Inst::LookStart { look, .. } => match look.kind {
            LookKind::Behind { max, .. } => {
                let _n = p.insts.len();
                assert(k + 1 < _n);
                let b = k + 1;
                !look1_utf_body_x(p, &p.insts[b], max)
            },
            _ => false,
        },
        _ => false,
    }
}

/// [`gsets`], built.
fn gsets_x(len: u32, n: u32) -> (r: Vec<Vec<bool>>)
    requires
        1 <= n <= 256,
    ensures
        super::btvalidate::sets_view(r) == gsets(len as int, n as int),
        r@.len() == len,
        forall|j: int| 0 <= j < r@.len() ==> (#[trigger] r@[j])@.len() == n,
{
    let mut v: Vec<Vec<bool>> = Vec::new();
    let mut j: u32 = 0;
    while j < len
        invariant
            1 <= n <= 256,
            j <= len,
            v@.len() == j,
            forall|i: int| 0 <= i < j ==> (#[trigger] v@[i])@ == gset(n as int),
        decreases len - j,
    {
        let g = super::btvalidate::gset_x(n);
        v.push(g);
        j += 1;
    }
    assert(super::btvalidate::sets_view(v) =~= gsets(len as int, n as int));
    v
}

/// Appends [`wguard_insns`] at `g` to `out`.
pub(crate) fn wguard_b(out: &mut Ops, g: usize, len: u32, n: u32, no: usize)
    requires
        1 <= n <= 256,
        len <= LOOKN_MAX,
        g < 0x0800_0020,
        no < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + wguard_insns(g as int, len, n as int, no as int),
        final(out)@.len() <= old(out)@.len() + 2 + 520 * 64,
{
    let ghost start = old(out)@;
    proof {
        lemma_wguard(g as int, len, n as int, no as int);
    }
    out.push(Op::SubImm { d: 15, n: 2, imm: len });
    let gs = gsets_x(len, n);
    lunits_b_w(out, g + 1, &gs, n, no);
    out.push(Op::SubImm { d: 15, n: 2, imm: len });
    assert(out@ =~= start + wguard_insns(g as int, len, n as int, no as int));
}

/// `btvalidate::lunits_b` with the bail class.
fn lunits_b_w(out: &mut Ops, q: usize, sets: &Vec<Vec<bool>>, n: u32, fail: usize)
    requires
        1 <= n <= 256,
        forall|j: int| 0 <= j < sets@.len() ==> (#[trigger] sets@[j])@.len() == n,
        sets@.len() <= 64,
        q < 0x1000_0000,
        fail < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + lunits_insns(q as int, super::btvalidate::sets_view(*sets), 0, n as int, true, fail as int),
        final(out)@.len() <= old(out)@.len() + 520 * 64,
{
    super::btvalidate::lunits_b(out, q, sets, n, true, fail);
}

// ---- The run (JS3') ----

/// The guard's unit tests `j..` from `q` ([`lunits_insns`] of [`gsets`]),
/// the cursor at `base + j`, every unit tested inside the window: to the
/// bail exit when one of the units from `base + j` to before
/// `base + len` is of the bail class, else to the tests' end with the
/// cursor at `base + len`.
proof fn lemma_wunits(is: Seq<Insn>, c: Bm, mem: BMem, q: int, len: int, n: int, no: int, base: int, j: int)
    requires
        at_code(is, q, lunits_insns(q, gsets(len, n), j, n, true, no)),
        c.m.pc == q,
        c.m.x[15] == base + j,
        0 <= base,
        0 <= j <= len,
        base + len <= c.m.x[1],
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        mem.cls.len() == 256,
        forall|u: int| 0 <= u < 256 ==> (#[trigger] mem.cls[u] as int) < n,
        2 <= n <= 256,
        place(q),
        place(q + lunits_insns(q, gsets(len, n), j, n, true, no).len()),
        place(no),
    ensures
        (exists|i: int| base + j <= i < base + len && #[trigger] mem.cls[mem.subj[i] as int] as int == n - 1)
            ==> creach_any(is, c, mem, b3_pc()),
        (forall|i: int| base + j <= i < base + len ==> #[trigger] mem.cls[mem.subj[i] as int] as int != n - 1)
            ==> creach(is, c, mem, q + lunits_insns(q, gsets(len, n), j, n, true, no).len(), base + len),
    decreases len - j,
{
    let gs = gsets(len, n);
    if j >= len {
        super::btlook::lemma_creach_here(is, c, mem);
        assert(lunits_insns(q, gs, j, n, true, no).len() == 0);
        return;
    }
    assert(gs[j] == gset(n));
    let t = super::btsim::lut_insns(q, gset(n), n, true, no);
    let rest = lunits_insns(q + t.len(), gs, j + 1, n, true, no);
    assert(lunits_insns(q, gs, j, n, true, no) == t + rest);
    lemma_at_code_split(is, q, t, rest);
    super::btlook::lemma_lut_len(q, gset(n), n, true, no);
    super::btlook::lemma_lunits_len(q + t.len(), gs, j + 1, n, true, no);
    super::btlook::lemma_lunits_len(q, gs, j, n, true, no);
    assert(gset(n).len() == n);
    assert(!gset(n)[n - 1]);
    super::btlook::lemma_lut(is, c, mem, q, gset(n), n, true, no);
    let x15 = base + j;
    let w = mem.cls[mem.subj[x15] as int] as int;
    if w == n - 1 {
        assert(lbail(c, mem, n, true));
        return;
    }
    assert(!lbail(c, mem, n, true));
    assert(0 <= w < n);
    assert(lpass(c, mem, gset(n)));
    let jk = choose|k: nat| #[trigger] exec_b(is, c, mem, k) matches Some(d) && d.m.pc == q + t.len() && d.m.x[15] == x15 + 1 && kc(d, c)
        && super::btscs::x1_kept(is, c, mem, k);
    let d = exec_b(is, c, mem, jk)->0;
    lemma_wunits(is, d, mem, q + t.len(), len, n, no, base, j + 1);
    if exists|i: int| base + j <= i < base + len && #[trigger] mem.cls[mem.subj[i] as int] as int == n - 1 {
        let i = choose|i: int| base + j <= i < base + len && #[trigger] mem.cls[mem.subj[i] as int] as int == n - 1;
        assert(i != x15);
        assert(base + (j + 1) <= i);
        super::btlook::lemma_creach_any_after(is, c, d, mem, jk, b3_pc());
    }
    if forall|i: int| base + j <= i < base + len ==> #[trigger] mem.cls[mem.subj[i] as int] as int != n - 1 {
        super::btlook::lemma_creach_after(is, c, d, mem, jk, q + t.len() + rest.len(), base + len);
    }
}

/// The wide guard at `g` ([`wguard_insns`]): with fewer than `len` units
/// before the position to `no`; with a unit of the bail class among the
/// `len` before it to the bail exit; else past the guard, the cursor
/// `len` units back.
pub(crate) proof fn lemma_wguard_run(is: Seq<Insn>, c: Bm, mem: BMem, n: int, len: u32, g: int, no: int) -> (r: (nat, Bm))
    requires
        at_code(is, g, wguard_insns(g, len, n, no)),
        c.m.pc == g,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        c.m.x[1] < 0x8000_0000_0000_0000,
        c.m.x[2] <= c.m.x[1],
        mem.cls.len() == 256,
        forall|u: int| 0 <= u < 256 ==> (#[trigger] mem.cls[u] as int) < n,
        2 <= n <= 256,
        1 <= len < 0x1000,
        place(g),
        place(g + wguard_len(len as int, n)),
        place(no),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        kc(r.1, c),
        c.m.x[2] < len ==> r.1.m.pc == no,
        c.m.x[2] >= len && (exists|i: int|
            c.m.x[2] - len <= i < c.m.x[2] && #[trigger] mem.cls[mem.subj[i] as int] as int == n - 1) ==> r.1.m.pc
            == b3_pc(),
        c.m.x[2] >= len && (forall|i: int|
            c.m.x[2] - len <= i < c.m.x[2] ==> #[trigger] mem.cls[mem.subj[i] as int] as int != n - 1) ==> r.1.m.pc
            == g + wguard_len(len as int, n) && r.1.m.x[15] == c.m.x[2] - len,
        // BT-scs-lbg (#2396): x1 kept up to where it goes.
        super::btscs::x1_kept(is, c, mem, r.0),
{
    let x2 = c.m.x[2];
    let m = len as int;
    let gs = gsets(m, n);
    lemma_wguard(g, len, n, no);
    let u = lunits_insns(g + 1, gs, 0, n, true, no);
    let s1 = seq![Insn::SubImm { d: 15, n: 2, imm: len }];
    let s2 = seq![Insn::SubImm { d: 15, n: 2, imm: len }];
    let U = u.len() as int;
    lemma_at_code_split(is, g, s1 + u, s2);
    lemma_at_code_split(is, g, s1, u);
    super::btrun::lemma_at(is, g, s1, 0);
    super::btrun::lemma_at(is, g + 1 + U, s2, 0);
    super::btlook::lemma_s_sub(is, c, mem, len);
    let c1 = exec_b(is, c, mem, 1)->0;
    assert(kc(c1, c));
    super::btlook::lemma_wrap(x2, m);
    if x2 < m {
        // The cursor wraps past the window: the first test goes to `no`.
        assert(c1.m.x[15] == x2 - m + m64());
        assert(gs[0] == gset(n));
        let t = super::btsim::lut_insns(g + 1, gset(n), n, true, no);
        let rest = lunits_insns(g + 1 + t.len(), gs, 1, n, true, no);
        assert(u == t + rest);
        lemma_at_code_split(is, g + 1, t, rest);
        super::btlook::lemma_lut_len(g + 1, gset(n), n, true, no);
        super::btlook::lemma_lunits_len(g + 1 + t.len(), gs, 1, n, true, no);
        assert(gset(n).len() == n);
        super::btlook::lemma_lut(is, c1, mem, g + 1, gset(n), n, true, no);
        assert(!lbail(c1, mem, n, true) && !lpass(c1, mem, gset(n)));
        let j = choose|j: nat| #[trigger] exec_b(is, c1, mem, j) matches Some(d) && d.m.pc == no && d.m.x[15] == c1.m.x[15] && kc(d, c1)
            && super::btscs::x1_kept(is, c1, mem, j);
        let d = exec_b(is, c1, mem, j)->0;
        super::btrun::lemma_then(is, c, c1, d, mem, 1, j);
        super::btscs::lemma_x1_then(is, c, c1, mem, 1, j);
        return ((1 + j) as nat, d);
    }
    assert(c1.m.x[15] == x2 - m);
    lemma_wunits(is, c1, mem, g + 1, m, n, no, x2 - m, 0);
    if exists|i: int| x2 - m <= i < x2 && #[trigger] mem.cls[mem.subj[i] as int] as int == n - 1 {
        let i = choose|i: int| x2 - m <= i < x2 && #[trigger] mem.cls[mem.subj[i] as int] as int == n - 1;
        assert(x2 - m + 0 <= i < x2 - m + m);
        let j = choose|j: nat| #[trigger] exec_b(is, c1, mem, j) matches Some(d) && d.m.pc == b3_pc() && kc(d, c1)
            && super::btscs::x1_kept(is, c1, mem, j);
        let d = exec_b(is, c1, mem, j)->0;
        super::btrun::lemma_then(is, c, c1, d, mem, 1, j);
        super::btscs::lemma_x1_then(is, c, c1, mem, 1, j);
        return ((1 + j) as nat, d);
    }
    assert forall|i: int| x2 - m + 0 <= i < x2 - m + m implies #[trigger] mem.cls[mem.subj[i] as int] as int != n - 1 by {
        assert(x2 - m <= i < x2);
    }
    let j = choose|j: nat| #[trigger] exec_b(is, c1, mem, j) matches Some(d) && d.m.pc == g + 1 + U && d.m.x[15] == x2 && kc(d, c1)
        && super::btscs::x1_kept(is, c1, mem, j);
    let d = exec_b(is, c1, mem, j)->0;
    super::btlook::lemma_s_sub(is, d, mem, len);
    let e = exec_b(is, d, mem, 1)->0;
    super::btrun::lemma_then(is, c1, d, e, mem, j, 1);
    super::btrun::lemma_then(is, c, c1, e, mem, 1, j + 1);
    super::btscs::lemma_x1_more(is, c1, mem, j, d);
    super::btscs::lemma_x1_then(is, c, c1, mem, 1, j + 1);
    assert(kc(e, c));
    ((1 + j + 1) as nat, e)
}

/// A wide guard's lookbehind (`btlook::lemma_look_behind_step` with
/// [`look1_wide`]), from `d4` past its floor check at `q + 4`, the cursor
/// `x15`: to `no` with fewer than `max` units before the position, to the
/// bail exit at a unit at or above 0x80 among them, else the body's unit
/// tests `max` units back, every unit the guard read below 0x80
/// ([`ascii_back`], `btutf::look_reads`).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_behind_wide(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
    d4: Bm,
    x15: int,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        at_body(c, mem, p, l, v, cfg, st, f),
        p.insts@[cfg.pc] is LookStart,
        look1_at(p, cfg.pc),
        cfg.pc + 3 < p.insts@.len(),
        p.insts@[cfg.pc]->LookStart_look.kind is Behind,
        l.bail,
        look1_wide(p, cfg.pc),
        1 <= p.insts@[cfg.pc]->LookStart_look.kind->Behind_max < 0x1000,
        exec_b(is, c, mem, 4) == Some(d4),
        kc(d4, c),
        d4.m.pc == c.m.pc + 4,
        at_code(
            is,
            c.m.pc + 4,
            wguard_insns(
                c.m.pc + 4,
                p.insts@[cfg.pc]->LookStart_look.kind->Behind_max,
                l.ncl,
                super::btlook::look_no(p, l, cfg.pc),
            ),
        ),
        place(c.m.pc + 4 + wguard_len(p.insts@[cfg.pc]->LookStart_look.kind->Behind_max as int, l.ncl)),
        place(super::btlook::look_no(p, l, cfg.pc)),
        x15 == if cfg.pos >= p.insts@[cfg.pc]->LookStart_look.kind->Behind_max {
            cfg.pos - p.insts@[cfg.pc]->LookStart_look.kind->Behind_max
        } else {
            cfg.pos - p.insts@[cfg.pc]->LookStart_look.kind->Behind_max + m64()
        },
        v.floor <= x15,
        look1_holds(p, v, cfg.pc, cfg.pos) == ((local_item_spec(p, v.s, x15, p.insts@[cfg.pc + 1]) is Some)
            != p.insts@[cfg.pc]->LookStart_look.negated),
        cfg.pos < p.insts@[cfg.pc]->LookStart_look.kind->Behind_max ==> local_item_spec(
            p,
            v.s,
            x15,
            p.insts@[cfg.pc + 1],
        ) is None,
    ensures
        way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
{
    let k = cfg.pc;
    let q = c.m.pc;
    let pos = cfg.pos;
    let look = p.insts@[k]->LookStart_look;
    let max = look.kind->Behind_max;
    let m = max as int;
    let no = super::btlook::look_no(p, l, k);
    let s = v.s;
    assert(d4.m.x[2] == pos && d4.m.x[1] == s.len() && regs_ok(d4.m));
    let (jg, d5) = lemma_wguard_run(is, d4, mem, l.ncl, max, q + 4, no);
    super::btrun::lemma_then(is, c, d4, d5, mem, 4, jg);
    assert(kc(d5, c));
    if pos < m {
        assert(d5.m.pc == no);
        super::btlook::lemma_creach_here(is, d5, mem);
        let w = super::btlook::lemma_look_land(is, mem, p, l, v, c, cfg, st, f, 4 + jg, d5, no);
        super::btutf::lemma_reads_look1(p, v, cfg, st, f);
        return w;
    }
    if exists|i: int| pos - m <= i < pos && #[trigger] mem.cls[mem.subj[i] as int] as int == l.ncl - 1 {
        assert(d5.m.pc == b3_pc());
        assert(d5.blk == c.blk);
        return Way { j: 4 + jg, e: d5, nx: Nx::B3 };
    }
    assert(d5.m.pc == q + 4 + wguard_len(m, l.ncl) && d5.m.x[15] == x15);
    assert(ascii_back(s, pos, m)) by {
        assert forall|j: int| pos - m <= j < pos implies 0 <= j < s.len() && (#[trigger] s[j]) < 0x80 by {
            let uu = mem.subj[j] as int;
            assert(0 <= uu < 256);
            assert(!in_b(l, uu));
        }
    }
    lemma_wguard(q + 4, max, l.ncl, no);
    assert(super::btlook::look_behind(look) == Some(max));
    super::btlook::lemma_look_at_len(q, look, no, l.ncl, l.bail, true);
    assert(look_at_insns(q, Some(max), no, l.ncl, l.bail, true).len() == 4 + wguard_len(m, l.ncl));
    // With the bail class a lookbehind's body is not `.` (BT-look1-dot,
    // #2377), so what it reads is its `item_reads`.
    lemma_not_dot(is, p, l, k);
    super::btlook::lemma_look_body(is, mem, p, l, v, c, cfg, st, f, 4 + jg, d5, x15)
}

/// With the bail class, a one-step lookbehind's body at `k + 1` is not
/// `.` (`btsim::inst_ok`; BT-look1-dot, #2377, takes `.` only in a
/// lookahead).
proof fn lemma_not_dot(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int)
    requires
        bt_code(is, p, l),
        0 <= k < p.insts@.len(),
        look1_at(p, k),
        p.insts@[k] is LookStart,
        p.insts@[k]->LookStart_look.kind is Behind,
        l.bail,
    ensures
        !(p.insts@[k + 1] is Any) && !(p.insts@[k + 1] is AnyNotNewline),
{
    assert(super::btsim::inst_ok(p, l, k));
    reveal(super::btsim::inst_ok);
}

/// The wide guard's units before `pos`, at most `f`, are below 0x80 in
/// the window cut at `f` too (`btcut::lemma_look1_cut`).
pub(crate) proof fn lemma_ascii_back_cut(s: Seq<u8>, f: int, pos: int, m: int)
    requires
        0 <= f <= s.len(),
        pos <= f,
        ascii_back(s, pos, m),
    ensures
        ascii_back(s.subrange(0, f), pos, m),
{
    let c = s.subrange(0, f);
    if m <= 0 || pos < m {
        // No unit back (`m` is at most 0), or the first is before the
        // subject, which `ascii_back` excludes.
        if m > 0 {
            assert(s[pos - m] < 0x80);
        }
        assert(ascii_back(c, pos, m));
    } else {
        assert(ascii_back(c, pos, m)) by {
            assert forall|j: int| pos - m <= j < pos implies 0 <= j < c.len() && (#[trigger] c[j]) < 0x80 by {
                assert(s[j] < 0x80);
                assert(0 <= j < f);
                assert(c[j] == s[j]);
            }
        }
    }
}

// ---- The bridge to UTF mode ----

/// The VM's walk back in UTF mode over the `m` units before `pos`
/// ([`back_from`]): with fewer than `m` units above the floor it takes
/// fewer than `m` characters; with all `m` below 0x80 it lands `m` units
/// back with `m` characters, whatever the body (`spec::lemma_back_ascii`).
pub(crate) proof fn lemma_look1_wide_ascii(p: Program<u8>, v: AttemptView<u8>, pos: int, m: int)
    requires
        0 <= v.floor <= pos <= v.s.len(),
        0 <= m,
    ensures
        pos - v.floor < m ==> back_from(p, v, pos, m).1 < m,
        v.floor + m <= pos && ascii_back(v.s, pos, m) ==> back_from(p, v, pos, m) == (pos - m, m),
{
    let inv = p.compile_options & crate::options::MATCH_INVALID_UTF != 0;
    crate::vm::spec::lemma_back_short(v.s, v.floor, pos, 0, m, inv);
    if v.floor + m <= pos && ascii_back(v.s, pos, m) {
        assert forall|j: int| pos - m <= j < pos implies (#[trigger] v.s[j]).spec_value() < 0x80 by {
            assert(v.s[j] < 0x80);
        }
        crate::vm::spec::lemma_back_ascii(v.s, v.floor, pos, 0, m, inv);
    }
}

// ---- The certificate (JS1, JS2) ----

/// The wide guard's facts from [`bd`]: a body's at each subtraction,
/// the unit tests' between ([`lunits_f`]).
pub(crate) open spec fn wguard_f(len: int, n: int, bb: bool) -> Seq<Facts> {
    seq![bd()] + lunits_f(gsets(len, n), 0, n, bb) + seq![bd()]
}

/// [`wguard_f`]'s length is [`wguard_insns`]'.
pub(crate) proof fn lemma_wguard_f_len(g: int, len: u32, n: int, no: int)
    requires
        1 <= n,
    ensures
        wguard_f(len as int, n, true).len() == wguard_len(len as int, n),
        wguard_f(len as int, n, true)[0] == bd(),
{
    lemma_wguard(g, len, n, no);
    super::btcert::lemma_lunits_f_len(g + 1, gsets(len as int, n), 0, n, true, no);
}

/// The wide guard at `g` with [`wguard_f`]'s facts is certified, given a
/// head with [`hd`] at `no` past it and a body's facts after it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_wguard_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, g: int, len: u32, no: int)
    requires
        lctx(is, fs, sh, l),
        l.bail,
        len < 0x1000,
        0 <= g,
        at_code(is, g, wguard_insns(g, len, l.ncl, no)),
        at_f(fs, g, wguard_f(len as int, l.ncl, l.bail)),
        g + wguard_len(len as int, l.ncl) < fs.len(),
        sub(fs[g + wguard_len(len as int, l.ncl)], bd()),
        g + wguard_len(len as int, l.ncl) <= no < fs.len(),
        fs[no] == hd(),
    ensures
        forall|x: int| g <= x < g + wguard_len(len as int, l.ncl) ==> #[trigger] lok(is, fs, sh, x),
{
    let n = l.ncl;
    let gs = gsets(len as int, n);
    lemma_wguard(g, len, n, no);
    lemma_wguard_f_len(g, len, n, no);
    let u = lunits_insns(g + 1, gs, 0, n, true, no);
    let uf = lunits_f(gs, 0, n, true);
    let s1 = seq![Insn::SubImm { d: 15, n: 2, imm: len }];
    let s2 = seq![Insn::SubImm { d: 15, n: 2, imm: len }];
    let U = u.len() as int;
    super::btcert::lemma_lunits_f_len(g + 1, gs, 0, n, true, no);
    assert(uf.len() == U);
    lemma_at_code_split(is, g, s1 + u, s2);
    lemma_at_code_split(is, g, s1, u);
    super::btcert::lemma_at_f_split(fs, g, seq![bd()] + uf, seq![bd()]);
    super::btcert::lemma_at_f_split(fs, g, seq![bd()], uf);
    assert(fs[g + 0] == seq![bd()][0]);
    assert(fs[g + 1 + U + 0] == seq![bd()][0]);
    if len > 0 {
        super::btcert::lemma_lunits_first(gs, 0, n, true);
        assert(fs[g + 1 + 0] == uf[0]);
    }
    super::btcert::lemma_lunits(is, fs, sh, l, g + 1, gs, 0, no);
    assert(is[g + 0] == s1[0]);
    assert(is[g + 1 + U + 0] == s2[0]);
    assert(lok(is, fs, sh, g));
    assert(lok(is, fs, sh, g + 1 + U));
    assert forall|x: int| g <= x < g + wguard_len(len as int, l.ncl) implies #[trigger] lok(is, fs, sh, x) by {
        if x == g {
        } else if x < g + 1 + U {
        } else {
            assert(x == g + 1 + U);
        }
    }
}

// ---- The flags rule ----

/// The wide guard keeps the flags rule: it is the body's unit tests'
/// form between two subtractions.
pub(crate) proof fn lemma_wguard_flags(is: Seq<Insn>, g: int, len: u32, n: int, no: int)
    requires
        super::btemit::flags::bx(is),
        0 <= n,
        at_code(is, g, wguard_insns(g, len, n, no)),
        super::emit::flags::lab(is, no),
    ensures
        super::op::aflags_in(is, g, g + wguard_insns(g, len, n, no).len()),
{
    let gs = gsets(len as int, n);
    lemma_wguard(g, len, n, no);
    let a = wguard_insns(g, len, n, no);
    let u = lunits_insns(g + 1, gs, 0, n, true, no);
    let s1 = seq![Insn::SubImm { d: 15, n: 2, imm: len }];
    let s2 = seq![Insn::SubImm { d: 15, n: 2, imm: len }];
    assert(a == s1 + u + s2);
    super::emit::flags::lemma_at_sub(is, g, a, 0, s1);
    super::emit::flags::lemma_at_sub(is, g, a, 1, u);
    super::emit::flags::lemma_at_sub(is, g, a, 1 + u.len() as int, s2);
    super::btemit::flags::lemma_lunits(is, g + 1, gs, 0, n, true, no);
    super::emit::flags::lemma_at(is, g, s1, g);
    super::emit::flags::lemma_at(is, g + 1 + u.len(), s2, g + 1 + u.len());
    assert forall|x: int| g <= x < g + a.len() implies #[trigger] super::op::aflag_at(is, x) by {
        if x == g {
        } else if x < g + 1 + u.len() {
        } else {
            assert(x == g + 1 + u.len());
        }
    }
}

// ---- What a pattern puts in the words (JS7) ----

/// The wide guard's words are lowered: the length in its two
/// subtractions (an immediate JS7 leaves free, as the narrow guard's), and unit tests.
pub(crate) proof fn lemma_wguard_lowered(g: int, len: u32, n: int, no: int, c: super::btenc::Ctx)
    requires
        1 <= n <= c.classes,
        n <= 256,
    ensures
        super::btlowered::lowered(wguard_insns(g, len, n, no), c),
{
    let gs = gsets(len as int, n);
    lemma_wguard(g, len, n, no);
    let s1 = seq![Insn::SubImm { d: 15, n: 2, imm: len }];
    let u = lunits_insns(g + 1, gs, 0, n, true, no);
    assert(super::btlowered::lowered(s1, c));
    super::btlowered::lemma_lunits(g + 1, gs, 0, n, true, no, c);
    super::btlowered::lemma_cat(s1, u, c);
    super::btlowered::lemma_cat(s1 + u, s1, c);
}

} // verus!
