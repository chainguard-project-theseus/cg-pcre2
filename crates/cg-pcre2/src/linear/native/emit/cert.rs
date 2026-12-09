//! JS1 and JS2 for the emitter's code, proved: the facts the checker's
//! certificate needs (`check::cert`) at each instruction, as a function of
//! the program's layout ([`prog_f`]), and the proof that
//! they certify the code `emit::emit` builds, for every program. Each
//! template starts with constant facts (the head's, [`hd`]; the step's,
//! [`dd`]; the return's, [`rr`]; a vector scan's tail's, [`vt`]), and the
//! facts within it follow from its instructions one by one. Every constant
//! takes a frame: `fg` adds `x12 <= x2` and `fk` adds `x13` counted and
//! above zero, the tries' facts a find program's code carries through its
//! scan and blocks (`super::find`); anchored code's frame is empty.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::check::{Cond, Facts, Insn, entry_facts, ok_insn, sub, succ_ok, transfer};
#[cfg(verus_keep_ghost)]
use super::super::sim::{at_code, lemma_rel19, lemma_rel26, rel19, rel26};

verus! {

/// The facts at a block's head, its scalar loop's and vector loop's heads
/// and its end code: the subject's base, the position within the subject,
/// and the frame's tries facts.
pub(crate) open spec fn hd(fg: bool, fk: bool) -> Facts {
    Facts {
        base: true,
        lt: false,
        le: true,
        nz: false,
        t10: false,
        t11: false,
        b9: false,
        b10: false,
        b11: false,
        fc: false,
        r16: false,
        d10: false,
        f16: false,
        c64: false,
        inc: false,
        g12: fg,
        k13: fk,
        nz13: fk,
        paid: false,
        fresh: false,
    }
}

/// The facts at a dispatch and the code it goes to: also the position
/// before the subject's end, and the unit's class in w9.
pub(crate) open spec fn dd(fg: bool, fk: bool) -> Facts {
    Facts { lt: true, b9: true, ..hd(fg, fk) }
}

/// The facts at the return code: the position within the subject.
pub(crate) open spec fn rr() -> Facts {
    Facts { base: false, ..hd(false, false) }
}

/// The facts at a vector scan's tail: 16 units left.
pub(crate) open spec fn vt(fg: bool, fk: bool) -> Facts {
    Facts { r16: true, ..hd(fg, fk) }
}

/// The checker's conditions at `pc`: what its instruction needs, and what
/// each of its edges keeps (`check::cert`'s).
pub(crate) open spec fn lok(is: Seq<Insn>, fs: Seq<Facts>, pc: int) -> bool {
    ok_insn(fs[pc], is[pc]) && succ_ok(is, fs, pc)
}

/// `fs` holds the facts `ft` from `q`.
pub(crate) open spec fn at_f(fs: Seq<Facts>, q: int, ft: Seq<Facts>) -> bool {
    &&& 0 <= q
    &&& q + ft.len() <= fs.len()
    &&& forall|j: int| 0 <= j < ft.len() ==> #[trigger] fs[q + j] == ft[j]
}

/// `t`'s instructions fall through, need nothing of `f` and keep it.
#[verifier::opaque]
pub(crate) open spec fn keeps(t: Seq<Insn>, f: Facts) -> bool {
    forall|j: int|
        0 <= j < t.len() ==> {
            let i = #[trigger] t[j];
            &&& !(i is B || i is BCond || i is CbX2 || i is CbW || i is CbX || i is Ret)
            &&& ok_insn(f, i)
            &&& sub(f, transfer(f, i, false))
        }
}

/// A run of instructions that keep facts `f`, with `f` at each, is
/// certified, given the facts after it.
pub(crate) proof fn lemma_uniform(is: Seq<Insn>, fs: Seq<Facts>, q: int, t: Seq<Insn>, f: Facts)
    requires
        fs.len() == is.len(),
        at_code(is, q, t),
        at_f(fs, q, Seq::new(t.len(), |j: int| f)),
        keeps(t, f),
        f.le,
        q + t.len() < is.len(),
        sub(fs[q + t.len()], f),
    ensures
        forall|pc: int| q <= pc < q + t.len() ==> #[trigger] lok(is, fs, pc),
{
    reveal(keeps);
    assert forall|pc: int| q <= pc < q + t.len() implies #[trigger] lok(is, fs, pc) by {
        let j = pc - q;
        assert(is[q + j] == t[j]);
        assert(fs[q + j] == f);
        if j + 1 < t.len() {
            assert(fs[q + (j + 1)] == f);
        }
    }
}


/// Facts the templates inside a step or an end start with: the base, the
/// position within the subject and, optionally, before its end and the
/// class in w9; nothing else.
pub(crate) open spec fn framed(s: Facts, fg: bool, fk: bool) -> bool {
    &&& s.base && s.le
    &&& !s.nz && !s.t10 && !s.t11 && !s.b10 && !s.b11 && !s.fc && !s.r16 && !s.d10 && !s.f16 && !s.c64
    &&& !s.inc && s.g12 == fg && s.k13 == fk && s.nz13 == fk && !s.paid && !s.fresh
}

/// A block head's facts: `cmp x2, x1; b.hs end; ldrb w9, [x0, x2]; ldrb
/// w9, [x5, x9]` from [`hd`].
pub(crate) open spec fn head_f(fg: bool, fk: bool) -> Seq<Facts> {
    seq![hd(fg, fk), Facts { fc: true, ..hd(fg, fk) }, Facts { fc: true, lt: true, ..hd(fg, fk) }, Facts { fc: true, lt: true, b9: true, ..hd(fg, fk) }]
}

/// A block's head is certified, given the end's facts and the facts after it.
pub(crate) proof fn lemma_head(is: Seq<Insn>, fs: Seq<Facts>, q: int, end: int, fg: bool, fk: bool)
    requires
        fs.len() == is.len() <= 0x8000,
        at_code(is, q, super::super::sim::head_insns(q, end)),
        at_f(fs, q, head_f(fg, fk)),
        q + 4 < is.len(),
        q + 1 < end < is.len(),
        sub(fs[end], hd(fg, fk)),
        sub(fs[q + 4], dd(fg, fk)),
    ensures
        forall|pc: int| q <= pc < q + 4 ==> #[trigger] lok(is, fs, pc),
{
    lemma_rel19(q + 1, end);
    assert(is[q + 0] == super::super::sim::head_insns(q, end)[0] && fs[q + 0] == head_f(fg, fk)[0]);
    assert(is[q + 1] == super::super::sim::head_insns(q, end)[1] && fs[q + 1] == head_f(fg, fk)[1]);
    assert(is[q + 2] == super::super::sim::head_insns(q, end)[2] && fs[q + 2] == head_f(fg, fk)[2]);
    assert(is[q + 3] == super::super::sim::head_insns(q, end)[3] && fs[q + 3] == head_f(fg, fk)[3]);
    assert(lok(is, fs, q));
    assert(lok(is, fs, q + 1));
    assert(lok(is, fs, q + 2));
    assert(lok(is, fs, q + 3));
}

/// The facts after `add x2, x2, #1` from [`dd`]: the position moved on.
pub(crate) open spec fn moved_f(fg: bool, fk: bool) -> Facts {
    Facts { le: true, nz: true, inc: true, b9: true, ..hd(fg, fk) }
}

/// The run's loop back (`add x2, x2, #1; b h`) is certified, `h` before it.
pub(crate) proof fn lemma_next(is: Seq<Insn>, fs: Seq<Facts>, q: int, h: int, fg: bool, fk: bool)
    requires
        fs.len() == is.len() <= 0x8000,
        at_code(is, q, super::super::sim::next_insns(q, h)),
        at_f(fs, q, seq![dd(fg, fk), moved_f(fg, fk)]),
        0 <= h <= q,
        fs[h] == hd(fg, fk),
    ensures
        forall|pc: int| q <= pc < q + 2 ==> #[trigger] lok(is, fs, pc),
{
    lemma_rel26(q + 1, h);
    assert(is[q + 0] == (Insn::AddX2) && fs[q + 0] == dd(fg, fk));
    assert(is[q + 1] == (Insn::B { imm: rel26(q + 1, h) }) && fs[q + 1] == moved_f(fg, fk));
    assert(lok(is, fs, q));
    assert(lok(is, fs, q + 1));
}

/// One `b to` with facts `f` is certified, given the target's.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_b_to(is: Seq<Insn>, fs: Seq<Facts>, q: int, to: int, f: Facts)
    requires
        fs.len() == is.len() <= 0x8000,
        0 <= q < is.len(),
        is[q] == (Insn::B { imm: rel26(q, to) }),
        fs[q] == f,
        f.le,
        0 <= to < is.len(),
        sub(fs[to], f),
        to <= q && !super::super::check::exit(is, to) ==> f.inc && !fs[to].inc,
    ensures
        lok(is, fs, q),
{
    lemma_rel26(q, to);
    assert(super::super::check::target(q, is[q]) == to);
    assert(succ_ok(is, fs, q));
}

/// The return at `ret`, for code that ends at `m`: facts no more than a
/// head's, and a return at once or past the code, so that no branch to it
/// is a loop's.
#[verifier::opaque]
pub(crate) open spec fn rok(is: Seq<Insn>, fs: Seq<Facts>, ret: int, m: int, fg: bool, fk: bool) -> bool {
    &&& 0 <= ret < is.len()
    &&& sub(fs[ret], hd(fg, fk))
    &&& super::super::check::exit(is, ret) || m <= ret
}

/// [`rok`] for code that ends before `m`.
pub(crate) proof fn lemma_rok_le(is: Seq<Insn>, fs: Seq<Facts>, ret: int, m: int, k: int, fg: bool, fk: bool)
    requires
        rok(is, fs, ret, m, fg, fk),
        k <= m,
    ensures
        rok(is, fs, ret, k, fg, fk),
{
    reveal(rok);
}

/// The return code at 2 ends the code's runs: `mov x0, x6; ret`.
pub(crate) proof fn lemma_exit_ret(is: Seq<Insn>)
    requires
        at_code(is, 2, super::super::sim::ret_insns()),
    ensures
        super::super::check::exit(is, 2),
{
    assert(is[2int + 0] == super::super::sim::ret_insns()[0]);
    assert(is[2int + 1] == super::super::sim::ret_insns()[1]);
}

/// `^`'s facts from `s`.
pub(crate) open spec fn start_f(s: Facts) -> Seq<Facts> {
    seq![s]
}

/// `\z`'s facts from `s`.
pub(crate) open spec fn end_f(s: Facts) -> Seq<Facts> {
    seq![s, Facts { fc: true, ..s }]
}

/// Multiline `^`'s facts from `s`.
pub(crate) open spec fn sline_f(s: Facts) -> Seq<Facts> {
    seq![
        s,
        Facts { nz: true, ..s },
        Facts { nz: true, t10: true, ..s },
        Facts { nz: true, b10: true, ..s },
        Facts { nz: true, b10: true, ..s },
    ]
}

/// Multiline `$`'s facts from `s`.
pub(crate) open spec fn eline_f(s: Facts) -> Seq<Facts> {
    seq![
        s,
        Facts { fc: true, ..s },
        Facts { fc: true, lt: true, ..s },
        Facts { fc: true, lt: true, b10: true, ..s },
        Facts { lt: true, b10: true, ..s },
    ]
}

/// `\b`'s and `\B`'s first part's facts from `s`.
pub(crate) open spec fn wbefore_f(s: Facts) -> Seq<Facts> {
    seq![
        s,
        Facts { b10: true, c64: true, ..s },
        Facts { b10: true, c64: true, nz: true, ..s },
        Facts { t10: true, nz: true, ..s },
        Facts { b10: true, nz: true, ..s },
    ]
}

/// `\b`'s and `\B`'s second part's facts from `s`.
pub(crate) open spec fn wafter_f(s: Facts) -> Seq<Facts> {
    seq![
        s,
        Facts { b11: true, ..s },
        Facts { b11: true, fc: true, ..s },
        Facts { b11: true, fc: true, lt: true, ..s },
        Facts { b11: true, fc: true, lt: true, ..s },
    ]
}

/// `\b`'s and `\B`'s compare's facts from `s`.
pub(crate) open spec fn wcmp_f(lk: u8, s: Facts) -> Seq<Facts> {
    Seq::new(super::super::sim::wcmp_insns(0, lk, 0).len(), |j: int| s)
}

/// A look's part at `q`, `t` with facts `ft` from `s`, branching to `fail`:
/// certified, given the facts after it and at `fail`.
pub(crate) open spec fn part_pre(is: Seq<Insn>, fs: Seq<Facts>, q: int, t: Seq<Insn>, ft: Seq<Facts>, s: Facts, fail: int, fg: bool, fk: bool) -> bool {
    &&& fs.len() == is.len() <= 0x8000
    &&& at_code(is, q, t)
    &&& at_f(fs, q, ft)
    &&& framed(s, fg, fk)
    &&& q + t.len() < is.len()
    &&& sub(fs[q + t.len()], s)
    &&& 0 <= fail < is.len()
    &&& sub(fs[fail], s)
    &&& super::super::check::exit(is, fail) || fail >= q + t.len()
    &&& -0x4_0000 <= fail - q < 0x4_0000
}

/// `^` is certified.
pub(crate) proof fn lemma_start(is: Seq<Insn>, fs: Seq<Facts>, q: int, fail: int, s: Facts, fg: bool, fk: bool)
    requires
        part_pre(is, fs, q, super::super::sim::start_insns(q, fail), start_f(s), s, fail, fg, fk),
    ensures
        forall|pc: int| q <= pc < q + 1 ==> #[trigger] lok(is, fs, pc),
{
    lemma_rel19(q, fail);
    assert(is[q + 0] == super::super::sim::start_insns(q, fail)[0] && fs[q + 0] == s);
    assert(lok(is, fs, q));
}

/// `\z` is certified.
pub(crate) proof fn lemma_end(is: Seq<Insn>, fs: Seq<Facts>, q: int, fail: int, s: Facts, fg: bool, fk: bool)
    requires
        part_pre(is, fs, q, super::super::sim::end_insns(q, fail), end_f(s), s, fail, fg, fk),
    ensures
        forall|pc: int| q <= pc < q + 2 ==> #[trigger] lok(is, fs, pc),
{
    lemma_rel19(q + 1, fail);
    let t = super::super::sim::end_insns(q, fail);
    assert(is[q + 0] == t[0] && fs[q + 0] == end_f(s)[0]);
    assert(is[q + 1] == t[1] && fs[q + 1] == end_f(s)[1]);
    assert(lok(is, fs, q));
    assert(lok(is, fs, q + 1));
}

/// Multiline `^` is certified.
pub(crate) proof fn lemma_sline(is: Seq<Insn>, fs: Seq<Facts>, q: int, nl: u8, fail: int, s: Facts, fg: bool, fk: bool)
    requires
        part_pre(is, fs, q, super::super::sim::sline_insns(q, nl, fail), sline_f(s), s, fail, fg, fk),
    ensures
        forall|pc: int| q <= pc < q + 5 ==> #[trigger] lok(is, fs, pc),
{
    lemma_rel19(q, q + 5);
    lemma_rel19(q + 4, fail);
    let t = super::super::sim::sline_insns(q, nl, fail);
    let ft = sline_f(s);
    assert forall|j: int| 0 <= j < 5 implies is[q + j] == t[j] && fs[q + j] == ft[j] by {}
    assert(lok(is, fs, q));
    assert(lok(is, fs, q + 1));
    assert(lok(is, fs, q + 2));
    assert(lok(is, fs, q + 3));
    assert(lok(is, fs, q + 4));
}

/// Multiline `$` is certified.
pub(crate) proof fn lemma_eline(is: Seq<Insn>, fs: Seq<Facts>, q: int, nl: u8, fail: int, s: Facts, fg: bool, fk: bool)
    requires
        part_pre(is, fs, q, super::super::sim::eline_insns(q, nl, fail), eline_f(s), s, fail, fg, fk),
    ensures
        forall|pc: int| q <= pc < q + 5 ==> #[trigger] lok(is, fs, pc),
{
    lemma_rel19(q + 1, q + 5);
    lemma_rel19(q + 4, fail);
    let t = super::super::sim::eline_insns(q, nl, fail);
    let ft = eline_f(s);
    assert forall|j: int| 0 <= j < 5 implies is[q + j] == t[j] && fs[q + j] == ft[j] by {}
    assert(lok(is, fs, q));
    assert(lok(is, fs, q + 1));
    assert(lok(is, fs, q + 2));
    assert(lok(is, fs, q + 3));
    assert(lok(is, fs, q + 4));
}

/// `\b`'s and `\B`'s first part is certified (it goes on at `q + 5`).
pub(crate) proof fn lemma_wbefore(is: Seq<Insn>, fs: Seq<Facts>, q: int, s: Facts, fg: bool, fk: bool)
    requires
        part_pre(is, fs, q, super::super::sim::wbefore_insns(q), wbefore_f(s), s, q + 5, fg, fk),
    ensures
        forall|pc: int| q <= pc < q + 5 ==> #[trigger] lok(is, fs, pc),
{
    lemma_rel19(q + 1, q + 5);
    let t = super::super::sim::wbefore_insns(q);
    let ft = wbefore_f(s);
    assert forall|j: int| 0 <= j < 5 implies is[q + j] == t[j] && fs[q + j] == ft[j] by {}
    assert(lok(is, fs, q));
    assert(lok(is, fs, q + 1));
    assert(lok(is, fs, q + 2));
    assert(lok(is, fs, q + 3));
    assert(lok(is, fs, q + 4));
}

/// `\b`'s and `\B`'s second part is certified (it goes on at `q + 5`).
pub(crate) proof fn lemma_wafter(is: Seq<Insn>, fs: Seq<Facts>, q: int, s: Facts, fg: bool, fk: bool)
    requires
        part_pre(is, fs, q, super::super::sim::wafter_insns(q), wafter_f(s), s, q + 5, fg, fk),
    ensures
        forall|pc: int| q <= pc < q + 5 ==> #[trigger] lok(is, fs, pc),
{
    lemma_rel19(q + 2, q + 5);
    let t = super::super::sim::wafter_insns(q);
    let ft = wafter_f(s);
    assert forall|j: int| 0 <= j < 5 implies is[q + j] == t[j] && fs[q + j] == ft[j] by {}
    assert(lok(is, fs, q));
    assert(lok(is, fs, q + 1));
    assert(lok(is, fs, q + 2));
    assert(lok(is, fs, q + 3));
    assert(lok(is, fs, q + 4));
}

/// `\b`'s and `\B`'s compare is certified.
pub(crate) proof fn lemma_wcmp(is: Seq<Insn>, fs: Seq<Facts>, q: int, lk: u8, fail: int, s: Facts, fg: bool, fk: bool)
    requires
        part_pre(is, fs, q, super::super::sim::wcmp_insns(q, lk, fail), wcmp_f(lk, s), s, fail, fg, fk),
    ensures
        forall|pc: int| q <= pc < q + super::super::sim::wcmp_insns(q, lk, fail).len() ==> #[trigger] lok(is, fs, pc),
{
    let t = super::super::sim::wcmp_insns(q, lk, fail);
    lemma_rel19(q + 1, fail);
    lemma_rel19(q + 2, fail);
    assert(t.len() == super::super::sim::wcmp_insns(0, lk, 0).len());
    assert forall|j: int| 0 <= j < t.len() implies is[q + j] == t[j] && fs[q + j] == s by {
        assert(wcmp_f(lk, s)[j] == s);
    }
    let a = seq![Insn::CmpW10W11];
    let b = if lk & 16 != 0 { seq![Insn::BCond { cond: Cond::Eq, imm: rel19(q + 1, fail) }] } else { seq![] };
    let c = if lk & 32 != 0 { seq![Insn::BCond { cond: Cond::Ne, imm: rel19(q + 1 + b.len(), fail) }] } else { seq![] };
    assert(t == a + b + c);
    assert(t[0] == (Insn::CmpW10W11));
    assert(is[q + 0] == t[0]);
    if b.len() > 0 {
        assert(t[1] == b[0]);
        assert(is[q + 1] == t[1]);
    }
    if c.len() > 0 {
        assert(t[1 + b.len() as int] == c[0]);
        assert(is[q + 1 + b.len() as int] == t[1 + b.len() as int]);
    }
    if t.len() > 1 {
        assert(fs[q + 1] == s);
    }
    if t.len() > 2 {
        assert(fs[q + 2] == s);
    }
    assert(lok(is, fs, q));
    if t.len() > 1 {
        assert(lok(is, fs, q + 1));
    }
    if t.len() > 2 {
        assert(lok(is, fs, q + 2));
    }
}


/// Facts held at `q` split as their parts are.
pub(crate) proof fn lemma_at_f_split(fs: Seq<Facts>, q: int, a: Seq<Facts>, b: Seq<Facts>)
    requires
        at_f(fs, q, a + b),
    ensures
        at_f(fs, q, a),
        at_f(fs, q + a.len(), b),
{
    assert forall|j: int| 0 <= j < a.len() implies #[trigger] fs[q + j] == a[j] by {
        assert((a + b)[j] == a[j]);
    }
    assert forall|j: int| 0 <= j < b.len() implies #[trigger] fs[q + a.len() + j] == b[j] by {
        assert((a + b)[a.len() + j] == b[j]);
        assert(fs[q + (a.len() + j)] == (a + b)[a.len() + j]);
    }
}

/// The word looks' facts from `s`.
pub(crate) open spec fn word_f(lk: u8, s: Facts) -> Seq<Facts> {
    wbefore_f(s) + wafter_f(s) + wcmp_f(lk, s)
}

/// The facts of an empty part, or of `t`.
pub(crate) open spec fn fpart(has: bool, t: Seq<Facts>) -> Seq<Facts> {
    if has {
        t
    } else {
        seq![]
    }
}

/// The looks' facts from `s`, as `sim::looks_insns` lays them out.
pub(crate) open spec fn looks_f(lk: u8, s: Facts) -> Seq<Facts> {
    fpart(lk & 1 != 0, start_f(s)) + fpart(lk & 2 != 0, end_f(s)) + fpart(lk & 4 != 0, sline_f(s)) + fpart(lk & 8 != 0, eline_f(s))
        + fpart(lk & 48 != 0, word_f(lk, s))
}

/// The word looks are certified.
proof fn lemma_word(is: Seq<Insn>, fs: Seq<Facts>, q: int, lk: u8, fail: int, s: Facts, fg: bool, fk: bool)
    requires
        part_pre(is, fs, q, super::super::sim::word_insns(q, lk, fail), word_f(lk, s), s, fail, fg, fk),
    ensures
        forall|pc: int| q <= pc < q + super::super::sim::word_insns(q, lk, fail).len() ==> #[trigger] lok(is, fs, pc),
{
    let wb = super::super::sim::wbefore_insns(q);
    let wa = super::super::sim::wafter_insns(q + 5);
    let wc = super::super::sim::wcmp_insns(q + 10, lk, fail);
    super::super::sim::lemma_at_code_split(is, q, wb + wa, wc);
    super::super::sim::lemma_at_code_split(is, q, wb, wa);
    lemma_at_f_split(fs, q, wbefore_f(s) + wafter_f(s), wcmp_f(lk, s));
    lemma_at_f_split(fs, q, wbefore_f(s), wafter_f(s));
    assert(wc.len() == super::super::sim::wcmp_insns(0, lk, 0).len());
    assert(fs[q + 5 + 0] == wafter_f(s)[0]);
    assert(fs[q + 10 + 0] == wcmp_f(lk, s)[0]);
    lemma_wbefore(is, fs, q, s, fg, fk);
    lemma_wafter(is, fs, q + 5, s, fg, fk);
    lemma_wcmp(is, fs, q + 10, lk, fail, s, fg, fk);
}

/// The looks are certified, given the facts after them and at `fail`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_looks(is: Seq<Insn>, fs: Seq<Facts>, lk: u8, nl: u8, q: int, fail: int, s: Facts, fg: bool, fk: bool)
    requires
        part_pre(is, fs, q, super::super::sim::looks_insns(lk, nl, q, fail), looks_f(lk, s), s, fail, fg, fk),
        -0x3_F000 <= fail - q < 0x3_F000,
    ensures
        forall|pc: int| q <= pc < q + super::super::sim::looks_insns(lk, nl, q, fail).len() ==> #[trigger] lok(is, fs, pc),
{
    lemma_looks_split(is, fs, lk, nl, q, fail, s, fg, fk);
    lemma_looks_lo(is, fs, lk, nl, q, fail, s, fg, fk);
    lemma_looks_hi(is, fs, lk, nl, q, fail, s, fg, fk);
}

/// The looks' first two parts (`^`, `\z`) are certified.
#[verifier::spinoff_prover]
proof fn lemma_looks_lo(is: Seq<Insn>, fs: Seq<Facts>, lk: u8, nl: u8, q: int, fail: int, s: Facts, fg: bool, fk: bool)
    requires
        part_pre(is, fs, q, super::super::sim::looks_insns(lk, nl, q, fail), looks_f(lk, s), s, fail, fg, fk),
        -0x3_F000 <= fail - q < 0x3_F000,
    ensures
        forall|pc: int| q <= pc < q + part(lk & 1 != 0, start_insns(q, fail)).len() + part(lk & 2 != 0, end_insns(q + part(lk & 1 != 0, start_insns(q, fail)).len(), fail)).len() ==> #[trigger] lok(is, fs, pc),
{
    use super::super::sim::{start_insns, end_insns, sline_insns, eline_insns, word_insns, part};
    let s1 = part(lk & 1 != 0, start_insns(q, fail));
    let q1 = q + s1.len();
    let s2 = part(lk & 2 != 0, end_insns(q1, fail));
    let q2 = q1 + s2.len();
    lemma_looks_split(is, fs, lk, nl, q, fail, s, fg, fk);
    if lk & 1 != 0 {
        lemma_start(is, fs, q, fail, s, fg, fk);
    }
    if lk & 2 != 0 {
        lemma_end(is, fs, q1, fail, s, fg, fk);
    }
}

/// The looks' last three parts (multiline `^` and `$`, the word looks) are
/// certified.
#[verifier::spinoff_prover]
proof fn lemma_looks_hi(is: Seq<Insn>, fs: Seq<Facts>, lk: u8, nl: u8, q: int, fail: int, s: Facts, fg: bool, fk: bool)
    requires
        part_pre(is, fs, q, super::super::sim::looks_insns(lk, nl, q, fail), looks_f(lk, s), s, fail, fg, fk),
        -0x3_F000 <= fail - q < 0x3_F000,
    ensures
        forall|pc: int| q + part(lk & 1 != 0, start_insns(q, fail)).len() + part(lk & 2 != 0, end_insns(q + part(lk & 1 != 0, start_insns(q, fail)).len(), fail)).len() <= pc < q + super::super::sim::looks_insns(lk, nl, q, fail).len() ==> #[trigger] lok(is, fs, pc),
{
    use super::super::sim::{start_insns, end_insns, sline_insns, eline_insns, word_insns, part};
    let s1 = part(lk & 1 != 0, start_insns(q, fail));
    let q1 = q + s1.len();
    let s2 = part(lk & 2 != 0, end_insns(q1, fail));
    let q2 = q1 + s2.len();
    let s3 = part(lk & 4 != 0, sline_insns(q2, nl, fail));
    let q3 = q2 + s3.len();
    let s4 = part(lk & 8 != 0, eline_insns(q3, nl, fail));
    let q4 = q3 + s4.len();
    lemma_looks_split(is, fs, lk, nl, q, fail, s, fg, fk);
    if lk & 4 != 0 {
        lemma_sline(is, fs, q2, nl, fail, s, fg, fk);
    }
    if lk & 8 != 0 {
        lemma_eline(is, fs, q3, nl, fail, s, fg, fk);
    }
    if lk & 48 != 0 {
        lemma_word(is, fs, q4, lk, fail, s, fg, fk);
    }
}

/// The looks' code and facts, split into their parts, each part's end with
/// facts at most `s`.
#[verifier::spinoff_prover]
proof fn lemma_looks_split(is: Seq<Insn>, fs: Seq<Facts>, lk: u8, nl: u8, q: int, fail: int, s: Facts, fg: bool, fk: bool)
    requires
        part_pre(is, fs, q, super::super::sim::looks_insns(lk, nl, q, fail), looks_f(lk, s), s, fail, fg, fk),
    ensures
        ({
            use super::super::sim::{start_insns, end_insns, sline_insns, eline_insns, word_insns, part};
            let s1 = part(lk & 1 != 0, start_insns(q, fail));
            let q1 = q + s1.len();
            let s2 = part(lk & 2 != 0, end_insns(q1, fail));
            let q2 = q1 + s2.len();
            let s3 = part(lk & 4 != 0, sline_insns(q2, nl, fail));
            let q3 = q2 + s3.len();
            let s4 = part(lk & 8 != 0, eline_insns(q3, nl, fail));
            let q4 = q3 + s4.len();
            let s5 = part(lk & 48 != 0, word_insns(q4, lk, fail));
            let qe = q4 + s5.len();
            &&& qe == q + super::super::sim::looks_insns(lk, nl, q, fail).len()
            &&& at_code(is, q, s1) && at_code(is, q1, s2) && at_code(is, q2, s3) && at_code(is, q3, s4) && at_code(is, q4, s5)
            &&& at_f(fs, q, fpart(lk & 1 != 0, start_f(s))) && at_f(fs, q1, fpart(lk & 2 != 0, end_f(s)))
            &&& at_f(fs, q2, fpart(lk & 4 != 0, sline_f(s))) && at_f(fs, q3, fpart(lk & 8 != 0, eline_f(s)))
            &&& at_f(fs, q4, fpart(lk & 48 != 0, word_f(lk, s)))
            &&& sub(fs[q1], s) && sub(fs[q2], s) && sub(fs[q3], s) && sub(fs[q4], s)
        }),
{
    use super::super::sim::{start_insns, end_insns, sline_insns, eline_insns, word_insns, part};
    let s1 = part(lk & 1 != 0, start_insns(q, fail));
    let q1 = q + s1.len();
    let s2 = part(lk & 2 != 0, end_insns(q1, fail));
    let q2 = q1 + s2.len();
    let s3 = part(lk & 4 != 0, sline_insns(q2, nl, fail));
    let q3 = q2 + s3.len();
    let s4 = part(lk & 8 != 0, eline_insns(q3, nl, fail));
    let q4 = q3 + s4.len();
    let s5 = part(lk & 48 != 0, word_insns(q4, lk, fail));
    let f1 = fpart(lk & 1 != 0, start_f(s));
    let f2 = fpart(lk & 2 != 0, end_f(s));
    let f3 = fpart(lk & 4 != 0, sline_f(s));
    let f4 = fpart(lk & 8 != 0, eline_f(s));
    let f5 = fpart(lk & 48 != 0, word_f(lk, s));
    assert(s5.len() == f5.len()) by {
        if lk & 48 != 0 {
            assert(super::super::sim::wcmp_insns(q4 + 10, lk, fail).len() == super::super::sim::wcmp_insns(0, lk, 0).len());
        }
    }
    super::super::sim::lemma_at_code_split(is, q, s1 + s2 + s3 + s4, s5);
    super::super::sim::lemma_at_code_split(is, q, s1 + s2 + s3, s4);
    super::super::sim::lemma_at_code_split(is, q, s1 + s2, s3);
    super::super::sim::lemma_at_code_split(is, q, s1, s2);
    lemma_at_f_split(fs, q, f1 + f2 + f3 + f4, f5);
    lemma_at_f_split(fs, q, f1 + f2 + f3, f4);
    lemma_at_f_split(fs, q, f1 + f2, f3);
    lemma_at_f_split(fs, q, f1, f2);
    assert(sub(fs[q4], s)) by {
        if s5.len() > 0 {
            assert(fs[q4 + 0] == f5[0]);
        }
    }
    assert(sub(fs[q3], s)) by {
        if s4.len() > 0 {
            assert(fs[q3 + 0] == f4[0]);
        }
    }
    assert(sub(fs[q2], s)) by {
        if s3.len() > 0 {
            assert(fs[q2 + 0] == f3[0]);
        }
    }
    assert(sub(fs[q1], s)) by {
        if s2.len() > 0 {
            assert(fs[q1 + 0] == f2[0]);
        }
    }
}

/// [`keeps`] of a concatenation.
pub(crate) proof fn lemma_keeps_cat(a: Seq<Insn>, b: Seq<Insn>, f: Facts)
    requires
        keeps(a, f),
        keeps(b, f),
    ensures
        keeps(a + b, f),
{
    reveal(keeps);
    assert forall|j: int| 0 <= j < (a + b).len() implies {
        let i = #[trigger] (a + b)[j];
        &&& !(i is B || i is BCond || i is CbX2 || i is CbW || i is CbX || i is Ret)
        &&& ok_insn(f, i)
        &&& sub(f, transfer(f, i, false))
    } by {
        if j < a.len() {
            assert((a + b)[j] == a[j]);
        } else {
            assert((a + b)[j] == b[j - a.len()]);
        }
    }
}

/// One instruction that falls through, needs nothing and keeps `f`.
proof fn lemma_keeps1(i: Insn, f: Facts)
    requires
        !(i is B || i is BCond || i is CbX2 || i is CbW || i is CbX || i is Ret),
        ok_insn(f, i),
        sub(f, transfer(f, i, false)),
    ensures
        keeps(seq![i], f),
{
    reveal(keeps);
    assert forall|j: int| 0 <= j < 1 implies #[trigger] seq![i][j] == i by {}
}

/// A find program's path resets keep any facts.
pub(crate) proof fn lemma_reset_keeps(resets: u32, k: int, f: Facts)
    requires
        0 <= k,
    ensures
        keeps(super::super::fsim::reset_insns(resets, k), f),
    decreases 32 - k,
{
    if k < 32 {
        lemma_reset_keeps(resets, k + 1, f);
        let r = super::super::fsim::reset_insns(resets, k + 1);
        if super::super::sim::bit(resets, k) {
            let i = Insn::StrPath { t: 6, k: k as u32 };
            assert(ok_insn(f, i) && sub(f, transfer(f, i, false)));
            lemma_keeps1(i, f);
            lemma_keeps_cat(seq![i], r, f);
            assert(super::super::fsim::reset_insns(resets, k) == seq![i] + r);
        } else {
            assert(super::super::fsim::reset_insns(resets, k) == r);
        }
    } else {
        reveal(keeps);
        assert(super::super::fsim::reset_insns(resets, k).len() == 0);
    }
}

/// A copied record slot's code keeps facts with no `x11` facts.
proof fn lemma_copy_keeps(k: u32, f: Facts)
    requires
        !f.b11 && !f.t11,
    ensures
        keeps(seq![Insn::LdrSlot { t: 11, k }, Insn::StrSlot { t: 11, k }], f),
{
    let ld = Insn::LdrSlot { t: 11, k };
    let st = Insn::StrSlot { t: 11, k };
    assert(transfer(f, ld, false) == f);
    assert(transfer(f, st, false) == f);
    lemma_keeps1(ld, f);
    lemma_keeps1(st, f);
    lemma_keeps_cat(seq![ld], seq![st], f);
    assert(seq![ld] + seq![st] =~= seq![ld, st]);
}

/// A saved record slot's store keeps any facts.
proof fn lemma_slot_keeps(k: u32, f: Facts)
    ensures
        keeps(seq![Insn::StrX2 { b: 3, k }], f),
{
    let i = Insn::StrX2 { b: 3, k };
    assert(ok_insn(f, i) && sub(f, transfer(f, i, false)));
    assert(!(i is B || i is BCond || i is CbX2 || i is CbW || i is CbX || i is Ret));
    lemma_keeps1(i, f);
}

/// The record's last instruction, `mov x6, x2`, keeps any facts.
proof fn lemma_mov_keeps(f: Facts)
    ensures
        keeps(seq![Insn::MovX6X2], f),
{
    lemma_keeps1(Insn::MovX6X2, f);
}

/// The record's instructions keep facts with no `x11` facts.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rec_keeps(saves: u32, n: int, k: int, f: Facts)
    requires
        0 <= k,
        !f.b11 && !f.t11,
    ensures
        keeps(super::super::sim::rec_insns(saves, n, k), f),
    decreases n - k,
{
    if !(k >= n || k >= 32) {
        lemma_rec_keeps(saves, n, k + 1, f);
        if super::super::sim::bit(saves, k) {
            lemma_slot_keeps(k as u32, f);
            lemma_keeps_cat(seq![Insn::StrX2 { b: 3, k: k as u32 }], super::super::sim::rec_insns(saves, n, k + 1), f);
        } else {
            lemma_copy_keeps(k as u32, f);
            lemma_keeps_cat(
                seq![Insn::LdrSlot { t: 11, k: k as u32 }, Insn::StrSlot { t: 11, k: k as u32 }],
                super::super::sim::rec_insns(saves, n, k + 1),
                f,
            );
        }
    } else {
        lemma_mov_keeps(f);
    }
}

/// The saves' instructions keep any facts.
pub(crate) proof fn lemma_save_keeps(saves: u32, k: int, wd: int, f: Facts)
    requires
        0 <= k,
    ensures
        keeps(super::super::sim::save_insns(saves, k, wd), f),
    decreases wd - k,
{
    if k < wd {
        lemma_save_keeps(saves, k + 1, wd, f);
        let r = super::super::sim::save_insns(saves, k + 1, wd);
        if super::super::sim::bit(saves, k) {
            let h = seq![Insn::StrX2 { b: 4, k: k as u32 }];
            {
        let i = Insn::StrX2 { b: 4, k: k as u32 };
        assert(ok_insn(f, i) && sub(f, transfer(f, i, false)));
        assert(!(i is B || i is BCond || i is CbX2 || i is CbW || i is CbX || i is Ret));
        lemma_keeps1(i, f);
    }
            lemma_keeps_cat(h, r, f);
            assert(super::super::sim::save_insns(saves, k, wd) == h + r);
        } else {
            assert(super::super::sim::save_insns(saves, k, wd) == r);
        }
    } else {
        assert(keeps(seq![], f)) by {
            reveal(keeps);
        }
        assert(super::super::sim::save_insns(saves, k, wd) == Seq::<Insn>::empty());
    }
}


/// Every word of `fs` from `q` for `n` words is `f`.
pub(crate) open spec fn all_f(fs: Seq<Facts>, q: int, n: int, f: Facts) -> bool {
    &&& 0 <= q
    &&& q + n <= fs.len()
    &&& forall|x: int| q <= x < q + n ==> #[trigger] fs[x] == f
}

/// Uniform facts held from `q` are [`all_f`].
pub(crate) proof fn lemma_all_f(fs: Seq<Facts>, q: int, n: int, f: Facts)
    requires
        0 <= n,
        at_f(fs, q, Seq::new(n as nat, |j: int| f)),
    ensures
        all_f(fs, q, n, f),
{
    assert forall|x: int| q <= x < q + n implies #[trigger] fs[x] == f by {
        assert(fs[q + (x - q)] == Seq::new(n as nat, |j: int| f)[x - q]);
    }
}

/// A tree dispatch, with [`dd`] throughout and at its targets (after it),
/// is certified.
pub(crate) proof fn lemma_tree_cert(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    q: int,
    l: Seq<(u8, usize)>,
    pos: Seq<usize>,
    lo: int,
    hi: int,
    lim: int, fg: bool, fk: bool)
    requires
        fs.len() == is.len() <= 0x8000,
        super::super::dispatch::tree_at(is, q, l, pos, lo, hi),
        0 <= lo < hi <= l.len() <= 256,
        all_f(fs, q, super::super::dispatch::tsize(hi - lo), dd(fg, fk)),
        q + super::super::dispatch::tsize(hi - lo) <= lim,
        forall|j: int| 0 <= j < l.len() ==> (#[trigger] l[j]).1 < pos.len(),
        forall|k: int| 0 <= k < pos.len() ==> lim <= #[trigger] pos[k] < is.len() && fs[pos[k] as int] == dd(fg, fk),
    ensures
        forall|pc: int| q <= pc < q + super::super::dispatch::tsize(hi - lo) ==> #[trigger] lok(is, fs, pc),
    decreases hi - lo,
{
    use super::super::dispatch::tsize;
    if hi - lo <= 1 {
        let t = pos[l[lo].1 as int] as int;
        lemma_b_to(is, fs, q, t, dd(fg, fk));
    } else {
        let mid = lo + (hi - lo) / 2;
        let right = q + 2 + tsize(mid - lo);
        lemma_tree_cert(is, fs, q + 2, l, pos, lo, mid, lim, fg, fk);
        lemma_tree_cert(is, fs, right, l, pos, mid, hi, lim, fg, fk);
        lemma_rel19(q + 1, right);
        assert(fs[q] == dd(fg, fk) && fs[q + 1] == dd(fg, fk) && fs[q + 2] == dd(fg, fk) && fs[right] == dd(fg, fk));
        assert(lok(is, fs, q));
        assert(lok(is, fs, q + 1));
    }
}

/// An equality dispatch, with [`dd`] throughout and at its targets (after
/// it), is certified.
pub(crate) proof fn lemma_eq_cert(is: Seq<Insn>, fs: Seq<Facts>, q: int, l: Seq<(u8, usize)>, common: usize, pos: Seq<usize>, lim: int, fg: bool, fk: bool)
    requires
        fs.len() == is.len() <= 0x8000,
        super::super::dispatch::eq_at(is, q, l, common, pos),
        l.len() <= 256,
        all_f(fs, q, 2 * l.len() + 1 as int, dd(fg, fk)),
        q + 2 * l.len() + 1 <= lim,
        forall|j: int| 0 <= j < l.len() ==> (#[trigger] l[j]).1 < pos.len(),
        common < pos.len(),
        forall|k: int| 0 <= k < pos.len() ==> lim <= #[trigger] pos[k] < is.len() && fs[pos[k] as int] == dd(fg, fk),
    ensures
        forall|pc: int| q <= pc < q + 2 * l.len() + 1 ==> #[trigger] lok(is, fs, pc),
{
    assert forall|pc: int| q <= pc < q + 2 * l.len() + 1 implies #[trigger] lok(is, fs, pc) by {
        let j = (pc - q) / 2;
        if pc == q + 2 * l.len() {
            lemma_b_to(is, fs, pc, pos[common as int] as int, dd(fg, fk));
        } else if (pc - q) % 2 == 0 {
            assert(pc == q + 2 * j);
            assert(is[q + 2 * j] == (Insn::CmpImm { n: 9, imm: l[j].0 as u32 }));
            assert(fs[pc + 1] == dd(fg, fk));
        } else {
            assert(pc == q + 2 * j + 1);
            let t = pos[l[j].1 as int] as int;
            assert(is[q + 2 * j + 1] == (Insn::BCond { cond: Cond::Eq, imm: rel19(q + 2 * j + 1, t) }));
            lemma_rel19(pc, t);
            assert(fs[pc + 1] == dd(fg, fk));
        }
    }
}

/// A planned dispatch, with [`dd`] throughout and at its targets (after
/// it), is certified.
pub(crate) proof fn lemma_disp_cert(is: Seq<Insn>, fs: Seq<Facts>, q: int, d: super::super::dispatch::Disp, pos: Seq<usize>, n: int, lim: int, fg: bool, fk: bool)
    requires
        fs.len() == is.len() <= 0x8000,
        super::super::dispatch::disp_at(is, q, d, pos),
        super::super::dispatch::disp_wf(d, n, pos.len() as int),
        n <= 256,
        all_f(fs, q, super::super::dispatch::dsize(d), dd(fg, fk)),
        q + super::super::dispatch::dsize(d) <= lim,
        forall|k: int| 0 <= k < pos.len() ==> lim <= #[trigger] pos[k] < is.len() && fs[pos[k] as int] == dd(fg, fk),
    ensures
        forall|pc: int| q <= pc < q + super::super::dispatch::dsize(d) ==> #[trigger] lok(is, fs, pc),
{
    if d.eq {
        lemma_eq_cert(is, fs, q, d.list@, d.common, pos, lim, fg, fk);
    } else {
        lemma_tree_cert(is, fs, q, d.list@, pos, 0, d.list@.len() as int, lim, fg, fk);
    }
}

/// An edge's facts from [`dd`], as `sim::edge_insns` lays the edge out.
#[verifier::opaque]
pub(crate) open spec fn edge_f(e: super::super::Edge, rec: Option<super::super::Record>, nl: u8, wd: int, fg: bool, fk: bool) -> Seq<Facts> {
    match e {
        super::super::Edge::Stop => seq![dd(fg, fk)],
        super::super::Edge::Go { looks, saves, wins, .. } => {
            let w = super::super::sim::wins_insns(wins, rec, 0, 0);
            if wins && rec is Some && rec->0.looks == 0 {
                seq![dd(fg, fk)]
            } else {
                Seq::new(w.len(), |j: int| dd(fg, fk)) + fpart(looks != 0, looks_f(looks, dd(fg, fk))) + Seq::new(
                    super::super::sim::save_insns(saves, 0, wd).len(),
                    |j: int| dd(fg, fk),
                ) + seq![dd(fg, fk), moved_f(fg, fk)]
            }
        },
    }
}

/// The looks' facts are as long as their code.
pub(crate) proof fn lemma_looks_f_len(lk: u8, nl: u8, q: int, fail: int, s: Facts)
    ensures
        looks_f(lk, s).len() == super::super::sim::looks_insns(lk, nl, q, fail).len(),
{
    assert(super::super::sim::wcmp_insns(0, lk, 0).len() == super::super::sim::wcmp_insns(q + 13, lk, fail).len());
    assert forall|q4: int| #[trigger] super::super::sim::wcmp_insns(q4 + 10, lk, fail).len() == super::super::sim::wcmp_insns(0, lk, 0).len() by {}
}

/// An edge's tail, `add x2, x2, #1; b head`, is certified.
proof fn lemma_edge_tail(is: Seq<Insn>, fs: Seq<Facts>, q: int, head: int, fg: bool, fk: bool)
    requires
        fs.len() == is.len() <= 0x8000,
        at_code(is, q, seq![Insn::AddX2, Insn::B { imm: rel26(q + 1, head) }]),
        at_f(fs, q, seq![dd(fg, fk), moved_f(fg, fk)]),
        0 <= head < is.len(),
        fs[head] == hd(fg, fk),
    ensures
        forall|pc: int| q <= pc < q + 2 ==> #[trigger] lok(is, fs, pc),
{
    let tt = seq![Insn::AddX2, Insn::B { imm: rel26(q + 1, head) }];
    assert(is[q + 0] == tt[0] && is[q + 1] == tt[1]);
    assert(fs[q + 0] == dd(fg, fk) && fs[q + 1] == moved_f(fg, fk));
    assert(lok(is, fs, q));
    lemma_b_to(is, fs, q + 1, head, moved_f(fg, fk));
}

/// The wins test, `cbnz w8, ret`, is certified.
proof fn lemma_wins_cert(is: Seq<Insn>, fs: Seq<Facts>, q: int, ret: int, fg: bool, fk: bool)
    requires
        fs.len() == is.len() <= 0x8000,
        4 <= q < 0x7C00,
        q + 1 < is.len(),
        is[q] == (Insn::CbW { r: 8, nz: true, imm: rel19(q, ret) }),
        fs[q] == dd(fg, fk),
        fs[q + 1] == dd(fg, fk),
        fs.len() > ret >= 0,
        sub(fs[ret], hd(fg, fk)),
        super::super::check::exit(is, ret) || ret > q,
    ensures
        lok(is, fs, q),
{
    lemma_rel19(q, ret);
}

/// A `Go` edge that does not stop at once is certified.
#[verifier::spinoff_prover]
proof fn lemma_edge_go(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    w: Seq<Insn>,
    lt: Seq<Insn>,
    st: Seq<Insn>,
    looks: u8,
    saves: u32,
    nl: u8,
    wd: int,
    q: int,
    head: int,
    ret: int,
    m: int, fg: bool, fk: bool)
    requires
        fs.len() == is.len() <= 0x8000,
        w.len() == 0 || w == seq![Insn::CbW { r: 8, nz: true, imm: rel19(q, ret) }],
        lt == super::super::sim::part(looks != 0, super::super::sim::looks_insns(looks, nl, q + w.len(), ret)),
        st == super::super::sim::save_insns(saves, 0, wd),
        at_code(is, q, w + lt + st + seq![Insn::AddX2, Insn::B { imm: rel26(q + w.len() + lt.len() + st.len() + 1, head) }]),
        at_f(
            fs,
            q,
            Seq::new(w.len(), |j: int| dd(fg, fk)) + fpart(looks != 0, looks_f(looks, dd(fg, fk))) + Seq::new(st.len(), |j: int| dd(fg, fk)) + seq![
                dd(fg, fk),
                moved_f(fg, fk),
            ],
        ),
        rok(is, fs, ret, m, fg, fk),
        q + w.len() + lt.len() + st.len() + 2 <= m,
        4 <= q < 0x7C00,
        0 <= head < is.len(),
        fs[head] == hd(fg, fk),
    ensures
        forall|pc: int| q <= pc < q + w.len() + lt.len() + st.len() + 2 ==> #[trigger] lok(is, fs, pc),
{
    reveal(rok);
    let q1 = q + w.len();
    let q2 = q1 + lt.len();
    let q3 = q2 + st.len();
    let tt = seq![Insn::AddX2, Insn::B { imm: rel26(q3 + 1, head) }];
    let wf = Seq::new(w.len(), |j: int| dd(fg, fk));
    let lf = fpart(looks != 0, looks_f(looks, dd(fg, fk)));
    let sf = Seq::new(st.len(), |j: int| dd(fg, fk));
    let tf = seq![dd(fg, fk), moved_f(fg, fk)];
    lemma_looks_f_len(looks, nl, q1, ret, dd(fg, fk));
    assert(lf.len() == lt.len());
    super::super::sim::lemma_at_code_split(is, q, w + lt + st, tt);
    super::super::sim::lemma_at_code_split(is, q, w + lt, st);
    super::super::sim::lemma_at_code_split(is, q, w, lt);
    lemma_at_f_split(fs, q, wf + lf + sf, tf);
    lemma_at_f_split(fs, q, wf + lf, sf);
    lemma_at_f_split(fs, q, wf, lf);
    lemma_edge_tail(is, fs, q3, head, fg, fk);
    assert(fs[q3 + 0] == tf[0]);
    if st.len() > 0 {
        lemma_save_keeps(saves, 0, wd, dd(fg, fk));
        lemma_uniform(is, fs, q2, st, dd(fg, fk));
    }
    assert(fs[q2] == dd(fg, fk)) by {
        if st.len() > 0 {
            assert(fs[q2 + 0] == sf[0]);
        }
    }
    if looks != 0 {
        lemma_looks(is, fs, looks, nl, q1, ret, dd(fg, fk), fg, fk);
    }
    if w.len() > 0 {
        assert(fs[q1] == dd(fg, fk)) by {
            if lt.len() > 0 {
                assert(fs[q1 + 0] == lf[0]);
            }
        }
        assert(is[q + 0] == w[0]);
        assert(fs[q + 0] == wf[0]);
        lemma_wins_cert(is, fs, q, ret, fg, fk);
    }
}

/// A `Go` edge that does not stop at once: its facts are as long as its
/// parts.
proof fn lemma_edge_go_len(looks: u8, saves: u32, wins: bool, to: u32, rec: Option<super::super::Record>, nl: u8, wd: int, q: int, ret: int, fg: bool, fk: bool)
    requires
        !(wins && rec is Some && rec->0.looks == 0),
    ensures
        edge_f(super::super::Edge::Go { looks, saves, wins, to }, rec, nl, wd, fg, fk).len() == super::super::sim::wins_insns(wins, rec, q, ret).len()
            + super::super::sim::part(looks != 0, super::super::sim::looks_insns(looks, nl, q + super::super::sim::wins_insns(wins, rec, q, ret).len(), ret)).len()
            + super::super::sim::save_insns(saves, 0, wd).len() + 2,
{
    reveal(edge_f);
    let w = super::super::sim::wins_insns(wins, rec, q, ret);
    assert(super::super::sim::wins_insns(wins, rec, 0, 0).len() == w.len());
    lemma_looks_f_len(looks, nl, q + w.len(), ret, dd(fg, fk));
}

/// An edge is certified, given the return's facts at `ret` ([`rok`]) and its head's.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_edge_cert(is: Seq<Insn>, fs: Seq<Facts>, e: super::super::Edge, rec: Option<super::super::Record>, nl: u8, wd: int, q: int, head: int, ret: int, m: int, fg: bool, fk: bool)
    requires
        fs.len() == is.len() <= 0x8000,
        at_code(is, q, super::super::sim::edge_insns(e, rec, nl, wd, q, ret, head)),
        at_f(fs, q, edge_f(e, rec, nl, wd, fg, fk)),
        rok(is, fs, ret, m, fg, fk),
        q + edge_f(e, rec, nl, wd, fg, fk).len() <= m,
        4 <= q < 0x7C00,
        0 <= head < is.len(),
        e is Go ==> fs[head] == hd(fg, fk),
    ensures
        forall|pc: int| q <= pc < q + super::super::sim::edge_insns(e, rec, nl, wd, q, ret, head).len() ==> #[trigger] lok(is, fs, pc),
{
    if let super::super::Edge::Go { looks, saves, wins, to } = e {
        if !(wins && rec is Some && rec->0.looks == 0) {
            lemma_edge_cert_go(is, fs, looks, saves, wins, to, rec, nl, wd, q, head, ret, m, fg, fk);
            return;
        }
    }
    lemma_edge_cert_b(is, fs, e, rec, nl, wd, q, head, ret, m, fg, fk);
}

/// [`lemma_edge_cert`] for a `Go` edge that does not stop at once: its
/// wins, looks and saves in turn ([`lemma_edge_go`]).
#[verifier::spinoff_prover]
proof fn lemma_edge_cert_go(is: Seq<Insn>, fs: Seq<Facts>, looks: u8, saves: u32, wins: bool, to: u32, rec: Option<super::super::Record>, nl: u8, wd: int, q: int, head: int, ret: int, m: int, fg: bool, fk: bool)
    requires
        !(wins && rec is Some && rec->0.looks == 0),
        fs.len() == is.len() <= 0x8000,
        at_code(is, q, super::super::sim::edge_insns(super::super::Edge::Go { looks, saves, wins, to }, rec, nl, wd, q, ret, head)),
        at_f(fs, q, edge_f(super::super::Edge::Go { looks, saves, wins, to }, rec, nl, wd, fg, fk)),
        rok(is, fs, ret, m, fg, fk),
        q + edge_f(super::super::Edge::Go { looks, saves, wins, to }, rec, nl, wd, fg, fk).len() <= m,
        4 <= q < 0x7C00,
        0 <= head < is.len(),
        fs[head] == hd(fg, fk),
    ensures
        forall|pc: int|
            q <= pc < q + super::super::sim::edge_insns(super::super::Edge::Go { looks, saves, wins, to }, rec, nl, wd, q, ret, head).len()
                ==> #[trigger] lok(is, fs, pc),
{
    use super::super::sim::{wins_insns, looks_insns, save_insns, part};
    reveal(edge_f);
    let w = wins_insns(wins, rec, q, ret);
    assert(wins_insns(wins, rec, 0, 0).len() == w.len());
    let lt = part(looks != 0, looks_insns(looks, nl, q + w.len(), ret));
    let st = save_insns(saves, 0, wd);
    lemma_edge_go_len(looks, saves, wins, to, rec, nl, wd, q, ret, fg, fk);
    lemma_edge_go(is, fs, w, lt, st, looks, saves, nl, wd, q, head, ret, m, fg, fk);
}

/// [`lemma_edge_cert`] for an edge that is one branch to the return: a
/// `Stop`, or a `Go` that wins with a record of no looks.
#[verifier::spinoff_prover]
proof fn lemma_edge_cert_b(is: Seq<Insn>, fs: Seq<Facts>, e: super::super::Edge, rec: Option<super::super::Record>, nl: u8, wd: int, q: int, head: int, ret: int, m: int, fg: bool, fk: bool)
    requires
        fs.len() == is.len() <= 0x8000,
        at_code(is, q, super::super::sim::edge_insns(e, rec, nl, wd, q, ret, head)),
        at_f(fs, q, edge_f(e, rec, nl, wd, fg, fk)),
        rok(is, fs, ret, m, fg, fk),
        q + edge_f(e, rec, nl, wd, fg, fk).len() <= m,
        4 <= q < 0x7C00,
        e is Stop || (e matches super::super::Edge::Go { wins, .. } && wins && rec is Some && rec->0.looks == 0),
    ensures
        forall|pc: int| q <= pc < q + super::super::sim::edge_insns(e, rec, nl, wd, q, ret, head).len() ==> #[trigger] lok(is, fs, pc),
{
    reveal(edge_f);
    use super::super::sim::edge_insns;
    assert(is[q + 0] == edge_insns(e, rec, nl, wd, q, ret, head)[0]);
    assert(fs[q + 0] == edge_f(e, rec, nl, wd, fg, fk)[0]);
    reveal(rok);
    lemma_b_to(is, fs, q, ret, dd(fg, fk));
}


/// The step's record's facts from [`dd`], as `sim::recpart_insns` lays it
/// out.
#[verifier::opaque]
pub(crate) open spec fn recpart_f(rec: Option<super::super::Record>, n: int, nl: u8, fg: bool, fk: bool) -> Seq<Facts> {
    match rec {
        None => seq![],
        Some(r) => {
            let rl = Seq::new(super::super::sim::rec_insns(r.saves, n, 0).len(), |j: int| dd(fg, fk));
            if r.looks == 0 {
                rl
            } else {
                seq![dd(fg, fk)] + looks_f(r.looks, dd(fg, fk)) + rl + seq![dd(fg, fk)]
            }
        },
    }
}

/// `movz w8, #imm` keeps any facts.
proof fn lemma_movz8_keeps(imm: u32, f: Facts)
    ensures
        keeps(seq![Insn::Movz { t: 8, imm }], f),
{
    let i = Insn::Movz { t: 8, imm };
    assert(ok_insn(f, i) && sub(f, transfer(f, i, false)));
    assert(!(i is B || i is BCond || i is CbX2 || i is CbW || i is CbX || i is Ret));
    lemma_keeps1(i, f);
}

/// The step's record with looks, split into its parts: `movz w8, #0`, the
/// looks (failing past the record), the record's slots and `movz w8, #1`.
#[verifier::spinoff_prover]
proof fn lemma_recpart_parts(is: Seq<Insn>, fs: Seq<Facts>, r: super::super::Record, n: int, nl: u8, q: int, fg: bool, fk: bool)
    requires
        r.looks != 0,
        0 <= n,
        at_code(is, q, super::super::sim::recpart_insns(Some(r), n, nl, q)),
        at_f(fs, q, recpart_f(Some(r), n, nl, fg, fk)),
    ensures
        ({
            let ri = super::super::sim::rec_insns(r.saves, n, 0);
            let lk = super::super::sim::looks_insns(r.looks, nl, q + 1, 0);
            let q2 = q + 1 + lk.len();
            let q3 = q2 + ri.len();
            let lt = super::super::sim::looks_insns(r.looks, nl, q + 1, q3 + 1);
            &&& super::super::sim::recpart_insns(Some(r), n, nl, q).len() == q3 + 1 - q
            &&& lt.len() == lk.len()
            &&& at_code(is, q, seq![Insn::Movz { t: 8, imm: 0 }])
            &&& at_code(is, q + 1, lt)
            &&& at_code(is, q2, ri)
            &&& at_code(is, q3, seq![Insn::Movz { t: 8, imm: 1 }])
            &&& at_f(fs, q, Seq::new(1, |j: int| dd(fg, fk)))
            &&& at_f(fs, q + 1, looks_f(r.looks, dd(fg, fk)))
            &&& at_f(fs, q2, Seq::new(ri.len(), |j: int| dd(fg, fk)))
            &&& at_f(fs, q3, Seq::new(1, |j: int| dd(fg, fk)))
        }),
{
    reveal(recpart_f);
    use super::super::sim::{looks_insns, rec_insns};
    let ri = rec_insns(r.saves, n, 0);
    let skip = q + 1 + looks_insns(r.looks, nl, q + 1, 0).len() + ri.len() + 1;
    let lk = looks_insns(r.looks, nl, q + 1, skip);
    let a = seq![Insn::Movz { t: 8, imm: 0 }];
    let z = seq![Insn::Movz { t: 8, imm: 1 }];
    let lf = looks_f(r.looks, dd(fg, fk));
    let rl = Seq::new(ri.len(), |j: int| dd(fg, fk));
    super::super::sim::lemma_looks_len_fail(r.looks, nl, q + 1, 0, skip);
    lemma_looks_f_len(r.looks, nl, q + 1, skip, dd(fg, fk));
    super::super::sim::lemma_at_code_split(is, q, a + lk + ri, z);
    super::super::sim::lemma_at_code_split(is, q, a + lk, ri);
    super::super::sim::lemma_at_code_split(is, q, a, lk);
    lemma_at_f_split(fs, q, seq![dd(fg, fk)] + lf + rl, seq![dd(fg, fk)]);
    lemma_at_f_split(fs, q, seq![dd(fg, fk)] + lf, rl);
    lemma_at_f_split(fs, q, seq![dd(fg, fk)], lf);
    assert(seq![dd(fg, fk)] =~= Seq::new(1, |j: int| dd(fg, fk)));
}

/// The step's record's slots at `q2` and its closing `movz w8, #1` are
/// certified, given the facts after them, and start with [`dd`]'s.
proof fn lemma_recpart_tail(is: Seq<Insn>, fs: Seq<Facts>, ri: Seq<Insn>, saves: u32, n: int, q2: int, fg: bool, fk: bool)
    requires
        fs.len() == is.len() <= 0x8000,
        0 <= n,
        ri == super::super::sim::rec_insns(saves, n, 0),
        4 <= q2 < 0x8000,
        at_code(is, q2, ri),
        at_f(fs, q2, Seq::new(ri.len(), |j: int| dd(fg, fk))),
        at_code(is, q2 + ri.len(), seq![Insn::Movz { t: 8, imm: 1 }]),
        at_f(fs, q2 + ri.len(), Seq::new(1, |j: int| dd(fg, fk))),
        q2 + ri.len() + 1 < is.len(),
        sub(fs[q2 + ri.len() + 1], dd(fg, fk)),
    ensures
        forall|pc: int| q2 <= pc < q2 + ri.len() + 1 ==> #[trigger] lok(is, fs, pc),
        fs[q2] == dd(fg, fk),
{
    let q3 = q2 + ri.len();
    lemma_movz8_keeps(1, dd(fg, fk));
    lemma_uniform(is, fs, q3, seq![Insn::Movz { t: 8, imm: 1 }], dd(fg, fk));
    assert(fs[q3] == dd(fg, fk)) by {
        assert(fs[q3 + 0] == Seq::new(1, |j: int| dd(fg, fk))[0]);
    }
    if ri.len() > 0 {
        lemma_rec_keeps(saves, n, 0, dd(fg, fk));
        lemma_uniform(is, fs, q2, ri, dd(fg, fk));
    }
    assert(fs[q2] == dd(fg, fk)) by {
        if ri.len() > 0 {
            assert(fs[q2 + 0] == Seq::new(ri.len(), |j: int| dd(fg, fk))[0]);
        }
    }
}

/// The step's record's looks, slots and closing `movz w8, #1` are
/// certified, given the facts after them.
#[verifier::spinoff_prover]
proof fn lemma_recpart_mid(is: Seq<Insn>, fs: Seq<Facts>, lk: u8, nl: u8, ri: Seq<Insn>, saves: u32, n: int, q1: int, fg: bool, fk: bool)
    requires
        fs.len() == is.len() <= 0x8000,
        0 <= n,
        ri == super::super::sim::rec_insns(saves, n, 0),
        lk != 0,
        4 <= q1 < 0x8000,
        ({
            let q2 = q1 + super::super::sim::looks_insns(lk, nl, q1, 0).len();
            let q3 = q2 + ri.len();
            &&& at_code(is, q1, super::super::sim::looks_insns(lk, nl, q1, q3 + 1))
            &&& at_f(fs, q1, looks_f(lk, dd(fg, fk)))
            &&& at_code(is, q2, ri)
            &&& at_f(fs, q2, Seq::new(ri.len(), |j: int| dd(fg, fk)))
            &&& at_code(is, q3, seq![Insn::Movz { t: 8, imm: 1 }])
            &&& at_f(fs, q3, Seq::new(1, |j: int| dd(fg, fk)))
            &&& q3 + 1 < is.len()
            &&& sub(fs[q3 + 1], dd(fg, fk))
        }),
    ensures
        forall|pc: int|
            q1 <= pc < q1 + super::super::sim::looks_insns(lk, nl, q1, 0).len() + ri.len() + 1 ==> #[trigger] lok(is, fs, pc),
        fs[q1] == dd(fg, fk),
{
    let q2 = q1 + super::super::sim::looks_insns(lk, nl, q1, 0).len();
    let q3 = q2 + ri.len();
    let skip = q3 + 1;
    super::super::sim::lemma_looks_len_fail(lk, nl, q1, 0, skip);
    lemma_recpart_tail(is, fs, ri, saves, n, q2, fg, fk);
    lemma_looks(is, fs, lk, nl, q1, skip, dd(fg, fk), fg, fk);
    lemma_looks_f_first(lk, dd(fg, fk));
    lemma_looks_f_len(lk, nl, q1, skip, dd(fg, fk));
    if looks_f(lk, dd(fg, fk)).len() > 0 {
        assert(fs[q1 + 0] == looks_f(lk, dd(fg, fk))[0]);
    }
}

/// The step's record with looks is certified, given the facts after it.
#[verifier::spinoff_prover]
proof fn lemma_recpart_looks(is: Seq<Insn>, fs: Seq<Facts>, r: super::super::Record, n: int, nl: u8, q: int, fg: bool, fk: bool)
    requires
        fs.len() == is.len() <= 0x8000,
        r.looks != 0,
        0 <= n,
        at_code(is, q, super::super::sim::recpart_insns(Some(r), n, nl, q)),
        at_f(fs, q, recpart_f(Some(r), n, nl, fg, fk)),
        4 <= q < 0x7C00,
        q + super::super::sim::recpart_insns(Some(r), n, nl, q).len() < is.len(),
        sub(fs[q + super::super::sim::recpart_insns(Some(r), n, nl, q).len()], dd(fg, fk)),
    ensures
        forall|pc: int| q <= pc < q + super::super::sim::recpart_insns(Some(r), n, nl, q).len() ==> #[trigger] lok(is, fs, pc),
{
    lemma_recpart_parts(is, fs, r, n, nl, q, fg, fk);
    let ri = super::super::sim::rec_insns(r.saves, n, 0);
    lemma_recpart_mid(is, fs, r.looks, nl, ri, r.saves, n, q + 1, fg, fk);
    lemma_movz8_keeps(0, dd(fg, fk));
    lemma_uniform(is, fs, q, seq![Insn::Movz { t: 8, imm: 0 }], dd(fg, fk));
}

/// The step's record is certified, given the facts after it.
pub(crate) proof fn lemma_recpart_cert(is: Seq<Insn>, fs: Seq<Facts>, rec: Option<super::super::Record>, n: int, nl: u8, q: int, fg: bool, fk: bool)
    requires
        fs.len() == is.len() <= 0x8000,
        0 <= n,
        at_code(is, q, super::super::sim::recpart_insns(rec, n, nl, q)),
        at_f(fs, q, recpart_f(rec, n, nl, fg, fk)),
        4 <= q < 0x7C00,
        q + super::super::sim::recpart_insns(rec, n, nl, q).len() < is.len(),
        sub(fs[q + super::super::sim::recpart_insns(rec, n, nl, q).len()], dd(fg, fk)),
    ensures
        forall|pc: int| q <= pc < q + super::super::sim::recpart_insns(rec, n, nl, q).len() ==> #[trigger] lok(is, fs, pc),
{
    reveal(recpart_f);
    match rec {
        None => {},
        Some(r) => if r.looks == 0 {
            let ri = super::super::sim::rec_insns(r.saves, n, 0);
            super::super::sim::lemma_rec_len(r.saves, n, 0);
            lemma_rec_keeps(r.saves, n, 0, dd(fg, fk));
            lemma_uniform(is, fs, q, ri, dd(fg, fk));
        } else {
            lemma_recpart_looks(is, fs, r, n, nl, q, fg, fk);
        },
    }
}

/// The end code's facts from [`hd`], as `sim::endpart_insns` lays it out.
pub(crate) open spec fn endpart_f(rec: Option<super::super::Record>, n: int, nl: u8, fg: bool, fk: bool) -> Seq<Facts> {
    match rec {
        None => seq![hd(fg, fk)],
        Some(r) => looks_f(r.looks, hd(fg, fk)) + Seq::new(super::super::sim::rec_insns(r.saves, n, 0).len(), |j: int| hd(fg, fk)) + seq![hd(fg, fk)],
    }
}

/// The end code is certified, given the return's facts at `ret` ([`rok`]).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_endpart_cert(is: Seq<Insn>, fs: Seq<Facts>, rec: Option<super::super::Record>, n: int, nl: u8, q: int, ret: int, m: int, fg: bool, fk: bool)
    requires
        fs.len() == is.len() <= 0x8000,
        0 <= n,
        at_code(is, q, super::super::sim::endpart_insns(rec, n, nl, q, ret)),
        at_f(fs, q, endpart_f(rec, n, nl, fg, fk)),
        rok(is, fs, ret, m, fg, fk),
        q + endpart_f(rec, n, nl, fg, fk).len() <= m,
        4 <= q < 0x7C00,
    ensures
        forall|pc: int| q <= pc < q + super::super::sim::endpart_insns(rec, n, nl, q, ret).len() ==> #[trigger] lok(is, fs, pc),
{
    match rec {
        None => {
            reveal(rok);
            assert(is[q + 0] == super::super::sim::endpart_insns(rec, n, nl, q, ret)[0]);
            assert(fs[q + 0] == endpart_f(rec, n, nl, fg, fk)[0]);
            lemma_b_to(is, fs, q, ret, hd(fg, fk));
        },
        Some(r) => lemma_endpart_rec(is, fs, r, n, nl, q, ret, m, fg, fk),
    }
}

/// [`lemma_endpart_cert`] for a program that records: its looks, its
/// record's saves and the branch to the return.
#[verifier::spinoff_prover]
proof fn lemma_endpart_rec(is: Seq<Insn>, fs: Seq<Facts>, r: super::super::Record, n: int, nl: u8, q: int, ret: int, m: int, fg: bool, fk: bool)
    requires
        fs.len() == is.len() <= 0x8000,
        0 <= n,
        at_code(is, q, super::super::sim::endpart_insns(Some(r), n, nl, q, ret)),
        at_f(fs, q, endpart_f(Some(r), n, nl, fg, fk)),
        rok(is, fs, ret, m, fg, fk),
        q + endpart_f(Some(r), n, nl, fg, fk).len() <= m,
        4 <= q < 0x7C00,
    ensures
        forall|pc: int| q <= pc < q + super::super::sim::endpart_insns(Some(r), n, nl, q, ret).len() ==> #[trigger] lok(is, fs, pc),
{
    use super::super::sim::{looks_insns, rec_insns};
    reveal(rok);
    let lk = looks_insns(r.looks, nl, q, ret);
    let ri = rec_insns(r.saves, n, 0);
    let z = seq![Insn::B { imm: rel26(q + lk.len() + ri.len(), ret) }];
    let lf = looks_f(r.looks, hd(fg, fk));
    let rl = Seq::new(ri.len(), |j: int| hd(fg, fk));
    lemma_looks_f_len(r.looks, nl, q, ret, hd(fg, fk));
    super::super::sim::lemma_at_code_split(is, q, lk + ri, z);
    super::super::sim::lemma_at_code_split(is, q, lk, ri);
    lemma_at_f_split(fs, q, lf + rl, seq![hd(fg, fk)]);
    lemma_at_f_split(fs, q, lf, rl);
    let q2 = q + lk.len();
    let q3 = q2 + ri.len();
    assert(is[q3 + 0] == z[0]);
    assert(fs[q3 + 0] == seq![hd(fg, fk)][0]);
    lemma_b_to(is, fs, q3, ret, hd(fg, fk));
    if ri.len() > 0 {
        lemma_rec_keeps(r.saves, n, 0, hd(fg, fk));
        lemma_uniform(is, fs, q2, ri, hd(fg, fk));
    }
    assert(fs[q2] == hd(fg, fk)) by {
        if ri.len() > 0 {
            assert(fs[q2 + 0] == rl[0]);
        }
    }
    lemma_looks(is, fs, r.looks, nl, q, ret, hd(fg, fk), fg, fk);
}

/// The entry and return code (`bti c; b start; mov x0, x6; ret`) is
/// certified, given the start block's head's facts.
pub(crate) proof fn lemma_prologue(is: Seq<Insn>, fs: Seq<Facts>, hst: int)
    requires
        fs.len() == is.len() <= 0x8000,
        at_code(is, 0, seq![Insn::Bti, Insn::B { imm: rel26(1, hst) }, Insn::MovX0X6, Insn::Ret]),
        at_f(fs, 0, seq![entry_facts(), entry_facts(), rr(), rr()]),
        4 <= hst < is.len(),
        fs[hst] == hd(false, false),
    ensures
        forall|pc: int| 0 <= pc < 4 ==> #[trigger] lok(is, fs, pc),
        sub(fs[0], entry_facts()),
{
    let t = seq![Insn::Bti, Insn::B { imm: rel26(1, hst) }, Insn::MovX0X6, Insn::Ret];
    let f = seq![entry_facts(), entry_facts(), rr(), rr()];
    assert(is[0int + 0] == t[0] && is[0int + 1] == t[1] && is[0int + 2] == t[2] && is[0int + 3] == t[3]);
    assert(fs[0int + 0] == f[0] && fs[0int + 1] == f[1] && fs[0int + 2] == f[2] && fs[0int + 3] == f[3]);
    lemma_rel26(1, hst);
    assert(lok(is, fs, 0));
    assert(lok(is, fs, 1));
    assert(lok(is, fs, 2));
    assert(lok(is, fs, 3));
}


/// A vector scan's constants keep any facts.
pub(super) proof fn lemma_pre_keeps(sh: super::super::vsim::VShape, f: Facts)
    ensures
        keeps(super::super::vsim::pre_insns(sh), f),
{
    reveal(keeps);
}

/// A vector scan's ranges keep any facts.
proof fn lemma_mask_keeps(sh: super::super::vsim::VShape, n: int, f: Facts)
    requires
        0 <= n,
    ensures
        keeps(super::super::vsim::mask_insns(sh, n), f),
    decreases n,
{
    if n > 0 {
        lemma_mask_keeps(sh, n - 1, f);
        lemma_range_keeps(sh, n - 1, f);
        lemma_keeps_cat(super::super::vsim::mask_insns(sh, n - 1), super::super::vsim::range_insns(sh, n - 1), f);
    } else {
        reveal(keeps);
    }
}

/// A vector scan's range's code keeps any facts.
proof fn lemma_range_keeps(sh: super::super::vsim::VShape, k: int, f: Facts)
    ensures
        keeps(super::super::vsim::range_insns(sh, k), f),
{
    let t = super::super::vsim::range_insns(sh, k);
    assert forall|j: int| 0 <= j < t.len() implies {
        let i = #[trigger] t[j];
        &&& (i is VSub || i is VCmhs || i is VCmhi || i is VOrr || i is VAnd)
    } by {}
    lemma_vec_keeps(t, f);
}

/// Vector instructions keep any facts.
proof fn lemma_vec_keeps(t: Seq<Insn>, f: Facts)
    requires
        forall|j: int| 0 <= j < t.len() ==> {
            let i = #[trigger] t[j];
            &&& (i is VSub || i is VCmhs || i is VCmhi || i is VOrr || i is VAnd)
        },
    ensures
        keeps(t, f),
{
    reveal(keeps);
}

/// A vector scan's loop's facts: its head from [`hd`], the ranges and the
/// tail from [`vt`], and from the found mask on, [`vt`] and the count's
/// bound.
pub(crate) open spec fn loop_f(nr: int, fg: bool, fk: bool) -> Seq<Facts> {
    seq![hd(fg, fk), Facts { d10: true, ..hd(fg, fk) }, Facts { d10: true, f16: true, ..hd(fg, fk) }, Facts { d10: true, f16: true, r16: true, ..hd(fg, fk) }]
        + Seq::new(super::super::vsim::mlen(nr) as nat, |j: int| vt(fg, fk)) + seq![vt(fg, fk), vt(fg, fk), vt(fg, fk), vt(fg, fk), Facts { le: true, nz: true, inc: true, ..hd(fg, fk) }]
        + seq![vt(fg, fk), vt(fg, fk), Facts { c64: true, ..vt(fg, fk) }]
}

/// A vector scan's loop at `top`, into the scalar loop at `h`, is
/// certified.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_loop_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: super::super::vsim::VShape, top: int, h: int, fg: bool, fk: bool)
    requires
        fs.len() == is.len() <= 0x8000,
        super::super::vsim::shape_wf(sh),
        at_code(is, top, super::super::vsim::loop_insns(sh, top, h)),
        at_f(fs, top, loop_f(sh.nr, fg, fk)),
        h == top + 3 * sh.nr + 11,
        h < is.len(),
        fs[h] == hd(fg, fk),
        0 <= top,
    ensures
        forall|pc: int| top <= pc < h ==> #[trigger] lok(is, fs, pc),
{
    use super::super::vsim::{head4, mask_insns, tail_insns, mlen, lemma_mask_len};
    let nr = sh.nr;
    lemma_mask_len(sh, nr);
    let h4 = head4(top, h);
    let mk = mask_insns(sh, nr);
    let tl = tail_insns(sh, top);
    let f4 = seq![hd(fg, fk), Facts { d10: true, ..hd(fg, fk) }, Facts { d10: true, f16: true, ..hd(fg, fk) }, Facts { d10: true, f16: true, r16: true, ..hd(fg, fk) }];
    let fm = Seq::new(mlen(nr) as nat, |j: int| vt(fg, fk));
    let ft = seq![vt(fg, fk), vt(fg, fk), vt(fg, fk), vt(fg, fk), Facts { le: true, nz: true, inc: true, ..hd(fg, fk) }];
    let ff = seq![vt(fg, fk), vt(fg, fk), Facts { c64: true, ..vt(fg, fk) }];
    super::super::sim::lemma_at_code_split(is, top, h4 + mk, tl);
    super::super::sim::lemma_at_code_split(is, top, h4, mk);
    lemma_at_f_split(fs, top, f4 + fm + ft, ff);
    lemma_at_f_split(fs, top, f4 + fm, ft);
    lemma_at_f_split(fs, top, f4, fm);
    let qm = top + 4;
    let q = top + 3 + 3 * nr;
    assert(qm + mk.len() == q);
    // The head: `sub x10, x1, x2; cmp x10, #16; b.lo h; ldr q0, [x0, x2]`.
    lemma_rel19(top + 2, h);
    assert forall|j: int| 0 <= j < 4 implies is[top + j] == h4[j] && fs[top + j] == f4[j] by {}
    assert(fs[qm] == vt(fg, fk)) by {
        if mk.len() > 0 {
            assert(fs[qm + 0] == fm[0]);
        } else {
            assert(fs[q + 0] == ft[0]);
        }
    }
    assert(lok(is, fs, top));
    assert(lok(is, fs, top + 1));
    assert(lok(is, fs, top + 2));
    assert(lok(is, fs, top + 3));
    // The ranges.
    if mk.len() > 0 {
        lemma_mask_keeps(sh, nr, vt(fg, fk));
        assert(fs[q] == vt(fg, fk)) by {
            assert(fs[q + 0] == ft[0]);
        }
        lemma_uniform(is, fs, qm, mk, vt(fg, fk));
    }
    // The tail: `shrn; fmov x10, d5; cbnz x10, found; add x2, x2, #16; b
    // top`, and at `found`: `rbit; clz; add x2, x2, x10, lsr #2`, into
    // `h`.
    lemma_rel19(q + 2, q + 5);
    lemma_rel26(q + 4, top);
    assert forall|j: int| 0 <= j < 5 implies is[q + j] == tl[j] && fs[q + j] == ft[j] by {}
    assert forall|j: int| 0 <= j < 3 implies is[q + 5 + j] == tl[5 + j] && fs[q + 5 + j] == ff[j] by {
        assert(is[q + (5 + j)] == tl[5 + j]);
    }
    assert(fs[top] == hd(fg, fk));
    assert(lok(is, fs, q));
    assert(lok(is, fs, q + 1));
    assert(lok(is, fs, q + 2));
    assert(lok(is, fs, q + 3));
    assert(lok(is, fs, q + 4));
    assert(lok(is, fs, q + 5));
    assert(lok(is, fs, q + 6));
    assert(lok(is, fs, q + 7));
    assert forall|pc: int| top <= pc < h implies #[trigger] lok(is, fs, pc) by {
        if pc >= q + 5 {
            assert(pc == q + 5 || pc == q + 6 || pc == q + 7);
        } else if pc >= q {
            assert(pc == q || pc == q + 1 || pc == q + 2 || pc == q + 3 || pc == q + 4);
        }
    }
}

/// The gate's advance at `g` and the vector scan's constants after it are
/// certified, given the loop's facts at `top`.
pub(crate) proof fn lemma_scan_pre(is: Seq<Insn>, fs: Seq<Facts>, sh: super::super::vsim::VShape, g: int, fg: bool, fk: bool)
    requires
        fs.len() == is.len() <= 0x8000,
        super::super::vsim::shape_wf(sh),
        0 <= g,
        is[g] == Insn::AddX2,
        fs[g] == dd(fg, fk),
        at_code(is, g + 1, super::super::vsim::pre_insns(sh)),
        at_f(fs, g + 1, Seq::new(2 * sh.nr as nat, |j: int| hd(fg, fk))),
        g + 1 + 2 * sh.nr < is.len(),
        fs[g + 1 + 2 * sh.nr] == hd(fg, fk),
    ensures
        forall|pc: int| g <= pc < g + 1 + 2 * sh.nr ==> #[trigger] lok(is, fs, pc),
{
    let t = super::super::vsim::pre_insns(sh);
    lemma_pre_keeps(sh, hd(fg, fk));
    lemma_uniform(is, fs, g + 1, t, hd(fg, fk));
    assert(fs[g + 1 + 0] == hd(fg, fk));
    assert(lok(is, fs, g));
}


/// The looks' facts start with `s`.
proof fn lemma_looks_f_first(lk: u8, s: Facts)
    ensures
        looks_f(lk, s).len() > 0 ==> looks_f(lk, s)[0] == s,
{
}

/// An edge's facts start with [`dd`], and are as long as its code.
pub(crate) proof fn lemma_edge_f(e: super::super::Edge, rec: Option<super::super::Record>, nl: u8, wd: int, q: int, head: int, ret: int, fg: bool, fk: bool)
    ensures
        edge_f(e, rec, nl, wd, fg, fk).len() == super::super::sim::edge_insns(e, rec, nl, wd, q, ret, head).len(),
        edge_f(e, rec, nl, wd, fg, fk).len() > 0,
        edge_f(e, rec, nl, wd, fg, fk)[0] == dd(fg, fk),
{
    reveal(edge_f);
    match e {
        super::super::Edge::Stop => {},
        super::super::Edge::Go { looks, saves, wins, .. } => {
            let w = super::super::sim::wins_insns(wins, rec, 0, 0);
            if !(wins && rec is Some && rec->0.looks == 0) {
                let wq = super::super::sim::wins_insns(wins, rec, q, ret);
                assert(w.len() == wq.len());
                lemma_looks_f_len(looks, nl, q + wq.len(), ret, dd(fg, fk));
                lemma_looks_f_first(looks, dd(fg, fk));
                let wf = Seq::new(w.len(), |j: int| dd(fg, fk));
                let lf = fpart(looks != 0, looks_f(looks, dd(fg, fk)));
                let sf = Seq::new(super::super::sim::save_insns(saves, 0, wd).len(), |j: int| dd(fg, fk));
                let tf = seq![dd(fg, fk), moved_f(fg, fk)];
                let all = wf + lf + sf + tf;
                assert(all[0] == dd(fg, fk)) by {
                    if wf.len() > 0 {
                        assert(all[0] == wf[0]);
                    } else if lf.len() > 0 {
                        assert(all[0] == lf[0]);
                    } else if sf.len() > 0 {
                        assert(all[0] == sf[0]);
                    } else {
                        assert(all[0] == tf[0]);
                    }
                }
            }
        },
    }
}

/// The step's record's facts start with [`dd`], and are as long as its
/// code.
pub(crate) proof fn lemma_recpart_f(rec: Option<super::super::Record>, n: int, nl: u8, q: int, fg: bool, fk: bool)
    requires
        0 <= n,
    ensures
        recpart_f(rec, n, nl, fg, fk).len() == super::super::sim::recpart_insns(rec, n, nl, q).len(),
        recpart_f(rec, n, nl, fg, fk).len() > 0 ==> recpart_f(rec, n, nl, fg, fk)[0] == dd(fg, fk),
{
    reveal(recpart_f);
    match rec {
        None => {},
        Some(r) => {
            super::super::sim::lemma_rec_len(r.saves, n, 0);
            if r.looks != 0 {
                let ri = super::super::sim::rec_insns(r.saves, n, 0);
                let skip = q + 1 + super::super::sim::looks_insns(r.looks, nl, q + 1, 0).len() + ri.len() + 1;
                lemma_looks_f_len(r.looks, nl, q + 1, skip, dd(fg, fk));
                super::super::sim::lemma_looks_len_fail(r.looks, nl, q + 1, 0, skip);
                let all = seq![dd(fg, fk)] + looks_f(r.looks, dd(fg, fk)) + Seq::new(ri.len(), |j: int| dd(fg, fk)) + seq![dd(fg, fk)];
                assert(all[0] == dd(fg, fk));
            }
        },
    }
}

/// The end code's facts start with [`hd`], and are as long as its code.
pub(crate) proof fn lemma_endpart_f(rec: Option<super::super::Record>, n: int, nl: u8, q: int, ret: int, fg: bool, fk: bool)
    requires
        0 <= n,
    ensures
        endpart_f(rec, n, nl, fg, fk).len() == super::super::sim::endpart_insns(rec, n, nl, q, ret).len(),
        endpart_f(rec, n, nl, fg, fk)[0] == hd(fg, fk),
{
    match rec {
        None => {},
        Some(r) => {
            let ri = super::super::sim::rec_insns(r.saves, n, 0);
            lemma_looks_f_len(r.looks, nl, q, ret, hd(fg, fk));
            lemma_looks_f_first(r.looks, hd(fg, fk));
            let lf = looks_f(r.looks, hd(fg, fk));
            let rl = Seq::new(ri.len(), |j: int| hd(fg, fk));
            let all = lf + rl + seq![hd(fg, fk)];
            assert(all[0] == hd(fg, fk)) by {
                if lf.len() > 0 {
                    assert(all[0] == lf[0]);
                } else if rl.len() > 0 {
                    assert(all[0] == rl[0]);
                } else {
                    assert(all[0] == seq![hd(fg, fk)][0]);
                }
            }
        },
    }
}

/// The arms' edges' facts from arm `j` on.
#[verifier::opaque]
pub(crate) open spec fn arms_f(blk: super::super::Block, nl: u8, wd: int, j: int, fg: bool, fk: bool) -> Seq<Facts>
    decreases blk.arms@.len() - j,
{
    if j >= blk.arms@.len() || j < 0 {
        seq![]
    } else {
        edge_f(blk.arms@[j].1, blk.record, nl, wd, fg, fk) + arms_f(blk, nl, wd, j + 1, fg, fk)
    }
}

/// The arms' edges from arm `j` on are certified.
proof fn lemma_arms_cert(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    blk: super::super::Block,
    nl: u8, wd: int,
    ep: Seq<usize>,
    heads: Seq<int>,
    end: int,
    j: int, ret: int, fg: bool, fk: bool)
    requires
        fs.len() == is.len() <= 0x8000,
        0 <= j <= blk.arms@.len(),
        ep.len() == blk.arms@.len() + 1,
        j < blk.arms@.len() ==> at_f(fs, ep[j] as int, arms_f(blk, nl, wd, j, fg, fk)),
        j == blk.arms@.len() ==> true,
        forall|k: int|
            0 <= k < blk.arms@.len() - 1 ==> #[trigger] ep[k + 1] == ep[k] + super::super::sim::edge_insns(
                blk.arms@[k].1,
                blk.record,
                nl,
                wd,
                0,
                0,
                0,
            ).len(),
        blk.arms@.len() > 0 ==> end == ep[blk.arms@.len() - 1] + super::super::sim::edge_insns(
            blk.arms@[blk.arms@.len() - 1].1,
            blk.record,
            nl,
            wd,
            0,
            0,
            0,
        ).len(),
        forall|k: int| 0 <= k < blk.arms@.len() ==> 4 <= #[trigger] ep[k] < 0x7C00,
        forall|k: int| 0 <= k < blk.arms@.len() ==> (#[trigger] ep[k]) + super::super::sim::edge_insns(blk.arms@[k].1, blk.record, nl, wd, 0, 0, 0).len() <= end,
        super::arms_at(is, blk, nl, wd, ep, heads, blk.arms@.len() as int, ret),
        forall|k: int|
            0 <= k < blk.arms@.len() ==> 0 <= #[trigger] super::super::sim::head_of(blk.arms@[k].1, heads, ret) < is.len() && ((blk.arms@[k].1) is Go ==> fs[super::super::sim::head_of(blk.arms@[k].1, heads, ret)] == hd(fg, fk)),
        rok(is, fs, ret, end, fg, fk),
    ensures
        j < blk.arms@.len() ==> forall|pc: int| ep[j] <= pc < end ==> #[trigger] lok(is, fs, pc),
    decreases blk.arms@.len() - j,
{
    reveal(arms_f);
    let na = blk.arms@.len() as int;
    if j < na {
        let e = blk.arms@[j].1;
        let q = ep[j] as int;
        let hdj = super::super::sim::head_of(e, heads, ret);
        assert(super::edge_at(is, e, blk.record, nl, wd, q, heads, ret));
        lemma_edge_f(e, blk.record, nl, wd, q, hdj, ret, fg, fk);
        super::lemma_edge_len_any(e, blk.record, nl, wd, q, ret, hdj);
        lemma_at_f_split(fs, q, edge_f(e, blk.record, nl, wd, fg, fk), arms_f(blk, nl, wd, j + 1, fg, fk));
        lemma_edge_cert(is, fs, e, blk.record, nl, wd, q, hdj, ret, end, fg, fk);
        if j + 1 < na {
            assert(ep[j + 1] == ep[j] + super::super::sim::edge_insns(e, blk.record, nl, wd, 0, 0, 0).len());
            lemma_arms_cert(is, fs, blk, nl, wd, ep, heads, end, j + 1, ret, fg, fk);
        }
    }
}


/// A gated block's gate and scan's facts.
#[verifier::opaque]
pub(crate) open spec fn gate_ff(rd: int, nr: int, fg: bool, fk: bool) -> Seq<Facts> {
    head_f(fg, fk) + Seq::new(rd as nat, |j: int| dd(fg, fk)) + seq![dd(fg, fk)] + Seq::new(2 * nr as nat, |j: int| hd(fg, fk)) + loop_f(nr, fg, fk)
}

/// A block's scalar loop's facts.
#[verifier::opaque]
pub(crate) open spec fn scalar_ff(runs: bool, rd: int, fg: bool, fk: bool) -> Seq<Facts> {
    head_f(fg, fk) + if runs {
        Seq::new(rd as nat, |j: int| dd(fg, fk)) + seq![dd(fg, fk), moved_f(fg, fk)]
    } else {
        seq![]
    }
}

/// A block's facts up to its step's dispatch, as `emit::emit_front` lays
/// the code out: the gate and scan, the scalar loop and the record.
#[verifier::opaque]
pub(crate) open spec fn front_f(blk: super::super::Block, n: int, nl: u8, pl: super::Plan, fg: bool, fk: bool) -> Seq<Facts> {
    let nr = pl.lo@.len() as int;
    let runs = blk.run@.len() > 0;
    let rd = if runs { super::super::dispatch::dsize(pl.run) } else { 0 };
    (if nr > 0 { gate_ff(rd, nr, fg, fk) } else { seq![] }) + scalar_ff(runs, rd, fg, fk) + recpart_f(blk.record, n, nl, fg, fk)
}

/// The front's facts, split into its parts.
proof fn lemma_front_split(fs: Seq<Facts>, blk: super::super::Block, n: int, nl: u8, pl: super::Plan, h0: int, fg: bool, fk: bool)
    requires
        at_f(fs, h0, front_f(blk, n, nl, pl, fg, fk)),
        pl.lo@.len() > 0 ==> gate_ff(if blk.run@.len() > 0 { super::super::dispatch::dsize(pl.run) } else { 0 }, pl.lo@.len() as int, fg, fk).len() == pl.h,
        pl.lo@.len() == 0 ==> pl.h == 0,
        pl.at == pl.h + scalar_ff(blk.run@.len() > 0, if blk.run@.len() > 0 { super::super::dispatch::dsize(pl.run) } else { 0 }, fg, fk).len(),
    ensures
        pl.lo@.len() > 0 ==> at_f(fs, h0, gate_ff(if blk.run@.len() > 0 { super::super::dispatch::dsize(pl.run) } else { 0 }, pl.lo@.len() as int, fg, fk)),
        at_f(fs, h0 + pl.h, scalar_ff(blk.run@.len() > 0, if blk.run@.len() > 0 { super::super::dispatch::dsize(pl.run) } else { 0 }, fg, fk)),
        at_f(fs, h0 + pl.at, recpart_f(blk.record, n, nl, fg, fk)),
{
    reveal(front_f);
    let nr = pl.lo@.len() as int;
    let runs = blk.run@.len() > 0;
    let rd = if runs { super::super::dispatch::dsize(pl.run) } else { 0 };
    let gate = if nr > 0 { gate_ff(rd, nr, fg, fk) } else { seq![] };
    lemma_at_f_split(fs, h0, gate + scalar_ff(runs, rd, fg, fk), recpart_f(blk.record, n, nl, fg, fk));
    lemma_at_f_split(fs, h0, gate, scalar_ff(runs, rd, fg, fk));
}

/// A block's facts from its step's dispatch, as `emit::emit_back` lays the
/// code out: the dispatch, the edges and the end code.
#[verifier::opaque]
pub(crate) open spec fn back_f(blk: super::super::Block, n: int, nl: u8, wd: int, pl: super::Plan, fg: bool, fk: bool) -> Seq<Facts> {
    Seq::new(super::super::dispatch::dsize(pl.step) as nat, |j: int| dd(fg, fk)) + edge_f(blk.default, blk.record, nl, wd, fg, fk) + arms_f(blk, nl, wd, 0, fg, fk)
        + endpart_f(blk.end, n, nl, fg, fk)
}


/// [`super::gate_facts`], opaque: what the gate's lemma unfolds alone.
#[verifier::opaque]
spec fn gate_o(is: Seq<Insn>, run: super::super::dispatch::Disp, sh: super::super::vsim::VShape, h0: int, g: int, h: int, end: int, step: int) -> bool {
    super::gate_facts(is, run, sh, h0, g, h, end, step)
}

/// [`super::scalar_facts`], opaque.
#[verifier::opaque]
pub(super) open spec fn scalar_o(is: Seq<Insn>, run: super::super::dispatch::Disp, runs: bool, h: int, next: int, step: int, end: int) -> bool {
    super::scalar_facts(is, run, runs, h, next, step, end)
}

/// The step's record's code at `q`, opaque.
#[verifier::opaque]
spec fn rec_o(is: Seq<Insn>, rec: Option<super::super::Record>, n: int, nl: u8, q: int) -> bool {
    at_code(is, q, super::super::sim::recpart_insns(rec, n, nl, q))
}

/// [`super::front_facts`], opaque.
#[verifier::opaque]
pub(super) open spec fn front_o(is: Seq<Insn>, blk: super::super::Block, n: int, nl: u8, pl: super::Plan, h0: int) -> bool {
    super::front_facts(is, blk, n, nl, pl, h0)
}

/// The front's code facts, each opaque.
proof fn lemma_front_pieces(is: Seq<Insn>, blk: super::super::Block, n: int, nl: u8, pl: super::Plan, h0: int)
    requires
        front_o(is, blk, n, nl, pl, h0),
    ensures
        pl.lo@.len() > 0 ==> gate_o(is, pl.run, super::plan_shape(pl), h0, h0 + pl.g, h0 + pl.h, h0 + pl.end, h0 + pl.at),
        scalar_o(is, pl.run, blk.run@.len() > 0, h0 + pl.h, h0 + pl.next, h0 + pl.at, h0 + pl.end),
        rec_o(is, blk.record, n, nl, h0 + pl.at),
{
    reveal(front_o);
    reveal(gate_o);
    reveal(scalar_o);
    reveal(rec_o);
}

/// A gated block's gate and vector scan are certified.
#[verifier::spinoff_prover]
proof fn lemma_gate_cert(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    run: super::super::dispatch::Disp,
    sh: super::super::vsim::VShape,
    h0: int,
    g: int,
    h: int,
    step: int,
    end: int,
    cc: int, fg: bool, fk: bool)
    requires
        fs.len() == is.len() <= 0x8000,
        super::super::vsim::shape_wf(sh),
        super::super::dispatch::disp_wf(run, cc, 2),
        cc <= 256,
        g == h0 + 4 + super::super::dispatch::dsize(run),
        h == g + 1 + 5 * sh.nr + 11,
        h < step < end < is.len(),
        gate_o(is, run, sh, h0, g, h, end, step),
        at_f(
            fs,
            h0,
            gate_ff(super::super::dispatch::dsize(run), sh.nr, fg, fk),
        ),
        4 <= h0,
        fs[h] == hd(fg, fk),
        fs[step] == dd(fg, fk),
        fs[end] == hd(fg, fk),
    ensures
        forall|pc: int| h0 <= pc < h ==> #[trigger] lok(is, fs, pc),
{
    let nr = sh.nr;
    reveal(gate_ff);
    reveal(gate_o);
    let rd = super::super::dispatch::dsize(run);
    let top = g + 1 + 2 * nr;
    let f1 = head_f(fg, fk);
    let f2 = Seq::new(rd as nat, |j: int| dd(fg, fk));
    let f3 = seq![dd(fg, fk)];
    let f4 = Seq::new(2 * nr as nat, |j: int| hd(fg, fk));
    let f5 = loop_f(nr, fg, fk);
    lemma_at_f_split(fs, h0, f1 + f2 + f3 + f4, f5);
    lemma_at_f_split(fs, h0, f1 + f2 + f3, f4);
    lemma_at_f_split(fs, h0, f1 + f2, f3);
    lemma_at_f_split(fs, h0, f1, f2);
    assert(fs[h0 + 4 + 0] == f2[0]);
    assert(fs[g + 0] == f3[0]);
    assert(fs[top + 0] == f5[0]);
    lemma_head(is, fs, h0, end, fg, fk);
    lemma_all_f(fs, h0 + 4, rd, dd(fg, fk));
    let pos = seq![g as usize, step as usize];
    lemma_disp_cert(is, fs, h0 + 4, run, pos, cc, g, fg, fk);
    lemma_scan_pre(is, fs, sh, g, fg, fk);
    lemma_loop_cert(is, fs, sh, top, h, fg, fk);
}

/// A block's scalar loop (its head, and with a run its dispatch and loop
/// back) is certified.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_scalar_cert(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    run: super::super::dispatch::Disp,
    runs: bool,
    h: int,
    next: int,
    step: int,
    end: int,
    cc: int, fg: bool, fk: bool)
    requires
        fs.len() == is.len() <= 0x8000,
        runs ==> super::super::dispatch::disp_wf(run, cc, 2) && next == h + 4 + super::super::dispatch::dsize(run) && step == next + 2,
        !runs ==> step == h + 4,
        cc <= 256,
        step < end < is.len(),
        scalar_o(is, run, runs, h, next, step, end),
        at_f(fs, h, scalar_ff(runs, if runs { super::super::dispatch::dsize(run) } else { 0 }, fg, fk)),
        2 <= h,
        fs[step] == dd(fg, fk),
        fs[end] == hd(fg, fk),
    ensures
        forall|pc: int| h <= pc < step ==> #[trigger] lok(is, fs, pc),
        fs[h] == hd(fg, fk),
{
    reveal(scalar_ff);
    reveal(scalar_o);
    let rf = if runs { Seq::new(super::super::dispatch::dsize(run) as nat, |j: int| dd(fg, fk)) + seq![dd(fg, fk), moved_f(fg, fk)] } else { seq![] };
    assert(scalar_ff(runs, if runs { super::super::dispatch::dsize(run) } else { 0 }, fg, fk) == head_f(fg, fk) + rf);
    lemma_at_f_split(fs, h, head_f(fg, fk), rf);
    assert(fs[h + 0] == head_f(fg, fk)[0]);
    lemma_head(is, fs, h, end, fg, fk);
    if runs {
        let rd = super::super::dispatch::dsize(run);
        let f2 = Seq::new(rd as nat, |j: int| dd(fg, fk));
        lemma_at_f_split(fs, h + 4, f2, seq![dd(fg, fk), moved_f(fg, fk)]);
        lemma_all_f(fs, h + 4, rd, dd(fg, fk));
        assert(fs[next + 0] == dd(fg, fk));
        lemma_disp_cert(is, fs, h + 4, run, seq![next as usize, step as usize], cc, next, fg, fk);
        lemma_next(is, fs, next, h, fg, fk);
    }
}

/// [`scalar_o`] from the facts it wraps.
pub(super) proof fn lemma_scalar_o(is: Seq<Insn>, run: super::super::dispatch::Disp, runs: bool, h: int, next: int, step: int, end: int)
    requires
        super::scalar_facts(is, run, runs, h, next, step, end),
    ensures
        scalar_o(is, run, runs, h, next, step, end),
{
    reveal(scalar_o);
}

/// [`lemma_recpart_cert`] from [`rec_o`].
proof fn lemma_recpart_o(is: Seq<Insn>, fs: Seq<Facts>, rec: Option<super::super::Record>, n: int, nl: u8, q: int, fg: bool, fk: bool)
    requires
        fs.len() == is.len() <= 0x8000,
        0 <= n,
        rec_o(is, rec, n, nl, q),
        at_f(fs, q, recpart_f(rec, n, nl, fg, fk)),
        4 <= q < 0x7C00,
        q + recpart_f(rec, n, nl, fg, fk).len() < is.len(),
        sub(fs[q + recpart_f(rec, n, nl, fg, fk).len()], dd(fg, fk)),
    ensures
        forall|pc: int| q <= pc < q + recpart_f(rec, n, nl, fg, fk).len() ==> #[trigger] lok(is, fs, pc),
        recpart_f(rec, n, nl, fg, fk).len() > 0 ==> fs[q] == dd(fg, fk),
{
    reveal(rec_o);
    lemma_recpart_f(rec, n, nl, q, fg, fk);
    if recpart_f(rec, n, nl, fg, fk).len() > 0 {
        assert(fs[q + 0] == recpart_f(rec, n, nl, fg, fk)[0]);
    }
    lemma_recpart_cert(is, fs, rec, n, nl, q, fg, fk);
}

/// A gate and scan's facts are as long as their code.
proof fn lemma_gate_len(rd: int, nr: int, fg: bool, fk: bool)
    requires
        0 <= rd,
        1 <= nr <= 4,
    ensures
        gate_ff(rd, nr, fg, fk).len() == 4 + rd + 1 + 5 * nr + 11,
{
    reveal(gate_ff);
    super::super::vsim::lemma_mask_len(super::super::vsim::VShape { nr, exit: false, lo: seq![], w: seq![] }, nr);
}

/// The labels and plans the front of a block's layout gives.
proof fn lemma_front_lay(p: super::super::Program, blk: super::super::Block, pl: super::Plan, cc: int, fg: bool, fk: bool)
    requires
        !pl.stop,
        super::plan_vec_ok(p, blk, pl),
        super::plan_disp_ok(blk, cc, pl),
        super::plan_lay_ok(blk, p.slots as int, p.newline, p.width_spec() as int, pl),
    ensures
        ({
            let nr = pl.lo@.len() as int;
            let runs = blk.run@.len() > 0;
            let rd = if runs { super::super::dispatch::dsize(pl.run) } else { 0 };
            &&& nr > 0 ==> runs && super::super::vsim::shape_wf(super::plan_shape(pl)) && pl.g == 4 + rd && pl.h == pl.g + 1 + 5 * nr + 11
            &&& nr == 0 ==> pl.h == 0
            &&& runs ==> super::super::dispatch::disp_wf(pl.run, cc, 2) && pl.next == pl.h + 4 + rd && pl.at == pl.next + 2
            &&& !runs ==> pl.at == pl.h + 4
            &&& pl.a == pl.at + recpart_f(blk.record, p.slots as int, p.newline, fg, fk).len()
            &&& pl.at == pl.h + scalar_ff(runs, rd, fg, fk).len()
            &&& pl.a < pl.end < pl.len
            &&& super::plan_shape(pl).nr == nr
        }),
{
    let n = p.slots as int;
    let nl = p.newline;
    let wd = p.width_spec() as int;
    super::lemma_lay(blk, n, nl, wd, pl);
    super::lemma_disps(blk, cc, pl);
    super::lemma_vec(p, blk, pl);
    super::lemma_order(blk, n, nl, wd, pl, cc);
    lemma_recpart_f(blk.record, n, nl, 0, fg, fk);
    reveal(scalar_ff);
}

/// A block's code up to its step's dispatch is certified.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_front_cert(is: Seq<Insn>, fs: Seq<Facts>, p: super::super::Program, blk: super::super::Block, pl: super::Plan, h0: int, cc: int, fg: bool, fk: bool)
    requires
        fs.len() == is.len() <= 0x8000,
        !pl.stop,
        cc <= 256,
        p.slots <= 32,
        super::plan_vec_ok(p, blk, pl),
        super::plan_disp_ok(blk, cc, pl),
        super::plan_lay_ok(blk, p.slots as int, p.newline, p.width_spec() as int, pl),
        front_o(is, blk, p.slots as int, p.newline, pl, h0),
        at_f(fs, h0, front_f(blk, p.slots as int, p.newline, pl, fg, fk)),
        4 <= h0,
        h0 + pl.len <= is.len(),
        h0 + pl.len <= super::EMIT_MAX,
        fs[h0 + pl.a] == dd(fg, fk),
        fs[h0 + pl.end] == hd(fg, fk),
    ensures
        forall|pc: int| h0 <= pc < h0 + pl.a ==> #[trigger] lok(is, fs, pc),
{
    let n = p.slots as int;
    let nl = p.newline;
    lemma_front_lay(p, blk, pl, cc, fg, fk);
    let nr = pl.lo@.len() as int;
    let runs = blk.run@.len() > 0;
    let rd = if runs { super::super::dispatch::dsize(pl.run) } else { 0 };
    let h = h0 + pl.h;
    let step = h0 + pl.at;
    let end = h0 + pl.end;
    super::super::vsim::lemma_mask_len(super::plan_shape(pl), nr);
    if nr > 0 {
        lemma_gate_len(rd, nr, fg, fk);
    }
    lemma_front_split(fs, blk, n, nl, pl, h0, fg, fk);
    lemma_front_pieces(is, blk, n, nl, pl, h0);
    lemma_recpart_o(is, fs, blk.record, n, nl, step, fg, fk);
    assert(fs[step] == dd(fg, fk));
    assert(step < end < is.len());
    assert(4 <= h);
    assert(runs ==> super::super::dispatch::disp_wf(pl.run, cc, 2) && h0 + pl.next == h + 4 + super::super::dispatch::dsize(pl.run) && step == h0 + pl.next + 2);
    assert(!runs ==> step == h + 4);
    lemma_scalar_cert(is, fs, pl.run, runs, h, h0 + pl.next, step, end, cc, fg, fk);
    if nr > 0 {
        lemma_gate_cert(is, fs, pl.run, super::plan_shape(pl), h0, h0 + pl.g, h, step, end, cc, fg, fk);
    }
}


/// [`super::back_facts`], opaque.
#[verifier::opaque]
pub(super) open spec fn back_o(is: Seq<Insn>, blk: super::super::Block, n: int, nl: u8, wd: int, pl: super::Plan, h0: int, heads: Seq<int>, ret: int) -> bool {
    super::back_facts(is, blk, n, nl, wd, pl, h0, heads, ret)
}

/// The default edge's code, opaque.
#[verifier::opaque]
spec fn edge_o(is: Seq<Insn>, e: super::super::Edge, rec: Option<super::super::Record>, nl: u8, wd: int, q: int, heads: Seq<int>, ret: int) -> bool {
    super::edge_at(is, e, rec, nl, wd, q, heads, ret)
}

/// The end code, opaque.
#[verifier::opaque]
spec fn end_o(is: Seq<Insn>, rec: Option<super::super::Record>, n: int, nl: u8, q: int, ret: int) -> bool {
    at_code(is, q, super::super::sim::endpart_insns(rec, n, nl, q, ret))
}

/// The arms' code, opaque.
#[verifier::opaque]
spec fn arms_o(is: Seq<Insn>, blk: super::super::Block, nl: u8, wd: int, ep: Seq<usize>, heads: Seq<int>, ret: int) -> bool {
    super::arms_at(is, blk, nl, wd, ep, heads, blk.arms@.len() as int, ret)
}

/// The back's code facts, each opaque.
proof fn lemma_back_pieces(is: Seq<Insn>, blk: super::super::Block, n: int, nl: u8, wd: int, pl: super::Plan, h0: int, heads: Seq<int>, ret: int)
    requires
        back_o(is, blk, n, nl, wd, pl, h0, heads, ret),
    ensures
        super::super::dispatch::disp_at(is, h0 + pl.a, pl.step, super::eabs(pl, h0)),
        edge_o(is, blk.default, blk.record, nl, wd, super::eabs(pl, h0)[blk.arms@.len() as int] as int, heads, ret),
        arms_o(is, blk, nl, wd, super::eabs(pl, h0), heads, ret),
        end_o(is, blk.end, n, nl, h0 + pl.end, ret),
{
    reveal(back_o);
    reveal(edge_o);
    reveal(end_o);
    reveal(arms_o);
}

/// The back's facts, split into its parts.
proof fn lemma_back_split(fs: Seq<Facts>, blk: super::super::Block, n: int, nl: u8, wd: int, pl: super::Plan, q: int, def: int, arms: int, end: int, fg: bool, fk: bool)
    requires
        at_f(fs, q, back_f(blk, n, nl, wd, pl, fg, fk)),
        def == q + super::super::dispatch::dsize(pl.step),
        arms == def + edge_f(blk.default, blk.record, nl, wd, fg, fk).len(),
        end == arms + arms_f(blk, nl, wd, 0, fg, fk).len(),
    ensures
        at_f(fs, q, Seq::new(super::super::dispatch::dsize(pl.step) as nat, |j: int| dd(fg, fk))),
        at_f(fs, def, edge_f(blk.default, blk.record, nl, wd, fg, fk)),
        at_f(fs, arms, arms_f(blk, nl, wd, 0, fg, fk)),
        at_f(fs, end, endpart_f(blk.end, n, nl, fg, fk)),
{
    reveal(back_f);
    let d = Seq::new(super::super::dispatch::dsize(pl.step) as nat, |j: int| dd(fg, fk));
    let e = edge_f(blk.default, blk.record, nl, wd, fg, fk);
    let a = arms_f(blk, nl, wd, 0, fg, fk);
    lemma_at_f_split(fs, q, d + e + a, endpart_f(blk.end, n, nl, fg, fk));
    lemma_at_f_split(fs, q, d + e, a);
    lemma_at_f_split(fs, q, d, e);
}

/// The arms' facts from arm `j`: as long as their code, each edge's
/// starting with [`dd`].
#[verifier::spinoff_prover]
proof fn lemma_arms_f(fs: Seq<Facts>, blk: super::super::Block, nl: u8, wd: int, ep: Seq<usize>, end: int, j: int, fg: bool, fk: bool)
    requires
        0 <= j <= blk.arms@.len(),
        ep.len() == blk.arms@.len() + 1,
        j < blk.arms@.len() ==> at_f(fs, ep[j] as int, arms_f(blk, nl, wd, j, fg, fk)),
        forall|k: int|
            0 <= k < blk.arms@.len() - 1 ==> #[trigger] ep[k + 1] == ep[k] + super::super::sim::edge_insns(blk.arms@[k].1, blk.record, nl, wd, 0, 0, 0).len(),
        blk.arms@.len() > 0 ==> end == ep[blk.arms@.len() - 1] + super::super::sim::edge_insns(
            blk.arms@[blk.arms@.len() - 1].1,
            blk.record,
            nl,
            wd,
            0,
            0,
            0,
        ).len(),
    ensures
        j < blk.arms@.len() ==> arms_f(blk, nl, wd, j, fg, fk).len() == end - ep[j],
        forall|k: int| j <= k < blk.arms@.len() ==> #[trigger] fs[ep[k] as int] == dd(fg, fk),
    decreases blk.arms@.len() - j,
{
    reveal(arms_f);
    let na = blk.arms@.len() as int;
    if j < na {
        let e = blk.arms@[j].1;
        lemma_edge_f(e, blk.record, nl, wd, 0, 0, 0, fg, fk);
        lemma_at_f_split(fs, ep[j] as int, edge_f(e, blk.record, nl, wd, fg, fk), arms_f(blk, nl, wd, j + 1, fg, fk));
        assert(fs[ep[j] + 0] == edge_f(e, blk.record, nl, wd, fg, fk)[0]);
        if j + 1 < na {
            assert(ep[j + 1] == ep[j] + super::super::sim::edge_insns(e, blk.record, nl, wd, 0, 0, 0).len());
        }
        lemma_arms_f(fs, blk, nl, wd, ep, end, j + 1, fg, fk);
    }
}

/// A block's code from its step's dispatch is certified.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_back_cert(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    p: super::super::Program,
    blk: super::super::Block,
    pl: super::Plan,
    h0: int,
    cc: int,
    heads: Seq<int>, ret: int, fg: bool, fk: bool)
    requires
        fs.len() == is.len() <= 0x8000,
        !pl.stop,
        cc <= 256,
        p.slots <= 32,
        super::plan_disp_ok(blk, cc, pl),
        super::plan_lay_ok(blk, p.slots as int, p.newline, p.width_spec() as int, pl),
        back_o(is, blk, p.slots as int, p.newline, p.width_spec() as int, pl, h0, heads, ret),
        at_f(fs, h0 + pl.a, back_f(blk, p.slots as int, p.newline, p.width_spec() as int, pl, fg, fk)),
        rok(is, fs, ret, h0 + pl.len, fg, fk),
        4 <= h0,
        h0 + pl.len <= is.len(),
        h0 + pl.len <= super::EMIT_MAX,
        0 <= super::super::sim::head_of(blk.default, heads, ret) < is.len(),
        ((blk.default) is Go ==> fs[super::super::sim::head_of(blk.default, heads, ret)] == hd(fg, fk)),
        forall|k: int|
            0 <= k < blk.arms@.len() ==> 0 <= #[trigger] super::super::sim::head_of(blk.arms@[k].1, heads, ret) < is.len() && ((blk.arms@[k].1) is Go ==> fs[super::super::sim::head_of(blk.arms@[k].1, heads, ret)] == hd(fg, fk)),
    ensures
        forall|pc: int| h0 + pl.a <= pc < h0 + pl.len ==> #[trigger] lok(is, fs, pc),
        fs[h0 + pl.a] == dd(fg, fk),
        fs[h0 + pl.end] == hd(fg, fk),
{
    let n = p.slots as int;
    let nl = p.newline;
    let wd = p.width_spec() as int;
    let na = blk.arms@.len() as int;
    super::lemma_lay(blk, n, nl, wd, pl);
    super::lemma_lay_arms(blk, n, nl, wd, pl, h0);
    super::lemma_disps(blk, cc, pl);
    let ep = super::eabs(pl, h0);
    let a = h0 + pl.a;
    let def = ep[na] as int;
    let end = h0 + pl.end;
    let hdd = super::super::sim::head_of(blk.default, heads, ret);
    lemma_back_fs(fs, blk, n, nl, wd, pl, h0, fg, fk);
    lemma_edge_f(blk.default, blk.record, nl, wd, def, hdd, ret, fg, fk);
    super::lemma_edge_len_any(blk.default, blk.record, nl, wd, def, ret, hdd);
    lemma_back_pieces(is, blk, n, nl, wd, pl, h0, heads, ret);
    // The end code.
    lemma_back_end_cert(is, fs, blk, n, nl, wd, pl, h0, ret, fg, fk);
    // The dispatch.
    assert forall|k: int| 0 <= k < ep.len() implies def <= #[trigger] ep[k] < is.len() && fs[ep[k] as int] == dd(fg, fk) by {
        if k < na {
            super::lemma_epos_ge(blk, n, nl, wd, pl, k);
        }
    }
    lemma_disp_cert(is, fs, a, pl.step, ep, cc, def, fg, fk);
    // The default edge.
    reveal(edge_o);
    lemma_edge_cert(is, fs, blk.default, blk.record, nl, wd, def, hdd, ret, h0 + pl.len, fg, fk);
    // The arms.
    if na > 0 {
        lemma_back_arms(is, fs, blk, n, nl, wd, pl, h0, heads, ret, fg, fk);
    }
}

/// [`lemma_back_cert`]'s facts: the back's facts split at its parts, each
/// edge's starting with [`dd`].
#[verifier::spinoff_prover]
proof fn lemma_back_fs(fs: Seq<Facts>, blk: super::super::Block, n: int, nl: u8, wd: int, pl: super::Plan, h0: int, fg: bool, fk: bool)
    requires
        super::plan_lay_ok(blk, n, nl, wd, pl),
        0 <= h0,
        h0 + pl.len <= super::EMIT_MAX,
        at_f(fs, h0 + pl.a, back_f(blk, n, nl, wd, pl, fg, fk)),
    ensures
        all_f(fs, h0 + pl.a, super::super::dispatch::dsize(pl.step), dd(fg, fk)),
        fs[h0 + pl.a] == dd(fg, fk),
        at_f(fs, super::eabs(pl, h0)[blk.arms@.len() as int] as int, edge_f(blk.default, blk.record, nl, wd, fg, fk)),
        fs[super::eabs(pl, h0)[blk.arms@.len() as int] as int] == dd(fg, fk),
        blk.arms@.len() > 0 ==> at_f(fs, super::eabs(pl, h0)[0] as int, arms_f(blk, nl, wd, 0, fg, fk)),
        forall|k: int| 0 <= k < blk.arms@.len() ==> fs[#[trigger] super::eabs(pl, h0)[k] as int] == dd(fg, fk),
        at_f(fs, h0 + pl.end, endpart_f(blk.end, n, nl, fg, fk)),
{
    let na = blk.arms@.len() as int;
    super::lemma_lay(blk, n, nl, wd, pl);
    lemma_back_fs_arms(fs, blk, n, nl, wd, pl, h0, fg, fk);
    let a = h0 + pl.a;
    let def = super::eabs(pl, h0)[na] as int;
    let arms0 = def + edge_f(blk.default, blk.record, nl, wd, fg, fk).len();
    lemma_back_split(fs, blk, n, nl, wd, pl, a, def, arms0, h0 + pl.end, fg, fk);
    lemma_all_f(fs, a, super::super::dispatch::dsize(pl.step), dd(fg, fk));
    lemma_edge_f(blk.default, blk.record, nl, wd, 0, 0, 0, fg, fk);
    assert(fs[a + 0] == dd(fg, fk));
    assert(fs[def + 0] == edge_f(blk.default, blk.record, nl, wd, fg, fk)[0]);
}

/// [`lemma_back_fs`]'s arms: their facts' length, and each edge's facts
/// starting with [`dd`].
#[verifier::spinoff_prover]
proof fn lemma_back_fs_arms(fs: Seq<Facts>, blk: super::super::Block, n: int, nl: u8, wd: int, pl: super::Plan, h0: int, fg: bool, fk: bool)
    requires
        super::plan_lay_ok(blk, n, nl, wd, pl),
        0 <= h0,
        h0 + pl.len <= super::EMIT_MAX,
        at_f(fs, h0 + pl.a, back_f(blk, n, nl, wd, pl, fg, fk)),
    ensures
        arms_f(blk, nl, wd, 0, fg, fk).len() == h0 + pl.end - (super::eabs(pl, h0)[blk.arms@.len() as int] + edge_f(blk.default, blk.record, nl, wd, fg, fk).len()),
        blk.arms@.len() > 0 ==> at_f(fs, super::eabs(pl, h0)[0] as int, arms_f(blk, nl, wd, 0, fg, fk)),
        forall|k: int| 0 <= k < blk.arms@.len() ==> fs[#[trigger] super::eabs(pl, h0)[k] as int] == dd(fg, fk),
{
    let na = blk.arms@.len() as int;
    super::lemma_lay(blk, n, nl, wd, pl);
    super::lemma_lay_arms(blk, n, nl, wd, pl, h0);
    let ep = super::eabs(pl, h0);
    lemma_edge_f(blk.default, blk.record, nl, wd, 0, 0, 0, fg, fk);
    lemma_back_fs_at(fs, blk, n, nl, wd, pl, h0, fg, fk);
    if na == 0 {
        assert(arms_f(blk, nl, wd, 0, fg, fk).len() == 0) by {
            reveal(arms_f);
        }
    }
    lemma_arms_f(fs, blk, nl, wd, ep, h0 + pl.end, 0, fg, fk);
}

/// [`lemma_back_fs_arms`]'s first arm: the arms' facts start right after
/// the default edge's.
#[verifier::spinoff_prover]
proof fn lemma_back_fs_at(fs: Seq<Facts>, blk: super::super::Block, n: int, nl: u8, wd: int, pl: super::Plan, h0: int, fg: bool, fk: bool)
    requires
        super::plan_lay_ok(blk, n, nl, wd, pl),
        0 <= h0,
        h0 + pl.len <= super::EMIT_MAX,
        at_f(fs, h0 + pl.a, back_f(blk, n, nl, wd, pl, fg, fk)),
    ensures
        blk.arms@.len() > 0 ==> at_f(fs, super::eabs(pl, h0)[0] as int, arms_f(blk, nl, wd, 0, fg, fk)),
{
    let na = blk.arms@.len() as int;
    if na > 0 {
        super::lemma_lay(blk, n, nl, wd, pl);
        lemma_edge_f(blk.default, blk.record, nl, wd, 0, 0, 0, fg, fk);
        let def = h0 + pl.epos@[na];
        let arms0 = def + edge_f(blk.default, blk.record, nl, wd, fg, fk).len();
        assert(super::eabs(pl, h0)[0] as int == arms0);
        lemma_back_split_arms(fs, blk, n, nl, wd, pl, h0 + pl.a, def, arms0, h0 + pl.end, fg, fk);
    }
}

/// A block's arms' edges are certified.
#[verifier::spinoff_prover]
proof fn lemma_back_arms(is: Seq<Insn>, fs: Seq<Facts>, blk: super::super::Block, n: int, nl: u8, wd: int, pl: super::Plan, h0: int, heads: Seq<int>, ret: int, fg: bool, fk: bool)
    requires
        fs.len() == is.len() <= 0x8000,
        super::plan_lay_ok(blk, n, nl, wd, pl),
        arms_o(is, blk, nl, wd, super::eabs(pl, h0), heads, ret),
        blk.arms@.len() > 0,
        at_f(fs, super::eabs(pl, h0)[0] as int, arms_f(blk, nl, wd, 0, fg, fk)),
        rok(is, fs, ret, h0 + pl.len, fg, fk),
        4 <= h0,
        h0 + pl.len <= is.len(),
        h0 + pl.len <= super::EMIT_MAX,
        forall|k: int|
            0 <= k < blk.arms@.len() ==> 0 <= #[trigger] super::super::sim::head_of(blk.arms@[k].1, heads, ret) < is.len() && ((blk.arms@[k].1) is Go ==> fs[super::super::sim::head_of(blk.arms@[k].1, heads, ret)] == hd(fg, fk)),
    ensures
        forall|pc: int| super::eabs(pl, h0)[0] <= pc < h0 + pl.end ==> #[trigger] lok(is, fs, pc),
{
    super::lemma_lay(blk, n, nl, wd, pl);
    super::lemma_lay_arms(blk, n, nl, wd, pl, h0);
    let ep = super::eabs(pl, h0);
    assert forall|k: int| 0 <= k < blk.arms@.len() implies 4 <= #[trigger] ep[k] < 0x7C00 by {
        super::lemma_epos_ge(blk, n, nl, wd, pl, k);
    }
    lemma_rok_le(is, fs, ret, h0 + pl.len, h0 + pl.end, fg, fk);
    reveal(arms_o);
    lemma_arms_cert(is, fs, blk, nl, wd, ep, heads, h0 + pl.end, 0, ret, fg, fk);
}

/// A block's end code is certified.
#[verifier::spinoff_prover]
proof fn lemma_back_end_cert(is: Seq<Insn>, fs: Seq<Facts>, blk: super::super::Block, n: int, nl: u8, wd: int, pl: super::Plan, h0: int, ret: int, fg: bool, fk: bool)
    requires
        fs.len() == is.len() <= 0x8000,
        0 <= n,
        super::plan_lay_ok(blk, n, nl, wd, pl),
        end_o(is, blk.end, n, nl, h0 + pl.end, ret),
        at_f(fs, h0 + pl.end, endpart_f(blk.end, n, nl, fg, fk)),
        rok(is, fs, ret, h0 + pl.len, fg, fk),
        4 <= h0 + pl.end < 0x7C00,
    ensures
        forall|pc: int| h0 + pl.end <= pc < h0 + pl.len ==> #[trigger] lok(is, fs, pc),
        fs[h0 + pl.end] == hd(fg, fk),
{
    let end = h0 + pl.end;
    reveal(super::plan_lay_ok);
    lemma_endpart_f(blk.end, n, nl, end, ret, fg, fk);
    super::lemma_endpart_len_any(blk.end, n, nl, end, ret);
    assert(fs[end + 0] == endpart_f(blk.end, n, nl, fg, fk)[0]);
    reveal(end_o);
    lemma_endpart_cert(is, fs, blk.end, n, nl, end, ret, h0 + pl.len, fg, fk);
}

/// [`lemma_back_split`]'s arms part alone.
proof fn lemma_back_split_arms(fs: Seq<Facts>, blk: super::super::Block, n: int, nl: u8, wd: int, pl: super::Plan, q: int, def: int, arms: int, end: int, fg: bool, fk: bool)
    requires
        at_f(fs, q, back_f(blk, n, nl, wd, pl, fg, fk)),
        def == q + super::super::dispatch::dsize(pl.step),
        arms == def + edge_f(blk.default, blk.record, nl, wd, fg, fk).len(),
    ensures
        at_f(fs, arms, arms_f(blk, nl, wd, 0, fg, fk)),
{
    reveal(back_f);
    let d = Seq::new(super::super::dispatch::dsize(pl.step) as nat, |j: int| dd(fg, fk));
    let e = edge_f(blk.default, blk.record, nl, wd, fg, fk);
    let a = arms_f(blk, nl, wd, 0, fg, fk);
    lemma_at_f_split(fs, q, d + e + a, endpart_f(blk.end, n, nl, fg, fk));
    lemma_at_f_split(fs, q, d + e, a);
}


/// The arms' facts from arm `j` are as long as their code.
#[verifier::spinoff_prover]
proof fn lemma_arms_len(blk: super::super::Block, nl: u8, wd: int, ep: Seq<usize>, end: int, j: int, fg: bool, fk: bool)
    requires
        0 <= j <= blk.arms@.len(),
        ep.len() == blk.arms@.len() + 1,
        forall|k: int|
            0 <= k < blk.arms@.len() - 1 ==> #[trigger] ep[k + 1] == ep[k] + super::super::sim::edge_insns(blk.arms@[k].1, blk.record, nl, wd, 0, 0, 0).len(),
        blk.arms@.len() > 0 ==> end == ep[blk.arms@.len() - 1] + super::super::sim::edge_insns(
            blk.arms@[blk.arms@.len() - 1].1,
            blk.record,
            nl,
            wd,
            0,
            0,
            0,
        ).len(),
    ensures
        j < blk.arms@.len() ==> arms_f(blk, nl, wd, j, fg, fk).len() == end - ep[j],
        j == blk.arms@.len() ==> arms_f(blk, nl, wd, j, fg, fk).len() == 0,
    decreases blk.arms@.len() - j,
{
    reveal(arms_f);
    let na = blk.arms@.len() as int;
    if j < na {
        lemma_edge_f(blk.arms@[j].1, blk.record, nl, wd, 0, 0, 0, fg, fk);
        if j + 1 < na {
            assert(ep[j + 1] == ep[j] + super::super::sim::edge_insns(blk.arms@[j].1, blk.record, nl, wd, 0, 0, 0).len());
        }
        lemma_arms_len(blk, nl, wd, ep, end, j + 1, fg, fk);
    }
}

/// A block's facts, as `emit::emit_block` lays its code out.
#[verifier::opaque]
pub(super) open spec fn block_f(blk: super::super::Block, n: int, nl: u8, wd: int, pl: super::Plan, fg: bool, fk: bool) -> Seq<Facts> {
    if pl.stop {
        seq![hd(fg, fk)]
    } else {
        front_f(blk, n, nl, pl, fg, fk) + back_f(blk, n, nl, wd, pl, fg, fk)
    }
}

/// A block's facts are as long as its code, and start with [`hd`].
pub(super) proof fn lemma_block_f(p: super::super::Program, b: int, cc: int, pl: super::Plan, fg: bool, fk: bool)
    requires
        0 <= b < p.blocks@.len(),
        super::plan_ok(p, b, cc, pl),
        p.slots <= 32,
        pl.len <= super::EMIT_MAX,
    ensures
        block_f(p.blocks@[b], p.slots as int, p.newline, p.width_spec() as int, pl, fg, fk).len() == pl.len,
        block_f(p.blocks@[b], p.slots as int, p.newline, p.width_spec() as int, pl, fg, fk)[0] == hd(fg, fk),
{
    reveal(block_f);
    let blk = p.blocks@[b];
    let n = p.slots as int;
    let nl = p.newline;
    let wd = p.width_spec() as int;
    if !pl.stop {
        lemma_block_front_len(p, b, cc, pl, fg, fk);
        lemma_block_front_first(p, b, cc, pl, fg, fk);
        lemma_block_back_len(p, b, cc, pl, fg, fk);
        let f = front_f(blk, n, nl, pl, fg, fk);
        assert((f + back_f(blk, n, nl, wd, pl, fg, fk))[0] == f[0]);
    }
}

/// A block's front facts start with [`hd`].
proof fn lemma_block_front_first(p: super::super::Program, b: int, cc: int, pl: super::Plan, fg: bool, fk: bool)
    requires
        0 <= b < p.blocks@.len(),
        super::plan_ok(p, b, cc, pl),
        !pl.stop,
    ensures
        front_f(p.blocks@[b], p.slots as int, p.newline, pl, fg, fk).len() > 0,
        front_f(p.blocks@[b], p.slots as int, p.newline, pl, fg, fk)[0] == hd(fg, fk),
{
    let blk = p.blocks@[b];
    let n = p.slots as int;
    let nl = p.newline;
    let nr = pl.lo@.len() as int;
    let runs = blk.run@.len() > 0;
    let rd = if runs { super::super::dispatch::dsize(pl.run) } else { 0 };
    reveal(front_f);
    reveal(gate_ff);
    reveal(scalar_ff);
    let gate = if nr > 0 { gate_ff(rd, nr, fg, fk) } else { seq![] };
    let all = gate + scalar_ff(runs, rd, fg, fk) + recpart_f(blk.record, n, nl, fg, fk);
    if nr > 0 {
        assert(all[0] == gate[0]);
    } else {
        assert(all[0] == scalar_ff(runs, rd, fg, fk)[0]);
    }
}

/// A block's back facts are as long as its back.
proof fn lemma_block_back_len(p: super::super::Program, b: int, cc: int, pl: super::Plan, fg: bool, fk: bool)
    requires
        0 <= b < p.blocks@.len(),
        super::plan_ok(p, b, cc, pl),
        !pl.stop,
        pl.len <= super::EMIT_MAX,
    ensures
        back_f(p.blocks@[b], p.slots as int, p.newline, p.width_spec() as int, pl, fg, fk).len() == pl.len - pl.a,
{
    let blk = p.blocks@[b];
    let n = p.slots as int;
    let nl = p.newline;
    let wd = p.width_spec() as int;
    lemma_epos_chain(blk, n, nl, wd, pl);
    lemma_edge_f0(blk.default, blk.record, nl, wd, fg, fk);
    lemma_arms_len(blk, nl, wd, pl.epos@, pl.end as int, 0, fg, fk);
    lemma_endpart_f0(blk.end, n, nl, fg, fk);
    reveal(back_f);
}

/// The layout's edges' positions, each after the one before it.
proof fn lemma_epos_chain(blk: super::super::Block, n: int, nl: u8, wd: int, pl: super::Plan)
    requires
        super::plan_lay_ok(blk, n, nl, wd, pl),
    ensures
        ({
            let na = blk.arms@.len() as int;
            let dl = super::super::sim::edge_insns(blk.default, blk.record, nl, wd, 0, 0, 0).len() as int;
            &&& pl.epos@.len() == na + 1
            &&& pl.epos@[na] == pl.a + super::super::dispatch::dsize(pl.step)
            &&& na == 0 ==> pl.end == pl.epos@[na] + dl
            &&& na > 0 ==> pl.epos@[0] == pl.epos@[na] + dl
            &&& forall|k: int|
                0 <= k < na - 1 ==> #[trigger] pl.epos@[k + 1] == pl.epos@[k] + super::super::sim::edge_insns(blk.arms@[k].1, blk.record, nl, wd, 0, 0, 0).len()
            &&& na > 0 ==> pl.end == pl.epos@[na - 1] + super::super::sim::edge_insns(blk.arms@[na - 1].1, blk.record, nl, wd, 0, 0, 0).len()
            &&& pl.len == pl.end + super::super::sim::endpart_insns(blk.end, n, nl, 0, 0).len()
        }),
{
    reveal(super::plan_lay_ok);
}

/// An edge's facts are as long as its code laid out at 0.
proof fn lemma_edge_f0(e: super::super::Edge, rec: Option<super::super::Record>, nl: u8, wd: int, fg: bool, fk: bool)
    ensures
        edge_f(e, rec, nl, wd, fg, fk).len() == super::super::sim::edge_insns(e, rec, nl, wd, 0, 0, 0).len(),
{
    lemma_edge_f(e, rec, nl, wd, 0, 0, 2, fg, fk);
    super::lemma_edge_len_any(e, rec, nl, wd, 0, 2, 0);
}

/// The end code's facts are as long as its code laid out at 0.
proof fn lemma_endpart_f0(rec: Option<super::super::Record>, n: int, nl: u8, fg: bool, fk: bool)
    requires
        0 <= n,
    ensures
        endpart_f(rec, n, nl, fg, fk).len() == super::super::sim::endpart_insns(rec, n, nl, 0, 0).len(),
{
    lemma_endpart_f(rec, n, nl, 0, 2, fg, fk);
    super::lemma_endpart_len_any(rec, n, nl, 0, 2);
}

/// [`super::block_facts`], opaque.
#[verifier::opaque]
pub(super) open spec fn block_o(is: Seq<Insn>, p: super::super::Program, b: int, heads: Seq<int>, pl: super::Plan, h0: int, ret: int) -> bool {
    super::block_facts(is, p, b, heads, pl, h0, ret)
}

/// A block's code facts, wrapped.
pub(super) proof fn lemma_block_o(is: Seq<Insn>, p: super::super::Program, b: int, heads: Seq<int>, pl: super::Plan, h0: int, ret: int)
    requires
        super::block_facts(is, p, b, heads, pl, h0, ret),
    ensures
        block_o(is, p, b, heads, pl, h0, ret),
{
    reveal(block_o);
}

/// A block's code is certified.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_block_cert(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    p: super::super::Program,
    b: int,
    heads: Seq<int>,
    pl: super::Plan,
    h0: int,
    cc: int, ret: int, fg: bool, fk: bool)
    requires
        fs.len() == is.len() <= super::EMIT_MAX,
        0 <= b < p.blocks@.len(),
        cc <= 256,
        p.slots <= 32,
        super::plan_ok(p, b, cc, pl),
        block_o(is, p, b, heads, pl, h0, ret),
        at_f(fs, h0, block_f(p.blocks@[b], p.slots as int, p.newline, p.width_spec() as int, pl, fg, fk)),
        rok(is, fs, ret, h0 + pl.len, fg, fk),
        4 <= h0,
        h0 + pl.len <= is.len(),
        0 <= super::super::sim::head_of(p.blocks@[b].default, heads, ret) < is.len(),
        ((p.blocks@[b].default) is Go ==> fs[super::super::sim::head_of(p.blocks@[b].default, heads, ret)] == hd(fg, fk)),
        forall|k: int|
            0 <= k < p.blocks@[b].arms@.len() ==> 0 <= #[trigger] super::super::sim::head_of(p.blocks@[b].arms@[k].1, heads, ret) < is.len() && ((p.blocks@[b].arms@[k].1) is Go ==> fs[super::super::sim::head_of(p.blocks@[b].arms@[k].1, heads, ret)] == hd(fg, fk)),
    ensures
        forall|pc: int| h0 <= pc < h0 + pl.len ==> #[trigger] lok(is, fs, pc),
{
    let blk = p.blocks@[b];
    let n = p.slots as int;
    let nl = p.newline;
    let wd = p.width_spec() as int;
    reveal(block_o);
    if pl.stop {
        reveal(block_f);
        reveal(rok);
        assert(is[h0 + 0] == seq![Insn::B { imm: rel26(h0, ret) }][0]);
        assert(fs[h0 + 0] == seq![hd(fg, fk)][0]);
        lemma_b_to(is, fs, h0, ret, hd(fg, fk));
        return;
    }
    reveal(front_o);
    reveal(back_o);
    lemma_front_lay(p, blk, pl, cc, fg, fk);
    assert(at_f(fs, h0, front_f(blk, n, nl, pl, fg, fk)) && at_f(fs, h0 + pl.a, back_f(blk, n, nl, wd, pl, fg, fk))) by {
        reveal(block_f);
        assert(pl.len <= super::EMIT_MAX);
        lemma_block_f(p, b, cc, pl, fg, fk);
        lemma_block_front_len(p, b, cc, pl, fg, fk);
        lemma_at_f_split(fs, h0, front_f(blk, n, nl, pl, fg, fk), back_f(blk, n, nl, wd, pl, fg, fk));
    }
    lemma_back_cert(is, fs, p, blk, pl, h0, cc, heads, ret, fg, fk);
    lemma_front_cert(is, fs, p, blk, pl, h0, cc, fg, fk);
}

/// A block's front facts are as long as its front.
proof fn lemma_block_front_len(p: super::super::Program, b: int, cc: int, pl: super::Plan, fg: bool, fk: bool)
    requires
        0 <= b < p.blocks@.len(),
        super::plan_ok(p, b, cc, pl),
        !pl.stop,
    ensures
        front_f(p.blocks@[b], p.slots as int, p.newline, pl, fg, fk).len() == pl.a,
{
    let blk = p.blocks@[b];
    lemma_front_lay(p, blk, pl, cc, fg, fk);
    let nr = pl.lo@.len() as int;
    let runs = blk.run@.len() > 0;
    let rd = if runs { super::super::dispatch::dsize(pl.run) } else { 0 };
    if nr > 0 {
        lemma_gate_len(rd, nr, fg, fk);
    }
    reveal(front_f);
}


/// The entry and return code's facts.
pub(super) open spec fn prologue_f() -> Seq<Facts> {
    seq![entry_facts(), entry_facts(), rr(), rr()]
}

/// The program's facts through block `i`: the code's before its blocks, `pre`,
/// then each live block's in order, with the frame `fg`, `fk`.
pub(super) open spec fn prog_f(pre: Seq<Facts>, p: super::super::Program, lv: Seq<bool>, plans: Seq<super::Plan>, i: int, fg: bool, fk: bool) -> Seq<Facts>
    decreases i,
{
    if i <= 0 {
        pre
    } else {
        prog_f(pre, p, lv, plans, i - 1, fg, fk) + if lv[i - 1] {
            block_f(p.blocks@[i - 1], p.slots as int, p.newline, p.width_spec() as int, plans[i - 1], fg, fk)
        } else {
            seq![]
        }
    }
}

/// The program's facts through block `i` are as long as the code through
/// it, and hold each block's facts at its start.
pub(super) proof fn lemma_prog_f(
    pre: Seq<Facts>,
    p: super::super::Program,
    cc: int,
    lv: Seq<bool>,
    plans: Seq<super::Plan>,
    heads: Seq<u32>,
    starts: Seq<usize>,
    i: int,
    fg: bool,
    fk: bool,
)
    requires
        p.slots <= 32,
        super::laid(p, cc, lv, plans, heads, starts, p.blocks@.len() as int),
        starts[p.blocks@.len() as int] <= super::EMIT_MAX,
        0 <= i <= p.blocks@.len(),
        starts[0] == pre.len(),
    ensures
        prog_f(pre, p, lv, plans, i, fg, fk).len() == starts[i],
        at_f(prog_f(pre, p, lv, plans, i, fg, fk), 0, pre),
        forall|k: int|
            0 <= k < i && #[trigger] lv[k] ==> at_f(prog_f(pre, p, lv, plans, i, fg, fk), starts[k] as int, block_f(p.blocks@[k], p.slots as int, p.newline, p.width_spec() as int, plans[k], fg, fk)),
    decreases i,
{
    let nb = p.blocks@.len() as int;
    if i > 0 {
        lemma_prog_f(pre, p, cc, lv, plans, heads, starts, i - 1, fg, fk);
        let a = prog_f(pre, p, lv, plans, i - 1, fg, fk);
        let k1 = i - 1;
        let x = if lv[k1] { block_f(p.blocks@[k1], p.slots as int, p.newline, p.width_spec() as int, plans[k1], fg, fk) } else { seq![] };
        assert(prog_f(pre, p, lv, plans, i, fg, fk) == a + x);
        if lv[k1] {
            super::lemma_starts(p, cc, lv, plans, heads, starts, nb, i, nb);
            lemma_block_f(p, k1, cc, plans[k1], fg, fk);
            assert forall|j: int| 0 <= j < x.len() implies #[trigger] (a + x)[starts[k1] + j] == x[j] by {
                assert((a + x)[a.len() + j] == x[j]);
            }
        } else {
            assert(x.len() == 0);
        }
        assert forall|k: int|
            0 <= k < i && #[trigger] lv[k] implies at_f(a + x, starts[k] as int, block_f(p.blocks@[k], p.slots as int, p.newline, p.width_spec() as int, plans[k], fg, fk)) by {
            if k < k1 {
                let bk = block_f(p.blocks@[k], p.slots as int, p.newline, p.width_spec() as int, plans[k], fg, fk);
                assert forall|j: int| 0 <= j < bk.len() implies #[trigger] (a + x)[starts[k] + j] == bk[j] by {
                    assert(a[starts[k] + j] == bk[j]);
                }
            }
        }
        assert forall|j: int| 0 <= j < pre.len() implies #[trigger] (a + x)[0 + j] == pre[j] by {
            assert(a[0 + j] == pre[j]);
        }
    }
}

/// Facts that certify every instruction of the code, from facts the
/// entry has.
pub(crate) open spec fn lcert(is: Seq<Insn>, fs: Seq<Facts>) -> bool {
    &&& fs.len() == is.len()
    &&& is.len() > 0
    &&& sub(fs[0], entry_facts())
    &&& forall|pc: int| 0 <= pc < is.len() ==> #[trigger] lok(is, fs, pc)
}

/// The blocks through `i` are certified.
pub(super) proof fn lemma_blocks_cert(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    p: super::super::Program,
    cc: int,
    lv: Seq<bool>,
    plans: Seq<super::Plan>,
    heads: Seq<u32>,
    starts: Seq<usize>,
    i: int, ret: int, fg: bool, fk: bool)
    requires
        p.wf(),
        p.slots <= 32,
        cc <= 256,
        lv.len() == p.blocks@.len(),
        super::closed(p, lv),
        super::laid(p, cc, lv, plans, heads, starts, p.blocks@.len() as int),
        starts[p.blocks@.len() as int] <= super::EMIT_MAX,
        starts[p.blocks@.len() as int] <= is.len() <= super::EMIT_MAX,
        fs.len() == is.len(),
        rok(is, fs, ret, starts[p.blocks@.len() as int] as int, fg, fk),
        forall|k: int| 0 <= k < p.blocks@.len() && #[trigger] lv[k] ==> block_o(is, p, k, super::super::validate::hs(heads), plans[k], starts[k] as int, ret),
        forall|k: int|
            0 <= k < p.blocks@.len() && #[trigger] lv[k] ==> at_f(fs, starts[k] as int, block_f(p.blocks@[k], p.slots as int, p.newline, p.width_spec() as int, plans[k], fg, fk)),
        0 <= i <= p.blocks@.len(),
    ensures
        forall|pc: int| starts[0] <= pc < starts[i] ==> #[trigger] lok(is, fs, pc),
    decreases i,
{
    let nb = p.blocks@.len() as int;
    if i > 0 {
        let b = i - 1;
        lemma_blocks_cert(is, fs, p, cc, lv, plans, heads, starts, b, ret, fg, fk);
        if lv[b] {
            let hh = super::super::validate::hs(heads);
            let blk = p.blocks@[b];
            assert(0 <= ret < is.len()) by {
                reveal(rok);
            }
            super::lemma_heads(p, cc, lv, plans, heads, starts, b, ret, is.len() as int);
            super::lemma_starts(p, cc, lv, plans, heads, starts, nb, 0, b);
            super::lemma_starts(p, cc, lv, plans, heads, starts, nb, i, nb);
            lemma_go_head(fs, p, cc, lv, plans, heads, starts, b, blk.default, ret, fg, fk);
            assert forall|k: int| 0 <= k < blk.arms@.len() implies ((blk.arms@[k].1) is Go ==> fs[super::super::sim::head_of(blk.arms@[k].1, hh, ret)] == hd(fg, fk)) by {
                lemma_go_head(fs, p, cc, lv, plans, heads, starts, b, blk.arms@[k].1, ret, fg, fk);
            }
            lemma_rok_le(is, fs, ret, starts[p.blocks@.len() as int] as int, starts[b] + plans[b].len, fg, fk);
            lemma_block_cert(is, fs, p, b, hh, plans[b], starts[b] as int, cc, ret, fg, fk);
        }
    }
}

/// A `Go` edge of a live block goes to a block head with [`hd`].
proof fn lemma_go_head(
    fs: Seq<Facts>,
    p: super::super::Program,
    cc: int,
    lv: Seq<bool>,
    plans: Seq<super::Plan>,
    heads: Seq<u32>,
    starts: Seq<usize>,
    b: int,
    e: super::super::Edge, ret: int, fg: bool, fk: bool)
    requires
        p.wf(),
        p.slots <= 32,
        lv.len() == p.blocks@.len(),
        super::closed(p, lv),
        super::laid(p, cc, lv, plans, heads, starts, p.blocks@.len() as int),
        starts[p.blocks@.len() as int] <= super::EMIT_MAX,
        forall|k: int|
            0 <= k < p.blocks@.len() && #[trigger] lv[k] ==> at_f(fs, starts[k] as int, block_f(p.blocks@[k], p.slots as int, p.newline, p.width_spec() as int, plans[k], fg, fk)),
        0 <= b < p.blocks@.len(),
        lv[b],
        e == p.blocks@[b].default || exists|j: int| 0 <= j < p.blocks@[b].arms@.len() && p.blocks@[b].arms@[j].1 == e,
    ensures
        e is Go ==> fs[super::super::sim::head_of(e, super::super::validate::hs(heads), ret)] == hd(fg, fk),
{
    let nb = p.blocks@.len() as int;
    if let super::super::Edge::Go { to, .. } = e {
        let t = to as int;
        let blk = p.blocks@[b];
        assert(super::super::block_wf(blk, nb));
        if e != blk.default {
            let j = choose|j: int| 0 <= j < blk.arms@.len() && blk.arms@[j].1 == e;
            assert(super::super::edge_wf(blk.arms@[j].1, nb));
            assert(super::edge_to(blk.arms@[j].1) == Some(t));
        }
        assert(lv[t]);
        super::lemma_starts(p, cc, lv, plans, heads, starts, nb, t + 1, nb);
        super::lemma_len_pos(p, t, cc, plans[t]);
        lemma_block_f(p, t, cc, plans[t], fg, fk);
        assert(fs[starts[t] + 0] == block_f(p.blocks@[t], p.slots as int, p.newline, p.width_spec() as int, plans[t], fg, fk)[0]);
        assert(super::super::validate::hs(heads)[t] == heads[t] as int);
    }
}

/// The program's code is certified by its facts.
pub(super) proof fn lemma_prog_cert(
    is: Seq<Insn>,
    p: super::super::Program,
    cc: int,
    lv: Seq<bool>,
    plans: Seq<super::Plan>,
    heads: Seq<u32>,
    starts: Seq<usize>)
    requires
        p.wf(),
        p.slots <= 32,
        cc <= 256,
        lv.len() == p.blocks@.len(),
        super::closed(p, lv),
        lv[p.start as int],
        super::laid(p, cc, lv, plans, heads, starts, p.blocks@.len() as int),
        starts[0] == 4,
        starts[p.blocks@.len() as int] <= super::EMIT_MAX,
        is.len() == starts[p.blocks@.len() as int],
        at_code(is, 0, seq![Insn::Bti, Insn::B { imm: rel26(1, heads[p.start as int] as int) }, Insn::MovX0X6, Insn::Ret]),
        forall|k: int| 0 <= k < p.blocks@.len() && #[trigger] lv[k] ==> block_o(is, p, k, super::super::validate::hs(heads), plans[k], starts[k] as int, 2),
    ensures
        lcert(is, prog_f(prologue_f(), p, lv, plans, p.blocks@.len() as int, false, false)),
{
    let nb = p.blocks@.len() as int;
    let fs = prog_f(prologue_f(), p, lv, plans, nb, false, false);
    lemma_prog_f(prologue_f(), p, cc, lv, plans, heads, starts, nb, false, false);
    assert(fs[0int + 2] == prologue_f()[2]);
    assert(at_code(is, 2, super::super::sim::ret_insns())) by {
        let t = seq![Insn::Bti, Insn::B { imm: rel26(1, heads[p.start as int] as int) }, Insn::MovX0X6, Insn::Ret];
        assert(is[0int + 2] == t[2] && is[0int + 3] == t[3]);
    }
    reveal(rok);
    lemma_exit_ret(is);
    lemma_blocks_cert(is, fs, p, cc, lv, plans, heads, starts, nb, 2, false, false);
    let s = p.start as int;
    let hst = heads[s] as int;
    super::lemma_starts(p, cc, lv, plans, heads, starts, nb, 0, s);
    assert(heads[s] as int == starts[s]);
    super::lemma_starts(p, cc, lv, plans, heads, starts, nb, s + 1, nb);
    super::lemma_len_pos(p, s, cc, plans[s]);
    lemma_block_f(p, s, cc, plans[s], false, false);
    assert(fs[starts[s] + 0] == block_f(p.blocks@[s], p.slots as int, p.newline, p.width_spec() as int, plans[s], false, false)[0]);
    lemma_prologue(is, fs, hst);
}

/// Code certified by facts the entry has meets `check::cert` for its words.
pub(super) proof fn lemma_cert(ws: Seq<u32>, is: Seq<Insn>, fs: Seq<Facts>, w: u32)
    requires
        lcert(is, fs),
        ws.len() == is.len(),
        forall|q: int| 0 <= q < is.len() ==> super::super::check::wf(#[trigger] is[q]) && super::super::check::enc(is[q]) == ws[q],
        forall|q: int| 0 <= q < is.len() ==> super::super::check::within(#[trigger] is[q], w),
    ensures
        super::super::check::cert(ws, is, fs, w),
{
    assert forall|pc: int| 0 <= pc < ws.len() implies ok_insn(#[trigger] fs[pc], is[pc]) by {
        assert(lok(is, fs, pc));
    }
    assert forall|pc: int| 0 <= pc < ws.len() implies #[trigger] succ_ok(is, fs, pc) by {
        assert(lok(is, fs, pc));
    }
}

} // verus!
