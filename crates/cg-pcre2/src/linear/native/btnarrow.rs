//! Narrow local items (VS-narrow, #1936): a lone local item that no unit
//! at or above 0x80 passes, in either mode, fails at such a unit in UTF
//! mode as it does outside it.
//!
//! - [`narrow`]: `Char(c)` with `c` below 0x80, `CharCaseless(a, b)` with
//!   both below 0x80, a class of ASCII characters (`btsim::ascii_class`)
//!   and a literal whose units are all below 0x80. The predicate reads the
//!   item's own members, so UTF caseless `k` (a `CaselessSet` with U+212A)
//!   and `[k]` (whose ranges hold U+212A) are not narrow (#1440).
//! - [`lemma_narrow_units`]: outside UTF mode no unit at or above 0x80
//!   passes any of a narrow item's unit tests.
//! - [`lemma_narrow_none`]: at a unit at or above 0x80 a narrow item's
//!   step fails in UTF mode and outside it.
//! - [`lemma_step_item_n`], [`lemma_item_cut_n`]: `btutf::lemma_step_item`
//!   and `btcut::lemma_item_cut` under `btutf::item_reads_n`, the reads
//!   `btutf::reads_ascii` asks of a local item, which also takes a narrow
//!   item's failing read at a wide unit.
//! - [`narrow_x`]: the predicate, computed.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btrun::{bail_fails, lemma_item_spec, units_bail, units_bail_i, units_hold};
#[cfg(verus_keep_ghost)]
use super::btsim::{BtLay, ascii_class, in_b, item_ok, item_units, nonutf, unit_ok};
#[cfg(verus_keep_ghost)]
use super::btutf::{item_reads, item_reads_n};
use crate::vm::prog::{Class, Inst, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{char_at_spec, lemma_ascii_read, literal_spec, local_item, local_item_spec};

verus! {

/// Every unit of the literal `lit` is below 0x80, and it has one.
pub(crate) open spec fn narrow_lit(lit: Seq<u8>) -> bool {
    &&& 1 <= lit.len()
    &&& forall|j: int| 0 <= j < lit.len() ==> #[trigger] lit[j] < 0x80
}

/// The local item `inst` of `p` passes no unit at or above 0x80, in either
/// mode: an ASCII character or pair, a class of ASCII characters, or a
/// literal of ASCII units.
#[verifier::opaque]
pub(crate) open spec fn narrow(p: Program<u8>, inst: Inst) -> bool {
    match inst {
        Inst::Char(c) => c < 0x80,
        Inst::CharCaseless(a, b) => a < 0x80 && b < 0x80,
        Inst::Class(i) => (i as int) < p.classes@.len() && ascii_class(p.classes@[i as int]),
        Inst::Literal(i) => (i as int) < p.literals@.len() && narrow_lit(p.literals@[i as int]@),
        _ => false,
    }
}

/// Whether instruction `k`'s unit tests (a lone local item's,
/// `btsim::body_insns`) carry the bail class's compare (`btsim::bchk`;
/// BT-narrow, #1936): a layout with the bail class's, unless the item is
/// [`narrow`], whose tests fail at a unit of the bail class instead.
/// Closed, so that the templates' proofs, which unfold `body_insns`, do
/// not unfold [`narrow`]; [`lemma_ibail`] is its equation.
pub(crate) closed spec fn ibail(p: Program<u8>, l: BtLay, k: int) -> bool {
    l.bail && !narrow(p, p.insts@[k])
}

/// [`ibail`]'s equation.
pub(crate) proof fn lemma_ibail(p: Program<u8>, l: BtLay, k: int)
    ensures
        ibail(p, l, k) == (l.bail && !narrow(p, p.insts@[k])),
{
}

/// [`ibail`] only in a layout with the bail class.
pub(crate) proof fn lemma_ibail_bail(p: Program<u8>, l: BtLay, k: int)
    ensures
        ibail(p, l, k) ==> l.bail,
{
}

/// [`ibail`] reads only the layout's flag and instruction `k`.
pub(crate) proof fn lemma_ibail_eq(p: Program<u8>, l: BtLay, m: BtLay, k: int)
    requires
        l.bail == m.bail,
    ensures
        ibail(p, l, k) == ibail(p, m, k),
{
}

/// [`ibail`] reads no mode.
pub(crate) proof fn lemma_ibail_nonutf(p: Program<u8>, l: BtLay, k: int)
    ensures
        ibail(nonutf(p), l, k) == ibail(p, l, k),
{
    lemma_narrow_nonutf(p, p.insts@[k]);
    assert(nonutf(p).insts == p.insts);
}

/// [`ibail`], computed.
pub(crate) fn ibail_x(p: &Program<u8>, bail: bool, k: usize) -> (r: bool)
    requires
        k < p.insts@.len(),
    ensures
        forall|l: BtLay| l.bail == bail ==> r == #[trigger] ibail(*p, l, k as int),
{
    bail && !narrow_x(p, &p.insts[k])
}

/// No unit of the bail class passes a narrow item's unit tests: no unit
/// at or above 0x80 does ([`lemma_narrow_units`]), and the bail class is
/// those units.
pub(crate) proof fn lemma_narrow_bail(p: Program<u8>, l: BtLay, inst: Inst)
    requires
        narrow(p, inst),
        forall|u: int| 0 <= u < 256 ==> (#[trigger] in_b(l, u) <==> u >= 0x80),
    ensures
        forall|j: int, u: int|
            0 <= j < item_units(p, inst) && 0 <= u < 256 && #[trigger] in_b(l, u) ==> !#[trigger] unit_ok(p, inst, j, u),
{
    lemma_narrow_units(p, inst);
}

/// What a lone local item's body (`btnative::lemma_body_item`) asks of
/// [`ibail`]: it is only in a layout with the bail class; without it, no
/// unit of the bail class passes the item's tests, the item being narrow
/// in a layout with the bail class; `.`'s is the layout's.
pub(crate) proof fn lemma_ibail_item(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        super::btnative::bail_high(l),
    ensures
        ibail(p, l, k) ==> l.bail,
        !ibail(p, l, k) ==> bail_fails(p, l, p.insts@[k]),
        !ibail(p, l, k) && l.bail ==> narrow(p, p.insts@[k]),
        (p.insts@[k] is Any || p.insts@[k] is AnyNotNewline) ==> ibail(p, l, k) == l.bail && !narrow(p, p.insts@[k]),
{
    reveal(bail_fails);
    if !ibail(p, l, k) && l.bail {
        lemma_narrow_bail(p, l, p.insts@[k]);
    }
    if p.insts@[k] is Any || p.insts@[k] is AnyNotNewline {
        reveal(narrow);
    }
}

/// Unit tests `j..` that reach a unit of the bail class (`btrun::units_bail`)
/// of an item no such unit passes do not all pass.
proof fn lemma_bail_not_hold(p: Program<u8>, l: BtLay, inst: Inst, s: Seq<u8>, pos: int, j: int)
    requires
        bail_fails(p, l, inst),
        units_bail(p, l, inst, s, pos, j),
        0 <= j,
    ensures
        !units_hold(p, inst, s, pos, j),
    decreases item_units(p, inst) - j,
{
    reveal(bail_fails);
    let u = s[pos + j] as int;
    if in_b(l, u) {
        assert(!unit_ok(p, inst, j, u));
    } else {
        lemma_bail_not_hold(p, l, inst, s, pos, j + 1);
    }
}

/// `btnative::lemma_item_reads` with the item's bail compare `bb`
/// ([`ibail`]): a local item's tests that reach no bail exit read
/// [`item_reads_n`]: its units below 0x80, or (a narrow item without the
/// compare) a unit at or above 0x80 where it fails. Where the item
/// passes, they read [`item_reads`].
pub(crate) proof fn lemma_item_reads_n(p: Program<u8>, l: BtLay, bb: bool, inst: Inst, s: Seq<u8>, pos: int)
    requires
        l.bail,
        super::btnative::bail_high(l),
        item_ok(p, inst, true),
        !p.utf,
        0 <= pos,
        !bb ==> narrow(p, inst),
        !units_bail_i(p, l, bb, inst, s, pos, 0),
        (inst is Any || inst is AnyNotNewline) && local_item_spec(p, s, pos, inst) is Some && pos + 1 < s.len() ==> !in_b(
            l,
            s[pos + 1] as int,
        ),
    ensures
        item_reads_n(p, s, pos, inst),
        local_item_spec(p, s, pos, inst) is Some ==> item_reads(p, s, pos, inst),
{
    if !units_bail(p, l, inst, s, pos, 0) {
        super::btnative::lemma_item_reads(p, l, inst, s, pos);
        return;
    }
    // A narrow item without the compare reached a unit of the bail class:
    // it fails there.
    lemma_narrow_bail(p, l, inst);
    reveal(bail_fails);
    lemma_bail_not_hold(p, l, inst, s, pos, 0);
    lemma_item_spec(p, inst, s, pos);
    reveal(narrow);
    if !(inst is Literal) {
        assert(item_units(p, inst) == 1);
        assert(pos + 0 == pos);
        assert(in_b(l, s[pos] as int));
    }
}

/// [`narrow`] reads no mode: it holds of `p` exactly when of `nonutf(p)`.
pub(crate) proof fn lemma_narrow_nonutf(p: Program<u8>, inst: Inst)
    ensures
        narrow(nonutf(p), inst) == narrow(p, inst),
{
    reveal(narrow);
    assert(nonutf(p).classes == p.classes && nonutf(p).literals == p.literals);
}

/// A narrow item is a local item.
pub(crate) proof fn lemma_narrow_local(p: Program<u8>, inst: Inst)
    requires
        narrow(p, inst),
    ensures
        local_item(inst),
{
    reveal(narrow);
}

/// No unit at or above 0x80 passes any unit test of a narrow item.
pub(crate) proof fn lemma_narrow_units(p: Program<u8>, inst: Inst)
    requires
        narrow(p, inst),
    ensures
        forall|j: int, u: int|
            0 <= j < item_units(p, inst) && 0x80 <= u < 256 ==> !#[trigger] unit_ok(p, inst, j, u),
{
    reveal(narrow);
    assert forall|j: int, u: int| 0 <= j < item_units(p, inst) && 0x80 <= u < 256 implies !#[trigger] unit_ok(
        p,
        inst,
        j,
        u,
    ) by {
        match inst {
            Inst::Class(i) => super::btskip::lemma_ascii_class(p.classes@[i as int], u as u32),
            Inst::Literal(i) => assert(p.literals@[i as int]@[j] < 0x80),
            _ => {},
        }
    }
}

/// A narrow item of any program fails at a unit at or above 0x80, in
/// either mode: the character read there is not below 0x80
/// (`vm::spec::lemma_ascii_read`) and the item passes none that is not; a
/// literal's first unit is below 0x80.
proof fn lemma_narrow_item(p: Program<u8>, s: Seq<u8>, pos: int, inst: Inst)
    requires
        narrow(p, inst),
        0 <= pos < s.len(),
        s[pos] >= 0x80,
    ensures
        local_item_spec(p, s, pos, inst) is None,
{
    reveal(narrow);
    match inst {
        Inst::Literal(i) => {
            let lit = p.literals@[i as int]@;
            assert(lit[0] < 0x80);
            reveal(literal_spec);
            if literal_spec(s, pos, lit) {
                assert(s.subrange(pos, pos + lit.len())[0] == s[pos]);
            }
        },
        _ => {
            if let Some((c, n)) = char_at_spec(s, p.utf, pos) {
                if c < 0x80 {
                    lemma_ascii_read(s, p.utf, pos, c, n);
                } else if let Inst::Class(i) = inst {
                    super::btskip::lemma_ascii_class(p.classes@[i as int], c);
                }
            }
        },
    }
}

/// A narrow item of any program fails past the window's end: it reads a
/// unit.
proof fn lemma_narrow_end(p: Program<u8>, s: Seq<u8>, pos: int, inst: Inst)
    requires
        narrow(p, inst),
        pos >= s.len(),
    ensures
        local_item_spec(p, s, pos, inst) is None,
{
    reveal(narrow);
    reveal(char_at_spec);
    reveal(literal_spec);
}

/// At a unit at or above 0x80 a narrow item's step fails in UTF mode and
/// outside it.
pub(crate) proof fn lemma_narrow_none(p: Program<u8>, s: Seq<u8>, pos: int, inst: Inst)
    requires
        narrow(p, inst),
        0 <= pos < s.len(),
        s[pos] >= 0x80,
    ensures
        local_item_spec(p, s, pos, inst) is None,
        local_item_spec(nonutf(p), s, pos, inst) is None,
{
    lemma_narrow_nonutf(p, inst);
    lemma_narrow_item(p, s, pos, inst);
    lemma_narrow_item(nonutf(p), s, pos, inst);
}

/// `btutf::lemma_step_item` under [`item_reads_n`]: a local item at or
/// past `floor` whose reads are below 0x80, or a narrow one at a unit at
/// or above 0x80, moves as it does outside UTF mode (in the latter case
/// it fails in both).
pub(crate) proof fn lemma_step_item_n(p: Program<u8>, s: Seq<u8>, floor: int, pos: int, inst: Inst)
    requires
        floor <= pos,
        local_item(inst),
        item_reads_n(nonutf(p), s, pos, inst),
    ensures
        local_item_spec(nonutf(p), s, pos, inst) == local_item_spec(p, s, pos, inst),
{
    if inst is PropWide {
        // BT-propw: it reads no field of the program, its mode included.
        crate::vm::spec_propw::lemma_propw_mode(nonutf(p), p, s, pos, 0, inst->PropWide_prop, inst->PropWide_negated);
    } else if item_reads(nonutf(p), s, pos, inst) {
        super::btutf::lemma_step_item(p, s, floor, pos, inst);
    } else {
        lemma_narrow_nonutf(p, inst);
        lemma_narrow_none(p, s, pos, inst);
    }
}

/// `btcut::lemma_item_cut` under [`item_reads_n`]: a narrow item's
/// failing read at a unit at or above 0x80 fails in the window cut at `f`
/// too (at the unit, or past the cut's end), and its reads there are
/// [`item_reads_n`]'s.
pub(crate) proof fn lemma_item_cut_n(q: Program<u8>, s: Seq<u8>, f: int, pos: int, inst: Inst)
    requires
        !q.utf,
        local_item(inst),
        // BT-propw: none under the cut (`btutf::ref_ok_u`).
        !(inst is PropWide),
        0 <= f <= s.len(),
        f < s.len() ==> s[f] >= 0x80,
        pos <= f,
        item_reads_n(q, s, pos, inst),
    ensures
        local_item_spec(q, s.subrange(0, f), pos, inst) == local_item_spec(q, s, pos, inst),
        local_item_spec(q, s, pos, inst) matches Some(e) ==> e <= f,
        item_reads_n(q, s.subrange(0, f), pos, inst),
{
    if item_reads(q, s, pos, inst) {
        super::btcut::lemma_item_cut(q, s, f, pos, inst);
    } else {
        let c = s.subrange(0, f);
        lemma_narrow_item(q, s, pos, inst);
        if pos < f {
            assert(c[pos] == s[pos]);
            lemma_narrow_item(q, c, pos, inst);
        } else {
            lemma_narrow_end(q, c, pos, inst);
            reveal(narrow);
            assert(item_reads(q, c, pos, inst));
        }
    }
}

/// Every unit of `lit` is below 0x80, and it has one ([`narrow_lit`]).
fn narrow_lit_x(lit: &Vec<u8>) -> (r: bool)
    ensures
        r == narrow_lit(lit@),
{
    if lit.len() == 0 {
        return false;
    }
    let mut j = 0;
    while j < lit.len()
        invariant
            j <= lit@.len(),
            forall|k: int| 0 <= k < j ==> #[trigger] lit@[k] < 0x80,
        decreases lit@.len() - j,
    {
        if lit[j] >= 0x80 {
            return false;
        }
        j += 1;
    }
    true
}

/// A class of ASCII characters only (`btsim::ascii_class`), exactly.
fn ascii_class_eq_x(c: &Class) -> (r: bool)
    ensures
        r == ascii_class(*c),
{
    if c.negated || c.props.len() != 0 {
        return false;
    }
    let mut i = 0;
    while i < c.ranges.len()
        invariant
            i <= c.ranges@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] c.ranges@[j]).1 < 0x80,
        decreases c.ranges@.len() - i,
    {
        if c.ranges[i].1 >= 0x80 {
            return false;
        }
        i += 1;
    }
    let mut b = 16;
    while b < 32
        invariant
            16 <= b <= 32,
            forall|j: int| 16 <= j < b ==> #[trigger] c.bits[j] == 0,
        decreases 32 - b,
    {
        if c.bits[b] != 0 {
            return false;
        }
        b += 1;
    }
    true
}

/// The local item `inst` of `p` is narrow ([`narrow`]).
pub(crate) fn narrow_x(p: &Program<u8>, inst: &Inst) -> (r: bool)
    ensures
        r == narrow(*p, *inst),
{
    reveal(narrow);
    match inst {
        Inst::Char(c) => *c < 0x80,
        Inst::CharCaseless(a, b) => *a < 0x80 && *b < 0x80,
        Inst::Class(i) => (*i as usize) < p.classes.len() && ascii_class_eq_x(&p.classes[*i as usize]),
        Inst::Literal(i) => (*i as usize) < p.literals.len() && narrow_lit_x(&p.literals[*i as usize]),
        _ => false,
    }
}

/// A local item's tests at `q` (`btsim::units_insns`, with the flag `bb`)
/// start with their first test's compare, at `q`. Its own query: with
/// [`ibail`]'s flag, `ut_insns` revealed took `btnative::lemma_body_item`
/// past its rlimit.
pub(crate) proof fn lemma_units_first(
    is: Seq<super::check::Insn>,
    q: int,
    sets: Seq<Seq<bool>>,
    n: int,
    bb: bool,
    fail: int,
)
    requires
        super::sim::at_code(is, q, super::btsim::units_insns(q, sets, 0, n, bb, fail)),
        sets.len() >= 1,
    ensures
        super::btsim::units_insns(q, sets, 0, n, bb, fail).len() >= 1,
        super::btsim::units_insns(q, sets, 0, n, bb, fail)[0] == super::check::Insn::CmpX2X1,
        is[q] == super::check::Insn::CmpX2X1,
        0 <= q < is.len(),
{
    reveal(super::btsim::ut_insns);
    let ub = super::btsim::units_insns(q, sets, 0, n, bb, fail);
    let u0 = super::btsim::ut_insns(q, sets[0], n, bb, fail);
    assert(ub == u0 + super::btsim::units_insns(q + u0.len(), sets, 1, n, bb, fail));
    assert(u0[0] == super::check::Insn::CmpX2X1);
    super::btrun::lemma_at(is, q, ub, 0);
}

/// The backtrack routine's first word is no test's compare: what
/// `btnative::lemma_body_item` asks of it, on a query of its own.
pub(crate) proof fn lemma_back_first(is: Seq<super::check::Insn>, p: Program<u8>, l: BtLay)
    requires
        super::btsim::bt_code(is, p, l),
    ensures
        is[l.back] != super::check::Insn::CmpX2X1,
        0 <= l.back < is.len(),
{
    reveal(super::btsim::back_insns);
    super::btrun::lemma_at(is, l.back, super::btsim::back_insns(l), 0);
}

} // verus!

#[cfg(test)]
mod tests {
    use super::narrow_x;
    use crate::options::{CASELESS, CompileOptions, UTF};
    use crate::regex::Regex;
    use crate::vm::prog::Inst;

    /// Whether the program of `pat` (with `opts`) has an instruction
    /// `narrow_x` takes, and whether it has one it refuses among the
    /// single-character items, classes, caseless sets and literals.
    fn kinds(pat: &[u8], opts: u32) -> (bool, bool) {
        let re = Regex::new(pat, &CompileOptions::with_options(opts)).unwrap();
        let p = re.program().vm().unwrap().as_program();
        let mut yes = false;
        let mut no = false;
        for inst in &p.insts {
            let item = matches!(
                inst,
                Inst::Char(_)
                    | Inst::CharCaseless(..)
                    | Inst::NotChar(_)
                    | Inst::NotCharCaseless(..)
                    | Inst::Class(_)
                    | Inst::Literal(_)
                    | Inst::CaselessSet(_)
                    | Inst::Any
                    | Inst::AnyNotNewline
            );
            if item {
                if narrow_x(p, inst) {
                    yes = true;
                } else {
                    no = true;
                }
            }
        }
        (yes, no)
    }

    #[test]
    fn narrow_items_are_ascii_only() {
        // ASCII characters, pairs, classes and literals are narrow.
        assert_eq!(kinds(b"a", UTF), (true, false));
        assert_eq!(kinds(b"abc", UTF), (true, false));
        assert_eq!(kinds(b"(?i)y", UTF), (true, false));
        assert_eq!(kinds(b"[a-f0-9]", UTF), (true, false));
        assert_eq!(kinds(b"a", 0), (true, false));
        // Wide members, negations and `.` are not.
        assert_eq!(kinds(b"[^a]", UTF), (false, true));
        assert_eq!(kinds(b".", UTF), (false, true));
        assert_eq!(kinds("\u{10a}".as_bytes(), UTF), (false, true));
        assert_eq!(kinds("[a\u{10a}]".as_bytes(), UTF), (false, true));
        // #1440: UTF caseless `k`, `s`, `[k]` and `[s]` hold U+212A or
        // U+017F, so they are not narrow; outside UTF mode they are.
        assert_eq!(kinds(b"k", UTF | CASELESS), (false, true));
        assert_eq!(kinds(b"s", UTF | CASELESS), (false, true));
        assert_eq!(kinds(b"[k]", UTF | CASELESS), (false, true));
        assert_eq!(kinds(b"[sk]", UTF | CASELESS), (false, true));
        assert_eq!(kinds(b"k", CASELESS), (true, false));
    }
}
