//! The view of a UTF program for layer 1 (#835): the program its native
//! code is built for, when every unit at or above 0x80 goes to the bail
//! class (`btsim::bchk`), so that the code decides units below 0x80 only.
//!
//! - [`view_of`]: `q` is `p`'s view. The mode is off (`utf` and `ucp`),
//!   each class decides every unit below 0x80 as `p`'s does (a class with
//!   properties becomes a bitmap), a `Prop` and a `CaselessSet` become new
//!   bitmap classes deciding those units as the property and the set do,
//!   and a `UcpWordBoundary` becomes a `WordBoundary` when the tables'
//!   word units below 0x80 are `\p{Xwd}`'s. Everything else is `p`'s, and
//!   instruction indices do not move.
//! - [`view`]: the verified builder; its result is [`view_of`] the program,
//!   or `None` (not a UTF program, a property operand that does not
//!   convert, tables whose ASCII word units are not `\p{Xwd}`'s, no
//!   room for the classes' indices, or no memory for a class:
//!   `try_reserve` fails).
//! - [`lemma_view_class`], [`lemma_view_prop`], [`lemma_view_set`],
//!   [`lemma_view_wb`], [`lemma_view_shape`]: each instruction of the view
//!   tests a unit below 0x80 (`btsim::unit_ok`) as the UTF program's
//!   instruction does. No per-property table is evaluated in a proof: the
//!   bitmaps are the builder's, by `vm::verify::low_membership` and
//!   `vm::unicode::prop_holds`.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btsim::{nonutf, unit_ok};
use crate::vm::prog::{Class, ClassProp, InPlace, Inst, Program, PropKind, Property};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    boundary_char_before_spec, boundary_spec, char_at_spec, char_before_spec, split_unit_spec,
    word_spec,
};
#[cfg(verus_keep_ghost)]
use crate::vm::unicode::{ascii_around, ascii_boundary};
#[cfg(verus_keep_ghost)]
use crate::vm::verify::prop_spec;
use crate::vm::verify::{PropTables, low_membership, set_low_bit};
#[cfg(verus_keep_ghost)]
use crate::vm::verify::{
    class_member, in_props, in_ranges, lemma_bitmap_member, lemma_has_bit, low_bit, low_member,
    low_of, seen_ok,
};

verus! {

/// `\p{Xwd}`, the word characters of UCP's `\b`.
pub(crate) open spec fn xwd() -> ClassProp {
    ClassProp { prop: Property { kind: PropKind::Xwd, value: 0 }, negated: false }
}

/// The classes `a` and `b` have the same units below 0x80.
pub(crate) open spec fn same_low(a: Class, b: Class) -> bool {
    forall|u: u32| u < 0x80 ==> #[trigger] class_member(a, u) == class_member(b, u)
}

/// Class `c` of `q` has the units below 0x80 with the property item `cp`.
pub(crate) open spec fn class_prop(q: Program<u8>, c: int, cp: ClassProp) -> bool {
    &&& 0 <= c < q.classes@.len()
    &&& forall|u: u32| u < 0x80 ==> #[trigger] class_member(q.classes@[c], u) == prop_spec(cp, u)
}

/// Class `c` of `q` has the units below 0x80 in `set`.
pub(crate) open spec fn class_set(q: Program<u8>, c: int, set: Seq<u32>) -> bool {
    &&& 0 <= c < q.classes@.len()
    &&& forall|u: u32| u < 0x80 ==> #[trigger] class_member(q.classes@[c], u) == set.contains(u)
}

/// The tables' word units below 0x80 are `\p{Xwd}`'s.
pub(crate) open spec fn words_xwd(t: crate::tables::Tables) -> bool {
    forall|u: u32| u < 0x80 ==> #[trigger] word_spec(t, u) == prop_spec(xwd(), u)
}

/// Instruction `b` of the view `q` stands for instruction `a` of `p`.
pub(crate) open spec fn view_inst(p: Program<u8>, q: Program<u8>, a: Inst, b: Inst) -> bool {
    match a {
        Inst::Prop { prop, negated } => b matches Inst::Class(c) && class_prop(q, c as int, ClassProp { prop, negated }),
        Inst::CaselessSet(i) => 0 <= i < p.sets@.len() && (b matches Inst::Class(c) && class_set(q, c as int, p.sets@[i as int]@)),
        Inst::UcpWordBoundary { negated } => b == (Inst::WordBoundary { negated }) && words_xwd(p.tables),
        _ => b == a,
    }
}

/// `q` is the UTF program `p`'s view (the module's documentation).
pub(crate) open spec fn view_of(p: Program<u8>, q: Program<u8>) -> bool {
    &&& p.utf
    &&& !q.utf
    &&& !q.ucp
    &&& q.insts@.len() == p.insts@.len()
    &&& p.classes@.len() <= q.classes@.len() < 0xFFFF
    &&& forall|i: int| 0 <= i < p.classes@.len() ==> #[trigger] same_low(q.classes@[i], p.classes@[i])
    &&& forall|k: int| 0 <= k < p.insts@.len() ==> #[trigger] view_inst(p, q, p.insts@[k], q.insts@[k])
    &&& q == (Program { insts: q.insts, classes: q.classes, utf: false, ucp: false, ..p })
}

/// A class of no units: a bitmap of zeros.
fn empty_class() -> (r: Class)
    ensures
        r.ranges@.len() == 0,
        r.props@.len() == 0,
        !r.negated,
        forall|d: u8| !#[trigger] low_bit(r.bits, d),
{
    let r = Class { bits: [0u8; 32], ranges: Vec::new(), props: Vec::new(), negated: false, in_place: InPlace::Never, class_op: false };
    proof {
        assert forall|d: u8| !#[trigger] low_bit(r.bits, d) by {
            assert(d >> 3u8 < 32u8) by (bit_vector);
            assert(r.bits[(d >> 3u8) as int] == 0u8);
            assert(0u8 & (1u8 << (d & 7u8)) == 0u8) by (bit_vector);
        }
    }
    r
}

/// The bitmap class of `set`'s members below 256.
fn set_class(set: &Vec<u32>) -> (r: Class)
    ensures
        r.ranges@.len() == 0,
        r.props@.len() == 0,
        !r.negated,
        forall|c: u32| c < 256 ==> #[trigger] class_member(r, c) == set@.contains(c),
{
    let mut r = empty_class();
    let mut i: usize = 0;
    while i < set.len()
        invariant
            i <= set@.len(),
            r.ranges@.len() == 0,
            r.props@.len() == 0,
            !r.negated,
            forall|d: u8| #[trigger] low_bit(r.bits, d) == exists|j: int| 0 <= j < i && #[trigger] set@[j] == d as u32,
        decreases set@.len() - i,
    {
        let m = set[i];
        let ghost before = r.bits;
        if m < 256 {
            set_low_bit(&mut r.bits, m as u8);
        }
        proof {
            assert forall|d: u8| #[trigger] low_bit(r.bits, d) == exists|j: int| 0 <= j < i + 1 && #[trigger] set@[j] == d as u32 by {
                if m < 256 && d == m as u8 {
                    assert(set@[i as int] == d as u32);
                } else {
                    assert(low_bit(r.bits, d) == low_bit(before, d));
                    if exists|j: int| 0 <= j < i + 1 && #[trigger] set@[j] == d as u32 {
                        let j = choose|j: int| 0 <= j < i + 1 && #[trigger] set@[j] == d as u32;
                        assert(j < i);
                    }
                }
            }
        }
        i += 1;
    }
    proof {
        assert forall|c: u32| c < 256 implies #[trigger] class_member(r, c) == set@.contains(c) by {
            lemma_bitmap_member(r, c);
            assert((c as u8) as u32 == c);
            if set@.contains(c) {
                let j = choose|j: int| 0 <= j < set@.len() && set@[j] == c;
                assert(set@[j] == (c as u8) as u32);
            }
        }
    }
    r
}

/// A bitmap class `low` of `class`'s units below 256 has its units below
/// 0x80.
proof fn lemma_low_same(class: Class, low: Class)
    requires
        low_of(class, low),
    ensures
        same_low(low, class),
{
    assert forall|u: u32| u < 0x80 implies #[trigger] class_member(low, u) == class_member(class, u) by {
        lemma_bitmap_member(low, u);
        assert(low_bit(low.bits, u as u8) == low_member(class, (u as u8) as u32));
        assert((u as u8) as u32 == u);
    }
}

/// The class of no bits, no ranges, not negated and the one property item
/// `cp` has the units with it.
proof fn lemma_prop_member(c: Class, cp: ClassProp, u: u32)
    requires
        c.ranges@.len() == 0,
        c.props@ == seq![cp],
        !c.negated,
        forall|d: u8| !#[trigger] low_bit(c.bits, d),
        u < 256,
    ensures
        class_member(c, u) == prop_spec(cp, u),
{
    lemma_has_bit(c, u);
    assert(!low_bit(c.bits, u as u8));
    assert(!in_ranges(c.ranges@, u));
    assert(c.props@[0] == cp);
    assert(in_props(c.props@, u) == prop_spec(cp, u)) by {
        if prop_spec(cp, u) {
            assert(prop_spec(c.props@[0], u));
        }
    }
}

/// The bitmap class of the units below 256 with the property item `cp`;
/// `None` when its operand does not convert or there is no memory.
fn prop_class(cp: ClassProp, seen: &mut PropTables) -> (r: Option<Class>)
    requires
        seen_ok(old(seen)@),
    ensures
        seen_ok(final(seen)@),
        r matches Some(c) ==> forall|u: u32| u < 0x80 ==> #[trigger] class_member(c, u) == prop_spec(cp, u),
{
    let mut c = empty_class();
    let ghost bits = c.bits;
    if c.props.try_reserve(1).is_err() {
        return None;
    }
    c.props.push(cp);
    assert(c.props@ =~= seq![cp]);
    match low_membership(&c, seen) {
        Ok(Some(low)) => {
            proof {
                lemma_low_same(c, low);
                assert forall|u: u32| u < 0x80 implies #[trigger] class_member(low, u) == prop_spec(cp, u) by {
                    assert(class_member(low, u) == class_member(c, u));
                    lemma_prop_member(c, cp, u);
                }
            }
            Some(low)
        },
        _ => None,
    }
}

/// Whether the tables' word units below 0x80 are `\p{Xwd}`'s.
fn words_xwd_x(t: &crate::tables::Tables) -> (r: bool)
    ensures
        r ==> words_xwd(*t),
{
    let x = ClassProp { prop: Property { kind: PropKind::Xwd, value: 0 }, negated: false };
    assert(x == xwd());
    let mut u: u32 = 0;
    while u < 0x80
        invariant
            u <= 0x80,
            x == xwd(),
            forall|v: u32| v < u ==> #[trigger] word_spec(*t, v) == prop_spec(xwd(), v),
        decreases 0x80 - u,
    {
        match crate::vm::unicode::prop_holds(&x, u) {
            Ok(b) => {
                let w = t.is_word(u as u8);
                proof {
                    assert((u as u8) as u32 == u);
                    assert(w == word_spec(*t, u));
                }
                if w != b {
                    return false;
                }
            },
            Err(_) => return false,
        }
        u += 1;
    }
    true
}

/// The UTF program `p`'s view for layer 1 ([`view_of`]), or `None`.
// Called from the tests only.
#[allow(dead_code)]
pub(crate) fn view(p: Program<u8>) -> (r: Option<Program<u8>>)
    ensures
        r matches Some(q) ==> view_of(p, q),
{
    if !p.utf {
        return None;
    }
    let ghost p0 = p;
    let mut q = p;
    let n = q.insts.len();
    let nc = q.classes.len();
    if nc >= 0xFFFF || n >= 0xFFFF - nc {
        return None;
    }
    let mut seen: PropTables = Vec::new();
    // The classes: one with properties becomes its bitmap.
    let mut i: usize = 0;
    while i < nc
        invariant
            nc == p0.classes@.len(),
            n == p0.insts@.len(),
            i <= nc,
            q.classes@.len() == nc,
            q == (Program { classes: q.classes, ..p0 }),
            seen_ok(seen@),
            forall|j: int| 0 <= j < i ==> #[trigger] same_low(q.classes@[j], p0.classes@[j]),
            forall|j: int| i <= j < nc ==> #[trigger] q.classes@[j] == p0.classes@[j],
        decreases nc - i,
    {
        if q.classes[i].props.len() > 0 {
            match low_membership(&q.classes[i], &mut seen) {
                Ok(Some(low)) => {
                    proof {
                        lemma_low_same(q.classes@[i as int], low);
                    }
                    q.classes.set(i, low);
                },
                _ => return None,
            }
        }
        proof {
            assert forall|u: u32| u < 0x80 implies #[trigger] class_member(q.classes@[i as int], u) == class_member(
                p0.classes@[i as int],
                u,
            ) by {}
        }
        i += 1;
    }
    let ghost c1 = q.classes@;
    // The instructions: `Prop` and `CaselessSet` to new classes,
    // `UcpWordBoundary` to `WordBoundary`.
    let mut k: usize = 0;
    while k < n
        invariant
            nc == p0.classes@.len(),
            n == p0.insts@.len(),
            k <= n,
            nc < 0xFFFF,
            n < 0xFFFF - nc,
            q.insts@.len() == n,
            nc <= q.classes@.len() <= nc + k,
            q == (Program { insts: q.insts, classes: q.classes, ..p0 }),
            seen_ok(seen@),
            forall|j: int| 0 <= j < c1.len() ==> #[trigger] q.classes@[j] == c1[j],
            c1.len() == nc,
            forall|j: int| 0 <= j < nc ==> #[trigger] same_low(c1[j], p0.classes@[j]),
            forall|j: int| 0 <= j < k ==> #[trigger] view_inst(p0, q, p0.insts@[j], q.insts@[j]),
            forall|j: int| k <= j < n ==> #[trigger] q.insts@[j] == p0.insts@[j],
        decreases n - k,
    {
        let inst = q.insts[k];
        let ghost q1 = q;
        let made: Option<Class> = match inst {
            Inst::Prop { prop, negated } => match prop_class(ClassProp { prop, negated }, &mut seen) {
                Some(c) => Some(c),
                None => return None,
            },
            Inst::CaselessSet(s) => {
                if s as usize >= q.sets.len() {
                    return None;
                }
                Some(set_class(&q.sets[s as usize]))
            },
            Inst::UcpWordBoundary { negated } => {
                if !words_xwd_x(&q.tables) {
                    return None;
                }
                q.insts.set(k, Inst::WordBoundary { negated });
                None
            },
            _ => None,
        };
        if let Some(c) = made {
            let at = q.classes.len();
            if q.classes.try_reserve(1).is_err() {
                return None;
            }
            q.classes.push(c);
            q.insts.set(k, Inst::Class(at as u32));
        }
        proof {
            assert forall|j: int| 0 <= j < k + 1 implies #[trigger] view_inst(p0, q, p0.insts@[j], q.insts@[j]) by {
                if j < k {
                    assert(view_inst(p0, q1, p0.insts@[j], q1.insts@[j]));
                    assert(q.insts@[j] == q1.insts@[j]);
                    lemma_view_inst_grow(p0, q1, q, p0.insts@[j], q.insts@[j]);
                }
            }
        }
        k += 1;
    }
    let ghost qb = q;
    q.utf = false;
    q.ucp = false;
    proof {
        assert forall|i: int| 0 <= i < p0.classes@.len() implies #[trigger] same_low(q.classes@[i], p0.classes@[i]) by {
            assert(q.classes@[i] == c1[i]);
        }
        assert forall|j: int| 0 <= j < p0.insts@.len() implies #[trigger] view_inst(p0, q, p0.insts@[j], q.insts@[j]) by {
            assert(view_inst(p0, qb, p0.insts@[j], qb.insts@[j]));
            lemma_view_inst_grow(p0, qb, q, p0.insts@[j], q.insts@[j]);
        }
    }
    Some(q)
}

/// [`view_inst`] holds on in a program whose classes grew.
proof fn lemma_view_inst_grow(p: Program<u8>, q1: Program<u8>, q: Program<u8>, a: Inst, b: Inst)
    requires
        view_inst(p, q1, a, b),
        q1.classes@.len() <= q.classes@.len(),
        forall|j: int| 0 <= j < q1.classes@.len() ==> #[trigger] q.classes@[j] == q1.classes@[j],
    ensures
        view_inst(p, q, a, b),
{
}

// ---- What the view's instructions test ----

/// A class's instruction in the view tests a unit below 0x80 as in `p`.
pub(crate) proof fn lemma_view_class(p: Program<u8>, q: Program<u8>, k: int, u: u32)
    requires
        view_of(p, q),
        0 <= k < p.insts@.len(),
        p.insts@[k] matches Inst::Class(i) && i < p.classes@.len(),
        u < 0x80,
    ensures
        unit_ok(q, q.insts@[k], 0, u as int) == unit_ok(p, p.insts@[k], 0, u as int),
{
    assert(view_inst(p, q, p.insts@[k], q.insts@[k]));
    if let Inst::Class(i) = p.insts@[k] {
        assert(same_low(q.classes@[i as int], p.classes@[i as int]));
        assert(class_member(q.classes@[i as int], u) == class_member(p.classes@[i as int], u));
    }
}

/// A `Prop`'s instruction in the view tests a unit below 0x80 as the
/// property does.
pub(crate) proof fn lemma_view_prop(p: Program<u8>, q: Program<u8>, k: int, u: u32)
    requires
        view_of(p, q),
        0 <= k < p.insts@.len(),
        p.insts@[k] is Prop,
        u < 0x80,
    ensures
        p.insts@[k] matches Inst::Prop { prop, negated } && unit_ok(q, q.insts@[k], 0, u as int) == prop_spec(
            ClassProp { prop, negated },
            u,
        ),
{
    assert(view_inst(p, q, p.insts@[k], q.insts@[k]));
}

/// A `CaselessSet`'s instruction in the view tests a unit below 0x80 as
/// membership of the set.
pub(crate) proof fn lemma_view_set(p: Program<u8>, q: Program<u8>, k: int, u: u32)
    requires
        view_of(p, q),
        0 <= k < p.insts@.len(),
        p.insts@[k] is CaselessSet,
        u < 0x80,
    ensures
        p.insts@[k] matches Inst::CaselessSet(i) && (0 <= i < p.sets@.len() && unit_ok(q, q.insts@[k], 0, u as int)
            == p.sets@[i as int]@.contains(u)),
{
    assert(view_inst(p, q, p.insts@[k], q.insts@[k]));
}

/// A `UcpWordBoundary`'s instruction in the view is a `WordBoundary` whose
/// word units below 0x80 are `\p{Xwd}`'s.
pub(crate) proof fn lemma_view_wb(p: Program<u8>, q: Program<u8>, k: int, u: u32)
    requires
        view_of(p, q),
        0 <= k < p.insts@.len(),
        p.insts@[k] is UcpWordBoundary,
        u < 0x80,
    ensures
        p.insts@[k] matches Inst::UcpWordBoundary { negated } && q.insts@[k] == (Inst::WordBoundary { negated }),
        unit_ok(q, q.insts@[k], 0, u as int) == prop_spec(xwd(), u),
        word_spec(q.tables, u) == prop_spec(xwd(), u),
{
    assert(view_inst(p, q, p.insts@[k], q.insts@[k]));
    assert(words_xwd(p.tables));
}

/// The view's shape: `p`'s instructions but the UCP ones, its captures,
/// registers, literals, sets, newline and `\R` conventions, options and
/// tables, out of UTF and UCP mode.
pub(crate) proof fn lemma_view_shape(p: Program<u8>, q: Program<u8>)
    requires
        view_of(p, q),
    ensures
        q.insts@.len() == p.insts@.len(),
        forall|k: int|
            0 <= k < p.insts@.len() && !(p.insts@[k] is Prop || p.insts@[k] is CaselessSet || p.insts@[k] is UcpWordBoundary)
                ==> #[trigger] q.insts@[k] == p.insts@[k],
        q.captures == p.captures && q.regs == p.regs && q.literals == p.literals && q.sets == p.sets,
        q.newline == p.newline && q.bsr == p.bsr && q.compile_options == p.compile_options && q.extra_options
            == p.extra_options && q.tables == p.tables,
        !q.utf && !q.ucp,
{
    assert forall|k: int|
        0 <= k < p.insts@.len() && !(p.insts@[k] is Prop || p.insts@[k] is CaselessSet || p.insts@[k] is UcpWordBoundary)
            implies #[trigger] q.insts@[k] == p.insts@[k] by {
        assert(view_inst(p, q, p.insts@[k], q.insts@[k]));
    }
}

/// The view's `\b` (`\B` when `neg`) at `pos`, outside UTF mode with
/// tables whose word units below 0x80 are `\p{Xwd}`'s ([`words_xwd`]: a
/// `UcpWordBoundary`'s), where the units it reads are ASCII characters
/// (`vm::unicode::ascii_around`), is ASCII's boundary: what UCP's `\b`
/// answers there (UB1, `vm::unicode::lemma_ucp_ascii`).
pub(crate) proof fn lemma_view_boundary(t: crate::tables::Tables, s: Seq<u8>, floor: int, pos: int, neg: bool)
    requires
        words_xwd(t),
        0 <= floor,
        0 <= pos <= s.len(),
        ascii_around(s, floor, pos),
    ensures
        boundary_spec(t, s, floor, false, pos, neg) == (ascii_boundary(s, floor, pos) != neg),
{
    reveal(char_before_spec);
    reveal(boundary_char_before_spec);
    reveal(char_at_spec);
    reveal(split_unit_spec);
    if floor < pos {
        let u = s[pos - 1] as u32;
        assert(word_spec(t, u) == prop_spec(xwd(), u));
        cg_pcre2_unicode::props::lemma_xwd_ascii(u);
    }
    if pos < s.len() {
        let u = s[pos] as u32;
        assert(word_spec(t, u) == prop_spec(xwd(), u));
        cg_pcre2_unicode::props::lemma_xwd_ascii(u);
    }
}

/// A UTF program outside UCP mode with no `Prop`, `CaselessSet` or
/// `UcpWordBoundary` has itself out of UTF mode as a view: `nonutf(p)`,
/// the program `btutf::lemma_run_view` relates `p` to.
pub(crate) proof fn lemma_nonutf_view(p: Program<u8>)
    requires
        p.utf,
        !p.ucp,
        p.classes@.len() < 0xFFFF,
        forall|k: int|
            0 <= k < p.insts@.len() ==> !(#[trigger] p.insts@[k] is Prop) && !(p.insts@[k] is CaselessSet) && !(
            p.insts@[k] is UcpWordBoundary),
    ensures
        view_of(p, nonutf(p)),
{
    let q = nonutf(p);
    assert forall|k: int| 0 <= k < p.insts@.len() implies #[trigger] view_inst(p, q, p.insts@[k], q.insts@[k]) by {}
    assert forall|i: int| 0 <= i < p.classes@.len() implies #[trigger] same_low(q.classes@[i], p.classes@[i]) by {}
}

} // verus!

#[cfg(test)]
mod tests {
    use super::view;
    use crate::options::{CompileOptions, UCP, UTF};
    use crate::vm::prog::{Inst, Program};

    fn prog(pat: &str, o: u32) -> Program<u8> {
        let re = crate::Regex::<u8>::new(pat.as_bytes(), &CompileOptions::with_options(o)).unwrap();
        re.program().vm().unwrap().as_program().clone()
    }

    /// The units below 0x80 an instruction of a view takes (a class, a
    /// character or a caseless pair).
    fn units(p: &Program<u8>, i: Inst) -> Vec<bool> {
        (0u32..0x80)
            .map(|u| match i {
                Inst::Class(k) => {
                    let c = &p.classes[k as usize];
                    (c.bit(u) || c.ranges.iter().any(|&(lo, hi)| lo <= u && u <= hi)) != c.negated
                }
                Inst::Char(c) => u == c,
                Inst::CharCaseless(a, b) => u == a || u == b,
                _ => false,
            })
            .collect()
    }

    /// Each UCP construct's view tests every unit below 0x80 as the view
    /// of the same pattern without UCP does: their ASCII meanings agree,
    /// and the view has no UCP item left.
    #[test]
    fn a_ucp_view_tests_ascii_units_as_without_ucp() {
        let pats = [
            r"(\w)",
            r"(\W)",
            r"(\d)",
            r"(\D)",
            r"(\s)",
            r"(\S)",
            r"(\b)",
            r"(\B)",
            r"([[:alpha:]])",
            r"([[:lower:]])",
            r"([[:upper:]])",
            r"([[:alnum:]])",
            r"([[:digit:]])",
            r"([[:word:]])",
            r"([[:space:]])",
            r"([[:punct:]])",
            r"([[:graph:]])",
            r"([[:print:]])",
            r"([[:cntrl:]])",
            r"([[:xdigit:]])",
            r"([[:blank:]])",
            r"([^[:alpha:]])",
            r"([\w-])",
            r"([^\W_])",
            r"((?i)k)",
            r"((?i)s)",
            r"((?i)a)",
            r"(.)",
            r"(\h)",
            r"(\v)",
        ];
        for pat in pats {
            let va = view(prog(pat, UTF)).unwrap();
            let vb = view(prog(pat, UTF | UCP)).expect("a UCP program has a view");
            assert!(!vb.ucp && !vb.utf, "{pat}");
            assert_eq!(
                va.insts.len(),
                vb.insts.len(),
                "{pat}: {:?} vs {:?}",
                va.insts,
                vb.insts
            );
            for (k, (&x, &y)) in va.insts.iter().zip(vb.insts.iter()).enumerate() {
                assert!(
                    !matches!(
                        y,
                        Inst::Prop { .. } | Inst::CaselessSet(_) | Inst::UcpWordBoundary { .. }
                    ),
                    "{pat} at {k}: {y:?}"
                );
                match (x, y) {
                    (Inst::WordBoundary { negated: n }, Inst::WordBoundary { negated: m }) => {
                        assert_eq!(n, m, "{pat}")
                    }
                    (Inst::Class(_) | Inst::Char(_) | Inst::CharCaseless(..), _) => {
                        assert_eq!(units(&va, x), units(&vb, y), "{pat} at {k}: {x:?} vs {y:?}");
                    }
                    _ => assert_eq!(x, y, "{pat} at {k}"),
                }
            }
        }
        // `\p` on ASCII: the VM's own predicate, unit by unit.
        let ascii = |f: fn(u8) -> bool| (0u8..0x80).map(f).collect::<Vec<bool>>();
        for (pat, want) in [
            (r"(\p{L})", ascii(|u| u.is_ascii_alphabetic())),
            (r"(\p{Nd})", ascii(|u| u.is_ascii_digit())),
            (r"(\P{Lu})", ascii(|u| !u.is_ascii_uppercase())),
            (
                r"(\p{Xwd})",
                ascii(|u| u.is_ascii_alphanumeric() || u == b'_'),
            ),
            (r"(\p{Cc})", ascii(|u| u.is_ascii_control())),
        ] {
            let vb = view(prog(pat, UTF)).unwrap();
            let i = vb
                .insts
                .iter()
                .copied()
                .find(|i| matches!(i, Inst::Class(_)))
                .unwrap();
            assert_eq!(units(&vb, i), want, "{pat}");
        }
        // Outside UTF mode there is no view.
        assert!(view(prog(r"(\w)", UCP)).is_none());
    }
}
