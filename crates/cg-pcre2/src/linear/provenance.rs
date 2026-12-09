//! UB1's `reach_covers` from the lowering's and the compiler's facts
//! (verus/theorems/UB1.md, items 3 to 5): where the compiler's provenance
//! holds of a program (`compile::prov::items_from`, which
//! `compile::compile` ensures) and the reach bitmap holds [`reach_holds`]
//! of every node an item instruction or a backreference names, every
//! ASCII unit an item or a backreference starting in an ASCII window
//! consumes is in the bitmap ([`lemma_items_covered`],
//! [`lemma_refs_covered`]).
//!
//! Item 4: the nodes an item instruction names are ones the lowering's
//! walk marked. [`lemma_compiled_walked`] says so of every walk marking
//! of a linear-eligible pattern, and [`lemma_items_reached`] gives
//! [`lemma_items_covered`]'s bitmap premise from the lowering's facts.
//!
//! Item 5: [`linked`] states, of one IR, the lowering's facts
//! (`lower::reach_facts`), a provenance map of the program and the
//! program's newline convention; [`lemma_linked_covers`] gives
//! `reach_covers` from it over every ASCII window ([`ascii_window`]).
//! A backreference node is no kind the bitmap lists units for, so it
//! holds every ASCII unit (`reach_holds`' last arm): a pattern with a
//! reached one has every ASCII unit consumable.
//!
//! The window: a read at a position whose unit is ASCII takes that one
//! unit ([`lemma_read_ascii`]), so only the units of the window are
//! read there. Over a whole malformed subject searched without the UTF
//! check (`PCRE2_NO_UTF_CHECK`) a read after a lead unit can take ASCII
//! units a class's node need not list; `seam_at` reads only ASCII from
//! the attempt's start to its stop (`reach_stop`), and that window is the
//! one `vm::ucp_ascii::lemma_seam_answer` asks about.

#[cfg(verus_keep_ghost)]
use super::consumable;
#[cfg(verus_keep_ghost)]
use super::lower::{
    fragment, kids_closed, lemma_reached_marked, lemma_reached_walked, marked_reached,
    newline_unit_spec, reach_facts, reach_holds, walk_marks,
};
#[cfg(verus_keep_ghost)]
use super::{Facts, Linear, reach_stop, seam_at};
#[cfg(verus_keep_ghost)]
use crate::compile::prov::{
    item_from, items_from, lemma_items_at, lemma_reached_child, lit_in, node_in, reached_by, traced,
};
#[cfg(verus_keep_ghost)]
use crate::tables::Tables;
#[cfg(verus_keep_ghost)]
use crate::vm::exec::answer_c;
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    AttemptView, Config, across_char_spec, char_at_spec, literal_spec, local_item, local_item_spec,
    newline_at_spec, ref_next_c,
};
#[cfg(verus_keep_ghost)]
use crate::vm::ucp_ascii::{
    ascii_bs, bytes_of, items_covered, lemma_seam_answer, reach_covers, reach_has,
};
#[cfg(verus_keep_ghost)]
use crate::vm::{Class, CodeUnit, Inst, Newline, Program};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::ir::{Ir, NodeKind};
use vstd::prelude::*;

verus! {

/// Every unit of `s` from `lo` to `hi` that `s` has is ASCII: what
/// `reach_stop` gives from an attempt's start to its stop.
pub(crate) open spec fn ascii_window<U: CodeUnit>(s: Seq<U>, lo: int, hi: int) -> bool {
    forall|i: int| lo <= i <= hi && 0 <= i < s.len() ==> #[trigger] s[i].spec_value() < 0x80
}

/// The lowering's newline unit `newline` is the program's newline
/// convention `nl`, a single unit.
pub(crate) open spec fn newline_is(nl: Newline, newline: u8) -> bool {
    ||| (nl == Newline::Lf && newline == 0x0a)
    ||| (nl == Newline::Cr && newline == 0x0d)
    ||| (nl == Newline::Nul && newline == 0)
}

/// A program whose newline convention is `ir`'s, a one-unit one, has
/// that unit as its convention.
proof fn lemma_newline_is(nl: Newline, ir_newline: u32, newline: u8)
    requires
        nl as u32 == ir_newline,
        newline_unit_spec(ir_newline) == Some(newline),
    ensures
        newline_is(nl, newline),
{
    match nl {
        Newline::Cr => {},
        Newline::Lf => {},
        Newline::Nul => {},
        _ => {},
    }
}

/// A character read at an ASCII unit is that unit, alone.
proof fn lemma_read_ascii<U: CodeUnit>(s: Seq<U>, utf: bool, x: int)
    requires
        0 <= x < s.len(),
        s[x].spec_value() < 0x80,
    ensures
        char_at_spec(s, utf, x) == Some((s[x].spec_value(), 1int)),
{
    reveal(char_at_spec);
    U::lemma_unit_ascii(s[x]);
}

/// The units `across_char_spec` steps over are continuation units, none
/// of them ASCII.
proof fn lemma_across_high<U: CodeUnit>(s: Seq<U>, q: int, j: int)
    requires
        0 <= q <= j < across_char_spec(s, q),
    ensures
        j < s.len(),
        s[j].spec_value() >= 0x80,
    decreases s.len() - q,
{
    U::lemma_unit_ascii(s[q]);
    if j > q {
        lemma_across_high(s, q + 1, j);
    }
}

/// An ASCII unit an item instruction from node `n` consumes, read from an
/// ASCII unit, is one some node in `n` ([`node_in`]) takes, so it is in a
/// bitmap that holds [`reach_holds`] of each of them.
proof fn lemma_item_consumable<U: CodeUnit>(
    ir: &Ir,
    p: Program<U>,
    s: Seq<U>,
    n: int,
    inst: Inst,
    x: int,
    j: int,
    newline: u8,
    reach: [u8; 16],
)
    requires
        item_from(ir, p.classes@, p.literals@, p.sets@, n, inst),
        local_item(inst),
        local_item_spec(p, s, x, inst) matches Some(e) && j < e,
        0 <= x <= j < s.len(),
        s[j].spec_value() < 0x80,
        s[x].spec_value() < 0x80,
        p.newline as u32 == ir.newline,
        forall|m: int| 0 <= m < ir.nodes@.len() && #[trigger] node_in(ir, n, m) ==> reach_holds(ir, m, newline, reach),
    ensures
        reach_has(reach, s[j].spec_value()),
{
    let v = s[j].spec_value();
    let b = v as u8;
    assert(b as u32 == v);
    assert(node_in(ir, n, n));
    assert(reach_holds(ir, n, newline, reach));
    match inst {
        Inst::Literal(i) => {
            reveal(literal_spec);
            let lit = p.literals@[i as int]@;
            assert(s.subrange(x, x + lit.len()) == lit);
            assert(s.subrange(x, x + lit.len())[j - x] == s[j]);
            assert(lit[j - x].spec_value() == v);
            assert(lit_in(ir, n, v));
            let m = choose|m: int| 0 <= m < ir.nodes@.len() && #[trigger] node_in(ir, n, m) && ir.nodes@[m].kind == NodeKind::Literal(
                v,
            );
            assert(reach_holds(ir, m, newline, reach));
        },
        Inst::AnyUnit => {
            assert(consumable(reach, b));
        },
        Inst::Any => {
            if p.utf && j > x {
                lemma_across_high(s, x + 1, j);
            }
            assert(consumable(reach, b));
        },
        Inst::AnyNotNewline => {
            if p.utf && j > x {
                lemma_across_high(s, x + 1, j);
            }
            assert(j == x);
            // A reached `.` names a one-unit newline (`reach_holds`).
            lemma_newline_is(p.newline, ir.newline, newline);
            assert(newline_at_spec(s, p.newline, p.utf, x) is None);
            reveal(newline_at_spec);
            assert(b != newline);
            assert(consumable(reach, b));
        },
        _ => {
            lemma_read_ascii(s, p.utf, x);
            assert(j == x);
            if let Inst::CharCaseless(_, _) = inst {
                if let NodeKind::CaselessLiteral(cl) = ir.nodes@[n].kind {
                    assert(cl.others@[0] == cl.others@[0]);
                }
            }
            // VS-prop: a property passes over ASCII what its node holds of.
            if let Inst::Prop { prop, negated } = inst {
                if let NodeKind::Property(pi) = ir.nodes@[n].kind {
                    crate::vm::spec_prop::lemma_prop_from_at(prop, negated, pi, v);
                }
            }
            // VS-cset: a caseless set holds over ASCII only its node's
            // characters.
            if let Inst::CaselessSet(i) = inst {
                reveal(crate::vm::spec_cset::cset_char);
                crate::vm::spec_cset::lemma_cset_from_at(p.sets@[i as int]@, ir.nodes@[n].kind, v);
                if let NodeKind::CaselessLiteral(cl) = ir.nodes@[n].kind {
                    if v != cl.c {
                        let m = choose|m: int| 0 <= m < cl.others@.len() && cl.others@[m] == v;
                        assert(cl.others@[m] < 0x80);
                    }
                }
            }
            assert(consumable(reach, b));
        },
    }
}

/// UB1 item 3: where `prov` is the program's provenance and the bitmap
/// holds [`reach_holds`] of every node an item instruction names (and of
/// a literal run's characters), every ASCII unit an item instruction of
/// `p` starting in the ASCII window `[lo, hi]` consumes is in the bitmap:
/// the item half of `reach_covers`.
pub(crate) proof fn lemma_items_covered<U: CodeUnit>(
    ir: &Ir,
    p: Program<U>,
    v: AttemptView<U>,
    prov: Seq<int>,
    newline: u8,
    reach: [u8; 16],
    lo: int,
    hi: int,
)
    requires
        items_from(ir, p.classes@, p.literals@, p.sets@, p.insts@, prov),
        forall|pc: int, m: int|
            #![trigger traced(p.insts@[pc]), node_in(ir, prov[pc], m)]
            0 <= pc < p.insts@.len() && traced(p.insts@[pc]) && 0 <= m < ir.nodes@.len() && node_in(ir, prov[pc], m)
                ==> reach_holds(ir, m, newline, reach),
        p.newline as u32 == ir.newline,
        0 <= lo,
        ascii_window(v.s, lo, hi),
    ensures
        items_covered(p, v, reach, lo, hi),
{
    lemma_items_at(ir, p.classes@, p.literals@, p.sets@, p.insts@, prov);
    assert forall|k: int, x: int, j: int|
        #![trigger local_item_spec(p, v.s, x, p.insts@[k]), v.s[j]]
        0 <= k < p.insts@.len() && local_item(p.insts@[k]) && lo <= x <= hi && x <= j < v.s.len() && v.s[j].spec_value()
            < 0x80 && (local_item_spec(p, v.s, x, p.insts@[k]) matches Some(e) && j < e) implies reach_has(reach, v.s[j].spec_value()) by {
        assert(traced(p.insts@[k]));
        assert(v.s[x].spec_value() < 0x80);
        assert forall|m: int| 0 <= m < ir.nodes@.len() && #[trigger] node_in(ir, prov[k], m) implies reach_holds(
            ir,
            m,
            newline,
            reach,
        ) by {
            assert(traced(p.insts@[k]));
        }
        lemma_item_consumable(ir, p, v.s, prov[k], p.insts@[k], x, j, newline, reach);
    }
}

/// UB1 item 5, the backreference half of `reach_covers`: a backreference
/// that consumes is one from a backreference node ([`item_from`]), whose
/// [`reach_holds`] puts every ASCII unit in the bitmap.
pub(crate) proof fn lemma_refs_covered<U: CodeUnit>(
    ir: &Ir,
    p: Program<U>,
    v: AttemptView<U>,
    prov: Seq<int>,
    newline: u8,
    reach: [u8; 16],
    lo: int,
    hi: int,
)
    requires
        items_from(ir, p.classes@, p.literals@, p.sets@, p.insts@, prov),
        forall|pc: int, m: int|
            #![trigger traced(p.insts@[pc]), node_in(ir, prov[pc], m)]
            0 <= pc < p.insts@.len() && traced(p.insts@[pc]) && 0 <= m < ir.nodes@.len() && node_in(ir, prov[pc], m)
                ==> reach_holds(ir, m, newline, reach),
        // BT-refu-wide: no native view's backreference ([`linked`]).
        forall|k: int| 0 <= k < p.insts@.len() ==> !(#[trigger] p.insts@[k] is BackrefWide),
    ensures
        forall|k: int, c: Config, j: int|
            #![trigger ref_next_c(p, v, c, p.insts@[k]), v.s[j]]
            0 <= k < p.insts@.len() && lo <= c.pos <= hi && c.pos <= j < v.s.len() && v.s[j].spec_value() < 0x80 && (ref_next_c(
                p,
                v,
                c,
                p.insts@[k],
            ) matches Some(Some(e)) && j < e) ==> reach_has(reach, v.s[j].spec_value()),
{
    lemma_items_at(ir, p.classes@, p.literals@, p.sets@, p.insts@, prov);
    assert forall|k: int, c: Config, j: int|
        #![trigger ref_next_c(p, v, c, p.insts@[k]), v.s[j]]
        0 <= k < p.insts@.len() && lo <= c.pos <= hi && c.pos <= j < v.s.len() && v.s[j].spec_value() < 0x80 && (ref_next_c(
            p,
            v,
            c,
            p.insts@[k],
        ) matches Some(Some(e)) && j < e) implies reach_has(reach, v.s[j].spec_value()) by {
        let inst = p.insts@[k];
        assert(inst is Backref || inst is BackrefList || inst is BackrefCaseless);
        assert(traced(inst));
        let n = prov[k];
        assert(item_from(ir, p.classes@, p.literals@, p.sets@, n, inst));
        assert(node_in(ir, n, n));
        assert(reach_holds(ir, n, newline, reach));
        assert(ir.nodes@[n].kind is Backref);
        let b = v.s[j].spec_value() as u8;
        assert(consumable(reach, b));
    }
}

/// A node in node `n` ([`node_in`]: `n`, or one of its items when it is
/// a sequence) is reached when `n` is.
proof fn lemma_in_reached(ir: &Ir, n: int, m: int)
    requires
        reached_by(ir, n),
        0 <= n < ir.nodes@.len(),
        node_in(ir, n, m),
    ensures
        reached_by(ir, m),
{
    if m != n {
        if let NodeKind::Concat(items) = ir.nodes@[n].kind {
            let k = choose|k: int| 0 <= k < items@.len() && #[trigger] items@[k].spec_index() == m;
            assert(cg_pcre2_syntax::ir::is_child(&ir.nodes@[n].kind, items@[k]));
            lemma_reached_child(ir, n, items@[k]);
        }
    }
}

/// UB1 item 4: for a pattern in the documented fragment (every pattern
/// the lowering takes, `lower::lower_with`), every node an item
/// instruction or a backreference of the program names, and each node
/// in it (a literal run's characters), is marked reached by every walk
/// marking, the lowering's own among them: the compiler names only nodes
/// `reached_by` the root (`compile::prov::items_from`), and the walk
/// marks all of those (`lower::lemma_reached_walked`).
pub(crate) proof fn lemma_compiled_walked<U: CodeUnit>(
    ir: &Ir,
    tables: &Tables,
    flags: Seq<u8>,
    classes: Seq<Class>,
    literals: Seq<Vec<U>>,
    sets: Seq<Vec<u32>>,
    insts: Seq<Inst>,
    prov: Seq<int>,
)
    requires
        fragment(ir, tables),
        walk_marks(ir, flags),
        items_from(ir, classes, literals, sets, insts, prov),
    ensures
        forall|pc: int, m: int|
            #![trigger traced(insts[pc]), node_in(ir, prov[pc], m)]
            0 <= pc < insts.len() && traced(insts[pc]) && node_in(ir, prov[pc], m) ==> marked_reached(flags, m),
{
    lemma_items_at(ir, classes, literals, sets, insts, prov);
    assert forall|pc: int, m: int|
        0 <= pc < insts.len() && #[trigger] traced(insts[pc]) && #[trigger] node_in(ir, prov[pc], m) implies marked_reached(
        flags,
        m,
    ) by {
        lemma_in_reached(ir, prov[pc], m);
        lemma_reached_walked(ir, tables, flags, m);
    }
}

/// UB1 item 4, as [`lemma_items_covered`] asks it: where the facts of
/// `ir`'s lowering have a reach bitmap ([`reach_facts`]) and `prov` is
/// the program's provenance, the bitmap holds [`reach_holds`] of every
/// node an item instruction or a backreference names and of each node in
/// it. The bitmap's walk marking is closed under every kind of child
/// (`lower::kids_closed`), so it marks every node `reached_by` the root.
pub(crate) proof fn lemma_items_reached<U: CodeUnit>(
    ir: &Ir,
    f: Facts,
    set: [u8; 16],
    classes: Seq<Class>,
    literals: Seq<Vec<U>>,
    sets: Seq<Vec<u32>>,
    insts: Seq<Inst>,
    prov: Seq<int>,
)
    requires
        reach_facts(ir, f),
        f.ascii_reach == Some(set),
        items_from(ir, classes, literals, sets, insts, prov),
    ensures
        forall|pc: int, m: int|
            #![trigger traced(insts[pc]), node_in(ir, prov[pc], m)]
            0 <= pc < insts.len() && traced(insts[pc]) && 0 <= m < ir.nodes@.len() && node_in(ir, prov[pc], m)
                ==> reach_holds(ir, m, f.newline, set),
{
    lemma_items_at(ir, classes, literals, sets, insts, prov);
    let flags = choose|flags: Seq<u8>|
        #[trigger] walk_marks(ir, flags) && kids_closed(ir, flags) && forall|i: int|
            #[trigger] marked_reached(flags, i) ==> reach_holds(ir, i, f.newline, set);
    assert forall|pc: int, m: int|
        0 <= pc < insts.len() && #[trigger] traced(insts[pc]) && 0 <= m < ir.nodes@.len() && #[trigger] node_in(
            ir,
            prov[pc],
            m,
        ) implies reach_holds(ir, m, f.newline, set) by {
        lemma_in_reached(ir, prov[pc], m);
        lemma_reached_marked(ir, flags, m);
    }
}

/// UB1 item 5: the linear engine's facts `f` speak of `ir`
/// ([`reach_facts`]), the program `p` has a provenance map over the same
/// IR (`compile::prov::items_from`), and its newline convention is the
/// IR's. `engine::Program::vm_linked` states it of the program the
/// pattern's VM runs and its linear engine's checked IR and facts.
pub(crate) open spec fn linked<U: CodeUnit>(ir: Ir, f: Facts, p: Program<U>) -> bool {
    &&& reach_facts(&ir, f)
    &&& p.newline as u32 == ir.newline
    &&& exists|prov: Seq<int>| #[trigger] items_from(&ir, p.classes@, p.literals@, p.sets@, p.insts@, prov)
    &&& (f.ascii_only && f.ascii_reach is None ==> crate::vm::ucp_ascii::lead_shape(p))
    // BT-refu-wide: a verified program holds no native view's
    // backreference (`vm::verify::inst_ok` refuses it).
    &&& forall|k: int| 0 <= k < p.insts@.len() ==> !(#[trigger] p.insts@[k] is BackrefWide)
}

/// UB1 item 5, the composition: where [`linked`] holds and the facts
/// have a reach bitmap, it covers every ASCII unit an item or a
/// backreference of `p` starting in an ASCII window consumes
/// (`vm::ucp_ascii::reach_covers`).
pub(crate) proof fn lemma_linked_covers<U: CodeUnit>(
    ir: Ir,
    f: Facts,
    p: Program<U>,
    v: AttemptView<U>,
    reach: [u8; 16],
    lo: int,
    hi: int,
)
    requires
        linked(ir, f, p),
        f.ascii_reach == Some(reach),
        0 <= lo,
        ascii_window(v.s, lo, hi),
    ensures
        reach_covers(p, v, reach, lo, hi),
{
    let prov = choose|prov: Seq<int>| #[trigger] items_from(&ir, p.classes@, p.literals@, p.sets@, p.insts@, prov);
    lemma_items_reached(&ir, f, reach, p.classes@, p.literals@, p.sets@, p.insts@, prov);
    lemma_items_covered(&ir, p, v, prov, f.newline, reach, lo, hi);
    lemma_refs_covered(&ir, p, v, prov, f.newline, reach, lo, hi);
}

/// UB1 step 4 with its premise discharged: for an `ascii_reach` pattern
/// whose linear engine is [`linked`] to the program `p` its VM runs,
/// where `seam_at` holds at `at`, the state model's attempt at `at` over
/// `p` answers as over `q`, `p` with each UCP `\b` as ASCII's
/// (`vm::ucp_ascii::lemma_seam_answer`, its `reach_covers` from
/// [`lemma_linked_covers`] over the window from `at` to the stop). `p`
/// is over units of any width whose values are the bytes `b` `seam_at`
/// reads (`vm::ucp_ascii::bytes_of`).
pub(crate) proof fn lemma_linked_seam<U: CodeUnit>(
    linear: &Linear,
    p: Program<U>,
    q: Program<U>,
    v: AttemptView<U>,
    b: Seq<u8>,
    at: int,
)
    requires
        linked(linear.checked(), linear.spec_facts(), p),
        linear.spec_facts().ascii_only,
        linear.spec_facts().ascii_reach is Some,
        bytes_of(v.s, b),
        seam_at(linear, b, at),
        ascii_bs(p, q),
        crate::vm::spec::no_group(p),
        0 <= v.floor,
        0 <= at,
    ensures
        answer_c(p, v, at) == answer_c(q, v, at),
{
    let reach = linear.spec_facts().ascii_reach->Some_0;
    assert forall|stop: int| #[trigger] reach_stop(reach, b, at, stop) implies reach_covers(p, v, reach, at, stop) by {
        assert forall|i: int| at <= i <= stop && 0 <= i < v.s.len() implies #[trigger] v.s[i].spec_value() < 0x80 by {
            assert(v.s[i].spec_value() == b[i] as u32);
            if i < stop {
                assert(b[i] < 0x80);
            }
        }
        assert(ascii_window(v.s, at, stop));
        lemma_linked_covers(linear.checked(), linear.spec_facts(), p, v, reach, at, stop);
    }
    lemma_seam_answer(linear, p, q, v, b, at, reach);
}

/// S-le1-1's restated contract over the program `p` the pattern's VM
/// runs, of any width (UB1, #1155): for a pattern whose linear engine
/// reads a UCP `\b` as ASCII's, at every attempt where `seam_at` holds
/// over the subject's bytes `b`, the state model's attempt over `p`
/// answers as over every `q` that is `p` with each UCP `\b` as ASCII's
/// (`vm::ucp_ascii::ascii_bs`). `linear::exec` ensures it of the program
/// its prefilter's code object runs. It speaks of a program with no group
/// (`vm::spec::no_group`, VS-group): with groups specified, a lookbehind
/// moves before the window `seam_at` reads. A pattern the lowering takes
/// has none; deriving that from [`linked`] is UB1's follow-up.
pub(crate) open spec fn seam_holds<U: CodeUnit>(linear: &Linear, p: Program<U>) -> bool {
    linear.spec_facts().ascii_only ==> forall|q: Program<U>, v: AttemptView<U>, b: Seq<u8>, at: int|
        #![trigger answer_c(q, v, at), bytes_of(v.s, b)]
        bytes_of(v.s, b) && seam_at(linear, b, at) && ascii_bs(p, q) && crate::vm::spec::no_group(p) && 0 <= v.floor && 0 <= at <= v.s.len() ==> answer_c(
            p,
            v,
            at,
        ) == answer_c(q, v, at)
}

/// [`seam_holds`] for a program [`linked`] to the linear engine where
/// it reads a UCP `\b` as ASCII's: [`lemma_linked_seam`] with a reach
/// bitmap, [`lemma_linked_lead`] without.
pub(crate) proof fn lemma_linked_holds<U: CodeUnit>(linear: &Linear, p: Program<U>)
    requires
        linear.spec_facts().ascii_only ==> linked(linear.checked(), linear.spec_facts(), p),
    ensures
        seam_holds(linear, p),
{
    if linear.spec_facts().ascii_only {
        assert forall|q: Program<U>, v: AttemptView<U>, b: Seq<u8>, at: int|
            #![trigger answer_c(q, v, at), bytes_of(v.s, b)]
            bytes_of(v.s, b) && seam_at(linear, b, at) && ascii_bs(p, q) && crate::vm::spec::no_group(p) && 0 <= v.floor && 0 <= at <= v.s.len() implies answer_c(
            p,
            v,
            at,
        ) == answer_c(q, v, at) by {
            if linear.spec_facts().ascii_reach is Some {
                lemma_linked_seam(linear, p, q, v, b, at);
            } else {
                lemma_linked_lead(linear, p, q, v, b, at);
            }
        }
    }
}

/// UB1 item 6 with its premise discharged: for a pattern whose only UCP
/// `\b` is its first item (`ascii_only` without a reach bitmap), whose
/// linear engine is [`linked`] to the program `p` its VM runs, where
/// `seam_at` holds at `at`, the state model's attempt at `at` over `p`
/// answers as over `q`, `p` with each UCP `\b` as ASCII's
/// (`vm::ucp_ascii::lemma_seam_lead`, its `lead_shape` from [`linked`]).
pub(crate) proof fn lemma_linked_lead<U: CodeUnit>(
    linear: &Linear,
    p: Program<U>,
    q: Program<U>,
    v: AttemptView<U>,
    b: Seq<u8>,
    at: int,
)
    requires
        linked(linear.checked(), linear.spec_facts(), p),
        linear.spec_facts().ascii_only,
        linear.spec_facts().ascii_reach is None,
        bytes_of(v.s, b),
        seam_at(linear, b, at),
        ascii_bs(p, q),
        crate::vm::spec::no_group(p),
        0 <= v.floor,
        0 <= at <= v.s.len(),
    ensures
        answer_c(p, v, at) == answer_c(q, v, at),
{
    crate::vm::ucp_ascii::lemma_seam_lead(linear, p, q, v, b, at);
}

} // verus!
