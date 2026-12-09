//! The native view of a UTF program (BT-wide, #1825, W-a;
//! verus/theorems/JIT-UTF-wide.md): the run of the view is the run of the
//! program.
//!
//! [`wview_of`]`(p, w)`: `w` is `p` but at its wide caseless items, each a
//! `LiteralAlt` over its members' UTF-8 encodings, appended to `p`'s
//! literals; no repeat's item and no one-step lookaround's body is one.
//! [`lemma_wview_run`]: in UTF mode the state model's run of `w` is the run
//! of `p`, step for step, on any subject: at a wide item by the bridge
//! (`spec_lalt::lemma_wide_item`), elsewhere because each step reads the
//! same instructions and the same fields of both.
//!
//! The run lemmas take [`wview_eqv`], [`wview_of`] up to views: `w`'s
//! fields but the instructions and literals hold `p`'s by their views
//! ([`same_parts`]), so that a copy of the view built field by field
//! ([`wcopy`], [`lemma_wcopy_run`]) answers as `p` too, where it cannot
//! be shown `==` to a struct update of `p`.
//!
//! A backreference keeps its instruction in the view and steps the same
//! in both ([`lemma_ref_same`], BT-refu-wide, #1825's slice 3), but a
//! caseless `Backref` outside a repeat's item or a one-step body, which
//! the view gives as `BackrefWide` ([`refw_at`], [`lemma_refw_step`]).
//! The route (`wview_premises`) takes a `Backref` but no caseless
//! `BackrefList`, nor a program with a group the state model steps as a
//! group ([`super::spec::no_group`]).
//!
//! [`lemma_wview_run_cv`] (VS-wview-cv, #1924;
//! verus/theorems/JIT-UTF-refw-cv.md) is [`lemma_wview_run`] over the
//! state model with verbs (`spec::vm_run_cv`), for a program of [`wcv`]:
//! conditions on the capture state and counted groups' tests and
//! empty-iteration checks step alike in both.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::prog::{CalloutPoint, Inst, Program};
#[cfg(verus_keep_ghost)]
use super::spec::{
    AttemptView, ChoiceC, Config, RepNext, boundary_spec, char_ok, give_back_spec, local_item,
    local_item_spec, look1_at, look1_holds, moved, no_group, push_lift, rep_back, rep_local,
    rep_quick_fail, rep_start, take_run, vm_back_c, vm_rep_c, vm_run_c, word_spec,
};
#[cfg(verus_keep_ghost)]
use super::spec_cset::cset_char;
#[cfg(verus_keep_ghost)]
use super::spec_lalt::{encodes, lalt_spec};
#[cfg(verus_keep_ghost)]
use super::spec_propw::propw_at;
#[cfg(verus_keep_ghost)]
use crate::compile::subset::same_class;
#[cfg(verus_keep_ghost)]
use crate::tables::Tables;
#[cfg(verus_keep_ghost)]
use vstd::utf8::is_scalar;

verus! {

// ---- The view ----

/// The members of the wide caseless item `inst` of `p`: a pair's two, a
/// set's members.
pub(crate) open spec fn members(p: Program<u8>, inst: Inst) -> Seq<u32> {
    match inst {
        Inst::CharCaseless(a, b) => seq![a, b],
        Inst::CaselessSet(i) => if (i as int) < p.sets@.len() {
            p.sets@[i as int]@
        } else {
            seq![]
        },
        _ => seq![],
    }
}

/// `w` holds at `k` the `LiteralAlt` over the encodings of the members of
/// `p`'s wide caseless item there, which no repeat repeats and no one-step
/// lookaround holds as its body.
pub(crate) open spec fn wide_at(p: Program<u8>, w: Program<u8>, k: int) -> bool {
    &&& p.insts@[k] is CharCaseless || (p.insts@[k] matches Inst::CaselessSet(i) && (i as int) < p.sets@.len())
    &&& k == 0 || !(p.insts@[k - 1] is RepeatOne || p.insts@[k - 1] is LookStart)
    &&& w.insts@[k] matches Inst::LiteralAlt { first, count } && count as int == members(p, p.insts@[k]).len()
        && encodes(w.literals@, first as int, members(p, p.insts@[k]))
}

/// `w` holds at `k` the wide caseless backreference over `p`'s caseless
/// `Backref` there (BT-refu-wide), under the program's case options, or
/// over `p`'s `BackrefCaseless` there under its own (BT-refc, #2201),
/// which no repeat repeats and no one-step lookaround holds as its body.
pub(crate) open spec fn refw_at(p: Program<u8>, w: Program<u8>, k: int) -> bool {
    &&& refw_src(p.insts@[k])
    &&& w.insts@[k] matches Inst::BackrefWide { group: g, extra: x, .. } && g == refw_group(p.insts@[k]) && x == refw_extra(
        p,
        p.insts@[k],
    )
    &&& k == 0 || !(p.insts@[k - 1] is RepeatOne || p.insts@[k - 1] is LookStart)
}

/// The backreferences the view gives as `BackrefWide`: a caseless
/// `Backref` (BT-refu-wide) or a `BackrefCaseless` (BT-refc, #2201).
pub(crate) open spec fn refw_src(inst: Inst) -> bool {
    inst matches Inst::Backref { caseless: true, .. } || inst is BackrefCaseless
}

/// The group of a [`refw_src`] backreference.
pub(crate) open spec fn refw_group(inst: Inst) -> u32 {
    match inst {
        Inst::Backref { group, .. } => group,
        Inst::BackrefCaseless { group, .. } => group,
        _ => 0,
    }
}

/// The extra option bits a [`refw_src`] backreference of `p` compares
/// under: `p`'s for a `Backref`, its own for a `BackrefCaseless`.
pub(crate) open spec fn refw_extra(p: Program<u8>, inst: Inst) -> u32 {
    match inst {
        Inst::BackrefCaseless { extra, .. } => extra,
        _ => p.extra_options,
    }
}

/// `w` holds at `k` the `AnyWide` over `p`'s lone `.` there (BT-wany):
/// `Any`, or `AnyNotNewline` as `AnyWide { nl: true }`, which no repeat
/// repeats and no one-step lookaround holds as its body.
pub(crate) open spec fn wanyv_at(p: Program<u8>, w: Program<u8>, k: int) -> bool {
    &&& p.insts@[k] is Any || p.insts@[k] is AnyNotNewline
    &&& k == 0 || !(p.insts@[k - 1] is RepeatOne || p.insts@[k - 1] is LookStart)
    &&& w.insts@[k] == (Inst::AnyWide { nl: p.insts@[k] is AnyNotNewline })
}

/// `w` holds at `k` the `NlWide` over `p`'s `\R` there (VS-nlw, #2132),
/// lone or a repeat's item (BT-R-rep-utf, #1783: `nlrep::nl_rep` over
/// `NlWide`), which no lookaround holds as its body. The canonical view
/// gives it at [`nlw_item`] (BT-R-utf, #1784).
pub(crate) open spec fn nlw_at(p: Program<u8>, w: Program<u8>, k: int) -> bool {
    &&& p.insts@[k] is AnyNewline
    &&& k == 0 || !(p.insts@[k - 1] is LookStart)
    &&& w.insts@[k] is NlWide
}

/// VS-nlw (#2132): an `NlWide` of `w` at `k` over `p`'s `\R` there steps
/// as `p`'s `\R` in UTF mode, whatever `w.utf` is, so in `w` outside UTF
/// mode too (`btsim::nonutf`): `spec::nlw_next` reads `bsr` and not
/// `utf` (`spec::lemma_nlw_mode`), and in UTF mode is `nl_next`
/// (`spec::lemma_nlw_utf`).
pub(crate) proof fn lemma_nlw_step(p: Program<u8>, w: Program<u8>, v: AttemptView<u8>, pos: int, k: int)
    requires
        w.bsr == p.bsr,
        p.utf,
        0 <= k < p.insts@.len(),
        k < w.insts@.len(),
        w.insts@[k] is NlWide,
        p.insts@[k] is AnyNewline,
    ensures
        super::spec::nlw_next(w, v, pos) == super::spec::nl_next(p, v, pos),
{
    super::spec::lemma_nlw_mode(w, p, v, pos);
    super::spec::lemma_nlw_utf(p, v, pos);
}

/// K-look: the item at `k` of `p` is a one-step lookahead's body
/// (`look1_at` at `k - 1`, ahead), a caseless pair, in a program that is
/// [`klook_plain`] (so that its run with verbs is its run,
/// `spec::lemma_run_cv_c`, which [`lemma_wcopy_run_cv`] takes there).
pub(crate) open spec fn klook_pre(p: Program<u8>, k: int) -> bool {
    &&& 1 <= k < p.insts@.len()
    &&& look1_at(p, k - 1)
    &&& p.insts@[k - 1] matches Inst::LookStart { look, .. } && look.kind is Ahead
    &&& p.insts@[k] is CharCaseless
    &&& klook_plain(p)
}

/// K-look: what a program with a K-look body is, so that
/// `spec::lemma_run_cv_c` takes it and its view:
/// [`super::spec_nl::plain_nl`], and no repeated `NlWide`
/// ([`super::nlrep::nlw_free`], which `lemma_run_cv_c` asks since
/// VS-nlw-rep, #2169).
pub(crate) open spec fn klook_plain(p: Program<u8>) -> bool {
    super::spec_nl::plain_nl(p) && super::nlrep::nlw_free(p)
}

/// A verified program has no repeated `NlWide`: `verify::inst_ok` refuses
/// every `NlWide` (the view's `\R`, which no VM program holds).
pub(crate) proof fn lemma_wf_nlw_free<U>(p: Program<U>)
    requires
        super::verify::wf_ranges(&p),
    ensures
        super::nlrep::nlw_free(p),
{
    assert forall|k: int| 0 < k < p.insts@.len() implies !(#[trigger] p.insts@[k] is NlWide && p.insts@[k - 1] is RepeatOne) by {
        assert(super::verify::inst_ok(&p, k));
    }
}

/// K-look: `w` holds at `k` the `LiteralAlt` over the encodings of the
/// members of `p`'s caseless pair there, the body of a one-step lookahead
/// of `p` ([`klook_pre`]). In `w` the lookahead is no one-step one (a
/// `LiteralAlt` is no local item) but a group (`spec::look_g_at`), whose
/// run takes three steps where `p`'s takes one ([`lemma_klook_unfold`]).
pub(crate) open spec fn klook_at(p: Program<u8>, w: Program<u8>, k: int) -> bool {
    &&& klook_pre(p, k)
    &&& w.insts@[k] matches Inst::LiteralAlt { first, count } && count as int == members(p, p.insts@[k]).len()
        && encodes(w.literals@, first as int, members(p, p.insts@[k]))
}

/// No lookahead of `w` holds a [`klook_at`] body: `w`'s run is `p`'s
/// step for step.
pub(crate) open spec fn klook_free(p: Program<u8>, w: Program<u8>) -> bool {
    forall|k: int| 0 <= k < p.insts@.len() ==> !#[trigger] klook_at(p, w, k)
}

/// No choice point of `stack` is a group's mark: what `p`'s run pushes
/// ([`no_group`]), so that `w`'s `LookEnd` outside a lookahead it is in
/// finds no mark either.
pub(crate) open spec fn no_marks(stack: Seq<ChoiceC>) -> bool {
    forall|j: int| 0 <= j < stack.len() ==> !(#[trigger] stack[j] is Mark)
}

/// Where the view's wide caseless backreference to group `g` moves the
/// position from `c` (BT-refu-wide), under the case options of the extra
/// option bits `extra` (the instruction's, BT-refc, #2201): as a caseless
/// backreference does in UTF mode under them
/// ([`super::spec::refu_end_c`], `spec_refc::refo_end_c`), whatever
/// `prog.utf` is, so that the view's program outside UTF mode (the native
/// code's, `btsim::nonutf`) steps it as `p` does in UTF mode.
pub(crate) open spec fn refw_end_c<U: super::exec::CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, g: int, extra: u32) -> Option<int> {
    match super::spec::ref_span_c(c.slots, g) {
        None => if prog.compile_options & crate::options::MATCH_UNSET_BACKREF != 0 {
            Some(c.pos)
        } else {
            None
        },
        Some((b, e)) => if 0 <= b <= e <= v.whole.len() {
            super::spec::refu_walk(true, v.whole, v.s, b, e, c.pos, super::unicode::CaseOpts::spec_from_extra(extra))
        } else {
            None
        },
    }
}

/// In UTF mode the wide caseless backreference steps as the caseless one,
/// under the program's case options (BT-refu-wide) or a
/// `BackrefCaseless`'s own (BT-refc).
pub(crate) proof fn lemma_refw_end<U: super::exec::CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, g: int, extra: u32)
    requires
        prog.utf,
    ensures
        refw_end_c(prog, v, c, g, prog.extra_options) == super::spec::refu_end_c(prog, v, c, g),
        refw_end_c(prog, v, c, g, extra) == super::spec_refc::refc_end_c(prog, v, c, g, extra),
{
    assert(!super::spec::ref_fold_ok(prog));
}

/// The wide caseless backreference does not move back, and stays in the
/// window when it starts there.
pub(crate) proof fn lemma_refw_ge<U: super::exec::CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, g: int, extra: u32)
    ensures
        refw_end_c(prog, v, c, g, extra) matches Some(e) ==> c.pos <= e && (0 <= c.pos <= v.s.len() ==> e <= v.s.len()),
{
    if let Some((b, e)) = super::spec::ref_span_c(c.slots, g) {
        super::spec::lemma_refu_walk(true, v.whole, v.s, b, e, c.pos, super::unicode::CaseOpts::spec_from_extra(extra));
    }
}

/// At [`refw_at`], `w`'s `BackrefWide` steps as `p`'s caseless `Backref`
/// or `BackrefCaseless` in UTF mode.
pub(crate) proof fn lemma_refw_step(p: Program<u8>, w: Program<u8>, v: AttemptView<u8>, c: Config, k: int)
    requires
        same_parts(p, w),
        p.utf,
        0 <= k < p.insts@.len(),
        k < w.insts@.len(),
        refw_at(p, w, k),
    ensures
        super::spec::ref_next_c(w, v, c, w.insts@[k]) == super::spec::ref_next_c(p, v, c, p.insts@[k]),
{
    let g = refw_group(p.insts@[k]) as int;
    lemma_refw_end(w, v, c, g, refw_extra(p, p.insts@[k]));
    lemma_refw_end(p, v, c, g, refw_extra(p, p.insts@[k]));
    assert(!super::spec::ref_fold_ok(p));
}

/// VS-wany (#1971): an `AnyWide { nl }` of `w` at `k` over `p`'s `.`
/// there (`Any`, with `nl` `AnyNotNewline`: [`super::spec::wany_of`])
/// steps as `p`'s `.` in UTF mode, whatever `w.utf` is, so in `w`
/// outside UTF mode too (`btsim::nonutf`). The step BT-wany's view takes
/// for a lone UTF `.`; the view does not hold it yet.
pub(crate) proof fn lemma_wany_step(p: Program<u8>, w: Program<u8>, s: Seq<u8>, pos: int, k: int)
    requires
        w.newline == p.newline,
        p.utf,
        0 <= k < p.insts@.len(),
        k < w.insts@.len(),
        w.insts@[k] matches Inst::AnyWide { nl } && p.insts@[k] == super::spec::wany_of(nl),
    ensures
        w.insts@[k] matches Inst::AnyWide { nl } && super::spec::wany_spec(w, s, pos, nl) == local_item_spec(
            p,
            s,
            pos,
            p.insts@[k],
        ),
{
    let nl = w.insts@[k]->AnyWide_nl;
    super::spec::lemma_wany_mode(w, p, s, pos, nl);
    super::spec::lemma_wany_utf(p, s, pos, nl);
}

/// `w` is the wide view of `p` ([`wide_at`] or `p`'s instruction at each
/// index), with `p`'s literals first; every literal `p` names is one.
pub(crate) open spec fn wview_of(p: Program<u8>, w: Program<u8>) -> bool {
    &&& w == (Program { insts: w.insts, literals: w.literals, ..p })
    &&& wview_rest(p, w)
}

/// What [`wview_of`] asks of `w`'s instructions and literals.
pub(crate) open spec fn wview_rest(p: Program<u8>, w: Program<u8>) -> bool {
    &&& w.insts@.len() == p.insts@.len()
    &&& p.literals@.len() <= w.literals@.len()
    &&& forall|i: int| 0 <= i < p.literals@.len() ==> (#[trigger] w.literals@[i])@ == p.literals@[i]@
    &&& forall|k: int| 0 <= k < p.insts@.len() ==> #[trigger] w.insts@[k] == p.insts@[k] || wide_at(p, w, k) || refw_at(p, w, k) || wanyv_at(p, w, k) || propw_at(p, w, k) || nlw_at(p, w, k) || klook_at(p, w, k)
    &&& forall|k: int|
        0 <= k < p.insts@.len() ==> (#[trigger] p.insts@[k] matches Inst::Literal(i) ==> (i as int) < p.literals@.len())
    &&& forall|k: int|
        0 <= k < p.insts@.len() ==> !(#[trigger] p.insts@[k] is LiteralAlt) && !(p.insts@[k] is BackrefWide)
}

// ---- Programs equal by views (option b) ----

/// An optional run of units, by its view.
pub(crate) open spec fn opt_units(o: Option<Vec<u8>>) -> Option<Seq<u8>> {
    match o {
        Some(x) => Some(x@),
        None => None,
    }
}

/// Two callout points hold the same: their numbers and offsets, and
/// their strings by their views.
pub(crate) open spec fn same_callout(a: CalloutPoint<u8>, b: CalloutPoint<u8>) -> bool {
    &&& a.number == b.number
    &&& opt_units(a.string) == opt_units(b.string)
    &&& a.string_offset == b.string_offset
    &&& a.pattern_position == b.pattern_position
    &&& a.next_item_length == b.next_item_length
}

/// `w` holds what `p` holds in every field but the instructions and the
/// literals, each field by its view: the scalars equal, the character
/// tables' bytes, and each class (`compile::subset::same_class`), set,
/// list, name, verb name and callout point equal by the views of its
/// parts. A copy built field by field holds this of its original where
/// `==` cannot be shown (vstd has no `Vec` extensionality).
pub(crate) open spec fn same_parts(p: Program<u8>, w: Program<u8>) -> bool {
    &&& w.captures == p.captures
    &&& w.regs == p.regs
    &&& w.utf == p.utf
    &&& w.ucp == p.ucp
    &&& w.newline == p.newline
    &&& w.bsr == p.bsr
    &&& w.compile_options == p.compile_options
    &&& w.extra_options == p.extra_options
    &&& w.tables@ == p.tables@
    &&& w.classes@.len() == p.classes@.len()
    &&& forall|i: int| 0 <= i < p.classes@.len() ==> same_class(#[trigger] w.classes@[i], p.classes@[i])
    &&& w.sets@.len() == p.sets@.len()
    &&& forall|i: int| 0 <= i < p.sets@.len() ==> (#[trigger] w.sets@[i])@ == p.sets@[i]@
    &&& w.lists@.len() == p.lists@.len()
    &&& forall|i: int| 0 <= i < p.lists@.len() ==> (#[trigger] w.lists@[i])@ == p.lists@[i]@
    &&& w.verb_names@.len() == p.verb_names@.len()
    &&& forall|i: int| 0 <= i < p.verb_names@.len() ==> (#[trigger] w.verb_names@[i])@ == p.verb_names@[i]@
    &&& w.names@.len() == p.names@.len()
    &&& forall|i: int|
        0 <= i < p.names@.len() ==> (#[trigger] w.names@[i]).name@ == p.names@[i].name@ && w.names@[i].group
            == p.names@[i].group
    &&& w.callouts@.len() == p.callouts@.len()
    &&& forall|i: int| 0 <= i < p.callouts@.len() ==> same_callout(#[trigger] w.callouts@[i], p.callouts@[i])
}
/// [`wview_of`] up to views (option b): `w`'s instructions and literals
/// are a wide view of `p`'s, and every other field of `w` holds `p`'s by
/// its views ([`same_parts`]), so that a fresh copy of the view, not `==`
/// to a struct update of `p`, is one. [`lemma_wview_run`] holds of it.
pub(crate) open spec fn wview_eqv(p: Program<u8>, w: Program<u8>) -> bool {
    &&& same_parts(p, w)
    &&& wview_rest(p, w)
}

/// A view ([`wview_of`]) is one up to views: it shares `p`'s other
/// fields.
pub(crate) proof fn lemma_wview_of_eqv(p: Program<u8>, w: Program<u8>)
    requires
        wview_of(p, w),
    ensures
        wview_eqv(p, w),
{
}

/// The character tables are read by their bytes: `\b` answers the same
/// over tables with the same view.
pub(crate) proof fn lemma_boundary_same(t: Tables, u: Tables, s: Seq<u8>, floor: int, utf: bool, pos: int, negated: bool)
    requires
        t@ == u@,
    ensures
        boundary_spec(t, s, floor, utf, pos, negated) == boundary_spec(u, s, floor, utf, pos, negated),
{
    assert forall|c: u32| word_spec(t, c) == word_spec(u, c) by {}
}

/// A backreference steps the same in `w` and `p` (BT-refu-wide): its
/// step (`spec::ref_next_c`) reads the mode, the options, the tables'
/// bytes and a list's groups, which they share by their views.
pub(crate) proof fn lemma_ref_same(p: Program<u8>, w: Program<u8>, v: AttemptView<u8>, c: Config, inst: Inst)
    requires
        same_parts(p, w),
    ensures
        super::spec::ref_next_c(w, v, c, inst) == super::spec::ref_next_c(p, v, c, inst),
{
    if let Inst::BackrefList { list, .. } = inst {
        if list < p.lists@.len() {
            assert(w.lists@[list as int]@ == p.lists@[list as int]@);
        }
    }
}

// ---- The steps that read the same ----

/// A local item steps the same in `w` and `p` but a literal `p` does not
/// have: they hold the same in every field but the instructions and the
/// literals' tail, a class or a set by its views.
pub(crate) proof fn lemma_item_same(p: Program<u8>, w: Program<u8>, s: Seq<u8>, pos: int, item: Inst)
    requires
        wview_eqv(p, w),
        item matches Inst::Literal(i) ==> (i as int) < p.literals@.len(),
    ensures
        local_item_spec(w, s, pos, item) == local_item_spec(p, s, pos, item),
        give_back_spec(w, s, item, pos, 0) == give_back_spec(p, s, item, pos, 0),
{
    lemma_char_ok_same(p, w, item);
}

/// A single-character item passes the same characters in `w` and `p`: a
/// class by its bitmap, ranges and properties, a set by its members.
pub(crate) proof fn lemma_char_ok_same(p: Program<u8>, w: Program<u8>, item: Inst)
    requires
        same_parts(p, w),
    ensures
        forall|x: u32| #[trigger] char_ok(w, item, x) == char_ok(p, item, x),
{
    assert forall|x: u32| #[trigger] char_ok(w, item, x) == char_ok(p, item, x) by {
        match item {
            Inst::Class(i) => if (i as int) < p.classes@.len() {
                assert(same_class(w.classes@[i as int], p.classes@[i as int]));
            },
            Inst::CaselessSet(i) => {
                reveal(cset_char);
                if (i as int) < p.sets@.len() {
                    assert(w.sets@[i as int]@ == p.sets@[i as int]@);
                }
            },
            _ => {},
        }
    }
}

/// [`lemma_item_same`] for the give-back from any floor.
pub(crate) proof fn lemma_give_back_same(p: Program<u8>, w: Program<u8>, s: Seq<u8>, item: Inst, pos: int, floor: int)
    requires
        wview_eqv(p, w),
        item matches Inst::Literal(i) ==> (i as int) < p.literals@.len(),
    ensures
        give_back_spec(w, s, item, pos, floor) == give_back_spec(p, s, item, pos, floor),
{
}

/// A run of a local item takes the same in `w` and `p`.
pub(crate) proof fn lemma_take_same(p: Program<u8>, w: Program<u8>, s: Seq<u8>, item: Inst, pos: int, want: nat)
    requires
        wview_eqv(p, w),
        item matches Inst::Literal(i) ==> (i as int) < p.literals@.len(),
    ensures
        take_run(w, s, item, pos, want) == take_run(p, s, item, pos, want),
    decreases want,
{
    reveal(take_run);
    lemma_item_same(p, w, s, pos, item);
    if want > 0 {
        if let Some(e) = local_item_spec(p, s, pos, item) {
            lemma_take_same(p, w, s, item, e, (want - 1) as nat);
        }
    }
}

/// The instruction at `k` is `p`'s in `w` where `k` is a repeat's item or
/// a lookaround's body, or no wide caseless item at all.
proof fn lemma_kept_at(p: Program<u8>, w: Program<u8>, k: int)
    requires
        wview_eqv(p, w),
        0 <= k < p.insts@.len(),
        !(p.insts@[k] is CharCaseless || p.insts@[k] is CaselessSet || p.insts@[k] is Backref || p.insts@[k] is BackrefCaseless
            || p.insts@[k] is Any || p.insts@[k] is AnyNotNewline) || (k > 0 && (p.insts@[k - 1] is RepeatOne
            || p.insts@[k - 1] is LookStart)),
        // VS-propw: a repeat's `\p` item is the view's too.
        !propw_at(p, w, k),
        // VS-nlw: nor a lone `\R` the view gives as `NlWide`.
        !nlw_at(p, w, k),
        // K-look: and a one-step lookahead's wide caseless pair.
        !klook_at(p, w, k),
    ensures
        w.insts@[k] == p.insts@[k],
{
    assert(w.insts@[k] == p.insts@[k] || wide_at(p, w, k) || refw_at(p, w, k) || wanyv_at(p, w, k) || propw_at(p, w, k) || nlw_at(p, w, k) || klook_at(p, w, k));
}

/// A repeat at `pc` starts and backtracks the same in `w` and `p`.
pub(crate) proof fn lemma_rep_same(p: Program<u8>, w: Program<u8>, s: Seq<u8>, pc: int, pos: int, aux: int, min: u32, max: u32, mode: super::prog::RepeatMode)
    requires
        wview_eqv(p, w),
        p.utf,
        0 <= pc < p.insts@.len(),
        p.insts@[pc] is RepeatOne,
    ensures
        rep_start(w, s, pc, pos, min, max, mode) == rep_start(p, s, pc, pos, min, max, mode),
        rep_back(w, s, pc, pos, aux) == rep_back(p, s, pc, pos, aux),
{
    reveal(rep_local);
    lemma_kept_at(p, w, pc);
    if pc + 1 < p.insts@.len() && propw_at(p, w, pc + 1) {
        // VS-propw: a repeat of the view's `\p` (`spec_propw`).
        super::spec_propw::lemma_rep_propw(p, w, s, pc, pos, aux, min, max, mode);
        return;
    }
    if pc + 1 < p.insts@.len() && nlw_at(p, w, pc + 1) {
        // BT-R-rep-utf: a repeat of the view's `NlWide` is no local item's
        // in either (`nlrep::nrep_start` steps both).
        assert(!rep_local(w, pc) && !rep_local(p, pc));
        return;
    }
    if pc + 1 < p.insts@.len() {
        lemma_kept_at(p, w, pc + 1);
        let item = p.insts@[pc + 1];
        assert(item matches Inst::Literal(i) ==> (i as int) < p.literals@.len());
        assert(rep_local(w, pc) == rep_local(p, pc));
        reveal(rep_quick_fail);
        reveal(super::spec::any_unit_spec);
        assert(rep_quick_fail(w, s, pos, min, item) == rep_quick_fail(p, s, pos, min, item));
        lemma_take_same(p, w, s, item, pos, super::spec::rep_want(min, max, mode));
        lemma_take_same(p, w, s, item, pos, min as nat);
        lemma_item_same(p, w, s, pos, item);
        lemma_give_back_same(p, w, s, item, pos, aux);
    } else {
        assert(!rep_local(w, pc) && !rep_local(p, pc));
    }
}

/// A one-step lookaround is one at `pc` in `w` exactly where in `p`: its
/// start and body are `p`'s, and a wide item is no `LookEnd`; but where
/// its body is a [`klook_at`] one, which is no local item in `w`.
pub(crate) proof fn lemma_look1_at_same(p: Program<u8>, w: Program<u8>, pc: int)
    requires
        wview_eqv(p, w),
        !klook_at(p, w, pc + 1),
    ensures
        look1_at(w, pc) == look1_at(p, pc),
{
    if 0 <= pc && pc + 2 < p.insts@.len() {
        if wide_at(p, w, pc) || refw_at(p, w, pc) || wanyv_at(p, w, pc) || propw_at(p, w, pc) || nlw_at(p, w, pc) || klook_at(p, w, pc) {
            assert(!look1_at(w, pc) && !look1_at(p, pc));
        } else {
            lemma_kept_at_any(p, w, pc);
            if p.insts@[pc] is LookStart {
                lemma_kept_at(p, w, pc + 1);
                if wide_at(p, w, pc + 2) || refw_at(p, w, pc + 2) || wanyv_at(p, w, pc + 2) || propw_at(p, w, pc + 2) || nlw_at(p, w, pc + 2) || klook_at(p, w, pc + 2) {
                    assert(!look1_at(w, pc) && !look1_at(p, pc));
                } else {
                    lemma_kept_at_any(p, w, pc + 2);
                }
            }
        }
    }
}

/// A one-step lookaround at `pc` holds the same in `w` and `p`.
pub(crate) proof fn lemma_look1_same(p: Program<u8>, w: Program<u8>, v: AttemptView<u8>, pc: int, pos: int)
    requires
        wview_eqv(p, w),
        look1_at(p, pc),
        !klook_at(p, w, pc + 1),
    ensures
        look1_at(w, pc),
        look1_holds(w, v, pc, pos) == look1_holds(p, v, pc, pos),
{
    lemma_look1_at_same(p, w, pc);
    lemma_kept_at(p, w, pc);
    lemma_kept_at(p, w, pc + 1);
    let body = p.insts@[pc + 1];
    assert(body matches Inst::Literal(i) ==> (i as int) < p.literals@.len());
    assert forall|x: int| #![auto] local_item_spec(w, v.s, x, body) == local_item_spec(p, v.s, x, body) by {
        lemma_item_same(p, w, v.s, x, body);
    }
}

/// `w`'s instruction at `k` is `p`'s, or a wide item's view.
proof fn lemma_kept_at_any(p: Program<u8>, w: Program<u8>, k: int)
    requires
        wview_eqv(p, w),
        0 <= k < p.insts@.len(),
        !wide_at(p, w, k),
        !refw_at(p, w, k),
        !wanyv_at(p, w, k),
        !propw_at(p, w, k),
        // VS-nlw: nor a lone `\R` the view gives as `NlWide`.
        !nlw_at(p, w, k),
        !klook_at(p, w, k),
    ensures
        w.insts@[k] == p.insts@[k],
{
    assert(w.insts@[k] == p.insts@[k] || wide_at(p, w, k) || refw_at(p, w, k) || wanyv_at(p, w, k) || propw_at(p, w, k) || nlw_at(p, w, k) || klook_at(p, w, k));
}

/// At a wide item, `w`'s `LiteralAlt` steps as `p`'s item in UTF mode
/// (`spec_lalt::lemma_wide_item`); so too at a one-step lookahead's
/// wide caseless pair (K-look, [`klook_at`]).
pub(crate) proof fn lemma_wide_step(p: Program<u8>, w: Program<u8>, s: Seq<u8>, pos: int, k: int)
    requires
        wview_eqv(p, w),
        p.utf,
        0 <= k < p.insts@.len(),
        wide_at(p, w, k) || klook_at(p, w, k),
    ensures
        local_item(p.insts@[k]),
        w.insts@[k] matches Inst::LiteralAlt { first, count } && lalt_spec(w.literals@, s, pos, first, count)
            == local_item_spec(p, s, pos, p.insts@[k]),
{
    let inst = p.insts@[k];
    let ms = members(p, inst);
    let first = w.insts@[k]->LiteralAlt_first;
    assert forall|x: u32| super::spec::char_ok(p, inst, x) <==> #[trigger] ms.contains(x) by {
        reveal(super::spec_cset::cset_char);
        if let Inst::CharCaseless(a, b) = inst {
            assert(ms[0] == a && ms[1] == b);
            if x == a {
                assert(ms.contains(x));
            }
            if x == b {
                assert(ms[1] == x);
                assert(ms.contains(x));
            }
        }
    }
    assert(ms.len() <= u32::MAX);
    super::spec_lalt::lemma_wide_item(p, s, pos, inst, w.literals@, first, ms);
}

// ---- The run ----

/// The wide view's run is the program's (W-a): in UTF mode, from any
/// configuration and stack with no group's mark ([`no_marks`]), on any
/// subject, where the state model's run of `w` answers within `fuel`
/// steps, the run of `p` answers the same within as many. (Step for step
/// but at a one-step lookahead's wide caseless body, K-look, where `w`
/// runs a lookahead group in three steps and `p` one, so that `p` answers
/// within fewer, `spec::lemma_run_c_fuel`.)
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_wview_run(p: Program<u8>, w: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        wview_eqv(p, w),
        p.utf,
        no_group(p),
        // VS-nlw: `vm_run_c` steps a view's `NlWide` and not `p`'s `\R`.
        super::spec_nl::nl_free(p),
        no_marks(stack),
    ensures
        vm_run_c(w, v, c, stack, fuel) is Some ==> vm_run_c(w, v, c, stack, fuel) == vm_run_c(p, v, c, stack, fuel),
    decreases fuel, 0nat,
{
    reveal_with_fuel(vm_run_c, 2);
    if fuel == 0 || !(0 <= c.pc < p.insts@.len()) {
        return;
    }
    let f = (fuel - 1) as nat;
    let k = c.pc;
    let pos = c.pos;
    let inst = p.insts@[k];
    if klook_at(p, w, k + 1) {
        // K-look: `w`'s lookahead group over the `LiteralAlt` answers as
        // `p`'s one-step lookahead, two or three steps later.
        lemma_klook_unfold(p, w, v, c, stack, fuel);
        let x = moved(c, k + 3, pos);
        if fuel >= 3 {
            let f1 = (fuel - 1) as nat;
            let f2 = (fuel - 2) as nat;
            let f3 = (fuel - 3) as nat;
            lemma_wview_run(p, w, v, x, stack, f3);
            lemma_wview_back(p, w, v, stack, f3);
            lemma_wview_run(p, w, v, x, stack, f2);
            if vm_run_c(p, v, x, stack, f3) is Some {
                super::spec::lemma_run_c_fuel(p, v, x, stack, f3, f1);
            }
            if vm_back_c(p, v, stack, f3) is Some {
                super::spec::lemma_back_c_fuel(p, v, stack, f3, f1);
            }
            if vm_run_c(p, v, x, stack, f2) is Some {
                super::spec::lemma_run_c_fuel(p, v, x, stack, f2, f1);
            }
        }
        return;
    }
    if wide_at(p, w, k) || klook_at(p, w, k) {
        lemma_wide_step(p, w, v.s, pos, k);
        assert(w.insts@[k] is LiteralAlt);
        match local_item_spec(p, v.s, pos, inst) {
            Some(e) => lemma_wview_run(p, w, v, moved(c, k + 1, e), stack, f),
            None => lemma_wview_back(p, w, v, stack, f),
        }
        return;
    }
    if refw_at(p, w, k) {
        // BT-refu-wide: `w`'s `BackrefWide` steps as `p`'s caseless
        // `Backref` in UTF mode.
        lemma_refw_step(p, w, v, c, k);
        assert(w.insts@[k] is BackrefWide);
        match super::spec::ref_next_c(p, v, c, inst) {
            Some(Some(e)) => lemma_wview_run(p, w, v, moved(c, k + 1, e), stack, f),
            Some(None) => lemma_wview_back(p, w, v, stack, f),
            None => {},
        }
        return;
    }
    if wanyv_at(p, w, k) {
        // BT-wany: `w`'s `AnyWide` steps as `p`'s `.` in UTF mode.
        lemma_wany_step(p, w, v.s, pos, k);
        assert(w.insts@[k] is AnyWide);
        match local_item_spec(p, v.s, pos, inst) {
            Some(e) => lemma_wview_run(p, w, v, moved(c, k + 1, e), stack, f),
            None => lemma_wview_back(p, w, v, stack, f),
        }
        return;
    }
    if propw_at(p, w, k) {
        // VS-propw: `w`'s `PropWide` steps as `p`'s `Prop` in UTF mode.
        super::spec_propw::lemma_propw_step(p, w, v.s, pos, k);
        super::spec::lemma_no_group_stuck(p, v, c, stack);
        lemma_view_stuck(p, w, v, c, stack);
        if local_item(inst) {
            match local_item_spec(p, v.s, pos, inst) {
                Some(e) => lemma_wview_run(p, w, v, moved(c, k + 1, e), stack, f),
                None => lemma_wview_back(p, w, v, stack, f),
            }
        } else {
            assert(!look1_at(p, k) && !look1_at(w, k));
        }
        return;
    }
    if nlw_at(p, w, k) {
        // VS-nlw: none in `p` (`nl_free`).
        assert(p.insts@[k] is AnyNewline);
        return;
    }
    lemma_kept_at_any(p, w, k);
    assert(w.insts@[k] == inst);
    super::spec::lemma_no_group_stuck(p, v, c, stack);
    lemma_view_stuck(p, w, v, c, stack);
    match inst {
        Inst::Jump(t) => lemma_wview_run(p, w, v, moved(c, t as int, pos), stack, f),
        Inst::Split { first, second } => {
            lemma_no_marks_push(stack, ChoiceC::At(moved(c, second as int, pos)));
            lemma_wview_run(
                p,
                w,
                v,
                moved(c, first as int, pos),
                stack.push(ChoiceC::At(moved(c, second as int, pos))),
                f,
            );
        },
        Inst::Fail | Inst::Match => lemma_wview_back(p, w, v, stack, f),
        Inst::Assert(_) | Inst::WordBoundary { .. } | Inst::UcpWordBoundary { .. } => {
            if let Inst::WordBoundary { negated } = inst {
                lemma_boundary_same(w.tables, p.tables, v.s, v.floor, p.utf, pos, negated);
            }
            lemma_wview_run(p, w, v, moved(c, k + 1, pos), stack, f);
            lemma_wview_back(p, w, v, stack, f);
        },
        Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefCaseless { .. } => {
            lemma_ref_same(p, w, v, c, inst);
            match super::spec::ref_next_c(p, v, c, inst) {
                Some(Some(e)) => lemma_wview_run(p, w, v, moved(c, k + 1, e), stack, f),
                Some(None) => lemma_wview_back(p, w, v, stack, f),
                None => {},
            }
        },
        Inst::RepeatOne { min, max, mode } => {
            lemma_rep_same(p, w, v.s, k, pos, 0, min, max, mode);
            lemma_wview_rep(p, w, v, c, rep_start(p, v.s, k, pos, min, max, mode), stack, f);
        },
        // `p` holds none ([`wview_of`]).
        Inst::LiteralAlt { .. } | Inst::BackrefWide { .. } => {},
        // VS-wany: kept, its step reads the newline convention alone.
        Inst::AnyWide { nl } => {
            super::spec::lemma_wany_mode(p, w, v.s, pos, nl);
            match super::spec::wany_spec(p, v.s, pos, nl) {
                Some(e) => lemma_wview_run(p, w, v, moved(c, k + 1, e), stack, f),
                None => lemma_wview_back(p, w, v, stack, f),
            }
        },
        // VS-nlw: kept, its step reads the `\R` convention alone.
        Inst::NlWide => {
            super::spec::lemma_nlw_mode(p, w, v, pos);
            match super::spec::nlw_next(p, v, pos) {
                Some(e) => lemma_wview_run(p, w, v, moved(c, k + 1, e), stack, f),
                None => lemma_wview_back(p, w, v, stack, f),
            }
        },
        _ => {
            if local_item(inst) {
                lemma_item_same(p, w, v.s, pos, inst);
                match local_item_spec(p, v.s, pos, inst) {
                    Some(e) => lemma_wview_run(p, w, v, moved(c, k + 1, e), stack, f),
                    None => lemma_wview_back(p, w, v, stack, f),
                }
            } else if super::spec::state_inst(inst) {
                if let Some(n) = super::spec::state_step(inst, c) {
                    lemma_wview_run(p, w, v, n, stack, f);
                }
            } else if look1_at(p, k) {
                lemma_look1_same(p, w, v, k, pos);
                lemma_wview_run(p, w, v, moved(c, k + 3, pos), stack, f);
                lemma_wview_back(p, w, v, stack, f);
            } else {
                lemma_look1_at_same(p, w, k);
            }
        },
    }
}

/// `w` has no group step where `p` has none.
proof fn lemma_no_group_view(p: Program<u8>, w: Program<u8>)
    requires
        wview_eqv(p, w),
        no_group(p),
        klook_free(p, w),
    ensures
        no_group(w),
{
    lemma_view_groups(p, w);
    assert forall|k: int| 0 <= k < w.insts@.len() implies !(#[trigger] w.insts@[k] is AtomicStart) && !(
    w.insts@[k] is AtomicEnd) && !super::spec::look_g_at(w, k) && !super::spec_napl::look_n_at(w, k)
        && !super::spec_vlb::look_v_at(w, k) && !super::spec_scs::scs_at(w, k) by {
        if super::spec::look_g_at(w, k) {
            assert(klook_at(p, w, k + 1));
        }
    }
}

/// `w`'s group steps are `p`'s (none, [`no_group`]) but the lookahead
/// groups over K-look's bodies ([`klook_at`]): no atomic group, no
/// lookaround of `spec_napl`, `spec_vlb` or `spec_scs`, and a group
/// lookaround only where the body after it is a [`klook_at`] one.
proof fn lemma_view_groups(p: Program<u8>, w: Program<u8>)
    requires
        wview_eqv(p, w),
        no_group(p),
    ensures
        forall|k: int|
            0 <= k < w.insts@.len() ==> !(#[trigger] w.insts@[k] is AtomicStart) && !(w.insts@[k] is AtomicEnd)
                && !super::spec_napl::look_n_at(w, k) && !super::spec_vlb::look_v_at(w, k) && !super::spec_scs::scs_at(w, k)
                && (super::spec::look_g_at(w, k) ==> klook_at(p, w, k + 1)),
{
    assert forall|k: int| 0 <= k < w.insts@.len() implies !(#[trigger] w.insts@[k] is AtomicStart) && !(
    w.insts@[k] is AtomicEnd) && !super::spec_napl::look_n_at(w, k) && !super::spec_vlb::look_v_at(w, k)
        && !super::spec_scs::scs_at(w, k) && (super::spec::look_g_at(w, k) ==> klook_at(p, w, k + 1)) by {
        assert(!(p.insts@[k] is AtomicStart) && !(p.insts@[k] is AtomicEnd) && !super::spec::look_g_at(p, k)
            && !super::spec_napl::look_n_at(p, k) && !super::spec_vlb::look_v_at(p, k) && !super::spec_scs::scs_at(p, k));
        if klook_at(p, w, k + 1) {
            // K-look: the lookahead is `p`'s, atomic or negative and ahead.
            lemma_kept_at_any(p, w, k);
            assert(p.insts@[k] is LookStart);
        } else if !wide_at(p, w, k) && !refw_at(p, w, k) && !wanyv_at(p, w, k) && !propw_at(p, w, k) && !nlw_at(p, w, k) && !klook_at(p, w, k) {
            lemma_kept_at_any(p, w, k);
            lemma_look1_at_same(p, w, k);
            if let Inst::LookStart { look, end, .. } = p.insts@[k] {
                // A UTF lookbehind's admission reads the mode (BT-lbu-a),
                // which `w` shares.
                if let super::prog::LookKind::Behind { max, .. } = look.kind {
                    super::spec_lbu::lemma_behind_ok(p, max);
                    super::spec_lbu::lemma_behind_ok(w, max);
                }
                if k < end < p.insts@.len() {
                    if wide_at(p, w, end as int) || refw_at(p, w, end as int) || wanyv_at(p, w, end as int) || propw_at(p, w, end as int) || nlw_at(p, w, end as int) || klook_at(p, w, end as int) {
                        assert(!super::spec::look_g_at(w, k) && !super::spec_napl::look_n_at(w, k));
                    } else {
                        lemma_kept_at_any(p, w, end as int);
                    }
                }
                if k + 1 < p.insts@.len() {
                    lemma_kept_at(p, w, k + 1);
                }
            }
        }
    }
}

/// A group step of `w` at a kept place, but at a K-look lookahead, from a
/// stack with no mark: none (`spec::group_step` is `Stuck`). A `LookEnd`
/// finds no mark to close.
proof fn lemma_view_stuck(p: Program<u8>, w: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>)
    requires
        wview_eqv(p, w),
        no_group(p),
        no_marks(stack),
        0 <= c.pc < p.insts@.len(),
        !klook_at(p, w, c.pc + 1),
    ensures
        super::spec::group_step(w, v, c, stack) is Stuck,
{
    lemma_view_groups(p, w);
    super::spec::lemma_top_mark(stack, true);
    super::spec::lemma_top_mark(stack, false);
    let t = super::spec::top_mark(stack, true);
    let u = super::spec::top_mark(stack, false);
    assert(t < 0) by {
        if t >= 0 {
            assert(stack[t] is Mark);
        }
    }
    assert(u < 0) by {
        if u >= 0 {
            assert(stack[u] is Mark);
        }
    }
}

/// [`no_marks`] holds of a push of a choice point that is no mark.
proof fn lemma_no_marks_push(stack: Seq<ChoiceC>, ch: ChoiceC)
    requires
        no_marks(stack),
        !(ch is Mark),
    ensures
        no_marks(stack.push(ch)),
{
    assert forall|j: int| 0 <= j < stack.push(ch).len() implies !(#[trigger] stack.push(ch)[j] is Mark) by {
        if j < stack.len() {
            assert(stack.push(ch)[j] == stack[j]);
        }
    }
}

/// [`no_marks`] of a stack's rest, whose last is no mark either.
proof fn lemma_no_marks_drop(stack: Seq<ChoiceC>)
    requires
        no_marks(stack),
        stack.len() > 0,
    ensures
        no_marks(stack.drop_last()),
        !(stack.last() is Mark),
{
    assert(stack.last() == stack[stack.len() - 1]);
    assert forall|j: int| 0 <= j < stack.drop_last().len() implies !(#[trigger] stack.drop_last()[j] is Mark) by {
        assert(stack.drop_last()[j] == stack[j]);
    }
}

/// [`no_marks`] of a repeat's push ([`push_lift`]: a resume or a repeat's
/// choice point).
proof fn lemma_no_marks_lift(stack: Seq<ChoiceC>, ch: Option<super::spec::Choice>, c: Config)
    requires
        no_marks(stack),
    ensures
        no_marks(push_lift(stack, ch, c)),
{
    if let Some(x) = ch {
        lemma_no_marks_push(stack, super::spec::lift(x, c));
    }
}

/// K-look's steps: at a one-step lookahead `c.pc` of `p` whose body is a
/// [`klook_at`] one, `p` steps once (`spec::look1_holds`: its pair there
/// or not, against its sign) and `w` runs the lookahead as a group: its
/// mark pushed, the `LiteralAlt` (the pair, `lemma_wide_step`), then the
/// `LookEnd` cutting back to below the mark (a match), or backtracking
/// onto the mark (none): three steps, or two where a negative one's body
/// fails. With fewer, `w` answers nothing.
proof fn lemma_klook_unfold(p: Program<u8>, w: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        wview_eqv(p, w),
        p.utf,
        0 <= c.pc,
        klook_at(p, w, c.pc + 1),
    ensures
        ({
            let k = c.pc;
            let neg = p.insts@[k]->LookStart_look.negated;
            let m = local_item_spec(p, v.s, c.pos, p.insts@[k + 1]) is Some;
            let x = moved(c, k + 3, c.pos);
            &&& fuel >= 1 ==> vm_run_c(p, v, c, stack, fuel) == if m != neg {
                vm_run_c(p, v, x, stack, (fuel - 1) as nat)
            } else {
                vm_back_c(p, v, stack, (fuel - 1) as nat)
            }
            &&& fuel < 3 ==> vm_run_c(w, v, c, stack, fuel) is None
            &&& fuel >= 3 ==> vm_run_c(w, v, c, stack, fuel) == if m {
                if neg {
                    vm_back_c(w, v, stack, (fuel - 3) as nat)
                } else {
                    vm_run_c(w, v, x, stack, (fuel - 3) as nat)
                }
            } else {
                if neg {
                    vm_run_c(w, v, x, stack, (fuel - 2) as nat)
                } else {
                    vm_back_c(w, v, stack, (fuel - 3) as nat)
                }
            }
        }),
{
    let k = c.pc;
    let pos = c.pos;
    let neg = p.insts@[k]->LookStart_look.negated;
    let body = p.insts@[k + 1];
    let x = moved(c, k + 3, pos);
    lemma_wide_step(p, w, v.s, pos, k + 1);
    lemma_kept_at_any(p, w, k);
    lemma_kept_at_any(p, w, k + 2);
    assert(look1_at(p, k));
    assert(w.insts@[k] == p.insts@[k]);
    assert(w.insts@[k + 2] is LookEnd);
    assert(!look1_at(w, k));
    assert(super::spec::look_g_at(w, k));
    let first = w.insts@[k + 1]->LiteralAlt_first;
    let count = w.insts@[k + 1]->LiteralAlt_count;
    let lit = super::spec_lalt::lalt_spec(w.literals@, v.s, pos, first, count);
    assert(lit == local_item_spec(p, v.s, pos, body));
    let mk = ChoiceC::Mark(c, super::spec::MarkKind::Look);
    let st1 = stack.push(mk);
    let c1 = moved(c, k + 1, pos);
    assert(st1.drop_last() =~= stack);
    assert(st1.subrange(0, stack.len() as int) =~= stack);
    assert(st1.last() == mk);
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    let m = local_item_spec(p, v.s, pos, body) is Some;
    // `p`: one step.
    if fuel >= 1 {
        assert(!local_item(p.insts@[k]) && !super::spec::state_inst(p.insts@[k]));
        assert(super::spec::look1_holds(p, v, k, pos) == (m != neg));
        if m != neg {
            assert(vm_run_c(p, v, c, stack, fuel) == vm_run_c(p, v, x, stack, (fuel - 1) as nat));
        } else {
            assert(vm_run_c(p, v, c, stack, fuel) == vm_back_c(p, v, stack, (fuel - 1) as nat));
        }
    }
    // `w`: the mark pushed.
    assert(super::spec::group_step(w, v, c, stack) == super::spec::GroupNext::Go(c1, st1));
    if fuel == 0 {
        return;
    }
    let f1 = (fuel - 1) as nat;
    assert(!local_item(w.insts@[k]) && !super::spec::state_inst(w.insts@[k]));
    assert(vm_run_c(w, v, c, stack, fuel) == vm_run_c(w, v, c1, st1, f1));
    if fuel == 1 {
        assert(vm_run_c(w, v, c1, st1, 0) is None);
        return;
    }
    let f2 = (fuel - 2) as nat;
    match lit {
        Some(e) => {
            let c2 = moved(c1, k + 2, e);
            assert(vm_run_c(w, v, c1, st1, f1) == vm_run_c(w, v, c2, st1, f2));
            if fuel == 2 {
                assert(vm_run_c(w, v, c2, st1, 0) is None);
                return;
            }
            let f3 = (fuel - 3) as nat;
            // The `LookEnd` finds the mark, the topmost.
            super::spec::lemma_top_mark_is(st1, true, stack.len() as int);
            assert(super::spec::top_mark(st1, true) == stack.len());
            assert(st1[stack.len() as int] == mk);
            assert(!local_item(w.insts@[k + 2]) && !super::spec::state_inst(w.insts@[k + 2]) && !look1_at(w, k + 2));
            assert(moved(c2, k + 3, pos) == x);
            assert(super::spec::mark_neg(w, c, super::spec::MarkKind::Look) == neg);
            if neg {
                assert(super::spec::group_step(w, v, c2, st1) == super::spec::GroupNext::Back(stack));
                assert(vm_run_c(w, v, c2, st1, f2) == vm_back_c(w, v, stack, f3));
            } else {
                assert(super::spec::group_step(w, v, c2, st1) == super::spec::GroupNext::Go(x, stack));
                assert(vm_run_c(w, v, c2, st1, f2) == vm_run_c(w, v, x, stack, f3));
            }
        },
        None => {
            assert(vm_run_c(w, v, c1, st1, f1) == vm_back_c(w, v, st1, f2));
            assert(super::spec::mark_neg(w, c, super::spec::MarkKind::Look) == neg);
            assert(w.insts@[c.pc]->end as int + 1 == k + 3);
            if neg {
                assert(vm_back_c(w, v, st1, f2) == vm_run_c(w, v, x, stack, f2));
                if fuel == 2 {
                    assert(vm_run_c(w, v, x, stack, 0) is None);
                }
            } else if fuel == 2 {
                assert(vm_back_c(w, v, st1, 0) is None);
            } else {
                assert(vm_back_c(w, v, st1, f2) == vm_back_c(w, v, stack, (fuel - 3) as nat));
            }
        },
    }
}

/// [`lemma_wview_run`] for backtracking.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_wview_back(p: Program<u8>, w: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, fuel: nat)
    requires
        wview_eqv(p, w),
        p.utf,
        no_group(p),
        super::spec_nl::nl_free(p),
        no_marks(stack),
    ensures
        vm_back_c(w, v, stack, fuel) is Some ==> vm_back_c(w, v, stack, fuel) == vm_back_c(p, v, stack, fuel),
    decreases fuel, 1nat,
{
    reveal_with_fuel(vm_back_c, 2);
    if stack.len() == 0 {
        return;
    }
    lemma_no_marks_drop(stack);
    let rest = stack.drop_last();
    match stack.last() {
        ChoiceC::At(x) => {
            lemma_wview_run(p, w, v, x, rest, fuel);
            assert(vm_back_c(w, v, stack, fuel) == vm_run_c(w, v, x, rest, fuel));
        },
        ChoiceC::Rep(x, aux) => if fuel > 0 {
            reveal(rep_local);
            if 0 <= x.pc < p.insts@.len() && p.insts@[x.pc] is RepeatOne {
                lemma_rep_same(p, w, v.s, x.pc, x.pos, aux, 0, 0, super::prog::RepeatMode::Greedy);
            } else {
                assert(!rep_local(w, x.pc) && !rep_local(p, x.pc)) by {
                    if 0 <= x.pc < p.insts@.len() {
                        assert(w.insts@[x.pc] == p.insts@[x.pc] || wide_at(p, w, x.pc) || refw_at(p, w, x.pc) || wanyv_at(p, w, x.pc) || propw_at(p, w, x.pc) || nlw_at(p, w, x.pc) || klook_at(p, w, x.pc));
                    }
                }
            }
            lemma_wview_rep(p, w, v, x, rep_back(p, v.s, x.pc, x.pos, aux), rest, (fuel - 1) as nat);
        },
        // No mark ([`no_marks`]).
        ChoiceC::Mark(..) => {},
        _ => {},
    }
}

/// [`lemma_wview_run`] after a repeat answered `r`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_wview_rep(p: Program<u8>, w: Program<u8>, v: AttemptView<u8>, c: Config, r: RepNext, stack: Seq<ChoiceC>, fuel: nat)
    requires
        wview_eqv(p, w),
        p.utf,
        no_group(p),
        super::spec_nl::nl_free(p),
        no_marks(stack),
    ensures
        vm_rep_c(w, v, c, r, stack, fuel) is Some ==> vm_rep_c(w, v, c, r, stack, fuel) == vm_rep_c(p, v, c, r, stack, fuel),
    decreases fuel, 2nat,
{
    reveal_with_fuel(vm_rep_c, 2);
    match r {
        RepNext::Go(e, ch) => {
            lemma_no_marks_lift(stack, ch, c);
            lemma_wview_run(p, w, v, moved(c, c.pc + 2, e), push_lift(stack, ch, c), fuel);
            assert(vm_rep_c(w, v, c, r, stack, fuel) == vm_run_c(w, v, moved(c, c.pc + 2, e), push_lift(stack, ch, c), fuel));
            assert(vm_rep_c(p, v, c, r, stack, fuel) == vm_run_c(p, v, moved(c, c.pc + 2, e), push_lift(stack, ch, c), fuel));
        },
        RepNext::Fail => lemma_wview_back(p, w, v, stack, fuel),
        RepNext::Stuck => {},
    }
}



// ---- The canonical view ----

/// The members a view's `LiteralAlt` takes: one to four scalars, each at
/// or above U+0080 (so that each encoding's units are, the template's
/// `btwide::lalt_units_ok`).
pub(crate) open spec fn wide_members(ms: Seq<u32>) -> bool {
    &&& 1 <= ms.len() <= 4
    &&& forall|j: int| 0 <= j < ms.len() ==> is_scalar(#[trigger] ms[j]) && 0x80 <= ms[j]
}

/// The item at `k` of `p` is one the canonical view takes: a
/// `CharCaseless` or an existing `CaselessSet`, no repeat's item and no
/// one-step lookaround's body, whose members are [`wide_members`]; or
/// (K-look) a one-step lookahead's caseless pair of [`klook_pre`], whose
/// members are.
pub(crate) open spec fn wide_item(p: Program<u8>, k: int) -> bool {
    ||| {
        &&& 0 <= k < p.insts@.len()
        &&& p.insts@[k] is CharCaseless || (p.insts@[k] matches Inst::CaselessSet(i) && (i as int) < p.sets@.len())
        &&& k == 0 || !(p.insts@[k - 1] is RepeatOne || p.insts@[k - 1] is LookStart)
        &&& wide_members(members(p, p.insts@[k]))
    }
    ||| klook_pre(p, k) && wide_members(members(p, p.insts@[k]))
}

/// The literals the view appends for the item at `k`: its members', or
/// none.
pub(crate) open spec fn wcount(p: Program<u8>, k: int) -> int {
    if wide_item(p, k) {
        members(p, p.insts@[k]).len() as int
    } else {
        0
    }
}

/// The view's first literal for the item at `k`: past `p`'s literals and
/// those the view appends for the items before `k`, in order.
pub(crate) open spec fn wfirst(p: Program<u8>, k: int) -> int
    decreases k,
{
    if k <= 0 {
        p.literals@.len() as int
    } else {
        wfirst(p, k - 1) + wcount(p, k - 1)
    }
}

/// Where the view's compare table starts: past `p`'s literals and every
/// wide item's (BT-refu-wide).
pub(crate) open spec fn wtab(p: Program<u8>) -> int {
    wfirst(p, p.insts@.len() as int)
}

/// The view's instruction at `k`, its compare table `tc` literals from
/// [`wtab`].
pub(crate) open spec fn wview_inst(p: Program<u8>, k: int, tc: int) -> Inst {
    if wide_item(p, k) {
        Inst::LiteralAlt { first: wfirst(p, k) as u32, count: wcount(p, k) as u32 }
    } else if refw_item(p, k) {
        Inst::BackrefWide {
            group: refw_group(p.insts@[k]),
            first: wtab(p) as u32,
            count: tc as u32,
            extra: refw_extra(p, p.insts@[k]),
        }
    } else if wany_item(p, k) {
        Inst::AnyWide { nl: p.insts@[k] is AnyNotNewline }
    } else if nlw_item(p, k) {
        Inst::NlWide
    } else if propw_item(p, k) {
        Inst::PropWide { prop: p.insts@[k]->Prop_prop, negated: p.insts@[k]->Prop_negated }
    } else if propc_item(p, k) {
        super::spec_propw::propc_of(p, p.insts@[k]->Class_0 as int)
    } else {
        p.insts@[k]
    }
}

/// The `\p` at `k` of `p` is one the canonical view takes (BT-propw): a
/// `Prop`, no greedy or lazy repeat's item (a possessive one's is, BT-propw
/// S2b, #2094) and no one-step lookaround's body.
pub(crate) open spec fn propw_item(p: Program<u8>, k: int) -> bool {
    &&& 0 <= k < p.insts@.len()
    &&& p.insts@[k] is Prop
    &&& k == 0 || !((p.insts@[k - 1] is RepeatOne && p.insts@[k - 1]->RepeatOne_mode
        != super::prog::RepeatMode::Possessive) || p.insts@[k - 1] is LookStart)
}

/// The class at `k` of `p` is one the canonical view takes as a
/// `PropWide` (BT-propc, #2263): a one-property class
/// (`spec_propw::propc_ok`) where [`propw_item`] would take a `Prop`, no
/// greedy or lazy repeat's item and no one-step lookaround's body.
pub(crate) open spec fn propc_item(p: Program<u8>, k: int) -> bool {
    &&& 0 <= k < p.insts@.len()
    &&& p.insts@[k] matches Inst::Class(i) && super::spec_propw::propc_ok(p, i as int)
    &&& k == 0 || !((p.insts@[k - 1] is RepeatOne && p.insts@[k - 1]->RepeatOne_mode
        != super::prog::RepeatMode::Possessive) || p.insts@[k - 1] is LookStart)
}

/// The backreference at `k` of `p` is one the canonical view takes
/// (BT-refu-wide): a caseless `Backref` or a `BackrefCaseless` (BT-refc,
/// #2201; [`refw_src`]), no repeat's item and no one-step lookaround's
/// body.
pub(crate) open spec fn refw_item(p: Program<u8>, k: int) -> bool {
    &&& 0 <= k < p.insts@.len()
    &&& refw_src(p.insts@[k])
    &&& k == 0 || !(p.insts@[k - 1] is RepeatOne || p.insts@[k - 1] is LookStart)
}

/// The `.` at `k` of `p` is one the canonical view takes (BT-wany): an
/// `Any`, or an `AnyNotNewline` under a one-unit newline convention the
/// native template compares with (LF or CR), no repeat's item and no
/// one-step lookaround's body.
pub(crate) open spec fn wany_item(p: Program<u8>, k: int) -> bool {
    &&& 0 <= k < p.insts@.len()
    &&& p.insts@[k] is Any || (p.insts@[k] is AnyNotNewline && (p.newline == super::prog::Newline::Lf || p.newline
        == super::prog::Newline::Cr))
    &&& k == 0 || !(p.insts@[k - 1] is RepeatOne || p.insts@[k - 1] is LookStart)
}

/// The `\R` at `k` of `p` is one the canonical view takes as `NlWide`
/// (BT-R-utf, #1784; [`nlw_at`]): an `AnyNewline` of a UTF program, lone
/// or a repeat's item (BT-R-rep-utf), and no one-step lookaround's body.
pub(crate) open spec fn nlw_item(p: Program<u8>, k: int) -> bool {
    &&& 0 <= k < p.insts@.len()
    &&& p.utf
    &&& p.insts@[k] is AnyNewline
    &&& k == 0 || !(p.insts@[k - 1] is LookStart)
}

/// `w` is the canonical wide view of `p`: `p` but at each [`wide_item`],
/// a `LiteralAlt` over its members' encodings, appended to `p`'s
/// literals in the items' order ([`wfirst`]); `p`'s own literals keep
/// their units. `btwide::wview_parts` builds its instructions and
/// literals ([`wview_core`]), reading the members from `p`
/// (`btwide::wide_members_x`), and `btwide::wview_copy` the whole view as
/// a copy ([`wcopy`]).
pub(crate) open spec fn wview(p: Program<u8>, w: Program<u8>) -> bool {
    &&& w == (Program { insts: w.insts, literals: w.literals, ..p })
    &&& wview_core(p, w)
}

/// What [`wview`] asks of `w`'s instructions and literals.
pub(crate) open spec fn wview_core(p: Program<u8>, w: Program<u8>) -> bool {
    &&& w.insts@.len() == p.insts@.len()
    &&& wfirst(p, p.insts@.len() as int) <= u32::MAX
    &&& wtab(p) <= w.literals@.len() <= u32::MAX
    &&& forall|i: int| 0 <= i < p.literals@.len() ==> (#[trigger] w.literals@[i])@ == p.literals@[i]@
    &&& forall|k: int| 0 <= k < p.insts@.len() ==> #[trigger] w.insts@[k] == wview_inst(p, k, w.literals@.len() - wtab(p))
    &&& forall|k: int| #[trigger] wide_item(p, k) ==> encodes(w.literals@, wfirst(p, k), members(p, p.insts@[k]))
}

/// `w` is the canonical wide view of `p` up to views (option b): its
/// instructions and literals [`wview`]'s, every other field `p`'s by its
/// views ([`same_parts`]). A copy of the view built field by field, which
/// cannot be shown `==` to a struct update of `p`, is one.
pub(crate) open spec fn wcopy(p: Program<u8>, w: Program<u8>) -> bool {
    &&& same_parts(p, w)
    &&& wview_core(p, w)
}

/// What the run equality of a view asks of `p` ([`lemma_wcopy_run`]): UTF
/// mode, no group step, its literals its own, no caseless `BackrefList`
/// (the view keeps it, and the native code compares it as BT-ref-iU does),
/// and no `LiteralAlt` or `BackrefWide`. A caseless `Backref` is the
/// view's `BackrefWide` (BT-refu-wide, [`lemma_refw_step`]); any other
/// backreference steps the same in both ([`lemma_ref_same`]).
pub(crate) open spec fn wview_premises(p: Program<u8>) -> bool {
    &&& p.utf
    &&& no_group(p)
    &&& forall|k: int|
        0 <= k < p.insts@.len() ==> (#[trigger] p.insts@[k] matches Inst::Literal(i) ==> (i as int) < p.literals@.len())
    &&& forall|k: int|
        0 <= k < p.insts@.len() ==> !(#[trigger] p.insts@[k] matches Inst::BackrefList { caseless: true, .. }) && !(
        p.insts@[k] is LiteralAlt) && !(p.insts@[k] is BackrefWide)
}

/// The run of a copy of the view is the program's (option b): for `w`
/// [`wcopy`] of `p`, where the state model's attempt of `w` (from an
/// empty stack) answers within `fuel` steps, on any subject, `p`'s
/// answers the same within as many ([`lemma_wview_run`]).
pub(crate) proof fn lemma_wcopy_run(p: Program<u8>, w: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        wcopy(p, w),
        wview_premises(p),
        // VS-nlw: as [`lemma_wview_run`].
        super::spec_nl::nl_free(p),
        stack.len() == 0,
    ensures
        wview_eqv(p, w),
        vm_run_c(w, v, c, stack, fuel) is Some ==> vm_run_c(w, v, c, stack, fuel) == vm_run_c(p, v, c, stack, fuel),
{
    lemma_wview_of(p, w);
    lemma_wview_run(p, w, v, c, stack, fuel);
}

/// [`lemma_wcopy_run`] for backtracking, from a stack with no mark.
pub(crate) proof fn lemma_wcopy_back(p: Program<u8>, w: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, fuel: nat)
    requires
        wcopy(p, w),
        wview_premises(p),
        // VS-nlw: as [`lemma_wview_run`].
        super::spec_nl::nl_free(p),
        no_marks(stack),
    ensures
        vm_back_c(w, v, stack, fuel) is Some ==> vm_back_c(w, v, stack, fuel) == vm_back_c(p, v, stack, fuel),
{
    lemma_wview_of(p, w);
    lemma_wview_back(p, w, v, stack, fuel);
}


/// A view is as plain as its program (`btcall::bt_searched`'s branch):
/// [`super::spec_nl::plain_nl`] reads instructions a wide item's view
/// changes nowhere (neither the item nor its `LiteralAlt` is a verb, a
/// condition, a counted group's step, a recursion's, a lookaround's end,
/// a script run's, a `\X` or a `\R`), and `utf` it shares.
pub(crate) proof fn lemma_plain_nl_view(p: Program<u8>, w: Program<u8>)
    requires
        wview_eqv(p, w),
        // VS-nlw: `p` has no `\R` the view could give as `NlWide`.
        super::spec_nl::nl_free(p),
    ensures
        super::spec_nl::plain_nl(w) == super::spec_nl::plain_nl(p),
{
    assert forall|k: int|
        #![trigger w.insts@[k]]
        #![trigger p.insts@[k]]
        0 <= k < p.insts@.len() implies {
        &&& super::spec::verb_kind(w, k) == super::spec::verb_kind(p, k)
        &&& (w.insts@[k] is Cond) == (p.insts@[k] is Cond)
        &&& super::spec::count_inst(w.insts@[k]) == super::spec::count_inst(p.insts@[k])
        &&& super::spec::recurse_inst(w.insts@[k]) == super::spec::recurse_inst(p.insts@[k])
        &&& super::spec::look_c_at(w, k) == super::spec::look_c_at(p, k)
        &&& super::spec::accept_at(w, k) == super::spec::accept_at(p, k)
        &&& super::spec_napl::na_inst(w.insts@[k]) == super::spec_napl::na_inst(p.insts@[k])
        &&& super::spec::sr_at(w, k) == super::spec::sr_at(p, k)
        &&& super::spec::xg_at(w, k) == super::spec::xg_at(p, k)
        &&& (w.insts@[k] is AnyNewline) == (p.insts@[k] is AnyNewline)
    } by {
        if !wide_at(p, w, k) && !refw_at(p, w, k) && !wanyv_at(p, w, k) && !propw_at(p, w, k) && !nlw_at(p, w, k) && !klook_at(p, w, k) {
            lemma_kept_at_any(p, w, k);
        }
    }
    assert(super::spec::no_verb(w) == super::spec::no_verb(p));
    assert(super::spec::no_cond(w) == super::spec::no_cond(p));
    assert(super::spec::no_count(w) == super::spec::no_count(p));
    assert(super::spec::no_recurse(w) == super::spec::no_recurse(p));
    assert(super::spec::no_look_c(w) == super::spec::no_look_c(p));
    assert(super::spec::no_accept(w) == super::spec::no_accept(p));
    assert(super::spec_napl::no_na(w) == super::spec_napl::no_na(p));
    assert(super::spec::no_sr(w) == super::spec::no_sr(p));
    assert(super::spec::no_xg(w) == super::spec::no_xg(p));
    assert(super::spec_nl::nl_free(w) == super::spec_nl::nl_free(p));
}

/// K-look: a view has no repeated `NlWide` where its program has none
/// and no `\R` ([`super::nlrep::nlw_free`]): no item the view changes is
/// or becomes an `NlWide` or a `RepeatOne`.
pub(crate) proof fn lemma_nlw_free_view(p: Program<u8>, w: Program<u8>)
    requires
        wview_eqv(p, w),
        super::spec_nl::nl_free(p),
        super::nlrep::nlw_free(p),
    ensures
        super::nlrep::nlw_free(w),
{
    assert forall|k: int|
        #![trigger w.insts@[k]]
        #![trigger p.insts@[k]]
        0 <= k < p.insts@.len() implies {
        &&& (w.insts@[k] is NlWide) == (p.insts@[k] is NlWide)
        &&& (w.insts@[k] is RepeatOne) == (p.insts@[k] is RepeatOne)
    } by {
        if !wide_at(p, w, k) && !refw_at(p, w, k) && !wanyv_at(p, w, k) && !propw_at(p, w, k) && !nlw_at(p, w, k) && !klook_at(p, w, k) {
            lemma_kept_at_any(p, w, k);
        }
    }
    assert forall|k: int| 0 < k < w.insts@.len() implies !(#[trigger] w.insts@[k] is NlWide && w.insts@[k - 1] is RepeatOne) by {
        assert(p.insts@[k] is NlWide == w.insts@[k] is NlWide);
        assert(p.insts@[k - 1] is RepeatOne == w.insts@[k - 1] is RepeatOne);
    }
}

/// [`wfirst`] grows: `p`'s literals first, each item's after the one
/// before.
pub(crate) proof fn lemma_wfirst(p: Program<u8>, j: int, k: int)
    requires
        0 <= j <= k,
    ensures
        p.literals@.len() <= wfirst(p, j) <= wfirst(p, k),
        wfirst(p, j + 1) == wfirst(p, j) + wcount(p, j),
        0 <= wcount(p, j) <= 4,
    decreases k - j,
{
    lemma_wfirst_lo(p, j);
    if j < k {
        lemma_wfirst(p, j + 1, k);
    }
}

/// `p`'s literals come before every item's.
proof fn lemma_wfirst_lo(p: Program<u8>, j: int)
    ensures
        p.literals@.len() <= wfirst(p, j),
    decreases j,
{
    if j > 0 {
        lemma_wfirst_lo(p, j - 1);
    }
}

/// The view's item at a [`wide_item`] `k`: the `LiteralAlt` over the
/// encodings of `p`'s members there, its literals inside `w`'s.
pub(crate) proof fn lemma_wview_at(p: Program<u8>, w: Program<u8>, k: int)
    requires
        wview_core(p, w),
        wide_item(p, k),
    ensures
        w.insts@[k] == (Inst::LiteralAlt { first: wfirst(p, k) as u32, count: wcount(p, k) as u32 }),
        wfirst(p, k) as u32 as int == wfirst(p, k),
        wcount(p, k) as u32 as int == wcount(p, k) == members(p, p.insts@[k]).len(),
        wfirst(p, k) + wcount(p, k) <= w.literals@.len(),
        encodes(w.literals@, wfirst(p, k), members(p, p.insts@[k])),
        wide_members(members(p, p.insts@[k])),
{
    lemma_wfirst(p, k, p.insts@.len() as int);
    lemma_wfirst(p, k + 1, p.insts@.len() as int);
    assert(w.insts@[k] == wview_inst(p, k, w.literals@.len() - wtab(p)));
}

/// The canonical view is a view ([`wview_of`]) of a program whose
/// literals are its own and that holds no `LiteralAlt`: [`lemma_wview_run`]
/// holds of it.
pub(crate) proof fn lemma_wview_of(p: Program<u8>, w: Program<u8>)
    requires
        wview_core(p, w),
        forall|k: int|
            0 <= k < p.insts@.len() ==> (#[trigger] p.insts@[k] matches Inst::Literal(i) ==> (i as int) < p.literals@.len()),
        forall|k: int|
            0 <= k < p.insts@.len() ==> !(#[trigger] p.insts@[k] is LiteralAlt) && !(p.insts@[k] is BackrefWide),
    ensures
        wview_rest(p, w),
{
    lemma_wfirst(p, 0, p.insts@.len() as int);
    assert forall|k: int| 0 <= k < p.insts@.len() implies #[trigger] w.insts@[k] == p.insts@[k] || wide_at(p, w, k) || refw_at(p, w, k) || wanyv_at(p, w, k) || propw_at(p, w, k) || nlw_at(p, w, k) || klook_at(p, w, k) by {
        assert(w.insts@[k] == wview_inst(p, k, w.literals@.len() - wtab(p)));
        if wide_item(p, k) {
            lemma_wview_at(p, w, k);
            if klook_pre(p, k) {
                assert(klook_at(p, w, k));
            } else {
                assert(wide_at(p, w, k));
            }
        }
    }
}

// ---- Counts and conditions (VS-wview-cv, #1924) ----

/// What the run with counts and conditions of a view asks of `p`
/// ([`lemma_wview_run_cv`]): [`super::spec_nl::plain_nl`] but for its
/// conditions on the capture state and its counted groups' tests and
/// empty-iteration checks, which read no instruction a view changes: no
/// verb, recursion, assertion condition, `(*ACCEPT)`, non-atomic
/// lookaround, script run, `\X` or callout point, and a `\R` only as
/// [`nl_lone`] (BT-R-utf, #1784).
pub(crate) open spec fn wcv<U>(p: Program<U>) -> bool {
    &&& super::spec::no_verb(p)
    &&& super::spec::no_recurse(p)
    &&& super::spec::no_look_c(p)
    &&& super::spec::no_accept(p)
    &&& super::spec_napl::no_na(p)
    &&& super::spec::no_sr(p)
    &&& super::spec::no_xg(p)
    &&& nl_lone(p)
    &&& super::spec_nl::co_free(p)
}

/// Every `\R` of `p` is one the canonical view takes as `NlWide`
/// (BT-R-utf, #1784; [`nlw_item`]): in UTF mode, lone or a repeat's item
/// (BT-R-rep-utf), and no one-step lookaround's body.
/// [`super::spec_nl::nl_free`] is one.
pub(crate) open spec fn nl_lone<U>(p: Program<U>) -> bool {
    forall|k: int|
        0 <= k < p.insts@.len() && #[trigger] p.insts@[k] is AnyNewline ==> p.utf && (k == 0 || !(p.insts@[k - 1] is LookStart))
}

/// [`wcv`] but for `\R` (VS-nlw, #2132): what the run lemmas with counts
/// and conditions ([`lemma_wview_run_cv`] and the rest) ask of `p`. A
/// `\R` steps alike in both, kept or as the view's `NlWide`
/// ([`nlw_at`], [`lemma_nlw_step`]), and so does a repeated one.
/// [`wcv`], which the route (`btwide::wcv_x`) decides, asks
/// [`nl_lone`] (BT-R-utf: every `\R` in UTF mode, lone or, since
/// BT-R-rep-utf, a repeat's item, and no lookaround's body).
pub(crate) open spec fn wcv_nl<U>(p: Program<U>) -> bool {
    &&& super::spec::no_verb(p)
    &&& super::spec::no_recurse(p)
    &&& super::spec::no_look_c(p)
    &&& super::spec::no_accept(p)
    &&& super::spec_napl::no_na(p)
    &&& super::spec::no_sr(p)
    &&& super::spec::no_xg(p)
    &&& super::spec_nl::co_free(p)
}

/// A view is as [`wcv_nl`] as its program: it reads instructions a wide
/// item's view changes nowhere, as [`lemma_plain_nl_view`]; and as
/// [`wcv`] where its program is (VS-nlw: the view's `NlWide` stands
/// only for a `\R` of `p`).
pub(crate) proof fn lemma_wcv_view(p: Program<u8>, w: Program<u8>)
    requires
        wview_eqv(p, w),
    ensures
        wcv_nl(w) == wcv_nl(p),
        wcv(p) ==> wcv(w),
{
    assert forall|k: int|
        #![trigger w.insts@[k]]
        #![trigger p.insts@[k]]
        0 <= k < p.insts@.len() implies {
        &&& super::spec::verb_kind(w, k) == super::spec::verb_kind(p, k)
        &&& super::spec::recurse_inst(w.insts@[k]) == super::spec::recurse_inst(p.insts@[k])
        &&& super::spec::look_c_at(w, k) == super::spec::look_c_at(p, k)
        &&& super::spec::accept_at(w, k) == super::spec::accept_at(p, k)
        &&& super::spec_napl::na_inst(w.insts@[k]) == super::spec_napl::na_inst(p.insts@[k])
        &&& super::spec::sr_at(w, k) == super::spec::sr_at(p, k)
        &&& super::spec::xg_at(w, k) == super::spec::xg_at(p, k)
        &&& (w.insts@[k] is AnyNewline ==> p.insts@[k] is AnyNewline)
        &&& (w.insts@[k] is Callout) == (p.insts@[k] is Callout)
    } by {
        if !wide_at(p, w, k) && !refw_at(p, w, k) && !wanyv_at(p, w, k) && !propw_at(p, w, k) && !nlw_at(p, w, k) && !klook_at(p, w, k) {
            lemma_kept_at_any(p, w, k);
        }
    }
    assert(super::spec::no_verb(w) == super::spec::no_verb(p));
    assert(super::spec::no_recurse(w) == super::spec::no_recurse(p));
    assert(super::spec::no_look_c(w) == super::spec::no_look_c(p));
    assert(super::spec::no_accept(w) == super::spec::no_accept(p));
    assert(super::spec_napl::no_na(w) == super::spec_napl::no_na(p));
    assert(super::spec::no_sr(w) == super::spec::no_sr(p));
    assert(super::spec::no_xg(w) == super::spec::no_xg(p));
    lemma_nl_lone_view(p, w);
    assert(super::spec_nl::co_free(w) == super::spec_nl::co_free(p));
}

/// BT-R-utf (#1784): a `\R` of `w` is `p`'s, kept where `p`'s is in UTF
/// mode and no lookaround's body ([`nl_lone`]).
proof fn lemma_nl_lone_view(p: Program<u8>, w: Program<u8>)
    requires
        wview_eqv(p, w),
    ensures
        nl_lone(p) ==> nl_lone(w),
{
    if nl_lone(p) {
        assert forall|k: int| 0 <= k < w.insts@.len() && #[trigger] w.insts@[k] is AnyNewline implies w.utf && (k == 0
            || !(w.insts@[k - 1] is LookStart)) by {
            assert(w.insts@[k] == p.insts@[k] || wide_at(p, w, k) || refw_at(p, w, k) || wanyv_at(p, w, k) || propw_at(p, w, k)
                || nlw_at(p, w, k));
            assert(p.insts@[k] is AnyNewline);
            if k > 0 {
                assert(w.insts@[k - 1] == p.insts@[k - 1] || wide_at(p, w, k - 1) || refw_at(p, w, k - 1) || wanyv_at(p, w, k - 1)
                    || propw_at(p, w, k - 1) || nlw_at(p, w, k - 1));
            }
        }
    }
}

/// A condition on the capture state steps the same in `w` and `p`: it
/// reads the slots and a list's groups, which they share by their views;
/// a recursion condition steps in neither ([`wcv`]'s `no_recurse`).
proof fn lemma_cond_same(p: Program<u8>, w: Program<u8>, c: Config, stack: Seq<ChoiceC>, inst: Inst)
    requires
        same_parts(p, w),
        super::spec::no_recurse(p),
        super::spec::no_recurse(w),
    ensures
        super::spec::cond_next_r(w, c, stack, inst) == super::spec::cond_next_r(p, c, stack, inst),
{
    super::spec::lemma_cond_next_r(p, c, stack, inst);
    super::spec::lemma_cond_next_r(w, c, stack, inst);
    if let Inst::Cond { cond, .. } = inst {
        if let super::prog::Condition::GroupList(l) = cond {
            if (l as int) < p.lists@.len() {
                assert(w.lists@[l as int]@ == p.lists@[l as int]@);
            }
        }
    }
}

/// The facts both runs read at a kept instruction `k`: neither has a
/// group's, an assertion condition's, a verb's or an `(*ACCEPT)`'s step
/// there, nor a `\X` repeat (VS-nlw: a `\R` repeat steps alike,
/// `nlrep::lemma_nrep_same`).
proof fn lemma_cv_kept(p: Program<u8>, w: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>)
    requires
        wview_eqv(p, w),
        no_group(p),
        wcv_nl(p),
        klook_free(p, w),
        0 <= c.pc < p.insts@.len(),
    ensures
        no_group(w),
        wcv_nl(w),
        super::spec::group_step(p, v, c, stack) is Stuck,
        super::spec::group_step(w, v, c, stack) is Stuck,
        super::spec_napl::napl_step(p, v, c, stack) is Stuck,
        super::spec_napl::napl_step(w, v, c, stack) is Stuck,
        super::spec_vlb::vlb_step(p, v, c, stack) is Stuck,
        super::spec_vlb::vlb_step(w, v, c, stack) is Stuck,
        super::spec_scs::scs_step(p, v, c, stack) is Stuck,
        super::spec_scs::scs_step(w, v, c, stack) is Stuck,
        super::spec::cond_step(p, v, c, stack) is Stuck,
        super::spec::cond_step(w, v, c, stack) is Stuck,
        super::spec::verb_kind(p, c.pc) is None,
        super::spec::verb_kind(w, c.pc) is None,
        !super::spec::accept_at(p, c.pc),
        !super::spec::accept_at(w, c.pc),
        !super::xrep::xg_rep(p, c.pc),
        !super::xrep::xg_rep(w, c.pc),
{
    lemma_no_group_view(p, w);
    lemma_wcv_view(p, w);
    super::spec::lemma_no_group_stuck(p, v, c, stack);
    super::spec::lemma_no_group_stuck(w, v, c, stack);
    super::spec::lemma_no_look_c(p, v, c, stack);
    super::spec::lemma_no_look_c(w, v, c, stack);
    assert(super::spec::verb_kind(p, c.pc) is None);
    assert(super::spec::verb_kind(w, c.pc) is None);
    assert(!super::spec::accept_at(p, c.pc));
    assert(!super::spec::accept_at(w, c.pc));
    if c.pc + 1 < p.insts@.len() {
        assert(!super::spec::xg_at(p, c.pc + 1) && !super::spec::xg_at(w, c.pc + 1));
    }
}

/// VS-nlw: a kept instruction at `k`, where `p` or `w` repeats a `\R`
/// (`nlrep::nl_rep`), repeats it in both, the same item or (BT-R-rep-utf)
/// the view's `NlWide` over `p`'s `\R` ([`nlw_at`]).
proof fn lemma_nrep_kept(p: Program<u8>, w: Program<u8>, k: int)
    requires
        wview_eqv(p, w),
        0 <= k < p.insts@.len(),
        w.insts@[k] == p.insts@[k],
    ensures
        super::nlrep::nl_rep(p, k) || super::nlrep::nl_rep(w, k) ==> super::nlrep::nl_rep(p, k) && super::nlrep::nl_rep(w, k)
            && (w.insts@[k + 1] == p.insts@[k + 1] || nlw_at(p, w, k + 1)),
{
    if k + 1 < p.insts@.len() && p.insts@[k] is RepeatOne && !propw_at(p, w, k + 1) && !nlw_at(p, w, k + 1) {
        lemma_kept_at(p, w, k + 1);
    }
}

/// [`lemma_nrep_kept`]'s two cases: a `\R` repeat at `k` kept in `w`
/// starts and backtracks as `p`'s, its item the same
/// (`nlrep::lemma_nrep_same`) or the view's `NlWide`
/// (`nlrep::lemma_nrep_wide`, BT-R-rep-utf).
proof fn lemma_nrep_view(p: Program<u8>, w: Program<u8>, s: Seq<u8>, k: int, pos: int, aux: int, min: u32, max: u32, mode: super::prog::RepeatMode)
    requires
        wview_eqv(p, w),
        p.utf,
        0 <= k < p.insts@.len(),
        w.insts@[k] == p.insts@[k],
    ensures
        super::nlrep::nl_rep(w, k) == super::nlrep::nl_rep(p, k),
        super::nlrep::nl_rep(p, k) ==> super::nlrep::nrep_start(w, s, k, pos, min, max, mode) == super::nlrep::nrep_start(p, s, k, pos, min, max, mode),
        super::nlrep::nl_rep(p, k) ==> super::nlrep::nrep_back(w, s, k, pos, aux) == super::nlrep::nrep_back(p, s, k, pos, aux),
{
    lemma_nrep_kept(p, w, k);
    if super::nlrep::nl_rep(p, k) && nlw_at(p, w, k + 1) {
        super::nlrep::lemma_nrep_wide(p, w, s, k, pos, aux, min, max, mode, 0);
    } else {
        super::nlrep::lemma_nrep_same(p, w, s, k, pos, aux, min, max, mode);
    }
}

/// The wide view's run with counts and conditions is the program's
/// (VS-wview-cv): in UTF mode, for a program of [`wcv`] with no group
/// step, from any configuration and stack, on any subject, the state
/// model's run with verbs of `w` answers as the run of `p`. Each step is
/// [`lemma_wview_run`]'s, and a condition on the capture state
/// ([`lemma_cond_same`]), a counted group's test and an empty-iteration
/// check read no instruction and steps alike.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_wview_run_cv(p: Program<u8>, w: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        wview_eqv(p, w),
        p.utf,
        no_group(p),
        wcv_nl(p),
        klook_free(p, w),
    ensures
        super::spec::vm_run_cv(w, v, c, stack, fuel) == super::spec::vm_run_cv(p, v, c, stack, fuel),
    decreases fuel, 0nat,
{
    reveal_with_fuel(super::spec::vm_run_cv, 1);
    if fuel == 0 || !(0 <= c.pc < p.insts@.len()) {
        return;
    }
    let f = (fuel - 1) as nat;
    let k = c.pc;
    let pos = c.pos;
    let inst = p.insts@[k];
    if wide_at(p, w, k) {
        lemma_wide_step(p, w, v.s, pos, k);
        assert(w.insts@[k] is LiteralAlt);
        match local_item_spec(p, v.s, pos, inst) {
            Some(e) => lemma_wview_run_cv(p, w, v, moved(c, k + 1, e), stack, f),
            None => lemma_wview_back_cv(p, w, v, stack, f),
        }
        return;
    }
    if refw_at(p, w, k) {
        lemma_refw_step(p, w, v, c, k);
        assert(w.insts@[k] is BackrefWide);
        match super::spec::ref_next_c(p, v, c, inst) {
            Some(Some(e)) => lemma_wview_run_cv(p, w, v, moved(c, k + 1, e), stack, f),
            Some(None) => lemma_wview_back_cv(p, w, v, stack, f),
            None => {},
        }
        return;
    }
    if wanyv_at(p, w, k) {
        // BT-wany: `w`'s `AnyWide` steps as `p`'s `.` in UTF mode.
        lemma_wany_step(p, w, v.s, pos, k);
        assert(w.insts@[k] is AnyWide);
        match local_item_spec(p, v.s, pos, inst) {
            Some(e) => lemma_wview_run_cv(p, w, v, moved(c, k + 1, e), stack, f),
            None => lemma_wview_back_cv(p, w, v, stack, f),
        }
        return;
    }
    if propw_at(p, w, k) {
        // VS-propw: `w`'s `PropWide` steps as `p`'s `Prop` in UTF mode.
        super::spec_propw::lemma_propw_step(p, w, v.s, pos, k);
        lemma_cv_kept(p, w, v, c, stack);
        if local_item(inst) {
            match local_item_spec(p, v.s, pos, inst) {
                Some(e) => lemma_wview_run_cv(p, w, v, moved(c, k + 1, e), stack, f),
                None => lemma_wview_back_cv(p, w, v, stack, f),
            }
        } else {
            assert(!look1_at(p, k) && !look1_at(w, k));
        }
        return;
    }
    if nlw_at(p, w, k) {
        // VS-nlw: `w`'s `NlWide` steps as `p`'s `\R` in UTF mode.
        lemma_nlw_step(p, w, v, pos, k);
        match super::spec::nl_next(p, v, pos) {
            Some(e) => lemma_wview_run_cv(p, w, v, moved(c, k + 1, e), stack, f),
            None => lemma_wview_back_cv(p, w, v, stack, f),
        }
        return;
    }
    lemma_kept_at_any(p, w, k);
    assert(w.insts@[k] == inst);
    lemma_cv_kept(p, w, v, c, stack);
    assert(!super::spec::recurse_inst(inst));
    assert(!super::spec::sr_at(p, k) && !super::spec::xg_at(p, k));
    assert(!(inst is Callout));
    match inst {
        Inst::Jump(t) => lemma_wview_run_cv(p, w, v, moved(c, t as int, pos), stack, f),
        Inst::Split { first, second } => lemma_wview_run_cv(
            p,
            w,
            v,
            moved(c, first as int, pos),
            stack.push(ChoiceC::At(moved(c, second as int, pos))),
            f,
        ),
        Inst::Fail | Inst::Match => lemma_wview_back_cv(p, w, v, stack, f),
        Inst::Assert(_) | Inst::WordBoundary { .. } | Inst::UcpWordBoundary { .. } => {
            if let Inst::WordBoundary { negated } = inst {
                lemma_boundary_same(w.tables, p.tables, v.s, v.floor, p.utf, pos, negated);
            }
            lemma_wview_run_cv(p, w, v, moved(c, k + 1, pos), stack, f);
            lemma_wview_back_cv(p, w, v, stack, f);
        },
        Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefCaseless { .. } => {
            lemma_ref_same(p, w, v, c, inst);
            match super::spec::ref_next_c(p, v, c, inst) {
                Some(Some(e)) => lemma_wview_run_cv(p, w, v, moved(c, k + 1, e), stack, f),
                Some(None) => lemma_wview_back_cv(p, w, v, stack, f),
                None => {},
            }
        },
        Inst::Cond { .. } => {
            lemma_cond_same(p, w, c, stack, inst);
            if let Some(t) = super::spec::cond_next_r(p, c, stack, inst) {
                lemma_wview_run_cv(p, w, v, moved(c, t, pos), stack, f);
            }
        },
        Inst::Repeat { .. } | Inst::NullCheck { .. } => {
            if let Some((t, x)) = super::spec::count_next_c(c, inst) {
                lemma_wview_run_cv(p, w, v, moved(c, t, pos), super::spec::count_stack(stack, x), f);
            }
        },
        Inst::RepeatOne { min, max, mode } => {
            lemma_rep_same(p, w, v.s, k, pos, 0, min, max, mode);
            // VS-nlw: a `\R` repeat (`nlrep::nrep_start`) starts alike too,
            // its item the view's `NlWide` too (BT-R-rep-utf).
            lemma_nrep_view(p, w, v.s, k, pos, 0, min, max, mode);
            lemma_wview_rep_cv(
                p,
                w,
                v,
                c,
                if super::nlrep::nl_rep(p, k) {
                    super::nlrep::nrep_start(p, v.s, k, pos, min, max, mode)
                } else {
                    rep_start(p, v.s, k, pos, min, max, mode)
                },
                stack,
                f,
            );
        },
        // VS-nlw: a kept `\R` steps alike, with the same mode and
        // convention.
        Inst::AnyNewline => {
            match super::spec::nl_next(p, v, pos) {
                Some(e) => lemma_wview_run_cv(p, w, v, moved(c, k + 1, e), stack, f),
                None => lemma_wview_back_cv(p, w, v, stack, f),
            }
        },
        // VS-nlw: a kept `NlWide` steps alike, with the same convention.
        Inst::NlWide => {
            super::spec::lemma_nlw_mode(p, w, v, pos);
            match super::spec::nlw_next(p, v, pos) {
                Some(e) => lemma_wview_run_cv(p, w, v, moved(c, k + 1, e), stack, f),
                None => lemma_wview_back_cv(p, w, v, stack, f),
            }
        },
        // `p` holds none ([`wview_of`], [`wcv_nl`]).
        Inst::LiteralAlt { .. } | Inst::BackrefWide { .. } | Inst::Recurse { .. } | Inst::GroupEnd { .. }
        | Inst::ScriptRun { .. } | Inst::ExtGrapheme | Inst::Callout(_) => {},
        // VS-wany: kept, its step reads the newline convention alone.
        Inst::AnyWide { nl } => {
            super::spec::lemma_wany_mode(p, w, v.s, pos, nl);
            match super::spec::wany_spec(p, v.s, pos, nl) {
                Some(e) => lemma_wview_run_cv(p, w, v, moved(c, k + 1, e), stack, f),
                None => lemma_wview_back_cv(p, w, v, stack, f),
            }
        },
        _ => {
            if local_item(inst) {
                lemma_item_same(p, w, v.s, pos, inst);
                match local_item_spec(p, v.s, pos, inst) {
                    Some(e) => lemma_wview_run_cv(p, w, v, moved(c, k + 1, e), stack, f),
                    None => lemma_wview_back_cv(p, w, v, stack, f),
                }
            } else if super::spec::state_inst(inst) {
                if let Some(n) = super::spec::state_step(inst, c) {
                    lemma_wview_run_cv(p, w, v, n, stack, f);
                }
            } else if look1_at(p, k) {
                lemma_look1_same(p, w, v, k, pos);
                lemma_wview_run_cv(p, w, v, moved(c, k + 3, pos), stack, f);
                lemma_wview_back_cv(p, w, v, stack, f);
            } else {
                lemma_look1_at_same(p, w, k);
            }
        },
    }
}

/// [`lemma_wview_run_cv`] for backtracking: a repeat's choice point as
/// [`lemma_wview_back`]'s (no variable-length lookbehind retries in UTF
/// mode), a mark as there (no assertion condition's), and neither has a
/// verb to backtrack onto ([`wcv`]'s `no_verb`).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_wview_back_cv(p: Program<u8>, w: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, fuel: nat)
    requires
        wview_eqv(p, w),
        p.utf,
        no_group(p),
        wcv_nl(p),
        klook_free(p, w),
    ensures
        super::spec::vm_back_cv(w, v, stack, fuel) == super::spec::vm_back_cv(p, v, stack, fuel),
    decreases fuel, 1nat,
{
    reveal_with_fuel(super::spec::vm_back_cv, 1);
    if stack.len() == 0 {
        return;
    }
    let rest = stack.drop_last();
    match stack.last() {
        ChoiceC::At(x) => lemma_wview_run_cv(p, w, v, x, rest, fuel),
        ChoiceC::Rep(x, aux) => if fuel > 0 {
            lemma_back_rep_cv(p, w, x);
            if 0 <= x.pc < p.insts@.len() && p.insts@[x.pc] is RepeatOne {
                lemma_rep_same(p, w, v.s, x.pc, x.pos, aux, 0, 0, super::prog::RepeatMode::Greedy);
                // VS-nlw: a `\R` repeat (`nlrep::nrep_back`) backtracks
                // alike too.
                lemma_kept_at(p, w, x.pc);
                lemma_nrep_view(p, w, v.s, x.pc, x.pos, aux, 0, 0, super::prog::RepeatMode::Greedy);
            } else {
                reveal(rep_local);
                assert(!rep_local(w, x.pc) && !rep_local(p, x.pc) && !super::nlrep::nl_rep(w, x.pc) && !super::nlrep::nl_rep(p, x.pc)) by {
                    if 0 <= x.pc < p.insts@.len() {
                        assert(w.insts@[x.pc] == p.insts@[x.pc] || wide_at(p, w, x.pc) || refw_at(p, w, x.pc) || wanyv_at(p, w, x.pc) || propw_at(p, w, x.pc) || nlw_at(p, w, x.pc) || klook_at(p, w, x.pc));
                    }
                }
            }
            lemma_wview_rep_cv(
                p,
                w,
                v,
                x,
                if super::nlrep::nl_rep(p, x.pc) {
                    super::nlrep::nrep_back(p, v.s, x.pc, x.pos, aux)
                } else {
                    rep_back(p, v.s, x.pc, x.pos, aux)
                },
                rest,
                (fuel - 1) as nat,
            );
        },
        ChoiceC::Mark(x, kk) => {
            lemma_back_mark_cv(p, w, x, kk);
            if super::spec::mark_neg(p, x, kk) {
                lemma_kept_at(p, w, x.pc);
                lemma_wview_run_cv(p, w, v, moved(x, p.insts@[x.pc]->end as int + 1, x.pos), rest, fuel);
            } else if fuel > 0 {
                lemma_wview_back_cv(p, w, super::spec_scs::back_view(v, stack.last()), rest, (fuel - 1) as nat);
            }
        },
        ChoiceC::Verb(x) => {
            lemma_wcv_view(p, w);
            assert(super::spec::verb_kind(p, x.pc) is None);
            assert(super::spec::verb_kind(w, x.pc) is None);
        },
        ChoiceC::Rec(_) => if fuel > 0 {
            lemma_wview_back_cv(p, w, v, rest, (fuel - 1) as nat);
        },
    }
}

/// A repeat's choice point at `x` is no variable-length lookbehind's
/// retry in `w` or `p` (UTF mode), nor a `\X` repeat's.
proof fn lemma_back_rep_cv(p: Program<u8>, w: Program<u8>, x: Config)
    requires
        wview_eqv(p, w),
        p.utf,
        wcv_nl(p),
    ensures
        !super::spec_vlb::retry_x(p, x),
        !super::spec_vlb::retry_x(w, x),
        !super::xrep::xg_rep(p, x.pc),
        !super::xrep::xg_rep(w, x.pc),
{
    lemma_wcv_view(p, w);
    if 0 <= x.pc && x.pc + 1 < p.insts@.len() {
        assert(!super::spec::xg_at(p, x.pc + 1) && !super::spec::xg_at(w, x.pc + 1));
    }
}

/// A mark at `x` reads the same in `w` and `p`: a negative lookaround's
/// at the same `LookStart`, and an assertion condition's in neither.
proof fn lemma_back_mark_cv(p: Program<u8>, w: Program<u8>, x: Config, kk: super::spec::MarkKind)
    requires
        wview_eqv(p, w),
        wcv_nl(p),
    ensures
        super::spec::mark_neg(w, x, kk) == super::spec::mark_neg(p, x, kk),
        !super::spec::mark_cond(p, x, kk),
        !super::spec::mark_cond(w, x, kk),
{
    lemma_wcv_view(p, w);
    let v: AttemptView<u8> = arbitrary();
    super::spec::lemma_no_look_c(p, v, x, Seq::empty());
    super::spec::lemma_no_look_c(w, v, x, Seq::empty());
    if 0 <= x.pc < p.insts@.len() {
        assert(w.insts@[x.pc] == p.insts@[x.pc] || wide_at(p, w, x.pc) || refw_at(p, w, x.pc) || wanyv_at(p, w, x.pc) || propw_at(p, w, x.pc) || nlw_at(p, w, x.pc) || klook_at(p, w, x.pc));
    }
}

/// [`lemma_wview_run_cv`] after a repeat answered `r`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_wview_rep_cv(p: Program<u8>, w: Program<u8>, v: AttemptView<u8>, c: Config, r: RepNext, stack: Seq<ChoiceC>, fuel: nat)
    requires
        wview_eqv(p, w),
        p.utf,
        no_group(p),
        wcv_nl(p),
        klook_free(p, w),
    ensures
        super::spec::vm_rep_cv(w, v, c, r, stack, fuel) == super::spec::vm_rep_cv(p, v, c, r, stack, fuel),
    decreases fuel, 2nat,
{
    reveal_with_fuel(super::spec::vm_rep_cv, 1);
    match r {
        RepNext::Go(e, ch) => lemma_wview_run_cv(p, w, v, moved(c, c.pc + 2, e), push_lift(stack, ch, c), fuel),
        RepNext::Fail => lemma_wview_back_cv(p, w, v, stack, fuel),
        RepNext::Stuck => {},
    }
}

/// [`lemma_wcopy_run`] with counts and conditions (VS-wview-cv): the run
/// with verbs of a copy of the view is the program's, for a program of
/// [`wcv`], where `w`'s attempt answers (from an empty stack). With a
/// K-look body ([`klook_at`]) `p` is [`super::spec_nl::plain_nl`]
/// ([`klook_pre`]), so that both runs with verbs are their runs
/// (`spec::lemma_run_cv_c`), which [`lemma_wcopy_run`] equates.
pub(crate) proof fn lemma_wcopy_run_cv(p: Program<u8>, w: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        wcopy(p, w),
        wview_premises(p),
        wcv_nl(p),
        stack.len() == 0,
    ensures
        wview_eqv(p, w),
        super::spec::vm_run_cv(w, v, c, stack, fuel) is Some ==> super::spec::vm_run_cv(w, v, c, stack, fuel)
            == super::spec::vm_run_cv(p, v, c, stack, fuel),
{
    lemma_wview_of(p, w);
    if klook_free(p, w) {
        lemma_wview_run_cv(p, w, v, c, stack, fuel);
        return;
    }
    let k = choose|k: int| 0 <= k < p.insts@.len() && #[trigger] klook_at(p, w, k);
    assert(super::spec_nl::plain_nl(p));
    assert(super::nlrep::nlw_free(p));
    lemma_plain_nl_view(p, w);
    lemma_nlw_free_view(p, w);
    lemma_view_groups(p, w);
    assert(super::spec::no_verb_stack(stack));
    super::spec_nl::lemma_nl_free(w);
    super::spec_nl::lemma_co_free(w);
    assert(super::spec_napl::no_napl(w));
    assert(super::spec_scs::no_scs(w));
    super::spec::lemma_run_cv_c(w, v, c, stack, fuel);
    lemma_wcopy_run(p, w, v, c, stack, fuel);
    if vm_run_c(w, v, c, stack, fuel) is Some {
        super::spec::lemma_run_cv_c(p, v, c, stack, fuel);
    }
}

/// [`lemma_wcopy_run_cv`] for backtracking, with no K-look body.
pub(crate) proof fn lemma_wcopy_back_cv(p: Program<u8>, w: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, fuel: nat)
    requires
        wcopy(p, w),
        wview_premises(p),
        wcv_nl(p),
        klook_free(p, w),
    ensures
        super::spec::vm_back_cv(w, v, stack, fuel) == super::spec::vm_back_cv(p, v, stack, fuel),
{
    lemma_wview_of(p, w);
    lemma_wview_back_cv(p, w, v, stack, fuel);
}

} // verus!
