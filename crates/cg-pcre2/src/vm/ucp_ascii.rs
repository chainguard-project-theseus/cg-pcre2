//! UB1's composition, steps 3 and 4 (verus/theorems/UB1.md): an attempt
//! of the state model ([`vm_run_c`], VS3c) over a program with UCP `\b`s
//! answers as the attempt over the program with each of them as ASCII's
//! `\b`, where `\b` reads ASCII at every position from the attempt's
//! start to a wall (positions the run never visits included).
//!
//! - [`ascii_bs`]: `q` is `p` with each `UcpWordBoundary` a `WordBoundary`
//!   of the same sense, over tables whose word units below 0x80 are
//!   `\p{Xwd}`'s (`btview::words_xwd`), the default tables' for one
//!   ([`lemma_default_words_xwd`]), with `p`'s word characters where `p`
//!   has a `\b` of its own; everything else is `p`'s.
//! - [`run_in`]: every position the run from a configuration could stand
//!   at, on any path and after any backtrack, is in `[lo, hi]`.
//! - [`lemma_run_ascii`] (step 3, the substitution): where [`run_in`]
//!   holds and the units `\b` reads at each position of `[lo, hi]` are
//!   ASCII characters (`unicode::ascii_around`), the run over `p` answers
//!   as the run over `q`: at each UCP `\b` both programs answer ASCII's
//!   `\b` (`unicode::lemma_ucp_ascii`, [`lemma_boundary_ascii`]).
//! - [`lemma_run_in`] (steps 3 and 4, the bounds): a run never moves
//!   below where it stands and its choice points do (`lo`, the attempt's
//!   start: items move forward, and a greedy repeat gives back no further
//!   than where its minimum ended), and never past a [`wall`] `hi`, a
//!   position no item or backreference that starts in `[lo, hi]` ends
//!   past. [`lemma_wall_end`]: the window's end is one.
//! - [`lemma_answer_ascii`]: the attempt-level fact (`exec::answer_c`),
//!   given ASCII at every position of `[at, hi]` and a wall at `hi`.
//! - [`lemma_seam_answer`]: for a pattern whose UCP `\b` is not only its
//!   first item (`Facts::ascii_reach`), where `linear::seam_at` holds and
//!   the reach bitmap covers every unit the program's items and
//!   backreferences consume from `at` to the stop `seam_at` names
//!   ([`reach_covers`]), that stop is a wall, so the state model's attempt
//!   is its attempt over `q`. It is over units of any width, `seam_at`
//!   reading the bytes that are their values ([`bytes_of`]).
//!   `linear::provenance::lemma_linked_seam` discharges [`reach_covers`]
//!   for a program and linear engine over one IR, and
//!   `engine::lemma_vm_seam` for every `engine::Program`.
//! - [`lemma_seam_lead`] (UB1 item 6): for a pattern whose only UCP `\b`
//!   is its first item, over a program of [`lead_shape`] (every UCP `\b`
//!   is instruction 0 and nothing moves there), the run decides it at the
//!   attempt's start alone ([`lemma_run_lead`]), so `seam_at`'s two units
//!   suffice, with no wall. `compile::lead` proves the compiler makes that
//!   shape, and `engine::lemma_vm_lead` puts the two together.
//!
//! Since VS-group (#1360) the run lemmas above, and so the equality for a
//! linked `engine::Program`, take `spec::no_group` as a premise: with
//! groups specified, a lookbehind reads before the window they reason
//! over. The linear engine's lowering takes no group, but deriving
//! `no_group` from `linked` is still open (#1404).

#[cfg(verus_keep_ghost)]
use super::exec::{answer_c, start_config};
#[cfg(verus_keep_ghost)]
use super::prog::{Inst, Program, RepeatMode};
#[cfg(verus_keep_ghost)]
use super::spec::{
    AttemptView, Choice, ChoiceC, Config, RepNext, across_char_spec, any_unit_spec,
    boundary_char_before_spec, boundary_spec, char_at_spec, char_before_spec, lemma_char_len,
    lemma_item_moves, lemma_no_group_stuck, lemma_ref_next_c, lemma_rep_local_is,
    lemma_rep_local_moves, lemma_run_c_fuel, lemma_state_step_shape, lemma_take_bounds, lift,
    literal_i_spec, literal_spec, local_item, local_item_spec, look_g_at, look1_at, look1_holds,
    lower_unit_spec, moved, moves, no_group, push_lift, ref_next_c, refi_inst, rep_back, rep_local,
    rep_quick_fail, rep_start, rep_want, split_unit_spec, state_inst, state_step, take_run,
    vm_back_c, vm_rep_c, vm_run_c, word_spec,
};
#[cfg(verus_keep_ghost)]
use super::unicode::{ascii_around, ascii_boundary, lemma_ucp_ascii};
#[cfg(verus_keep_ghost)]
use super::verify::{inst_next, prop_spec};
#[cfg(verus_keep_ghost)]
use super::witness::lemma_back_char_le;
#[cfg(verus_keep_ghost)]
use crate::linear::native::{words_xwd, xwd};
#[cfg(verus_keep_ghost)]
use crate::linear::{Linear, consumable, reach_stop, seam_at};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::units::CodeUnit;
use vstd::prelude::*;

verus! {

/// Instruction `b` of `q` stands for instruction `a` of `p` in
/// [`ascii_bs`]: a UCP `\b` as `\b`, anything else itself.
pub(crate) open spec fn ascii_inst(a: Inst, b: Inst) -> bool {
    match a {
        Inst::UcpWordBoundary { negated } => b == (Inst::WordBoundary { negated }),
        // BT-wide: the native view's item, in no VM program.
        Inst::LiteralAlt { .. } | Inst::BackrefWide { .. } | Inst::AnyWide { .. } | Inst::PropWide { .. } => false,
        // VS-nlw: the native view's `\R`, in no VM program.
        Inst::NlWide => false,
        _ => b == a,
    }
}

/// The tables `a` and `b` have the same word characters.
pub(crate) open spec fn same_words(a: crate::tables::Tables, b: crate::tables::Tables) -> bool {
    forall|c: u32| #[trigger] word_spec(a, c) == word_spec(b, c)
}

/// Two tables map every unit to the same lower case (VS-ref-i): what a
/// caseless backreference outside UTF and UCP mode reads of them.
pub(crate) open spec fn same_lower(a: crate::tables::Tables, b: crate::tables::Tables) -> bool {
    forall|c: u32| #[trigger] lower_unit_spec(a@, c) == lower_unit_spec(b@, c)
}

/// The backreference at `k` steps alike in [`ascii_bs`] programs: a
/// case-sensitive one reads neither program's tables, and a caseless one
/// (VS-ref-i) reads their lower-case maps, the same where `p` has one.
proof fn lemma_ref_same<U: CodeUnit>(p: Program<U>, q: Program<U>, v: AttemptView<U>, c: Config, k: int)
    requires
        ascii_bs(p, q),
        0 <= k < p.insts@.len(),
    ensures
        ref_next_c(p, v, c, p.insts@[k]) == ref_next_c(q, v, c, p.insts@[k]),
{
    let inst = p.insts@[k];
    assert(q.compile_options == p.compile_options && q.lists == p.lists && q.utf == p.utf && q.ucp == p.ucp);
    if super::spec_refc::reads_lower(p, inst) {
        assert(same_lower(p.tables, q.tables));
        reveal(literal_i_spec);
    }
}

/// `q` is `p` with each UCP `\b` as ASCII's `\b`: a `WordBoundary` over
/// `q`'s tables, whose word units below 0x80 are `\p{Xwd}`'s
/// (`btview::words_xwd`, a `UcpWordBoundary`'s in `btview`'s view), such
/// as the default tables ([`lemma_default_words_xwd`]). Where `p` has a
/// `\b` of its own, `q`'s tables have `p`'s word characters, and where it
/// has a caseless backreference outside UTF and UCP mode (`refi_inst`),
/// `q`'s tables have `p`'s lower-case map (`same_lower`), which that
/// reference reads.
pub(crate) open spec fn ascii_bs<U>(p: Program<U>, q: Program<U>) -> bool {
    &&& words_xwd(q.tables)
    &&& forall|k: int| 0 <= k < p.insts@.len() && #[trigger] p.insts@[k] is WordBoundary ==> same_words(p.tables, q.tables)
    &&& forall|k: int| 0 <= k < p.insts@.len() && #[trigger] super::spec_refc::reads_lower(p, p.insts@[k]) ==> same_lower(p.tables, q.tables)
    &&& q.insts@.len() == p.insts@.len()
    &&& forall|k: int| 0 <= k < p.insts@.len() ==> #[trigger] ascii_inst(p.insts@[k], q.insts@[k])
    &&& q == (Program { insts: q.insts, tables: q.tables, ..p })
}

/// The default tables' word units below 0x80 are `\p{Xwd}`'s: a program
/// whose `\b`s are all UCP's has an [`ascii_bs`] program over them.
pub(crate) proof fn lemma_default_words_xwd(t: crate::tables::Tables)
    requires
        t.spec_is_default(),
    ensures
        words_xwd(t),
{
    crate::tables::Tables::lemma_default_view(&t);
    assert forall|u: u32| u < 0x80 implies #[trigger] word_spec(t, u) == prop_spec(xwd(), u) by {
        crate::tables::lemma_default_word(u as int);
        cg_pcre2_unicode::props::lemma_xwd_ascii(u);
    }
}

/// A program with no `\b` of its own (only UCP's) and no caseless
/// backreference outside UTF and UCP mode (whose compare reads the
/// program's own lower-case map), and `q`, the same program with each UCP
/// `\b` as `\b` over the default tables, are [`ascii_bs`]: the `q` meant
/// for such a program.
pub(crate) proof fn lemma_default_ascii_bs<U>(p: Program<U>, q: Program<U>)
    requires
        forall|k: int| 0 <= k < p.insts@.len() ==> !(#[trigger] p.insts@[k] is WordBoundary),
        forall|k: int| 0 <= k < p.insts@.len() ==> !#[trigger] super::spec_refc::reads_lower(p, p.insts@[k]),
        q.tables.spec_is_default(),
        q.insts@.len() == p.insts@.len(),
        forall|k: int| 0 <= k < p.insts@.len() ==> #[trigger] ascii_inst(p.insts@[k], q.insts@[k]),
        q == (Program { insts: q.insts, tables: q.tables, ..p }),
    ensures
        ascii_bs(p, q),
{
    lemma_default_words_xwd(q.tables);
}

/// A program whose tables' word units below 0x80 are `\p{Xwd}`'s and `q`,
/// the same program with each UCP `\b` as `\b` over those same tables,
/// are [`ascii_bs`], whether or not `p` has a `\b` of its own: the `q`
/// over the compile's own tables (`engine::lemma_vm_own_ascii_bs`).
pub(crate) proof fn lemma_own_ascii_bs<U>(p: Program<U>, q: Program<U>)
    requires
        words_xwd(p.tables),
        q.tables == p.tables,
        q.insts@.len() == p.insts@.len(),
        forall|k: int| 0 <= k < p.insts@.len() ==> #[trigger] ascii_inst(p.insts@[k], q.insts@[k]),
        q == (Program { insts: q.insts, ..p }),
    ensures
        ascii_bs(p, q),
{
}

/// Tables whose word characters are ASCII's (`linear::lower::word_ascii`,
/// the lowering's check before it lowers a `\b`) have `\p{Xwd}`'s word
/// units below 0x80.
pub(crate) proof fn lemma_ascii_words_xwd(t: crate::tables::Tables)
    requires
        crate::linear::word_ascii(&t),
    ensures
        words_xwd(t),
{
    assert forall|u: u32| u < 0x80 implies #[trigger] word_spec(t, u) == prop_spec(xwd(), u) by {
        let c = u as u8;
        assert(t@[crate::tables::CTYPES_OFFSET + c] & crate::tables::CTYPE_WORD != 0 <==> crate::linear::word_char(c));
        assert(c as u32 == u);
        cg_pcre2_unicode::props::lemma_xwd_ascii(u);
    }
}

/// `\b` reads only the tables' word characters.
proof fn lemma_boundary_words<U: CodeUnit>(
    a: crate::tables::Tables,
    b: crate::tables::Tables,
    s: Seq<U>,
    floor: int,
    utf: bool,
    pos: int,
    negated: bool,
)
    requires
        same_words(a, b),
    ensures
        boundary_spec(a, s, floor, utf, pos, negated) == boundary_spec(b, s, floor, utf, pos, negated),
{
    if let Some((c, _)) = boundary_char_before_spec(s, floor, utf, pos) {
        assert(word_spec(a, c) == word_spec(b, c));
    }
    if let Some((c, _)) = char_at_spec(s, utf, pos) {
        assert(word_spec(a, c) == word_spec(b, c));
    }
    if let Some(c) = split_unit_spec(s, floor, utf, pos) {
        assert(word_spec(a, c) == word_spec(b, c));
    }
}

/// The `RepeatOne` at `pc` of `p` is greedy.
pub(crate) open spec fn greedy_at<U>(p: Program<U>, pc: int) -> bool {
    0 <= pc < p.insts@.len() && (p.insts@[pc] matches Inst::RepeatOne { mode, .. } && mode == RepeatMode::Greedy)
}

/// The choice point `ch` stands in `[lo, hi]`, and a greedy repeat's
/// gives back no further than `lo`.
pub(crate) open spec fn choice_in<U>(p: Program<U>, ch: ChoiceC, lo: int, hi: int) -> bool {
    match ch {
        ChoiceC::At(x) => lo <= x.pos <= hi,
        ChoiceC::Rep(x, aux) => lo <= x.pos <= hi && (greedy_at(p, x.pc) ==> lo <= aux),
        // These programs push no group's mark (VS-group).
        ChoiceC::Mark(..) => false,
        ChoiceC::Verb(..) | ChoiceC::Rec(..) => false,
    }
}

/// Every choice point of `stack` is [`choice_in`].
pub(crate) open spec fn stack_in<U>(p: Program<U>, stack: Seq<ChoiceC>, lo: int, hi: int) -> bool {
    forall|i: int| 0 <= i < stack.len() ==> choice_in(p, #[trigger] stack[i], lo, hi)
}

/// A `RepeatOne`'s answer `r` from `c` goes on in `[lo, hi]`, and the
/// choice point it pushes is [`choice_in`].
pub(crate) open spec fn rep_ok<U>(p: Program<U>, c: Config, r: RepNext, lo: int, hi: int) -> bool {
    r matches RepNext::Go(e, ch) ==> lo <= e <= hi && (ch matches Some(x) ==> choice_in(p, lift(x, c), lo, hi))
}

/// `hi` is a wall of `p` in the view `v` from `lo`: no local item and no
/// backreference that starts in `[lo, hi]` ends past it.
pub(crate) open spec fn wall<U: CodeUnit>(p: Program<U>, v: AttemptView<U>, lo: int, hi: int) -> bool {
    &&& forall|k: int, x: int|
        #![trigger local_item_spec(p, v.s, x, p.insts@[k])]
        0 <= k < p.insts@.len() && local_item(p.insts@[k]) && lo <= x <= hi ==> (local_item_spec(p, v.s, x, p.insts@[k]) matches Some(
            e,
        ) ==> e <= hi)
    &&& forall|k: int, c: Config|
        #![trigger ref_next_c(p, v, c, p.insts@[k])]
        0 <= k < p.insts@.len() && lo <= c.pos <= hi ==> (ref_next_c(p, v, c, p.insts@[k]) matches Some(Some(e)) ==> e <= hi)
}

/// Every position the run of `prog` from `c` with the choice points
/// `stack` could stand at within `fuel` steps, on any path and after any
/// backtrack, is in `[lo, hi]`. A test (an anchor or a `\b`) is taken both
/// ways.
#[verifier::opaque]
pub(crate) open spec fn run_in<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
    fuel: nat,
    lo: int,
    hi: int,
) -> bool
    decreases fuel, 0nat,
{
    if fuel == 0 || !(0 <= c.pc < prog.insts@.len()) {
        true
    } else {
        let f = (fuel - 1) as nat;
        let inst = prog.insts@[c.pc];
        let pos = c.pos;
        &&& lo <= pos <= hi
        &&& match inst {
            Inst::Jump(t) => run_in(prog, v, moved(c, t as int, pos), stack, f, lo, hi),
            Inst::Split { first, second } => run_in(
                prog,
                v,
                moved(c, first as int, pos),
                stack.push(ChoiceC::At(moved(c, second as int, pos))),
                f,
                lo,
                hi,
            ),
            Inst::Fail | Inst::Match => back_in(prog, v, stack, f, lo, hi),
            Inst::Assert(_) | Inst::WordBoundary { .. } | Inst::UcpWordBoundary { .. } => run_in(
                prog,
                v,
                moved(c, c.pc + 1, pos),
                stack,
                f,
                lo,
                hi,
            ) && back_in(prog, v, stack, f, lo, hi),
            Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefWide { .. } | Inst::BackrefCaseless { .. } => match ref_next_c(prog, v, c, inst) {
                Some(Some(e)) => run_in(prog, v, moved(c, c.pc + 1, e), stack, f, lo, hi),
                _ => back_in(prog, v, stack, f, lo, hi),
            },
            Inst::RepeatOne { min, max, mode } => rep_in(
                prog,
                v,
                c,
                rep_start(prog, v.s, c.pc, pos, min, max, mode),
                stack,
                f,
                lo,
                hi,
            ),
            _ => if local_item(inst) {
                match local_item_spec(prog, v.s, pos, inst) {
                    Some(e) => run_in(prog, v, moved(c, c.pc + 1, e), stack, f, lo, hi),
                    None => back_in(prog, v, stack, f, lo, hi),
                }
            } else if state_inst(inst) {
                match state_step(inst, c) {
                    Some(n) => run_in(prog, v, n, stack, f, lo, hi),
                    None => true,
                }
            } else if look1_at(prog, c.pc) {
                // A one-step lookaround stays where it is.
                if look1_holds(prog, v, c.pc, pos) {
                    run_in(prog, v, moved(c, c.pc + 3, pos), stack, f, lo, hi)
                } else {
                    back_in(prog, v, stack, f, lo, hi)
                }
            } else {
                true
            },
        }
    }
}

/// [`run_in`] after backtracking.
#[verifier::opaque]
pub(crate) open spec fn back_in<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    stack: Seq<ChoiceC>,
    fuel: nat,
    lo: int,
    hi: int,
) -> bool
    decreases fuel, 1nat,
{
    stack.len() == 0 || match stack.last() {
        ChoiceC::At(x) => run_in(prog, v, x, stack.drop_last(), fuel, lo, hi),
        ChoiceC::Rep(x, aux) => fuel == 0 || rep_in(
            prog,
            v,
            x,
            rep_back(prog, v.s, x.pc, x.pos, aux),
            stack.drop_last(),
            (fuel - 1) as nat,
            lo,
            hi,
        ),
        ChoiceC::Mark(..) => false,
        ChoiceC::Verb(..) | ChoiceC::Rec(..) => false,
    }
}

/// [`run_in`] after the `RepeatOne` at `c.pc` answered `r`.
#[verifier::opaque]
pub(crate) open spec fn rep_in<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    c: Config,
    r: RepNext,
    stack: Seq<ChoiceC>,
    fuel: nat,
    lo: int,
    hi: int,
) -> bool
    decreases fuel, 2nat,
{
    match r {
        RepNext::Go(e, ch) => run_in(prog, v, moved(c, c.pc + 2, e), push_lift(stack, ch, c), fuel, lo, hi),
        RepNext::Fail => back_in(prog, v, stack, fuel, lo, hi),
        RepNext::Stuck => true,
    }
}

/// `\b` over tables whose word units below 0x80 are `\p{Xwd}`'s, where
/// the units it reads are ASCII characters, is ASCII's `\b`
/// (`btview::lemma_view_boundary`, in either mode and at any width).
pub(crate) proof fn lemma_boundary_ascii<U: CodeUnit>(
    t: crate::tables::Tables,
    s: Seq<U>,
    floor: int,
    utf: bool,
    pos: int,
    negated: bool,
)
    requires
        words_xwd(t),
        0 <= floor,
        0 <= pos,
        ascii_around(s, floor, pos),
    ensures
        boundary_spec(t, s, floor, utf, pos, negated) == (ascii_boundary(s, floor, pos) != negated),
{
    reveal(char_before_spec);
    reveal(boundary_char_before_spec);
    reveal(char_at_spec);
    reveal(split_unit_spec);
    if floor < pos {
        let u = s[pos - 1].spec_value();
        assert(word_spec(t, u) == prop_spec(xwd(), u));
        cg_pcre2_unicode::props::lemma_xwd_ascii(u);
    }
    if pos < s.len() {
        let u = s[pos].spec_value();
        assert(word_spec(t, u) == prop_spec(xwd(), u));
        cg_pcre2_unicode::props::lemma_xwd_ascii(u);
    }
}

/// A run of a local item over `q` is its run over `p` when the two
/// differ in their instructions alone.
proof fn lemma_take_same<U: CodeUnit>(p: Program<U>, q: Program<U>, s: Seq<U>, item: Inst, pos: int, want: nat)
    requires
        q == (Program { insts: q.insts, tables: q.tables, ..p }),
    ensures
        take_run(q, s, item, pos, want) == take_run(p, s, item, pos, want),
    decreases want,
{
    reveal_with_fuel(take_run, 1);
    if want > 0 {
        if let Some(e) = local_item_spec(p, s, pos, item) {
            lemma_take_same(p, q, s, item, e, (want - 1) as nat);
        }
    }
}

/// [`ascii_bs`] keeps every instruction but a UCP `\b`, which is not a
/// `RepeatOne` or a local item, and nor is the `\b` it becomes.
proof fn lemma_ascii_at<U>(p: Program<U>, q: Program<U>, k: int)
    requires
        ascii_bs(p, q),
        0 <= k < p.insts@.len(),
    ensures
        !(p.insts@[k] is UcpWordBoundary) ==> q.insts@[k] == p.insts@[k],
        p.insts@[k] matches Inst::UcpWordBoundary { negated } ==> q.insts@[k] == (Inst::WordBoundary { negated }),
        q.insts@[k] is RepeatOne == p.insts@[k] is RepeatOne,
        local_item(q.insts@[k]) == local_item(p.insts@[k]),
        !(p.insts@[k] is LiteralAlt),
        !(p.insts@[k] is BackrefWide),
        !(p.insts@[k] is AnyWide),
        !(p.insts@[k] is PropWide),
        !(p.insts@[k] is NlWide),
{
    assert(ascii_inst(p.insts@[k], q.insts@[k]));
}

/// A program with no group (VS-group) has, in [`ascii_bs`], an image with
/// none: a UCP `\b` is no part of a group, and is no local item as the
/// `\b` it becomes is not, so a one-step lookaround stays one.
proof fn lemma_ascii_no_group<U>(p: Program<U>, q: Program<U>)
    requires
        ascii_bs(p, q),
        no_group(p),
    ensures
        no_group(q),
{
    assert forall|k: int| 0 <= k < q.insts@.len() implies !(#[trigger] q.insts@[k] is AtomicStart) && !(
    q.insts@[k] is AtomicEnd) && !look_g_at(q, k) && !super::spec_napl::look_n_at(q, k)
        && !super::spec_vlb::look_v_at(q, k) && !super::spec_scs::scs_at(q, k) by {
        lemma_ascii_at(p, q, k);
        assert(!(p.insts@[k] is AtomicStart) && !(p.insts@[k] is AtomicEnd) && !look_g_at(p, k)
            && !super::spec_napl::look_n_at(p, k) && !super::spec_vlb::look_v_at(p, k)
            && !super::spec_scs::scs_at(p, k));
        // VS-scs: nor a scan_substring, as a lookaround is kept.
        if super::spec_scs::scs_at(q, k) {
            assert(q.insts@[k] == p.insts@[k]);
            if let Inst::LookStart { end, .. } = q.insts@[k] {
                lemma_ascii_at(p, q, end as int);
            }
            assert(super::spec_scs::scs_at(p, k));
        }
        // VS-napl: nor a non-atomic lookaround, as a lookaround is kept.
        if look_g_at(q, k) || super::spec_napl::look_n_at(q, k) || super::spec_vlb::look_v_at(q, k) {
            assert(q.insts@[k] == p.insts@[k]);
            if let Inst::LookStart { end, .. } = q.insts@[k] {
                lemma_ascii_at(p, q, end as int);
            }
            if k + 2 < q.insts@.len() {
                lemma_ascii_at(p, q, k + 1);
                lemma_ascii_at(p, q, k + 2);
            }
            assert(look1_at(q, k) == look1_at(p, k));
            reveal(crate::vm::spec_lbu::behind_ok);
            assert(look_g_at(p, k) || super::spec_napl::look_n_at(p, k) || super::spec_vlb::look_v_at(p, k));
        }
    }
}

/// A `RepeatOne`'s first step over `q` is its step over `p`.
proof fn lemma_rep_start_same<U: CodeUnit>(
    p: Program<U>,
    q: Program<U>,
    s: Seq<U>,
    pc: int,
    pos: int,
    min: u32,
    max: u32,
    mode: RepeatMode,
)
    requires
        ascii_bs(p, q),
    ensures
        rep_local(q, pc) == rep_local(p, pc),
        rep_start(q, s, pc, pos, min, max, mode) == rep_start(p, s, pc, pos, min, max, mode),
{
    lemma_rep_local_is(p, pc);
    lemma_rep_local_is(q, pc);
    if 0 <= pc && pc + 1 < p.insts@.len() {
        lemma_ascii_at(p, q, pc);
        lemma_ascii_at(p, q, pc + 1);
    }
    if rep_local(p, pc) {
        let item = p.insts@[pc + 1];
        reveal(rep_quick_fail);
        reveal(any_unit_spec);
        lemma_take_same(p, q, s, item, pos, rep_want(min, max, mode));
        lemma_take_same(p, q, s, item, pos, min as nat);
    }
}

/// Backtracking onto a `RepeatOne`'s choice point over `q` steps as over
/// `p`.
proof fn lemma_rep_back_same<U: CodeUnit>(p: Program<U>, q: Program<U>, s: Seq<U>, pc: int, pos: int, aux: int)
    requires
        ascii_bs(p, q),
    ensures
        rep_back(q, s, pc, pos, aux) == rep_back(p, s, pc, pos, aux),
{
    lemma_rep_local_is(p, pc);
    lemma_rep_local_is(q, pc);
    if 0 <= pc && pc + 1 < p.insts@.len() {
        lemma_ascii_at(p, q, pc);
        lemma_ascii_at(p, q, pc + 1);
    }
}

/// Step 3, the substitution (UB1): where every position the run of `p`
/// from `c` could stand at is in `[lo, hi]` ([`run_in`]) and `\b` reads
/// ASCII characters at each position there, it answers as the run of
/// `q`, `p` with each UCP `\b` as ASCII's ([`ascii_bs`]).
pub(crate) proof fn lemma_run_ascii<U: CodeUnit>(
    p: Program<U>,
    q: Program<U>,
    v: AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
    fuel: nat,
    lo: int,
    hi: int,
)
    requires
        ascii_bs(p, q),
        no_group(p),
        0 <= v.floor,
        0 <= lo,
        forall|i: int| lo <= i <= hi ==> #[trigger] ascii_around(v.s, v.floor, i),
        run_in(p, v, c, stack, fuel, lo, hi),
    ensures
        vm_run_c(p, v, c, stack, fuel) == vm_run_c(q, v, c, stack, fuel),
    decreases fuel, 0nat,
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
    reveal_with_fuel(run_in, 1);
    reveal_with_fuel(back_in, 1);
    reveal_with_fuel(rep_in, 1);
    if fuel == 0 || !(0 <= c.pc < p.insts@.len()) {
    } else {
        let f = (fuel - 1) as nat;
        let inst = p.insts@[c.pc];
        let pos = c.pos;
        lemma_ascii_at(p, q, c.pc);
        match inst {
            Inst::Jump(t) => {
                lemma_run_ascii(p, q, v, moved(c, t as int, pos), stack, f, lo, hi);
            },
            Inst::Split { first, second } => {
                lemma_run_ascii(p, q, v, moved(c, first as int, pos), stack.push(ChoiceC::At(moved(c, second as int, pos))), f, lo, hi);
            },
            Inst::Fail => {
                lemma_back_ascii(p, q, v, stack, f, lo, hi);
            },
            Inst::Match => {
                lemma_back_ascii(p, q, v, stack, f, lo, hi);
            },
            Inst::Assert(_) => {
                lemma_run_ascii(p, q, v, moved(c, c.pc + 1, pos), stack, f, lo, hi);
                lemma_back_ascii(p, q, v, stack, f, lo, hi);
            },
            Inst::WordBoundary { negated } => {
                assert(same_words(p.tables, q.tables));
                lemma_boundary_words(p.tables, q.tables, v.s, v.floor, p.utf, pos, negated);
                lemma_run_ascii(p, q, v, moved(c, c.pc + 1, pos), stack, f, lo, hi);
                lemma_back_ascii(p, q, v, stack, f, lo, hi);
            },
            Inst::UcpWordBoundary { negated } => {
                assert(ascii_around(v.s, v.floor, pos));
                lemma_ucp_ascii(v.s, v.floor, p.utf, pos, negated);
                lemma_boundary_ascii(q.tables, v.s, v.floor, p.utf, pos, negated);
                lemma_run_ascii(p, q, v, moved(c, c.pc + 1, pos), stack, f, lo, hi);
                lemma_back_ascii(p, q, v, stack, f, lo, hi);
            },
            Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefWide { .. } | Inst::BackrefCaseless { .. } => {
                lemma_ref_same(p, q, v, c, c.pc);
                match ref_next_c(p, v, c, inst) {
                    Some(Some(e)) => {
                        lemma_run_ascii(p, q, v, moved(c, c.pc + 1, e), stack, f, lo, hi);
                    },
                    _ => {
                        lemma_back_ascii(p, q, v, stack, f, lo, hi);
                    },
                }
            },
            Inst::RepeatOne { min, max, mode } => {
                lemma_rep_start_same(p, q, v.s, c.pc, pos, min, max, mode);
                lemma_rep_ascii(p, q, v, c, rep_start(p, v.s, c.pc, pos, min, max, mode), stack, f, lo, hi);
            },
            // BT-wide, VS-wany, VS-propw: none in `p` ([`ascii_inst`]).
            Inst::LiteralAlt { .. } | Inst::AnyWide { .. } | Inst::PropWide { .. } => {},
            // VS-nlw: none in `p` ([`ascii_inst`]).
            Inst::NlWide => {},
            _ => {
                if local_item(inst) {
                    match local_item_spec(p, v.s, pos, inst) {
                        Some(e) => {
                            lemma_run_ascii(p, q, v, moved(c, c.pc + 1, e), stack, f, lo, hi);
                        },
                        None => {
                            lemma_back_ascii(p, q, v, stack, f, lo, hi);
                        },
                    }
                } else if state_inst(inst) {
                    if let Some(n) = state_step(inst, c) {
                        lemma_run_ascii(p, q, v, n, stack, f, lo, hi);
                    }
                } else {
                    // A one-step lookaround's body and end are the same in
                    // `q`, so it is one there too, and answers the same.
                    if c.pc + 2 < p.insts@.len() {
                        lemma_ascii_at(p, q, c.pc + 1);
                        lemma_ascii_at(p, q, c.pc + 2);
                    }
                    if look1_at(p, c.pc) {
                        if look1_holds(p, v, c.pc, pos) {
                            lemma_run_ascii(p, q, v, moved(c, c.pc + 3, pos), stack, f, lo, hi);
                        } else {
                            lemma_back_ascii(p, q, v, stack, f, lo, hi);
                        }
                    } else {
                        // No group steps in either (VS-group).
                        lemma_ascii_no_group(p, q);
                        lemma_no_group_stuck(p, v, c, stack);
                        lemma_no_group_stuck(q, v, c, stack);
                    }
                }
            },
        }
    }
}

/// [`lemma_run_ascii`] after backtracking.
pub(crate) proof fn lemma_back_ascii<U: CodeUnit>(
    p: Program<U>,
    q: Program<U>,
    v: AttemptView<U>,
    stack: Seq<ChoiceC>,
    fuel: nat,
    lo: int,
    hi: int,
)
    requires
        ascii_bs(p, q),
        no_group(p),
        0 <= v.floor,
        0 <= lo,
        forall|i: int| lo <= i <= hi ==> #[trigger] ascii_around(v.s, v.floor, i),
        back_in(p, v, stack, fuel, lo, hi),
    ensures
        vm_back_c(p, v, stack, fuel) == vm_back_c(q, v, stack, fuel),
    decreases fuel, 1nat,
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
    reveal_with_fuel(run_in, 1);
    reveal_with_fuel(back_in, 1);
    reveal_with_fuel(rep_in, 1);
    if stack.len() > 0 {
        match stack.last() {
            ChoiceC::At(x) => {
                lemma_run_ascii(p, q, v, x, stack.drop_last(), fuel, lo, hi);
            },
            ChoiceC::Rep(x, aux) => {
                if fuel > 0 {
                    lemma_rep_back_same(p, q, v.s, x.pc, x.pos, aux);
                    lemma_rep_ascii(p, q, v, x, rep_back(p, v.s, x.pc, x.pos, aux), stack.drop_last(), (fuel - 1) as nat, lo, hi);
                }
            },
            ChoiceC::Mark(..) => {},
            ChoiceC::Verb(..) | ChoiceC::Rec(..) => {},
        }
    }
}

/// [`lemma_run_ascii`] after a `RepeatOne`'s answer.
pub(crate) proof fn lemma_rep_ascii<U: CodeUnit>(
    p: Program<U>,
    q: Program<U>,
    v: AttemptView<U>,
    c: Config,
    r: RepNext,
    stack: Seq<ChoiceC>,
    fuel: nat,
    lo: int,
    hi: int,
)
    requires
        ascii_bs(p, q),
        no_group(p),
        0 <= v.floor,
        0 <= lo,
        forall|i: int| lo <= i <= hi ==> #[trigger] ascii_around(v.s, v.floor, i),
        rep_in(p, v, c, r, stack, fuel, lo, hi),
    ensures
        vm_rep_c(p, v, c, r, stack, fuel) == vm_rep_c(q, v, c, r, stack, fuel),
    decreases fuel, 2nat,
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
    reveal_with_fuel(run_in, 1);
    reveal_with_fuel(back_in, 1);
    reveal_with_fuel(rep_in, 1);
    match r {
        RepNext::Go(e, ch) => {
            lemma_run_ascii(p, q, v, moved(c, c.pc + 2, e), push_lift(stack, ch, c), fuel, lo, hi);
        },
        RepNext::Fail => {
            lemma_back_ascii(p, q, v, stack, fuel, lo, hi);
        },
        RepNext::Stuck => {},
    }
}

/// A local item that matches ends at or past where it started.
proof fn lemma_local_ge<U: CodeUnit>(p: Program<U>, s: Seq<U>, pos: int, inst: Inst)
    requires
        local_item(inst),
    ensures
        local_item_spec(p, s, pos, inst) matches Some(e) ==> pos <= e,
{
    if !(inst is Literal) {
        assert(moves(p, inst));
        lemma_item_moves(p, s, pos, inst);
    }
}

/// Pushing a choice point that is [`choice_in`] keeps the stack
/// [`stack_in`].
proof fn lemma_stack_in_push<U>(p: Program<U>, stack: Seq<ChoiceC>, ch: ChoiceC, lo: int, hi: int)
    requires
        stack_in(p, stack, lo, hi),
        choice_in(p, ch, lo, hi),
    ensures
        stack_in(p, stack.push(ch), lo, hi),
{
    let st = stack.push(ch);
    assert forall|i: int| 0 <= i < st.len() implies choice_in(p, #[trigger] st[i], lo, hi) by {
        if i < stack.len() {
            assert(st[i] == stack[i]);
        }
    }
}

/// A [`stack_in`] stack's last choice point is [`choice_in`], and the
/// stack without it is [`stack_in`].
proof fn lemma_stack_in_last<U>(p: Program<U>, stack: Seq<ChoiceC>, lo: int, hi: int)
    requires
        stack_in(p, stack, lo, hi),
        stack.len() > 0,
    ensures
        choice_in(p, stack.last(), lo, hi),
        stack_in(p, stack.drop_last(), lo, hi),
{
    let d = stack.drop_last();
    assert forall|i: int| 0 <= i < d.len() implies choice_in(p, #[trigger] d[i], lo, hi) by {
        assert(d[i] == stack[i]);
    }
    assert(choice_in(p, stack[stack.len() - 1], lo, hi));
}

/// A `RepeatOne`'s run of its item from a position at or before a wall
/// ends by it.
proof fn lemma_take_wall<U: CodeUnit>(p: Program<U>, v: AttemptView<U>, k: int, pos: int, want: nat, lo: int, hi: int)
    requires
        0 <= k < p.insts@.len(),
        local_item(p.insts@[k]),
        lo <= pos <= hi,
        wall(p, v, lo, hi),
    ensures
        take_run(p, v.s, p.insts@[k], pos, want).1 <= hi,
    decreases want,
{
    reveal_with_fuel(take_run, 1);
    if want > 0 {
        if let Some(e) = local_item_spec(p, v.s, pos, p.insts@[k]) {
            lemma_local_ge(p, v.s, pos, p.insts@[k]);
            lemma_take_wall(p, v, k, e, (want - 1) as nat, lo, hi);
        }
    }
}

/// A `RepeatOne`'s first step from `c`, in `[lo, hi]` before a wall
/// `hi`, is [`rep_ok`]: its run ends in `[c.pos, hi]`, and a greedy
/// repeat's choice point gives back to where its minimum ended, at or past
/// `c.pos`.
proof fn lemma_rep_start_in<U: CodeUnit>(
    p: Program<U>,
    v: AttemptView<U>,
    c: Config,
    min: u32,
    max: u32,
    mode: RepeatMode,
    lo: int,
    hi: int,
)
    requires
        0 <= c.pc < p.insts@.len(),
        p.insts@[c.pc] == (Inst::RepeatOne { min, max, mode }),
        0 <= lo <= c.pos <= hi,
        wall(p, v, lo, hi),
    ensures
        rep_ok(p, c, rep_start(p, v.s, c.pc, c.pos, min, max, mode), lo, hi),
{
    lemma_rep_local_is(p, c.pc);
    if rep_local(p, c.pc) {
        let item = p.insts@[c.pc + 1];
        lemma_rep_local_moves(p, c.pc);
        let want = rep_want(min, max, mode);
        lemma_take_bounds(p, v.s, item, c.pos, want);
        lemma_take_bounds(p, v.s, item, c.pos, min as nat);
        lemma_take_wall(p, v, c.pc + 1, c.pos, want, lo, hi);
    }
}

/// Backtracking onto a `RepeatOne`'s choice point that is [`choice_in`]
/// before a wall `hi` is [`rep_ok`]: a greedy repeat gives back to at
/// least its floor, at or past `lo`, and a lazy one's next item ends by
/// `hi`.
proof fn lemma_rep_back_in<U: CodeUnit>(p: Program<U>, v: AttemptView<U>, x: Config, aux: int, lo: int, hi: int)
    requires
        choice_in(p, ChoiceC::Rep(x, aux), lo, hi),
        0 <= lo,
        wall(p, v, lo, hi),
    ensures
        rep_ok(p, x, rep_back(p, v.s, x.pc, x.pos, aux), lo, hi),
{
    lemma_rep_local_is(p, x.pc);
    if rep_local(p, x.pc) {
        let item = p.insts@[x.pc + 1];
        lemma_rep_local_moves(p, x.pc);
        if x.pos >= 1 {
            lemma_back_char_le(v.s, x.pos - 1, aux);
        }
        lemma_item_moves(p, v.s, x.pos, item);
        assert(local_item(p.insts@[x.pc + 1]));
        if let Some(e) = local_item_spec(p, v.s, x.pos, p.insts@[x.pc + 1]) {
            assert(e <= hi);
        }
    }
}

/// The bounds (UB1, steps 3 and 4): from a configuration in `[lo, hi]`
/// whose choice points are ([`stack_in`]), every position the run could
/// stand at is in `[lo, hi]` ([`run_in`]) where `hi` is a [`wall`]. It
/// never moves below `lo`: items and backreferences move forward, a test
/// or a state item stays, and a greedy repeat gives back no further than
/// where its minimum ended. It never moves past `hi`, where nothing that
/// starts by it ends past it.
pub(crate) proof fn lemma_run_in<U: CodeUnit>(
    p: Program<U>,
    v: AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
    fuel: nat,
    lo: int,
    hi: int,
)
    requires
        0 <= lo <= c.pos <= hi <= v.s.len(),
        stack_in(p, stack, lo, hi),
        wall(p, v, lo, hi),
    ensures
        run_in(p, v, c, stack, fuel, lo, hi),
    decreases fuel, 0nat,
{
    reveal_with_fuel(run_in, 1);
    reveal_with_fuel(back_in, 1);
    reveal_with_fuel(rep_in, 1);
    if fuel == 0 || !(0 <= c.pc < p.insts@.len()) {
    } else {
        let f = (fuel - 1) as nat;
        let inst = p.insts@[c.pc];
        let pos = c.pos;
        match inst {
            Inst::Jump(t) => {
                lemma_run_in(p, v, moved(c, t as int, pos), stack, f, lo, hi);
            },
            Inst::Split { first, second } => {
                let ch = ChoiceC::At(moved(c, second as int, pos));
                lemma_stack_in_push(p, stack, ch, lo, hi);
                lemma_run_in(p, v, moved(c, first as int, pos), stack.push(ch), f, lo, hi);
            },
            Inst::Fail | Inst::Match => {
                lemma_back_in(p, v, stack, f, lo, hi);
            },
            Inst::Assert(_) | Inst::WordBoundary { .. } | Inst::UcpWordBoundary { .. } => {
                lemma_run_in(p, v, moved(c, c.pc + 1, pos), stack, f, lo, hi);
                lemma_back_in(p, v, stack, f, lo, hi);
            },
            Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefWide { .. } | Inst::BackrefCaseless { .. } => {
                lemma_ref_next_c(p, v, c, inst);
                match ref_next_c(p, v, c, inst) {
                    Some(Some(e)) => {
                        assert(e <= hi);
                        lemma_run_in(p, v, moved(c, c.pc + 1, e), stack, f, lo, hi);
                    },
                    _ => {
                        lemma_back_in(p, v, stack, f, lo, hi);
                    },
                }
            },
            Inst::RepeatOne { min, max, mode } => {
                lemma_rep_start_in(p, v, c, min, max, mode, lo, hi);
                lemma_rep_in(p, v, c, rep_start(p, v.s, c.pc, pos, min, max, mode), stack, f, lo, hi);
            },
            _ => {
                if local_item(inst) {
                    lemma_local_ge(p, v.s, pos, inst);
                    match local_item_spec(p, v.s, pos, inst) {
                        Some(e) => {
                            assert(e <= hi);
                            lemma_run_in(p, v, moved(c, c.pc + 1, e), stack, f, lo, hi);
                        },
                        None => {
                            lemma_back_in(p, v, stack, f, lo, hi);
                        },
                    }
                } else if state_inst(inst) {
                    if let Some(n) = state_step(inst, c) {
                        lemma_state_step_shape(inst, c);
                        lemma_run_in(p, v, n, stack, f, lo, hi);
                    }
                } else if look1_at(p, c.pc) {
                    if look1_holds(p, v, c.pc, pos) {
                        lemma_run_in(p, v, moved(c, c.pc + 3, pos), stack, f, lo, hi);
                    } else {
                        lemma_back_in(p, v, stack, f, lo, hi);
                    }
                }
            },
        }
    }
}

/// [`lemma_run_in`] after backtracking.
pub(crate) proof fn lemma_back_in<U: CodeUnit>(
    p: Program<U>,
    v: AttemptView<U>,
    stack: Seq<ChoiceC>,
    fuel: nat,
    lo: int,
    hi: int,
)
    requires
        0 <= lo,
        hi <= v.s.len(),
        stack_in(p, stack, lo, hi),
        wall(p, v, lo, hi),
    ensures
        back_in(p, v, stack, fuel, lo, hi),
    decreases fuel, 1nat,
{
    reveal_with_fuel(run_in, 1);
    reveal_with_fuel(back_in, 1);
    reveal_with_fuel(rep_in, 1);
    if stack.len() > 0 {
        lemma_stack_in_last(p, stack, lo, hi);
        match stack.last() {
            ChoiceC::At(x) => {
                lemma_run_in(p, v, x, stack.drop_last(), fuel, lo, hi);
            },
            ChoiceC::Rep(x, aux) => {
                if fuel > 0 {
                    lemma_rep_back_in(p, v, x, aux, lo, hi);
                    lemma_rep_in(p, v, x, rep_back(p, v.s, x.pc, x.pos, aux), stack.drop_last(), (fuel - 1) as nat, lo, hi);
                }
            },
            ChoiceC::Mark(..) => {},
            ChoiceC::Verb(..) | ChoiceC::Rec(..) => {},
        }
    }
}

/// [`lemma_run_in`] after a `RepeatOne`'s answer that is [`rep_ok`].
pub(crate) proof fn lemma_rep_in<U: CodeUnit>(
    p: Program<U>,
    v: AttemptView<U>,
    c: Config,
    r: RepNext,
    stack: Seq<ChoiceC>,
    fuel: nat,
    lo: int,
    hi: int,
)
    requires
        0 <= lo,
        hi <= v.s.len(),
        rep_ok(p, c, r, lo, hi),
        stack_in(p, stack, lo, hi),
        wall(p, v, lo, hi),
    ensures
        rep_in(p, v, c, r, stack, fuel, lo, hi),
    decreases fuel, 2nat,
{
    reveal_with_fuel(run_in, 1);
    reveal_with_fuel(back_in, 1);
    reveal_with_fuel(rep_in, 1);
    match r {
        RepNext::Go(e, ch) => {
            if let Some(x) = ch {
                lemma_stack_in_push(p, stack, lift(x, c), lo, hi);
            }
            lemma_run_in(p, v, moved(c, c.pc + 2, e), push_lift(stack, ch, c), fuel, lo, hi);
        },
        RepNext::Fail => {
            lemma_back_in(p, v, stack, fuel, lo, hi);
        },
        RepNext::Stuck => {},
    }
}

/// `across_char_spec` stops by the window's end from a position by it.
proof fn lemma_across_le<U: CodeUnit>(s: Seq<U>, q: int)
    requires
        q <= s.len(),
    ensures
        across_char_spec(s, q) <= s.len(),
    decreases s.len() - q,
{
    if 0 <= q < s.len() && s[q].spec_continuation() && U::WIDTH == cg_pcre2_syntax::Width::W8 {
        lemma_across_le(s, q + 1);
    }
}

/// A local item that matches ends inside the window.
proof fn lemma_item_within<U: CodeUnit>(p: Program<U>, s: Seq<U>, pos: int, inst: Inst)
    requires
        local_item(inst),
    ensures
        local_item_spec(p, s, pos, inst) matches Some(e) ==> e <= s.len(),
{
    reveal(literal_spec);
    lemma_char_len(s, p.utf, pos);
    // VS-propw: a `PropWide` reads as in UTF mode.
    lemma_char_len(s, true, pos);
    if 0 <= pos < s.len() {
        lemma_across_le(s, pos + 1);
    }
}

/// The window's end is a [`wall`], from any `lo` at or past 0: every item
/// and backreference that matches ends inside the window.
pub(crate) proof fn lemma_wall_end<U: CodeUnit>(p: Program<U>, v: AttemptView<U>, lo: int)
    requires
        0 <= lo,
    ensures
        wall(p, v, lo, v.s.len() as int),
{
    let hi = v.s.len() as int;
    assert forall|k: int, x: int|
        #![trigger local_item_spec(p, v.s, x, p.insts@[k])]
        0 <= k < p.insts@.len() && local_item(p.insts@[k]) && lo <= x <= hi implies (local_item_spec(p, v.s, x, p.insts@[k]) matches Some(
            e,
        ) ==> e <= hi) by {
        lemma_item_within(p, v.s, x, p.insts@[k]);
    }
    assert forall|k: int, c: Config|
        #![trigger ref_next_c(p, v, c, p.insts@[k])]
        0 <= k < p.insts@.len() && lo <= c.pos <= hi implies (ref_next_c(p, v, c, p.insts@[k]) matches Some(Some(e)) ==> e <= hi) by {
        lemma_ref_next_c(p, v, c, p.insts@[k]);
    }
}

/// The attempt-level fact (UB1): where `\b` reads ASCII characters at
/// every position from the attempt's start `at` to a wall `hi`, the
/// state model's attempt over `p` at `at` answers as over `q`, `p` with
/// each UCP `\b` as ASCII's ([`ascii_bs`]). With `hi` the window's end
/// ([`lemma_wall_end`]) that asks for ASCII from `at - 1` to the end; with
/// a nearer wall, only up to it.
pub(crate) proof fn lemma_answer_ascii<U: CodeUnit>(p: Program<U>, q: Program<U>, v: AttemptView<U>, at: int, hi: int)
    requires
        ascii_bs(p, q),
        no_group(p),
        0 <= v.floor,
        0 <= at <= hi,
        forall|i: int| at <= i <= hi ==> #[trigger] ascii_around(v.s, v.floor, i),
        wall(p, v, at, hi),
    ensures
        answer_c(p, v, at) == answer_c(q, v, at),
{
    let c0 = start_config(p, at);
    assert(start_config(q, at) == c0);
    assert(ascii_around(v.s, v.floor, hi));
    let e = Seq::<ChoiceC>::empty();
    assert forall|n: nat| #[trigger] vm_run_c(p, v, c0, e, n) == vm_run_c(q, v, c0, e, n) by {
        lemma_run_in(p, v, c0, e, n, at, hi);
        lemma_run_ascii(p, q, v, c0, e, n, at, hi);
    }
    if exists|n: nat| #[trigger] vm_run_c(p, v, c0, e, n) is Some {
        let n1 = choose|n: nat| #[trigger] vm_run_c(p, v, c0, e, n) is Some;
        assert(vm_run_c(q, v, c0, e, n1) is Some);
        let n2 = choose|n: nat| #[trigger] vm_run_c(q, v, c0, e, n) is Some;
        if n1 <= n2 {
            lemma_run_c_fuel(q, v, c0, e, n1, n2);
        } else {
            lemma_run_c_fuel(q, v, c0, e, n2, n1);
        }
    } else {
        assert forall|n: nat| !(#[trigger] vm_run_c(q, v, c0, e, n) is Some) by {
            assert(vm_run_c(p, v, c0, e, n) == vm_run_c(q, v, c0, e, n));
        }
    }
}

/// The units of `s`, of any width, are the bytes `b`: the subject a
/// byte-wise check (`linear::seam_at`) reads, for a program over `U`.
/// For `u8`, `b` is `s`.
pub(crate) open spec fn bytes_of<U: CodeUnit>(s: Seq<U>, b: Seq<u8>) -> bool {
    &&& b.len() == s.len()
    &&& forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i].spec_value() == b[i] as u32
}

/// A unit of value `x` is in the bitmap `reach`: below 0x80 and its bit
/// set (`linear::consumable`, over a unit's value).
pub(crate) open spec fn reach_has(reach: [u8; 16], x: u32) -> bool {
    x < 0x80 && consumable(reach, x as u8)
}

/// The item half of [`reach_covers`]: the bitmap `reach` covers every
/// ASCII unit of `s` that an item of `p` starting in `[lo, hi]` consumes
/// (`linear::provenance::lemma_items_covered` proves it from the
/// compiler's item provenance and each node's `reach_holds`).
pub(crate) open spec fn items_covered<U: CodeUnit>(p: Program<U>, v: AttemptView<U>, reach: [u8; 16], lo: int, hi: int) -> bool {
    forall|k: int, x: int, j: int|
        #![trigger local_item_spec(p, v.s, x, p.insts@[k]), v.s[j]]
        0 <= k < p.insts@.len() && local_item(p.insts@[k]) && lo <= x <= hi && x <= j < v.s.len() && v.s[j].spec_value()
            < 0x80 && (local_item_spec(p, v.s, x, p.insts@[k]) matches Some(e) && j < e) ==> reach_has(reach, v.s[j].spec_value())
}

/// The bitmap `reach` covers every ASCII unit of `s` that an item or a
/// backreference of `p` starting in `[lo, hi]` consumes
/// (`Facts::ascii_reach`'s claim, over the program the pattern's VM runs,
/// in the window `seam_at` reads: `linear::provenance::lemma_linked_covers`).
pub(crate) open spec fn reach_covers<U: CodeUnit>(p: Program<U>, v: AttemptView<U>, reach: [u8; 16], lo: int, hi: int) -> bool {
    &&& items_covered(p, v, reach, lo, hi)
    &&& forall|k: int, c: Config, j: int|
        #![trigger ref_next_c(p, v, c, p.insts@[k]), v.s[j]]
        0 <= k < p.insts@.len() && lo <= c.pos <= hi && c.pos <= j < v.s.len() && v.s[j].spec_value() < 0x80 && (ref_next_c(
            p,
            v,
            c,
            p.insts@[k],
        ) matches Some(Some(e)) && j < e) ==> reach_has(reach, v.s[j].spec_value())
}

/// Where the bytes `b` of `s` are ASCII at `i`, so is `s`, as a character
/// by itself.
proof fn lemma_byte_ascii<U: CodeUnit>(s: Seq<U>, b: Seq<u8>, i: int)
    requires
        bytes_of(s, b),
        0 <= i < s.len(),
        b[i] < 0x80,
    ensures
        s[i].spec_value() < 0x80,
        s[i].spec_single(),
{
    U::lemma_unit_ascii(s[i]);
}

/// Step 4 (UB1): for a UCP `\b` that is not the pattern's first item,
/// where `seam_at` holds at `at` and `reach` covers what `p` consumes
/// from `at` to the stop `seam_at` names (an ASCII unit no item consumes,
/// or the subject's end), that stop is a wall, `\b` reads ASCII from `at`
/// to it, and so the state model's attempt at `at` over its program `p`
/// answers as over `q`, `p` with each UCP `\b` as ASCII's. `p` is over
/// units of any width whose values are the bytes `b` `seam_at` reads
/// ([`bytes_of`]).
pub(crate) proof fn lemma_seam_answer<U: CodeUnit>(
    linear: &Linear,
    p: Program<U>,
    q: Program<U>,
    v: AttemptView<U>,
    b: Seq<u8>,
    at: int,
    reach: [u8; 16],
)
    requires
        linear.spec_facts().ascii_only,
        linear.spec_facts().ascii_reach == Some(reach),
        bytes_of(v.s, b),
        seam_at(linear, b, at),
        forall|stop: int| #[trigger] reach_stop(reach, b, at, stop) ==> reach_covers(p, v, reach, at, stop),
        ascii_bs(p, q),
        no_group(p),
        0 <= v.floor,
        0 <= at,
    ensures
        answer_c(p, v, at) == answer_c(q, v, at),
{
    let s = v.s;
    let stop = choose|stop: int| reach_stop(reach, b, at, stop);
    assert(reach_stop(reach, b, at, stop));
    assert(reach_covers(p, v, reach, at, stop));
    assert forall|i: int| at <= i <= stop implies #[trigger] ascii_around(s, v.floor, i) by {
        if v.floor < i {
            if i - 1 >= at {
                assert(b[i - 1] < 0x80);
            } else {
                assert(at - 1 <= i - 1 <= at && 0 <= i - 1 < b.len());
            }
            lemma_byte_ascii(s, b, i - 1);
        }
        if i < s.len() {
            if i < stop {
                assert(b[i] < 0x80);
            }
            lemma_byte_ascii(s, b, i);
        }
    }
    lemma_wall_end(p, v, at);
    // The unit at the stop, if any, is ASCII and not in the bitmap.
    if stop < s.len() {
        assert(s[stop].spec_value() == b[stop] as u32);
        assert(b[stop] as u32 as u8 == b[stop]);
        assert(!reach_has(reach, s[stop].spec_value()));
    }
    assert forall|k: int, x: int|
        #![trigger local_item_spec(p, s, x, p.insts@[k])]
        0 <= k < p.insts@.len() && local_item(p.insts@[k]) && at <= x <= stop implies (local_item_spec(p, s, x, p.insts@[k]) matches Some(
            e,
        ) ==> e <= stop) by {
        if let Some(e) = local_item_spec(p, s, x, p.insts@[k]) {
            assert(e <= s.len());
            if e > stop {
                assert(s[stop] == s[stop]);
            }
        }
    }
    assert forall|k: int, c: Config|
        #![trigger ref_next_c(p, v, c, p.insts@[k])]
        0 <= k < p.insts@.len() && at <= c.pos <= stop implies (ref_next_c(p, v, c, p.insts@[k]) matches Some(Some(e)) ==> e
        <= stop) by {
        if let Some(Some(e)) = ref_next_c(p, v, c, p.insts@[k]) {
            assert(e <= s.len());
            if e > stop {
                assert(s[stop] == s[stop]);
            }
        }
    }
    assert(wall(p, v, at, stop));
    lemma_answer_ascii(p, q, v, at, stop);
}

/// The shape of a program whose only UCP `\b` is its first item (UB1 item
/// 6): every UCP `\b` is the entry instruction, and no instruction moves
/// to the entry (`verify::inst_next`). So every path from the attempt's
/// entry to a UCP `\b` is empty, passing no item, backreference or move,
/// and no path comes back to it: the run decides it at the attempt's
/// start alone.
pub(crate) open spec fn lead_shape<U>(p: Program<U>) -> bool {
    &&& forall|k: int| 0 <= k < p.insts@.len() && #[trigger] p.insts@[k] is UcpWordBoundary ==> k == 0
    &&& forall|k: int| 0 <= k < p.insts@.len() ==> !inst_next(#[trigger] p.insts@[k], k, 0)
}

/// The choice point `ch` resumes at the entry only at `at`; a repeat's
/// resumes past its `RepeatOne`, so past the entry.
pub(crate) open spec fn lead_choice(ch: ChoiceC, at: int) -> bool {
    match ch {
        ChoiceC::At(x) => x.pc == 0 ==> x.pos == at,
        ChoiceC::Rep(x, _) => 0 <= x.pc,
        // These programs push no group's mark (VS-group).
        ChoiceC::Mark(..) => false,
        ChoiceC::Verb(..) | ChoiceC::Rec(..) => false,
    }
}

/// Every choice point of `stack` is [`lead_choice`].
pub(crate) open spec fn lead_stack(stack: Seq<ChoiceC>, at: int) -> bool {
    forall|i: int| 0 <= i < stack.len() ==> lead_choice(#[trigger] stack[i], at)
}

/// A `RepeatOne`'s answer `r` at `pc` pushes only a choice point of the
/// repeat at `pc`.
pub(crate) open spec fn rep_pushes(r: RepNext, pc: int) -> bool {
    r matches RepNext::Go(_, Some(ch)) ==> (ch matches Choice::Rep(x, _, _) && x == pc)
}

/// A `RepeatOne`'s first step and backtracking onto its choice point push
/// only its own choice point.
proof fn lemma_rep_pushes<U: CodeUnit>(
    p: Program<U>,
    s: Seq<U>,
    pc: int,
    pos: int,
    aux: int,
    min: u32,
    max: u32,
    mode: RepeatMode,
)
    ensures
        rep_pushes(rep_start(p, s, pc, pos, min, max, mode), pc),
        rep_pushes(rep_back(p, s, pc, pos, aux), pc),
{
}

/// Pushing a [`lead_choice`] keeps the stack [`lead_stack`].
proof fn lemma_lead_push(stack: Seq<ChoiceC>, ch: ChoiceC, at: int)
    requires
        lead_stack(stack, at),
        lead_choice(ch, at),
    ensures
        lead_stack(stack.push(ch), at),
{
    let st = stack.push(ch);
    assert forall|i: int| 0 <= i < st.len() implies lead_choice(#[trigger] st[i], at) by {
        if i < stack.len() {
            assert(st[i] == stack[i]);
        }
    }
}

/// A [`lead_stack`] stack's last choice point is [`lead_choice`], and the
/// stack without it is [`lead_stack`].
proof fn lemma_lead_last(stack: Seq<ChoiceC>, at: int)
    requires
        lead_stack(stack, at),
        stack.len() > 0,
    ensures
        lead_choice(stack.last(), at),
        lead_stack(stack.drop_last(), at),
{
    let d = stack.drop_last();
    assert forall|i: int| 0 <= i < d.len() implies lead_choice(#[trigger] d[i], at) by {
        assert(d[i] == stack[i]);
    }
    assert(lead_choice(stack[stack.len() - 1], at));
}

/// The leading UCP `\b` (UB1 item 6): over a program of [`lead_shape`],
/// from a configuration that stands at the entry only at `at`, with choice
/// points that resume there only at `at`, where `\b` reads ASCII
/// characters at `at`, the run of `p` answers as the run of `q`, `p` with
/// each UCP `\b` as ASCII's ([`ascii_bs`]). No other position needs ASCII:
/// the run reaches a UCP `\b` only at the entry.
pub(crate) proof fn lemma_run_lead<U: CodeUnit>(
    p: Program<U>,
    q: Program<U>,
    v: AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
    fuel: nat,
    at: int,
)
    requires
        ascii_bs(p, q),
        no_group(p),
        lead_shape(p),
        0 <= v.floor,
        0 <= at,
        ascii_around(v.s, v.floor, at),
        c.pc == 0 ==> c.pos == at,
        lead_stack(stack, at),
    ensures
        vm_run_c(p, v, c, stack, fuel) == vm_run_c(q, v, c, stack, fuel),
    decreases fuel, 0nat,
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
    if fuel == 0 || !(0 <= c.pc < p.insts@.len()) {
    } else {
        let f = (fuel - 1) as nat;
        let inst = p.insts@[c.pc];
        let pos = c.pos;
        lemma_ascii_at(p, q, c.pc);
        assert(!inst_next(p.insts@[c.pc], c.pc, 0));
        match inst {
            Inst::Jump(t) => {
                lemma_run_lead(p, q, v, moved(c, t as int, pos), stack, f, at);
            },
            Inst::Split { first, second } => {
                let ch = ChoiceC::At(moved(c, second as int, pos));
                lemma_lead_push(stack, ch, at);
                lemma_run_lead(p, q, v, moved(c, first as int, pos), stack.push(ch), f, at);
            },
            Inst::Fail => {
                lemma_back_lead(p, q, v, stack, f, at);
            },
            Inst::Match => {
                lemma_back_lead(p, q, v, stack, f, at);
            },
            Inst::Assert(_) => {
                lemma_run_lead(p, q, v, moved(c, c.pc + 1, pos), stack, f, at);
                lemma_back_lead(p, q, v, stack, f, at);
            },
            Inst::WordBoundary { negated } => {
                assert(same_words(p.tables, q.tables));
                lemma_boundary_words(p.tables, q.tables, v.s, v.floor, p.utf, pos, negated);
                lemma_run_lead(p, q, v, moved(c, c.pc + 1, pos), stack, f, at);
                lemma_back_lead(p, q, v, stack, f, at);
            },
            Inst::UcpWordBoundary { negated } => {
                assert(c.pc == 0);
                lemma_ucp_ascii(v.s, v.floor, p.utf, pos, negated);
                lemma_boundary_ascii(q.tables, v.s, v.floor, p.utf, pos, negated);
                lemma_run_lead(p, q, v, moved(c, c.pc + 1, pos), stack, f, at);
                lemma_back_lead(p, q, v, stack, f, at);
            },
            Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefWide { .. } | Inst::BackrefCaseless { .. } => {
                lemma_ref_same(p, q, v, c, c.pc);
                match ref_next_c(p, v, c, inst) {
                    Some(Some(e)) => {
                        lemma_run_lead(p, q, v, moved(c, c.pc + 1, e), stack, f, at);
                    },
                    _ => {
                        lemma_back_lead(p, q, v, stack, f, at);
                    },
                }
            },
            Inst::RepeatOne { min, max, mode } => {
                lemma_rep_start_same(p, q, v.s, c.pc, pos, min, max, mode);
                lemma_rep_pushes(p, v.s, c.pc, pos, 0, min, max, mode);
                lemma_rep_lead(p, q, v, c, rep_start(p, v.s, c.pc, pos, min, max, mode), stack, f, at);
            },
            // BT-wide, VS-wany, VS-propw: none in `p` ([`ascii_inst`]).
            Inst::LiteralAlt { .. } | Inst::AnyWide { .. } | Inst::PropWide { .. } => {},
            // VS-nlw: none in `p` ([`ascii_inst`]).
            Inst::NlWide => {},
            _ => {
                if local_item(inst) {
                    match local_item_spec(p, v.s, pos, inst) {
                        Some(e) => {
                            lemma_run_lead(p, q, v, moved(c, c.pc + 1, e), stack, f, at);
                        },
                        None => {
                            lemma_back_lead(p, q, v, stack, f, at);
                        },
                    }
                } else if state_inst(inst) {
                    if let Some(n) = state_step(inst, c) {
                        lemma_state_step_shape(inst, c);
                        lemma_run_lead(p, q, v, n, stack, f, at);
                    }
                } else {
                    // As in [`lemma_run_ascii`]; past the lookaround is past
                    // the entry.
                    if c.pc + 2 < p.insts@.len() {
                        lemma_ascii_at(p, q, c.pc + 1);
                        lemma_ascii_at(p, q, c.pc + 2);
                    }
                    if look1_at(p, c.pc) {
                        if look1_holds(p, v, c.pc, pos) {
                            lemma_run_lead(p, q, v, moved(c, c.pc + 3, pos), stack, f, at);
                        } else {
                            lemma_back_lead(p, q, v, stack, f, at);
                        }
                    } else {
                        // No group steps in either (VS-group).
                        lemma_ascii_no_group(p, q);
                        lemma_no_group_stuck(p, v, c, stack);
                        lemma_no_group_stuck(q, v, c, stack);
                    }
                }
            },
        }
    }
}

/// [`lemma_run_lead`] after backtracking.
pub(crate) proof fn lemma_back_lead<U: CodeUnit>(
    p: Program<U>,
    q: Program<U>,
    v: AttemptView<U>,
    stack: Seq<ChoiceC>,
    fuel: nat,
    at: int,
)
    requires
        ascii_bs(p, q),
        no_group(p),
        lead_shape(p),
        0 <= v.floor,
        0 <= at,
        ascii_around(v.s, v.floor, at),
        lead_stack(stack, at),
    ensures
        vm_back_c(p, v, stack, fuel) == vm_back_c(q, v, stack, fuel),
    decreases fuel, 1nat,
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
    if stack.len() > 0 {
        lemma_lead_last(stack, at);
        match stack.last() {
            ChoiceC::At(x) => {
                lemma_run_lead(p, q, v, x, stack.drop_last(), fuel, at);
            },
            ChoiceC::Rep(x, aux) => {
                if fuel > 0 {
                    lemma_rep_back_same(p, q, v.s, x.pc, x.pos, aux);
                    lemma_rep_pushes(p, v.s, x.pc, x.pos, aux, 0, 0, RepeatMode::Greedy);
                    lemma_rep_lead(p, q, v, x, rep_back(p, v.s, x.pc, x.pos, aux), stack.drop_last(), (fuel - 1) as nat, at);
                }
            },
            ChoiceC::Mark(..) => {},
            ChoiceC::Verb(..) | ChoiceC::Rec(..) => {},
        }
    }
}

/// [`lemma_run_lead`] after the answer `r` of the `RepeatOne` at `c.pc`,
/// which goes on past the entry.
pub(crate) proof fn lemma_rep_lead<U: CodeUnit>(
    p: Program<U>,
    q: Program<U>,
    v: AttemptView<U>,
    c: Config,
    r: RepNext,
    stack: Seq<ChoiceC>,
    fuel: nat,
    at: int,
)
    requires
        ascii_bs(p, q),
        no_group(p),
        lead_shape(p),
        0 <= v.floor,
        0 <= at,
        ascii_around(v.s, v.floor, at),
        0 <= c.pc,
        rep_pushes(r, c.pc),
        lead_stack(stack, at),
    ensures
        vm_rep_c(p, v, c, r, stack, fuel) == vm_rep_c(q, v, c, r, stack, fuel),
    decreases fuel, 2nat,
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
    match r {
        RepNext::Go(e, ch) => {
            if let Some(x) = ch {
                lemma_lead_push(stack, lift(x, c), at);
            }
            lemma_run_lead(p, q, v, moved(c, c.pc + 2, e), push_lift(stack, ch, c), fuel, at);
        },
        RepNext::Fail => {
            lemma_back_lead(p, q, v, stack, fuel, at);
        },
        RepNext::Stuck => {},
    }
}

/// The attempt with a leading UCP `\b` (UB1 item 6): over a program of
/// [`lead_shape`], where `\b` reads ASCII characters at the attempt's
/// start `at`, the state model's attempt over `p` at `at` answers as over
/// `q`, `p` with each UCP `\b` as ASCII's ([`ascii_bs`]). Only the unit
/// before `at` and the one at it need be ASCII, and no wall is needed.
pub(crate) proof fn lemma_lead_answer<U: CodeUnit>(p: Program<U>, q: Program<U>, v: AttemptView<U>, at: int)
    requires
        ascii_bs(p, q),
        no_group(p),
        lead_shape(p),
        0 <= v.floor,
        0 <= at,
        ascii_around(v.s, v.floor, at),
    ensures
        answer_c(p, v, at) == answer_c(q, v, at),
{
    let c0 = start_config(p, at);
    assert(start_config(q, at) == c0);
    let e = Seq::<ChoiceC>::empty();
    assert forall|n: nat| #[trigger] vm_run_c(p, v, c0, e, n) == vm_run_c(q, v, c0, e, n) by {
        lemma_run_lead(p, q, v, c0, e, n, at);
    }
    if exists|n: nat| #[trigger] vm_run_c(p, v, c0, e, n) is Some {
        let n1 = choose|n: nat| #[trigger] vm_run_c(p, v, c0, e, n) is Some;
        assert(vm_run_c(q, v, c0, e, n1) is Some);
        let n2 = choose|n: nat| #[trigger] vm_run_c(q, v, c0, e, n) is Some;
        if n1 <= n2 {
            lemma_run_c_fuel(q, v, c0, e, n1, n2);
        } else {
            lemma_run_c_fuel(q, v, c0, e, n2, n1);
        }
    } else {
        assert forall|n: nat| !(#[trigger] vm_run_c(q, v, c0, e, n) is Some) by {
            assert(vm_run_c(p, v, c0, e, n) == vm_run_c(q, v, c0, e, n));
        }
    }
}

/// UB1 item 6, for `seam_at`: for a pattern whose only UCP `\b` is its
/// first item (`Facts::ascii_only` without `Facts::ascii_reach`), where
/// `seam_at` holds at `at` (the unit before it and the one at it are
/// ASCII) and the program has the leading shape ([`lead_shape`]), the
/// state model's attempt at `at` over `p` answers as over `q`, `p` with
/// each UCP `\b` as ASCII's: [`lemma_seam_answer`]'s contract, with no
/// reach bitmap and no wall. `p` is over units of any width whose values
/// are the bytes `b` `seam_at` reads ([`bytes_of`]).
pub(crate) proof fn lemma_seam_lead<U: CodeUnit>(
    linear: &Linear,
    p: Program<U>,
    q: Program<U>,
    v: AttemptView<U>,
    b: Seq<u8>,
    at: int,
)
    requires
        linear.spec_facts().ascii_only,
        bytes_of(v.s, b),
        seam_at(linear, b, at),
        lead_shape(p),
        ascii_bs(p, q),
        no_group(p),
        0 <= v.floor,
        0 <= at <= v.s.len(),
    ensures
        answer_c(p, v, at) == answer_c(q, v, at),
{
    let s = v.s;
    if v.floor < at {
        assert(at - 1 <= at - 1 <= at);
        lemma_byte_ascii(s, b, at - 1);
    }
    if at < s.len() {
        assert(at - 1 <= at <= at);
        lemma_byte_ascii(s, b, at);
    }
    assert(ascii_around(s, v.floor, at));
    lemma_lead_answer(p, q, v, at);
}

} // verus!
