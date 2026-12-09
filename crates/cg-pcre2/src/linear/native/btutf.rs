//! The backtracking JIT on an 8-bit UTF program (BT-U, docs/jit.md
//! section 3.10): the ASCII path.
//!
//! The code of a UTF program is layer 1's for the program outside UTF
//! mode (`btsim::nonutf`): the encoder and the validator never read the
//! mode, so `btvalidate::validate_bt` proves `bt_code` of `nonutf(p)` and
//! JS3' (`btnative::lemma_bt_native`) answers as `vm_run_c` of `nonutf(p)`.
//! [`lemma_run_ascii`] carries that to `p` itself: over a window whose
//! every unit is below 0x80, the state model's run of `p` is its run of
//! `nonutf(p)`, for a program whose anchors read no newline of more than
//! one unit (which layer 1 does not encode). A unit below 0x80 is a whole
//! character in UTF mode, so every local item reads it as outside, `.`
//! ends a unit on (no continuation unit follows), and a greedy repeat
//! gives back one unit (no continuation unit precedes); a repeat that
//! fails at once on the units left outside UTF mode fails on its run in
//! UTF mode. An anchor reads the mode only through such a newline, and a
//! word boundary without UCP reads the units next to the position, whole
//! characters at a position inside the window (BT-WB).
//!
//! The window need only be such from the unit before the attempt's start
//! on: no step reads before its place but `\b`, which reads the unit just
//! before it, and no place falls below the start ([`places_ge`]).
//! For a program whose class map lacks the bail class,
//! `vm::bt::search_may_of` takes native code only over such a window: it
//! checks the units from the start less the units the code reads before
//! it first, and leaves any other subject, and every attempt outside the
//! one native search, to the VM. A program with the bail class runs over
//! any subject, its code bailing at the first unit at or above 0x80 it
//! reads (but where a caseless backreference's compare decides one as a
//! mismatch, below), through [`lemma_run_view`] below. Nothing here
//! relies on the subject being valid UTF.
//!
//! [`lemma_run_view`] is the bridge over a read set instead of a window
//! (#835): a run of `nonutf(p)` whose own reads that UTF mode could decide
//! otherwise are below 0x80 ([`reads_ascii`]), from places at or past the
//! view's floor, is the run of `p` on any subject, whatever the units it
//! does not read: `.` reads the unit after its own too (#835). The code
//! bails at the first unit at or above 0x80 it reads (statement 16's bail
//! class), so those are the runs it answers for, with one exception: a
//! caseless backreference's loop (BT-ref-iU, #1440) reads a subject unit
//! at or above 0x80 against a group's ASCII unit outside `K`, `k`, `S`
//! and `s` without bailing and answers that pair as a mismatch, which
//! UTF mode decides the same way ([`refi_rd`], [`lemma_refu_ascii`]).
//! The copy such a backreference takes is still below 0x80, and so is
//! every group unit it compares.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btsim::{nl_unit, nonutf, reads_nl};
#[cfg(verus_keep_ghost)]
use super::btutf_ctx::{
    ctx_all, ctx_back, cut_static, lemma_ca_atomic_end, lemma_ca_atomic_start, lemma_ca_cond_past,
    lemma_ca_cut, lemma_ca_fail, lemma_ca_go, lemma_ca_look_end, lemma_ca_look_past,
    lemma_ca_look_start, lemma_ca_pop, lemma_ca_push, lemma_ca_rep, lemma_ca_verb, lemma_cb_prefix,
    lemma_cut_static,
};
#[cfg(verus_keep_ghost)]
use crate::tables::Tables;
#[cfg(verus_keep_ghost)]
use crate::vm::prog::{Anchor, Inst, LookKind, Newline, Program, RepeatMode};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::Choice;
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    AttemptView, ChoiceC, Config, Found, RepNext, across_char_spec, anchor_spec, any_unit_spec,
    boundary_char_before_spec, boundary_spec, char_at_spec, char_before_spec, give_back_spec,
    lemma_item_moves, lemma_look1_utf_ascii, lemma_no_group_stuck, lemma_rep_local_moves,
    lemma_take_bounds, lift, local_item, local_item_spec, look_g_at, look1_at, look1_holds,
    look1_utf_body, lower_unit_spec, mark_neg, match_ok, moved, moves, newline_at_spec, no_group,
    push_lift, ref_next_c, rep_back, rep_local, rep_quick_fail, rep_start, snap, split_unit_spec,
    state_inst, state_step, state_view, take_run, ucp_boundary_spec, vm_back_c, vm_rep_c, vm_run_c,
    was_newline_spec,
};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    Ended, cond_next_c, cond_next_r, count_inst, count_next_c, count_stack, lemma_no_look_c,
    no_look_c, recurse_inst, vm_back_cv, vm_rep_cv, vm_run_cv,
};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::units::CodeUnit;

verus! {

broadcast use super::btsim::lemma_bchk_len, super::btsim::lemma_bk, super::btsim::lemma_vs_len;

/// Every unit of `s` is below 0x80: a whole character in UTF mode.
pub open spec fn ascii_units<U: CodeUnit>(s: Seq<U>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).spec_value() < 0x80
}

/// Every unit of `s` from `lo` on is below 0x80: what a run whose places
/// are at least `lo + 1` reads, a word boundary's unit before the place
/// included.
pub open spec fn ascii_from<U: CodeUnit>(s: Seq<U>, lo: int) -> bool {
    forall|i: int| 0 <= i < s.len() && lo <= i ==> (#[trigger] s[i]).spec_value() < 0x80
}

/// A subject whose every unit is below 0x80 is one from any place on.
pub proof fn lemma_ascii_from<U: CodeUnit>(s: Seq<U>, lo: int)
    requires
        ascii_units(s),
    ensures
        ascii_from(s, lo),
{
}

/// Every anchor of `p` that reads the newline convention has one of a
/// single unit (LF, CR or NUL): the anchors layer 1 encodes
/// (`btsim::inst_ok`). And `p` has no lookaround: a lookbehind reads
/// before the window this bridge assumes below 0x80, so a program with one
/// takes [`lemma_run_view`] ([`anchors_okl`]) instead. Nor has it an
/// atomic group, which layer 1 does not encode either (VS-group), nor a
/// caseless backreference, whose step the state model specifies by the
/// mode (VS-ref-i, VS-ref-iU, [`no_refi`]).
pub(crate) open spec fn anchors_ok<U>(p: Program<U>) -> bool {
    forall|k: int|
        0 <= k < p.insts@.len() ==> (#[trigger] p.insts@[k] matches Inst::Assert(a) ==> (reads_nl(a) ==> nl_unit(
            p.newline,
        ) < 256)) && !(p.insts@[k] is LookStart) && !(p.insts@[k] is AtomicStart) && !(p.insts@[k] is AtomicEnd)
            && no_refi(p.insts@[k]) && ((p.insts@[k] is LiteralAlt || p.insts@[k] is BackrefWide || p.insts@[k] is AnyWide
            || p.insts@[k] is PropWide) ==> !lazy_cut(p))
            // VS-nlw: the view's `\R`, as `AnyWide`.
            && (p.insts@[k] is NlWide ==> !lazy_cut(p))
}

/// `inst` is no caseless backreference (`Backref` or `BackrefList` with
/// `caseless` set), which layer 1 does not encode: the state model's step
/// for it reads the mode (through the tables outside UTF and UCP mode,
/// VS-ref-i; up to Unicode case folding in them, VS-ref-iU).
pub(crate) open spec fn no_refi(inst: Inst) -> bool {
    !(inst matches Inst::Backref { caseless: true, .. }) && !(inst matches Inst::BackrefList { caseless: true, .. })
        && !(inst is BackrefCaseless)
}

/// A program of [`anchors_okl`] has no group (VS-group): its only
/// lookarounds are one-step ones.
pub(crate) proof fn lemma_okl_no_group<U: CodeUnit>(p: Program<U>)
    requires
        anchors_okl(p),
    ensures
        no_group(p),
        no_group(nonutf(p)),
{
    let q = nonutf(p);
    assert forall|k: int| 0 <= k < p.insts@.len() implies !(#[trigger] p.insts@[k] is AtomicStart) && !(
    p.insts@[k] is AtomicEnd) && !look_g_at(p, k) && !look_g_at(q, k) by {
        if p.insts@[k] is LookStart {
            assert(look1_utf_at(p, k));
            assert(look1_at(q, k));
        }
    }
    assert forall|k: int| 0 <= k < q.insts@.len() implies !(#[trigger] q.insts@[k] is AtomicStart) && !(
    q.insts@[k] is AtomicEnd) && !look_g_at(q, k) by {
        assert(q.insts@[k] == p.insts@[k]);
    }
}

/// A one-step lookaround at `k` of `p` (`vm::spec::look1_at`) the read-set
/// bridge carries to UTF mode (VS-look-U, #1350): a lookbehind's body is
/// not `.`, whose run in UTF mode reads past its unit (a lookahead's is,
/// since BT-look1-dot, #2377: only whether it matches is read, which the
/// unit at the position decides, [`look_body_reads`]), and its body is
/// one `vm::spec::look1_utf_body` admits, so that with the unit before the
/// position below 0x80 the VM's walk back lands where the units say
/// (`vm::spec::lemma_look1_utf_ascii`), or any other within
/// `btlookn::LOOKN_MAX` units, whose guard reads every unit it steps
/// back over (BT-look1-un, `btlookn::lemma_look1_wide_ascii`).
pub(crate) open spec fn look1_utf_at<U: CodeUnit>(p: Program<U>, k: int) -> bool {
    &&& look1_at(p, k)
    &&& p.insts@[k] matches Inst::LookStart { look, .. } && ((p.insts@[k + 1] is Any || p.insts@[k + 1] is AnyNotNewline)
        ==> look.kind is Ahead) && (look.kind matches LookKind::Behind { max, .. } ==> look1_utf_body(
        p,
        p.insts@[k + 1],
        max as int,
    ) || max <= super::btlookn::LOOKN_MAX)
}

/// [`anchors_ok`] but for one-step lookarounds, which [`look1_utf_at`]
/// holds of, and caseless backreferences [`ref_ok_u`] admits: what
/// [`lemma_run_view`] needs, the bridge over a read set.
pub(crate) open spec fn anchors_okl<U: CodeUnit>(p: Program<U>) -> bool {
    forall|k: int|
        0 <= k < p.insts@.len() ==> (#[trigger] p.insts@[k] matches Inst::Assert(a) ==> (reads_nl(a) ==> nl_unit(
            p.newline,
        ) < 256)) && (p.insts@[k] is LookStart ==> look1_utf_at(p, k)) && !(p.insts@[k] is AtomicStart) && !(
        p.insts@[k] is AtomicEnd) && ref_ok_u(p, p.insts@[k])
}

/// ASCII's lower case of the unit `u`: `A` to `Z` one case down, any
/// other unit itself.
pub(crate) open spec fn ascii_lower(u: int) -> int {
    if 0x41 <= u <= 0x5a {
        u + 0x20
    } else {
        u
    }
}

/// The tables' lower-case map `t` is ASCII's below 0x80 (the default
/// tables', and any locale's that keeps ASCII's casing).
pub(crate) open spec fn lcc_ascii(t: Seq<u8>) -> bool {
    forall|u: int| 0 <= u < 0x80 ==> #[trigger] t[crate::tables::LCC_OFFSET + u] as int == ascii_lower(u)
}

/// A UTF program whose caseless backreferences the bridge over a read set
/// carries (BT-ref-iU): outside UCP mode, so that the code's program
/// (`nonutf(p)`) compares through the tables' lower-case map (VS-ref-i),
/// which is ASCII's below 0x80 ([`lcc_ascii`]), with neither
/// `PCRE2_EXTRA_TURKISH_CASING` (under which `I` and `i` differ) nor
/// `PCRE2_EXTRA_CASELESS_RESTRICT`. Below 0x80 the Unicode compare is then
/// the tables' (`cg_pcre2_unicode::case::lemma_ascii_case`).
pub(crate) open spec fn refu_ascii<U>(p: Program<U>) -> bool {
    &&& !p.ucp
    &&& p.extra_options & crate::options::EXTRA_TURKISH_CASING == 0
    &&& p.extra_options & crate::options::EXTRA_CASELESS_RESTRICT == 0
    &&& lcc_ascii(p.tables@)
}

/// [`refu_ascii`] but for its Turkish and `CASELESS_RESTRICT` clauses:
/// the wide caseless backreference's compare (`btrefw::refw_core`)
/// carries its case options itself, its own `extra`'s (BT-refc, #2201),
/// comparing `I` and `i` through their Turkish classes (BT-ref-tk, #2095)
/// and, under `CASELESS_RESTRICT`, no ASCII character with a wide one
/// (`btrefw::lemma_refw_walk`). Layer 1's own caseless backreference
/// keeps [`refu_ascii`].
pub(crate) open spec fn refu_ascii_t<U>(p: Program<U>) -> bool {
    &&& !p.ucp
    &&& lcc_ascii(p.tables@)
}

/// `inst` is no caseless backreference, or a caseless `Backref` of a
/// program [`refu_ascii`] holds of (BT-ref-iU); and a `LiteralAlt` (BT-wide,
/// #1825) only in a program compiled without `PCRE2_MATCH_INVALID_UTF`
/// ([`lazy_cut`]): its compares read units at or above 0x80 without
/// bailing, so no member's encoding may cross the lazy search's cut
/// (`btcut::lemma_run_cut`), which a program with the option must answer
/// over and whose premise does not say the fragment is valid. A
/// `PropWide` (BT-propw, #2094) likewise.
pub(crate) open spec fn ref_ok_u<U>(p: Program<U>, inst: Inst) -> bool {
    ((inst is LiteralAlt || inst is BackrefWide || inst is AnyWide || inst is PropWide) ==> !lazy_cut(p)) && (no_refi(inst) || (inst matches Inst::Backref { caseless: true, .. } && refu_ascii(p)))
        // VS-nlw: the view's `\R`, as `AnyWide`.
        && (inst is NlWide ==> !lazy_cut(p))
}

/// The program is compiled with `PCRE2_MATCH_INVALID_UTF`: the only one
/// whose search the driver runs lazily, before it knows where the first
/// fragment ends (#835; `driver::VmAttempt`'s invariant), so the only one
/// whose native answers must also hold over the cut views
/// (`btcall::cut_searched`).
pub(crate) open spec fn lazy_cut<U>(p: Program<U>) -> bool {
    p.compile_options & crate::options::MATCH_INVALID_UTF != 0
}

/// [`anchors_ok`] is [`anchors_okl`] with no lookaround.
pub(crate) proof fn lemma_anchors_okl<U: CodeUnit>(p: Program<U>)
    requires
        anchors_ok(p),
    ensures
        anchors_okl(p),
{
}

/// An anchor reads the mode only through the newline convention, and a
/// single-unit one not at all: in UTF mode it answers as outside.
pub(crate) proof fn lemma_anchor_ascii<U: CodeUnit>(
    a: Anchor,
    s: Seq<U>,
    whole: Seq<U>,
    true_end: int,
    notbol: bool,
    noteol: bool,
    start_offset: int,
    nl: Newline,
    pos: int,
)
    requires
        reads_nl(a) ==> nl_unit(nl) < 256,
    ensures
        anchor_spec(a, s, whole, true_end, notbol, noteol, start_offset, nl, false, pos) == anchor_spec(
            a,
            s,
            whole,
            true_end,
            notbol,
            noteol,
            start_offset,
            nl,
            true,
            pos,
        ),
{
    reveal(newline_at_spec);
    reveal(was_newline_spec);
}

/// `\b` over a window of units below 0x80 from the one before the
/// position on, at a position inside it, answers as outside UTF mode: the
/// units before and at the position are whole characters.
pub(crate) proof fn lemma_boundary_ascii(t: Tables, s: Seq<u8>, floor: int, pos: int, neg: bool)
    requires
        ascii_from(s, pos - 1),
        0 <= floor,
        0 <= pos <= s.len(),
    ensures
        boundary_spec(t, s, floor, false, pos, neg) == boundary_spec(t, s, floor, true, pos, neg),
{
    reveal(char_before_spec);
    reveal(boundary_char_before_spec);
    reveal(char_at_spec);
    reveal(split_unit_spec);
    if 0 < pos {
        lemma_not_cont(s, pos - 1);
    }
    if pos < s.len() {
        lemma_not_cont(s, pos);
    }
}

/// UCP's `\b` there, as [`lemma_boundary_ascii`]: it reads the same units.
pub(crate) proof fn lemma_ucp_boundary_ascii(s: Seq<u8>, floor: int, pos: int, neg: bool)
    requires
        ascii_from(s, pos - 1),
        0 <= floor,
        0 <= pos <= s.len(),
    ensures
        ucp_boundary_spec(s, floor, false, pos, neg) == ucp_boundary_spec(s, floor, true, pos, neg),
{
    reveal(char_before_spec);
    reveal(boundary_char_before_spec);
    reveal(char_at_spec);
    reveal(split_unit_spec);
    if 0 < pos {
        lemma_not_cont(s, pos - 1);
    }
    if pos < s.len() {
        lemma_not_cont(s, pos);
    }
}

/// The places a run of the state model may hold are inside the window:
/// its position and each choice point's at most `n`.
pub(crate) open spec fn places_le(c: Config, stack: Seq<ChoiceC>, n: int) -> bool {
    &&& c.pos <= n
    &&& forall|i: int| 0 <= i < stack.len() ==> snap(#[trigger] stack[i]).pos <= n
}

/// A repeat's answer keeps [`places_le`].
pub(crate) open spec fn rep_le(r: RepNext, n: int) -> bool {
    r matches RepNext::Go(e, ch) ==> e <= n && (ch matches Some(Choice::Rep(_, x, _)) ==> x <= n) && (
    ch matches Some(Choice::At(_, x)) ==> x <= n)
}

/// A run of a local item outside UTF mode ends inside the window.
proof fn lemma_take_within(q: Program<u8>, s: Seq<u8>, item: Inst, pos: int, want: nat)
    requires
        !q.utf,
        local_item(item),
        pos <= s.len(),
    ensures
        take_run(q, s, item, pos, want).1 <= s.len(),
    decreases want,
{
    reveal_with_fuel(take_run, 2);
    if want > 0 {
        lemma_item_within(q, s, pos, item);
        if let Some(e) = local_item_spec(q, s, pos, item) {
            lemma_take_within(q, s, item, e, (want - 1) as nat);
        }
    }
}

/// A `RepeatOne`'s step over a window of units below 0x80, from inside
/// it, is [`rep_le`].
proof fn lemma_rep_start_le(p: Program<u8>, s: Seq<u8>, pc: int, pos: int, min: u32, max: u32, mode: RepeatMode)
    requires
        ascii_from(s, pos),
        pos <= s.len(),
    ensures
        rep_le(rep_start(p, s, pc, pos, min, max, mode), s.len() as int),
{
    let q = nonutf(p);
    lemma_rep_start_ascii(p, s, pc, pos, min, max, mode);
    reveal(rep_local);
    if rep_local(q, pc) {
        let item = q.insts@[pc + 1];
        lemma_take_within(q, s, item, pos, crate::vm::spec::rep_want(min, max, mode));
        lemma_take_within(q, s, item, pos, min as nat);
    }
}

/// Backtracking onto a `RepeatOne`'s choice point over such a window,
/// from inside it, is [`rep_le`].
proof fn lemma_rep_back_le(p: Program<u8>, s: Seq<u8>, pc: int, pos: int, aux: int)
    requires
        ascii_from(s, pos - 1),
        0 <= pos <= s.len(),
        aux >= 0,
    ensures
        rep_le(rep_back(p, s, pc, pos, aux), s.len() as int),
{
    let q = nonutf(p);
    lemma_rep_back_ascii(p, s, pc, pos, aux);
    reveal(rep_local);
    if rep_local(q, pc) {
        let item = q.insts@[pc + 1];
        lemma_item_within(q, s, pos, item);
    }
}

/// A unit below 0x80 continues no character.
proof fn lemma_not_cont(s: Seq<u8>, i: int)
    requires
        ascii_from(s, i),
        0 <= i < s.len(),
    ensures
        !s[i].spec_continuation(),
        s[i].spec_single(),
{
    assert(s[i].spec_value() < 0x80);
}

/// A local item over a window of units below 0x80 from its position on
/// moves as it does outside UTF mode.
pub(crate) proof fn lemma_item_ascii(p: Program<u8>, s: Seq<u8>, pos: int, inst: Inst)
    requires
        ascii_from(s, pos),
        local_item(inst),
    ensures
        local_item_spec(nonutf(p), s, pos, inst) == local_item_spec(p, s, pos, inst),
{
    reveal(char_at_spec);
    reveal(newline_at_spec);
    if 0 <= pos < s.len() {
        lemma_not_cont(s, pos);
        assert(!(s[pos] == 0x85u8) && !(s[pos] == 0xc2u8) && !(s[pos] == 0xe2u8));
        if pos + 1 < s.len() {
            lemma_not_cont(s, pos + 1);
        }
        assert(crate::vm::spec::across_char_spec(s, pos + 1) == pos + 1);
    }
}

/// A run of a local item over such a window is its run outside UTF mode.
proof fn lemma_take_ascii(p: Program<u8>, s: Seq<u8>, item: Inst, pos: int, want: nat)
    requires
        ascii_from(s, pos),
        local_item(item),
    ensures
        take_run(nonutf(p), s, item, pos, want) == take_run(p, s, item, pos, want),
    decreases want,
{
    reveal_with_fuel(take_run, 2);
    if want > 0 {
        lemma_item_ascii(p, s, pos, item);
        if let Some(e) = local_item_spec(p, s, pos, item) {
            lemma_item_fwd(p, s, pos, item);
            lemma_take_ascii(p, s, item, e, (want - 1) as nat);
        }
    }
}

/// A local item ends within the window, in either mode.
pub(crate) proof fn lemma_item_within(q: Program<u8>, s: Seq<u8>, pos: int, inst: Inst)
    requires
        local_item(inst),
    ensures
        local_item_spec(q, s, pos, inst) matches Some(e) ==> e <= s.len(),
{
    crate::vm::spec::lemma_char_len(s, q.utf, pos);
    // VS-propw: a `PropWide` reads as in UTF mode.
    crate::vm::spec::lemma_char_len(s, true, pos);
    if 0 <= pos < s.len() {
        lemma_across_le(s, pos + 1);
    }
    reveal(char_at_spec);
    reveal(crate::vm::spec::literal_spec);
    reveal(newline_at_spec);
    match inst {
        Inst::Literal(i) => {
            if (i as int) < q.literals@.len() {
                let lit = q.literals@[i as int]@;
                if crate::vm::spec::literal_spec(s, pos, lit) {
                    assert(pos + lit.len() <= s.len());
                    assert(local_item_spec(q, s, pos, inst) == Some(pos + lit.len()));
                }
            }
        },
        Inst::Any => {
            assert(local_item_spec(q, s, pos, inst) matches Some(e) ==> e <= s.len());
        },
        Inst::AnyUnit => {},
        Inst::AnyNotNewline => {
            assert(local_item_spec(q, s, pos, inst) matches Some(e) ==> e <= s.len());
        },
        _ => {
            if 0 <= pos < s.len() {
                assert(char_at_spec(s, false, pos) == Some((s[pos].spec_value(), 1int)));
            }
        },
    }
}

/// A run of a local item that moves takes at most the units left, in
/// either mode.
pub(crate) proof fn lemma_take_le(q: Program<u8>, s: Seq<u8>, item: Inst, pos: int, want: nat)
    requires
        moves(q, item),
    ensures
        take_run(q, s, item, pos, want).0 <= if pos <= s.len() {
            s.len() - pos
        } else {
            0
        },
    decreases want,
{
    reveal_with_fuel(take_run, 2);
    if want > 0 {
        lemma_item_moves(q, s, pos, item);
        lemma_item_within(q, s, pos, item);
        if let Some(e) = local_item_spec(q, s, pos, item) {
            lemma_take_le(q, s, item, e, (want - 1) as nat);
        }
    }
}

/// A `RepeatOne`'s step over such a window is its step outside UTF mode:
/// the same run, and a repeat that fails at once on the units left
/// outside UTF mode takes fewer than its minimum in UTF mode.
pub(crate) proof fn lemma_rep_start_ascii(
    p: Program<u8>,
    s: Seq<u8>,
    pc: int,
    pos: int,
    min: u32,
    max: u32,
    mode: RepeatMode,
)
    requires
        ascii_from(s, pos),
    ensures
        rep_start(nonutf(p), s, pc, pos, min, max, mode) == rep_start(p, s, pc, pos, min, max, mode),
{
    let q = nonutf(p);
    reveal(rep_local);
    reveal(rep_quick_fail);
    reveal(any_unit_spec);
    if rep_local(p, pc) {
        let item = p.insts@[pc + 1];
        assert(rep_local(q, pc));
        lemma_take_ascii(p, s, item, pos, crate::vm::spec::rep_want(min, max, mode));
        lemma_take_ascii(p, s, item, pos, min as nat);
        if rep_quick_fail(q, s, pos, min, item) && !rep_quick_fail(p, s, pos, min, item) {
            lemma_take_le(q, s, item, pos, crate::vm::spec::rep_want(min, max, mode));
        }
    }
}

/// Backtracking onto a `RepeatOne`'s choice point over such a window is
/// as outside UTF mode: a greedy repeat's one character back is one unit
/// back, above its floor `aux` (at least 0).
pub(crate) proof fn lemma_rep_back_ascii(p: Program<u8>, s: Seq<u8>, pc: int, pos: int, aux: int)
    requires
        ascii_from(s, pos - 1),
        aux >= 0,
    ensures
        rep_back(nonutf(p), s, pc, pos, aux) == rep_back(p, s, pc, pos, aux),
{
    let q = nonutf(p);
    reveal(rep_local);
    if rep_local(p, pc) {
        assert(rep_local(q, pc));
        let item = p.insts@[pc + 1];
        lemma_item_ascii(p, s, pos, item);
        if pos > aux && 0 <= pos - 1 < s.len() {
            lemma_not_cont(s, pos - 1);
        }
        assert(pos > aux ==> crate::vm::spec::back_char_spec(s, pos - 1, aux) == pos - 1);
        assert(pos > aux ==> give_back_spec(q, s, item, pos, aux) == give_back_spec(p, s, item, pos, aux));
    }
}

/// The places a run of the state model may hold: its position, and each
/// choice point's, at least 0, and each repeat's aux word too.
pub(crate) open spec fn places_ok(c: Config, stack: Seq<ChoiceC>) -> bool {
    &&& c.pos >= 0
    &&& forall|i: int|
        0 <= i < stack.len() ==> snap(#[trigger] stack[i]).pos >= 0 && (stack[i] matches ChoiceC::Rep(_, aux) ==> aux
            >= 0)
}

/// A repeat's answer keeps [`places_ok`]: it goes on at a position at
/// least 0 with a choice point whose place and aux word are.
pub(crate) open spec fn rep_ok(r: RepNext) -> bool {
    r matches RepNext::Go(e, ch) ==> e >= 0 && (ch matches Some(Choice::Rep(_, x, aux)) ==> x >= 0 && aux >= 0) && (
    ch matches Some(Choice::At(_, x)) ==> x >= 0)
}

/// Whether the `RepeatOne` at `pc` is greedy: its choice point's aux word
/// is a place, the floor of its run. Only at an instruction (BT-vlb-u): a
/// retry's choice point has its `pc` below 0 (`spec_vlb::retry_x`), its aux
/// word a count of lengths, no place.
pub(crate) open spec fn greedy_at<U>(p: Program<U>, pc: int) -> bool {
    &&& 0 <= pc < p.insts@.len()
    &&& p.insts@[pc] matches Inst::RepeatOne { mode: RepeatMode::Greedy, .. }
}

/// The places a run of the state model may hold are at least `m`: its
/// position, each choice point's, and a greedy repeat's floor.
pub(crate) open spec fn places_ge<U>(p: Program<U>, c: Config, stack: Seq<ChoiceC>, m: int) -> bool {
    &&& c.pos >= m
    &&& forall|i: int|
        0 <= i < stack.len() ==> snap(#[trigger] stack[i]).pos >= m && (stack[i] matches ChoiceC::Rep(x, aux) ==> (
        greedy_at(p, x.pc) ==> aux >= m))
}

/// A repeat's answer keeps [`places_ge`].
pub(crate) open spec fn rep_ge<U>(p: Program<U>, r: RepNext, m: int) -> bool {
    r matches RepNext::Go(e, ch) ==> e >= m && (ch matches Some(Choice::Rep(q, x, aux)) ==> x >= m && (greedy_at(
        p,
        q,
    ) ==> aux >= m)) && (ch matches Some(Choice::At(_, x)) ==> x >= m)
}

/// A `RepeatOne`'s step from a position at least `m` is [`rep_ge`]: its
/// run ends at or past the position, and a greedy one's floor is where
/// its minimum ended.
pub(crate) proof fn lemma_rep_start_ge(p: Program<u8>, s: Seq<u8>, pc: int, pos: int, min: u32, max: u32, mode: RepeatMode, m: int)
    requires
        pos >= m,
        p.insts@[pc] == (Inst::RepeatOne { min, max, mode }),
    ensures
        rep_ge(p, rep_start(p, s, pc, pos, min, max, mode), m),
{
    if rep_local(p, pc) {
        lemma_rep_local_moves(p, pc);
        let item = p.insts@[pc + 1];
        lemma_take_bounds(p, s, item, pos, crate::vm::spec::rep_want(min, max, mode));
        lemma_take_bounds(p, s, item, pos, min as nat);
    }
}

/// Backtracking onto a choice point at least `m`, a greedy one's floor
/// too, is [`rep_ge`]: a greedy repeat gives back to its floor at the
/// least, and a lazy one goes on.
pub(crate) proof fn lemma_rep_back_ge(p: Program<u8>, s: Seq<u8>, pc: int, pos: int, aux: int, m: int)
    requires
        pos >= m,
        greedy_at(p, pc) ==> aux >= m,
    ensures
        rep_ge(p, rep_back(p, s, pc, pos, aux), m),
{
    if rep_local(p, pc) {
        lemma_rep_local_moves(p, pc);
        // `greedy_at` reads only an instruction (BT-vlb-u): `pc` is one.
        assert(0 <= pc < p.insts@.len()) by {
            reveal(crate::vm::spec::rep_local);
        }
        let item = p.insts@[pc + 1];
        lemma_item_moves(p, s, pos, item);
    }
}

/// A `RepeatOne`'s step from a position at least 0 is [`rep_ok`].
proof fn lemma_rep_start_ok(p: Program<u8>, s: Seq<u8>, pc: int, pos: int, min: u32, max: u32, mode: RepeatMode)
    requires
        pos >= 0,
    ensures
        rep_ok(rep_start(p, s, pc, pos, min, max, mode)),
{
    if rep_local(p, pc) {
        lemma_rep_local_moves(p, pc);
        let item = p.insts@[pc + 1];
        lemma_take_bounds(p, s, item, pos, crate::vm::spec::rep_want(min, max, mode));
        lemma_take_bounds(p, s, item, pos, min as nat);
    }
}

/// Backtracking onto a choice point at least 0 is [`rep_ok`].
proof fn lemma_rep_back_ok(p: Program<u8>, s: Seq<u8>, pc: int, pos: int, aux: int)
    requires
        pos >= 0,
        aux >= 0,
    ensures
        rep_ok(rep_back(p, s, pc, pos, aux)),
{
    if rep_local(p, pc) {
        lemma_rep_local_moves(p, pc);
        let item = p.insts@[pc + 1];
        lemma_item_moves(p, s, pos, item);
    }
}

/// A local item never moves back.
pub(crate) proof fn lemma_item_fwd(p: Program<u8>, s: Seq<u8>, pos: int, inst: Inst)
    requires
        local_item(inst),
    ensures
        local_item_spec(p, s, pos, inst) matches Some(e) ==> e >= pos,
{
    if moves(p, inst) {
        lemma_item_moves(p, s, pos, inst);
    }
}

/// BT-U's bridge: over a window of units below 0x80 from `m - 1` on, the
/// state model's run of a program whose anchors read no newline of more
/// than one unit ([`anchors_ok`]) is its run outside UTF mode, from any
/// configuration [`places_ok`] and [`places_le`] hold of whose places are
/// at least `m` ([`places_ge`]). No step reads before its place but `\b`,
/// which reads the unit just before it, and no place falls below `m`: an
/// attempt from a start at least `m` reads the window from `m - 1` on.
pub(crate) proof fn lemma_run_ascii(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat, m: int)
    requires
        ascii_from(v.s, m - 1),
        0 <= m,
        anchors_ok(p),
        0 <= v.floor,
        places_ok(c, stack),
        places_le(c, stack, v.s.len() as int),
        places_ge(p, c, stack, m),
    ensures
        vm_run_c(nonutf(p), v, c, stack, fuel) == vm_run_c(p, v, c, stack, fuel),
    decreases fuel, 0nat,
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
    let q = nonutf(p);
    if fuel == 0 || !(0 <= c.pc < p.insts@.len()) {
        return;
    }
    let f = (fuel - 1) as nat;
    let inst = p.insts@[c.pc];
    let pos = c.pos;
    assert(q.insts@[c.pc] == inst);
    assert(q.insts == p.insts && q.newline == p.newline && q.tables == p.tables && q.literals == p.literals);
    assert(ascii_from(v.s, pos));
    match inst {
        Inst::Jump(t) => {
            lemma_run_ascii(p, v, moved(c, t as int, pos), stack, f, m);
            assert(vm_run_c(q, v, c, stack, fuel) == vm_run_c(q, v, moved(c, t as int, pos), stack, f));
            assert(vm_run_c(p, v, c, stack, fuel) == vm_run_c(p, v, moved(c, t as int, pos), stack, f));
        },
        Inst::Split { first, second } => {
            let st = stack.push(ChoiceC::At(moved(c, second as int, pos)));
            assert(places_ok(moved(c, first as int, pos), st)) by {
                assert forall|i: int| 0 <= i < st.len() implies snap(#[trigger] st[i]).pos >= 0 && (st[i] matches ChoiceC::Rep(
                    _,
                    aux,
                ) ==> aux >= 0) by {
                    if i < stack.len() {
                        assert(st[i] == stack[i]);
                    }
                }
            }
            assert(places_le(moved(c, first as int, pos), st, v.s.len() as int)) by {
                assert forall|i: int| 0 <= i < st.len() implies snap(#[trigger] st[i]).pos <= v.s.len() by {
                    if i < stack.len() {
                        assert(st[i] == stack[i]);
                    }
                }
            }
            assert(places_ge(p, moved(c, first as int, pos), st, m)) by {
                assert forall|i: int| 0 <= i < st.len() implies snap(#[trigger] st[i]).pos >= m && (st[i] matches ChoiceC::Rep(
                    x,
                    aux,
                ) ==> (greedy_at(p, x.pc) ==> aux >= m)) by {
                    if i < stack.len() {
                        assert(st[i] == stack[i]);
                    }
                }
            }
            lemma_run_ascii(p, v, moved(c, first as int, pos), st, f, m);
        },
        Inst::Fail => {
            lemma_back_ascii(p, v, stack, f, m);
            assert(vm_run_c(q, v, c, stack, fuel) == vm_back_c(q, v, stack, f));
            assert(vm_run_c(p, v, c, stack, fuel) == vm_back_c(p, v, stack, f));
        },
        Inst::Match => lemma_back_ascii(p, v, stack, f, m),
        // An anchor reads the mode only through a newline of more than one
        // unit, which layer 1 does not encode; `\b` reads the units next to
        // the position, below 0x80 (BT-WB).
        Inst::Assert(a) => {
            assert(reads_nl(a) ==> nl_unit(p.newline) < 256);
            lemma_anchor_ascii(a, v.s, v.whole, v.true_end, v.notbol, v.noteol, v.start_offset, p.newline, pos);
            lemma_run_ascii(p, v, moved(c, c.pc + 1, pos), stack, f, m);
            lemma_back_ascii(p, v, stack, f, m);
        },
        Inst::WordBoundary { negated } => {
            lemma_boundary_ascii(p.tables, v.s, v.floor, pos, negated);
            lemma_run_ascii(p, v, moved(c, c.pc + 1, pos), stack, f, m);
            lemma_back_ascii(p, v, stack, f, m);
        },
        Inst::UcpWordBoundary { negated } => {
            lemma_ucp_boundary_ascii(v.s, v.floor, pos, negated);
            lemma_run_ascii(p, v, moved(c, c.pc + 1, pos), stack, f, m);
            lemma_back_ascii(p, v, stack, f, m);
        },
        // A case-sensitive backreference compares units: it reads neither
        // the mode nor the characters (VS-ref).
        Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefWide { .. } => {
            assert(q.compile_options == p.compile_options && q.lists == p.lists);
            assert(ref_next_c(q, v, c, inst) == ref_next_c(p, v, c, inst));
            crate::vm::spec::lemma_ref_next_c(p, v, c, inst);
            match ref_next_c(p, v, c, inst) {
                Some(Some(e)) => {
                    assert(e >= pos);
                    lemma_run_ascii(p, v, moved(c, c.pc + 1, e), stack, f, m);
                },
                Some(None) => lemma_back_ascii(p, v, stack, f, m),
                None => {},
            }
        },
        Inst::RepeatOne { min, max, mode } => {
            lemma_rep_start_ascii(p, v.s, c.pc, pos, min, max, mode);
            lemma_rep_start_ok(p, v.s, c.pc, pos, min, max, mode);
            lemma_rep_start_le(p, v.s, c.pc, pos, min, max, mode);
            lemma_rep_start_ge(p, v.s, c.pc, pos, min, max, mode, m);
            lemma_rep_ascii(p, v, c, rep_start(p, v.s, c.pc, pos, min, max, mode), stack, f, m);
        },
        // BT-wide: a `LiteralAlt` steps the same in either mode.
        Inst::LiteralAlt { first, count } => {
            crate::vm::spec_lalt::lemma_lalt_moves(p.literals@, v.s, pos, first, count);
            match crate::vm::spec_lalt::lalt_spec(p.literals@, v.s, pos, first, count) {
                Some(e) => lemma_run_ascii(p, v, moved(c, c.pc + 1, e), stack, f, m),
                None => lemma_back_ascii(p, v, stack, f, m),
            }
        },
        // VS-wany: an `AnyWide` steps the same in either mode.
        Inst::AnyWide { nl } => {
            crate::vm::spec::lemma_wany_mode(p, q, v.s, pos, nl);
            crate::vm::spec::lemma_wany_moves(p, v.s, pos, nl);
            match crate::vm::spec::wany_spec(p, v.s, pos, nl) {
                Some(e) => lemma_run_ascii(p, v, moved(c, c.pc + 1, e), stack, f, m),
                None => lemma_back_ascii(p, v, stack, f, m),
            }
        },
        // VS-nlw: an `NlWide` steps the same in either mode.
        Inst::NlWide => {
            crate::vm::spec::lemma_nlw_mode(p, q, v, pos);
            crate::vm::spec::lemma_nlw_moves(p, v, pos);
            match crate::vm::spec::nlw_next(p, v, pos) {
                Some(e) => lemma_run_ascii(p, v, moved(c, c.pc + 1, e), stack, f, m),
                None => lemma_back_ascii(p, v, stack, f, m),
            }
        },
        _ => {
            if local_item(inst) {
                lemma_item_ascii(p, v.s, pos, inst);
                lemma_item_fwd(p, v.s, pos, inst);
                lemma_item_within(q, v.s, pos, inst);
                match local_item_spec(p, v.s, pos, inst) {
                    Some(e) => lemma_run_ascii(p, v, moved(c, c.pc + 1, e), stack, f, m),
                    None => lemma_back_ascii(p, v, stack, f, m),
                }
            } else if state_inst(inst) {
                if let Some(n) = state_step(inst, c) {
                    assert(n.pos == c.pos);
                    lemma_run_ascii(p, v, n, stack, f, m);
                }
            } else if !look1_at(p, c.pc) {
                // No group steps in either (VS-group): `anchors_ok` leaves
                // no lookaround and no atomic group.
                lemma_anchors_okl(p);
                lemma_okl_no_group(p);
                lemma_no_group_stuck(p, v, c, stack);
                lemma_no_group_stuck(nonutf(p), v, c, stack);
            }
        },
    }
}

/// [`lemma_run_ascii`] for backtracking.
pub(crate) proof fn lemma_back_ascii(p: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, fuel: nat, m: int)
    requires
        ascii_from(v.s, m - 1),
        0 <= m,
        anchors_ok(p),
        0 <= v.floor,
        forall|i: int|
            0 <= i < stack.len() ==> snap(#[trigger] stack[i]).pos >= 0 && (stack[i] matches ChoiceC::Rep(_, aux) ==> aux
                >= 0),
        forall|i: int| 0 <= i < stack.len() ==> snap(#[trigger] stack[i]).pos <= v.s.len(),
        forall|i: int|
            0 <= i < stack.len() ==> snap(#[trigger] stack[i]).pos >= m && (stack[i] matches ChoiceC::Rep(x, aux) ==> (
            greedy_at(p, x.pc) ==> aux >= m)),
    ensures
        vm_back_c(nonutf(p), v, stack, fuel) == vm_back_c(p, v, stack, fuel),
    decreases fuel, 1nat,
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
    if stack.len() == 0 {
        return;
    }
    let rest = stack.drop_last();
    assert(forall|i: int| 0 <= i < rest.len() ==> #[trigger] rest[i] == stack[i]);
    let top = stack.last();
    assert(snap(top).pos >= 0);
    assert(snap(top).pos >= m);
    match top {
        ChoiceC::At(x) => lemma_run_ascii(p, v, x, rest, fuel, m),
        ChoiceC::Rep(x, aux) => if fuel > 0 {
            assert(ascii_from(v.s, x.pos - 1));
            lemma_rep_back_ascii(p, v.s, x.pc, x.pos, aux);
            lemma_rep_back_ok(p, v.s, x.pc, x.pos, aux);
            lemma_rep_back_le(p, v.s, x.pc, x.pos, aux);
            lemma_rep_back_ge(p, v.s, x.pc, x.pos, aux, m);
            lemma_rep_ascii(p, v, x, rep_back(p, v.s, x.pc, x.pos, aux), rest, (fuel - 1) as nat, m);
        },
        // A group's mark (VS-group): on past a negative lookaround's end,
        // or on backtracking.
        ChoiceC::Mark(x, k) => if mark_neg(p, x, k) {
            lemma_run_ascii(p, v, moved(x, p.insts@[x.pc]->end as int + 1, x.pos), rest, fuel, m);
        } else if fuel > 0 {
            lemma_back_ascii(p, v, rest, (fuel - 1) as nat, m);
        },
        // `vm_back_c` specifies no verb's choice point (VS-verbs).
        ChoiceC::Verb(..) | ChoiceC::Rec(..) => {},
    }
}

/// [`lemma_run_ascii`] after a repeat answered `r`.
pub(crate) proof fn lemma_rep_ascii(
    p: Program<u8>,
    v: AttemptView<u8>,
    c: Config,
    r: RepNext,
    stack: Seq<ChoiceC>,
    fuel: nat,
    m: int,
)
    requires
        ascii_from(v.s, m - 1),
        0 <= m,
        anchors_ok(p),
        0 <= v.floor,
        places_ok(c, stack),
        places_le(c, stack, v.s.len() as int),
        places_ge(p, c, stack, m),
        rep_ok(r),
        rep_le(r, v.s.len() as int),
        rep_ge(p, r, m),
    ensures
        vm_rep_c(nonutf(p), v, c, r, stack, fuel) == vm_rep_c(p, v, c, r, stack, fuel),
    decreases fuel, 2nat,
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
    match r {
        RepNext::Go(e, ch) => {
            let st = push_lift(stack, ch, c);
            let n = moved(c, c.pc + 2, e);
            assert(places_ok(n, st)) by {
                assert forall|i: int| 0 <= i < st.len() implies snap(#[trigger] st[i]).pos >= 0 && (st[i] matches ChoiceC::Rep(
                    _,
                    aux,
                ) ==> aux >= 0) by {
                    if i < stack.len() {
                        assert(st[i] == stack[i]);
                    } else {
                        assert(st[i] == lift(ch->0, c));
                    }
                }
            }
            assert(places_le(n, st, v.s.len() as int)) by {
                assert forall|i: int| 0 <= i < st.len() implies snap(#[trigger] st[i]).pos <= v.s.len() by {
                    if i < stack.len() {
                        assert(st[i] == stack[i]);
                    } else {
                        assert(st[i] == lift(ch->0, c));
                    }
                }
            }
            assert(places_ge(p, n, st, m)) by {
                assert forall|i: int| 0 <= i < st.len() implies snap(#[trigger] st[i]).pos >= m && (st[i] matches ChoiceC::Rep(
                    x,
                    aux,
                ) ==> (greedy_at(p, x.pc) ==> aux >= m)) by {
                    if i < stack.len() {
                        assert(st[i] == stack[i]);
                    } else {
                        assert(st[i] == lift(ch->0, c));
                    }
                }
            }
            lemma_run_ascii(p, v, n, st, fuel, m);
        },
        RepNext::Fail => lemma_back_ascii(p, v, stack, fuel, m),
        RepNext::Stuck => {},
    }
}

// ---- The read-set theorem (#835) ----
//
// BT-U above needs every unit of the window from `m - 1` on below 0x80.
// The code of a UTF program bails at the first unit at or above 0x80 it
// reads (statement 16's bail class), so the runs it answers for are those
// whose reads are below 0x80, wherever the units it does not read are; a
// caseless backreference's compare may also read a subject unit at or
// above 0x80 in a mismatch UTF mode decides alike ([`refi_rd`], #1440).
// [`lemma_run_view`] is BT-U over that read set: [`reads_ascii`], a run
// of `nonutf(p)` whose reads that UTF mode could decide otherwise are
// below 0x80, is `p`'s run on any subject. No place
// falls below the floor ([`places_ge`]) and `\b` reads before its place
// only above it, so no read falls below the floor either.

/// `across_char_spec` stops within the window.
proof fn lemma_across_le(s: Seq<u8>, q: int)
    requires
        q <= s.len(),
    ensures
        across_char_spec(s, q) <= s.len(),
    decreases s.len() - q,
{
    if 0 <= q < s.len() && s[q].spec_continuation() {
        lemma_across_le(s, q + 1);
    }
}

/// Unit `i` of `s`, where there is one, is below 0x80.
pub(crate) open spec fn ascii_at(s: Seq<u8>, i: int) -> bool {
    0 <= i < s.len() ==> s[i] < 0x80
}

/// Every unit of `s` from `a` to `e` is below 0x80.
pub(crate) open spec fn ascii_span(s: Seq<u8>, a: int, e: int) -> bool {
    forall|i: int| a <= i < e ==> #[trigger] ascii_at(s, i)
}

/// What a caseless backreference's compare through the tables `t`
/// (VS-ref-i) reads that UTF mode could decide otherwise (BT-ref-iU): the
/// group's text `whole[b..e]` against the window `s` at `pos`, a pair of
/// units a turn while there is a unit of the window left, the group's
/// unit below 0x80, and the window's below 0x80 too unless the group's
/// is not `K`, `k`, `S` or `s` (`btsim::kkss`) and their lower cases
/// differ (#1440), up to the first pair whose lower cases differ. The
/// code's bail check reads both units of each pair it compares
/// (`btsim::refi_bail_insns`).
pub(crate) open spec fn refi_rd(t: Seq<u8>, s: Seq<u8>, whole: Seq<u8>, pos: int, b: int, e: int) -> bool
    decreases e - b,
{
    if b >= e || !(0 <= pos < s.len()) || !(0 <= b < whole.len()) {
        true
    } else {
        &&& whole[b] < 0x80
        &&& s[pos] < 0x80 || (!super::btsim::kkss(whole[b] as int) && lower_unit_spec(t, s[pos] as u32)
            != lower_unit_spec(t, whole[b] as u32))
        &&& lower_unit_spec(t, s[pos] as u32) == lower_unit_spec(t, whole[b] as u32) ==> refi_rd(
            t,
            s,
            whole,
            pos + 1,
            b + 1,
            e,
        )
    }
}

/// What the backreference `inst` of `q` reads at `c` that UTF mode could
/// decide otherwise beyond the copy it takes ([`reads_ascii`]): for a
/// caseless `Backref` (BT-ref-iU), a position inside the window and the
/// pairs of its compare ([`refi_rd`]); nothing for any other.
pub(crate) open spec fn ref_reads(q: Program<u8>, v: AttemptView<u8>, c: Config, inst: Inst) -> bool {
    match inst {
        Inst::Backref { group, caseless } => caseless ==> 0 <= c.pos <= v.s.len() && match crate::vm::spec::ref_span_c(
            c.slots,
            group as int,
        ) {
            Some((b, e)) => 0 <= b <= e <= v.whole.len() ==> refi_rd(q.tables@, v.s, v.whole, c.pos, b, e),
            None => true,
        },
        _ => true,
    }
}

/// What the anchor `a` reads at `pos` of `s` that a window cut at `pos`
/// could decide otherwise (#835): multiline `^` without
/// `PCRE2_ALT_CIRCUMFLEX` past the start holds nowhere at the window's
/// end, so the code reads the unit at the position (`btsim::peek_insns`).
/// The other anchors test the true end, or read the unit at the position
/// or the one before it.
pub(crate) open spec fn anchor_reads(a: Anchor, s: Seq<u8>, pos: int) -> bool {
    a == (Anchor::CircMultiline { alt_circumflex: false }) && 0 < pos ==> ascii_at(s, pos)
}

/// A local item that reads the character at its place, which in UTF mode
/// may take more than one unit: all but `\C` and a literal, which compare
/// units in either mode.
pub(crate) open spec fn char_item(inst: Inst) -> bool {
    local_item(inst) && !(inst is AnyUnit) && !(inst is Literal)
}

/// What the local item `inst` of `q` (a program outside UTF mode) reads at
/// `pos` of `s` that UTF mode could decide otherwise: a character item's
/// unit, and when `.` matches, the unit after it too (#835): in UTF mode
/// `.` steps over the continuation units that follow its unit, which a
/// unit below 0x80 there rules out on any subject. `\C`'s unit and the
/// units of a literal that matches are read too, though either mode reads
/// them alike: the code reads every unit through the class map, and a run
/// whose units are all below 0x80 stops before a fragment's end, whose
/// unit is not (`btcut`).
pub(crate) open spec fn item_reads(q: Program<u8>, s: Seq<u8>, pos: int, inst: Inst) -> bool {
    match inst {
        Inst::Literal(_) => local_item_spec(q, s, pos, inst) matches Some(e) ==> ascii_span(s, pos, e),
        Inst::AnyUnit => ascii_at(s, pos),
        Inst::Any | Inst::AnyNotNewline => ascii_at(s, pos) && (local_item_spec(q, s, pos, inst) is Some ==> ascii_at(
            s,
            pos + 1,
        )),
        _ => ascii_at(s, pos),
    }
}

/// What [`reads_ascii`] asks of a lone local item `inst` of `q` at `pos`:
/// its [`item_reads`], or (VS-narrow, #1936) a narrow item
/// (`btnarrow::narrow`) at a unit at or above 0x80, where it fails in
/// UTF mode and outside it alike (`btnarrow::lemma_narrow_none`). A
/// repeat's item and a look body keep [`item_reads`]. A lone `PropWide`
/// (BT-propw, #2094) reads its units by immediates and never bails, and
/// steps the same in either mode (`spec_propw::lemma_propw_mode`), so it
/// asks nothing.
pub(crate) open spec fn item_reads_n(q: Program<u8>, s: Seq<u8>, pos: int, inst: Inst) -> bool {
    item_reads(q, s, pos, inst) || (super::btnarrow::narrow(q, inst) && 0 <= pos < s.len() && s[pos] >= 0x80)
        || inst is PropWide
}

/// What the run of the local item `item` from `pos`, taken at most `want`
/// times, reads ([`take_run`]): each try's [`item_reads`], the one that
/// fails included.
#[verifier::opaque]
pub(crate) open spec fn run_reads(q: Program<u8>, s: Seq<u8>, item: Inst, pos: int, want: nat) -> bool
    decreases want,
{
    if want == 0 {
        true
    } else {
        item_reads(q, s, pos, item) && match local_item_spec(q, s, pos, item) {
            Some(e) => run_reads(q, s, item, e, (want - 1) as nat),
            None => true,
        }
    }
}

/// What the `RepeatOne { min, max, mode }` at `pc` reads in its step at
/// `pos` ([`rep_start`]): its run, unless it fails at once on the units
/// left.
pub(crate) open spec fn rep_reads(q: Program<u8>, s: Seq<u8>, pc: int, pos: int, min: u32, max: u32, mode: RepeatMode) -> bool {
    rep_local(q, pc) && !rep_quick_fail(q, s, pos, min, q.insts@[pc + 1]) ==> run_reads(
        q,
        s,
        q.insts@[pc + 1],
        pos,
        crate::vm::spec::rep_want(min, max, mode),
    )
}

/// The `RepeatOne` at `pc` repeats a literal, in a program without the
/// lazy cut (BT-rep-lit, #2002): its run reads its units by immediates
/// and steps the same in either mode ([`lemma_take_lit_mode`]), so its
/// reads need not be below 0x80. Under the lazy cut they still must
/// (`btcut`): a literal's units may cross the fragment's end.
pub(crate) open spec fn rlit_free(q: Program<u8>, pc: int) -> bool {
    (q.insts@[pc + 1] is Literal || pwrep_free(q, pc)) && !lazy_cut(q)
}

/// The `RepeatOne` at `pc` is a possessive one over a `PropWide`
/// (BT-propw S2b): its run reads its units by immediates and never bails,
/// and steps the same in either mode ([`lemma_take_lit_mode`]); it pushes
/// no choice point.
pub(crate) open spec fn pwrep_free(q: Program<u8>, pc: int) -> bool {
    &&& q.insts@[pc] matches Inst::RepeatOne { mode, .. } && mode == RepeatMode::Possessive
    &&& q.insts@[pc + 1] is PropWide
}

/// A literal's run reads no mode: the same in a program and outside UTF
/// mode (BT-rep-lit); and a `PropWide`'s (BT-propw S2b).
pub(crate) proof fn lemma_take_lit_mode(p: Program<u8>, s: Seq<u8>, item: Inst, pos: int, want: nat)
    requires
        item is Literal || item is PropWide,
    ensures
        take_run(nonutf(p), s, item, pos, want) == take_run(p, s, item, pos, want),
    decreases want,
{
    reveal_with_fuel(take_run, 2);
    let q = nonutf(p);
    if item is PropWide {
        crate::vm::spec_propw::lemma_propw_mode(q, p, s, pos, 0, item->PropWide_prop, item->PropWide_negated);
    }
    assert(local_item_spec(q, s, pos, item) == local_item_spec(p, s, pos, item));
    if want > 0 {
        if let Some(e) = local_item_spec(p, s, pos, item) {
            lemma_take_lit_mode(p, s, item, e, (want - 1) as nat);
        }
    }
}

/// What backtracking onto `Rep(pc, pos, _)` reads ([`rep_back`]): a lazy
/// repeat's next try. A greedy one steps back over units its run read
/// ([`frame_ok`]).
pub(crate) open spec fn back_reads(q: Program<u8>, s: Seq<u8>, pc: int, pos: int) -> bool {
    rep_local(q, pc) && !greedy_at(q, pc) ==> item_reads(q, s, pos, q.insts@[pc + 1])
}

/// What `\b` reads at `pos` of `s` with floor `floor`: the unit before
/// `pos` when it is past the floor, and the unit at `pos`.
pub(crate) open spec fn wb_reads(s: Seq<u8>, floor: int, pos: int) -> bool {
    &&& floor < pos ==> 0 < pos <= s.len() && s[pos - 1] < 0x80
    &&& ascii_at(s, pos)
}

/// What the one-step lookaround at `pc` of `q` (a program outside UTF
/// mode) reads at `pos` that UTF mode could decide otherwise (VS-look-U):
/// a lookahead its body's [`look_body_reads`] at the position; a lookbehind of
/// `max` units, the position inside the window and, with `max` units
/// above the floor, the unit before the position below 0x80 (the code's
/// guard, `btsim::look_at_insns`), every one of the `max` before it for a
/// body `vm::spec::look1_utf_body` does not admit (the wide guard,
/// `btlookn::look1_wide`, BT-look1-un), and its body's reads `max` units
/// back.
pub(crate) open spec fn look_reads(q: Program<u8>, v: AttemptView<u8>, pc: int, pos: int) -> bool {
    match q.insts@[pc] {
        Inst::LookStart { look, .. } => match look.kind {
            LookKind::Behind { max, .. } => pos <= v.s.len() && (v.floor + max as int <= pos ==> 0 < pos && (if super::btlookn::look1_wide(q, pc) {
                super::btlookn::ascii_back(v.s, pos, max as int)
            } else {
                v.s[pos - 1] < 0x80
            })
                && item_reads(q, v.s, pos - max as int, q.insts@[pc + 1])),
            _ => look_body_reads(q, v.s, pos, q.insts@[pc + 1]),
        },
        _ => true,
    }
}

/// What a one-step lookahead's body reads at `pos` (BT-look1-dot, #2377):
/// its [`item_reads`], but for `.`, of which a lookahead reads only
/// whether it matches: its unit, below 0x80 (the body's unit test, which
/// bails at the bail class). `.` with DOTALL matches in either mode where
/// there is a unit; `.` without it is decided by its unit, which answers a
/// newline alike in either mode. The continuation units past it, which
/// [`item_reads`] reads where the position moves on, are never read.
/// (Under the lazy cut, `btcut::lemma_look1_cut`, the unit is what keeps
/// the position off the cut.)
pub(crate) open spec fn look_body_reads(q: Program<u8>, s: Seq<u8>, pos: int, inst: Inst) -> bool {
    match inst {
        Inst::Any | Inst::AnyNotNewline => ascii_at(s, pos),
        _ => item_reads(q, s, pos, inst),
    }
}

/// A one-step lookahead's body `.` (BT-look1-dot, #2377) whose
/// [`look_body_reads`] hold matches at `pos` in UTF mode exactly where it
/// does outside it.
pub(crate) proof fn lemma_dot_matches(p: Program<u8>, s: Seq<u8>, pos: int, inst: Inst)
    requires
        inst is Any || inst is AnyNotNewline,
        look_body_reads(nonutf(p), s, pos, inst),
    ensures
        (local_item_spec(nonutf(p), s, pos, inst) is Some) == (local_item_spec(p, s, pos, inst) is Some),
{
    reveal(newline_at_spec);
}

/// Every read of the run of `q` (a program outside UTF mode) from `c` with
/// the choice points `stack` and `fuel` steps, that UTF mode could decide
/// otherwise, is below 0x80: [`vm_run_c`]'s recursion, with each step's
/// reads ([`item_reads`], [`rep_reads`], [`back_reads`], [`wb_reads`]).
/// An anchor reads none but [`anchor_reads`]: with [`anchors_ok`] it
/// answers alike in both modes. A case-sensitive backreference compares
/// units, alike in both modes; the units of a copy it takes are read too,
/// as a fragment's end could decide them otherwise (`btcut`, #835).
#[verifier::opaque]
pub(crate) open spec fn reads_ascii(q: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat) -> bool
    decreases fuel, 0nat,
{
    if fuel == 0 || !(0 <= c.pc < q.insts@.len()) {
        true
    } else {
        let f = (fuel - 1) as nat;
        let inst = q.insts@[c.pc];
        let pos = c.pos;
        match inst {
            Inst::Jump(t) => reads_ascii(q, v, moved(c, t as int, pos), stack, f),
            Inst::Split { first, second } => reads_ascii(
                q,
                v,
                moved(c, first as int, pos),
                stack.push(ChoiceC::At(moved(c, second as int, pos))),
                f,
            ),
            Inst::Fail => reads_back(q, v, stack, f),
            Inst::Match => if match_ok(state_view(v, c), pos) {
                true
            } else {
                reads_back(q, v, stack, f)
            },
            Inst::Assert(a) => anchor_reads(a, v.s, pos) && if anchor_spec(
                a,
                v.s,
                v.whole,
                v.true_end,
                v.notbol,
                v.noteol,
                v.start_offset,
                q.newline,
                q.utf,
                pos,
            ) {
                reads_ascii(q, v, moved(c, c.pc + 1, pos), stack, f)
            } else {
                reads_back(q, v, stack, f)
            },
            Inst::WordBoundary { negated } => wb_reads(v.s, v.floor, pos) && if boundary_spec(
                q.tables,
                v.s,
                v.floor,
                q.utf,
                pos,
                negated,
            ) {
                reads_ascii(q, v, moved(c, c.pc + 1, pos), stack, f)
            } else {
                reads_back(q, v, stack, f)
            },
            Inst::UcpWordBoundary { negated } => wb_reads(v.s, v.floor, pos) && if ucp_boundary_spec(
                v.s,
                v.floor,
                q.utf,
                pos,
                negated,
            ) {
                reads_ascii(q, v, moved(c, c.pc + 1, pos), stack, f)
            } else {
                reads_back(q, v, stack, f)
            },
            Inst::LookStart { .. } => if look1_at(q, c.pc) {
                look_reads(q, v, c.pc, pos) && if look1_holds(q, v, c.pc, pos) {
                    reads_ascii(q, v, moved(c, c.pc + 3, pos), stack, f)
                } else {
                    reads_back(q, v, stack, f)
                }
            } else {
                // A group (BT-lbu): the reads of where its step goes.
                reads_grp(q, v, c, stack, f)
            },
            Inst::Backref { .. } | Inst::BackrefList { .. } => ref_reads(q, v, c, inst) && match ref_next_c(q, v, c, inst) {
                Some(Some(e)) => ascii_span(v.s, pos, e) && reads_ascii(q, v, moved(c, c.pc + 1, e), stack, f),
                Some(None) => reads_back(q, v, stack, f),
                None => true,
            },
            // BT-refu-wide: a `BackrefWide` steps the same in either mode
            // and only in a program without a lazy cut; the reads of
            // where it goes.
            Inst::BackrefWide { .. } => match ref_next_c(q, v, c, inst) {
                Some(Some(e)) => reads_ascii(q, v, moved(c, c.pc + 1, e), stack, f),
                Some(None) => reads_back(q, v, stack, f),
                None => true,
            },
            // A condition on the capture state (BT-cond) or on the
            // recursion (BT-condR-u), a counted group's test or an
            // empty-iteration check (BT-count) reads no unit: the reads of
            // where it goes, as `vm_run_cv` steps (BT-u-cv).
            Inst::Cond { .. } => match cond_next_r(q, c, stack, inst) {
                Some(t) => reads_ascii(q, v, moved(c, t, pos), stack, f),
                None => true,
            },
            Inst::Repeat { .. } | Inst::NullCheck { .. } => match count_next_c(c, inst) {
                Some((t, x)) => reads_ascii(q, v, moved(c, t, pos), count_stack(stack, x), f),
                None => true,
            },
            // An unnamed verb (BT-verbs-u) reads no unit: the reads of
            // where it goes, its choice point pushed, as `vm_run_cv`
            // steps. An unnamed `(*ACCEPT)` (BT-accept-u S1) reads none:
            // [`reads_accept`]'s.
            Inst::Verb { .. } => if crate::vm::spec::verb_kind(q, c.pc) is Some {
                reads_ascii(q, v, moved(c, c.pc + 1, pos), stack.push(ChoiceC::Verb(c)), f)
            } else if crate::vm::spec::mark_name(q, c.pc) is Some || crate::vm::spec::skip_named(q, c.pc) is Some {
                // BT-verbs-mu: a mark-setting verb or a `(*SKIP:NAME)`
                // reads no unit: the reads of where it goes, its choice
                // point pushed with the mark set, as `spec::vm_run_cm`
                // steps.
                reads_ascii(
                    q,
                    v,
                    moved(crate::vm::spec::mark_set(q, c), c.pc + 1, pos),
                    stack.push(ChoiceC::Verb(crate::vm::spec::mark_set(q, c))),
                    f,
                )
            } else {
                crate::vm::spec::accept_at(q, c.pc) ==> reads_accept(q, v, c, stack, f)
            },
            Inst::Recurse { .. } => super::btutf_rec::reads_call(q, v, c, stack, f),
            Inst::GroupEnd { .. } => super::btutf_rec::reads_end(q, v, c, stack, f),
            // A callout point (BT-callout-u) reads no unit: the reads of
            // the next instruction, as `vm_run_cv` steps.
            Inst::Callout(_) => reads_ascii(q, v, moved(c, c.pc + 1, pos), stack, f),
            // BT-rep-lit: a literal's run reads its units by immediates.
            // BT-R-rep-utf: a repeat of the view's `NlWide` steps the same
            // in either mode (`nlrep::lemma_nlw_rep_mode`); the reads of
            // where it goes.
            Inst::RepeatOne { min, max, mode } => if crate::vm::nlrep::nlw_rep(q, c.pc) {
                reads_rep(q, v, c, crate::vm::nlrep::nrep_start(q, v.s, c.pc, pos, min, max, mode), stack, f)
            } else if crate::vm::xrep::xg_rep(q, c.pc) {
                // BT-X-rep-utf: a `\X` repeat's run reads each cluster's
                // units (`btxgrep::xrun_reads`), as far as it wants and
                // as far as its minimum; the reads after its answer.
                super::btxgrep::xrun_reads(v.s, pos, crate::vm::spec::rep_want(min, max, mode))
                    && super::btxgrep::xrun_reads(v.s, pos, min as nat) && reads_rep(
                    q,
                    v,
                    c,
                    crate::vm::xrep::xrep_start(q, v.s, v.floor, c.pc, pos, min, max, mode),
                    stack,
                    f,
                )
            } else {
                (rlit_free(q, c.pc) || rep_reads(q, v.s, c.pc, pos, min, max, mode)) && reads_rep(
                    q,
                    v,
                    c,
                    rep_start(q, v.s, c.pc, pos, min, max, mode),
                    stack,
                    f,
                )
            },
            // BT-wide: a `LiteralAlt` reads its units by immediates, in
            // either mode; the reads of where it goes.
            Inst::LiteralAlt { first, count } => match crate::vm::spec_lalt::lalt_spec(q.literals@, v.s, pos, first, count) {
                Some(e) => reads_ascii(q, v, moved(c, c.pc + 1, e), stack, f),
                None => reads_back(q, v, stack, f),
            },
            // VS-wany: an `AnyWide` steps the same in either mode
            // (`spec::lemma_wany_mode`); the reads of where it goes.
            Inst::AnyWide { nl } => match crate::vm::spec::wany_spec(q, v.s, pos, nl) {
                Some(e) => reads_ascii(q, v, moved(c, c.pc + 1, e), stack, f),
                None => reads_back(q, v, stack, f),
            },
            // VS-nlw: an `NlWide` steps the same in either mode
            // (`spec::lemma_nlw_mode`); the reads of where it goes.
            Inst::NlWide => match crate::vm::spec::nlw_next(q, v, pos) {
                Some(e) => reads_ascii(q, v, moved(c, c.pc + 1, e), stack, f),
                None => reads_back(q, v, stack, f),
            },
            // BT-sr-u: a script run's check reads the units from its start
            // to the position (`btsru::sr_reads`), for its cost in fuel as
            // `vm_run_cv` steps; the reads of where it goes.
            Inst::ScriptRun { reg } => fuel >= crate::vm::spec::sr_cost(c, reg) ==> super::btsru::sr_reads(v.s, c, reg)
                && match crate::vm::spec::sr_next(q, v, c, reg) {
                Some(ok) => if ok {
                    reads_ascii(q, v, moved(c, c.pc + 1, pos), stack, (fuel - crate::vm::spec::sr_cost(c, reg)) as nat)
                } else {
                    reads_back(q, v, stack, (fuel - crate::vm::spec::sr_cost(c, reg)) as nat)
                },
                None => true,
            },
            // BT-X: a lone `\X` reads its unit and the one after it
            // (`btxg::xg_reads`); the reads of where it goes.
            Inst::ExtGrapheme => super::btxg::xg_reads(v.s, pos) && match crate::vm::spec::xg_next(q, v, pos) {
                Some(e) => reads_ascii(q, v, moved(c, c.pc + 1, e), stack, f),
                None => reads_back(q, v, stack, f),
            },
            _ => if local_item(inst) {
                item_reads_n(q, v.s, pos, inst) && match local_item_spec(q, v.s, pos, inst) {
                    Some(e) => reads_ascii(q, v, moved(c, c.pc + 1, e), stack, f),
                    None => reads_back(q, v, stack, f),
                }
            } else if state_inst(inst) {
                match state_step(inst, c) {
                    Some(n) => reads_ascii(q, v, n, stack, f),
                    None => true,
                }
            } else {
                // A group lookaround's end (BT-lbu): as its start's; an
                // atomic group's start or end (BT-atomic-u) likewise.
                inst is LookEnd || inst is AtomicStart || inst is AtomicEnd ==> reads_grp(q, v, c, stack, f)
            },
        }
    }
}

/// [`reads_ascii`] for backtracking ([`vm_back_c`]).
#[verifier::opaque]
pub(crate) open spec fn reads_back(q: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, fuel: nat) -> bool
    decreases fuel, 1nat,
{
    if stack.len() == 0 {
        true
    } else {
        match stack.last() {
            ChoiceC::At(x) => reads_ascii(q, v, x, stack.drop_last(), fuel),
            ChoiceC::Rep(x, aux) => if fuel == 0 {
                true
            } else if crate::vm::spec_vlb::retry_x(q, x) {
                // A variable-length lookbehind's retry (BT-vlb-u), as
                // `vm_back_cv` steps: it reads no unit, its frame
                // carrying the unit it moves onto ([`frame_ok`],
                // `spec_vlbu::retry_ok`); the reads of where it goes.
                match crate::vm::spec_vlb::retry_step(q, v, x, aux, stack.drop_last()) {
                    crate::vm::spec::GroupNext::Go(n, st) => reads_ascii(q, v, n, st, (fuel - 1) as nat),
                    crate::vm::spec::GroupNext::Back(st) => reads_back(q, v, st, (fuel - 1) as nat),
                    crate::vm::spec::GroupNext::Stuck => true,
                }
            } else if crate::vm::nlrep::nlw_rep(q, x.pc) {
                // BT-R-rep-utf: as at its start.
                reads_rep(q, v, x, crate::vm::nlrep::nrep_back(q, v.s, x.pc, x.pos, aux), stack.drop_last(), (fuel - 1) as nat)
            } else if crate::vm::xrep::xg_rep(q, x.pc) {
                // BT-X-rep-utf: a `\X` repeat's give-back or next cluster
                // (`btxgrep::xback_reads`); the reads after its answer.
                super::btxgrep::xback_reads(q, v, x, aux) && reads_rep(
                    q,
                    v,
                    x,
                    crate::vm::xrep::xrep_back(q, v.s, v.floor, x.pc, x.pos, aux),
                    stack.drop_last(),
                    (fuel - 1) as nat,
                )
            } else {
                back_reads(q, v.s, x.pc, x.pos) && reads_rep(
                    q,
                    v,
                    x,
                    rep_back(q, v.s, x.pc, x.pos, aux),
                    stack.drop_last(),
                    (fuel - 1) as nat,
                )
            },
            // A lookaround group's mark (VS-group, BT-lbu): as `vm_back_c`
            // steps, and an atomic group's (BT-atomic-u), which it pops; an
            // assertion condition's (BT-look-cond-u S2a), whose positive
            // one's failed body sends it to its "no" branch, as
            // `vm_back_cv` steps; a variable-length lookbehind's
            // (BT-vlb-u), which steps as a group's: below its retries, a
            // negative one's body failed at every length; a
            // scan_substring's or a non-atomic lookaround's, and a restore
            // or closed marker (BT-scs-u, `btutf_scs::mark_ok`), each
            // popped as a group's, a restore marker putting its view back
            // (`spec_scs::rs_view`, as `vm_back_cv`'s `spec_scs::back_view`);
            // no other mark.
            ChoiceC::Mark(x, k) => (k is Atomic || k is Look && (crate::vm::spec::look_gc_at(q, x.pc)
                || crate::vm::spec_vlb::look_v_at(q, x.pc)) || super::btutf_scs::mark_ok(q, x, k)) && if mark_neg(q, x, k) {
                reads_ascii(q, v, moved(x, q.insts@[x.pc]->end as int + 1, x.pos), stack.drop_last(), fuel)
            } else if crate::vm::spec::mark_cond(q, x, k) {
                reads_ascii(q, v, moved(x, crate::vm::spec::cond_target(q, x.pc, false), x.pos), stack.drop_last(), fuel)
            } else if fuel == 0 {
                true
            } else if crate::vm::spec_scs::is_restore(ChoiceC::Mark(x, k)) {
                reads_back(q, crate::vm::spec_scs::rs_view(v, x), stack.drop_last(), (fuel - 1) as nat)
            } else {
                reads_back(q, v, stack.drop_last(), (fuel - 1) as nat)
            },
            ChoiceC::Rec(..) => super::btutf_rec::reads_rec_back(q, v, stack, fuel),
            // A verb's choice point (BT-verbs-u), as `vm_back_cv` steps: a
            // marker is passed over, a cutting verb with no boundary
            // ends the attempt, and one with a boundary goes on below it.
            // Every cut is guarded (a `(*THEN)`'s since S2b, the others'
            // since BT-look-cond-u S3): only where its dynamic boundary is
            // its static one under every context map ([`cut_static`]),
            // which the bridge establishes (`btutf_ctx::lemma_ca_cut`)
            // and the code's side, which cuts at the static one, takes
            // (`lemma_reads_vback`).
            ChoiceC::Verb(x) => if fuel == 0 {
                true
            } else {
                match crate::vm::spec::verb_kind(q, x.pc) {
                    Some(k) => if k is Branch || k is GroupEnd {
                        reads_back(q, v, stack.drop_last(), (fuel - 1) as nat)
                    } else {
                        let b = crate::vm::spec::verb_boundary(q, stack.drop_last(), k is Then, x.pc, 0);
                        if b < 0 {
                            true
                        } else {
                            cut_static(q, stack.drop_last(), x) ==> reads_back(
                                q,
                                v,
                                stack.subrange(0, b + 1),
                                (fuel - 1) as nat,
                            )
                        }
                    },
                    // BT-verbs-mu: a named verb's, as `spec::vm_back_cm`
                    // steps it ([`reads_vback_m`]).
                    None => reads_vback_m(q, v, stack.drop_last(), x, (fuel - 1) as nat),
                }
            },
        }
    }
}

/// [`reads_back`] onto a named verb's choice point `x` over `rest`
/// (BT-verbs-mu), as `spec::vm_back_cm` steps it with `fuel` left: a
/// `(*MARK)`'s passed over; a named `(*COMMIT)`, `(*PRUNE)` or `(*THEN)`
/// cut at its boundary, where the code's static one is it
/// ([`cut_static_m`](super::btutf_ctx::cut_static_m)); a `(*SKIP:NAME)`'s
/// search going back below the mark it found, or below the inert verbs
/// with none (`spec::skip_next`); an inert one's (`spec::inert_at`)
/// passed over. It ends the attempt otherwise, reading nothing more.
#[verifier::opaque]
pub(crate) open spec fn reads_vback_m(q: Program<u8>, v: AttemptView<u8>, rest: Seq<ChoiceC>, x: Config, fuel: nat) -> bool
    decreases fuel, 2nat,
{
    match crate::vm::spec::verb_kind_m(q, x.pc) {
        Some(k) => if k is Branch || k is GroupEnd || k is Mark {
            reads_back(q, v, rest, fuel)
        } else {
            let b = crate::vm::spec::verb_boundary(q, rest, k is Then, x.pc, 0);
            b < 0 || (super::btutf_ctx::cut_static_m(q, rest, x) ==> reads_back(q, v, rest.subrange(0, b + 1), fuel))
        },
        // A search that finds no mark: the code passes over the choice
        // point (the ignore template, `btskipn::skipi_insns`), as
        // `spec::vm_back_cm` does over the stack made inert, beside
        // recursion too (BT-verbs-mur part 2, #2463): there the
        // recursion-aware ignore template (`btskipn::skipir_insns`) bails
        // where its scan meets a call's or a return's frame, and goes on
        // below the choice point otherwise.
        None => match crate::vm::spec::skip_named(q, x.pc) {
            Some(n) => if crate::vm::spec::skip_search(q, rest, n) is NotFound {
                reads_back(q, v, rest,fuel)
            } else {
                match crate::vm::spec::skip_next(q, rest, n) {
                    crate::vm::spec::SkipNext::Back(st) => reads_back(q, v, st, fuel),
                    _ => true,
                }
            },
            None => crate::vm::spec::inert_at(q, x.pc) ==> reads_back(q, v, rest, fuel),
        },
    }
}

/// [`reads_ascii`] after a repeat answered `r` ([`vm_rep_c`]).
#[verifier::opaque]
pub(crate) open spec fn reads_rep(q: Program<u8>, v: AttemptView<u8>, c: Config, r: RepNext, stack: Seq<ChoiceC>, fuel: nat) -> bool
    decreases fuel, 2nat,
{
    match r {
        RepNext::Go(e, ch) => reads_ascii(q, v, moved(c, c.pc + 2, e), push_lift(stack, ch, c), fuel),
        RepNext::Fail => reads_back(q, v, stack, fuel),
        RepNext::Stuck => true,
    }
}

/// [`reads_ascii`] at a group's start or end (VS-group, BT-lbu,
/// `vm::spec::group_step`): the reads of where the step goes, as
/// [`vm_run_c`] takes it; a group's step reads no unit, but a
/// lookbehind's start going into its body keeps the units it walks back
/// over below 0x80 (`btutfg::grp_back`, BT-lbu-c, the code's wide guard).
/// Opaque, so that
/// the proofs that unfold [`reads_ascii`] do not carry `group_step`
/// ([`lemma_grp_reads`] states it).
#[verifier::opaque]
pub(crate) open spec fn reads_grp(q: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat) -> bool
    decreases fuel, 5nat,
{
    super::btutfg::grp_back(q, v, c) && match crate::vm::spec::group_step(q, v, c, stack) {
        crate::vm::spec::GroupNext::Go(n, st) => reads_ascii(q, v, n, st, fuel),
        crate::vm::spec::GroupNext::Back(st) => reads_back(q, v, st, fuel),
        // An assertion condition (BT-look-cond-u S2a), as `vm_run_cv`
        // falls through to its step.
        // A condition's step reads no unit.
        crate::vm::spec::GroupNext::Stuck => match crate::vm::spec::cond_step(q, v, c, stack) {
            crate::vm::spec::GroupNext::Go(n, st) => reads_ascii(q, v, n, st, fuel),
            crate::vm::spec::GroupNext::Back(st) => reads_back(q, v, st, fuel),
            // A non-atomic lookaround, a scan_substring or a
            // variable-length lookbehind (BT-scs-u, BT-vlb-u), as
            // `vm_run_cv` falls through to their steps:
            // `btutf_scs::reads_nsv`.
            crate::vm::spec::GroupNext::Stuck => super::btutf_scs::reads_nsv(q, v, c, stack, fuel),
        },
    }
}

/// [`reads_ascii`] at an unnamed `(*ACCEPT)` (BT-accept-u S1, #2092), as
/// `vm_run_cv` steps (`spec::accept_end`, `spec::accept_step`): none
/// where it ends the attempt; else the reads of where it goes, on past a
/// lookaround it ends at the mark's position, or below the cut stack.
/// The step reads no unit. Opaque, so that the proofs that unfold
/// [`reads_ascii`] do not carry `accept_step` ([`lemma_reads_accept`]
/// states it).
#[verifier::opaque]
pub(crate) open spec fn reads_accept(q: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat) -> bool
    decreases fuel, 3nat,
{
    match crate::vm::spec::accept_end(q, v, c, stack) {
        Some(_) => true,
        None => match crate::vm::spec::accept_step(q, v, c, stack) {
            crate::vm::spec::GroupNext::Go(n, st) => reads_ascii(q, v, n, st, fuel),
            crate::vm::spec::GroupNext::Back(st) => reads_back(q, v, st, fuel),
            crate::vm::spec::GroupNext::Stuck => true,
        },
    }
}

/// A greedy repeat's choice point at `pos` with floor `aux` gives back one
/// unit at a time: the units between are inside the window, and none
/// after the floor continues a character.
pub(crate) open spec fn gb_ok(s: Seq<u8>, aux: int, pos: int) -> bool {
    &&& aux < pos ==> 0 <= aux && pos <= s.len()
    &&& forall|i: int| aux < i < pos ==> !(#[trigger] s[i]).spec_continuation()
}

/// The choice point `ch` of `q`'s run: a greedy repeat's of a character
/// item is [`gb_ok`], since its run read those units; a variable-length
/// lookbehind's retry (BT-vlb-u, `spec_vlb::retry_x`) is
/// `spec_vlbu::retry_ok`, since its `LookStart` read the units its later
/// tries start at (`spec_vlbu::vlb_window`).
pub(crate) open spec fn frame_ok(q: Program<u8>, s: Seq<u8>, ch: ChoiceC) -> bool {
    ch matches ChoiceC::Rep(x, aux) ==> (greedy_at(q, x.pc) && char_item(q.insts@[x.pc + 1]) ==> gb_ok(s, aux, x.pos)) && (
    crate::vm::spec_vlb::retry_x(q, x) ==> crate::vm::spec_vlbu::retry_ok(s, x.pos, aux as int))
}

/// Every choice point of `stack` is [`frame_ok`].
pub(crate) open spec fn frames_ok(q: Program<u8>, s: Seq<u8>, stack: Seq<ChoiceC>) -> bool {
    forall|i: int| 0 <= i < stack.len() ==> frame_ok(q, s, #[trigger] stack[i])
}

/// A repeat's answer pushes a choice point [`frame_ok`] holds of.
pub(crate) open spec fn rep_frame_ok(q: Program<u8>, s: Seq<u8>, r: RepNext) -> bool {
    r matches RepNext::Go(_, Some(Choice::Rep(pc, x, aux))) ==> (greedy_at(q, pc) && char_item(q.insts@[pc + 1]) ==> gb_ok(
        s,
        aux,
        x,
    ))
}

/// [`frames_ok`] of a stack with a choice point pushed.
pub(crate) proof fn lemma_frames_push(q: Program<u8>, s: Seq<u8>, stack: Seq<ChoiceC>, ch: ChoiceC)
    requires
        frames_ok(q, s, stack),
        frame_ok(q, s, ch),
    ensures
        frames_ok(q, s, stack.push(ch)),
{
    let st = stack.push(ch);
    assert forall|i: int| 0 <= i < st.len() implies frame_ok(q, s, #[trigger] st[i]) by {
        if i < stack.len() {
            assert(st[i] == stack[i]);
        }
    }
}

/// A unit below 0x80 continues no character.
proof fn lemma_ascii_whole(s: Seq<u8>, i: int)
    requires
        0 <= i < s.len(),
        s[i] < 0x80,
    ensures
        !s[i].spec_continuation(),
        s[i].spec_single(),
{
}

/// A local item at or past `floor` whose [`item_reads`] are below 0x80
/// moves as it does outside UTF mode.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_step_item(p: Program<u8>, s: Seq<u8>, floor: int, pos: int, inst: Inst)
    requires
        floor <= pos,
        local_item(inst),
        item_reads(nonutf(p), s, pos, inst),
    ensures
        local_item_spec(nonutf(p), s, pos, inst) == local_item_spec(p, s, pos, inst),
{
    reveal(char_at_spec);
    reveal(newline_at_spec);
    if 0 <= pos < s.len() && !(inst is AnyUnit) && !(inst is Literal) {
        lemma_ascii_whole(s, pos);
        assert(!(s[pos] == 0x85u8) && !(s[pos] == 0xc2u8) && !(s[pos] == 0xe2u8));
        if (inst is Any || inst is AnyNotNewline) && pos + 1 < s.len() && local_item_spec(nonutf(p), s, pos, inst) is Some {
            assert(s[pos + 1] < 0x80);
            assert(!s[pos + 1].spec_continuation());
            assert(crate::vm::spec::across_char_spec(s, pos + 1) == pos + 1);
        }
    }
}

/// BT-nounit (#1717): a character test no unit passes (a UTF program's
/// caseless character above U+00FF, a class whose every member is above
/// U+00FF) fails at a unit below 0x80 in UTF mode and outside it alike,
/// which is what its code decides there with its empty class set
/// (`btvalidate::lemma_sets_empty`); every unit at or above 0x80 is the
/// bail class's.
pub(crate) proof fn lemma_no_unit_utf(p: Program<u8>, s: Seq<u8>, pos: int, inst: Inst)
    requires
        inst is Char || inst is CharCaseless || inst is NotChar || inst is NotCharCaseless || inst is Class,
        forall|u: int| 0 <= u < 256 ==> !#[trigger] super::btsim::unit_ok(p, inst, 0, u),
        0 <= pos < s.len(),
        s[pos] < 0x80,
    ensures
        local_item_spec(p, s, pos, inst) is None,
        local_item_spec(nonutf(p), s, pos, inst) is None,
{
    reveal(char_at_spec);
    lemma_ascii_whole(s, pos);
    let u = s[pos] as int;
    assert(!super::btsim::unit_ok(p, inst, 0, u));
    assert(char_at_spec(s, p.utf, pos) == Some((s[pos].spec_value(), 1int)));
    assert(char_at_spec(s, false, pos) == Some((s[pos].spec_value(), 1int)));
}

/// A run of a local item from `floor` on whose [`run_reads`] are below
/// 0x80 is its run outside UTF mode: a run never moves back.
proof fn lemma_take_reads(p: Program<u8>, s: Seq<u8>, floor: int, item: Inst, pos: int, want: nat)
    requires
        floor <= pos,
        local_item(item),
        run_reads(nonutf(p), s, item, pos, want),
    ensures
        take_run(nonutf(p), s, item, pos, want) == take_run(p, s, item, pos, want),
    decreases want,
{
    reveal_with_fuel(take_run, 2);
    reveal_with_fuel(run_reads, 2);
    if want > 0 {
        lemma_step_item(p, s, floor, pos, item);
        if let Some(e) = local_item_spec(p, s, pos, item) {
            lemma_item_fwd(p, s, pos, item);
            lemma_take_reads(p, s, floor, item, e, (want - 1) as nat);
        }
    }
}

/// A run that took at least `min` reads, among its own, what the run of
/// `min` reads.
pub(crate) proof fn lemma_reads_prefix(q: Program<u8>, s: Seq<u8>, item: Inst, pos: int, want: nat, min: nat)
    requires
        run_reads(q, s, item, pos, want),
        min <= take_run(q, s, item, pos, want).0,
    ensures
        run_reads(q, s, item, pos, min),
    decreases min,
{
    reveal_with_fuel(take_run, 2);
    reveal_with_fuel(run_reads, 2);
    if min > 0 {
        let e = local_item_spec(q, s, pos, item)->0;
        lemma_reads_prefix(q, s, item, e, (want - 1) as nat, (min - 1) as nat);
    }
}

/// A run of a character item outside UTF mode whose reads are below 0x80
/// takes one unit a try, each inside the window, and the units after its
/// first continue no character: a choice point at its start over its end
/// is [`gb_ok`].
proof fn lemma_run_whole(q: Program<u8>, s: Seq<u8>, item: Inst, pos: int, want: nat)
    requires
        !q.utf,
        char_item(item),
        run_reads(q, s, item, pos, want),
    ensures
        gb_ok(s, pos, take_run(q, s, item, pos, want).1),
    decreases want,
{
    reveal_with_fuel(take_run, 2);
    reveal_with_fuel(run_reads, 2);
    reveal(char_at_spec);
    reveal(newline_at_spec);
    if want > 0 {
        if let Some(e) = local_item_spec(q, s, pos, item) {
            assert(0 <= pos < s.len() && e == pos + 1);
            let w = (want - 1) as nat;
            lemma_run_whole(q, s, item, e, w);
            let end = take_run(q, s, item, e, w).1;
            if e < end {
                lemma_take_bounds_any(q, s, item, e, w);
                assert(local_item_spec(q, s, e, item) is Some);
                assert(item_reads(q, s, e, item));
                lemma_ascii_whole(s, e);
            }
        }
    }
}

/// A run that moves past its start took a try there that matched.
proof fn lemma_take_bounds_any(q: Program<u8>, s: Seq<u8>, item: Inst, pos: int, want: nat)
    requires
        take_run(q, s, item, pos, want).1 != pos,
    ensures
        want > 0,
        local_item_spec(q, s, pos, item) is Some,
{
    reveal_with_fuel(take_run, 2);
}

/// A greedy repeat's choice point, at its run's end with the floor where
/// its minimum ended, is [`gb_ok`].
proof fn lemma_run_gb(q: Program<u8>, s: Seq<u8>, item: Inst, pos: int, want: nat, min: nat)
    requires
        !q.utf,
        char_item(item),
        run_reads(q, s, item, pos, want),
        min <= take_run(q, s, item, pos, want).0,
    ensures
        gb_ok(s, take_run(q, s, item, pos, min).1, take_run(q, s, item, pos, want).1),
    decreases min,
{
    reveal_with_fuel(take_run, 2);
    reveal_with_fuel(run_reads, 2);
    if min == 0 {
        lemma_run_whole(q, s, item, pos, want);
    } else {
        let e = local_item_spec(q, s, pos, item)->0;
        lemma_run_gb(q, s, item, e, (want - 1) as nat, (min - 1) as nat);
    }
}

/// A `RepeatOne`'s step at or past `floor` whose [`rep_reads`] are below
/// 0x80 is its step outside UTF mode,
/// and pushes a choice point [`frame_ok`] holds of. A repeat that fails at
/// once on the units left outside UTF mode (`.` or a full class) takes
/// fewer than its minimum in UTF mode.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_step_rep_start(
    p: Program<u8>,
    s: Seq<u8>,
    floor: int,
    pc: int,
    pos: int,
    min: u32,
    max: u32,
    mode: RepeatMode,
)
    requires
        floor <= pos,
        p.insts@[pc] == (Inst::RepeatOne { min, max, mode }),
        rlit_free(nonutf(p), pc) || rep_reads(nonutf(p), s, pc, pos, min, max, mode),
    ensures
        rep_start(nonutf(p), s, pc, pos, min, max, mode) == rep_start(p, s, pc, pos, min, max, mode),
        rep_frame_ok(nonutf(p), s, rep_start(nonutf(p), s, pc, pos, min, max, mode)),
{
    let q = nonutf(p);
    reveal(rep_local);
    reveal(rep_quick_fail);
    reveal(any_unit_spec);
    if rep_local(p, pc) && (p.insts@[pc + 1] is Literal || pwrep_free(p, pc)) {
        // BT-rep-lit: a literal's run steps the same in either mode.
        let item = p.insts@[pc + 1];
        assert(rep_local(q, pc));
        assert(q.insts@[pc + 1] == item);
        lemma_take_lit_mode(p, s, item, pos, crate::vm::spec::rep_want(min, max, mode));
        lemma_take_lit_mode(p, s, item, pos, min as nat);
    } else if rep_local(p, pc) {
        let item = p.insts@[pc + 1];
        let want = crate::vm::spec::rep_want(min, max, mode);
        assert(rep_local(q, pc));
        assert(q.insts@[pc + 1] == item);
        if rep_quick_fail(q, s, pos, min, item) {
            if !rep_quick_fail(p, s, pos, min, item) {
                lemma_take_le(p, s, item, pos, want);
            }
        } else {
            lemma_take_reads(p, s, floor, item, pos, want);
            let r = take_run(q, s, item, pos, want);
            if r.0 >= min {
                lemma_reads_prefix(q, s, item, pos, want, min as nat);
                lemma_take_reads(p, s, floor, item, pos, min as nat);
                if mode == RepeatMode::Greedy && char_item(item) {
                    lemma_run_gb(q, s, item, pos, want, min as nat);
                }
            }
        }
    }
}

/// Backtracking onto a `RepeatOne`'s choice point at or past `floor` whose
/// [`back_reads`] are below 0x80, [`frame_ok`] of it, is as outside UTF
/// mode: a lazy repeat's next try reads
/// as outside, and a greedy one gives back one unit, no continuation unit
/// before it. Its next choice point is [`frame_ok`] too.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_step_rep_back(p: Program<u8>, s: Seq<u8>, floor: int, pc: int, pos: int, aux: int)
    requires
        floor <= pos,
        back_reads(nonutf(p), s, pc, pos),
        greedy_at(nonutf(p), pc) && char_item(nonutf(p).insts@[pc + 1]) ==> gb_ok(s, aux, pos),
    ensures
        rep_back(nonutf(p), s, pc, pos, aux) == rep_back(p, s, pc, pos, aux),
        rep_frame_ok(nonutf(p), s, rep_back(nonutf(p), s, pc, pos, aux)),
{
    let q = nonutf(p);
    reveal(rep_local);
    if rep_local(p, pc) {
        assert(rep_local(q, pc));
        let item = p.insts@[pc + 1];
        assert(q.insts@[pc + 1] == item);
        if greedy_at(p, pc) {
            if pos > aux && char_item(item) {
                if pos - 1 > aux {
                    assert(!s[pos - 1].spec_continuation());
                }
                assert(crate::vm::spec::back_char_spec(s, pos - 1, aux) == pos - 1);
                assert(give_back_spec(q, s, item, pos, aux) == give_back_spec(p, s, item, pos, aux));
            }
        } else {
            lemma_step_item(p, s, floor, pos, item);
        }
    }
}

/// UCP's `\b` whose [`wb_reads`] are below 0x80 answers as outside UTF
/// mode, as [`lemma_step_wb`]: it reads the same units.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_step_ucp_wb(s: Seq<u8>, floor: int, pos: int, neg: bool)
    requires
        wb_reads(s, floor, pos),
        0 <= floor,
    ensures
        ucp_boundary_spec(s, floor, false, pos, neg) == ucp_boundary_spec(s, floor, true, pos, neg),
{
    reveal(char_before_spec);
    reveal(boundary_char_before_spec);
    reveal(char_at_spec);
    reveal(split_unit_spec);
    if floor < pos {
        lemma_ascii_whole(s, pos - 1);
    }
    if 0 <= pos < s.len() {
        lemma_ascii_whole(s, pos);
    }
}

/// `\b` whose [`wb_reads`] are below 0x80 answers as outside UTF mode.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_step_wb(t: Tables, s: Seq<u8>, floor: int, pos: int, neg: bool)
    requires
        wb_reads(s, floor, pos),
        0 <= floor,
    ensures
        boundary_spec(t, s, floor, false, pos, neg) == boundary_spec(t, s, floor, true, pos, neg),
{
    reveal(char_before_spec);
    reveal(boundary_char_before_spec);
    reveal(char_at_spec);
    reveal(split_unit_spec);
    if floor < pos {
        lemma_ascii_whole(s, pos - 1);
    }
    if 0 <= pos < s.len() {
        lemma_ascii_whole(s, pos);
    }
}

/// A backreference steps alike in both modes: a case-sensitive one reads
/// neither the mode nor the characters (VS-ref), and a caseless `Backref`
/// of a program [`refu_ascii`] holds of, whose compare's pairs are those
/// [`ref_reads`] admits (the group's unit below 0x80, the window's below
/// it or in a mismatch, #1440), answers through the tables (VS-ref-i,
/// `refi_end_c`) as up to Unicode case folding (VS-ref-iU, `refu_end_c`;
/// [`lemma_refu_ascii`]).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_step_ref(p: Program<u8>, v: AttemptView<u8>, c: Config, inst: Inst)
    requires
        ref_ok_u(p, inst),
        ref_reads(nonutf(p), v, c, inst),
    ensures
        ref_next_c(nonutf(p), v, c, inst) == ref_next_c(p, v, c, inst),
{
    let q = nonutf(p);
    assert(q.compile_options == p.compile_options && q.lists == p.lists && q.tables == p.tables);
    if !p.utf {
        assert(q == p);
        return;
    }
    if let Inst::Backref { group, caseless } = inst {
        if caseless {
            let g = group as int;
            let opts = crate::vm::unicode::CaseOpts::spec_from_extra(p.extra_options);
            assert(refu_ascii(p));
            assert(!opts.turkish && !opts.restrict);
            assert(crate::vm::spec::ref_fold_ok(q) && !crate::vm::spec::ref_fold_ok(p) && crate::vm::spec::refu_ok(p));
            if let Some((b, e)) = crate::vm::spec::ref_span_c(c.slots, g) {
                if 0 <= b <= e <= v.whole.len() {
                    lemma_refu_ascii(p.tables@, opts, v.whole, v.s, b, e, c.pos);
                }
            }
        }
    }
}

/// Below 0x80, with the tables' lower-case map ASCII's and no Turkish
/// casing, the Unicode compare of a caseless backreference
/// (`spec::caseless_eq_spec`) is the tables' one
/// (`spec::lower_unit_spec`), under `CASELESS_RESTRICT` or not (BT-refc,
/// #2201): only ASCII letters have another case there, and the caseless
/// sets of `K`, `k`, `S` and `s` add no other character below 0x80
/// (`cg_pcre2_unicode::case::lemma_ascii_case`).
pub(crate) proof fn lemma_eq_ascii(t: Seq<u8>, c: u32, d: u32, opts: crate::vm::unicode::CaseOpts)
    requires
        lcc_ascii(t),
        !opts.turkish,
        c < 0x80,
        d < 0x80,
    ensures
        crate::vm::spec::caseless_eq_spec(c, d, opts) == (lower_unit_spec(t, c) == lower_unit_spec(t, d)),
{
    cg_pcre2_unicode::case::lemma_ascii_case(d);
    assert(t[crate::tables::LCC_OFFSET + c as int] as int == ascii_lower(c as int));
    assert(t[crate::tables::LCC_OFFSET + d as int] as int == ascii_lower(d as int));
    if let Some(set) = cg_pcre2_unicode::case::spec_caseless_set(d) {
        assert(set.len() == 3);
        assert(set.contains(c) <==> (c == set[0] || c == set[1] || c == set[2])) by {
            if set.contains(c) {
                let i = choose|i: int| 0 <= i < set.len() && set[i] == c;
                assert(i == 0 || i == 1 || i == 2);
            }
            if c == set[0] {
                assert(set[0] == c);
            }
            if c == set[1] {
                assert(set[1] == c);
            }
            if c == set[2] {
                assert(set[2] == c);
            }
        }
    }
}

/// A caseless compare's step through the tables `t` (`spec::literal_i_spec`)
/// of the text `whole[b..e]`, not empty, at `pos`: its first unit's lower
/// case at a unit of the window there, and the rest one on.
proof fn lemma_literal_i_step(t: Seq<u8>, s: Seq<u8>, whole: Seq<u8>, pos: int, b: int, e: int)
    requires
        0 <= b < e <= whole.len(),
        0 <= pos <= s.len(),
    ensures
        crate::vm::spec::literal_i_spec(t, s, pos, whole.subrange(b, e)) == (pos < s.len() && lower_unit_spec(t, whole[b] as u32)
            == lower_unit_spec(t, s[pos] as u32) && crate::vm::spec::literal_i_spec(t, s, pos + 1, whole.subrange(b + 1, e))),
{
    reveal(crate::vm::spec::literal_i_spec);
    let lit = whole.subrange(b, e);
    let rest = whole.subrange(b + 1, e);
    assert forall|j: int| 0 <= j < rest.len() implies #[trigger] rest[j] == lit[j + 1] by {}
    if crate::vm::spec::literal_i_spec(t, s, pos, lit) {
        assert(lit[0] == whole[b]);
        assert(lower_unit_spec(t, lit[0].spec_value()) == lower_unit_spec(t, s[pos + 0].spec_value()));
        assert forall|j: int| 0 <= j < rest.len() implies lower_unit_spec(t, #[trigger] rest[j].spec_value()) == lower_unit_spec(
            t,
            s[pos + 1 + j].spec_value(),
        ) by {
            assert(lower_unit_spec(t, lit[j + 1].spec_value()) == lower_unit_spec(t, s[pos + (j + 1)].spec_value()));
        }
    }
    if pos < s.len() && lower_unit_spec(t, whole[b] as u32) == lower_unit_spec(t, s[pos] as u32)
        && crate::vm::spec::literal_i_spec(t, s, pos + 1, rest) {
        assert forall|j: int| 0 <= j < lit.len() implies lower_unit_spec(t, #[trigger] lit[j].spec_value()) == lower_unit_spec(
            t,
            s[pos + j].spec_value(),
        ) by {
            if j == 0 {
                assert(lit[0] == whole[b]);
            } else {
                assert(lit[j] == rest[j - 1]);
                assert(lower_unit_spec(t, rest[j - 1].spec_value()) == lower_unit_spec(t, s[pos + 1 + (j - 1)].spec_value()));
            }
        }
    }
}

/// The bridge of a caseless backreference (BT-ref-iU): where the pairs
/// its compare reads are those [`refi_rd`] admits, the walk up to Unicode
/// case folding in UTF mode (`spec::refu_walk`, VS-ref-iU) ends where the
/// compare through the tables does (`spec::literal_i_spec`, VS-ref-i):
/// each unit below 0x80 is a whole character ([`lemma_eq_ascii`]), and a
/// window's unit at or above 0x80 against a group's unit outside `K`,
/// `k`, `S` and `s` ends both (#1440).
pub(crate) proof fn lemma_refu_ascii(
    t: Seq<u8>,
    opts: crate::vm::unicode::CaseOpts,
    whole: Seq<u8>,
    s: Seq<u8>,
    b: int,
    e: int,
    pos: int,
)
    requires
        lcc_ascii(t),
        !opts.turkish,
        !opts.restrict,
        0 <= b <= e <= whole.len(),
        0 <= pos <= s.len(),
        refi_rd(t, s, whole, pos, b, e),
    ensures
        crate::vm::spec::refu_walk(true, whole, s, b, e, pos, opts) == if crate::vm::spec::literal_i_spec(
            t,
            s,
            pos,
            whole.subrange(b, e),
        ) {
            Some(pos + (e - b))
        } else {
            None::<int>
        },
    decreases e - b,
{
    reveal(crate::vm::spec::refu_walk);
    reveal(char_at_spec);
    if b == e {
        reveal(crate::vm::spec::literal_i_spec);
        return;
    }
    lemma_literal_i_step(t, s, whole, pos, b, e);
    if pos == s.len() {
        assert(char_at_spec(s, true, pos) is None);
        return;
    }
    let d = whole[b];
    let u = s[pos];
    assert(d < 0x80);
    assert(char_at_spec(whole, true, b) == Some((d as u32, 1int)));
    if u >= 0x80 {
        // The group's unit is not `K`, `k`, `S` or `s` and their lower
        // cases differ (#1440): the window's character there, where one
        // decodes, is at or above U+0080, and no such character matches
        // the group's caselessly (`lemma_ascii_case`), so neither compare
        // goes on.
        cg_pcre2_unicode::case::lemma_ascii_case(d as u32);
        if let Some((cc, cl)) = char_at_spec(s, true, pos) {
            if cc < 0x80 {
                crate::vm::spec::lemma_ascii_read(s, true, pos, cc, cl);
            }
            assert(!crate::vm::spec::caseless_eq_spec(cc, d as u32, opts));
        }
        return;
    }
    assert(char_at_spec(s, true, pos) == Some((u as u32, 1int)));
    lemma_eq_ascii(t, u as u32, d as u32, opts);
    if lower_unit_spec(t, u as u32) == lower_unit_spec(t, d as u32) {
        lemma_refu_ascii(t, opts, whole, s, b + 1, e, pos + 1);
    }
}

/// A one-step lookaround [`look1_utf_at`] holds of, at a place at or past
/// the floor whose [`look_reads`] are below 0x80, holds as outside UTF
/// mode: its body reads as outside, and a lookbehind's walk back over
/// the units before an ASCII unit lands `max` units back
/// (`vm::spec::lemma_look1_utf_ascii`).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_look1_view(p: Program<u8>, v: AttemptView<u8>, pc: int, pos: int)
    requires
        look1_utf_at(p, pc),
        0 <= v.floor <= pos,
        look_reads(nonutf(p), v, pc, pos),
    ensures
        look1_holds(nonutf(p), v, pc, pos) == look1_holds(p, v, pc, pos),
{
    let q = nonutf(p);
    let body = p.insts@[pc + 1];
    assert(q.insts == p.insts && q.literals == p.literals);
    if let Inst::LookStart { look, .. } = p.insts@[pc] {
        if let LookKind::Behind { max, .. } = look.kind {
            let m = max as int;
            if v.floor + m <= pos {
                lemma_step_item(p, v.s, v.floor, pos - m, body);
            }
            if p.utf {
                if super::btlookn::look1_wide(q, pc) {
                    // BT-look1-un: every unit the walk steps back over.
                    super::btlookn::lemma_look1_wide_ascii(p, v, pos, m);
                } else {
                    super::btlookn::lemma_not_wide(q, pc);
                    assert(look1_utf_body(p, body, m));
                    lemma_look1_utf_ascii(p, v, pos, m, body);
                }
            }
        } else if body is Any || body is AnyNotNewline {
            // BT-look1-dot (#2377): only whether `.` matches is read.
            lemma_dot_matches(p, v.s, pos, body);
        } else {
            lemma_step_item(p, v.s, v.floor, pos, body);
        }
    }
}

/// [`places_ge`] of a stack with a choice point pushed, at a place at
/// least `m`.
proof fn lemma_ge_push<U>(p: Program<U>, c: Config, stack: Seq<ChoiceC>, ch: ChoiceC, n: Config, m: int)
    requires
        places_ge(p, c, stack, m),
        n.pos >= m,
        snap(ch).pos >= m,
        ch matches ChoiceC::Rep(x, aux) ==> (greedy_at(p, x.pc) ==> aux >= m),
    ensures
        places_ge(p, n, stack.push(ch), m),
{
    let st = stack.push(ch);
    assert forall|i: int| 0 <= i < st.len() implies snap(#[trigger] st[i]).pos >= m && (st[i] matches ChoiceC::Rep(
        x,
        aux,
    ) ==> (greedy_at(p, x.pc) ==> aux >= m)) by {
        if i < stack.len() {
            assert(st[i] == stack[i]);
        }
    }
}

/// The read-set theorem: the state model's run of `nonutf(p)` (the view of
/// a UTF program with no UCP item, [`lemma_nonutf_view`]) whose reads are
/// below 0x80 ([`reads_ascii`]) is the run of `p` itself, for a program
/// whose anchors read no newline of more than one unit ([`anchors_ok`]),
/// on any subject, from any configuration whose places are at or past the floor ([`places_ge`]) and
/// whose greedy choice points are [`frame_ok`]. No place falls below the
/// floor, and `\b` reads the unit before its place only above it, so every
/// read is at or past the floor. Nothing is assumed of the units the run
/// does not read, nor of any unit before the floor.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_run_view(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        super::btutfg::anchors_okg(p),
        0 <= v.floor,
        places_ge(p, c, stack, v.floor),
        frames_ok(nonutf(p), v.s, stack),
        reads_ascii(nonutf(p), v, c, stack, fuel),
    ensures
        vm_run_c(nonutf(p), v, c, stack, fuel) == vm_run_c(p, v, c, stack, fuel),
    decreases fuel, 0nat,
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(reads_ascii, 1);
    let q = nonutf(p);
    if fuel == 0 || !(0 <= c.pc < p.insts@.len()) {
        return;
    }
    let f = (fuel - 1) as nat;
    let inst = p.insts@[c.pc];
    let pos = c.pos;
    let m = v.floor;
    assert(q.insts@[c.pc] == inst);
    assert(q.insts == p.insts);
    // A group's step is the same in both (VS-group, BT-lbu; BT-lbu-c: a
    // lookbehind's start keeps the units it walks back over below 0x80).
    if look_g_at(p, c.pc) {
        assert(look1_at(q, c.pc) == look1_at(p, c.pc));
        lemma_grp_reads(q, v, c, stack, fuel);
    }
    super::btutfg::lemma_group_same(p, v, c, stack);
    match inst {
        Inst::Jump(t) => lemma_run_view(p, v, moved(c, t as int, pos), stack, f),
        Inst::Split { first, second } => {
            let ch = ChoiceC::At(moved(c, second as int, pos));
            lemma_frames_push(q, v.s, stack, ch);
            lemma_ge_push(p, c, stack, ch, moved(c, first as int, pos), m);
            lemma_run_view(p, v, moved(c, first as int, pos), stack.push(ch), f);
        },
        Inst::Fail => lemma_back_view(p, v, stack, f),
        Inst::Match => if !match_ok(state_view(v, c), pos) {
            lemma_back_view(p, v, stack, f);
        },
        Inst::Assert(a) => {
            assert(reads_nl(a) ==> nl_unit(p.newline) < 256);
            lemma_anchor_ascii(a, v.s, v.whole, v.true_end, v.notbol, v.noteol, v.start_offset, p.newline, pos);
            if anchor_spec(a, v.s, v.whole, v.true_end, v.notbol, v.noteol, v.start_offset, q.newline, false, pos) {
                lemma_run_view(p, v, moved(c, c.pc + 1, pos), stack, f);
            } else {
                lemma_back_view(p, v, stack, f);
            }
        },
        Inst::WordBoundary { negated } => {
            lemma_step_wb(p.tables, v.s, v.floor, pos, negated);
            if boundary_spec(q.tables, v.s, v.floor, false, pos, negated) {
                lemma_run_view(p, v, moved(c, c.pc + 1, pos), stack, f);
            } else {
                lemma_back_view(p, v, stack, f);
            }
        },
        Inst::UcpWordBoundary { negated } => {
            lemma_step_ucp_wb(v.s, v.floor, pos, negated);
            if ucp_boundary_spec(v.s, v.floor, false, pos, negated) {
                lemma_run_view(p, v, moved(c, c.pc + 1, pos), stack, f);
            } else {
                lemma_back_view(p, v, stack, f);
            }
        },
        Inst::LookStart { .. } => {
            if look1_at(p, c.pc) {
                super::btutfg::lemma_okg_look1(p, c.pc);
                lemma_look1_view(p, v, c.pc, pos);
                if look1_holds(q, v, c.pc, pos) {
                    lemma_run_view(p, v, moved(c, c.pc + 3, pos), stack, f);
                } else {
                    lemma_back_view(p, v, stack, f);
                }
            } else {
                // A group (BT-lbu).
                lemma_grp_view(p, v, c, stack, f);
            }
        },
        Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefWide { .. } => {
            lemma_step_ref(p, v, c, inst);
            crate::vm::spec::lemma_ref_next_ge(q, v, c, inst);
            match ref_next_c(q, v, c, inst) {
                Some(Some(e)) => {
                    assert(e >= pos);
                    lemma_run_view(p, v, moved(c, c.pc + 1, e), stack, f);
                },
                Some(None) => lemma_back_view(p, v, stack, f),
                None => {},
            }
        },
        Inst::RepeatOne { min, max, mode } => if !crate::vm::nlrep::nlw_rep(q, c.pc) && !crate::vm::xrep::xg_rep(q, c.pc) {
            lemma_step_rep_start(p, v.s, m, c.pc, pos, min, max, mode);
            lemma_rep_start_ge(p, v.s, c.pc, pos, min, max, mode, m);
            lemma_rep_view(p, v, c, rep_start(q, v.s, c.pc, pos, min, max, mode), stack, f);
        } else {
            // BT-R-rep-utf: `vm_run_c` has no `\R` repeat; stuck in both.
            // BT-X-rep-utf: nor a `\X` one.
            lemma_nlw_rep_stuck(p, v, c, stack, fuel);
        },
        // BT-wide: a `LiteralAlt` steps the same in either mode.
        Inst::LiteralAlt { first, count } => {
            crate::vm::spec_lalt::lemma_lalt_moves(q.literals@, v.s, pos, first, count);
            match crate::vm::spec_lalt::lalt_spec(q.literals@, v.s, pos, first, count) {
                Some(e) => lemma_run_view(p, v, moved(c, c.pc + 1, e), stack, f),
                None => lemma_back_view(p, v, stack, f),
            }
        },
        // VS-wany: an `AnyWide` steps the same in either mode.
        Inst::AnyWide { nl } => {
            crate::vm::spec::lemma_wany_mode(q, p, v.s, pos, nl);
            crate::vm::spec::lemma_wany_moves(q, v.s, pos, nl);
            match crate::vm::spec::wany_spec(q, v.s, pos, nl) {
                Some(e) => lemma_run_view(p, v, moved(c, c.pc + 1, e), stack, f),
                None => lemma_back_view(p, v, stack, f),
            }
        },
        // VS-nlw: an `NlWide` steps the same in either mode.
        Inst::NlWide => {
            crate::vm::spec::lemma_nlw_mode(q, p, v, pos);
            crate::vm::spec::lemma_nlw_moves(q, v, pos);
            match crate::vm::spec::nlw_next(q, v, pos) {
                Some(e) => lemma_run_view(p, v, moved(c, c.pc + 1, e), stack, f),
                None => lemma_back_view(p, v, stack, f),
            }
        },
        _ => {
            if local_item(inst) {
                // VS-narrow: a narrow item at a wide unit fails in both.
                super::btnarrow::lemma_step_item_n(p, v.s, m, pos, inst);
                lemma_item_fwd(q, v.s, pos, inst);
                match local_item_spec(q, v.s, pos, inst) {
                    Some(e) => lemma_run_view(p, v, moved(c, c.pc + 1, e), stack, f),
                    None => lemma_back_view(p, v, stack, f),
                }
            } else if state_inst(inst) {
                if let Some(n) = state_step(inst, c) {
                    assert(n.pos == c.pos);
                    lemma_run_view(p, v, n, stack, f);
                }
            } else if inst is LookEnd || inst is AtomicStart || inst is AtomicEnd {
                // A group lookaround's end (BT-lbu), an atomic group's
                // start or end (BT-atomic-u).
                lemma_grp_view(p, v, c, stack, f);
            }
        },
    }
}

/// BT-R-rep-utf: `vm_run_c`, which has no `\R` repeat, is stuck at a
/// repeat of the view's `NlWide` (`nlrep::nlw_rep`) in either mode: its
/// item is no local item, so `rep_start` is `Stuck`.
proof fn lemma_nlw_rep_stuck(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        fuel > 0,
        0 <= c.pc < p.insts@.len(),
        crate::vm::nlrep::nlw_rep(nonutf(p), c.pc) || crate::vm::xrep::xg_rep(nonutf(p), c.pc),
    ensures
        vm_run_c(nonutf(p), v, c, stack, fuel) is None,
        vm_run_c(p, v, c, stack, fuel) is None,
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
    let q = nonutf(p);
    assert(q.insts == p.insts);
    if crate::vm::xrep::xg_rep(q, c.pc) {
        // BT-X-rep-utf: `vm_run_c` has no `\X` repeat either.
        crate::vm::xrep::lemma_xg_rep_not_local(p, c.pc);
        crate::vm::xrep::lemma_xg_rep_not_local(q, c.pc);
    } else {
        crate::vm::nlrep::lemma_nl_rep_not_local(p, c.pc);
        crate::vm::nlrep::lemma_nl_rep_not_local(q, c.pc);
    }
    let f = (fuel - 1) as nat;
    if let Inst::RepeatOne { min, max, mode } = q.insts@[c.pc] {
        assert(rep_start(q, v.s, c.pc, c.pos, min, max, mode) is Stuck);
        assert(rep_start(p, v.s, c.pc, c.pos, min, max, mode) is Stuck);
        assert(vm_rep_c(q, v, c, RepNext::Stuck, stack, f) is None);
        assert(vm_run_c(q, v, c, stack, fuel) == vm_rep_c(q, v, c, rep_start(q, v.s, c.pc, c.pos, min, max, mode), stack, f));
        assert(p.insts@[c.pc] == q.insts@[c.pc]);
        assert(vm_rep_c(p, v, c, RepNext::Stuck, stack, f) is None);
        assert(vm_run_c(p, v, c, stack, fuel) == vm_rep_c(p, v, c, rep_start(p, v.s, c.pc, c.pos, min, max, mode), stack, f));
    }
}

/// [`lemma_nlw_rep_stuck`] for backtracking onto its choice point.
proof fn lemma_nlw_back_stuck(p: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, fuel: nat)
    requires
        fuel > 0,
        stack.len() > 0,
        stack.last() matches ChoiceC::Rep(x, _) && (crate::vm::nlrep::nlw_rep(nonutf(p), x.pc) || crate::vm::xrep::xg_rep(
            nonutf(p),
            x.pc,
        )),
    ensures
        vm_back_c(nonutf(p), v, stack, fuel) is None,
        vm_back_c(p, v, stack, fuel) is None,
{
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
    let q = nonutf(p);
    assert(q.insts == p.insts);
    if let ChoiceC::Rep(x, aux) = stack.last() {
        if crate::vm::xrep::xg_rep(q, x.pc) {
            crate::vm::xrep::lemma_xg_rep_not_local(p, x.pc);
            crate::vm::xrep::lemma_xg_rep_not_local(q, x.pc);
        } else {
            crate::vm::nlrep::lemma_nl_rep_not_local(p, x.pc);
            crate::vm::nlrep::lemma_nl_rep_not_local(q, x.pc);
        }
        let f = (fuel - 1) as nat;
        assert(rep_back(q, v.s, x.pc, x.pos, aux) is Stuck);
        assert(rep_back(p, v.s, x.pc, x.pos, aux) is Stuck);
        assert(vm_rep_c(q, v, x, RepNext::Stuck, stack.drop_last(), f) is None);
        assert(vm_rep_c(p, v, x, RepNext::Stuck, stack.drop_last(), f) is None);
    }
}

/// [`lemma_run_view`] for backtracking.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_back_view(p: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, fuel: nat)
    requires
        super::btutfg::anchors_okg(p),
        0 <= v.floor,
        forall|i: int|
            0 <= i < stack.len() ==> snap(#[trigger] stack[i]).pos >= v.floor && (stack[i] matches ChoiceC::Rep(x, aux) ==> (
            greedy_at(p, x.pc) ==> aux >= v.floor)),
        frames_ok(nonutf(p), v.s, stack),
        reads_back(nonutf(p), v, stack, fuel),
    ensures
        vm_back_c(nonutf(p), v, stack, fuel) == vm_back_c(p, v, stack, fuel),
    decreases fuel, 1nat,
{
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(reads_back, 1);
    let q = nonutf(p);
    if stack.len() == 0 {
        return;
    }
    let rest = stack.drop_last();
    assert forall|i: int| 0 <= i < rest.len() implies frame_ok(q, v.s, #[trigger] rest[i]) by {
        assert(rest[i] == stack[i]);
    }
    assert(forall|i: int| 0 <= i < rest.len() ==> #[trigger] rest[i] == stack[i]);
    let top = stack.last();
    assert(frame_ok(q, v.s, stack[stack.len() - 1]));
    assert(snap(top).pos >= v.floor);
    match top {
        ChoiceC::At(x) => lemma_run_view(p, v, x, rest, fuel),
        ChoiceC::Rep(x, aux) => if fuel > 0 {
            assert(q.insts == p.insts);
            // BT-vlb-u: no retry in a program of `anchors_okg`, so the
            // read set's retry arm is not this one.
            super::btutfg::lemma_okg_nonutf(p);
            super::btutf_vlb::lemma_okg_no_vlb(q, v, x, rest, fuel);
            assert(!crate::vm::spec_vlb::is_retry(q, top));
            if crate::vm::nlrep::nlw_rep(q, x.pc) || crate::vm::xrep::xg_rep(q, x.pc) {
                // BT-R-rep-utf: stuck in both, as at its start (and
                // BT-X-rep-utf: a `\X` repeat's too).
                lemma_nlw_back_stuck(p, v, stack, fuel);
            } else {
                lemma_step_rep_back(p, v.s, v.floor, x.pc, x.pos, aux);
                lemma_rep_back_ge(p, v.s, x.pc, x.pos, aux, v.floor);
                lemma_rep_view(p, v, x, rep_back(q, v.s, x.pc, x.pos, aux), rest, (fuel - 1) as nat);
            }
        },
        // A lookaround group's mark (BT-lbu): as `vm_back_c` steps.
        ChoiceC::Mark(x, k) => {
            assert(q.insts == p.insts);
            // BT-scs-u: no scan_substring's or non-atomic lookaround's
            // mark, nor a marker, in a program of `anchors_okg`.
            super::btutfg::lemma_okg_nonutf(p);
            super::btutf_scs::lemma_okg_nsl(q, x, k);
            if mark_neg(q, x, k) {
                let n = moved(x, p.insts@[x.pc]->end as int + 1, x.pos);
                assert(places_ge(p, n, rest, v.floor));
                lemma_run_view(p, v, n, rest, fuel);
            } else if fuel > 0 {
                lemma_back_view(p, v, rest, (fuel - 1) as nat);
            }
        },
        ChoiceC::Verb(..) | ChoiceC::Rec(..) => {},
    }
}

/// [`lemma_run_view`] after a repeat answered `r`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rep_view(p: Program<u8>, v: AttemptView<u8>, c: Config, r: RepNext, stack: Seq<ChoiceC>, fuel: nat)
    requires
        super::btutfg::anchors_okg(p),
        0 <= v.floor,
        places_ge(p, c, stack, v.floor),
        rep_ge(p, r, v.floor),
        frames_ok(nonutf(p), v.s, stack),
        rep_frame_ok(nonutf(p), v.s, r),
        reads_rep(nonutf(p), v, c, r, stack, fuel),
    ensures
        vm_rep_c(nonutf(p), v, c, r, stack, fuel) == vm_rep_c(p, v, c, r, stack, fuel),
    decreases fuel, 2nat,
{
    reveal_with_fuel(vm_rep_c, 1);
    reveal_with_fuel(reads_rep, 1);
    let q = nonutf(p);
    match r {
        RepNext::Go(e, ch) => {
            let n = moved(c, c.pc + 2, e);
            if let Some(x) = ch {
                lemma_frames_push(q, v.s, stack, lift(x, c));
                lemma_ge_push(p, c, stack, lift(x, c), n, v.floor);
            }
            lemma_run_view(p, v, n, push_lift(stack, ch, c), fuel);
        },
        RepNext::Fail => lemma_back_view(p, v, stack, fuel),
        RepNext::Stuck => {},
    }
}

/// [`lemma_run_view`] at a group's start or end (VS-group, BT-lbu): the
/// step is the same in both programs (`btutfg::lemma_group_same`), and
/// where it goes reads below 0x80 ([`reads_grp`]), from places at or
/// past the floor (`btutfg::lemma_group_ge`).
#[verifier::spinoff_prover]
proof fn lemma_grp_view(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, f: nat)
    requires
        super::btutfg::anchors_okg(p),
        0 <= v.floor,
        0 <= c.pc < p.insts@.len(),
        places_ge(p, c, stack, v.floor),
        frames_ok(nonutf(p), v.s, stack),
        reads_grp(nonutf(p), v, c, stack, f),
    ensures
        crate::vm::spec::group_step(nonutf(p), v, c, stack) == crate::vm::spec::group_step(p, v, c, stack),
        crate::vm::spec::group_step(p, v, c, stack) matches crate::vm::spec::GroupNext::Go(n, st) ==> vm_run_c(
            nonutf(p),
            v,
            n,
            st,
            f,
        ) == vm_run_c(p, v, n, st, f),
        crate::vm::spec::group_step(p, v, c, stack) matches crate::vm::spec::GroupNext::Back(st) ==> vm_back_c(
            nonutf(p),
            v,
            st,
            f,
        ) == vm_back_c(p, v, st, f),
    decreases f, 3nat,
{
    let q = nonutf(p);
    reveal(reads_grp);
    super::btutfg::lemma_group_same(p, v, c, stack);
    super::btutfg::lemma_group_ge(p, q, v, v.s, c, stack, v.floor);
    match crate::vm::spec::group_step(p, v, c, stack) {
        crate::vm::spec::GroupNext::Go(n, st) => lemma_run_view(p, v, n, st, f),
        crate::vm::spec::GroupNext::Back(st) => lemma_back_view(p, v, st, f),
        crate::vm::spec::GroupNext::Stuck => {},
    }
}

// ---- The read set, a step at a time (the link to the code, #835) ----

/// [`reads_ascii`]'s step at a local item: the item's reads, then the
/// reads of where it goes.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_reads_item(q: Program<u8>, v: AttemptView<u8>, c: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= c.pc < q.insts@.len(),
        local_item(q.insts@[c.pc]),
    ensures
        reads_ascii(q, v, c, st, f) == (item_reads_n(q, v.s, c.pos, q.insts@[c.pc]) && match local_item_spec(
            q,
            v.s,
            c.pos,
            q.insts@[c.pc],
        ) {
            Some(e) => reads_ascii(q, v, moved(c, c.pc + 1, e), st, (f - 1) as nat),
            None => reads_back(q, v, st, (f - 1) as nat),
        }),
        // The step under `item_reads`, which a caller that establishes it
        // uses (`btnative::lemma_body_item`; VS-narrow).
        item_reads(q, v.s, c.pos, q.insts@[c.pc]) ==> reads_ascii(q, v, c, st, f) == match local_item_spec(
            q,
            v.s,
            c.pos,
            q.insts@[c.pc],
        ) {
            Some(e) => reads_ascii(q, v, moved(c, c.pc + 1, e), st, (f - 1) as nat),
            None => reads_back(q, v, st, (f - 1) as nat),
        },
        // The failing step under `item_reads_n`, a narrow item's at a
        // wide unit included (BT-narrow).
        item_reads_n(q, v.s, c.pos, q.insts@[c.pc]) && local_item_spec(q, v.s, c.pos, q.insts@[c.pc]) is None
            ==> reads_ascii(q, v, c, st, f) == reads_back(q, v, st, (f - 1) as nat),
{
    reveal_with_fuel(reads_ascii, 1);
}

/// [`reads_ascii`]'s step at a state item: it reads nothing.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_reads_state(q: Program<u8>, v: AttemptView<u8>, c: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= c.pc < q.insts@.len(),
        state_inst(q.insts@[c.pc]),
    ensures
        reads_ascii(q, v, c, st, f) == match state_step(q.insts@[c.pc], c) {
            Some(n) => reads_ascii(q, v, n, st, (f - 1) as nat),
            None => true,
        },
{
    reveal_with_fuel(reads_ascii, 1);
}

/// [`reads_ascii`]'s step at `Match`, `Split`, `Jump`, `Fail` and a
/// callout point (BT-callout-u): none reads.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_reads_ctl(q: Program<u8>, v: AttemptView<u8>, c: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= c.pc < q.insts@.len(),
    ensures
        q.insts@[c.pc] is Match ==> reads_ascii(q, v, c, st, f) == (match_ok(state_view(v, c), c.pos) || reads_back(
            q,
            v,
            st,
            (f - 1) as nat,
        )),
        q.insts@[c.pc] matches Inst::Split { first, second } ==> reads_ascii(q, v, c, st, f) == reads_ascii(
            q,
            v,
            moved(c, first as int, c.pos),
            st.push(ChoiceC::At(moved(c, second as int, c.pos))),
            (f - 1) as nat,
        ),
        q.insts@[c.pc] matches Inst::Jump(t) ==> reads_ascii(q, v, c, st, f) == reads_ascii(
            q,
            v,
            moved(c, t as int, c.pos),
            st,
            (f - 1) as nat,
        ),
        q.insts@[c.pc] is Fail ==> reads_ascii(q, v, c, st, f) == reads_back(q, v, st, (f - 1) as nat),
        // A callout point (BT-callout-u): as a `Jump` to the next.
        q.insts@[c.pc] is Callout ==> reads_ascii(q, v, c, st, f) == reads_ascii(
            q,
            v,
            moved(c, c.pc + 1, c.pos),
            st,
            (f - 1) as nat,
        ),
{
    reveal_with_fuel(reads_ascii, 1);
}

/// [`reads_ascii`]'s step at an unnamed verb (BT-verbs-u): no read, its
/// choice point pushed.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_reads_verb(q: Program<u8>, v: AttemptView<u8>, c: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= c.pc < q.insts@.len(),
        crate::vm::spec::verb_kind(q, c.pc) is Some,
    ensures
        reads_ascii(q, v, c, st, f) == reads_ascii(
            q,
            v,
            moved(c, c.pc + 1, c.pos),
            st.push(ChoiceC::Verb(c)),
            (f - 1) as nat,
        ),
{
    reveal_with_fuel(reads_ascii, 1);
    assert(q.insts@[c.pc] is Verb);
}

/// [`reads_ascii`]'s step at an unnamed `(*ACCEPT)` (BT-accept-u S1,
/// #2092): no read; where it ends the attempt, none, else the reads of
/// where `spec::accept_step` goes ([`reads_accept`]).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_reads_accept(q: Program<u8>, v: AttemptView<u8>, c: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        crate::vm::spec::accept_at(q, c.pc),
    ensures
        reads_ascii(q, v, c, st, f) == reads_accept(q, v, c, st, (f - 1) as nat),
        reads_accept(q, v, c, st, (f - 1) as nat) == match crate::vm::spec::accept_end(q, v, c, st) {
            Some(_) => true,
            None => match crate::vm::spec::accept_step(q, v, c, st) {
                crate::vm::spec::GroupNext::Go(n, s2) => reads_ascii(q, v, n, s2, (f - 1) as nat),
                crate::vm::spec::GroupNext::Back(s2) => reads_back(q, v, s2, (f - 1) as nat),
                crate::vm::spec::GroupNext::Stuck => true,
            },
        },
{
    reveal_with_fuel(reads_ascii, 1);
    reveal(reads_accept);
    assert(q.insts@[c.pc] is Verb);
    assert(crate::vm::spec::verb_kind(q, c.pc) is None);
}

/// [`reads_back`] onto a verb's choice point (BT-verbs-u), from the reads
/// of where the code's resume template lands
/// (`btverb::lemma_verb_resume`), which cuts at the static boundary over
/// its context map `ctx` (S2b): a marker's below it; a cutting verb's
/// with a static boundary, below that. A cutting verb's dynamic boundary
/// is its static one wherever the read set's guard ([`cut_static`]) holds
/// (`btutf_ctx::lemma_cut_static` at `ctx`), in any program: a
/// `(*THEN)`'s since S2b, and since BT-look-cond-u S3 a `(*COMMIT)`'s,
/// `(*PRUNE)`'s or `(*SKIP)`'s too, whose boundary may be a lookaround's
/// or a condition's mark.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_reads_vback(
    q: Program<u8>,
    ctx: Seq<int>,
    v: AttemptView<u8>,
    rest: Seq<ChoiceC>,
    y: Config,
    f: nat,
)
    requires
        crate::vm::spec::ctx_ok(q, ctx),
        0 <= y.pc < q.insts@.len(),
        crate::vm::spec::verb_kind(q, y.pc) is Some,
        f >= 1 && (crate::vm::spec::verb_kind(q, y.pc) == Some(crate::vm::spec::VerbKind::Branch)
            || crate::vm::spec::verb_kind(q, y.pc) == Some(crate::vm::spec::VerbKind::GroupEnd)) ==> reads_back(
            q,
            v,
            rest,
            (f - 1) as nat,
        ),
        ({
            let k = crate::vm::spec::verb_kind(q, y.pc)->0;
            let sb = crate::vm::spec::static_boundary(q, ctx, rest, k, y.pc);
            f >= 1 && !(k is Branch || k is GroupEnd) && sb >= 0 ==> reads_back(
                q,
                v,
                rest.subrange(0, sb + 1),
                (f - 1) as nat,
            )
        }),
    ensures
        reads_back(q, v, rest.push(ChoiceC::Verb(y)), f),
{
    reveal_with_fuel(reads_back, 1);
    let st = rest.push(ChoiceC::Verb(y));
    assert(st.last() == ChoiceC::Verb(y));
    assert(st.drop_last() =~= rest);
    if f == 0 {
        return;
    }
    let k = crate::vm::spec::verb_kind(q, y.pc)->0;
    if k is Branch || k is GroupEnd {
        return;
    }
    let b = crate::vm::spec::verb_boundary(q, rest, k is Then, y.pc, 0);
    crate::vm::spec::lemma_verb_boundary(q, rest, k is Then, y.pc, 0);
    if b >= 0 && cut_static(q, rest, y) {
        lemma_cut_static(q, rest, y, ctx);
        assert(st.subrange(0, b + 1) =~= rest.subrange(0, b + 1));
    }
}

/// [`reads_ascii`]'s step at a mark-setting verb or a `(*SKIP:NAME)`
/// (BT-verbs-mu): no read, its choice point pushed with the mark set.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_reads_verb_m(q: Program<u8>, v: AttemptView<u8>, c: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= c.pc < q.insts@.len(),
        crate::vm::spec::verb_kind(q, c.pc) is None,
        crate::vm::spec::mark_name(q, c.pc) is Some || crate::vm::spec::skip_named(q, c.pc) is Some,
    ensures
        reads_ascii(q, v, c, st, f) == reads_ascii(
            q,
            v,
            moved(crate::vm::spec::mark_set(q, c), c.pc + 1, c.pos),
            st.push(ChoiceC::Verb(crate::vm::spec::mark_set(q, c))),
            (f - 1) as nat,
        ),
{
    reveal_with_fuel(reads_ascii, 1);
    assert(q.insts@[c.pc] is Verb);
}

/// [`reads_back`] onto a named verb's choice point (BT-verbs-mu,
/// [`reads_vback_m`]), from the reads of where the code's resume template
/// lands, which cuts at the static boundary over its context map `ctx`:
/// a `(*MARK)`'s below it; a cutting verb's with a static boundary, below
/// that, its dynamic boundary the static one wherever
/// [`cut_static_m`](super::btutf_ctx::cut_static_m) holds; a
/// `(*SKIP:NAME)`'s where its search goes back.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_reads_vback_m(
    q: Program<u8>,
    ctx: Seq<int>,
    v: AttemptView<u8>,
    rest: Seq<ChoiceC>,
    y: Config,
    f: nat,
)
    requires
        crate::vm::spec::ctx_ok(q, ctx),
        crate::vm::spec::verb_kind(q, y.pc) is None,
        f >= 1,
        crate::vm::spec::verb_kind_m(q, y.pc) is None && crate::vm::spec::skip_named(q, y.pc) is None
            && crate::vm::spec::inert_at(q, y.pc) ==> reads_back(q, v, rest, (f - 1) as nat),
        crate::vm::spec::verb_kind_m(q, y.pc) == Some(crate::vm::spec::VerbKind::Mark) ==> reads_back(q, v, rest, (f - 1) as nat),
        ({
            let k = crate::vm::spec::verb_kind_m(q, y.pc)->0;
            let sb = crate::vm::spec::static_boundary(q, ctx, rest, k, y.pc);
            crate::vm::spec::verb_kind_m(q, y.pc) is Some && !(k is Branch || k is GroupEnd || k is Mark) && sb >= 0
                ==> reads_back(q, v, rest.subrange(0, sb + 1), (f - 1) as nat)
        }),
        ({
            let n = crate::vm::spec::skip_named(q, y.pc)->0;
            crate::vm::spec::verb_kind_m(q, y.pc) is None && crate::vm::spec::skip_named(q, y.pc) is Some ==> if crate::vm::spec::skip_search(
                q,
                rest,
                n,
            ) is NotFound {
                reads_back(q, v, rest,(f - 1) as nat)
            } else {
                match crate::vm::spec::skip_next(q, rest, n) {
                    crate::vm::spec::SkipNext::Back(st) => reads_back(q, v, st, (f - 1) as nat),
                    _ => true,
                }
            }
        }),
    ensures
        reads_back(q, v, rest.push(ChoiceC::Verb(y)), f),
{
    lemma_reads_vback_m_unfold(q, v, rest, y, f);
    crate::vm::spec::lemma_verb_kind_m(q, y.pc);
    if let Some(k) = crate::vm::spec::verb_kind_m(q, y.pc) {
        if !(k is Branch || k is GroupEnd || k is Mark) {
            let b = crate::vm::spec::verb_boundary(q, rest, k is Then, y.pc, 0);
            crate::vm::spec::lemma_verb_boundary(q, rest, k is Then, y.pc, 0);
            if b >= 0 && super::btutf_ctx::cut_static_m(q, rest, y) {
                super::btutf_ctx::lemma_cut_static_m(q, rest, y, ctx);
            }
        }
    }
}

/// [`reads_back`] onto a named verb's choice point is [`reads_vback_m`]
/// (BT-verbs-mu), unfolded.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_reads_vback_m_unfold(q: Program<u8>, v: AttemptView<u8>, rest: Seq<ChoiceC>, x: Config, f: nat)
    requires
        f >= 1,
        crate::vm::spec::verb_kind(q, x.pc) is None,
    ensures
        reads_back(q, v, rest.push(ChoiceC::Verb(x)), f) == match crate::vm::spec::verb_kind_m(q, x.pc) {
            Some(k) => if k is Branch || k is GroupEnd || k is Mark {
                reads_back(q, v, rest, (f - 1) as nat)
            } else {
                let b = crate::vm::spec::verb_boundary(q, rest, k is Then, x.pc, 0);
                b < 0 || (super::btutf_ctx::cut_static_m(q, rest, x) ==> reads_back(
                    q,
                    v,
                    rest.subrange(0, b + 1),
                    (f - 1) as nat,
                ))
            },
            None => match crate::vm::spec::skip_named(q, x.pc) {
                Some(n) => if crate::vm::spec::skip_search(q, rest, n) is NotFound {
                    reads_back(q, v, rest,(f - 1) as nat)
                } else {
                    match crate::vm::spec::skip_next(q, rest, n) {
                        crate::vm::spec::SkipNext::Back(st) => reads_back(q, v, st, (f - 1) as nat),
                        _ => true,
                    }
                },
                None => crate::vm::spec::inert_at(q, x.pc) ==> reads_back(q, v, rest, (f - 1) as nat),
            },
        },
{
    // The whole recursion revealed alike, so that its calls' fuel agrees.
    reveal_with_fuel(reads_back, 1);
    reveal_with_fuel(reads_ascii, 1);
    reveal_with_fuel(reads_rep, 1);
    reveal_with_fuel(reads_grp, 1);
    reveal_with_fuel(reads_vback_m, 1);
    let st = rest.push(ChoiceC::Verb(x));
    assert(st.last() == ChoiceC::Verb(x));
    assert(st.drop_last() =~= rest);
    assert(reads_back(q, v, st, f) == reads_vback_m(q, v, rest, x, (f - 1) as nat));
}

/// [`reads_ascii`]'s step at an anchor ([`anchor_reads`]; no read that
/// the mode decides, [`anchors_ok`]) and at a word boundary
/// ([`wb_reads`]).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_reads_look(q: Program<u8>, v: AttemptView<u8>, c: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= c.pc < q.insts@.len(),
    ensures
        q.insts@[c.pc] matches Inst::Assert(a) ==> reads_ascii(q, v, c, st, f) == (anchor_reads(a, v.s, c.pos) && if anchor_spec(
            a,
            v.s,
            v.whole,
            v.true_end,
            v.notbol,
            v.noteol,
            v.start_offset,
            q.newline,
            q.utf,
            c.pos,
        ) {
            reads_ascii(q, v, moved(c, c.pc + 1, c.pos), st, (f - 1) as nat)
        } else {
            reads_back(q, v, st, (f - 1) as nat)
        }),
        q.insts@[c.pc] matches Inst::WordBoundary { negated } ==> reads_ascii(q, v, c, st, f) == (wb_reads(
            v.s,
            v.floor,
            c.pos,
        ) && if boundary_spec(q.tables, v.s, v.floor, q.utf, c.pos, negated) {
            reads_ascii(q, v, moved(c, c.pc + 1, c.pos), st, (f - 1) as nat)
        } else {
            reads_back(q, v, st, (f - 1) as nat)
        }),
        q.insts@[c.pc] matches Inst::UcpWordBoundary { negated } ==> reads_ascii(q, v, c, st, f) == (wb_reads(
            v.s,
            v.floor,
            c.pos,
        ) && if ucp_boundary_spec(v.s, v.floor, q.utf, c.pos, negated) {
            reads_ascii(q, v, moved(c, c.pc + 1, c.pos), st, (f - 1) as nat)
        } else {
            reads_back(q, v, st, (f - 1) as nat)
        }),
{
    reveal_with_fuel(reads_ascii, 1);
}

/// [`reads_ascii`]'s step at a one-step lookaround: its [`look_reads`],
/// then the reads of where it goes.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_reads_look1(q: Program<u8>, v: AttemptView<u8>, c: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= c.pc < q.insts@.len(),
        look1_at(q, c.pc),
    ensures
        reads_ascii(q, v, c, st, f) == (look_reads(q, v, c.pc, c.pos) && if look1_holds(q, v, c.pc, c.pos) {
            reads_ascii(q, v, moved(c, c.pc + 3, c.pos), st, (f - 1) as nat)
        } else {
            reads_back(q, v, st, (f - 1) as nat)
        }),
{
    reveal_with_fuel(reads_ascii, 1);
}

/// [`reads_ascii`]'s step at a backreference: the copy's units, which the
/// code's bail check reads (#835).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_reads_ref(q: Program<u8>, v: AttemptView<u8>, c: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= c.pc < q.insts@.len(),
        q.insts@[c.pc] is Backref || q.insts@[c.pc] is BackrefList,
    ensures
        reads_ascii(q, v, c, st, f) == (ref_reads(q, v, c, q.insts@[c.pc]) && match ref_next_c(q, v, c, q.insts@[c.pc]) {
            Some(Some(e)) => ascii_span(v.s, c.pos, e) && reads_ascii(q, v, moved(c, c.pc + 1, e), st, (f - 1) as nat),
            Some(None) => reads_back(q, v, st, (f - 1) as nat),
            None => true,
        }),
{
    reveal_with_fuel(reads_ascii, 1);
}

/// [`reads_ascii`]'s step at a `RepeatOne`: its run's reads
/// ([`rep_reads`]), then the reads after its answer.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_reads_rep(
    q: Program<u8>,
    v: AttemptView<u8>,
    c: Config,
    st: Seq<ChoiceC>,
    f: nat,
    min: u32,
    max: u32,
    mode: RepeatMode,
)
    requires
        f >= 1,
        0 <= c.pc < q.insts@.len(),
        q.insts@[c.pc] == (Inst::RepeatOne { min, max, mode }),
        // BT-R-rep-utf: a repeat of the view's `NlWide` reads as its
        // answer's (`reads_ascii`'s arm).
        !crate::vm::nlrep::nlw_rep(q, c.pc),
        // BT-X-rep-utf: a `\X` repeat's is [`lemma_reads_xrep`]'s.
        !crate::vm::xrep::xg_rep(q, c.pc),
    ensures
        reads_ascii(q, v, c, st, f) == ((rlit_free(q, c.pc) || rep_reads(q, v.s, c.pc, c.pos, min, max, mode)) && reads_rep(
            q,
            v,
            c,
            rep_start(q, v.s, c.pc, c.pos, min, max, mode),
            st,
            (f - 1) as nat,
        )),
{
    reveal_with_fuel(reads_ascii, 1);
}

/// [`reads_ascii`]'s step at a `\X` repeat (BT-X-rep-utf): its run's
/// reads (`btxgrep::xrun_reads`), then the reads after its answer.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_reads_xrep(
    q: Program<u8>,
    v: AttemptView<u8>,
    c: Config,
    st: Seq<ChoiceC>,
    f: nat,
    min: u32,
    max: u32,
    mode: RepeatMode,
)
    requires
        f >= 1,
        q.insts@[c.pc] == (Inst::RepeatOne { min, max, mode }),
        crate::vm::xrep::xg_rep(q, c.pc),
    ensures
        reads_ascii(q, v, c, st, f) == (super::btxgrep::xrun_reads(v.s, c.pos, crate::vm::spec::rep_want(min, max, mode))
            && super::btxgrep::xrun_reads(v.s, c.pos, min as nat) && reads_rep(
            q,
            v,
            c,
            crate::vm::xrep::xrep_start(q, v.s, v.floor, c.pc, c.pos, min, max, mode),
            st,
            (f - 1) as nat,
        )),
{
    reveal_with_fuel(reads_ascii, 1);
    assert(!crate::vm::nlrep::nlw_rep(q, c.pc));
}

/// [`reads_back`] onto a `\X` repeat's choice point (BT-X-rep-utf):
/// `btxgrep::xback_reads`, then the reads after its answer.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_reads_xback(q: Program<u8>, v: AttemptView<u8>, st: Seq<ChoiceC>, f: nat, x: Config, aux: int)
    requires
        f >= 1,
        st.len() > 0,
        st.last() == ChoiceC::Rep(x, aux),
        crate::vm::xrep::xg_rep(q, x.pc),
    ensures
        reads_back(q, v, st, f) == (super::btxgrep::xback_reads(q, v, x, aux) && reads_rep(
            q,
            v,
            x,
            crate::vm::xrep::xrep_back(q, v.s, v.floor, x.pc, x.pos, aux),
            st.drop_last(),
            (f - 1) as nat,
        )),
{
    reveal_with_fuel(reads_back, 1);
    assert(!crate::vm::nlrep::nlw_rep(q, x.pc));
    assert(!crate::vm::spec_vlb::retry_x(q, x));
}

/// [`reads_rep`] unfolded.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_reads_rep_c(q: Program<u8>, v: AttemptView<u8>, c: Config, r: RepNext, st: Seq<ChoiceC>, f: nat)
    ensures
        reads_rep(q, v, c, r, st, f) == match r {
            RepNext::Go(e, ch) => reads_ascii(q, v, moved(c, c.pc + 2, e), push_lift(st, ch, c), f),
            RepNext::Fail => reads_back(q, v, st, f),
            RepNext::Stuck => true,
        },
{
    reveal_with_fuel(reads_rep, 1);
}

/// [`reads_back`] unfolded: none with no choice point, a `Split`'s branch
/// reads as its run, and a repeat's choice point [`back_reads`] and then
/// the reads after its answer.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_reads_back(q: Program<u8>, v: AttemptView<u8>, st: Seq<ChoiceC>, f: nat)
    ensures
        st.len() == 0 ==> reads_back(q, v, st, f),
        st.len() > 0 ==> (st.last() matches ChoiceC::At(x) ==> reads_back(q, v, st, f) == reads_ascii(
            q,
            v,
            x,
            st.drop_last(),
            f,
        )),
        st.len() > 0 && f >= 1 ==> (st.last() matches ChoiceC::Rep(x, aux) ==> (!crate::vm::spec_vlb::retry_x(q, x) && !crate::vm::nlrep::nlw_rep(q, x.pc) && !crate::vm::xrep::xg_rep(
            q,
            x.pc,
        ) ==> reads_back(
            q,
            v,
            st,
            f,
        ) == (back_reads(q, v.s, x.pc, x.pos) && reads_rep(
            q,
            v,
            x,
            rep_back(q, v.s, x.pc, x.pos, aux),
            st.drop_last(),
            (f - 1) as nat,
        )))),
        // BT-vlb-u: a retry's.
        st.len() > 0 && f >= 1 ==> (st.last() matches ChoiceC::Rep(x, aux) ==> (crate::vm::spec_vlb::retry_x(q, x) ==> reads_back(
            q,
            v,
            st,
            f,
        ) == match crate::vm::spec_vlb::retry_step(q, v, x, aux, st.drop_last()) {
            crate::vm::spec::GroupNext::Go(n, s) => reads_ascii(q, v, n, s, (f - 1) as nat),
            crate::vm::spec::GroupNext::Back(s) => reads_back(q, v, s, (f - 1) as nat),
            crate::vm::spec::GroupNext::Stuck => true,
        })),
{
    reveal_with_fuel(reads_back, 1);
}

/// [`reads_ascii`] at a lookaround's start that is no one-step one,
/// or at a `LookEnd`, is the reads of where its group step goes
/// ([`reads_grp`]): what the code's group templates keep
/// (`btgroup::lemma_group_step`, BT-lbu).
pub(crate) proof fn lemma_grp_reads(q: Program<u8>, v: AttemptView<u8>, c: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= c.pc < q.insts@.len(),
        q.insts@[c.pc] is LookEnd || q.insts@[c.pc] is AtomicStart || q.insts@[c.pc] is AtomicEnd || (q.insts@[c.pc] is LookStart && !look1_at(q, c.pc)),
    ensures
        reads_ascii(q, v, c, st, f) == grp_next_reads(q, v, c, st, (f - 1) as nat),
{
    reveal_with_fuel(reads_ascii, 1);
    reveal_with_fuel(reads_grp, 1);
    reveal_with_fuel(reads_back, 1);
    let g = (f - 1) as nat;
    lemma_grp_unfold(q, v, c, st, g);
    assert(reads_ascii(q, v, c, st, f) == reads_grp(q, v, c, st, g));
}

/// [`reads_grp`]'s body: a lookbehind's walk back below 0x80, and the
/// reads of where the group's step goes, or (BT-look-cond-u S2a), where
/// it is `Stuck`, where an assertion condition's step goes
/// (`vm::spec::cond_step`, which reads no unit), as `vm_run_cv` falls
/// through.
pub(crate) open spec fn grp_next_reads(q: Program<u8>, v: AttemptView<u8>, c: Config, st: Seq<ChoiceC>, g: nat) -> bool {
    super::btutfg::grp_back(q, v, c) && match crate::vm::spec::group_step(q, v, c, st) {
        crate::vm::spec::GroupNext::Go(n, s) => reads_ascii(q, v, n, s, g),
        crate::vm::spec::GroupNext::Back(s) => reads_back(q, v, s, g),
        crate::vm::spec::GroupNext::Stuck => match crate::vm::spec::cond_step(q, v, c, st) {
            crate::vm::spec::GroupNext::Go(n, s) => reads_ascii(q, v, n, s, g),
            crate::vm::spec::GroupNext::Back(s) => reads_back(q, v, s, g),
            // BT-scs-u, BT-vlb-u: a non-atomic lookaround's, a
            // scan_substring's or a variable-length lookbehind's step.
            crate::vm::spec::GroupNext::Stuck => super::btutf_scs::reads_nsv(q, v, c, st, g),
        },
    }
}

/// [`reads_grp`], unfolded once.
proof fn lemma_grp_unfold(q: Program<u8>, v: AttemptView<u8>, c: Config, st: Seq<ChoiceC>, g: nat)
    ensures
        reads_grp(q, v, c, st, g) == grp_next_reads(q, v, c, st, g),
{
    // The whole recursion revealed alike, so that its calls' fuel agrees.
    reveal_with_fuel(reads_grp, 1);
    reveal_with_fuel(reads_ascii, 1);
    reveal_with_fuel(reads_back, 1);
}


/// [`reads_back`]'s step onto the mark `y`, `kind` over `rest`: a
/// lookaround group's or an atomic group's, as `vm_back_c` steps (BT-lbu,
/// BT-atomic-u), or an assertion condition's (BT-look-cond-u S2a), whose
/// positive one's failed body sends it to its "no" branch; no other.
pub(crate) open spec fn mark_next_reads(
    q: Program<u8>,
    v: AttemptView<u8>,
    rest: Seq<ChoiceC>,
    y: Config,
    kind: crate::vm::spec::MarkKind,
    f: nat,
) -> bool {
    (kind is Atomic || kind is Look && (crate::vm::spec::look_gc_at(q, y.pc) || crate::vm::spec_vlb::look_v_at(q, y.pc))
        || super::btutf_scs::mark_ok(q, y, kind)) && if mark_neg(q, y, kind) {
        reads_ascii(q, v, moved(y, q.insts@[y.pc]->end as int + 1, y.pos), rest, f)
    } else if crate::vm::spec::mark_cond(q, y, kind) {
        reads_ascii(q, v, moved(y, crate::vm::spec::cond_target(q, y.pc, false), y.pos), rest, f)
    } else if f == 0 {
        true
    } else if crate::vm::spec_scs::is_restore(ChoiceC::Mark(y, kind)) {
        reads_back(q, crate::vm::spec_scs::rs_view(v, y), rest, (f - 1) as nat)
    } else {
        reads_back(q, v, rest, (f - 1) as nat)
    }
}

/// [`reads_back`] onto a mark ([`mark_next_reads`]).
pub(crate) proof fn lemma_mark_reads(q: Program<u8>, v: AttemptView<u8>, rest: Seq<ChoiceC>, y: Config, kind: crate::vm::spec::MarkKind, f: nat)
    ensures
        reads_back(q, v, rest.push(ChoiceC::Mark(y, kind)), f) == mark_next_reads(q, v, rest, y, kind, f),
{
    reveal_with_fuel(reads_back, 1);
    reveal_with_fuel(reads_ascii, 1);
    reveal_with_fuel(reads_grp, 1);
    let st = rest.push(ChoiceC::Mark(y, kind));
    assert(st.len() > 0 && st.last() == ChoiceC::Mark(y, kind));
    assert(st.drop_last() =~= rest);
    assert(reads_back(q, v, st, f) == mark_next_reads(q, v, st.drop_last(), y, kind, f));
}

/// A run whose reads are below 0x80, cut short of where it stopped, reads
/// below 0x80 too: a run that took fewer than `w2` of at most `w1` tries
/// is the same run under `w2`.
pub(crate) proof fn lemma_reads_shorter(q: Program<u8>, s: Seq<u8>, item: Inst, pos: int, w1: nat, w2: nat)
    requires
        run_reads(q, s, item, pos, w1),
        take_run(q, s, item, pos, w1).0 < w2 <= w1,
    ensures
        run_reads(q, s, item, pos, w2),
    decreases w2,
{
    reveal_with_fuel(take_run, 2);
    reveal_with_fuel(run_reads, 2);
    if let Some(e) = local_item_spec(q, s, pos, item) {
        lemma_reads_shorter(q, s, item, e, (w1 - 1) as nat, (w2 - 1) as nat);
    }
}

/// [`reads_ascii`]'s step at a condition on the capture state or on the
/// recursion (BT-condR-u), a counted group's test or an empty-iteration
/// check (BT-u-cv): none reads a unit, so its reads are those of where
/// it goes.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_reads_cnt(q: Program<u8>, v: AttemptView<u8>, c: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= c.pc < q.insts@.len(),
    ensures
        q.insts@[c.pc] is Cond ==> reads_ascii(q, v, c, st, f) == match cond_next_r(q, c, st, q.insts@[c.pc]) {
            Some(t) => reads_ascii(q, v, moved(c, t, c.pos), st, (f - 1) as nat),
            None => true,
        },
        count_inst(q.insts@[c.pc]) ==> reads_ascii(q, v, c, st, f) == match count_next_c(c, q.insts@[c.pc]) {
            Some((t, x)) => reads_ascii(q, v, moved(c, t, c.pos), count_stack(st, x), (f - 1) as nat),
            None => true,
        },
{
    reveal_with_fuel(reads_ascii, 1);
}

// ---- The bridge over `vm_run_cv` (BT-u-cv, #1727) ----

/// [`anchors_okl`] with groups (BT-atomic-u-cv, BT-look-cond-u S1):
/// single-unit newlines, the one-step lookarounds and caseless
/// backreferences [`lemma_run_view`] carries, and lookaround groups in
/// `p`'s own mode (`spec::look_g_at`): `btutfg::anchors_okg`'s clause;
/// and assertion conditions in `p`'s own mode (`spec::look_c_at`, in UTF
/// mode lookaheads only; BT-look-cond-u S2a).
pub(crate) open spec fn anchors_okc<U: CodeUnit>(p: Program<U>) -> bool {
    forall|k: int|
        0 <= k < p.insts@.len() ==> (#[trigger] p.insts@[k] matches Inst::Assert(a) ==> (reads_nl(a) ==> nl_unit(
            p.newline,
        ) < 256)) && (p.insts@[k] is LookStart ==> look1_utf_at(p, k) || look_g_at(p, k) || crate::vm::spec::look_c_at(p, k))
            && ref_ok_u(p, p.insts@[k])
}

/// What the read-set bridge over `vm_run_cv` ([`lemma_run_view_cv`])
/// asks of a UTF program: [`anchors_okc`] (the one-step lookarounds,
/// lookaround groups and caseless backreferences the plain route's bridge
/// carries, single-unit newlines; atomic groups, BT-atomic-u-cv; groups,
/// BT-look-cond-u S1), and no
/// verb but those of [`verbs_ua`] (BT-verbs-u; an unnamed `(*ACCEPT)`
/// too, BT-accept-u S1), no recursion's
/// instruction (a lone `\X` is taken, BT-X, and a `\X` repeat, BT-X-rep-utf:
/// their reads are [`reads_ascii`]'s) and no `\R` (VS-R, which
/// reads the mode for NEL, LS and PS). A callout point (BT-callout-u,
/// #2282) reads no unit and steps alike in either mode, as a `Jump` to
/// the next instruction. What it adds to
/// [`lemma_run_view`]'s programs are conditions on the capture state,
/// counted groups' tests and empty-iteration checks: each reads no unit
/// and steps alike in either mode; a group beside them, atomic or a
/// lookaround's, steps as in [`lemma_run_view`] ([`lemma_grp_view_cv`]).
pub(crate) open spec fn cv_okl<U: CodeUnit>(p: Program<U>) -> bool {
    &&& anchors_okc(p)
    &&& forall|k: int|
        0 <= k < p.insts@.len() ==> (#[trigger] p.insts@[k] is Verb ==> verbs_ua(p)) && !recurse_inst(p.insts@[k])
            && !(p.insts@[k] is AnyNewline)
}

/// [`anchors_okc`] with variable-length lookbehinds (BT-vlb-u, #2005): a
/// `LookStart` may also be a `spec_vlb::look_v_at` lookbehind in `p`'s
/// own mode (in UTF mode, of at most `btlookn::LOOKN_MAX` characters).
pub(crate) open spec fn anchors_okw<U: CodeUnit>(p: Program<U>) -> bool {
    forall|k: int|
        0 <= k < p.insts@.len() ==> (#[trigger] p.insts@[k] matches Inst::Assert(a) ==> (reads_nl(a) ==> nl_unit(
            p.newline,
        ) < 256)) && (p.insts@[k] is LookStart ==> look1_utf_at(p, k) || look_g_at(p, k) || crate::vm::spec::look_c_at(p, k)
            || crate::vm::spec_vlb::look_v_at(p, k)) && ref_ok_u(p, p.insts@[k])
}

/// [`cv_okl`] with variable-length lookbehinds (BT-vlb-u): [`anchors_okw`],
/// [`cv_okl`]'s instructions, and, where such a lookbehind is, no verb
/// (`spec_vlb::vlb_prog`'s `no_verb_any`), so that the verbs' contexts
/// (`btutf_ctx`) are asked of programs with none only
/// (`btutf_vlb::ctx_v`).
pub(crate) open spec fn cv_okw<U: CodeUnit>(p: Program<U>) -> bool {
    &&& anchors_okw(p)
    &&& forall|k: int|
        0 <= k < p.insts@.len() ==> (#[trigger] p.insts@[k] is Verb ==> verbs_ua(p)) && !recurse_inst(p.insts@[k])
            && !(p.insts@[k] is AnyNewline)
    &&& !crate::vm::spec_vlb::no_vlb(p) ==> crate::vm::spec_vlb::no_verb_any(p)
}

/// What the read-set bridge over `vm_run_cv` ([`lemma_run_view_cv`])
/// asks of a UTF program (BT-vlb-u): [`cv_okl`], or [`cv_okw`], which
/// admits variable-length lookbehinds besides.
pub(crate) open spec fn cv_okv<U: CodeUnit>(p: Program<U>) -> bool {
    cv_okl(p) || cv_okw(p)
}

/// A program of [`cv_okv`] is one of [`cv_okw`]; with no variable-length
/// lookbehind, one of [`cv_okl`].
pub(crate) proof fn lemma_okv(p: Program<u8>)
    requires
        cv_okv(p),
    ensures
        cv_okw(p),
        crate::vm::spec_vlb::no_vlb(p) ==> cv_okl(p),
{
    if cv_okl(p) {
        super::btutf_vlb::lemma_cv_no_vlb(p);
        assert forall|k: int| 0 <= k < p.insts@.len() implies (#[trigger] p.insts@[k] matches Inst::Assert(a) ==> (reads_nl(
            a,
        ) ==> nl_unit(p.newline) < 256)) && (p.insts@[k] is LookStart ==> look1_utf_at(p, k) || look_g_at(p, k)
            || crate::vm::spec::look_c_at(p, k) || crate::vm::spec_vlb::look_v_at(p, k)) && ref_ok_u(p, p.insts@[k]) by {}
    }
    if crate::vm::spec_vlb::no_vlb(p) {
        assert forall|k: int| 0 <= k < p.insts@.len() implies (#[trigger] p.insts@[k] matches Inst::Assert(a) ==> (reads_nl(
            a,
        ) ==> nl_unit(p.newline) < 256)) && (p.insts@[k] is LookStart ==> look1_utf_at(p, k) || look_g_at(p, k)
            || crate::vm::spec::look_c_at(p, k)) && ref_ok_u(p, p.insts@[k]) by {
            assert(!crate::vm::spec_vlb::look_v_at(p, k));
        }
    }
}

/// In a program of [`anchors_okw`], a lookaround is one of the kinds
/// [`lemma_okc_kinds`] names or a variable-length lookbehind, the same in
/// either mode, and none is a non-atomic lookaround or a scan_substring
/// (BT-vlb-u).
pub(crate) proof fn lemma_okw_kinds(p: Program<u8>, k: int)
    requires
        anchors_okw(p),
    ensures
        !crate::vm::spec_napl::look_n_at(p, k) && !crate::vm::spec_scs::scs_at(p, k),
        !crate::vm::spec_napl::look_n_at(nonutf(p), k) && !crate::vm::spec_scs::scs_at(nonutf(p), k),
        crate::vm::spec_vlb::look_v_at(p, k) == crate::vm::spec_vlb::look_v_at(nonutf(p), k),
{
    let q = nonutf(p);
    assert(q.insts == p.insts);
    if 0 <= k < p.insts@.len() {
        assert(q.insts@[k] == p.insts@[k]);
        if p.insts@[k] is LookStart {
            if crate::vm::spec_vlb::look_v_at(p, k) {
                assert(crate::vm::spec_vlb::look_v_at(q, k));
                crate::vm::spec_vlb::lemma_look_v_apart(p, k);
                crate::vm::spec_vlb::lemma_look_v_apart(q, k);
            } else {
                lemma_okc_looks(p, k);
                if !look_g_at(p, k) && !crate::vm::spec::look_c_at(p, k) {
                    assert(look1_utf_at(p, k));
                    assert(look1_at(q, k));
                }
                if crate::vm::spec_vlb::look_v_at(q, k) {
                    crate::vm::spec_vlb::lemma_look_v_apart(q, k);
                }
            }
        }
    }
}

/// [`lemma_okw_kinds`] at every instruction: a program of
/// [`anchors_okw`], and `nonutf(p)`, has no non-atomic lookaround and no
/// scan_substring, and its variable-length lookbehinds are the same in
/// either mode (`spec_vlbu::vlbu_prog`).
pub(crate) proof fn lemma_okw_groups(p: Program<u8>)
    requires
        anchors_okw(p),
    ensures
        crate::vm::spec_napl::no_look_n(p),
        crate::vm::spec_napl::no_look_n(nonutf(p)),
        crate::vm::spec_scs::no_scs(p),
        crate::vm::spec_scs::no_scs(nonutf(p)),
        crate::vm::spec_vlbu::vlbu_prog(p),
        crate::vm::spec_vlb::no_vlb(p) == crate::vm::spec_vlb::no_vlb(nonutf(p)),
{
    let q = nonutf(p);
    assert(q.insts == p.insts);
    assert forall|k: int| 0 <= k < p.insts@.len() implies !#[trigger] crate::vm::spec_napl::look_n_at(p, k) by {
        lemma_okw_kinds(p, k);
    }
    assert forall|k: int| 0 <= k < q.insts@.len() implies !#[trigger] crate::vm::spec_napl::look_n_at(q, k) by {
        lemma_okw_kinds(p, k);
    }
    assert forall|k: int| 0 <= k < p.insts@.len() implies !#[trigger] crate::vm::spec_scs::scs_at(p, k) by {
        lemma_okw_kinds(p, k);
    }
    assert forall|k: int| 0 <= k < q.insts@.len() implies !#[trigger] crate::vm::spec_scs::scs_at(q, k) by {
        lemma_okw_kinds(p, k);
    }
    assert forall|k: int|
        #![trigger crate::vm::spec_vlb::look_v_at(p, k)]
        crate::vm::spec_vlb::look_v_at(Program { utf: false, ..p }, k) implies crate::vm::spec_vlb::look_v_at(p, k) by {
        lemma_okw_kinds(p, k);
    }
    if crate::vm::spec_vlb::no_vlb(p) {
        assert forall|k: int| 0 <= k < q.insts@.len() implies !#[trigger] crate::vm::spec_vlb::look_v_at(q, k) by {
            lemma_okw_kinds(p, k);
        }
    }
    if crate::vm::spec_vlb::no_vlb(q) {
        assert forall|k: int| 0 <= k < p.insts@.len() implies !#[trigger] crate::vm::spec_vlb::look_v_at(p, k) by {
            lemma_okw_kinds(p, k);
        }
    }
}

/// A UTF program of `vm::bt::utf_looks` and [`anchors_okw`] (BT-vlb-u
/// part e, #2005): its variable-length lookbehinds are only in a program
/// with no verb of any kind and no recursion, and with none it is one of
/// [`anchors_okc`]; with recursion it has none.
pub(crate) proof fn lemma_utf_okw(p: Program<u8>)
    requires
        p.utf,
        crate::vm::bt::utf_looks(p),
        anchors_okw(p),
    ensures
        crate::vm::spec_vlb::no_vlb(p) ==> anchors_okc(p),
        !crate::vm::spec_vlb::no_vlb(p) ==> crate::vm::spec_vlb::no_verb_any(p) && crate::vm::spec::no_recurse(p),
{
    if !crate::vm::spec_vlb::no_vlb(p) {
        let k = choose|k: int| 0 <= k < p.insts@.len() && #[trigger] crate::vm::spec_vlb::look_v_at(p, k);
        crate::vm::spec_vlb::lemma_look_v_apart(p, k);
        assert(p.insts@[k] is LookStart);
    } else {
        assert forall|k: int| 0 <= k < p.insts@.len() implies (#[trigger] p.insts@[k] matches Inst::Assert(a) ==> (reads_nl(
            a,
        ) ==> nl_unit(p.newline) < 256)) && (p.insts@[k] is LookStart ==> look1_utf_at(p, k) || look_g_at(p, k)
            || crate::vm::spec::look_c_at(p, k)) && ref_ok_u(p, p.insts@[k]) by {
            assert(!crate::vm::spec_vlb::look_v_at(p, k));
        }
    }
}

/// The verbs the read-set bridge over `vm_run_cv` carries (BT-accept-u
/// S1, #2092): [`verbs_u`]'s, and an unnamed `(*ACCEPT)`
/// (`spec::accept_at`), whose step reads no unit and is the same in
/// either mode over a program of [`anchors_okc`]; no recursion's
/// instruction. It reads the instructions only.
pub(crate) open spec fn verbs_ua<U>(p: Program<U>) -> bool {
    &&& crate::vm::spec::no_recurse(p)
    &&& forall|k: int|
        0 <= k < p.insts@.len() ==> (#[trigger] p.insts@[k] is Verb ==> crate::vm::spec::verb_kind(p, k) is Some
            || crate::vm::spec::accept_at(p, k))
}

/// [`verbs_u`] is one of [`verbs_ua`].
pub(crate) proof fn lemma_verbs_ua(p: Program<u8>)
    requires
        verbs_u(p),
    ensures
        verbs_ua(p),
{
}

/// [`verbs_ua`] reads the instructions only.
pub(crate) proof fn lemma_verbs_ua_insts<U>(p: Program<U>, q: Program<U>)
    requires
        p.insts == q.insts,
        verbs_ua(p),
    ensures
        verbs_ua(q),
{
    assert forall|k: int| 0 <= k < q.insts@.len() implies !recurse_inst(#[trigger] q.insts@[k]) by {
        assert(p.insts@[k] == q.insts@[k]);
    }
    assert forall|k: int| 0 <= k < q.insts@.len() && #[trigger] q.insts@[k] is Verb implies crate::vm::spec::verb_kind(q, k)
        is Some || crate::vm::spec::accept_at(q, k) by {
        assert(p.insts@[k] == q.insts@[k]);
    }
}

/// `spec::accept_to` reads the instructions only (BT-accept-u S1).
pub(crate) proof fn lemma_accept_to_insts<U>(p: Program<U>, q: Program<U>, st: Seq<ChoiceC>, pc: int, r: nat)
    requires
        p.insts == q.insts,
    ensures
        crate::vm::spec::accept_to(p, st, pc, r) == crate::vm::spec::accept_to(q, st, pc, r),
    decreases st.len(),
{
    if st.len() > 0 {
        let d = st.drop_last();
        lemma_accept_to_insts(p, q, d, pc, r);
        lemma_accept_to_insts(p, q, d, pc, r + 1);
        if r > 0 {
            lemma_accept_to_insts(p, q, d, pc, (r - 1) as nat);
        }
    }
}

/// The verbs of a UTF program the read-set bridge over `vm_run_cv` carries
/// (BT-verbs-u, #1968): every `Verb` is one `spec::verb_kind` names (no
/// `(*ACCEPT)`, mark or named verb): an unnamed `(*COMMIT)`, `(*PRUNE)`,
/// `(*SKIP)` or `(*THEN)`, or (S2, #1989) a `(*THEN)` alternative's
/// `ThenBranch` or `ThenGroupEnd` marker; and there is no recursion's
/// instruction. A lookaround or a condition's assertion may enclose a
/// verb (BT-look-cond-u S3). A cutting verb's boundary, none, a
/// lookaround's or condition's mark or a `(*THEN)` alternative's marker,
/// is the same in both modes (`lemma_vb_insts`), and where the read set's
/// guard (`btutf_ctx::cut_static`) holds it is the code's. It reads the
/// instructions only.
/// Since BT-accept-u (#2092) an unnamed `(*ACCEPT)` (`spec::accept_at`)
/// too: it is [`verbs_ua`]'s definition, which the gate
/// (`vm::bt::verbs_u_x`) checks.
pub(crate) open spec fn verbs_u<U>(p: Program<U>) -> bool {
    &&& crate::vm::spec::no_recurse(p)
    &&& forall|k: int|
        0 <= k < p.insts@.len() ==> (#[trigger] p.insts@[k] is Verb ==> crate::vm::spec::verb_kind(p, k) is Some
            || crate::vm::spec::accept_at(p, k))
}

/// [`verbs_u`] reads the instructions only.
pub(crate) proof fn lemma_verbs_u_insts<U>(p: Program<U>, q: Program<U>)
    requires
        p.insts == q.insts,
        verbs_u(p),
    ensures
        verbs_u(q),
{
    assert forall|k: int| 0 <= k < q.insts@.len() implies !recurse_inst(#[trigger] q.insts@[k]) by {
        assert(p.insts@[k] == q.insts@[k]);
    }
    assert forall|k: int| 0 <= k < q.insts@.len() && #[trigger] q.insts@[k] is Verb implies crate::vm::spec::verb_kind(q, k)
        is Some || crate::vm::spec::accept_at(q, k) by {
        assert(p.insts@[k] == q.insts@[k]);
    }
}

/// Every verb of `p` is an unnamed `(*ACCEPT)` (BT-accept-u S2, #2120):
/// what the gate (`vm::bt::utf_looks`) took of a UTF program's verbs
/// beside recursion before BT-verbs-ur, where [`verbs_u`] takes none. It
/// reads the instructions only.
pub(crate) open spec fn acc_only<U>(p: Program<U>) -> bool {
    forall|k: int| 0 <= k < p.insts@.len() ==> (#[trigger] p.insts@[k] is Verb ==> crate::vm::spec::accept_at(p, k))
}

/// Every verb of `p` is one `spec::verb_kind` names or an unnamed
/// `(*ACCEPT)`, beside recursion too (BT-verbs-ur, #2171): [`verbs_u`]
/// without its `no_recurse`. Beside recursion the layout takes only the
/// verbs `spec::rv_verbs` admits (`btrecurse::recs_ok`, BT-recurse-v),
/// which `btutf_rec::cv_okr` carries. It reads the instructions only.
pub(crate) open spec fn verbs_rv<U>(p: Program<U>) -> bool {
    forall|k: int|
        0 <= k < p.insts@.len() ==> (#[trigger] p.insts@[k] is Verb ==> crate::vm::spec::verb_kind(p, k) is Some
            || crate::vm::spec::accept_at(p, k))
}

/// The verbs the read-set bridges over `vm_run_cv` carry in UTF mode:
/// [`verbs_u`]'s, with no recursion, or only unnamed `(*ACCEPT)`s
/// ([`acc_only`], BT-accept-u S2, #2120), or (BT-verbs-ur, #2171)
/// [`verbs_rv`]'s, beside recursion too. [`verbs_rv`] holds whenever
/// either of the first two does, so this limits only which verbs there
/// are, not where they sit beside recursion: that limit (`spec::rv_verbs`)
/// is `btrecurse::recs_ok`'s, kept by `btrecurse::rec_alone_x` and carried
/// to `btutf_rec::cv_okr` by `btrecurse::lemma_rec_rv`.
pub(crate) open spec fn verbs_ur<U>(p: Program<U>) -> bool {
    verbs_u(p) || acc_only(p) || verbs_rv(p)
}

/// [`acc_only`], checked.
pub(crate) fn acc_only_x<U>(p: &crate::vm::prog::Program<U>) -> (r: bool)
    ensures
        r == acc_only(*p),
{
    let mut k = 0;
    while k < p.insts.len()
        invariant
            k <= p.insts@.len(),
            forall|j: int| 0 <= j < k ==> (#[trigger] p.insts@[j] is Verb ==> crate::vm::spec::accept_at(*p, j)),
        decreases p.insts@.len() - k,
    {
        if matches!(p.insts[k], crate::vm::prog::Inst::Verb { .. }) && !super::btenc::accept_x(p, k) {
            return false;
        }
        k += 1;
    }
    true
}

/// [`verbs_rv`], checked (BT-verbs-ur, #2171).
pub(crate) fn verbs_rv_x<U>(p: &crate::vm::prog::Program<U>) -> (r: bool)
    ensures
        r == verbs_rv(*p),
{
    let mut k = 0;
    while k < p.insts.len()
        invariant
            k <= p.insts@.len(),
            forall|j: int|
                0 <= j < k ==> (#[trigger] p.insts@[j] is Verb ==> crate::vm::spec::verb_kind(*p, j) is Some
                    || crate::vm::spec::accept_at(*p, j)),
        decreases p.insts@.len() - k,
    {
        if matches!(p.insts[k], crate::vm::prog::Inst::Verb { .. }) && super::btscope::verb_kind_x(p, k) == 0
            && !super::btenc::accept_x(p, k) {
            return false;
        }
        k += 1;
    }
    true
}

/// [`verbs_ur`], checked: the gate's (`vm::bt::utf_looks_x`,
/// `vm::bt::scan_verb`, `vm::bt::scan_acc`) and the layout's
/// (`btvalidate::layout_base`).
pub(crate) fn verbs_ur_x<U>(p: &crate::vm::prog::Program<U>) -> (r: bool)
    ensures
        r == verbs_ur(*p),
        // In `btsim::bail_nv`'s terms, for `btvalidate::layout_base`.
        r ==> verbs_ua(*p) || acc_only(*p) || verbs_rv(*p),
{
    let r = crate::vm::bt::verbs_u_x(p) || acc_only_x(p) || verbs_rv_x(p);
    proof {
        if verbs_u(*p) {
            assert(verbs_ua(*p));
        }
    }
    r
}

/// A program of [`cv_okl`] has the same assertion conditions in either
/// mode (BT-look-cond-u S2a, [`lemma_okc_looks`]): what
/// `spec::verb_boundary` reads of the mode ([`lemma_vb_insts`]).
pub(crate) proof fn lemma_cv_okl_looks(p: Program<u8>)
    requires
        cv_okl(p),
    ensures
        forall|k: int| #[trigger] crate::vm::spec::look_c_at(p, k) == crate::vm::spec::look_c_at(nonutf(p), k),
{
    assert forall|k: int| #[trigger] crate::vm::spec::look_c_at(p, k) == crate::vm::spec::look_c_at(nonutf(p), k) by {
        lemma_okc_looks(p, k);
    }
}

/// In a program of [`anchors_okc`], a lookaround is a group, and an
/// assertion condition, in `p` just when it is one in `nonutf(p)`
/// (BT-look-cond-u S2a): the mode only narrows a lookbehind's arm, and a
/// lookaround that is either in `nonutf(p)` alone is no one-step one
/// either, which [`anchors_okc`] leaves out.
pub(crate) proof fn lemma_okc_looks(p: Program<u8>, k: int)
    requires
        anchors_okc(p) || anchors_okw(p),
    ensures
        look_g_at(p, k) == look_g_at(nonutf(p), k),
        crate::vm::spec::look_c_at(p, k) == crate::vm::spec::look_c_at(nonutf(p), k),
{
    let q = nonutf(p);
    assert(q.insts == p.insts);
    if 0 <= k < p.insts@.len() && p.insts@[k] is LookStart {
        assert(q.insts@[k] == p.insts@[k]);
        assert(look1_at(q, k) == look1_at(p, k));
        crate::vm::spec::lemma_look_g_not_c(p, k);
        crate::vm::spec::lemma_look_g_not_c(q, k);
        if !look_g_at(p, k) && !crate::vm::spec::look_c_at(p, k) {
            if crate::vm::spec_vlb::look_v_at(p, k) {
                // BT-vlb-u: a variable-length lookbehind, one in either
                // mode, is neither.
                assert(crate::vm::spec_vlb::look_v_at(q, k));
                crate::vm::spec_vlb::lemma_look_v_apart(q, k);
            } else {
                assert(look1_utf_at(p, k));
            }
        }
    }
}

/// The group steps of a program of [`anchors_okc`] and of `nonutf(p)` are
/// the same: `btutfg::lemma_group_same`'s argument, over [`anchors_okc`]
/// (BT-look-cond-u S2a), whose groups are the same in both modes
/// ([`lemma_okc_looks`]).
pub(crate) proof fn lemma_group_same_c(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>)
    requires
        anchors_okc(p) || anchors_okw(p),
        0 <= c.pc < p.insts@.len(),
        0 <= v.floor <= c.pos,
        look_g_at(p, c.pc) ==> super::btutfg::grp_back(nonutf(p), v, c),
    ensures
        crate::vm::spec::group_step(nonutf(p), v, c, stack) == crate::vm::spec::group_step(p, v, c, stack),
{
    let q = nonutf(p);
    assert(q.insts == p.insts);
    lemma_okc_looks(p, c.pc);
    let i = crate::vm::spec::top_mark(stack, true);
    if 0 <= i < stack.len() {
        if let ChoiceC::Mark(m, _) = stack[i] {
            lemma_okc_looks(p, m.pc);
            assert(mark_neg(q, m, crate::vm::spec::MarkKind::Look) == mark_neg(p, m, crate::vm::spec::MarkKind::Look));
        }
    }
    if let Inst::LookStart { look, end, .. } = p.insts@[c.pc] {
        if let LookKind::Behind { max, .. } = look.kind {
            if p.utf && max > 0 && look_g_at(p, c.pc) {
                // BT-lbu-c: the walk back by characters.
                let m = max as int;
                if c.pos - v.floor >= m {
                    assert(super::btutfg::units_ascii(v.s, c.pos - m, c.pos));
                    assert(v.s[c.pos - 1] < 0x80);
                    assert forall|j: int| c.pos - m <= j < c.pos implies (#[trigger] v.s[j]).spec_value() < 0x80 by {
                        assert(v.s[j] < 0x80);
                    }
                    crate::vm::spec_lbu::lemma_behind_u_ascii(p, v, c, stack, max, look.negated, end as int);
                } else {
                    crate::vm::spec_lbu::lemma_behind_u_short(p, v, c, stack, max, look.negated, end as int);
                }
            }
        }
    }
}

/// The assertion condition steps of a program of [`anchors_okc`] and of
/// `nonutf(p)` are the same (BT-look-cond-u S2a): `spec::cond_step` reads
/// the program only through its instructions and `spec::look_c_at`, the
/// same in both ([`lemma_okc_looks`]), at the step's instruction and at
/// the topmost mark's; a lookahead's reads no unit.
pub(crate) proof fn lemma_cond_same(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>)
    requires
        anchors_okc(p) || anchors_okw(p),
        0 <= c.pc < p.insts@.len(),
    ensures
        crate::vm::spec::cond_step(nonutf(p), v, c, stack) == crate::vm::spec::cond_step(p, v, c, stack),
{
    let q = nonutf(p);
    assert(q.insts == p.insts);
    lemma_okc_looks(p, c.pc);
    assert(crate::vm::spec::cond_target(q, c.pc, true) == crate::vm::spec::cond_target(p, c.pc, true));
    assert(crate::vm::spec::cond_target(q, c.pc, false) == crate::vm::spec::cond_target(p, c.pc, false));
    let i = crate::vm::spec::top_mark(stack, true);
    if 0 <= i < stack.len() {
        if let ChoiceC::Mark(m, _) = stack[i] {
            lemma_okc_looks(p, m.pc);
            assert(mark_neg(q, m, crate::vm::spec::MarkKind::Look) == mark_neg(p, m, crate::vm::spec::MarkKind::Look));
            assert(crate::vm::spec::cond_target(q, m.pc, true) == crate::vm::spec::cond_target(p, m.pc, true));
            assert(crate::vm::spec::cond_target(q, m.pc, false) == crate::vm::spec::cond_target(p, m.pc, false));
        }
    }
}

/// An assertion condition's step keeps the places at or past `m`, at
/// most the floor, and the frames (BT-look-cond-u S2a), as a group's
/// (`btutfg::lemma_group_ge`): a mark it pushes snapshots the
/// configuration, a lookbehind's body starts at or past the floor, and
/// its end goes on at its mark's place over a prefix of the stack. And
/// it pushes no closed marker.
pub(crate) proof fn lemma_cond_ge<U: CodeUnit>(
    p: Program<U>,
    q: Program<u8>,
    v: AttemptView<U>,
    s: Seq<u8>,
    c: Config,
    stack: Seq<ChoiceC>,
    m: int,
)
    requires
        places_ge(p, c, stack, m),
        frames_ok(q, s, stack),
        m <= v.floor,
        0 <= c.pc < p.insts@.len(),
    ensures
        crate::vm::spec::cond_step(p, v, c, stack) matches crate::vm::spec::GroupNext::Go(n, st) ==> places_ge(p, n, st, m)
            && frames_ok(q, s, st) && (crate::vm::spec_napl::no_closed(stack) ==> crate::vm::spec_napl::no_closed(st)),
        !(crate::vm::spec::cond_step(p, v, c, stack) is Back),
{
    let ch = ChoiceC::Mark(c, crate::vm::spec::MarkKind::Look);
    match p.insts@[c.pc] {
        Inst::LookStart { .. } => {
            let st = stack.push(ch);
            assert forall|j: int| 0 <= j < st.len() implies snap(#[trigger] st[j]).pos >= m && (st[j] matches ChoiceC::Rep(
                x,
                aux,
            ) ==> (greedy_at(p, x.pc) ==> aux >= m)) && frame_ok(q, s, st[j]) by {
                if j < stack.len() {
                    assert(st[j] == stack[j]);
                }
            }
            if crate::vm::spec_napl::no_closed(stack) {
                assert forall|j: int| 0 <= j < st.len() implies !#[trigger] crate::vm::spec_napl::is_closed(st[j]) by {
                    if j < stack.len() {
                        assert(st[j] == stack[j]);
                    }
                }
            }
        },
        Inst::LookEnd => {
            let i = crate::vm::spec::top_mark(stack, true);
            crate::vm::spec::lemma_top_mark(stack, true);
            if 0 <= i < stack.len() {
                let st = stack.subrange(0, i);
                assert(snap(stack[i]).pos >= m);
                assert forall|j: int| 0 <= j < st.len() implies #[trigger] st[j] == stack[j] by {}
                assert forall|j: int| 0 <= j < st.len() implies snap(#[trigger] st[j]).pos >= m && (st[j] matches ChoiceC::Rep(
                    x,
                    aux,
                ) ==> (greedy_at(p, x.pc) ==> aux >= m)) && frame_ok(q, s, st[j]) by {
                    assert(st[j] == stack[j]);
                }
                if crate::vm::spec_napl::no_closed(stack) {
                    assert forall|j: int| 0 <= j < st.len() implies !#[trigger] crate::vm::spec_napl::is_closed(st[j]) by {
                        assert(st[j] == stack[j]);
                    }
                }
            }
        },
        _ => {},
    }
}

/// [`cv_okl`] of `p` holds of `nonutf(p)`: no part of it reads the mode.
pub(crate) proof fn lemma_cv_okl_nonutf(p: Program<u8>)
    requires
        cv_okl(p),
    ensures
        cv_okl(nonutf(p)),
{
    let q = nonutf(p);
    assert(q.insts == p.insts && q.literals == p.literals && q.newline == p.newline && q.ucp == p.ucp
        && q.extra_options == p.extra_options && q.tables == p.tables && q.compile_options == p.compile_options);
    assert forall|k: int| 0 <= k < q.insts@.len() implies (#[trigger] q.insts@[k] matches Inst::Assert(a) ==> (reads_nl(a)
        ==> nl_unit(q.newline) < 256)) && (q.insts@[k] is LookStart ==> look1_utf_at(q, k) || look_g_at(q, k)
        || crate::vm::spec::look_c_at(q, k)) && ref_ok_u(q, q.insts@[k]) by {
        assert(q.insts@[k] == p.insts@[k]);
        if p.insts@[k] is LookStart {
            // BT-look-cond-u S1: a group is one in either mode; S2a: and
            // an assertion condition.
            lemma_okc_looks(p, k);
            if !look_g_at(p, k) && !crate::vm::spec::look_c_at(p, k) {
                assert(look1_utf_at(p, k));
                assert(q.insts@[k + 1] == p.insts@[k + 1]);
            }
        }
        assert(ref_ok_u(p, p.insts@[k]));
    }
    assert forall|k: int| 0 <= k < q.insts@.len() implies (#[trigger] q.insts@[k] is Verb ==> verbs_ua(q)) && !recurse_inst(
        q.insts@[k],
    ) && !(q.insts@[k] is AnyNewline) by {
        assert(q.insts@[k] == p.insts@[k]);
        if p.insts@[k] is Verb {
            lemma_verbs_ua_insts(p, q);
        }
    }
}

/// A program of [`cv_okv`] has no recursion's instruction, in either mode.
pub(crate) proof fn lemma_cv_okl_norec(p: Program<u8>)
    requires
        cv_okv(p),
    ensures
        crate::vm::spec::no_recurse(p),
        crate::vm::spec::no_recurse(nonutf(p)),
{
    // BT-vlb-u: [`cv_okw`]'s too.
    lemma_okv(p);
    let q = nonutf(p);
    assert forall|k: int| 0 <= k < p.insts@.len() implies !recurse_inst(#[trigger] p.insts@[k]) by {}
    assert forall|k: int| 0 <= k < q.insts@.len() implies !recurse_inst(#[trigger] q.insts@[k]) by {
        assert(q.insts@[k] == p.insts@[k]);
    }
}

/// A program of [`anchors_okc`], and `nonutf(p)`, has no non-atomic
/// lookaround, variable-length lookbehind or scan_substring: its
/// lookarounds are one-step ones or groups (`look_g_at`, the same in
/// either mode, BT-look-cond-u S1).
pub(crate) proof fn lemma_okc_groups(p: Program<u8>)
    requires
        anchors_okc(p),
    ensures
        crate::vm::spec_napl::no_napl(p),
        crate::vm::spec_napl::no_napl(nonutf(p)),
        crate::vm::spec_scs::no_scs(p),
        crate::vm::spec_scs::no_scs(nonutf(p)),
{
    let q = nonutf(p);
    assert(q.insts == p.insts);
    assert forall|k: int| 0 <= k < p.insts@.len() implies !crate::vm::spec_napl::look_n_at(p, k)
        && !crate::vm::spec_vlb::look_v_at(p, k) && !crate::vm::spec_scs::scs_at(p, k) && !crate::vm::spec_napl::look_n_at(
        q,
        k,
    ) && !crate::vm::spec_vlb::look_v_at(q, k) && !crate::vm::spec_scs::scs_at(q, k) by {
        lemma_okc_kinds(p, k);
    }
    assert(crate::vm::spec_napl::no_napl(p)) by {
        assert forall|k: int| 0 <= k < p.insts@.len() implies !crate::vm::spec_napl::look_n_at(p, k)
            && !crate::vm::spec_vlb::look_v_at(p, k) by {
            lemma_okc_kinds(p, k);
        }
    }
    assert(crate::vm::spec_napl::no_napl(q)) by {
        assert forall|k: int| 0 <= k < q.insts@.len() implies !crate::vm::spec_napl::look_n_at(q, k)
            && !crate::vm::spec_vlb::look_v_at(q, k) by {
            lemma_okc_kinds(p, k);
        }
    }
    assert forall|k: int| 0 <= k < p.insts@.len() implies !#[trigger] crate::vm::spec_scs::scs_at(p, k) by {
        lemma_okc_kinds(p, k);
    }
    assert forall|k: int| 0 <= k < q.insts@.len() implies !#[trigger] crate::vm::spec_scs::scs_at(q, k) by {
        lemma_okc_kinds(p, k);
    }
}

/// [`lemma_okc_groups`] at `k`: a one-step lookaround or a group, ahead or
/// behind by one length, is none of the other kinds, in either mode.
proof fn lemma_okc_kinds(p: Program<u8>, k: int)
    requires
        anchors_okc(p),
    ensures
        !crate::vm::spec_napl::look_n_at(p, k) && !crate::vm::spec_vlb::look_v_at(p, k) && !crate::vm::spec_scs::scs_at(p, k),
        !crate::vm::spec_napl::look_n_at(nonutf(p), k) && !crate::vm::spec_vlb::look_v_at(nonutf(p), k)
            && !crate::vm::spec_scs::scs_at(nonutf(p), k),
{
    let q = nonutf(p);
    assert(q.insts == p.insts);
    if 0 <= k < p.insts@.len() {
        assert(q.insts@[k] == p.insts@[k]);
        if p.insts@[k] is LookStart {
            // BT-look-cond-u S2a: a condition (`cond_no` set) is none.
            if !look_g_at(p, k) && !crate::vm::spec::look_c_at(p, k) {
                assert(look1_utf_at(p, k));
                assert(look1_at(q, k));
            }
        }
    }
}

/// In a program with no non-atomic lookaround, variable-length lookbehind
/// or scan_substring, over a stack with no closed marker
/// (`spec_napl::no_closed`, what a run of such a program pushes), where
/// the group's step is `Stuck` so are a non-atomic lookaround's, a
/// variable-length lookbehind's and a scan_substring's (`vm_run_cv`'s
/// fall-through).
pub(crate) proof fn lemma_cv_stuck(prog: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>)
    requires
        crate::vm::spec_napl::no_napl(prog),
        crate::vm::spec_scs::no_scs(prog),
        crate::vm::spec_napl::no_closed(stack),
        0 <= c.pc < prog.insts@.len(),
    ensures
        crate::vm::spec::group_step(prog, v, c, stack) is Stuck ==> crate::vm::spec_napl::napl_step(prog, v, c, stack) is Stuck
            && crate::vm::spec_vlb::vlb_step(prog, v, c, stack) is Stuck && crate::vm::spec_scs::scs_step(
            prog,
            v,
            c,
            stack,
        ) is Stuck,
{
    if crate::vm::spec::group_step(prog, v, c, stack) is Stuck {
        crate::vm::spec_napl::lemma_napl_stuck(prog, v, c, stack);
    }
    crate::vm::spec_vlb::lemma_no_napl_vlb(prog, v, c, stack);
    crate::vm::spec_scs::lemma_scs_stuck(prog, v, c, stack);
}

/// The bridge over a read set ([`lemma_run_view`]) over `vm_run_cv`
/// (BT-u-cv): the run with verbs of `nonutf(p)` whose reads are below
/// 0x80 ([`reads_ascii`]) is the run of `p` itself, for a program of
/// [`cv_okl`], on any subject, from a configuration whose places are at
/// or past the floor and whose greedy choice points are [`frame_ok`]. A
/// condition, a counted group's test and an empty-iteration check read no
/// unit and step alike in either mode; a counted group's choice point is
/// a place at the position, so at or past the floor.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_run_view_cv(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        cv_okv(p) || super::btutf_scsb::nsl_ok(p, v, c, stack) || super::btutf_scsc::scs_ok(p, v, c, stack),
        0 <= v.floor,
        cv_okv(p) ==> places_ge(p, c, stack, v.floor),
        cv_okv(p) || super::btutf_scsb::nsl_ok(p, v, c, stack) ==> frames_ok(nonutf(p), v.s, stack),
        cv_okv(p) ==> crate::vm::spec_napl::no_closed(stack),
        reads_ascii(nonutf(p), v, c, stack, fuel),
        cv_okv(p) ==> super::btutf_vlb::ctx_v(nonutf(p), c.pc, stack),
    ensures
        vm_run_cv(nonutf(p), v, c, stack, fuel) == vm_run_cv(p, v, c, stack, fuel),
    decreases fuel, 0nat,
{
    // BT-scs-u part b: a program with non-atomic lookarounds and no
    // scan_substring (`btutf_scsb::cv_okn_n`) is
    // `btutf_scsb::lemma_run_view_cvn`'s; part c: one with a
    // scan_substring, over the frames of the view in force at each and
    // the stack's structure (`btutf_scsc::scs_ok`), is
    // `btutf_scsc::lemma_run_view_cvs`'s.
    if !cv_okv(p) {
        if super::btutf_scsb::nsl_ok(p, v, c, stack) {
            super::btutf_scsb::lemma_run_view_cvn(p, v, c, stack, fuel);
        } else {
            super::btutf_scsc::lemma_run_view_cvs(p, v, c, stack, fuel);
        }
        return;
    }
    reveal_with_fuel(vm_run_cv, 1);
    reveal_with_fuel(reads_ascii, 1);
    lemma_okv(p);
    let q = nonutf(p);
    if fuel == 0 || !(0 <= c.pc < p.insts@.len()) {
        return;
    }
    // BT-verbs-u S2a: the contexts go along (`btutf_ctx`, asked of a
    // program with no variable-length lookbehind, `btutf_vlb::ctx_v`), and
    // every backtrack below is from here.
    super::btutf_vlb::lemma_cv_fail(q, c.pc, stack);
    let f = (fuel - 1) as nat;
    let inst = p.insts@[c.pc];
    let pos = c.pos;
    let m = v.floor;
    assert(q.insts@[c.pc] == inst);
    assert(q.insts == p.insts);
    if inst is Verb {
        // An unnamed verb (BT-verbs-u): [`lemma_verb_view_cv`]'s; an
        // unnamed `(*ACCEPT)` (BT-accept-u S1): [`lemma_accept_view_cv`]'s.
        if crate::vm::spec::accept_at(p, c.pc) {
            lemma_accept_view_cv(p, v, c, stack, f);
        } else {
            lemma_verb_view_cv(p, v, c, stack, f);
        }
        return;
    }
    assert(!(inst is Verb) && !recurse_inst(inst) && !(inst is AnyNewline));
    assert(look1_at(q, c.pc) == look1_at(p, c.pc));
    if inst is AtomicStart || inst is AtomicEnd || inst is LookEnd || inst is LookStart && !look1_at(p, c.pc) {
        // A group's start or end, an atomic group's (BT-atomic-u-cv) or a
        // lookaround group's (BT-look-cond-u S1): [`lemma_grp_view_cv`]'s.
        assert(!local_item(inst) && !state_inst(inst));
        assert(reads_grp(q, v, c, stack, f));
        lemma_grp_view_cv(p, v, c, stack, f);
        return;
    }
    // No other instruction is a group's, and none is an assertion
    // condition's (VS-look-cond; a one-step lookaround is none):
    // `vm_run_cv`'s fall-through is `Stuck`.
    // A variable-length lookbehind's `LookStart` is no one-step one
    // (BT-vlb-u), so its step is a group's.
    lemma_okw_groups(p);
    if crate::vm::spec_vlb::look_v_at(p, c.pc) {
        crate::vm::spec_vlb::lemma_look_v_apart(p, c.pc);
    }
    if crate::vm::spec_vlb::look_v_at(q, c.pc) {
        crate::vm::spec_vlb::lemma_look_v_apart(q, c.pc);
    }
    crate::vm::spec_napl::lemma_no_closed(stack);
    crate::vm::spec::lemma_look_g_not_c(p, c.pc);
    crate::vm::spec::lemma_look_g_not_c(q, c.pc);
    assert(crate::vm::spec::cond_step(p, v, c, stack) is Stuck && crate::vm::spec::cond_step(q, v, c, stack) is Stuck);
    super::btutf_vlb::lemma_cv_stuck_w(p, v, c, stack);
    super::btutf_vlb::lemma_cv_stuck_w(q, v, c, stack);
    assert(crate::vm::spec::verb_kind(p, c.pc) is None && crate::vm::spec::verb_kind(q, c.pc) is None);
    assert(!crate::vm::spec::accept_at(p, c.pc) && !crate::vm::spec::accept_at(q, c.pc));
    match inst {
        Inst::Jump(t) => {
            super::btutf_vlb::lemma_cv_go(q, stack, c.pc, t as int);
            lemma_run_view_cv(p, v, moved(c, t as int, pos), stack, f);
        },
        // A callout point (BT-callout-u, #2282): reads no unit, on to the
        // next instruction in both modes, as a `Jump` to it.
        Inst::Callout(_) => {
            super::btutf_vlb::lemma_cv_go(q, stack, c.pc, c.pc + 1);
            lemma_run_view_cv(p, v, moved(c, c.pc + 1, pos), stack, f);
        },
        Inst::Split { first, second } => {
            let ch = ChoiceC::At(moved(c, second as int, pos));
            lemma_frames_push(q, v.s, stack, ch);
            lemma_ge_push(p, c, stack, ch, moved(c, first as int, pos), m);
            super::btutf_vlb::lemma_cv_push(q, stack, c.pc, ch, first as int);
            lemma_run_view_cv(p, v, moved(c, first as int, pos), stack.push(ch), f);
        },
        Inst::Fail => lemma_back_view_cv(p, v, stack, f),
        Inst::Match => if !match_ok(state_view(v, c), pos) {
            lemma_back_view_cv(p, v, stack, f);
        },
        Inst::Assert(a) => {
            super::btutf_vlb::lemma_cv_go(q, stack, c.pc, c.pc + 1);
            assert(reads_nl(a) ==> nl_unit(p.newline) < 256);
            lemma_anchor_ascii(a, v.s, v.whole, v.true_end, v.notbol, v.noteol, v.start_offset, p.newline, pos);
            if anchor_spec(a, v.s, v.whole, v.true_end, v.notbol, v.noteol, v.start_offset, q.newline, false, pos) {
                lemma_run_view_cv(p, v, moved(c, c.pc + 1, pos), stack, f);
            } else {
                lemma_back_view_cv(p, v, stack, f);
            }
        },
        Inst::WordBoundary { negated } => {
            super::btutf_vlb::lemma_cv_go(q, stack, c.pc, c.pc + 1);
            lemma_step_wb(p.tables, v.s, v.floor, pos, negated);
            if boundary_spec(q.tables, v.s, v.floor, false, pos, negated) {
                lemma_run_view_cv(p, v, moved(c, c.pc + 1, pos), stack, f);
            } else {
                lemma_back_view_cv(p, v, stack, f);
            }
        },
        Inst::UcpWordBoundary { negated } => {
            super::btutf_vlb::lemma_cv_go(q, stack, c.pc, c.pc + 1);
            lemma_step_ucp_wb(v.s, v.floor, pos, negated);
            if ucp_boundary_spec(v.s, v.floor, false, pos, negated) {
                lemma_run_view_cv(p, v, moved(c, c.pc + 1, pos), stack, f);
            } else {
                lemma_back_view_cv(p, v, stack, f);
            }
        },
        Inst::LookStart { .. } => {
            assert(!look_g_at(p, c.pc));
            assert(look1_utf_at(p, c.pc));
            assert(look1_at(q, c.pc));
            super::btutf_vlb::lemma_cv_go(q, stack, c.pc, c.pc + 3);
            lemma_look1_view(p, v, c.pc, pos);
            if look1_holds(q, v, c.pc, pos) {
                lemma_run_view_cv(p, v, moved(c, c.pc + 3, pos), stack, f);
            } else {
                lemma_back_view_cv(p, v, stack, f);
            }
        },
        Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefWide { .. } => {
            super::btutf_vlb::lemma_cv_go(q, stack, c.pc, c.pc + 1);
            lemma_step_ref(p, v, c, inst);
            crate::vm::spec::lemma_ref_next_ge(q, v, c, inst);
            match ref_next_c(q, v, c, inst) {
                Some(Some(e)) => {
                    assert(e >= pos);
                    lemma_run_view_cv(p, v, moved(c, c.pc + 1, e), stack, f);
                },
                Some(None) => lemma_back_view_cv(p, v, stack, f),
                None => {},
            }
        },
        // A condition on the capture state (BT-cond): the same branch in
        // either mode.
        Inst::Cond { .. } => {
            super::btutf_rec::lemma_cond_next_r_mode(p, c, stack, inst);
            if let Some(t) = cond_next_r(q, c, stack, inst) {
                super::btutf_vlb::lemma_cv_go(q, stack, c.pc, t);
                lemma_run_view_cv(p, v, moved(c, t, pos), stack, f);
            }
        },
        // A counted group's test or an empty-iteration check (BT-count):
        // the same way on in either mode, its choice point a place at the
        // position.
        Inst::Repeat { .. } | Inst::NullCheck { .. } => {
            if let Some((t, x)) = count_next_c(c, inst) {
                if let Some(y) = x {
                    let ch = ChoiceC::At(y);
                    assert(y.pos == pos);
                    lemma_frames_push(q, v.s, stack, ch);
                    lemma_ge_push(p, c, stack, ch, moved(c, t, pos), m);
                    assert(crate::vm::spec_napl::no_closed(stack.push(ch)));
                    super::btutf_vlb::lemma_cv_push(q, stack, c.pc, ch, t);
                } else {
                    super::btutf_vlb::lemma_cv_go(q, stack, c.pc, t);
                }
                lemma_run_view_cv(p, v, moved(c, t, pos), count_stack(stack, x), f);
            }
        },
        Inst::RepeatOne { min, max, mode } => if crate::vm::nlrep::nlw_rep(q, c.pc) {
            // BT-R-rep-utf: a repeat of the view's `NlWide` steps the same
            // in either mode.
            crate::vm::nlrep::lemma_nlw_rep_mode(q, p, v.s, c.pc, pos, 0, min, max, mode);
            super::btnlu2::lemma_nlw_rep_start_ge(q, v.s, c.pc, pos, min, max, mode, m);
            let r = crate::vm::nlrep::nrep_start(q, v.s, c.pc, pos, min, max, mode);
            assert(super::btutf::rep_ge(p, r, m));
            lemma_rep_view_cv(p, v, c, r, stack, f);
        } else if crate::vm::xrep::xg_rep(q, c.pc) {
            // BT-X-rep-utf: a `\X` repeat's run over units below 0x80
            // takes in UTF mode the clusters it takes outside it.
            lemma_reads_xrep(q, v, c, stack, fuel, min, max, mode);
            crate::vm::xrep::lemma_xg_rep_not_local(q, c.pc);
            super::btxgrep::lemma_xrep_start_mode(p, v.s, v.floor, c.pc, pos, min, max, mode);
            super::btxgrep::lemma_xrep_ge(p, v.s, v.floor, c.pc, pos, 0, min, max, mode, m);
            crate::vm::spec_xrep_cs::lemma_xrep_at(q, v.s, v.floor, c.pc, pos, 0, min, max, mode);
            lemma_rep_view_cv(p, v, c, crate::vm::xrep::xrep_start(q, v.s, v.floor, c.pc, pos, min, max, mode), stack, f);
        } else {
            lemma_step_rep_start(p, v.s, m, c.pc, pos, min, max, mode);
            lemma_rep_start_ge(p, v.s, c.pc, pos, min, max, mode, m);
            crate::vm::spec::lemma_rep_at(q, v.s, c.pc, pos, 0, min, max, mode);
            lemma_rep_view_cv(p, v, c, rep_start(q, v.s, c.pc, pos, min, max, mode), stack, f);
        },
        // BT-wide: a `LiteralAlt` steps the same in either mode.
        Inst::LiteralAlt { first, count } => {
            super::btutf_vlb::lemma_cv_go(q, stack, c.pc, c.pc + 1);
            crate::vm::spec_lalt::lemma_lalt_moves(q.literals@, v.s, pos, first, count);
            match crate::vm::spec_lalt::lalt_spec(q.literals@, v.s, pos, first, count) {
                Some(e) => lemma_run_view_cv(p, v, moved(c, c.pc + 1, e), stack, f),
                None => lemma_back_view_cv(p, v, stack, f),
            }
        },
        // VS-wany: an `AnyWide` steps the same in either mode.
        Inst::AnyWide { nl } => {
            super::btutf_vlb::lemma_cv_go(q, stack, c.pc, c.pc + 1);
            crate::vm::spec::lemma_wany_mode(q, p, v.s, pos, nl);
            crate::vm::spec::lemma_wany_moves(q, v.s, pos, nl);
            match crate::vm::spec::wany_spec(q, v.s, pos, nl) {
                Some(e) => lemma_run_view_cv(p, v, moved(c, c.pc + 1, e), stack, f),
                None => lemma_back_view_cv(p, v, stack, f),
            }
        },
        // VS-nlw: an `NlWide` steps the same in either mode.
        Inst::NlWide => {
            super::btutf_vlb::lemma_cv_go(q, stack, c.pc, c.pc + 1);
            crate::vm::spec::lemma_nlw_mode(q, p, v, pos);
            crate::vm::spec::lemma_nlw_moves(q, v, pos);
            match crate::vm::spec::nlw_next(q, v, pos) {
                Some(e) => lemma_run_view_cv(p, v, moved(c, c.pc + 1, e), stack, f),
                None => lemma_back_view_cv(p, v, stack, f),
            }
        },
        // BT-sr-u: a script run's check over units below 0x80 passes in
        // both modes (SC1-L1 outside UTF mode, SC1-A in it).
        Inst::ScriptRun { reg } => {
            super::btutf_vlb::lemma_cv_go(q, stack, c.pc, c.pc + 1);
            super::btsru::lemma_sru_mode(p, v, c, reg, fuel);
            if fuel >= crate::vm::spec::sr_cost(c, reg) && crate::vm::spec::sr_next(q, v, c, reg) is Some {
                lemma_run_view_cv(p, v, moved(c, c.pc + 1, pos), stack, (fuel - crate::vm::spec::sr_cost(c, reg)) as nat);
            }
        },
        // BT-X: a lone `\X` over units below 0x80 ends in UTF mode where
        // it ends outside it (`btxg::lemma_xg_mode`).
        Inst::ExtGrapheme => {
            super::btutf_vlb::lemma_cv_go(q, stack, c.pc, c.pc + 1);
            super::btxg::lemma_xg_mode(v.s, v.floor, pos);
            match crate::vm::spec::xg_next(q, v, pos) {
                Some(e) => {
                    crate::vm::spec::lemma_xg_next_within(q, v, pos);
                    lemma_run_view_cv(p, v, moved(c, c.pc + 1, e), stack, f);
                },
                None => lemma_back_view_cv(p, v, stack, f),
            }
        },
        _ => {
            if local_item(inst) {
                super::btutf_vlb::lemma_cv_go(q, stack, c.pc, c.pc + 1);
                // VS-narrow: a narrow item at a wide unit fails in both.
                super::btnarrow::lemma_step_item_n(p, v.s, m, pos, inst);
                lemma_item_fwd(q, v.s, pos, inst);
                match local_item_spec(q, v.s, pos, inst) {
                    Some(e) => lemma_run_view_cv(p, v, moved(c, c.pc + 1, e), stack, f),
                    None => lemma_back_view_cv(p, v, stack, f),
                }
            } else if state_inst(inst) {
                if let Some(n) = state_step(inst, c) {
                    assert(n.pos == c.pos);
                    assert(n.pc == c.pc + 1);
                    super::btutf_vlb::lemma_cv_go(q, stack, c.pc, n.pc);
                    lemma_run_view_cv(p, v, n, stack, f);
                }
            }
        },
    }
}

/// [`lemma_run_view_cv`] at a group's start or end, an atomic group's
/// (BT-atomic-u-cv) or a lookaround group's (BT-look-cond-u S1): the step
/// is the same in both programs (`btutfg::lemma_group_same`) and reads no
/// unit but a lookbehind's walk back ([`reads_grp`]'s `grp_back`); the
/// reads of where it goes are [`reads_grp`]'s, and the contexts go along
/// ([`lemma_grp_ctx_cv`]). Where it is `Stuck` (an end with no mark of
/// its own on top), so is the rest of `vm_run_cv`'s fall-through, over a
/// stack with no closed marker ([`lemma_cv_stuck`]).
#[verifier::spinoff_prover]
proof fn lemma_grp_view_cv(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, f: nat)
    requires
        cv_okv(p),
        0 <= v.floor,
        0 <= c.pc < p.insts@.len(),
        p.insts@[c.pc] is AtomicStart || p.insts@[c.pc] is AtomicEnd || p.insts@[c.pc] is LookEnd || p.insts@[c.pc] is LookStart
            && !look1_at(p, c.pc),
        places_ge(p, c, stack, v.floor),
        frames_ok(nonutf(p), v.s, stack),
        crate::vm::spec_napl::no_closed(stack),
        reads_grp(nonutf(p), v, c, stack, f),
        super::btutf_vlb::ctx_v(nonutf(p), c.pc, stack),
    ensures
        vm_run_cv(nonutf(p), v, c, stack, f + 1) == vm_run_cv(p, v, c, stack, f + 1),
    decreases f, 3nat,
{
    reveal_with_fuel(vm_run_cv, 1);
    reveal(reads_grp);
    lemma_okv(p);
    lemma_okw_groups(p);
    let q = nonutf(p);
    assert(q.insts == p.insts);
    let inst = p.insts@[c.pc];
    assert(q.insts@[c.pc] == inst);
    assert(!local_item(inst) && !state_inst(inst) && !look1_at(p, c.pc) && !look1_at(q, c.pc));
    assert(crate::vm::spec::verb_kind(p, c.pc) is None && crate::vm::spec::verb_kind(q, c.pc) is None);
    assert(!crate::vm::spec::accept_at(p, c.pc) && !crate::vm::spec::accept_at(q, c.pc));
    lemma_okc_looks(p, c.pc);
    lemma_group_same_c(p, v, c, stack);
    super::btutfg::lemma_group_ge(p, q, v, v.s, c, stack, v.floor);
    super::btutf_vlb::lemma_grp_closed(q, v, c, stack);
    if crate::vm::spec_vlb::no_vlb(q) {
        lemma_grp_ctx_cv(q, v, c, stack);
    }
    match crate::vm::spec::group_step(p, v, c, stack) {
        crate::vm::spec::GroupNext::Go(n, st) => lemma_run_view_cv(p, v, n, st, f),
        crate::vm::spec::GroupNext::Back(st) => lemma_back_view_cv(p, v, st, f),
        crate::vm::spec::GroupNext::Stuck => {
            // An assertion condition (BT-look-cond-u S2a): the same step
            // in both, reading no unit; where it too is `Stuck`, so is the
            // rest of the fall-through.
            lemma_cond_same(p, v, c, stack);
            lemma_cond_ge(p, q, v, v.s, c, stack, v.floor);
            match crate::vm::spec::cond_step(p, v, c, stack) {
                crate::vm::spec::GroupNext::Go(n, st) => lemma_run_view_cv(p, v, n, st, f),
                crate::vm::spec::GroupNext::Back(st) => {},
                crate::vm::spec::GroupNext::Stuck => {
                    // No non-atomic lookaround steps; a variable-length
                    // lookbehind's step (BT-vlb-u) is the same in both,
                    // and so are the runs on
                    // (`btutf_vlb::lemma_vlb_view_cv`); where it too is
                    // `Stuck`, so is a scan_substring's.
                    super::btutf_vlb::lemma_napl_stuck_n(p, v, c, stack);
                    super::btutf_vlb::lemma_napl_stuck_n(q, v, c, stack);
                    // BT-scs-u: the read set's fall-through is
                    // `btutf_vlb::reads_vlb` here.
                    super::btutf_scs::lemma_reads_nsv_vlb(q, v, c, stack, f);
                    super::btutf_vlb::lemma_vlb_view_cv(p, v, c, stack, f);
                    crate::vm::spec_scs::lemma_scs_stuck(p, v, c, stack);
                    crate::vm::spec_scs::lemma_scs_stuck(q, v, c, stack);
                },
            }
        },
    }
}

/// The contexts and the closed markers through a group's step of a
/// program outside UTF mode (BT-look-cond-u S1; `btutf_ctx`): where it
/// goes on, control may stand over the stack it leaves, and where it
/// backtracks, that stack is one to backtrack over; neither holds a
/// closed marker.
#[verifier::spinoff_prover]
proof fn lemma_grp_ctx_cv(q: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>)
    requires
        !q.utf,
        0 <= c.pc < q.insts@.len(),
        crate::vm::spec_napl::no_closed(stack),
        ctx_all(q, c.pc, stack),
    ensures
        crate::vm::spec::group_step(q, v, c, stack) matches crate::vm::spec::GroupNext::Go(n, st) ==> ctx_all(q, n.pc, st)
            && crate::vm::spec_napl::no_closed(st),
        crate::vm::spec::group_step(q, v, c, stack) matches crate::vm::spec::GroupNext::Back(st) ==> ctx_back(q, st)
            && crate::vm::spec_napl::no_closed(st),
        // BT-look-cond-u S2a: and through an assertion condition's step.
        crate::vm::spec::cond_step(q, v, c, stack) matches crate::vm::spec::GroupNext::Go(n, st) ==> ctx_all(q, n.pc, st),
{
    crate::vm::spec_napl::lemma_no_closed(stack);
    lemma_ca_fail(q, c.pc, stack);
    match q.insts@[c.pc] {
        Inst::AtomicStart => {
            assert(!crate::vm::spec_napl::is_closed(ChoiceC::Mark(c, crate::vm::spec::MarkKind::Atomic)));
            lemma_ca_atomic_start(q, stack, c);
        },
        Inst::AtomicEnd => {
            crate::vm::spec::lemma_top_mark(stack, false);
            lemma_ca_atomic_end(q, stack, c.pc);
        },
        Inst::LookStart { .. } => if look_g_at(q, c.pc) {
            assert(!crate::vm::spec_napl::is_closed(ChoiceC::Mark(c, crate::vm::spec::MarkKind::Look)));
            lemma_ca_look_start(q, stack, c);
            lemma_ca_look_past(q, stack, c.pc);
        } else if crate::vm::spec::look_c_at(q, c.pc) {
            lemma_ca_look_start(q, stack, c);
            lemma_ca_cond_past(q, stack, c.pc, true);
            lemma_ca_cond_past(q, stack, c.pc, false);
        },
        Inst::LookEnd => {
            crate::vm::spec::lemma_top_mark(stack, true);
            let i = crate::vm::spec::top_mark(stack, true);
            if 0 <= i < stack.len() {
                if let ChoiceC::Mark(m, _) = stack[i] {
                    if (look_g_at(q, m.pc) || crate::vm::spec::look_c_at(q, m.pc)) && q.insts@[m.pc]->end as int == c.pc {
                        lemma_ca_look_end(q, stack, c.pc);
                        assert(crate::vm::spec::cond_target(q, m.pc, true) == c.pc + 1);
                    }
                }
            }
        },
        _ => {},
    }
}

/// [`lemma_run_view_cv`] at an unnamed verb (BT-verbs-u): both programs
/// push its choice point and go on past it, reading no unit; the choice
/// point is a place at the position, so at or past the floor.
#[verifier::spinoff_prover]
proof fn lemma_verb_view_cv(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, f: nat)
    requires
        cv_okv(p),
        0 <= v.floor,
        0 <= c.pc < p.insts@.len(),
        p.insts@[c.pc] is Verb,
        !crate::vm::spec::accept_at(p, c.pc),
        places_ge(p, c, stack, v.floor),
        frames_ok(nonutf(p), v.s, stack),
        crate::vm::spec_napl::no_closed(stack),
        reads_ascii(nonutf(p), v, c, stack, f + 1),
        super::btutf_vlb::ctx_v(nonutf(p), c.pc, stack),
    ensures
        vm_run_cv(nonutf(p), v, c, stack, f + 1) == vm_run_cv(p, v, c, stack, f + 1),
    decreases f, 3nat,
{
    reveal_with_fuel(vm_run_cv, 1);
    reveal_with_fuel(reads_ascii, 1);
    // A program with a verb has no variable-length lookbehind (BT-vlb-u),
    // so the contexts are asked of it.
    lemma_okv(p);
    super::btutf_vlb::lemma_verb_no_vlb(p, c.pc);
    let q = nonutf(p);
    assert(q.insts == p.insts);
    let inst = p.insts@[c.pc];
    assert(q.insts@[c.pc] == inst);
    assert(verbs_ua(p));
    assert(crate::vm::spec::verb_kind(p, c.pc) is Some);
    assert(crate::vm::spec::verb_kind(q, c.pc) == crate::vm::spec::verb_kind(p, c.pc));
    assert(!local_item(inst) && !state_inst(inst) && !look1_at(p, c.pc) && !look1_at(q, c.pc));
    let ch = ChoiceC::Verb(c);
    let n = moved(c, c.pc + 1, c.pos);
    lemma_frames_push(q, v.s, stack, ch);
    lemma_ge_push(p, c, stack, ch, n, v.floor);
    crate::vm::spec_napl::lemma_no_closed(stack);
    assert(!crate::vm::spec_napl::is_closed(ch));
    assert(crate::vm::spec_napl::no_closed(stack.push(ch)));
    lemma_ca_verb(q, stack, c);
    lemma_run_view_cv(p, v, n, stack.push(ch), f);
}

/// [`lemma_run_view_cv`] at an unnamed `(*ACCEPT)` (BT-accept-u S1,
/// #2092): both programs take the same step (`spec::accept_end`,
/// `spec::accept_step`, which read the instructions, the view and, for a
/// lookaround's mark, `look_g_at` and `look_c_at`, the same in either mode
/// over [`anchors_okc`]), reading no unit. On past a lookaround it ends,
/// from the mark's position over the stack cut below it, a prefix that
/// keeps the floor, the frames and the contexts
/// (`btutf_ctx::lemma_ca_accept`); a backtrack over that prefix or the
/// stack as it is likewise.
#[verifier::spinoff_prover]
proof fn lemma_accept_view_cv(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, f: nat)
    requires
        cv_okv(p),
        0 <= v.floor,
        0 <= c.pc < p.insts@.len(),
        crate::vm::spec::accept_at(p, c.pc),
        places_ge(p, c, stack, v.floor),
        frames_ok(nonutf(p), v.s, stack),
        crate::vm::spec_napl::no_closed(stack),
        reads_ascii(nonutf(p), v, c, stack, f + 1),
        super::btutf_vlb::ctx_v(nonutf(p), c.pc, stack),
    ensures
        vm_run_cv(nonutf(p), v, c, stack, f + 1) == vm_run_cv(p, v, c, stack, f + 1),
    decreases f, 3nat,
{
    reveal_with_fuel(vm_run_cv, 1);
    // A program with a verb has no variable-length lookbehind (BT-vlb-u),
    // so the contexts are asked of it, and it is one of `cv_okl`.
    lemma_okv(p);
    super::btutf_vlb::lemma_verb_no_vlb(p, c.pc);
    let q = nonutf(p);
    assert(q.insts == p.insts);
    let inst = p.insts@[c.pc];
    assert(q.insts@[c.pc] == inst);
    assert(crate::vm::spec::accept_at(q, c.pc));
    assert(crate::vm::spec::verb_kind(p, c.pc) is None && crate::vm::spec::verb_kind(q, c.pc) is None);
    assert(!local_item(inst) && !state_inst(inst) && !look1_at(p, c.pc) && !look1_at(q, c.pc));
    lemma_reads_accept(q, v, c, stack, f + 1);
    lemma_cv_okl_norec(p);
    lemma_accept_to_insts(p, q, stack, c.pc, 0);
    crate::vm::spec::lemma_accept_to_norec(p, stack, c.pc);
    crate::vm::spec::lemma_accept_to_norec(q, stack, c.pc);
    assert(crate::vm::spec::accept_end(p, v, c, stack) == crate::vm::spec::accept_end(q, v, c, stack));
    let t = crate::vm::spec::top_mark(stack, true);
    crate::vm::spec::lemma_top_mark(stack, true);
    lemma_cv_okl_looks(p);
    if 0 <= t < stack.len() {
        lemma_okc_looks(p, snap(stack[t]).pc);
    }
    assert(crate::vm::spec::accept_step(p, v, c, stack) == crate::vm::spec::accept_step(q, v, c, stack));
    if crate::vm::spec::accept_end(q, v, c, stack) is None {
        super::btutf_ctx::lemma_ca_accept(q, v, c, stack);
        let i = crate::vm::spec::accept_to(q, stack, c.pc, 0);
        if 0 <= i && 0 <= t < stack.len() {
            lemma_back_prefix(p, v, stack, t);
        }
        match crate::vm::spec::accept_step(q, v, c, stack) {
            crate::vm::spec::GroupNext::Go(n, st) => {
                assert(st =~= stack.subrange(0, t));
                assert(n.pos == snap(stack[t]).pos);
                assert(places_ge(p, n, st, v.floor));
                lemma_run_view_cv(p, v, n, st, f);
            },
            crate::vm::spec::GroupNext::Back(st) => lemma_back_view_cv(p, v, st, f),
            crate::vm::spec::GroupNext::Stuck => {},
        }
    }
}

/// [`lemma_run_view_cv`] for backtracking.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_back_view_cv(p: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, fuel: nat)
    requires
        cv_okv(p) || super::btutf_scsb::nsl_okb(p, v, stack) || super::btutf_scsc::scs_okb(p, v, stack),
        0 <= v.floor,
        cv_okv(p) ==> forall|i: int|
            0 <= i < stack.len() ==> snap(#[trigger] stack[i]).pos >= v.floor && (stack[i] matches ChoiceC::Rep(x, aux) ==> (
            greedy_at(p, x.pc) ==> aux >= v.floor)),
        cv_okv(p) || super::btutf_scsb::nsl_okb(p, v, stack) ==> frames_ok(nonutf(p), v.s, stack),
        cv_okv(p) ==> crate::vm::spec_napl::no_closed(stack),
        reads_back(nonutf(p), v, stack, fuel),
        cv_okv(p) ==> super::btutf_vlb::ctx_vb(nonutf(p), stack),
    ensures
        vm_back_cv(nonutf(p), v, stack, fuel) == vm_back_cv(p, v, stack, fuel),
    decreases fuel, 1nat,
{
    // BT-scs-u parts b and c: `btutf_scsb::lemma_back_view_cvn`'s or
    // `btutf_scsc::lemma_back_view_cvs`'s, as at [`lemma_run_view_cv`].
    if !cv_okv(p) {
        if super::btutf_scsb::nsl_okb(p, v, stack) {
            super::btutf_scsb::lemma_back_view_cvn(p, v, stack, fuel);
        } else {
            super::btutf_scsc::lemma_back_view_cvs(p, v, stack, fuel);
        }
        return;
    }
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(reads_back, 1);
    lemma_okv(p);
    lemma_okw_groups(p);
    let q = nonutf(p);
    if stack.len() == 0 {
        return;
    }
    if stack.last() is Verb && fuel > 0 {
        lemma_verb_back_cv(p, v, stack, fuel);
        return;
    }
    let rest = stack.drop_last();
    // BT-verbs-u S2a: the contexts below the top (`btutf_ctx`, asked of a
    // program with no variable-length lookbehind, `btutf_vlb::ctx_vb`).
    super::btutf_vlb::lemma_cv_pop(q, stack);
    crate::vm::spec_napl::lemma_no_closed(stack);
    assert(crate::vm::spec_napl::no_closed(rest));
    assert forall|i: int| 0 <= i < rest.len() implies frame_ok(q, v.s, #[trigger] rest[i]) by {
        assert(rest[i] == stack[i]);
    }
    assert(forall|i: int| 0 <= i < rest.len() ==> #[trigger] rest[i] == stack[i]);
    let top = stack.last();
    assert(frame_ok(q, v.s, stack[stack.len() - 1]));
    assert(snap(top).pos >= v.floor);
    match top {
        ChoiceC::At(x) => lemma_run_view_cv(p, v, x, rest, fuel),
        ChoiceC::Rep(x, aux) => if fuel > 0 {
            assert(q.insts == p.insts);
            super::btutf_vlb::lemma_retry_x_same(p, x);
            if crate::vm::spec_vlb::retry_x(q, x) {
                // A variable-length lookbehind's retry (BT-vlb-u):
                // `btutf_vlb::lemma_retry_view_cv`'s.
                super::btutf_vlb::lemma_retry_view_cv(p, v, stack, fuel);
            } else if crate::vm::nlrep::nlw_rep(q, x.pc) {
                // BT-R-rep-utf: as at its start.
                crate::vm::nlrep::lemma_nlw_rep_mode(q, p, v.s, x.pc, x.pos, aux, 0, 0, RepeatMode::Greedy);
                assert(greedy_at(q, x.pc) == greedy_at(p, x.pc));
                super::btnlu2::lemma_nlw_rep_back_ge(q, v.s, x.pc, x.pos, aux, v.floor);
                let r = crate::vm::nlrep::nrep_back(q, v.s, x.pc, x.pos, aux);
                assert(rep_ge(p, r, v.floor));
                lemma_rep_view_cv(p, v, x, r, rest, (fuel - 1) as nat);
            } else if crate::vm::xrep::xg_rep(q, x.pc) {
                // BT-X-rep-utf: a `\X` repeat's give-back or next cluster
                // over units below 0x80 steps in UTF mode as outside it.
                lemma_reads_xback(q, v, stack, fuel, x, aux);
                crate::vm::xrep::lemma_xg_rep_not_local(q, x.pc);
                super::btxgrep::lemma_xrep_back_mode(p, v.s, v.floor, x.pc, x.pos, aux);
                if let Inst::RepeatOne { min, max, mode } = q.insts@[x.pc] {
                    super::btxgrep::lemma_xrep_ge(p, v.s, v.floor, x.pc, x.pos, aux, min, max, mode, v.floor);
                    crate::vm::spec_xrep_cs::lemma_xrep_at(q, v.s, v.floor, x.pc, x.pos, aux, min, max, mode);
                }
                let r = crate::vm::xrep::xrep_back(q, v.s, v.floor, x.pc, x.pos, aux);
                assert(rep_ge(p, r, v.floor));
                lemma_rep_view_cv(p, v, x, r, rest, (fuel - 1) as nat);
            } else {
                lemma_step_rep_back(p, v.s, v.floor, x.pc, x.pos, aux);
                lemma_rep_back_ge(p, v.s, x.pc, x.pos, aux, v.floor);
                crate::vm::spec::lemma_rep_at(q, v.s, x.pc, x.pos, aux, 0, 0, RepeatMode::Greedy);
                lemma_rep_view_cv(p, v, x, rep_back(q, v.s, x.pc, x.pos, aux), rest, (fuel - 1) as nat);
            }
        },
        // `reads_back` holds of no verb's choice point, nor of a mark but a
        // lookaround group's (BT-look-cond-u S1) or an atomic group's
        // (BT-atomic-u), which both step alike ([`lemma_mark_cv`]): a
        // negative lookaround's body failed, so both go on past it; any
        // other's is popped.
        ChoiceC::Mark(x, k) => {
            assert(q.insts == p.insts);
            assert(stack =~= rest.push(top));
            lemma_mark_cv(p, v, rest, x, k, fuel);
            if mark_neg(q, x, k) {
                let n = moved(x, q.insts@[x.pc]->end as int + 1, x.pos);
                assert(reads_ascii(q, v, n, rest, fuel));
                assert(places_ge(p, n, rest, v.floor));
                if crate::vm::spec_vlb::look_v_at(q, x.pc) {
                    // A negative variable-length lookbehind's (BT-vlb-u),
                    // in a program the contexts are not asked of.
                    assert(!crate::vm::spec_vlb::no_vlb(q));
                } else if look_g_at(q, x.pc) {
                    super::btutf_vlb::lemma_cv_look_past(q, rest, x.pc);
                } else {
                    // A negative assertion condition's (BT-look-cond-u S2a).
                    super::btutf_vlb::lemma_cv_cond_past(q, rest, x.pc, true);
                }
                lemma_run_view_cv(p, v, n, rest, fuel);
            } else if crate::vm::spec::mark_cond(q, x, k) {
                // A positive assertion condition's failed body
                // (BT-look-cond-u S2a): on to its "no" branch in both.
                let n = moved(x, crate::vm::spec::cond_target(q, x.pc, false), x.pos);
                assert(reads_ascii(q, v, n, rest, fuel));
                assert(places_ge(p, n, rest, v.floor));
                super::btutf_vlb::lemma_cv_cond_past(q, rest, x.pc, false);
                lemma_run_view_cv(p, v, n, rest, fuel);
            } else if fuel > 0 {
                assert(reads_back(q, v, rest, (fuel - 1) as nat));
                assert(frames_ok(q, v.s, rest));
                lemma_back_view_cv(p, v, rest, (fuel - 1) as nat);
            }
        },
        // A recursion's mark (BT-u-rec): both drop it, as `vm_back_cv`
        // steps; the reads are those below it.
        ChoiceC::Rec(y) => if fuel > 0 {
            assert(stack =~= rest.push(ChoiceC::Rec(y)));
            super::btutf_rec::lemma_reads_rec_back(q, v, rest, y, fuel);
            lemma_back_view_cv(p, v, rest, (fuel - 1) as nat);
        },
        // A verb's choice point with fuel left is [`lemma_verb_back_cv`]'s.
        ChoiceC::Verb(_) => {},
    }
}

/// [`lemma_back_view_cv`]'s step onto a mark (BT-atomic-u-cv,
/// BT-look-cond-u S1, S2a): the read set holds of an atomic group's mark,
/// a lookaround group's and an assertion condition's (`look_gc_at`, the
/// same in either mode, [`lemma_okc_looks`]). Neither program reads one
/// as a restore marker; a negative lookaround's or condition's
/// (`spec::mark_neg`, which reads the instructions only) sends both past
/// its `LookEnd` at its place, as its body failed, a positive condition's
/// (`spec::mark_cond`, the same in both) sends both to its "no" branch,
/// and both pop any other. A variable-length lookbehind's mark (BT-vlb-u,
/// `spec_vlb::look_v_at`) steps as a group's.
#[verifier::spinoff_prover]
proof fn lemma_mark_cv(p: Program<u8>, v: AttemptView<u8>, rest: Seq<ChoiceC>, x: Config, k: crate::vm::spec::MarkKind, fuel: nat)
    requires
        cv_okv(p),
        reads_back(nonutf(p), v, rest.push(ChoiceC::Mark(x, k)), fuel),
    ensures
        k is Atomic || k is Look && (crate::vm::spec::look_gc_at(nonutf(p), x.pc) || crate::vm::spec_vlb::look_v_at(
            nonutf(p),
            x.pc,
        )),
        mark_neg(nonutf(p), x, k) == mark_neg(p, x, k),
        crate::vm::spec::mark_cond(nonutf(p), x, k) == crate::vm::spec::mark_cond(p, x, k),
        mark_neg(nonutf(p), x, k) ==> (crate::vm::spec::look_gc_at(nonutf(p), x.pc) || crate::vm::spec_vlb::look_v_at(
            nonutf(p),
            x.pc,
        )) && vm_back_cv(
            nonutf(p),
            v,
            rest.push(ChoiceC::Mark(x, k)),
            fuel,
        ) == vm_run_cv(nonutf(p), v, moved(x, p.insts@[x.pc]->end as int + 1, x.pos), rest, fuel) && vm_back_cv(
            p,
            v,
            rest.push(ChoiceC::Mark(x, k)),
            fuel,
        ) == vm_run_cv(p, v, moved(x, p.insts@[x.pc]->end as int + 1, x.pos), rest, fuel),
        !mark_neg(nonutf(p), x, k) && crate::vm::spec::mark_cond(nonutf(p), x, k) ==> vm_back_cv(
            nonutf(p),
            v,
            rest.push(ChoiceC::Mark(x, k)),
            fuel,
        ) == vm_run_cv(nonutf(p), v, moved(x, crate::vm::spec::cond_target(nonutf(p), x.pc, false), x.pos), rest, fuel)
            && vm_back_cv(p, v, rest.push(ChoiceC::Mark(x, k)), fuel) == vm_run_cv(
            p,
            v,
            moved(x, crate::vm::spec::cond_target(nonutf(p), x.pc, false), x.pos),
            rest,
            fuel,
        ),
        !mark_neg(nonutf(p), x, k) && !crate::vm::spec::mark_cond(nonutf(p), x, k) && fuel == 0 ==> vm_back_cv(
            nonutf(p),
            v,
            rest.push(ChoiceC::Mark(x, k)),
            fuel,
        ) is None && vm_back_cv(p, v, rest.push(ChoiceC::Mark(x, k)), fuel) is None,
        !mark_neg(nonutf(p), x, k) && !crate::vm::spec::mark_cond(nonutf(p), x, k) && fuel > 0 ==> vm_back_cv(
            nonutf(p),
            v,
            rest.push(ChoiceC::Mark(x, k)),
            fuel,
        ) == vm_back_cv(nonutf(p), v, rest, (fuel - 1) as nat) && vm_back_cv(p, v, rest.push(ChoiceC::Mark(x, k)), fuel)
            == vm_back_cv(p, v, rest, (fuel - 1) as nat),
{
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(reads_back, 1);
    let q = nonutf(p);
    let top = ChoiceC::Mark(x, k);
    let st = rest.push(top);
    assert(st.last() == top);
    assert(st.drop_last() =~= rest);
    assert(q.insts == p.insts);
    lemma_okv(p);
    // BT-scs-u: no scan_substring's or non-atomic lookaround's mark, nor
    // a marker.
    lemma_okw_groups(p);
    super::btutf_scs::lemma_no_mark_ok(q, x, k);
    lemma_okc_looks(p, x.pc);
    assert(crate::vm::spec::cond_target(q, x.pc, false) == crate::vm::spec::cond_target(p, x.pc, false));
    assert(crate::vm::spec::mark_cond(q, x, k) == crate::vm::spec::mark_cond(p, x, k));
    assert(!crate::vm::spec_scs::is_restore(top));
    crate::vm::spec_scs::lemma_back_view(v, top);
}

/// [`lemma_back_view_cv`] at a verb's choice point (BT-verbs-u, S2a):
/// both programs step alike, as `vm_back_cv` does. A `(*THEN)`
/// alternative's marker is passed over; a cutting verb has the same
/// boundary in either mode ([`lemma_vb_insts`]), so with none both end the
/// attempt with its outcome, and with one both go on below it, over a
/// prefix that keeps the floor, the frames and the contexts.
#[verifier::spinoff_prover]
proof fn lemma_verb_back_cv(p: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, fuel: nat)
    requires
        cv_okv(p),
        0 <= v.floor,
        forall|i: int|
            0 <= i < stack.len() ==> snap(#[trigger] stack[i]).pos >= v.floor && (stack[i] matches ChoiceC::Rep(x, aux) ==> (
            greedy_at(p, x.pc) ==> aux >= v.floor)),
        frames_ok(nonutf(p), v.s, stack),
        crate::vm::spec_napl::no_closed(stack),
        reads_back(nonutf(p), v, stack, fuel),
        super::btutf_vlb::ctx_vb(nonutf(p), stack),
        stack.len() > 0,
        stack.last() is Verb,
        fuel > 0,
    ensures
        vm_back_cv(nonutf(p), v, stack, fuel) == vm_back_cv(p, v, stack, fuel),
    decreases fuel, 0nat,
{
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(reads_back, 1);
    let q = nonutf(p);
    let f = (fuel - 1) as nat;
    let rest = stack.drop_last();
    let x = stack.last()->Verb_0;
    assert(q.insts == p.insts);
    assert(crate::vm::spec::verb_kind(q, x.pc) == crate::vm::spec::verb_kind(p, x.pc));
    if let Some(k) = crate::vm::spec::verb_kind(p, x.pc) {
        // A program with a verb has no variable-length lookbehind
        // (BT-vlb-u): the contexts are asked of it, and it is one of
        // `cv_okl`.
        lemma_okv(p);
        super::btutf_vlb::lemma_verb_no_vlb(p, x.pc);
        assert(ctx_back(q, stack));
        let n = if k is Branch || k is GroupEnd {
            stack.len() - 1
        } else {
            lemma_cv_okl_looks(p);
            lemma_vb_insts(p, q, rest, k is Then, x.pc, 0);
            crate::vm::spec::lemma_verb_boundary(q, rest, k is Then, x.pc, 0);
            // The read set's guard on the cut (S2b for `(*THEN)`,
            // BT-look-cond-u S3 for every cutting verb), from the
            // contexts (`btutf_ctx::lemma_ca_cut`).
            assert(stack =~= rest.push(ChoiceC::Verb(x)));
            assert(crate::vm::spec::no_recurse(q)) by {
                assert(p.insts@[x.pc] is Verb);
                assert(verbs_ua(p));
                lemma_verbs_ua_insts(p, q);
            }
            lemma_ca_cut(q, rest, x);
            crate::vm::spec::verb_boundary(q, rest, k is Then, x.pc, 0) + 1
        };
        if n > 0 {
            // Below the marker, or below the boundary (the stack cut to
            // `b + 1` entries).
            let sub = stack.subrange(0, n);
            if k is Branch || k is GroupEnd {
                assert(sub =~= rest);
                // The non-UTF program's step past the marker, stated:
                // since VS-vlb-u (#2001) the unfolding no longer finds it.
                assert(vm_back_cv(q, v, stack, fuel) == vm_back_cv(q, v, rest, f));
            }
            lemma_back_prefix(p, v, stack, n);
            lemma_cb_prefix(q, stack, n);
            lemma_back_view_cv(p, v, sub, f);
        }
    }
}

/// What [`lemma_back_view_cv`] asks of its stack holds of a prefix (and
/// what `btutf_rec::lemma_back_view_cvr` asks, BT-verbs-ur).
pub(crate) proof fn lemma_back_prefix(p: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, n: int)
    requires
        forall|i: int|
            0 <= i < stack.len() ==> snap(#[trigger] stack[i]).pos >= v.floor && (stack[i] matches ChoiceC::Rep(x, aux) ==> (
            greedy_at(p, x.pc) ==> aux >= v.floor)),
        frames_ok(nonutf(p), v.s, stack),
        crate::vm::spec_napl::no_closed(stack),
        0 <= n <= stack.len(),
    ensures
        ({
            let sub = stack.subrange(0, n);
            &&& forall|i: int|
                0 <= i < sub.len() ==> snap(#[trigger] sub[i]).pos >= v.floor && (sub[i] matches ChoiceC::Rep(x, aux) ==> (
                greedy_at(p, x.pc) ==> aux >= v.floor))
            &&& frames_ok(nonutf(p), v.s, sub)
            &&& crate::vm::spec_napl::no_closed(sub)
        }),
{
    let sub = stack.subrange(0, n);
    assert(forall|i: int| 0 <= i < sub.len() ==> #[trigger] sub[i] == stack[i]);
    crate::vm::spec_napl::lemma_no_closed(stack);
}

/// `spec::verb_boundary` of programs with the same instructions and the
/// same assertion conditions (whose test, `spec::look_c_at`, reads the
/// mode; BT-look-cond-u S2a) is the same: it reads the instructions only.
pub(crate) proof fn lemma_vb_insts<U>(p: Program<U>, q: Program<U>, stack: Seq<ChoiceC>, then: bool, pc: int, ends: nat)
    requires
        p.insts == q.insts,
        forall|k: int| #[trigger] crate::vm::spec::look_c_at(p, k) == crate::vm::spec::look_c_at(q, k),
    ensures
        crate::vm::spec::verb_boundary(p, stack, then, pc, ends) == crate::vm::spec::verb_boundary(q, stack, then, pc, ends),
    decreases stack.len(), 1nat,
{
    if stack.len() > 0 {
        let d = stack.drop_last();
        lemma_vb_insts(p, q, d, then, pc, ends);
        lemma_vb_insts(p, q, d, then, pc, ends + 1);
        if ends > 0 {
            lemma_vb_insts(p, q, d, then, pc, (ends - 1) as nat);
        }
        lemma_vb_insts_in(p, q, d, then, pc, ends, 1);
        if let ChoiceC::Mark(y, _) = stack.last() {
            assert(crate::vm::spec::look_c_at(p, y.pc) == crate::vm::spec::look_c_at(q, y.pc));
        }
    }
}

/// [`lemma_vb_insts`] for `spec::verb_boundary_in`.
pub(crate) proof fn lemma_vb_insts_in<U>(
    p: Program<U>,
    q: Program<U>,
    stack: Seq<ChoiceC>,
    then: bool,
    pc: int,
    ends: nat,
    rets: nat,
)
    requires
        p.insts == q.insts,
        forall|k: int| #[trigger] crate::vm::spec::look_c_at(p, k) == crate::vm::spec::look_c_at(q, k),
    ensures
        crate::vm::spec::verb_boundary_in(p, stack, then, pc, ends, rets) == crate::vm::spec::verb_boundary_in(
            q,
            stack,
            then,
            pc,
            ends,
            rets,
        ),
    decreases stack.len(), 0nat,
{
    if stack.len() > 0 {
        let d = stack.drop_last();
        lemma_vb_insts_in(p, q, d, then, pc, ends, rets);
        lemma_vb_insts_in(p, q, d, then, pc, ends + 1, rets);
        lemma_vb_insts_in(p, q, d, then, pc, ends, rets + 1);
        if ends > 0 {
            lemma_vb_insts_in(p, q, d, then, pc, (ends - 1) as nat, rets);
        }
        if rets > 1 {
            lemma_vb_insts_in(p, q, d, then, pc, ends, (rets - 1) as nat);
        }
        lemma_vb_insts(p, q, d, then, pc, ends);
    }
}

/// [`lemma_run_view_cv`] after a repeat answered `r`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rep_view_cv(p: Program<u8>, v: AttemptView<u8>, c: Config, r: RepNext, stack: Seq<ChoiceC>, fuel: nat)
    requires
        cv_okv(p) || super::btutf_scsb::nsl_ok(p, v, c, stack) || super::btutf_scsc::scs_ok(p, v, c, stack),
        0 <= v.floor,
        cv_okv(p) ==> places_ge(p, c, stack, v.floor),
        rep_ge(p, r, v.floor),
        cv_okv(p) || super::btutf_scsb::nsl_ok(p, v, c, stack) ==> frames_ok(nonutf(p), v.s, stack),
        rep_frame_ok(nonutf(p), v.s, r),
        cv_okv(p) ==> crate::vm::spec_napl::no_closed(stack),
        reads_rep(nonutf(p), v, c, r, stack, fuel),
        cv_okv(p) ==> super::btutf_vlb::ctx_v(nonutf(p), c.pc, stack),
        cv_okv(p) ==> super::btutf_vlb::ctx_vb(nonutf(p), stack),
        crate::vm::spec::rep_at(nonutf(p), r, c.pc),
    ensures
        vm_rep_cv(nonutf(p), v, c, r, stack, fuel) == vm_rep_cv(p, v, c, r, stack, fuel),
    decreases fuel, 2nat,
{
    // BT-scs-u parts b and c: `btutf_scsb::lemma_rep_view_cvn`'s or
    // `btutf_scsc::lemma_rep_view_cvs`'s, as at [`lemma_run_view_cv`].
    if !cv_okv(p) {
        if super::btutf_scsb::nsl_ok(p, v, c, stack) {
            super::btutf_scsb::lemma_rep_view_cvn(p, v, c, r, stack, fuel);
        } else {
            super::btutf_scsc::lemma_rep_view_cvs(p, v, c, r, stack, fuel);
        }
        return;
    }
    reveal_with_fuel(vm_rep_cv, 1);
    reveal_with_fuel(reads_rep, 1);
    let q = nonutf(p);
    match r {
        RepNext::Go(e, ch) => {
            super::btutf_vlb::lemma_cv_rep(q, stack, c, r);
            let n = moved(c, c.pc + 2, e);
            if let Some(x) = ch {
                lemma_frames_push(q, v.s, stack, lift(x, c));
                lemma_ge_push(p, c, stack, lift(x, c), n, v.floor);
                crate::vm::spec_napl::lemma_no_closed(stack);
                assert(!crate::vm::spec_napl::is_closed(lift(x, c)));
                assert(crate::vm::spec_napl::no_closed(stack.push(lift(x, c))));
            }
            lemma_run_view_cv(p, v, n, push_lift(stack, ch, c), fuel);
        },
        RepNext::Fail => lemma_back_view_cv(p, v, stack, fuel),
        RepNext::Stuck => {},
    }
}

/// A place, a repeat's choice point, an atomic group's mark
/// (BT-atomic-u-cv) or a lookaround group's, at its `LookStart`
/// (BT-look-cond-u S1): what a run of a program of [`cv_okl`] pushes.
pub(crate) open spec fn at_rep_ch(ch: ChoiceC) -> bool {
    ch is At || ch is Rep || (ch matches ChoiceC::Mark(x, k) && (k is Atomic || 0 <= x.pc))
}

/// A group's step of a program of [`cv_okl`] keeps [`at_rep_stack`]: it
/// pushes its mark at its own instruction, or cuts the stack, or keeps it
/// (`spec_lbu::lemma_behind_u_places`, a UTF lookbehind's walk back).
proof fn lemma_grp_rep_stack(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>)
    requires
        at_rep_stack(stack),
        0 <= c.pc < p.insts@.len(),
    ensures
        crate::vm::spec::group_step(p, v, c, stack) matches crate::vm::spec::GroupNext::Go(_, st) ==> at_rep_stack(st),
        crate::vm::spec::group_step(p, v, c, stack) matches crate::vm::spec::GroupNext::Back(st) ==> at_rep_stack(st),
{
    match p.insts@[c.pc] {
        Inst::LookStart { look, end, .. } => {
            if let LookKind::Behind { max, .. } = look.kind {
                crate::vm::spec_lbu::lemma_behind_u_places(p, v, c, stack, max, look.negated, end as int);
            }
            lemma_at_rep_push(stack, ChoiceC::Mark(c, crate::vm::spec::MarkKind::Look), 0);
        },
        Inst::AtomicStart => lemma_at_rep_push(stack, ChoiceC::Mark(c, crate::vm::spec::MarkKind::Atomic), 0),
        Inst::AtomicEnd => {
            crate::vm::spec::lemma_top_mark(stack, false);
            let i = crate::vm::spec::top_mark(stack, false);
            if 0 <= i {
                lemma_at_rep_push(stack, ChoiceC::Mark(c, crate::vm::spec::MarkKind::Atomic), i);
            }
        },
        Inst::LookEnd => {
            crate::vm::spec::lemma_top_mark(stack, true);
            let i = crate::vm::spec::top_mark(stack, true);
            if 0 <= i < stack.len() {
                lemma_at_rep_push(stack, ChoiceC::Mark(c, crate::vm::spec::MarkKind::Atomic), i);
            }
        },
        _ => {},
    }
}

/// An assertion condition's step keeps [`at_rep_stack`] (BT-look-cond-u
/// S2a): it pushes its mark at its own instruction, or cuts the stack, or
/// keeps it.
proof fn lemma_cond_rep_stack(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>)
    requires
        at_rep_stack(stack),
        0 <= c.pc < p.insts@.len(),
    ensures
        crate::vm::spec::cond_step(p, v, c, stack) matches crate::vm::spec::GroupNext::Go(_, st) ==> at_rep_stack(st),
{
    let ch = ChoiceC::Mark(c, crate::vm::spec::MarkKind::Look);
    crate::vm::spec::lemma_top_mark(stack, true);
    let i = crate::vm::spec::top_mark(stack, true);
    if 0 <= i <= stack.len() {
        lemma_at_rep_push(stack, ch, i);
    } else {
        lemma_at_rep_push(stack, ch, 0);
    }
}

/// Every choice point of `stack` is [`at_rep_ch`]: what a run of a
/// program of [`cv_okl`] pushes.
pub(crate) open spec fn at_rep_stack(stack: Seq<ChoiceC>) -> bool {
    forall|i: int| 0 <= i < stack.len() ==> at_rep_ch(#[trigger] stack[i])
}

/// [`at_rep_stack`] of a stack with an [`at_rep_ch`] choice point pushed,
/// and of a prefix.
proof fn lemma_at_rep_push(stack: Seq<ChoiceC>, ch: ChoiceC, j: int)
    requires
        at_rep_stack(stack),
    ensures
        at_rep_ch(ch) ==> at_rep_stack(stack.push(ch)),
        0 <= j <= stack.len() ==> at_rep_stack(stack.subrange(0, j)),
        stack.len() > 0 ==> at_rep_stack(stack.drop_last()),
{
    let st = stack.push(ch);
    if at_rep_ch(ch) {
        assert forall|i: int| 0 <= i < st.len() implies at_rep_ch(#[trigger] st[i]) by {
            if i < stack.len() {
                assert(st[i] == stack[i]);
            }
        }
    }
    if 0 <= j <= stack.len() {
        let s2 = stack.subrange(0, j);
        assert forall|i: int| 0 <= i < s2.len() implies at_rep_ch(#[trigger] s2[i]) by {
            assert(s2[i] == stack[i]);
        }
    }
    if stack.len() > 0 {
        let s3 = stack.drop_last();
        assert forall|i: int| 0 <= i < s3.len() implies at_rep_ch(#[trigger] s3[i]) by {
            assert(s3[i] == stack[i]);
        }
    }
}

/// An [`at_rep_stack`] has no closed marker (`spec_napl::no_closed`).
proof fn lemma_at_rep_closed(stack: Seq<ChoiceC>)
    requires
        at_rep_stack(stack),
    ensures
        crate::vm::spec_napl::no_closed(stack),
{
    assert forall|i: int| 0 <= i < stack.len() implies !#[trigger] crate::vm::spec_napl::is_closed(stack[i]) by {
        assert(at_rep_ch(stack[i]));
    }
}

/// A run with verbs of a program of [`cv_okl`] (BT-u-cv), from a stack of
/// places and repeats' choice points, ends with a match or no match,
/// never a verb's outcome: it pushes no verb's choice point.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_cv_ends(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        cv_okl(p),
        crate::vm::spec::no_verb(p),
        at_rep_stack(stack),
    ensures
        vm_run_cv(p, v, c, stack, fuel) matches Some(e) ==> e is Match || e is NoMatch,
    decreases fuel, 0nat,
{
    reveal_with_fuel(vm_run_cv, 1);
    if fuel == 0 || !(0 <= c.pc < p.insts@.len()) {
        return;
    }
    let f = (fuel - 1) as nat;
    let inst = p.insts@[c.pc];
    let pos = c.pos;
    // BT-verbs-u: a `Verb` of `cv_okl` is a verb `spec::verb_kind` names,
    // none here, or an unnamed `(*ACCEPT)` (BT-accept-u S1).
    if inst is Verb {
        assert(verbs_ua(p));
        assert(crate::vm::spec::verb_kind(p, c.pc) is None);
        assert(crate::vm::spec::accept_at(p, c.pc));
        lemma_cv_accept_ends(p, v, c, stack, f);
        return;
    }
    assert(!(inst is Verb) && !recurse_inst(inst) && !(inst is AnyNewline));
    lemma_okc_groups(p);
    lemma_at_rep_closed(stack);
    lemma_cv_stuck(p, v, c, stack);
    crate::vm::spec::lemma_look_g_not_c(p, c.pc);
    assert(crate::vm::spec::verb_kind(p, c.pc) is None);
    assert(!crate::vm::spec::accept_at(p, c.pc));
    match inst {
        Inst::Jump(t) => lemma_cv_ends(p, v, moved(c, t as int, pos), stack, f),
        // A callout point (BT-callout-u): on to the next instruction.
        Inst::Callout(_) => lemma_cv_ends(p, v, moved(c, c.pc + 1, pos), stack, f),
        Inst::Split { first, second } => {
            let st = stack.push(ChoiceC::At(moved(c, second as int, pos)));
            lemma_at_rep_push(stack, ChoiceC::At(moved(c, second as int, pos)), 0);
            lemma_cv_ends(p, v, moved(c, first as int, pos), st, f);
        },
        Inst::Fail => lemma_cv_back_ends(p, v, stack, f),
        Inst::Match => lemma_cv_back_ends(p, v, stack, f),
        Inst::Assert(_) | Inst::WordBoundary { .. } | Inst::UcpWordBoundary { .. } => {
            lemma_cv_ends(p, v, moved(c, c.pc + 1, pos), stack, f);
            lemma_cv_back_ends(p, v, stack, f);
        },
        Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefWide { .. } => {
            if let Some(Some(e)) = ref_next_c(p, v, c, inst) {
                lemma_cv_ends(p, v, moved(c, c.pc + 1, e), stack, f);
            }
            lemma_cv_back_ends(p, v, stack, f);
        },
        Inst::Cond { .. } => {
            if let Some(t) = cond_next_c(p, c, inst) {
                lemma_cv_ends(p, v, moved(c, t, pos), stack, f);
            }
        },
        Inst::Repeat { .. } | Inst::NullCheck { .. } => {
            if let Some((t, x)) = count_next_c(c, inst) {
                let st = count_stack(stack, x);
                if let Some(y) = x {
                    lemma_at_rep_push(stack, ChoiceC::At(y), 0);
                }
                lemma_cv_ends(p, v, moved(c, t, pos), st, f);
            }
        },
        Inst::RepeatOne { min, max, mode } => {
            // BT-R-rep-utf: a repeat of the view's `NlWide` too; and
            // BT-X-rep-utf: a `\X` repeat.
            if crate::vm::xrep::xg_rep(p, c.pc) {
                lemma_cv_rep_ends(p, v, c, crate::vm::xrep::xrep_start(p, v.s, v.floor, c.pc, pos, min, max, mode), stack, f);
            } else {
                lemma_cv_rep_ends(p, v, c, crate::vm::nlrep::nrep_start(p, v.s, c.pc, pos, min, max, mode), stack, f);
            }
        },
        Inst::LiteralAlt { first, count } => {
            if let Some(e) = crate::vm::spec_lalt::lalt_spec(p.literals@, v.s, pos, first, count) {
                lemma_cv_ends(p, v, moved(c, c.pc + 1, e), stack, f);
            }
            lemma_cv_back_ends(p, v, stack, f);
        },
        // VS-wany.
        Inst::AnyWide { nl } => {
            if let Some(e) = crate::vm::spec::wany_spec(p, v.s, pos, nl) {
                lemma_cv_ends(p, v, moved(c, c.pc + 1, e), stack, f);
            }
            lemma_cv_back_ends(p, v, stack, f);
        },
        // VS-nlw.
        Inst::NlWide => {
            if let Some(e) = crate::vm::spec::nlw_next(p, v, pos) {
                lemma_cv_ends(p, v, moved(c, c.pc + 1, e), stack, f);
            }
            lemma_cv_back_ends(p, v, stack, f);
        },
        // BT-X: a lone `\X`.
        Inst::ExtGrapheme => {
            if let Some(e) = crate::vm::spec::xg_next(p, v, pos) {
                lemma_cv_ends(p, v, moved(c, c.pc + 1, e), stack, f);
            }
            lemma_cv_back_ends(p, v, stack, f);
        },
        // BT-sr-u: a script run's check.
        Inst::ScriptRun { reg } => {
            if fuel >= crate::vm::spec::sr_cost(c, reg) {
                let g = (fuel - crate::vm::spec::sr_cost(c, reg)) as nat;
                if let Some(ok) = crate::vm::spec::sr_next(p, v, c, reg) {
                    if ok {
                        lemma_cv_ends(p, v, moved(c, c.pc + 1, pos), stack, g);
                    } else {
                        lemma_cv_back_ends(p, v, stack, g);
                    }
                }
            }
        },
        _ => {
            if local_item(inst) {
                if let Some(e) = local_item_spec(p, v.s, pos, inst) {
                    lemma_cv_ends(p, v, moved(c, c.pc + 1, e), stack, f);
                }
                lemma_cv_back_ends(p, v, stack, f);
            } else if state_inst(inst) {
                if let Some(n) = state_step(inst, c) {
                    lemma_cv_ends(p, v, n, stack, f);
                }
            } else if look1_at(p, c.pc) {
                lemma_cv_ends(p, v, moved(c, c.pc + 3, pos), stack, f);
                lemma_cv_back_ends(p, v, stack, f);
            } else {
                // A group's start pushes its mark, its end cuts the stack
                // (BT-atomic-u-cv, BT-look-cond-u S1), and a lookaround's
                // may backtrack; where the step is `Stuck`, so is the rest
                // of the fall-through ([`lemma_cv_stuck`]).
                lemma_grp_rep_stack(p, v, c, stack);
                match crate::vm::spec::group_step(p, v, c, stack) {
                    crate::vm::spec::GroupNext::Go(n, st) => lemma_cv_ends(p, v, n, st, f),
                    crate::vm::spec::GroupNext::Back(st) => lemma_cv_back_ends(p, v, st, f),
                    // An assertion condition's step (BT-look-cond-u S2a)
                    // likewise pushes its mark or cuts the stack.
                    crate::vm::spec::GroupNext::Stuck => {
                        lemma_cond_rep_stack(p, v, c, stack);
                        if let crate::vm::spec::GroupNext::Go(n, st) = crate::vm::spec::cond_step(p, v, c, stack) {
                            lemma_cv_ends(p, v, n, st, f);
                        }
                    },
                }
            }
        },
    }
}

/// [`lemma_cv_ends`] at an unnamed `(*ACCEPT)` (BT-accept-u S1, #2092):
/// it ends the attempt with a match or no match (`spec::accept_end`), or
/// goes on or backtracks over the stack or a prefix of it, which pushes no
/// verb's choice point.
#[verifier::spinoff_prover]
proof fn lemma_cv_accept_ends(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, f: nat)
    requires
        cv_okl(p),
        crate::vm::spec::no_verb(p),
        at_rep_stack(stack),
        crate::vm::spec::accept_at(p, c.pc),
    ensures
        vm_run_cv(p, v, c, stack, f + 1) matches Some(e) ==> e is Match || e is NoMatch,
    decreases f, 3nat,
{
    reveal_with_fuel(vm_run_cv, 1);
    let inst = p.insts@[c.pc];
    assert(crate::vm::spec::verb_kind(p, c.pc) is None);
    assert(!local_item(inst) && !state_inst(inst) && !look1_at(p, c.pc));
    if crate::vm::spec::accept_end(p, v, c, stack) is None {
        lemma_cv_okl_norec(p);
        crate::vm::spec::lemma_accept_to_norec(p, stack, c.pc);
        crate::vm::spec::lemma_top_mark(stack, true);
        let t = crate::vm::spec::top_mark(stack, true);
        if 0 <= t <= stack.len() {
            lemma_at_rep_push(stack, ChoiceC::At(c), t);
        }
        match crate::vm::spec::accept_step(p, v, c, stack) {
            crate::vm::spec::GroupNext::Go(n, st) => lemma_cv_ends(p, v, n, st, f),
            crate::vm::spec::GroupNext::Back(st) => lemma_cv_back_ends(p, v, st, f),
            crate::vm::spec::GroupNext::Stuck => {},
        }
    }
}

/// [`lemma_cv_ends`] for backtracking.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_cv_back_ends(p: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, fuel: nat)
    requires
        cv_okl(p),
        crate::vm::spec::no_verb(p),
        at_rep_stack(stack),
    ensures
        vm_back_cv(p, v, stack, fuel) matches Some(e) ==> e is Match || e is NoMatch,
    decreases fuel, 1nat,
{
    reveal_with_fuel(vm_back_cv, 1);
    if stack.len() == 0 {
        return;
    }
    let rest = stack.drop_last();
    lemma_at_rep_push(stack, stack.last(), 0);
    assert(at_rep_ch(stack[stack.len() - 1]));
    match stack.last() {
        ChoiceC::At(x) => lemma_cv_ends(p, v, x, rest, fuel),
        ChoiceC::Rep(x, aux) => if fuel > 0 {
            if crate::vm::xrep::xg_rep(p, x.pc) {
                lemma_cv_rep_ends(p, v, x, crate::vm::xrep::xrep_back(p, v.s, v.floor, x.pc, x.pos, aux), rest, (fuel - 1) as nat);
            } else {
                lemma_cv_rep_ends(p, v, x, crate::vm::nlrep::nrep_back(p, v.s, x.pc, x.pos, aux), rest, (fuel - 1) as nat);
            }
        },
        // An atomic group's mark (BT-atomic-u-cv) or a lookaround group's
        // (BT-look-cond-u S1) or an assertion condition's (S2a): a
        // negative one's goes on past its end, a positive condition's to
        // its "no" branch, any other is popped.
        ChoiceC::Mark(x, k) => {
            if mark_neg(p, x, k) {
                lemma_cv_ends(p, v, moved(x, p.insts@[x.pc]->end as int + 1, x.pos), rest, fuel);
            } else if crate::vm::spec::mark_cond(p, x, k) {
                // A positive assertion condition's (BT-look-cond-u S2a): on
                // to its "no" branch.
                lemma_cv_ends(p, v, moved(x, crate::vm::spec::cond_target(p, x.pc, false), x.pos), rest, fuel);
            } else if fuel > 0 {
                lemma_cv_back_ends(p, crate::vm::spec_scs::back_view(v, stack.last()), rest, (fuel - 1) as nat);
            }
        },
        _ => {},
    }
}

/// [`lemma_cv_ends`] after a repeat answered `r`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_cv_rep_ends(p: Program<u8>, v: AttemptView<u8>, c: Config, r: RepNext, stack: Seq<ChoiceC>, fuel: nat)
    requires
        cv_okl(p),
        crate::vm::spec::no_verb(p),
        at_rep_stack(stack),
    ensures
        vm_rep_cv(p, v, c, r, stack, fuel) matches Some(e) ==> e is Match || e is NoMatch,
    decreases fuel, 2nat,
{
    reveal_with_fuel(vm_rep_cv, 1);
    match r {
        RepNext::Go(e, ch) => {
            let st = push_lift(stack, ch, c);
            if let Some(x) = ch {
                lemma_at_rep_push(stack, lift(x, c), 0);
            }
            lemma_cv_ends(p, v, moved(c, c.pc + 2, e), st, fuel);
        },
        RepNext::Fail => lemma_cv_back_ends(p, v, stack, fuel),
        RepNext::Stuck => {},
    }
}

} // verus!
