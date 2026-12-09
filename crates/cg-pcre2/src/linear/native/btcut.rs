//! The backtracking JIT on the lazy first fragment of a
//! `PCRE2_MATCH_INVALID_UTF` subject (#835, JIT1.md statement 16, the
//! cut).
//!
//! Under `PCRE2_MATCH_INVALID_UTF` the driver's lazy search runs its first
//! fragment before it knows where the fragment ends: over the whole
//! subject, validating what its attempts read and searching again on the
//! fragment (`driver::Ran::Again`) when the fragment's end turns out to lie
//! inside it (verus/theorems/LZ1.md). The fragment's answers are the VM's
//! over the view cut at the fragment's end `f` (`vm::spec::cut_view`: the
//! window `[0, f)`, with `NOTEOL` when `f` is before the true end).
//!
//! The native search runs over the whole subject. [`lemma_run_cut`] is
//! why its attempts are those of the cut view: a run of a program outside
//! UTF mode (the code's, `btsim::nonutf`) whose reads are below 0x80
//! (`btutf::reads_ascii`), from places at most `f`, is the same run over
//! the view cut at `f`, step for step, when the unit at `f` (if any) is at
//! or above 0x80, as the first unit of a malformed sequence always is.
//! Every move of the position reads the units it moves over below 0x80 (a
//! character item's unit, `\C`'s, a literal's that matched), so none
//! crosses `f`; and at a place at most `f` every step reads the same
//! units in both views but at `f` itself, where a read is at or above 0x80
//! in the whole view, so the run made none there. The anchors test the
//! true end, which the cut keeps, and a `$` the cut's `NOTEOL` refuses
//! holds nowhere at or before `f` in the whole view; multiline `^` without
//! `PCRE2_ALT_CIRCUMFLEX`, which holds nowhere at a window's end, reads the
//! unit at its place (`btutf::anchor_reads`). So [`lemma_run_cut`] gives
//! the cut view's run its reads too, and `btutf::lemma_run_view` carries
//! it to the UTF program.
//!
//! A backreference compares the subject with the group's text, which need
//! not have been read below 0x80 (a capture's start may come from a
//! register no position was saved in), so the code reads each unit of a
//! copy it takes below 0x80 too (the bail check of
//! `btsim::ref_loop_insns`): a copy cannot cross `f` either. A caseless
//! one in UTF mode (BT-ref-iU, `btsim::refi_bail_insns`, #1440) also
//! reads each pair it compares, and may read a subject unit at or above
//! 0x80 without bailing, against a group's ASCII unit outside `K`, `k`,
//! `S` and `s`: a mismatch, its last pair. Its copy is still below 0x80,
//! and at `f` such a mismatch ends the compare in the whole view as the
//! window's end does in the cut one ([`lemma_rd_cut`]).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btsim::{nl_unit, nonutf, reads_nl};
#[cfg(verus_keep_ghost)]
use super::btutf::lemma_reads_cnt;
#[cfg(verus_keep_ghost)]
use super::btutf::reads_grp;
#[cfg(verus_keep_ghost)]
use super::btutf::{
    anchor_reads, ascii_at, ascii_span, back_reads, greedy_at, item_reads, lemma_item_within,
    lemma_reads_back, lemma_reads_ctl, lemma_reads_item, lemma_reads_look, lemma_reads_look1,
    lemma_reads_prefix, lemma_reads_ref, lemma_reads_rep, lemma_reads_rep_c, lemma_reads_state,
    lemma_take_le, look_body_reads, look_reads, places_le, reads_ascii, reads_back, reads_rep,
    rep_le, rep_reads, run_reads, wb_reads,
};
#[cfg(verus_keep_ghost)]
use crate::tables::Tables;
#[cfg(verus_keep_ghost)]
use crate::vm::prog::{Anchor, Inst, LookKind, Newline, Program, RepeatMode};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    AttemptView, Choice, ChoiceC, Config, RepNext, anchor_spec, any_unit_spec,
    boundary_char_before_spec, boundary_spec, char_at_spec, char_before_spec, cut_view,
    final_newline_spec, give_back_spec, lift, literal_i_spec, literal_spec, local_item,
    local_item_spec, look1_at, look1_holds, lower_unit_spec, match_ok, moved, newline_at_spec,
    push_lift, ref_end_c, ref_next_c, refi_end_c, rep_back, rep_local, rep_quick_fail, rep_start,
    snap, split_unit_spec, state_inst, state_step, state_view, take_run, ucp_boundary_spec,
    vm_back_c, vm_rep_c, vm_run_c,
};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{GroupNext, group_step, mark_neg};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{cond_next_r, count_next_c, count_stack};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::units::CodeUnit;

verus! {

/// Where a `PCRE2_MATCH_INVALID_UTF` first fragment of the whole view `v`
/// may end, for the cut: `f` inside the window, which runs to the true
/// end, the unit at `f` (if any) at or above 0x80, as a malformation's
/// first unit is, and no `PCRE2_ENDANCHORED` (which the lazy search never
/// has).
pub(crate) open spec fn cut_fits<U: CodeUnit>(v: AttemptView<U>, f: int) -> bool {
    &&& 0 <= f <= v.s.len()
    &&& v.s.len() == v.true_end
    &&& f < v.s.len() ==> v.s[f].spec_value() >= 0x80
    &&& !v.endanchored
}

/// What the cut at `f` needs of `q` (a program outside UTF mode) and the
/// whole view `v`: anchors that read no newline of more than one unit, and
/// [`cut_fits`]; and `PCRE2_MATCH_INVALID_UTF` (`btutf::lazy_cut`), the only
/// programs the cut is asked of, which so hold no `LiteralAlt`.
pub(crate) open spec fn cut_ok(q: Program<u8>, v: AttemptView<u8>, f: int) -> bool {
    &&& !q.utf
    &&& super::btutfg::anchors_okg(q)
    &&& super::btutf::lazy_cut(q)
    &&& cut_fits(v, f)
}

/// A unit below 0x80 in the window is one in the window cut at `f`.
proof fn lemma_ascii_cut(s: Seq<u8>, f: int)
    requires
        0 <= f <= s.len(),
    ensures
        forall|i: int| #[trigger] ascii_at(s, i) ==> ascii_at(s.subrange(0, f), i),
{
}

/// A local item at `pos`, at most `f`, whose reads are below 0x80 moves
/// the same in the window cut at `f`, by `f`, and reads the same there.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_item_cut(q: Program<u8>, s: Seq<u8>, f: int, pos: int, inst: Inst)
    requires
        !q.utf,
        local_item(inst),
        0 <= f <= s.len(),
        f < s.len() ==> s[f] >= 0x80,
        pos <= f,
        item_reads(q, s, pos, inst),
    ensures
        local_item_spec(q, s.subrange(0, f), pos, inst) == local_item_spec(q, s, pos, inst),
        local_item_spec(q, s, pos, inst) matches Some(e) ==> e <= f,
        item_reads(q, s.subrange(0, f), pos, inst),
{
    let c = s.subrange(0, f);
    lemma_ascii_cut(s, f);
    reveal(char_at_spec);
    reveal(newline_at_spec);
    reveal(literal_spec);
    if f == s.len() {
        assert(c =~= s);
        lemma_item_within(q, s, pos, inst);
        return;
    }
    if 0 <= pos < f {
        assert(c[pos] == s[pos]);
        if pos + 1 < f {
            assert(c[pos + 1] == s[pos + 1]);
        }
    }
    match inst {
        Inst::Literal(i) => {
            if (i as int) < q.literals@.len() {
                let lit = q.literals@[i as int]@;
                if literal_spec(s, pos, lit) {
                    let e = pos + lit.len();
                    assert(ascii_span(s, pos, e));
                    if e > f {
                        assert(ascii_at(s, f));
                    }
                    assert(c.subrange(pos, e) =~= s.subrange(pos, e));
                    assert(literal_spec(c, pos, lit));
                    assert forall|k: int| pos <= k < e implies #[trigger] ascii_at(c, k) by {
                        assert(ascii_at(s, k));
                    }
                } else {
                    if literal_spec(c, pos, lit) {
                        assert(c.subrange(pos, pos + lit.len()) =~= s.subrange(pos, pos + lit.len()));
                    }
                }
            }
        },
        _ => {
            if pos == f {
                assert(ascii_at(s, f));
            }
            assert(ascii_at(s, pos) ==> ascii_at(c, pos));
            assert(ascii_at(s, pos + 1) ==> ascii_at(c, pos + 1));
        },
    }
}

/// A run of a local item from `pos`, at most `f`, whose reads are below
/// 0x80 is the same run in the window cut at `f`, ends by `f`, and reads
/// the same there.
pub(crate) proof fn lemma_take_cut(q: Program<u8>, s: Seq<u8>, f: int, item: Inst, pos: int, want: nat)
    requires
        !q.utf,
        local_item(item),
        0 <= f <= s.len(),
        f < s.len() ==> s[f] >= 0x80,
        pos <= f,
        run_reads(q, s, item, pos, want),
    ensures
        take_run(q, s.subrange(0, f), item, pos, want) == take_run(q, s, item, pos, want),
        take_run(q, s, item, pos, want).1 <= f,
        run_reads(q, s.subrange(0, f), item, pos, want),
    decreases want,
{
    reveal_with_fuel(take_run, 2);
    reveal_with_fuel(run_reads, 2);
    if want > 0 {
        lemma_item_cut(q, s, f, pos, item);
        if let Some(e) = local_item_spec(q, s, pos, item) {
            lemma_take_cut(q, s, f, item, e, (want - 1) as nat);
        }
    }
}

/// A `RepeatOne`'s step at `pos`, at most `f`, whose reads are below 0x80
/// is the same step in the window cut at `f`, keeps its places by `f`, and
/// reads the same there. Where the cut leaves fewer units than its
/// minimum, the run in the whole view stops before `f` too.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rep_start_cut(
    q: Program<u8>,
    s: Seq<u8>,
    f: int,
    pc: int,
    pos: int,
    min: u32,
    max: u32,
    mode: RepeatMode,
)
    requires
        !q.utf,
        0 <= f <= s.len(),
        f < s.len() ==> s[f] >= 0x80,
        pos <= f,
        q.insts@[pc] == (Inst::RepeatOne { min, max, mode }),
        rep_reads(q, s, pc, pos, min, max, mode),
    ensures
        rep_start(q, s.subrange(0, f), pc, pos, min, max, mode) == rep_start(q, s, pc, pos, min, max, mode),
        rep_le(rep_start(q, s, pc, pos, min, max, mode), f),
        rep_reads(q, s.subrange(0, f), pc, pos, min, max, mode),
{
    let c = s.subrange(0, f);
    reveal(rep_quick_fail);
    if !rep_local(q, pc) {
        return;
    }
    crate::vm::spec::lemma_rep_local_moves(q, pc);
    let item = q.insts@[pc + 1];
    let want = crate::vm::spec::rep_want(min, max, mode);
    let qw = rep_quick_fail(q, s, pos, min, item);
    let qc = rep_quick_fail(q, c, pos, min, item);
    if qw {
        assert(qc);
        return;
    }
    assert(run_reads(q, s, item, pos, want));
    lemma_take_cut(q, s, f, item, pos, want);
    let r = take_run(q, s, item, pos, want);
    if qc {
        lemma_take_le(q, c, item, pos, want);
        assert(r.0 < min);
        return;
    }
    if r.0 >= min {
        lemma_reads_prefix(q, s, item, pos, want, min as nat);
        lemma_take_cut(q, s, f, item, pos, min as nat);
    }
}

/// Backtracking onto `Rep(pc, pos, aux)`, `pos` at most `f`, whose reads
/// are below 0x80 is the same in the window cut at `f`, keeps its places
/// by `f`, and reads the same there: a greedy repeat gives back a width
/// outside UTF mode, and a lazy one's next try is [`lemma_item_cut`]'s.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rep_back_cut(q: Program<u8>, s: Seq<u8>, f: int, pc: int, pos: int, aux: int)
    requires
        !q.utf,
        0 <= f <= s.len(),
        f < s.len() ==> s[f] >= 0x80,
        pos <= f,
        back_reads(q, s, pc, pos),
    ensures
        rep_back(q, s.subrange(0, f), pc, pos, aux) == rep_back(q, s, pc, pos, aux),
        rep_le(rep_back(q, s, pc, pos, aux), f),
        back_reads(q, s.subrange(0, f), pc, pos),
{
    if !rep_local(q, pc) {
        return;
    }
    crate::vm::spec::lemma_rep_local_moves(q, pc);
    let item = q.insts@[pc + 1];
    // `greedy_at` reads only an instruction (BT-vlb-u): `pc` is one.
    assert(0 <= pc < q.insts@.len()) by {
        reveal(crate::vm::spec::rep_local);
    }
    if !greedy_at(q, pc) {
        lemma_item_cut(q, s, f, pos, item);
    } else if item is PropWide && pos >= 1 {
        // VS-propw: the view's `\p` gives back one UTF character, read
        // before `pos`.
        crate::vm::spec::lemma_back_char_local(s, f, pos - 1, aux);
        crate::vm::witness::lemma_back_char_le(s, pos - 1, aux);
    }
}

/// An anchor at `pos`, at most `f`, whose reads are below 0x80 answers the
/// same in the view cut at `f`, and reads the same there. The cut keeps
/// the true end, which `\z`, `\Z` and `$` test; a `$` the cut's `NOTEOL`
/// refuses holds nowhere at or before `f` in the whole view, whose unit at
/// `f` is no newline; and multiline `^` at `f` read that unit.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_anchor_cut(q: Program<u8>, v: AttemptView<u8>, f: int, a: Anchor, pos: int)
    requires
        cut_ok(q, v, f),
        reads_nl(a) ==> nl_unit(q.newline) < 256,
        pos <= f,
        anchor_reads(a, v.s, pos),
    ensures
        anchor_spec(
            a,
            cut_view(v, f).s,
            v.whole,
            v.true_end,
            v.notbol,
            cut_view(v, f).noteol,
            v.start_offset,
            q.newline,
            false,
            pos,
        ) == anchor_spec(a, v.s, v.whole, v.true_end, v.notbol, v.noteol, v.start_offset, q.newline, false, pos),
        anchor_reads(a, cut_view(v, f).s, pos),
{
    let s = v.s;
    let c = s.subrange(0, f);
    lemma_ascii_cut(s, f);
    reveal(newline_at_spec);
    if f == s.len() {
        assert(c =~= s);
        assert(cut_view(v, f).noteol == v.noteol);
        return;
    }
    reveal(crate::vm::spec::was_newline_spec);
    if 0 <= pos < f {
        assert(c[pos] == s[pos]);
    }
    assert(s[f] >= 0x80);
    // A newline of one unit at `pos` in either view, where `f` holds none.
    if reads_nl(a) {
        assert(q.newline == Newline::Lf || q.newline == Newline::Cr || q.newline == Newline::Nul);
    }
    if a == (Anchor::CircMultiline { alt_circumflex: false }) && 0 < pos && pos == f {
        assert(ascii_at(s, f));
    }
}

/// `\b` at `pos`, at most `f`, whose reads are below 0x80 answers the same
/// in the window cut at `f`, and reads the same there.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_wb_cut(t: Tables, s: Seq<u8>, floor: int, f: int, pos: int, neg: bool)
    requires
        0 <= f <= s.len(),
        f < s.len() ==> s[f] >= 0x80,
        pos <= f,
        wb_reads(s, floor, pos),
    ensures
        boundary_spec(t, s.subrange(0, f), floor, false, pos, neg) == boundary_spec(t, s, floor, false, pos, neg),
        wb_reads(s.subrange(0, f), floor, pos),
{
    let c = s.subrange(0, f);
    reveal(char_before_spec);
    reveal(boundary_char_before_spec);
    reveal(char_at_spec);
    reveal(split_unit_spec);
    if f == s.len() {
        assert(c =~= s);
        return;
    }
    if 0 < pos && floor < pos {
        assert(c[pos - 1] == s[pos - 1]);
    }
    if 0 <= pos < f {
        assert(c[pos] == s[pos]);
    }
    if pos == f {
        assert(ascii_at(s, f));
    }
}

/// UCP's `\b` there, as [`lemma_wb_cut`]: it reads the same units.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_ucp_wb_cut(s: Seq<u8>, floor: int, f: int, pos: int, neg: bool)
    requires
        0 <= f <= s.len(),
        f < s.len() ==> s[f] >= 0x80,
        pos <= f,
        wb_reads(s, floor, pos),
    ensures
        ucp_boundary_spec(s.subrange(0, f), floor, false, pos, neg) == ucp_boundary_spec(s, floor, false, pos, neg),
        wb_reads(s.subrange(0, f), floor, pos),
{
    let c = s.subrange(0, f);
    reveal(char_before_spec);
    reveal(boundary_char_before_spec);
    reveal(char_at_spec);
    reveal(split_unit_spec);
    if f == s.len() {
        assert(c =~= s);
        return;
    }
    if 0 < pos && floor < pos {
        assert(c[pos - 1] == s[pos - 1]);
    }
    if 0 <= pos < f {
        assert(c[pos] == s[pos]);
    }
    if pos == f {
        assert(ascii_at(s, f));
    }
}

/// A backreference's compare to group `g` at a place at most `f`, whose
/// copy reads below 0x80, is the same in the view cut at `f`, ends by `f`,
/// and reads the same there: a copy that ran past `f` would have read the
/// unit there, and the cut keeps the whole subject the text comes from.
proof fn lemma_ref_end_cut(q: Program<u8>, v: AttemptView<u8>, f: int, c: Config, g: int)
    requires
        cut_ok(q, v, f),
        c.pos <= f,
        ref_end_c(q, v, c, g) matches Some(e) ==> ascii_span(v.s, c.pos, e),
    ensures
        ref_end_c(q, cut_view(v, f), c, g) == ref_end_c(q, v, c, g),
        ref_end_c(q, v, c, g) matches Some(e) ==> e <= f && ascii_span(cut_view(v, f).s, c.pos, e),
{
    let s = v.s;
    let w = cut_view(v, f);
    let pos = c.pos;
    lemma_ascii_cut(s, f);
    reveal(literal_spec);
    if f == s.len() {
        assert(w.s =~= s);
        assert(w == v) by {
            assert(w.noteol == v.noteol);
        }
        return;
    }
    if let Some((b, e)) = crate::vm::spec::ref_span_c(c.slots, g) {
        if 0 <= b <= e <= v.whole.len() {
            let text = v.whole.subrange(b, e);
            if literal_spec(s, pos, text) {
                let e2 = pos + (e - b);
                assert(ascii_span(s, pos, e2));
                if e2 > f {
                    assert(ascii_at(s, f));
                }
                assert(w.s.subrange(pos, e2) =~= s.subrange(pos, e2));
                assert forall|k: int| pos <= k < e2 implies #[trigger] ascii_at(w.s, k) by {
                    assert(ascii_at(s, k));
                }
            } else if literal_spec(w.s, pos, text) {
                assert(w.s.subrange(pos, pos + text.len()) =~= s.subrange(pos, pos + text.len()));
            }
        }
    }
}

/// [`lemma_ref_end_cut`] for a caseless reference outside UTF and UCP
/// mode (VS-ref-i): the compare through the tables reads the same units.
proof fn lemma_refi_end_cut(q: Program<u8>, v: AttemptView<u8>, f: int, c: Config, g: int)
    requires
        cut_ok(q, v, f),
        c.pos <= f,
        refi_end_c(q, v, c, g) matches Some(e) ==> ascii_span(v.s, c.pos, e),
    ensures
        refi_end_c(q, cut_view(v, f), c, g) == refi_end_c(q, v, c, g),
        refi_end_c(q, v, c, g) matches Some(e) ==> e <= f && ascii_span(cut_view(v, f).s, c.pos, e),
{
    let s = v.s;
    let w = cut_view(v, f);
    let pos = c.pos;
    lemma_ascii_cut(s, f);
    reveal(literal_i_spec);
    if f == s.len() {
        assert(w.s =~= s);
        assert(w == v) by {
            assert(w.noteol == v.noteol);
        }
        return;
    }
    if let Some((b, e)) = crate::vm::spec::ref_span_c(c.slots, g) {
        if 0 <= b <= e <= v.whole.len() {
            let text = v.whole.subrange(b, e);
            let t = q.tables@;
            if literal_i_spec(t, s, pos, text) {
                let e2 = pos + (e - b);
                assert(ascii_span(s, pos, e2));
                if e2 > f {
                    assert(ascii_at(s, f));
                }
                assert forall|k: int| pos <= k < e2 implies #[trigger] ascii_at(w.s, k) by {
                    assert(ascii_at(s, k));
                }
                assert forall|j: int| 0 <= j < text.len() implies lower_unit_spec(t, #[trigger] text[j].spec_value())
                    == lower_unit_spec(t, w.s[pos + j].spec_value()) by {
                    assert(w.s[pos + j] == s[pos + j]);
                }
            } else if literal_i_spec(t, w.s, pos, text) {
                assert forall|j: int| 0 <= j < text.len() implies lower_unit_spec(t, #[trigger] text[j].spec_value())
                    == lower_unit_spec(t, s[pos + j].spec_value()) by {
                    assert(w.s[pos + j] == s[pos + j]);
                }
            }
        }
    }
}

/// What a caseless backreference's compare reads (`btutf::refi_rd`), at a
/// position at most `f`, it reads in the window cut at `f`: the pairs
/// before `f` are the same units, and none past it is read there.
proof fn lemma_rd_cut(t: Seq<u8>, s: Seq<u8>, whole: Seq<u8>, f: int, pos: int, b: int, e: int)
    requires
        0 <= f <= s.len(),
        super::btutf::refi_rd(t, s, whole, pos, b, e),
    ensures
        super::btutf::refi_rd(t, s.subrange(0, f), whole, pos, b, e),
    decreases e - b,
{
    let w = s.subrange(0, f);
    if b < e && 0 <= pos < w.len() && 0 <= b < whole.len() {
        assert(w[pos] == s[pos]);
        if lower_unit_spec(t, s[pos] as u32) == lower_unit_spec(t, whole[b] as u32) {
            lemma_rd_cut(t, s, whole, f, pos + 1, b + 1, e);
        }
    }
}

/// What the backreference `inst` reads beyond its copy
/// (`btutf::ref_reads`), at a position at most `f`, it reads in the view
/// cut at `f` (BT-ref-iU).
proof fn lemma_ref_reads_cut(q: Program<u8>, v: AttemptView<u8>, f: int, c: Config, inst: Inst)
    requires
        cut_ok(q, v, f),
        c.pos <= f,
        super::btutf::ref_reads(q, v, c, inst),
    ensures
        super::btutf::ref_reads(q, cut_view(v, f), c, inst),
{
    let w = cut_view(v, f);
    if let Inst::Backref { group, caseless } = inst {
        if caseless {
            if let Some((b, e)) = crate::vm::spec::ref_span_c(c.slots, group as int) {
                if 0 <= b <= e <= v.whole.len() {
                    lemma_rd_cut(q.tables@, v.s, v.whole, f, c.pos, b, e);
                }
            }
        }
    }
}

/// [`lemma_ref_end_cut`] for the step of the backreference `inst`, which
/// is no caseless one in UCP mode (VS-ref-iU): [`cut_ok`]'s
/// `anchors_okl` leaves none.
#[verifier::spinoff_prover]
proof fn lemma_ref_cut(q: Program<u8>, v: AttemptView<u8>, f: int, c: Config, inst: Inst)
    requires
        cut_ok(q, v, f),
        !crate::vm::spec::refu_inst(q, inst),
        !(inst is BackrefWide),
        !(inst is BackrefCaseless),
        c.pos <= f,
        ref_next_c(q, v, c, inst) matches Some(Some(e)) ==> ascii_span(v.s, c.pos, e),
    ensures
        ref_next_c(q, cut_view(v, f), c, inst) == ref_next_c(q, v, c, inst),
        ref_next_c(q, v, c, inst) matches Some(Some(e)) ==> e <= f && ascii_span(cut_view(v, f).s, c.pos, e),
{
    match inst {
        Inst::Backref { group, caseless } => {
            if crate::vm::spec::ref_in(c.slots, group as int) {
                if caseless {
                    if crate::vm::spec::ref_fold_ok(q) {
                        lemma_refi_end_cut(q, v, f, c, group as int);
                    }
                } else {
                    lemma_ref_end_cut(q, v, f, c, group as int);
                }
            }
        },
        Inst::BackrefList { list, caseless } => {
            if list < q.lists@.len() {
                if let Some(g) = crate::vm::spec::ref_first_c(c.slots, q.lists@[list as int]@, 0) {
                    if crate::vm::spec::ref_in(c.slots, g) {
                        if caseless {
                            if crate::vm::spec::ref_fold_ok(q) {
                                lemma_refi_end_cut(q, v, f, c, g);
                            }
                        } else {
                            lemma_ref_end_cut(q, v, f, c, g);
                        }
                    }
                }
            }
        },
        _ => {},
    }
}

/// A one-step lookaround at `pos`, at most `f`, whose reads are below 0x80
/// holds the same in the window cut at `f`, and reads the same there: its
/// body reads at the position or before it ([`lemma_item_cut`]).
#[verifier::spinoff_prover]
proof fn lemma_look1_cut(q: Program<u8>, v: AttemptView<u8>, f: int, pc: int, pos: int)
    requires
        !q.utf,
        cut_fits(v, f),
        pos <= f,
        look1_at(q, pc),
        look_reads(q, v, pc, pos),
    ensures
        look1_holds(q, cut_view(v, f), pc, pos) == look1_holds(q, v, pc, pos),
        look_reads(q, cut_view(v, f), pc, pos),
{
    let body = q.insts@[pc + 1];
    let w = cut_view(v, f);
    assert(w.s == v.s.subrange(0, f));
    if let Inst::LookStart { look, .. } = q.insts@[pc] {
        if let LookKind::Behind { max, .. } = look.kind {
            let m = max as int;
            if v.floor + m <= pos {
                lemma_item_cut(q, v.s, f, pos - m, body);
                assert(w.s[pos - 1] == v.s[pos - 1]);
                if super::btlookn::look1_wide(q, pc) {
                    // The wide guard's units (BT-look1-un).
                    assert(super::btlookn::ascii_back(v.s, pos, m));
                    super::btlookn::lemma_ascii_back_cut(v.s, f, pos, m);
                }
                assert(item_reads(q, w.s, pos - m, body));
                assert(look_reads(q, w, pc, pos));
            }
        } else {
            lemma_ahead_cut(q, v.s, f, pos, body);
        }
    }
}

/// A one-step lookahead's body at `pos`, at most `f`, whose
/// `btutf::look_body_reads` hold matches in the window cut at `f` exactly
/// where it does in the whole, and reads the same there: a `.`
/// (BT-look1-dot, #2377) by [`lemma_dot_cut`], any other body by
/// [`lemma_item_cut`].
proof fn lemma_ahead_cut(q: Program<u8>, s: Seq<u8>, f: int, pos: int, inst: Inst)
    requires
        !q.utf,
        local_item(inst),
        0 <= f <= s.len(),
        f < s.len() ==> s[f] >= 0x80,
        pos <= f,
        look_body_reads(q, s, pos, inst),
    ensures
        (local_item_spec(q, s.subrange(0, f), pos, inst) is Some) == (local_item_spec(q, s, pos, inst) is Some),
        look_body_reads(q, s.subrange(0, f), pos, inst),
{
    if inst is Any || inst is AnyNotNewline {
        lemma_dot_cut(q, s, f, pos, inst);
    } else {
        lemma_item_cut(q, s, f, pos, inst);
    }
}

/// A one-step lookahead's `.` at `pos`, at most `f`, whose unit is below
/// 0x80 (`btutf::look_body_reads`, BT-look1-dot, #2377) matches in the
/// window cut at `f` exactly where it does in the whole, and reads the
/// same there: its unit is before the cut, and a CR LF newline's second
/// unit, where the cut takes it away, was at or above 0x80.
proof fn lemma_dot_cut(q: Program<u8>, s: Seq<u8>, f: int, pos: int, inst: Inst)
    requires
        !q.utf,
        inst is Any || inst is AnyNotNewline,
        0 <= f <= s.len(),
        f < s.len() ==> s[f] >= 0x80,
        pos <= f,
        ascii_at(s, pos),
    ensures
        (local_item_spec(q, s.subrange(0, f), pos, inst) is Some) == (local_item_spec(q, s, pos, inst) is Some),
        ascii_at(s.subrange(0, f), pos),
{
    let c = s.subrange(0, f);
    reveal(char_at_spec);
    reveal(newline_at_spec);
    if f == s.len() {
        assert(c =~= s);
        return;
    }
    if 0 <= pos < f {
        assert(c[pos] == s[pos]);
        if pos + 1 < f {
            assert(c[pos + 1] == s[pos + 1]);
        }
    }
}

/// [`places_le`] of a push of `ch`, at most `f`, onto a stack it holds of.
proof fn lemma_le_push(c: Config, stack: Seq<ChoiceC>, ch: ChoiceC, n: Config, f: int)
    requires
        places_le(c, stack, f),
        snap(ch).pos <= f,
        n.pos <= f,
    ensures
        places_le(n, stack.push(ch), f),
{
    let st = stack.push(ch);
    assert forall|i: int| 0 <= i < st.len() implies snap(#[trigger] st[i]).pos <= f by {
        if i < stack.len() {
            assert(st[i] == stack[i]);
        }
    }
}

/// The cut theorem: a run of `q` from `c` with the choice points `stack`
/// whose reads are below 0x80, every place at most `f`, is the same run
/// over the view cut at `f` ([`cut_ok`]), and reads below 0x80 there too.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_run_cut(q: Program<u8>, v: AttemptView<u8>, f: int, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        cut_ok(q, v, f),
        places_le(c, stack, f),
        reads_ascii(q, v, c, stack, fuel),
    ensures
        vm_run_c(q, cut_view(v, f), c, stack, fuel) == vm_run_c(q, v, c, stack, fuel),
        reads_ascii(q, cut_view(v, f), c, stack, fuel),
    decreases fuel, 0nat,
{
    reveal_with_fuel(vm_run_c, 1);
    let w = cut_view(v, f);
    if fuel == 0 || !(0 <= c.pc < q.insts@.len()) {
        reveal_with_fuel(reads_ascii, 1);
        return;
    }
    let g = (fuel - 1) as nat;
    let inst = q.insts@[c.pc];
    let pos = c.pos;
    lemma_reads_ctl(q, v, c, stack, fuel);
    lemma_reads_ctl(q, w, c, stack, fuel);
    // A group's step reads no unit: the same in both views (VS-group,
    // BT-lbu).
    assert(crate::vm::spec::group_step(q, w, c, stack) == crate::vm::spec::group_step(q, v, c, stack));
    match inst {
        Inst::Jump(t) => lemma_run_cut(q, v, f, moved(c, t as int, pos), stack, g),
        // A callout point (BT-callout-u, #2282) reads no unit: the read set
        // of the next instruction, in either view.
        Inst::Callout(_) => lemma_run_cut(q, v, f, moved(c, c.pc + 1, pos), stack, g),
        Inst::Split { first, second } => {
            let ch = ChoiceC::At(moved(c, second as int, pos));
            lemma_le_push(c, stack, ch, moved(c, first as int, pos), f);
            lemma_run_cut(q, v, f, moved(c, first as int, pos), stack.push(ch), g);
        },
        Inst::Fail => lemma_back_cut(q, v, f, stack, g),
        Inst::Match => {
            assert(match_ok(state_view(w, c), pos) == match_ok(state_view(v, c), pos));
            if !match_ok(state_view(v, c), pos) {
                lemma_back_cut(q, v, f, stack, g);
            }
        },
        Inst::Assert(a) => {
            lemma_reads_look(q, v, c, stack, fuel);
            lemma_reads_look(q, w, c, stack, fuel);
            assert(reads_nl(a) ==> nl_unit(q.newline) < 256);
            lemma_anchor_cut(q, v, f, a, pos);
            if anchor_spec(a, v.s, v.whole, v.true_end, v.notbol, v.noteol, v.start_offset, q.newline, false, pos) {
                lemma_run_cut(q, v, f, moved(c, c.pc + 1, pos), stack, g);
            } else {
                lemma_back_cut(q, v, f, stack, g);
            }
        },
        Inst::WordBoundary { negated } => {
            lemma_reads_look(q, v, c, stack, fuel);
            lemma_reads_look(q, w, c, stack, fuel);
            lemma_wb_cut(q.tables, v.s, v.floor, f, pos, negated);
            if boundary_spec(q.tables, v.s, v.floor, false, pos, negated) {
                lemma_run_cut(q, v, f, moved(c, c.pc + 1, pos), stack, g);
            } else {
                lemma_back_cut(q, v, f, stack, g);
            }
        },
        Inst::UcpWordBoundary { negated } => {
            lemma_reads_look(q, v, c, stack, fuel);
            lemma_reads_look(q, w, c, stack, fuel);
            lemma_ucp_wb_cut(v.s, v.floor, f, pos, negated);
            if ucp_boundary_spec(v.s, v.floor, false, pos, negated) {
                lemma_run_cut(q, v, f, moved(c, c.pc + 1, pos), stack, g);
            } else {
                lemma_back_cut(q, v, f, stack, g);
            }
        },
        Inst::LookStart { .. } => {
            if look1_at(q, c.pc) {
                lemma_reads_look1(q, v, c, stack, fuel);
                lemma_reads_look1(q, w, c, stack, fuel);
                lemma_look1_cut(q, v, f, c.pc, pos);
                if look1_holds(q, v, c.pc, pos) {
                    lemma_run_cut(q, v, f, moved(c, c.pc + 3, pos), stack, g);
                } else {
                    lemma_back_cut(q, v, f, stack, g);
                }
            } else {
                reveal_with_fuel(reads_ascii, 1);
                // A group (BT-lbu).
                lemma_grp_cut(q, v, f, c, stack, g);
            }
        },
        Inst::Backref { .. } | Inst::BackrefList { .. } => {
            lemma_reads_ref(q, v, c, stack, fuel);
            lemma_reads_ref(q, w, c, stack, fuel);
            assert(super::btutf::ref_ok_u(q, q.insts@[c.pc]));
            lemma_ref_reads_cut(q, v, f, c, inst);
            lemma_ref_cut(q, v, f, c, inst);
            match ref_next_c(q, v, c, inst) {
                Some(Some(e)) => lemma_run_cut(q, v, f, moved(c, c.pc + 1, e), stack, g),
                Some(None) => lemma_back_cut(q, v, f, stack, g),
                None => {},
            }
        },
        // BT-wide: none here (`btutf::ref_ok_u`: none under `lazy_cut`).
        Inst::LiteralAlt { .. } | Inst::BackrefWide { .. } | Inst::AnyWide { .. } => assert(super::btutf::ref_ok_u(q, q.insts@[c.pc])),
        // VS-nlw: none here either (`btutf::ref_ok_u`).
        Inst::NlWide => assert(super::btutf::ref_ok_u(q, q.insts@[c.pc])),
        Inst::RepeatOne { min, max, mode } => {
            // BT-R-rep-utf: no repeat of `NlWide` here (`btutf::ref_ok_u`).
            if c.pc + 1 < q.insts@.len() {
                assert(super::btutf::ref_ok_u(q, q.insts@[c.pc + 1]));
            }
            if crate::vm::xrep::xg_rep(q, c.pc) {
                // BT-X-rep-utf: a `\X` repeat (`btxgrep::lemma_xrep_cut`).
                super::btxgrep::lemma_xrep_cut(q, v, f, c, stack, fuel, min, max, mode);
                lemma_rep_cut(q, v, f, c, crate::vm::xrep::xrep_start(q, v.s, v.floor, c.pc, pos, min, max, mode), stack, g);
            } else {
                lemma_reads_rep(q, v, c, stack, fuel, min, max, mode);
                lemma_reads_rep(q, w, c, stack, fuel, min, max, mode);
                lemma_rep_start_cut(q, v.s, f, c.pc, pos, min, max, mode);
                lemma_rep_cut(q, v, f, c, rep_start(q, v.s, c.pc, pos, min, max, mode), stack, g);
            }
        },
        // A condition, a counted group's test or an empty-iteration check
        // (BT-u-cv): `vm_run_c` stops at it in either view, and its reads
        // are those of where it goes, which read the same in both.
        Inst::Cond { .. } => {
            lemma_reads_cnt(q, v, c, stack, fuel);
            lemma_reads_cnt(q, w, c, stack, fuel);
            if let Some(t) = cond_next_r(q, c, stack, inst) {
                lemma_run_cut(q, v, f, moved(c, t, pos), stack, g);
            }
        },
        Inst::Repeat { .. } | Inst::NullCheck { .. } => {
            lemma_reads_cnt(q, v, c, stack, fuel);
            lemma_reads_cnt(q, w, c, stack, fuel);
            if let Some((t, x)) = count_next_c(c, inst) {
                if let Some(y) = x {
                    assert(y.pos == pos);
                    lemma_le_push(c, stack, ChoiceC::At(y), moved(c, t, pos), f);
                }
                lemma_run_cut(q, v, f, moved(c, t, pos), count_stack(stack, x), g);
            }
        },
        Inst::Recurse { .. } | Inst::GroupEnd { .. } => super::btutf_rec::lemma_rec_cut(q, v, f, c, stack, fuel),
        // BT-sr-u: a script run's check reads and steps alike inside the
        // cut (`btsru::lemma_sru_cut`).
        Inst::ScriptRun { reg } => {
            reveal_with_fuel(reads_ascii, 1);
            super::btsru::lemma_sru_cut(q, v, f, c, reg);
            if fuel >= crate::vm::spec::sr_cost(c, reg) {
                let h = (fuel - crate::vm::spec::sr_cost(c, reg)) as nat;
                match crate::vm::spec::sr_next(q, v, c, reg) {
                    Some(ok) => if ok {
                        lemma_run_cut(q, v, f, moved(c, c.pc + 1, pos), stack, h);
                    } else {
                        lemma_back_cut(q, v, f, stack, h);
                    },
                    None => {},
                }
            }
        },
        // BT-X: a lone `\X` whose units read are below 0x80 ends inside
        // the cut (`btxg::lemma_xg_cut`).
        Inst::ExtGrapheme => {
            reveal_with_fuel(reads_ascii, 1);
            super::btxg::lemma_xg_cut(q, v, f, pos);
            match crate::vm::spec::xg_next(q, v, pos) {
                Some(e) => lemma_run_cut(q, v, f, moved(c, c.pc + 1, e), stack, g),
                None => lemma_back_cut(q, v, f, stack, g),
            }
        },
        _ => {
            if local_item(inst) {
                lemma_reads_item(q, v, c, stack, fuel);
                lemma_reads_item(q, w, c, stack, fuel);
                // BT-propw: none here (`btutf::ref_ok_u`).
                assert(super::btutf::ref_ok_u(q, q.insts@[c.pc]));
                super::btnarrow::lemma_item_cut_n(q, v.s, f, pos, inst);
                match local_item_spec(q, v.s, pos, inst) {
                    Some(e) => lemma_run_cut(q, v, f, moved(c, c.pc + 1, e), stack, g),
                    None => lemma_back_cut(q, v, f, stack, g),
                }
            } else if state_inst(inst) {
                lemma_reads_state(q, v, c, stack, fuel);
                lemma_reads_state(q, w, c, stack, fuel);
                if let Some(n) = state_step(inst, c) {
                    assert(n.pos == c.pos);
                    lemma_run_cut(q, v, f, n, stack, g);
                }
            } else {
                reveal_with_fuel(reads_ascii, 1);
                if inst is Verb && crate::vm::spec::verb_kind(q, c.pc) is Some {
                    // A verb (BT-verbs-u): the read set goes on past it, its
                    // choice point pushed, in either view.
                    let ch = ChoiceC::Verb(c);
                    lemma_le_push(c, stack, ch, moved(c, c.pc + 1, pos), f);
                    lemma_run_cut(q, v, f, moved(c, c.pc + 1, pos), stack.push(ch), g);
                }
                if inst is Verb && crate::vm::spec::verb_kind(q, c.pc) is None && (crate::vm::spec::mark_name(q, c.pc) is Some
                    || crate::vm::spec::skip_named(q, c.pc) is Some) {
                    // BT-verbs-mu: a mark-setting verb or a `(*SKIP:NAME)`,
                    // as an unnamed one, with the mark set.
                    let n = crate::vm::spec::mark_set(q, c);
                    let ch = ChoiceC::Verb(n);
                    lemma_le_push(c, stack, ch, moved(n, c.pc + 1, pos), f);
                    lemma_run_cut(q, v, f, moved(n, c.pc + 1, pos), stack.push(ch), g);
                }
                if inst is LookEnd || inst is AtomicStart || inst is AtomicEnd {
                    // A group lookaround's end (BT-lbu), an atomic group's
                    // start or end (BT-atomic-u).
                    lemma_grp_cut(q, v, f, c, stack, g);
                }
                if crate::vm::spec::accept_at(q, c.pc) {
                    // An unnamed `(*ACCEPT)` (BT-accept-u S1): the read set
                    // of where it goes, in either view.
                    lemma_accept_cut(q, v, f, c, stack, g);
                }
            }
        },
    }
}

/// [`lemma_run_cut`] for backtracking.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_back_cut(q: Program<u8>, v: AttemptView<u8>, f: int, stack: Seq<ChoiceC>, fuel: nat)
    requires
        cut_ok(q, v, f),
        forall|i: int| 0 <= i < stack.len() ==> snap(#[trigger] stack[i]).pos <= f,
        reads_back(q, v, stack, fuel),
    ensures
        vm_back_c(q, cut_view(v, f), stack, fuel) == vm_back_c(q, v, stack, fuel),
        reads_back(q, cut_view(v, f), stack, fuel),
    decreases fuel, 1nat,
{
    reveal_with_fuel(vm_back_c, 1);
    let w = cut_view(v, f);
    lemma_reads_back(q, v, stack, fuel);
    lemma_reads_back(q, w, stack, fuel);
    if stack.len() == 0 {
        return;
    }
    let rest = stack.drop_last();
    assert(forall|i: int| 0 <= i < rest.len() ==> #[trigger] rest[i] == stack[i]);
    let top = stack.last();
    assert(snap(top).pos <= f);
    match top {
        ChoiceC::At(x) => lemma_run_cut(q, v, f, x, rest, fuel),
        ChoiceC::Rep(x, aux) => if fuel > 0 {
            // BT-R-rep-utf: no repeat of `NlWide` here (`btutf::ref_ok_u`).
            if 0 <= x.pc && x.pc + 1 < q.insts@.len() {
                assert(super::btutf::ref_ok_u(q, q.insts@[x.pc + 1]));
            }
            // BT-vlb-u: no retry in a program of `anchors_okg`, so the
            // read set's retry arm is not this one.
            super::btutf_vlb::lemma_okg_no_vlb(q, v, x, rest, fuel);
            assert(!crate::vm::spec_vlb::is_retry(q, top));
            if crate::vm::xrep::xg_rep(q, x.pc) {
                // BT-X-rep-utf: a `\X` repeat (`btxgrep::lemma_xback_cut`).
                super::btxgrep::lemma_xback_cut(q, v, f, stack, fuel, x, aux);
                lemma_rep_cut(q, v, f, x, crate::vm::xrep::xrep_back(q, v.s, v.floor, x.pc, x.pos, aux), rest, (fuel - 1) as nat);
            } else {
                lemma_rep_back_cut(q, v.s, f, x.pc, x.pos, aux);
                lemma_rep_cut(q, v, f, x, rep_back(q, v.s, x.pc, x.pos, aux), rest, (fuel - 1) as nat);
            }
        } else {
            reveal_with_fuel(reads_back, 1);
        },
        // A lookaround group's mark (BT-lbu): as `vm_back_c` steps.
        ChoiceC::Mark(x, k) => {
            reveal_with_fuel(reads_back, 1);
            // BT-look-cond-u S2a: no assertion condition's.
            lemma_okg_no_c(q, x.pc);
            // BT-scs-u: no scan_substring's or non-atomic lookaround's
            // mark, nor a marker.
            super::btutf_scs::lemma_okg_nsl(q, x, k);
            if mark_neg(q, x, k) {
                lemma_run_cut(q, v, f, moved(x, q.insts@[x.pc]->end as int + 1, x.pos), rest, fuel);
            } else if fuel > 0 {
                lemma_back_cut(q, v, f, rest, (fuel - 1) as nat);
            }
        },
        ChoiceC::Rec(..) => super::btutf_rec::lemma_rec_back_cut(q, v, f, stack, fuel),
        // A verb's choice point (BT-verbs-u): its boundary reads the
        // instructions only, the same in either view, and so does the
        // guard on every cut (`btutf_ctx::cut_static`, S2b, BT-look-cond-u S3).
        ChoiceC::Verb(x) => {
            reveal_with_fuel(reads_back, 1);
            if fuel > 0 {
                if let Some(k) = crate::vm::spec::verb_kind(q, x.pc) {
                    if k is Branch || k is GroupEnd {
                        lemma_back_cut(q, v, f, rest, (fuel - 1) as nat);
                    } else {
                        let b = crate::vm::spec::verb_boundary(q, rest, k is Then, x.pc, 0);
                        crate::vm::spec::lemma_verb_boundary(q, rest, k is Then, x.pc, 0);
                        if b >= 0 && super::btutf_ctx::cut_static(q, rest, x) {
                            let s2 = stack.subrange(0, b + 1);
                            assert forall|i: int| 0 <= i < s2.len() implies snap(#[trigger] s2[i]).pos <= f by {
                                assert(s2[i] == stack[i]);
                            }
                            lemma_back_cut(q, v, f, s2, (fuel - 1) as nat);
                        }
                    }
                } else {
                    // BT-verbs-mu: a named verb's (`btutf::reads_vback_m`):
                    // its boundary, its guard and its search read the
                    // instructions and the stack only.
                    let g = (fuel - 1) as nat;
                    assert(rest.push(top) =~= stack);
                    super::btutf::lemma_reads_vback_m_unfold(q, v, rest, x, fuel);
                    super::btutf::lemma_reads_vback_m_unfold(q, w, rest, x, fuel);
                    crate::vm::spec::lemma_verb_kind_m(q, x.pc);
                    match crate::vm::spec::verb_kind_m(q, x.pc) {
                        Some(k) => {
                            if k is Branch || k is GroupEnd || k is Mark {
                                lemma_back_cut(q, v, f, rest, g);
                            } else {
                                let b = crate::vm::spec::verb_boundary(q, rest, k is Then, x.pc, 0);
                                crate::vm::spec::lemma_verb_boundary(q, rest, k is Then, x.pc, 0);
                                if b >= 0 && super::btutf_ctx::cut_static_m(q, rest, x) {
                                    let s2 = rest.subrange(0, b + 1);
                                    assert forall|i: int| 0 <= i < s2.len() implies snap(#[trigger] s2[i]).pos <= f by {
                                        assert(s2[i] == stack[i]);
                                    }
                                    lemma_back_cut(q, v, f, s2, g);
                                }
                            }
                        },
                        None => {
                            if let Some(nm) = crate::vm::spec::skip_named(q, x.pc) {
                                if crate::vm::spec::skip_search(q, rest, nm) is NotFound {
                                    lemma_back_cut(q, v, f, rest, g);
                                } else if let crate::vm::spec::SkipNext::Back(s2) = crate::vm::spec::skip_next(q, rest, nm) {
                                    // The mark's boundary: a prefix.
                                    crate::vm::spec::lemma_skip_search(q, rest, nm);
                                    let at = crate::vm::spec::skip_search(q, rest, nm)->Mark_0;
                                    let y = snap(rest[at]);
                                    crate::vm::spec::lemma_verb_boundary(q, rest.subrange(0, at), false, y.pc, 0);
                                    let b = crate::vm::spec::verb_boundary(q, rest.subrange(0, at), false, y.pc, 0);
                                    assert(s2 == rest.subrange(0, b + 1));
                                    assert forall|i: int| 0 <= i < s2.len() implies snap(#[trigger] s2[i]).pos <= f by {
                                        assert(s2[i] == stack[i]);
                                    }
                                    lemma_back_cut(q, v, f, s2, g);
                                }
                            } else if crate::vm::spec::inert_at(q, x.pc) {
                                lemma_back_cut(q, v, f, rest, g);
                            }
                        },
                    }
                }
            }
        },
    }
}

/// [`lemma_run_cut`]'s read set at an unnamed `(*ACCEPT)` (BT-accept-u
/// S1, #2092; `btutf::reads_accept`): its step reads no unit and, with no
/// `PCRE2_ENDANCHORED` ([`cut_fits`]), ends the attempt in the cut view
/// where it does in the whole one; where it goes on, the stack is cut to
/// a prefix and the place is one of the stack's or the position, so at
/// most `f`.
#[verifier::spinoff_prover]
proof fn lemma_accept_cut(q: Program<u8>, v: AttemptView<u8>, f: int, c: Config, stack: Seq<ChoiceC>, g: nat)
    requires
        cut_ok(q, v, f),
        places_le(c, stack, f),
        crate::vm::spec::accept_at(q, c.pc),
        reads_ascii(q, v, c, stack, g + 1),
    ensures
        reads_ascii(q, cut_view(v, f), c, stack, g + 1),
    decreases g, 4nat,
{
    let w = cut_view(v, f);
    super::btutf::lemma_reads_accept(q, v, c, stack, g + 1);
    super::btutf::lemma_reads_accept(q, w, c, stack, g + 1);
    assert(crate::vm::spec::accept_step(q, w, c, stack) == crate::vm::spec::accept_step(q, v, c, stack));
    if crate::vm::spec::accept_end(q, w, c, stack) is None {
        assert(crate::vm::spec::accept_end(q, v, c, stack) is None);
        crate::vm::spec::lemma_accept_to(q, stack, c.pc, 0);
        crate::vm::spec::lemma_top_mark(stack, true);
        match crate::vm::spec::accept_step(q, v, c, stack) {
            GroupNext::Go(n, st) => {
                let i = crate::vm::spec::accept_to(q, stack, c.pc, 0);
                let t = crate::vm::spec::top_mark(stack, true);
                let j = if stack[i] is Mark {
                    t
                } else {
                    i + 1
                };
                assert(0 <= j <= stack.len());
                assert(st == stack.subrange(0, j));
                assert(n.pos <= f) by {
                    if stack[i] is Mark {
                        assert(n.pos == snap(stack[t]).pos);
                    }
                }
                assert forall|k: int| 0 <= k < st.len() implies snap(#[trigger] st[k]).pos <= f by {
                    assert(st[k] == stack[k]);
                }
                lemma_run_cut(q, v, f, n, st, g);
            },
            GroupNext::Back(st) => {
                let t = crate::vm::spec::top_mark(stack, true);
                if st != stack {
                    assert(0 <= t < stack.len() && st == stack.subrange(0, t));
                    assert forall|k: int| 0 <= k < st.len() implies snap(#[trigger] st[k]).pos <= f by {
                        assert(st[k] == stack[k]);
                    }
                }
                lemma_back_cut(q, v, f, st, g);
            },
            GroupNext::Stuck => {},
        }
    }
}

/// [`lemma_run_cut`] at a group's start or end (VS-group, BT-lbu): the
/// step reads no unit, so is the same over the cut view, and where it
/// goes is at most `f` (`btutfg::lemma_group_le`) and reads below 0x80
/// (`btutf::reads_grp`).
#[verifier::spinoff_prover]
proof fn lemma_grp_cut(q: Program<u8>, v: AttemptView<u8>, f: int, c: Config, stack: Seq<ChoiceC>, g: nat)
    requires
        cut_ok(q, v, f),
        places_le(c, stack, f),
        0 <= c.pc < q.insts@.len(),
        reads_grp(q, v, c, stack, g),
    ensures
        group_step(q, cut_view(v, f), c, stack) matches GroupNext::Go(n, st) ==> vm_run_c(q, cut_view(v, f), n, st, g)
            == vm_run_c(q, v, n, st, g),
        group_step(q, cut_view(v, f), c, stack) matches GroupNext::Back(st) ==> vm_back_c(q, cut_view(v, f), st, g)
            == vm_back_c(q, v, st, g),
        reads_grp(q, cut_view(v, f), c, stack, g),
    decreases g, 3nat,
{
    let w = cut_view(v, f);
    reveal(reads_grp);
    assert(group_step(q, w, c, stack) == group_step(q, v, c, stack));
    // BT-lbu-c: the units a lookbehind's start walks back over are
    // before the cut.
    if let Inst::LookStart { look, .. } = q.insts@[c.pc] {
        if let LookKind::Behind { max, .. } = look.kind {
            if c.pos - v.floor >= max as int {
                let m = max as int;
                assert(super::btutfg::grp_back(q, v, c));
                assert(0 <= c.pos - m && c.pos <= v.s.len() && super::btutfg::units_ascii(v.s, c.pos - m, c.pos));
                assert(w.s == v.s.subrange(0, f));
                assert(super::btutfg::units_ascii(w.s, c.pos - m, c.pos)) by {
                    assert forall|j: int| c.pos - m <= j < c.pos implies (#[trigger] w.s[j]) < 0x80 by {
                        assert(v.s[j] < 0x80);
                        assert(w.s[j] == v.s[j]);
                    }
                }
            }
            assert(super::btutfg::grp_back(q, w, c));
        }
    }
    super::btutfg::lemma_group_le(q, v, c, stack, f);
    match group_step(q, v, c, stack) {
        GroupNext::Go(n, st) => lemma_run_cut(q, v, f, n, st, g),
        GroupNext::Back(st) => lemma_back_cut(q, v, f, st, g),
        // BT-look-cond-u S2a: the read set's fall-through to an assertion
        // condition's step, which a program of the plain route has none
        // of: `Stuck` in either view.
        GroupNext::Stuck => {
            lemma_okg_no_c(q, c.pc);
            let i = crate::vm::spec::top_mark(stack, true);
            if 0 <= i < stack.len() {
                lemma_okg_no_c(q, snap(stack[i]).pc);
            }
            assert(crate::vm::spec::cond_step(q, w, c, stack) is Stuck);
            // BT-vlb-u: and no variable-length lookbehind steps, so the
            // read set's fall-through holds in the cut view too.
            super::btutf_vlb::lemma_okg_no_vlb(q, w, c, stack, g);
            // BT-scs-u: the fall-through is `btutf_vlb::reads_vlb` here.
            super::btutf_scs::lemma_okg_nsv(q, w, c, stack, g);
        },
    }
}

/// A program of `btutfg::anchors_okg` has no assertion condition
/// (BT-look-cond-u S2a): its `LookStart`s are one-step lookarounds and
/// groups, neither of which is one.
proof fn lemma_okg_no_c(q: Program<u8>, k: int)
    requires
        super::btutfg::anchors_okg(q),
    ensures
        !crate::vm::spec::look_c_at(q, k),
{
    crate::vm::spec::lemma_look_g_not_c(q, k);
    if 0 <= k < q.insts@.len() && q.insts@[k] is LookStart {
        assert(super::btutf::look1_utf_at(q, k) || crate::vm::spec::look_g_at(q, k));
    }
}

/// [`lemma_run_cut`] after a repeat answered `r`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rep_cut(
    q: Program<u8>,
    v: AttemptView<u8>,
    f: int,
    c: Config,
    r: RepNext,
    stack: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        cut_ok(q, v, f),
        places_le(c, stack, f),
        rep_le(r, f),
        reads_rep(q, v, c, r, stack, fuel),
    ensures
        vm_rep_c(q, cut_view(v, f), c, r, stack, fuel) == vm_rep_c(q, v, c, r, stack, fuel),
        reads_rep(q, cut_view(v, f), c, r, stack, fuel),
    decreases fuel, 2nat,
{
    reveal_with_fuel(vm_rep_c, 1);
    lemma_reads_rep_c(q, v, c, r, stack, fuel);
    lemma_reads_rep_c(q, cut_view(v, f), c, r, stack, fuel);
    match r {
        RepNext::Go(e, ch) => {
            let st = push_lift(stack, ch, c);
            let n = moved(c, c.pc + 2, e);
            assert(places_le(n, st, f)) by {
                assert forall|i: int| 0 <= i < st.len() implies snap(#[trigger] st[i]).pos <= f by {
                    if i < stack.len() {
                        assert(st[i] == stack[i]);
                    } else {
                        assert(st[i] == lift(ch->0, c));
                    }
                }
            }
            lemma_run_cut(q, v, f, n, st, fuel);
        },
        RepNext::Fail => lemma_back_cut(q, v, f, stack, fuel),
        RepNext::Stuck => {},
    }
}

} // verus!
