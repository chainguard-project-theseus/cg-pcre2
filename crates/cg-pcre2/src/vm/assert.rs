//! Backreferences, atomic groups and lookaround for the VM (design 4.3).
//!
//! [`step`] runs `Backref`, `BackrefList` (and their `Caseless` forms),
//! `AtomicStart`, `AtomicEnd`, `LookStart` and `LookEnd`; [`backtrack`] decides what popping one of
//! this module's group frames means.
//!
//! Everything lives on the budgeted backtrack stack as
//! [`Frame::Group`] frames:
//!
//! - **Atomic** (`GroupKind::Atomic`): pushed by `AtomicStart` (`pc` is
//!   the instruction, `aux` is 0). `AtomicEnd` cuts the stack back to
//!   below it, so the choices made inside the group are gone but the
//!   captures it set stay (the trail still undoes them if matching
//!   backtracks past the group). Popping it means the group failed.
//! - **Look** (`GroupKind::Look`), told apart by `aux`; `pc` is always the
//!   `LookStart`:
//!   - *open* (`aux` 0): `pos` is where the assertion started. Popping it
//!     means the body failed.
//!   - *closed* (`aux` 1): a non-atomic assertion (`(*napla:...)`)
//!     succeeded and kept its body's choices; `pos` is the index of its
//!     open frame. Popping it backtracks into the body.
//!   - *scan-substring restore* (`aux` 2 to 5), right above the open
//!     frame: `pos` is the subject length to restore when the body ends
//!     or fails, `aux - 2` holds the `NOTEOL` flag (bit 0) and whether
//!     that subject is itself a scanned group (bit 1) to restore with it.
//!     A scan-substring assertion that succeeded pushes one more right
//!     below its closed frame, with the scanned group's end as `pos`, so
//!     backtracking into the body scans the group again.
//!   - *retry* (`aux` 6 + n), right above a variable-length lookbehind's
//!     open frame: `pos` is where the current try starts, `n` how many
//!     shorter lengths are left.
//!
//! `AtomicEnd` and an atomic assertion's `LookEnd` find their open frame
//! by scanning down from the top of the stack. Closed, restore and retry
//! frames are skipped in one step, so the scan only walks the frames the
//! body pushed. When the frames survive the scan (a lookbehind body that
//! ended at the wrong place) each frame walked is charged as a match
//! call; otherwise the scan is paid for by the cut that follows. A
//! non-atomic assertion's `LookEnd` keeps the body's frames, so it reads
//! its open frame's index from `MatchState::open_look` instead (#288):
//! [`open`] sets it, with the previous value as the third trail entry
//! after the frame, and the `LookEnd` puts that back after pushing the
//! closed frame, so backtracking into the body makes the assertion the
//! innermost open one again.

// Verus does not support let chains or `let`-`else` with struct
// patterns, so the verified code here writes them as nested `if`s and
// `match`es.
#![allow(
    clippy::collapsible_if,
    clippy::collapsible_match,
    clippy::manual_map,
    clippy::manual_range_contains
)]

use std::mem::size_of;

use cg_pcre2_syntax::codes;
use cg_pcre2_syntax::utf::Decoded;
use vstd::prelude::*;

// VS-napl: `look_end`'s atomic exit and `look_behind`'s two exits on
// provers of their own (#1796).
#[path = "assert_split.rs"]
mod split;
// VS-vlb part 2: the variable-length lookbehinds' steps as the state
// model's (#1872).
#[path = "assert_vlb.rs"]
pub(crate) mod vlb;

// VS-scs: `look_scan`, a scan-substring assertion's `LookStart`, and what
// it and backtracking onto its restore frame do in the state model's
// terms (#1851).
#[path = "assert_scs.rs"]
pub(crate) mod scs;

use super::callout;
#[cfg(verus_keep_ghost)]
use super::exec::lemma_wrote_snaps;
use super::exec::{
    Backtrack, CodeUnit, Machine, Step, prefix, slices_equal, starts_with, suffix, units_at,
};
#[cfg(verus_keep_ghost)]
use super::exec::{PartialMode, simple_body};
#[cfg(verus_keep_ghost)]
use super::exec::{cut_trail, limit_code, uncharged, view_c};
#[cfg(verus_keep_ghost)]
use super::prog::Program;
use super::prog::{Inst, Look, LookKind};
#[cfg(verus_keep_ghost)]
use super::spec::verb_kind_m;
#[cfg(verus_keep_ghost)]
use super::spec::{
    back_from, back_spec, backref_spec, group_span_spec, lemma_snaps_record, lemma_snaps_state,
    local_item_spec, look1_at, look1_holds, marks_sorted, ref_any, ref_end_c, ref_end_k,
    ref_first_c, ref_fold_ok, ref_in, ref_inst, ref_next_c, ref_span_c, refu_ok, snaps,
};
#[cfg(verus_keep_ghost)]
use super::spec::{
    frame_passed, lemma_snaps_push, lift_frame, look_c_at, look_g_at, look_gc_at, moved,
    same_state, snap_mark, undo_spec,
};
#[cfg(verus_keep_ghost)]
use super::spec_lbu::behind_ok;
use super::stack::layouts;
use super::stack::{Frame, GroupKind, Undo};
#[cfg(verus_keep_ghost)]
use super::stack::{lemma_mul_add, lemma_mul_le};
use super::unicode;
#[cfg(verus_keep_ghost)]
use super::witness::{
    alpha, body_end, closed_look, closes, edge, edge2, excluded, frame_wt, inl, is_accept,
    lemma_alpha_push, lemma_frame_wt, lemma_inl_alpha, lemma_innermost_end, lemma_log_at,
    lemma_log_empty, lemma_reach2_edge, lemma_reach2_nested, lemma_reach2_step, lemma_rewind_read,
    lemma_stack_at, lemma_wt_closed, look_exit, mark, nonatomic_look, open_look, opener,
    plain_look,
};
use crate::options;

verus! {


const INTERNAL: i32 = codes::ERROR_INTERNAL;

/// `aux` of an open look frame.
pub(crate) const OPEN: usize = 0;
/// `aux` of a closed look frame.
pub(crate) const CLOSED: usize = 1;
/// `aux` of a scan-substring restore frame, plus [`Subject::bits`].
pub(crate) const SCS: usize = 2;
/// `aux` of a retry frame, plus the number of lengths left.
pub(crate) const RETRY: usize = 6;

/// A look frame whose `pos` backtracking resumes from: an open frame (its
/// verdict puts the position back) or a retry frame (a lookbehind's next
/// length). A closed frame's `pos` is a stack index and a scan-substring
/// frame's a subject length (SW2).
pub(crate) open spec fn look_resumes(aux: usize) -> bool {
    aux == OPEN || aux >= RETRY
}

/// Frame `i` of the stack is an open frame of `kind`: an atomic group's, or an
/// open look frame (`aux` [`OPEN`]), as [`find_open`] and
/// [`open_non_atomic`] find it, so [`look_end`] reads it without a test
/// (SW2, T4a).
pub(crate) open spec fn open_at<U>(m: &Machine<'_, '_, U>, i: int, kind: GroupKind) -> bool {
    let s = m.state.stack@;
    &&& 0 <= i < s.len()
    &&& s[i] matches Frame::Group { kind: k, aux, .. }
    &&& k == kind
    &&& (kind == GroupKind::Look ==> aux == OPEN)
}

/// A scan-substring restore frame's `aux` (`SCS` plus [`Subject::bits`]).
pub(crate) open spec fn scs_frame(aux: usize) -> bool {
    SCS <= aux < RETRY
}

/// What a scan-substring restore frame with `aux` and `pos` puts back is a
/// window inside the attempt, which ends at `end`: `pos` is at most `end`,
/// and is `end` unless the frame restores a scanned group (`aux - SCS`
/// has [`Subject::bits`]'s bit 1, so is at least 2). [`restore_subject`]
/// needs no check (SW1, T4a).
pub(crate) open spec fn scs_restores(aux: usize, pos: usize, end: int) -> bool {
    &&& pos <= end
    &&& (aux < SCS + 2 ==> pos == end)
}

/// What a look frame is, decoded from its `aux`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LookFrame {
    Open,
    Closed,
    Scs(Subject),
    Retry { left: usize },
}

/// What a scan-substring restore frame puts back besides the subject
/// length.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Subject {
    /// `PCRE2_NOTEOL` (the caller's, or an invalid-UTF fragment's).
    noteol: bool,
    /// The subject is a scanned group (an outer `(*scan_substring:)`).
    in_scs: bool,
}

impl Subject {
    fn current<U: CodeUnit>(m: &Machine<'_, '_, U>) -> (r: Subject)
        ensures
            r.noteol == m.input.flags.noteol,
            r.in_scs == m.in_scs,
    {
        Subject { noteol: m.input.flags.noteol, in_scs: m.in_scs }
    }

    fn bits(self) -> (r: usize)
        ensures
            r < 4,
            (r >= 2) == self.in_scs,
            r == scs::rs_bits(self.noteol, self.in_scs),
    {
        // (`usize::from(self.noteol) | usize::from(self.in_scs) << 1`.)
        let a: usize = if self.noteol {
            1
        } else {
            0
        };
        let b: usize = if self.in_scs {
            2
        } else {
            0
        };
        proof {
            assert((a | b) < 4) by (bit_vector)
                requires
                    a < 2,
                    b == 0 || b == 2,
            ;
            assert(((a | b) >= 2) == (b == 2)) by (bit_vector)
                requires
                    a < 2,
                    b == 0 || b == 2,
            ;
            assert((a | b) == a + b) by (bit_vector)
                requires
                    a < 2,
                    b == 0 || b == 2,
            ;
        }
        a | b
    }
}

fn look_frame(aux: usize) -> (r: LookFrame)
    ensures
        aux == OPEN <==> r is Open,
        aux == CLOSED <==> r is Closed,
        (SCS <= aux < RETRY) <==> r is Scs,
        r matches LookFrame::Scs(s) ==> s.in_scs == (aux >= SCS + 2),
        r matches LookFrame::Scs(s) ==> scs::rs_bits(s.noteol, s.in_scs) == aux - SCS,
        r matches LookFrame::Retry { left } ==> left + RETRY == aux,
{
    // (A `match` with the range pattern `SCS..RETRY`.)
    if aux == OPEN {
        LookFrame::Open
    } else if aux == CLOSED {
        LookFrame::Closed
    } else if SCS <= aux && aux < RETRY {
        let x = aux - SCS;
        proof {
            assert(((x & 1) != 0) == (x == 1 || x == 3)) by (bit_vector)
                requires
                    x < 4,
            ;
            assert(((x & 2) != 0) == (x >= 2)) by (bit_vector)
                requires
                    x < 4,
            ;
        }
        LookFrame::Scs(Subject { noteol: x & 1 != 0, in_scs: x & 2 != 0 })
    } else {
        LookFrame::Retry { left: aux - RETRY }
    }
}

/// A `LookStart` instruction's operands.
#[derive(Clone, Copy, Debug)]
struct Assertion {
    look: Look,
    /// Index of the `LookEnd`.
    end: usize,
    /// Where a false assertion condition goes.
    cond_no: Option<usize>,
}

impl Assertion {
    /// Atomic: the body's choices are discarded when it matches. Negative
    /// assertions and conditions always are; `(*scan_substring:)` is not
    /// (upstream's `OP_ASSERT_SCS` backtracks into its body).
    fn atomic(&self) -> (r: bool)
        ensures
            r == (self.look.atomic || self.look.negated || self.cond_no is Some),
    {
        self.look.atomic || self.look.negated || self.cond_no.is_some()
    }
}

/// The `LookStart` at `pc` is an assertion condition the state model
/// runs (VS-look-cond, `spec::look_c_at`), opaque so that the contracts
/// that name it cost nothing where it is not revealed.
#[verifier::opaque]
pub(crate) open spec fn cond_at<U>(prog: Program<U>, pc: int) -> bool {
    super::spec::look_c_at(prog, pc)
}

/// `a` holds the operands of `i`, a `LookStart`.
spec fn is_assertion(a: Assertion, i: Inst) -> bool {
    match i {
        Inst::LookStart { look, end, cond_no } => a.look == look && a.end == end && match (a.cond_no, cond_no) {
            (Some(x), Some(y)) => x == y,
            (None, None) => true,
            _ => false,
        },
        _ => false,
    }
}

/// The case options of a caseless reference (`caseless.then(..)`).
fn case_of<U>(m: &Machine<'_, '_, U>, caseless: bool) -> (r: Option<unicode::CaseOpts>)
    ensures
        r is None <==> !caseless,
        caseless ==> r == Some(unicode::CaseOpts::spec_from_extra(m.prog.extra_options)),
{
    if caseless {
        Some(unicode::CaseOpts::of(m.prog))
    } else {
        None
    }
}

/// Runs an assertion, atomic-group or backreference instruction.
#[verifier::spinoff_prover]
pub(crate) fn step<U: CodeUnit>(m: &mut Machine<'_, '_, U>, inst: Inst) -> (r: Result<Step, i32>)
    requires
        old(m).window(),
        old(m).step_ready(inst),
    ensures
        r is Ok ==> final(m).step_rr(old(m)),
        !(inst is LookStart) ==> (r is Ok ==> final(m).step_from(old(m))),
        r matches Ok(s) ==> final(m).step_wt(old(m), inst, s),
        (inst is Backref || inst is BackrefList || inst is BackrefCaseless) ==> ref_done(old(m), final(m), r, inst),
        inst is LookEnd && no_open_look(old(m).stack_seq()) ==> (r matches Err(e) && !limit_code(e)),
        // VS-group: a `LookEnd` over the frames of groups the state model
        // runs, or (VS-look-cond) an assertion condition's.
        inst is LookEnd && frames_g(*old(m).prog, old(m).stack_seq()) && (old(m).covered() || !super::spec_scs::nc_prog(
            *old(m).prog,
        )) ==> look_end_g(old(m), final(m), r),
        // VS-group: an atomic group's start and end, and what they charge.
        inst is AtomicStart ==> (r is Ok ==> atomic_started(old(m), final(m), r)) && final(m).push_charged(old(m), r),
        inst is AtomicEnd ==> (r is Ok ==> atomic_ended(old(m), final(m), r)) && (r matches Err(e) ==> !limit_code(e)) && (r is Ok
            ==> *final(m).budget == *old(m).budget && final(m).pushed == old(m).pushed && final(m).state.stack@.len()
            <= old(m).state.stack@.len() && final(m).core_need() <= old(m).core_need()),
{
    proof {
        if old(m).covered() {
            lemma_wt_closed(old(m).prog);
        }
    }
    // The witness's moves are read where a step proves its own (VS-look-cond:
    // a lookaround's start and end prove theirs in `look_start` and
    // `look_end`).
    match inst {
        Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefCaseless { .. } | Inst::BackrefListCaseless { .. } => {
            proof {
                reveal(super::witness::frame_wt);
                reveal(super::witness::edge);
                reveal(super::witness::stack_wt);
                reveal(Machine::step_wt);
            }
            ref_step(m, inst)
        },
        Inst::AtomicStart => atomic_start_step(m),
        Inst::AtomicEnd => atomic_end_step(m),
        Inst::LookStart { look, end, cond_no } => {
            let a = Assertion { look, end: idx(end)?, cond_no: opt_idx(cond_no)? };
            look_start(m, &a)
        },
        Inst::LookEnd => {
            let ghost m0 = *m;
            let r = look_end(m, false);
            proof {
                // VS-look-cond: what `look_end` ensures, as it is.
                assert(frames_g(*m0.prog, m0.stack_seq()) && (m0.covered() || !super::spec_scs::nc_prog(*m0.prog)) ==> look_end_g(&m0, &*m, r));
            }
            r
        },
        _ => Err(INTERNAL),
    }
}


/// [`step`]'s `AtomicStart`, on a prover of its own (#417: `step`'s
/// arms together went over its limit once `Machine` grew).
#[verifier::spinoff_prover]
fn atomic_start_step<U: CodeUnit>(m: &mut Machine<'_, '_, U>) -> (r: Result<Step, i32>)
    requires
        old(m).window(),
        old(m).step_ready(Inst::AtomicStart),
    ensures
        r is Ok ==> final(m).step_rr(old(m)),
        r is Ok ==> final(m).step_from(old(m)),
        r matches Ok(s) ==> final(m).step_wt(old(m), Inst::AtomicStart, s),
        r is Ok ==> atomic_started(old(m), final(m), r),
        final(m).push_charged(old(m), r),
{
    proof {
        if old(m).covered() {
            lemma_wt_closed(old(m).prog);
        }
        reveal(super::witness::frame_wt);
        reveal(super::witness::edge);
        reveal(super::witness::stack_wt);
        reveal(Machine::step_wt);
    }
    let ghost m0 = *m;
    m.push_group(GroupKind::Atomic, m.pc, m.pos, 0)?;
    proof {
        reveal(atomic_started);
        assert(m.config().regs =~= m0.config().regs);
        assert(m.config().slots =~= m0.config().slots);
    }
    Ok(Step::Next)
}

/// [`step`]'s `AtomicEnd`, on a prover of its own, as
/// [`atomic_start_step`].
#[verifier::spinoff_prover]
fn atomic_end_step<U: CodeUnit>(m: &mut Machine<'_, '_, U>) -> (r: Result<Step, i32>)
    requires
        old(m).window(),
        old(m).step_ready(Inst::AtomicEnd),
    ensures
        r is Ok ==> final(m).step_rr(old(m)),
        r is Ok ==> final(m).step_from(old(m)),
        r matches Ok(s) ==> final(m).step_wt(old(m), Inst::AtomicEnd, s),
        r is Ok ==> atomic_ended(old(m), final(m), r),
        r matches Err(e) ==> !limit_code(e),
        r is Ok ==> *final(m).budget == *old(m).budget && final(m).pushed == old(m).pushed && final(m).state.stack@.len()
            <= old(m).state.stack@.len() && final(m).core_need() <= old(m).core_need(),
{
    let ghost m0 = *m;
    let (i, _) = find_open(m, GroupKind::Atomic)?;
    cut(m, i);
    proof {
        lemma_atomic_ended(&m0, &*m, i as int);
        lemma_atomic_end_wt(&m0, &*m, i as int);
    }
    Ok(Step::Next)
}

/// [`atomic_end_step`]'s witness: the stack cut below an atomic group's
/// frame keeps the witness invariant, on a prover of its own (#417).
#[verifier::spinoff_prover]
proof fn lemma_atomic_end_wt<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, len: int)
    requires
        a.window(),
        a.step_ready(Inst::AtomicEnd),
        !open_look(a.stack_seq()[len]) && !closed_look(a.stack_seq()[len]),
        alpha(a.stack_seq()) == alpha(a.stack_seq().subrange(0, len)),
        inl(a.prog, a.stack_seq()) == inl(a.prog, a.stack_seq().subrange(0, len)),
        0 <= len < a.state.stack@.len(),
        found_g(a.state.stack@, len, GroupKind::Atomic),
        b.state.open_look == a.state.open_look,
        b.state.stack@ == a.state.stack@.subrange(0, len),
        b.pos == a.pos,
        *b.budget == *a.budget,
        b.pushed == a.pushed,
        b.prog == a.prog,
        b.pc == a.pc,
        b.kept_window(a),
        b.heap_kept(a),
        b.state_kept(a),
        b.same_ext(a),
        b.core_need() <= a.core_need(),
    ensures
        b.step_wt(a, Inst::AtomicEnd, Step::Next),
{
    if a.covered() {
        lemma_wt_closed(a.prog);
    }
    reveal(super::witness::edge);
    reveal(Machine::step_wt);
}

/// [`step`]'s `AtomicEnd` from `a`, the frame `i` [`find_open`] found and
/// the stack cut to below it as `b`, ends as [`atomic_ended`] says (on a
/// prover of its own, VS-verbs: a verb's frame above it is passed over).
#[verifier::spinoff_prover]
proof fn lemma_atomic_ended<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, i: int)
    requires
        0 <= i < a.state.stack@.len(),
        found_g(a.state.stack@, i, GroupKind::Atomic),
        b.state.stack@ == a.state.stack@.subrange(0, i),
        b.state.trail@ == if b.state.stack@.len() == 0 {
            Seq::<Undo>::empty()
        } else {
            a.state.trail@
        },
        b.state_kept(a),
        b.same_ext(a),
        b.pos == a.pos,
        b.pc == a.pc,
        b.prog == a.prog,
        b.kept_window(a),
        b.true_end_extra == a.true_end_extra,
    ensures
        atomic_ended(a, b, Ok::<Step, i32>(Step::Next)),
{
    reveal(atomic_ended);
    reveal(top_group);
    reveal(found_g);
    assert(b.config().regs =~= a.config().regs);
    assert(b.config().slots =~= a.config().slots);
    if snap_frames(a.state.stack@) {
        assert(top_group(a.state.stack@, i, false));
    }
}

/// What [`ref_step`] ensures of a reference the state model covers, a
/// case-sensitive one (VS-ref) or a caseless one ([`ref_any`]: VS-ref-i,
/// VS-ref-iU): it steps as [`Machine::ref_stepped`] says and charges
/// nothing. Opaque, so that [`step`]'s other arms do not unfold it.
#[verifier::opaque]
pub(crate) open spec fn ref_done<U: CodeUnit>(a: &Machine<'_, '_, U>, b: &Machine<'_, '_, U>, r: Result<Step, i32>, inst: Inst) -> bool {
    ref_any(*a.prog, inst) ==> a.ref_stepped(b, r, inst) && b.quiet(a, r)
}

/// [`ref_done`], unfolded.
pub(crate) proof fn lemma_ref_done<U: CodeUnit>(a: &Machine<'_, '_, U>, b: &Machine<'_, '_, U>, r: Result<Step, i32>, inst: Inst)
    requires
        ref_done(a, b, r, inst),
    ensures
        ref_any(*a.prog, inst) ==> a.ref_stepped(b, r, inst) && b.quiet(a, r),
{
    reveal(ref_done);
}

/// The backreferences, caseless or not. A case-sensitive one, a caseless
/// one outside UTF and UCP mode, and a caseless one in them, steps as the state model's [`ref_next_c`] says
/// (VS-ref, VS-ref-i, VS-ref-iU) and charges nothing. Kept out of
/// [`step`], as when it had one arm per backreference (VS-look-cond).
#[inline(never)]
fn ref_step<U: CodeUnit>(m: &mut Machine<'_, '_, U>, inst: Inst) -> (r: Result<Step, i32>)
    requires
        old(m).window(),
    ensures
        r is Ok ==> final(m).same_run(old(m)),
        r matches Ok(s) ==> s is Fail || (s is Next && old(m).pos <= final(m).pos && final(m).pos <= old(m).whole@.len()),
        ref_done(old(m), final(m), r, inst),
{
    proof {
        reveal(Machine::ref_stepped);
        reveal(ref_done);
    }
    match inst {
        Inst::BackrefList { list, caseless } => {
            let group = first_set(m, list)?;
            let case = case_of(m, caseless);
            proof { super::spec_refc::lemma_ref_end_o_k(*m.prog, view_c(&*m), m.config(), group as int, caseless) }
            backref(m, group, case)
        },
        Inst::Backref { group, caseless } => {
            let case = case_of(m, caseless);
            proof { super::spec_refc::lemma_ref_end_o_k(*m.prog, view_c(&*m), m.config(), group as int, caseless) }
            backref(m, group, case)
        },
        Inst::BackrefCaseless { group, extra } => backref(m, group, Some(unicode::CaseOpts::from_extra(extra))),
        Inst::BackrefListCaseless { list, extra } => {
            let group = first_set(m, list)?;
            backref(m, group, Some(unicode::CaseOpts::from_extra(extra)))
        },
        _ => Err(INTERNAL),
    }
}

/// `LookStart`, called straight from the interpreter's loop: a lookahead
/// that [`simple_ahead`] decides in this step, a fixed-length lookbehind
/// that [`simple_behind`] does, or else [`look_start`].
#[inline(never)]
#[verifier::spinoff_prover]
pub(crate) fn look_start_step<U: CodeUnit>(m: &mut Machine<'_, '_, U>, inst: &Inst) -> (r: Result<Step, i32>)
    requires
        old(m).window(),
        old(m).step_ready(*inst),
    ensures
        r is Ok ==> final(m).step_rr(old(m)),
        r matches Ok(s) ==> final(m).step_wt(old(m), *inst, s),
        // VS-look: a one-step lookaround is decided in this step, as
        // `spec::look1_holds` says, and charges a step's worth.
        look1_on(old(m), *inst) ==> look1_stepped(old(m), final(m), r) && final(m).charged_np(old(m), r),
        // VS-group: a lookaround the state model runs as a group, through
        // its open frame.
        look_g_at(*old(m).prog, old(m).pc as int) && *inst == old(m).prog.insts@[old(m).pc as int] ==> (r is Ok
            ==> look_g_started(old(m), final(m), r)) && final(m).charged_np(old(m), r),
        // VS-look-cond: so does an assertion condition the state model
        // runs (behind [`cond_at`], so that callers that ask nothing of
        // one do not unfold it).
        cond_at(*old(m).prog, old(m).pc as int) && *inst == old(m).prog.insts@[old(m).pc as int] ==> (r is Ok
            ==> look_g_started(old(m), final(m), r)) && final(m).charged_np(old(m), r),
        // VS-napl: so does a non-atomic lookaround the state model runs, for
        // two steps' fuel.
        super::spec_napl::look_n_hid(*old(m).prog, old(m).pc as int) && *inst == old(m).prog.insts@[old(m).pc as int]
            ==> napl_started(old(m), final(m), r),
        // VS-scs: so does a scan_substring, for three steps' fuel.
        super::spec_scs::scs_hid(*old(m).prog, old(m).pc as int) && *inst == old(m).prog.insts@[old(m).pc as int]
            ==> scs::scs_started(old(m), final(m), r),
        // VS-vlb part 2: and a variable-length lookbehind, for two steps' fuel.
        super::spec_vlb::vlb_hid(*old(m).prog, old(m).pc as int) && *inst == old(m).prog.insts@[old(m).pc as int]
            ==> vlb::vlb_started(old(m), final(m), r),
    decreases 8nat,
{
    proof {
        reveal(napl_started);
        reveal(super::spec_napl::look_n_hid);
        reveal(super::spec_scs::scs_hid);
        reveal(scs::scs_started);
        // VS-vlb part 2.
        reveal(super::spec_vlb::vlb_hid);
        reveal(vlb::vlb_started);
        if old(m).covered() {
            lemma_wt_closed(old(m).prog);
        }
        reveal(Machine::step_wt);
        reveal(look1_stepped);
    }
    let ghost m0 = *m;
    let ghost on = look1_on(old(m), *inst);
    let ghost g = look_g_at(*old(m).prog, old(m).pc as int) && *inst == old(m).prog.insts@[old(m).pc as int];
    proof {
        reveal(cond_at);
    }
    // (`let &Inst::LookStart { look, end, cond_no } = inst else`.)
    let (look, end, cond_no) = match *inst {
        Inst::LookStart { look, end, cond_no } => (look, end, cond_no),
        _ => return Err(INTERNAL),
    };
    let end = idx(end)?;
    // (A let chain ending in `let Some(step) = simple_ahead(..)?`.)
    if look.kind == LookKind::Ahead && cond_no.is_none() && (look.atomic || look.negated) {
        if let Some(step) = simple_step(m, Ghost(*inst), look.negated, end, None)? {
            proof {
                // A lookaround of one local item is a one-step one.
                if g {
                    assert(look1_at(*m0.prog, m0.pc as int));
                }
            }
            return Ok(step);
        }
    }
    if let LookKind::Behind { min, max } = look.kind {
        if min == max && cond_no.is_none() && (look.atomic || look.negated)
            && m.partial == super::exec::PartialMode::Off
        {
            if let Some(step) = simple_step(m, Ghost(*inst), look.negated, end, Some(max))? {
                proof {
                    if g {
                        assert(look1_at(*m0.prog, m0.pc as int));
                    }
                }
                return Ok(step);
            }
        }
    }
    let ghost m1 = *m;
    let a = Assertion { look, end, cond_no: opt_idx(cond_no)? };
    let r = look_start(m, &a);
    proof {
        // Of a one-step lookaround only a lookbehind too near the floor
        // gets here, with the machine as it was.
        if on && r is Ok {
            lemma_look1_kept_chain(&m0, &m1, &*m);
        }
    }
    r
}

/// The one-step lookaround `inst` (`spec::look1_at`) stands at `m.pc`,
/// and `m` decides it in its step (VS-look): partial matching is off. A
/// `(*scan_substring:)` view may be in place (a lookahead since #2047, a
/// lookbehind since #2108).
pub(crate) open spec fn look1_on<'a, 's, U: CodeUnit>(m: &Machine<'a, 's, U>, inst: Inst) -> bool {
    &&& look1_at(*m.prog, m.pc as int)
    &&& inst == m.prog.insts@[m.pc as int]
    &&& m.partial == PartialMode::Off
}

/// [`look_start_step`]'s assertion when it is decided in this step:
/// by [`simple_ahead`] with no `behind`, by [`simple_behind`] over
/// `behind` units with one.
#[inline(always)]
#[verifier::spinoff_prover]
fn simple_step<U: CodeUnit>(m: &mut Machine<'_, '_, U>, Ghost(inst): Ghost<Inst>, negated: bool, end: usize, behind: Option<u32>) -> (r: Result<
    Option<Step>,
    i32,
>)
    requires
        old(m).window(),
        old(m).step_ready(inst),
        inst matches Inst::LookStart { end: e, .. } && e as int == end as int,
    ensures
        r matches Ok(Some(_)) ==> final(m).step_rr(old(m)),
        r matches Ok(Some(s)) ==> final(m).step_wt(old(m), inst, s),
        r matches Ok(None) ==> final(m).same_run(old(m)) && final(m).pos == old(m).pos,
        r matches Ok(None) ==> look1_kept(old(m), final(m)) && final(m).kept_charges(old(m)) && final(m).partial
            == old(m).partial,
        // VS-group: only a lookaround of one local item is decided here.
        r matches Ok(None) ==> *final(m) == *old(m),
        r matches Ok(Some(_)) ==> end == old(m).pc + 2 && old(m).pc + 1 < old(m).prog.insts@.len() && simple_body(
            old(m).prog.insts@[old(m).pc + 1],
        ),
        // VS-look: what `simple_ahead` and `simple_behind` decide.
        r matches Err(e) ==> old(m).limit_hit(e),
        r matches Ok(Some(s)) ==> final(m).step_charged_np(old(m)) && look1_kept(old(m), final(m)) && (s is Fail || s
            == Step::Goto((end + 1) as usize)),
        behind is None ==> (r matches Ok(Some(s)) ==> (s is Goto) == look1_answer(old(m), old(m).pos as int, negated)),
        behind is None && look1_shape(old(m), end) ==> !(r matches Ok(None)),
        behind is Some && !old(m).prog.utf ==> (r matches Ok(Some(s)) ==> (s is Goto) == look1_answer(
            old(m),
            old(m).pos - behind->Some_0,
            negated,
        ) && old(m).floor + behind->Some_0 <= old(m).pos),
        behind matches Some(len) && !old(m).prog.utf && look1_shape(old(m), end) && old(m).pos <= old(m).input.subject@.len()
            && old(m).floor + len <= old(m).pos ==> !(r matches Ok(None)),
        behind is Some && look1_shape(old(m), end) && (r matches Ok(None)) ==> old(m).pos <= old(m).input.subject@.len(),
        // VS-look-U: in UTF mode, as `simple_behind` says.
        behind is Some && old(m).prog.utf ==> (r matches Ok(Some(s)) ==> back_from(
            *old(m).prog,
            view_c(old(m)),
            old(m).pos as int,
            behind->Some_0 as int,
        ).1 == behind->Some_0 as int && (s is Goto) == ((local_item_spec(
            *old(m).prog,
            old(m).input.subject@,
            back_from(*old(m).prog, view_c(old(m)), old(m).pos as int, behind->Some_0 as int).0,
            old(m).prog.insts@[old(m).pc + 1],
        ) is Some) != negated)),
        behind is Some && old(m).prog.utf && look1_shape(old(m), end) && (r matches Ok(None)) ==> back_from(
            *old(m).prog,
            view_c(old(m)),
            old(m).pos as int,
            behind->Some_0 as int,
        ).1 < behind->Some_0 as int,
    decreases 7nat,
{
    proof {
        if old(m).covered() {
            lemma_wt_closed(old(m).prog);
        }
        reveal(super::witness::frame_wt);
        reveal(super::witness::edge);
        reveal(super::witness::stack_wt);
        reveal(Machine::step_wt);
    }
    let ghost m0 = *m;
    let out = match behind {
        None => simple_ahead(m, negated, end)?,
        Some(len) => simple_behind(m, negated, end, len)?,
    };
    proof {
        if let Some(step) = out {
            if m0.covered() {
                assert(!excluded(inst));
                assert(plain_look(inst));
                assert(m.looks() == m0.looks());
                if step is Goto {
                    assert(look_exit(m0.prog, m0.pc as int, end + 1));
                    assert(edge(m0.prog, m0.whole@, m0.pc as int, m0.pos as int, end + 1, m.pos as int));
                }
            }
        }
    }
    Ok(out)
}

/// Backtracking reached one of this module's group frames. On a prover
/// of its own (VS-look-cond): the module's shared query varied its cost.
#[verifier::spinoff_prover]
pub(crate) fn backtrack<U: CodeUnit>(m: &mut Machine<'_, '_, U>, frame: Frame) -> (r: Result<Backtrack, i32>)
    requires
        old(m).window(),
        old(m).pushable(frame),
    ensures
        r is Ok ==> final(m).no_gain_len(old(m)),
        uncharged(frame) ==> !(r matches Ok(Backtrack::Resume)),
        r matches Ok(b) ==> b is Continue || b is Resume,
        r matches Ok(Backtrack::Resume) ==> final(m).cur_wt(),
        // VS-group: an atomic group's frame goes on backtracking as it is,
        // and an open look frame as `look_backed` says.
        frame matches Frame::Group { kind: GroupKind::Atomic, .. } ==> r == Ok::<Backtrack, i32>(Backtrack::Continue)
            && *final(m) == *old(m),
        frame matches Frame::Group { kind: GroupKind::Look, pc, pos, aux, .. } ==> (aux == OPEN && r is Ok ==> look_backed(
            old(m),
            final(m),
            r,
            pc as int,
            pos as int,
        )),
        frame matches Frame::Group { kind: GroupKind::Look, aux, .. } ==> (aux == OPEN || scs_frame(aux) ==> (r matches Err(e) ==> !limit_code(e))),
        // VS-napl: a closed frame goes on backtracking as it is.
        frame matches Frame::Group { kind: GroupKind::Look, aux, .. } && aux == CLOSED ==> r == Ok::<Backtrack, i32>(
            Backtrack::Continue,
        ) && *final(m) == *old(m),
        // VS-scs: a restore frame puts back the view it holds.
        r is Ok ==> match frame {
            Frame::Group { kind: GroupKind::Look, pos, aux, .. } => scs_frame(aux) ==> r == Ok::<Backtrack, i32>(Backtrack::Continue)
                && scs::scs_restored(old(m), final(m), pos as int, aux),
            _ => true,
        },
        // VS-vlb part 2: a retry frame as `vlb::retried` says, outside UTF
        // mode.
        vlb::retry_backed(old(m), final(m), r, frame),
{
    proof {
        if old(m).covered() {
            lemma_wt_closed(old(m).prog);
        }
        reveal(super::witness::frame_wt);
        reveal(super::witness::edge);
        reveal(super::witness::stack_wt);
        reveal(vlb::retry_backed);
    }
    // (`let Frame::Group { kind, pc, pos, aux, .. } = frame else`.)
    let (kind, pc, pos, aux) = match frame {
        Frame::Group { kind, pc, pos, aux, .. } => (kind, pc, pos, aux),
        _ => return Err(INTERNAL),
    };
    match kind {
        // The group failed as a whole.
        GroupKind::Atomic => Ok(Backtrack::Continue),
        GroupKind::Look => match look_frame(aux) {
            // Back into a non-atomic assertion's body.
            LookFrame::Closed => Ok(Backtrack::Continue),
            LookFrame::Scs(subject) => {
                let ghost m0 = *m;
                restore_subject(m, pos, subject)?;
                proof {
                    scs::lemma_scs_restored(&m0, &*m, pos, aux, subject);
                }
                Ok(Backtrack::Continue)
            },
            LookFrame::Retry { left } => retry(m, pc, pos, left),
            LookFrame::Open => {
                let a = assertion(m, idx(pc)?)?;
                proof {
                    // VS-look-cond: a condition's "no" branch is its
                    // instruction's.
                    if let Inst::LookStart { cond_no: Some(t), .. } = m.prog.insts@[pc as int] {
                        assert(a.cond_no == Some(t as usize));
                    }
                }
                Ok(match verdict(m, &a, false, pos)? {
                    Some(target) => {
                        m.pc = target;
                        proof {
                            if m.covered() {
                                lemma_reach2_edge(m.prog, m.whole@, m.input.at as int, pc as int, pos as int, target as int, pos as int, m.looks());
                            }
                            // VS-look-cond: where a condition's failed body
                            // goes, its `LookEnd` inside the program.
                            if let Inst::LookStart { look, end, cond_no: Some(t) } = m.prog.insts@[pc as int] {
                                assert(a.look == look && a.end == end && a.cond_no == Some(t as usize));
                                if (end as int) < m.prog.insts@.len() {
                                    vstd::std_specs::vec::axiom_spec_len(&m.prog.insts);
                                    assert(target as int == if look.negated {
                                        end + 1
                                    } else {
                                        t as int
                                    });
                                }
                            }
                        }
                        Backtrack::Resume
                    },
                    None => {
                        proof {
                            if let Inst::LookStart { cond_no: Some(t), .. } = m.prog.insts@[pc as int] {
                                assert(a.cond_no == Some(t as usize));
                                assert(false);
                            }
                        }
                        Backtrack::Continue
                    },
                })
            },
        },
        GroupKind::Recurse | GroupKind::Verb => Err(INTERNAL),
    }
}

/// Ends the innermost open assertion: at its `LookEnd`, or with
/// `accept` set for `(*ACCEPT)` inside the body, which also skips the
/// lookbehind end-position check (#18).
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub(crate) fn look_end<U: CodeUnit>(m: &mut Machine<'_, '_, U>, accept: bool) -> (r: Result<Step, i32>)
    requires
        old(m).window(),
        old(m).cur_wt(),
        (old(m).pc as int) < old(m).prog.insts@.len(),
        if accept {
            is_accept(old(m).prog.insts@[old(m).pc as int])
        } else {
            old(m).prog.insts@[old(m).pc as int] is LookEnd
        },
    ensures
        r is Ok ==> final(m).step_from(old(m)),
        r matches Ok(s) ==> final(m).step_wt(old(m), old(m).prog.insts@[old(m).pc as int], s),
        // With no open assertion on the stack it is an internal error
        // (VS-look: a `LookEnd` no `LookStart` opened).
        no_open_look(old(m).stack_seq()) ==> (r matches Err(e) && !limit_code(e)),
        // VS-group: over the frames of groups the state model runs, it
        // ends the topmost lookaround as `look_ended` says, or
        // (VS-look-cond) an assertion condition as `cond_ended` says,
        // whose match start's put back may meet a limit (`look_end_g`),
        // or (VS-napl) a non-atomic lookaround as `napl_ended` says, in a
        // program the witness invariant covers.
        frames_g(*old(m).prog, old(m).stack_seq()) && !accept && (old(m).covered() || !super::spec_scs::nc_prog(*old(m).prog))
            ==> look_end_g(old(m), final(m), r),
        // VS-accept-b: and `(*ACCEPT)` ends it as `accept_ended` says,
        // its error no limit's or `hit_g`'s (`accept_end_g`, in parts), in
        // a program the witness invariant covers, or with no non-atomic
        // lookaround (VS-napl, VS-napl-acc).
        frames_g(*old(m).prog, old(m).stack_seq()) && accept && (old(m).covered() || !super::spec_scs::nc_prog(*old(m).prog))
            && r is Ok ==> accept_ended(old(m), final(m), r),
        frames_g(*old(m).prog, old(m).stack_seq()) && accept && (old(m).covered() || !super::spec_scs::nc_prog(*old(m).prog))
            ==> err_g(old(m), r),
{
    hide(super::exec::stack_at_floor);
    // The one-step lookarounds' body test (`look1_at`) is not cased on here.
    hide(look1_at);
    // Nor is the position-register table's match over every instruction.
    hide(super::verify::pos_regs_ok);
    proof {
        reveal(look_end_g);
        reveal(err_g);
    }
    proof {
        // (VS-napl: `witness::lemma_wt_closed` is left to the lemmas that
        // read the bodies, so that this context does not carry them.)
        reveal(Machine::step_wt);
    }
    let ghost m0 = *m;
    // VS-group (and VS-accept-b, with `accept` set).
    // VS-napl: and a non-atomic lookaround's, where the witness invariant
    // covers the program.
    // VS-napl-acc: and `(*ACCEPT)` in a non-atomic one's body.
    let ghost gg = frames_g(*m0.prog, m0.stack_seq()) && (m0.covered() || !super::spec_scs::nc_prog(*m0.prog));
    let (i, walked) = opened(m, accept)?;
    proof {
        // VS-scs: an `(*ACCEPT)` is in no scan_substring program.
        if accept {
            super::spec_scs::lemma_scs_not_at(*m0.prog, m0.pc as int);
        }
    }
    proof {
        if gg {
            lemma_frames_g_top(*m0.prog, m0.stack_seq(), i as int);
        }
    }
    proof {
        if no_open_look(m0.stack_seq()) {
            assert(!open_look(m0.stack_seq()[i as int]));
        }
    }
    // (`let Some(&Frame::Group { pc, pos: orig, trail, .. }) = .. else`.) The
    // frame is an open look frame (`find_open`, `open_non_atomic`: `open_at`),
    // whose `pos` is at or above the floor (SW2), so neither its kind nor its
    // `aux` is tested (T4a).
    let (pc, orig, trail) = match m.state.stack.get(i) {
        Some(&Frame::Group { pc, pos, trail, .. }) => (pc, pos, trail),
        _ => {
            proof {
                assert(false);
            }
            return Err(INTERNAL);
        },
    };
    let ghost s0 = m.state.stack@;
    proof {
        // The open frame's position is at or above the floor (SW2).
        lemma_frame_floor(&*m, i as int);
    }
    let ghost tr0 = m.state.trail@;
    let ghost sg = m.looks();
    proof {
        if m.covered() {
            lemma_look_end_wt(&*m, s0, tr0, m.state.open_look, i as int, pc, orig, trail);
        }
        assert(mark(s0[i as int]) == trail);
    }
    let start = idx(pc)?;
    let a = assertion(m, start)?;
    if !accept && a.end != m.pc {
        return Err(INTERNAL);
    }
    // A variable-length lookbehind body must end where the assertion
    // started. A fixed-length one is not checked, as upstream's
    // `OP_REVERSE` is not: a conditional group without a "no" branch
    // measures as its "yes" branch but may match nothing (#408).
    let variable = match a.look.kind {
        LookKind::Behind { min, max } => min != max,
        _ => false,
    };
    proof {
        if gg {
            reveal(gc_top);
            if n_top(*m0.prog, pc as int) { lemma_n_top(*m0.prog, pc as int); }
            if scs::s_top(*m0.prog, pc as int) { scs::lemma_s_top(*m0.prog, pc as int); }
        }
    }
    proof {
        // VS-vlb part 2: or a variable-length lookbehind, in a program with
        // no non-atomic lookaround, whose scan's count is what it charges
        // where its body ended elsewhere.
        assert(variable ==> (0 <= pc < m0.prog.insts@.len() && (m0.prog.insts@[pc as int] matches Inst::LookStart { look, .. } && (
        look.kind matches LookKind::Behind { min, max } && min != max))));
        vlb::lemma_vlb_end_pre(&m0, i as int, walked as int, pc as int, variable, gg);
    }
    if !accept && variable && m.pos != orig {
        charge(m, walked)?;
        proof {
            // VS-vlb part 2: as `vlb::vlb_ended` says.
            if gg {
                vlb::lemma_vlb_failed(&m0, &*m, i as int, walked as int);
            }
        }
        return Ok(Step::Fail);
    }
    let outer = if a.atomic() {
        None
    } else {
        Some(outer_open_look(m, trail)?)
    };
    let condition = a.cond_no.is_some();
    let ghost mb = *m;
    proof {
        if gg && gc_top(*m0.prog, pc as int) {
            // The lookaround is one the state model runs as a group: atomic
            // or negative, not a condition, of one length; or (VS-look-cond)
            // an assertion condition of one length, atomic.
            reveal(gc_top);
            assert(mb == m0);
            assert(outer is None);
            if look_g_at(*m0.prog, pc as int) {
                assert(!variable && (a.look.atomic || a.look.negated) && !condition);
            } else if super::spec_vlb::look_v_at(*m0.prog, pc as int) {
                // VS-vlb part 2: an atomic lookbehind, ended where it started.
                assert(a.look.atomic && !condition);
            } else {
                assert(!variable && condition);
            }
        }
    }
    if a.look.negated && !condition {
        // The assertion fails: whatever the body set (captures, \K,
        // marks) is discarded.
        discard(m, i, trail, matches!(a.look.kind, LookKind::ScanSubstring { .. }))?;
    } else {
        // Upstream copies the captures and the mark out of a condition
        // (positive or negative) whose body matched, but not the match
        // start, and out of an assertion ended by (*ACCEPT) the captures
        // and, unless it is a condition, the mark (design 4.3).
        put_back(m, trail, condition || accept, condition && accept)?;
    }
    let ghost md = *m;
    let scanned_end = m.input.subject.len();
    if matches!(a.look.kind, LookKind::ScanSubstring { .. }) {
        // (`i.checked_add(1).and_then(|j| m.state.stack.get(j))`, then
        // `let Some(&Frame::Group { kind: Look, pos: len, aux, .. }) =
        // restore else`.)
        let j = i.checked_add(1).ok_or(INTERNAL)?;
        let (len, aux) = match m.state.stack.get(j) {
            Some(&Frame::Group { kind: GroupKind::Look, pos, aux, .. }) => (pos, aux),
            _ => return Err(INTERNAL),
        };
        proof {
            // The restore frame's length is inside the attempt (SW1).
            lemma_frame_floor(&*m, j as int);
        }
        // (`let LookFrame::Scs(mut subject) = look_frame(aux) else`.)
        let mut subject = match look_frame(aux) {
            LookFrame::Scs(s) => s,
            _ => return Err(INTERNAL),
        };
        // Upstream's `OP_KET` puts back the subject's end but not
        // `PCRE2_NOTEOL`, which stays cleared until backtracking passes
        // back over the assertion (the restore frame above); `(*ACCEPT)`
        // puts it back (#153, design 4.3).
        if !accept {
            subject.noteol = false;
        }
        restore_subject(m, len, subject)?;
        proof {
            // VS-scs: the outer view put back from the restore frame above
            // the open frame, the body's writes kept (`put_back` changed
            // nothing).
            if !accept && !condition && !a.look.negated {
                assert(md == m0);
                assert(scs::scs_put_back(&m0, &*m, i as int));
            }
        }
    }
    proof {
        if m.covered() {
            if let Some(o) = outer {
                // `open` saved the innermost open non-atomic lookaround
                // below this one after its frame.
                lemma_log_at(m.prog, m.state.stack@, m.state.trail@, m.state.open_look, i as int);
                lemma_rewind_read(m.state.open_look, m.state.trail@, trail as int, o);
                assert(o == inl(m.prog, s0.subrange(0, i as int)));
            } else {
                lemma_alpha_push(m.prog, s0.subrange(0, i as int), s0[i as int]);
                lemma_sub_push(s0, i as int);
                assert(m.state.open_look == inl(m.prog, s0.subrange(0, i as int)));
            }
        }
    }
    let ghost mu = *m;
    // Upstream's frame return records the body's end as used (for the
    // recursion loop check), but a scan_substring's end is no return:
    // its `OP_KET` puts the subject back and goes on (#2078).
    if !matches!(a.look.kind, LookKind::ScanSubstring { .. }) {
        m.note_used(m.pos);
    }
    let ghost mn = *m;
    // (*ACCEPT) leaves even a non-atomic body without its choices, as
    // upstream's `OP_ASSERT_NA` does when the body returns `MATCH_ACCEPT`.
    if a.atomic() || accept {
        // VS-napl: on a prover of its own, from what the steps so far
        // say.
        return split::close_atomic(m, &a, i, orig, outer, Ghost(accept), Ghost(m0), Ghost(md), Ghost(mu), Ghost(pc), Ghost(trail), Ghost(gg));
    }
    // VS-napl: a non-atomic lookaround the state model runs, which
    // `open_look` named, so the scan walked no frame.
    proof {
        // Every other lookaround the state model runs is atomic.
        if gg && !n_top(*m0.prog, pc as int) && !scs::s_top(*m0.prog, pc as int) {
            reveal(gc_top);
            assert(false);
        }
        if gg && (n_top(*m0.prog, pc as int) || scs::s_top(*m0.prog, pc as int)) {
            assert(start == pc as usize);
            reveal(opened_n);
            assert(walked == 0);
        }
    }
    // VS-napl: on a prover of its own (#1825), as the atomic exit is.
    split::close_non_atomic(m, &a, i, orig, outer, start, walked, scanned_end, Ghost(m0), Ghost(mu), Ghost(pc), Ghost(trail), Ghost(gg))
}


/// What [`opened`] says of a non-atomic lookaround's `LookEnd` (VS-napl):
/// over the frames `assert::frames_g` names, in a program the witness
/// invariant covers, it finds the frame through `open_look`, walking no
/// frame. Opaque, so that [`look_end`]'s other paths do not carry it.
#[verifier::opaque]
pub(crate) open spec fn opened_n<U: CodeUnit>(m: &Machine<'_, '_, U>, accept: bool, r: Result<(usize, usize), i32>) -> bool {
    frames_g(*m.prog, m.stack_seq()) && m.covered() && !accept ==> (r matches Ok((i, w)) ==> ((n_top(
        *m.prog,
        opener(m.stack_seq()[i as int]).0,
    ) || scs::s_top(*m.prog, opener(m.stack_seq()[i as int]).0)) && body_end(m.prog.insts@[opener(m.stack_seq()[i as int]).0]) == m.pc ==> w == 0))
}
/// A frame of a machine's stack is at the machine's floor
/// (`exec::stack_at_floor`, SW1, SW2): what [`look_end`] reads of its
/// open frame and its restore frame, so that it does not carry the whole
/// stack's quantifier (VS-napl).
proof fn lemma_frame_floor<'a, 's, U: CodeUnit>(m: &Machine<'a, 's, U>, i: int)
    requires
        m.window(),
        0 <= i < m.stack_seq().len(),
    ensures
        super::exec::frame_at_floor(m.prog, m.stack_seq()[i], m.floor, m.whole@.len() as int, m.attempt_end()),
{
}

/// The innermost open assertion's frame, for a `LookEnd` at `m.pc` (or
/// `(*ACCEPT)` with `accept` set), and how many frames a scan for it
/// walked: `open_look`'s, when it names this assertion, else the scan's.
fn opened<U: CodeUnit>(m: &Machine<'_, '_, U>, accept: bool) -> (r: Result<(usize, usize), i32>)
    requires
        m.window(),
        m.cur_wt(),
        (m.pc as int) < m.prog.insts@.len(),
    ensures
        r matches Ok((i, _)) ==> i < m.stack_seq().len() && open_look(m.stack_seq()[i as int]),
        r matches Ok((i, _)) ==> (m.covered() ==> m.looks() == alpha(m.stack_seq().subrange(0, i as int)).push(
            opener(m.stack_seq()[i as int]),
        ) && inl(m.prog, m.stack_seq()) == inl(m.prog, m.stack_seq().subrange(0, i + 1))),
        r matches Err(e) ==> e == INTERNAL,
        // VS-group: over the frames of groups the state model runs, a
        // `LookEnd`'s is the topmost lookaround's frame, and (VS-accept-b)
        // so is `(*ACCEPT)`'s.
        frames_g(*m.prog, m.stack_seq()) && (m.covered() || !super::spec_scs::nc_prog(*m.prog)) ==> (r matches Ok((i, _))
            ==> top_group(m.stack_seq(), i as int, true)),
        // VS-napl: a non-atomic lookaround's `LookEnd` finds its frame
        // through `open_look`, walking no frame, in a program the witness
        // invariant covers
        // (`opened_n`).
        opened_n(m, accept, r),
        // VS-vlb part 2: with no non-atomic lookaround and no
        // scan_substring (`spec_scs::nc_prog`), the scan's, which counts
        // the frames above the one found that are no look frame.
        frames_g(*m.prog, m.stack_seq()) && !super::spec_scs::nc_prog(*m.prog) ==> (r matches Ok((i, w)) ==> ((forall|j: int|
            i < j < m.stack_seq().len() ==> !closed_look(#[trigger] m.stack_seq()[j])) ==> w as int == vlb::walked_at(
            m.stack_seq(),
            i as int,
        ))),
{
    proof {
        reveal(opened_n);
    }
    // A non-atomic assertion's end finds its open frame through
    // `open_look`, so keeping its body's frames costs nothing; others scan
    // (design 4.3).
    let known = if accept {
        None
    } else {
        open_non_atomic(m)?
    };
    match known {
        Some(i) => {
            proof {
                if m.covered() {
                    // `open_look` names the innermost open non-atomic
                    // lookaround (`settled`), and at its `LookEnd` it is the
                    // innermost open one.
                    let s0 = m.state.stack@;
                    let sg = m.looks();
                    super::exec::lemma_vec_len(&m.state.stack);
                    lemma_inl_alpha(m.prog, s0, i as int);
                    let jj = alpha(s0.subrange(0, i as int)).len() as int;
                    assert(sg.subrange(0, jj + 1)[jj] == sg[jj]);
                    lemma_wt_closed(m.prog);
                    lemma_reach2_nested(m.prog, m.whole@, m.input.at as int, m.pc as int, m.pos as int, sg);
                    lemma_innermost_end(m.prog, m.pc as int, sg, jj);
                    assert(sg.subrange(0, jj + 1) =~= sg);
                    lemma_alpha_push(m.prog, s0.subrange(0, i as int), s0[i as int]);
                    assert(s0.subrange(0, i as int).push(s0[i as int]) =~= s0.subrange(0, i + 1));
                    // VS-napl: over the frames the state model snapshots,
                    // the innermost open lookaround's frame is that of the
                    // innermost open non-atomic one, which `open_look`
                    // names.
                    if frames_g(*m.prog, m.stack_seq()) {
                    lemma_frames_g_snap(*m.prog, s0);
                    super::spec_napl::lemma_fr_top_alpha(s0);
                    let t = super::spec_napl::fr_top(s0, true);
                    assert(sg.last() == opener(s0[i as int]));
                    assert(t >= 0);
                    assert(opener(s0[t]) == opener(s0[i as int]));
                    super::spec_napl::lemma_fr_top_inl(m.prog, s0);
                    super::spec_napl::lemma_fr_top(s0, true);
                    assert(t == i);
                    reveal(top_group);
                    assert(top_group(s0, i as int, true));
                    }
                }
            }
            Ok((i, 0))
        },
        None => {
            proof {
                if frames_g(*m.prog, m.stack_seq()) {
                    lemma_frames_g_snap(*m.prog, m.stack_seq());
                }
                reveal(found_g);
            }
            let r = find_open(m, GroupKind::Look);
            proof {
                if frames_g(*m.prog, m.stack_seq()) {
                    if let Ok((i, _)) = r {
                        reveal(found_g);
                        reveal(top_group);
                        lemma_frames_g_snap(*m.prog, m.stack_seq());
                        assert(top_group(m.stack_seq(), i as int, true));
                    }
                }
                // VS-napl: a scan finds no non-atomic lookaround's frame that
                // `open_look` would have named.
                if frames_g(*m.prog, m.stack_seq()) && m.covered() && !accept {
                    if let Ok((i, w)) = r {
                        let s0 = m.state.stack@;
                        if (n_top(*m.prog, opener(s0[i as int]).0) || scs::s_top(*m.prog, opener(s0[i as int]).0)) && body_end(
                            m.prog.insts@[opener(s0[i as int]).0],
                        ) == m.pc {
                            reveal(n_top);
                            reveal(scs::s_top);
                            reveal(found_g);
                            lemma_frames_g_snap(*m.prog, s0);
                            assert(super::spec_napl::fr_top(s0, true) == i);
                            super::spec_napl::lemma_fr_top_inl(m.prog, s0);
                            assert(m.state.open_look == Some(i));
                            assert(false);
                        }
                    }
                }
            }
            r
        },
    }
}

/// Discards what the body of the assertion whose open frame is at `i`,
/// marked at trail length `trail`, set. Its frames go first (the cut that
/// follows keeps the trail), so the trail is undone below every frame
/// left; a scan-substring one keeps its frames, whose restore frame is
/// read after.
fn discard<U: CodeUnit>(m: &mut Machine<'_, '_, U>, i: usize, trail: usize, scs: bool) -> (r: Result<(), i32>)
    requires
        old(m).window(),
        i < old(m).state.stack@.len(),
        mark(old(m).state.stack@[i as int]) == trail,
        old(m).covered() ==> !scs,
    ensures
        r is Ok ==> final(m).prog == old(m).prog && *final(m).budget == *old(m).budget && final(m).pushed
            == old(m).pushed && final(m).pc == old(m).pc && final(m).input == old(m).input && final(m).pos
            == old(m).pos && final(m).frames() <= old(m).frames(),
        r is Ok ==> final(m).state.stack@ == if scs {
            old(m).state.stack@
        } else {
            old(m).state.stack@.subrange(0, i as int)
        },
        r is Ok ==> final(m).kept_limits(old(m)),
        // The cut drops the open frame, which paid when it was pushed (WB1).
        r is Ok && !scs && !super::exec::uncharged(old(m).state.stack@[i as int]) ==> final(m).measure() < old(m).measure(),
        r is Ok ==> final(m).kept_window(old(m)) && final(m).heap_kept(old(m)),
        r is Ok ==> (old(m).covered() ==> final(m).state.stack@ == old(m).state.stack@.subrange(0, i as int)
            && final(m).state.open_look == inl(old(m).prog, old(m).state.stack@.subrange(0, i as int))),
        // VS-group: the state model's state undone to the mark, with no
        // limit error and no memory more.
        r matches Err(e) ==> !limit_code(e),
        r is Ok && !scs ==> discarded_g(old(m), final(m), trail as int),
{
    let ghost s0 = m.state.stack@;
    let ghost tr0 = m.state.trail@;
    let ghost c0 = m.state.open_look;
    proof {
        if m.covered() {
            lemma_log_at(m.prog, s0, tr0, c0, i as int);
        }
    }
    if !scs {
        m.cut_to(i);
        proof {
            if !super::exec::uncharged(s0[i as int]) {
                super::exec::lemma_charged_cut(s0, i as int);
            }
        }
    }
    proof {
        if m.covered() {
            assert(m.state.stack@ =~= s0.subrange(0, i as int));
            assert forall|k: int| 0 <= k < m.state.stack@.len() implies mark(#[trigger] m.state.stack@[k]) <= trail by {
                assert(m.state.stack@[k] == s0[k]);
            }
        }
    }
    let ghost mc = *m;
    proof {
        reveal(Machine::undone);
        reveal(discarded_g);
        if !scs {
            assert(mc.config() == old(m).config()) by {
                assert(mc.config().regs =~= old(m).config().regs);
                assert(mc.config().slots =~= old(m).config().slots);
            }
        }
    }
    m.undo_to(trail)
}

/// [`reclose`] for a `(*scan_substring:)` assertion: first a restore
/// frame, so backtracking into the body scans the group again (it ends
/// at `scanned_end`), then the closed frame, which is a match call as
/// upstream's `OP_KET` of `OP_ASSERT_SCS` is.
fn reclose_scs<U: CodeUnit>(
    m: &mut Machine<'_, '_, U>,
    start: usize,
    i: usize,
    scanned_end: usize,
    outer: Option<Option<usize>>,
) -> (r: Result<(), i32>)
    requires
        old(m).window(),
        i < old(m).state.stack@.len(),
        start < old(m).prog.insts@.len(),
        scanned_end <= old(m).attempt_end(),
        old(m).covered() ==> plain_look(old(m).prog.insts@[start as int]) && nonatomic_look(
            old(m).prog.insts@[start as int],
        ) && old(m).settled() && outer == Some(inl(old(m).prog, old(m).state.stack@.subrange(0, i as int))),
        // VS-napl-acc: the closed frame's span nests.
        old(m).covered() ==> super::spec_napl::spans_push(
            old(m).state.stack@,
            Frame::Group { kind: GroupKind::Look, pc: start as u32, pos: i, trail: 0, aux: CLOSED },
        ),
    ensures
        r is Ok ==> final(m).measure() < old(m).measure(),
        r is Ok ==> final(m).spent(old(m)) && final(m).credit() < old(m).credit() && final(m).pc == old(m).pc
            && final(m).input == old(m).input && final(m).pos == old(m).pos,
        r is Ok ==> (old(m).covered() ==> final(m).looks() == alpha(old(m).state.stack@.subrange(0, i as int))
            && final(m).settled()),
        // VS-scs: the two frames pushed over a state the state model reads
        // as it was; a limit error is one a step accounts for.
        r is Ok ==> scs::reclosed_scs(old(m), final(m), start, i, scanned_end),
        r matches Err(e) ==> (limit_code(e) ==> old(m).over(e, 1)),
{
    proof {
        if old(m).covered() {
            lemma_wt_closed(old(m).prog);
        }
        reveal(super::witness::frame_wt);
    }
    let inside = Subject { noteol: false, in_scs: true };
    let aux = SCS + inside.bits();
    let ghost before = *m;
    proof {
        vstd::std_specs::vec::axiom_spec_len(&m.state.trail);
    }
    let r1 = m.push_group_state(GroupKind::Look, start, scanned_end, aux);
    proof {
        // VS-scs: a limit error is one a step from `before` accounts for.
        if let Err(e) = r1 {
            if limit_code(e) {
                assert(before.over(e, 1)) by {
                    let w = vstd::layout::size_of::<Frame>() + 2 * vstd::layout::size_of::<Undo>();
                    assert(w * 2 == w + w) by (nonlinear_arith);
                }
            }
        }
    }
    r1?;
    let ghost g = Frame::Group { kind: GroupKind::Look, pc: start as u32, pos: scanned_end, trail: before.state.trail@.len() as usize, aux };
    proof {
        lemma_push_uncharged(before.state.stack@, start, scanned_end, before.state.trail@.len() as usize, aux);
        lemma_alpha_push(m.prog, before.state.stack@, g);
        assert(m.config().regs =~= before.config().regs);
        assert(m.config().slots =~= before.config().slots);
        if marks_sorted(before.state.stack@, before.state.trail@.len() as int) {
            lemma_snaps_push(before.state.stack@, before.state.trail@, before.config(), g);
            assert(lift_frame(g, before.config()) == super::spec_scs::restore_mark(before.config(), scanned_end as int, false, true));
        }
    }
    let ghost mid = *m;
    proof {
        vstd::std_specs::vec::axiom_spec_len(&m.state.trail);
        // VS-napl-acc: the restore frame below is no closed frame, so the
        // closed frame's span nests over it too.
        if before.covered() {
            reveal(super::spec_napl::spans_closed);
            let fc = Frame::Group { kind: GroupKind::Look, pc: start as u32, pos: i, trail: 0, aux: CLOSED };
            let s1 = before.state.stack@;
            assert(mid.state.stack@ == s1.push(g));
            assert forall|k: int| super::witness::closed_to(fc) < k < mid.state.stack@.len() && #[trigger] closed_look(mid.state.stack@[k])
                implies super::witness::closed_to(fc) < super::witness::closed_to(mid.state.stack@[k]) by {
                if k < s1.len() {
                    assert(mid.state.stack@[k] == s1[k]);
                } else {
                    assert(mid.state.stack@[k] == g);
                }
            }
            assert(mid.state.stack@[i as int] == s1[i as int]);
            reveal(super::spec_napl::spans_closed);
            assert(super::spec_napl::spans_push(mid.state.stack@, fc));
        }
    }
    let r2 = m.push_group(GroupKind::Look, start, i, CLOSED);
    proof {
        if let Err(e) = r2 {
            if limit_code(e) {
                assert(before.over(e, 1)) by {
                    let w = vstd::layout::size_of::<Frame>() + 2 * vstd::layout::size_of::<Undo>();
                    assert(w * 2 == w + w) by (nonlinear_arith);
                }
            }
        }
    }
    r2?;
    let ghost f = Frame::Group { kind: GroupKind::Look, pc: start as u32, pos: i, trail: mid.state.trail@.len() as usize, aux: CLOSED };
    proof {
        lemma_alpha_push(m.prog, mid.state.stack@, f);
        assert(mid.state.stack@.subrange(0, i as int) =~= before.state.stack@.subrange(0, i as int));
        assert(m.config().regs =~= mid.config().regs);
        assert(m.config().slots =~= mid.config().slots);
        if marks_sorted(before.state.stack@, before.state.trail@.len() as int) {
            lemma_snaps_push(mid.state.stack@, mid.state.trail@, mid.config(), f);
            assert(lift_frame(f, mid.config()) == super::spec_napl::closed_mark(before.config(), i as int));
        }
    }
    let ghost closed_inl = inl(m.prog, m.state.stack@);
    proof {
        if before.covered() {
            assert(closed_inl == inl(before.prog, before.state.stack@.subrange(0, i as int)));
            assert(m.looks() == alpha(before.state.stack@.subrange(0, i as int)));
        }
    }
    let ghost pushed2 = *m;
    // Written after the closed frame, so backtracking into the body makes
    // this assertion the innermost open one again.
    if let Some(outer) = outer {
        let r3 = m.set_open_look(outer);
        proof {
            if let Err(e) = r3 {
                if limit_code(e) {
                    assert(before.over(e, 1)) by {
                        let w = vstd::layout::size_of::<Frame>() + 2 * vstd::layout::size_of::<Undo>();
                        assert(w * 2 == w + w) by (nonlinear_arith);
                    }
                }
            }
        }
        r3?;
        proof {
            lemma_wrote_snaps(&pushed2, &*m);
            reveal(Machine::snaps_kept);
            reveal(Machine::wrote);
            assert(m.config().regs =~= pushed2.config().regs);
            assert(m.config().slots =~= pushed2.config().slots);
        }
    }
    proof {
        assert(m.within(&before, 2)) by {
            let w = vstd::layout::size_of::<Frame>() + 2 * vstd::layout::size_of::<Undo>();
            assert(w * 2 == w + w) by (nonlinear_arith);
        }
        assert(scs::reclosed_scs(&before, &*m, start, i, scanned_end));
    }
    Ok(())
}


/// What [`reclose`] does from `a` for the lookaround whose `LookStart` is
/// at `start` and whose open frame is at `i` (VS-napl): it pushes the
/// closed frame, which marks the trail and holds `i`, over a state the
/// state model reads as it was, with a frame and a trail entry more
/// memory; over frames whose marks are in order the state model reads the
/// stack as `a`'s with a closed marker pushed (`spec_napl::closed_mark`).
/// Opaque, so that [`look_end`]'s other paths do not carry it.
#[verifier::opaque]
pub(crate) open spec fn reclosed<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, start: usize, i: usize) -> bool {
    &&& b.state.stack@ == a.state.stack@.push(
        Frame::Group { kind: GroupKind::Look, pc: start as u32, pos: i, trail: a.state.trail@.len() as usize, aux: CLOSED },
    )
    &&& group_kept(a, b) && b.same_ext(a) && same_state(b.config(), a.config())
    &&& b.core_need() <= a.core_need() + vstd::layout::size_of::<Frame>() + vstd::layout::size_of::<Undo>()
    &&& marks_sorted(a.state.stack@, a.state.trail@.len() as int) ==> snaps(b.state.stack@, b.state.trail@, b.config()) == snaps(
        a.state.stack@,
        a.state.trail@,
        a.config(),
    ).push(super::spec_napl::closed_mark(a.config(), i as int)) && marks_sorted(b.state.stack@, b.state.trail@.len() as int)
}
/// Closes a non-atomic assertion whose open frame is at `i` and whose
/// `LookStart` is at `start`: pushes its closed frame, then puts back
/// `outer`, the innermost open non-atomic assertion below it, after the
/// closed frame, so backtracking into the body makes this assertion the
/// innermost open one again.
fn reclose<U: CodeUnit>(m: &mut Machine<'_, '_, U>, start: usize, i: usize, outer: Option<Option<usize>>) -> (r: Result<
    (),
    i32,
>)
    requires
        old(m).window(),
        i < old(m).state.stack@.len(),
        old(m).pushable(Frame::Group { kind: GroupKind::Look, pc: start as u32, pos: i, trail: 0, aux: CLOSED }),
        old(m).covered() ==> outer == Some(inl(old(m).prog, old(m).state.stack@.subrange(0, i as int))),
    ensures
        r is Ok ==> final(m).prog == old(m).prog && *final(m).budget == *old(m).budget && final(m).pushed
            == old(m).pushed && final(m).pc == old(m).pc && final(m).input == old(m).input && final(m).pos
            == old(m).pos && final(m).frames() == old(m).frames() && final(m).state.stack@.len() <= final(m).budget.spec_depth_limit(),
        r is Ok ==> final(m).kept_window(old(m)),
        final(m).heap_kept(old(m)),
        r is Ok ==> final(m).ends@ >= old(m).ends@ + 1,
        r is Ok ==> (old(m).covered() ==> final(m).looks() == alpha(old(m).state.stack@.subrange(0, i as int))
            && final(m).settled()),
        // VS-napl: the closed frame pushed over a state the state model
        // reads as it was (`reclosed`); a limit error is a step's.
        r is Ok ==> reclosed(old(m), final(m), start, i),
        r matches Err(e) ==> !limit_code(e) || old(m).limit_hit(e),
{
    proof {
        reveal(reclosed);
        if old(m).covered() {
            lemma_wt_closed(old(m).prog);
        }
        reveal(super::witness::frame_wt);
    }
    // Upstream's `OP_KET` of a non-atomic assertion goes on without a
    // `match()` call: the frame costs depth and heap only. Each time the
    // body ends again, backtracking has popped one of its frames, which
    // paid when it was pushed.
    let ghost before = *m;
    proof {
        vstd::std_specs::vec::axiom_spec_len(&m.state.trail);
    }
    m.push_group_state(GroupKind::Look, start, i, CLOSED)?;
    let ghost f = Frame::Group { kind: GroupKind::Look, pc: start as u32, pos: i, trail: before.state.trail@.len() as usize, aux: CLOSED };
    proof {
        lemma_push_uncharged(before.state.stack@, start, i, before.state.trail@.len() as usize, CLOSED);
        lemma_alpha_push(m.prog, before.state.stack@, f);
        assert(m.config().regs =~= before.config().regs);
        assert(m.config().slots =~= before.config().slots);
        if marks_sorted(before.state.stack@, before.state.trail@.len() as int) {
            lemma_snaps_push(before.state.stack@, before.state.trail@, before.config(), f);
            assert(lift_frame(f, before.config()) == super::spec_napl::closed_mark(before.config(), i as int));
        }
    }
    let ghost mid = *m;
    if let Some(outer) = outer {
        m.set_open_look(outer)?;
        proof {
            lemma_wrote_snaps(&mid, &*m);
            reveal(Machine::snaps_kept);
            reveal(Machine::wrote);
            assert(m.config().regs =~= mid.config().regs);
            assert(m.config().slots =~= mid.config().slots);
        }
    }
    // The position goes back to where the assertion started with no
    // match call: counted apart (WB1, `Machine::ends`).
    m.ends = Ghost(m.ends@ + 1);
    Ok(())
}

/// Ends an atomic assertion, or one `(*ACCEPT)` ends, whose open frame is
/// at `i`: drops the frames from it up, puts back the innermost open
/// non-atomic assertion (`outer`, for a non-atomic one) and moves back to
/// where the assertion started (`orig`), on past it if it holds.
fn close<U: CodeUnit>(
    m: &mut Machine<'_, '_, U>,
    a: &Assertion,
    i: usize,
    orig: usize,
    outer: Option<Option<usize>>,
) -> (r: Result<
    Option<usize>,
    i32,
>)
    requires
        old(m).window(),
        old(m).above_floor(orig),
        i <= old(m).state.stack@.len(),
    ensures
        // The cut drops the open frame, which paid when it was pushed (WB1).
        r is Ok && i < old(m).state.stack@.len() && !super::exec::uncharged(old(m).state.stack@[i as int]) ==> final(m).measure()
            < old(m).measure(),
        r is Ok ==> final(m).state.stack@ == old(m).state.stack@.subrange(0, i as int),
        r is Ok ==> final(m).pos == orig,
        r is Ok ==> final(m).pc == old(m).pc && final(m).prog == old(m).prog && *final(m).budget == *old(m).budget
            && final(m).pushed == old(m).pushed && final(m).frames() <= old(m).frames() && final(m).kept_window(old(m))
            && final(m).heap_kept(old(m)),
        r is Ok ==> final(m).state.open_look == match outer {
            Some(o) => o,
            None => old(m).state.open_look,
        },
        r matches Ok(Some(t)) ==> t == a.end + 1 || a.cond_no == Some(t),
        // VS-group: with no outer lookaround to put back, it keeps the
        // state model's state, and the trail goes with the last frame.
        outer is None ==> (r matches Err(e) ==> !limit_code(e)),
        r matches Ok(o) ==> o == if !a.look.negated {
            Some((a.end + 1) as usize)
        } else {
            a.cond_no
        },
        r is Ok && outer is None ==> closed_g(old(m), final(m)),
        // VS-napl-acc: with one, it keeps what the state model reads, the
        // outer one put back as a trailed write, whose memory a limit
        // error accounts for.
        r is Ok && outer is Some ==> super::spec_napl::closed_n(old(m), final(m)),
        outer is Some ==> (r matches Err(e) ==> e != codes::ERROR_MATCHLIMIT && e != codes::ERROR_DEPTHLIMIT && (e
            == codes::ERROR_HEAPLIMIT && old(m).budget.spec_heap_limit_bytes() < usize::MAX ==> super::exec::heap_reached(
            old(m).budget.spec_heap_limit_bytes() as int,
            old(m).core_need() + vstd::layout::size_of::<Undo>(),
        ))),
{
    let ghost s0 = m.state.stack@;
    let ghost m0 = *m;
    cut(m, i);
    proof {
        reveal(closed_g);
        if i < s0.len() && !super::exec::uncharged(s0[i as int]) {
            super::exec::lemma_charged_cut(s0, i as int);
        }
    }
    let ghost mc = *m;
    if let Some(outer) = outer {
        m.set_open_look(outer)?;
    }
    proof {
        // VS-napl-acc: the outer one put back keeps the snapshots.
        if outer is Some {
            lemma_close_n(&m0, &mc, &*m);
        }
    }
    verdict(m, a, true, orig)
}

/// [`close`]'s steps with an outer lookaround to put back (VS-napl-acc),
/// from `a`: `c` once cut, and `b` once the outer one is put back, a
/// trailed write.
proof fn lemma_close_n<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, c: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>)
    requires
        c.state_kept(a),
        c.same_ext(a),
        c.prog == a.prog && c.input == a.input && c.whole == a.whole && c.floor == a.floor && c.true_end_extra
            == a.true_end_extra && c.in_scs == a.in_scs,
        c.core_need() <= a.core_need(),
        c.state.trail@ == if c.state.stack@.len() == 0 {
            Seq::<Undo>::empty()
        } else {
            a.state.trail@
        },
        b.wrote(c),
        b.same_run_but_look(c),
        b.input == c.input,
        b.same_ext(c),
        b.write_charged(c, Ok::<(), i32>(())),
        b.state.slots@ == c.state.slots@ && b.state.regs@ == c.state.regs@ && b.state.start == c.state.start
            && b.in_scs == c.in_scs,
        b.state.mark == c.state.mark,
    ensures
        super::spec_napl::closed_n(a, b),
{
    lemma_wrote_snaps(c, b);
    reveal(Machine::snaps_kept);
    let s = b.state.stack@;
    assert(s == c.state.stack@) by {
        reveal(Machine::wrote);
    }
    assert(same_state(c.config(), a.config()));
    assert(same_state(b.config(), a.config()));
    if super::spec::marks_sorted(s, a.state.trail@.len() as int) {
        if s.len() == 0 {
            assert(snaps(s, b.state.trail@, a.config()) =~= snaps(s, a.state.trail@, a.config()));
            assert(super::spec::marks_sorted(s, b.state.trail@.len() as int));
        } else {
            assert(super::spec::marks_sorted(s, c.state.trail@.len() as int));
            lemma_snaps_state(s, b.state.trail@, b.config(), a.config());
            lemma_snaps_state(s, c.state.trail@, c.config(), a.config());
        }
    }
}

/// A closed or restore frame (`aux` 1 to 5) adds no charged frame.
proof fn lemma_push_uncharged(s: Seq<Frame>, pc: usize, pos: usize, trail: usize, aux: usize)
    requires
        1 <= aux < 6,
    ensures
        super::exec::charged(s.push(Frame::Group { kind: GroupKind::Look, pc: pc as u32, pos, trail, aux }))
            == super::exec::charged(s),
{
    super::exec::lemma_charged_push(s, Frame::Group { kind: GroupKind::Look, pc: pc as u32, pos, trail, aux });
}

/// What [`look_end`] does from `a` over the frames [`frames_g`] names
/// (VS-group, VS-look-cond): it ends the topmost lookaround as
/// [`look_ended`] says or an assertion condition as [`cond_ended`] says,
/// and its error is no limit's or one the condition's put back of its
/// match start met ([`hit_g`]). Opaque, so that [`step`] passes it on
/// as it is.
#[verifier::opaque]
pub(crate) open spec fn look_end_g<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Step, i32>) -> bool {
    // VS-vlb part 2: or a variable-length lookbehind (`vlb::vlb_ended`), whose
    // failure charges the frames its scan walked (`vlb::vlb_hit`).
    &&& r is Ok ==> look_ended(a, b, r) || cond_ended(a, b, r) || napl_ended(a, b, r) || scs::scs_ended(a, b, r) || vlb::vlb_ended(a, b, r)
    &&& r matches Err(e) ==> !limit_code(e) || hit_g(a, e) || scs::scs_hit(a, e) || vlb::vlb_hit(a, e)
}

/// `m.limit_hit(e)`, opaque (VS-look-cond): the limit an assertion
/// condition's `LookEnd` may meet putting back its match start, kept from
/// [`look_end`]'s other exits.
#[verifier::opaque]
pub(crate) open spec fn hit_g<'a, 's, U: CodeUnit>(m: &Machine<'a, 's, U>, e: i32) -> bool {
    m.limit_hit(e)
}

/// What [`put_back`] of the match start does from `a` (VS-look-cond):
/// the start is the trail entry's at `len`, written as a trailed write
/// that keeps the state model's snapshots, and nothing else the state
/// model reads changes; (VS-accept-b) with the mark put back too, a
/// second trailed write the state model does not read. Opaque, so that
/// [`look_end`]'s other paths do not carry it. (VS-mark-b) The mark is
/// the one the mark's entry after `len` recorded if `mark`, else `a`'s.
#[verifier::opaque]
pub(crate) open spec fn start_put<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, len: int, mark: bool) -> bool {
    &&& 0 <= len < a.state.trail@.len()
    &&& b.state.start as int == a.state.trail@[len]->Start_old as int
    &&& b.snaps_kept(a)
    &&& b.state.stack@ == a.state.stack@
    &&& b.state.slots@ == a.state.slots@
    &&& b.state.regs@ == a.state.regs@
    &&& *b.budget == *a.budget
    &&& b.pushed == a.pushed
    &&& b.core_need() <= a.core_need() + 2 * vstd::layout::size_of::<Undo>()
    // VS-napl-acc: with the start alone, one trail entry more.
    &&& !mark ==> b.core_need() <= a.core_need() + vstd::layout::size_of::<Undo>()
    &&& b.same_ext(a)
    &&& b.pc == a.pc
    &&& b.pos == a.pos
    &&& group_kept(a, b)
    &&& b.state.open_look == a.state.open_look
    &&& len + 1 < a.state.trail@.len() && a.state.trail@[len + 1] is Mark
    &&& b.state.mark == if mark {
        a.state.trail@[len + 1]->Mark_old
    } else {
        a.state.mark
    }
}

/// Puts back the match start (`start`) and the mark (`mark`) as they were
/// when the assertion whose open frame recorded trail length `len`
/// started, from the entries [`open`] recorded there; the other writes
/// made since stay. The puts are trailed, so backtracking past them undoes
/// them too.
fn put_back<U: CodeUnit>(m: &mut Machine<'_, '_, U>, len: usize, start: bool, mark: bool) -> (r: Result<(), i32>)
    requires
        old(m).window(),
    ensures
        r is Ok ==> final(m).same_run(old(m)),
        r is Ok ==> len + 1 < old(m).state.trail@.len() && old(m).state.trail@[len as int] is Start && old(
            m,
        ).state.trail@[len + 1] is Mark,
        r is Ok ==> old(m).state.trail@.len() <= final(m).state.trail@.len() && final(m).state.trail@.subrange(
            0,
            old(m).state.trail@.len() as int,
        ) == old(m).state.trail@,
        // VS-group: putting back nothing changes nothing.
        r matches Err(e) ==> !limit_code(e) || start || mark,
        r is Ok && !start && !mark ==> *final(m) == *old(m),
        // VS-look-cond: putting back the match start sets it to the
        // entry's, a trailed write that keeps the state model's snapshots;
        // a limit's error is one the write's memory accounts for.
        // VS-accept-b: so does putting back the mark with it, a second
        // trailed write.
        start ==> (r matches Err(e) ==> !limit_code(e) || hit_g(old(m), e)),
        r is Ok && start ==> start_put(old(m), final(m), len as int, mark),
{
    let ghost m0 = *m;
    proof {
        reveal(start_put);
        reveal(hit_g);
    }
    let trail = &m.state.trail;
    let at_mark = len.checked_add(1).ok_or(INTERNAL)?;
    // (`let (Some(&Undo::Start { .. }), Some(&Undo::Mark { .. })) = .. else`.)
    let (old_start, old_mark) = match (trail.get(len), trail.get(at_mark)) {
        (Some(&Undo::Start { old: s }), Some(&Undo::Mark { old: k })) => (s, k),
        _ => return Err(INTERNAL),
    };
    if start && m.state.start != old_start {
        m.set_start(old_start)?;
        proof {
            lemma_wrote_snaps(&m0, &*m);
        }
    } else {
        proof {
            reveal(Machine::snaps_kept);
        }
    }
    let ghost m1 = *m;
    if mark && m.state.mark != old_mark {
        m.set_mark(old_mark)?;
        proof {
            lemma_wrote_snaps(&m1, &*m);
            reveal(Machine::snaps_kept);
        }
    }
    Ok(())
}

/// Pushes the open frame of assertion `a` at `pc`, started at `orig`.
/// Unless it is a standalone negative assertion (whose body's writes are
/// all undone when it matches), the current match start and mark go on
/// the trail right after it, as no-op writes, for [`put_back`] to read.
fn open<U: CodeUnit>(m: &mut Machine<'_, '_, U>, a: &Assertion, pc: usize, orig: usize) -> (r: Result<(), i32>)
    requires
        old(m).window(),
        old(m).above_floor(orig),
        old(m).wt_frame(Frame::Group { kind: GroupKind::Look, pc: pc as u32, pos: orig, trail: 0, aux: OPEN }),
        pc < old(m).prog.insts@.len(),
        is_assertion(*a, old(m).prog.insts@[pc as int]),
    ensures
        r is Ok ==> final(m).spent(old(m)) && final(m).credit() < old(m).credit() && final(m).pc == old(m).pc,
        r is Ok ==> final(m).measure() < old(m).measure(),
        r is Ok ==> (old(m).covered() ==> final(m).settled()),
        r is Ok ==> final(m).looks() == old(m).looks().push((pc as int, orig as int)) && final(m).pos == old(m).pos,
        // VS-group: an atomic lookaround's open frame, which marks the
        // trail, read by the state model as its mark pushed; the puts
        // after it keep the state. What it charges is a step's.
        a.look.atomic || a.look.negated || a.cond_no is Some ==> (r is Ok ==> look_opened(old(m), final(m), pc as int, orig as int)),
        a.look.atomic || a.look.negated || a.cond_no is Some ==> final(m).charged(old(m), r),
        // VS-napl: a non-atomic one's too, with `open_look` set, a trailed write
        // the state model does not read; what it charges is two steps'.
        !(a.look.atomic || a.look.negated || a.cond_no is Some) ==> (r is Ok ==> look_opened(old(m), final(m), pc as int, orig as int)
            && final(m).within(old(m), 2)),
        !(a.look.atomic || a.look.negated || a.cond_no is Some) ==> (r matches Err(e) ==> (limit_code(e) ==> old(m).over(e, 1))),
{
    let ghost m0 = *m;
    let ghost s0 = m.state.stack@;
    proof {
        vstd::std_specs::vec::axiom_spec_len(&m.state.trail);
    }
    m.push_group(GroupKind::Look, pc, orig, OPEN)?;
    let ghost m1 = *m;
    let ghost f = Frame::Group { kind: GroupKind::Look, pc: pc as u32, pos: orig, trail: m0.state.trail@.len() as usize, aux: OPEN };
    proof {
        lemma_alpha_push(m.prog, s0, m.state.stack@.last());
        assert(m.state.stack@.drop_last() =~= s0);
        assert(m.config().regs =~= m0.config().regs);
        assert(m.config().slots =~= m0.config().slots);
        if marks_sorted(s0, m0.state.trail@.len() as int) {
            lemma_snaps_push(s0, m0.state.trail@, m0.config(), f);
        }
    }
    if !a.look.negated || a.cond_no.is_some() {
        let start = m.state.start;
        m.set_start(start)?;
        let ghost m2 = *m;
        proof {
            lemma_wrote_snaps(&m1, &m2);
        }
        let mark = m.state.mark;
        m.set_mark(mark)?;
        proof {
            lemma_wrote_snaps(&m2, &*m);
            assert(m.config().regs =~= m0.config().regs);
            assert(m.config().slots =~= m0.config().slots);
        }
    }
    proof {
        reveal(look_opened);
        reveal(Machine::snaps_kept);
    }
    let ghost m3 = *m;
    if !a.atomic() {
        // The third entry after the frame, which `look_end` reads back.
        let i = m.state.stack.len().checked_sub(1).ok_or(INTERNAL)?;
        m.set_open_look(Some(i))?;
        proof {
            lemma_wrote_snaps(&m3, &*m);
            reveal(Machine::snaps_kept);
            assert(m.config().regs =~= m3.config().regs);
            assert(m.config().slots =~= m3.config().slots);
        }
    }
    Ok(())
}

/// The innermost open non-atomic assertion, if the `LookEnd` at `m.pc` is
/// its end: the index of its open frame, without a scan.
fn open_non_atomic<U: CodeUnit>(m: &Machine<'_, '_, U>) -> (r: Result<Option<usize>, i32>)
    ensures
        r matches Ok(Some(i)) ==> i < m.stack_seq().len() && open_look(m.stack_seq()[i as int]) && m.open_look_of()
            == Some(i) && 0 <= opener(m.stack_seq()[i as int]).0 < m.prog.insts@.len() && nonatomic_look(
            m.prog.insts@[opener(m.stack_seq()[i as int]).0],
        ) && body_end(m.prog.insts@[opener(m.stack_seq()[i as int]).0]) == m.pc,
        r matches Ok(Some(i)) ==> open_at(m, i as int, GroupKind::Look),
        r matches Err(e) ==> e == INTERNAL,
        // VS-group: the lookarounds the state model runs as groups are
        // atomic.
        frames_g(*m.prog, m.stack_seq()) && !super::spec_scs::nc_prog(*m.prog) ==> !(r matches Ok(Some(_))),
        // VS-napl: it finds the frame `open_look` names whenever that is
        // an open non-atomic lookaround's this `LookEnd` ends.
        r matches Ok(None) ==> !(m.open_look_of() matches Some(j) && j < m.stack_seq().len() && open_look(
            m.stack_seq()[j as int],
        ) && 0 <= opener(m.stack_seq()[j as int]).0 < m.prog.insts@.len() && nonatomic_look(
            m.prog.insts@[opener(m.stack_seq()[j as int]).0],
        ) && body_end(m.prog.insts@[opener(m.stack_seq()[j as int]).0]) == m.pc),
{
    // (`let Some(i) = m.state.open_look else`.)
    let i = match m.state.open_look {
        Some(i) => i,
        None => return Ok(None),
    };
    // (`let Some(&Frame::Group { kind: Look, pc, aux: OPEN, .. }) = .. else`.)
    let pc = match m.state.stack.get(i) {
        Some(&Frame::Group { kind: GroupKind::Look, pc, aux: OPEN, .. }) => pc,
        _ => return Err(INTERNAL),
    };
    // Only a non-atomic assertion's open frame is ever recorded there.
    let a = assertion(m, idx(pc)?)?;
    proof {
        if frames_g(*m.prog, m.stack_seq()) {
            lemma_frames_g_at(*m.prog, m.stack_seq(), i as int);
        }
    }
    Ok(if a.end == m.pc && !a.atomic() {
        Some(i)
    } else {
        None
    })
}

/// The value [`MatchState::open_look`] had before the non-atomic
/// assertion whose open frame recorded trail length `len` started, from
/// the entry [`open`] wrote.
fn outer_open_look<U: CodeUnit>(m: &Machine<'_, '_, U>, len: usize) -> (r: Result<Option<usize>, i32>)
    ensures
        r matches Ok(o) ==> len + 2 < m.trail_seq().len() && m.trail_seq()[len + 2] == (Undo::OpenLook { old: o }),
        r matches Err(e) ==> e == INTERNAL,
{
    let at = len.checked_add(2).ok_or(INTERNAL)?;
    match m.state.trail.get(at) {
        Some(&Undo::OpenLook { old }) => Ok(old),
        _ => Err(INTERNAL),
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(12)]
fn look_start<U: CodeUnit>(m: &mut Machine<'_, '_, U>, a: &Assertion) -> (r: Result<Step, i32>)
    requires
        old(m).window(),
        (old(m).pc as int) < old(m).prog.insts@.len(),
        is_assertion(*a, old(m).prog.insts@[old(m).pc as int]),
        old(m).cur_wt(),
        old(m).covered() ==> !excluded(old(m).prog.insts@[old(m).pc as int]),
    ensures
        r is Ok ==> final(m).step_rr(old(m)),
        r matches Ok(s) ==> final(m).step_wt(old(m), old(m).prog.insts@[old(m).pc as int], s),
        // VS-look: a lookbehind of one length too near the floor
        // ([`look_behind`]).
        a.look.kind matches LookKind::Behind { min, max } && min == max && !old(m).prog.utf && old(m).pos
            <= old(m).input.subject@.len() && old(m).pos < old(m).floor + min && a.cond_no is None ==> look1_short(
            old(m),
            final(m),
            r,
            a.look.negated,
            a.end,
        ),
        // VS-look-U: in UTF mode, where the walk back stops short.
        a.look.kind matches LookKind::Behind { min, max } && min == max && old(m).prog.utf && old(m).pos
            <= old(m).input.subject@.len() && back_from(*old(m).prog, view_c(old(m)), old(m).pos as int, max as int).1
            < min && a.cond_no is None ==> look1_short(old(m), final(m), r, a.look.negated, a.end),
        // VS-group: a lookaround the state model runs as a group, and
        // (VS-look-cond) an assertion condition it runs.
        look_g_at(*old(m).prog, old(m).pc as int) || cond_at(*old(m).prog, old(m).pc as int) ==> (r is Ok ==> look_g_started(
            old(m),
            final(m),
            r,
        )) && final(m).charged_np(old(m), r),
        // VS-napl: a non-atomic lookaround the state model runs, for two
        // steps' fuel.
        super::spec_napl::look_n_at(*old(m).prog, old(m).pc as int) ==> napl_started(old(m), final(m), r),
        // VS-scs: a scan-substring assertion, for three steps' fuel.
        super::spec_scs::scs_at(*old(m).prog, old(m).pc as int) ==> scs::scs_started(old(m), final(m), r),
        // VS-vlb part 2: a variable-length lookbehind the state model runs.
        super::spec_vlb::look_v_at(*old(m).prog, old(m).pc as int) ==> vlb::vlb_started(old(m), final(m), r),
{
    proof {
        if old(m).covered() {
            lemma_wt_closed(old(m).prog);
        }
        reveal(Machine::step_wt);
        reveal(super::witness::frame_wt);
        reveal(super::witness::edge);
        reveal(super::witness::stack_wt);
        reveal(cond_at);
        reveal(napl_started);
        reveal(vlb::vlb_started);
        reveal(behind_ok);
    }
    let pc = m.pc;
    let orig = m.pos;
    match a.look.kind {
        LookKind::Ahead => {
            open(m, a, pc, orig)?;
            proof {
                reveal(look_g_started);
                reveal(napl_started);
            }
        },
        LookKind::Behind { min, max } => return look_behind(m, a, pc, orig, min, max),
        LookKind::ScanSubstring { list } => return scs::look_scan(m, a, pc, orig, list),
    }
    Ok(Step::Next)
}

/// [`look_start`] for a lookbehind: the walk back to where its body
/// starts. In a prover of its own, as is [`look_scan`].
#[verifier::spinoff_prover]
fn look_behind<U: CodeUnit>(m: &mut Machine<'_, '_, U>, a: &Assertion, pc: usize, orig: usize, min: u32, max: u32) -> (r: Result<Step, i32>)
    requires
        old(m).window(),
        (old(m).pc as int) < old(m).prog.insts@.len(),
        is_assertion(*a, old(m).prog.insts@[old(m).pc as int]),
        old(m).cur_wt(),
        old(m).covered() ==> !excluded(old(m).prog.insts@[old(m).pc as int]),
        pc == old(m).pc && orig == old(m).pos,
    ensures
        r is Ok ==> final(m).step_rr(old(m)),
        r matches Ok(s) ==> final(m).step_wt(old(m), old(m).prog.insts@[old(m).pc as int], s),
        // VS-look: too near the floor, outside UTF mode, the body cannot
        // match.
        min == max && !old(m).prog.utf && old(m).pos <= old(m).input.subject@.len() && old(m).pos < old(m).floor + min
            && a.cond_no is None ==> look1_short(old(m), final(m), r, a.look.negated, a.end),
        // VS-look-U: in UTF mode, where the walk back stops short.
        min == max && old(m).prog.utf && old(m).pos <= old(m).input.subject@.len() && back_from(
            *old(m).prog,
            view_c(old(m)),
            old(m).pos as int,
            max as int,
        ).1 < min && a.cond_no is None ==> look1_short(old(m), final(m), r, a.look.negated, a.end),
        // VS-group: a lookbehind of one length the state model runs as a
        // group, in UTF mode too (VS-lbu, VS-lbu-c, `spec_lbu::behind_ok`).
        // VS-look-cond: so does an assertion condition's, outside UTF mode
        // or of length zero.
        a.look.kind == (LookKind::Behind { min, max }) && min == max && (a.cond_no is None && (a.look.atomic
            || a.look.negated) || a.cond_no is Some && (!old(m).prog.utf || max == 0)) ==> (r is Ok ==> look_g_started(
            old(m),
            final(m),
            r,
        )) && final(m).charged_np(old(m), r),
        // VS-napl: a non-atomic one's, of one length, in UTF mode too
        // (N-lb-0, N-lb-w, #2402) (`napl_started`, its limit
        // error apart, so that only the exits that go on read it).
        a.look.kind == (LookKind::Behind { min, max }) && min == max && a.cond_no is None && !a.look.atomic
            && !a.look.negated ==> (r matches Err(e) ==> (limit_code(e) ==> old(m).over(e, 1))),
        a.look.kind == (LookKind::Behind { min, max }) && min == max && a.cond_no is None && !a.look.atomic
            && !a.look.negated && r is Ok ==> napl_started(old(m), final(m), r),
        // VS-vlb part 2: a variable-length one's, as `vlb::vlb_started` says.
        a.look.kind == (LookKind::Behind { min, max }) && super::spec_vlb::look_v_at(*old(m).prog, old(m).pc as int) ==> (r matches Err(
            e,
        ) ==> (limit_code(e) ==> old(m).over(e, 1))),
        a.look.kind == (LookKind::Behind { min, max }) && super::spec_vlb::look_v_at(*old(m).prog, old(m).pc as int) && r is Ok
            ==> vlb::vlb_started(old(m), final(m), r),
{
    hide(back_spec);
    let ghost m0 = *m;
    // The machine records how far back this looks once the step
    // is done (partial matching's leftmost inspected unit).
    let (start, chars) = step_back(m, orig, max)?;
    // The walk back reads the units it passed again; the frame pushed
    // below, or the charge, pays for them (WB1).
    m.reread = Ghost(m.reread@ + (orig - start) as nat);
    let ghost walked = *m;
    let ghost min0 = min;
    let min = idx(min)?;
    if chars < min {
        // VS-napl: on a prover of its own.
        return split::behind_short(m, a, orig, Ghost(start), Ghost(chars), Ghost(m0), Ghost(min0), Ghost(max));
    }
    proof {
        if m0.prog.utf && max == 0 {
            // VS-lbu: in UTF mode a zero-length one walks back nothing.
            super::spec_lbu::lemma_walk_zero(*m0.prog, view_c(&m0), orig as int, start as int, chars as int);
        }
        if m0.prog.utf && max > 0 {
            // VS-lbu-c: the walk back takes at most `max` characters.
            super::spec_lbu::lemma_walk_most(*m0.prog, view_c(&m0), orig as int, start as int, chars as int, max as int);
        }
    }
    // VS-napl: on a prover of its own.
    split::behind_open(m, a, pc, orig, start, chars, min, Ghost(m0), Ghost(min0), Ghost(max))
}

/// [`look_behind`]'s lookbehind of one length, too near the floor, as
/// [`look_g_started`] says (VS-group).
proof fn lemma_g_behind_short<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Step, i32>, negated: bool, end: usize)
    requires
        r is Ok,
        look1_short(a, b, r, negated, end),
        a.prog.insts@[a.pc as int] matches Inst::LookStart { look, end: e, cond_no } && cond_no is None && look.negated
            == negated && e as int == end as int && (look.kind matches LookKind::Behind { max, .. } && if a.prog.utf
            && max > 0 {
            // VS-lbu-c: in UTF mode, the walk back stopped short.
            back_from(*a.prog, view_c(a), a.pos as int, max as int).1 < max as int
        } else {
            a.pos - a.floor < max as int
        }),
    ensures
        look_g_started(a, b, r),
{
    reveal(look_g_started);
    reveal(super::spec_lbu::look_u_started);
}

/// [`lemma_g_behind_short`] for an assertion condition (VS-look-cond):
/// the verdict of a failed body, past the `LookEnd` (negative) or to the
/// "no" branch (positive), with the state kept.
proof fn lemma_c_behind_short<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Step, i32>)
    requires
        b.step_charged_np(a),
        look1_kept(a, b),
        a.prog.insts@[a.pc as int] matches Inst::LookStart { look, end, cond_no } && (cond_no matches Some(t) && r
            == Ok::<Step, i32>(
            Step::Goto(
                if look.negated {
                    (end + 1) as usize
                } else {
                    t as usize
                },
            ),
        )) && (look.kind matches LookKind::Behind { max, .. } && a.pos - a.floor < max as int),
        // VS-lbu-c: a condition's lookbehind is one outside UTF mode
        // (`spec::look_c_at`).
        !a.prog.utf,
    ensures
        look_g_started(a, b, r),
{
    reveal(look_g_started);
}

/// [`look_behind`]'s lookbehind of one length with room above the floor,
/// as [`look_g_started`] says (VS-group): `w` is `a` with the walk back
/// recorded, `o` it with the open frame pushed, and `b` it moved back by
/// the length.
proof fn lemma_g_behind_open<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, w: &Machine<'a, 's, U>, o: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, max: u32)
    requires
        a.prog.insts@[a.pc as int] matches Inst::LookStart { look, .. } && (look.kind matches LookKind::Behind { max: x, .. }
            && x == max),
        // VS-lbu-c: in UTF mode, the walk back took all `max` characters
        // and ended at `b.pos`.
        if a.prog.utf && max > 0 {
            back_from(*a.prog, view_c(a), a.pos as int, max as int) == (b.pos as int, max as int)
        } else {
            a.pos - a.floor >= max as int && b.pos == a.pos - max as int
        },
        look_opened(w, o, a.pc as int, a.pos as int),
        o.step_charged(w),
        *w.state == *a.state && w.pc == a.pc && w.pos == a.pos && *w.budget == *a.budget && w.pushed == a.pushed,
        group_kept(a, w),
        *b.state == *o.state && b.pc == o.pc && *b.budget == *o.budget && b.pushed == o.pushed,
        group_kept(o, b),
    ensures
        look_g_started(a, b, Ok::<Step, i32>(Step::Next)),
        b.charged_np(a, Ok::<Step, i32>(Step::Next)),
{
    reveal(look_g_started);
    reveal(super::spec_lbu::look_u_started);
    reveal(look_opened);
    assert(w.config() == a.config()) by {
        assert(w.config().regs =~= a.config().regs);
        assert(w.config().slots =~= a.config().slots);
    }
    assert(b.config() == moved(a.config(), a.pc as int, b.pos as int)) by {
        assert(b.config().regs =~= o.config().regs);
        assert(b.config().slots =~= o.config().slots);
    }
    lemma_snaps_state(b.state.stack@, b.state.trail@, b.config(), o.config());
}

/// [`lemma_g_behind_open`] for a non-atomic lookbehind (VS-napl), as
/// [`napl_started`] says: the open frame pushed within two steps' worth,
/// then back by the length.
proof fn lemma_n_behind_open<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, w: &Machine<'a, 's, U>, o: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, max: u32)
    requires
        a.prog.insts@[a.pc as int] matches Inst::LookStart { look, .. } && (look.kind matches LookKind::Behind { max: x, .. }
            && x == max),
        // N-lb-w (#2402): in UTF mode, the walk back took all `max`
        // characters and ended at `b.pos`.
        if a.prog.utf && max > 0 {
            back_from(*a.prog, view_c(a), a.pos as int, max as int) == (b.pos as int, max as int)
        } else {
            a.pos - a.floor >= max as int && b.pos == a.pos - max as int
        },
        look_opened(w, o, a.pc as int, a.pos as int),
        o.within(w, 2),
        *w.state == *a.state && w.pc == a.pc && w.pos == a.pos && *w.budget == *a.budget && w.pushed == a.pushed,
        group_kept(a, w),
        *b.state == *o.state && b.pc == o.pc && *b.budget == *o.budget && b.pushed == o.pushed,
        group_kept(o, b),
    ensures
        napl_started(a, b, Ok::<Step, i32>(Step::Next)),
{
    reveal(napl_started);
    reveal(super::spec_napl::napl_u_started);
    reveal(look_opened);
    assert(w.config() == a.config()) by {
        assert(w.config().regs =~= a.config().regs);
        assert(w.config().slots =~= a.config().slots);
    }
    assert(b.config() == moved(a.config(), a.pc as int, b.pos as int)) by {
        assert(b.config().regs =~= o.config().regs);
        assert(b.config().slots =~= o.config().slots);
    }
    lemma_snaps_state(b.state.stack@, b.state.trail@, b.config(), o.config());
    assert(w.core_need() == a.core_need());
    assert(b.core_need() == o.core_need());
}

/// [`look_behind`]'s verdict too near the floor, `t` as `verdict` gives
/// it for the assertion `asr` at `a.pc`, is a move of `A'` (WT1): `b` is
/// `a` with the stack, the position and the open lookarounds kept. In a
/// prover of its own, so that `look_behind` does not unfold the moves.
#[verifier::spinoff_prover]
proof fn lemma_behind_short_wt<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, asr: Assertion, t: Option<usize>)
    requires
        a.cur_wt(),
        (a.pc as int) < a.prog.insts@.len(),
        is_assertion(asr, a.prog.insts@[a.pc as int]),
        a.covered() ==> !excluded(a.prog.insts@[a.pc as int]),
        a.pos <= a.whole@.len(),
        t matches Some(x) ==> x == asr.end + 1 || asr.cond_no == Some(x),
        b.prog == a.prog && b.whole == a.whole && b.pc == a.pc && b.pos == a.pos,
        b.state.stack@ == a.state.stack@ && b.state.open_look == a.state.open_look,
    ensures
        b.step_wt(
            a,
            a.prog.insts@[a.pc as int],
            match t {
                Some(x) => Step::Goto(x),
                None => Step::Fail,
            },
        ),
{
    reveal(Machine::step_wt);
    reveal(edge);
}

/// The frames [`look_behind`] pushes justify what they resume (WT1): the
/// open frame at `a.pos` (`aux` [`OPEN`]), pushed onto `w`, which is `a`
/// with the walk back recorded; and the retry frame (`aux` at least
/// [`RETRY`]), pushed onto `w`, which is then `a` with the open frame
/// pushed.
#[verifier::spinoff_prover]
proof fn lemma_behind_frame_wt<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, w: &Machine<'a, 's, U>, pos: usize, aux: usize)
    requires
        a.cur_wt(),
        (a.pc as int) < a.prog.insts@.len(),
        a.prog.insts@[a.pc as int] is LookStart,
        a.covered() ==> !excluded(a.prog.insts@[a.pc as int]),
        a.pos <= a.whole@.len(),
        w.prog == a.prog && w.whole == a.whole && w.input.at == a.input.at && w.partial == a.partial,
        aux == OPEN || aux >= RETRY,
        aux == OPEN ==> pos == a.pos && w.looks() == a.looks() && w.state.open_look == a.state.open_look
            && w.state.stack@ == a.state.stack@,
        aux >= RETRY ==> w.looks() == a.looks().push((a.pc as int, a.pos as int)) && (a.covered() ==> w.settled()),
    ensures
        w.wt_frame(Frame::Group { kind: GroupKind::Look, pc: a.pc as u32, pos, trail: 0, aux }),
{
    if a.covered() {
        // Its body ends at a `u32` index past `a.pc`, so `a.pc` fits.
        lemma_wt_closed(a.prog);
        assert(a.pc < body_end(a.prog.insts@[a.pc as int]));
        assert(a.pc as u32 as int == a.pc);
        if aux >= RETRY {
            assert(w.looks().drop_last() =~= a.looks());
        }
    }
    reveal(frame_wt);
}

/// [`look_behind`] opening its lookaround from `a` and going on into the
/// body at `b.pos`, at or before `a.pos`, is a move of `A'` (WT1). In a
/// prover of its own, as is [`lemma_behind_short_wt`].
#[verifier::spinoff_prover]
proof fn lemma_behind_open_wt<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>)
    requires
        (a.pc as int) < a.prog.insts@.len(),
        a.prog.insts@[a.pc as int] is LookStart,
        a.covered() ==> !excluded(a.prog.insts@[a.pc as int]),
        a.pos <= a.whole@.len(),
        b.pos <= a.pos,
        b.prog == a.prog && b.whole == a.whole && b.pc == a.pc,
        b.looks() == a.looks().push((a.pc as int, a.pos as int)),
        a.covered() ==> b.settled(),
    ensures
        b.step_wt(a, a.prog.insts@[a.pc as int], Step::Next),
{
    reveal(Machine::step_wt);
}

/// `b` is `a` but for its position: what `m.pos = ..` leaves. Spelled out
/// field by field, which the caller of [`lemma_behind_open_rr`] shows at
/// little cost, where a struct update would cost it far more.
spec fn same_but_pos<'a, 's, U: CodeUnit>(b: &Machine<'a, 's, U>, a: &Machine<'a, 's, U>) -> bool {
    &&& b.prog == a.prog
    &&& b.class_low == a.class_low
    &&& b.class_runs == a.class_runs
    &&& b.rep_info == a.rep_info
    &&& b.pos_regs == a.pos_regs
    &&& b.input == a.input
    &&& b.whole == a.whole
    &&& b.true_end_extra == a.true_end_extra
    &&& b.in_scs == a.in_scs
    &&& b.floor == a.floor
    &&& b.partial == a.partial
    &&& b.empty_partial == a.empty_partial
    &&& b.hit_end == a.hit_end
    &&& b.stop == a.stop
    &&& b.start_used == a.start_used
    &&& b.last_used == a.last_used
    &&& b.state == a.state
    &&& b.budget == a.budget
    &&& b.heap_slack == a.heap_slack
    &&& b.callout == a.callout
    &&& b.pc == a.pc
    &&& b.pushed == a.pushed
    &&& b.plan == a.plan
    &&& b.memo == a.memo
    &&& b.work == a.work
    &&& b.ends == a.ends
    &&& b.reread == a.reread
}

/// `b` is `a` but for what it read again ([`Machine::reread`]), as
/// [`same_but_pos`] is for the position.
spec fn same_but_reread<'a, 's, U: CodeUnit>(b: &Machine<'a, 's, U>, a: &Machine<'a, 's, U>) -> bool {
    &&& b.prog == a.prog
    &&& b.class_low == a.class_low
    &&& b.class_runs == a.class_runs
    &&& b.rep_info == a.rep_info
    &&& b.pos_regs == a.pos_regs
    &&& b.input == a.input
    &&& b.whole == a.whole
    &&& b.true_end_extra == a.true_end_extra
    &&& b.in_scs == a.in_scs
    &&& b.floor == a.floor
    &&& b.partial == a.partial
    &&& b.empty_partial == a.empty_partial
    &&& b.hit_end == a.hit_end
    &&& b.stop == a.stop
    &&& b.start_used == a.start_used
    &&& b.last_used == a.last_used
    &&& b.state == a.state
    &&& b.budget == a.budget
    &&& b.heap_slack == a.heap_slack
    &&& b.callout == a.callout
    &&& b.pc == a.pc
    &&& b.pos == a.pos
    &&& b.pushed == a.pushed
    &&& b.plan == a.plan
    &&& b.memo == a.memo
    &&& b.work == a.work
    &&& b.ends == a.ends
}

/// [`look_behind`]'s verdict too near the floor is a step that read the
/// subject again ([`Machine::step_rr`]): `w` is `a` with the walk back
/// to `start` recorded in `reread`, `c` it charged one match call
/// (`charge`), and `b` the verdict (`verdict`), back at `a.pos`. In a
/// prover of its own, so that `look_behind` does not chain the windows.
#[verifier::spinoff_prover]
proof fn lemma_behind_short_rr<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    w: &Machine<'a, 's, U>,
    c: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    start: usize,
)
    requires
        a.window(),
        start <= a.pos,
        same_but_reread(w, a),
        w.reread@ == a.reread@ + (a.pos - start),
        c.prog == w.prog && c.budget.same_limits(w.budget) && c.kept_limits(w) && c.credit() < w.credit()
            && c.state.stack@ == w.state.stack@ && c.pc == w.pc && c.pushed == w.pushed && c.input == w.input
            && c.pos == w.pos,
        c.kept_window(w),
        b.same_run_any(c),
        b.pos == a.pos,
    ensures
        b.step_rr(a),
{
}

/// [`look_behind`] going on into the body is a step that read the
/// subject again ([`Machine::step_rr`]): `w` is `a` with the walk back
/// to `start` recorded in `reread`, `o` it with the open frame pushed
/// (`open`), `p` that or it with a retry frame pushed too
/// (`push_group`), and `b` it moved back to `start`. In a prover of its
/// own, as is [`lemma_behind_short_rr`].
#[verifier::spinoff_prover]
proof fn lemma_behind_open_rr<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    w: &Machine<'a, 's, U>,
    o: &Machine<'a, 's, U>,
    p: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    start: usize,
)
    requires
        a.window(),
        start <= a.pos,
        start == a.pos || a.floor <= start,
        same_but_reread(w, a),
        w.reread@ == a.reread@ + (a.pos - start),
        o.spent(w) && o.measure() < w.measure(),
        *p == *o || p.spent(o),
        same_but_pos(b, p),
        b.pos == start,
    ensures
        b.step_rr(a),
{
}

/// An atomic lookahead (not a condition) whose body is one character test
/// or literal run (`(?=@example)`, `(?!\d)`), with partial matching off,
/// decided in this step without pushing its open frame (design 4.3 "Hot
/// path"). `negated` and `end` (its `LookEnd`) are the `LookStart`'s at
/// `m.pc`. The budget is charged as for the frame and the trail entries
/// [`open`] would push, and the machine is left as the body, the
/// `LookEnd` and backtracking onto the open frame would leave it: the
/// same position, inspected range, `last_used`, callout flags and trail
/// length. `None` if the body is not of this form.
#[inline(always)]
fn simple_ahead<U: CodeUnit>(m: &mut Machine<'_, '_, U>, negated: bool, end: usize) -> (r: Result<Option<Step>, i32>)
    requires
        old(m).window(),
        old(m).covered() ==> old(m).settled(),
    ensures
        r matches Ok(Some(_)) ==> final(m).step_rr(old(m)),
        r matches Ok(Some(s)) ==> final(m).state.stack@ == old(m).state.stack@ && final(m).pc == old(m).pc
            && final(m).state.open_look == old(m).state.open_look
            && final(m).pos == old(m).pos && (s is Fail || s is Goto),
        r matches Ok(Some(Step::Goto(t))) ==> t == end + 1,
        r matches Ok(None) ==> final(m).same_run(old(m)) && final(m).pos == old(m).pos,
        r matches Ok(None) ==> look1_kept(old(m), final(m)) && final(m).kept_charges(old(m)) && final(m).partial
            == old(m).partial,
        // VS-group: it decides only a lookahead of one local item, and
        // otherwise leaves the machine as it was.
        r matches Ok(None) ==> *final(m) == *old(m),
        r matches Ok(Some(_)) ==> end == old(m).pc + 2 && old(m).pc + 1 < old(m).prog.insts@.len() && simple_body(
            old(m).prog.insts@[old(m).pc + 1],
        ),
        // VS-look: a one-step lookahead is decided here, as
        // `spec::look1_holds` says, keeping what the state model reads.
        look1_shape(old(m), end) ==> !(r matches Ok(None)),
        r matches Ok(Some(s)) ==> look1_kept(old(m), final(m)) && (s is Goto) == look1_answer(old(m), old(m).pos as int, negated),
        // What it charges is a step's (VS-look).
        r matches Err(e) ==> old(m).limit_hit(e),
        r matches Ok(Some(_)) ==> final(m).step_charged_np(old(m)),
    decreases 6nat,
{
    let ghost a = *m;
    proof {
        a.lemma_core_parts(a.state.stack@.len() as int, a.state.trail@.len() as int, a.state.ext@.len() as int, a.state.innermost@.len() as int);
        reveal(Machine::snaps_kept);
    }
    layouts();
    let orig = m.pos;
    let body_at = m.pc.checked_add(1).ok_or(INTERNAL)?;
    if end != body_at.saturating_add(1) {
        return Ok(None);
    }
    let body = m.prog.insts.get(body_at).ok_or(INTERNAL)?;
    if !m.simple_test(body) {
        return Ok(None);
    }
    proof {
        vstd::std_specs::vec::axiom_spec_len(&a.prog.insts);
        assert(end == a.pc + 2 && *body == a.prog.insts@[a.pc + 1]);
    }
    // `open` puts the match start and the mark on the trail after the
    // frame, except for a negative assertion.
    let marks: usize = if negated {
        0
    } else {
        2
    };
    // A charge past `usize::MAX` is over any limit (verus/theorems/HL1.md).
    let extra = match marks.checked_mul(size_of::<Undo>()) {
        Some(e) => e,
        None => return Err(codes::ERROR_HEAPLIMIT),
    };
    if extra > usize::MAX - size_of::<Frame>() {
        return Err(codes::ERROR_HEAPLIMIT);
    }
    m.charge_frame(extra)?;
    // The body reads at most the rest of the subject; the charge pays for
    // it (WB1).
    m.reread = Ghost(m.reread@ + (m.whole@.len() - orig) as nat);
    let ghost b = *m;
    let matched = m.run_simple(body)?;
    let ghost mid = *m;
    if matched {
        ahead_matched(m, marks)?;
    } else {
        // `Machine::backtrack` onto the open frame (which undoes the
        // trail entries `open` wrote).
        m.state.callout_flags |= callout::BACKTRACK;
        m.note_used(m.pos);
    }
    let ghost after = *m;
    // `verdict`: back where the assertion started, then on past the
    // `LookEnd` if it holds, else backtrack.
    m.pos = orig;
    proof {
        lemma_look1_left(&a, &b, &mid, &after, &*m);
    }
    Ok(Some(if matched != negated {
        Step::Goto(end.checked_add(1).ok_or(INTERNAL)?)
    } else {
        Step::Fail
    }))
}

/// [`simple_ahead`] for a lookbehind of one fixed length `len`: an atomic
/// or negative lookbehind, not a condition, whose body is one character
/// test or literal run, with partial matching off and no
/// `(*scan_substring:)` view. The body runs once, from `len` characters
/// back, and the assertion holds if it matches, wherever it ends: the frame
/// path's [`look_end`] checks the end only for a lookbehind of more than
/// one length (upstream's `OP_REVERSE` does not check it). The body ends
/// elsewhere only on invalid UTF under `PCRE2_NO_UTF_CHECK`, where a lead
/// unit counted back with its continuations may decode as a shorter
/// character. The budget and trail are as [`simple_ahead`] leaves them;
/// the units looked at behind count as inspected, as the frame path's step
/// back does. `None` if the body is not of this form or the subject is too
/// short (the frame path decides those).
#[inline(always)]
#[verifier::spinoff_prover]
fn simple_behind<U: CodeUnit>(m: &mut Machine<'_, '_, U>, negated: bool, end: usize, len: u32) -> (r: Result<Option<Step>, i32>)
    requires
        old(m).window(),
        old(m).covered() ==> old(m).settled(),
    ensures
        r matches Ok(Some(_)) ==> final(m).step_rr(old(m)),
        r matches Ok(Some(s)) ==> final(m).state.stack@ == old(m).state.stack@ && final(m).pc == old(m).pc
            && final(m).state.open_look == old(m).state.open_look
            && final(m).pos == old(m).pos && (s is Fail || s is Goto),
        r matches Ok(Some(Step::Goto(t))) ==> t == end + 1,
        r matches Ok(None) ==> final(m).same_run(old(m)) && final(m).pos == old(m).pos,
        r matches Ok(None) ==> look1_kept(old(m), final(m)) && final(m).kept_charges(old(m)) && final(m).partial
            == old(m).partial,
        // VS-group: it decides only a lookbehind of one local item, and
        // otherwise leaves the machine as it was.
        r matches Ok(None) ==> *final(m) == *old(m),
        r matches Ok(Some(_)) ==> end == old(m).pc + 2 && old(m).pc + 1 < old(m).prog.insts@.len() && simple_body(
            old(m).prog.insts@[old(m).pc + 1],
        ),
        // VS-look: outside UTF mode, a one-step lookbehind with `len` units
        // above the floor is decided here, its body run `len` units back.
        look1_shape(old(m), end) && !old(m).prog.utf && old(m).pos <= old(m).input.subject@.len()
            && old(m).floor + len <= old(m).pos ==> !(r matches Ok(None)),
        r matches Ok(Some(_)) ==> look1_kept(old(m), final(m)),
        r matches Ok(Some(s)) ==> (!old(m).prog.utf ==> (s is Goto) == look1_answer(old(m), old(m).pos - len, negated)
            && old(m).floor + len <= old(m).pos),
        r matches Err(e) ==> old(m).limit_hit(e),
        r matches Ok(Some(_)) ==> final(m).step_charged_np(old(m)),
        look1_shape(old(m), end) && (r matches Ok(None)) ==> old(m).pos <= old(m).input.subject@.len(),
        // VS-look-U: in UTF mode the body runs where the walk back of `len`
        // characters ends (`spec::back_from`); a walk that stops short
        // leaves the step to the frame path.
        r matches Ok(Some(s)) ==> (old(m).prog.utf ==> back_from(*old(m).prog, view_c(old(m)), old(m).pos as int, len as int).1
            == len as int && (s is Goto) == ((local_item_spec(
            *old(m).prog,
            old(m).input.subject@,
            back_from(*old(m).prog, view_c(old(m)), old(m).pos as int, len as int).0,
            old(m).prog.insts@[old(m).pc + 1],
        ) is Some) != negated)),
        look1_shape(old(m), end) && old(m).prog.utf && (r matches Ok(None)) ==> back_from(
            *old(m).prog,
            view_c(old(m)),
            old(m).pos as int,
            len as int,
        ).1 < len,
    decreases 6nat,
{
    let ghost a = *m;
    proof {
        a.lemma_core_parts(a.state.stack@.len() as int, a.state.trail@.len() as int, a.state.ext@.len() as int, a.state.innermost@.len() as int);
        reveal(Machine::snaps_kept);
    }
    layouts();
    let orig = m.pos;
    let body_at = m.pc.checked_add(1).ok_or(INTERNAL)?;
    if end != body_at.saturating_add(1) {
        return Ok(None);
    }
    let body = m.prog.insts.get(body_at).ok_or(INTERNAL)?;
    if !m.simple_test(body) {
        return Ok(None);
    }
    proof {
        vstd::std_specs::vec::axiom_spec_len(&a.prog.insts);
        assert(end == a.pc + 2 && *body == a.prog.insts@[a.pc + 1]);
    }
    let (start, chars) = step_back(m, orig, len)?;
    proof {
        if a.prog.utf {
            super::spec::lemma_back_short(
                a.input.subject@,
                if a.floor <= orig {
                    a.floor as int
                } else {
                    orig as int
                },
                orig as int,
                0,
                len as int,
                a.prog.compile_options & options::MATCH_INVALID_UTF != 0,
            );
            assert(chars <= len);
        }
    }
    if chars < idx(len)? {
        return Ok(None);
    }
    let marks: usize = if negated { 0 } else { 2 };
    let extra = match marks.checked_mul(size_of::<Undo>()) {
        Some(e) => e,
        None => return Err(codes::ERROR_HEAPLIMIT),
    };
    if extra > usize::MAX - size_of::<Frame>() {
        return Err(codes::ERROR_HEAPLIMIT);
    }
    m.charge_frame(extra)?;
    // The body reads at most the rest of the subject from where it starts;
    // the charge pays for it (WB1).
    m.reread = Ghost(m.reread@ + (m.whole@.len() - start) as nat);
    // The units behind count as inspected, as the frame path's step back.
    m.pos = start;
    m.note_moved();
    let ghost b = *m;
    proof {
        if !a.prog.utf {
            assert(orig <= a.input.subject@.len());
            assert(a.floor <= orig);
            assert(start == orig - len);
            assert(b.input == a.input && b.prog == a.prog && b.pc == a.pc);
            assert(*body == a.prog.insts@[a.pc + 1]);
        }
    }
    let ran = m.run_simple(body)?;
    let matched = ran;
    let ghost mid = *m;
    if matched {
        ahead_matched(m, marks)?;
    } else {
        m.state.callout_flags |= callout::BACKTRACK;
        m.note_used(m.pos);
    }
    let ghost after = *m;
    m.pos = orig;
    proof {
        lemma_look1_left(&a, &b, &mid, &after, &*m);
    }
    Ok(Some(if matched != negated {
        Step::Goto(end.checked_add(1).ok_or(INTERNAL)?)
    } else {
        Step::Fail
    }))
}

/// [`simple_ahead`]'s body matched (`look_end`): the body's end counts for
/// the recursion loop check; the cut leaves the trail entries `open`
/// wrote (`marks` of them), unless the stack is then empty, which drops
/// the trail. In a prover of its own.
#[verifier::spinoff_prover]
fn ahead_matched<U: CodeUnit>(m: &mut Machine<'_, '_, U>, marks: usize) -> (r: Result<(), i32>)
    requires
        old(m).window(),
        marks == 0 || marks == 2,
    ensures
        r is Ok ==> final(m).prog == old(m).prog && *final(m).budget == *old(m).budget && final(m).state.stack@
            == old(m).state.stack@ && final(m).pushed == old(m).pushed && final(m).pc == old(m).pc && final(m).pos
            == old(m).pos && final(m).input == old(m).input && final(m).state.open_look == old(m).state.open_look,
        r is Ok ==> final(m).kept_window(old(m)),
        final(m).heap_slack <= old(m).heap_slack,
        r is Ok ==> final(m).state.spec_heap_need() <= old(m).state.spec_heap_need() + marks * vstd::layout::size_of::<Undo>(),
        r is Ok ==> final(m).last_used == old(m).last_used && final(m).start_used == old(m).start_used,
        // The entries it leaves undo nothing (VS-look): the state model's
        // state and snapshots are as they were.
        r is Ok ==> look1_kept(old(m), final(m)),
        // Its only limit error is the heap's, with the two entries more
        // (VS-look).
        r matches Err(e) ==> e != codes::ERROR_MATCHLIMIT && e != codes::ERROR_DEPTHLIMIT,
        old(m).refusal_reached(r, 2 * vstd::layout::size_of::<Undo>() as int),
        r is Ok ==> final(m).core_need() <= old(m).core_need() + marks * vstd::layout::size_of::<Undo>(),
{
    let ghost a = *m;
    m.note_used(m.pos);
    let ghost b = *m;
    if m.state.stack.is_empty() {
        let ghost t = m.state.trail@.len() as int;
        m.state.trail.clear();
        proof {
            reveal(super::exec::elem_bytes);
            assert(0 <= t * vstd::layout::size_of::<Undo>()) by (nonlinear_arith)
                requires
                    t >= 0,
            ;
            lemma_log_empty(m.prog, m.state.stack@, m.state.trail@, m.state.open_look);
            reveal(Machine::snaps_kept);
            assert(snaps(m.state.stack@, m.state.trail@, m.config()) =~= snaps(a.state.stack@, a.state.trail@, a.config()));
        }
    } else if marks > 0 {
        let start = m.state.start;
        m.trail_charged(Undo::Start { old: start })?;
        let ghost t1 = m.state.trail@;
        let mark = m.state.mark;
        m.trail_charged(Undo::Mark { old: mark })?;
        proof {
            reveal(Machine::snaps_kept);
            if marks_sorted(a.state.stack@, a.state.trail@.len() as int) {
                lemma_snaps_record(a.state.stack@, a.state.trail@, a.config(), a.config(), Undo::Start { old: start });
                lemma_snaps_record(a.state.stack@, t1, a.config(), a.config(), Undo::Mark { old: mark });
                assert(m.config() == a.config());
            }
        }
    } else {
        proof {
            reveal(Machine::snaps_kept);
            assert(m.config() == a.config());
        }
    }
    Ok(())
}

/// What a one-step lookaround's step keeps of `a` (VS-look): the place,
/// the stack, the state the state model reads and its snapshots, and the
/// view.
pub(crate) open spec fn look1_kept<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>) -> bool {
    &&& b.snaps_kept(a)
    &&& b.config() == a.config()
    &&& b.same_ext(a)
    &&& b.state.stack@ == a.state.stack@
    &&& b.pc == a.pc
    &&& b.pos == a.pos
    &&& b.prog == a.prog
    &&& b.input == a.input
    &&& b.whole == a.whole
    &&& b.floor == a.floor
    &&& b.true_end_extra == a.true_end_extra
    &&& b.in_scs == a.in_scs
}

/// `look1_kept` chains.
proof fn lemma_look1_kept_chain<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, c: &Machine<'a, 's, U>)
    requires
        look1_kept(a, b),
        look1_kept(b, c),
    ensures
        look1_kept(a, c),
{
    reveal(Machine::snaps_kept);
}

/// The one-step lookaround at `m.pc` ends at `end`, its body is a local
/// item, and partial matching is off: [`simple_ahead`] and
/// [`simple_behind`] decide it (VS-look).
pub(crate) open spec fn look1_shape<'a, 's, U: CodeUnit>(m: &Machine<'a, 's, U>, end: usize) -> bool {
    &&& m.partial == PartialMode::Off
    &&& end == m.pc + 2
    &&& m.pc + 2 < m.prog.insts@.len()
    &&& simple_body(m.prog.insts@[m.pc + 1])
}

/// Whether the one-step lookaround at `m.pc` holds when its body, the
/// local item at `m.pc + 1`, runs from `at` (VS-look).
pub(crate) open spec fn look1_answer<'a, 's, U: CodeUnit>(m: &Machine<'a, 's, U>, at: int, negated: bool) -> bool {
    (local_item_spec(*m.prog, m.input.subject@, at, m.prog.insts@[m.pc + 1]) is Some) != negated
}

/// What [`look_start_step`] does for the one-step lookaround at `a.pc`
/// (VS-look, `spec::look1_at`), ending as `b` with `r`: on past its
/// `LookEnd` where `spec::look1_holds` says it holds, else a failure, at
/// the same place with what the state model reads kept.
#[verifier::opaque]
pub(crate) open spec fn look1_stepped<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Step, i32>) -> bool {
    r is Ok ==> look1_kept(a, b) && r == Ok::<Step, i32>(
        if look1_holds(*a.prog, view_c(a), a.pc as int, a.pos as int) {
            Step::Goto((a.pc + 3) as usize)
        } else {
            Step::Fail
        },
    )
}

/// [`look_behind`] for a lookbehind of one length with fewer units than
/// that above the floor (VS-look): one match call, then the verdict of a
/// body that did not match, on past `end` for a negative one, with what
/// the state model reads kept.
pub(crate) open spec fn look1_short<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    r: Result<Step, i32>,
    negated: bool,
    end: usize,
) -> bool {
    &&& r matches Err(e) ==> a.limit_hit(e)
    &&& r is Ok ==> b.step_charged_np(a) && look1_kept(a, b) && r == Ok::<Step, i32>(
        if negated {
            Step::Goto((end + 1) as usize)
        } else {
            Step::Fail
        },
    )
}

/// Every frame of `s` is one the state model snapshots (VS-group,
/// `spec::snap_mark`): a choice point, a repeat's frame, an atomic
/// group's frame or an open look frame.
pub(crate) open spec fn snap_frames(s: Seq<Frame>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> #[trigger] snap_mark(s[i]) is Some
}

/// Frame `i` of `s` is the topmost group's frame that a group's end does
/// not pass over (VS-group, `spec::frame_passed`): with `look` set, an
/// atomic group's is passed over; and (VS-napl) a closed frame skips its
/// lookaround's frames with it (`spec_napl::fr_top`), as [`find_open`]
/// does. Opaque, so that [`look_end`] does not unfold the scan
/// ([`lemma_top_group`]).
#[verifier::opaque]
pub(crate) open spec fn top_group(s: Seq<Frame>, i: int, look: bool) -> bool {
    &&& 0 <= i < s.len()
    &&& s[i] is Group
    &&& !frame_passed(s[i], look)
    &&& super::spec_napl::fr_top(s, look) == i
}

/// What [`top_group`] says.
pub(crate) proof fn lemma_top_group(s: Seq<Frame>, i: int, look: bool)
    requires
        top_group(s, i, look),
    ensures
        0 <= i < s.len(),
        s[i] is Group,
        !frame_passed(s[i], look),
        super::spec_napl::fr_top(s, look) == i,
{
    reveal(top_group);
}

/// The frames of a stack with no closed frame are found as before VS-napl:
/// every frame above `i` passed over gives [`top_group`].
pub(crate) proof fn lemma_top_group_is(s: Seq<Frame>, i: int, look: bool)
    requires
        0 <= i < s.len(),
        s[i] is Group,
        !frame_passed(s[i], look),
        !closed_look(s[i]),
        forall|j: int| i < j < s.len() ==> frame_passed(#[trigger] s[j], look),
    ensures
        top_group(s, i, look),
{
    reveal(top_group);
    super::spec_napl::lemma_fr_top_is(s, look, i);
}

/// What a group's step keeps of `a` (VS-group): the program, the input,
/// what else the view reads, and `in_scs`.
pub(crate) open spec fn group_kept<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>) -> bool {
    &&& b.prog == a.prog
    &&& b.input == a.input
    &&& b.whole == a.whole
    &&& b.floor == a.floor
    &&& b.true_end_extra == a.true_end_extra
    &&& b.in_scs == a.in_scs
}

/// What [`discard`] keeps of the state model's state from `a` (VS-group):
/// `b` is `a` undone to the trail mark `trail`, with no memory more.
/// Opaque, so that [`look_end`]'s other paths do not carry it.
#[verifier::opaque]
pub(crate) open spec fn discarded_g<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, trail: int) -> bool {
    &&& b.undone(a, trail)
    &&& b.core_need() <= a.core_need()
    &&& group_kept(a, b)
}

/// [`discard`] puts back the mark (VS-mark-b, part 2): where the entry at
/// the assertion's trail mark is a mark's, as when the body of a negative
/// assertion set one first, the mark after is the one it recorded, the
/// mark from before the assertion. The mark goes with the trail
/// ([`super::exec::Machine::undone`] reads the config's mark).
pub(crate) proof fn lemma_discarded_mark<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, trail: int)
    requires
        discarded_g(a, b, trail),
        0 <= trail < a.state.trail@.len(),
        a.state.trail@[trail] is Mark,
    ensures
        b.config().mark == super::spec::enc(a.trail_view()[trail]->Mark_old),
{
    reveal(discarded_g);
    reveal(super::exec::Machine::undone);
    super::spec::lemma_undo_spec_mark_at(a.config(), a.state.trail@, trail);
}

/// What [`close`] keeps of the state model's state from `a` with no outer
/// lookaround to put back (VS-group): the state, with no memory more, and
/// the trail goes with the last frame. Opaque, as [`discarded_g`] is.
#[verifier::opaque]
pub(crate) open spec fn closed_g<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>) -> bool {
    &&& b.state_kept(a)
    &&& group_kept(a, b)
    &&& b.same_ext(a)
    &&& b.core_need() <= a.core_need()
    &&& b.state.trail@ == if b.state.stack@.len() == 0 {
        Seq::<Undo>::empty()
    } else {
        a.state.trail@
    }
}

/// What an `AtomicStart` does from `a` (VS-group): it pushes an atomic
/// group's frame that marks the trail, and goes on at the same place with
/// the same state.
#[verifier::opaque]
pub(crate) open spec fn atomic_started<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Step, i32>) -> bool {
    r is Ok ==> {
        &&& r == Ok::<Step, i32>(Step::Next)
        &&& a.pc <= u32::MAX
        &&& group_kept(a, b)
        &&& b.config() == a.config()
        &&& b.same_ext(a)
        &&& b.state.trail@ == a.state.trail@
        &&& b.state.stack@ == a.state.stack@.push(
            Frame::Group { kind: GroupKind::Atomic, pc: a.pc as u32, pos: a.pos, trail: a.state.trail@.len() as usize, aux: 0 },
        )
    }
}

/// What an `AtomicEnd` does from `a` over frames the state model
/// snapshots (VS-group): it cuts the stack to below the topmost group's
/// frame, which is an atomic group's, and goes on at the same place with
/// the same state; the trail goes with the last frame.
#[verifier::opaque]
pub(crate) open spec fn atomic_ended<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Step, i32>) -> bool {
    r is Ok && snap_frames(a.state.stack@) ==> {
        &&& r == Ok::<Step, i32>(Step::Next)
        &&& group_kept(a, b)
        &&& b.config() == a.config()
        &&& b.same_ext(a)
        &&& exists|i: int|
            #[trigger] top_group(a.state.stack@, i, false) && (a.state.stack@[i] matches Frame::Group { kind, .. } && kind
                == GroupKind::Atomic) && b.state.stack@ == a.state.stack@.subrange(0, i)
        &&& b.state.trail@ == if b.state.stack@.len() == 0 {
            Seq::<Undo>::empty()
        } else {
            a.state.trail@
        }
    }
}

/// What [`open`] does from `a` for the lookaround at `pc` entered at
/// `orig` (VS-group): it pushes the open frame, marking the trail, at the
/// same instruction with the same state (a lookbehind's position then
/// moves back), and over frames whose marks are in order the state model
/// reads the stack as `a`'s with the frame's mark (`spec::lift_frame`)
/// pushed.
#[verifier::opaque]
pub(crate) open spec fn look_opened<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, pc: int, orig: int) -> bool {
    let f = Frame::Group { kind: GroupKind::Look, pc: pc as u32, pos: orig as usize, trail: a.state.trail@.len() as usize, aux: OPEN };
    &&& pc <= u32::MAX
    &&& group_kept(a, b)
    &&& b.same_ext(a)
    &&& b.config() == moved(a.config(), a.pc as int, b.pos as int)
    &&& b.state.stack@ == a.state.stack@.push(f)
    &&& marks_sorted(a.state.stack@, a.state.trail@.len() as int) ==> {
        &&& snaps(b.state.stack@, b.state.trail@, b.config()) == snaps(a.state.stack@, a.state.trail@, a.config()).push(
            lift_frame(f, a.config()),
        )
        &&& marks_sorted(b.state.stack@, b.state.trail@.len() as int)
    }
}

/// What the `LookStart` at `a.pc` of a lookaround the state model runs as
/// a group (`spec::look_g_at`) does from `a` (VS-group), as
/// `spec::group_step` says: it opens the lookaround ([`look_opened`]) and
/// goes on into its body, a lookbehind's moved back by its length; a
/// lookbehind with fewer units than that above the floor is decided at
/// once, as a body that did not match ([`look1_short`]).
#[verifier::opaque]
pub(crate) open spec fn look_g_started<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Step, i32>) -> bool {
    r is Ok ==> match a.prog.insts@[a.pc as int] {
        Inst::LookStart { look, end, cond_no } => match look.kind {
            // VS-lbu-c: in UTF mode, a walk back of characters (#1826).
            LookKind::Behind { max, .. } => if a.prog.utf && max > 0 {
                super::spec_lbu::look_u_started(a, b, r, max, look.negated, end)
            } else if a.pos - a.floor >= max as int {
                &&& r == Ok::<Step, i32>(Step::Next)
                &&& look_opened(a, b, a.pc as int, a.pos as int)
                &&& b.pos == a.pos - max as int
                &&& b.step_charged(a)
            } else {
                &&& b.step_charged_np(a)
                &&& look1_kept(a, b)
                &&& r == Ok::<Step, i32>(
                    match cond_no {
                        // VS-look-cond: an assertion condition goes where
                        // a failed body sends it (`spec::cond_target`).
                        Some(t) => Step::Goto(
                            if look.negated {
                                (end + 1) as usize
                            } else {
                                t as usize
                            },
                        ),
                        None => if look.negated {
                            Step::Goto((end + 1) as usize)
                        } else {
                            Step::Fail
                        },
                    },
                )
            },
            _ => {
                &&& r == Ok::<Step, i32>(Step::Next)
                &&& look_opened(a, b, a.pc as int, a.pos as int)
                &&& b.pos == a.pos
                &&& b.step_charged(a)
            },
        },
        _ => true,
    }
}

/// What the `LookStart` at `a.pc` of a non-atomic lookaround the state
/// model runs (VS-napl, `spec_napl::look_n_at`) does from `a`, as
/// `spec_napl::napl_step` says, for its two steps' fuel
/// (`spec_napl::napl_cost`): it opens the lookaround ([`look_opened`]),
/// within two steps' worth (`assert::open` puts three entries on the
/// trail), and goes on into its body, a lookbehind's moved back by its
/// length; a lookbehind with fewer units than that above the floor
/// fails at once, a step's worth. A limit error is one two steps account
/// for. Opaque, so that the other steps' proofs do not carry it.
#[verifier::opaque]
pub(crate) open spec fn napl_started<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Step, i32>) -> bool {
    &&& r matches Err(e) ==> (limit_code(e) ==> a.over(e, 1))
    &&& r is Ok ==> match a.prog.insts@[a.pc as int] {
        Inst::LookStart { look, .. } => match look.kind {
            LookKind::Behind { max, .. } => if a.prog.utf && max > 0 {
                super::spec_napl::napl_u_started(a, b, r, max)
            } else if a.pos - a.floor >= max as int {
                &&& r == Ok::<Step, i32>(Step::Next)
                &&& look_opened(a, b, a.pc as int, a.pos as int)
                &&& b.pos == a.pos - max as int
                &&& b.within(a, 2)
            } else {
                &&& b.step_charged_np(a)
                &&& look1_kept(a, b)
                &&& r == Ok::<Step, i32>(Step::Fail)
            },
            _ => {
                &&& r == Ok::<Step, i32>(Step::Next)
                &&& look_opened(a, b, a.pc as int, a.pos as int)
                &&& b.pos == a.pos
                &&& b.within(a, 2)
            },
        },
        _ => true,
    }
}

/// What [`backtrack`] does from `a` onto the open look frame of the
/// lookaround at `pc`, entered at `pos` (VS-group): its body failed, so
/// back at `pos` with the stack and state kept, a negative lookaround's
/// that is not a condition resumes past its `LookEnd`, and a positive
/// one's goes on backtracking.
pub(crate) open spec fn look_backed<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    r: Result<Backtrack, i32>,
    pc: int,
    pos: int,
) -> bool {
    &&& group_kept(a, b)
    &&& *b.state == *a.state
    &&& *b.budget == *a.budget
    &&& b.pushed == a.pushed
    &&& b.pos == pos
    &&& 0 <= pc < a.prog.insts@.len()
    &&& match a.prog.insts@[pc] {
        Inst::LookStart { look, end, cond_no } => match cond_no {
            None => if look.negated {
                r == Ok::<Backtrack, i32>(Backtrack::Resume) && b.pc == end + 1
            } else {
                r == Ok::<Backtrack, i32>(Backtrack::Continue)
            },
            // VS-look-cond: an assertion condition's failed body sends a
            // negative one past its `LookEnd` and a positive one to its
            // "no" branch (`spec::cond_target`).
            Some(t) => (end as int) < a.prog.insts@.len() ==> r == Ok::<Backtrack, i32>(Backtrack::Resume) && b.pc == if look.negated {
                end + 1
            } else {
                t as int
            },
        },
        _ => true,
    }
}

/// The frames of `s` are ones the state model snapshots ([`snap_frames`]),
/// and every group's frame is that of a group it runs (VS-group): an
/// atomic group's at its `AtomicStart`, or the open frame of a
/// `spec::look_g_at` lookaround or (VS-look-cond) a `spec::look_c_at`
/// condition (`spec::look_gc_at`), or (VS-verbs) the frame of an unnamed
/// verb (`spec::verb_kind`) or (VS-mark-b, part 2b) of a mark-setting
/// one (`spec::verb_kind_m`) or (VS-skipname, part 2) of a
/// `(*SKIP:NAME)`, active or inert (`verbs::verb_frame_ok`), or
/// (VS-recurse-b) a recursion's frame at a
/// recursion's instruction, which a group's end passes over.
#[verifier::opaque]
pub(crate) open spec fn frames_g<U>(prog: Program<U>, s: Seq<Frame>) -> bool {
    &&& snap_frames(s)
    &&& forall|i: int|
        0 <= i < s.len() ==> (#[trigger] s[i] matches Frame::Group { kind, pc, aux, .. } ==> (kind == GroupKind::Atomic && (pc as int)
            < prog.insts@.len() && prog.insts@[pc as int] is AtomicStart) || (kind == GroupKind::Look && ((aux == OPEN && look_gc_at(prog, pc as int)) || super::spec_napl::napl_frame(prog, pc as int, aux) || super::spec_scs::scs_frame_ok(prog, pc as int, aux)
                || super::spec_vlb::vlb_frame(prog, pc as int, aux)))
            || (kind == GroupKind::Verb && super::verbs::verb_frame_ok(prog, pc as int, aux)) || (kind == GroupKind::Recurse && (pc as int)
            < prog.insts@.len() && super::spec::recurse_inst(prog.insts@[pc as int])))
}

/// What a `LookEnd` at `a.pc` does from `a` over the frames [`frames_g`]
/// names (VS-group), as `spec::group_step` says: the topmost
/// lookaround's open frame `i`, the topmost group's frame an atomic
/// group's does not hide, is that of a `spec::look_g_at` lookaround this
/// `LookEnd` ends. The stack is cut to below it, back where it was
/// entered; a positive one goes on past the `LookEnd` with the state kept
/// (the trail goes with the last frame), a negative one fails with its
/// body's writes undone. It charges nothing.
#[verifier::opaque]
pub(crate) open spec fn look_ended<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Step, i32>) -> bool {
    r is Ok ==> exists|i: int|
        #[trigger] top_group(a.state.stack@, i, true) && match a.state.stack@[i] {
            Frame::Group { pc, pos, trail, .. } => {
                &&& look_g_at(*a.prog, pc as int)
                &&& a.prog.insts@[pc as int]->end == a.pc
                &&& group_kept(a, b)
                &&& b.same_ext(a)
                &&& b.pc == a.pc
                &&& b.pos == pos
                &&& b.state.stack@ == a.state.stack@.subrange(0, i)
                &&& b.step_charged(a)
                &&& if a.prog.insts@[pc as int]->look.negated {
                    &&& r == Ok::<Step, i32>(Step::Fail)
                    &&& same_state(b.config(), undo_spec(a.config(), a.state.trail@, trail as int))
                    &&& b.state.trail@ == if i == 0 {
                        Seq::<Undo>::empty()
                    } else {
                        cut_trail(a.state.trail@, trail as int)
                    }
                } else {
                    &&& r == Ok::<Step, i32>(Step::Goto((a.pc + 1) as usize))
                    &&& same_state(b.config(), a.config())
                    &&& b.state.trail@ == if i == 0 {
                        Seq::<Undo>::empty()
                    } else {
                        a.state.trail@
                    }
                }
            },
            _ => false,
        }
}

/// What a `LookEnd` at `a.pc` does from `a` over the frames [`frames_g`]
/// names when the topmost lookaround's open frame `i` is a
/// `spec::look_c_at` condition's that it ends (VS-look-cond), as
/// `spec::cond_step` says: the stack is cut to below the frame, back
/// where the condition was entered, and it goes on where a matched body
/// sends it (`spec::cond_target`), past the `LookEnd` (positive) or to
/// the "no" branch (negative). What the body set stays but the match
/// start, put back to the one the frame's trail entry recorded
/// ([`put_back`]); over frames whose marks are in order the state model
/// reads the stack below the frame as before.
#[verifier::opaque]
pub(crate) open spec fn cond_ended<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Step, i32>) -> bool {
    // VS-napl: a program with a condition has no closed frame.
    r is Ok ==> super::spec_napl::no_closed_frames(a.state.stack@) && exists|i: int|
        #[trigger] top_group(a.state.stack@, i, true) && match a.state.stack@[i] {
            Frame::Group { pc, pos, trail, .. } => {
                &&& look_c_at(*a.prog, pc as int)
                &&& a.prog.insts@[pc as int]->end == a.pc
                &&& group_kept(a, b)
                &&& b.same_ext(a)
                &&& b.pc == a.pc
                &&& b.pos == pos
                &&& b.state.stack@ == a.state.stack@.subrange(0, i)
                &&& b.step_charged(a)
                &&& r == Ok::<Step, i32>(Step::Goto(super::spec::cond_target(*a.prog, pc as int, !a.prog.insts@[pc as int]->look.negated) as usize))
                &&& (trail as int) < a.state.trail@.len()
                &&& a.state.trail@[trail as int] is Start
                &&& b.state.start as int == a.state.trail@[trail as int]->Start_old as int
                &&& b.state.slots@ == a.state.slots@
                &&& b.state.regs@ == a.state.regs@
                &&& b.state.mark == a.state.mark
                &&& marks_sorted(a.state.stack@, a.state.trail@.len() as int) ==> {
                    &&& snaps(b.state.stack@, b.state.trail@, b.config()) == snaps(
                        a.state.stack@.subrange(0, i),
                        a.state.trail@,
                        a.config(),
                    )
                    &&& marks_sorted(b.state.stack@, b.state.trail@.len() as int)
                }
            },
            _ => false,
        }
}

/// What a `LookEnd` at `a.pc` does from `a` over the frames [`frames_g`]
/// names when the topmost lookaround's open frame `i` is that of a
/// `spec_napl::look_n_at` lookaround it ends (VS-napl), as
/// `spec_napl::napl_step` says: the stack is kept with the closed frame
/// pushed over it, which marks the trail and holds `i`, and it goes on past
/// the `LookEnd` at the frame's position with the state kept; over frames
/// whose marks are in order the state model reads the stack as `a`'s with
/// a closed marker pushed (`spec_napl::closed_mark`).
#[verifier::opaque]
pub(crate) open spec fn napl_ended<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Step, i32>) -> bool {
    r is Ok ==> exists|i: int|
        #[trigger] top_group(a.state.stack@, i, true) && match a.state.stack@[i] {
            Frame::Group { pc, pos, .. } => {
                &&& super::spec_napl::look_n_at(*a.prog, pc as int)
                &&& a.prog.insts@[pc as int]->end == a.pc
                &&& group_kept(a, b)
                &&& b.same_ext(a)
                &&& b.pc == a.pc
                &&& b.pos == pos
                &&& b.state.stack@ == a.state.stack@.push(
                    Frame::Group { kind: GroupKind::Look, pc, pos: i as usize, trail: a.state.trail@.len() as usize, aux: CLOSED },
                )
                &&& b.step_charged(a)
                &&& r == Ok::<Step, i32>(Step::Goto((a.pc + 1) as usize))
                &&& same_state(b.config(), a.config())
                &&& marks_sorted(a.state.stack@, a.state.trail@.len() as int) ==> {
                    &&& snaps(b.state.stack@, b.state.trail@, b.config()) == snaps(
                        a.state.stack@,
                        a.state.trail@,
                        a.config(),
                    ).push(super::spec_napl::closed_mark(a.config(), i))
                    &&& marks_sorted(b.state.stack@, b.state.trail@.len() as int)
                }
            },
            _ => false,
        }
}

/// A prefix of a prefix of the same length is that prefix: what
/// [`look_end`] reads of a stack cut twice at the same frame, without
/// unfolding the cuts (VS-napl).
proof fn lemma_sub_sub<A>(s: Seq<A>, i: int)
    requires
        0 <= i <= s.len(),
    ensures
        s.subrange(0, i).subrange(0, i) == s.subrange(0, i),
{
    assert(s.subrange(0, i).subrange(0, i) =~= s.subrange(0, i));
}

/// A prefix and the next element are the longer prefix (VS-napl, as
/// [`lemma_sub_sub`]).
proof fn lemma_sub_push<A>(s: Seq<A>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        s.subrange(0, i).push(s[i]) == s.subrange(0, i + 1),
{
    assert(s.subrange(0, i).push(s[i]) =~= s.subrange(0, i + 1));
}

/// What the witness invariant says of the open lookaround's frame at `i`
/// that [`look_end`] ends (WT1): it is the innermost opener, and the
/// trail below its mark names the innermost non-atomic lookaround below
/// it. A lemma of its own, so that [`look_end`] does not carry
/// `frame_wt`'s body (VS-napl).
#[verifier::spinoff_prover]
proof fn lemma_look_end_wt<'a, 's, U: CodeUnit>(
    m: &Machine<'a, 's, U>,
    st: Seq<Frame>,
    tr: Seq<Undo>,
    ol: Option<usize>,
    i: int,
    pc: u32,
    orig: usize,
    trail: usize,
)
    requires
        st == m.state.stack@ && tr == m.state.trail@ && ol == m.state.open_look,
        m.window(),
        m.cur_wt(),
        m.covered(),
        0 <= i < m.state.stack@.len(),
        m.state.stack@[i] matches Frame::Group { pc: p, pos: o, trail: t, .. } && p == pc && o == orig && t == trail,
        open_look(m.state.stack@[i]),
        m.looks() == alpha(m.stack_seq().subrange(0, i)).push(opener(m.stack_seq()[i])),
    ensures
        super::witness::rewind(ol, tr, mark(st[i])) == inl(m.prog, st.subrange(0, i)),
        frame_wt(m.prog, m.whole@, m.input.at as int, st[i], alpha(st.subrange(0, i))),
        0 <= pc < m.prog.insts@.len() && plain_look(m.prog.insts@[pc as int]),
        alpha(st) == alpha(st.subrange(0, i)).push((pc as int, orig as int)),
        alpha(st).drop_last() =~= alpha(st.subrange(0, i)),
        mark(st[i]) == trail,
{
    let s0 = m.state.stack@;
    let sg = m.looks();
    lemma_log_at(m.prog, s0, m.state.trail@, m.state.open_look, i);
    lemma_stack_at(m.prog, m.whole@, m.input.at as int, s0, i);
    lemma_frame_wt(m.prog, m.whole@, m.input.at as int, s0[i], alpha(s0.subrange(0, i)));
    assert(frame_wt(m.prog, m.whole@, m.input.at as int, s0[i], alpha(s0.subrange(0, i))));
    assert(sg == alpha(s0.subrange(0, i)).push((pc as int, orig as int)));
    assert(sg.drop_last() =~= alpha(s0.subrange(0, i)));
    assert(mark(s0[i]) == trail);
}

/// [`look_end`]'s steps for a non-atomic lookaround (VS-napl), from `a`:
/// `n` once the end is recorded as inspected, `c` with nothing charged
/// (the frame came through `open_look`), `d` with the closed frame pushed
/// ([`reclose`]), and `b` back where the lookaround was entered, going on
/// past its `LookEnd`. The steps' facts are taken as their contracts give
/// them, so that [`look_end`] does not reason over them.
#[verifier::spinoff_prover]
proof fn lemma_napl_ended<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    n: &Machine<'a, 's, U>,
    c: &Machine<'a, 's, U>,
    d: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    i: int,
    pc: u32,
    orig: usize,
)
    requires
        top_group(a.state.stack@, i, true),
        a.state.stack@[i] matches Frame::Group { pc: p, pos: q, .. } && p == pc && q == orig,
        n_top(*a.prog, pc as int),
        a.prog.insts@[pc as int] matches Inst::LookStart { end, .. } && end == a.pc,
        n.kept_cfg(a),
        n.same_run(a),
        n.same_vecs(a),
        n.input == a.input,
        n.pos == a.pos,
        *c.state == *n.state,
        c.in_scs == n.in_scs,
        c.prog == n.prog,
        c.budget.same_limits(n.budget),
        c.budget.spec_match_calls() == n.budget.spec_match_calls(),
        c.pc == n.pc,
        c.pushed == n.pushed,
        c.input == n.input,
        c.pos == n.pos,
        c.kept_window(n),
        reclosed(c, d, pc as usize, i as usize),
        d.prog == c.prog && *d.budget == *c.budget && d.pushed == c.pushed && d.pc == c.pc && d.input == c.input && d.pos
            == c.pos,
        d.kept_window(c),
        b.same_run_any(d),
        b.pos == orig,
        b.input == d.input,
        *b.state == *d.state,
        b.in_scs == d.in_scs,
    ensures
        napl_ended(a, b, Ok::<Step, i32>(Step::Goto((a.pc + 1) as usize))),
{
    lemma_top_group(a.state.stack@, i, true);
    reveal(napl_ended);
    reveal(reclosed);
    reveal(n_top);
    let s = a.state.stack@;
    assert(n.config().regs =~= a.config().regs);
    assert(n.config().slots =~= a.config().slots);
    assert(c.config() == a.config());
    assert(b.config().regs =~= d.config().regs);
    assert(b.config().slots =~= d.config().slots);
    assert(same_state(b.config(), a.config()));
    assert(b.core_need() == d.core_need());
    assert(c.core_need() == a.core_need());
    assert(group_kept(a, b));
    assert(b.same_ext(a));
    assert(b.state.stack@ == s.push(
        Frame::Group { kind: GroupKind::Look, pc, pos: i as usize, trail: a.state.trail@.len() as usize, aux: CLOSED },
    ));
    assert(b.step_charged(a));
    vstd::std_specs::vec::axiom_spec_len(&a.state.stack);
    assert((i as usize) as int == i);
    if marks_sorted(s, a.state.trail@.len() as int) {
        lemma_snaps_state(b.state.stack@, b.state.trail@, b.config(), d.config());
        assert(super::spec_napl::closed_mark(c.config(), i) == super::spec_napl::closed_mark(a.config(), i));
        assert(snaps(b.state.stack@, b.state.trail@, b.config()) == snaps(s, a.state.trail@, a.config()).push(
            super::spec_napl::closed_mark(a.config(), i),
        ));
        assert(marks_sorted(b.state.stack@, b.state.trail@.len() as int));
    }
    assert(top_group(s, i, true));
}

/// What a `LookEnd` that [`napl_ended`] describes keeps and charges
/// (VS-napl): the instruction, a step's worth, and a jump forward.
pub(crate) proof fn lemma_napl_ended_facts<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Step, i32>)
    requires
        napl_ended(a, b, r),
        r is Ok,
    ensures
        b.pc == a.pc,
        b.step_charged(a),
        r matches Ok(Step::Goto(t)) && a.pc < t,
{
    reveal(napl_ended);
    vstd::std_specs::vec::axiom_spec_len(&a.prog.insts);
}

/// What a `LookStart` that [`look_g_started`] describes keeps and charges
/// (VS-group): the instruction, a step's worth, and a jump forward.
pub(crate) proof fn lemma_look_g_facts<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Step, i32>)
    requires
        look_g_started(a, b, r),
        look_g_at(*a.prog, a.pc as int),
        r is Ok,
    ensures
        b.pc == a.pc,
        r == Ok::<Step, i32>(Step::Next) ==> b.step_charged(a),
        r matches Ok(Step::Goto(t)) ==> a.pc < t,
        r == Ok::<Step, i32>(Step::Next) || r == Ok::<Step, i32>(Step::Fail) || r is Ok && r->Ok_0 is Goto,
{
    reveal(look_g_started);
    reveal(super::spec_lbu::look_u_started);
    reveal(look_opened);
    vstd::std_specs::vec::axiom_spec_len(&a.prog.insts);
}

/// What a `LookEnd` that [`look_ended`] describes keeps and charges
/// (VS-group): the instruction, nothing charged, and a jump forward.
pub(crate) proof fn lemma_look_ended_facts<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Step, i32>)
    requires
        look_ended(a, b, r),
        r is Ok,
    ensures
        b.pc == a.pc,
        b.step_charged(a),
        r matches Ok(Step::Goto(t)) ==> a.pc < t,
        r == Ok::<Step, i32>(Step::Fail) || r is Ok && r->Ok_0 is Goto,
{
    reveal(look_ended);
    vstd::std_specs::vec::axiom_spec_len(&a.prog.insts);
}

/// What a `LookEnd` that [`cond_ended`] describes keeps and charges
/// (VS-look-cond): the instruction, a step's worth, and a jump.
pub(crate) proof fn lemma_cond_ended_facts<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Step, i32>)
    requires
        cond_ended(a, b, r),
        r is Ok,
    ensures
        b.pc == a.pc,
        b.step_charged(a),
        r is Ok && r->Ok_0 is Goto,
{
    reveal(cond_ended);
}

/// Where `(*ACCEPT)` goes on past the lookaround whose `LookStart` is at
/// `pc`, the body taken as matched (VS-accept-b, `spec::accept_look`):
/// where a matched body sends an assertion condition
/// (`spec::cond_target`), else past the `LookEnd`.
pub(crate) open spec fn accept_look_to<U>(prog: Program<U>, pc: int) -> int {
    if super::spec::look_c_at(prog, pc) {
        super::spec::cond_target(prog, pc, !prog.insts@[pc]->look.negated)
    } else {
        prog.insts@[pc]->end as int + 1
    }
}

/// What [`look_end`] with `accept` set does for `(*ACCEPT)` from `a` over
/// the frames [`frames_g`] names (VS-accept-b), as `spec::accept_look`
/// says: the topmost lookaround's open frame `i` is that of a
/// `spec::look_g_at` lookaround or a `spec::look_c_at` condition, which
/// ends as its `LookEnd` would, the stack cut to below the frame, back
/// where it was entered. A negative lookaround fails with its body's
/// writes undone, as [`look_ended`] says; any other goes on to
/// [`accept_look_to`] with what the body set but the match start, put
/// back to the one the frame's trail entry recorded, as [`cond_ended`]
/// says. It charges a step's worth.
#[verifier::opaque]
pub(crate) open spec fn accept_ended<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Step, i32>) -> bool {
    r is Ok ==> exists|i: int|
        #[trigger] top_group(a.state.stack@, i, true) && match a.state.stack@[i] {
            Frame::Group { pc, pos, trail, .. } => {
                // VS-napl-acc: or a non-atomic lookaround's, which ends as a
                // positive group lookaround's does.
                &&& look_gc_at(*a.prog, pc as int) || (super::spec_napl::napl_prog(*a.prog) && super::spec_napl::look_n_at(
                    *a.prog,
                    pc as int,
                ))
                &&& super::spec_napl::napl_prog(*a.prog) && super::spec::accept_at(*a.prog, a.pc as int)
                    ==> super::spec_napl::look_n_at(*a.prog, pc as int) && super::spec_napl::accept_above(
                    *a.prog,
                    a.state.stack@,
                    i,
                    pc as int,
                    a.pc as int,
                )
                &&& group_kept(a, b)
                &&& b.same_ext(a)
                &&& b.pc == a.pc
                &&& b.pos == pos
                &&& b.state.stack@ == a.state.stack@.subrange(0, i)
                &&& b.step_charged(a)
                &&& if look_g_at(*a.prog, pc as int) && a.prog.insts@[pc as int]->look.negated {
                    &&& r == Ok::<Step, i32>(Step::Fail)
                    &&& same_state(b.config(), undo_spec(a.config(), a.state.trail@, trail as int))
                    &&& b.state.trail@ == if i == 0 {
                        Seq::<Undo>::empty()
                    } else {
                        cut_trail(a.state.trail@, trail as int)
                    }
                } else {
                    &&& r == Ok::<Step, i32>(Step::Goto(accept_look_to(*a.prog, pc as int) as usize))
                    &&& (trail as int) < a.state.trail@.len()
                    &&& a.state.trail@[trail as int] is Start
                    &&& b.state.start as int == a.state.trail@[trail as int]->Start_old as int
                    &&& b.state.slots@ == a.state.slots@
                    &&& b.state.regs@ == a.state.regs@
                    &&& look_c_at(*a.prog, pc as int) ==> (trail as int) + 1 < a.state.trail@.len() && a.state.trail@[trail + 1] is Mark
                    &&& b.state.mark == if look_c_at(*a.prog, pc as int) {
                        a.state.trail@[trail + 1]->Mark_old
                    } else {
                        a.state.mark
                    }
                    &&& marks_sorted(a.state.stack@, a.state.trail@.len() as int) ==> {
                        &&& snaps(b.state.stack@, b.state.trail@, b.config()) == snaps(
                            a.state.stack@.subrange(0, i),
                            a.state.trail@,
                            a.config(),
                        )
                        &&& marks_sorted(b.state.stack@, b.state.trail@.len() as int)
                    }
                }
            },
            _ => false,
        }
}

/// What [`look_end`] with `accept` set does from `a` over the frames
/// [`frames_g`] names (VS-accept-b): [`accept_ended`], and an error that
/// is no limit's or one the match start's put back met ([`hit_g`]).
#[verifier::opaque]
pub(crate) open spec fn accept_end_g<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Step, i32>) -> bool {
    &&& r is Ok ==> accept_ended(a, b, r)
    &&& r matches Err(e) ==> !limit_code(e) || hit_g(a, e)
}


/// [`accept_end_g`]'s error part (VS-accept-b): an error from `a` is no
/// limit's or [`hit_g`]'s. Opaque, so that [`step`] does not carry it.
#[verifier::opaque]
pub(crate) open spec fn err_g<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, r: Result<Step, i32>) -> bool {
    r matches Err(e) ==> !limit_code(e) || hit_g(a, e)
}

/// `spec::look_gc_at`, opaque (VS-look-cond): what [`look_end`] knows of
/// the topmost lookaround's frame, kept from its paths until a proof
/// cases on it, so that they do not split on the two kinds.
#[verifier::opaque]
pub(crate) open spec fn gc_top<U>(prog: Program<U>, pc: int) -> bool {
    // VS-vlb part 2: or a variable-length lookbehind in a program that
    // admits one.
    look_gc_at(prog, pc) || (super::spec_vlb::look_v_at(prog, pc) && super::spec_vlb::vlb_prog(prog))
}

/// The topmost lookaround's frame over the frames [`frames_g`] names is the
/// open frame of a `spec::look_g_at` lookaround or (VS-look-cond) of a
/// `spec::look_c_at` condition ([`gc_top`]).
pub(crate) proof fn lemma_frames_g_top<U>(prog: Program<U>, s: Seq<Frame>, i: int)
    requires
        frames_g(prog, s),
        top_group(s, i, true),
    ensures
        s[i] matches Frame::Group { kind, pc, aux, .. } && kind == GroupKind::Look && aux == OPEN && if super::spec_napl::napl_prog(
            prog,
        ) {
            // #2137: or a positive group lookaround's beside them.
            n_top(prog, pc as int) || (gc_top(prog, pc as int) && !(prog.insts@[pc as int] matches Inst::LookStart { look, .. } && (
            look.kind matches LookKind::Behind { min, max } && min != max)))
        } else if super::spec_scs::scs_prog(prog) {
            // #2108: or a positive group lookaround's beside them.
            // (#2223: a `matches`, not `->look`, which cost `look_end` its
            // headroom.)
            scs::s_top(prog, pc as int) || (gc_top(prog, pc as int) && (prog.insts@[pc as int] matches Inst::LookStart { look, .. }
                && !look.negated && !(look.kind matches LookKind::Behind { min, max } && min != max)))
        } else {
            gc_top(prog, pc as int)
        },
{
    reveal(frames_g);
    reveal(top_group);
    reveal(gc_top);
    reveal(n_top);
    reveal(scs::s_top);
    assert(snap_mark(s[i]) is Some);
    super::spec_napl::lemma_fr_top(s, true);
    if let Frame::Group { pc, .. } = s[i] {
        if super::spec_napl::napl_prog(prog) {
            super::spec_napl::lemma_napl_prog(prog);
            assert(!look_c_at(prog, pc as int));
            // VS-vlb part 2: nor a variable-length lookbehind's.
            if 0 <= pc < prog.insts@.len() {
                assert(!super::spec_vlb::look_v_at(prog, pc as int));
            }
            // VS-scs: no scan_substring's frame (`scs_prog` has no
            // non-atomic lookaround).
            if super::spec_scs::scs_prog(prog) {
                super::spec_scs::lemma_scs_prog(prog);
                super::spec_napl::lemma_no_napl_prog(prog);
            }
        } else if super::spec_scs::scs_prog(prog) {
            // VS-scs: a scan_substring's frames, or no lookaround's.
            super::spec_scs::lemma_scs_prog(prog);
            super::spec_napl::lemma_no_napl_prog(prog);
            // #2108: a group lookaround's is a positive one's.
            if look_g_at(prog, pc as int) {
                assert(!prog.insts@[pc as int]->look.negated);
            }
            assert(!look_c_at(prog, pc as int));
            // VS-vlb part 2: nor a variable-length lookbehind's
            // (`no_napl` has none).
            if 0 <= pc < prog.insts@.len() {
                assert(!super::spec_vlb::look_v_at(prog, pc as int));
            }
        }
    }
}

/// `spec_napl::look_n_at` of a [`spec_napl::napl_prog`] program, opaque
/// (VS-napl): what [`look_end`] knows of the topmost lookaround's frame
/// when it is a non-atomic lookaround's, as [`gc_top`] says of the others.
#[verifier::opaque]
pub(crate) open spec fn n_top<U>(prog: Program<U>, pc: int) -> bool {
    super::spec_napl::look_n_at(prog, pc) && super::spec_napl::napl_prog(prog)
}

/// What [`n_top`] says of the `LookStart` at `pc` (VS-napl).
pub(crate) proof fn lemma_n_top<U>(prog: Program<U>, pc: int)
    requires
        n_top(prog, pc),
    ensures
        super::spec_napl::napl_prog(prog),
        prog.insts@[pc] matches Inst::LookStart { look, cond_no, .. } && !look.atomic && !look.negated && cond_no is None && (
        look.kind matches LookKind::Behind { min, max } ==> min == max) && !(look.kind is ScanSubstring),
{
    reveal(n_top);
    super::spec_napl::lemma_look_n_apart(prog, pc);
}

/// Over the frames [`frames_g`] names, a program with no non-atomic
/// lookaround has no closed frame (VS-napl).
pub(crate) proof fn lemma_frames_g_no_closed<U>(prog: Program<U>, s: Seq<Frame>)
    requires
        frames_g(prog, s),
        !super::spec_napl::napl_prog(prog),
        !super::spec_scs::scs_prog(prog),
    ensures
        super::spec_napl::no_closed_frames(s),
{
    reveal(super::spec_napl::no_closed_frames);
    reveal(frames_g);
    assert forall|j: int| 0 <= j < s.len() implies !closed_look(#[trigger] s[j]) by {
        assert(snap_mark(s[j]) is Some);
    }
}

/// What [`frames_g`] says of frame `i`.
pub(crate) proof fn lemma_frames_g_at<U>(prog: Program<U>, s: Seq<Frame>, i: int)
    requires
        frames_g(prog, s),
        0 <= i < s.len(),
    ensures
        snap_frames(s),
        s[i] matches Frame::Group { kind, pc, aux, .. } ==> (kind == GroupKind::Atomic && (pc as int) < prog.insts@.len()
            && prog.insts@[pc as int] is AtomicStart) || (kind == GroupKind::Look && ((aux == OPEN && look_gc_at(prog, pc as int)) || super::spec_napl::napl_frame(prog, pc as int, aux) || super::spec_scs::scs_frame_ok(prog, pc as int, aux)
                || super::spec_vlb::vlb_frame(prog, pc as int, aux))) || (kind
            == GroupKind::Verb && super::verbs::verb_frame_ok(prog, pc as int, aux)) || (kind == GroupKind::Recurse && (pc as int)
            < prog.insts@.len() && super::spec::recurse_inst(prog.insts@[pc as int])),
{
    reveal(frames_g);
}

/// [`frames_g`]'s frames are ones the state model snapshots.
pub(crate) proof fn lemma_frames_g_snap<U>(prog: Program<U>, s: Seq<Frame>)
    requires
        frames_g(prog, s),
    ensures
        snap_frames(s),
{
    reveal(frames_g);
}

/// [`look_end`]'s steps for a lookaround the state model runs as a group
/// (VS-group), from `a`: `d` once its body's writes are undone (negative)
/// or kept (positive), `n` once the end is recorded as inspected, and `b`
/// with the stack cut to below its frame `i` and back where it was
/// entered, going on to `target`.
proof fn lemma_look_ended<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    d: &Machine<'a, 's, U>,
    n: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    i: int,
    target: Option<usize>,
    pc: u32,
    pos: usize,
    trail: usize,
)
    requires
        frames_g(*a.prog, a.state.stack@),
        top_group(a.state.stack@, i, true),
        a.state.stack@[i] matches Frame::Group { pc: p, pos: q, trail: t, .. } && p == pc && q == pos && t == trail,
        look_g_at(*a.prog, pc as int),
        a.prog.insts@[pc as int] matches Inst::LookStart { end, .. } && end == a.pc,
        b.pos == pos,
        a.prog.insts@[pc as int]->look.negated ==> discarded_g(a, d, trail as int) && d.state.stack@ == a.state.stack@.subrange(
            0,
            i,
        ) && *d.budget == *a.budget && d.pushed == a.pushed && d.pc == a.pc,
        !a.prog.insts@[pc as int]->look.negated ==> *d == *a,
        target == if a.prog.insts@[pc as int]->look.negated {
            None
        } else {
            Some((a.pc + 1) as usize)
        },
        n.state.stack@ == d.state.stack@ && n.state.trail@ == d.state.trail@ && n.state.regs@ == d.state.regs@
            && n.state.slots@ == d.state.slots@ && n.state.start == d.state.start && *n.budget == *d.budget && n.pushed
            == d.pushed && n.pc == d.pc && group_kept(d, n) && n.core_need() == d.core_need() && n.same_vecs_core(d),
        b.state.stack@ == n.state.stack@.subrange(0, i) && b.pc == n.pc && *b.budget == *n.budget && b.pushed == n.pushed
            && closed_g(n, b),
    ensures
        look_ended(
            a,
            b,
            Ok::<Step, i32>(
                match target {
                    Some(t) => Step::Goto(t),
                    None => Step::Fail,
                },
            ),
        ),
{
    lemma_top_group(a.state.stack@, i, true);
    reveal(look_ended);
    reveal(Machine::undone);
    reveal(discarded_g);
    reveal(closed_g);
    lemma_frames_g_top(*a.prog, a.state.stack@, i);
    let s = a.state.stack@;
    assert(b.state.stack@ =~= s.subrange(0, i));
    assert(b.config().regs =~= n.config().regs);
    assert(b.config().slots =~= n.config().slots);
    assert(n.config().regs =~= d.config().regs);
    assert(n.config().slots =~= d.config().slots);
    assert(top_group(s, i, true));
}

/// [`look_end`]'s steps for an assertion condition the state model runs
/// (VS-look-cond), from `a`: `d` once the match start is put back, `n`
/// once the end is recorded as inspected, and `b` with the stack cut to
/// below its frame `i` and back where it was entered, going on to
/// `target`.
proof fn lemma_cond_ended<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    d: &Machine<'a, 's, U>,
    n: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    i: int,
    target: Option<usize>,
    pc: u32,
    pos: usize,
    trail: usize,
    mk: bool,
)
    requires
        top_group(a.state.stack@, i, true),
        super::spec_napl::no_closed_frames(a.state.stack@),
        a.state.stack@[i] matches Frame::Group { pc: p, pos: q, trail: t, .. } && p == pc && q == pos && t == trail,
        look_c_at(*a.prog, pc as int),
        a.prog.insts@[pc as int] matches Inst::LookStart { end, .. } && end == a.pc,
        b.pos == pos,
        trail + 1 < a.state.trail@.len() && a.state.trail@[trail as int] is Start,
        start_put(a, d, trail as int, mk),
        !mk,
        target == Some(super::spec::cond_target(*a.prog, pc as int, !a.prog.insts@[pc as int]->look.negated) as usize),
        n.state.stack@ == d.state.stack@ && n.state.trail@ == d.state.trail@ && n.state.regs@ == d.state.regs@
            && n.state.slots@ == d.state.slots@ && n.state.start == d.state.start && *n.budget == *d.budget && n.pushed
            == d.pushed && n.pc == d.pc && group_kept(d, n) && n.core_need() == d.core_need() && n.same_vecs_core(d),
        b.state.stack@ == n.state.stack@.subrange(0, i) && b.pc == n.pc && *b.budget == *n.budget && b.pushed == n.pushed
            && closed_g(n, b),
    ensures
        cond_ended(
            a,
            b,
            Ok::<Step, i32>(
                match target {
                    Some(t) => Step::Goto(t),
                    None => Step::Fail,
                },
            ),
        ),
{
    lemma_top_group(a.state.stack@, i, true);
    reveal(cond_ended);
    reveal(closed_g);
    reveal(start_put);
    reveal(Machine::snaps_kept);
    let s = a.state.stack@;
    assert(b.state.stack@ =~= s.subrange(0, i));
    assert(b.config().regs =~= n.config().regs);
    assert(b.config().slots =~= n.config().slots);
    assert(n.config().regs =~= d.config().regs);
    assert(n.config().slots =~= d.config().slots);
    assert(d.config().regs =~= a.config().regs);
    assert(d.config().slots =~= a.config().slots);
    if marks_sorted(s, a.state.trail@.len() as int) {
        let tr = d.state.trail@;
        lemma_snaps_state(s, tr, n.config(), d.config());
        super::spec::lemma_snaps_cut(s, tr, n.config(), i);
        super::spec::lemma_snaps_cut(s, a.state.trail@, a.config(), i);
        if i == 0 {
            super::spec::lemma_snaps_empty(b.state.stack@, b.state.trail@, b.config(), a.config());
            assert(snaps(b.state.stack@, b.state.trail@, b.config()) =~= snaps(s.subrange(0, i), a.state.trail@, a.config()));
        } else {
            lemma_snaps_state(b.state.stack@, tr, b.config(), n.config());
        }
    }
    assert(top_group(s, i, true));
}

/// [`look_end`]'s steps for `(*ACCEPT)` in a lookaround the state model
/// runs as a group or an assertion condition (VS-accept-b), from `a`: `d`
/// once its body's writes are undone (a negative lookaround) or the match
/// start is put back (any other), `n` once the end is recorded as
/// inspected, and `b` with the stack cut to below its frame `i` and back
/// where it was entered, going on to `target`.
proof fn lemma_accept_ended<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    d: &Machine<'a, 's, U>,
    n: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    i: int,
    target: Option<usize>,
    pc: u32,
    pos: usize,
    trail: usize,
    asr: Assertion,
    mk: bool,
)
    requires
        top_group(a.state.stack@, i, true),
        a.state.stack@[i] matches Frame::Group { pc: p, pos: q, trail: t, .. } && p == pc && q == pos && t == trail,
        look_gc_at(*a.prog, pc as int),
        // VS-napl-acc: what the run invariant says at an unnamed
        // `(*ACCEPT)` of a program with a non-atomic lookaround.
        super::spec_napl::napl_prog(*a.prog) && super::spec::accept_at(*a.prog, a.pc as int) ==> super::spec_napl::look_n_at(
            *a.prog,
            pc as int,
        ) && super::spec_napl::accept_above(*a.prog, a.state.stack@, i, pc as int, a.pc as int),
        is_assertion(asr, a.prog.insts@[pc as int]),
        b.pos == pos,
        asr.look.negated && !(asr.cond_no is Some) ==> discarded_g(a, d, trail as int) && d.state.stack@ == a.state.stack@.subrange(
            0,
            i,
        ) && *d.budget == *a.budget && d.pushed == a.pushed && d.pc == a.pc,
        !(asr.look.negated && !(asr.cond_no is Some)) ==> trail + 1 < a.state.trail@.len() && a.state.trail@[trail as int] is Start
            && start_put(a, d, trail as int, mk) && mk == (asr.cond_no is Some),
        target == if !asr.look.negated {
            Some((asr.end + 1) as usize)
        } else {
            asr.cond_no
        },
        n.state.stack@ == d.state.stack@ && n.state.trail@ == d.state.trail@ && n.state.regs@ == d.state.regs@
            && n.state.slots@ == d.state.slots@ && n.state.start == d.state.start && *n.budget == *d.budget && n.pushed
            == d.pushed && n.pc == d.pc && group_kept(d, n) && n.core_need() == d.core_need() && n.same_vecs_core(d),
        b.state.stack@ == n.state.stack@.subrange(0, i) && b.pc == n.pc && *b.budget == *n.budget && b.pushed == n.pushed
            && closed_g(n, b),
    ensures
        accept_ended(
            a,
            b,
            Ok::<Step, i32>(
                match target {
                    Some(t) => Step::Goto(t),
                    None => Step::Fail,
                },
            ),
        ),
{
    lemma_top_group(a.state.stack@, i, true);
    reveal(accept_ended);
    reveal(Machine::undone);
    reveal(discarded_g);
    reveal(closed_g);
    reveal(start_put);
    reveal(Machine::snaps_kept);
    // A group lookaround is no condition, and a condition is one.
    super::spec::lemma_look_g_not_c(*a.prog, pc as int);
    assert(look_g_at(*a.prog, pc as int) ==> !(asr.cond_no is Some));
    assert(super::spec::look_c_at(*a.prog, pc as int) ==> asr.cond_no is Some);
    let s = a.state.stack@;
    assert(b.state.stack@ =~= s.subrange(0, i));
    assert(b.config().regs =~= n.config().regs);
    assert(b.config().slots =~= n.config().slots);
    assert(n.config().regs =~= d.config().regs);
    assert(n.config().slots =~= d.config().slots);
    if !(look_g_at(*a.prog, pc as int) && a.prog.insts@[pc as int]->look.negated) {
        assert(d.config().regs =~= a.config().regs);
        assert(d.config().slots =~= a.config().slots);
        if marks_sorted(s, a.state.trail@.len() as int) {
            let tr = d.state.trail@;
            lemma_snaps_state(s, tr, n.config(), d.config());
            super::spec::lemma_snaps_cut(s, tr, n.config(), i);
            super::spec::lemma_snaps_cut(s, a.state.trail@, a.config(), i);
            if i == 0 {
                super::spec::lemma_snaps_empty(b.state.stack@, b.state.trail@, b.config(), a.config());
                assert(snaps(b.state.stack@, b.state.trail@, b.config()) =~= snaps(s.subrange(0, i), a.state.trail@, a.config()));
            } else {
                lemma_snaps_state(b.state.stack@, tr, b.config(), n.config());
            }
        }
    }
    assert(top_group(s, i, true));
}

/// No frame of `s` is an open assertion's (VS-look).
pub(crate) open spec fn no_open_look(s: Seq<Frame>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> !open_look(#[trigger] s[i])
}

/// [`simple_ahead`]'s and [`simple_behind`]'s machines, from `a`: `b`
/// where the body runs, `mid` after it, `after` once the trail entries
/// are left or the failure recorded, and `fin` back at `a`'s position.
/// Only the position moved, so `fin` keeps what the state model reads.
proof fn lemma_look1_left<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    mid: &Machine<'a, 's, U>,
    after: &Machine<'a, 's, U>,
    fin: &Machine<'a, 's, U>,
)
    requires
        b.state.stack@ == a.state.stack@ && b.state.trail@ == a.state.trail@ && b.state.slots@ == a.state.slots@
            && b.state.regs@ == a.state.regs@ && b.state.start == a.state.start && b.pc == a.pc,
        b.state.mark == a.state.mark,
        b.prog == a.prog && b.input == a.input && b.whole == a.whole && b.floor == a.floor
            && b.true_end_extra == a.true_end_extra && b.in_scs == a.in_scs,
        b.same_ext(a),
        mid.kept_cfg(b),
        look1_kept(mid, after) || after.kept_cfg(mid),
        *fin.state == *after.state && fin.pc == after.pc && fin.pos == a.pos && fin.prog == after.prog
            && fin.input == after.input && fin.whole == after.whole && fin.floor == after.floor
            && fin.true_end_extra == after.true_end_extra && fin.in_scs == after.in_scs,
    ensures
        look1_kept(a, fin),
{
    reveal(Machine::snaps_kept);
    assert(fin.config() == a.config()) by {
        assert(fin.config().regs =~= a.config().regs);
        assert(fin.config().slots =~= a.config().slots);
    }
    if marks_sorted(a.state.stack@, a.state.trail@.len() as int) {
        lemma_snaps_state(a.state.stack@, a.state.trail@, mid.config(), a.config());
        lemma_snaps_state(after.state.stack@, after.state.trail@, fin.config(), after.config());
        if !look1_kept(mid, after) {
            lemma_snaps_state(a.state.stack@, a.state.trail@, after.config(), mid.config());
        }
    }
}

/// A variable-length lookbehind's body failed at one length: try the next
/// shorter one, one character later. The retry frame sat right above the
/// open frame, which is now the top of the stack.
// VS-vlb part 2: on a prover of its own (headroom).
#[verifier::spinoff_prover]
fn retry<U: CodeUnit>(m: &mut Machine<'_, '_, U>, pc: u32, start: usize, left: usize) -> (r: Result<Backtrack, i32>)
    requires
        old(m).window(),
        old(m).above_floor(start),
        left + RETRY <= usize::MAX,
        old(m).covered() ==> old(m).settled(),
        old(m).covered() ==> frame_wt(
            old(m).prog,
            old(m).whole@,
            old(m).input.at as int,
            Frame::Group { kind: GroupKind::Look, pc, pos: start, trail: 0, aux: (left + RETRY) as usize },
            old(m).looks(),
        ),
    ensures
        r is Ok ==> final(m).no_gain_len(old(m)),
        r matches Ok(b) ==> b is Continue || b is Resume,
        r matches Ok(Backtrack::Resume) ==> final(m).cur_wt(),
        r matches Ok(Backtrack::Resume) ==> final(m).credit() < old(m).credit() || final(m).state.stack@ == old(m).state.stack@,
        // VS-vlb part 2: as `vlb::retried` says, outside UTF mode.
        vlb::retried(old(m), final(m), r, pc as int, start as int, left as int),
        r matches Err(e) ==> (limit_code(e) ==> old(m).push_hit(e) && vlb::retry_go(old(m), pc as int, start as int, left as int)),
{
    proof {
        if old(m).covered() {
            lemma_wt_closed(old(m).prog);
        }
        reveal(super::witness::frame_wt);
        reveal(super::witness::edge);
        reveal(super::witness::stack_wt);
        // VS-vlb part 2.
        reveal(vlb::retried);
        reveal(super::spec_vlb::retry_step);
    }
    // (`let Some(&Frame::Group { kind: Look, pos: orig, aux: OPEN, .. }) =
    // m.state.stack.last() else`.)
    let orig = match m.state.stack.last() {
        Some(&Frame::Group { kind: GroupKind::Look, pos, aux: OPEN, .. }) => pos,
        _ => return Err(INTERNAL),
    };
    // (`let Some(next) = m.next_char_end(start) else`.)
    proof {
        // VS-vlb part 2: the open frame below is the retry choice point's
        // mark, holding where the assertion started.
        if marks_sorted(m.state.stack@, m.state.trail@.len() as int) {
            super::spec::lemma_snaps_pop(m.state.stack@, m.state.trail@, m.config());
        }
    }
    let next = match m.next_char_end(start) {
        Some(n) => n,
        None => return Ok(Backtrack::Continue),
    };
    if left == 0 || next > orig {
        return Ok(Backtrack::Continue);
    }
    let ghost sg = m.looks();
    proof {
        assert(m.state.stack@.drop_last().push(m.state.stack@.last()) =~= m.state.stack@);
        assert(sg.drop_last().push(sg.last()) =~= sg);
    }
    let pc = idx(pc)?;
    if left > 1 {
        proof {
            // VS-vlb part 2: the state model goes on into the body too.
            reveal(vlb::retry_go);
        }
        m.push_group(GroupKind::Look, pc, next, RETRY + (left - 1))?;
    }
    let ghost mp = *m;
    m.pc = pc.checked_add(1).ok_or(INTERNAL)?;
    m.pos = next;
    proof {
        if m.covered() {
            lemma_reach2_step(m.prog, m.whole@, m.input.at as int, sg.last().0, sg.last().1, sg.drop_last(), pc + 1, next as int, sg);
        }
    }
    proof {
        // VS-vlb part 2: the next try, as `spec_vlb::retry_step` says.
        super::spec_vlbu::lemma_retry_next(old(m), start as int);
        {
            vlb::lemma_retried_go(old(m), &mp, &*m, pc as int, start as int, left as int, next as int, orig as int);
        }
    }
    Ok(Backtrack::Resume)
}

/// Where matching goes once the assertion's outcome is known, and moves
/// back to where it started: past the `LookEnd` if it holds, else the
/// condition's "no" branch, or `None` to backtrack.
fn verdict<U: CodeUnit>(m: &mut Machine<'_, '_, U>, a: &Assertion, body_matched: bool, orig: usize) -> (r: Result<
    Option<usize>,
    i32,
>)
    requires
        old(m).window(),
        old(m).above_floor(orig),
    ensures
        final(m).same_run_any(old(m)),
        final(m).pos == orig,
        final(m).input == old(m).input,
        r matches Ok(Some(t)) ==> t == a.end + 1 || a.cond_no == Some(t),
        // It moves only the position (VS-look).
        *final(m).state == *old(m).state && final(m).in_scs == old(m).in_scs,
        r matches Ok(o) ==> o == if body_matched != a.look.negated {
            Some((a.end + 1) as usize)
        } else {
            a.cond_no
        },
        r matches Err(e) ==> e == INTERNAL,
{
    m.pos = orig;
    if body_matched != a.look.negated {
        Ok(Some(a.end.checked_add(1).ok_or(INTERNAL)?))
    } else {
        Ok(a.cond_no)
    }
}

fn to_step(target: Option<usize>) -> (r: Step)
    ensures
        r == match target {
            Some(t) => Step::Goto(t),
            None => Step::Fail,
        },
{
    match target {
        Some(t) => Step::Goto(t),
        None => Step::Fail,
    }
}

/// The index of the innermost open frame of `kind` (`Atomic` or `Look`),
/// and how many frames of other kinds the scan walked over.
fn find_open<U: CodeUnit>(m: &Machine<'_, '_, U>, kind: GroupKind) -> (r: Result<(usize, usize), i32>)
    requires
        m.window(),
    ensures
        r matches Ok((i, _)) ==> i < m.stack_seq().len(),
        r matches Ok((i, _)) ==> (kind == GroupKind::Look ==> open_look(m.stack_seq()[i as int]) && alpha(m.stack_seq())
            == alpha(m.stack_seq().subrange(0, i as int)).push(opener(m.stack_seq()[i as int])) && inl(
            m.prog,
            m.stack_seq(),
        ) == inl(m.prog, m.stack_seq().subrange(0, i + 1))),
        r matches Ok((i, _)) ==> (kind != GroupKind::Look ==> !open_look(m.stack_seq()[i as int]) && !closed_look(
            m.stack_seq()[i as int],
        ) && alpha(m.stack_seq()) == alpha(m.stack_seq().subrange(0, i as int)) && inl(m.prog, m.stack_seq()) == inl(
            m.prog,
            m.stack_seq().subrange(0, i as int),
        )),
        r matches Ok((i, _)) ==> open_at(m, i as int, kind),
        // VS-group: over frames the state model snapshots, the frame found
        // is a group's of `kind`, with only frames `spec::top_mark` passes
        // over above it.
        r matches Ok((i, _)) ==> found_g(m.stack_seq(), i as int, kind),
        // VS-vlb part 2: the frames it walked, with no closed frame above
        // the one found, are the ones above it that are no look frame.
        r matches Ok((i, w)) ==> ((forall|j: int| i < j < m.stack_seq().len() ==> !closed_look(#[trigger] m.stack_seq()[j]))
            ==> w as int == super::spec_vlb::walked_f(m.stack_seq(), i + 1, m.stack_seq().len() as int)),
        r matches Err(e) ==> e == INTERNAL,
{
    proof {
        reveal(found_g);
    }
    let stack = &m.state.stack;
    let mut i = stack.len();
    let mut walked = 0usize;
    proof {
        assert(stack@.subrange(0, i as int) =~= stack@);
    }
    while i > 0
        invariant
            i <= stack@.len(),
            stack@ == m.state.stack@,
            alpha(stack@) == alpha(stack@.subrange(0, i as int)),
            inl(m.prog, stack@) == inl(m.prog, stack@.subrange(0, i as int)),
            snap_frames(stack@) ==> super::spec_napl::fr_top(stack@, kind != GroupKind::Atomic) == super::spec_napl::fr_top(
                stack@.subrange(0, i as int),
                kind != GroupKind::Atomic,
            ),
            // VS-vlb part 2: what it walked so far.
            stack@.len() <= usize::MAX,
            walked as int <= stack@.len() - i,
            (forall|j: int| i <= j < stack@.len() ==> !closed_look(#[trigger] stack@[j])) ==> walked as int
                == super::spec_vlb::walked_f(stack@, i as int, stack@.len() as int),
        decreases i,
    {
        i -= 1;
        let ghost q = stack@.subrange(0, i + 1);
        proof {
            assert(q.drop_last() =~= stack@.subrange(0, i as int));
            assert(q.last() == stack@[i as int]);
        }
        let frame = match stack.get(i) {
            Some(f) => *f,
            None => return Err(INTERNAL),
        };
        let ghost i1 = i;
        let ghost w0 = walked;
        proof {
            assert(frame == stack@[i as int]);
            if snap_frames(stack@) {
                assert(snap_mark(frame) is Some);
                // Over such frames the scan stops at a group's frame of
                // `kind` or an open look frame, skips a closed one
                // (VS-napl), or passes over the frame.
                if let Frame::Group { kind: k, aux, .. } = frame {
                    // (VS-vlb part 2: or a retry frame, passed over.)
                    assert(k == GroupKind::Atomic || (k == GroupKind::Look && (aux == OPEN || aux == CLOSED || scs_frame(aux) || aux >= RETRY)) || k
                        == GroupKind::Verb || k == GroupKind::Recurse);
                    if k == GroupKind::Verb || k == GroupKind::Recurse || k == GroupKind::Atomic && kind != GroupKind::Atomic || (k
                        == GroupKind::Look && scs_frame(aux)) {
                        assert(frame_passed(frame, kind != GroupKind::Atomic));
                    }
                } else {
                    assert(frame_passed(frame, kind != GroupKind::Atomic));
                }
            }
        }
        match frame {
            Frame::Group { kind: GroupKind::Look, pos, aux, .. } => match look_frame(aux) {
                // An assertion still open inside an atomic group cannot
                // happen in a well-formed program.
                LookFrame::Open => {
                    // (Two arms, `Open if kind == Look` and `Open`.)
                    if matches!(kind, GroupKind::Look) {
                        proof {
                            reveal(found_g);
                        }
                        return Ok((i, walked));
                    }
                    return Err(INTERNAL);
                },
                LookFrame::Closed => {
                    let open = matches!(
                        stack.get(pos),
                        Some(&Frame::Group { kind: GroupKind::Look, aux: OPEN, .. })
                    );
                    if pos >= i || !open {
                        return Err(INTERNAL);
                    }
                    proof {
                        assert(closes(q));
                        assert(q.subrange(0, pos as int) =~= stack@.subrange(0, pos as int));
                    }
                    // Skip the closed assertion; the loop steps past its
                    // open frame.
                    i = pos;
                },
                // Their open frame is next.
                LookFrame::Scs { .. } | LookFrame::Retry { .. } => {},
            },
            Frame::Group { kind: GroupKind::Atomic, .. } => {
                // (Two arms, `Atomic if kind == Atomic` and the rest.)
                if matches!(kind, GroupKind::Atomic) {
                    proof {
                        reveal(found_g);
                    }
                    return Ok((i, walked));
                }
                walked = walked.saturating_add(1);
            },
            _ => walked = walked.saturating_add(1),
        }
        proof {
            if snap_frames(stack@) && i == i1 {
                assert(frame_passed(stack@[i as int], kind != GroupKind::Atomic));
                assert(!closed_look(q.last()));
            }
        }
        proof {
            // VS-vlb part 2: one frame more walked, or none for a look
            // frame; past a closed frame, nothing is said.
            let n = stack@.len() as int;
            if i == i1 {
                assert(super::spec_vlb::walked_f(stack@, i as int, n) == (if stack@[i as int] matches Frame::Group {
                    kind: GroupKind::Look,
                    ..
                } {
                    0nat
                } else {
                    1nat
                }) + super::spec_vlb::walked_f(stack@, i + 1, n));
                assert((forall|j: int| i <= j < n ==> !closed_look(#[trigger] stack@[j])) ==> (forall|j: int|
                    i + 1 <= j < n ==> !closed_look(#[trigger] stack@[j])));
            } else {
                assert(closed_look(stack@[i1 as int]));
            }
        }
    }
    Err(INTERNAL)
}

/// What [`find_open`] finds over frames the state model snapshots
/// (VS-group): frame `i` of `s` is a group's of `kind`, the one a group's
/// end finds (`spec_napl::fr_top`: only frames `spec::top_mark` passes
/// over above it, a verb's among them, VS-verbs, or a closed lookaround's,
/// VS-napl). Opaque, so that the callers' other paths do not carry it.
#[verifier::opaque]
pub(crate) open spec fn found_g(s: Seq<Frame>, i: int, kind: GroupKind) -> bool {
    snap_frames(s) ==> (s[i] matches Frame::Group { kind: k, .. } && k == kind) && super::spec_napl::fr_top(
        s,
        kind != GroupKind::Atomic,
    ) == i
}

/// Drops the frames from `len` up. With the stack empty, nothing can
/// backtrack to the trail any more, so it is dropped too.
fn cut<U: CodeUnit>(m: &mut Machine<'_, '_, U>, len: usize)
    requires
        old(m).window(),
    ensures
        final(m).state.open_look == old(m).state.open_look,
        final(m).state.stack@ == if len <= old(m).state.stack@.len() {
            old(m).state.stack@.subrange(0, len as int)
        } else {
            old(m).state.stack@
        },
        final(m).pos == old(m).pos,
        final(m).state.stack@.len() <= old(m).state.stack@.len(),
        final(m).frames() <= old(m).frames(),
        *final(m).budget == *old(m).budget,
        final(m).pushed == old(m).pushed,
        final(m).prog == old(m).prog,
        final(m).pc == old(m).pc,
        final(m).kept_window(old(m)),
        final(m).heap_kept(old(m)),
        // What the state model reads (VS-group): the trail goes only with
        // the last frame.
        final(m).state_kept(old(m)),
        final(m).same_ext(old(m)),
        final(m).core_need() <= old(m).core_need(),
        final(m).state.trail@ == if final(m).state.stack@.len() == 0 {
            Seq::<Undo>::empty()
        } else {
            old(m).state.trail@
        },
{
    m.cut_to(len);
    if m.state.stack.is_empty() {
        let ghost t = m.state.trail@.len();
        m.state.trail.clear();
        proof {
            lemma_mul_le(0, t as int, vstd::layout::size_of::<Undo>() as int);
            lemma_log_empty(m.prog, m.state.stack@, m.state.trail@, m.state.open_look);
            reveal(super::exec::elem_bytes);
        }
    }
}

/// Charges `n` match calls.
fn charge<U: CodeUnit>(m: &mut Machine<'_, '_, U>, n: usize) -> (r: Result<(), i32>)
    requires
        old(m).window(),
    ensures
        r is Ok ==> final(m).prog == old(m).prog && final(m).budget.same_limits(old(m).budget)
            && final(m).kept_limits(old(m)) && final(m).credit() <= old(m).credit() && final(m).state.stack@
            == old(m).state.stack@ && final(m).pc == old(m).pc && final(m).pushed == old(m).pushed
            && final(m).input == old(m).input && final(m).pos == old(m).pos,
        r is Ok ==> final(m).state.open_look == old(m).state.open_look && final(m).state.trail@ == old(m).state.trail@,
        r is Ok && n > 0 ==> final(m).credit() < old(m).credit(),
        r is Ok ==> final(m).kept_window(old(m)),
        // It charges only the match calls (VS-look).
        r is Ok ==> final(m).budget.spec_match_calls() == old(m).budget.spec_match_calls() + n,
        r is Ok ==> *final(m).state == *old(m).state && final(m).in_scs == old(m).in_scs,
        r matches Err(e) ==> e == codes::ERROR_MATCHLIMIT && (n == 1 ==> old(m).budget.spec_match_calls()
            >= old(m).budget.spec_match_limit()),
        // VS-napl: charging nothing cannot fail.
        n == 0 ==> r is Ok,
        // VS-vlb part 2: the limit, within `n` calls.
        r is Err ==> old(m).budget.spec_match_limit() <= old(m).budget.spec_match_calls() + n,
{
    // (A `for _ in 0..n` loop.)
    let mut k: usize = 0;
    while k < n
        invariant
            m.window(),
            k > 0 ==> m.credit() < old(m).credit(),
            k <= n,
            m.budget.spec_match_calls() == old(m).budget.spec_match_calls() + k,
            *m.state == *old(m).state && m.in_scs == old(m).in_scs,
            m.state.open_look == old(m).state.open_look,
            m.state.trail@ == old(m).state.trail@,
            m.prog == old(m).prog,
            m.budget.same_limits(old(m).budget),
            m.kept_limits(old(m)),
            m.credit() <= old(m).credit(),
            m.state.stack@ == old(m).state.stack@,
            m.pc == old(m).pc,
            m.kept_window(old(m)),
            m.pushed == old(m).pushed,
            m.input == old(m).input,
            m.pos == old(m).pos,
        decreases n - k,
    {
        m.budget.charge_match()?;
        k += 1;
    }
    Ok(())
}

/// Moves back up to `max` characters from `from`, never before the floor
/// (the start of the subject, or of a `PCRE2_MATCH_INVALID_UTF` fragment):
/// the new position and the number of characters. In UTF mode a character
/// is a unit plus the continuation units before it that upstream's
/// `BACKCHAR` steps over for the width (`exec::back_char`: every one in
/// UTF-8, one low surrogate in UTF-16, none in UTF-32), so invalid UTF
/// only shortens the step. With `PCRE2_MATCH_INVALID_UTF` the step also
/// stops before a sequence the decoder finds invalid (a surrogate, or a
/// UTF-32 unit above U+10FFFF, included): upstream's `check_subject` is
/// always after the last invalid sequence before the attempt, whatever
/// floor the driver could compute.
fn step_back<U: CodeUnit>(m: &Machine<'_, '_, U>, from: usize, max: u32) -> (r: Result<(usize, usize), i32>)
    ensures
        r matches Ok((p, _)) ==> p <= from,
        r matches Ok((p, _)) ==> p == from || m.floor <= p,
        // Outside UTF mode a character is a unit (VS-look).
        r is Ok ==> from <= m.input.subject@.len(),
        r matches Err(e) ==> e == INTERNAL,
        !m.prog.utf && from <= m.input.subject@.len() ==> (r matches Ok((p, n)) && p + n == from && ({
            let room = if m.floor <= from {
                from - m.floor
            } else {
                0
            };
            n == if max <= room {
                max as int
            } else {
                room
            }
        })),
        // VS-look-U: in UTF mode, the walk `spec::back_from` says.
        m.prog.utf && from <= m.input.subject@.len() ==> (r matches Ok((p, n)) && (p as int, n as int) == back_from(
            *m.prog,
            view_c(m),
            from as int,
            max as int,
        )),
{
    let ghost gmax = max as int;
    let s = m.input.subject;
    if from > s.len() {
        return Err(INTERNAL);
    }
    let max = usize::try_from(max).unwrap_or(usize::MAX);
    let floor = m.floor.min(from);
    if !m.prog.utf {
        let n = max.min(from - floor);
        return Ok((from - n, n));
    }
    let stop_at_invalid = m.prog.compile_options & options::MATCH_INVALID_UTF != 0;
    let ghost f = floor as int;
    let ghost whole = back_spec(s@, f, from as int, 0, gmax, stop_at_invalid);
    let mut p = from;
    let mut n = 0usize;
    while n < max && p > floor
        invariant
            floor <= p <= from,
            n <= max,
            max as int == gmax,
            from <= s@.len(),
            s@ == m.input.subject@,
            f == floor as int,
            back_spec(s@, f, p as int, n as int, gmax, stop_at_invalid) == whole,
        ensures
            whole == (p as int, n as int),
            floor <= p <= from,
        decreases p,
    {
        let q = super::exec::back_char(s, p - 1, floor);
        if stop_at_invalid {
            let valid = match U::decode(s, q) {
                Some((Decoded::Char(_), len)) => q.checked_add(len) == Some(p),
                _ => false,
            };
            if !valid {
                break;
            }
        }
        p = q;
        n += 1;
    }
    Ok((p, n))
}

/// Restores the subject length, `NOTEOL` and the scanned-group state that
/// a scan-substring assertion changed.
fn restore_subject<U: CodeUnit>(m: &mut Machine<'_, '_, U>, len: usize, subject: Subject) -> (r: Result<(), i32>)
    requires
        old(m).window(),
        len <= old(m).attempt_end(),
        !subject.in_scs ==> len == old(m).attempt_end(),
    ensures
        final(m).same_run(old(m)),
        final(m).state.trail@ == old(m).state.trail@,
        final(m).pos == old(m).pos,
        r matches Err(e) ==> e == INTERNAL,
        // VS-scs: what it puts back.
        r is Ok ==> final(m).input.subject@ == old(m).whole@.subrange(0, len as int) && final(m).input.flags == (super::exec::ExecFlags {
            noteol: subject.noteol,
            ..old(m).input.flags
        }) && final(m).input.start_offset == old(m).input.start_offset && final(m).in_scs == subject.in_scs && *final(m).state
            == *old(m).state,
{
    // The restored window ends inside the attempt, and outside every
    // scan-substring assertion it is the attempt's whole window (SW1): the
    // restore frame says so (`scs_restores`, T4a).
    m.input.subject = prefix(m.whole, len).ok_or(INTERNAL)?;
    m.input.flags.noteol = subject.noteol;
    m.in_scs = subject.in_scs;
    Ok(())
}

/// An optional `u32` operand as an index (`map(idx).transpose()`).
fn opt_idx(v: Option<u32>) -> (r: Result<Option<usize>, i32>)
    ensures
        r matches Ok(o) ==> match (o, v) {
            (Some(x), Some(y)) => x == y,
            (None, None) => true,
            _ => false,
        },
        r matches Err(e) ==> e == INTERNAL,
{
    match v {
        Some(v) => Ok(Some(idx(v)?)),
        None => Ok(None),
    }
}

/// The `LookStart` at `pc`.
fn assertion<U: CodeUnit>(m: &Machine<'_, '_, U>, pc: usize) -> (r: Result<Assertion, i32>)
    ensures
        r matches Ok(a) ==> pc < m.prog.insts@.len() && is_assertion(a, m.prog.insts@[pc as int]),
        r matches Err(e) ==> e == INTERNAL,
{
    match m.prog.insts.get(pc) {
        Some(&Inst::LookStart { look, end, cond_no }) => Ok(Assertion { look, end: idx(end)?, cond_no: opt_idx(cond_no)? }),
        _ => Err(INTERNAL),
    }
}

/// Group `group`'s start and end, if it is set.
fn group_span<U: CodeUnit>(m: &Machine<'_, '_, U>, group: u32) -> (r: Result<Option<(usize, usize)>, i32>)
    ensures
        r matches Ok(x) ==> x == group_span_spec(m.slots_view(), group as int),
        r is Ok ==> 2 * group + 1 < m.slots_view().len(),
        r matches Err(e) ==> !limit_code(e),
{
    let slot = idx(group)?.checked_mul(2).ok_or(INTERNAL)?;
    let end = slot.checked_add(1).ok_or(INTERNAL)?;
    Ok(match (m.slot(slot)?, m.slot(end)?) {
        (Some(s), Some(e)) => Some((s, e)),
        _ => None,
    })
}

fn group_list<'p, U: CodeUnit>(m: &Machine<'p, '_, U>, list: u32) -> (r: Result<&'p [u32], i32>)
    ensures
        r matches Ok(l) ==> (list as int) < m.prog.lists@.len() && l@ == m.prog.lists@[list as int]@,
        r matches Err(e) ==> !limit_code(e),
{
    let prog = m.prog;
    // (`prog.lists.get(idx(list)?).map(Vec::as_slice).ok_or(INTERNAL)`.)
    match prog.lists.get(idx(list)?) {
        Some(l) => Ok(l.as_slice()),
        None => Err(INTERNAL),
    }
}

/// The first set group in a duplicate-name list, or the last one if none
/// is set (upstream's `OP_DNREF`): the group [`ref_first_c`] names.
fn first_set<U: CodeUnit>(m: &Machine<'_, '_, U>, list: u32) -> (r: Result<u32, i32>)
    ensures
        r matches Ok(g) ==> (list as int) < m.prog.lists@.len() && ref_first_c(
            m.config().slots,
            m.prog.lists@[list as int]@,
            0,
        ) == Some(g as int),
        r matches Err(e) ==> !limit_code(e),
{
    let groups = group_list(m, list)?;
    let ghost cs = m.config().slots;
    // (A `for &g in groups` loop.)
    let mut k: usize = 0;
    while k < groups.len()
        invariant
            groups@ == m.prog.lists@[list as int]@,
            (list as int) < m.prog.lists@.len(),
            cs == m.config().slots,
            k <= groups@.len(),
            ref_first_c(cs, groups@, 0) == ref_first_c(cs, groups@, k as int),
        decreases groups@.len() - k,
    {
        let g = groups[k];
        let span = group_span(m, g)?;
        proof {
            lemma_ref_span(m, g as int);
        }
        if span.is_some() {
            return Ok(g);
        }
        k += 1;
    }
    // (`groups.last().copied().ok_or(INTERNAL)`; here `k` is the length.)
    if k > 0 {
        Ok(groups[k - 1])
    } else {
        Err(INTERNAL)
    }
}

/// Group `g`'s span in the state model's slots is its span in the
/// machine's (VS-ref).
proof fn lemma_ref_span<U: CodeUnit>(m: &Machine<'_, '_, U>, g: int)
    ensures
        ref_in(m.config().slots, g) == (0 <= g && 2 * g + 1 < m.slots_view().len()),
        ref_span_c(m.config().slots, g) == match group_span_spec(m.slots_view(), g) {
            Some((b, e)) => Some((b as int, e as int)),
            None => None::<(int, int)>,
        },
{
}

/// A reference with the case options `case` steps as the state model
/// says ([`backref`]): a case-sensitive one (VS-ref), a caseless one
/// outside UTF and UCP mode (VS-ref-i), or one in them under any case
/// options (VS-ref-iU, VS-refc), `CASELESS_RESTRICT` included.
pub(crate) open spec fn ref_case_on<U>(prog: Program<U>, case: Option<unicode::CaseOpts>) -> bool {
    case is None || ref_fold_ok(prog) || refu_ok(prog)
}

/// `\n` and `\k<name>`: the text group `group` captured, from the whole
/// subject, matched at the current position (upstream's `match_ref`),
/// caselessly with `case`.
fn backref<U: CodeUnit>(m: &mut Machine<'_, '_, U>, group: u32, case: Option<unicode::CaseOpts>) -> (r: Result<
    Step,
    i32,
>)
    requires
        old(m).window(),
    ensures
        r is Ok ==> final(m).same_run(old(m)),
        case is None && r is Ok ==> (r matches Ok(Step::Next)) == backref_spec(
            old(m).input.subject@,
            old(m).whole@,
            old(m).slots_view(),
            group as int,
            old(m).pos as int,
            old(m).prog.compile_options & options::MATCH_UNSET_BACKREF != 0,
        ),
        r matches Ok(s) ==> s is Fail || (s is Next && old(m).pos <= final(m).pos && final(m).pos <= old(m).whole@.len()),
        // The state model's step (VS-ref, VS-ref-i for a caseless one
        // outside UTF and UCP mode, VS-ref-iU and VS-refc for one in them
        // under `case`): where `spec_refc::ref_end_o` says, the rest of
        // what it reads kept, and nothing charged.
        ref_case_on(*old(m).prog, case) && r is Ok ==> ref_in(old(m).config().slots, group as int)
            && final(m).kept_cfg(old(m)) && match super::spec_refc::ref_end_o(
            *old(m).prog,
            view_c(old(m)),
            old(m).config(),
            group as int,
            case,
        ) {
            Some(e) => r == Ok::<Step, i32>(Step::Next) && final(m).pos == e,
            None => r == Ok::<Step, i32>(Step::Fail),
        },
        ref_case_on(*old(m).prog, case) ==> final(m).quiet(old(m), r),
{
    proof {
        reveal(super::spec::literal_spec);
        lemma_ref_span(old(m), group as int);
    }
    // (`let Some((s, e)) = group_span(m, group)? else`.)
    let (s, e) = match group_span(m, group)? {
        Some(span) => span,
        None => {
            if m.prog.compile_options & options::MATCH_UNSET_BACKREF != 0 {
                return Ok(Step::Next);
            }
            // Upstream's `CHECK_PARTIAL` after any failed reference: at the
            // end, a reference to an unset group is a partial match too
            // (#257). The compiler skips a reference repeated from zero when
            // its group is unset, as upstream does, so that one never gets
            // here.
            if m.pos >= m.input.subject.len() {
                m.end_reached(m.pos);
            }
            return Ok(Step::Fail);
        },
    };
    if s > e || e > m.whole.len() {
        return Ok(Step::Fail);
    }
    let pos = m.pos;
    if let Some(opts) = case {
        return match unicode::caseless_backref(m, s, e, pos, opts)? {
            Some(end) => m.advance(end - pos),
            None => Ok(Step::Fail),
        };
    }
    // (`let Some(text) = m.whole.get(s..e) else`.)
    let text = match units_at(m.whole, s, e) {
        Some(t) => t,
        None => return Ok(Step::Fail),
    };
    let end = pos.checked_add(text.len()).ok_or(INTERNAL)?;
    // (`let Some(here) = m.input.subject.get(pos..end) else`.)
    let here = match units_at(m.input.subject, pos, end) {
        Some(h) => h,
        None => {
            // The subject runs out: a partial match if what is left
            // matches. Only partial matching reads the rest, so without it
            // a reference fails here in constant time, as upstream's
            // length check does (#308).
            if m.partial != super::exec::PartialMode::Off {
                let rest = suffix(m.input.subject, pos).ok_or(INTERNAL)?;
                if starts_with(text, rest) {
                    m.end_reached(m.input.subject.len());
                }
            }
            return Ok(Step::Fail);
        },
    };
    if slices_equal(text, here) {
        m.advance(text.len())
    } else {
        Ok(Step::Fail)
    }
}

/// A `u32` operand as an index.
fn idx(v: u32) -> (r: Result<usize, i32>)
    ensures
        r matches Ok(i) ==> i == v,
        r matches Err(e) ==> e == INTERNAL,
{
    usize::try_from(v).map_err(|_| INTERNAL)
}

} // verus!

#[cfg(test)]
mod tests {
    use super::super::exec::tests::{one_table_entry, pad_core, with_machine};
    use super::*;
    use crate::budget::{self, Budget};

    // A simple positive lookahead matched with a frame below it, its two
    // trail entries due on a full trail of 16. The trail then grows to at
    // least 18, a floor step past 16. With the script-run table in place
    // the limit leaves room for less than 2 entries; without it, for 2.
    // The table gives way and both entries go on (`trail_charged` takes
    // the room as every other growth does).
    #[test]
    fn a_full_trail_growth_after_a_simple_lookahead_lets_the_tables_give_way() {
        let undo = size_of::<Undo>();
        with_machine(b"xxxy", Budget::new(u32::MAX, u32::MAX, 1), |m| {
            m.state.stack.push(Frame::Choice {
                pc: 0,
                pos: 0,
                trail: 0,
            });
            let mut trail = Vec::with_capacity(16);
            trail.resize(16, Undo::Start { old: 0 });
            m.state.trail = trail;
            assert_eq!(
                budget::capacity(&m.state.trail),
                16,
                "trail capacity: got = {}, wanted = 16",
                budget::capacity(&m.state.trail)
            );
            let table = one_table_entry(m);
            pad_core(m, 1024 - 2 * undo, table);
            m.heap_slack = 0;
            assert_eq!(ahead_matched(m, 2), Ok(()));
            assert_eq!(m.state.trail.len(), 18);
            assert_eq!(m.state.runs.bytes(), 0, "the table gave way");
            assert!(
                budget::capacity(&m.state.trail) >= 18,
                "trail capacity: got = {}, wanted >= 18",
                budget::capacity(&m.state.trail)
            );
        });
    }
}
