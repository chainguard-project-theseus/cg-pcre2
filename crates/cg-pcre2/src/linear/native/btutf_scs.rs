//! The UTF read set over scan_substring and non-atomic lookaround steps
//! (BT-scs-u part a, #2334; proof and spec only).
//!
//! `btutf::lemma_run_view_cv` carries a run of `btsim::nonutf(p)` whose
//! reads are below 0x80 (`btutf::reads_ascii`) to the run of `p` itself.
//! Where the group's step and the assertion condition's are `Stuck`,
//! `spec::vm_run_cv` falls through to a non-atomic lookaround's step
//! (`spec_napl::napl_step`, for `spec_napl::napl_cost`), then, where that
//! is `Stuck` and no variable-length lookbehind steps
//! (`spec_vlb::vlb_step`), to a scan_substring's (`spec_scs::scs_step`,
//! for `spec_scs::scs_cost`, over the view it leaves in force), else to
//! the variable-length lookbehind's. [`reads_nsv`] is the read set of that
//! fall-through, in the same order:
//!
//! - a non-atomic lookaround's steps read no unit: the reads of where they
//!   go (its `LookEnd` pushes the closed marker, `spec_napl::closed_mark`,
//!   which the scan of a later group's end skips, `spec_napl::top_open`);
//! - a scan_substring's steps read no unit either: its `LookStart` goes
//!   into the body over the cut view (`spec_scs::cut_scs`), its `LookEnd`
//!   on over the view its restore marker puts back
//!   (`spec_scs::back_view`), and the reads are of where they go, over
//!   those views;
//! - a variable-length lookbehind's are `btutf_vlb::reads_vlb`, unchanged.
//!
//! [`reads_nsv`] asks that only of a program with a scan_substring or a
//! `spec_napl::look_n_at` lookaround ([`has_nsl`], [`reads_nsl`]); of any
//! other it is `btutf_vlb::reads_vlb` ([`lemma_reads_nsv_vlb`]), so that
//! every proof over `reads_vlb` carries over with no premise on the
//! stack. [`mark_ok`] is what `btutf::reads_back`'s mark arm admits
//! besides the marks it admitted before: the marks of those lookarounds,
//! and, in such a program, the restore and closed markers, all of which
//! `spec::vm_back_cv` pops as a group's mark, over `spec_scs::back_view`.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btutf::{reads_ascii, reads_back};
#[cfg(verus_keep_ghost)]
use super::btutf_vlb::reads_vlb;
#[cfg(verus_keep_ghost)]
use crate::vm::prog::{Inst, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{AttemptView, ChoiceC, Config, GroupNext, MarkKind};
#[cfg(verus_keep_ghost)]
use crate::vm::spec_napl::{look_n_at, napl_cost, napl_step};
#[cfg(verus_keep_ghost)]
use crate::vm::spec_scs::{ScsNext, scs_at, scs_cost, scs_step};
#[cfg(verus_keep_ghost)]
use crate::vm::spec_vlb::{look_v_at, vlb_step};
#[cfg(verus_keep_ghost)]
use crate::vm::spec_vlbu::vlb_window;

verus! {

/// What `spec::vm_run_cv` reads where the group's step and the assertion
/// condition's are `Stuck` (BT-scs-u), from `c` over `stack` with `fuel`
/// past the step's one unit, as `btutf::reads_grp` takes it (so each
/// step's cost less one: `spec_napl::napl_cost`, `spec_scs::scs_cost`).
/// In a program with no scan_substring and no `spec_napl::look_n_at`
/// lookaround ([`has_nsl`] false), `btutf_vlb::reads_vlb`, as before
/// ([`lemma_reads_nsv_vlb`]); in one with either, [`reads_nsl`].
///
/// Opaque, so that the proofs that unfold `btutf::reads_grp` do not carry
/// the steps ([`lemma_reads_nsv`] states it).
#[verifier::opaque]
pub(crate) open spec fn reads_nsv(q: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat) -> bool
    decreases fuel, 4nat,
{
    if has_nsl(q) {
        reads_nsl(q, v, c, stack, fuel)
    } else {
        reads_vlb(q, v, c, stack, fuel)
    }
}

/// [`reads_nsv`] in a program with a scan_substring or a
/// `spec_napl::look_n_at` lookaround, mirroring `spec::vm_run_cv`'s
/// fall-through:
///
/// - at a `spec_vlb::look_v_at` lookbehind's `LookStart`, its window
///   (`spec_vlbu::vlb_window`), as `btutf_vlb::reads_vlb` asks, at any
///   fuel;
/// - with the fuel of `spec_napl::napl_cost` (`vm_run_cv` ends with none
///   before it tries the others): where `spec_napl::napl_step` goes, the
///   reads of where it goes (a non-atomic lookaround's `LookEnd` pushes
///   the closed marker, `spec_napl::closed_mark`, and a later group end's
///   scan skips the span it closes, `spec_napl::top_open`);
/// - where that is `Stuck` and `spec_vlb::vlb_step` is too, with the fuel
///   of `spec_scs::scs_cost`, the reads of where `spec_scs::scs_step`
///   goes, over the view it leaves in force (`spec_scs::cut_scs` into a
///   body, the view the restore marker puts back past its `LookEnd`), or
///   of where it backtracks, over the view in force;
/// - where `spec_vlb::vlb_step` is not `Stuck`, `btutf_vlb::reads_vlb`.
///
/// Part of `btutf::reads_ascii`'s recursion once `btutf::reads_grp`
/// calls [`reads_nsv`]: one below it, and above `btutf_vlb::reads_vlb`,
/// which it calls at the same fuel.
pub(crate) open spec fn reads_nsl(q: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat) -> bool
    decreases fuel, 3nat,
{
    let ne = (napl_cost(q, c) - 1) as nat;
    let se = (scs_cost(q, c) - 1) as nat;
    &&& look_v_at(q, c.pc) ==> vlb_window(q, v, c)
    &&& fuel >= ne ==> match napl_step(q, v, c, stack) {
        GroupNext::Go(n, st) => reads_ascii(q, v, n, st, (fuel - ne) as nat),
        GroupNext::Back(st) => reads_back(q, v, st, (fuel - ne) as nat),
        GroupNext::Stuck => if vlb_step(q, v, c, stack) is Stuck {
            fuel >= se ==> match scs_step(q, v, c, stack) {
                ScsNext::Go(w, n, st) => reads_ascii(q, w, n, st, (fuel - se) as nat),
                ScsNext::Back(st) => reads_back(q, v, st, (fuel - se) as nat),
                ScsNext::Stuck => true,
            }
        } else {
            reads_vlb(q, v, c, stack, fuel)
        },
    }
}

/// [`reads_nsv`], unfolded once.
pub(crate) proof fn lemma_reads_nsv(q: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    ensures
        reads_nsv(q, v, c, stack, fuel) == if has_nsl(q) {
            reads_nsl(q, v, c, stack, fuel)
        } else {
            reads_vlb(q, v, c, stack, fuel)
        },
{
    reveal_with_fuel(reads_nsv, 1);
}

/// In a program with no `spec_napl::look_n_at` lookaround and no
/// scan_substring, [`reads_nsv`] is `btutf_vlb::reads_vlb`, so every
/// proof over `reads_vlb` carries over.
pub(crate) proof fn lemma_reads_nsv_vlb(q: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        crate::vm::spec_napl::no_look_n(q),
        crate::vm::spec_scs::no_scs(q),
    ensures
        reads_nsv(q, v, c, stack, fuel) == reads_vlb(q, v, c, stack, fuel),
{
    lemma_reads_nsv(q, v, c, stack, fuel);
}

/// Where a non-atomic lookaround's step is `Stuck` and a variable-length
/// lookbehind's is not (its `LookStart`, or a `LookEnd` ending it: the
/// callers in `btvlbu`, whose programs may hold a scan_substring),
/// [`reads_nsv`] is `btutf_vlb::reads_vlb`, which asks the window too:
/// where the fuel is short of a `LookStart`'s `spec_napl::napl_cost`, it
/// is short of its `spec_vlb::vlb_extra` too.
pub(crate) proof fn lemma_reads_nsv_vstep(q: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        0 <= c.pc < q.insts@.len(),
        napl_step(q, v, c, stack) is Stuck,
        !(vlb_step(q, v, c, stack) is Stuck),
    ensures
        reads_nsv(q, v, c, stack, fuel) == reads_vlb(q, v, c, stack, fuel),
{
    lemma_reads_nsv(q, v, c, stack, fuel);
    super::btutf_vlb::lemma_reads_vlb(q, v, c, stack, fuel);
    reveal(crate::vm::spec_vlb::vlb_extra);
}

/// [`reads_nsv`] holds where none of its steps goes anywhere, off a
/// `spec_vlb::look_v_at` lookbehind's `LookStart` (what the code's group
/// templates, which take none, keep).
pub(crate) proof fn lemma_reads_nsv_stuck(q: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        !look_v_at(q, c.pc),
        napl_step(q, v, c, stack) is Stuck,
        vlb_step(q, v, c, stack) is Stuck,
        scs_step(q, v, c, stack) is Stuck,
    ensures
        reads_nsv(q, v, c, stack, fuel),
{
    lemma_reads_nsv(q, v, c, stack, fuel);
    super::btutf_vlb::lemma_reads_vlb_stuck(q, v, c, stack, fuel);
}

/// In a program of `btutfg::anchors_okg` (the plain route's, `btcut`'s),
/// [`reads_nsv`] is `btutf_vlb::reads_vlb` ([`lemma_okg_nsl`]), which
/// holds at every instruction (`btutf_vlb::lemma_okg_no_vlb`).
pub(crate) proof fn lemma_okg_nsv(q: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        super::btutfg::anchors_okg(q),
    ensures
        crate::vm::spec_napl::no_look_n(q),
        crate::vm::spec_scs::no_scs(q),
        reads_nsv(q, v, c, stack, fuel) == reads_vlb(q, v, c, stack, fuel),
        0 <= c.pc < q.insts@.len() ==> reads_nsv(q, v, c, stack, fuel),
{
    lemma_okg_nsl(q, c, MarkKind::Look);
    lemma_reads_nsv_vlb(q, v, c, stack, fuel);
    super::btutf_vlb::lemma_okg_no_vlb(q, v, c, stack, fuel);
}


/// The marks `btutf::reads_back`'s mark arm admits besides an atomic
/// group's and a `spec::look_gc_at` or `spec_vlb::look_v_at` lookaround's
/// (BT-scs-u): a scan_substring's (`spec_scs::scs_at`) and a non-atomic
/// lookaround's (`spec_napl::look_n_at`), and, in a program with either
/// ([`has_nsl`]), the markers at an instruction below 0, a closed
/// marker's -1 (`spec_napl::closed_mark`) and a restore marker's -2 to -5
/// (`spec_scs::restore_mark`). None is a negative lookaround's or a
/// condition's (`spec::mark_neg`, `spec::mark_cond`), so
/// `spec::vm_back_cv` pops each, over `spec_scs::back_view`
/// ([`lemma_mark_ok`]). In a program with neither, none is admitted
/// ([`lemma_no_mark_ok`]), so the proofs over the marks admitted before
/// see only those.
pub(crate) open spec fn mark_ok(q: Program<u8>, x: Config, k: MarkKind) -> bool {
    &&& k is Look
    &&& scs_at(q, x.pc) || look_n_at(q, x.pc) || (x.pc < 0 && has_nsl(q))
}

/// `q` has a scan_substring or a `spec_napl::look_n_at` lookaround: the
/// programs whose runs push restore and closed markers.
pub(crate) open spec fn has_nsl(q: Program<u8>) -> bool {
    !(crate::vm::spec_scs::no_scs(q) && crate::vm::spec_napl::no_look_n(q))
}

/// In a program with no scan_substring and no `spec_napl::look_n_at`
/// lookaround, no mark is [`mark_ok`].
pub(crate) proof fn lemma_no_mark_ok(q: Program<u8>, x: Config, k: MarkKind)
    requires
        crate::vm::spec_scs::no_scs(q),
        crate::vm::spec_napl::no_look_n(q),
    ensures
        !mark_ok(q, x, k),
{
    if 0 <= x.pc < q.insts@.len() {
        assert(!scs_at(q, x.pc));
        assert(!look_n_at(q, x.pc));
    }
}

/// A program of `btutfg::anchors_okg` (the plain route's, `btcut`'s) has
/// no `spec_napl::look_n_at` lookaround and no scan_substring: its
/// `LookStart`s are one-step lookarounds and groups, each atomic or
/// negative. So no mark is [`mark_ok`].
pub(crate) proof fn lemma_okg_nsl(q: Program<u8>, x: Config, k: MarkKind)
    requires
        super::btutfg::anchors_okg(q),
    ensures
        crate::vm::spec_napl::no_look_n(q),
        crate::vm::spec_scs::no_scs(q),
        !mark_ok(q, x, k),
{
    assert forall|j: int| 0 <= j < q.insts@.len() implies !#[trigger] look_n_at(q, j) by {
        if q.insts@[j] is LookStart {
            assert(super::btutf::look1_utf_at(q, j) || crate::vm::spec::look_g_at(q, j));
        }
    }
    assert forall|j: int| 0 <= j < q.insts@.len() implies !#[trigger] scs_at(q, j) by {
        if q.insts@[j] is LookStart {
            assert(super::btutf::look1_utf_at(q, j) || crate::vm::spec::look_g_at(q, j));
        }
    }
    lemma_no_mark_ok(q, x, k);
}

/// A [`mark_ok`] mark is no negative lookaround's and no condition's, so
/// backtracking pops it; the view below it is `v` unless it is a restore
/// marker (`spec_scs::lemma_back_view`).
pub(crate) proof fn lemma_mark_ok(q: Program<u8>, x: Config, k: MarkKind, v: AttemptView<u8>)
    requires
        mark_ok(q, x, k),
    ensures
        !crate::vm::spec::mark_neg(q, x, k),
        !crate::vm::spec::mark_cond(q, x, k),
        !crate::vm::spec_scs::is_restore(ChoiceC::Mark(x, k)) ==> crate::vm::spec_scs::back_view(
            v,
            ChoiceC::Mark(x, k),
        ) == v,
        x.pc >= 0 ==> !crate::vm::spec_scs::is_restore(ChoiceC::Mark(x, k)),
{
    if !crate::vm::spec_scs::is_restore(ChoiceC::Mark(x, k)) {
        crate::vm::spec_scs::lemma_back_view(v, ChoiceC::Mark(x, k));
    }
    if 0 <= x.pc < q.insts@.len() {
        if let Inst::LookStart { look, cond_no, .. } = q.insts@[x.pc] {
            assert(!look.negated && cond_no is None);
        }
    }
}

// ---- The read facts (what part b's bridge consumes) ----
/// A non-atomic lookaround's step reads no unit: in a program with one
/// ([`has_nsl`]), where [`reads_nsv`] holds with the fuel of
/// `spec_napl::napl_cost`, the reads of where `spec_napl::napl_step`
/// goes, or of where it backtracks, hold over the same view.
pub(crate) proof fn lemma_nsl_napl(q: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        has_nsl(q),
        reads_nsv(q, v, c, stack, fuel),
        fuel >= napl_cost(q, c) - 1,
    ensures
        napl_step(q, v, c, stack) matches GroupNext::Go(n, st) ==> reads_ascii(
            q,
            v,
            n,
            st,
            (fuel - (napl_cost(q, c) - 1)) as nat,
        ),
        napl_step(q, v, c, stack) matches GroupNext::Back(st) ==> reads_back(q, v, st, (fuel - (napl_cost(q, c) - 1)) as nat),
{
    lemma_reads_nsv(q, v, c, stack, fuel);
    assert(reads_nsl(q, v, c, stack, fuel));
    let ne = (napl_cost(q, c) - 1) as nat;
    match napl_step(q, v, c, stack) {
        GroupNext::Go(n, st) => {
            assert(reads_ascii(q, v, n, st, (fuel - ne) as nat));
        },
        GroupNext::Back(st) => {
            // `btutf::reads_back` is opaque and in `reads_nsl`'s
            // recursion: its fuel ties the call in the unfolded body to
            // this one.
            reveal_with_fuel(reads_back, 1);
            assert(reads_back(q, v, st, (fuel - ne) as nat));
        },
        GroupNext::Stuck => {},
    }
}

/// A non-atomic lookaround's `LookEnd` reads no unit: where the
/// `spec_napl::top_open` mark (at `t`) is the `spec_napl::look_n_at`
/// lookaround's it ends, the reads go on past it at the mark's position,
/// over the same view, with the closed marker (`spec_napl::closed_mark`)
/// pushed over the span it closes.
pub(crate) proof fn lemma_nsl_napl_end(q: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat, t: int)
    requires
        has_nsl(q),
        reads_nsv(q, v, c, stack, fuel),
        0 <= c.pc < q.insts@.len(),
        q.insts@[c.pc] is LookEnd,
        t == crate::vm::spec_napl::top_open(stack, true),
        0 <= t < stack.len(),
        stack[t] is Mark,
        look_n_at(q, crate::vm::spec::snap(stack[t]).pc),
        q.insts@[crate::vm::spec::snap(stack[t]).pc]->end as int == c.pc,
    ensures
        reads_ascii(
            q,
            v,
            crate::vm::spec::moved(c, c.pc + 1, crate::vm::spec::snap(stack[t]).pos),
            stack.push(crate::vm::spec_napl::closed_mark(c, t)),
            fuel,
        ),
{
    reveal(napl_step);
    lemma_nsl_napl(q, v, c, stack, fuel);
}

/// A scan_substring's `LookStart` reads no unit (it reads only slots,
/// `spec_scs::scs_span_at`): in a program with one, where [`reads_nsv`]
/// holds with the fuel of `spec_scs::scs_cost`, the reads of its body
/// hold over the cut view (`spec_scs::cut_scs`), with its mark and the
/// restore marker of `v` pushed; where its list has no set group, the
/// reads of where it backtracks.
pub(crate) proof fn lemma_nsl_scs_start(q: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        has_nsl(q),
        reads_nsv(q, v, c, stack, fuel),
        scs_at(q, c.pc),
        fuel >= 2,
    ensures
        crate::vm::spec_scs::scs_span_at(q, c) matches Some(Some((from, to))) ==> (v.floor <= from <= to <= v.end && to
            <= v.whole.len() ==> reads_ascii(
            q,
            crate::vm::spec_scs::cut_scs(v, to),
            crate::vm::spec::moved(c, c.pc + 1, from),
            stack.push(ChoiceC::Mark(c, MarkKind::Look)).push(
                crate::vm::spec_scs::restore_mark(c, v.s.len() as int, v.noteol, v.in_scs),
            ),
            (fuel - 2) as nat,
        )),
        crate::vm::spec_scs::scs_span_at(q, c) == Some(None::<(int, int)>) ==> reads_back(q, v, stack, (fuel - 2) as nat),
{
    crate::vm::spec_scs::lemma_scs_apart(q, c.pc);
    crate::vm::spec_scs::lemma_scs_look_start(q, v, c, stack);
    reveal(napl_step);
    reveal(crate::vm::spec_vlb::vlb_step);
    assert(!look_v_at(q, c.pc));
    assert(napl_step(q, v, c, stack) is Stuck);
    assert(vlb_step(q, v, c, stack) is Stuck);
    lemma_reads_nsv(q, v, c, stack, fuel);
    if crate::vm::spec_scs::scs_span_at(q, c) == Some(None::<(int, int)>) {
        assert(scs_step(q, v, c, stack) == ScsNext::<u8>::Back(stack));
        assert(reads_nsl(q, v, c, stack, fuel));
        // `btutf::reads_back` is opaque and in `reads_nsl`'s recursion:
        // its fuel ties the call in the unfolded body to this one.
        reveal_with_fuel(reads_back, 1);
        assert(reads_back(q, v, stack, (fuel - 2) as nat));
    }
}

/// A scan_substring's `LookEnd` reads no unit: where the
/// `spec_napl::top_open` mark (at `t`) is the [`spec_scs::scs_at`]
/// lookaround's it ends, with its restore marker just above, and no
/// variable-length lookbehind steps, the reads go on past it at the
/// mark's position over the view that restore marker puts back
/// (`spec_scs::rs_view`, with `NOTEOL` off), with the restore marker of
/// `v` and the closed marker pushed.
pub(crate) proof fn lemma_nsl_scs_end(q: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat, t: int)
    requires
        has_nsl(q),
        reads_nsv(q, v, c, stack, fuel),
        0 <= c.pc < q.insts@.len(),
        q.insts@[c.pc] is LookEnd,
        t == crate::vm::spec_napl::top_open(stack, true),
        0 <= t && t + 1 < stack.len(),
        crate::vm::spec_scs::is_restore(stack[t + 1]),
        stack[t] is Mark,
        scs_at(q, crate::vm::spec::snap(stack[t]).pc),
        q.insts@[crate::vm::spec::snap(stack[t]).pc]->end as int == c.pc,
        vlb_step(q, v, c, stack) is Stuck,
        fuel >= 1,
    ensures
        reads_ascii(
            q,
            AttemptView { noteol: false, ..crate::vm::spec_scs::rs_view(v, crate::vm::spec::snap(stack[t + 1])) },
            crate::vm::spec::moved(c, c.pc + 1, crate::vm::spec::snap(stack[t]).pos),
            stack.push(crate::vm::spec_scs::restore_mark(c, v.s.len() as int, false, true)).push(
                crate::vm::spec_napl::closed_mark(c, t),
            ),
            (fuel - 1) as nat,
        ),
{
    crate::vm::spec_scs::lemma_scs_apart(q, crate::vm::spec::snap(stack[t]).pc);
    crate::vm::spec_scs::lemma_scs_look_end(q, v, c, stack, t);
    reveal(crate::vm::spec_scs::back_view);
    reveal(napl_step);
    assert(napl_step(q, v, c, stack) is Stuck);
    lemma_reads_nsv(q, v, c, stack, fuel);
}

/// In a program with a scan_substring or a `spec_napl::look_n_at`
/// lookaround, the restore and closed markers its steps push are
/// [`mark_ok`], so `btutf::reads_back` admits them.
pub(crate) proof fn lemma_mark_ok_markers(q: Program<u8>, c: Config, len: int, noteol: bool, in_scs: bool, t: int)
    requires
        has_nsl(q),
    ensures
        crate::vm::spec_scs::restore_mark(c, len, noteol, in_scs) matches ChoiceC::Mark(x, k) && mark_ok(q, x, k),
        crate::vm::spec_napl::closed_mark(c, t) matches ChoiceC::Mark(x, k) && mark_ok(q, x, k),
{
}

/// Backtracking onto a marker reads no unit: in a program with a
/// scan_substring or a `spec_napl::look_n_at` lookaround,
/// `btutf::reads_back` onto a restore marker is the reads below it over
/// the view it puts back (`spec_scs::rs_view`, as `spec::vm_back_cv`'s
/// `spec_scs::back_view`), and onto a closed marker the reads below it
/// over the same view.
pub(crate) proof fn lemma_back_markers(q: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, fuel: nat)
    requires
        has_nsl(q),
        stack.len() > 0,
        fuel > 0,
    ensures
        crate::vm::spec_scs::is_restore(stack.last()) ==> reads_back(q, v, stack, fuel) == reads_back(
            q,
            crate::vm::spec_scs::rs_view(v, crate::vm::spec::snap(stack.last())),
            stack.drop_last(),
            (fuel - 1) as nat,
        ),
        crate::vm::spec_napl::is_closed(stack.last()) ==> reads_back(q, v, stack, fuel) == reads_back(
            q,
            v,
            stack.drop_last(),
            (fuel - 1) as nat,
        ),
{
    reveal_with_fuel(reads_back, 1);
}

// ---- The converse read facts (BT-scs-u part b, #2344) ----
/// A scan_substring's step reads no unit, the other way round (what the
/// native code's way at its `LookStart` or `LookEnd` keeps,
/// `btnative::way_reads`): in a `spec_scs::scs_prog` program, at a
/// [`spec_scs::scs_at`] lookaround's `LookStart` or at a `LookEnd`, where
/// `spec_scs::scs_step` is not `Stuck` and the fuel covers
/// `spec_scs::scs_cost`, the reads of where it goes (over the view it
/// leaves in force) or of where it backtracks give `btutf::reads_ascii`
/// at `c`. The group's, the condition's, the non-atomic lookaround's and
/// the variable-length lookbehind's steps are `Stuck` there (as
/// `spec_scs::lemma_run_csm_scs` has them; a `LookEnd` the step leaves
/// ends no group lookaround, `spec_scs::lemma_g_end_not_scs`), so the
/// reads are [`reads_nsl`]'s scan_substring arm.
pub(crate) proof fn lemma_scs_reads(q: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, f: nat)
    requires
        crate::vm::spec_scs::scs_prog(q),
        0 <= c.pc < q.insts@.len(),
        scs_at(q, c.pc) || q.insts@[c.pc] is LookEnd,
        !(scs_step(q, v, c, stack) is Stuck),
        f >= scs_cost(q, c),
        scs_step(q, v, c, stack) matches ScsNext::Go(w, n, st) ==> reads_ascii(q, w, n, st, (f - scs_cost(q, c)) as nat),
        scs_step(q, v, c, stack) matches ScsNext::Back(st) ==> reads_back(q, v, st, (f - scs_cost(q, c)) as nat),
    ensures
        super::btutf::reads_ascii(q, v, c, stack, f),
{
    crate::vm::spec_scs::lemma_scs_prog(q);
    crate::vm::spec_vlb::lemma_no_napl_vlb(q, v, c, stack);
    reveal(napl_step);
    if scs_at(q, c.pc) {
        crate::vm::spec_scs::lemma_scs_apart(q, c.pc);
    } else {
        // The step goes on: the `spec_napl::top_open` mark is a
        // scan_substring's this `LookEnd` ends, so no group lookaround
        // ends here.
        if crate::vm::spec_scs::g_end(q, c.pc) {
            reveal(scs_step);
            let t = crate::vm::spec_napl::top_open(stack, true);
            crate::vm::spec_scs::lemma_g_end_not_scs(q, crate::vm::spec::snap(stack[t]).pc, c.pc);
        }
        let i = crate::vm::spec::top_mark(stack, true);
        let t = crate::vm::spec_napl::top_open(stack, true);
        crate::vm::spec::lemma_top_mark(stack, true);
        crate::vm::spec_napl::lemma_top_open(stack, true);
        if 0 <= i < stack.len() {
            if let ChoiceC::Mark(m, _) = stack[i] {
                assert(!(crate::vm::spec::look_g_at(q, m.pc) && q.insts@[m.pc]->end as int == c.pc));
                assert(!crate::vm::spec::look_c_at(q, m.pc));
            }
        }
        if 0 <= t < stack.len() {
            if let ChoiceC::Mark(m, _) = stack[t] {
                assert(!(crate::vm::spec::look_g_at(q, m.pc) && q.insts@[m.pc]->end as int == c.pc));
                assert(!look_n_at(q, m.pc));
            }
        }
    }
    assert(crate::vm::spec::group_step(q, v, c, stack) is Stuck);
    assert(crate::vm::spec::cond_step(q, v, c, stack) is Stuck);
    assert(napl_step(q, v, c, stack) is Stuck);
    assert(!crate::vm::spec::look1_at(q, c.pc));
    assert(!look_v_at(q, c.pc));
    super::btutf::lemma_grp_reads(q, v, c, stack, f);
    let g = (f - 1) as nat;
    lemma_reads_nsv(q, v, c, stack, g);
    assert(has_nsl(q));
    let se = (scs_cost(q, c) - 1) as nat;
    match scs_step(q, v, c, stack) {
        ScsNext::Go(w, n, st) => {
            assert(reads_ascii(q, w, n, st, (g - se) as nat));
        },
        ScsNext::Back(st) => {
            // `btutf::reads_back` is opaque and in `reads_nsl`'s
            // recursion: its fuel ties the call in the unfolded body to
            // this one.
            reveal_with_fuel(reads_back, 1);
            assert(reads_back(q, v, st, (g - se) as nat));
        },
        ScsNext::Stuck => {},
    }
    assert(reads_nsl(q, v, c, stack, g));
    assert(super::btutf::grp_next_reads(q, v, c, stack, g));
}

/// A positive group lookaround's `LookEnd` in a program with a
/// scan_substring or a `spec_napl::look_n_at` lookaround reads no unit,
/// the other way round (`btnaplg::lemma_gend_step`'s landing): where
/// `spec_napl::napl_step` goes on to `n` over `s`, and `spec::group_step`
/// goes there too or is `Stuck` with `spec::cond_step`, the reads there
/// with one less give `btutf::reads_ascii` at `c` (the group's arm, or
/// [`reads_nsl`]'s non-atomic lookaround arm).
pub(crate) proof fn lemma_gend_reads(
    q: Program<u8>,
    v: AttemptView<u8>,
    c: Config,
    stack: Seq<ChoiceC>,
    f: nat,
    n: Config,
    s: Seq<ChoiceC>,
)
    requires
        has_nsl(q),
        0 <= c.pc < q.insts@.len(),
        q.insts@[c.pc] is LookEnd,
        f >= 1,
        napl_step(q, v, c, stack) == GroupNext::Go(n, s),
        !(crate::vm::spec::group_step(q, v, c, stack) is Stuck) ==> crate::vm::spec::group_step(q, v, c, stack)
            == GroupNext::Go(n, s),
        crate::vm::spec::group_step(q, v, c, stack) is Stuck ==> crate::vm::spec::cond_step(q, v, c, stack) is Stuck,
        reads_ascii(q, v, n, s, (f - 1) as nat),
    ensures
        reads_ascii(q, v, c, stack, f),
{
    super::btutf::lemma_grp_reads(q, v, c, stack, f);
    let g = (f - 1) as nat;
    if crate::vm::spec::group_step(q, v, c, stack) is Stuck {
        lemma_reads_nsv(q, v, c, stack, g);
        assert(!look_v_at(q, c.pc));
        assert(reads_nsl(q, v, c, stack, g));
    }
    assert(super::btutf::grp_next_reads(q, v, c, stack, g));
}

/// Backtracking onto a scan_substring's own mark reads no unit, the
/// other way round: the mark is [`mark_ok`] and positive, so
/// `btutf::reads_back` pops it over the same view, and the reads below
/// it with one less give it.
pub(crate) proof fn lemma_scs_mark_back(
    q: Program<u8>,
    v: AttemptView<u8>,
    rest: Seq<ChoiceC>,
    y: Config,
    kind: MarkKind,
    f: nat,
)
    requires
        scs_at(q, y.pc),
        kind is Look,
        f >= 1,
        reads_back(q, v, rest, (f - 1) as nat),
    ensures
        reads_back(q, v, rest.push(ChoiceC::Mark(y, kind)), f),
{
    lemma_mark_ok(q, y, kind, v);
    super::btutf::lemma_mark_reads(q, v, rest, y, kind, f);
}

// ---- The converse read facts of a non-atomic lookaround (BT-napl-u part b, #2359) ----
/// A non-atomic lookaround's step reads no unit, the other way round
/// (what the native code's way at a `spec_napl::look_n_at` lookaround's
/// `LookStart`, at a `LookEnd` or at an `AtomicEnd` keeps,
/// `btnative::way_reads`): in a program with one ([`has_nsl`]), where
/// `spec_napl::napl_step` goes to `n` over `s` or backtracks to `s`,
/// `spec::group_step` takes the same step or is `Stuck` beside
/// `spec::cond_step`, and the fuel covers `spec_napl::napl_cost`, the
/// reads of where it goes or backtracks with the cost less give
/// `btutf::reads_ascii` at `c`: the group's arm, or [`reads_nsl`]'s
/// non-atomic arm. [`lemma_gend_reads`] is its `LookEnd` case.
pub(crate) proof fn lemma_napl_reads(q: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, f: nat)
    requires
        has_nsl(q),
        0 <= c.pc < q.insts@.len(),
        look_n_at(q, c.pc) || q.insts@[c.pc] is LookEnd || q.insts@[c.pc] is AtomicEnd,
        // A lookbehind's walk back reads units (`btutfg::grp_back`; N-lb-w,
        // #2402: the caller's wide guard read them).
        super::btutfg::grp_back(q, v, c),
        !(napl_step(q, v, c, stack) is Stuck),
        f >= napl_cost(q, c),
        !(crate::vm::spec::group_step(q, v, c, stack) is Stuck) ==> crate::vm::spec::group_step(q, v, c, stack)
            == napl_step(q, v, c, stack) && napl_cost(q, c) == 1,
        crate::vm::spec::group_step(q, v, c, stack) is Stuck ==> crate::vm::spec::cond_step(q, v, c, stack) is Stuck,
        napl_step(q, v, c, stack) matches GroupNext::Go(n, s) ==> reads_ascii(q, v, n, s, (f - napl_cost(q, c)) as nat),
        napl_step(q, v, c, stack) matches GroupNext::Back(s) ==> reads_back(q, v, s, (f - napl_cost(q, c)) as nat),
    ensures
        reads_ascii(q, v, c, stack, f),
{
    if look_n_at(q, c.pc) {
        crate::vm::spec_napl::lemma_look_n_apart(q, c.pc);
    }
    super::btutf::lemma_grp_reads(q, v, c, stack, f);
    let g = (f - 1) as nat;
    if crate::vm::spec::group_step(q, v, c, stack) is Stuck {
        lemma_reads_nsv(q, v, c, stack, g);
        assert(!look_v_at(q, c.pc));
        let ne = (napl_cost(q, c) - 1) as nat;
        assert((g - ne) as nat == (f - napl_cost(q, c)) as nat);
        if napl_step(q, v, c, stack) is Back {
            // `btutf::reads_back` is opaque and in `reads_nsl`'s
            // recursion: its fuel ties the call in the unfolded body to
            // this one.
            reveal_with_fuel(reads_back, 1);
        }
        assert(reads_nsl(q, v, c, stack, g));
    } else if napl_step(q, v, c, stack) is Back {
        reveal_with_fuel(reads_back, 1);
    }
    assert(super::btutf::grp_next_reads(q, v, c, stack, g));
}

/// Backtracking onto a `spec_napl::look_n_at` lookaround's own mark reads
/// no unit, the other way round: the mark is [`mark_ok`] and positive, so
/// `btutf::reads_back` pops it over the same view, and the reads below it
/// with one less give it ([`lemma_scs_mark_back`]'s twin).
pub(crate) proof fn lemma_napl_mark_back(
    q: Program<u8>,
    v: AttemptView<u8>,
    rest: Seq<ChoiceC>,
    y: Config,
    kind: MarkKind,
    f: nat,
)
    requires
        look_n_at(q, y.pc),
        kind is Look,
        f >= 1,
        reads_back(q, v, rest, (f - 1) as nat),
    ensures
        reads_back(q, v, rest.push(ChoiceC::Mark(y, kind)), f),
{
    lemma_mark_ok(q, y, kind, v);
    super::btutf::lemma_mark_reads(q, v, rest, y, kind, f);
}

} // verus!
