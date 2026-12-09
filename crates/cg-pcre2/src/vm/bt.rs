//! The backtracking JIT's native attempt (BT1c, docs/jit.md
//! sections 3.1, 3.6 and 3.7; verus/theorems/JIT1.md
//! statement 14): in front of the VM in `exec::exec_inner`, past
//! `prepare` and the attempt's own match call, an eligible attempt runs
//! the program's native code (`linear::native::btemit`'s, mapped by the C
//! API on the proof `btcall::BtEncoded` carries).
//!
//! - **The code.** `pcre2_jit_compile` records the mapper
//!   ([`BtCell::record`]) and builds nothing. A later match call that
//!   reaches the VM, once the program's VM work reaches [`MAKE_WORK`]
//!   (#2347), makes the code ([`bt_ask`]): an 8-bit program with no memo
//!   points that the encoder takes, every instruction a
//!   specified one (anchors and word boundaries among them, BT-WB), a
//!   state item or a case-sensitive `Backref` (BT3) or `BackrefList`
//!   (BT-reflist), and at least one a
//!   state item ([`bt_covered`]). A pattern matched a few times pays for
//!   none.
//! - **The call.** [`native_attempt`] takes an attempt when the call
//!   asked for native code (not `PCRE2_NO_JIT`, not partial), the attempt
//!   runs over the whole subject, the code's skip, if it has one, takes
//!   the attempt's unit ([`skip_rejects`]: the entry's skip runs from the
//!   call's start to the next unit it takes, bounded by the subject's
//!   end), and the limits leave a credit of more calls than the program
//!   has instructions (`btcall::calls_ok`). It fills the block
//!   ([`LeanBuf::fill`]: the length, and [`kept_words`]: the data words,
//!   and the unset and zero words the next start resets the variables
//!   from ([`lean_kept`]), unless the block holds them for the code;
//!   then [`refill_block`]: the credit, the heap room, the start offset,
//!   the flags (`NOTBOL` and `NOTEOL` among them), `\b`'s floor, the start
//!   and the last start, and for code without a skip the variables: the
//!   slots unset, the registers zero, the match start) and calls the code.
//!   Code with a skip sets the variables itself before its first attempt
//!   (`btcall::bt_block0`).
//! - **The lean entry** (BT-E, [`lean_run`]): one native search per call,
//!   whose block [`LeanBuf`] keeps between calls, tagged with its code's
//!   id ([`fresh_id`]), so a call on the same code writes only the call's
//!   words ([`refill_block`]).
//! - **The answer.** Status 0 or 1 is the state model's run within the
//!   credit's steps (`btcall::bt_searched`, for a search whose last start
//!   is the attempt's own); the slots are copied into the
//!   state, so the attempt answers as `attempt_ran_c` says. The credit
//!   ([`credit`]) is chosen so that `exec_room` holds of it, so a run that
//!   ended within it is one the VM's limits never stop
//!   (`exec::lemma_exec_room`): no limit error the VM would report is
//!   answered natively ([`no_limit`]).
//! - **A bail** (status 2) changes nothing but the native buffers: the
//!   VM runs the attempt from the state and the budget it was handed.
//!   A bail with fewer frames than the credit may have been the frame
//!   region filling, so the region grows 16x, from 64 KiB to 16 MiB, for the
//!   next attempt. The region is native scratch, not counted against the
//!   heap limit.
//! - **The search** (BT-F, JIT1.md statement 18): [`native_search`] runs
//!   every attempt from `input.at` to a last start in one call, the block
//!   filled and the credit computed once, and answers the leftmost start
//!   whose attempt matches, every attempt before it answering no match
//!   ([`fails_at`]); each attempt's calls come out of the one credit, so
//!   none is one the VM's limits stop. `exec::exec_range` takes it in
//!   front of the driver's bumpalong loop.
//! - **UTF programs.** With the bail class, a UTF program runs natively in
//!   both the search and the attempts, over any subject, its code bailing
//!   (status 3) at the first unit at or above 0x80 it reads: `.` reads the
//!   unit after the one it takes too (`btsim::peek_insns`), and a caseless
//!   backreference's compare answers such a subject unit against an ASCII
//!   group unit outside `K`, `k`, `S` and `s` as a mismatch instead
//!   (BT-ref-iU, #1440). In the search
//!   the driver's VM takes that start before the search goes on natively
//!   (#835, `Outcome::Skip`); in [`native_attempt`] the VM takes that
//!   attempt. Without the bail class, only the search runs it, and only
//!   when the rest of the subject is at most [`ASCII_MOST`] units, all
//!   below 0x80 ([`search_may_of`]), so a call reads at most that many to
//!   check them, however long the subject.
//!
//! Trusted (S-jit-9, widened): [`bt_of`], the cell holds only code made
//! from this program; [`run_bt`], the call through `dyn NativeBt`, which
//! answers as the C API's `exec::BtMap::run` ensures for the 8-bit
//! program and window these are; [`program8`], the `Any` downcast
//! [`make`] takes the 8-bit program by.

// Block words are below 4096, and a position fits in a word.
#![allow(clippy::cast_possible_truncation)]
// The verified code is written in the forms Verus specifies: `Vec` (whose
// view the contracts name) over slices, `match` over `if let`, `?` and
// `Option::map`, and nested `if`s around a call that mutates.
#![allow(
    clippy::ptr_arg,
    clippy::single_match,
    clippy::question_mark,
    clippy::manual_map,
    clippy::collapsible_if
)]

use std::any::Any;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, AtomicUsize, Ordering};

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use vstd::layout::size_of as spec_size_of;

use super::exec::{Bounds, CodeUnit, Input, Outcome, PartialMode};
use super::exec::{Inspected, fixed_heap};
#[cfg(verus_keep_ghost)]
use super::exec::{
    attempt_ran_c, attempt_unset, bounds_fit, exec_over, exec_room, fixed_bytes, lemma_exec_room,
    limit_code, slot_within, slots_c, slots_within, start_config, start_sized, start_view,
};
#[cfg(verus_keep_ghost)]
use super::exec::{attempt_ran_cm, attempt_ran_cv, ended_out, lemma_exec_room_cv, outcome_ended};
#[cfg(verus_keep_ghost)]
use super::exec::{lemma_attempt_ran_c_wt, lemma_attempt_ran_cv_wt, wt_outcome};
#[cfg(verus_keep_ghost)]
use super::prog::spec_slot_count;
use super::prog::{Condition, Inst, Look, LookKind, Program};
#[cfg(verus_keep_ghost)]
use super::spec::{
    ChoiceC, Found, cut_view, group_inst, look_g_at, look1_at, look1_inst, ref_inst, rep_local,
    specified, specified_c, specified_cg, specified_cl, specified_inst, state_inst, vm_run_c,
};
#[cfg(verus_keep_ghost)]
use super::spec::{
    Ended, no_verb, ref_any, refi_inst, refu_inst, specified_cv, verb_kind, vm_run_cv,
};
#[cfg(verus_keep_ghost)]
use super::spec::{cond_inst, count_inst, no_cond, plain};
#[cfg(verus_keep_ghost)]
use super::spec::{no_recurse, recurse_inst};
use super::stack::{Frame, MatchState, Undo};
use super::verify::VerifiedProgram;
use crate::budget::{self, Budget};
use crate::linear::native::BtLayout;
use crate::linear::native::btcall::BtPlan;
use crate::linear::native::btcall::verb_outcome;
#[cfg(verus_keep_ghost)]
use crate::linear::native::btcall::{
    bt_block0, bt_found, bt_kept, bt_searched, calls_ok, cut_fits, cut_searched, d0, fails_c,
    finds_c, lemma_block0_intro, lemma_bt_searched_at, u64s, unset_word, view_fits,
};
#[cfg(verus_keep_ghost)]
use crate::linear::native::btcall::{lemma_verb_searched_at, verb_ended};
use crate::linear::native::btenc::{
    B_AT, B_CALLS, B_END, B_ENDANCHORED, B_FLOOR, B_HEAP, B_HI, B_NOTBOL, B_NOTEMPTY,
    B_NOTEMPTY_ATSTART, B_NOTEOL, B_OFFSET, B_UNSET, B_ZERO, V0,
};
use crate::linear::native::btenc::{look_c_x, look_g_x, look1_x};
#[cfg(verus_keep_ghost)]
use crate::linear::native::btscope::ctx_given;
use crate::linear::native::btscope::{ctx_map, verb_kind_x};
#[cfg(verus_keep_ghost)]
use crate::linear::native::btutf::ascii_from as ascii_units_from;
use crate::linear::native::btvalidate::no_unit_x;
use crate::linear::native::{Mapper, NativeBt};
use crate::options::{
    ANCHORED, ENDANCHORED, FIRSTLINE, MATCH_INVALID_UTF, NO_JIT, PARTIAL_HARD, PARTIAL_SOFT,
};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::Width;

impl<U> std::fmt::Debug for BtCell<U> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("BtCell")
            .field("recorded", &self.mapper.get().is_some())
            .field("made", &self.code.get().map(Option::is_some))
            .finish_non_exhaustive()
    }
}

// A cache: two programs are equal whatever code either has made.
impl<U> PartialEq for BtCell<U> {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl<U> Eq for BtCell<U> {}

#[cfg(test)]
impl<U> BtCell<U> {
    /// Whether a mapper was recorded.
    pub(crate) fn recorded(&self) -> bool {
        self.mapper.get().is_some()
    }
}

verus! {

/// The native code `Mapper::map_bt` made, as the cell keeps it.
#[derive(Debug)]
pub(crate) struct NativeBox(Box<dyn NativeBt>);

/// A VM program's native code, made on demand: the mapper
/// `pcre2_jit_compile` recorded, how many match calls asked since, and the
/// code once made (`None` inside when nothing was made). The fields are
/// private, so a proof outside this module sees the cell as one opaque
/// value, and no contract reads what it holds but [`bt_of`]'s.
#[verifier::reject_recursive_types(U)]
pub(crate) struct BtCell<U> {
    mapper: OnceLock<&'static dyn Mapper>,
    asks: AtomicU32,
    /// The VM work of the calls that asked before the code was made, as
    /// the fast tier counts it ([`MAKE_WORK`], #2347).
    work: AtomicU64,
    lean: AtomicU32,
    /// The profile of a UTF program's attempts with conditions or counted
    /// groups ([`note_wide`]), and its decision.
    wide: AtomicU32,
    /// The profile of the native runs of a program with more than 16
    /// variables that bail on a full frame region ([`note_deep`]), and its
    /// decision.
    deep: AtomicU32,
    /// The profile of a `(*SKIP:NAME)` program's native runs that bail
    /// ([`note_skip`], #2246), and its decision.
    skip: AtomicU32,
    /// The profile turned the code off: calls go to the driver's routes
    /// as if none was made ([`bt_ask`]).
    off: AtomicBool,
    /// The code was made and the lean entry (BT-E) takes the calls: one
    /// load for the C API's check ([`lean_ready`]).
    ready: AtomicBool,
    /// Boxed: every program carries a cell, few make code.
    code: OnceLock<Option<Box<Bt<U>>>>,
}

impl<U> Default for BtCell<U> {
    fn default() -> Self {
        BtCell {
            mapper: OnceLock::new(),
            asks: AtomicU32::new(0),
            work: AtomicU64::new(0),
            lean: AtomicU32::new(0),
            wide: AtomicU32::new(0),
            deep: AtomicU32::new(0),
            skip: AtomicU32::new(0),
            off: AtomicBool::new(false),
            ready: AtomicBool::new(false),
            code: OnceLock::new(),
        }
    }
}

impl<U: CodeUnit> BtCell<U> {
    /// Records `mapper` for the program's native code
    /// (`pcre2_jit_compile`); the first mapper stays.
    pub(crate) fn record(&self, mapper: &'static dyn Mapper) {
        let _ = crate::lazy::set(&self.mapper, mapper);
    }

    /// Whether the code was made (`Some(false)`: it was refused).
    pub(crate) fn made(&self) -> Option<bool> {
        match self.code.get() {
            Some(code) => Some(code.is_some()),
            None => None,
        }
    }
}

/// The code for `vm`: emitted (layer 1, `btemit::emit`, which proves the
/// plan the block is filled from), and mapped (the C API maps the bytes
/// `btcall::BtEncoded` proves, JS5); `None` on an architecture the code
/// is not for, which is any but aarch64 and, with the `x86-jit` feature,
/// x86-64 (tested first, as the anchored tier's `native::encode` does, so
/// nothing is built there), for a
/// program of another width, that [`bt_covered`] does
/// not cover (tested before the emitter, so such a program builds
/// nothing), or that the emitter refuses. A program with memo points gets
/// code as any other (BT-memo, #1725): its attempts take it while
/// memoization warms up, within a cap ([`native_memo`], [`memo_cap`]);
/// a stateless one gets none (BT-stateless, #2196), as no route would run
/// its code.
fn make<U: CodeUnit>(vm: &VerifiedProgram<U>, mapper: &'static dyn Mapper) -> Option<Bt<U>> {
    if !cfg!(any(
        target_arch = "aarch64",
        all(target_arch = "x86_64", feature = "x86-jit")
    )) {
        return None;
    }
    let v8 = match program8(vm) {
        Some(v8) => v8,
        None => return None,
    };
    let p = v8.as_program();
    // K-look (#2195): `wf_ranges(p)`, which the wide view's route asks
    // (ghost only; compiles to nothing).
    v8.verified();
    let ctx = match bt_covered(p) {
        Some(c) => c,
        None => return None,
    };
    // BT-stateless (#2196): a stateless program's code serves only the
    // native searches, which refuse memo points (BT-memo); with memo
    // points it gets none and keeps the VM's routes.
    if vm.memo_plan().points() != 0 && crate::linear::native::btstateless::stateless_x(p) {
        return None;
    }
    // BT-ref-tk (#2095): a caseless backreference under Turkish casing
    // gets code only through the wide view (below), whose compare
    // carries Turkish casing; the program's own code refuses it.
    let looks = utf_looks_x(p);
    // BT-R-utf (#1784): a UTF `\R` too, whose lone form the view gives
    // as `NlWide` (`btnlu::nl_view_x`).
    let nlv = crate::linear::native::btnlu::nl_view_x(p);
    if !looks && !crate::linear::native::btwide::tk_ref_x(p) && !nlv {
        return None;
    }
    // BT-wide (#1825): a UTF program with a wide caseless item takes its
    // wide view's copy as its code's program where it can
    // (`btwide::wview_route`, only without `PCRE2_MATCH_INVALID_UTF`), so
    // that the code matches the wide characters rather than bail at
    // them; that code answers for it (`btcall::plan_view`,
    // `btcall::lemma_wcopy_searched`). Otherwise a program with an item
    // no unit passes keeps the VM, as before.
    let mut view: Option<Program<u8>> = None;
    if p.utf && (any_no_unit_x(p) || crate::linear::native::btwide::has_wide_x(p) || nlv) {
        if let Some(w) = crate::linear::native::btwide::wview_route(p) {
            if utf_looks_x(&w) && !any_no_unit_x(&w) {
                view = Some(w);
            }
        }
        if view.is_none() && any_no_unit_x(p) {
            return None;
        }
    }
    if many_pushed_vars_x(p) {
        return None;
    }
    let made = match &view {
        Some(w) => BtPlan::emit_view(v8, w),
        None => {
            // BT-ref-tk: without the view, the program's own code asks
            // `utf_looks` of it.
            if !looks {
                return None;
            }
            BtPlan::emit(v8, ctx)
        },
    };
    let (code, plan) = match made {
        Some(made) => made,
        None => return None,
    };
    let native = match mapper.map_bt(&code, p) {
        Some(n) => n.into_box(),
        None => return None,
    };
    Bt::new(vm, plan, NativeBox(native))
}

/// A route, not a proof (#1717, #1724): whether the program holds a
/// local item no unit passes ([`no_unit_x`]) anywhere. In UTF mode an
/// attempt that reaches such an item at a unit at or above 0x80 bails
/// there (status 3) and the VM runs the attempt again, which costs more
/// than the VM alone on subjects that hold the item's wide character
/// (+23% to +81% measured where the item was not the first test, #1721).
/// So [`make`] makes no code for such a UTF program and the VM takes it,
/// as it did before the item had native code; the native answer waits
/// for a wide-item template (#1717's later slices, #1724). Every property
/// layer 1 encodes (BT-prop, #1792; `btprop::prop_item_x`, a lone `Prop`
/// or a `RepeatOne`'s) counts too: an attempt that reaches one at a unit
/// at or above 0x80 bails and reruns on the VM, #1721's cost, so a UTF
/// program with a property stays on the VM, as before BT-prop, until a
/// template that decodes the wide character (#1825). Outside UTF mode a
/// property's code never bails and keeps it.
///
/// BT-propl (#2093): a property does not count where [`behind_guarded`]
/// holds of it, in a program with no recursion (the postcondition), and
/// neither does an item no unit passes. In UTF code a lookbehind of one
/// length above zero tests every unit its start walks back over and bails
/// at one at or above 0x80 before its body runs: a group's start puts
/// the wide guard (`btlookn::wguard_insns`) there wherever `btsim::gwide`
/// holds, which is the bail class and a length above zero
/// (`btsim::group_insns`, BT-lbu-c), and a one-step lookbehind tests the
/// unit before the position (a body of length 1) or takes the same guard
/// (`btsim::look_at_insns` with `btlookn::look1_wide`). The body of such
/// a lookbehind, with no lookahead between, reads only those units, so
/// the item's code never bails itself; the guard's bail is the one every
/// native UTF lookbehind pays. With recursion a call could enter the body
/// past the guard, so nothing is skipped there. The native code answers
/// as the VM whatever this route says (`BtPlan::emit`'s proofs): it
/// decides only which programs get code.
///
/// The walks back share one budget, [`ROUTE_FUEL`] instructions, so a
/// call reads at most `2 n + ROUTE_FUEL` instructions however the items
/// and lookarounds lie; once it runs out, an item no longer counts as
/// guarded and the program keeps the VM.
pub(crate) fn any_no_unit_x(p: &Program<u8>) -> (r: bool)
    ensures
        !r ==> forall|k: int|
            0 <= k < p.insts@.len() && crate::linear::native::btprop::prop_item(#[trigger] p.insts@[k])
                && p.insts@[k] is Prop ==> no_recurse(*p) && behind_guarded(*p, k),
{
    let n = p.insts.len();
    let norec = no_rec_x(p);
    let mut fuel: usize = ROUTE_FUEL;
    let mut pc: usize = 0;
    while pc < n
        invariant
            n == p.insts@.len(),
            pc <= n,
            norec == no_recurse(*p),
            forall|k: int|
                0 <= k < pc && crate::linear::native::btprop::prop_item(#[trigger] p.insts@[k])
                    && p.insts@[k] is Prop ==> norec && behind_guarded(*p, k),
        decreases n - pc,
    {
        if (no_unit_x(p, p.insts[pc]) || crate::linear::native::btprop::prop_item_x(p.insts[pc]))
            && (!norec || !behind_guarded_x(p, pc, &mut fuel))
        {
            return true;
        }
        pc += 1;
    }
    false
}

/// The instructions [`any_no_unit_x`]'s walks back ([`behind_guarded_x`])
/// read in all, which bounds the route's work at make time whatever the
/// program (#2093's review: a lookbehind of `k` items would otherwise
/// cost about `k * k / 2` reads). A program the census and the corpora
/// move takes a few dozen; one whose walks need more keeps the VM.
pub(crate) const ROUTE_FUEL: usize = 1 << 16;

/// The lookaround whose `LookStart` is at `j` encloses `pc`: it starts
/// before `pc` and its `LookEnd` is after it.
pub(crate) open spec fn look_encloses(p: Program<u8>, j: int, pc: int) -> bool {
    &&& 0 <= j < pc
    &&& p.insts@[j] matches Inst::LookStart { end, .. }
    &&& end > pc
}

/// The innermost lookaround enclosing `pc` starts at `j`: none that
/// encloses `pc` starts between them, so no lookahead lies between that
/// lookaround and `pc`.
pub(crate) open spec fn innermost_look(p: Program<u8>, j: int, pc: int) -> bool {
    &&& look_encloses(p, j, pc)
    &&& forall|i: int| j < i < pc ==> !#[trigger] look_encloses(p, i, pc)
}

/// A lookbehind of one length above zero: in UTF code, the lengths whose
/// start takes the wide guard (`btsim::gwide`'s `max > 0`; BT-lbu-c).
pub(crate) open spec fn fixed_behind(inst: Inst) -> bool {
    &&& inst matches Inst::LookStart { look, .. }
    &&& look.kind matches LookKind::Behind { min, max }
    &&& min == max
    &&& max > 0
}

/// BT-propl (#2093): the innermost lookaround enclosing `pc` is a
/// [`fixed_behind`] one.
pub(crate) open spec fn behind_guarded(p: Program<u8>, pc: int) -> bool {
    exists|j: int| #[trigger] innermost_look(p, j, pc) && fixed_behind(p.insts@[j])
}

/// [`behind_guarded`], checked within a budget (a route, BT-propl, #2093): the first
/// `LookStart` back from `pc` whose `LookEnd` lies past `pc` is the
/// innermost lookaround enclosing it. Each instruction walked over takes
/// one unit of `fuel`; with none left it answers `false` (not guarded)
/// and leaves `fuel` at 0, else it answers exactly.
pub(crate) fn behind_guarded_x(p: &Program<u8>, pc: usize, fuel: &mut usize) -> (r: bool)
    requires
        pc < p.insts@.len(),
    ensures
        r ==> behind_guarded(*p, pc as int),
        *final(fuel) > 0 ==> r == behind_guarded(*p, pc as int),
        *final(fuel) <= *old(fuel),
{
    let mut j: usize = pc;
    while j > 0
        invariant
            j <= pc,
            pc < p.insts@.len(),
            *fuel <= *old(fuel),
            forall|i: int| j <= i < pc ==> !#[trigger] look_encloses(*p, i, pc as int),
        decreases j,
    {
        if *fuel == 0 {
            return false;
        }
        *fuel -= 1;
        j -= 1;
        if let Inst::LookStart { look, end, .. } = p.insts[j] {
            if end as usize > pc {
                let r = match look.kind {
                    LookKind::Behind { min, max } => min == max && max > 0,
                    _ => false,
                };
                proof {
                    assert(innermost_look(*p, j as int, pc as int));
                    assert forall|i: int| #[trigger] innermost_look(*p, i, pc as int) implies i == j as int by {
                        if i < j as int {
                            assert(look_encloses(*p, j as int, pc as int));
                        } else if i > j as int {
                            assert(look_encloses(*p, i, pc as int));
                        }
                    }
                    if r {
                        assert(fixed_behind(p.insts@[j as int]));
                    } else {
                        assert(!fixed_behind(p.insts@[j as int]));
                    }
                }
                return r;
            }
        }
        proof {
            assert(!look_encloses(*p, j as int, pc as int));
        }
    }
    proof {
        assert forall|i: int| !#[trigger] innermost_look(*p, i, pc as int) by {
            if 0 <= i < pc as int {
                assert(!look_encloses(*p, i, pc as int));
            }
        }
    }
    false
}

/// The most variables a program whose code pushes frames gets native code
/// with ([`many_pushed_vars_x`], BT-vars, #1737).
pub(crate) const PUSH_VARS: u64 = 48;

/// A route, not a proof (#1737): whether the program has more than
/// [`PUSH_VARS`] variables (`2 (captures + 1) + regs + 1`) and an
/// instruction whose template may push a frame (a choice point, a
/// repeat's frame, a group's or a call's mark, a verb's, a condition's).
/// A push copies every variable into the frame and a pop copies them
/// back, about 0.6 ns a variable a push where the VM's frame costs about
/// 25 ns whatever the count, so past about 60 variables a call that
/// pushes on every step costs more than the VM alone (+2.6% at 63, +390%
/// at 243 over 1000 pushes, #1739). So [`make`] makes no code for such a
/// program and the VM takes it, as it did before BT-vars; a program that
/// pushes no frame keeps its code at any count up to `btenc::MAX_VARS`.
///
/// The VM's call is not flat (BT-vars-calls, #1875): `Recurse` copies
/// every capture slot and register into its call record and its return
/// restores them, as a native push and pop copy every variable. So a
/// program whose pushes all ride on calls keeps its code past
/// [`PUSH_VARS`], up to [`CALL_VARS`]: one of at most [`CALL_SCAN`]
/// instructions with no greedy or lazy single-item repeat (whose run
/// pushes with no call in it), no pusher the VM pays a flat frame or
/// nothing for reachable from instruction 0 without entering a call
/// ([`top_pushes_x`]: an attempt that reaches no call pushes nothing),
/// and no loop that goes round without a call ([`call_free_loop_x`]:
/// each iteration pays a VM call).
pub(crate) fn many_pushed_vars_x(p: &Program<u8>) -> bool {
    let nv = 2 * (p.captures as u64 + 1) + p.regs as u64 + 1;
    if nv <= PUSH_VARS {
        return false;
    }
    let n = p.insts.len();
    let mut any = false;
    let mut pc: usize = 0;
    while pc < n
        invariant
            n == p.insts@.len(),
            pc <= n,
        decreases n - pc,
    {
        if let Inst::RepeatOne { mode, .. } = p.insts[pc] {
            if !matches!(mode, super::prog::RepeatMode::Possessive) {
                return true;
            }
        }
        if pushes_x(p.insts[pc]) {
            any = true;
        }
        pc += 1;
    }
    if !any {
        return false;
    }
    if nv > CALL_VARS || n > CALL_SCAN {
        return true;
    }
    top_pushes_x(p) || call_free_loop_x(p)
}

/// The most variables a program whose pushes ride on calls gets native
/// code with ([`many_pushed_vars_x`], #1875). Inside one call the choices
/// can still push without bound (a chain of `k` choices that backtracks
/// through all `2^k` paths before the call fails), each a native copy of
/// every variable against the VM's flat frame: over such a chain of 12
/// the native code is -22% at 93 variables, +2% to +4% at 126, +7% to +9%
/// at 132 and +26% at 156 against the VM.
pub(crate) const CALL_VARS: u64 = 128;

/// The most instructions [`many_pushed_vars_x`] scans for pushes that
/// ride on calls; a longer program with more than [`PUSH_VARS`]
/// variables and a pusher stays on the VM.
pub(crate) const CALL_SCAN: usize = 0x1000;

/// Whether `i`'s template may push a frame: a choice point, a repeat's
/// frame, a group's or a call's mark, a verb's, a condition's, or a
/// greedy or lazy single-item repeat's.
fn pushes_x(i: Inst) -> bool {
    match i {
        Inst::Split { .. } | Inst::Repeat { .. } | Inst::AtomicStart | Inst::LookStart { .. } | Inst::Recurse {
            ..
        } | Inst::GroupEnd { .. } | Inst::Cond { .. } | Inst::Verb { .. } => true,
        Inst::RepeatOne { mode, .. } => !matches!(mode, super::prog::RepeatMode::Possessive),
        _ => false,
    }
}

/// Whether `i` pushes a frame for which the VM pushes only a flat one: a
/// pusher ([`pushes_x`]) but a call's and a called group's end.
fn flat_push_x(i: Inst) -> bool {
    pushes_x(i) && !matches!(i, Inst::Recurse { .. } | Inst::GroupEnd { .. })
}

/// `t` if it is an instruction of `p`, else `p.insts.len()` (none).
fn pc_or_none(p: &Program<u8>, t: usize) -> (r: usize)
    ensures
        r <= p.insts@.len(),
        t < p.insts@.len() ==> r == t,
{
    if t < p.insts.len() {
        t
    } else {
        p.insts.len()
    }
}

/// The instructions control may go on to from `pc` in its own call level:
/// a call steps over to the instruction after it, a backtrack resumes at
/// a move's other target, a failed negative lookaround goes past its end
/// and a failed assertion condition to its "no" branch. Each is below
/// `p.insts.len()`, or equal to it for none, and every move
/// `linear::native::btchain::level_to` allows to an instruction is one of
/// them (the postcondition), so the route's scans see every arc the
/// recursion loop search follows. A copy of `btchain::level_moves`'s
/// targets rather than a call of it: that function marks a `seen` vector
/// and pushes onto a worklist, where `call_free_loop_x` counts and takes
/// arcs, and it builds a `Vec` of targets for each instruction.
fn level_next_x(p: &Program<u8>, pc: usize) -> (r: (usize, usize, usize))
    requires
        pc < p.insts@.len(),
    ensures
        r.0 <= p.insts@.len(),
        r.1 <= p.insts@.len(),
        r.2 <= p.insts@.len(),
        forall|t: int|
            0 <= t < p.insts@.len() && #[trigger] crate::linear::native::btchain::level_to(*p, pc as int, t) ==> t
                == r.0 as int || t == r.1 as int || t == r.2 as int,
{
    let n = p.insts.len();
    match p.insts[pc] {
        Inst::Fail | Inst::Match => (n, n, n),
        Inst::Jump(t) => (pc_or_none(p, t as usize), n, n),
        Inst::Split { first, second } => (pc_or_none(p, first as usize), pc_or_none(p, second as usize), n),
        Inst::Cond { no, .. } => (pc + 1, pc_or_none(p, no as usize), n),
        Inst::Repeat { exit, .. } | Inst::NullCheck { exit, .. } => (pc + 1, pc_or_none(p, exit as usize), n),
        Inst::RepeatOne { .. } => (
            if pc + 1 < n {
                pc + 2
            } else {
                n
            },
            n,
            n,
        ),
        Inst::LookStart { end, cond_no, .. } => {
            let past = if (end as usize) < n {
                end as usize + 1
            } else {
                n
            };
            let no = match cond_no {
                Some(no) => pc_or_none(p, no as usize),
                None => n,
            };
            (pc + 1, past, no)
        },
        _ => (pc + 1, n, n),
    }
}

/// Marks `t` in `seen` and pushes it onto `work` when it is an
/// instruction not marked before.
fn mark_x(n: usize, t: usize, seen: &mut Vec<bool>, work: &mut Vec<usize>)
    requires
        old(seen)@.len() == n,
        forall|j: int| 0 <= j < old(work)@.len() ==> #[trigger] old(work)@[j] < n,
        old(work)@.len() < usize::MAX,
    ensures
        final(seen)@.len() == n,
        forall|j: int| 0 <= j < final(work)@.len() ==> #[trigger] final(work)@[j] < n,
        final(work)@.len() <= old(work)@.len() + 1,
{
    if t < n && !seen[t] {
        seen.set(t, true);
        work.push(t);
    }
}

/// Rule 2 of [`many_pushed_vars_x`]: whether an instruction that pushes a
/// frame the VM pays a flat one for ([`flat_push_x`]), or a called
/// group's end the VM passes for nothing outside a call into the group
/// (its native code pushes the return's mark), is reachable from
/// instruction 0 in the top call level ([`level_next_x`], each call
/// stepped over). A `GroupEnd` that reaches a call through writes alone
/// ([`call_next_x`]) pays for its mark where the VM pays for the call.
/// True also if the scan runs past its bound, which a scan that marks
/// each instruction once never does.
pub(crate) fn top_pushes_x(p: &Program<u8>) -> bool
    requires
        p.insts@.len() <= CALL_SCAN,
{
    let n = p.insts.len();
    if n == 0 {
        return false;
    }
    let mut seen: Vec<bool> = Vec::new();
    while seen.len() < n
        invariant
            n == p.insts@.len() <= CALL_SCAN,
            seen@.len() <= n,
        decreases n - seen@.len(),
    {
        seen.push(false);
    }
    seen.set(0, true);
    let mut work: Vec<usize> = Vec::new();
    work.push(0);
    let mut steps: usize = 0;
    while steps <= n
        invariant
            n == p.insts@.len() <= CALL_SCAN,
            seen@.len() == n,
            steps <= n + 1,
            work@.len() <= 1 + 3 * steps,
            forall|j: int| 0 <= j < work@.len() ==> #[trigger] work@[j] < n,
        decreases n + 1 - steps,
    {
        let pc = match work.pop() {
            Some(pc) => pc,
            None => return false,
        };
        steps += 1;
        let i = p.insts[pc];
        if flat_push_x(i) {
            return true;
        }
        if let Inst::GroupEnd { .. } = i {
            if !call_next_x(p, pc + 1) {
                return true;
            }
        }
        let (a, b, c) = level_next_x(p, pc);
        mark_x(n, a, &mut seen, &mut work);
        mark_x(n, b, &mut seen, &mut work);
        mark_x(n, c, &mut seen, &mut work);
    }
    true
}

/// Whether control from `k` reaches a `Recurse` through instructions that
/// only write a capture slot, a register or the match start, each going
/// on to the next and none failing, pushing or choosing.
fn call_next_x(p: &Program<u8>, k: usize) -> bool {
    let n = p.insts.len();
    let mut k = k;
    while k < n
        invariant
            n == p.insts@.len(),
        decreases n - k,
    {
        match p.insts[k] {
            Inst::Recurse { .. } => return true,
            Inst::Capture { .. } | Inst::Save(_) | Inst::RegSavePos { .. } | Inst::RegSet { .. } | Inst::RegIncr {
                ..
            } | Inst::SetStart => k += 1,
            _ => return false,
        }
    }
    false
}

/// Counts an arc into `t` in `deg` when `t` is an instruction and not a
/// call.
fn arc_in_x(p: &Program<u8>, t: usize, deg: &mut Vec<u32>)
    requires
        old(deg)@.len() == p.insts@.len(),
    ensures
        final(deg)@.len() == p.insts@.len(),
{
    if t < p.insts.len() && !matches!(p.insts[t], Inst::Recurse { .. }) && deg[t] < u32::MAX {
        let d = deg[t] + 1;
        deg.set(t, d);
    }
}

/// Takes an arc into `t` off `deg`, as [`arc_in_x`] counted it, and
/// queues `t` when it has none left.
fn arc_out_x(p: &Program<u8>, t: usize, deg: &mut Vec<u32>, queue: &mut Vec<usize>)
    requires
        old(deg)@.len() == p.insts@.len(),
        forall|j: int| 0 <= j < old(queue)@.len() ==> #[trigger] old(queue)@[j] < p.insts@.len(),
        old(queue)@.len() < usize::MAX,
    ensures
        final(deg)@.len() == p.insts@.len(),
        forall|j: int| 0 <= j < final(queue)@.len() ==> #[trigger] final(queue)@[j] < p.insts@.len(),
        final(queue)@.len() <= old(queue)@.len() + 1,
{
    if t < p.insts.len() && !matches!(p.insts[t], Inst::Recurse { .. }) && deg[t] > 0 {
        let d = deg[t] - 1;
        deg.set(t, d);
        if d == 0 {
            queue.push(t);
        }
    }
}

/// Rule 3 of [`many_pushed_vars_x`]: whether the program has a loop with
/// no call in it, a cycle of [`level_next_x`]'s moves through
/// instructions none of which is a `Recurse`. Kahn's order: an
/// instruction is queued once every arc into it from one that is not a
/// call has been taken, so every instruction off a cycle is queued and
/// none on one. True also if the queue runs past its bound, which it
/// never does.
pub(crate) fn call_free_loop_x(p: &Program<u8>) -> bool
    requires
        p.insts@.len() <= CALL_SCAN,
{
    let n = p.insts.len();
    let mut deg: Vec<u32> = Vec::new();
    while deg.len() < n
        invariant
            n == p.insts@.len() <= CALL_SCAN,
            deg@.len() <= n,
        decreases n - deg@.len(),
    {
        deg.push(0);
    }
    let mut pc: usize = 0;
    while pc < n
        invariant
            n == p.insts@.len() <= CALL_SCAN,
            deg@.len() == n,
            pc <= n,
        decreases n - pc,
    {
        if !matches!(p.insts[pc], Inst::Recurse { .. }) {
            let (a, b, c) = level_next_x(p, pc);
            arc_in_x(p, a, &mut deg);
            arc_in_x(p, b, &mut deg);
            arc_in_x(p, c, &mut deg);
        }
        pc += 1;
    }
    let mut queue: Vec<usize> = Vec::new();
    let mut nodes: usize = 0;
    let mut pc: usize = 0;
    while pc < n
        invariant
            n == p.insts@.len() <= CALL_SCAN,
            deg@.len() == n,
            pc <= n,
            nodes <= pc,
            queue@.len() <= pc,
            forall|j: int| 0 <= j < queue@.len() ==> #[trigger] queue@[j] < n,
        decreases n - pc,
    {
        if !matches!(p.insts[pc], Inst::Recurse { .. }) {
            nodes += 1;
            if deg[pc] == 0 {
                queue.push(pc);
            }
        }
        pc += 1;
    }
    let mut head: usize = 0;
    while head < queue.len() && head < n
        invariant
            n == p.insts@.len() <= CALL_SCAN,
            deg@.len() == n,
            head <= n,
            queue@.len() <= n + 3 * head,
            forall|j: int| 0 <= j < queue@.len() ==> #[trigger] queue@[j] < n,
        decreases n - head,
    {
        let k = queue[head];
        head += 1;
        let (a, b, c) = level_next_x(p, k);
        arc_out_x(p, a, &mut deg, &mut queue);
        arc_out_x(p, b, &mut deg, &mut queue);
        arc_out_x(p, c, &mut deg, &mut queue);
    }
    head < queue.len() || queue.len() < nodes
}

/// `vm` as the 8-bit program it is, `None` for a program of another
/// width.
///
/// Trusted (S-jit-9): the `Any` downcast, which Verus does not model. It
/// gives `vm` itself or nothing, so [`make`] emits and maps the plan of
/// the program it builds the code for, as [`run_bt`]'s contract takes.
#[verifier::external_body]
#[inline(always)]
fn program8<U: CodeUnit>(vm: &VerifiedProgram<U>) -> Option<&VerifiedProgram<u8>> {
    (vm as &dyn Any).downcast_ref::<VerifiedProgram<u8>>()
}

/// The native attempt's buffers, kept in the match data between calls:
/// whether this call takes native attempts ([`bt_ask`], set and cleared
/// around each VM call), the attempts' and searches' block, the frame
/// region, and the lean entry's block. Each block is a [`LeanBuf`], kept
/// filled with a code's words no call changes between its attempts and
/// calls, so an attempt writes only its own words (#1907).
#[derive(Clone, Debug, Default)]
#[verifier::allow(autoderive_clone_without_spec)]
pub(crate) struct BtScratch {
    pub(crate) on: bool,
    pub(crate) block: LeanBuf,
    pub(crate) frames: Vec<u64>,
    pub(crate) lean: LeanBuf,
}

/// Swaps the wide programs' frame region (`LeanBuf`'s, BT-vars, #1739)
/// and `frames` when `wide`: before a run of a program with frames of
/// more than 20 words (more than 16 variables), so that it runs in a
/// region of its own, at most [`FRAMES_MOST_VARS`] words, and after it,
/// so that `frames` is the small programs' again, as their calls left it
/// (at most [`FRAMES_MOST`]). A match data block shared by such programs
/// keeps each one's region. Three words a swap; nothing for a program of
/// small frames.
#[inline(always)]
fn wide_in(bt: &mut BtScratch, wide: bool)
    ensures
        final(bt).on == old(bt).on,
        final(bt).block.spec_block() == old(bt).block.spec_block(),
        final(bt).lean.spec_block() == old(bt).lean.spec_block(),
        !wide ==> *final(bt) == *old(bt),
{
    if wide {
        bt.lean.swap_wide(&mut bt.frames);
    }
}

/// An empty cell: no mapper, no code.
pub(crate) fn new_cell<U>() -> BtCell<U> {
    BtCell::default()
}

/// Gives the mapper `held` recorded (`Regex::jit_compile` on a fast-tier
/// pattern) to a full compile's VM program and linear engine, as
/// `Regex::jit_compile` gives a full compile's. The fence pairs with
/// `jit_compile`'s: a mapper recorded on the fast tier is seen here, or
/// that call sees the full compile `tier_up` set before this. No
/// contract: results never depend on native code (JS8).
pub(crate) fn hand_on<U: CodeUnit>(held: &BtCell<U>, vm: Option<&VerifiedProgram<U>>, linear: Option<&crate::linear::Linear>) {
    std::sync::atomic::fence(Ordering::SeqCst);
    match held.mapper.get() {
        Some(m) => {
            match vm {
                Some(v) => v.bt_cell().record(*m),
                None => {},
            }
            match linear {
                Some(l) => l.jit(*m),
                None => {},
            }
        },
        None => {},
    }
}

/// The frame region's first size, in words (64 KiB).
const FRAMES_FIRST: usize = 0x2000;

/// The frame region's largest size, in words (16 MiB): a deep stack of
/// small frames (`(?:(a)|b)*(?1)` over 64K units: 10 MiB) fits it and
/// answers natively, where at 4 MiB every call bailed and the VM reran
/// it (#2262).
const FRAMES_MOST: usize = 0x20_0000;

/// The frame region's largest size for a program with more than 16
/// variables (frames of more than 20 words), in words (3 MiB): past
/// about 3.5 MiB of frames a call of such a program costs more than the
/// VM's (BT-vars, #1739: 15 groups, 48 variables, +26% at 4 MiB), so it
/// bails there and [`note_deep`] hands such calls to the VM.
const FRAMES_MOST_VARS: usize = 0x6_0000;

/// The largest frame region for frames of `fw` words ([`FRAMES_MOST`],
/// or [`FRAMES_MOST_VARS`] past 20 words).
fn frames_most(fw: usize) -> (r: usize)
    ensures
        FRAMES_FIRST <= r <= FRAMES_MOST,
        r == frames_most_spec(fw),
{
    if fw > 20 {
        FRAMES_MOST_VARS
    } else {
        FRAMES_MOST
    }
}

/// The most units of a UTF subject [`search_may_of`] checks a call: the
/// check reads from the start to the end of the subject, so with no
/// bound a find-all loop over one long buffer would read the rest of it
/// at every call. A longer rest is the VM's.
const ASCII_MOST: usize = 0x1000;

/// A program's native code: the plan its block is filled from, the
/// program (ghost), the units before a start its code may
/// read ([`reach_back`]), whether the program has a lookaround
/// ([`Bt::looks`]) and the code.
#[verifier::reject_recursive_types(U)]
pub(crate) struct Bt<U> {
    plan: BtPlan,
    back: usize,
    looks: bool,
    verbs: bool,
    // BT-mark part 3: whether the program has a mark-setting verb (or,
    // BT-skipname-nomark, a `(*SKIP:NAME)`: `btskipn::mk`).
    marks: bool,
    // BT-stateless (#2196): whether the program may be `spec::specified`.
    stateless: bool,
    // BT-skipname-ign (#2275, #2295): whether the code may have an ignore template.
    skipn: bool,
    id: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
    prog: Ghost<Program<U>>,
    native: NativeBox,
}

impl<U> Bt<U> {
    /// The program is one the state model covers and the plan's variables
    /// are its own: every instruction specified, a state item or (BT2a) a
    /// one-step lookaround's (and not all specified, so `exec_attempt`'s
    /// `vm_run` clause does not apply), a slot per capture slot and its
    /// registers.
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        &&& specified_c(self.prog@) || specified_cl(self.prog@) || specified_cg(self.prog@) || specified_cv(self.prog@)
            || super::spec::specified_cm(self.prog@) || super::spec_skw::sk_wt(self.prog@)
        &&& !crate::linear::native::btskipn::mk(self.prog@) ==> specified_c(self.prog@) || specified_cl(self.prog@) || specified_cg(
            self.prog@,
        ) || specified_cv(self.prog@)
        // BT-mark part 3: a program with a mark-setting verb is one the
        // run with marks admits, outside UTF mode or in it a
        // `btutf_mark::mark_u` one (BT-verbs-mu); BT-skipname: or one
        // with `(*SKIP:NAME)` too (`spec_skw::sk_wt`, which every
        // `specified_cm` program is).
        &&& crate::linear::native::btskipn::mk(self.prog@) ==> super::spec_skw::sk_wt(self.prog@) && (self.prog@.utf
            ==> crate::linear::native::btutf_mark::mark_u(self.prog@))
        // ... and what its route needs ([`attempt_mark`]): no non-atomic
        // lookaround, no `(*ACCEPT)`, a `(*SKIP:NAME)` only as
        // `spec_csm::sk_csm` admits it (BT-skipname), and a layout with
        // the mark's words whose context map gives the mark-setting verbs'
        // moves (`spec_csm::ctx_marks`).
        &&& crate::linear::native::btskipn::mk(self.prog@) ==> mark_route(self.prog@, self.plan)
        &&& self.marks == crate::linear::native::btskipn::mk(self.prog@)
        &&& !self.looks ==> specified_c(self.prog@) && !crate::linear::native::btskipn::mk(self.prog@)
        // BT-R-utf (#1784): unless its code is laid out plain
        // (`btcall::BtPlan::verbs`).
        &&& self.verbs == ((!crate::vm::spec_nl::plain_nl(self.prog@) && self.plan.spec_verbs())
            || crate::linear::native::btskipn::mk(self.prog@))
        // ... and a mark program's code is laid out with its verbs.
        &&& crate::linear::native::btskipn::mk(self.prog@) ==> crate::vm::spec_nl::plain_nl(self.prog@) || self.plan.spec_verbs()
        &&& self.verbs ==> self.looks
        &&& self.back >= 1
        &&& !self.stateless ==> !specified(self.prog@)
        &&& !self.skipn ==> crate::linear::native::btskipn::no_ign(self.prog@, self.plan.spec_lay().lay().sitek)
        &&& self.plan.spec_lay().nslots as int == spec_slot_count(self.prog@.captures)
        &&& self.plan.spec_lay().nregs == self.prog@.regs
        &&& self.id != 0
        &&& id_plan(self.id) == self.plan
    }

    /// The program the code is for.
    pub(crate) closed spec fn spec_prog(&self) -> Program<U> {
        self.prog@
    }

    /// The plan.
    pub(crate) closed spec fn spec_plan(&self) -> BtPlan {
        self.plan
    }

    /// The plan.
    pub(crate) fn plan(&self) -> (r: &BtPlan)
        ensures
            *r == self.spec_plan(),
    {
        &self.plan
    }

    /// The code's id ([`fresh_id`]): the plan is the one the id names.
    pub(crate) fn id(&self) -> (r: usize)
        ensures
            r != 0,
            id_plan(r) == self.spec_plan(),
    {
        proof {
            use_type_invariant(self);
        }
        self.id
    }

    /// Whether the code has a next start's skip (`btsim::skip_insns`): its
    /// search then finds the first start from the call's start itself (the
    /// entry's stub), so the lean entry need not scan for it first. Either
    /// answer is sound: it only picks where the search starts.
    // Verus specifies `len`, not `is_empty`.
    #[allow(clippy::len_zero)]
    #[inline(always)]
    pub(crate) fn skips(&self) -> bool {
        self.plan().lay().skip.len() > 0
    }

    /// The units before a start the code may read: at least the one `\b`
    /// reads.
    pub(crate) fn back(&self) -> (r: usize)
        ensures
            r >= 1,
    {
        proof {
            use_type_invariant(self);
        }
        self.back
    }

    /// Whether the program has a lookaround (BT2a's one-step form). Such a
    /// program's code takes the driver's attempts, neither native search:
    /// the driver's use of [`native_search`]'s answer (SO1) is proved of
    /// `specified_c` programs only, which a program without a lookaround
    /// is, and [`native_search_ov`] has no literal prefilter.
    #[inline(always)]
    pub(crate) fn looks(&self) -> (r: bool)
        ensures
            !r ==> specified_c(self.spec_prog()),
            !r ==> !crate::linear::native::btskipn::mk(self.spec_prog()),
    {
        proof {
            use_type_invariant(self);
        }
        self.looks
    }

    /// Whether the program has a mark-setting verb (BT-mark part 3,
    /// `spec::no_mark`) or a `(*SKIP:NAME)` (BT-skipname-nomark, #2310):
    /// its code runs on the mark route (`btskipn::mk`).
    #[inline(always)]
    pub(crate) fn marks(&self) -> (r: bool)
        ensures
            r == crate::linear::native::btskipn::mk(self.spec_prog()),
    {
        proof {
            use_type_invariant(self);
        }
        self.marks
    }

    /// A mark program's code is laid out with its verbs (BT-R-utf, #1784):
    /// its status 0 answers with the code's own block (`btcall::nl_blk`).
    #[inline(always)]
    pub(crate) fn lemma_mark_verbs(&self)
        ensures
            crate::linear::native::btskipn::mk(self.spec_prog()) ==> crate::vm::spec_nl::plain_nl(self.spec_prog())
                || self.spec_plan().spec_verbs(),
    {
        proof {
            use_type_invariant(self);
        }
    }

    /// What the invariant says.
    #[inline(always)]
    pub(crate) fn lemma_inv(&self)
        ensures
            specified_c(self.spec_prog()) || specified_cl(self.spec_prog()) || specified_cg(self.spec_prog()) || specified_cv(
                self.spec_prog(),
            ) || super::spec::specified_cm(self.spec_prog()) || super::spec_skw::sk_wt(self.spec_prog()),
            !crate::linear::native::btskipn::mk(self.spec_prog()) ==> specified_c(self.spec_prog()) || specified_cl(self.spec_prog())
                || specified_cg(self.spec_prog()) || specified_cv(self.spec_prog()),
            !crate::vm::spec_nl::plain_nl(self.spec_prog()) && !crate::linear::native::btskipn::mk(self.spec_prog()) ==> specified_cv(
                self.spec_prog(),
            ),
            // BT-mark part 3; BT-skipname.
            crate::linear::native::btskipn::mk(self.spec_prog()) ==> super::spec_skw::sk_wt(self.spec_prog()) && (self.spec_prog().utf
                ==> crate::linear::native::btutf_mark::mark_u(self.spec_prog())),
            crate::linear::native::btskipn::mk(self.spec_prog()) ==> mark_route(self.spec_prog(), self.spec_plan()),
            !self.spec_stateless() ==> !specified(self.spec_prog()),
            self.spec_plan().spec_lay().nslots as int == spec_slot_count(self.spec_prog().captures),
            self.spec_plan().spec_lay().nregs == self.spec_prog().regs,
    {
        proof {
            use_type_invariant(self);
            if !crate::vm::spec_nl::plain_nl(self.spec_prog()) {
                lemma_no_verb_of_not(self.spec_prog());
            }
        }
    }

    /// [`Bt::stateless`], as a spec.
    pub(crate) closed spec fn spec_stateless(&self) -> bool {
        self.stateless
    }

    /// Whether the program may be `spec::specified` (BT-stateless, #2196,
    /// `btstateless`): its code takes the native searches only, as
    /// `exec_attempt` promises more of a specified program's attempt
    /// (`exec::attempt_ran`) than its native answer carries, and the VM
    /// runs its attempts ([`attempt_in`]).
    #[inline(always)]
    pub(crate) fn stateless(&self) -> (r: bool)
        ensures
            r == self.spec_stateless(),
    {
        self.stateless
    }

    /// Whether the code may have an ignore template (BT-skipname-ign, #2275,
    /// #2295), found once when the code is built: an attempt upstream never
    /// re-runs is then the VM's ([`attempt_in`]).
    #[inline(always)]
    pub(crate) fn skipn(&self) -> (r: bool)
        ensures
            !r ==> crate::linear::native::btskipn::no_ign(self.spec_prog(), self.spec_plan().spec_lay().lay().sitek),
    {
        proof {
            use_type_invariant(self);
        }
        self.skipn
    }

    /// Whether the program has an unnamed verb (BT-verbs), a condition
    /// (BT-cond) or (BT-mark part 3) a mark-setting verb: its answers are
    /// over `vm_run_cv` (`vm_run_cm` with a mark), and its code's status 0
    /// may carry a verb's outcome (`btnative::vanswer`), unless its code
    /// is laid out plain (BT-R-utf, #1784, `btcall::BtPlan::verbs`).
    #[inline(always)]
    pub(crate) fn verbs(&self) -> (r: bool)
        ensures
            r == ((!crate::vm::spec_nl::plain_nl(self.spec_prog()) && self.spec_plan().spec_verbs())
                || crate::linear::native::btskipn::mk(self.spec_prog())),
    {
        proof {
            use_type_invariant(self);
        }
        self.verbs
    }

    /// `vm`'s code with `plan` and `native`, when [`bt_scan`] takes its
    /// program and the plan's variables are the program's. The context
    /// map is the plan's layout's ([`make`] built it once, with
    /// [`bt_covered`]): this builds none.
    pub(crate) fn new(vm: &VerifiedProgram<U>, plan: BtPlan, native: NativeBox) -> (r: Option<Bt<U>>)
        where U: CodeUnit
        ensures
            r matches Some(b) ==> b.spec_prog() == vm.program(),
    {
        let p = vm.as_program();
        if !bt_scan(p) {
            return None;
        }
        let l = plan.lay();
        if l.nslots as usize != p.slot_count() || l.nregs != p.regs {
            return None;
        }
        // BT-mark part 3: a mark-setting verb's program is a verb
        // program's, its code's status 0 a verb's outcome or no match.
        // BT-skipname-nomark (#2310): so is a `(*SKIP:NAME)`'s
        // (`btskipn::mk`), which takes the driver's attempts too.
        let marks = has_mark(p) || crate::linear::native::btskipn::any_skip_named_x(p);
        let looks = has_look(p) || marks;
        // Its route ([`mark_route`]) takes a layout with the mark's words
        // whose context map gives the mark-setting verbs' moves: the
        // plan's map is `bt_covered`'s (`btscope::ctx_map`, which proves
        // it of the program it was built for), checked here against this
        // program once, as the plan does not name it. Otherwise the VM
        // runs the program (JS8). TODO(#2112): a temporary runtime check
        // (S-btmark3-1, verus/theorems/JIT1-btmark3.md), no trust added;
        // it goes once `BtPlan` carries its program as a ghost and the
        // map is proved of it. Cost: O(n^2) in the instructions, n below
        // 0x1000, once per mark program when it is built (compile time).
        if marks && (!l.mark || p.insts.len() >= 0x1000 || !crate::linear::native::btscope::ctx_check(p, &l.ctx)) {
            return None;
        }
        // BT-R-utf (#1784): a verb program's code laid out plain (a lone
        // UTF `\R` the wide view gives as `NlWide`) is read as plain. A
        // mark program's is laid out with its verbs (`BtPlan::emit` of the
        // program itself, outside UTF mode), so that its status 0 carries
        // them (`btcall::nl_blk` is the code's block); checked once here,
        // as for its map above, never refusing a plan `make` built.
        // TODO(#2112): a temporary runtime check like the one above, no
        // trust added; it goes with it, once `Bt::new` proves the plan is
        // this program's (`BtPlan::prog8() == p` outside UTF mode), so
        // `BtPlan::verbs` is `!plain_nl(p)`. Cost: one comparison when
        // the program is built (`has_verb` is needed for `verbs` anyway).
        let hv = has_verb(p);
        if marks && hv && !plan.verbs() {
            return None;
        }
        let verbs = (hv && plan.verbs()) || marks;
        let ghost gp = plan;
        let id = fresh_id(Ghost(gp));
        proof {
            // BT-callout-nop: a callout point only with `looks`
            // (`has_look`), so with none the program has no callout.
            crate::vm::spec_nl::lemma_co_free(*p);
            if !crate::vm::spec_nl::plain_nl(*p) {
                lemma_no_verb_of_not(*p);
            }
            if marks {
                assert(plan.spec_lay().lay().ctx == crate::linear::native::btscope::ctx_view(l.ctx@));
                assert(mark_route(*p, plan));
            }
        }
        // BT-stateless (#2196): a program `bt_scan` takes is specified only
        // where it is `btstateless::stateless`.
        let stateless = crate::linear::native::btstateless::stateless_x(p);
        let skipn = crate::linear::native::btskipn::ign_x(p, &l.sitek);
        Some(Bt { plan, back: reach_back(p), looks, verbs, marks, stateless, skipn, id, prog: Ghost(vm.program()), native })
    }
}

/// Whether `p` has an unnamed verb (`spec::verb_kind`), a condition
/// (BT-cond), a counted group's test or an empty-iteration check
/// (BT-count), a call or a called group's end (BT-recurse): it is not
/// [`plain`].
pub(crate) fn has_verb<U>(p: &Program<U>) -> (r: bool)
    ensures
        r == !crate::vm::spec_nl::plain_nl(*p),
{
    proof {
        crate::vm::spec_nl::lemma_nl_free(*p);
    }
    let mut k = 0;
    while k < p.insts.len()
        invariant
            k <= p.insts@.len(),
            forall|j: int| 0 <= j < k ==> #[trigger] verb_kind(*p, j) is None,
            forall|j: int| 0 <= j < k ==> !(#[trigger] p.insts@[j] is Cond) && !count_inst(p.insts@[j]) && !recurse_inst(p.insts@[j]),
            forall|j: int| 0 <= j < k ==> !#[trigger] super::spec::accept_at(*p, j),
            forall|j: int| 0 <= j < k ==> !#[trigger] super::spec::nl_at(*p, j),
            forall|j: int| 0 <= j < k ==> !(#[trigger] p.insts@[j] is ScriptRun) && !(p.insts@[j] is ExtGrapheme),
        decreases p.insts@.len() - k,
    {
        if verb_kind_x(p, k) != 0 || matches!(p.insts[k], Inst::Cond { .. } | Inst::Repeat { .. } | Inst::NullCheck { .. } | Inst::Recurse { .. } | Inst::GroupEnd { .. }) {
            return true;
        }
        // A lone `\R` (BT-R): laid out with verbs (`btsim::lay_nc`).
        if matches!(p.insts[k], Inst::AnyNewline) {
            proof {
                assert(super::spec::nl_at(*p, k as int));
            }
            return true;
        }
        // A script run's check (BT-sr) or a `\X` (BT-X): not `plain`,
        // their answers over `vm_run_cv`.
        if matches!(p.insts[k], Inst::ScriptRun { .. } | Inst::ExtGrapheme) {
            proof {
                assert(super::spec::sr_at(*p, k as int) || super::spec::xg_at(*p, k as int));
            }
            return true;
        }
        // An `(*ACCEPT)` (BT-accept).
        if crate::linear::native::btenc::accept_x(p, k) {
            return true;
        }
        k += 1;
    }
    // An assertion condition (BT-look-cond), or a non-atomic positive
    // lookaround (VS-napl-cs, #1841, `spec_napl::no_na`), or a callout
    // point (BT-callout-nop, #1831, `spec_nl::co_free`), or a repeat of
    // the wide view's `NlWide` (BT-R-rep-utf, #1783, `nlrep::nlw_free`).
    crate::linear::native::btenc::has_look_c_x(p) || super::spec_napl::has_na_x(p) || crate::vm::spec_nl::has_co_x(p)
        || crate::vm::spec_nl::has_nlw_x(p)
}

/// Whether `p` has a mark-setting verb (BT-mark part 3,
/// `spec::mark_name`): `btvalidate::has_mark_x` over any unit width.
pub(crate) fn has_mark<U>(p: &Program<U>) -> (r: bool)
    ensures
        r == !super::spec::no_mark(*p),
{
    let mut k = 0;
    while k < p.insts.len()
        invariant
            k <= p.insts@.len(),
            forall|j: int| 0 <= j < k ==> #[trigger] super::spec::mark_name(*p, j) is None,
        decreases p.insts@.len() - k,
    {
        if crate::linear::native::btscope::mark_name_x(p, k) {
            return true;
        }
        k += 1;
    }
    false
}

/// A program with a verb or a condition is none of [`specified_c`],
/// [`specified_cl`] and [`specified_cg`] ([`lemma_no_verb_of`]).
proof fn lemma_no_verb_of_not<U>(p: Program<U>)
    requires
        !crate::vm::spec_nl::plain_nl(p),
    ensures
        !specified_c(p) && !specified_cl(p) && !specified_cg(p),
{
    if specified_c(p) || specified_cl(p) || specified_cg(p) {
        lemma_no_verb_of(p);
    }
}

/// Whether `p` has a `LookStart`, a `LookEnd` or an atomic group's
/// `AtomicStart` or `AtomicEnd` (BT-group), an unnamed verb (BT-verbs,
/// `spec::verb_kind`), a conditional group (BT-cond), a counted group's
/// test or an empty-iteration check (BT-count) or a caseless
/// backreference (BT-ref-i); with none, a [`specified_cl`],
/// [`specified_cg`] or [`specified_cv`] program is [`specified_c`], and
/// the program is [`plain`]. A verb program's, a condition's, a counted
/// group's or a caseless reference's code thus takes the driver's
/// attempts, as a lookaround's does ([`Bt::looks`]), and the lean entry
/// refuses it (`driver::LeanWords::new`).
pub(crate) fn has_look<U>(p: &Program<U>) -> (r: bool)
    ensures
        !r && specified_cl(*p) ==> specified_c(*p),
        !r && specified_cg(*p) ==> specified_c(*p),
        !r && specified_cv(*p) && no_recurse(*p) && super::spec::no_accept(*p) && super::spec::no_sr(*p)
            && super::spec::no_xg(*p) && super::spec::no_nl(*p) && super::spec::no_co(*p) ==> specified_c(*p),
        !r ==> no_verb(*p),
        !r ==> crate::vm::spec_nl::plain_nl(*p),
        !r ==> super::spec::no_mark(*p),
{
    let n = p.insts.len();
    let mut i = 0;
    while i < n
        invariant
            n == p.insts@.len(),
            i <= n,
            forall|j: int|
                0 <= j < i ==> !(#[trigger] p.insts@[j] is LookStart) && !(p.insts@[j] is LookEnd) && !(
                p.insts@[j] is AtomicStart) && !(p.insts@[j] is AtomicEnd) && !(p.insts@[j] is Cond) && !count_inst(
                p.insts@[j],
            ) && !recurse_inst(p.insts@[j]) && !(p.insts@[j] is AnyNewline) && !(p.insts@[j] is Callout),
            forall|j: int| 0 <= j < i ==> #[trigger] verb_kind(*p, j) is None,
            forall|j: int| 0 <= j < i ==> !refi_inst(*p, #[trigger] p.insts@[j]) && !refu_inst(*p, p.insts@[j]) && !(p.insts@[j] is BackrefCaseless),
            forall|j: int| 0 <= j < i ==> !#[trigger] super::spec::accept_at(*p, j),
            forall|j: int| 0 <= j < i ==> !(#[trigger] p.insts@[j] is ScriptRun) && !(p.insts@[j] is ExtGrapheme),
            forall|j: int| 0 <= j < i ==> #[trigger] super::spec::mark_name(*p, j) is None,
        decreases n - i,
    {
        // An `(*ACCEPT)` (BT-accept): its code is a verb program's.
        if crate::linear::native::btenc::accept_x(p, i) {
            return true;
        }
        // A condition (BT-cond), a counted group's test and an
        // empty-iteration check (BT-count) too: their code is a verb
        // program's; so are a call and a called group's end (BT-recurse),
        // and a callout point (BT-callout-nop, #1831).
        if matches!(p.insts[i], Inst::LookStart { .. } | Inst::LookEnd | Inst::AtomicStart | Inst::AtomicEnd | Inst::Cond { .. } | Inst::Repeat { .. } | Inst::NullCheck { .. } | Inst::Recurse { .. } | Inst::GroupEnd { .. } | Inst::AnyNewline | Inst::Callout(_)) {
            return true;
        }
        if verb_kind_x(p, i) != 0 {
            return true;
        }
        // A mark-setting verb (BT-mark part 3): its code is a verb
        // program's, and keeps off the native searches and the lean entry.
        if crate::linear::native::btscope::mark_name_x(p, i) {
            return true;
        }
        if matches!(p.insts[i], Inst::Backref { caseless: true, .. } | Inst::BackrefList { caseless: true, .. } | Inst::BackrefCaseless { .. }) {
            return true;
        }
        // A script run's check (BT-sr) or a `\X` (BT-X): not `plain`, so
        // its code is a verb program's and takes the driver's attempts.
        if matches!(p.insts[i], Inst::ScriptRun { .. } | Inst::ExtGrapheme) {
            return true;
        }
        i += 1;
    }
    proof {
        if specified_cl(*p) || specified_cg(*p) || specified_cv(*p) && no_recurse(*p) && super::spec::no_accept(*p)
            && super::spec::no_sr(*p) && super::spec::no_xg(*p) && super::spec::no_nl(*p) && super::spec::no_co(*p) {
            reveal(super::spec::xg_inst);
            reveal(super::spec::nl_inst);
            reveal(super::spec::co_inst);
            reveal(specified_cl);
            reveal(specified_cg);
            reveal(specified_cv);
            reveal(specified_c);
            assert forall|i: int| 0 <= i < p.insts@.len() implies (specified_inst(#[trigger] p.insts@[i]) || state_inst(
                p.insts@[i],
            ) || ref_inst(p.insts@[i])) && (p.insts@[i] is RepeatOne ==> rep_local(*p, i)) by {
                if look1_inst(*p, i) {
                    if look1_at(*p, i) {
                        assert(p.insts@[i] is LookStart);
                    } else {
                        assert(p.insts@[i - 2] is LookStart);
                    }
                }
                if group_inst(*p, i) && look_g_at(*p, i) {
                    assert(p.insts@[i] is LookStart);
                }
                assert(verb_kind(*p, i) is None);
                assert(!refi_inst(*p, p.insts@[i]) && !refu_inst(*p, p.insts@[i]) && !(p.insts@[i] is BackrefCaseless));
                assert(!(p.insts@[i] is Cond));
                assert(!count_inst(p.insts@[i]));
                assert(no_recurse(*p) ==> !recurse_inst(p.insts@[i]));
                assert(super::spec::no_accept(*p) ==> !super::spec::accept_at(*p, i));
                assert(super::spec::no_sr(*p) ==> !super::spec::sr_at(*p, i));
                assert(super::spec::no_xg(*p) ==> !super::spec::xg_at(*p, i));
                assert(super::spec::no_nl(*p) ==> !super::spec::nl_at(*p, i));
                assert(super::spec::no_co(*p) ==> !super::spec::co_at(*p, i));
            }
        }
    }
    // BT-R-rep-utf: a repeat of the view's `NlWide` is not `plain_nl`.
    crate::vm::spec_nl::has_nlw_x(p)
}

/// The plan of the code [`fresh_id`] gave the id `id`.
pub(crate) uninterp spec fn id_plan(id: usize) -> BtPlan;

/// A fresh id for the code of `plan` ([`Bt::id`]): one past the last id
/// any code got, so no two codes of the process share one, and an id
/// names the one plan it was given for ([`id_plan`]).
///
/// Trusted (S-jit-11): a counter from 1 up, read and incremented in one
/// atomic step, gives every call its own value (it would wrap only after
/// 2^64 codes), so defining [`id_plan`] at it contradicts no earlier
/// definition.
#[verifier::external_body]
fn fresh_id(Ghost(plan): Ghost<BtPlan>) -> (r: usize)
    ensures
        r != 0,
        id_plan(r) == plan,
{
    NEXT_BT_ID.fetch_add(1, Ordering::Relaxed)
}

/// A native block kept filled between calls: the lean entry's (BT-E), and
/// the VM's attempts' and searches' (#1907). The block, and the id of the
/// code whose plan's words no call changes it holds ([`lean_kept`]; 0 for
/// none).
#[derive(Debug)]
pub(crate) struct LeanBuf {
    block: Vec<u64>,
    id: usize,
    /// The frame region of the programs with more than 16 variables
    /// ([`wide_in`]): kept here, with the match data's other buffers no
    /// contract reads. Only the lean entry's block's is used.
    wide: Vec<u64>,
}

impl LeanBuf {
    /// A block with an id holds that code's words no call changes.
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        self.id != 0 ==> lean_kept(id_plan(self.id), self.block@)
    }

    /// The block's words.
    pub(crate) closed spec fn spec_block(&self) -> Seq<u64> {
        self.block@
    }

    /// No block.
    pub(crate) fn new() -> (r: LeanBuf) {
        LeanBuf { block: Vec::new(), id: 0, wide: Vec::new() }
    }

    /// Swaps the wide programs' frame region with `frames` ([`wide_in`]).
    fn swap_wide(&mut self, frames: &mut Vec<u64>)
        ensures
            final(self).spec_block() == old(self).spec_block(),
    {
        proof {
            use_type_invariant(&*self);
        }
        core::mem::swap(&mut self.wide, frames);
    }

    /// The block.
    pub(crate) fn block(&self) -> (r: &Vec<u64>)
        ensures
            r@ == self.spec_block(),
    {
        &self.block
    }

    /// Fills the block for a search from `at` to `hi` with the plan of the
    /// code `bid`: when it holds that plan's words no call changes, only
    /// the call's ([`refill_block`]); else, in place, the plan's words
    /// ([`kept_words`]) and the call's, after resizing a block of another
    /// length.
    #[allow(clippy::too_many_arguments)]
    #[inline(always)]
    fn fill(
        &mut self,
        plan: &BtPlan,
        bid: usize,
        at: usize,
        hi: usize,
        offset: usize,
        notempty: bool,
        notempty_atstart: bool,
        endanchored: bool,
        notbol: bool,
        noteol: bool,
        floor: usize,
        k: u32,
        heap: usize,
    ) -> (r: bool)
        requires
            bid != 0,
            id_plan(bid) == *plan,
            at <= hi,
        ensures
            r ==> final(self).spec_block()[B_HI as int] == hi as u64,
            r ==> bt_block0(plan.spec_lay(), u64s(final(self).spec_block()), at as int),
            r ==> final(self).spec_block().len() == d0(plan.spec_lay().lay()) + plan.spec_lay().lay().data.len(),
            r ==> lean_kept(*plan, final(self).spec_block()),
            r ==> words_hold(
                u64s(final(self).spec_block()),
                k as int,
                offset as int,
                notempty,
                notempty_atstart,
                endanchored,
                notbol,
                noteol,
                floor as int,
            ),
    {
        proof {
            use_type_invariant(&*self);
        }
        if self.id == bid {
            refill_block(&mut self.block, plan, at, hi, offset, notempty, notempty_atstart, endanchored, notbol, noteol, floor, k, heap);
        } else {
            // Kept for no code meanwhile. A block of the plan's length (a
            // bail's, or another code's of that length) is only
            // overwritten, in place; another is resized first, out of the
            // `LeanBuf`, and keeps its capacity (#1913).
            self.id = 0;
            let bw = plan.block_words();
            if self.block.len() != bw {
                let mut block: Vec<u64> = Vec::new();
                core::mem::swap(&mut self.block, &mut block);
                if budget::refill(&mut block, bw, 0u64).is_err() {
                    return false;
                }
                self.block = block;
            }
            kept_words(&mut self.block, plan);
            refill_block(&mut self.block, plan, at, hi, offset, notempty, notempty_atstart, endanchored, notbol, noteol, floor, k, heap);
            self.id = bid;
        }
        true
    }

    /// Writes the call's last mark's word `w` into `B_LAST`
    /// (`btcall::blast`, BT-mark part 3) of a block filled for the code
    /// `bid` of a plan with the mark's words; `false`, with the block as it
    /// was, for any other. A mark's encoding keeps `btcall::bt_block0`
    /// (`btcall::lemma_block0_last`).
    #[inline(always)]
    fn set_last(&mut self, plan: &BtPlan, bid: usize, w: u64) -> (r: bool)
        requires
            bid != 0,
            id_plan(bid) == *plan,
        ensures
            !r ==> final(self).spec_block() == old(self).spec_block(),
            r ==> plan.spec_lay().lay().mark,
            r ==> final(self).spec_block() == old(self).spec_block().update(
                crate::linear::native::btcall::blast(plan.spec_lay().lay()),
                w,
            ),
            r ==> lean_kept(*plan, final(self).spec_block()),
            forall|at: int|
                r && #[trigger] bt_block0(plan.spec_lay(), u64s(old(self).spec_block()), at) && (w == u64::MAX || w
                    < 0x7FFF_FFFF_FFFF_FFFF) ==> bt_block0(plan.spec_lay(), u64s(final(self).spec_block()), at),
    {
        proof {
            use_type_invariant(&*self);
        }
        plan.lemma_sizes();
        let l = plan.lay();
        if self.id != bid || !l.mark {
            return false;
        }
        let i = (V0 + l.nslots + l.nregs + 2) as usize;
        if i >= self.block.len() {
            // Never taken (`lean_kept`).
            return false;
        }
        let ghost b0 = self.block@;
        budget::set_copy(&mut self.block, i, w);
        proof {
            let ll = plan.spec_lay().lay();
            assert(i as int == crate::linear::native::btcall::blast(ll));
            assert(u64s(self.block@) =~= u64s(b0).update(i as int, w as int));
            assert forall|at: int|
                bt_block0(plan.spec_lay(), u64s(b0), at) && (w == u64::MAX || w < 0x7FFF_FFFF_FFFF_FFFF) implies bt_block0(
                plan.spec_lay(),
                u64s(self.block@),
                at,
            ) by {
                crate::linear::native::btcall::lemma_block0_last(plan.spec_lay(), u64s(b0), at, w as int);
            }
            assert forall|q: int| 0 <= q < ll.data.len() implies #[trigger] self.block@[d0(ll) + q] as int == ll.data[q] by {
                assert(self.block@[d0(ll) + q] == b0[d0(ll) + q]);
            }
            assert(self.block@[B_UNSET as int] == b0[B_UNSET as int]);
            assert(self.block@[B_ZERO as int] == b0[B_ZERO as int]);
        }
        true
    }

    /// [`run_bt`] on the block, which holds the plan's words no call
    /// changes: after a call that answered (0 or 1) it still does, and is
    /// kept for the code; after a bail (2 or 3) it is kept for none.
    #[inline(always)]
    fn run<U: CodeUnit>(&mut self, b: &Bt<U>, window: &[u8], at: usize, frames: &mut Vec<u64>, Ghost(w): Ghost<Seq<U>>) -> (s: usize)
        requires
            at <= window@.len(),
            w.len() == window@.len(),
            forall|i: int| 0 <= i < w.len() ==> window@[i] as u32 == #[trigger] w[i].spec_value(),
            bt_block0(b.spec_plan().spec_lay(), u64s(old(self).spec_block()), at as int),
            calls_ok(b.spec_plan().spec_lay(), u64s(old(self).spec_block())),
            old(self).spec_block()[B_HI as int] <= window@.len(),
            lean_kept(b.spec_plan(), old(self).spec_block()),
        ensures
            final(self).spec_block().len() == old(self).spec_block().len(),
            (s <= 1 || s == 3) ==> bt_searched(
                b.spec_prog(),
                w,
                at as int,
                u64s(old(self).spec_block()),
                s as int,
                crate::linear::native::btcall::nl_blk(
                    b.spec_plan().spec_verbs(),
                    crate::vm::spec_nl::plain_nl(b.spec_prog()),
                    s as int,
                    u64s(final(self).spec_block()),
                ),
                b.spec_plan().spec_lay(),
            ),
    {
        let bid = b.id();
        let plan = b.plan();
        plan.lemma_sizes();
        let ghost kept0 = self.block@;
        let ghost blk0 = u64s(self.block@);
        self.id = 0;
        let s = run_bt(b, window, at, &mut self.block, frames, Ghost(w));
        if s <= 1 {
            proof {
                // The words no call changes are outside the store range
                // (`B_END..d0`).
                let ll = plan.spec_lay().lay();
                assert forall|q: int| 0 <= q < ll.data.len() implies #[trigger] self.block@[d0(ll) + q] as int == ll.data[q] by {
                    assert(u64s(self.block@)[d0(ll) + q] == blk0[d0(ll) + q]);
                    assert(kept0[d0(ll) + q] as int == ll.data[q]);
                }
                assert(u64s(self.block@)[B_UNSET as int] == blk0[B_UNSET as int]);
                assert(u64s(self.block@)[B_ZERO as int] == blk0[B_ZERO as int]);
                assert(lean_kept(*plan, self.block@));
            }
            self.id = bid;
        }
        s
    }
}

impl Default for LeanBuf {
    fn default() -> Self {
        LeanBuf::new()
    }
}

// A copy of a match data starts with no block kept.
impl Clone for LeanBuf {
    fn clone(&self) -> Self {
        LeanBuf::new()
    }
}

/// A UTF program has no lookaround, no atomic group (BT-atomic-u: its
/// bridge is the read set's) and no caseless backreference: what
/// the bridge to the UTF run over a window of units below 0x80 needs
/// (`btutf::anchors_ok`), for code without the bail class
/// (`btvalidate::bt_program_code`). Nor a condition or a counted group
/// ([`plain`]): that bridge is over `vm_run_c`, and the one over
/// `vm_run_cv` is the read set's, with the bail class (BT-u-cv).
pub(crate) open spec fn utf_unlooked<U>(p: Program<U>) -> bool {
    p.utf ==> (forall|k: int| 0 <= k < p.insts@.len() ==> !(#[trigger] p.insts@[k] is LookStart) && !(p.insts@[k] is AtomicStart) && !(p.insts@[k] is AtomicEnd) && crate::linear::native::btutf::no_refi(p.insts@[k]))
        && crate::vm::spec_nl::plain_nl(p)
}

/// A UTF program's lookarounds are one-step ones the bridge over a read
/// set carries to UTF mode (`btutf::look1_utf_at`, VS-look-U, #1350), or,
/// in a program of the plain route (`spec_nl::plain_nl`), groups the
/// state model runs as such in UTF mode (`spec::look_g_at`, BT-lbu:
/// lookaheads and lookbehinds of one length, BT-lbu-c's behind the wide
/// guard; `btutfg::anchors_okg`), and such groups in a program with no
/// recursion beside conditions, counted groups and verbs they do not
/// enclose too (BT-look-cond-u S1, `btutf::cv_okl`) and beside recursion
/// (BT-grp-ur, `btutf_rec::cv_okr`), and in a program with no recursion
/// lookahead assertion conditions (`spec::look_c_at`, which in
/// UTF mode admits no lookbehind; BT-look-cond-u S2a), and in a program
/// with no verb of any kind and no recursion variable-length lookbehinds of at most
/// `btlookn::LOOKN_MAX` characters (`spec_vlb::look_v_at`, BT-vlb-u,
/// #2005; `btutf::cv_okw`), and in such a program non-atomic lookaheads
/// the state model runs (`spec_napl::look_n_at`, which takes no
/// lookbehind in UTF mode; BT-napl-u part c, #2365;
/// `btutf_scsb::cv_okn_n`, the bridge's `nsl_ok`), and in such a program
/// scan_substrings (`spec_scs::scs_at`; BT-scs-u route, #2380;
/// `btutf_scsb::cv_okn`, the bridge's `btutf_scsc::scs_ok`):
/// [`bt_covered`] takes no other. Its caseless backreferences are
/// `Backref`s the same bridge carries (BT-ref-iU, `btutf::ref_ok_u`): no
/// UCP, Turkish casing or `CASELESS_RESTRICT`, and the tables' lower case
/// ASCII's. It takes a script run's check only in a program with no
/// recursion (BT-sr-u, `btutf::cv_okl`; `btutf_rec::cv_okr` has none).
/// A call, a called group's end (BT-u-rec, `btutf_rec::cv_okr`) and a
/// recursion condition beside them (BT-condR-u) are taken. An atomic
/// group too: of the plain route (BT-atomic-u, `btutfg::anchors_okg`),
/// beside conditions, counted groups and empty-iteration checks
/// (BT-atomic-u-cv, `btutf::cv_okl`) or beside recursion (BT-grp-ur,
/// `btutf_rec::cv_okr`). Its verbs are `btutf::verbs_ur`'s: unnamed ones
/// and `(*THEN)`'s markers with no recursion (BT-verbs-u), and unnamed
/// cutting verbs and `(*ACCEPT)`s beside recursion (BT-accept-u S2,
/// BT-verbs-ur). The emitter requires it of the programs it is given
/// (`btemit::emit`), and `btvalidate::bt_program_code` states it.
pub(crate) open spec fn utf_looks<U: CodeUnit>(p: Program<U>) -> bool {
    p.utf ==> forall|k: int|
        0 <= k < p.insts@.len() ==> (#[trigger] p.insts@[k] is LookStart ==> crate::linear::native::btutf::look1_utf_at(
            p,
            k,
        ) || super::spec::look_g_at(p, k) || super::spec::look_c_at(p, k) && super::spec::no_recurse(p)
            || super::spec_vlb::look_v_at(p, k) && super::spec_vlb::no_verb_any(p) && super::spec::no_recurse(p)
            || super::spec_napl::look_n_at(p, k) && super::spec_scs::verbs_cps_only(p) && super::spec::no_recurse(p)
            || super::spec_scs::scs_at(p, k) && super::spec_scs::verbs_cps_only(p) && super::spec::no_recurse(p)) && (p.insts@[k] is Verb ==> crate::linear::native::btutf::verbs_ur(p) || crate::linear::native::btutf_mark::verbs_mu(p)) && crate::linear::native::btutf::ref_ok_u(p, p.insts@[k]) && !(p.insts@[k] is AnyNewline)
            && (p.insts@[k] is ScriptRun ==> super::spec::no_recurse(p))
            && (p.insts@[k] is ExtGrapheme ==> super::spec::no_recurse(p))
}

/// [`btutf::verbs_u`](crate::linear::native::btutf::verbs_u), checked
/// (BT-verbs-u, #1968): every verb an unnamed `(*COMMIT)`, `(*PRUNE)`,
/// `(*SKIP)` or `(*THEN)`, or a `(*THEN)` alternative's marker (S2,
/// #1989), and no recursion's instruction. A lookaround or a condition's
/// assertion may enclose a verb (BT-look-cond-u S3).
pub(crate) fn verbs_u_x<U>(p: &Program<U>) -> (r: bool)
    ensures
        r == crate::linear::native::btutf::verbs_u(*p),
{
    let mut k = 0;
    while k < p.insts.len()
        invariant
            k <= p.insts@.len(),
            forall|j: int|
                0 <= j < k ==> !recurse_inst(#[trigger] p.insts@[j]) && (p.insts@[j] is Verb ==> super::spec::verb_kind(*p, j) is Some
                    || super::spec::accept_at(*p, j)),
        decreases p.insts@.len() - k,
    {
        if matches!(p.insts[k], Inst::Recurse { .. } | Inst::GroupEnd { .. }) {
            proof {
                assert(recurse_inst(p.insts@[k as int]));
            }
            return false;
        }
        // BT-accept-u (#2092): an unnamed `(*ACCEPT)` too.
        if matches!(p.insts[k], Inst::Verb { .. }) && verb_kind_x(p, k) == 0 && !crate::linear::native::btenc::accept_x(p, k) {
            return false;
        }
        k += 1;
    }
    true
}

/// [`btutf::refu_ascii`](crate::linear::native::btutf::refu_ascii),
/// checked: no UCP, neither `PCRE2_EXTRA_TURKISH_CASING` nor
/// `PCRE2_EXTRA_CASELESS_RESTRICT`, and the tables' lower case of each
/// unit below 0x80 ASCII's.
pub(crate) fn refu_ascii_x<U>(p: &Program<U>) -> (r: bool)
    ensures
        r == crate::linear::native::btutf::refu_ascii(*p),
{
    if p.ucp || p.extra_options & crate::options::EXTRA_TURKISH_CASING != 0 || p.extra_options
        & crate::options::EXTRA_CASELESS_RESTRICT != 0 {
        return false;
    }
    let mut u: u8 = 0;
    while u < 0x80
        invariant
            u <= 0x80,
            forall|j: int|
                0 <= j < u ==> #[trigger] p.tables@[crate::tables::LCC_OFFSET + j] as int
                    == crate::linear::native::btutf::ascii_lower(j),
        decreases 0x80 - u,
    {
        let want = match u {
            0x41..=0x5a => u + 0x20,
            _ => u,
        };
        if p.tables.lower(u) != want {
            return false;
        }
        u += 1;
    }
    true
}

/// Whether `p` has no recursion's instruction (`spec::no_recurse`): a
/// UTF program's script runs and assertion conditions are taken only
/// then (BT-sr-u, BT-look-cond-u S2a).
pub(crate) fn no_rec_x<U>(p: &Program<U>) -> (r: bool)
    ensures
        r == no_recurse(*p),
{
    let mut k = 0;
    while k < p.insts.len()
        invariant
            k <= p.insts@.len(),
            forall|j: int| 0 <= j < k ==> !recurse_inst(#[trigger] p.insts@[j]),
        decreases p.insts@.len() - k,
    {
        if matches!(p.insts[k], Inst::Recurse { .. } | Inst::GroupEnd { .. }) {
            proof {
                assert(recurse_inst(p.insts@[k as int]));
            }
            return false;
        }
        k += 1;
    }
    true
}

/// Whether `p` has no verb of any kind (`spec_vlb::no_verb_any`), for
/// [`utf_looks_x`]'s variable-length lookbehinds (BT-vlb-u, #2005).
pub(crate) fn no_verb_any_x<U>(p: &Program<U>) -> (r: bool)
    ensures
        r == super::spec_vlb::no_verb_any(*p),
{
    let mut k = 0;
    while k < p.insts.len()
        invariant
            k <= p.insts@.len(),
            forall|j: int| 0 <= j < k ==> !(#[trigger] p.insts@[j] is Verb),
        decreases p.insts@.len() - k,
    {
        if matches!(p.insts[k], Inst::Verb { .. }) {
            return false;
        }
        k += 1;
    }
    true
}

/// [`utf_looks`], checked: [`make`]'s and `btvalidate::check_bt_program`'s,
/// and the tests' filter before they call `btemit::emit` on a corpus
/// program.
pub(crate) fn utf_looks_x<U: CodeUnit>(p: &Program<U>) -> (r: bool)
    ensures
        r == utf_looks(*p),
{
    if !p.utf {
        return true;
    }
    let refu = refu_ascii_x(p);
    // BT-sr-u, BT-look-cond-u S2a: a script run's and an assertion
    // condition's bridge is the one over `vm_run_cv` with no recursion
    // (`btutf::cv_okl`).
    let norec = no_rec_x(p);
    // BT-verbs-u: a verb's is the one over `vm_run_cv`, the unnamed
    // verbs and `(*THEN)`'s markers (`btutf::verbs_u`), beside recursion
    // the unnamed ones (BT-verbs-ur, `btutf::verbs_ur`).
    let vu = crate::linear::native::btutf::verbs_ur_x(p);
    // BT-verbs-mu: or a mark-setting verb or a `(*SKIP:NAME)` in a program
    // of `btutf_mark::mark_u` (`btutf_mark::verbs_mu`).
    let vmu = crate::linear::native::btutf_mark::verbs_mu_x(p);
    // BT-vlb-u (#2005): a variable-length lookbehind's bridge is over a
    // program with no verb of any kind (`btutf::cv_okw`).
    let nva = no_verb_any_x(p);
    // BT-look-verb-u (#2426): a non-atomic lookaround's and a
    // scan_substring's beside unnamed `(*COMMIT)`, `(*PRUNE)` and
    // `(*SKIP)` only (`spec_scs::verbs_cps_only`).
    let cps = super::spec_scs::verbs_cps_only_x(p);
    let mut k = 0;
    while k < p.insts.len()
        invariant
            k <= p.insts@.len(),
            p.utf,
            refu == crate::linear::native::btutf::refu_ascii(*p),
            norec == no_recurse(*p),
            vu == crate::linear::native::btutf::verbs_ur(*p),
            vmu == crate::linear::native::btutf_mark::verbs_mu(*p),
            nva == super::spec_vlb::no_verb_any(*p),
            cps == super::spec_scs::verbs_cps_only(*p),
            forall|j: int|
                0 <= j < k ==> (#[trigger] p.insts@[j] is LookStart ==> crate::linear::native::btutf::look1_utf_at(*p, j)
                    || super::spec::look_g_at(*p, j) || super::spec::look_c_at(*p, j) && no_recurse(*p)
                    || super::spec_vlb::look_v_at(*p, j) && super::spec_vlb::no_verb_any(*p) && no_recurse(*p)
                    || super::spec_napl::look_n_at(*p, j) && super::spec_scs::verbs_cps_only(*p) && no_recurse(*p)
                    || super::spec_scs::scs_at(*p, j) && super::spec_scs::verbs_cps_only(*p) && no_recurse(*p))
                    && (p.insts@[j] is Verb ==> crate::linear::native::btutf::verbs_ur(*p) || crate::linear::native::btutf_mark::verbs_mu(*p)) && crate::linear::native::btutf::ref_ok_u(*p, p.insts@[j]) && !(p.insts@[j] is AnyNewline)
                    && (p.insts@[j] is ScriptRun ==> super::spec::no_recurse(*p))
                    && (p.insts@[j] is ExtGrapheme ==> super::spec::no_recurse(*p)),
        decreases p.insts@.len() - k,
    {
        // A caseless backreference list's native code is outside UTF
        // mode (BT-ref-i), a verb's in it only for the verbs of
        // `btutf::verbs_ur` (BT-verbs-u, BT-verbs-ur, below), a script run's only in
        // a program with no recursion (BT-sr), an atomic group's in any
        // (BT-atomic-u-cv; BT-grp-ur, `btutf_rec::cv_okr`); a caseless `Backref`'s is in
        // it where the bridge carries it (BT-ref-iU,
        // `btutf::refu_ascii`), and so are a condition's and a counted
        // group's (BT-u-cv, `btutf::lemma_run_view_cv`), a recursion's
        // (BT-u-rec, `btutf_rec::lemma_run_view_cvr`) and a recursion
        // condition's (BT-condR-u).
        if matches!(
            p.insts[k],
            Inst::BackrefList { caseless: true, .. } | Inst::BackrefCaseless { .. } | Inst::AnyNewline
        ) {
            return false;
        }
        // A script run's check's in UTF mode with no recursion (BT-sr-u,
        // `btutf::cv_okl`; `btutf_rec::cv_okr` has none). A callout
        // point's is in either (BT-callout-u, #2282; BT-callout-ur, #2332).
        if matches!(p.insts[k], Inst::ScriptRun { .. }) && !norec {
            return false;
        }
        // A lone `\X`'s (BT-X) only in a program with no recursion, as
        // `spec::xg_inst` admits it (`btutf::cv_okl`; `btutf_rec::cv_okr`
        // has none).
        if matches!(p.insts[k], Inst::ExtGrapheme) && !norec {
            return false;
        }
        // An unnamed verb's in UTF mode, and a `(*THEN)` alternative's
        // marker's, where every verb is one (BT-verbs-u); beside recursion
        // too, where `bt_scan` takes only `spec::rv_verbs`' (BT-verbs-ur).
        if matches!(p.insts[k], Inst::Verb { .. }) && !vu && !vmu {
            return false;
        }
        // The wide view's `LiteralAlt` (BT-wide, #1825), and its
        // `BackrefWide` and `AnyWide` (VS-wany, #1971), and its `PropWide`
        // (BT-propw, #2094), only without
        // `PCRE2_MATCH_INVALID_UTF` (`btutf::lazy_cut`): its compares read
        // units at or above 0x80, which the lazy search's cut does not take.
        if matches!(p.insts[k], Inst::LiteralAlt { .. } | Inst::BackrefWide { .. } | Inst::AnyWide { .. } | Inst::PropWide { .. }) && p.compile_options
            & crate::options::MATCH_INVALID_UTF != 0 {
            return false;
        }
        // VS-nlw (#2132): the view's `NlWide`, as `AnyWide`.
        if matches!(p.insts[k], Inst::NlWide) && p.compile_options & crate::options::MATCH_INVALID_UTF != 0 {
            return false;
        }
        if matches!(p.insts[k], Inst::Backref { caseless: true, .. }) && !refu {
            return false;
        }
        if matches!(p.insts[k], Inst::LookStart { .. }) {
            let one = look1_x(p, k) && look1_utf_x(p, k);
            // BT-look-cond-u S1: a group's bridge is the plain route's, or
            // the one over `vm_run_cv` (`btutf::cv_okl`; with recursion,
            // BT-grp-ur, `btutf_rec::cv_okr`).
            // BT-look-cond-u S2a: a lookahead assertion condition's is the
            // one over `vm_run_cv` with no recursion.
            // BT-vlb-u (#2005): a variable-length lookbehind's is the one
            // over `vm_run_cv` (`btutf::cv_okw`), of at most
            // `btlookn::LOOKN_MAX` characters (`spec_vlb::look_v_at`).
            // BT-napl-u part c (#2365): a non-atomic lookahead's is the
            // one over `vm_run_cv` with no verb and no recursion
            // (`btutf_scsb::nsl_ok`).
            // BT-scs-u route (#2380): a scan_substring's is the one over
            // `vm_run_cv` with no verb and no recursion
            // (`btutf_scsc::scs_ok`).
            // BT-look-verb-u (#2426): both beside unnamed `(*COMMIT)`,
            // `(*PRUNE)` and `(*SKIP)` too, whose boundaries are -1.
            if !one && !crate::linear::native::btenc::look_g_x(p, k) && !(norec && look_c_x(p, k))
                && !(nva && norec && crate::linear::native::btvlb::look_v_x(p, k))
                && !(cps && norec && crate::linear::native::btnapl::look_n_x(p, k))
                && !(cps && norec && crate::linear::native::btscs::scs_at_x(p, k)) {
                return false;
            }
        }
        k += 1;
    }
    true
}

/// [`btutf::look1_utf_at`](crate::linear::native::btutf::look1_utf_at) of
/// a one-step lookaround at `i`, checked: a lookbehind's body is not `.`
/// (a lookahead's may be, BT-look1-dot, #2377), and is an ASCII literal
/// of its length or, for a length of 1,
/// any other item (`spec::look1_utf_body`), or is within `LOOKN_MAX`
/// units (BT-look1-un, the wide guard, `btlookn`).
pub(crate) fn look1_utf_x<U: CodeUnit>(p: &Program<U>, i: usize) -> (r: bool)
    requires
        look1_at(*p, i as int),
    ensures
        r == crate::linear::native::btutf::look1_utf_at(*p, i as int),
{
    let body = &p.insts[i + 1];
    let max = match &p.insts[i] {
        Inst::LookStart { look, .. } => match look.kind {
            LookKind::Behind { max, .. } => max,
            _ => return true,
        },
        _ => return false,
    };
    if matches!(body, Inst::Any | Inst::AnyNotNewline) {
        return false;
    }
    max <= crate::linear::native::btlookn::LOOKN_MAX || crate::linear::native::btlookn::look1_utf_body_x(p, body, max)
}

/// A program with a mark-setting verb [`bt_scan`] takes (BT-mark part 3):
/// with no `(*ACCEPT)`, no non-atomic lookaround and no variable-length
/// lookbehind beside it, as the scan refuses past its loop, it is one
/// `spec_skw::sk_wt` admits, with no scan_substring (no arm takes one) and
/// the premises the witness bridge with marks (`witness::mark_wt`) adds;
/// with no recursion, one the run with marks admits
/// (`spec::specified_cm`). Beside recursion (BT-mark-rec, #2328) every
/// mark-setting verb is a `(*MARK:NAME)`, as the scan's
/// `btrecurse::rec_alone` gives ([`lemma_rec_alone_marks`]). A lemma of
/// its own, on a prover of its own, so that the scan's body does not
/// weigh it.
#[verifier::spinoff_prover]
proof fn lemma_scan_mark<U>(p: Program<U>, st: ScanSt, mw: int)
    requires
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] scan_at(p, j, st),
        scan_flags(p, p.insts@.len() as int, st),
        super::spec::mark_name(p, mw) is Some,
        st.rec ==> scan_rec_ok(p, st),
        !st.acc,
        !st.na,
        !st.cr,
        !st.sc,
        forall|k: int| 0 <= k < p.insts@.len() ==> !#[trigger] super::spec_vlb::vlb_hid(p, k),
        super::spec::no_skip_name(p),
    ensures
        super::spec_skw::sk_wt(p),
        !st.rec ==> super::spec::specified_cm(p),
        !super::spec::no_mark(p),
        !st.rec ==> no_recurse(p),
        super::spec::no_accept(p),
        super::spec_napl::no_napl(p),
        super::spec_scs::no_scs(p),
        super::spec::no_skip_name(p),
{
    lemma_scan_mark_cm(p, st, mw);
    assert(super::spec::mark_name(p, mw) is Some);
    if st.rec {
        if !crate::linear::native::btrecurse::rec_alone(p) {
            assert(super::spec::mark_name(p, mw) is None);
        }
        lemma_rec_alone_marks(p);
    }
    super::spec_skw::lemma_sk_wt_cm(p);
}

/// What [`bt_scan`] has of a program with recursion past its `if rec`
/// block (BT-mark-rec, #2328): `spec::rec_ready`, no cutting verb beside
/// the recursion (`btrecurse::rec_alone`), and no script run's check,
/// `\R`, assertion condition or lone `\X`, which it refuses beside
/// recursion before.
spec fn scan_rec_ok<U>(p: Program<U>, st: ScanSt) -> bool {
    &&& super::spec::rec_ready(p)
    // BT-recurse-then (#2423): or a program of `spec_rt::rt_ok` over its
    // context map, which has no named verb.
    &&& crate::linear::native::btrecurse::rec_alone(p) || (super::spec::no_mark(p) && super::spec::no_skip_name(p))
    &&& !st.sr
    &&& !st.nl
    &&& !st.lc
    &&& super::spec::no_xg(p)
}

/// A program with no `btrecurse::rec_cut` verb sets marks only with
/// `(*MARK:NAME)` (BT-mark-rec, #2328, `spec_skw::marks_only`): a named
/// `(*COMMIT)`, `(*PRUNE)` or `(*THEN)` is no unnamed verb and no
/// `(*ACCEPT)`, so it is a `rec_cut` one.
proof fn lemma_rec_alone_marks<U>(p: Program<U>)
    requires
        crate::linear::native::btrecurse::rec_alone(p),
    ensures
        super::spec_skw::marks_only(p),
{
    reveal(super::spec_skw::marks_only);
    assert forall|k: int| 0 <= k < p.insts@.len() && #[trigger] super::spec::mark_name(p, k) is Some implies super::spec::mark_only(
        p,
        k,
    ) is Some by {
        assert(!crate::linear::native::btrecurse::rec_cut(p, k));
        assert(verb_kind(p, k) is None);
        assert(!super::spec::accept_at(p, k));
    }
}

/// [`lemma_scan_mark`] with a `(*SKIP:NAME)` (BT-skipname): with no
/// lookaround too, which the scan checks past its loop, it is one
/// `spec_skw::sk_wt` admits; with a mark-setting verb or not
/// (BT-skipname-nomark, #2310: `mw` either's); beside recursion too
/// since #2329, where [`scan_rec_ok`] holds (`sk_wt` takes a
/// `(*SKIP:NAME)` beside recursion with no lookaround).
#[verifier::spinoff_prover]
proof fn lemma_scan_skip<U>(p: Program<U>, st: ScanSt, mw: int)
    requires
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] scan_at(p, j, st),
        scan_flags(p, p.insts@.len() as int, st),
        super::spec::mark_name(p, mw) is Some || super::spec::skip_named(p, mw) is Some,
        st.rec ==> scan_rec_ok(p, st),
        !st.acc,
        !st.na,
        !st.cr,
        !st.sc,
        forall|k: int| 0 <= k < p.insts@.len() ==> !#[trigger] super::spec_vlb::vlb_hid(p, k),
        super::spec::no_look(p),
    ensures
        super::spec_skw::sk_wt(p),
        crate::linear::native::btskipn::mk(p),
        !st.rec ==> no_recurse(p),
        super::spec::no_accept(p),
        super::spec_napl::no_napl(p),
        super::spec_scs::no_scs(p),
{
    lemma_scan_mark_cm(p, st, mw);
    if st.rec {
        // #2329: beside recursion, `rec_alone` gives `sk_wt`'s marks.
        lemma_rec_alone_marks(p);
    }
    if super::spec::mark_name(p, mw) is Some {
        assert(!super::spec::no_mark(p));
    } else {
        assert(!super::spec::no_skip_name(p));
    }
}

/// What [`bt_scan`] needs of a program with a mark-setting verb, with a
/// `(*SKIP:NAME)` ([`lemma_scan_skip`]) or not ([`lemma_scan_mark`]), in
/// one call, so that the scan's body holds only these facts; or of one
/// with a `(*SKIP:NAME)` and no mark-setting verb (BT-skipname-nomark,
/// #2310).
#[verifier::spinoff_prover]
proof fn lemma_scan_mk<U>(p: Program<U>, st: ScanSt, mw: int, sk: bool)
    requires
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] scan_at(p, j, st),
        scan_flags(p, p.insts@.len() as int, st),
        super::spec::mark_name(p, mw) is Some || super::spec::skip_named(p, mw) is Some,
        st.rec ==> scan_rec_ok(p, st),
        !st.acc,
        !st.na,
        !st.cr,
        !st.sc,
        forall|k: int| 0 <= k < p.insts@.len() ==> !#[trigger] super::spec_vlb::vlb_hid(p, k),
        sk == !super::spec::no_skip_name(p),
        sk ==> super::spec::no_look(p),
    ensures
        super::spec_skw::sk_wt(p),
        crate::linear::native::btskipn::mk(p),
        !st.rec ==> no_recurse(p),
        super::spec::no_accept(p),
        super::spec_napl::no_napl(p),
        !sk && !st.rec ==> super::spec::specified_cm(p),
{
    if sk {
        lemma_scan_skip(p, st, mw);
    } else {
        assert(super::spec::skip_named(p, mw) is None);
        lemma_scan_mark(p, st, mw);
    }
}

/// [`lemma_scan_mark`]'s body: the scan's facts give `specified_cm`'s
/// clause at each instruction, or `(*SKIP:NAME)` (BT-skipname,
/// `spec_skw::sk_insts`), and the rest; beside recursion too (BT-mark-rec,
/// #2328), where [`scan_rec_ok`] holds.
#[verifier::spinoff_prover]
proof fn lemma_scan_mark_cm<U>(p: Program<U>, st: ScanSt, mw: int)
    requires
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] scan_at(p, j, st),
        scan_flags(p, p.insts@.len() as int, st),
        st.rec ==> scan_rec_ok(p, st),
        !st.acc,
        !st.na,
        !st.cr,
        !st.sc,
        forall|k: int| 0 <= k < p.insts@.len() ==> !#[trigger] super::spec_vlb::vlb_hid(p, k),
    ensures
        super::spec_skw::sk_insts(p),
        !st.rec ==> no_recurse(p),
        super::spec::no_accept(p),
        super::spec_napl::no_napl(p),
        super::spec_scs::no_scs(p),
{
    lemma_scan_open(p, st);
    let n = p.insts@.len();
    if !st.rec {
        assert(no_recurse(p));
    }
    assert(super::spec::no_accept(p));
    assert forall|k: int| 0 <= k < n implies !#[trigger] super::spec_napl::look_n_at(p, k) && !super::spec_vlb::look_v_at(
        p,
        k,
    ) by {
        super::spec_vlb::lemma_vlb_hid(p, k);
        if super::spec_napl::look_n_at(p, k) {
            super::spec_napl::lemma_look_n_apart(p, k);
            assert(p.insts@[k] == p.insts@[k]);
        }
    }
    assert forall|k: int| 0 <= k < n implies !#[trigger] super::spec_scs::scs_at(p, k) by {
        if super::spec_scs::scs_at(p, k) {
            super::spec_scs::lemma_scs_apart(p, k);
            super::spec_vlb::lemma_vlb_hid(p, k);
            assert(p.insts@[k] == p.insts@[k]);
        }
    }
    reveal(super::spec_skw::sk_insts);
    reveal(super::spec::nl_inst);
    reveal(super::spec::co_inst);
    assert forall|i: int| 0 <= i < n implies (specified_inst(#[trigger] p.insts@[i]) || state_inst(p.insts@[i])
        || ref_any(p, p.insts@[i]) || look1_inst(p, i) || group_inst(p, i) || verb_kind(p, i) is Some || cond_inst(
        p.insts@[i],
    ) || count_inst(p.insts@[i]) || (recurse_inst(p.insts@[i]) && super::spec::rec_ready(p))
        || super::spec::look_c_inst(p, i) || super::spec::accept_inst(p, i) || super::spec::sr_inst(p, i)
        || super::spec::xg_inst(p, i) || super::spec::nl_inst(p, i) || super::spec::cond_r_ok(p, i)
        || super::spec_napl::look_n_inst(p, i) || super::spec::co_inst(p, i) || super::spec_scs::scs_inst(p, i)
        || super::spec_vlb::look_v_inst(p, i) || super::spec::mark_name(p, i) is Some || super::spec::skip_named(p, i)
        is Some) && (p.insts@[i] is RepeatOne
        ==> rep_local(p, i) || super::nlrep::nl_rep_ok(p, i) || super::xrep::xg_rep(p, i)) by {
        assert(!super::spec::cond_r_inst(p.insts@[i]));
        assert(!super::spec::accept_at(p, i));
        assert(!super::spec_vlb::vlb_hid(p, i));
        if lc_pre(p, i) {
            assert(super::spec::look_c_inst(p, i));
        }
        if p.insts@[i] is ScriptRun {
            assert(super::spec::sr_inst(p, i));
        }
        if co_pre(p, i) {
            assert(super::spec::co_inst(p, i));
        }
        if super::spec::nl_at(p, i) {
            assert(super::spec::nl_inst(p, i));
        }
        // BT-X: a lone `\X` is `spec::xg_inst`'s, with no recursion;
        // beside recursion the scan refuses one (`scan_rec_ok`).
        if p.insts@[i] is ExtGrapheme {
            if !st.rec {
                crate::linear::native::btxg::lemma_scan_xg_inst(p);
            }
            assert(super::spec::xg_at(p, i));
        }
    }
}

/// A callout point at `i` [`bt_scan`] takes (BT-callout-nop, #1831): one
/// that names a callout point of the program: `spec::co_inst`'s, beside
/// recursion too since BT-callout-rec (#2287).
pub(crate) open spec fn co_pre<U>(p: Program<U>, i: int) -> bool {
    &&& super::spec::co_at(p, i)
    &&& p.insts@[i] matches Inst::Callout(n) && (n as int) < p.callouts@.len()
}

/// An assertion condition at `i` ([`bt_scan`], BT-look-cond):
/// `spec::look_c_at`, its "no" branch past it; `spec::look_c_inst` once
/// the program has no recursion.
pub(crate) open spec fn lc_pre<U>(p: Program<U>, i: int) -> bool {
    &&& super::spec::look_c_at(p, i)
    &&& p.insts@[i] matches Inst::LookStart { cond_no: Some(t), .. } && i < t
}

/// The flags [`bt_scan`] carries over the instructions before the one it
/// looks at, which its arms' helpers (`scan_verb` to [`scan_local`]) read
/// and set (#2007): one query per arm, so that an arm added later weighs
/// only its own proof (arms that share a query cost far more than the sum
/// of their costs apart). The ghost fields are the proof's only.
struct ScanSt {
    stateful: bool,
    look: bool,
    verb: bool,
    rec: bool,
    cr: bool,
    lc: bool,
    nl: bool,
    acc: bool,
    sr: bool,
    co: bool,
    na: bool,
    sc: bool,
    group: Ghost<bool>,
    refi: Ghost<bool>,
    cnd: Ghost<bool>,
    sw: Ghost<int>,
    lw: Ghost<int>,
    vw: Ghost<int>,
    rw: Ghost<int>,
}

/// A mark-setting verb at `j` (BT-mark part 3, `spec::mark_name`), as
/// [`scan_at`]'s kinds see it: opaque, so that only [`scan_mark`], which
/// takes one, and [`lemma_scan_open`] read it. BT-skipname: or a
/// `(*SKIP:NAME)` (`spec::skip_named`).
#[verifier::opaque]
spec fn scan_mark_at<U>(p: Program<U>, j: int) -> bool {
    super::spec::mark_name(p, j) is Some || super::spec::skip_named(p, j) is Some
}

/// A lone `\X` at `j` (BT-X, [`scan_xg`], `spec::xg_at`), as
/// [`scan_at`]'s kinds see it: opaque, as [`scan_mark_at`] is, so that
/// only [`scan_xg`] and [`lemma_scan_open`] read it and the other arms
/// do not weigh it (#2007: an arm weighs only its own proof). The scan
/// keeps no flag for it (a field of [`ScanSt`] doubled the other arms'
/// shares); a recursion beside it is refused past the loop by
/// `btxg::xg_free_x`.
#[verifier::opaque]
spec fn scan_xg_at<U>(p: Program<U>, j: int) -> bool {
    super::spec::xg_at(p, j)
}

/// What [`bt_scan`] knows of the instruction at `j`, once it is past it,
/// under the flags `st` (BT-look-cond-v): its loop invariant holds it for
/// each instruction before the one it looks at.
spec fn scan_at<U>(p: Program<U>, j: int, st: ScanSt) -> bool {
    &&& specified_inst(p.insts@[j]) || state_inst(p.insts@[j]) || ref_any(p, p.insts@[j]) || look1_inst(p, j)
        || group_inst(p, j) || verb_kind(p, j) is Some || cond_inst(p.insts@[j]) || count_inst(p.insts@[j])
        || recurse_inst(p.insts@[j]) || lc_pre(p, j) || super::spec::accept_at(p, j) || super::spec::nl_at(p, j)
        || super::spec::cond_r_inst(p.insts@[j]) || p.insts@[j] is ScriptRun || co_pre(p, j)
        || (st.na && super::spec_napl::look_n_hid(p, j)) || super::spec_vlb::vlb_hid(p, j)
        || (st.sc && super::spec_scs::scs_hid(p, j))
        || scan_mark_at(p, j) || scan_xg_at(p, j)
    &&& !st.co ==> !(p.insts@[j] is Callout)
    &&& p.insts@[j] is RepeatOne ==> rep_local(p, j) || super::nlrep::nl_rep_ok(p, j) || super::xrep::xg_rep(p, j)
    &&& !st.rec ==> !recurse_inst(p.insts@[j])
    &&& !st.cr ==> !super::spec::cond_r_inst(p.insts@[j])
    &&& !st.acc ==> !super::spec::accept_at(p, j)
    &&& !st.sr ==> !(p.insts@[j] is ScriptRun)
    &&& !st.lc ==> !super::spec::look_c_at(p, j)
    &&& !st.nl ==> !super::spec::nl_at(p, j)
    &&& !st.verb ==> verb_kind(p, j) is None
    &&& !st.verb && !st.refi@ && !st.cnd@ ==> specified_inst(p.insts@[j]) || state_inst(p.insts@[j]) || ref_inst(
        p.insts@[j],
    ) || look1_inst(p, j) || group_inst(p, j)
    &&& !st.cnd@ ==> !(p.insts@[j] is Cond) && !count_inst(p.insts@[j])
    &&& !st.group@ && !st.verb && !st.refi@ && !st.cnd@ ==> specified_inst(p.insts@[j]) || state_inst(p.insts@[j])
        || ref_inst(p.insts@[j]) || look1_inst(p, j)
    &&& !st.look ==> specified_inst(p.insts@[j]) || state_inst(p.insts@[j]) || ref_inst(p.insts@[j])
}

/// The flags' own facts once [`bt_scan`] has looked at the instructions
/// before `i`: what each implies, and a witness for each that needs one
/// (BT-look-cond-v: witnesses rather than existentials, which each arm
/// would prove again).
spec fn scan_flags<U>(p: Program<U>, i: int, st: ScanSt) -> bool {
    &&& st.rec ==> st.cnd@
    &&& st.acc ==> st.cnd@
    &&& st.sr ==> st.cnd@
    &&& st.lc ==> st.cnd@
    &&& st.nl ==> st.cnd@
    &&& st.cr ==> st.cnd@
    &&& st.co ==> st.cnd@
    &&& st.sc ==> st.cnd@
    // In UTF mode a condition, a counted group (BT-u-cv), a recursion
    // (BT-u-rec), a script run's check (BT-sr-u) and an unnamed
    // `(*ACCEPT)` (BT-accept-u) only; its verbs `btutf::verbs_ur`'s
    // (BT-verbs-ur).
    &&& st.acc && p.utf ==> crate::linear::native::btutf::verbs_ur(p)
    &&& st.rec ==> 0 <= st.rw@ < i && recurse_inst(p.insts@[st.rw@])
    &&& st.stateful ==> 0 <= st.sw@ < i && state_inst(p.insts@[st.sw@])
    &&& st.look ==> 0 <= st.lw@ < i && !specified_inst(p.insts@[st.lw@])
    &&& st.verb ==> 0 <= st.vw@ < i && verb_kind(p, st.vw@) is Some
    // BT-verbs-mu2 (#2429): or the verbs of a `btutf_mark::mark_u`
    // program beside a mark (`btutf_mark::verbs_mu`), opaque in
    // `btutf_mark::verbs_um` so that the other arms do not weigh them.
    &&& st.verb && p.utf ==> crate::linear::native::btutf_mark::verbs_um(p)
}

/// The flags only go from false to true over the scan, so that what
/// [`scan_at`] held of an instruction under `a` it holds under `b`.
spec fn scan_mono(a: ScanSt, b: ScanSt) -> bool {
    &&& a.stateful ==> b.stateful
    &&& a.look ==> b.look
    &&& a.verb ==> b.verb
    &&& a.rec ==> b.rec
    &&& a.cr ==> b.cr
    &&& a.lc ==> b.lc
    &&& a.nl ==> b.nl
    &&& a.acc ==> b.acc
    &&& a.sr ==> b.sr
    &&& a.co ==> b.co
    &&& a.na ==> b.na
    &&& a.sc ==> b.sc
    &&& a.group@ ==> b.group@
    &&& a.refi@ ==> b.refi@
    &&& a.cnd@ ==> b.cnd@
}

/// A helper of [`bt_scan`] took the instruction at `i`, moving the flags
/// from `a` to `b`.
spec fn scan_next<U>(p: Program<U>, i: int, a: ScanSt, b: ScanSt) -> bool {
    &&& scan_mono(a, b)
    &&& scan_at(p, i, b)
    &&& scan_flags(p, i + 1, b)
}

/// [`bt_scan`]'s step: what it knew of the instructions before `i` under
/// `a` it knows under `b`, and of the one at `i` too.
proof fn lemma_scan_extend<U>(p: Program<U>, i: int, a: ScanSt, b: ScanSt)
    requires
        forall|j: int| 0 <= j < i ==> #[trigger] scan_at(p, j, a),
        scan_next(p, i, a, b),
    ensures
        forall|j: int| 0 <= j < i + 1 ==> #[trigger] scan_at(p, j, b),
        scan_flags(p, i + 1, b),
        a.look ==> b.look,
{
    assert forall|j: int| 0 <= j < i + 1 implies #[trigger] scan_at(p, j, b) by {
        if j < i {
            assert(scan_at(p, j, a));
        }
    }
}

/// [`scan_at`] of every instruction, spelled out under the trigger the
/// proof past [`bt_scan`]'s loop instantiates.
proof fn lemma_scan_open<U>(p: Program<U>, st: ScanSt)
    requires
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] scan_at(p, j, st),
    ensures
        forall|j: int|
            #![trigger p.insts@[j]]
            0 <= j < p.insts@.len() ==> {
                &&& specified_inst(p.insts@[j]) || state_inst(p.insts@[j]) || ref_any(p, p.insts@[j]) || look1_inst(p, j)
                    || group_inst(p, j) || verb_kind(p, j) is Some || cond_inst(p.insts@[j]) || count_inst(p.insts@[j])
                    || recurse_inst(p.insts@[j]) || lc_pre(p, j) || super::spec::accept_at(p, j) || super::spec::nl_at(p, j)
                    || super::spec::cond_r_inst(p.insts@[j]) || p.insts@[j] is ScriptRun || co_pre(p, j)
                    || (st.na && super::spec_napl::look_n_hid(p, j)) || super::spec_vlb::vlb_hid(p, j)
                    || (st.sc && super::spec_scs::scs_hid(p, j))
                    || super::spec::mark_name(p, j) is Some || super::spec::skip_named(p, j) is Some
                    || super::spec::xg_at(p, j)
                &&& !st.co ==> !(p.insts@[j] is Callout)
                &&& p.insts@[j] is RepeatOne ==> rep_local(p, j) || super::nlrep::nl_rep_ok(p, j)
                    || super::xrep::xg_rep(p, j)
                &&& !st.rec ==> !recurse_inst(p.insts@[j])
                &&& !st.cr ==> !super::spec::cond_r_inst(p.insts@[j])
                &&& !st.acc ==> !super::spec::accept_at(p, j)
                &&& !st.sr ==> !(p.insts@[j] is ScriptRun)
                &&& !st.lc ==> !super::spec::look_c_at(p, j)
                &&& !st.nl ==> !super::spec::nl_at(p, j)
                &&& !st.verb ==> verb_kind(p, j) is None
                &&& !st.verb && !st.refi@ && !st.cnd@ ==> specified_inst(p.insts@[j]) || state_inst(p.insts@[j])
                    || ref_inst(p.insts@[j]) || look1_inst(p, j) || group_inst(p, j)
                &&& !st.cnd@ ==> !(p.insts@[j] is Cond) && !count_inst(p.insts@[j])
                &&& !st.group@ && !st.verb && !st.refi@ && !st.cnd@ ==> specified_inst(p.insts@[j]) || state_inst(
                    p.insts@[j],
                ) || ref_inst(p.insts@[j]) || look1_inst(p, j)
                &&& !st.look ==> specified_inst(p.insts@[j]) || state_inst(p.insts@[j]) || ref_inst(p.insts@[j])
            },
{
    reveal(scan_mark_at);
    reveal(scan_xg_at);
    assert forall|j: int| 0 <= j < p.insts@.len() implies scan_at(p, j, st) && #[trigger] p.insts@[j] == p.insts@[j] by {
        assert(scan_at(p, j, st));
    }
}

/// [`bt_scan`]'s arm for an unnamed verb (BT-verbs), outside UTF mode, or
/// in it where every verb is one of `btutf::verbs_u` (BT-verbs-u) or,
/// beside recursion, `btutf::verbs_ur`'s (BT-verbs-ur): the
/// code takes the driver's attempts, as a lookaround's does (`look`).
/// False where the scan refuses the program; each arm's helper below
/// answers the same way.
#[verifier::spinoff_prover]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn scan_verb<U>(p: &Program<U>, i: usize, st: &mut ScanSt) -> (r: bool)
    requires
        i < p.insts@.len(),
        scan_flags(*p, i as int, *old(st)),
        verb_kind(*p, i as int) is Some,
    ensures
        r ==> scan_next(*p, i as int, *old(st), *final(st)),
{
    // `btutf_mark::verbs_um_x` walks the whole program, so only the first
    // verb calls it: after it, `verb && p.utf` carries `verbs_ur` or
    // `verbs_mu` (`verbs_um`, `scan_flags`), and the scan stays linear. Beside
    // recursion (BT-verbs-ur) the checks past the loop take only
    // `spec::rv_verbs`' (`rec_alone_x`). BT-verbs-mu2 (#2429): an unnamed
    // verb beside a mark in a UTF program of `btutf_mark::mark_u`, which
    // the native side admits (`verbs_mu`).
    if p.utf && !st.verb && !crate::linear::native::btutf_mark::verbs_um_x(p) {
        return false;
    }
    proof {
        assert(!specified_inst(p.insts@[i as int]));
    }
    st.look = true;
    st.verb = true;
    st.lw = Ghost(i as int);
    st.vw = Ghost(i as int);
    true
}

/// [`bt_scan`]'s arm for a mark-setting verb (BT-mark part 3,
/// `spec::mark_name`: `(*MARK:NAME)` or a named `(*COMMIT)`, `(*PRUNE)`
/// or `(*THEN)`): the code takes the driver's attempts, as a verb's does
/// (`look`). A recursion, an `(*ACCEPT)`, a non-atomic lookaround or a
/// variable-length lookbehind beside it is refused past the loop
/// (`btsim::mark_lay`'s programs), and in UTF mode (BT-verbs-mu) a
/// program that is not `btutf_mark::mark_u`'s; every refusal leaves the
/// program to the VM (JS8). The scan itself keeps whether it met one and
/// where (`mk`, `mw`), out of [`ScanSt`], so that no other arm's proof
/// weighs them.
#[verifier::spinoff_prover]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn scan_mark<U>(p: &Program<U>, i: usize, st: &mut ScanSt) -> (r: bool)
    requires
        i < p.insts@.len(),
        scan_flags(*p, i as int, *old(st)),
        super::spec::mark_name(*p, i as int) is Some || super::spec::skip_named(*p, i as int) is Some,
    ensures
        r ==> scan_next(*p, i as int, *old(st), *final(st)),
        r ==> final(st).look,
{
    proof {
        reveal(scan_mark_at);
        assert(!specified_inst(p.insts@[i as int]));
        assert(verb_kind(*p, i as int) is None);
        assert(!super::spec::accept_at(*p, i as int));
    }
    st.cnd = Ghost(true);
    st.look = true;
    st.lw = Ghost(i as int);
    true
}

/// [`bt_scan`]'s arm for an unnamed `(*ACCEPT)` (BT-accept,
/// `spec::accept_inst`): the code takes the driver's attempts, as a
/// verb's does (`look`). A verb beside it is taken (BT-accept-b), and a
/// recursion (BT-accept-rec, #1771), whose layout refuses one inside a
/// lookaround (`btsim::accept_ok`). In UTF mode (BT-accept-u, #2092)
/// only where every verb is one of `btutf::verbs_u` (`verbs_u_x`), or
/// (S2, #2120) an unnamed `(*ACCEPT)` (`btutf::acc_only_x`), or
/// (BT-verbs-ur, #2171) one of `btutf::verbs_rv`, beside recursion too
/// (`btutf::verbs_ur_x`).
#[verifier::spinoff_prover]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn scan_acc<U>(p: &Program<U>, i: usize, st: &mut ScanSt) -> (r: bool)
    requires
        i < p.insts@.len(),
        scan_flags(*p, i as int, *old(st)),
        super::spec::accept_at(*p, i as int),
    ensures
        r ==> scan_next(*p, i as int, *old(st), *final(st)),
{
    // BT-accept-u (#2092): in UTF mode where every verb is one of
    // `btutf::verbs_ur`, which an earlier `(*ACCEPT)` carries
    // (`scan_flags`), so the walk runs once and the scan stays linear. A
    // verb no longer carries it (BT-verbs-mu2, #2429: `verbs_mu` too).
    if p.utf && !st.acc && !crate::linear::native::btutf::verbs_ur_x(p) {
        return false;
    }
    proof {
        assert(!specified_inst(p.insts@[i as int]));
    }
    st.cnd = Ghost(true);
    st.acc = true;
    st.look = true;
    st.lw = Ghost(i as int);
    true
}

/// [`bt_scan`]'s arm for a script run's check (BT-sr, `spec::sr_inst`;
/// in UTF mode BT-sr-u's ASCII-only bail form): the code takes the
/// driver's attempts, as a verb's does (`look`). A recursion beside it is
/// refused past the loop.
#[verifier::spinoff_prover]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn scan_sr<U>(p: &Program<U>, i: usize, st: &mut ScanSt) -> (r: bool)
    requires
        i < p.insts@.len(),
        scan_flags(*p, i as int, *old(st)),
        p.insts@[i as int] is ScriptRun,
    ensures
        r ==> scan_next(*p, i as int, *old(st), *final(st)),
{
    proof {
        assert(!specified_inst(p.insts@[i as int]));
    }
    st.cnd = Ghost(true);
    st.sr = true;
    st.look = true;
    st.lw = Ghost(i as int);
    true
}

/// [`bt_scan`]'s arm for a condition on the capture state (BT-cond,
/// `spec::cond_inst`), in UTF mode too (BT-u-cv): the code takes the
/// driver's attempts, as a verb's does (`look`).
#[verifier::spinoff_prover]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn scan_cond<U>(p: &Program<U>, i: usize, st: &mut ScanSt) -> (r: bool)
    requires
        i < p.insts@.len(),
        scan_flags(*p, i as int, *old(st)),
        p.insts@[i as int] matches Inst::Cond { cond: Condition::Group(_), .. } || p.insts@[i as int] matches Inst::Cond {
            cond: Condition::GroupList(_),
            ..
        },
    ensures
        r ==> scan_next(*p, i as int, *old(st), *final(st)),
{
    proof {
        // One case at a time, and the kinds it is not, stated once (the
        // query's share).
        if p.insts@[i as int] matches Inst::Cond { cond: Condition::Group(_), .. } {
            assert(cond_inst(p.insts@[i as int]));
            assert(!specified_inst(p.insts@[i as int]));
        } else {
            assert(cond_inst(p.insts@[i as int]));
            assert(!specified_inst(p.insts@[i as int]));
        }
        assert(verb_kind(*p, i as int) is None);
        assert(!super::spec::accept_at(*p, i as int));
        assert(!super::spec::look_c_at(*p, i as int));
        assert(!super::spec::nl_at(*p, i as int));
        assert(!recurse_inst(p.insts@[i as int]));
        assert(!super::spec::cond_r_inst(p.insts@[i as int]));
    }
    st.cnd = Ghost(true);
    st.look = true;
    st.lw = Ghost(i as int);
    true
}

/// [`bt_scan`]'s arm for any other condition: a recursion condition
/// (BT-cond-R, #1794, `spec::cond_r_inst`), in UTF mode too
/// (BT-condR-u), in a program with recursion (checked past the loop);
/// it refuses the rest.
#[verifier::spinoff_prover]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn scan_cond_r<U>(p: &Program<U>, i: usize, st: &mut ScanSt) -> (r: bool)
    requires
        i < p.insts@.len(),
        scan_flags(*p, i as int, *old(st)),
        p.insts@[i as int] is Cond,
    ensures
        r ==> scan_next(*p, i as int, *old(st), *final(st)),
{
    if let Inst::Cond { cond, .. } = p.insts[i] {
        if !matches!(cond, Condition::Recursion | Condition::RecursionGroup(_) | Condition::RecursionList(_)) {
            return false;
        }
        proof {
            assert(super::spec::cond_r_inst(p.insts@[i as int]));
            assert(!specified_inst(p.insts@[i as int]));
        }
        st.cr = true;
        st.cnd = Ghost(true);
        st.look = true;
        st.lw = Ghost(i as int);
        return true;
    }
    false
}

/// [`bt_scan`]'s arm for a call or a called group's end (BT-recurse), in
/// UTF mode too (BT-u-rec): the code takes the driver's attempts, as a
/// condition's does; the program's chain map and return lists are
/// checked past the loop (`spec::rec_ready`).
#[verifier::spinoff_prover]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn scan_rec<U>(p: &Program<U>, i: usize, st: &mut ScanSt) -> (r: bool)
    requires
        i < p.insts@.len(),
        scan_flags(*p, i as int, *old(st)),
        p.insts@[i as int] is Recurse || p.insts@[i as int] is GroupEnd,
    ensures
        r ==> scan_next(*p, i as int, *old(st), *final(st)),
{
    proof {
        // One case at a time.
        if p.insts@[i as int] is Recurse {
            assert(recurse_inst(p.insts@[i as int]));
            assert(!specified_inst(p.insts@[i as int]));
        } else {
            assert(recurse_inst(p.insts@[i as int]));
            assert(!specified_inst(p.insts@[i as int]));
        }
    }
    st.cnd = Ghost(true);
    st.rw = Ghost(i as int);
    st.rec = true;
    st.look = true;
    st.lw = Ghost(i as int);
    true
}

/// [`bt_scan`]'s arm for a counted group's test or an empty-iteration
/// check (BT-count, `spec::count_inst`), in UTF mode too (BT-u-cv): the
/// code takes the driver's attempts, as a condition's does.
#[verifier::spinoff_prover]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn scan_count<U>(p: &Program<U>, i: usize, st: &mut ScanSt) -> (r: bool)
    requires
        i < p.insts@.len(),
        scan_flags(*p, i as int, *old(st)),
        p.insts@[i as int] is Repeat || p.insts@[i as int] is NullCheck,
    ensures
        r ==> scan_next(*p, i as int, *old(st), *final(st)),
{
    proof {
        assert(count_inst(p.insts@[i as int]));
        assert(!specified_inst(p.insts@[i as int]));
    }
    st.cnd = Ghost(true);
    st.look = true;
    st.lw = Ghost(i as int);
    true
}

/// [`bt_scan`]'s arm for a lone `\R` (BT-R, `spec::nl_inst`): the code
/// takes the driver's attempts, as a condition's does, laid out with
/// verbs (`btsim::lay_nc`). A recursion beside it is refused past the
/// loop. In UTF mode too (BT-R-utf, #1784): the program's own code
/// refuses it ([`utf_looks`]), and [`make`] takes its wide view's, whose
/// lone `\R` is `NlWide`; a greedy or possessive repeat's `\R` is taken in
/// UTF mode by [`scan_rep`] (`btnlrep::nlrep_scan_x`, BT-R-rep-utf).
#[verifier::spinoff_prover]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn scan_nl<U>(p: &Program<U>, i: usize, st: &mut ScanSt) -> (r: bool)
    requires
        i < p.insts@.len(),
        scan_flags(*p, i as int, *old(st)),
        p.insts@[i as int] is AnyNewline,
    ensures
        r ==> scan_next(*p, i as int, *old(st), *final(st)),
{
    proof {
        assert(super::spec::nl_at(*p, i as int));
        assert(!specified_inst(p.insts@[i as int]));
    }
    st.cnd = Ghost(true);
    st.nl = true;
    st.look = true;
    st.lw = Ghost(i as int);
    true
}

/// [`bt_scan`]'s arm for a callout point (BT-callout-nop, #1831,
/// `spec::co_inst`), in either mode (BT-callout-u, #2282), naming one of the program's
/// callout points: with no callout function a step on with no code, laid
/// out with verbs (`btsim::inst_ok`), its answers over `vm_run_cv`; with
/// one the call takes the VM (docs/jit.md JS8). Beside recursion too
/// since BT-callout-rec (#2287).
#[verifier::spinoff_prover]
fn scan_co<U>(p: &Program<U>, i: usize, st: &mut ScanSt) -> (r: bool)
    requires
        i < p.insts@.len(),
        scan_flags(*p, i as int, *old(st)),
        p.insts@[i as int] is Callout,
    ensures
        r ==> scan_next(*p, i as int, *old(st), *final(st)),
{
    if let Inst::Callout(c) = p.insts[i] {
        if c as usize >= p.callouts.len() {
            return false;
        }
        return scan_co_ok(p, i, st);
    }
    false
}

/// [`scan_co`]'s callout point, once it names one of the program's.
#[verifier::spinoff_prover]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn scan_co_ok<U>(p: &Program<U>, i: usize, st: &mut ScanSt) -> (r: bool)
    requires
        i < p.insts@.len(),
        scan_flags(*p, i as int, *old(st)),
        co_pre(*p, i as int),
    ensures
        r ==> scan_next(*p, i as int, *old(st), *final(st)),
{
    proof {
        assert(!specified_inst(p.insts@[i as int]));
    }
    st.cnd = Ghost(true);
    st.co = true;
    st.look = true;
    st.lw = Ghost(i as int);
    true
}

/// [`bt_scan`]'s arm for a non-atomic lookaround's start (BT-napl,
/// `spec_napl::look_n_inst`; in UTF mode a lookahead's only, which
/// `vm::bt::utf_looks` admits, BT-napl-u part c): the code takes the
/// driver's attempts, as a condition's does, laid out with verbs
/// (`btsim::lay_nc`). Its program is checked past the loop
/// (`spec_napl::napl_prog`).
#[verifier::spinoff_prover]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn scan_napl<U>(p: &Program<U>, i: usize, st: &mut ScanSt) -> (r: bool)
    requires
        i < p.insts@.len(),
        scan_flags(*p, i as int, *old(st)),
        p.insts@[i as int] is LookStart,
        super::spec_napl::look_n_hid(*p, i as int),
    ensures
        r ==> scan_next(*p, i as int, *old(st), *final(st)),
{
    proof {
        super::spec_napl::lemma_look_n_hid(*p, i as int);
        assert(!specified_inst(p.insts@[i as int]));
    }
    st.cnd = Ghost(true);
    st.lw = Ghost(i as int);
    st.na = true;
    st.look = true;
    true
}

/// [`bt_scan`]'s arm for a scan_substring's start (BT-scs,
/// `spec_scs::scs_inst`; in UTF mode too, which [`utf_looks`] admits,
/// BT-scs-u route, #2380): the code takes the driver's attempts, as a
/// non-atomic lookaround's does. Its program is checked past the loop
/// (`btscs::scs_prog_x`).
#[verifier::spinoff_prover]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn scan_scs<U>(p: &Program<U>, i: usize, st: &mut ScanSt) -> (r: bool)
    requires
        i < p.insts@.len(),
        scan_flags(*p, i as int, *old(st)),
        p.insts@[i as int] is LookStart,
        super::spec_scs::scs_hid(*p, i as int),
    ensures
        r ==> scan_next(*p, i as int, *old(st), *final(st)),
{
    proof {
        super::spec_scs::lemma_scs_hid(*p, i as int);
        assert(!specified_inst(p.insts@[i as int]));
    }
    st.cnd = Ghost(true);
    st.lw = Ghost(i as int);
    st.sc = true;
    st.look = true;
    true
}

/// [`bt_scan`]'s arm for an assertion condition (BT-look-cond,
/// `spec::look_c_inst`), in UTF mode too (BT-look-cond-u S2a, where
/// `look_c_at` admits lookaheads only), its "no" branch past it: the
/// code takes the driver's attempts, as a condition's does. A verb or a
/// recursion beside it is refused past the loop.
#[verifier::spinoff_prover]
fn scan_lc<U>(p: &Program<U>, i: usize, st: &mut ScanSt) -> (r: bool)
    requires
        i < p.insts@.len(),
        scan_flags(*p, i as int, *old(st)),
        super::spec::look_c_at(*p, i as int),
    ensures
        r ==> scan_next(*p, i as int, *old(st), *final(st)),
{
    if let Inst::LookStart { cond_no: Some(t), .. } = p.insts[i] {
        if t as usize <= i {
            return false;
        }
        proof {
            assert(lc_pre(*p, i as int));
            assert(!specified_inst(p.insts@[i as int]));
        }
        st.cnd = Ghost(true);
        st.lc = true;
        st.look = true;
        st.lw = Ghost(i as int);
        return true;
    }
    false
}

/// [`bt_scan`]'s arm for a one-step lookaround's start or end (BT2a,
/// `spec::look1_inst`).
#[verifier::spinoff_prover]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn scan_look1<U>(p: &Program<U>, i: usize, st: &mut ScanSt) -> (r: bool)
    requires
        i < p.insts@.len(),
        scan_flags(*p, i as int, *old(st)),
        look1_inst(*p, i as int),
        p.insts@[i as int] is LookStart || p.insts@[i as int] is LookEnd,
        !super::spec::look_c_at(*p, i as int),
    ensures
        r ==> scan_next(*p, i as int, *old(st), *final(st)),
{
    st.look = true;
    st.lw = Ghost(i as int);
    true
}

/// [`bt_scan`]'s arm for a group's part (BT-group): any `AtomicStart`,
/// `AtomicEnd` or other `LookEnd`, and the `LookStart` of a lookaround
/// the state model runs as a group.
#[verifier::spinoff_prover]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn scan_group<U>(p: &Program<U>, i: usize, st: &mut ScanSt) -> (r: bool)
    requires
        i < p.insts@.len(),
        scan_flags(*p, i as int, *old(st)),
        group_inst(*p, i as int),
        !super::spec::look_c_at(*p, i as int),
    ensures
        r ==> scan_next(*p, i as int, *old(st), *final(st)),
{
    st.look = true;
    st.group = Ghost(true);
    st.lw = Ghost(i as int);
    true
}

/// An instruction [`scan_plain`] takes: a local item other than a
/// `RepeatOne`, a `\p{..}` and a lookaround, a control item, or a
/// case-sensitive backreference.
spec fn plain_x(x: Inst) -> bool {
    ||| x is Char
    ||| x is CharCaseless
    ||| x is NotChar
    ||| x is NotCharCaseless
    ||| x is Any
    ||| x is AnyUnit
    ||| x is Class
    ||| x is AnyNotNewline
    ||| x is Literal
    ||| x is Assert
    ||| x is WordBoundary
    ||| x is Jump
    ||| x is Split
    ||| x is Fail
    ||| x is Match
    ||| x is CaselessSet
    ||| x matches Inst::Backref { caseless: false, .. }
    ||| x matches Inst::BackrefList { caseless: false, .. }
}

/// [`bt_scan`]'s arm for a local item, a control item and a
/// case-sensitive backreference, a duplicate-name one too (BT-reflist,
/// `spec::ref_inst`); a caseless set is a local item since VS-cset
/// (#1842), its native code the wide view's `LiteralAlt` (BT-wide,
/// #1825).
#[verifier::spinoff_prover]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn scan_plain<U>(p: &Program<U>, i: usize, st: &ScanSt) -> (r: bool)
    requires
        i < p.insts@.len(),
        scan_flags(*p, i as int, *st),
        plain_x(p.insts@[i as int]),
    ensures
        r ==> scan_next(*p, i as int, *st, *st),
{
    true
}

/// [`bt_scan`]'s arm for a `RepeatOne` of a local item that is not a
/// literal, a property layer 1 encodes (BT-prop, #1792), a greedy or
/// possessive `\R` repeat in either mode under either `\R` convention
/// (in UTF mode through the wide view, BT-R-rep-utf), its minimum at
/// most its maximum (BT-R-rep, #1784, `nlrep::nl_rep_ok`), laid out with
/// verbs as
/// a lone `\R` is (`btnlrep::nlrep_ok`), or a greedy or possessive repeat
/// of a literal, without the lazy cut (BT-rep-lit, #2002,
/// `btreplit::rlit_scan_x`).
#[verifier::spinoff_prover]
fn scan_rep<U>(p: &Program<U>, i: usize, st: &mut ScanSt) -> (r: bool)
    requires
        i < p.insts@.len(),
        scan_flags(*p, i as int, *old(st)),
        p.insts@[i as int] is RepeatOne,
    ensures
        r ==> scan_next(*p, i as int, *old(st), *final(st)),
{
    let n = p.insts.len();
    if i + 1 >= n || i + 2 > usize::MAX - 1 {
        return false;
    }
    match &p.insts[i + 1] {
        Inst::Char(_) | Inst::CharCaseless(..) | Inst::NotChar(_) | Inst::NotCharCaseless(..) | Inst::Any
        | Inst::AnyUnit | Inst::Class(_) | Inst::AnyNotNewline => {
            proof {
                reveal(rep_local);
            }
            scan_rep_local(p, i, st)
        },
        Inst::Prop { .. } => {
            if !crate::linear::native::btprop::prop_scan_x(p, i + 1) {
                return false;
            }
            proof {
                reveal(rep_local);
            }
            scan_rep_local(p, i, st)
        },
        Inst::Literal(_) => {
            if !crate::linear::native::btreplit::rlit_scan_x(p, i) {
                return false;
            }
            proof {
                reveal(rep_local);
            }
            scan_rep_local(p, i, st)
        },
        Inst::AnyNewline => {
            if !crate::linear::native::btnlrep::nlrep_scan_x(p, i) {
                return false;
            }
            scan_rep_nl(p, i, st)
        },
        // A `\X` repeat (BT-X-rep, #2292; in UTF mode BT-X-rep-utf, #2319).
        Inst::ExtGrapheme => {
            if !crate::linear::native::btxgrep::xgrep_scan_x(p, i) {
                return false;
            }
            scan_rep_xg(p, i, st)
        },
        _ => false,
    }
}

/// [`scan_rep`]'s `\X` repeat (BT-X-rep, #2292; BT-X-rep-utf, #2319).
#[verifier::spinoff_prover]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn scan_rep_xg<U>(p: &Program<U>, i: usize, st: &ScanSt) -> (r: bool)
    requires
        i < p.insts@.len(),
        scan_flags(*p, i as int, *st),
        super::xrep::xg_rep(*p, i as int),
    ensures
        r ==> scan_next(*p, i as int, *st, *st),
{
    true
}

/// [`scan_rep`]'s `RepeatOne` of a local item.
#[verifier::spinoff_prover]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn scan_rep_local<U>(p: &Program<U>, i: usize, st: &ScanSt) -> (r: bool)
    requires
        i < p.insts@.len(),
        scan_flags(*p, i as int, *st),
        p.insts@[i as int] is RepeatOne,
        rep_local(*p, i as int),
    ensures
        r ==> scan_next(*p, i as int, *st, *st),
{
    true
}

/// [`scan_rep`]'s `\R` repeat (BT-R-rep).
#[verifier::spinoff_prover]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn scan_rep_nl<U>(p: &Program<U>, i: usize, st: &mut ScanSt) -> (r: bool)
    requires
        i < p.insts@.len(),
        scan_flags(*p, i as int, *old(st)),
        p.insts@[i as int] is RepeatOne,
        super::nlrep::nl_rep_ok(*p, i as int),
    ensures
        r ==> scan_next(*p, i as int, *old(st), *final(st)),
{
    st.cnd = Ghost(true);
    st.nl = true;
    true
}

/// [`bt_scan`]'s arm for a state item.
#[verifier::spinoff_prover]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn scan_state<U>(p: &Program<U>, i: usize, st: &mut ScanSt) -> (r: bool)
    requires
        i < p.insts@.len(),
        scan_flags(*p, i as int, *old(st)),
        state_inst(p.insts@[i as int]),
    ensures
        r ==> scan_next(*p, i as int, *old(st), *final(st)),
{
    st.stateful = true;
    st.sw = Ghost(i as int);
    true
}

/// [`bt_scan`]'s arm for a caseless backreference: outside UTF mode
/// through the tables (BT-ref-i, `spec::refi_inst`) or under UCP through
/// Unicode case folding's table (BT-ref-iu, `btfoldu`), in UTF mode
/// outside UCP up to Unicode case folding without `CASELESS_RESTRICT`
/// (BT-ref-iU, `spec::refu_inst`). The code takes the driver's attempts,
/// as a lookaround's does (`look`).
#[verifier::spinoff_prover]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn scan_refi<U>(p: &Program<U>, i: usize, st: &mut ScanSt) -> (r: bool)
    requires
        i < p.insts@.len(),
        scan_flags(*p, i as int, *old(st)),
        p.insts@[i as int] matches Inst::Backref { caseless: true, .. },
    ensures
        r ==> scan_next(*p, i as int, *old(st), *final(st)),
{
    if p.utf && (p.ucp || p.extra_options & crate::options::EXTRA_CASELESS_RESTRICT != 0) {
        return false;
    }
    proof {
        assert(refi_inst(*p, p.insts@[i as int]) || refu_inst(*p, p.insts@[i as int]));
        assert(!specified_inst(p.insts@[i as int]));
    }
    st.refi = Ghost(true);
    st.lw = Ghost(i as int);
    st.look = true;
    true
}

/// [`bt_scan`]'s arm for a caseless reference with its own case options
/// (`BackrefCaseless`, `spec_refc::refc_inst`) in UTF mode outside UCP
/// (BT-refc, #2201): only the wide view's code takes it, as a
/// `BackrefWide` under its options (`btwide::tk_ref_x`). The code takes
/// the driver's attempts, as [`scan_refi`]'s does.
#[verifier::spinoff_prover]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn scan_refc<U>(p: &Program<U>, i: usize, st: &mut ScanSt) -> (r: bool)
    requires
        i < p.insts@.len(),
        scan_flags(*p, i as int, *old(st)),
        p.insts@[i as int] is BackrefCaseless,
    ensures
        r ==> scan_next(*p, i as int, *old(st), *final(st)),
{
    if !p.utf || p.ucp {
        return false;
    }
    proof {
        assert(ref_any(*p, p.insts@[i as int]));
        assert(!specified_inst(p.insts@[i as int]));
    }
    st.refi = Ghost(true);
    st.lw = Ghost(i as int);
    st.look = true;
    true
}

/// [`bt_scan`]'s arm for a `\p{..}` or `\P{..}`, a local item since
/// VS-prop (#1791), in either mode (BT-prop, #1792,
/// `linear::native::btprop`).
#[verifier::spinoff_prover]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn scan_prop<U>(p: &Program<U>, i: usize, st: &ScanSt) -> (r: bool)
    requires
        i < p.insts@.len(),
        scan_flags(*p, i as int, *st),
        p.insts@[i as int] is Prop,
    ensures
        r ==> scan_next(*p, i as int, *st, *st),
{
    crate::linear::native::btprop::prop_scan_x(p, i)
}

/// [`bt_scan`]'s arm for a caseless duplicate-name reference outside UTF
/// and UCP mode, through the tables (BT-reflist-i, `spec::refi_inst`).
#[verifier::spinoff_prover]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn scan_refl<U>(p: &Program<U>, i: usize, st: &mut ScanSt) -> (r: bool)
    requires
        i < p.insts@.len(),
        scan_flags(*p, i as int, *old(st)),
        p.insts@[i as int] matches Inst::BackrefList { caseless: true, .. },
    ensures
        r ==> scan_next(*p, i as int, *old(st), *final(st)),
{
    if p.ucp || p.utf {
        return false;
    }
    proof {
        assert(refi_inst(*p, p.insts@[i as int]));
        assert(!specified_inst(p.insts@[i as int]));
    }
    st.refi = Ghost(true);
    st.lw = Ghost(i as int);
    st.look = true;
    true
}

/// [`bt_scan`]'s arm for a variable-length lookbehind outside UTF mode
/// (BT-vlb, #1927, `spec_vlb::look_v_inst`): the code takes the driver's
/// attempts, as a non-atomic lookaround's does. Its program is checked
/// past the loop (`spec_vlb::vlb_prog`). The last arm [`bt_scan`] tries
/// for a `LookStart`.
#[verifier::spinoff_prover]
fn scan_vlb<U>(p: &Program<U>, i: usize, st: &mut ScanSt) -> (r: bool)
    requires
        i < p.insts@.len(),
        scan_flags(*p, i as int, *old(st)),
        p.insts@[i as int] is LookStart,
        !super::spec::look_c_at(*p, i as int),
    ensures
        r ==> scan_next(*p, i as int, *old(st), *final(st)),
{
    if !crate::linear::native::btvlb::vlb_hid_x(p, i) {
        return false;
    }
    proof {
        super::spec_vlb::lemma_vlb_hid(*p, i as int);
        assert(!specified_inst(p.insts@[i as int]));
    }
    st.cnd = Ghost(true);
    st.lw = Ghost(i as int);
    st.look = true;
    true
}

/// [`bt_scan`]'s arm for a lone `\X` (BT-X, #2019, `spec::xg_inst`), in
/// either mode: laid out with verbs, as a `\R`; in UTF mode its code
/// bails at a unit at or above 0x80 it reads (`btxg::xg_insns`). A
/// recursion beside it is refused past the loop.
#[verifier::spinoff_prover]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn scan_xg<U>(p: &Program<U>, i: usize, st: &mut ScanSt) -> (r: bool)
    requires
        i < p.insts@.len(),
        scan_flags(*p, i as int, *old(st)),
        p.insts@[i as int] is ExtGrapheme,
    ensures
        r ==> scan_next(*p, i as int, *old(st), *final(st)),
{
    proof {
        reveal(scan_xg_at);
        assert(!specified_inst(p.insts@[i as int]));
    }
    st.cnd = Ghost(true);
    st.lw = Ghost(i as int);
    st.look = true;
    true
}

/// [`bt_scan`]'s arms for the instructions no arm before takes, by kind:
/// a local item, a `RepeatOne` of one, a state item, a backreference, a
/// property, a variable-length lookbehind and a lone `\X` (each arm's
/// helper proves its own `scan_next`).
#[verifier::spinoff_prover]
fn scan_local<U>(p: &Program<U>, i: usize, st: &mut ScanSt) -> (r: bool)
    requires
        i < p.insts@.len(),
        scan_flags(*p, i as int, *old(st)),
        !super::spec::look_c_at(*p, i as int),
    ensures
        r ==> scan_next(*p, i as int, *old(st), *final(st)),
{
    match &p.insts[i] {
        Inst::Char(_) | Inst::CharCaseless(..) | Inst::NotChar(_) | Inst::NotCharCaseless(..) | Inst::Any
        | Inst::AnyUnit | Inst::Class(_) | Inst::AnyNotNewline | Inst::Literal(_) | Inst::Assert(_)
        | Inst::WordBoundary { .. } | Inst::Jump(_) | Inst::Split { .. } | Inst::Fail | Inst::Match
        | Inst::CaselessSet(_) | Inst::Backref { caseless: false, .. } | Inst::BackrefList { caseless: false, .. } => {
            scan_plain(p, i, st)
        },
        Inst::RepeatOne { .. } => scan_rep(p, i, st),
        Inst::RegSet { .. } | Inst::RegIncr { .. } | Inst::RegSavePos { .. } | Inst::Save { .. } | Inst::Capture { .. }
        | Inst::SetStart => scan_state(p, i, st),
        Inst::Backref { caseless: true, .. } => scan_refi(p, i, st),
        Inst::Prop { .. } => scan_prop(p, i, st),
        Inst::BackrefList { caseless: true, .. } => scan_refl(p, i, st),
        Inst::BackrefCaseless { .. } => scan_refc(p, i, st),
        Inst::LookStart { .. } => scan_vlb(p, i, st),
        Inst::ExtGrapheme => scan_xg(p, i, st),
        _ => false,
    }
}

/// Every instruction of `p` is specified (a local item, an anchor, a word
/// boundary or a control item), a state item or a case-sensitive
/// `Backref` or `BackrefList` (BT-reflist), each `RepeatOne`'s item a
/// local item that is not a literal,
/// and at least one is a state item: [`specified_c`], and not
/// [`specified`]. It also takes one-step lookarounds (BT2a,
/// `spec::look1_at`), and then [`specified_cl`] and not [`specified`],
/// which no `LookStart` is; the emitter takes a UTF program's only where
/// [`utf_looks`] holds ([`make`] checks it). It also takes groups
/// (BT-group, `spec::group_inst`: atomic groups and the lookarounds
/// `spec::look_g_at` runs as groups), and then [`specified_cg`] and not
/// [`specified`]; the emitter lays out the groups it takes and refuses
/// the rest. A `UcpWordBoundary` is
/// specified but refused: the code would run it as the UTF view's
/// `WordBoundary` (`btview`), which answers as `vm_run_c`'s step only
/// where the units it reads are ASCII (UB1, `vm::ucp_ascii`), and nothing
/// checks that before the code runs. It also takes the unnamed verbs
/// outside UTF mode (BT-verbs), and in it with `(*THEN)`'s markers where
/// no lookaround but a one-step one and no recursion is beside them
/// (BT-verbs-u, `btutf::verbs_u`), or beside recursion without the
/// markers (BT-verbs-ur, `btutf::verbs_ur`, `spec::rv_verbs` past the
/// loop), and then `specified_cv`; [`bt_covered`]
/// adds the verbs' context map. It also takes caseless backreferences
/// outside UTF and UCP mode (BT-ref-i, `spec::refi_inst`) and in UTF mode
/// outside UCP mode without `CASELESS_RESTRICT` (BT-ref-iU,
/// `spec::refu_inst`; the emitter takes a UTF program's only where
/// [`utf_looks`] holds), and then [`specified_cv`], with no verb, no
/// condition and no counted group in UTF mode ([`plain`]): the code takes the driver's
/// attempts (`has_look`). A condition on the capture state outside UTF
/// mode too (BT-cond, `spec::cond_inst`), under [`specified_cv`], and a
/// counted group's test or an empty-iteration check (BT-count,
/// `spec::count_inst`), and both in UTF mode (BT-u-cv), where an
/// `(*ACCEPT)`, an assertion condition and a verb that is not
/// `btutf::verbs_ur`'s still refuse it; a call and a
/// called group's end in UTF mode too (BT-u-rec).
/// A recursion condition in a program with recursion too (BT-cond-R,
/// #1794, `spec::cond_r_ok`), in UTF mode too (BT-condR-u, #1972).
/// A mark-setting verb outside UTF mode (BT-mark part 3, [`scan_mark`]),
/// or in a `btutf_mark::mark_u` program in it (BT-verbs-mu), with no
/// `(*ACCEPT)`, non-atomic lookaround or variable-length lookbehind
/// beside it, and then `spec_skw::sk_wt`; with no recursion
/// and no `(*SKIP:NAME)`, `spec::specified_cm`. Beside recursion only a
/// `(*MARK:NAME)` (BT-mark-rec, #2328, `btrecurse::rec_alone`).
#[verifier::spinoff_prover]
pub(crate) fn bt_scan<U>(p: &Program<U>) -> (r: bool)
    ensures
        r ==> specified_c(*p) || specified_cl(*p) || specified_cg(*p) || specified_cv(*p) || super::spec::specified_cm(*p)
            || super::spec_skw::sk_wt(*p),
        // BT-stateless (#2196): a specified program only where it is
        // `btstateless::stateless`.
        r && !crate::linear::native::btstateless::stateless(*p) ==> !specified(*p),
        r && !crate::linear::native::btskipn::mk(*p) ==> specified_c(*p) || specified_cl(*p) || specified_cg(*p) || specified_cv(*p),
        // BT-mark part 3: a mark-setting verb, with no
        // `(*ACCEPT)` and no non-atomic lookaround or variable-length
        // lookbehind beside it (`witness::mark_wt`'s). Beside recursion
        // (BT-mark-rec, #2328) the native layout takes only the verbs
        // `btrecurse::rec_alone` admits, from its own check.
        // BT-verbs-mu: in UTF mode only in a `btutf_mark::mark_u` program.
        r && crate::linear::native::btskipn::mk(*p) ==> (p.utf ==> crate::linear::native::btutf_mark::mark_u(*p))
            && super::spec::no_accept(*p) && super::spec_napl::no_napl(*p),
        r && !super::spec::no_mark(*p) && super::spec::no_skip_name(*p) && no_recurse(*p) ==> super::spec::specified_cm(*p),
        // BT-skipname: a `(*SKIP:NAME)` beside a mark-setting verb, with
        // no lookaround (`spec_skw::sk_wt`).
        r && crate::linear::native::btskipn::mk(*p) ==> super::spec_skw::sk_wt(*p),
        r && !super::spec::no_skip_name(*p) ==> super::spec::no_look(*p),
        // BT-u-cv: in UTF mode a program that is not `plain` has only
        // conditions, counted groups' instructions and recursion's
        // (BT-u-rec) beside it.
        // BT-verbs-u: unnamed verbs and `(*THEN)`'s markers
        // (`btutf::verbs_u`); beside recursion unnamed cutting verbs and
        // `(*ACCEPT)`s (BT-verbs-ur, `btutf::verbs_ur`).
        // BT-verbs-mu2 (#2429): or `btutf_mark::verbs_mu`'s, beside a mark.
        r && !plain(*p) && p.utf ==> (no_verb(*p) && super::spec::no_accept(*p)) || crate::linear::native::btutf::verbs_ur(*p)
            || crate::linear::native::btutf_mark::verbs_mu(*p),
        // VS-sr-b: a script run's check, which `specified_cv` admits
        // (`spec::sr_inst`), in a program with no recursion (BT-sr; in
        // UTF mode BT-sr-u's ASCII-only bail form).
        r && !super::spec::no_sr(*p) ==> no_recurse(*p),
{
    hide(super::spec::rv_verbs);
    hide(super::spec::skip_named);
    hide(scan_at);
    hide(scan_mono);
    hide(scan_next);
    let n = p.insts.len();
    let mut st = ScanSt {
        stateful: false,
        look: false,
        verb: false,
        rec: false,
        cr: false,
        lc: false,
        nl: false,
        acc: false,
        sr: false,
        co: false,
        na: false,
        sc: false,
        group: Ghost(false),
        refi: Ghost(false),
        cnd: Ghost(false),
        sw: Ghost(0),
        lw: Ghost(0),
        vw: Ghost(0),
        rw: Ghost(0),
    };
    // A mark-setting verb (BT-mark part 3, [`scan_mark`]): whether the
    // scan met one, and a witness.
    let mut mk = false;
    let ghost mut mw: int = 0;
    let mut i = 0;
    // Each instruction goes to the first arm whose kind it is, in the
    // order the arms are tried (#2007): each arm's helper proves
    // `scan_next` of it in a query of its own.
    while i < n
        invariant
            n == p.insts@.len(),
            i <= n,
            forall|j: int| 0 <= j < i ==> #[trigger] scan_at(*p, j, st),
            scan_flags(*p, i as int, st),
            !mk ==> forall|j: int| 0 <= j < i ==> #[trigger] super::spec::mark_name(*p, j) is None,
            mk ==> st.look && (super::spec::mark_name(*p, mw) is Some || super::spec::skip_named(*p, mw) is Some),
        decreases n - i,
    {
        let ghost st0 = st;
        let vk = verb_kind_x(p, i) != 0;
        let mi = !vk && crate::linear::native::btscope::mark_name_x(p, i);
        // BT-skipname-nomark (#2310): `mk` and `mw` count a `(*SKIP:NAME)`
        // too, whose program takes the mark route (`btskipn::mk`).
        let sn = !vk && !mi && crate::linear::native::btskipn::skip_named_x(p, i);
        proof {
            super::spec::lemma_verb_kind_m(*p, i as int);
        }
        // BT-skipname: a `(*SKIP:NAME)` goes to [`scan_mark`] too.
        let ok = if vk {
            scan_verb(p, i, &mut st)
        } else if mi || sn {
            scan_mark(p, i, &mut st)
        } else if crate::linear::native::btenc::accept_x(p, i) {
            scan_acc(p, i, &mut st)
        } else if matches!(p.insts[i], Inst::ScriptRun { .. }) {
            scan_sr(p, i, &mut st)
        } else if matches!(p.insts[i], Inst::Cond { cond: Condition::Group(_) | Condition::GroupList(_), .. }) {
            scan_cond(p, i, &mut st)
        } else if matches!(p.insts[i], Inst::Cond { .. }) {
            scan_cond_r(p, i, &mut st)
        } else if matches!(p.insts[i], Inst::Recurse { .. } | Inst::GroupEnd { .. }) {
            scan_rec(p, i, &mut st)
        } else if matches!(p.insts[i], Inst::Repeat { .. } | Inst::NullCheck { .. }) {
            scan_count(p, i, &mut st)
        } else if matches!(p.insts[i], Inst::AnyNewline) {
            scan_nl(p, i, &mut st)
        } else if matches!(p.insts[i], Inst::Callout(_)) {
            scan_co(p, i, &mut st)
        } else if matches!(p.insts[i], Inst::LookStart { .. }) && crate::linear::native::btnapl::look_n_hid_x(p, i) {
            scan_napl(p, i, &mut st)
        } else if matches!(p.insts[i], Inst::LookStart { .. }) && crate::linear::native::btscs::scs_hid_x(p, i) {
            scan_scs(p, i, &mut st)
        } else if matches!(p.insts[i], Inst::LookStart { cond_no: Some(_), .. }) && look_c_x(p, i) {
            scan_lc(p, i, &mut st)
        } else if (matches!(p.insts[i], Inst::LookStart { .. }) && look1_x(p, i)) || (matches!(p.insts[i], Inst::LookEnd)
            && i >= 2 && look1_x(p, i - 2)) {
            scan_look1(p, i, &mut st)
        } else if matches!(p.insts[i], Inst::AtomicStart | Inst::AtomicEnd | Inst::LookEnd) || (matches!(
            p.insts[i],
            Inst::LookStart { .. }
        ) && look_g_x(p, i)) {
            scan_group(p, i, &mut st)
        } else {
            scan_local(p, i, &mut st)
        };
        if !ok {
            return false;
        }
        proof {
            lemma_scan_extend(*p, i as int, st0, st);
        }
        if mi || sn {
            mk = true;
            proof {
                mw = i as int;
            }
        }
        i += 1;
    }
    proof {
        lemma_scan_open(*p, st);
        reveal(crate::linear::native::btutf_mark::verbs_um);
    }
    let stateful = st.stateful;
    let look = st.look;
    let verb = st.verb;
    let rec = st.rec;
    let cr = st.cr;
    let lc = st.lc;
    let nl = st.nl;
    let acc = st.acc;
    let sr = st.sr;
    let co = st.co;
    let na = st.na;
    let sc = st.sc;
    let ghost refi = st.refi@;
    let ghost cnd = st.cnd@;
    let ghost sw = st.sw@;
    let ghost lw = st.lw@;
    let ghost vw = st.vw@;
    let ghost rw = st.rw@;
    proof {
        // VS-sr-b: a script run's check only where the scan took one
        // (BT-sr; in UTF mode BT-sr-u).
        if !sr {
            assert forall|k: int| 0 <= k < p.insts@.len() implies !#[trigger] super::spec::sr_at(*p, k) by {
                if super::spec::sr_at(*p, k) {
                    assert(p.insts@[k] is ScriptRun);
                }
            }
        }
    }
    // A lone `\X` (BT-X) only in a program with no recursion
    // (`spec::xg_inst`): one pass, only beside recursion.
    if rec && !crate::linear::native::btxg::xg_free_x(p) {
        return false;
    }
    // An `(*ACCEPT)` (BT-accept), beside a verb or not (BT-accept-b), and
    // since BT-accept-rec (#1771) beside recursion too, where VS-accept-c
    // (#1769) admits it to the state model (`spec::accept_inst`).
    // A script run's check (BT-sr) only in a program with no recursion
    // (`spec::sr_inst`).
    if sr && rec {
        return false;
    }
    // An assertion condition (BT-look-cond) only in a program with no
    // recursion (`spec::look_c_inst`); beside verbs anywhere, inside its
    // assertion too (BT-look-cond-v), whose scope it is
    // (`spec::look_stops_c`). The context map's cap
    // (`btscope::MAX_VERB_INSTS`) refuses a long program with verbs.
    if nl && rec {
        return false;
    }
    if lc && rec {
        return false;
    }
    // A recursion condition (BT-cond-R, #1794) only beside recursion,
    // where `spec::cond_r_ok` admits it to the state model; with none it
    // stays on the VM.
    if cr && !rec {
        return false;
    }
    // A non-atomic lookaround (BT-napl) only in a `spec_napl::napl_prog`
    // program: only the verbs `spec::rv_verbs` admits (BT-napl-verb), no
    // callout point (BT-callout-nop), no `(*ACCEPT)` outside a lone
    // non-atomic body (BT-napl-accept, `btnapla::acc_n_x`), no recursion, no
    // assertion condition, no negative lookaround run as a group (a
    // positive one beside or around it since #2137), the witness
    // invariant's. One with 0x1000 instructions or more is refused first,
    // as `btvalidate::layout_base` refuses it later anyway, so that
    // `btnapl::napl_x` (whose `wt_prog_x` walks each lookaround's body) and
    // `btnapl::napl_verbs_x` run under that bound.
    if na && (co || rec || lc || n >= 0x1000 || !crate::linear::native::btnapl::napl_x(p) || (acc && !crate::linear::native::btnapla::acc_n_x(p))) {
        return false;
    }
    // BT-scs: a scan_substring only in a `spec_scs::scs_prog` program
    // (`btscs::scs_prog_x`), under the same bound for its `wt_prog_x`.
    if sc && (n >= 0x1000 || !crate::linear::native::btscs::scs_prog_x(p)) {
        return false;
    }
    // BT-vlb: a variable-length lookbehind only in a `spec_vlb::vlb_prog`
    // program (no verb of any kind, no recursion, no non-atomic
    // lookaround, the witness invariant's), with no callout point; in UTF
    // mode too since BT-vlb-u (#2005), of at most `btlookn::LOOKN_MAX`
    // characters (`spec_vlb::look_v_at`, [`utf_looks`]).
    let vb = crate::linear::native::btvlb::any_vlb_x(p);
    if vb && (co || acc || rec || verb || na || n >= 0x1000 || !crate::linear::native::btvlb::vlb_prog_x(p)) {
        return false;
    }
    if na && verb && !crate::linear::native::btnapl::napl_verbs_x(p) {
        return false;
    }
    // BT-mark part 3: a mark-setting verb only in a program
    // `spec_skw::sk_wt` admits and the layout lays out with the mark's
    // words (`btsim::mark_lay`: no `(*ACCEPT)`, no non-atomic lookaround,
    // no variable-length lookbehind, no scan_substring). Beside recursion
    // since BT-mark-rec (#2328), where the `if rec` block below refuses a
    // cutting one (`btrecurse::rec_alone`), but not beside a recursion
    // condition, which [`lemma_scan_mk`] does not take. In UTF mode
    // (BT-verbs-mu) only a `btutf_mark::mark_u` program: one walk, past
    // the loop.
    if mk && (acc || na || vb || sc || cr) {
        return false;
    }
    if mk && p.utf && !crate::linear::native::btutf_mark::mark_u_only_x(p) {
        return false;
    }
    // BT-skipname: a `(*SKIP:NAME)` only with no lookaround
    // (`spec_skw::sk_wt`, `btskipn::skipn_ok`); beside a mark-setting
    // verb or not (BT-skipname-nomark, #2310: `mk` counts it); beside
    // recursion since #2329 (`btskipn::skipn_res_insns`' recursion arm:
    // the search bails at a call's or a return's frame, and a mark found
    // cuts to the open call below it), where the `if rec` block below
    // admits it (`btrecurse::rec_cut`).
    let sk = crate::linear::native::btskipn::any_skip_named_x(p);
    if sk && (!mk || !crate::linear::native::btskipn::no_look_x(p)) {
        return false;
    }
    // A program with recursion (BT-recurse): `spec::rec_ready`, a chain
    // map (`levels::chained`) and every call's return list the
    // program's.
    if rec {
        // A program with recursion and more than 0x1000 instructions is
        // refused first, as `btchain::chain_build` refuses it later
        // anyway, so that `rec_alone_x` runs under that bound: it calls
        // `btrecurse::rv_free_x` (one pass over the program) once per
        // verb, under `0x1000 * 0x1000` steps in all.
        if n > 0x1000 {
            return false;
        }
        // A verb beside a recursion (BT-recurse-v): a verb's boundary
        // stops at an open call (`spec::verb_boundary`), which the verb
        // templates take for `(*COMMIT)`, `(*PRUNE)` and `(*SKIP)` outside
        // negative lookarounds and assertion conditions, and for
        // `(*THEN)` outside every lookaround in a program with no
        // `ThenBranch` marker (its second slice; `spec::rv_verb`,
        // `spec::rv_then`); the layout refuses the rest too
        // (`btrecurse::rec_alone`).
        // An unnamed `(*ACCEPT)` beside it is taken since BT-accept-rec
        // (#1771): outside every lookaround it returns through the open
        // call (`btsim::acc_rec_insns`), and the layout refuses one inside
        // a lookaround (`btsim::accept_ok`). A `(*MARK:NAME)` is taken
        // since BT-mark-rec (#2328); a named cutting verb is
        // `rec_cut`'s, refused here (`mk` counts it).
        // BT-recurse-then (#2423): or, outside UTF mode, a program of
        // `spec_rt::rt_ok` over its context map (`btscope::ctx_map`, the
        // map `bt_covered` hands the layout): scoped `(*THEN)`s and their
        // markers, every call made outside every context. It has no named
        // verb (`btrecurse::lemma_rt_unnamed`).
        if (verb || acc || mk) && !crate::linear::native::btrecurse::rec_alone_x(p) {
            if p.utf {
                return false;
            }
            let c = match ctx_map(p) {
                Some(c) => c,
                None => return false,
            };
            if p.insts.len() >= 0x1000 || !crate::linear::native::btrecurse::rt_ok_x(p, &c) {
                return false;
            }
            proof {
                let cv = crate::linear::native::btscope::ctx_view(c@);
                assert forall|k: int| 0 <= k < p.insts@.len() implies #[trigger] super::spec::mark_name(*p, k) is None by {
                    crate::linear::native::btrecurse::lemma_rt_unnamed(*p, cv, k);
                }
                assert forall|k: int| 0 <= k < p.insts@.len() implies #[trigger] super::spec::skip_named(*p, k) is None by {
                    crate::linear::native::btrecurse::lemma_rt_unnamed(*p, cv, k);
                }
                assert(super::spec::no_mark(*p) && super::spec::no_skip_name(*p));
            }
        }
        if crate::linear::native::btchain::chain_build(p).is_none() || !crate::linear::native::btchain::ret_lists_x(p) {
            return false;
        }
        // The VM's recursion loop check (`PCRE2_ERROR_RECURSELOOP`), which
        // the state model does not take, must never fire, so that the
        // native code's answers are the VM's: a program where a group can
        // call itself back at the position it was entered at stays on the
        // VM (`btchain::rec_loop_free`).
        if !crate::linear::native::btchain::rec_loop_free(p) {
            return false;
        }
        // A called group's end and a recursion condition read the call
        // link in one load (BT-link S3, #2231, and S4, #2255), so neither
        // is refused where the run reaches it again in its own call level.
        // A `\K` a call inside a lookaround reaches is taken
        // (BT-recurse-bsk): a match whose start the VM's check refuses
        // (`PCRE2_ERROR_BAD_BACKSLASH_K`, which the state model does not
        // take) bails, and the VM answers it ([`copy_match_cold`]).
        proof {
            assert(super::spec::rec_ready(*p));
        }
    }
    // BT-mark-rec (#2328): past the `if rec` block, so that a program
    // with recursion has `spec::rec_ready` and `btrecurse::rec_alone`.
    proof {
        if mk {
            if rec {
                assert(super::spec::no_xg(*p));
                assert(scan_rec_ok(*p, st));
            }
            lemma_scan_mk(*p, st, mw, sk);
        }
    }
    proof {
        reveal(specified_c);
        reveal(specified_cl);
        reveal(specified_cg);
        reveal(specified);
        if stateful {
            assert(!specified_inst(p.insts@[sw]));
        }
        if look {
            assert(!specified_inst(p.insts@[lw]));
        }
    }
    proof {
        // BT-cond-R: a recursion condition is `spec::cond_r_ok`'s, its
        // program's recursion admitted.
        if cr {
            assert(super::spec::rec_ready(*p));
            assert(recurse_inst(p.insts@[rw]));
            assert(!no_recurse(*p));
        }
        // BT-sr: a script run's check is `spec::sr_inst`'s, its program
        // with no recursion.
        if sr {
            assert(no_recurse(*p));
            assert forall|k: int| 0 <= k < n && p.insts@[k] is ScriptRun implies #[trigger] super::spec::sr_inst(*p, k) by {}
        }
        assert forall|k: int| 0 <= k < n && co_pre(*p, k) implies #[trigger] super::spec::co_inst(*p, k) by {
            reveal(super::spec::co_inst);
            assert(p.insts@[k] is Callout);
        }
        if (refi || cnd) && !verb {
            reveal(specified_cv);
        }
        // BT-R: a `\R` is `spec::nl_inst`'s, its program with no recursion.
        if nl {
            assert(no_recurse(*p));
            assert forall|k: int| 0 <= k < n && super::spec::nl_at(*p, k) implies #[trigger] super::spec::nl_inst(*p, k) by {
                reveal(super::spec::nl_inst);
            }
            reveal(specified_cv);
        }
        // BT-X: a lone `\X` is `spec::xg_inst`'s, its program with no
        // recursion.
        if !super::spec::no_xg(*p) {
            assert(no_recurse(*p));
            crate::linear::native::btxg::lemma_scan_xg_inst(*p);
            reveal(specified_cv);
        }
        // BT-vlb: a variable-length lookbehind is `spec_vlb::look_v_inst`'s.
        if vb {
            super::spec_vlb::lemma_vlb_hid_inst(*p);
        }
        // BT-napl: a non-atomic lookaround is `spec_napl::look_n_inst`'s.
        if na {
            // BT-napl-verb: its verbs `spec::rv_verbs`'s (`btnapl::napl_verbs_x`).
            if !verb {
                assert(no_verb(*p));
                super::spec::lemma_nv_rv(*p);
            }
            assert(super::spec_napl::acc_n(*p));
            assert(no_recurse(*p));
            assert(super::spec::no_look_c(*p));
            assert(super::spec_napl::napl_prog(*p)) by {
                reveal(super::spec_napl::napl_prog);
            }
            assert forall|k: int| 0 <= k < n && super::spec_napl::look_n_hid(*p, k) implies #[trigger] super::spec_napl::look_n_inst(
                *p,
                k,
            ) by {
                reveal(super::spec_napl::look_n_hid);
            }
        }
        // BT-scs: a scan_substring is `spec_scs::scs_inst`'s.
        if sc {
            assert forall|k: int| 0 <= k < n && super::spec_scs::scs_hid(*p, k) implies #[trigger] super::spec_scs::scs_inst(
                *p,
                k,
            ) by {
                reveal(super::spec_scs::scs_hid);
            }
        }
        // BT-look-cond: an assertion condition is `spec::look_c_inst`'s,
        // its program with no recursion.
        if lc {
            assert(no_recurse(*p));
            assert forall|k: int| 0 <= k < n && lc_pre(*p, k) implies #[trigger] super::spec::look_c_inst(*p, k) by {}
            reveal(specified_cv);
            if !mk {
                assert(specified_cv(*p));
            }
        }
        // BT-accept: an `(*ACCEPT)` is `spec::accept_inst`'s, beside
        // recursion too (VS-accept-c, BT-accept-rec).
        if acc {
            assert forall|k: int| 0 <= k < n && super::spec::accept_at(*p, k) implies #[trigger] super::spec::accept_inst(
                *p,
                k,
            ) by {}
            reveal(specified_cv);
            if !verb {
                assert(no_verb(*p));
                assert(specified_cv(*p));
            }
        }
    }
    if verb {
        proof {
            reveal(specified_cv);
            assert(verb_kind(*p, vw) is Some);
            assert(!no_verb(*p));
        }
    }
    // A program with a mark-setting verb is taken (BT-mark part 3): its
    // attempts take `attempt_mark`'s route, which reads the mark's words
    // (`btcall::bt_marks`, `mark_words`). `mk` implies `look`.
    // BT-stateless (#2196): so is a program with none of these whose
    // every instruction is specified (`btstateless`).
    stateful || look || crate::linear::native::btstateless::stateless_scan_x(p)
}

/// The programs [`bt_scan`] takes, with the context map the layout takes
/// (`btscope::ctx_given`): a program with a verb is taken only where it
/// has one (VS-verbs-b, `btscope::ctx_map`), as the emitter lays out the
/// verbs' boundaries from it, and gets that map; a program with none gets
/// an empty one. The map is built here once and handed to the emitter
/// ([`make`], `BtPlan::emit`).
pub(crate) fn bt_covered<U>(p: &Program<U>) -> (r: Option<Vec<i64>>)
    ensures
        r is Some ==> specified_c(*p) || specified_cl(*p) || specified_cg(*p) || specified_cv(*p)
            || super::spec::specified_cm(*p) || super::spec_skw::sk_wt(*p),
        r matches Some(c) ==> ctx_given(*p, c@) && (!crate::vm::spec_nl::plain_nl(*p) ==> c@.len() == p.insts@.len()),
        // BT-mark part 3: a program with a mark-setting verb gets its
        // context map too (`btscope::ctx_map`), which gives the verbs'
        // moves (`spec_csm::ctx_marks`).
        r matches Some(c) ==> (!super::spec::no_mark(*p) ==> c@.len() == p.insts@.len()
            && crate::vm::spec_csm::ctx_marks(*p, crate::linear::native::btscope::ctx_view(c@))),
{
    if !bt_scan(p) {
        return None;
    }
    // BT-skipname-nomark (#2310): a `(*SKIP:NAME)`'s too, whose move the
    // map gives (`spec_csm::ctx_skips`).
    if has_verb(p) || has_mark(p) || crate::linear::native::btskipn::any_skip_named_x(p) {
        ctx_map(p)
    } else {
        Some(Vec::new())
    }
}

/// Whether this match call with `options` over `subject` from `start`
/// takes native attempts, making the code on a call after the
/// first that asks since `pcre2_jit_compile`, once the program's VM work
/// reaches [`MAKE_WORK`] (docs/jit.md section 3.7, #2347). A call that
/// cannot run native code (`PCRE2_NO_JIT`, partial; the callers ask for
/// none with a callout handler) neither counts nor makes. It only picks a
/// path: nothing a contract says depends on it. The cell's code is written
/// only here, with [`make`] of this `vm`, which [`bt_of`]'s contract takes.
pub(crate) fn bt_ask<U: CodeUnit>(vm: &VerifiedProgram<U>, options: u32, subject: &[U], start: usize) -> bool {
    if options & (NO_JIT | PARTIAL_SOFT | PARTIAL_HARD) != 0 {
        return false;
    }
    let cell = vm.bt_cell();
    match cell.code.get() {
        Some(made) => return made.is_some() && !cell.off.load(Ordering::Relaxed),
        None => {},
    }
    let mapper = match cell.mapper.get() {
        Some(m) => *m,
        None => return false,
    };
    // The first call makes nothing: a pattern matched once pays for no
    // code (as #740's one-pass entry). Two racing calls may both count
    // as the first.
    if cell.asks.load(Ordering::Relaxed) == 0 {
        cell.asks.store(1, Ordering::Relaxed);
        return false;
    }
    // #2347: the code waits until the calls' VM work reaches
    // `MAKE_WORK`.
    // The differential harnesses build with `bt-eager`, so that their few
    // calls a pattern still run the native code against upstream.
    #[cfg(not(any(test, feature = "test-util", feature = "bt-eager")))]
    let gate = true;
    #[cfg(all(feature = "bt-eager", not(any(test, feature = "test-util"))))]
    let gate = false;
    #[cfg(any(test, feature = "test-util"))]
    let gate = make_gate();
    if gate && !make_due(cell, subject.len().saturating_sub(start)) {
        return false;
    }
    // The lean entry (BT-E) takes the calls once the code is made: set in
    // the closure, which runs once, so a call that finds the code made
    // pays nothing for it.
    // A call that sees the flag before the cell finds no code there and
    // leaves the call to the driver.
    crate::lazy::get_or_init(
        &cell.code,
        || {
            match make(vm, mapper) {
                Some(code) => {
                    // Only for a program the lean entry takes (#1903): a
                    // program it refuses would run its set-up on every
                    // `pcre2_jit_match` call, then the matcher. The native
                    // searches refuse a memoizing program (BT-memo), and
                    // `driver::LeanWords::new` refuses, of what the
                    // program alone decides, a lookaround (`has_look`,
                    // which is `code.looks()`), the compile options
                    // `PCRE2_FIRSTLINE`, `PCRE2_ENDANCHORED` and
                    // `PCRE2_MATCH_INVALID_UTF`, a compile-time
                    // `PCRE2_ANCHORED` (which sets `facts.anchored`,
                    // `engine::Program`'s invariant) and slots and
                    // registers whose bytes overflow (`fixed_sum`). Its
                    // other refusal, the CRLF advance without a CR or LF
                    // in the pattern, is the facts', and `run_lean`
                    // still refuses it.
                    if vm.memo_plan().points() == 0 && !code.looks() && lean_program(vm.as_program()) {
                        cell.ready.store(true, Ordering::Relaxed);
                    }
                    // #2246: only a `(*SKIP:NAME)` program's profile
                    // counts ([`note_skip`]); another's is decided.
                    if !crate::linear::native::btskipn::any_skip_named_x(vm.as_program()) {
                        cell.skip.store(LEAN_DECIDED, Ordering::Relaxed);
                    }
                    Some(Box::new(code))
                },
                None => None,
            }
        },
    ).is_some()
}

/// The VM work, in the fast tier's units (`engine::CALL_WORK` a call and
/// one a unit of the subject's rest), past which [`bt_ask`] makes a
/// program's code (#2347). A ski-rental bound: a pattern matched less
/// pays for no code (40 to 80 us, the #1974 study), and a long-lived one
/// runs at most this much work on the VM first. Making the code costs
/// about a tier-up, the fast tier's `engine::LONG_WORK` of 2500, but at
/// about 30 ns a unit on the VM (`(\w+) \1`) that bound cost a pattern
/// that lives a few hundred calls up to 27%; a fifth of it keeps such a
/// pattern within 7% (#2347's bench) and still spares a pattern that
/// ends soon after its tier-up.
const MAKE_WORK: u64 = 500;

/// A call's work beyond its subject's rest (`engine::CALL_WORK`).
const MAKE_CALL_WORK: u64 = 6;

/// Counts a call's work, `rest` units of subject past its start, until
/// the program's reaches [`MAKE_WORK`]; whether it has, with this call's.
/// Racing calls may lose a count, which only picks a path.
#[inline(always)]
fn make_due<U>(cell: &BtCell<U>, rest: usize) -> bool {
    let w = cell.work.load(Ordering::Relaxed);
    if w >= MAKE_WORK {
        return true;
    }
    let now = w.saturating_add((rest as u64).saturating_add(MAKE_CALL_WORK));
    cell.work.store(now, Ordering::Relaxed);
    now >= MAKE_WORK
}

/// None of the lean entry's refusals that `p` alone decides, other than
/// a lookaround, applies (`driver::LeanWords::new`): no compile-time
/// `PCRE2_ANCHORED`, `PCRE2_FIRSTLINE`, `PCRE2_ENDANCHORED` or
/// `PCRE2_MATCH_INVALID_UTF`, and its slots' and registers' bytes fit
/// (`vm::exec::fixed_sum`). It only picks a path ([`bt_ask`]).
fn lean_program<U>(p: &Program<U>) -> bool {
    p.compile_options & (ANCHORED | FIRSTLINE | ENDANCHORED | MATCH_INVALID_UTF) == 0
        && super::exec::fixed_sum(p).is_some()
}

/// The UTF calls the lean entry profiles before it decides whether to take
/// UTF calls at all ([`lean_profile`]).
const LEAN_UTF_CALLS: u32 = 64;
/// The profile is over.
const LEAN_DECIDED: u32 = 0x4000_0000;
/// The decision: the lean entry leaves UTF calls to the driver.
const LEAN_OFF: u32 = 0x8000_0000;

/// Whether the lean entry (BT-E, `driver::run_lean`) takes calls of this
/// program: its code was made, the program is one the entry takes
/// ([`bt_ask`]), and for a UTF program its profile of UTF
/// calls ([`note_lean_utf`]) left the entry on. One load. Either answer
/// is sound, as `run_lean` takes the code from [`bt_of`] and answers only
/// when the native search does.
#[inline(always)]
pub(crate) fn lean_ready<U: CodeUnit>(prog: &VerifiedProgram<U>) -> bool {
    prog.bt_cell().ready.load(Ordering::Relaxed)
}

/// Counts a UTF call the lean entry ran, `taken` when the native search
/// answered it; the last of the first [`LEAN_UTF_CALLS`] turns the entry
/// off for the program when most were not ([`lean_ready`]). It only picks
/// a path.
pub(crate) fn note_lean_utf<U: CodeUnit>(prog: &VerifiedProgram<U>, taken: bool) {
    let cell = prog.bt_cell();
    let w = cell.lean.load(Ordering::Relaxed);
    if let Some(next) = lean_profile(w, taken) {
        cell.lean.store(next, Ordering::Relaxed);
        if next & LEAN_OFF != 0 {
            cell.ready.store(false, Ordering::Relaxed);
        }
    }
}

/// The UTF profile word after one more call ([`note_lean_utf`]), `taken`
/// when the native search answered it: the calls counted in its low 16
/// bits and the ones not taken in the 14 above (saturating there), until the
/// [`LEAN_UTF_CALLS`]th call decides ([`LEAN_DECIDED`]), with
/// [`LEAN_OFF`] when more than half were not taken. `None` once decided:
/// the word stays. Racing calls may miscount, which only picks a path.
fn lean_profile(w: u32, taken: bool) -> (r: Option<u32>)
    ensures
        w & LEAN_DECIDED != 0 <==> r is None,
        r matches Some(n) ==> (n & LEAN_DECIDED == 0 ==> n & 0xffff == (w & 0xffff) + 1),
{
    if w & LEAN_DECIDED != 0 {
        return None;
    }
    proof {
        assert(w & 0xffff <= 0xffff && (w >> 16) & 0x3fff <= 0x3fff) by (bit_vector);
    }
    let calls = (w & 0xffff) + 1;
    let refused = ((w >> 16) & 0x3fff) + if taken { 0 } else { 1 };
    if calls >= LEAN_UTF_CALLS {
        let off = if 2 * refused > LEAN_UTF_CALLS { LEAN_OFF } else { 0 };
        proof {
            assert((0x4000_0000u32 | off) & 0x4000_0000u32 != 0) by (bit_vector)
                requires off == 0 || off == 0x8000_0000u32;
        }
        Some(LEAN_DECIDED | off)
    } else {
        let n = ((refused & 0x3fff) << 16) | calls;
        proof {
            assert(n & 0x4000_0000u32 == 0 && n & 0xffff == calls) by (bit_vector)
                requires
                    calls < 64,
                    n == ((refused & 0x3fff) << 16) | calls,
            ;
        }
        Some(n)
    }
}

/// The attempts of a UTF program with conditions or counted groups
/// (BT-u-cv) in each window [`note_wide`] profiles before it decides again
/// whether the program keeps its code.
const WIDE_ATTEMPTS: u32 = 64;

/// The native runs of a UTF program of the plain route (no condition or
/// counted group: BT-lbu, BT-atomic-u) in each window [`note_wide`]
/// profiles before it decides again (#1945). Larger than
/// [`WIDE_ATTEMPTS`]: the bails of a word that ends in a wide character
/// come in a run, one per start inside the word, so a small window of a
/// subject where few words do would often see more than its share.
const WIDE_PLAIN_RUNS: u32 = 1024;

/// Counts an attempt of a UTF program with the bail class, `wide` when the
/// VM took it. For a program with conditions or counted groups (BT-u-cv,
/// `Bt::verbs`, `cv`): its start's unit is at or above 0x80
/// ([`native_attempt`]), or the code bailed (status 3) at such a unit; the
/// last attempt of each window of [`WIDE_ATTEMPTS`] turns the code off for
/// the program when more than one in eight were (#1727): such calls leave
/// the driver's plain route for the full one and gain nothing where the VM
/// runs the attempt ([`bt_ask`]). For a program of the plain route (not
/// `cv`) whose attempts are the driver's (a lookaround or an atomic
/// group, `Bt::looks`, or memoization: no native search, whose runs this
/// does not see), a native run that bailed (status 3, at a unit at or above 0x80
/// past its start) opens a window, whose native runs are counted
/// ([`wide_counting`]), wide when they bailed, and the last of a window of
/// [`WIDE_PLAIN_RUNS`] turns the code off when more than half bailed
/// (#1945): each bail costs the native run and the VM's run of the same
/// attempt, which the runs that answer win back only when they are most.
/// So a program whose runs never bail counts nothing. Otherwise the next
/// window counts afresh (for the plain route, from the next bail), so
/// subjects that turn wide later still turn the code off. True when this
/// attempt turned it off, so that the call's later attempts are the VM's
/// too ([`attempt_in`], #1964); the flag is read only once per call
/// ([`bt_ask`]). It only picks a path.
#[inline(always)]
fn note_wide<U: CodeUnit>(prog: &VerifiedProgram<U>, wide: bool, cv: bool) -> bool {
    let cell = prog.bt_cell();
    let w = cell.wide.load(Ordering::Relaxed);
    let next = if cv {
        wide_profile(w, wide, WIDE_ATTEMPTS, 8)
    } else {
        wide_profile(w, wide, WIDE_PLAIN_RUNS, 2)
    };
    if let Some(next) = next {
        cell.wide.store(next, Ordering::Relaxed);
        if next & LEAN_OFF != 0 {
            cell.off.store(true, Ordering::Relaxed);
            cell.ready.store(false, Ordering::Relaxed);
            return true;
        }
    }
    false
}

/// Whether the profile of a UTF program's runs ([`note_wide`]) has a
/// window open: for a program of the plain route, a run that did not bail
/// is counted only then. One load. It only picks a path.
#[inline(always)]
fn wide_counting<U: CodeUnit>(prog: &VerifiedProgram<U>) -> bool {
    prog.bt_cell().wide.load(Ordering::Relaxed) != 0
}

/// The profile word after one more attempt ([`note_wide`]), laid out as
/// [`lean_profile`]'s: the window's attempts counted in its low 16 bits and
/// the wide ones in the 14 above. The window's `window`th attempt decides:
/// [`LEAN_DECIDED`] with [`LEAN_OFF`] when more than one in `share` were
/// wide, else 0, a new window. `None` once decided: the word stays. Racing
/// calls may miscount, which only picks a path.
fn wide_profile(w: u32, wide: bool, window: u32, share: u32) -> (r: Option<u32>)
    requires
        1 <= window <= 0x4000,
        1 <= share <= 8,
    ensures
        w & LEAN_DECIDED != 0 <==> r is None,
        r matches Some(n) ==> (n & LEAN_DECIDED != 0 ==> n & LEAN_OFF != 0),
        r matches Some(n) ==> (n & LEAN_DECIDED == 0 ==> n == 0 || n & 0xffff == (w & 0xffff)
            + 1),
{
    if w & LEAN_DECIDED != 0 {
        return None;
    }
    proof {
        assert(w & 0xffff <= 0xffff && (w >> 16) & 0x3fff <= 0x3fff) by (bit_vector);
    }
    let calls = (w & 0xffff) + 1;
    let wides = ((w >> 16) & 0x3fff) + if wide { 1 } else { 0 };
    if calls >= window {
        if share * wides > window {
            proof {
                assert((0x4000_0000u32 | 0x8000_0000u32) & 0x4000_0000u32 != 0
                    && (0x4000_0000u32 | 0x8000_0000u32) & 0x8000_0000u32 != 0) by (bit_vector);
            }
            Some(LEAN_DECIDED | LEAN_OFF)
        } else {
            proof {
                assert(0u32 & 0x4000_0000u32 == 0) by (bit_vector);
            }
            Some(0)
        }
    } else {
        let n = ((wides & 0x3fff) << 16) | calls;
        proof {
            assert(n & 0x4000_0000u32 == 0 && n & 0xffff == calls) by (bit_vector)
                requires
                    calls < 0x4000,
                    n == ((wides & 0x3fff) << 16) | calls,
            ;
        }
        Some(n)
    }
}

/// The program's native code, once made.
///
/// Trusted (S-jit-9): the cell is written only by [`make`] of this
/// program, so its code is this program's.
#[verifier::external_body]
#[inline(always)]
pub(crate) fn bt_of<U: CodeUnit>(prog: &VerifiedProgram<U>) -> (r: Option<&Bt<U>>)
    ensures
        r matches Some(b) ==> b.spec_prog() == prog.program(),
{
    match prog.bt_cell().code.get() {
        Some(Some(b)) => Some(&**b),
        _ => None,
    }
}




/// Runs the code from `at` over `window` with the block `block` and the
/// frame region `frames`.
///
/// Trusted (S-jit-9): the call through `dyn NativeBt`, which is the C
/// API's `exec::BtMap::run` for the code [`make`] mapped from this plan's
/// program, an 8-bit program (`make` makes code for no other width), so
/// that `window` is `w` and the program `b`'s (or, BT-wide #1825, the
/// copy of its wide view the plan was emitted from, whose `bt_searched` is
/// `b`'s over `btcall::nl_blk`'s block by `btcall::lemma_plan_searched`,
/// `BtPlan::lemma_src`, BT-R-utf #1784). `BtMap::run` ensures
/// `bt_searched` of a block `bt_block0` describes whose credit covers
/// more calls than the program has instructions (`btcall::calls_ok`),
/// from its invariant (`bt_program_code` of the bytes it mapped, JS5), the
/// call
/// (`pages_call_bt`, S-jit-3: `bt_ran`) and JS3'
/// (`btcall::lemma_bt_native`), and that every block word outside the
/// shape's store range is as it was (`btcall::bt_kept`, by JS1's
/// `btcall::lemma_bt_kept`). Its layout and shape are this plan's: both
/// are the ones `btemit::emit` made, which `btcall::BtEncoded` carries to
/// the C API.
#[verifier::external_body]
#[inline(always)]
fn run_bt<U: CodeUnit>(
    b: &Bt<U>,
    window: &[u8],
    at: usize,
    block: &mut Vec<u64>,
    frames: &mut Vec<u64>,
    Ghost(w): Ghost<Seq<U>>,
) -> (s: usize)
    requires
        at <= window@.len(),
        w.len() == window@.len(),
        forall|i: int| 0 <= i < w.len() ==> window@[i] as u32 == #[trigger] w[i].spec_value(),
        bt_block0(b.spec_plan().spec_lay(), u64s(old(block)@), at as int),
        calls_ok(b.spec_plan().spec_lay(), u64s(old(block)@)),
        old(block)@[B_HI as int] <= window@.len(),
    ensures
        final(block)@.len() == old(block)@.len(),
        (s <= 1 || s == 3) ==> bt_searched(
            b.spec_prog(),
            w,
            at as int,
            u64s(old(block)@),
            s as int,
            crate::linear::native::btcall::nl_blk(
                b.spec_plan().spec_verbs(),
                crate::vm::spec_nl::plain_nl(b.spec_prog()),
                s as int,
                u64s(final(block)@),
            ),
            b.spec_plan().spec_lay(),
        ),
        s <= 1 ==> bt_kept(b.spec_plan().spec_shape(), u64s(old(block)@), u64s(final(block)@)),
    no_unwind
{
    b.native.0.attempt(window, at, block, frames)
}

/// Every byte of `w` from `lo` on is below 0x80 (opaque:
/// [`lemma_ascii_units`] reads it once, so the attempt's proof does not
/// carry the quantifier).
#[verifier::opaque]
pub(crate) open spec fn ascii_bytes(w: Seq<u8>, lo: int) -> bool {
    forall|i: int| 0 <= i < w.len() && lo <= i ==> #[trigger] w[i] < 0x80
}

/// Every unit of `s` from the one before `at` on is below 0x80: what the
/// native code of a search or an attempt from `at` reads of a UTF subject
/// (BT-U, `btutf::lemma_run_ascii`). Opaque: the search's proof does not
/// carry the quantifier.
#[verifier::opaque]
pub(crate) open spec fn ascii_tail<U: CodeUnit>(s: Seq<U>, at: int) -> bool {
    ascii_units_from(s, at - 1)
}

/// A window of bytes below 0x80 from `lo` on is a subject whose every
/// unit from the one before `at` on is, for `lo` below `at` or 0.
proof fn lemma_ascii_units<U: CodeUnit>(w: Seq<u8>, s: Seq<U>, lo: int, at: int)
    requires
        ascii_bytes(w, lo),
        lo <= at - 1 || lo <= 0,
        w.len() == s.len(),
        forall|i: int| 0 <= i < s.len() ==> w[i] as u32 == #[trigger] s[i].spec_value(),
    ensures
        ascii_tail(s, at),
{
    reveal(ascii_bytes);
    reveal(ascii_tail);
    assert forall|i: int| 0 <= i < s.len() && at - 1 <= i implies (#[trigger] s[i]).spec_value() < 0x80 by {
        assert(w[i] < 0x80);
    }
}

/// The units before an attempt's start that the code of `p` may read:
/// the longest fixed lookbehind's, and one for `\b` and multiline `^`.
fn reach_back<U>(p: &Program<U>) -> (r: usize)
    ensures
        r >= 1,
{
    let mut most: usize = 0;
    let mut i = 0;
    while i < p.insts.len()
        invariant
            most <= u32::MAX,
        decreases p.insts@.len() - i,
    {
        if let Inst::LookStart { look: Look { kind: LookKind::Behind { max, .. }, .. }, .. } = p.insts[i] {
            if max as usize > most {
                most = max as usize;
            }
        }
        i += 1;
    }
    if most < usize::MAX {
        most + 1
    } else {
        most
    }
}

/// Every byte of `w` from `at` on is below 0x80, sixteen at a time: what
/// the native code reads of the window from a start at `at` or after, the
/// caller passing the start less the units its code reads before it
/// ([`reach_back`]). A group a backreference reads starts at or after the
/// attempt's start.
fn ascii_from(w: &[u8], at: usize) -> (r: bool)
    ensures
        r == (at <= w@.len() && ascii_bytes(w@, at as int)),
{
    let n = w.len();
    if at > n {
        return false;
    }
    #[cfg(any(test, feature = "test-util"))]
    note_scan(n - at);
    let mut i = at;
    while n - i >= 16
        invariant
            at <= i <= n,
            n == w@.len(),
            forall|j: int| at <= j < i ==> #[trigger] w@[j] < 0x80,
        decreases n - i,
    {
        let x = (w[i] as u64) | (w[i + 1] as u64) << 8 | (w[i + 2] as u64) << 16 | (w[i + 3] as u64) << 24 | (w[i
            + 4] as u64) << 32 | (w[i + 5] as u64) << 40 | (w[i + 6] as u64) << 48 | (w[i + 7] as u64) << 56;
        let y = (w[i + 8] as u64) | (w[i + 9] as u64) << 8 | (w[i + 10] as u64) << 16 | (w[i + 11] as u64) << 24 | (w[i
            + 12] as u64) << 32 | (w[i + 13] as u64) << 40 | (w[i + 14] as u64) << 48 | (w[i + 15] as u64) << 56;
        proof {
            lemma_word_ascii(w@[i as int], w@[i + 1], w@[i + 2], w@[i + 3], w@[i + 4], w@[i + 5], w@[i + 6], w@[i + 7]);
            lemma_word_ascii(w@[i + 8], w@[i + 9], w@[i + 10], w@[i + 11], w@[i + 12], w@[i + 13], w@[i + 14], w@[i + 15]);
            lemma_words_ascii(x, y);
        }
        // The first word's top bits moved down one, so the two words stay
        // two loads.
        if ((x & 0x8080_8080_8080_8080) >> 1) | (y & 0x8080_8080_8080_8080) != 0 {
            proof {
                reveal(ascii_bytes);
            }
            return false;
        }
        i += 16;
    }
    while i < n
        invariant
            at <= i <= n,
            n == w@.len(),
            forall|j: int| at <= j < i ==> #[trigger] w@[j] < 0x80,
        decreases n - i,
    {
        if w[i] >= 0x80 {
            proof {
                reveal(ascii_bytes);
                assert(!(w@[i as int] < 0x80));
            }
            return false;
        }
        i += 1;
    }
    proof {
        reveal(ascii_bytes);
    }
    true
}

/// Eight bytes, little-endian in a word, are each below 0x80 exactly when
/// the word has no top bit of a byte set.
proof fn lemma_word_ascii(b0: u8, b1: u8, b2: u8, b3: u8, b4: u8, b5: u8, b6: u8, b7: u8)
    ensures
        ((b0 as u64) | (b1 as u64) << 8 | (b2 as u64) << 16 | (b3 as u64) << 24 | (b4 as u64) << 32 | (b5 as u64) << 40
            | (b6 as u64) << 48 | (b7 as u64) << 56) & 0x8080_8080_8080_8080 == 0 <==> (b0 < 0x80 && b1 < 0x80 && b2
            < 0x80 && b3 < 0x80 && b4 < 0x80 && b5 < 0x80 && b6 < 0x80 && b7 < 0x80),
{
    assert(((b0 as u64) | (b1 as u64) << 8 | (b2 as u64) << 16 | (b3 as u64) << 24 | (b4 as u64) << 32 | (b5 as u64)
        << 40 | (b6 as u64) << 48 | (b7 as u64) << 56) & 0x8080_8080_8080_8080 == 0 <==> (b0 < 0x80 && b1 < 0x80 && b2
        < 0x80 && b3 < 0x80 && b4 < 0x80 && b5 < 0x80 && b6 < 0x80 && b7 < 0x80)) by (bit_vector);
}

/// Two words have no top bit of a byte set exactly when the first's top
/// bits moved down one, or-ed with the second's, are none.
proof fn lemma_words_ascii(x: u64, y: u64)
    ensures
        ((x & 0x8080_8080_8080_8080) >> 1) | (y & 0x8080_8080_8080_8080) == 0 <==> (x & 0x8080_8080_8080_8080 == 0 && y
            & 0x8080_8080_8080_8080 == 0),
{
    assert(((x & 0x8080_8080_8080_8080) >> 1) | (y & 0x8080_8080_8080_8080) == 0 <==> (x & 0x8080_8080_8080_8080 == 0
        && y & 0x8080_8080_8080_8080 == 0)) by (bit_vector);
}

/// The VM's limits never stop the attempt's run (VS8): no limit error
/// `exec_over` explains of the budget `b0` the attempt was handed, at any
/// fuel the state model's run has not ended within.
pub(crate) open spec fn no_limit<U: CodeUnit>(p: Program<U>, input: Input<'_, U>, bounds: Bounds, b0: Budget) -> bool {
    forall|e: i32|
        #![trigger limit_code(e)]
        limit_code(e) ==> !exists|n: nat|
            #[trigger] vm_run_c(p, start_view(input, bounds, 0), start_config(p, input.at as int), Seq::<ChoiceC>::empty(), n)
                is None && exec_over(p, b0, e, n as int)
}

/// [`no_limit`] for a program with the unnamed verbs (BT-verbs), over the
/// run with verbs (`vm_run_cv`), the run `exec_inner`'s VM path explains
/// its limit errors by for such a program: no limit error [`exec_over`]
/// explains of the budget `b0`, at any fuel that run has not ended within.
pub(crate) open spec fn no_limit_cv<U: CodeUnit>(p: Program<U>, input: Input<'_, U>, bounds: Bounds, b0: Budget) -> bool {
    forall|e: i32|
        #![trigger limit_code(e)]
        limit_code(e) ==> !exists|n: nat|
            #[trigger] vm_run_cv(p, start_view(input, bounds, 0), start_config(p, input.at as int), Seq::<ChoiceC>::empty(), n)
                is None && exec_over(p, b0, e, n as int)
}

/// [`exec_room`] holds of any fuel below one it holds of.
proof fn lemma_room_le<U>(p: Program<U>, b: Budget, n: int, k: int)
    requires
        exec_room(p, b, k),
        0 <= n <= k,
    ensures
        exec_room(p, b, n),
{
    let per = (spec_size_of::<Frame>() + 2 * spec_size_of::<Undo>()) as int;
    assert(per * n <= per * k) by (nonlinear_arith)
        requires
            0 <= n <= k,
            0 <= per,
    ;
}

/// The credit an attempt's code gets: the most state-model steps the
/// budget leaves room for ([`exec_room`] of the budget `b0` the attempt
/// was handed, which `budget` is with the attempt's match call charged),
/// with `fixed` the slots' and registers' bytes; `None` when it leaves
/// none.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
#[inline(always)]
fn credit<U>(p: &Program<U>, budget: &Budget, fixed: usize, Ghost(b0): Ghost<Budget>) -> (r: Option<u32>)
    requires
        budget.same_limits(&b0),
        budget.spec_match_calls() == b0.spec_match_calls() + 1,
        fixed_bytes(*p) <= fixed,
    ensures
        r matches Some(k) ==> 1 <= k && exec_room(*p, b0, k as int),
{
    super::stack::layouts();
    let calls = budget.match_calls();
    let limit = budget.match_limit();
    if calls >= limit {
        return None;
    }
    let mut k = limit - calls;
    let depth = budget.depth_limit();
    if depth < k {
        k = depth;
    }
    let heap_limit = budget.heap_limit_bytes();
    if heap_limit == usize::MAX {
        return None;
    }
    // Eight ninths of the limit: within a ninth of it the VM can refuse a
    // growth of less than a floor step (`PCRE2_ERROR_HEAPLIMIT`,
    // verus/theorems/HL4.md), so native code answers only runs that stay
    // clear of that margin (`exec_room`'s `heap_reached`).
    let heap = heap_limit / 9 * 8;
    if heap <= fixed {
        return None;
    }
    let f = core::mem::size_of::<Frame>();
    let u = core::mem::size_of::<Undo>();
    if f > 0x1000 || u > 0x1000 {
        return None;
    }
    let per = f + 2 * u;
    if per == 0 {
        return None;
    }
    let room = (heap - fixed - 1) / per;
    if (room as u64) < (k as u64) {
        k = room as u32;
    }
    if k == 0 {
        return None;
    }
    proof {
        let kk = k as int;
        let rr = room as int;
        let pp = per as int;
        assert(kk <= rr);
        assert(rr * pp <= (heap - fixed - 1) as int) by (nonlinear_arith)
            requires
                rr == ((heap - fixed - 1) as int) / pp,
                pp > 0,
                (heap - fixed - 1) as int >= 0,
        ;
        assert(pp * kk <= rr * pp) by (nonlinear_arith)
            requires
                0 <= kk <= rr,
                pp > 0,
        ;
        assert(pp == spec_size_of::<Frame>() + 2 * spec_size_of::<Undo>());
        let hl = heap_limit as int;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(hl, 9);
        vstd::arithmetic::div_mod::lemma_mod_pos_bound(hl, 9);
        assert(heap as int == (hl / 9) * 8);
        assert(9 * (fixed_bytes(*p) + pp * kk) < 8 * hl);
    }
    Some(k)
}


/// The call's words of the block `blk` (`btcall::bt_block0`'s): the
/// credit `k`, the start offset, the flags a match, an anchor and `\b`
/// read, and the floor.
#[verifier::opaque]
pub(crate) open spec fn words_hold(
    blk: Seq<int>,
    k: int,
    offset: int,
    notempty: bool,
    notempty_atstart: bool,
    endanchored: bool,
    notbol: bool,
    noteol: bool,
    floor: int,
) -> bool {
    &&& blk.len() > B_END
    &&& blk[B_CALLS as int] == k
    &&& blk[B_OFFSET as int] == offset
    &&& (blk[B_NOTEMPTY as int] != 0) == notempty
    &&& (blk[B_NOTEMPTY_ATSTART as int] != 0) == notempty_atstart
    &&& (blk[B_ENDANCHORED as int] != 0) == endanchored
    &&& (blk[B_NOTBOL as int] != 0) == notbol
    &&& (blk[B_NOTEOL as int] != 0) == noteol
    &&& blk[B_FLOOR as int] == floor
}

/// The block `blk` holds `plan`'s words that no call changes: its length,
/// the data words, and the unset and zero words the next start resets the
/// variables from. A native call writes no word of them
/// (`btcall::bt_kept`), so a block filled once keeps them.
pub(crate) open spec fn lean_kept(plan: BtPlan, blk: Seq<u64>) -> bool {
    let ll = plan.spec_lay().lay();
    &&& blk.len() == d0(ll) + ll.data.len()
    &&& V0 < d0(ll)
    &&& forall|q: int| 0 <= q < ll.data.len() ==> #[trigger] blk[d0(ll) + q] as int == ll.data[q]
    &&& blk[B_UNSET as int] == u64::MAX
    &&& blk[B_ZERO as int] == 0
}

/// Writes `plan`'s words no call changes ([`lean_kept`]) into `block`,
/// of the plan's length: the data words, and the unset and zero words.
/// Writes only, so it unwinds nowhere, and a [`LeanBuf`] fills its own
/// block with it in place after a bail (#1913).
#[inline(always)]
fn kept_words(block: &mut Vec<u64>, plan: &BtPlan)
    requires
        old(block)@.len() == d0(plan.spec_lay().lay()) + plan.spec_lay().lay().data.len(),
    ensures
        lean_kept(*plan, final(block)@),
    no_unwind
{
    plan.lemma_sizes();
    let l = plan.lay();
    let ghost ll = l.lay();
    // Past the mark's words in a program that sets one (BT-mark part 3);
    // the plan's shape, with no test of the mark flag (#2113).
    let dz = plan.data_start();
    let nd = l.data.len();
    let mut j = 0;
    while j < nd
        invariant
            block@.len() == dz + nd,
            dz + nd <= 0x2000,
            dz == d0(ll),
            nd == l.data@.len(),
            ll.data.len() == nd,
            j <= nd,
            forall|q: int| 0 <= q < j ==> #[trigger] block@[dz + q] == l.data@[q],
        decreases nd - j,
    {
        budget::set_copy(block, dz + j, l.data[j]);
        j += 1;
    }
    budget::set_copy(block, B_UNSET as usize, u64::MAX);
    budget::set_copy(block, B_ZERO as usize, 0);
    proof {
        assert forall|q: int| 0 <= q < ll.data.len() implies #[trigger] block@[d0(ll) + q] as int == ll.data[q] by {
            assert(block@[dz + q] == l.data@[q]);
        }
    }
}

/// Writes the call's words into `block`, which holds `plan`'s words no
/// call changes ([`lean_kept`]), for a search from `at` to `hi`: the
/// credit `k`, the heap room, the start offset, the flags, the floor, the
/// start and the last start; and, for code without a next start's skip,
/// the variables (the slots unset, the registers zero, the match start):
/// code with one sets them itself before its first attempt
/// (`btcall::bt_block0`).
// Verus specifies `len`, not `is_empty`. On a prover of its own: the CI
// verus run took its shared query past its limit after VS-recurse widened
// the state model (#1474).
#[allow(clippy::too_many_arguments, clippy::len_zero)]
#[inline(always)]
#[verifier::spinoff_prover]
fn refill_block(
    block: &mut Vec<u64>,
    plan: &BtPlan,
    at: usize,
    hi: usize,
    offset: usize,
    notempty: bool,
    notempty_atstart: bool,
    endanchored: bool,
    notbol: bool,
    noteol: bool,
    floor: usize,
    k: u32,
    heap: usize,
)
    requires
        at <= hi,
        lean_kept(*plan, old(block)@),
    ensures
        final(block)@[B_HI as int] == hi as u64,
        bt_block0(plan.spec_lay(), u64s(final(block)@), at as int),
        final(block)@.len() == d0(plan.spec_lay().lay()) + plan.spec_lay().lay().data.len(),
        lean_kept(*plan, final(block)@),
        // BT-mark part 3: the mark's words unset (`btsim::blast`, past
        // the variables, and `btsim::vmark`, past the match start).
        plan.spec_lay().lay().mark ==> final(block)@[crate::linear::native::btcall::blast(plan.spec_lay().lay())] == u64::MAX,
        plan.spec_lay().lay().mark && plan.spec_lay().lay().skip.len() == 0
            ==> final(block)@[crate::linear::native::btcall::vmark(plan.spec_lay().lay())] == u64::MAX,
        words_hold(
            u64s(final(block)@),
            k as int,
            offset as int,
            notempty,
            notempty_atstart,
            endanchored,
            notbol,
            noteol,
            floor as int,
        ),
    no_unwind
{
    plan.lemma_sizes();
    let l = plan.lay();
    let ghost ll = l.lay();
    let ghost old_blk = block@;
    let v0 = V0 as usize;
    let nslots = l.nslots as usize;
    let nregs = l.nregs as usize;
    let vs = v0 + nslots + nregs;
    // Never taken (`lean_kept`): a bound the compiler checks the call's
    // words against once.
    if block.len() <= vs {
        return;
    }
    refill_words(block, at, hi, offset, notempty, notempty_atstart, endanchored, notbol, noteol, floor, k, heap);
    let ghost mid = block@;
    refill_rest(block, plan, nslots, nregs, vs, at);
    proof {
        lemma_refill_block0(*plan, old_blk, mid, block@, at as int, hi as int);
        reveal(words_hold);
    }
}

/// [`refill_block`]'s words from `V0` on: for code without a next
/// start's skip the variables ([`refill_vars`]) and, with the mark's
/// words (BT-mark part 3), `B_LAST` unset; a call with a last mark sets
/// it after ([`LeanBuf::set_last`], with `btcall::bt_block0`'s mark
/// clause). Every word below `V0` or from the data on is kept.
// Verus specifies `len`, not `is_empty`.
#[allow(clippy::len_zero)]
#[inline(always)]
#[verifier::spinoff_prover]
fn refill_rest(block: &mut Vec<u64>, plan: &BtPlan, nslots: usize, nregs: usize, vs: usize, at: usize)
    requires
        old(block)@.len() == d0(plan.spec_lay().lay()) + plan.spec_lay().lay().data.len(),
        nslots == plan.spec_lay().nslots,
        nregs == plan.spec_lay().nregs,
        vs == V0 + nslots + nregs,
        vs < old(block)@.len(),
    ensures
        final(block)@.len() == old(block)@.len(),
        ({
            let ll = plan.spec_lay().lay();
            let vs = crate::linear::native::btcall::vstart(ll);
            &&& ll.skip.len() == 0 ==> forall|q: int| 0 <= q < ll.nslots ==> #[trigger] final(block)@[V0 + q] == u64::MAX
            &&& ll.skip.len() == 0 ==> forall|q: int| 0 <= q < ll.nregs ==> #[trigger] final(block)@[V0 + ll.nslots + q] == 0
            &&& ll.skip.len() == 0 ==> final(block)@[vs] == at
            &&& ll.skip.len() == 0 && ll.mark ==> final(block)@[crate::linear::native::btcall::vmark(ll)] == u64::MAX
            &&& ll.mark ==> final(block)@[crate::linear::native::btcall::blast(ll)] == u64::MAX
            &&& forall|q: int|
                0 <= q < old(block)@.len() && (q < V0 || q >= d0(ll)) ==> #[trigger] final(block)@[q] == old(block)@[q]
        }),
    no_unwind
{
    plan.lemma_sizes();
    let l = plan.lay();
    let ghost b0 = block@;
    if l.skip.len() == 0 {
        refill_vars(block, nslots, nregs, vs, at);
    }
    let ghost b1 = block@;
    // BT-mark part 3: one test of the plan's mark flag; a plan without the
    // mark's words takes main's refill unchanged (#2113).
    if l.mark {
        refill_marks(block, plan, vs);
    }
    proof {
        let ll = plan.spec_lay().lay();
        assert forall|q: int| 0 <= q < b0.len() && (q < V0 || q >= d0(ll)) implies #[trigger] block@[q] == b0[q] by {
            assert(block@[q] == b1[q]);
        }
    }
}

/// [`refill_block`]'s call words, every one below `V0`: the credit, the
/// heap room, the start offset, the flags, the floor, the last start and
/// the start. `B_UNSET`, `B_ZERO` and every word from `V0` on are kept.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
#[verifier::spinoff_prover]
fn refill_words(
    block: &mut Vec<u64>,
    at: usize,
    hi: usize,
    offset: usize,
    notempty: bool,
    notempty_atstart: bool,
    endanchored: bool,
    notbol: bool,
    noteol: bool,
    floor: usize,
    k: u32,
    heap: usize,
)
    requires
        old(block)@.len() > V0,
    ensures
        final(block)@.len() == old(block)@.len(),
        final(block)@[B_CALLS as int] == k as u64,
        final(block)@[B_OFFSET as int] == offset as u64,
        final(block)@[B_NOTEMPTY as int] == if notempty { 1u64 } else { 0u64 },
        final(block)@[B_NOTEMPTY_ATSTART as int] == if notempty_atstart { 1u64 } else { 0u64 },
        final(block)@[B_ENDANCHORED as int] == if endanchored { 1u64 } else { 0u64 },
        final(block)@[B_NOTBOL as int] == if notbol { 1u64 } else { 0u64 },
        final(block)@[B_NOTEOL as int] == if noteol { 1u64 } else { 0u64 },
        final(block)@[B_FLOOR as int] == floor as u64,
        final(block)@[B_HI as int] == hi as u64,
        final(block)@[B_AT as int] == at as u64,
        final(block)@[B_UNSET as int] == old(block)@[B_UNSET as int],
        final(block)@[B_ZERO as int] == old(block)@[B_ZERO as int],
        forall|q: int| V0 <= q < old(block)@.len() ==> #[trigger] final(block)@[q] == old(block)@[q],
    no_unwind
{
    budget::set_copy(block, B_CALLS as usize, k as u64);
    budget::set_copy(block, B_HEAP as usize, heap as u64);
    budget::set_copy(block, B_OFFSET as usize, offset as u64);
    budget::set_copy(block, B_NOTEMPTY as usize, if notempty { 1 } else { 0 });
    budget::set_copy(block, B_NOTEMPTY_ATSTART as usize, if notempty_atstart { 1 } else { 0 });
    budget::set_copy(block, B_ENDANCHORED as usize, if endanchored { 1 } else { 0 });
    budget::set_copy(block, B_NOTBOL as usize, if notbol { 1 } else { 0 });
    budget::set_copy(block, B_NOTEOL as usize, if noteol { 1 } else { 0 });
    budget::set_copy(block, B_FLOOR as usize, floor as u64);
    budget::set_copy(block, B_HI as usize, hi as u64);
    budget::set_copy(block, B_AT as usize, at as u64);
}

/// [`refill_rest`]'s mark words, for a plan with them (BT-mark part 3):
/// the mark variable (`btcall::vmark`, past the match start) and `B_LAST`
/// (`btcall::blast`, past the variables) unset. Both are in the block by
/// the layout's sizes (`BtPlan::lemma_sizes`: with the mark's words the
/// data starts at `vstart + 3`), so neither write is checked. Out of line
/// and cold: only a mark plan's refill calls it (#2113). The mark
/// variable is written for code with a next start's skip too, which sets
/// its variables itself before its first attempt.
#[inline(never)]
#[cold]
#[verifier::spinoff_prover]
fn refill_marks(block: &mut Vec<u64>, plan: &BtPlan, vs: usize)
    requires
        old(block)@.len() == d0(plan.spec_lay().lay()) + plan.spec_lay().lay().data.len(),
        plan.spec_lay().lay().mark,
        vs == crate::linear::native::btcall::vstart(plan.spec_lay().lay()),
    ensures
        final(block)@.len() == old(block)@.len(),
        final(block)@[crate::linear::native::btcall::vmark(plan.spec_lay().lay())] == u64::MAX,
        final(block)@[crate::linear::native::btcall::blast(plan.spec_lay().lay())] == u64::MAX,
        forall|q: int|
            0 <= q < old(block)@.len() && q != vs + 1 && q != vs + 2 ==> #[trigger] final(block)@[q] == old(block)@[q],
    no_unwind
{
    plan.lemma_sizes();
    budget::set_copy(block, vs + 1, u64::MAX);
    budget::set_copy(block, vs + 2, u64::MAX);
}

/// [`refill_block`]'s variables, for code without a next start's skip:
/// the `nslots` slots unset, the `nregs` registers zero and the match
/// start `at` past them, as `start_config`'s; a mark plan's mark variable
/// is [`refill_marks`]'s. Every word below `V0` or past those is kept.
#[inline(always)]
#[verifier::spinoff_prover]
fn refill_vars(block: &mut Vec<u64>, nslots: usize, nregs: usize, vs: usize, at: usize)
    requires
        vs == V0 + nslots + nregs,
        vs < old(block)@.len(),
    ensures
        final(block)@.len() == old(block)@.len(),
        forall|q: int| 0 <= q < nslots ==> #[trigger] final(block)@[V0 + q] == u64::MAX,
        forall|q: int| 0 <= q < nregs ==> #[trigger] final(block)@[V0 + nslots + q] == 0,
        final(block)@[V0 + nslots + nregs] == at as u64,
        forall|q: int|
            0 <= q < old(block)@.len() && (q < V0 || q > V0 + nslots + nregs) ==> #[trigger] final(block)@[q] == old(block)@[q],
    no_unwind
{
    let ghost old_blk = block@;
    let ghost bw = block@.len();
    let v0 = V0 as usize;
    // Never taken (the `requires`): the bound the compiler checks the
    // loops' writes against, here where they are, so that it lowers them
    // to `memset` as it did refill_block's before the split.
    if block.len() <= vs {
        return;
    }
    let mut j = 0;
    while j < nslots
        invariant
            block@.len() == bw,
            vs == v0 + nslots + nregs,
            v0 == V0,
            vs < bw,
            j <= nslots,
            forall|q: int| 0 <= q < j ==> #[trigger] block@[v0 + q] == u64::MAX,
            forall|q: int| 0 <= q < bw && !(v0 <= q < v0 + j) ==> #[trigger] block@[q] == old_blk[q],
        decreases nslots - j,
    {
        budget::set_copy(block, v0 + j, u64::MAX);
        j += 1;
    }
    let mut j = 0;
    while j < nregs
        invariant
            block@.len() == bw,
            vs == v0 + nslots + nregs,
            v0 == V0,
            vs < bw,
            j <= nregs,
            forall|q: int| 0 <= q < nslots ==> #[trigger] block@[v0 + q] == u64::MAX,
            forall|q: int| 0 <= q < j ==> #[trigger] block@[v0 + nslots + q] == 0,
            forall|q: int| 0 <= q < bw && !(v0 <= q < v0 + nslots + j) ==> #[trigger] block@[q] == old_blk[q],
        decreases nregs - j,
    {
        budget::set_copy(block, v0 + nslots + j, 0);
        j += 1;
    }
    budget::set_copy(block, vs, at as u64);
}

/// [`refill_block`]'s block is `btcall::bt_block0`'s and still holds the
/// plan's words no call changes: from `old_blk`, which held them, the
/// call words make `mid` ([`refill_words`]), and the words from `V0` on
/// `fin` ([`refill_rest`]).
#[verifier::spinoff_prover]
proof fn lemma_refill_block0(plan: BtPlan, old_blk: Seq<u64>, mid: Seq<u64>, fin: Seq<u64>, at: int, hi: int)
    requires
        lean_kept(plan, old_blk),
        plan.spec_lay().lay().nslots >= 0,
        plan.spec_lay().lay().nregs >= 0,
        at <= hi,
        mid.len() == old_blk.len(),
        mid[B_NOTEMPTY as int] <= 1,
        mid[B_NOTEMPTY_ATSTART as int] <= 1,
        mid[B_ENDANCHORED as int] <= 1,
        mid[B_NOTBOL as int] <= 1,
        mid[B_NOTEOL as int] <= 1,
        mid[B_HI as int] == hi,
        mid[B_AT as int] == at,
        mid[B_UNSET as int] == old_blk[B_UNSET as int],
        mid[B_ZERO as int] == old_blk[B_ZERO as int],
        forall|q: int| V0 <= q < old_blk.len() ==> #[trigger] mid[q] == old_blk[q],
        fin.len() == mid.len(),
        ({
            let ll = plan.spec_lay().lay();
            let vs = crate::linear::native::btcall::vstart(ll);
            &&& ll.skip.len() == 0 ==> forall|q: int| 0 <= q < ll.nslots ==> #[trigger] fin[V0 + q] == u64::MAX
            &&& ll.skip.len() == 0 ==> forall|q: int| 0 <= q < ll.nregs ==> #[trigger] fin[V0 + ll.nslots + q] == 0
            &&& ll.skip.len() == 0 ==> fin[vs] == at
            &&& ll.skip.len() == 0 && ll.mark ==> fin[crate::linear::native::btcall::vmark(ll)] == u64::MAX
            &&& ll.mark ==> fin[crate::linear::native::btcall::blast(ll)] == u64::MAX
            &&& forall|q: int| 0 <= q < mid.len() && (q < V0 || q >= d0(ll)) ==> #[trigger] fin[q] == mid[q]
        }),
    ensures
        bt_block0(plan.spec_lay(), u64s(fin), at),
        lean_kept(plan, fin),
        forall|q: int| 0 <= q < V0 ==> #[trigger] fin[q] == mid[q],
        plan.spec_lay().lay().mark ==> fin[crate::linear::native::btcall::blast(plan.spec_lay().lay())] == u64::MAX,
        plan.spec_lay().lay().mark && plan.spec_lay().lay().skip.len() == 0 ==> fin[crate::linear::native::btcall::vmark(
            plan.spec_lay().lay(),
        )] == u64::MAX,
{
    let l = plan.spec_lay();
    let ll = l.lay();
    let vs = crate::linear::native::btcall::vstart(ll);
    let bw = fin.len();
    let blk = u64s(fin);
    assert(blk.len() == bw);
    assert forall|q: int| 0 <= q < ll.data.len() implies #[trigger] fin[d0(ll) + q] as int == ll.data[q] by {
        assert(fin[d0(ll) + q] == mid[d0(ll) + q]);
        assert(mid[d0(ll) + q] == old_blk[d0(ll) + q]);
    }
    assert forall|q: int| 0 <= q < ll.data.len() implies #[trigger] blk[d0(ll) + q] == ll.data[q] by {
        assert(fin[d0(ll) + q] as int == ll.data[q]);
    }
    assert(fin[B_UNSET as int] == mid[B_UNSET as int]);
    assert(fin[B_ZERO as int] == mid[B_ZERO as int]);
    if ll.skip.len() == 0 {
        assert forall|q: int| 0 <= q < ll.nslots implies #[trigger] blk[V0 + q] == unset_word() by {
            assert(fin[V0 + q] == u64::MAX);
        }
        assert forall|q: int| 0 <= q < ll.nregs implies #[trigger] blk[V0 + ll.nslots + q] == 0 by {
            assert(fin[V0 + ll.nslots + q] == 0);
        }
    }
    // BT-mark part 3: the mark's words unset (`btcall::bt_block0`).
    if ll.mark {
        assert(blk[crate::linear::native::btcall::blast(ll)] == unset_word());
        if ll.skip.len() == 0 {
            assert(blk[crate::linear::native::btcall::vmark(ll)] == unset_word());
        }
    }
    lemma_block0_intro(l, blk, at);
}

/// [`copy_match`] out of line, for [`native_attempt`]: the search inlines
/// [`LeanBuf::fill`] and [`copy_match`], and the VM's attempt loop that
/// [`native_attempt`] is inlined into keeps its calls of them out of line,
/// so its own code does not grow ([`credit`], some thirty instructions, it
/// inlines: a call of it cost a short attempt a few ns, #1907). And,
/// unless `bsk` (the program's `PCRE2_EXTRA_ALLOW_LOOKAROUND_BSK`),
/// `None` (the slots as they were) for a match whose start is before the
/// start offset `so` or past its end. Such a start comes from a `\K` inside
/// a lookaround: one a call reaches (BT-recurse-bsk), or, under the option,
/// one written there (without it, a compile error). Without the option the
/// VM's check of the match it is about to report (`Machine::check_start`)
/// answers `PCRE2_ERROR_BAD_BACKSLASH_K`, which the state model does not
/// take: the attempt bails and the VM answers it. Under the option the
/// check passes the match, so the attempt reports it, as the state model
/// does. The native searches never see one, as they run no program with a
/// lookaround ([`Bt::looks`]).
///
/// Inlined over [`copy_match_pair`], which is out of line: the pair comes
/// back in two registers, where an `Option<(usize, usize)>` returned out of
/// line came back through memory and stalled the caller's reload of it
/// (#2026).
#[inline(always)]
fn copy_match_cold(
    block: &Vec<u64>,
    slots: &mut Vec<Option<usize>>,
    l: &BtLayout,
    len: usize,
    so: usize,
    bsk: bool,
) -> (r: Option<(usize, usize)>)
    requires
        old(slots)@.len() == l.nslots,
        2 <= l.nslots,
        l.nslots + l.nregs + 1 <= crate::linear::native::btenc::MAX_VARS,
        block@.len() == d0(l.lay()) + l.lay().data.len(),
    ensures
        final(slots)@.len() == old(slots)@.len(),
        r is None ==> *final(slots) == *old(slots),
        r matches Some((start, end)) ==> copied(*l, u64s(block@), final(slots)@, start, end, len as int) && (!bsk
            ==> so <= start <= end),
        // #2302: the slots are the block's.
        r matches Some((start, end)) ==> block@.len() > V0 + l.nslots && final(slots)@ == block_slots(
            block@,
            l.nslots as int,
            start,
            end,
        ),
{
    let (start, end) = copy_match_pair(block, slots, l, len, so, bsk);
    if start == usize::MAX {
        None
    } else {
        Some((start, end))
    }
}

/// [`copy_match_cold`]'s work, out of line, its answer a pair:
/// `(usize::MAX, 0)` for `None` (the slots as they were). A start is at
/// most `len` ([`match_words`]); one of `usize::MAX` is refused here, so the
/// pair never stands for a match it cannot tell from `None`.
#[inline(never)]
fn copy_match_pair(
    block: &Vec<u64>,
    slots: &mut Vec<Option<usize>>,
    l: &BtLayout,
    len: usize,
    so: usize,
    bsk: bool,
) -> (r: (usize, usize))
    requires
        old(slots)@.len() == l.nslots,
        2 <= l.nslots,
        l.nslots + l.nregs + 1 <= crate::linear::native::btenc::MAX_VARS,
        block@.len() == d0(l.lay()) + l.lay().data.len(),
    ensures
        final(slots)@.len() == old(slots)@.len(),
        r.0 == usize::MAX ==> *final(slots) == *old(slots),
        r.0 != usize::MAX ==> copied(*l, u64s(block@), final(slots)@, r.0, r.1, len as int) && (!bsk ==> so
            <= r.0 <= r.1),
        r.0 != usize::MAX ==> block@.len() > V0 + l.nslots && final(slots)@ == block_slots(block@, l.nslots as int, r.0, r.1),
{
    let (start, end, words) = match match_words(block, l, len) {
        Some(m) => m,
        None => return (usize::MAX, 0),
    };
    if start == usize::MAX {
        return (usize::MAX, 0);
    }
    if !bsk && (start < so || start > end) {
        #[cfg(any(test, feature = "test-util"))]
        note_start_bail();
        return (usize::MAX, 0);
    }
    proof {
        assert(words@ =~= block_slots(block@, l.nslots as int, start, end));
    }
    write_slots(block, slots, start, end, words);
    (start, end)
}

/// [`copy_match_cold`]'s checks without its copy, for the plain route's
/// attempt that leaves a match's slots in the block ([`native_attempt_ov`],
/// #2302): the start and the end when every word is within `len` and,
/// unless `bsk`, the start is within the start offset `so` and the end
/// (the check behind BT-recurse-bsk's bail, [`copy_match_cold`]); the
/// slots, [`block_slots`] of the block, `copied` from it. The caller
/// writes the groups from the block (`driver::fill_ovector_block`).
#[inline(always)]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn match_checked(block: &Vec<u64>, l: &BtLayout, len: usize, so: usize, bsk: bool) -> (r: Option<(usize, usize)>)
    requires
        2 <= l.nslots,
        l.nslots + l.nregs + 1 <= crate::linear::native::btenc::MAX_VARS,
        block@.len() == d0(l.lay()) + l.lay().data.len(),
    ensures
        r matches Some((start, end)) ==> {
            &&& copied(*l, u64s(block@), block_slots(block@, l.nslots as int, start, end), start, end, len as int)
            &&& block@.len() > V0 + l.nslots
            &&& (!bsk ==> so <= start <= end)
        },
{
    let (start, end, words) = match match_words(block, l, len) {
        Some(m) => m,
        None => return None,
    };
    if start == usize::MAX {
        return None;
    }
    if !bsk && (start < so || start > end) {
        #[cfg(any(test, feature = "test-util"))]
        note_start_bail();
        return None;
    }
    proof {
        assert(words@ =~= block_slots(block@, l.nslots as int, start, end));
    }
    Some((start, end))
}

/// [`LeanBuf::fill`] for the attempt `input` within `bounds` with the plan
/// of the code `bid`: its start offset, its flags and its floor. A block
/// kept for the code since an earlier attempt or call gets only the
/// attempt's words (#1907). Out of line, as [`copy_match_cold`].
#[inline(never)]
fn fill_for<U>(
    block: &mut LeanBuf,
    plan: &BtPlan,
    bid: usize,
    input: &Input<'_, U>,
    bounds: &Bounds,
    k: u32,
    heap: usize,
) -> (r: bool)
    requires
        bid != 0,
        id_plan(bid) == *plan,
    ensures
        r ==> final(block).spec_block()[B_HI as int] == input.at as u64,
        r ==> bt_block0(plan.spec_lay(), u64s(final(block).spec_block()), input.at as int),
        r ==> final(block).spec_block().len() == d0(plan.spec_lay().lay()) + plan.spec_lay().lay().data.len(),
        r ==> lean_kept(*plan, final(block).spec_block()),
        r ==> words_hold(
            u64s(final(block).spec_block()),
            k as int,
            input.start_offset as int,
            input.flags.notempty,
            input.flags.notempty_atstart,
            input.flags.endanchored,
            input.flags.notbol,
            input.flags.noteol,
            bounds.floor as int,
        ),
{
    block.fill(
        plan,
        bid,
        input.at,
        input.at,
        input.start_offset,
        input.flags.notempty,
        input.flags.notempty_atstart,
        input.flags.endanchored,
        input.flags.notbol,
        input.flags.noteol,
        bounds.floor,
        k,
        heap,
    )
}

/// A capture slot's value after a native match with `start` and `end`
/// whose slot word `q` is `w`.
pub(crate) open spec fn slot_val(q: int, start: usize, end: usize, w: u64) -> Option<usize> {
    if q == 0 {
        Some(start)
    } else if q == 1 {
        Some(end)
    } else if w == u64::MAX {
        None
    } else {
        Some(w as usize)
    }
}

/// The `n` slots a native match with `start` and `end` leaves in the
/// block `blk`: each the [`slot_val`] of its word (#2302).
pub(crate) open spec fn block_slots(blk: Seq<u64>, n: int, start: usize, end: usize) -> Seq<Option<usize>> {
    Seq::new(n as nat, |q: int| slot_val(q, start, end, blk[V0 + q]))
}

/// The slots an attempt's answer `o` is of, the attempt leaving the state
/// `st` with `n` slots: with `nosl` (the plain route's attempt that leaves
/// a match's slots in the block, [`native_attempt_ov`]) a match's are
/// [`block_slots`] of the state's block; otherwise the state's slots
/// ([`attempt_in`]).
pub(crate) open spec fn answer_slots(nosl: bool, o: Outcome, st: MatchState, n: int) -> Seq<Option<usize>> {
    match o {
        Outcome::Match { start, end } => if nosl {
            block_slots(st.bt.block.spec_block(), n, start, end)
        } else {
            st.slots@
        },
        _ => st.slots@,
    }
}

/// What a match `o` of the plain route's attempt leaves in the state `st`
/// ([`native_attempt_ov`], #2302): a block that holds the words of the
/// `n` slots, whose [`block_slots`] are within `len`.
pub(crate) open spec fn block_answer(o: Outcome, st: MatchState, n: int, len: int) -> bool {
    o matches Outcome::Match { start, end } ==> {
        &&& st.bt.block.spec_block().len() > V0 + n
        &&& slots_within(block_slots(st.bt.block.spec_block(), n, start, end), len)
    }
}

/// The checks of a native match's words: its start and end when every
/// word is within `len`, and its slots as a ghost sequence of
/// [`slot_val`]s, `copied` from the block. [`copy_match`] and
/// [`native_search`] then write them into the state ([`write_slots`]); the
/// lean entry writes the groups from the block itself
/// (`driver::fill_ovector_block`).
#[allow(clippy::type_complexity)]
#[inline(always)]
fn match_words(block: &Vec<u64>, l: &BtLayout, len: usize) -> (r: Option<(usize, usize, Ghost<Seq<Option<usize>>>)>)
    requires
        2 <= l.nslots,
        l.nslots + l.nregs + 1 <= crate::linear::native::btenc::MAX_VARS,
        block@.len() == d0(l.lay()) + l.lay().data.len(),
    ensures
        r matches Some((start, end, slots)) ==> {
            &&& copied(*l, u64s(block@), slots@, start, end, len as int)
            &&& slots@.len() == l.nslots
            &&& block@.len() > V0 + l.nslots
            &&& forall|q: int| 0 <= q < l.nslots ==> #[trigger] slots@[q] == slot_val(q, start, end, block@[V0 + q])
        },
{
    let ghost ll = l.lay();
    let nslots = l.nslots as usize;
    let vs = V0 as usize + nslots + l.nregs as usize;
    let start_w = block[vs];
    let end_w = block[B_END as usize];
    if start_w > len as u64 || end_w > len as u64 {
        return None;
    }
    let mut j = 2;
    while j < nslots
        invariant
            block@.len() == d0(ll) + ll.data.len(),
            nslots == l.nslots,
            nslots <= crate::linear::native::btenc::MAX_VARS,
            V0 + nslots < block@.len(),
            2 <= j <= nslots,
            forall|q: int| 2 <= q < j ==> (#[trigger] block@[V0 + q] == u64::MAX || block@[V0 + q] <= len as u64),
        decreases nslots - j,
    {
        let w = block[V0 as usize + j];
        if w != u64::MAX && w > len as u64 {
            return None;
        }
        j += 1;
    }
    let start = start_w as usize;
    let end = end_w as usize;
    let ghost slots = Seq::new(nslots as nat, |q: int| slot_val(q, start, end, block@[V0 + q]));
    proof {
        let blk = u64s(block@);
        let f = bt_found(ll, blk);
        assert(vs == super::super::linear::native::btcall::vstart(ll));
        assert(f.0 == start as int);
        assert(f.1 == end as int);
        assert(slots_c(slots) =~= f.2.update(0, Some(start as int)).update(1, Some(end as int))) by {
            assert forall|q: int| 0 <= q < nslots implies #[trigger] slots_c(slots)[q] == f.2.update(0, Some(start as int)).update(
                1,
                Some(end as int),
            )[q] by {
                assert(slots[q] == slot_val(q, start, end, block@[V0 + q]));
                if q >= 2 {
                    assert(blk[V0 + q] == block@[V0 + q] as int);
                }
            }
        }
        assert(slots_within(slots, len as int)) by {
            assert forall|q: int| 0 <= q < slots.len() implies #[trigger] slot_within(slots[q], len as int) by {
                assert(slots[q] == slot_val(q, start, end, block@[V0 + q]));
            }
        }
    }
    Some((start, end, Ghost(slots)))
}

/// What a native match's block says of the slots it leaves: the start and
/// the end the block reports ([`bt_found`]), and the slots as the state
/// model holds them, the found slots with group 0's pair written over
/// them (`attempt_ran_c`'s), each within `len`.
pub(crate) open spec fn copied(l: BtLayout, blk: Seq<int>, slots: Seq<Option<usize>>, start: usize, end: usize, len: int) -> bool {
    let f = bt_found(l.lay(), blk);
    &&& f.0 == start as int
    &&& f.1 == end as int
    &&& slots_c(slots) == f.2.update(0, Some(start as int)).update(1, Some(end as int))
    &&& slots_within(slots, len)
}

/// Copies a native match's start, end and slots from `block` into
/// `slots`: the start and the end when every one is within `len`, `None`
/// (the slots as they were) otherwise. [`match_words`]'s checks, then
/// [`write_slots`].
#[inline(always)]
fn copy_match(block: &Vec<u64>, slots: &mut Vec<Option<usize>>, l: &BtLayout, len: usize) -> (r: Option<(usize, usize)>)
    requires
        old(slots)@.len() == l.nslots,
        2 <= l.nslots,
        l.nslots + l.nregs + 1 <= crate::linear::native::btenc::MAX_VARS,
        block@.len() == d0(l.lay()) + l.lay().data.len(),
    ensures
        final(slots)@.len() == old(slots)@.len(),
        r is None ==> *final(slots) == *old(slots),
        r matches Some((start, end)) ==> copied(*l, u64s(block@), final(slots)@, start, end, len as int),
{
    let (start, end, words) = match match_words(block, l, len) {
        Some(m) => m,
        None => return None,
    };
    write_slots(block, slots, start, end, words);
    Some((start, end))
}

/// Writes a native match's slots into `slots`: each the [`slot_val`] of
/// its word in `block`, as [`match_words`] gave them (`words`).
#[allow(unused_variables)]
#[inline(always)]
fn write_slots(block: &Vec<u64>, slots: &mut Vec<Option<usize>>, start: usize, end: usize, Ghost(words): Ghost<Seq<Option<usize>>>)
    requires
        old(slots)@.len() == words.len(),
        block@.len() > V0 + words.len(),
        forall|q: int| 0 <= q < words.len() ==> #[trigger] words[q] == slot_val(q, start, end, block@[V0 + q]),
    ensures
        final(slots)@ == words,
{
    let nslots = slots.len();
    // Read only by the invariant: the block's length as a `usize` bounds
    // `V0 + j`.
    let blen = block.len();
    let mut j = 0;
    while j < nslots
        invariant
            slots@.len() == nslots,
            nslots == words.len(),
            blen == block@.len(),
            V0 + nslots < block@.len(),
            j <= nslots,
            forall|q: int| 0 <= q < nslots ==> #[trigger] words[q] == slot_val(q, start, end, block@[V0 + q]),
            forall|q: int| 0 <= q < j ==> #[trigger] slots@[q] == words[q],
        decreases nslots - j,
    {
        let w = block[V0 as usize + j];
        let x = if j == 0 {
            Some(start)
        } else if j == 1 {
            Some(end)
        } else if w == u64::MAX {
            None
        } else {
            Some(w as usize)
        };
        budget::set_copy(slots, j, x);
        j += 1;
    }
    proof {
        assert(slots@ =~= words);
    }
}

/// The programs the code answers for over `vm_run_c` have no verb
/// (BT-verbs: `btcall::bt_searched` states their answers so).
pub(crate) proof fn lemma_no_verb_of<U>(p: Program<U>)
    requires
        specified_c(p) || specified_cl(p) || specified_cg(p),
    ensures
        crate::vm::spec::no_verb(p),
        plain(p),
        super::spec::no_nl(p),
        crate::vm::spec_nl::plain_nl(p),
{
    if specified_c(p) {
        crate::vm::spec::lemma_specified_c_cl(p);
    }
    if specified_cl(p) {
        crate::vm::spec::lemma_specified_cl_cg(p);
    }
    crate::vm::spec::lemma_specified_cg_no_verb(p);
    crate::vm::spec::lemma_specified_cg_cv(p);
    crate::vm::spec::lemma_specified_cg_no_nl(p);
    crate::vm::spec_nl::lemma_nl_free(p);
    // BT-callout-nop: nor a callout point.
    crate::vm::spec::lemma_specified_cg_no_co(p);
    crate::vm::spec_nl::lemma_co_free(p);
    // BT-R-rep-utf: nor a repeat of the view's `NlWide`.
    crate::vm::nlrep::lemma_specified_cg_nlw_free(p);
}

/// What a native status `s` with the block `blk` says of the attempt, a
/// search whose last start is its own (`bt_searched` at the attempt's
/// view, `start_view(input, bounds, 0)`, which the block `blk0`
/// describes): the state model's run ends within the credit `k`, with no
/// match for 0 and with the block's match for 1; and the VM's limits never
/// stop it, the credit having [`exec_room`].
proof fn lemma_native_answer<U: CodeUnit>(
    p: Program<U>,
    input: Input<'_, U>,
    bounds: Bounds,
    b0: Budget,
    k: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
    l: BtLayout,
)
    requires
        specified_c(p) || specified_cl(p) || specified_cg(p),
        bt_searched(p, input.subject@, input.at as int, blk0, s, blk, l),
        // No mark-setting verb: such a program's answer is
        // [`lemma_native_answer_cm`]'s ([`attempt_mark`]'s route).
        !crate::linear::native::btskipn::mk(p),
        p.utf ==> ascii_tail(input.subject@, input.at as int) || l.lay().bail,
        s == 0 || s == 1,
        bounds_fit(&input, &bounds),
        bounds.end matches Some(e) ==> e as int == input.subject@.len(),
        blk0.len() > B_HI,
        blk0[B_HI as int] == input.at as int,
        words_hold(
            blk0,
            k,
            input.start_offset as int,
            input.flags.notempty,
            input.flags.notempty_atstart,
            input.flags.endanchored,
            input.flags.notbol,
            input.flags.noteol,
            bounds.floor as int,
        ),
        exec_room(p, b0, k),
    ensures
        no_limit(p, input, bounds, b0),
        s == 0 ==> exists|n: nat|
            #[trigger] vm_run_c(p, start_view(input, bounds, 0), start_config(p, input.at as int), Seq::<ChoiceC>::empty(), n)
                == Some(None::<Found>),
        s == 1 ==> exists|n: nat|
            #[trigger] vm_run_c(p, start_view(input, bounds, 0), start_config(p, input.at as int), Seq::<ChoiceC>::empty(), n)
                == Some(Some(bt_found(l.lay(), blk))),
{
    reveal(words_hold);
    reveal(ascii_tail);
    let v = start_view(input, bounds, 0);
    let c0 = start_config(p, input.at as int);
    let end: int = match bounds.end {
        Some(e) => e as int,
        None => input.subject@.len() as int,
    };
    assert(end == input.subject@.len());
    assert(v.s =~= input.subject@);
    assert(view_fits(v, input.subject@, blk0));
    lemma_no_verb_of(p);
    lemma_bt_searched_at(p, input.subject@, input.at as int, blk0, s, blk, l, v);
    if s == 0 {
        assert(fails_c(p, v, input.at as int, k));
        let n = choose|n: nat| n <= blk0[B_CALLS as int] && #[trigger] vm_run_c(p, v, c0, Seq::<ChoiceC>::empty(), n) == Some(None::<Found>);
        lemma_no_limit(p, input, bounds, b0, n, k);
    } else {
        assert(blk[B_AT as int] == input.at as int);
        assert(finds_c(p, v, input.at as int, k, bt_found(l.lay(), blk)));
        let n = choose|n: nat|
            n <= blk0[B_CALLS as int] && #[trigger] vm_run_c(p, v, c0, Seq::<ChoiceC>::empty(), n) == Some(Some(bt_found(l.lay(), blk)));
        lemma_no_limit(p, input, bounds, b0, n, k);
    }
}

/// The program is one the native code's `vm_run_c` statements speak to
/// ([`specified_c`], [`specified_cl`] or [`specified_cg`]); the others the
/// code takes (verbs, caseless backreferences) answer through
/// `vm_run_cv` ([`specified_cv`]).
pub(crate) open spec fn bt_sc<U>(p: Program<U>) -> bool {
    specified_c(p) || specified_cl(p) || specified_cg(p)
}

/// [`lemma_native_answer`] for a program with no verb that is none of
/// [`bt_sc`]'s (a caseless backreference's, BT-ref-i, BT-ref-iU), over
/// `vm_run_cv`, which is `vm_run_c` without a verb, a conditional group,
/// a counted group's test, an empty-iteration check or a recursion's
/// instruction (`spec::lemma_run_cv_c`, `no_cond`, `no_count`,
/// `no_recurse`): status 0 is no match, status 1 the match the block
/// reports, within the credit `k`, so that the VM's limits never stop
/// that run ([`no_limit_cv`]). A UTF program's code has the bail class
/// here (`native_attempt`).
proof fn lemma_native_answer_r<U: CodeUnit>(
    p: Program<U>,
    input: Input<'_, U>,
    bounds: Bounds,
    b0: Budget,
    k: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
    l: BtLayout,
)
    requires
        crate::vm::spec_nl::plain_nl(p),
        no_recurse(p),
        super::spec::no_look_c(p),
        super::spec::no_accept(p),
        p.utf ==> ascii_tail(input.subject@, input.at as int) || l.lay().bail,
        bt_searched(p, input.subject@, input.at as int, blk0, s, blk, l),
        // No mark-setting verb: such a program's answer is
        // [`lemma_native_answer_cm`]'s ([`attempt_mark`]'s route).
        !crate::linear::native::btskipn::mk(p),
        s == 0 || s == 1,
        bounds_fit(&input, &bounds),
        bounds.end matches Some(e) ==> e as int == input.subject@.len(),
        blk0.len() > B_HI,
        blk0[B_HI as int] == input.at as int,
        words_hold(
            blk0,
            k,
            input.start_offset as int,
            input.flags.notempty,
            input.flags.notempty_atstart,
            input.flags.endanchored,
            input.flags.notbol,
            input.flags.noteol,
            bounds.floor as int,
        ),
        exec_room(p, b0, k),
    ensures
        no_limit_cv(p, input, bounds, b0),
        s == 0 ==> exists|n: nat|
            #[trigger] vm_run_cv(p, start_view(input, bounds, 0), start_config(p, input.at as int), Seq::<ChoiceC>::empty(), n)
                == Some(Ended::NoMatch),
        s == 1 ==> exists|n: nat|
            #[trigger] vm_run_cv(p, start_view(input, bounds, 0), start_config(p, input.at as int), Seq::<ChoiceC>::empty(), n)
                == Some(Ended::Match(bt_found(l.lay(), blk))),
{
    reveal(words_hold);
    reveal(ascii_tail);
    let v = start_view(input, bounds, 0);
    let c0 = start_config(p, input.at as int);
    let e = Seq::<ChoiceC>::empty();
    assert(v.s =~= input.subject@);
    assert(view_fits(v, input.subject@, blk0));
    lemma_bt_searched_at(p, input.subject@, input.at as int, blk0, s, blk, l, v);
    assert(super::spec::no_verb_stack(e));
    if s == 0 {
        assert(fails_c(p, v, input.at as int, blk0[B_CALLS as int]));
        let n = choose|n: nat| n <= blk0[B_CALLS as int] && #[trigger] vm_run_c(p, v, c0, e, n) == Some(None::<Found>);
        super::spec::lemma_run_cv_c(p, v, c0, e, n);
        assert(vm_run_cv(p, v, c0, e, n) == Some(Ended::NoMatch));
        lemma_no_limit_cv(p, input, bounds, b0, n, k);
    } else {
        assert(blk[B_AT as int] == input.at as int);
        assert(finds_c(p, v, input.at as int, blk0[B_CALLS as int], bt_found(l.lay(), blk)));
        let n = choose|n: nat|
            n <= blk0[B_CALLS as int] && #[trigger] vm_run_c(p, v, c0, e, n) == Some(Some(bt_found(l.lay(), blk)));
        super::spec::lemma_run_cv_c(p, v, c0, e, n);
        assert(vm_run_cv(p, v, c0, e, n) == Some(Ended::Match(bt_found(l.lay(), blk))));
        lemma_no_limit_cv(p, input, bounds, b0, n, k);
    }
}

/// Whether a bail with status `s` asks for a larger frame region: the
/// generic bail (2) may be the region filling up, but the bail class's
/// (3) is the code reading a unit at or above 0x80, which no region size
/// changes, so it keeps the region as it is.
fn regrow_on(s: usize) -> (r: bool)
    ensures
        r == (s == 2),
{
    s == 2
}

/// The frame region `frames`, of `fw`-word frames, after a bail with status
/// `s`: with fewer frames than the credit `k` and room to grow, the
/// generic bail ([`regrow_on`]) gives the next search a region sixteen
/// times as large (64 KiB, 1 MiB, then [`frames_most`]: two bailing calls,
/// not four, #2262), but no larger than the first multiple of
/// `FRAMES_FIRST` words past the credit's `k` frames (#2272); any other
/// status, the bail class's 3 among them, keeps it as it is.
/// `native_attempt`, `search_run` and the lean entry's `lean_run` call it,
/// behind [`regrow_on`], on the generic bail. Cold and out of line, with
/// the gate at the call: the refill inlined cost the match path about one
/// instruction a call (kbar, poss), and a call on every bail 2 to 14
/// (status, ufall).
#[cold]
#[inline(never)]
fn regrow_after(frames: &mut Vec<u64>, s: usize, fw: usize, k: u32)
    requires
        1 <= fw,
    ensures
        s != 2 ==> final(frames)@ == old(frames)@,
{
    let n = frames.len();
    let most = frames_most(fw);
    if regrow_on(s) && n < most && n / fw < k as usize {
        let cap = if n * 16 > most {
            most
        } else {
            n * 16
        };
        // No more than the first multiple of FRAMES_FIRST past the
        // credit's `k` frames: the code bails at the credit, so a region
        // past it is memory a heap-limited caller cannot use (#2272).
        let to = if k as usize > cap / fw {
            cap
        } else {
            proof {
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod(cap as int, fw as int);
                assert((k as int) * (fw as int) <= cap) by (nonlinear_arith)
                    requires
                        k as int <= cap as int / fw as int,
                        cap as int == fw as int * (cap as int / fw as int) + cap as int % fw as int,
                        0 <= cap as int % fw as int,
                        1 <= fw,
                ;
            }
            let used = k as usize * fw;
            let up = used - used % FRAMES_FIRST + FRAMES_FIRST;
            if up > cap {
                cap
            } else {
                up
            }
        };
        let _ = budget::refill(frames, to, 0u64);
        #[cfg(any(test, feature = "test-util"))]
        note_region(frames.len());
    }
}

/// [`frames_most`]'s value.
spec fn frames_most_spec(fw: usize) -> int {
    if fw > 20 {
        FRAMES_MOST_VARS as int
    } else {
        FRAMES_MOST as int
    }
}

/// Counts a native run of a program with frames of `fw` words, `s` its
/// status and `n` the frame region's words after it: for frames of more
/// than 20 words (more than 16 variables, BT-vars), the run is deep when
/// it bailed with the generic status (2) on a region already at its
/// largest ([`frames_most`]), which then reruns on the VM. As
/// [`note_wide`] (whose window [`wide_profile`] keeps), the last run of a
/// window of 64 turns the code off for the program when more than one in
/// eight were deep (#1739): each such call pays the native run and the
/// VM's. Frames of 20 words or fewer are main's, which it leaves. True
/// when this run turned the code off, as [`note_wide`]'s (#1964). It only
/// picks a path. Main's frames leave at the inlined test, so a call
/// with many starts pays no call per run for them (#2302 cut E); the
/// profile itself is [`note_deep_slow`], out of line.
#[inline(always)]
fn note_deep<U: CodeUnit>(prog: &VerifiedProgram<U>, fw: usize, s: usize, n: usize) -> bool {
    if fw <= 20 {
        return false;
    }
    note_deep_slow(prog, fw, s, n)
}

/// [`note_deep`]'s profile for frames of more than 20 words, kept out of
/// line and cold so that the inlined test stays small (#2302 cut E).
#[inline(never)]
#[cold]
fn note_deep_slow<U: CodeUnit>(prog: &VerifiedProgram<U>, fw: usize, s: usize, n: usize) -> bool {
    let cell = prog.bt_cell();
    let w = cell.deep.load(Ordering::Relaxed);
    if let Some(next) = wide_profile(w, s == 2 && n >= frames_most(fw), WIDE_ATTEMPTS, 8) {
        cell.deep.store(next, Ordering::Relaxed);
        if next & LEAN_OFF != 0 {
            cell.off.store(true, Ordering::Relaxed);
            cell.ready.store(false, Ordering::Relaxed);
            return true;
        }
    }
    false
}

/// The share past which a window of [`WIDE_ATTEMPTS`] runs of a
/// `(*SKIP:NAME)` program turns its code off ([`note_skip`]): more than
/// one in two bailed.
const SKIP_SHARE: u32 = 2;

/// Counts a native run of a mark program ([`attempt_mark`]) with a
/// `(*SKIP:NAME)` (#2246), `bailed` when it bailed with the generic status
/// (2): a search that finds no mark of its name bails so (BT-skipname), as
/// does a full frame region, and the VM runs the attempt again (JS8). As
/// [`note_deep`], the last run of a window of [`WIDE_ATTEMPTS`] turns the
/// code off for the program when more than one in [`SKIP_SHARE`] bailed:
/// each such run costs the native run and the VM's. Another program's
/// profile is decided when its code is made ([`bt_ask`]), so its runs
/// pay one load and branch. True when this run turned the code off, as
/// [`note_wide`]'s (#1964). It only picks a path.
#[inline(always)]
fn note_skip<U: CodeUnit>(prog: &VerifiedProgram<U>, bailed: bool) -> bool {
    let cell = prog.bt_cell();
    let w = cell.skip.load(Ordering::Relaxed);
    if w & LEAN_DECIDED != 0 {
        return false;
    }
    if let Some(next) = wide_profile(w, bailed, WIDE_ATTEMPTS, SKIP_SHARE) {
        cell.skip.store(next, Ordering::Relaxed);
        if next & LEAN_OFF != 0 {
            cell.off.store(true, Ordering::Relaxed);
            cell.ready.store(false, Ordering::Relaxed);
            return true;
        }
    }
    false
}

/// Whether the layout `l` has a skip that rejects the unit of `window` at
/// `at` (its class one the skip does not take, `BtLayout::skip`). Any
/// answer is sound: [`native_attempt`] only declines on it.
// Verus specifies `len`, not `is_empty`.
#[allow(clippy::len_zero)]
fn skip_rejects(l: &BtLayout, window: &[u8], at: usize) -> bool {
    if l.skip.len() == 0 || at >= window.len() {
        return false;
    }
    let u = window[at] as usize;
    if u >= l.cls.len() {
        return false;
    }
    let c = l.cls[u] as usize;
    c < l.skip.len() && !l.skip[c]
}

/// What the route of a program with a mark-setting verb needs of it and
/// its plan (BT-mark part 3, [`attempt_mark`]): no non-atomic lookaround
/// and no `(*ACCEPT)` (`exec::lemma_attempt_ran_cm_wt`), no `(*SKIP:NAME)`
/// or (BT-skipname) one whose move the map gives in a program with no
/// lookaround or recursion (`spec_csm::sk_csm`; a `(*MARK:NAME)` beside
/// recursion, BT-mark-rec #2328, has none),
/// and a layout with the mark's words whose context map gives the
/// mark-setting verbs' moves (`spec_csm::ctx_marks`; both for
/// `btcall::mark_searched`).
pub(crate) open spec fn mark_route<U>(p: Program<U>, plan: BtPlan) -> bool {
    &&& super::spec_napl::no_napl(p)
    &&& super::spec::no_accept(p)
    &&& crate::vm::spec_csm::sk_csm(p, plan.spec_lay().lay().ctx)
    &&& plan.spec_lay().lay().mark
    &&& crate::vm::spec_csm::ctx_marks(p, plan.spec_lay().lay().ctx)
}

/// The attempt at `input.at`, answered by the program's native code when
/// this call takes native attempts and the code answers (docs/jit.md
/// section 3.1). `state` is the one `prepare` left and `budget` the one
/// handed to `exec_inner` (`b0`) with the attempt's match call charged;
/// `fixed` is `fixed_heap`'s.
///
/// - `None`: only the native buffers changed, and the VM runs the attempt;
///   so for a match whose start the VM's check refuses ([`copy_match_cold`]).
/// - `Some(o)`: a match or no match, the slots copied into the state: the
///   state model's answer ([`attempt_ran_c`]), within the subject, and one
///   the VM's limits never stop ([`no_limit`]), for a program
///   [`bt_covered`] covers with no verb.
/// - For a program with an unnamed verb (BT-verbs), `Some(o)` is a match,
///   no match or a verb's outcome (`Commit`, `Prune`, `Skip { to }`) the
///   code's status 0 carries ([`verb_outcome`]): the state model's answer
///   with verbs ([`attempt_ran_cv`]), and one the VM's limits never stop
///   ([`no_limit_cv`]). So is a match or no match for a program with a
///   caseless backreference and no verb (BT-ref-i), outside [`bt_sc`].
/// - For a program with a mark-setting verb (BT-mark part 3), `Some(o)` is
///   [`attempt_mark`]'s: the state model's answer with marks
///   ([`attempt_ran_cm`], from the call's last mark `nomatch_mark`), with
///   the marks copied into the state too. Only such a program's answer
///   changes the state's marks.
///
/// [`native_attempt`] (the VM's attempt without memoization) and
/// [`native_memo`] (a memoizing program's attempt while memoization warms
/// up, BT-memo) are its instances with the slot copy;
/// [`native_attempt_ov`] (the plain route's attempt, #2302) is the one
/// with `NOSL`, whose match leaves the state's slots as they were and its
/// slots in the block ([`answer_slots`], [`block_answer`]), for the driver
/// to write from there. With `MEMO` the credit is also at
/// most [`memo_grant`]'s cap for the attempt (`first`: the driver call's
/// first attempt), and a generic bail (status 2) under a credit that cap
/// lowered turns the call's native attempts off (`state.bt.on`), and a
/// program with a mark-setting verb's attempt is the VM's.
#[verifier::spinoff_prover]
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn attempt_in<U: CodeUnit, const MEMO: bool, const NOSL: bool>(
    prog: &VerifiedProgram<U>,
    input: &Input<'_, U>,
    bounds: &Bounds,
    state: &mut MatchState,
    budget: &Budget,
    fixed: usize,
    first: bool,
    Ghost(b0): Ghost<Budget>,
) -> (r: Option<Outcome>)
    requires
        bounds_fit(input, bounds),
        start_sized(old(state), prog.program(), input.at as int),
        attempt_unset(old(state), input),
        budget.same_limits(&b0),
        budget.spec_match_calls() == b0.spec_match_calls() + 1,
        fixed_bytes(prog.program()) <= fixed,
    ensures
        r is None ==> *final(state) == (MatchState { bt: final(state).bt, ..*old(state) }),
        r matches Some(o) ==> {
            &&& *final(state) == (MatchState {
                bt: final(state).bt,
                slots: final(state).slots,
                mark: final(state).mark,
                nomatch_mark: final(state).nomatch_mark,
                ..*old(state)
            })
            &&& !crate::linear::native::btskipn::mk(prog.program()) ==> final(state).mark == old(state).mark && final(state).nomatch_mark
                == old(state).nomatch_mark
            &&& MEMO ==> !crate::linear::native::btskipn::mk(prog.program())
            &&& bounds.partial == PartialMode::Off
            &&& !specified(prog.program())
            &&& slots_within(final(state).slots@, input.subject@.len() as int)
            &&& bt_sc(prog.program()) ==> {
                &&& (o is Match || o is NoMatch)
                &&& attempt_ran_c(
                    prog.program(),
                    *input,
                    *bounds,
                    o,
                    answer_slots(NOSL, o, *final(state), old(state).slots@.len() as int),
                )
                &&& no_limit(prog.program(), *input, *bounds, b0)
            }
            &&& !bt_sc(prog.program()) && !crate::linear::native::btskipn::mk(prog.program()) ==> {
                &&& specified_cv(prog.program())
                &&& attempt_ran_cv(
                    prog.program(),
                    *input,
                    *bounds,
                    o,
                    answer_slots(NOSL, o, *final(state), old(state).slots@.len() as int),
                )
                &&& no_limit_cv(prog.program(), *input, *bounds, b0)
            }
            &&& crate::linear::native::btskipn::mk(prog.program()) ==> marks_answered(prog.program(), *input, *bounds, old(state).nomatch_mark, o, *final(state))
            &&& old(state).no_rerun ==> crate::linear::native::btskipn::skips_named_marks(prog.program())
            // #2302: with `NOSL`, a match's slots are left in the block.
            &&& NOSL ==> block_answer(o, *final(state), old(state).slots@.len() as int, input.subject@.len() as int)
            &&& NOSL && !crate::linear::native::btskipn::mk(prog.program()) ==> final(state).slots == old(state).slots
        },
{
    hide(attempt_ran_c);
    hide(attempt_ran_cv);
    // The layout's words (`nv`, `d0`, `vstart`, with BT-mark's term) are
    // the plan's lemmas', not this body's.
    hide(crate::linear::native::btcall::nv);
    hide(crate::linear::native::btcall::d0);
    hide(crate::linear::native::btcall::vstart);
    hide(lean_kept);
    if !state.bt.on || bounds.partial != PartialMode::Off {
        return None;
    }
    let len = input.subject.len();
    match bounds.end {
        Some(e) if e != len => return None,
        _ => {},
    }
    let b = match bt_of(prog) {
        Some(b) => b,
        None => return None,
    };
    // BT-stateless (#2196): a specified program's attempts are the VM's.
    if b.stateless() {
        return None;
    }
    // BT-skipname-ign (#2275, #2295): so is an attempt upstream never
    // re-runs (`no_rerun`) of code with an ignore template, whose search
    // that finds no mark ends it with no match (`verbs::skip_name`).
    if state.no_rerun && b.skipn() {
        return None;
    }
    let window = match U::as_bytes(input.subject) {
        Some(w) => w,
        None => return None,
    };
    // A UTF program's code answers as the VM only over units below 0x80
    // (BT-U). With the bail class it checks that itself, bailing (status
    // 3) at the first unit at or above 0x80 it reads, and the VM takes that
    // attempt. Without it, `search_may_of` would have to check the rest of
    // the subject at every start, so those attempts are the VM's.
    if prog.as_program().utf && !b.plan().lay().bail {
        return None;
    }
    // A route, not a proof (#1727): a UTF program with a condition or a
    // counted group (BT-u-cv, `b.verbs()`) at a start whose unit is at or
    // above 0x80 would bail at once and the VM run the attempt again, so
    // the VM takes it, as before BT-u-cv, and the profile counts it
    // ([`note_wide`]); an attempt the code runs is counted after the run,
    // wide when it bailed, and so is a run of a UTF program of the plain
    // route that takes no native search (#1945), whose bail is past its
    // start, from a bail on ([`wide_counting`]). Either answer is sound: `None` leaves the
    // attempt to the VM. When the profile turns the code off, the rest of
    // the call's attempts are the VM's too (`state.bt.on`, #1964): the
    // cell's flag is read only once per call ([`bt_ask`]). Code built from
    // the wide view's copy (`BtPlan::emit_view`, BT-refu-wide-cv, #1924)
    // decodes wide characters rather than bail at them, so it runs at such
    // a start.
    let utf = prog.as_program().utf;
    let cv_utf = utf && b.verbs() && !b.plan().view();
    if cv_utf && input.at < window.len() && window[input.at] >= 0x80 {
        if note_wide(prog, true, true) {
            state.bt.on = false;
        }
        return None;
    }
    let plan = b.plan();
    // BT-scs: code that narrows the view answers with `NOTEOL` off
    // (`btcall::scs_call`); the VM takes the other attempts (JS8).
    if input.flags.noteol && plan.lay().scs {
        return None;
    }
    b.lemma_inv();
    plan.lemma_sizes();
    // With a skip, the entry's stub scans from the call's start to the
    // next unit the skip takes, bounded by the window's end and not by the
    // attempt's one start (`btsim::stub_insns`): at a unit the skip
    // rejects, the attempt is the VM's, which fails its first unit test.
    if skip_rejects(plan.lay(), window, input.at) {
        return None;
    }
    let full = match credit(prog.as_program(), budget, fixed, Ghost(b0)) {
        Some(k) => k,
        None => return None,
    };
    // BT-memo: a memoizing program's attempt gets at most its cap.
    let k = if MEMO {
        memo_grant(full, first, prog.as_program().insts.len())
    } else {
        full
    };
    // The code's skip from the call's start counts on the credit covering
    // more calls than the program has instructions (`btcall::calls_ok`).
    if (k as usize) <= plan.lay().heads.len() {
        return None;
    }
    proof {
        lemma_room_le(prog.program(), b0, k as int, full as int);
    }
    let limit = budget.heap_limit_bytes();
    let heap = limit.saturating_sub(fixed);
    if !fill_for(&mut state.bt.block, plan, b.id(), input, bounds, k, heap) {
        return None;
    }
    proof {
        reveal(words_hold);
        assert(calls_ok(plan.spec_lay(), u64s(state.bt.block.spec_block())));
    }
    // BT-mark part 3: a program with a mark-setting verb runs its code with
    // the call's marks ([`attempt_mark`]); a memoizing one's attempt is
    // the VM's ([`native_memo`]).
    if b.marks() {
        if MEMO {
            return None;
        }
        proof {
            // BT-verbs-mu: a UTF program's code has the bail class (above).
            assert(utf ==> plan.spec_lay().lay().bail);
            // None of `bt_sc`'s: each is `specified_cv`'s, which has no
            // mark-setting verb.
            let p = prog.program();
            if specified_c(p) {
                super::spec::lemma_specified_c_cl(p);
            }
            if specified_cl(p) {
                super::spec::lemma_specified_cl_cg(p);
            }
            if specified_cg(p) {
                super::spec::lemma_specified_cg_cv(p);
            }
            if bt_sc(p) {
                super::spec::lemma_specified_cv_no_mark(p);
                // BT-skipname-nomark (#2310): nor a `(*SKIP:NAME)`.
                crate::linear::native::btskipn::lemma_specified_cv_no_skip(p);
            }
            assert(!bt_sc(p));
        }
        return attempt_mark(prog, input, bounds, state, b, plan, window, len, k, Ghost(b0));
    }
    attempt_run::<U, MEMO, NOSL>(prog, input, bounds, state, b, plan, window, len, utf, cv_utf, k, full, Ghost(b0))
}

/// A native answer `o` of a program with a mark-setting verb (BT-mark
/// part 3), leaving the state `st`: the program is one the run with marks
/// admits, outside UTF mode or in it with no lookaround (BT-verbs-mu,
/// `btutf_mark::cm_ok`), with no non-atomic lookaround and no
/// `(*ACCEPT)` (`exec::lemma_attempt_ran_cm_wt`'s premises), and `o` the
/// run with marks' answer from the call's last mark `last0`
/// ([`attempt_ran_cm`]), with the state's slots and marks.
pub(crate) open spec fn marks_answered<U: CodeUnit>(
    p: Program<U>,
    input: Input<'_, U>,
    bounds: Bounds,
    last0: Option<u32>,
    o: Outcome,
    st: MatchState,
) -> bool {
    &&& super::spec_skw::sk_wt(p)
    &&& (p.utf ==> crate::linear::native::btutf_mark::cm_ok(p))
    &&& super::spec_napl::no_napl(p)
    &&& super::spec::no_accept(p)
    &&& attempt_ran_cm(p, input, bounds, super::spec::enc(last0), o, st.slots@, st.mark, st.nomatch_mark)
}

/// [`attempt_in`] for a program with a mark-setting verb (BT-mark part
/// 3), from its block filled for the attempt with the credit `k`: the
/// call's last mark (`state.nomatch_mark`) into `B_LAST`
/// ([`LeanBuf::set_last`]), the run, and then the match's mark and the
/// call's last mark copied out (`btcall::mark_words`; a word that is no
/// mark's is a bail). A UTF program's (BT-verbs-mu) code has the bail
/// class, and its runs are counted as [`attempt_run`] counts a
/// `cv_utf` one's ([`note_wide`]), wide when they bailed (status 3).
/// Out of line: it carries the mark arm's proof
/// ([`lemma_native_answer_cm`]), and only a mark program's attempt takes
/// it.
#[verifier::spinoff_prover]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn attempt_mark<U: CodeUnit>(
    prog: &VerifiedProgram<U>,
    input: &Input<'_, U>,
    bounds: &Bounds,
    state: &mut MatchState,
    b: &Bt<U>,
    plan: &BtPlan,
    window: &[u8],
    len: usize,
    k: u32,
    Ghost(b0): Ghost<Budget>,
) -> (r: Option<Outcome>)
    requires
        b.spec_prog() == prog.program(),
        *plan == b.spec_plan(),
        len == input.subject@.len(),
        crate::linear::native::btskipn::mk(prog.program()),
        super::spec_skw::sk_wt(prog.program()),
        prog.program().utf ==> plan.spec_lay().lay().bail && crate::linear::native::btutf_mark::mark_u(prog.program()),
        mark_route(prog.program(), *plan),
        !specified(prog.program()),
        plan.spec_lay().nslots as int == spec_slot_count(prog.program().captures),
        plan.spec_lay().nregs == prog.program().regs,
        bounds_fit(input, bounds),
        bounds.partial == PartialMode::Off,
        bounds.end matches Some(e) ==> e == input.subject@.len(),
        start_sized(old(state), prog.program(), input.at as int),
        attempt_unset(old(state), input),
        window@.len() == input.subject@.len(),
        forall|i: int| 0 <= i < input.subject@.len() ==> window@[i] as u32 == #[trigger] input.subject@[i].spec_value(),
        input.at <= window@.len(),
        exec_room(prog.program(), b0, k as int),
        old(state).bt.block.spec_block()[B_HI as int] == input.at as u64,
        bt_block0(b.spec_plan().spec_lay(), u64s(old(state).bt.block.spec_block()), input.at as int),
        old(state).bt.block.spec_block().len() == d0(b.spec_plan().spec_lay().lay()) + b.spec_plan().spec_lay().lay().data.len(),
        lean_kept(b.spec_plan(), old(state).bt.block.spec_block()),
        words_hold(
            u64s(old(state).bt.block.spec_block()),
            k as int,
            input.start_offset as int,
            input.flags.notempty,
            input.flags.notempty_atstart,
            input.flags.endanchored,
            input.flags.notbol,
            input.flags.noteol,
            bounds.floor as int,
        ),
        calls_ok(b.spec_plan().spec_lay(), u64s(old(state).bt.block.spec_block())),
    ensures
        r is None ==> *final(state) == (MatchState { bt: final(state).bt, ..*old(state) }),
        r matches Some(o) ==> {
            &&& *final(state) == (MatchState {
                bt: final(state).bt,
                slots: final(state).slots,
                mark: final(state).mark,
                nomatch_mark: final(state).nomatch_mark,
                ..*old(state)
            })
            &&& slots_within(final(state).slots@, input.subject@.len() as int)
            &&& marks_answered(prog.program(), *input, *bounds, old(state).nomatch_mark, o, *final(state))
            // #2302: a match's slots are the block's.
            &&& o matches Outcome::Match { start, end } ==> final(state).bt.block.spec_block().len() > V0
                + old(state).slots@.len() && final(state).slots@ == block_slots(
                final(state).bt.block.spec_block(),
                old(state).slots@.len() as int,
                start,
                end,
            )
        },
{
    hide(crate::linear::native::btcall::nv);
    hide(crate::linear::native::btcall::d0);
    hide(BtLayout::lay);
    hide(marks_answered);
    hide(lean_kept);
    let ghost st0 = *state;
    if !mark_last(&mut state.bt.block, plan, b.id(), state.nomatch_mark, input, bounds, k) {
        return None;
    }
    proof {
        assert(*state == (MatchState { bt: state.bt, ..st0 }));
    }
    let ghost blk0 = u64s(state.bt.block.spec_block());
    let ghost st1 = *state;
    let wide = plan.frame_words() > 20;
    wide_in(&mut state.bt, wide);
    if state.bt.frames.len() < FRAMES_FIRST {
        if budget::refill(&mut state.bt.frames, FRAMES_FIRST, 0u64).is_err() {
            wide_in(&mut state.bt, wide);
            return None;
        }
    }
    proof {
        assert(*state == (MatchState { bt: state.bt, ..st0 }));
        assert(state.bt.block.spec_block() == st1.bt.block.spec_block());
    }
    #[cfg(any(test, feature = "test-util"))]
    note_run();
    // BT-verbs-mu: a UTF program's runs are counted ([`attempt_in`]'s
    // `cv_utf`).
    let cv_utf = prog.as_program().utf && !plan.view();
    let s = state.bt.block.run(b, window, input.at, &mut state.bt.frames, Ghost(input.subject@));
    #[cfg(any(test, feature = "test-util"))]
    if s == 3 {
        note_bail3();
    }
    #[cfg(any(test, feature = "test-util"))]
    if s > 1 {
        note_bail();
    }
    if cv_utf && note_wide(prog, s == 3, true) {
        state.bt.on = false;
    }
    // #2246: a `(*SKIP:NAME)` program's runs ([`note_skip`]).
    if note_skip(prog, s == 2) {
        state.bt.on = false;
    }
    if s > 1 {
        if regrow_on(s) {
            regrow_after(&mut state.bt.frames, s, plan.frame_words(), k);
        }
        if note_deep(prog, plan.frame_words(), s, state.bt.frames.len()) {
            state.bt.on = false;
        }
        wide_in(&mut state.bt, wide);
        return None;
    }
    if note_deep(prog, plan.frame_words(), s, 0) {
        state.bt.on = false;
    }
    wide_in(&mut state.bt, wide);
    proof {
        assert(*state == (MatchState { bt: state.bt, ..st0 }));
    }
    // BT-R-utf (#1784): a mark program's code is laid out with its verbs,
    // so `btcall::nl_blk`'s block is the code's.
    b.lemma_mark_verbs();
    mark_answer(prog, input, bounds, state, plan, len, s, k, Ghost(blk0))
}

/// [`attempt_mark`]'s answer from the code's status `s` (0 or 1) and the
/// block it returned, the search having started with `blk0`: the marks
/// (`btcall::mark_words`), then the verb's outcome or no match for 0 and
/// the match for 1 ([`copy_match_cold`]), with the marks copied into the
/// state. Its ensures are `attempt_mark`'s. Out of it, whose context it
/// would otherwise carry.
#[verifier::spinoff_prover]
#[inline(always)]
#[allow(clippy::too_many_arguments)]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn mark_answer<U: CodeUnit>(
    prog: &VerifiedProgram<U>,
    input: &Input<'_, U>,
    bounds: &Bounds,
    state: &mut MatchState,
    plan: &BtPlan,
    len: usize,
    s: usize,
    k: u32,
    Ghost(blk0): Ghost<Seq<int>>,
) -> (r: Option<Outcome>)
    requires
        s <= 1,
        len == input.subject@.len(),
        crate::linear::native::btskipn::mk(prog.program()),
        prog.program().utf ==> plan.spec_lay().lay().bail && crate::linear::native::btutf_mark::mark_u(prog.program()),
        mark_route(prog.program(), *plan),
        super::spec_skw::sk_wt(prog.program()),
        plan.spec_lay().nslots as int == spec_slot_count(prog.program().captures),
        plan.spec_lay().nregs == prog.program().regs,
        bounds_fit(input, bounds),
        bounds.end matches Some(e) ==> e == input.subject@.len(),
        start_sized(old(state), prog.program(), input.at as int),
        attempt_unset(old(state), input),
        bt_searched(prog.program(), input.subject@, input.at as int, blk0, s as int, u64s(old(state).bt.block.spec_block()), plan.spec_lay()),
        old(state).bt.block.spec_block().len() == d0(plan.spec_lay().lay()) + plan.spec_lay().lay().data.len(),
        blk0.len() > B_HI,
        blk0[B_HI as int] == input.at as int,
        crate::linear::native::btcall::dec_mark(blk0[crate::linear::native::btcall::blast(plan.spec_lay().lay())]) == super::spec::enc(
            old(state).nomatch_mark,
        ),
        words_hold(
            blk0,
            k as int,
            input.start_offset as int,
            input.flags.notempty,
            input.flags.notempty_atstart,
            input.flags.endanchored,
            input.flags.notbol,
            input.flags.noteol,
            bounds.floor as int,
        ),
    ensures
        r is None ==> *final(state) == (MatchState { bt: final(state).bt, ..*old(state) }),
        r matches Some(o) ==> {
            &&& *final(state) == (MatchState {
                bt: final(state).bt,
                slots: final(state).slots,
                mark: final(state).mark,
                nomatch_mark: final(state).nomatch_mark,
                ..*old(state)
            })
            &&& slots_within(final(state).slots@, input.subject@.len() as int)
            &&& marks_answered(prog.program(), *input, *bounds, old(state).nomatch_mark, o, *final(state))
            // #2302: a match's slots are the block's.
            &&& o matches Outcome::Match { start, end } ==> final(state).bt.block.spec_block().len() > V0
                + old(state).slots@.len() && final(state).slots@ == block_slots(
                final(state).bt.block.spec_block(),
                old(state).slots@.len() as int,
                start,
                end,
            )
        },
{
    let ghost st0 = *state;
    let ghost blk = u64s(state.bt.block.spec_block());
    plan.lemma_sizes();
    let (m, x) = match crate::linear::native::btcall::mark_words(state.bt.block.block(), plan) {
        Some(mx) => mx,
        None => return None,
    };
    proof {
        lemma_native_answer_cm(
            prog.program(),
            *input,
            *bounds,
            k as int,
            blk0,
            s as int,
            blk,
            plan.spec_lay(),
            super::spec::enc(st0.nomatch_mark),
        );
    }
    if s == 0 {
        // Status 0: no match or a verb's outcome, its code in `B_AT`.
        let o = match crate::linear::native::btcall::verb_outcome(state.bt.block.block(), len) {
            Some(o) => o,
            None => return None,
        };
        state.nomatch_mark = x;
        proof {
            assert(slots_within(state.slots@, len as int)) by {
                assert forall|q: int| 0 <= q < state.slots@.len() implies #[trigger] slot_within(state.slots@[q], len as int) by {
                    assert(state.slots@[q] is None);
                }
            }
            lemma_ran_ended_cm(prog.program(), *input, *bounds, super::spec::enc(st0.nomatch_mark), o, state.slots@, state.mark, x, blk);
        }
        return Some(o);
    }
    let bsk = prog.as_program().extra_options & crate::options::EXTRA_ALLOW_LOOKAROUND_BSK != 0;
    match copy_match_cold(state.bt.block.block(), &mut state.slots, plan.lay(), len, input.start_offset, bsk) {
        Some((start, end)) => {
            state.mark = m;
            state.nomatch_mark = x;
            proof {
                lemma_copied_match_cm(
                    prog.program(),
                    *input,
                    *bounds,
                    plan.spec_lay(),
                    blk,
                    state.slots@,
                    start,
                    end,
                    len as int,
                    super::spec::enc(st0.nomatch_mark),
                    m,
                    x,
                );
            }
            Some(Outcome::Match { start, end })
        },
        None => None,
    }
}

/// [`attempt_mark`]'s `B_LAST`: the call's last mark `last` (none's word,
/// or the mark's index) into the block filled for the attempt
/// ([`LeanBuf::set_last`]), which keeps every fact of the fill; `false`,
/// the block as it was, if the block is not the plan's.
#[verifier::spinoff_prover]
#[inline(always)]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn mark_last<U>(block: &mut LeanBuf, plan: &BtPlan, bid: usize, last: Option<u32>, input: &Input<'_, U>, bounds: &Bounds, k: u32) -> (r: bool)
    requires
        bid != 0,
        id_plan(bid) == *plan,
        plan.spec_lay().lay().mark,
        old(block).spec_block()[B_HI as int] == input.at as u64,
        bt_block0(plan.spec_lay(), u64s(old(block).spec_block()), input.at as int),
        old(block).spec_block().len() == d0(plan.spec_lay().lay()) + plan.spec_lay().lay().data.len(),
        lean_kept(*plan, old(block).spec_block()),
        words_hold(
            u64s(old(block).spec_block()),
            k as int,
            input.start_offset as int,
            input.flags.notempty,
            input.flags.notempty_atstart,
            input.flags.endanchored,
            input.flags.notbol,
            input.flags.noteol,
            bounds.floor as int,
        ),
        calls_ok(plan.spec_lay(), u64s(old(block).spec_block())),
    ensures
        !r ==> final(block).spec_block() == old(block).spec_block(),
        r ==> final(block).spec_block()[B_HI as int] == input.at as u64,
        r ==> bt_block0(plan.spec_lay(), u64s(final(block).spec_block()), input.at as int),
        r ==> final(block).spec_block().len() == d0(plan.spec_lay().lay()) + plan.spec_lay().lay().data.len(),
        r ==> lean_kept(*plan, final(block).spec_block()),
        r ==> words_hold(
            u64s(final(block).spec_block()),
            k as int,
            input.start_offset as int,
            input.flags.notempty,
            input.flags.notempty_atstart,
            input.flags.endanchored,
            input.flags.notbol,
            input.flags.noteol,
            bounds.floor as int,
        ),
        r ==> calls_ok(plan.spec_lay(), u64s(final(block).spec_block())),
        r ==> u64s(final(block).spec_block()).len() > V0,
        r ==> crate::linear::native::btcall::dec_mark(
            u64s(final(block).spec_block())[crate::linear::native::btcall::blast(plan.spec_lay().lay())],
        ) == super::spec::enc(last),
{
    let ghost b0 = block.spec_block();
    let w: u64 = match last {
        Some(n) => n as u64,
        None => u64::MAX,
    };
    if !block.set_last(plan, bid, w) {
        return false;
    }
    proof {
        let ll = plan.spec_lay().lay();
        let bk = block.spec_block();
        assert(V0 <= crate::linear::native::btcall::blast(ll) < b0.len());
        lemma_set_last_words(b0, bk, crate::linear::native::btcall::blast(ll), w);
        assert(bk[B_HI as int] == b0[B_HI as int]);
        match last {
            Some(n) => {
                assert(w == n as u64);
                assert(crate::linear::native::btcall::dec_mark(w as int) == n as int + 1);
            },
            None => {
                assert(w == u64::MAX);
                assert(crate::linear::native::btcall::dec_mark(w as int) == 0);
            },
        }
        super::spec::lemma_enc(last);
    }
    true
}

/// `B_LAST`'s write ([`LeanBuf::set_last`]) at `i`, at or past `V0`,
/// keeps every word below `V0` ([`words_hold`]'s, `B_HI`).
proof fn lemma_set_last_words(b0: Seq<u64>, b1: Seq<u64>, i: int, w: u64)
    requires
        V0 <= i < b0.len(),
        b1 == b0.update(i, w),
    ensures
        forall|q: int| 0 <= q < V0 ==> #[trigger] b1[q] == b0[q],
        u64s(b1)[i] == w as int,
        forall|l: BtLayout| #[trigger] calls_ok(l, u64s(b0)) ==> calls_ok(l, u64s(b1)),
        forall|kk: int, offset: int, a: bool, bb: bool, c: bool, d: bool, e: bool, f: int|
            #[trigger] words_hold(u64s(b0), kk, offset, a, bb, c, d, e, f) ==> words_hold(u64s(b1), kk, offset, a, bb, c, d, e, f),
{
    reveal(words_hold);
    assert(u64s(b1)[B_CALLS as int] == u64s(b0)[B_CALLS as int]);
}

/// What a native status 0 or 1 says of the attempt of a program with a
/// mark-setting verb (BT-mark part 3, `btcall::mark_searched`): the run
/// with marks from the call's last mark `l0` (`B_LAST`'s) ends with the
/// block's match and marks for status 1, and for status 0 with no match
/// or the verb's outcome the block carries, with no mark and the block's
/// last mark. Out of [`attempt_mark`], whose context it would otherwise
/// carry.
proof fn lemma_native_answer_cm<U: CodeUnit>(
    p: Program<U>,
    input: Input<'_, U>,
    bounds: Bounds,
    k: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
    l: BtLayout,
    l0: int,
)
    requires
        p.utf ==> l.lay().bail,
        crate::linear::native::btskipn::mk(p),
        crate::vm::spec_csm::sk_csm(p, l.lay().ctx),
        crate::vm::spec_csm::ctx_marks(p, l.lay().ctx),
        bt_searched(p, input.subject@, input.at as int, blk0, s, blk, l),
        s == 0 || s == 1,
        bounds_fit(&input, &bounds),
        bounds.end matches Some(e) ==> e as int == input.subject@.len(),
        blk0.len() > B_HI,
        blk0[B_HI as int] == input.at as int,
        crate::linear::native::btcall::dec_mark(blk0[crate::linear::native::btcall::blast(l.lay())]) == l0,
        words_hold(
            blk0,
            k,
            input.start_offset as int,
            input.flags.notempty,
            input.flags.notempty_atstart,
            input.flags.endanchored,
            input.flags.notbol,
            input.flags.noteol,
            bounds.floor as int,
        ),
    ensures
        s == 1 ==> exists|n: nat|
            #[trigger] super::spec::vm_run_cm(p, start_view(input, bounds, 0), l0, start_config(p, input.at as int), Seq::<ChoiceC>::empty(), n)
                == Some((Ended::Match(bt_found(l.lay(), blk)), crate::linear::native::btcall::bt_marks(l.lay(), blk))),
        s == 0 ==> exists|n: nat|
            #[trigger] super::spec::vm_run_cm(p, start_view(input, bounds, 0), l0, start_config(p, input.at as int), Seq::<ChoiceC>::empty(), n)
                == Some(
                (
                    verb_ended(blk),
                    super::spec::MarkPair { mark: 0, last: crate::linear::native::btcall::bt_marks(l.lay(), blk).last },
                ),
            ),
{
    reveal(words_hold);
    let v = start_view(input, bounds, 0);
    let at = input.at as int;
    let end: int = match bounds.end {
        Some(e) => e as int,
        None => input.subject@.len() as int,
    };
    assert(end == input.subject@.len());
    assert(v.s =~= input.subject@);
    assert(view_fits(v, input.subject@, blk0));
    assert(crate::linear::native::btcall::utf_view(p, v, at, l.lay().bail));
    crate::linear::native::btcall::lemma_mark_searched_at(p, input.subject@, at, blk0, s, blk, l, v);
}

/// A native match of a program with a mark-setting verb that
/// [`copy_match_cold`] copied (status 1), with the marks `mark` and `last`
/// [`btcall::mark_words`] read: [`attempt_ran_cm`]'s answer. Out of
/// [`attempt_mark`], whose context it would otherwise carry.
proof fn lemma_copied_match_cm<U: CodeUnit>(
    p: Program<U>,
    input: Input<'_, U>,
    bounds: Bounds,
    l: BtLayout,
    blk: Seq<int>,
    slots: Seq<Option<usize>>,
    start: usize,
    end: usize,
    len: int,
    l0: int,
    mark: Option<u32>,
    last: Option<u32>,
)
    requires
        copied(l, blk, slots, start, end, len),
        super::spec::enc(mark) == crate::linear::native::btcall::bt_marks(l.lay(), blk).mark,
        super::spec::enc(last) == crate::linear::native::btcall::bt_marks(l.lay(), blk).last,
        exists|n: nat|
            #[trigger] super::spec::vm_run_cm(p, start_view(input, bounds, 0), l0, start_config(p, input.at as int), Seq::<ChoiceC>::empty(), n)
                == Some((Ended::Match(bt_found(l.lay(), blk)), crate::linear::native::btcall::bt_marks(l.lay(), blk))),
    ensures
        slots_within(slots, len),
        attempt_ran_cm(p, input, bounds, l0, Outcome::Match { start, end }, slots, mark, last),
{
    let f = bt_found(l.lay(), blk);
    assert(f == (start as int, end as int, f.2));
    assert(slots_c(slots) == f.2.update(0, Some(start as int)).update(1, Some(end as int)));
    let mp = super::spec::MarkPair { mark: super::spec::enc(mark), last: super::spec::enc(last) };
    assert(mp == crate::linear::native::btcall::bt_marks(l.lay(), blk));
    let n = choose|n: nat|
        #[trigger] super::spec::vm_run_cm(p, start_view(input, bounds, 0), l0, start_config(p, input.at as int), Seq::<ChoiceC>::empty(), n)
            == Some((Ended::Match(f), mp));
    assert(super::spec::vm_run_cm(p, start_view(input, bounds, 0), l0, start_config(p, input.at as int), Seq::<ChoiceC>::empty(), n)
        == Some((Ended::Match((start as int, end as int, f.2)), mp)));
}

/// No match or a verb's outcome of a program with a mark-setting verb
/// where `vm_run_cm` ends with it, with no mark and the block's last mark
/// `last` ([`btcall::mark_words`]'s): [`attempt_ran_cm`]'s answer.
proof fn lemma_ran_ended_cm<U: CodeUnit>(
    p: Program<U>,
    input: Input<'_, U>,
    bounds: Bounds,
    l0: int,
    o: Outcome,
    slots: Seq<Option<usize>>,
    mark: Option<u32>,
    last: Option<u32>,
    blk: Seq<int>,
)
    requires
        ended_out(o),
        outcome_ended(o) == verb_ended(blk),
        exists|n: nat|
            #[trigger] super::spec::vm_run_cm(p, start_view(input, bounds, 0), l0, start_config(p, input.at as int), Seq::<ChoiceC>::empty(), n)
                == Some((verb_ended(blk), super::spec::MarkPair { mark: 0, last: super::spec::enc(last) })),
    ensures
        attempt_ran_cm(p, input, bounds, l0, o, slots, mark, last),
{
}

/// [`attempt_in`] from its frame region on: the block filled for the
/// attempt with the credit `k` (of the attempt's `full`); `plan`, `len`,
/// `utf` and `cv_utf` are the values `attempt_in` read before it. Its
/// ensures are `attempt_in`'s. Out of [`attempt_in`], whose context it
/// would otherwise carry, as [`lemma_native_answer_any`]; inlined. The
/// split is before the frame region's swap, so that the swap, its bail and
/// the run stay one function, which keeps the compiled code close to the
/// unsplit one's (one bail path for the swap, not one per `wide`).
#[verifier::spinoff_prover]
#[inline(always)]
#[allow(clippy::too_many_arguments)]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn attempt_run<U: CodeUnit, const MEMO: bool, const NOSL: bool>(
    prog: &VerifiedProgram<U>,
    input: &Input<'_, U>,
    bounds: &Bounds,
    state: &mut MatchState,
    b: &Bt<U>,
    plan: &BtPlan,
    window: &[u8],
    len: usize,
    utf: bool,
    cv_utf: bool,
    k: u32,
    full: u32,
    Ghost(b0): Ghost<Budget>,
) -> (r: Option<Outcome>)
    requires
        b.spec_prog() == prog.program(),
        *plan == b.spec_plan(),
        len == input.subject@.len(),
        // BT-mark part 3: a program with a mark-setting verb runs
        // [`attempt_mark`].
        !crate::linear::native::btskipn::mk(prog.program()),
        // BT-stateless: a specified program's attempts are the VM's.
        !specified(prog.program()),
        utf == prog.program().utf,
        // BT-refu-wide-cv: `attempt_in` also clears it for view code
        // (`BtPlan::view`), so only the implication holds.
        cv_utf ==> (utf && !crate::vm::spec_nl::plain_nl(prog.program())),
        bounds_fit(input, bounds),
        bounds.partial == PartialMode::Off,
        bounds.end matches Some(e) ==> e == input.subject@.len(),
        start_sized(old(state), prog.program(), input.at as int),
        attempt_unset(old(state), input),
        window@.len() == input.subject@.len(),
        forall|i: int| 0 <= i < input.subject@.len() ==> window@[i] as u32 == #[trigger] input.subject@[i].spec_value(),
        input.at <= window@.len(),
        prog.program().utf ==> b.spec_plan().spec_lay().lay().bail,
        // BT-scs: no code that narrows the view under `NOTEOL`.
        b.spec_plan().spec_lay().lay().scs ==> !input.flags.noteol,
        exec_room(prog.program(), b0, k as int),
        old(state).bt.block.spec_block()[B_HI as int] == input.at as u64,
        bt_block0(b.spec_plan().spec_lay(), u64s(old(state).bt.block.spec_block()), input.at as int),
        old(state).bt.block.spec_block().len() == d0(b.spec_plan().spec_lay().lay()) + b.spec_plan().spec_lay().lay().data.len(),
        lean_kept(b.spec_plan(), old(state).bt.block.spec_block()),
        words_hold(
            u64s(old(state).bt.block.spec_block()),
            k as int,
            input.start_offset as int,
            input.flags.notempty,
            input.flags.notempty_atstart,
            input.flags.endanchored,
            input.flags.notbol,
            input.flags.noteol,
            bounds.floor as int,
        ),
        calls_ok(b.spec_plan().spec_lay(), u64s(old(state).bt.block.spec_block())),
    ensures
        r is None ==> *final(state) == (MatchState { bt: final(state).bt, ..*old(state) }),
        r matches Some(o) ==> {
            &&& *final(state) == (MatchState { bt: final(state).bt, slots: final(state).slots, ..*old(state) })
            &&& bounds.partial == PartialMode::Off
            &&& !specified(prog.program())
            &&& slots_within(final(state).slots@, input.subject@.len() as int)
            &&& bt_sc(prog.program()) ==> {
                &&& (o is Match || o is NoMatch)
                &&& attempt_ran_c(
                    prog.program(),
                    *input,
                    *bounds,
                    o,
                    answer_slots(NOSL, o, *final(state), old(state).slots@.len() as int),
                )
                &&& no_limit(prog.program(), *input, *bounds, b0)
            }
            &&& !bt_sc(prog.program()) ==> {
                &&& specified_cv(prog.program())
                &&& attempt_ran_cv(
                    prog.program(),
                    *input,
                    *bounds,
                    o,
                    answer_slots(NOSL, o, *final(state), old(state).slots@.len() as int),
                )
                &&& no_limit_cv(prog.program(), *input, *bounds, b0)
            }
            // #2302: with `NOSL`, a match's slots are left in the block.
            &&& NOSL ==> block_answer(o, *final(state), old(state).slots@.len() as int, input.subject@.len() as int)
            &&& NOSL ==> final(state).slots == old(state).slots
        },
{
    hide(attempt_ran_c);
    hide(attempt_ran_cv);
    hide(crate::linear::native::btcall::nv);
    hide(crate::linear::native::btcall::d0);
    hide(crate::linear::native::btcall::vstart);
    hide(lean_kept);
    hide(calls_ok);
    hide(BtLayout::lay);
    let ghost st0 = *state;
    let wide = plan.frame_words() > 20;
    wide_in(&mut state.bt, wide);
    if state.bt.frames.len() < FRAMES_FIRST {
        if budget::refill(&mut state.bt.frames, FRAMES_FIRST, 0u64).is_err() {
            wide_in(&mut state.bt, wide);
            return None;
        }
    }
    proof {
        assert(*state == (MatchState { bt: state.bt, ..st0 }));
        assert(state.bt.block.spec_block() == st0.bt.block.spec_block());
        assert(state.bt.lean.spec_block() == st0.bt.lean.spec_block());
        reveal(calls_ok);
    }
    reveal(words_hold);
    b.lemma_inv();
    plan.lemma_sizes();
    let ghost blk0 = u64s(state.bt.block.spec_block());
    #[cfg(any(test, feature = "test-util"))]
    note_run();
    #[cfg(any(test, feature = "test-util"))]
    if MEMO {
        note_memo_credit(k);
    }
    // Read before the run, so that a run that does not bail tests only
    // registers after it.
    let count = cv_utf || (utf && wide_counting(prog));
    let s = state.bt.block.run(b, window, input.at, &mut state.bt.frames, Ghost(input.subject@));
    #[cfg(any(test, feature = "test-util"))]
    if s == 3 {
        note_bail3();
    }
    #[cfg(any(test, feature = "test-util"))]
    if s > 1 {
        note_bail();
    }
    // A bail opens a plain-route window only for a program whose attempts
    // are the driver's: one with a lookaround or an atomic group
    // (`b.looks()`) or memoization takes no native search (BT-F,
    // [`native_search`]). Another one's runs are its searches, which
    // `note_wide` does not see, and here only the attempt after a search
    // bailed, which bails again, so its every counted run would be wide.
    if (count || (s == 3 && utf && (b.looks() || prog.memo_plan().points() != 0)))
        && note_wide(prog, s == 3, cv_utf)
    {
        state.bt.on = false;
    }
    if s > 1 {
        // BT-memo: a generic bail under the cap's credit may have been
        // the cap running out; the memoizing VM takes the rest of the
        // call.
        if MEMO && s == 2 && k < full {
            state.bt.on = false;
        }
        // A bail with room for fewer frames than the credit may have been
        // the frame region filling up: the next attempt gets a larger one.
        // The bail class's (3) is not ([`regrow_after`]).
        if regrow_on(s) {
            regrow_after(&mut state.bt.frames, s, plan.frame_words(), k);
        }
        if note_deep(prog, plan.frame_words(), s, state.bt.frames.len()) {
            state.bt.on = false;
        }
        wide_in(&mut state.bt, wide);
        return None;
    }
    if note_deep(prog, plan.frame_words(), s, 0) {
        state.bt.on = false;
    }
    wide_in(&mut state.bt, wide);
    run_answer::<U, NOSL>(prog, input, bounds, state, b, plan, len, s, k, Ghost(b0), Ghost(blk0))
}

/// [`attempt_run`]'s answer from a status 0 or 1 (`s`) the run left in the
/// block, `blk0` the block it ran from: its ensures are `attempt_run`'s.
/// Out of `attempt_run`, whose context it would otherwise carry; inlined.
#[verifier::spinoff_prover]
#[inline(always)]
#[allow(clippy::too_many_arguments)]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn run_answer<U: CodeUnit, const NOSL: bool>(
    prog: &VerifiedProgram<U>,
    input: &Input<'_, U>,
    bounds: &Bounds,
    state: &mut MatchState,
    b: &Bt<U>,
    plan: &BtPlan,
    len: usize,
    s: usize,
    k: u32,
    Ghost(b0): Ghost<Budget>,
    Ghost(blk0): Ghost<Seq<int>>,
) -> (r: Option<Outcome>)
    requires
        b.spec_prog() == prog.program(),
        *plan == b.spec_plan(),
        len == input.subject@.len(),
        !crate::linear::native::btskipn::mk(prog.program()),
        !specified(prog.program()),
        bounds_fit(input, bounds),
        bounds.partial == PartialMode::Off,
        bounds.end matches Some(e) ==> e == input.subject@.len(),
        start_sized(old(state), prog.program(), input.at as int),
        attempt_unset(old(state), input),
        prog.program().utf ==> b.spec_plan().spec_lay().lay().bail,
        b.spec_plan().spec_lay().lay().scs ==> !input.flags.noteol,
        exec_room(prog.program(), b0, k as int),
        s <= 1,
        old(state).bt.block.spec_block().len() == d0(b.spec_plan().spec_lay().lay()) + b.spec_plan().spec_lay().lay().data.len(),
        bt_searched(
            prog.program(),
            input.subject@,
            input.at as int,
            blk0,
            s as int,
            crate::linear::native::btcall::nl_blk(
                b.spec_plan().spec_verbs(),
                crate::vm::spec_nl::plain_nl(b.spec_prog()),
                s as int,
                u64s(old(state).bt.block.spec_block()),
            ),
            b.spec_plan().spec_lay(),
        ),
        blk0.len() > B_HI,
        blk0[B_HI as int] == input.at as int,
        words_hold(
            blk0,
            k as int,
            input.start_offset as int,
            input.flags.notempty,
            input.flags.notempty_atstart,
            input.flags.endanchored,
            input.flags.notbol,
            input.flags.noteol,
            bounds.floor as int,
        ),
    ensures
        r is None ==> *final(state) == (MatchState { bt: final(state).bt, ..*old(state) }),
        r matches Some(o) ==> {
            &&& *final(state) == (MatchState { bt: final(state).bt, slots: final(state).slots, ..*old(state) })
            &&& bounds.partial == PartialMode::Off
            &&& !specified(prog.program())
            &&& slots_within(final(state).slots@, input.subject@.len() as int)
            &&& bt_sc(prog.program()) ==> {
                &&& (o is Match || o is NoMatch)
                &&& attempt_ran_c(
                    prog.program(),
                    *input,
                    *bounds,
                    o,
                    answer_slots(NOSL, o, *final(state), old(state).slots@.len() as int),
                )
                &&& no_limit(prog.program(), *input, *bounds, b0)
            }
            &&& !bt_sc(prog.program()) ==> {
                &&& specified_cv(prog.program())
                &&& attempt_ran_cv(
                    prog.program(),
                    *input,
                    *bounds,
                    o,
                    answer_slots(NOSL, o, *final(state), old(state).slots@.len() as int),
                )
                &&& no_limit_cv(prog.program(), *input, *bounds, b0)
            }
            // #2302: with `NOSL`, a match's slots are left in the block.
            &&& NOSL ==> block_answer(o, *final(state), old(state).slots@.len() as int, input.subject@.len() as int)
            &&& NOSL ==> final(state).slots == old(state).slots
        },
{
    hide(attempt_ran_c);
    hide(attempt_ran_cv);
    hide(crate::linear::native::btcall::nv);
    hide(crate::linear::native::btcall::d0);
    hide(copied);
    hide(bt_found);
    hide(BtLayout::lay);
    b.lemma_inv();
    plan.lemma_sizes();
    proof {
        lemma_native_answer_any(
            prog.program(),
            *input,
            *bounds,
            b0,
            k as int,
            blk0,
            s as int,
            u64s(state.bt.block.spec_block()),
            plan.spec_lay(),
            plan.spec_verbs(),
        );
    }
    if s == 0 {
        // A program with a verb (BT-verbs): status 0 is no match or the
        // outcome of a verb with no boundary, its code in `B_AT`.
        let o = if b.verbs() {
            match verb_outcome(state.bt.block.block(), len) {
                Some(o) => o,
                None => return None,
            }
        } else {
            Outcome::NoMatch
        };
        proof {
            assert(slots_within(state.slots@, len as int)) by {
                assert forall|q: int| 0 <= q < state.slots@.len() implies #[trigger] slot_within(state.slots@[q], len as int) by {
                    assert(state.slots@[q] is None);
                }
            }
            if bt_sc(prog.program()) {
                lemma_no_verb_of(prog.program());
                lemma_ran_nomatch(prog.program(), *input, *bounds, state.slots@);
            } else {
                lemma_ran_ended_cv(prog.program(), *input, *bounds, o, state.slots@);
            }
            assert(*state == (MatchState { bt: state.bt, slots: state.slots, ..*old(state) }));
        }
        return Some(o);
    }
    let ghost blk = u64s(state.bt.block.spec_block());
    let bsk = prog.as_program().extra_options & crate::options::EXTRA_ALLOW_LOOKAROUND_BSK != 0;
    // #2302: the plain route's attempt leaves the slots in the block, which
    // the driver writes the groups from.
    if NOSL {
        return match match_checked(state.bt.block.block(), plan.lay(), len, input.start_offset, bsk) {
            Some((start, end)) => {
                proof {
                    let n = old(state).slots@.len() as int;
                    let sl = block_slots(state.bt.block.spec_block(), n, start, end);
                    lemma_copied_match(prog.program(), *input, *bounds, plan.spec_lay(), blk, sl, start, end, len as int);
                    assert(answer_slots(NOSL, Outcome::Match { start, end }, *state, n) == sl);
                    assert(slots_within(state.slots@, len as int)) by {
                        assert forall|q: int| 0 <= q < state.slots@.len() implies #[trigger] slot_within(
                            state.slots@[q],
                            len as int,
                        ) by {
                            assert(state.slots@[q] is None);
                        }
                    }
                }
                Some(Outcome::Match { start, end })
            },
            None => None,
        };
    }
    match copy_match_cold(state.bt.block.block(), &mut state.slots, plan.lay(), len, input.start_offset, bsk) {
        Some((start, end)) => {
            proof {
                lemma_copied_match(prog.program(), *input, *bounds, plan.spec_lay(), blk, state.slots@, start, end, len as int);
                assert(*state == (MatchState { bt: state.bt, slots: state.slots, ..*old(state) }));
            }
            Some(Outcome::Match { start, end })
        },
        None => None,
    }
}

/// What a native status 0 or 1 says of the attempt, for each kind of
/// program the code takes: [`lemma_native_answer`] for [`bt_sc`]'s,
/// [`lemma_native_answer_r`] for a caseless backreference's (no verb, no
/// conditional group, no counted group's test and no empty-iteration
/// check, so `vm_run_cv` is `vm_run_c`), [`lemma_native_answer_cv`] for
/// the rest. Out of [`attempt_in`], whose context it would otherwise
/// carry. Code laid out plain (`!vb`) for a program that is not (a lone
/// UTF `\R`, BT-R-utf, #1784) answers over `btcall::nl_blk`'s block: its
/// status 0 is no match.
proof fn lemma_native_answer_any<U: CodeUnit>(
    p: Program<U>,
    input: Input<'_, U>,
    bounds: Bounds,
    b0: Budget,
    k: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
    l: BtLayout,
    vb: bool,
)
    requires
        p.utf ==> l.lay().bail,
        l.lay().scs ==> !input.flags.noteol,
        // No mark-setting verb: such a program's answer is
        // [`lemma_native_answer_cm`]'s ([`attempt_mark`]'s route).
        !crate::linear::native::btskipn::mk(p),
        bt_searched(
            p,
            input.subject@,
            input.at as int,
            blk0,
            s,
            crate::linear::native::btcall::nl_blk(vb, crate::vm::spec_nl::plain_nl(p), s, blk),
            l,
        ),
        blk.len() > B_AT,
        s == 0 || s == 1,
        bounds_fit(&input, &bounds),
        bounds.end matches Some(e) ==> e as int == input.subject@.len(),
        blk0.len() > B_HI,
        blk0[B_HI as int] == input.at as int,
        words_hold(
            blk0,
            k,
            input.start_offset as int,
            input.flags.notempty,
            input.flags.notempty_atstart,
            input.flags.endanchored,
            input.flags.notbol,
            input.flags.noteol,
            bounds.floor as int,
        ),
        exec_room(p, b0, k),
    ensures
        bt_sc(p) ==> {
            &&& no_limit(p, input, bounds, b0)
            &&& s == 0 ==> exists|n: nat|
                #[trigger] vm_run_c(p, start_view(input, bounds, 0), start_config(p, input.at as int), Seq::<ChoiceC>::empty(), n)
                    == Some(None::<Found>)
            &&& s == 1 ==> exists|n: nat|
                #[trigger] vm_run_c(p, start_view(input, bounds, 0), start_config(p, input.at as int), Seq::<ChoiceC>::empty(), n)
                    == Some(Some(bt_found(l.lay(), blk)))
        },
        !bt_sc(p) ==> {
            &&& no_limit_cv(p, input, bounds, b0)
            &&& s == 1 ==> exists|n: nat|
                #[trigger] vm_run_cv(p, start_view(input, bounds, 0), start_config(p, input.at as int), Seq::<ChoiceC>::empty(), n)
                    == Some(Ended::Match(bt_found(l.lay(), blk)))
            &&& (s == 0 && crate::vm::spec_nl::plain_nl(p)) ==> exists|n: nat|
                #[trigger] vm_run_cv(p, start_view(input, bounds, 0), start_config(p, input.at as int), Seq::<ChoiceC>::empty(), n)
                    == Some(Ended::NoMatch)
            &&& (s == 0 && !crate::vm::spec_nl::plain_nl(p) && vb) ==> exists|n: nat|
                #[trigger] vm_run_cv(p, start_view(input, bounds, 0), start_config(p, input.at as int), Seq::<ChoiceC>::empty(), n)
                    == Some(verb_ended(blk))
            &&& (s == 0 && !crate::vm::spec_nl::plain_nl(p) && !vb) ==> exists|n: nat|
                #[trigger] vm_run_cv(p, start_view(input, bounds, 0), start_config(p, input.at as int), Seq::<ChoiceC>::empty(), n)
                    == Some(Ended::NoMatch)
        },
{
    let pl = crate::vm::spec_nl::plain_nl(p);
    let nb = crate::linear::native::btcall::nl_blk(vb, pl, s, blk);
    crate::linear::native::btcall::lemma_nl_blk(vb, pl, s, blk);
    if bt_sc(p) {
        lemma_native_answer(p, input, bounds, b0, k, blk0, s, nb, l);
    } else if pl {
        lemma_native_answer_r(p, input, bounds, b0, k, blk0, s, nb, l);
    } else {
        lemma_native_answer_cv(p, input, bounds, b0, k, blk0, s, nb, l);
    }
}

/// A native match [`copy_match_cold`] copied (status 1) is the attempt's
/// answer: the state model's run from the attempt's start ends with the
/// block's match, so the slots it wrote are [`attempt_ran_c`]'s (or
/// [`attempt_ran_cv`]'s, outside [`bt_sc`]). Out of [`attempt_in`], whose
/// context it would otherwise carry.
proof fn lemma_copied_match<U: CodeUnit>(
    p: Program<U>,
    input: Input<'_, U>,
    bounds: Bounds,
    l: BtLayout,
    blk: Seq<int>,
    slots: Seq<Option<usize>>,
    start: usize,
    end: usize,
    len: int,
)
    requires
        copied(l, blk, slots, start, end, len),
        bt_sc(p) ==> exists|n: nat|
            #[trigger] vm_run_c(p, start_view(input, bounds, 0), start_config(p, input.at as int), Seq::<ChoiceC>::empty(), n)
                == Some(Some(bt_found(l.lay(), blk))),
        !bt_sc(p) ==> exists|n: nat|
            #[trigger] vm_run_cv(p, start_view(input, bounds, 0), start_config(p, input.at as int), Seq::<ChoiceC>::empty(), n)
                == Some(Ended::Match(bt_found(l.lay(), blk))),
    ensures
        slots_within(slots, len),
        bt_sc(p) ==> attempt_ran_c(p, input, bounds, Outcome::Match { start, end }, slots),
        !bt_sc(p) ==> attempt_ran_cv(p, input, bounds, Outcome::Match { start, end }, slots),
{
    let f = bt_found(l.lay(), blk);
    assert(f == (start as int, end as int, f.2));
    assert(slots_c(slots) == f.2.update(0, Some(start as int)).update(1, Some(end as int)));
    if bt_sc(p) {
        let n = choose|n: nat|
            #[trigger] vm_run_c(p, start_view(input, bounds, 0), start_config(p, input.at as int), Seq::<ChoiceC>::empty(), n)
                == Some(Some(f));
        assert(vm_run_c(p, start_view(input, bounds, 0), start_config(p, input.at as int), Seq::<ChoiceC>::empty(), n)
            == Some(Some((start as int, end as int, f.2))));
        lemma_ran_match(p, input, bounds, start, end, slots, n, f.2);
    } else {
        let n = choose|n: nat|
            #[trigger] vm_run_cv(p, start_view(input, bounds, 0), start_config(p, input.at as int), Seq::<ChoiceC>::empty(), n)
                == Some(Ended::Match(f));
        lemma_ran_match_cv(p, input, bounds, start, end, slots, n, f.2);
    }
}

/// The VM's attempt without memoization (`exec_inner`) as the program's
/// native code answers it: [`attempt_in`] with the whole credit.
#[verifier::spinoff_prover]
pub(crate) fn native_attempt<U: CodeUnit>(
    prog: &VerifiedProgram<U>,
    input: &Input<'_, U>,
    bounds: &Bounds,
    state: &mut MatchState,
    budget: &Budget,
    fixed: usize,
    Ghost(b0): Ghost<Budget>,
) -> (r: Option<Outcome>)
    requires
        bounds_fit(input, bounds),
        start_sized(old(state), prog.program(), input.at as int),
        attempt_unset(old(state), input),
        budget.same_limits(&b0),
        budget.spec_match_calls() == b0.spec_match_calls() + 1,
        fixed_bytes(prog.program()) <= fixed,
    ensures
        r is None ==> *final(state) == (MatchState { bt: final(state).bt, ..*old(state) }),
        r matches Some(o) ==> {
            &&& *final(state) == (MatchState {
                bt: final(state).bt,
                slots: final(state).slots,
                mark: final(state).mark,
                nomatch_mark: final(state).nomatch_mark,
                ..*old(state)
            })
            // BT-mark part 3: only a program with a mark-setting verb's
            // answer changes the marks.
            &&& !crate::linear::native::btskipn::mk(prog.program()) ==> final(state).mark == old(state).mark && final(state).nomatch_mark
                == old(state).nomatch_mark
            &&& bounds.partial == PartialMode::Off
            &&& !specified(prog.program())
            &&& slots_within(final(state).slots@, input.subject@.len() as int)
            &&& bt_sc(prog.program()) ==> {
                &&& (o is Match || o is NoMatch)
                &&& attempt_ran_c(prog.program(), *input, *bounds, o, final(state).slots@)
                &&& no_limit(prog.program(), *input, *bounds, b0)
            }
            &&& !bt_sc(prog.program()) && !crate::linear::native::btskipn::mk(prog.program()) ==> {
                &&& specified_cv(prog.program())
                &&& attempt_ran_cv(prog.program(), *input, *bounds, o, final(state).slots@)
                &&& no_limit_cv(prog.program(), *input, *bounds, b0)
            }
            &&& crate::linear::native::btskipn::mk(prog.program()) ==> marks_answered(prog.program(), *input, *bounds, old(state).nomatch_mark, o, *final(state))
            &&& old(state).no_rerun ==> crate::linear::native::btskipn::skips_named_marks(prog.program())
        },
{
    // BT-skipname: an attempt that ignores `(*SKIP:NAME)`s (the re-run
    // after one found no mark, or the count carried past a forward skip,
    // `verbs::skip_name`) is the VM's (JS8); native code ignores none.
    // So is one upstream never re-runs (`no_rerun`, [`attempt_in`]).
    if state.skip_ignore != 0 {
        return None;
    }
    attempt_in::<U, false, false>(prog, input, bounds, state, budget, fixed, false, Ghost(b0))
}

/// [`native_attempt`] for the plain route (`exec::plain_native_ov`,
/// #2302): the same attempt, but a match leaves the state's slots as they
/// were (for a program with no mark-setting verb) and its slots in the
/// block ([`block_answer`]), which the driver writes the groups from
/// (`driver::fill_ovector_block`), as the lean entry does. Its answer is
/// the state model's over those slots ([`answer_slots`]). A program with
/// a mark-setting verb's match also copies them into the state
/// ([`attempt_mark`]), where they are the block's.
#[verifier::spinoff_prover]
pub(crate) fn native_attempt_ov<U: CodeUnit>(
    prog: &VerifiedProgram<U>,
    input: &Input<'_, U>,
    bounds: &Bounds,
    state: &mut MatchState,
    budget: &Budget,
    fixed: usize,
    Ghost(b0): Ghost<Budget>,
) -> (r: Option<Outcome>)
    requires
        bounds_fit(input, bounds),
        start_sized(old(state), prog.program(), input.at as int),
        attempt_unset(old(state), input),
        budget.same_limits(&b0),
        budget.spec_match_calls() == b0.spec_match_calls() + 1,
        fixed_bytes(prog.program()) <= fixed,
    ensures
        r is None ==> *final(state) == (MatchState { bt: final(state).bt, ..*old(state) }),
        r matches Some(o) ==> {
            &&& *final(state) == (MatchState {
                bt: final(state).bt,
                slots: final(state).slots,
                mark: final(state).mark,
                nomatch_mark: final(state).nomatch_mark,
                ..*old(state)
            })
            &&& !crate::linear::native::btskipn::mk(prog.program()) ==> final(state).mark == old(state).mark && final(state).nomatch_mark
                == old(state).nomatch_mark
            &&& !crate::linear::native::btskipn::mk(prog.program()) ==> final(state).slots == old(state).slots
            &&& bounds.partial == PartialMode::Off
            &&& !specified(prog.program())
            &&& slots_within(final(state).slots@, input.subject@.len() as int)
            &&& block_answer(o, *final(state), old(state).slots@.len() as int, input.subject@.len() as int)
            &&& bt_sc(prog.program()) ==> {
                &&& (o is Match || o is NoMatch)
                &&& attempt_ran_c(
                    prog.program(),
                    *input,
                    *bounds,
                    o,
                    answer_slots(true, o, *final(state), old(state).slots@.len() as int),
                )
                &&& no_limit(prog.program(), *input, *bounds, b0)
            }
            &&& !bt_sc(prog.program()) && !crate::linear::native::btskipn::mk(prog.program()) ==> {
                &&& specified_cv(prog.program())
                &&& attempt_ran_cv(
                    prog.program(),
                    *input,
                    *bounds,
                    o,
                    answer_slots(true, o, *final(state), old(state).slots@.len() as int),
                )
                &&& no_limit_cv(prog.program(), *input, *bounds, b0)
            }
            &&& crate::linear::native::btskipn::mk(prog.program()) ==> marks_answered(prog.program(), *input, *bounds, old(state).nomatch_mark, o, *final(state))
            &&& old(state).no_rerun ==> crate::linear::native::btskipn::skips_named_marks(prog.program())
        },
{
    // As [`native_attempt`]: an attempt that ignores `(*SKIP:NAME)`s is
    // the VM's.
    if state.skip_ignore != 0 {
        return None;
    }
    attempt_in::<U, false, true>(prog, input, bounds, state, budget, fixed, false, Ghost(b0))
}

/// Match calls a memoizing program's native attempt may take per
/// instruction of the program (BT-memo, [`memo_cap`]).
pub(crate) const MEMO_SLICE: u64 = 16;

/// The most match calls a memoizing program's native attempt may take
/// (BT-memo), for a program of `size` instructions: at the driver call's
/// first attempt (`first`), `memo::WARM_UP` plus [`MEMO_SLICE`] times the
/// size; at any later one, [`MEMO_SLICE`] times the size. Neither grows
/// with the subject: a call's attempts start at increasing positions, so
/// its native attempts take at most `memo::WARM_UP` plus [`MEMO_SLICE`]
/// times the size for each attempt, and a search over the whole subject
/// (a find-all loop of driver calls) at most that for each call and each
/// start: linear in the subject, as the memoizing VM is (design 4.3).
pub(crate) open spec fn memo_cap(first: bool, size: usize) -> int {
    if first {
        super::memo::WARM_UP + MEMO_SLICE * size
    } else {
        MEMO_SLICE * size
    }
}

/// The credit a memoizing program's native attempt gets (BT-memo): the
/// budget's `k`, at most [`memo_cap`].
#[inline(always)]
fn memo_grant(k: u32, first: bool, size: usize) -> (r: u32)
    ensures
        r <= k,
        r <= memo_cap(first, size),
{
    let cap = if first {
        super::memo::WARM_UP.saturating_add(MEMO_SLICE.saturating_mul(size as u64))
    } else {
        MEMO_SLICE.saturating_mul(size as u64)
    };
    if cap < k as u64 {
        cap as u32
    } else {
        k
    }
}

/// A memoizing program's attempt while memoization warms up
/// (`exec::attempt_warm`, `exec::attempt_memo`), as the program's native
/// code answers it (BT-memo, docs/jit.md 3.7): [`attempt_in`] with the
/// credit capped by [`memo_cap`] (`first`: the driver call's first
/// attempt), `fixed` from `fixed_heap`, and `inspected` the attempt's as
/// `exec_inner` sets it for a native answer. `state` is the one `prepare`
/// left and `budget` the one the attempt was handed (`b0`) with its match
/// call charged.
///
/// - `None`: only the native buffers and whether the call takes native
///   attempts changed; the memoizing VM runs the attempt.
/// - `Some(o)`: [`native_attempt`]'s answer, which leaves the memo table,
///   its session and the class runs as they were, and meets the witness
///   invariant's result.
#[verifier::spinoff_prover]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn native_memo<U: CodeUnit>(
    prog: &VerifiedProgram<U>,
    input: &Input<'_, U>,
    bounds: &Bounds,
    state: &mut MatchState,
    budget: &Budget,
    inspected: &mut Inspected,
    first: bool,
    Ghost(b0): Ghost<Budget>,
) -> (r: Option<Outcome>)
    requires
        bounds_fit(input, bounds),
        start_sized(old(state), prog.program(), input.at as int),
        attempt_unset(old(state), input),
        budget.same_limits(&b0),
        budget.spec_match_calls() == b0.spec_match_calls() + 1,
    ensures
        r is None ==> *final(state) == (MatchState { bt: final(state).bt, ..*old(state) }),
        r matches Some(o) ==> {
            &&& *final(state) == (MatchState { bt: final(state).bt, slots: final(state).slots, ..*old(state) })
            &&& final(state).memo == old(state).memo
            &&& final(state).runs == old(state).runs
            &&& bounds.partial == PartialMode::Off
            &&& slots_within(final(state).slots@, input.subject@.len() as int)
            &&& wt_outcome(prog, input, bounds, o)
            &&& bt_sc(prog.program()) ==> {
                &&& (o is Match || o is NoMatch)
                &&& attempt_ran_c(prog.program(), *input, *bounds, o, final(state).slots@)
                &&& no_limit(prog.program(), *input, *bounds, b0)
            }
            &&& !bt_sc(prog.program()) ==> {
                &&& specified_cv(prog.program())
                &&& attempt_ran_cv(prog.program(), *input, *bounds, o, final(state).slots@)
                &&& no_limit_cv(prog.program(), *input, *bounds, b0)
            }
        },
{
    if !state.bt.on {
        return None;
    }
    let fixed = match fixed_heap(prog.as_program(), budget) {
        Ok(f) => f,
        Err(_) => return None,
    };
    let r = attempt_in::<U, true, false>(prog, input, bounds, state, budget, fixed, first, Ghost(b0));
    match r {
        Some(o) => {
            proof {
                if bt_sc(prog.program()) {
                    lemma_attempt_ran_c_wt(prog, input, bounds, o, state.slots@);
                } else {
                    lemma_attempt_ran_cv_wt(prog, input, bounds, o, state.slots@);
                }
            }
            *inspected = Inspected {
                left: input.at,
                right: match o {
                    Outcome::Match { end, .. } => end,
                    _ => input.at,
                },
                hit_end: false,
            };
        },
        None => {},
    }
    r
}

/// No match where `vm_run_c` ends with none: [`attempt_ran_c`]'s answer.
proof fn lemma_ran_nomatch<U: CodeUnit>(p: Program<U>, input: Input<'_, U>, bounds: Bounds, slots: Seq<Option<usize>>)
    requires
        exists|n: nat|
            #[trigger] vm_run_c(p, start_view(input, bounds, 0), start_config(p, input.at as int), Seq::<ChoiceC>::empty(), n)
                == Some(None::<Found>),
    ensures
        attempt_ran_c(p, input, bounds, Outcome::NoMatch, slots),
{
}

/// No match or a verb's outcome where `vm_run_cv` ends with it:
/// [`attempt_ran_cv`]'s answer.
proof fn lemma_ran_ended_cv<U: CodeUnit>(p: Program<U>, input: Input<'_, U>, bounds: Bounds, o: Outcome, slots: Seq<Option<usize>>)
    requires
        ended_out(o),
        exists|n: nat|
            #[trigger] vm_run_cv(p, start_view(input, bounds, 0), start_config(p, input.at as int), Seq::<ChoiceC>::empty(), n)
                == Some(outcome_ended(o)),
    ensures
        attempt_ran_cv(p, input, bounds, o, slots),
{
}

/// `input` with the attempt at `r`.
pub(crate) open spec fn input_at<'a, U>(input: Input<'a, U>, r: int) -> Input<'a, U> {
    Input { at: r as usize, ..input }
}

/// The attempt at `r` over `input`'s subject answers no match, as the
/// state model runs it, and the VM's limits never stop it.
pub(crate) open spec fn fails_at<U: CodeUnit>(p: Program<U>, input: Input<'_, U>, bounds: Bounds, b0: Budget, r: int) -> bool {
    &&& attempt_ran_c(p, input_at(input, r), bounds, Outcome::NoMatch, Seq::<Option<usize>>::empty())
    &&& no_limit(p, input_at(input, r), bounds, b0)
}

/// [`fails_at`] of the attempt at `r`, from the search's answer that it
/// ends with no match within the credit `k` over the search's view.
proof fn lemma_fails_at<U: CodeUnit>(p: Program<U>, input: Input<'_, U>, bounds: Bounds, b0: Budget, k: int, r: int)
    requires
        fails_c(p, start_view(input, bounds, 0), r, k),
        exec_room(p, b0, k),
        0 <= r <= usize::MAX,
    ensures
        fails_at(p, input, bounds, b0, r),
{
    let i = input_at(input, r);
    assert(start_view(i, bounds, 0) == start_view(input, bounds, 0));
    let n = choose|n: nat| n <= k && #[trigger] vm_run_c(p, start_view(input, bounds, 0), start_config(p, r), Seq::<ChoiceC>::empty(), n) == Some(None::<Found>);
    assert(i.at as int == r);
    lemma_no_limit(p, i, bounds, b0, n, k);
}

/// Whether this call's searches by the driver ([`native_search`]) may run
/// natively, as far as the program's code `b` and the subject say: a UTF
/// program whose class map has the bail class runs over any subject, its
/// code bailing (status 3) at the first unit at or above 0x80 it reads
/// (#835); another UTF program only where [`search_may_of`] says. Checked
/// once a call: when it fails, no attempt of the call is taken natively
/// either.
#[inline(always)]
pub(crate) fn search_may<U: CodeUnit>(prog: &VerifiedProgram<U>, b: &Bt<U>, input: &Input<'_, U>) -> (r: bool)
    ensures
        r ==> (prog.program().utf ==> ascii_tail(input.subject@, input.at as int) || b.spec_plan().spec_lay().lay().bail),
{
    if prog.as_program().utf && b.plan().lay().bail {
        return true;
    }
    search_may_of(prog, b, input)
}

/// Whether a search or an attempt may run natively over a UTF subject for
/// the program's code `b`, which the caller holds: the subject has every
/// unit below 0x80 from the start less the units the code reads before a
/// start on (its code answers as the VM there with no premise, BT-U's
/// `btutf::lemma_run_ascii`), at most [`ASCII_MOST`] of them.
#[inline(always)]
pub(crate) fn search_may_of<U: CodeUnit>(prog: &VerifiedProgram<U>, b: &Bt<U>, input: &Input<'_, U>) -> (r: bool)
    ensures
        r ==> (prog.program().utf ==> ascii_tail(input.subject@, input.at as int)),
{
    if prog.as_program().utf {
        let window = match U::as_bytes(input.subject) {
            Some(w) => w,
            None => return false,
        };
        let back = b.back();
        let lo = input.at.saturating_sub(back);
        if window.len().saturating_sub(lo) > ASCII_MOST {
            return false;
        }
        if !ascii_from(window, lo) {
            return false;
        }
        proof {
            lemma_ascii_units(window@, input.subject@, lo as int, input.at as int);
        }
    }
    true
}

/// [`native_search`]'s call: the credit `k`, the block filled once for
/// the search over `input.at..=hi`, the frame region, and the native
/// code's run, with the status `s` when it answered (0 or 1) or bailed at
/// the bail class (3), and the block
/// it started from. On a bail it grows the frame region when that may
/// have been the cause. Only the native buffers change.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn search_run<U: CodeUnit>(
    prog: &VerifiedProgram<U>,
    b: &Bt<U>,
    window: &[u8],
    input: &Input<'_, U>,
    bounds: &Bounds,
    bt: &mut BtScratch,
    budget: &Budget,
    fixed: usize,
    hi: usize,
    Ghost(b0): Ghost<Budget>,
) -> (r: Option<(usize, Ghost<u32>, Ghost<Seq<int>>)>)
    requires
        b.spec_prog() == prog.program(),
        specified_c(b.spec_prog()),
        budget.same_limits(&b0),
        budget.spec_match_calls() == b0.spec_match_calls() + 1,
        fixed_bytes(b.spec_prog()) <= fixed,
        input.at <= hi <= input.subject@.len(),
        window@.len() == input.subject@.len(),
        forall|i: int| 0 <= i < input.subject@.len() ==> window@[i] as u32 == #[trigger] input.subject@[i].spec_value(),
    ensures
        final(bt).on == old(bt).on,
        r matches Some((s, k, blk0)) ==> {
            &&& s <= 1 || s == 3
            &&& exec_room(b.spec_prog(), b0, k@ as int)
            &&& blk0@.len() > B_HI
            &&& blk0@[B_HI as int] == hi as int
            &&& words_hold(
                blk0@,
                k@ as int,
                input.start_offset as int,
                input.flags.notempty,
                input.flags.notempty_atstart,
                input.flags.endanchored,
                input.flags.notbol,
                input.flags.noteol,
                bounds.floor as int,
            )
            &&& bt_searched(
                b.spec_prog(),
                input.subject@,
                input.at as int,
                blk0@,
                s as int,
                u64s(final(bt).block.spec_block()),
                b.spec_plan().spec_lay(),
            )
            &&& final(bt).block.spec_block().len() == d0(b.spec_plan().spec_lay().lay()) + b.spec_plan().spec_lay().lay().data.len()
        },
{
    let plan = b.plan();
    plan.lemma_sizes();
    proof {
        // Plain, so the code's block is its own (`btcall::nl_blk`).
        if !crate::vm::spec_nl::plain_nl(b.spec_prog()) {
            lemma_no_verb_of_not(b.spec_prog());
        }
    }
    let k = match credit(prog.as_program(), budget, fixed, Ghost(b0)) {
        Some(k) => k,
        None => return None,
    };
    // As `native_attempt`: the credit covers more calls than the program
    // has instructions.
    if (k as usize) <= plan.lay().heads.len() {
        return None;
    }
    let limit = budget.heap_limit_bytes();
    let heap = limit.saturating_sub(fixed);
    let bid = b.id();
    if !bt.block.fill(
        plan,
        bid,
        input.at,
        hi,
        input.start_offset,
        input.flags.notempty,
        input.flags.notempty_atstart,
        input.flags.endanchored,
        input.flags.notbol,
        input.flags.noteol,
        bounds.floor,
        k,
        heap,
    ) {
        return None;
    }
    let wide = plan.frame_words() > 20;
    wide_in(bt, wide);
    if bt.frames.len() < FRAMES_FIRST {
        if budget::refill(&mut bt.frames, FRAMES_FIRST, 0u64).is_err() {
            wide_in(bt, wide);
            return None;
        }
    }
    let ghost blk0 = u64s(bt.block.spec_block());
    proof {
        reveal(words_hold);
        assert(calls_ok(plan.spec_lay(), blk0));
    }
    #[cfg(any(test, feature = "test-util"))]
    note_run();
    #[cfg(any(test, feature = "test-util"))]
    note_search_run();
    let s = bt.block.run(b, window, input.at, &mut bt.frames, Ghost(input.subject@));
    #[cfg(any(test, feature = "test-util"))]
    if s == 3 {
        note_bail3();
    }
    #[cfg(any(test, feature = "test-util"))]
    if s > 1 {
        note_bail();
    }
    if s != 0 && s != 1 && s != 3 {
        // As `native_attempt`: a bail but the bail class's may have been
        // the frame region filling up ([`regrow_after`]).
        if regrow_on(s) {
            regrow_after(&mut bt.frames, s, plan.frame_words(), k);
        }
        note_deep(prog, plan.frame_words(), s, bt.frames.len());
        wide_in(bt, wide);
        return None;
    }
    note_deep(prog, plan.frame_words(), s, 0);
    wide_in(bt, wide);
    Some((s, Ghost(k), Ghost(blk0)))
}

/// The search over the starts `input.at..=hi` (BT-F, docs/jit.md section
/// 3.10), answered by the program's native code `b` when this call takes
/// native attempts and the code answers: the leftmost start whose attempt
/// matches, as JF1's `lemma_find_leftmost` is for one-pass tables. The
/// block is filled once and the credit computed once, for the whole
/// search; each attempt runs within the credit (`exec_room` of `b0`, the
/// budget an attempt is handed), so none is one the VM's limits stop.
/// This is the driver's search (`exec::exec_range`): of `state` it reads
/// only the slots' length, and a match's slots are written into it from
/// the block ([`copy_match`]). The lean entry runs [`native_search_ov`]
/// instead, which leaves the slots alone.
/// `budget` is `b0` with the first attempt's match call charged; `fixed`
/// is `fixed_heap`'s. A UTF program's code runs over any subject only with
/// the bail class ([`search_may`]).
///
/// - `None`: only the native buffers changed, and the VM searches.
/// - `Some((q, NoMatch))`: every start's attempt answers no match
///   ([`fails_at`]).
/// - `Some((q, o))`, `o` a match: every attempt before `q` answers no
///   match, and the one at `q` answers `o`, its slots copied into the
///   state, within the subject.
/// - `Some((q, Skip { to }))`: every attempt before `q` answers no match,
///   and the search goes on at `to`: `q` when it is `input.at`, else the
///   first start from `q` on that starts a character, the VM's next. The
///   code bailed at the bail class with `q` undecided (status 3), or
///   matched from `input.at` inside a character.
// Inlined into its one caller (`exec::exec_range`): out of line, the
// driver's search pays a call for it.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn native_search<U: CodeUnit>(
    prog: &VerifiedProgram<U>,
    b: &Bt<U>,
    input: &Input<'_, U>,
    bounds: &Bounds,
    state: &mut MatchState,
    budget: &Budget,
    fixed: usize,
    hi: usize,
    Ghost(b0): Ghost<Budget>,
) -> (r: Option<(usize, Outcome)>)
    requires
        b.spec_prog() == prog.program(),
        bounds_fit(input, bounds),
        old(state).slots@.len() == super::prog::spec_slot_count(prog.program().captures),
        budget.same_limits(&b0),
        budget.spec_match_calls() == b0.spec_match_calls() + 1,
        fixed_bytes(prog.program()) <= fixed,
        input.at <= hi <= input.subject@.len(),
        prog.program().utf ==> ascii_tail(input.subject@, input.at as int) || b.spec_plan().spec_lay().lay().bail,
    ensures
        r is None ==> *final(state) == (MatchState { bt: final(state).bt, ..*old(state) }),
        r matches Some((q, o)) ==> {
            let p = prog.program();
            &&& *final(state) == (MatchState { bt: final(state).bt, slots: final(state).slots, ..*old(state) })
            &&& (o is Match || o is NoMatch || o is Skip)
            &&& specified_c(p)
            &&& U::WIDTH == Width::W8
            &&& input.at <= q <= hi
            &&& (bounds.end matches Some(e) ==> e == input.subject@.len())
            &&& o is NoMatch ==> forall|r: int| input.at <= r <= hi ==> #[trigger] fails_at(p, *input, *bounds, b0, r)
            &&& o matches Outcome::Skip { to } ==> q <= to <= input.subject@.len() && (forall|r: int|
                input.at <= r < q ==> #[trigger] fails_at(p, *input, *bounds, b0, r))
            &&& o is Match ==> {
                &&& forall|r: int| input.at <= r < q ==> #[trigger] fails_at(p, *input, *bounds, b0, r)
                &&& attempt_ran_c(p, input_at(*input, q as int), *bounds, o, final(state).slots@)
                &&& no_limit(p, input_at(*input, q as int), *bounds, b0)
                &&& slots_within(final(state).slots@, input.subject@.len() as int)
            }
            &&& p.utf && crate::linear::native::btutf::lazy_cut(p) ==> cut_answers(p, *input, *bounds, b0, hi as int, q as int, o, final(state).slots@)
        },
{
    // A program with a lookaround takes the driver's attempts instead
    // ([`Bt::looks`]).
    if !state.bt.on || b.looks() || bounds.partial != PartialMode::Off || prog.memo_plan().points() != 0 {
        return None;
    }
    let len = input.subject.len();
    match bounds.end {
        Some(e) if e != len => return None,
        _ => {},
    }
    let window = match U::as_bytes(input.subject) {
        Some(w) => w,
        None => return None,
    };
    let plan = b.plan();
    b.lemma_inv();
    plan.lemma_sizes();
    let (s, Ghost(k), Ghost(blk0)) = match search_run(prog, b, window, input, bounds, &mut state.bt, budget, fixed, hi, Ghost(b0)) {
        Some(r) => r,
        None => return None,
    };
    let ghost blk = u64s(state.bt.block.spec_block());
    proof {
        lemma_search_answer(
                prog.program(),
                *input,
                *bounds,
                b0,
                k as int,
                hi as int,
                blk0,
                s as int,
                blk,
                plan.spec_lay(),
            );
        if prog.program().utf && crate::linear::native::btutf::lazy_cut(prog.program()) {
            lemma_search_cut(prog.program(), *input, *bounds, b0, k as int, hi as int, blk0, s as int, blk, plan.spec_lay());
        }
    }
    if s == 0 {
        proof {
            assert(*state == (MatchState { bt: state.bt, slots: state.slots, ..*old(state) }));
        }
        #[cfg(any(test, feature = "test-util"))]
        note_search();
        return Some((hi, Outcome::NoMatch));
    }
    proof {
        assert(state.bt.block.spec_block().len() > B_AT);
    }
    let qw = state.bt.block.block()[B_AT as usize];
    if qw < input.at as u64 || qw > hi as u64 {
        return None;
    }
    let q = qw as usize;
    proof {
        assert(blk[B_AT as int] == qw as int);
        assert(blk[B_AT as int] == q as int);
    }
    // The VM tries the starts the search did not decide: from `input.at`
    // itself, or past it the first that starts a character, as its
    // bumpalong steps over whole characters (`across_char`, as the
    // driver's `next_char`).
    if s == 3 {
        // The bail class's, with `q` undecided.
        let to = if q == input.at {
            q
        } else {
            super::exec::across_char(input.subject, q)
        };
        proof {
            assert(*state == (MatchState { bt: state.bt, slots: state.slots, ..*old(state) }));
        }
        return Some((q, Outcome::Skip { to }));
    }
    // A match is at the call's own start, which the VM tries whatever its
    // unit (one inside a character, under `PCRE2_NO_UTF_CHECK`, included),
    // or at a later start that begins a character: one inside a character
    // never matches, as the next start reads its unit
    // (`btsim::sread_insns`) or a skip stops there only for the attempt to
    // read it.
    match copy_match(state.bt.block.block(), &mut state.slots, plan.lay(), len) {
        Some((start, end)) => {
            proof {
                lemma_search_match(prog.program(), *input, *bounds, b0, k as int, q as int, start, end, state.slots@, blk, plan.spec_lay());
                if prog.program().utf && crate::linear::native::btutf::lazy_cut(prog.program()) {
                    lemma_match_cut(prog.program(), *input, *bounds, b0, k as int, hi as int, q as int, start, end, state.slots@, blk0, blk, plan.spec_lay());
                }
                assert(*state == (MatchState { bt: state.bt, slots: state.slots, ..*old(state) }));
            }
            #[cfg(any(test, feature = "test-util"))]
            note_search();
            Some((q, Outcome::Match { start, end }))
        },
        None => None,
    }
}

/// [`search_run`] for the lean entry, on its own block ([`LeanBuf`]):
/// when the block holds this code's words that no call changes (the last
/// lean call filled it for the same code, [`Bt::id`]), only the call's
/// words are written ([`refill_block`]); else it is filled. After a call
/// that answered, the block keeps those words (`btcall::bt_kept`); after
/// a bail it is kept for no code.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn lean_run<U: CodeUnit>(
    prog: &VerifiedProgram<U>,
    b: &Bt<U>,
    window: &[u8],
    input: &Input<'_, U>,
    bounds: &Bounds,
    bt: &mut BtScratch,
    budget: &Budget,
    fixed: usize,
    hi: usize,
    Ghost(b0): Ghost<Budget>,
) -> (r: Option<(usize, Ghost<u32>, Ghost<Seq<int>>)>)
    requires
        b.spec_prog() == prog.program(),
        specified_c(b.spec_prog()),
        budget.same_limits(&b0),
        budget.spec_match_calls() == b0.spec_match_calls() + 1,
        fixed_bytes(b.spec_prog()) <= fixed,
        input.at <= hi <= input.subject@.len(),
        window@.len() == input.subject@.len(),
        forall|i: int| 0 <= i < input.subject@.len() ==> window@[i] as u32 == #[trigger] input.subject@[i].spec_value(),
    ensures
        r matches Some((s, k, blk0)) ==> {
            &&& s <= 1
            &&& exec_room(b.spec_prog(), b0, k@ as int)
            &&& blk0@.len() > B_HI
            &&& blk0@[B_HI as int] == hi as int
            &&& words_hold(
                blk0@,
                k@ as int,
                input.start_offset as int,
                input.flags.notempty,
                input.flags.notempty_atstart,
                input.flags.endanchored,
                input.flags.notbol,
                input.flags.noteol,
                bounds.floor as int,
            )
            &&& bt_searched(
                b.spec_prog(),
                input.subject@,
                input.at as int,
                blk0@,
                s as int,
                u64s(final(bt).lean.spec_block()),
                b.spec_plan().spec_lay(),
            )
            &&& final(bt).lean.spec_block().len() == d0(b.spec_plan().spec_lay().lay()) + b.spec_plan().spec_lay().lay().data.len()
        },
{
    let plan = b.plan();
    plan.lemma_sizes();
    proof {
        // Plain, so the code's block is its own (`btcall::nl_blk`).
        if !crate::vm::spec_nl::plain_nl(b.spec_prog()) {
            lemma_no_verb_of_not(b.spec_prog());
        }
    }
    let k = match credit(prog.as_program(), budget, fixed, Ghost(b0)) {
        Some(k) => k,
        None => return None,
    };
    // As `native_attempt`: the credit covers more calls than the program
    // has instructions.
    if (k as usize) <= plan.lay().heads.len() {
        return None;
    }
    let limit = budget.heap_limit_bytes();
    let heap = limit.saturating_sub(fixed);
    let bid = b.id();
    if !bt.lean.fill(
        plan,
        bid,
        input.at,
        hi,
        input.start_offset,
        input.flags.notempty,
        input.flags.notempty_atstart,
        input.flags.endanchored,
        input.flags.notbol,
        input.flags.noteol,
        bounds.floor,
        k,
        heap,
    ) {
        return None;
    }
    let wide = plan.frame_words() > 20;
    wide_in(bt, wide);
    if bt.frames.len() < FRAMES_FIRST {
        if budget::refill(&mut bt.frames, FRAMES_FIRST, 0u64).is_err() {
            wide_in(bt, wide);
            return None;
        }
    }
    let ghost blk0 = u64s(bt.lean.spec_block());
    proof {
        reveal(words_hold);
        assert(calls_ok(plan.spec_lay(), blk0));
    }
    #[cfg(any(test, feature = "test-util"))]
    note_run();
    #[cfg(any(test, feature = "test-util"))]
    note_search_run();
    let s = bt.lean.run(b, window, input.at, &mut bt.frames, Ghost(input.subject@));
    #[cfg(any(test, feature = "test-util"))]
    if s == 3 {
        note_bail3();
    }
    #[cfg(any(test, feature = "test-util"))]
    if s > 1 {
        note_bail();
    }
    if s > 1 {
        // As `native_attempt`: a bail but the bail class's may have been
        // the frame region filling up ([`regrow_after`]).
        if regrow_on(s) {
            regrow_after(&mut bt.frames, s, plan.frame_words(), k);
        }
        note_deep(prog, plan.frame_words(), s, bt.frames.len());
        wide_in(bt, wide);
        return None;
    }
    note_deep(prog, plan.frame_words(), s, 0);
    wide_in(bt, wide);
    Some((s, Ghost(k), Ghost(blk0)))
}

/// [`native_search`] for the lean entry (BT-E, `exec::exec_lean_range`),
/// on its kept block ([`lean_run`]): the same search, with a match's
/// slots given as the ghost sequence [`match_words`] reads from the block
/// and only the native buffers `bt` changed. The entry writes the groups
/// to the ovector straight from the block (`driver::fill_ovector_block`);
/// no `MatchState` slot is written. Its body repeats [`native_search`]'s
/// but for that last step: written as this search plus [`write_slots`],
/// `native_search` cost the driver's search 3 to 8 more instructions a
/// call (kab, kalt, kbar, Mac). The word checks are one copy,
/// [`match_words`], which [`copy_match`] runs.
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub(crate) fn native_search_ov<U: CodeUnit>(
    prog: &VerifiedProgram<U>,
    b: &Bt<U>,
    input: &Input<'_, U>,
    bounds: &Bounds,
    bt: &mut BtScratch,
    budget: &Budget,
    fixed: usize,
    hi: usize,
    Ghost(b0): Ghost<Budget>,
) -> (r: Option<(usize, Outcome, Ghost<Seq<Option<usize>>>)>)
    requires
        b.spec_prog() == prog.program(),
        bounds_fit(input, bounds),
        budget.same_limits(&b0),
        budget.spec_match_calls() == b0.spec_match_calls() + 1,
        fixed_bytes(prog.program()) <= fixed,
        input.at <= hi <= input.subject@.len(),
        prog.program().utf ==> ascii_tail(input.subject@, input.at as int),
    ensures
        r matches Some((q, o, slots)) ==> {
            let p = prog.program();
            &&& (o is Match || o is NoMatch)
            &&& specified_c(p) || specified_cl(p) || specified_cg(p)
            &&& bounds.partial == PartialMode::Off
            &&& input.at <= q <= hi
            &&& (bounds.end matches Some(e) ==> e == input.subject@.len())
            &&& o is NoMatch ==> forall|r: int| input.at <= r <= hi ==> #[trigger] fails_at(p, *input, *bounds, b0, r)
            &&& o is Match ==> {
                &&& forall|r: int| input.at <= r < q ==> #[trigger] fails_at(p, *input, *bounds, b0, r)
                &&& attempt_ran_c(p, input_at(*input, q as int), *bounds, o, slots@)
                &&& no_limit(p, input_at(*input, q as int), *bounds, b0)
                &&& slots_within(slots@, input.subject@.len() as int)
                &&& final(bt).lean.spec_block().len() > V0 + slots@.len()
                &&& slots@.len() == spec_slot_count(p.captures)
                &&& (o matches Outcome::Match { start, end } ==> forall|j: int|
                    0 <= j < slots@.len() ==> #[trigger] slots@[j] == slot_val(j, start, end, final(bt).lean.spec_block()[V0 + j]))
            }
        },
{
    // A program with a lookaround takes the driver's attempts instead
    // ([`Bt::looks`]): they keep the driver's literal prefilter, which
    // this search has not.
    if b.looks() || bounds.partial != PartialMode::Off || prog.memo_plan().points() != 0 {
        return None;
    }
    let len = input.subject.len();
    match bounds.end {
        Some(e) if e != len => return None,
        _ => {},
    }
    let window = match U::as_bytes(input.subject) {
        Some(w) => w,
        None => return None,
    };
    let plan = b.plan();
    b.lemma_inv();
    plan.lemma_sizes();
    let (s, Ghost(k), Ghost(blk0)) = match lean_run(prog, b, window, input, bounds, bt, budget, fixed, hi, Ghost(b0)) {
        Some(r) => r,
        None => return None,
    };
    let block = bt.lean.block();
    proof {
        lemma_search_answer(
            prog.program(),
            *input,
            *bounds,
            b0,
            k as int,
            hi as int,
            blk0,
            s as int,
            u64s(block@),
            plan.spec_lay(),
        );
    }
    if s == 0 {
        #[cfg(any(test, feature = "test-util"))]
        note_search();
        return Some((hi, Outcome::NoMatch, Ghost(Seq::empty())));
    }
    let ghost blk = u64s(block@);
    let q = block[B_AT as usize] as usize;
    match match_words(block, plan.lay(), len) {
        Some((start, end, slots)) => {
            proof {
                assert(blk[B_AT as int] == q as int);
                lemma_search_match(prog.program(), *input, *bounds, b0, k as int, q as int, start, end, slots@, blk, plan.spec_lay());
            }
            #[cfg(any(test, feature = "test-util"))]
            note_search();
            Some((q, Outcome::Match { start, end }, slots))
        },
        None => None,
    }
}

/// What a native status `s` with the block `blk` says of the search over
/// the starts `input.at..=hi` (`bt_searched` at the search's view,
/// `start_view(input, bounds, 0)`, which the block `blk0` describes): with
/// 0 every start's attempt fails, with 1 every one before the block's
/// `B_AT` fails and the one there finds the block's match, each within
/// the credit `k`, and none one the VM's limits stop ([`fails_at`]).
#[verifier::spinoff_prover]
proof fn lemma_search_answer<U: CodeUnit>(
    p: Program<U>,
    input: Input<'_, U>,
    bounds: Bounds,
    b0: Budget,
    k: int,
    hi: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
    l: BtLayout,
)
    requires
        specified_c(p) || specified_cl(p) || specified_cg(p),
        bt_searched(p, input.subject@, input.at as int, blk0, s, blk, l),
        // No mark-setting verb: such a program's answer is
        // [`lemma_native_answer_cm`]'s ([`attempt_mark`]'s route).
        !crate::linear::native::btskipn::mk(p),
        p.utf ==> ascii_tail(input.subject@, input.at as int) || l.lay().bail,
        s == 0 || s == 1 || s == 3,
        bounds_fit(&input, &bounds),
        bounds.end matches Some(e) ==> e as int == input.subject@.len(),
        blk0.len() > B_HI,
        blk0[B_HI as int] == hi,
        words_hold(
            blk0,
            k,
            input.start_offset as int,
            input.flags.notempty,
            input.flags.notempty_atstart,
            input.flags.endanchored,
            input.flags.notbol,
            input.flags.noteol,
            bounds.floor as int,
        ),
        exec_room(p, b0, k),
        hi <= input.subject@.len(),
        hi <= usize::MAX,
    ensures
        s == 0 ==> forall|r: int| input.at <= r <= hi ==> #[trigger] fails_at(p, input, bounds, b0, r),
        s == 1 ==> {
            &&& input.at <= blk[B_AT as int] <= hi
            &&& forall|r: int| input.at <= r < blk[B_AT as int] ==> #[trigger] fails_at(p, input, bounds, b0, r)
            &&& finds_c(p, start_view(input, bounds, 0), blk[B_AT as int], k, bt_found(l.lay(), blk))
        },
        s == 3 ==> input.at <= blk[B_AT as int] <= hi && forall|r: int| input.at <= r < blk[B_AT as int] ==> #[trigger] fails_at(p, input, bounds, b0, r),
        blk0[B_CALLS as int] == k,
        p.utf && crate::linear::native::btutf::lazy_cut(p) ==> cut_searched(p, start_view(input, bounds, 0), input.at as int, blk0, s, blk, l),
{
    reveal(words_hold);
    reveal(ascii_tail);
    let v = start_view(input, bounds, 0);
    let end: int = match bounds.end {
        Some(e) => e as int,
        None => input.subject@.len() as int,
    };
    assert(end == input.subject@.len());
    assert(v.s =~= input.subject@);
    assert(view_fits(v, input.subject@, blk0));
    lemma_no_verb_of(p);
    lemma_bt_searched_at(p, input.subject@, input.at as int, blk0, s, blk, l, v);
    if s == 0 {
        assert forall|r: int| input.at <= r <= hi implies #[trigger] fails_at(p, input, bounds, b0, r) by {
            assert(fails_c(p, v, r, k));
            lemma_fails_at(p, input, bounds, b0, k, r);
        }
    } else {
        assert forall|r: int| input.at <= r < blk[B_AT as int] implies #[trigger] fails_at(p, input, bounds, b0, r) by {
            assert(fails_c(p, v, r, k));
            lemma_fails_at(p, input, bounds, b0, k, r);
        }
    }
}

/// `bounds` with the window ending at `f`: the eager bounds of a
/// `PCRE2_MATCH_INVALID_UTF` first fragment that ends there (#835).
pub(crate) open spec fn cut_bounds(bounds: Bounds, f: int) -> Bounds {
    Bounds { end: Some(f as usize), ..bounds }
}

/// Where a lazy `PCRE2_MATCH_INVALID_UTF` first fragment of `input` may
/// end for the native search's answers to be its (#835): at or past the
/// search's start, at a unit at or above 0x80 (as the first unit of a
/// malformation is) or the subject's end, and without `ENDANCHORED`.
pub(crate) open spec fn cut_at<U: CodeUnit>(input: Input<'_, U>, f: int) -> bool {
    &&& input.at <= f <= input.subject@.len()
    &&& f < input.subject@.len() ==> input.subject@[f].spec_value() >= 0x80
    &&& !input.flags.endanchored
}

/// The native search's answer `o` at `q` over the whole subject is the
/// first fragment's for every end `f` it may have ([`cut_at`], #835): the
/// attempts it decided up to `f` answer the same over the fragment's
/// bounds ([`cut_bounds`]), and a match from a start by `f` is the
/// fragment's.
pub(crate) closed spec fn cut_answers<U: CodeUnit>(
    p: Program<U>,
    input: Input<'_, U>,
    bounds: Bounds,
    b0: Budget,
    hi: int,
    q: int,
    o: Outcome,
    slots: Seq<Option<usize>>,
) -> bool {
    forall|f: int|
        #[trigger] cut_at(input, f) ==> {
            let cb = cut_bounds(bounds, f);
            &&& o is NoMatch ==> forall|r: int| input.at <= r <= hi && r <= f ==> #[trigger] fails_at(p, input, cb, b0, r)
            &&& o is Skip ==> forall|r: int| input.at <= r < q && r <= f ==> #[trigger] fails_at(p, input, cb, b0, r)
            &&& o is Match && q <= f ==> {
                &&& forall|r: int| input.at <= r < q ==> #[trigger] fails_at(p, input, cb, b0, r)
                &&& attempt_ran_c(p, input_at(input, q), cb, o, slots)
                &&& no_limit(p, input_at(input, q), cb, b0)
            }
        }
}

/// The view of the fragment cut at `f` is the whole view cut there.
proof fn lemma_cut_view<U: CodeUnit>(input: Input<'_, U>, bounds: Bounds, f: int)
    requires
        bounds.end matches Some(e) ==> e as int == input.subject@.len(),
        cut_at(input, f),
        input.subject@.len() <= usize::MAX,
    ensures
        start_view(input, cut_bounds(bounds, f), 0) == cut_view(start_view(input, bounds, 0), f),
        cut_fits(start_view(input, bounds, 0), f),
{
    let v = start_view(input, bounds, 0);
    let w = start_view(input, cut_bounds(bounds, f), 0);
    assert((f as usize) as int == f);
    assert(v.s =~= input.subject@);
    assert(w.s =~= v.s.subrange(0, f));
    assert(w == cut_view(v, f));
}

/// [`lemma_search_answer`] over the fragment cut at each end `f` the
/// search's first fragment may have ([`cut_answers`]' attempts), from
/// [`cut_searched`].
#[verifier::spinoff_prover]
proof fn lemma_search_cut<U: CodeUnit>(
    p: Program<U>,
    input: Input<'_, U>,
    bounds: Bounds,
    b0: Budget,
    k: int,
    hi: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
    l: BtLayout,
)
    requires
        cut_searched(p, start_view(input, bounds, 0), input.at as int, blk0, s, blk, l),
        bounds.end matches Some(e) ==> e as int == input.subject@.len(),
        blk0.len() > B_HI && blk0.len() > B_CALLS,
        blk0[B_HI as int] == hi,
        blk0[B_CALLS as int] == k,
        exec_room(p, b0, k),
        hi <= input.subject@.len() <= usize::MAX,
    ensures
        forall|f: int|
            #[trigger] cut_at(input, f) ==> {
                let cb = cut_bounds(bounds, f);
                let x = blk[B_AT as int];
                &&& s == 0 ==> forall|r: int| input.at <= r <= hi && r <= f ==> #[trigger] fails_at(p, input, cb, b0, r)
                &&& s == 3 ==> forall|r: int| input.at <= r < x && r <= f ==> #[trigger] fails_at(p, input, cb, b0, r)
                &&& s == 1 && x <= f ==> (forall|r: int| input.at <= r < x ==> #[trigger] fails_at(p, input, cb, b0, r))
                    && finds_c(p, start_view(input, cb, 0), x, k, bt_found(l.lay(), blk))
            },
{
    let v = start_view(input, bounds, 0);
    assert forall|f: int| #[trigger] cut_at(input, f) implies {
        let cb = cut_bounds(bounds, f);
        let x = blk[B_AT as int];
        &&& s == 0 ==> forall|r: int| input.at <= r <= hi && r <= f ==> #[trigger] fails_at(p, input, cb, b0, r)
        &&& s == 3 ==> forall|r: int| input.at <= r < x && r <= f ==> #[trigger] fails_at(p, input, cb, b0, r)
        &&& s == 1 && x <= f ==> (forall|r: int| input.at <= r < x ==> #[trigger] fails_at(p, input, cb, b0, r))
            && finds_c(p, start_view(input, cb, 0), x, k, bt_found(l.lay(), blk))
    } by {
        let cb = cut_bounds(bounds, f);
        lemma_cut_view(input, bounds, f);
        assert(cut_fits(v, f) && input.at as int <= f);
        let x = blk[B_AT as int];
        if s == 0 {
            assert forall|r: int| input.at <= r <= hi && r <= f implies #[trigger] fails_at(p, input, cb, b0, r) by {
                assert(fails_c(p, cut_view(v, f), r, k));
                lemma_fails_at(p, input, cb, b0, k, r);
            }
        }
        if s == 3 {
            assert forall|r: int| input.at <= r < x && r <= f implies #[trigger] fails_at(p, input, cb, b0, r) by {
                assert(fails_c(p, cut_view(v, f), r, k));
                lemma_fails_at(p, input, cb, b0, k, r);
            }
        }
        if s == 1 && x <= f {
            assert forall|r: int| input.at <= r < x implies #[trigger] fails_at(p, input, cb, b0, r) by {
                assert(fails_c(p, cut_view(v, f), r, k));
                lemma_fails_at(p, input, cb, b0, k, r);
            }
        }
    }
}

/// The match the search found at `q`, copied into `slots`: the attempt at
/// `q` answers it ([`attempt_ran_c`]), and the VM's limits never stop it.
#[verifier::spinoff_prover]
proof fn lemma_search_match<U: CodeUnit>(
    p: Program<U>,
    input: Input<'_, U>,
    bounds: Bounds,
    b0: Budget,
    k: int,
    q: int,
    start: usize,
    end: usize,
    slots: Seq<Option<usize>>,
    blk: Seq<int>,
    l: BtLayout,
)
    requires
        finds_c(p, start_view(input, bounds, 0), q, k, bt_found(l.lay(), blk)),
        copied(l, blk, slots, start, end, input.subject@.len() as int),
        exec_room(p, b0, k),
        0 <= q <= usize::MAX,
    ensures
        attempt_ran_c(p, input_at(input, q), bounds, Outcome::Match { start, end }, slots),
        no_limit(p, input_at(input, q), bounds, b0),
{
    let v = start_view(input, bounds, 0);
    let f = bt_found(l.lay(), blk);
    let iq = input_at(input, q);
    assert(start_view(iq, bounds, 0) == v);
    assert(iq.at as int == q);
    let n = choose|n: nat| n <= k && #[trigger] vm_run_c(p, v, start_config(p, q), Seq::<ChoiceC>::empty(), n) == Some(Some(f));
    assert(f == (start as int, end as int, f.2));
    lemma_ran_match(p, iq, bounds, start, end, slots, n, f.2);
    lemma_no_limit(p, iq, bounds, b0, n, k);
}

/// [`lemma_search_match`] over the fragment cut at each end `f` at or past
/// the match's start ([`cut_answers`], #835).
#[verifier::spinoff_prover]
proof fn lemma_match_cut<U: CodeUnit>(
    p: Program<U>,
    input: Input<'_, U>,
    bounds: Bounds,
    b0: Budget,
    k: int,
    hi: int,
    q: int,
    start: usize,
    end: usize,
    slots: Seq<Option<usize>>,
    blk0: Seq<int>,
    blk: Seq<int>,
    l: BtLayout,
)
    requires
        forall|f: int|
            #[trigger] cut_at(input, f) ==> (q <= f ==> (forall|r: int|
                input.at <= r < q ==> #[trigger] fails_at(p, input, cut_bounds(bounds, f), b0, r)) && finds_c(
                p,
                start_view(input, cut_bounds(bounds, f), 0),
                q,
                k,
                bt_found(l.lay(), blk),
            )),
        copied(l, blk, slots, start, end, input.subject@.len() as int),
        exec_room(p, b0, k),
        0 <= q <= usize::MAX,
    ensures
        cut_answers(p, input, bounds, b0, hi, q, Outcome::Match { start, end }, slots),
{
    let o = Outcome::Match { start, end };
    assert forall|f: int| #[trigger] cut_at(input, f) implies {
        let cb = cut_bounds(bounds, f);
        &&& o is NoMatch ==> forall|r: int| input.at <= r <= hi && r <= f ==> #[trigger] fails_at(p, input, cb, b0, r)
        &&& o is Skip ==> forall|r: int| input.at <= r < q && r <= f ==> #[trigger] fails_at(p, input, cb, b0, r)
        &&& o is Match && q <= f ==> {
            &&& forall|r: int| input.at <= r < q ==> #[trigger] fails_at(p, input, cb, b0, r)
            &&& attempt_ran_c(p, input_at(input, q), cb, o, slots)
            &&& no_limit(p, input_at(input, q), cb, b0)
        }
    } by {
        if q <= f {
            lemma_search_match(p, input, cut_bounds(bounds, f), b0, k, q, start, end, slots, blk, l);
        }
    }
}

/// [`attempt_ran_c`] of a match from its run and its slots.
proof fn lemma_ran_match<U: CodeUnit>(
    p: Program<U>,
    input: Input<'_, U>,
    bounds: Bounds,
    start: usize,
    end: usize,
    slots: Seq<Option<usize>>,
    n: nat,
    sl: Seq<Option<int>>,
)
    requires
        vm_run_c(p, start_view(input, bounds, 0), start_config(p, input.at as int), Seq::<ChoiceC>::empty(), n) == Some(
            Some((start as int, end as int, sl)),
        ),
        slots_c(slots) == sl.update(0, Some(start as int)).update(1, Some(end as int)),
    ensures
        attempt_ran_c(p, input, bounds, Outcome::Match { start, end }, slots),
{
    let v = start_view(input, bounds, 0);
    let c0 = start_config(p, input.at as int);
    let e = Seq::<ChoiceC>::empty();
    let o = Outcome::Match { start, end };
    if let Outcome::Match { start: s0, end: e0 } = o {
        assert(s0 == start && e0 == end);
        assert(vm_run_c(p, v, c0, e, n) == Some(Some((s0 as int, e0 as int, sl))));
        assert(slots_c(slots) == sl.update(0, Some(s0 as int)).update(1, Some(e0 as int)));
    }
}

/// [`lemma_ran_match`] for a program with verbs (BT-verbs): a match the
/// run with verbs (`vm_run_cv`) reports from the attempt's start, its
/// slots with group 0's pair written over them.
proof fn lemma_ran_match_cv<U: CodeUnit>(
    p: Program<U>,
    input: Input<'_, U>,
    bounds: Bounds,
    start: usize,
    end: usize,
    slots: Seq<Option<usize>>,
    n: nat,
    sl: Seq<Option<int>>,
)
    requires
        vm_run_cv(p, start_view(input, bounds, 0), start_config(p, input.at as int), Seq::<ChoiceC>::empty(), n) == Some(
            Ended::Match((start as int, end as int, sl)),
        ),
        slots_c(slots) == sl.update(0, Some(start as int)).update(1, Some(end as int)),
    ensures
        attempt_ran_cv(p, input, bounds, Outcome::Match { start, end }, slots),
{
    let v = start_view(input, bounds, 0);
    let c0 = start_config(p, input.at as int);
    let e = Seq::<ChoiceC>::empty();
    let o = Outcome::Match { start, end };
    if let Outcome::Match { start: s0, end: e0 } = o {
        assert(s0 == start && e0 == end);
        assert(vm_run_cv(p, v, c0, e, n) == Some(Ended::Match((s0 as int, e0 as int, sl))));
        assert(slots_c(slots) == sl.update(0, Some(s0 as int)).update(1, Some(e0 as int)));
    }
}

/// [`lemma_native_answer`] for a program with verbs (BT-verbs): the run
/// with verbs (`vm_run_cv`) ends with the block's match for status 1,
/// and for status 0 with no match or the verb's outcome the block
/// carries (`btcall::verb_ended`), within the credit `k`, so that the
/// VM's limits never stop that run ([`no_limit_cv`]).
proof fn lemma_native_answer_cv<U: CodeUnit>(
    p: Program<U>,
    input: Input<'_, U>,
    bounds: Bounds,
    b0: Budget,
    k: int,
    blk0: Seq<int>,
    s: int,
    blk: Seq<int>,
    l: BtLayout,
)
    requires
        !crate::vm::spec_nl::plain_nl(p),
        p.utf ==> l.lay().bail,
        // BT-scs: the dispatch runs no code that narrows the view under
        // `NOTEOL` (`attempt_in`).
        l.lay().scs ==> !input.flags.noteol,
        bt_searched(p, input.subject@, input.at as int, blk0, s, blk, l),
        // No mark-setting verb: such a program's answer is
        // [`lemma_native_answer_cm`]'s ([`attempt_mark`]'s route).
        !crate::linear::native::btskipn::mk(p),
        s == 0 || s == 1,
        bounds_fit(&input, &bounds),
        bounds.end matches Some(e) ==> e as int == input.subject@.len(),
        blk0.len() > B_HI,
        blk0[B_HI as int] == input.at as int,
        words_hold(
            blk0,
            k,
            input.start_offset as int,
            input.flags.notempty,
            input.flags.notempty_atstart,
            input.flags.endanchored,
            input.flags.notbol,
            input.flags.noteol,
            bounds.floor as int,
        ),
        exec_room(p, b0, k),
    ensures
        no_limit_cv(p, input, bounds, b0),
        s == 0 ==> exists|n: nat|
            #[trigger] vm_run_cv(p, start_view(input, bounds, 0), start_config(p, input.at as int), Seq::<ChoiceC>::empty(), n)
                == Some(verb_ended(blk)),
        s == 1 ==> exists|n: nat|
            #[trigger] vm_run_cv(p, start_view(input, bounds, 0), start_config(p, input.at as int), Seq::<ChoiceC>::empty(), n)
                == Some(Ended::Match(bt_found(l.lay(), blk))),
{
    reveal(words_hold);
    let v = start_view(input, bounds, 0);
    let at = input.at as int;
    let end: int = match bounds.end {
        Some(e) => e as int,
        None => input.subject@.len() as int,
    };
    assert(end == input.subject@.len());
    assert(v.s =~= input.subject@);
    assert(view_fits(v, input.subject@, blk0));
    // In UTF mode the code has the bail class and the view's floor is at
    // most the start (BT-u-cv).
    assert(crate::linear::native::btcall::utf_view(p, v, at, l.lay().bail));
    assert(crate::linear::native::btcall::scs_call(l, blk0, v));
    lemma_verb_searched_at(p, input.subject@, at, blk0, s, blk, l, v);
    let c0 = start_config(p, at);
    let o = if s == 0 {
        verb_ended(blk)
    } else {
        Ended::Match(bt_found(l.lay(), blk))
    };
    assert(start_config(p, at) == c0);
    let n = choose|n: nat| n <= k && #[trigger] vm_run_cv(p, v, c0, Seq::<ChoiceC>::empty(), n) == Some(o);
    lemma_no_limit_cv(p, input, bounds, b0, n, k);
}

/// [`no_limit_cv`] from a run with verbs that ended within `n <= k`
/// steps, with [`exec_room`] of `k`.
proof fn lemma_no_limit_cv<U: CodeUnit>(p: Program<U>, input: Input<'_, U>, bounds: Bounds, b0: Budget, n: nat, k: int)
    requires
        n <= k,
        exec_room(p, b0, k),
        vm_run_cv(p, start_view(input, bounds, 0), start_config(p, input.at as int), Seq::<ChoiceC>::empty(), n) is Some,
    ensures
        no_limit_cv(p, input, bounds, b0),
{
    lemma_room_le(p, b0, n as int, k);
    assert forall|e: i32| #![trigger limit_code(e)] limit_code(e) implies !exists|m: nat|
        #[trigger] vm_run_cv(p, start_view(input, bounds, 0), start_config(p, input.at as int), Seq::<ChoiceC>::empty(), m)
            is None && exec_over(p, b0, e, m as int) by {
        lemma_exec_room_cv(p, start_view(input, bounds, 0), start_config(p, input.at as int), b0, e, n);
    }
}

/// The native answer is the VM's for a program with the unnamed verbs
/// (BT-verbs, JIT1.md statement 25): for a native attempt's answer `o`
/// with `slots` ([`native_attempt`]'s verb clause), any result `vm` that
/// `exec_inner`'s VM path could return for the same attempt and budget
/// (its ensures, for a `specified_cv` program) is no limit error, and a
/// match, no match or verb's outcome the same as `o`, a match with the
/// same slots in the state model.
pub(crate) proof fn lemma_native_is_the_vm_cv<U: CodeUnit>(
    p: Program<U>,
    input: Input<'_, U>,
    bounds: Bounds,
    b0: Budget,
    o: Outcome,
    slots: Seq<Option<usize>>,
    vm: Result<Outcome, i32>,
    vslots: Seq<Option<usize>>,
)
    requires
        attempt_ran_cv(p, input, bounds, o, slots),
        no_limit_cv(p, input, bounds, b0),
        vm matches Ok(v) ==> attempt_ran_cv(p, input, bounds, v, vslots),
        vm matches Err(e) ==> limit_code(e) ==> exists|n: nat| #[trigger] vm_run_cv(
            p,
            start_view(input, bounds, 0),
            start_config(p, input.at as int),
            Seq::<ChoiceC>::empty(),
            n,
        ) is None && exec_over(p, b0, e, n as int),
    ensures
        vm matches Err(e) ==> !limit_code(e),
        vm matches Ok(v) ==> v == o && (v is Match ==> slots_c(vslots) == slots_c(slots)),
{
    let w = start_view(input, bounds, 0);
    let c0 = start_config(p, input.at as int);
    let e0 = Seq::<ChoiceC>::empty();
    if let Err(e) = vm {
        if limit_code(e) {
            assert(limit_code(e));
        }
    }
    let n2 = match o {
        Outcome::Match { start: s2, end: e2 } => {
            let (n, sl) = choose|n: nat, sl: Seq<Option<int>>|
                vm_run_cv(p, w, c0, e0, n) == Some(Ended::Match((s2 as int, e2 as int, sl)))
                    && slots_c(slots) == sl.update(0, Some(s2 as int)).update(1, Some(e2 as int));
            n
        },
        _ => choose|n: nat| vm_run_cv(p, w, c0, e0, n) == Some(outcome_ended(o)),
    };
    assert(vm_run_cv(p, w, c0, e0, n2) is Some);
    if let Ok(v) = vm {
        match v {
            Outcome::Match { start: s1, end: e1 } => {
                let (n1, sl1) = choose|n: nat, sl: Seq<Option<int>>|
                    vm_run_cv(p, w, c0, e0, n) == Some(Ended::Match((s1 as int, e1 as int, sl)))
                        && slots_c(vslots) == sl.update(0, Some(s1 as int)).update(1, Some(e1 as int));
                super::spec::lemma_run_cv_unique(p, w, c0, e0, n1, n2);
                if let Outcome::Match { start: s2, end: e2 } = o {
                    let (m2, sl2) = choose|n: nat, sl: Seq<Option<int>>|
                        vm_run_cv(p, w, c0, e0, n) == Some(Ended::Match((s2 as int, e2 as int, sl)))
                            && slots_c(slots) == sl.update(0, Some(s2 as int)).update(1, Some(e2 as int));
                    super::spec::lemma_run_cv_unique(p, w, c0, e0, n1, m2);
                    assert(s1 == s2 && e1 == e2 && sl1 == sl2);
                } else {
                    assert(ended_out(o));
                }
            },
            _ => {
                assert(ended_out(v));
                let n1 = choose|n: nat| vm_run_cv(p, w, c0, e0, n) == Some(outcome_ended(v));
                super::spec::lemma_run_cv_unique(p, w, c0, e0, n1, n2);
                if let Outcome::Match { .. } = o {
                } else {
                    assert(ended_out(o));
                    assert(outcome_ended(v) == outcome_ended(o));
                    assert(v == o);
                }
            },
        }
    }
}

/// [`no_limit`] from a run that ended within `n <= k` steps, with
/// [`exec_room`] of `k`.
proof fn lemma_no_limit<U: CodeUnit>(p: Program<U>, input: Input<'_, U>, bounds: Bounds, b0: Budget, n: nat, k: int)
    requires
        n <= k,
        exec_room(p, b0, k),
        vm_run_c(p, start_view(input, bounds, 0), start_config(p, input.at as int), Seq::<ChoiceC>::empty(), n) is Some,
    ensures
        no_limit(p, input, bounds, b0),
{
    lemma_room_le(p, b0, n as int, k);
    assert forall|e: i32| #![trigger limit_code(e)] limit_code(e) implies !exists|m: nat|
        #[trigger] vm_run_c(p, start_view(input, bounds, 0), start_config(p, input.at as int), Seq::<ChoiceC>::empty(), m)
            is None && exec_over(p, b0, e, m as int) by {
        lemma_exec_room(p, start_view(input, bounds, 0), start_config(p, input.at as int), b0, e, n);
    }
}

/// The native answer is the VM's (JIT1.md statement 14): for a native
/// attempt's answer `o` with `slots` ([`native_attempt`]'s ensures), any
/// result `vm` that `exec_inner`'s VM path could return for the same
/// attempt and budget (its ensures, for a `specified_c` program) is no
/// limit error, and a match or no match the same as `o`, a match with the
/// same slots in the state model.
pub(crate) proof fn lemma_native_is_the_vm_s<U: CodeUnit>(
    p: Program<U>,
    input: Input<'_, U>,
    bounds: Bounds,
    b0: Budget,
    o: Outcome,
    slots: Seq<Option<usize>>,
    vm: Result<Outcome, i32>,
    vslots: Seq<Option<usize>>,
)
    requires
        o is Match || o is NoMatch,
        attempt_ran_c(p, input, bounds, o, slots),
        no_limit(p, input, bounds, b0),
        vm matches Ok(v) ==> attempt_ran_c(p, input, bounds, v, vslots),
        vm matches Err(e) ==> limit_code(e) ==> exists|n: nat| #[trigger] vm_run_c(
            p,
            start_view(input, bounds, 0),
            start_config(p, input.at as int),
            Seq::<ChoiceC>::empty(),
            n,
        ) is None && exec_over(p, b0, e, n as int),
    ensures
        vm matches Err(e) ==> !limit_code(e),
        vm matches Ok(v) ==> (v is Match || v is NoMatch) ==> v == o && (v is Match ==> slots_c(vslots) == slots_c(slots)),
{
    let w = start_view(input, bounds, 0);
    let c0 = start_config(p, input.at as int);
    let e0 = Seq::<ChoiceC>::empty();
    if let Err(e) = vm {
        if limit_code(e) {
            assert(limit_code(e));
        }
    }
    let n2 = match o {
        Outcome::Match { start: s2, end: e2 } => {
            assert(exists|n: nat, sl: Seq<Option<int>>|
                vm_run_c(p, w, c0, e0, n) == Some(Some((s2 as int, e2 as int, sl)))
                    && slots_c(slots) == sl.update(0, Some(s2 as int)).update(1, Some(e2 as int)));
            let (n, sl) = choose|n: nat, sl: Seq<Option<int>>|
                vm_run_c(p, w, c0, e0, n) == Some(Some((s2 as int, e2 as int, sl)))
                    && slots_c(slots) == sl.update(0, Some(s2 as int)).update(1, Some(e2 as int));
            n
        },
        _ => {
            assert(exists|n: nat| vm_run_c(p, w, c0, e0, n) == Some(None::<Found>));
            choose|n: nat| vm_run_c(p, w, c0, e0, n) == Some(None::<Found>)
        },
    };
    if let Ok(v) = vm {
        match v {
            Outcome::Match { start: s1, end: e1 } => {
                assert(exists|n: nat, sl: Seq<Option<int>>|
                    vm_run_c(p, w, c0, e0, n) == Some(Some((s1 as int, e1 as int, sl)))
                        && slots_c(vslots) == sl.update(0, Some(s1 as int)).update(1, Some(e1 as int)));
                let (n1, sl1) = choose|n: nat, sl: Seq<Option<int>>|
                    vm_run_c(p, w, c0, e0, n) == Some(Some((s1 as int, e1 as int, sl)))
                        && slots_c(vslots) == sl.update(0, Some(s1 as int)).update(1, Some(e1 as int));
                super::spec::lemma_run_c_unique(p, w, c0, e0, n1, n2);
                assert(vm_run_c(p, w, c0, e0, n1) == Some(Some((s1 as int, e1 as int, sl1))));
                if let Outcome::Match { start: s2, end: e2 } = o {
                    let sl2 = vm_run_c(p, w, c0, e0, n2)->Some_0->Some_0.2;
                    assert(s1 == s2 && e1 == e2);
                    assert(sl1 == sl2);
                    assert(v == o);
                }
            },
            Outcome::NoMatch => {
                assert(exists|n: nat| vm_run_c(p, w, c0, e0, n) == Some(None::<Found>));
                let n1 = choose|n: nat| vm_run_c(p, w, c0, e0, n) == Some(None::<Found>);
                super::spec::lemma_run_c_unique(p, w, c0, e0, n1, n2);
            },
            _ => {},
        }
    }
}

} // verus!

/// The next id [`fresh_id`] gives.
static NEXT_BT_ID: AtomicUsize = AtomicUsize::new(1);

std::thread_local! {
    /// For tests: whether [`bt_ask`]'s gate (#2347) is on for this
    /// thread. Off by default in test builds, so a test sees the code made
    /// on the second call that asks, as before the gate; a shipped build
    /// always has it on.
    #[cfg(any(test, feature = "test-util"))]
    static MAKE_GATE: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
}

/// For tests: whether [`bt_ask`]'s gate is on for this thread.
#[cfg(any(test, feature = "test-util"))]
fn make_gate() -> bool {
    MAKE_GATE.with(core::cell::Cell::get)
}

/// For tests: turns [`bt_ask`]'s gate on or off for this thread, and
/// answers the work past which it makes the code ([`MAKE_WORK`]).
#[cfg(feature = "test-util")]
pub(crate) fn set_make_gate(on: bool) -> u64 {
    MAKE_GATE.with(|g| g.set(on));
    MAKE_WORK
}

/// For the C API's tests: how many searches the native code answered
/// (BT-F).
#[cfg(any(test, feature = "test-util"))]
static SEARCHES: AtomicU32 = AtomicU32::new(0);

/// For the C API's tests: how many searches the native code answered.
#[cfg(feature = "test-util")]
pub(crate) fn searches() -> u32 {
    SEARCHES.load(Ordering::Relaxed)
}

/// Counts a search the native code answered, for the C API's tests.
#[cfg(any(test, feature = "test-util"))]
fn note_search() {
    SEARCHES.fetch_add(1, Ordering::Relaxed);
}

std::thread_local! {
    /// For the C API's tests: how many times this thread ran native code.
    #[cfg(any(test, feature = "test-util"))]
    static RUNS: core::cell::Cell<u32> = const { core::cell::Cell::new(0) };
}

/// For the C API's tests: how many times this thread ran native code, a
/// search or an attempt, answered or bailed.
#[cfg(feature = "test-util")]
pub(crate) fn runs() -> u32 {
    RUNS.with(core::cell::Cell::get)
}

std::thread_local! {
    /// For the C API's tests: the frame region's words after this
    /// thread's last growth ([`regrow_after`]), 0 before any.
    #[cfg(any(test, feature = "test-util"))]
    static REGION: core::cell::Cell<usize> = const { core::cell::Cell::new(0) };
}

/// For the C API's tests: the frame region's words after this thread's
/// last growth ([`regrow_after`]), 0 before any.
#[cfg(feature = "test-util")]
pub(crate) fn region() -> usize {
    REGION.with(core::cell::Cell::get)
}

/// Records the frame region's words after a growth, for the C API's
/// tests.
#[cfg(any(test, feature = "test-util"))]
fn note_region(n: usize) {
    REGION.with(|r| r.set(n));
}

/// Counts a run of the native code, for the C API's tests.
#[cfg(any(test, feature = "test-util"))]
fn note_run() {
    RUNS.with(|r| r.set(r.get() + 1));
}

std::thread_local! {
    /// For the C API's tests: the match calls this thread's memoizing
    /// programs' native attempts were granted (BT-memo, [`memo_grant`]).
    #[cfg(any(test, feature = "test-util"))]
    static MEMO_CREDIT: core::cell::Cell<u64> = const { core::cell::Cell::new(0) };
}

/// For the C API's tests: the match calls this thread's memoizing
/// programs' native attempts were granted, summed over the attempts the
/// code ran (BT-memo: each at most [`memo_cap`]).
#[cfg(feature = "test-util")]
pub(crate) fn memo_credit() -> u64 {
    MEMO_CREDIT.with(core::cell::Cell::get)
}

/// Counts the credit `k` a memoizing program's native attempt was
/// granted, for the C API's tests.
#[cfg(any(test, feature = "test-util"))]
fn note_memo_credit(k: u32) {
    MEMO_CREDIT.with(|c| c.set(c.get().saturating_add(u64::from(k))));
}

std::thread_local! {
    /// For the C API's tests: how many native searches this thread ran.
    #[cfg(any(test, feature = "test-util"))]
    static SEARCH_RUNS: core::cell::Cell<u32> = const { core::cell::Cell::new(0) };
}

/// For the C API's tests: how many native searches (BT-F) this thread
/// ran, answered or bailed.
#[cfg(feature = "test-util")]
pub(crate) fn search_runs() -> u32 {
    SEARCH_RUNS.with(core::cell::Cell::get)
}

/// Counts a run of a native search, for the C API's tests.
#[cfg(any(test, feature = "test-util"))]
fn note_search_run() {
    SEARCH_RUNS.with(|r| r.set(r.get() + 1));
}

std::thread_local! {
    /// For the C API's tests: how many of this thread's native runs
    /// returned status 3, a unit of the bail class read (#835).
    #[cfg(any(test, feature = "test-util"))]
    static BAIL3S: core::cell::Cell<u32> = const { core::cell::Cell::new(0) };
}

/// For the C API's tests: how many of this thread's native runs returned
/// status 3 (a unit of the bail class read; the VM answers them).
#[cfg(feature = "test-util")]
pub(crate) fn bail3s() -> u32 {
    BAIL3S.with(core::cell::Cell::get)
}

/// Counts a native run that returned status 3, for the C API's tests.
#[cfg(any(test, feature = "test-util"))]
fn note_bail3() {
    BAIL3S.with(|r| r.set(r.get() + 1));
}

std::thread_local! {
    /// For the C API's tests: how many of this thread's native runs
    /// bailed, with any status past 1 (the generic bail's 2 and the bail
    /// class's 3 among them).
    #[cfg(any(test, feature = "test-util"))]
    static BAILS: core::cell::Cell<u32> = const { core::cell::Cell::new(0) };
}

/// For the C API's tests: how many of this thread's native runs bailed,
/// with any status past 1, a run the VM then answers or a search the
/// driver then goes on with.
#[cfg(feature = "test-util")]
pub(crate) fn bails() -> u32 {
    BAILS.with(core::cell::Cell::get)
}

/// Counts a native run that returned a status past 1, for the C API's
/// tests.
#[cfg(any(test, feature = "test-util"))]
fn note_bail() {
    BAILS.with(|r| r.set(r.get() + 1));
}

std::thread_local! {
    /// For the C API's tests: how many of this thread's native attempts
    /// bailed on a match's start (`copy_match_cold`).
    #[cfg(any(test, feature = "test-util"))]
    static START_BAILS: core::cell::Cell<u32> = const { core::cell::Cell::new(0) };
}

/// For the C API's tests: how many of this thread's native attempts bailed
/// on a match whose start is before the start offset or past its end (the
/// VM answers them, `copy_match_cold`).
#[cfg(feature = "test-util")]
pub(crate) fn start_bails() -> u32 {
    START_BAILS.with(core::cell::Cell::get)
}

/// Counts a native attempt that bailed on its match's start, for the C
/// API's tests.
#[cfg(any(test, feature = "test-util"))]
fn note_start_bail() {
    START_BAILS.with(|r| r.set(r.get() + 1));
}

std::thread_local! {
    /// For the C API's tests: how many units this thread's checks of a
    /// UTF subject read (`ascii_from`).
    #[cfg(any(test, feature = "test-util"))]
    static SCANNED: core::cell::Cell<u64> = const { core::cell::Cell::new(0) };
}

/// For the C API's tests: how many units this thread's checks of a UTF
/// subject read, at most the units from each check's start to the end.
#[cfg(feature = "test-util")]
pub(crate) fn scanned() -> u64 {
    SCANNED.with(core::cell::Cell::get)
}

/// Counts the `n` units a check of a UTF subject reads at the most, for
/// the C API's tests.
#[cfg(any(test, feature = "test-util"))]
fn note_scan(n: usize) {
    SCANNED.with(|s| s.set(s.get() + n as u64));
}

/// For the C API's tests: the native code's answer for one attempt at
/// `at` with `calls` as the credit, the flags clear and the start offset
/// `at`: `None` for no code or a bail, `Some(None)` for no match, and
/// `Some(Some(ovector))` for a match (its slots, unset `PCRE2_UNSET`, with
/// the start and the end in pair 0).
#[cfg(any(test, feature = "test-util"))]
pub(crate) fn probe<U: CodeUnit>(
    vm: &VerifiedProgram<U>,
    subject: &[U],
    at: usize,
    calls: u32,
) -> Option<Option<Vec<usize>>> {
    probe_search(vm, subject, at, at, calls).map(|o| o.map(|(_, ov)| ov))
}

/// For the C API's tests: the native code's search over the starts
/// `at..=hi` (BT-F) with `calls` as the credit, the flags clear and the
/// start offset `at`: `None` for no code, a bail, or code that may have
/// BT-skipname-hid's template, `Some(None)` for no match, and
/// `Some(Some((start, ovector)))` for a match and the start of the attempt
/// that found it.
#[cfg(any(test, feature = "test-util"))]
pub(crate) fn probe_search<U: CodeUnit>(
    vm: &VerifiedProgram<U>,
    subject: &[U],
    at: usize,
    hi: usize,
    calls: u32,
) -> Option<Option<(usize, Vec<usize>)>> {
    let Some(Some(b)) = vm.bt_cell().code.get() else {
        return None;
    };
    let window = U::as_bytes(subject)?;
    if at > hi || hi > window.len() {
        return None;
    }
    // As `native_search`: a UTF program's code answers over units below
    // 0x80 only.
    if vm.as_program().utf && !ascii_from(window, at.saturating_sub(b.back())) {
        return None;
    }
    // A program with verbs (BT-verbs) takes the driver's attempts, never
    // a native search: a verb's outcome ends its search where the driver
    // decides what comes next, so its answer over several starts is not
    // the leftmost match this probe reports.
    if b.verbs() && hi > at {
        return None;
    }
    // BT-skipname-hid (#2471): a probe is an attempt upstream never
    // re-runs, which `attempt_in` leaves to the VM for that template's
    // code (`btskipn::hid_on`). BT-skipname-ign's code is still compared,
    // but for a program whose skip name no mark has beside other marks.
    let p = vm.as_program();
    if b.skipn() && has_mark(p) && crate::linear::native::btskipn::hid_x(p) {
        return None;
    }
    match probe_raw(vm, subject, at, hi, calls)? {
        (0 | 1, b_at, found) => Some(found.map(|ov| (b_at, ov))),
        _ => None,
    }
}

/// [`probe_raw`]'s answer: the code's status, the block's `B_AT` (the
/// start of the attempt that matched for status 1, the start to resume
/// from for status 3), and the match's ovector.
#[cfg(any(test, feature = "test-util"))]
pub(crate) type Probed = (usize, usize, Option<Vec<usize>>);

/// For the tests: [`probe_search`] without `native_search`'s check of a
/// UTF subject's units, so the code runs over units at or above 0x80 and
/// meets its bail class (#835). The status the code returned (0 no match,
/// 1 a match, 3 the bail class's bail, any other a bail), `B_AT` and the
/// match;
/// `None` for no code or a call out of range.
#[cfg(any(test, feature = "test-util"))]
pub(crate) fn probe_raw<U: CodeUnit>(
    vm: &VerifiedProgram<U>,
    subject: &[U],
    at: usize,
    hi: usize,
    calls: u32,
) -> Option<Probed> {
    let Some(Some(b)) = vm.bt_cell().code.get() else {
        return None;
    };
    let window = U::as_bytes(subject)?;
    if at > hi || hi > window.len() {
        return None;
    }
    let mut lean = LeanBuf::new();
    if !lean.fill(
        &b.plan,
        b.id(),
        at,
        hi,
        at,
        false,
        false,
        false,
        false,
        false,
        0,
        calls,
        usize::MAX >> 1,
    ) {
        return None;
    }
    let mut block = lean.block;
    let mut frames = vec![0; FRAMES_FIRST];
    let status = b.native.0.attempt(window, at, &mut block, &mut frames);
    let b_at = block[B_AT as usize] as usize;
    if status != 1 {
        return Some((status, b_at, None));
    }
    let l = b.plan.lay();
    let v0 = V0 as usize;
    let nslots = l.nslots as usize;
    let mut ov: Vec<usize> = block[v0..v0 + nslots].iter().map(|&w| w as usize).collect();
    ov[0] = block[v0 + nslots + l.nregs as usize] as usize;
    ov[1] = block[B_END as usize] as usize;
    Some((1, b_at, Some(ov)))
}

std::thread_local! {
    /// For the C API's tests: how many native searches this thread's lazy
    /// `PCRE2_MATCH_INVALID_UTF` first fragments took (#835).
    #[cfg(any(test, feature = "test-util"))]
    static LAZY_SEARCHES: core::cell::Cell<u32> = const { core::cell::Cell::new(0) };
}

/// For the C API's tests: how many native searches this thread's lazy
/// first fragments took, answered or resumed on the VM.
#[cfg(feature = "test-util")]
pub(crate) fn lazy_searches() -> u32 {
    LAZY_SEARCHES.with(core::cell::Cell::get)
}

/// Counts a native search of a lazy first fragment, for the C API's tests.
#[cfg(any(test, feature = "test-util"))]
pub(crate) fn note_lazy_search() {
    LAZY_SEARCHES.with(|r| r.set(r.get() + 1));
}

std::thread_local! {
    /// For the C API's tests: how many calls the lean entry (BT-E,
    /// `driver::run_lean`) answered on this thread, and the UTF calls among
    /// them. Per thread, as [`RUNS`] is, so a test counts only its own
    /// calls while others run beside it.
    #[cfg(any(test, feature = "test-util"))]
    static LEANS: core::cell::Cell<(u32, u32)> = const { core::cell::Cell::new((0, 0)) };
}

/// For the C API's tests: the calls the lean entry answered on this
/// thread, and the UTF calls among them.
#[cfg(feature = "test-util")]
pub(crate) fn leans() -> (u32, u32) {
    LEANS.with(core::cell::Cell::get)
}

/// Counts a call the lean entry answered, for the C API's tests.
#[cfg(any(test, feature = "test-util"))]
pub(crate) fn note_lean(utf: bool) {
    LEANS.with(|l| {
        let (n, u) = l.get();
        l.set((n + 1, u + u32::from(utf)));
    });
}

std::thread_local! {
    /// For the C API's tests: how many calls entered the lean entry (BT-E,
    /// `engine::exec_bt_lean`) on this thread, answered or refused.
    #[cfg(any(test, feature = "test-util"))]
    static LEAN_ENTRIES: core::cell::Cell<u32> = const { core::cell::Cell::new(0) };
}

/// For the C API's tests: the calls that entered the lean entry on this
/// thread.
#[cfg(feature = "test-util")]
pub(crate) fn lean_entries() -> u32 {
    LEAN_ENTRIES.with(core::cell::Cell::get)
}

/// Counts a call that entered the lean entry, for the C API's tests.
#[cfg(any(test, feature = "test-util"))]
pub(crate) fn note_lean_entry() {
    LEAN_ENTRIES.with(|l| l.set(l.get() + 1));
}

#[cfg(test)]
mod tests {
    /// A bail grows the frame region only when it is the generic bail
    /// (status 2), which a full region returns; the bail class's status 3
    /// is a read of a unit at or above 0x80, and keeps the region (#835).
    #[test]
    fn only_the_generic_bail_regrows_the_frame_region() {
        for s in 0..8 {
            assert_eq!(super::regrow_on(s), s == 2, "status {s}");
        }
    }

    /// The bail path of `native_attempt`, `search_run` and `lean_run`:
    /// from a region of fewer frames than the credit, only the generic
    /// bail grows it, sixteen times (#2262); status 3 keeps it, its words
    /// unchanged.
    #[test]
    fn only_the_generic_bail_regrows_the_frame_region_on_every_path() {
        for s in 0..8 {
            let mut frames = vec![7u64; super::FRAMES_FIRST];
            super::regrow_after(&mut frames, s, 5, u32::MAX);
            let want = if s == 2 {
                16 * super::FRAMES_FIRST
            } else {
                super::FRAMES_FIRST
            };
            assert_eq!(frames.len(), want, "status {s}");
            if s != 2 {
                assert!(frames.iter().all(|&w| w == 7), "status {s}: words kept");
            }
        }
    }

    /// The boundary of the wide programs' region (BT-vars, #1739): from
    /// 0x20000 words, a generic bail with frames of 20 words (16
    /// variables, native on main) grows the region to `FRAMES_MOST` (16
    /// MiB, #2262), and with frames of 21 words to `FRAMES_MOST_VARS` (3
    /// MiB).
    #[test]
    fn the_wide_region_starts_past_twenty_words() {
        for (fw, want) in [(20, super::FRAMES_MOST), (21, super::FRAMES_MOST_VARS)] {
            let mut frames = vec![0u64; 0x2_0000];
            super::regrow_after(&mut frames, 2, fw, u32::MAX);
            assert_eq!(frames.len(), want, "fw {fw}");
        }
        assert_eq!(super::FRAMES_MOST, 0x20_0000);
        assert_eq!(super::FRAMES_MOST_VARS, 0x6_0000);
    }

    /// The credit bounds the growth (#2272): from 1 MiB of 10-word
    /// frames, a credit of `k` frames grows the region to `k * 10` words
    /// up to the next multiple of `FRAMES_FIRST`, never past sixteen
    /// times its size or `FRAMES_MOST` (also when the credit is exactly
    /// the cap's frames); a credit the region already holds keeps it.
    #[test]
    fn the_credit_bounds_the_frame_region_s_growth() {
        let ff = super::FRAMES_FIRST;
        let n = 16 * ff;
        for (k, want) in [
            (n as u32 / 10 + 1, n + ff),
            (40_000, 400_000usize.div_ceil(ff) * ff),
            (100_000, 1_000_000usize.div_ceil(ff) * ff),
            (300_000, super::FRAMES_MOST),
            (u32::MAX, super::FRAMES_MOST),
            (n as u32 / 10, n),
        ] {
            let mut frames = vec![0u64; n];
            super::regrow_after(&mut frames, 2, 10, k);
            assert_eq!(frames.len(), want, "k {k}");
        }
        let mut frames = vec![0u64; ff];
        super::regrow_after(&mut frames, 2, 10, 1000);
        assert_eq!(frames.len(), 2 * ff, "k 1000 from 64 KiB");
        // A credit of exactly the cap's frames (8-word frames): the next
        // multiple past it would be `cap + FRAMES_FIRST`, so the cap
        // holds, sixteen times the region and `FRAMES_MOST`.
        for (n0, k, want) in [(ff, 16384, 16 * ff), (16 * ff, 262_144, super::FRAMES_MOST)] {
            let mut frames = vec![0u64; n0];
            super::regrow_after(&mut frames, 2, 8, k);
            assert_eq!(frames.len(), want, "fw 8, k {k} from {n0} words");
        }
    }
}
