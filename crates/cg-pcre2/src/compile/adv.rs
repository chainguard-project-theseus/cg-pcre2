//! The VM compiler for the advanced nodes: backreferences, atomic groups,
//! lookaround and `(*scan_substring:)`, recursion and subroutine calls,
//! conditional groups, verbs and callouts (design 4.3). The core compiler
//! ([`super`]) calls in here for those nodes, and at a few points of its
//! own: capture groups, alternations, quantifiers and the end of the
//! pattern.
//!
//! Shapes (`body` is the child's code):
//!
//! - Atomic group: `AtomicStart; body; AtomicEnd`.
//! - Lookaround: `LookStart { end }; body; end: LookEnd`, with `cond_no`
//!   set when it is a condition. A lookbehind upstream never measures has
//!   no step back, so it is compiled as a lookahead (its body matches
//!   forwards from the current position, as upstream's does).
//! - A lookbehind whose branches step back different lengths (`(?<=a|bc)`,
//!   or any variable-length one with several branches, #2063): upstream
//!   steps back per branch, trying all of one branch's lengths before the
//!   next branch. Where that order cannot change the answer
//!   ([`order_free`]), one step back over the whole body stays.
//!   The VM steps back once per `LookStart`, so each branch becomes its own
//!   positive lookbehind, alternated inside a lookahead that carries the
//!   assertion's polarity, atomicity and condition:
//!   `(?<!a|bc)` is `(?!(?<=a)|(?<=bc))`. The verbs in a branch then meet
//!   the same boundaries they do upstream. `(*ACCEPT)` in a branch ends
//!   the whole assertion upstream, which the VM's `(*ACCEPT)` (ending only
//!   the branch's lookbehind) does not, so where it matters (a non-atomic
//!   or condition lookbehind, in a pattern with an `(*ACCEPT)`, #2075,
//!   #2138) a count register `r` tells the two exits of a
//!   branch apart: `RegSet { r, 0 }` after the outer `LookStart`,
//!   `RegSet { r, 1 }` before each `(*ACCEPT)` directly in a branch, and
//!   after such a branch's `LookEnd`
//!   `Repeat { r, 1, 1, exit: s }; Jump exit; s: (*ACCEPT)`, the second
//!   `(*ACCEPT)` ending the outer lookahead as upstream ends the
//!   assertion: with no choices left, and a condition's mark put back.
//! - Conditional: `Cond { no }; yes; Jump end; no: ...; end:`. An assertion
//!   condition is its `LookStart` with `cond_no`; `(?(DEFINE)` and a false
//!   `(?(VERSION` are a `Jump` to the "no" branch, and a true `(?(VERSION`
//!   is nothing. The skipped code stays, since a subroutine call can
//!   still reach a group inside it.
//! - Recursion: `Recurse { group, target }`, where `target` is the called
//!   group's first instruction (its `RegSavePos`), or 0 for the whole
//!   pattern. A called group gets a `GroupEnd` before its `Capture`, and a
//!   called pattern a `GroupEnd { group: 0 }` before `Match`. A call by
//!   number into a `(?|` group calls the first group with that number.
//! - `(*ACCEPT)` closes the capture groups open at it (innermost first),
//!   stopping at the innermost enclosing assertion, as upstream's
//!   `OP_CLOSE`. `(*ACCEPT:NAME)` and `(*FAIL:NAME)` are `(*MARK:NAME)`
//!   followed by the verb, as upstream compiles them.
//! - `(*THEN)`: the alternatives of the alternation it belongs to (the
//!   innermost one with two or more branches around it, not counting
//!   conditional groups and stopping at assertions) start with
//!   `Verb::ThenBranch`, and the alternation ends with
//!   `Verb::ThenGroupEnd` (`vm/verbs.rs`).
//! - Quantified assertions follow upstream: an unlimited maximum becomes
//!   the minimum plus one (`(?=a)*` is `(?=a)?`). A quantifier on
//!   `(?(DEFINE)` or a false `(?(VERSION` with one branch is dropped. A
//!   `{0}` item that contains a called group is jumped over rather than
//!   left out.
//! - `\K` inside an assertion is `ERROR_BACKSLASH_K_IN_LOOKAROUND` at the
//!   end of the pattern, as upstream's compile phase reports it, unless
//!   `PCRE2_EXTRA_ALLOW_LOOKAROUND_BSK`. Whether it is inside one is read
//!   from a count of the open assertions ([`State::looks`]), kept with
//!   the open-group list, so each `\K` is one check (#1406).
//!
//! - Script run: `RegSavePos { reg }; body; ScriptRun { reg }`. The
//!   atomic form puts the atomic group inside the check, as upstream
//!   parses `(*asr:` (`OP_SCRIPT_RUN` around `OP_ONCE`):
//!   `RegSavePos; AtomicStart; body; AtomicEnd; ScriptRun`, so a failed
//!   check never backtracks into the body.

use cg_pcre2_syntax::ir::{
    Callout, CalloutKind, Condition, Ir, LookDirection, Lookaround, Node, NodeId, NodeKind, Repeat,
    VerbKind,
};

#[cfg(verus_keep_ghost)]
use super::measure::child_seq;
use super::measure::{child_at, child_count};
use super::{Compiler, Task, heap_failed, internal, push_char, table, try_push};
#[cfg(verus_keep_ghost)]
use super::{
    alts, csum, cw, kind_of, left2, lemma_cond_lighter, lemma_cw_pos, lemma_kids_lighter,
    lemma_look_lighter, lemma_one_lighter, lemma_stack_push, lemma_tail_all, lemma_tail_step,
    look_alts, no_w, sr, stack_w, sw, tail, tr, tw, yes_w,
};
#[cfg(verus_keep_ghost)]
use super::{grows, lemma_inv_grows};
use crate::codes;
use crate::options::{
    CASELESS, EXTRA_ALLOW_LOOKAROUND_BSK, EXTRA_CASELESS_RESTRICT, EXTRA_TURKISH_CASING,
};
use crate::regex::CompileError;
#[cfg(verus_keep_ghost)]
use crate::vm::Program;
use crate::vm::verify::vec_try_reserve_exact;
#[cfg(verus_keep_ghost)]
use crate::vm::verify::{group_ok, list_ok, reg_ok};
use crate::vm::{self, CalloutPoint, CodeUnit, Inst, Look, LookKind, Verb};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::ir::children_below;

use vstd::prelude::*;

verus! {

/// What the advanced compiler keeps between nodes.
#[derive(Debug, Default)]
pub(crate) struct State {
    /// `called[n]`: some `Recurse` calls group `n` (0 is the pattern).
    pub(crate) called: Vec<bool>,
    /// `has_target[i]`: node `i` contains a capture group that is called,
    /// or a callout: a `{0}` item that does is compiled (#1761).
    pub(crate) has_target: Vec<bool>,
    /// `then_alt[i]`: node `i` is an alternation whose alternatives get
    /// `ThenBranch` markers.
    pub(crate) then_alt: Vec<bool>,
    /// `starts[n]`: the first instruction of group `n` (the first one with
    /// that number, in pattern order).
    pub(crate) starts: Vec<Option<u32>>,
    /// The `Recurse` instructions, patched with their targets at the end.
    pub(crate) calls: Vec<u32>,
    /// The capture groups open at this point (group, start register), with
    /// `None` where an assertion starts.
    pub(crate) open: Vec<Option<(u32, u32)>>,
    /// The assertions open at this point: the `None` entries of
    /// [`State::open`] ([`nones`], [`counted`]).
    pub(crate) looks: usize,
    /// Exit jumps of the per-branch lookbehinds being compiled.
    pub(crate) exits: Vec<u32>,
    /// The pattern has no verb (a mark included) and no callout, so
    /// nothing but captures and `\K` sees the order a lookbehind's
    /// branches are tried in ([`order_free`], #2063), and the program is
    /// not a partial match's (`Settings::ordered`, #2437), whose hitend
    /// sees it too.
    pub(crate) quiet: bool,
}

/// The assertions open in `open`: its `None` entries.
#[verifier::opaque]
pub(crate) open spec fn nones(open: Seq<Option<(u32, u32)>>) -> nat
    decreases open.len(),
{
    if open.len() == 0 {
        0
    } else {
        nones(open.drop_last()) + if open.last() is None {
            1nat
        } else {
            0nat
        }
    }
}

/// Some entry of `open` is an assertion's.
#[verifier::opaque]
pub(crate) open spec fn in_look(open: Seq<Option<(u32, u32)>>) -> bool {
    exists|i: int| 0 <= i < open.len() && #[trigger] open[i] is None
}

/// An entry pushed adds one assertion when it is `None`.
pub(crate) proof fn lemma_nones_push(open: Seq<Option<(u32, u32)>>, e: Option<(u32, u32)>)
    ensures
        nones(open.push(e)) == nones(open) + if e is None {
            1nat
        } else {
            0nat
        },
{
    reveal_with_fuel(nones, 2);
    assert(open.push(e).drop_last() =~= open);
}

/// The top entry dropped takes its assertion with it.
pub(crate) proof fn lemma_nones_drop(open: Seq<Option<(u32, u32)>>)
    requires
        open.len() > 0,
    ensures
        nones(open) == nones(open.drop_last()) + if open.last() is None {
            1nat
        } else {
            0nat
        },
{
    reveal_with_fuel(nones, 2);
}

/// No more assertions than entries, and some when [`in_look`] (and only
/// then).
pub(crate) proof fn lemma_nones(open: Seq<Option<(u32, u32)>>)
    ensures
        nones(open) <= open.len(),
        (nones(open) > 0) == in_look(open),
    decreases open.len(),
{
    reveal(in_look);
    reveal_with_fuel(nones, 2);
    if open.len() > 0 {
        let d = open.drop_last();
        lemma_nones(d);
        reveal(in_look);
        if in_look(d) {
            let i = choose|i: int| 0 <= i < d.len() && #[trigger] d[i] is None;
            assert(open[i] == d[i]);
        }
        if in_look(open) && !(open.last() is None) {
            let i = choose|i: int| 0 <= i < open.len() && #[trigger] open[i] is None;
            assert(i < d.len() && d[i] == open[i]);
        }
        if open.last() is None {
            assert(open[open.len() - 1] is None);
        }
    }
}

/// `looks` counts the assertions open in `open` ([`nones`]): the
/// compiler's invariant of [`State::looks`]. Opaque, so that the
/// functions that carry the invariant without touching the list see one
/// atom; the lemmas below are its only users.
#[verifier::opaque]
pub(crate) open spec fn counted(looks: usize, open: Seq<Option<(u32, u32)>>) -> bool {
    looks as nat == nones(open)
}

/// No entries, no assertions.
pub(crate) proof fn lemma_counted_empty(open: Seq<Option<(u32, u32)>>)
    requires
        open.len() == 0,
    ensures
        counted(0, open),
{
    reveal(counted);
    reveal_with_fuel(nones, 1);
}

/// A capture group's entry pushed leaves the count as it is.
pub(crate) proof fn lemma_counted_some(looks: usize, open: Seq<Option<(u32, u32)>>, e: Option<(u32, u32)>)
    requires
        counted(looks, open),
        e is Some,
    ensures
        counted(looks, open.push(e)),
{
    reveal(counted);
    lemma_nones_push(open, e);
}

/// An assertion's entry pushed: one more, and the count stays below the
/// list's length.
pub(crate) proof fn lemma_counted_none(looks: usize, open: Seq<Option<(u32, u32)>>)
    requires
        counted(looks, open),
    ensures
        looks < open.push(None).len(),
        looks < usize::MAX ==> counted((looks + 1) as usize, open.push(None)),
{
    reveal(counted);
    lemma_nones_push(open, None);
    lemma_nones(open);
}

/// The top entry dropped: the count is kept for a capture group's, and
/// is one less for an assertion's.
pub(crate) proof fn lemma_counted_drop(looks: usize, open: Seq<Option<(u32, u32)>>)
    requires
        counted(looks, open),
        open.len() > 0,
    ensures
        open.last() is Some ==> counted(looks, open.drop_last()),
        open.last() is None ==> looks >= 1 && counted((looks - 1) as usize, open.drop_last()),
{
    reveal(counted);
    lemma_nones_drop(open);
}

/// A count above zero is [`in_look`]: an assertion is open.
pub(crate) proof fn lemma_counted_in_look(looks: usize, open: Seq<Option<(u32, u32)>>)
    requires
        counted(looks, open),
    ensures
        (looks > 0) == in_look(open),
{
    reveal(counted);
    lemma_nones(open);
}

/// Work for [`task`], run from the core compiler's task stack.
#[derive(Clone, Copy, Debug)]
pub(crate) enum AdvTask {
    /// Emit the `LookEnd` of the `LookStart` at `start`.
    LookEnd { start: u32 },
    /// Point the `Jump` at `at` here, or the "no" branch of the `Cond`
    /// there.
    Land { at: u32 },
    /// Compile the assertion of conditional `cond` (after its callout).
    CondAssertion { cond: NodeId },
    /// After the "yes" branch of conditional `cond`, whose condition is at
    /// `site`.
    CondNo { cond: NodeId, site: Site },
    /// After branch `index` of a per-branch lookbehind `look`: `inner` is
    /// the branch's `LookStart`, `split` the `Split` before it (none for
    /// the last branch), and the branches' exits start at `base` in
    /// [`State::exits`].
    BehindNext {
        look: NodeId,
        index: usize,
        inner: u32,
        split: Option<u32>,
        base: usize,
    },
}

/// Where a conditional's "no" branch is linked in.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Site {
    /// A `Cond` instruction.
    Cond(u32),
    /// A `LookStart` with `cond_no`.
    Look(u32),
    /// A `Jump` (the condition is always false).
    Jump(u32),
    /// Nothing (the condition is always true).
    None,
}

/// Each open capture group's number and register exist in `p`.
pub(crate) open spec fn open_ok<U>(open: Seq<Option<(u32, u32)>>, p: &Program<U>) -> bool {
    forall|i: int|
        0 <= i < open.len() ==> (#[trigger] open[i] matches Some((g, r)) ==> 1 <= g <= p.captures
            && reg_ok(p, r))
}

/// Each group start a call's target is patched to is an instruction of
/// `p`.
pub(crate) open spec fn starts_ok<U>(starts: Seq<Option<u32>>, p: &Program<U>) -> bool {
    forall|g: int| 0 <= g < starts.len() ==> (#[trigger] starts[g] matches Some(t) ==> t < p.insts@.len())
}

/// Open groups and group starts in range stay in range as the program
/// grows.
pub(crate) proof fn lemma_adv_grows<U>(s: &State, p: &Program<U>, q: &Program<U>)
    requires
        s.open_ok(p),
        s.starts_ok(p),
        grows(p, q),
    ensures
        s.open_ok(q),
        s.starts_ok(q),
{
}

impl State {
    /// [`open_ok`] of the open groups.
    pub(crate) open spec fn open_ok<U>(&self, p: &Program<U>) -> bool {
        open_ok(self.open@, p)
    }

    /// [`starts_ok`] of the group starts.
    pub(crate) open spec fn starts_ok<U>(&self, p: &Program<U>) -> bool {
        starts_ok(self.starts@, p)
    }

    /// Scans the IR once for the facts the compiler needs while emitting.
    pub(crate) fn new(ir: &Ir, ordered: bool, Tracked(mt): Tracked<&mut super::work::Meter>) -> (r: Result<State, CompileError>)
        requires
            ir.wf(),
        ensures
            final(mt).n <= old(mt).n + 4 * ir.nodes@.len() + super::work::kids_total(ir.nodes@, ir.nodes@.len() as int) + 2
                * super::work::usz(ir.nodes@, ir.root.spec_index() as int) + 2 * (ir.captures as nat + 1) + 1,
            r matches Ok(s) ==> s.calls@.len() == 0,
            ir.captures < u32::MAX && !ir.facts.has_then && (forall|k: int| 0 <= k < ir.nodes@.len() ==> !(#[trigger] ir.nodes@[k].kind is Recurse))
                ==> (r matches Err(e) ==> e.code == crate::codes::ERROR_HEAP_FAILED),
            r matches Ok(s) ==> s.starts@.len() == ir.captures + 1,
            r matches Ok(s) ==> s.open@.len() == 0 && s.looks == 0 && counted(s.looks, s.open@),
            r matches Ok(s) ==> s.exits@.len() == 0,
            r matches Ok(s) ==> (!ir.facts.has_then ==> s.then_alt@.len() == 0),
            r matches Ok(s) ==> forall|g: int| 0 <= g < s.starts@.len() ==> #[trigger] s.starts@[g] is None,
            r matches Ok(s) ==> ((forall|k: int| 0 <= k < ir.nodes@.len() ==> !(#[trigger] ir.nodes@[k].kind is Recurse))
                ==> super::none_called(&s)),
    {
        let ghost no_calls = forall|k: int| 0 <= k < ir.nodes@.len() ==> !(#[trigger] ir.nodes@[k].kind is Recurse);
        let n = ir.nodes.len();
        let groups = match usize::try_from(ir.captures) {
            Ok(c) => match c.checked_add(1) {
                Some(g) => g,
                None => return Err(internal()),
            },
            Err(_) => return Err(internal()),
        };
        // One step per entry of each per-group table (PW7, #1168), both
        // counted before the first reservation that may fail.
        proof {
            mt.n = mt.n + 2 * groups as nat;
        }
        let ghost g2: nat = 2 * (ir.captures as nat + 1);
        let mut called = filled(groups, false)?;
        let mut any_group = false;
        let mut any_callout = false;
        let mut any_verb = false;
        let mut k: usize = 0;
        while k < ir.nodes.len()
            invariant
                g2 == 2 * (ir.captures as nat + 1),
                called@.len() == groups,
                no_calls == (forall|j: int| 0 <= j < ir.nodes@.len() ==> !(#[trigger] ir.nodes@[j].kind is Recurse)),
                no_calls ==> forall|g: int| 0 <= g < called@.len() ==> !#[trigger] called@[g],
                k <= ir.nodes@.len(),
                mt.n == old(mt).n + g2 + k,
            decreases ir.nodes@.len() - k,
        {
            proof {
                mt.n = mt.n + 1;
            }
            if let NodeKind::Recurse(r) = &ir.nodes[k].kind {
                match usize::try_from(r.group) {
                    Ok(g) => {
                        if g < called.len() {
                            called.set(g, true);
                        } else {
                            return Err(internal());
                        }
                    },
                    Err(_) => return Err(internal()),
                }
                any_group = any_group || r.group > 0;
            }
            if let NodeKind::Callout(_) = &ir.nodes[k].kind {
                any_callout = true;
            }
            if let NodeKind::Verb(_) = &ir.nodes[k].kind {
                any_verb = true;
            }
            k += 1;
        }
        // Children come before their parents in the arena. With no capture
        // group called and no callout, nothing is kept and the walk is
        // skipped ([`State::has_target`] reads false).
        let m = if any_group || any_callout { n } else { 0 };
        // One step per entry filled (PW7, #1168), counted before the
        // reservation that may fail.
        proof {
            mt.n = mt.n + m as nat;
        }
        let mut has_target: Vec<bool> = filled(m, false)?;
        let mut i: usize = 0;
        while i < m
            invariant
                has_target@.len() == m,
                m <= ir.nodes@.len(),
                i <= m,
                g2 == 2 * (ir.captures as nat + 1),
                mt.n <= old(mt).n + g2 + ir.nodes@.len() + m + i + super::work::kids_total(ir.nodes@, i as int),
            decreases m - i,
        {
            proof {
                mt.n = mt.n + 1;
            }
            let node = &ir.nodes[i];
            let mut t = match node.kind {
                NodeKind::Capture { group, .. } => match usize::try_from(group) {
                    Ok(g) => match called.get(g) {
                        Some(c) => *c,
                        None => false,
                    },
                    Err(_) => false,
                },
                // A callout, which `pcre2_callout_enumerate` lists even
                // inside a `{0}` item, as upstream's does (#1761).
                NodeKind::Callout(_) => true,
                _ => false,
            };
            // Each child, as `for_each_child` visits them.
            let count = child_count(&node.kind);
            let mut j: usize = 0;
            while j < count
                invariant
                    j <= count,
                    count == child_seq(&ir.nodes@[i as int].kind).len(),
                    mt.n <= old(mt).n + g2 + ir.nodes@.len() + m + i + 1 + super::work::kids_total(ir.nodes@, i as int) + j,
                decreases count - j,
            {
                proof {
                    mt.n = mt.n + 1;
                }
                if let Some(c) = child_at(&node.kind, j) {
                    let h = match has_target.get(c.index()) {
                        Some(h) => *h,
                        None => false,
                    };
                    t = t || h;
                }
                j += 1;
            }
            if i < has_target.len() {
                has_target.set(i, t);
            }
            i += 1;
        }
        let starts = filled(groups, None)?;
        proof {
            assert forall|g: int| 0 <= g < starts@.len() implies #[trigger] starts@[g] is None by {
                assert(vstd::pervasive::cloned::<Option<u32>>(None, starts@[g]));
            }
            super::work::lemma_kids_total_mono(ir.nodes@, m as int, ir.nodes@.len() as int);
            lemma_counted_empty(Seq::<Option<(u32, u32)>>::empty());
        }
        Ok(State {
            starts,
            then_alt: then_alternations(ir, Tracked(mt))?,
            called,
            has_target,
            calls: Vec::new(),
            open: Vec::new(),
            looks: 0,
            exits: Vec::new(),
            // `ordered` (`Settings::ordered`, #2437): a partial match's
            // program, where the order is seen through the hitend.
            quiet: !any_verb && !any_callout && !ordered,
        })
    }

    /// True if alternation `id` gets `ThenBranch` markers.
    pub(crate) fn then_alt(&self, id: NodeId) -> (r: bool)
        ensures
            self.then_alt@.len() == 0 ==> !r,
    {
        match self.then_alt.get(id.index()) {
            Some(t) => *t,
            None => false,
        }
    }

    fn is_called(&self, group: u32) -> (r: bool)
        ensures
            r ==> (group as int) < self.called@.len() && self.called@[group as int],
    {
        match usize::try_from(group) {
            Ok(g) => match self.called.get(g) {
                Some(c) => *c,
                None => false,
            },
            Err(_) => false,
        }
    }

    fn has_target(&self, id: NodeId) -> bool {
        if self.has_target.is_empty() {
            // No capture group is called and there is no callout.
            return false;
        }
        match self.has_target.get(id.index()) {
            Some(t) => *t,
            None => true,
        }
    }
}

/// A `Vec` of `len` copies of `value`, or `ERROR_HEAP_FAILED`.
fn filled<T: Copy>(len: usize, value: T) -> (r: Result<Vec<T>, CompileError>)
    ensures
        r matches Err(e) ==> e.code == crate::codes::ERROR_HEAP_FAILED,
        r matches Ok(v) ==> v@.len() == len,
        r matches Ok(v) ==> forall|i: int| 0 <= i < len ==> vstd::pervasive::cloned::<T>(value, #[trigger] v@[i]),
{
    let mut v = Vec::new();
    if vec_try_reserve_exact(&mut v, len).is_err() {
        return Err(heap_failed());
    }
    crate::budget::resize_within(&mut v, len, value);
    Ok(v)
}

/// Which alternations a `(*THEN)` belongs to: walking down from the root,
/// the innermost alternation with two or more branches, through groups,
/// quantifiers and conditional branches, but not into an assertion.
fn then_alternations(ir: &Ir, Tracked(m): Tracked<&mut super::work::Meter>) -> (r: Result<Vec<bool>, CompileError>)
    requires
        ir.wf(),
    ensures
        final(m).n <= old(m).n + ir.nodes@.len() + 2 * super::work::usz(ir.nodes@, ir.root.spec_index() as int) + 1,
        !ir.facts.has_then ==> r is Ok,
        !ir.facts.has_then ==> (r matches Ok(v) && v@.len() == 0),
{
    if !ir.facts.has_then {
        // No marker anywhere ([`State::then_alt`] reads false).
        return Ok(Vec::new());
    }
    then_alternations_walk(ir, Tracked(m))
}

/// [`then_alternations`] of a pattern with `(*THEN)`. The walk ends: a
/// node's children weigh less than it ([`lemma_kids_lighter`]).
// A `loop` so the pop can be named for the proof; nested `if`s, not a let
// chain, which Verus does not support.
#[allow(clippy::while_let_loop, clippy::collapsible_if)]
fn then_alternations_walk(ir: &Ir, Tracked(m): Tracked<&mut super::work::Meter>) -> (r: Result<Vec<bool>, CompileError>)
    requires
        ir.wf(),
    ensures
        final(m).n <= old(m).n + ir.nodes@.len() + 2 * super::work::usz(ir.nodes@, ir.root.spec_index() as int) + 1,
{
    let ghost nodes = ir.nodes@;
    let ghost bound = old(m).n + nodes.len() + 2 * super::work::usz(nodes, ir.root.spec_index() as int);
    // One step per entry filled (PW7, #1168), counted before the
    // reservation that may fail.
    proof {
        m.n = m.n + ir.nodes@.len();
    }
    let mut out = filled(ir.nodes.len(), false)?;
    // (node, innermost enclosing alternation)
    let mut stack: Vec<(NodeId, Option<NodeId>)> = Vec::new();
    proof {
        super::work::lemma_spot_push(nodes, stack@, (ir.root, None));
        assert(stack@ =~= Seq::<(NodeId, Option<NodeId>)>::empty());
    }
    try_push(&mut stack, (ir.root, None))?;
    loop
        invariant_except_break
            m.n + super::work::spot(nodes, stack@) <= bound,
        invariant
            ir.wf(),
            nodes == ir.nodes@,
            bound == old(m).n + nodes.len() + 2 * super::work::usz(nodes, ir.root.spec_index() as int),
            m.n <= bound + 1,
        decreases stack_w(ir, stack@),
    {
        // PW7: the round, counted before its pop.
        proof {
            m.n = m.n + 1;
        }
        let ghost before = stack@;
        let (id, owner) = match stack.pop() {
            Some(e) => e,
            None => break,
        };
        proof {
            assert(before.drop_last() =~= stack@);
            assert(before.last() == (id, owner));
            super::work::lemma_spot_push(nodes, stack@, (id, owner));
            super::work::lemma_usz(nodes, id.spec_index() as int);
        }
        let node = match ir.get(id) {
            Some(n) => n,
            None => return Err(internal()),
        };
        proof {
            lemma_cw_pos(ir, id);
            lemma_kids_lighter(ir, id);
            super::work::lemma_node_share(ir, id.spec_index() as int);
        }
        let inner = match &node.kind {
            NodeKind::Verb(v) if v.kind == VerbKind::Then => {
                if let Some(o) = owner {
                    if o.index() < out.len() {
                        out.set(o.index(), true);
                    }
                }
                continue;
            },
            NodeKind::Alternation(alts) if alts.len() > 1 => Some(id),
            NodeKind::Lookaround(_) | NodeKind::ScanSubstring { .. } => None,
            _ => owner,
        };
        // Each child, as `for_each_child` visits them.
        let ghost kids = child_seq(&node.kind);
        let ghost base = stack@;
        proof {
            lemma_tail_all(ir, kids);
        }
        let count = child_count(&node.kind);
        let mut j: usize = 0;
        while j < count
            invariant
                ir.wf(),
                count == kids.len(),
                j <= count,
                kids == child_seq(&node.kind),
                stack_w(ir, stack@) + tail(ir, kids, j as int) == stack_w(ir, base) + csum(ir, kids),
                nodes == ir.nodes@,
                bound == old(m).n + nodes.len() + 2 * super::work::usz(nodes, ir.root.spec_index() as int),
                id.spec_index() < nodes.len() && *node == nodes[id.spec_index() as int],
                forall|i: int| 0 <= i < kids.len() ==> (#[trigger] kids[i]).spec_index() < id.spec_index(),
                m.n + super::work::spot(nodes, stack@) + 2 * super::work::rsum(nodes, id.spec_index() as int, kids, j as int) + 1 <= bound,
            decreases count - j,
        {
            proof {
                m.n = m.n + 1;
                super::work::lemma_rsum(nodes, id.spec_index() as int, kids, j as int);
                super::work::lemma_csz(nodes, id.spec_index() as int, kids[j as int]);
            }
            let c = match child_at(&node.kind, j) {
                Some(c) => c,
                None => return Err(internal()),
            };
            proof {
                lemma_tail_step(ir, kids, j as int);
                lemma_stack_push(ir, stack@, (c, inner));
                super::work::lemma_spot_push(nodes, stack@, (c, inner));
            }
            try_push(&mut stack, (c, inner))?;
            j += 1;
        }
    }
    Ok(out)
}

// ---- hooks from the core compiler ----

/// A capture group starts at `start`, with its start position in `reg`.
pub(crate) fn capture_open<U: CodeUnit>(
    c: &mut Compiler<'_, U>,
    group: u32,
    reg: u32,
    start: u32,
) -> (r: Result<(), CompileError>)
    requires
        old(c).ops_inv_but_opens(),
        // Its `CaptureEnd`, pushed first, counts the entry this adds.
        super::opens_ok(old(c).adv.open@.push(Some((group, reg))), old(c).tasks@),
        reg_ok(&old(c).prog, reg),
        start < old(c).prog.insts@.len(),
        reg < old(c).kinds@.len() && !old(c).kinds@[reg as int],
        old(c).tasks@.len() > 0,
        old(c).tasks@.last() == (Task::CaptureEnd { group, reg, start }),
    ensures
        r is Ok ==> final(c).ops_inv() && grows(&old(c).prog, &final(c).prog),
        r is Ok ==> 1 <= group <= old(c).prog.captures,
        final(c).kinds == old(c).kinds,
        final(c).tasks == old(c).tasks,
        final(c).ir == old(c).ir,
        final(c).prog == old(c).prog,
        final(c).depth == old(c).depth,
        final(c).frames == old(c).frames,
        1 <= group <= old(c).prog.captures && (group as int) < old(c).adv.starts@.len() ==> super::subset::heap_err(r),
        super::gseq::adv_kept(&old(c).adv, &final(c).adv),
        final(c).exits == old(c).exits,
        final(c).guard == old(c).guard,
{
    // A group number outside 1..=captures breaks the IR's own invariant.
    if group == 0 || group > c.prog.captures {
        return Err(internal());
    }
    let g = match usize::try_from(group) {
        Ok(g) => g,
        Err(_) => return Err(internal()),
    };
    let ghost s0 = c.adv.starts@;
    match c.adv.starts.get_mut(g) {
        Some(slot) => {
            if slot.is_none() {
                *slot = Some(start);
            }
        },
        None => return Err(internal()),
    }
    proof {
        super::lemma_calls_open(c.prog.insts@, c.tasks@, c.frames@, s0, c.adv.calls@, group, reg, start);
        lemma_counted_some(c.adv.looks, c.adv.open@, Some((group, reg)));
    }
    try_push(&mut c.adv.open, Some((group, reg)))
}

/// A capture group's body is done, while its `CaptureEnd` (`current`)
/// runs: true when the group is called, so returns here before it
/// captures. The caller emits the `GroupEnd` and the `Capture`
/// ([`Compiler::capture_end`]). The group's entry leaves the open-group
/// list.
pub(crate) fn capture_close<U: CodeUnit>(c: &mut Compiler<'_, U>, group: u32, Ghost(current): Ghost<Task>) -> (r: Result<
    bool,
    CompileError,
>)
    requires
        old(c).ops_inv_with(current),
        current is CaptureEnd,
    ensures
        r is Ok ==> final(c).ops_inv_with_but_opens(current),
        r is Ok ==> super::opens_ok(final(c).adv.open@, final(c).tasks@),
        final(c).kinds == old(c).kinds,
        final(c).prog == old(c).prog,
        final(c).tasks == old(c).tasks,
        final(c).frames == old(c).frames,
        final(c).exits == old(c).exits,
        final(c).ir == old(c).ir,
        super::gseq::adv_kept(&old(c).adv, &final(c).adv),
        final(c).depth == old(c).depth,
        final(c).guard == old(c).guard,
        old(c).adv.open@.len() > 0 && (old(c).adv.open@.last() matches Some((g, _)) && g == group) ==> r is Ok,
        r matches Ok(called) ==> called ==> (group as int) < old(c).adv.called@.len() && old(c).adv.called@[group as int],
{
    proof {
        super::lemma_opens_drop(c.adv.open@, c.tasks@, current);
        if c.adv.open@.len() > 0 {
            lemma_counted_drop(c.adv.looks, c.adv.open@);
        }
    }
    match c.adv.open.pop() {
        Some(Some((g, _))) => {
            if g != group {
                return Err(internal());
            }
        },
        _ => return Err(internal()),
    }
    Ok(c.adv.is_called(group))
}

/// `\K`: refused inside an assertion unless
/// `PCRE2_EXTRA_ALLOW_LOOKAROUND_BSK` (upstream's `ERR99`, reported at the
/// end of the pattern). Whether an assertion is open is the count of
/// them, [`State::looks`], which [`counted`] (part of the
/// compiler's invariant) makes the open-group list's `None` entries: one
/// check per `\K` rather than a walk of the list (#1406).
pub(crate) fn reset_match_start<U: CodeUnit>(c: &mut Compiler<'_, U>) -> (r: Result<(), CompileError>)
    ensures
        *final(c) == *old(c),
        r matches Err(e) ==> e.code == codes::ERROR_BACKSLASH_K_IN_LOOKAROUND,
        // Under the invariant, the answer of the walk of the open groups
        // this replaces.
        counted(old(c).adv.looks, old(c).adv.open@) ==> (r is Err <==> in_look(old(c).adv.open@)
            && old(c).ir.options.extra & EXTRA_ALLOW_LOOKAROUND_BSK == 0),
{
    proof {
        if counted(c.adv.looks, c.adv.open@) {
            lemma_counted_in_look(c.adv.looks, c.adv.open@);
        }
    }
    let in_assertion = c.adv.looks > 0;
    if in_assertion && c.ir.options.extra & EXTRA_ALLOW_LOOKAROUND_BSK == 0 {
        let end = match c.ir.root_node() {
            Some(n) => n.span.end,
            None => 0,
        };
        return Err(CompileError {
            code: codes::ERROR_BACKSLASH_K_IN_LOOKAROUND,
            offset: end,
        });
    }
    Ok(())
}

/// The end of the pattern, before `Match`: the pattern's own `GroupEnd`
/// if it is called, and every call's target.
pub(crate) fn finish<U: CodeUnit>(c: &mut Compiler<'_, U>, Tracked(m): Tracked<&mut super::work::Meter>) -> (r: Result<
    (),
    CompileError,
>)
    requires
        old(c).ops_inv(),
        old(c).tasks@.len() == 0,
    ensures
        // PW7: each call's patch is paid by the call.
        super::paid(*old(c), *final(c), old(m).n, final(m).n, r is Ok, 0),
        super::none_called(&old(c).adv) ==> final(c).depth == old(c).depth && final(c).exits == old(c).exits,
        old(c).adv.open@.len() == 0 && old(c).adv.exits@.len() == 0 && super::none_called(&old(c).adv) ==> r is Ok,
        r is Ok ==> final(c).ops_inv() && grows(&old(c).prog, &final(c).prog),
        r is Ok ==> final(c).adv.calls@.len() == 0,
        final(c).tasks == old(c).tasks,
        final(c).ir == old(c).ir,
        old(c).prog.insts@.len() <= final(c).prog.insts@.len(),
        final(c).prog.captures == old(c).prog.captures,
        final(c).prog.compile_options == old(c).prog.compile_options,
        r is Ok ==> (super::none_called(&old(c).adv) ==> final(c).prog == old(c).prog && super::none_called(&final(c).adv)),
        final(c).exits == old(c).exits,
        r is Ok && super::lead::no_recurse(old(c).prog.insts@) ==> (final(c).prog.insts@ == old(c).prog.insts@
            || final(c).prog.insts@ == old(c).prog.insts@.push(Inst::GroupEnd { group: 0 })),
{
    let ghost ins0 = c.prog.insts@;
    let ghost no_rec = super::lead::no_recurse(ins0);
    if !c.adv.open.is_empty() || !c.adv.exits.is_empty() {
        return Err(internal());
    }
    if c.adv.is_called(0) {
        c.emit(Inst::GroupEnd { group: 0 })?;
    }
    let ghost ins1 = c.prog.insts@;
    proof {
        if no_rec && ins1 != ins0 {
            super::lead::lemma_no_recurse_push(ins0, Inst::GroupEnd { group: 0 });
        }
    }
    // Each call patched so far calls its group's start, a closed frame's
    // (no task is left, so every frame is closed).
    let ghost calls = c.adv.calls@;
    let mut k = 0;
    while k < c.adv.calls.len()
        invariant
            super::none_called(&old(c).adv) ==> c.adv.calls@.len() == 0 && c.prog == old(c).prog && super::none_called(&c.adv),
            super::none_called(&old(c).adv) ==> c.depth == old(c).depth && c.exits == old(c).exits,
            c.ir == old(c).ir,
            c.prog.captures == old(c).prog.captures,
            c.tasks == old(c).tasks,
            c.tasks@.len() == 0,
            c.prog.compile_options == old(c).prog.compile_options,
            c.ops_inv(),
            grows(&old(c).prog, &c.prog),
            c.adv.calls@ == calls,
            super::checked(c.prog.insts@, c.frames@, calls, k as int),
            c.exits == old(c).exits,
            no_rec ==> c.prog.insts@ == ins1 && super::lead::no_recurse(ins1),
            ins1 == old(c).prog.insts@ || ins1 == old(c).prog.insts@.push(Inst::GroupEnd { group: 0 }),
            no_rec == super::lead::no_recurse(old(c).prog.insts@),
            k <= calls.len(),
            m.n == old(m).n + k,
            c.adv.exits == old(c).adv.exits,
            calls == old(c).adv.calls@,
        decreases calls.len() - k,
    {
        proof {
            m.n = m.n + 1;
        }
        patch_call(c, k)?;
        k += 1;
    }
    proof {
        super::lemma_checked_all(c.prog.insts@, c.tasks@, c.frames@, c.adv.starts@, calls);
    }
    let _ = take_calls(&mut c.adv.calls);
    proof {
        assert(c.adv.calls@ =~= Seq::<u32>::empty());
    }
    Ok(())
}

/// One step of [`finish`]'s pass: call `k` patched to its group's start.
/// A function of its own so that its proof runs apart from the loop's.
#[verifier::spinoff_prover]
fn patch_call<U: CodeUnit>(c: &mut Compiler<'_, U>, k: usize) -> (r: Result<(), CompileError>)
    requires
        old(c).ops_inv(),
        old(c).tasks@.len() == 0,
        k < old(c).adv.calls@.len(),
        super::checked(old(c).prog.insts@, old(c).frames@, old(c).adv.calls@, k as int),
    ensures
        r is Ok ==> final(c).ops_inv() && grows(&old(c).prog, &final(c).prog),
        r is Ok ==> super::checked(final(c).prog.insts@, final(c).frames@, final(c).adv.calls@, k + 1),
        super::lead::no_recurse(old(c).prog.insts@) ==> r is Err,
        final(c).exits == old(c).exits,
        final(c).adv == old(c).adv,
        final(c).tasks == old(c).tasks,
        final(c).ir == old(c).ir,
        old(c).prog.insts@.len() <= final(c).prog.insts@.len(),
        final(c).prog.captures == old(c).prog.captures,
        final(c).prog.compile_options == old(c).prog.compile_options,
{
    // The begins' nesting goes through `set_inst` whole; unfolded, its
    // scan quantifier swamps this proof.
    hide(super::nest_ok);
    let ghost calls = c.adv.calls@;
    let at = c.adv.calls[k];
    let Inst::Recurse {
        group: r_group,
        target: _,
        returns: r_returns,
    } = c.inst_at(at)?
    else {
        return Err(internal());
    };
    proof {
        if super::lead::no_recurse(c.prog.insts@) {
            super::lead::lemma_no_recurse_at(c.prog.insts@, at as int);
        }
    }
    let target = if r_group == 0 {
        0
    } else {
        let g = match usize::try_from(r_group) {
            Ok(g) => g,
            Err(_) => return Err(internal()),
        };
        match c.adv.starts.get(g) {
            Some(Some(t)) => *t,
            _ => return Err(internal()),
        }
    };
    let inst = Inst::Recurse {
        group: r_group,
        target,
        returns: r_returns,
    };
    proof {
        assert(calls[k as int] == at);
        assert(super::listed(c.adv.calls@, at as int));
        if r_group != 0 {
            assert(c.adv.starts@[r_group as int] == Some(target));
        }
        super::lemma_call_start(c.prog.insts@, c.tasks@, c.frames@, r_group, target);
        super::lemma_checked_step(c.prog.insts@, c.tasks@, c.exits@, c.adv.exits@, c.frames@, calls, k as int, inst);
    }
    c.set_inst(at, inst)
}

/// `std::mem::take(calls)`.
fn take_calls(calls: &mut Vec<u32>) -> (r: Vec<u32>)
    ensures
        r@ == old(calls)@,
        final(calls)@.len() == 0,
{
    let mut r = Vec::new();
    core::mem::swap(calls, &mut r);
    r
}

/// A quantifier, before the core compiler handles it: upstream's rules for
/// quantified assertions and always-false conditions, and `{0}` items that
/// contain a called group. `None` means it is dealt with here.
// Nested `if`s, not a let chain, which Verus does not support.
#[allow(clippy::collapsible_if)]
pub(crate) fn repeat<U: CodeUnit>(c: &mut Compiler<'_, U>, r: &Repeat, Tracked(m): Tracked<&mut super::work::Meter>) -> (res: Result<Option<Repeat>, CompileError>)
    requires
        old(c).ops_inv(),
        super::prov::reached_by(old(c).ir, r.child.spec_index() as int),
    ensures
        final(m).n <= old(m).n + 2 * super::work::bref(old(c).ir.nodes@, r.child.spec_index() as int),
        res matches Ok(None) ==> super::cpot(*final(c)) <= super::cpot(*old(c)) + 1 + super::work::tcost(old(c).ir, Task::Node(r.child)),
        res matches Ok(Some(_)) ==> super::cpot(*final(c)) <= super::cpot(*old(c)) + 1,
        res is Ok ==> final(c).ops_inv() && grows(&old(c).prog, &final(c).prog),
        final(c).ir == old(c).ir,
        old(c).prog.insts@.len() <= final(c).prog.insts@.len(),
        final(c).prog.captures == old(c).prog.captures,
        final(c).prog.compile_options == old(c).prog.compile_options,
        res matches Ok(Some(q)) ==> q.child == r.child,
        res matches Ok(Some(_)) ==> sw(final(c).ir, final(c).tasks@) == sw(old(c).ir, old(c).tasks@),
        res matches Ok(None) ==> sw(final(c).ir, final(c).tasks@) <= sw(old(c).ir, old(c).tasks@) + cw(old(c).ir, r.child),
        r.child.spec_index() < old(c).ir.nodes@.len() && (cg_pcre2_syntax::subset::ir_item(&old(c).ir.nodes@[r.child.spec_index() as int].kind)
            || old(c).ir.nodes@[r.child.spec_index() as int].kind is Group || old(c).ir.nodes@[r.child.spec_index() as int].kind is Capture)
            && r.max != Some(0u32) ==> res == Ok::<
            Option<Repeat>,
            CompileError,
        >(Some(*r)) && *final(c) == *old(c),
        res is Ok && crate::linear::lead_only(old(c).ir) && super::lead::post(old(c).ir, old(c).prog.insts@, old(c).tasks@, old(c).exits@)
            && super::lead::kids_ok(old(c).ir, old(c).prog.insts@, NodeKind::Repeat(*r)) ==> super::lead::post(
            old(c).ir,
            final(c).prog.insts@,
            final(c).tasks@,
            final(c).exits@,
        ),
{
    let ghost (i0, t0, e0) = (c.prog.insts@, c.tasks@, c.exits@);
    let ghost lead_on = crate::linear::lead_only(c.ir) && super::lead::post(c.ir, i0, t0, e0) && super::lead::kids_ok(
        c.ir,
        i0,
        NodeKind::Repeat(*r),
    );
    let ghost child_id = r.child;
    let child = c.node(r.child)?;
    proof {
        if lead_on {
            super::lead::lemma_reached_kind(c.ir, r.child.spec_index() as int);
            assert(cg_pcre2_syntax::ir::is_child(&NodeKind::Repeat(*r), child_id));
        }
    }
    let mut r = *r;
    match &child.kind {
        NodeKind::Lookaround(_) | NodeKind::ScanSubstring { .. } => {
            // A quantified `(?!)` is a group upstream, compiled once
            // (`assertion` enters none for it).
            if c.guard.is_some() && empty_neg_ahead(c.ir, r.child) {
                c.check_guard_below()?;
            }
            if r.max.is_none() {
                r.max = match r.min.checked_add(1) {
                    Some(m) => Some(m),
                    None => return Err(internal()),
                };
            }
        },
        NodeKind::Conditional(cond)
            if cond.no.is_none() && matches!(cond.cond, Condition::Define | Condition::Version(false)) =>
        {
            c.push(Task::Node(r.child))?;
            return Ok(None);
        },
        _ => {},
    }
    if r.max == Some(0u32) {
        // Upstream's OP_SKIPZERO: the item is never run, but upstream
        // compiles it. It is compiled, and jumped over, when a call can
        // reach a group inside it, when it holds a callout, which
        // `pcre2_callout_enumerate` lists, and with a recursion guard,
        // which is asked about its groups (#1761).
        if c.guard.is_some() || c.adv.has_target(r.child) {
            let at = c.emit(Inst::Jump(0))?;
            proof {
                if lead_on {
                    super::lead::lemma_emit_ph(c.ir, i0, t0, e0, Inst::Jump(0));
                    super::lead::lemma_but_push(c.ir, c.prog.insts@, t0, e0, at as int, Task::Adv(AdvTask::Land { at }));
                    super::lead::lemma_push_but(c.ir, c.prog.insts@, t0.push(Task::Adv(AdvTask::Land { at })), e0, -1, Task::Node(child_id));
                }
            }
            c.push(Task::Adv(AdvTask::Land { at }))?;
            c.push(Task::Node(r.child))?;
        }
        return Ok(None);
    }
    if r.min == 0 {
        if let NodeKind::Backref(groups) = &child.kind {
            // Upstream's repeated `OP_REF` skips a reference repeated from
            // zero when its group is unset, without the partial-match
            // check that a failed reference makes (#257): the loop runs
            // only if the group is set.
            let cond = if groups.len() == 1 {
                vm::Condition::Group(checked_group(c, groups[0])?)
            } else {
                vm::Condition::GroupList(list(c, groups, Tracked(m))?)
            };
            let at = c.emit(Inst::Cond { cond, no: 0 })?;
            // Below the loop's tasks, so it lands after the loop.
            c.push(Task::Adv(AdvTask::Land { at }))?;
        }
    }
    Ok(Some(r))
}

// ---- nodes ----

/// Compiles an advanced node (one the core compiler does not handle).
#[verifier::spinoff_prover]
pub(crate) fn enter<U: CodeUnit>(
    c: &mut Compiler<'_, U>,
    id: NodeId,
    node: &Node,
    Tracked(m): Tracked<&mut super::work::Meter>,
    Tracked(cl): Tracked<&mut super::work::Meter>,
) -> (r: Result<(), CompileError>)
    requires
        old(c).ir.wf(),
        id.spec_index() < old(c).ir.nodes@.len(),
        *node == old(c).ir.nodes@[id.spec_index() as int],
        old(c).ops_inv(),
        super::prov::reached_by(old(c).ir, id.spec_index() as int),
    ensures
        super::paid_closes(
            *old(c),
            *final(c),
            old(m).n,
            final(m).n,
            old(cl).n,
            final(cl).n,
            r is Ok,
            super::work::tcost(old(c).ir, Task::Node(id)) - 1,
        ),
        r is Ok ==> final(c).ops_inv() && grows(&old(c).prog, &final(c).prog),
        final(c).ir == old(c).ir,
        final(c).prog.captures == old(c).prog.captures,
        final(c).prog.compile_options == old(c).prog.compile_options,
        r is Ok ==> sw(final(c).ir, final(c).tasks@) < sw(old(c).ir, old(c).tasks@) + cw(old(c).ir, id),
{
    let ghost k = id.spec_index() as int;
    proof {
        assert(children_below(&c.ir.nodes@[k].kind, k));
        lemma_cw_pos(c.ir, id);
        lemma_cond_lighter(c.ir, id);
        assert(kind_of(c.ir, id) == Some(node.kind));
        super::work::lemma_node_share(c.ir, k);
        super::work::lemma_own(c.ir.nodes@, k);
    }
    match &node.kind {
        NodeKind::Backref(groups) => {
            backref(c, node, groups, Ghost(k), Tracked(m))?;
        },
        NodeKind::Atomic(child) => {
            proof {
                lemma_one_lighter(c.ir, *child, id);
                super::prov::lemma_reached_child(c.ir, k, *child);
                super::work::lemma_one_share(c.ir, k, *child);
            }
            c.enter_group()?;
            c.emit_atomic()?;
            c.push(Task::Node(*child))?;
        },
        NodeKind::Lookaround(_) | NodeKind::ScanSubstring { .. } => {
            assertion(c, id, false, Tracked(m))?;
        },
        NodeKind::Conditional(cond) => {
            proof {
                super::work::lemma_cond_share(c.ir, id);
            }
            c.enter_group()?;
            match &cond.cond {
                Condition::Assertion { callout, .. } => {
                    c.push(Task::Adv(AdvTask::CondAssertion { cond: id }))?;
                    if let Some(callout) = callout {
                        proof {
                            super::prov::lemma_reached_child(c.ir, k, *callout);
                            assert(child_seq(&c.ir.nodes@[k].kind)[0] == *callout);
                            super::work::lemma_csz(c.ir.nodes@, k, *callout);
                        }
                        c.push(Task::Node(*callout))?;
                    }
                },
                other => {
                    let site = cond_site(c, other, Tracked(m))?;
                    branches(c, id, site)?;
                },
            }
        },
        NodeKind::Recurse(r) => {
            recurse(c, r, Tracked(m))?;
        },
        NodeKind::Verb(v) => {
            verb(c, v, Tracked(m), Tracked(cl))?;
        },
        NodeKind::Callout(co) => {
            callout(c, co, Tracked(m))?;
        },
        NodeKind::ScriptRun { atomic, child } => {
            proof {
                lemma_one_lighter(c.ir, *child, id);
                super::prov::lemma_reached_child(c.ir, k, *child);
                super::work::lemma_one_share(c.ir, k, *child);
            }
            c.enter_group()?;
            let (reg, _) = c.reg(false)?;
            c.push(Task::Emit(Inst::ScriptRun { reg }))?;
            if *atomic {
                // Upstream's script run around an atomic group: two
                // groups to the guard, the body one deeper (#1761).
                c.enter_group()?;
                c.emit_atomic()?;
            }
            c.push(Task::Node(*child))?;
        },
        _ => return Err(internal()),
    }
    Ok(())
}

/// A backreference to one group or to a list of them, node `k` (its
/// provenance, `prov::items_from`).
fn backref<U: CodeUnit>(
    c: &mut Compiler<'_, U>,
    node: &Node,
    groups: &[u32],
    Ghost(k): Ghost<int>,
    Tracked(m): Tracked<&mut super::work::Meter>,
) -> (r: Result<(), CompileError>)
    requires
        old(c).ops_inv(),
        0 <= k < old(c).ir.nodes@.len(),
        old(c).ir.nodes@[k] == *node,
        node.kind is Backref,
        super::prov::reached_by(old(c).ir, k),
    ensures
        final(m).n <= old(m).n + 2 * groups@.len(),
        r is Ok ==> super::cpot(*final(c)) == super::cpot(*old(c)),
        r is Ok ==> final(c).ops_inv() && grows(&old(c).prog, &final(c).prog),
        final(c).tasks == old(c).tasks,
        final(c).ir == old(c).ir,
        old(c).prog.insts@.len() <= final(c).prog.insts@.len(),
        final(c).prog.captures == old(c).prog.captures,
        final(c).prog.compile_options == old(c).prog.compile_options,
{
    let caseless = node.options.compile & CASELESS != 0;
    // An inline (?r) gives the reference its own case options
    // (#114); the program's apply otherwise.
    let case = EXTRA_CASELESS_RESTRICT | EXTRA_TURKISH_CASING;
    let extra = node.options.extra & case;
    let own = caseless && extra != c.prog.extra_options & case;
    let inst = if groups.len() == 1 {
        let group = checked_group(c, groups[0])?;
        if own {
            Inst::BackrefCaseless { group, extra }
        } else {
            Inst::Backref { group, caseless }
        }
    } else if own {
        Inst::BackrefListCaseless {
            list: list(c, groups, Tracked(m))?,
            extra,
        }
    } else {
        Inst::BackrefList {
            list: list(c, groups, Tracked(m))?,
            caseless,
        }
    };
    proof {
        if super::prov::traced(inst) {
            assert(super::prov::item_from(c.ir, c.prog.classes@, c.prog.literals@, c.prog.sets@, k, inst));
        }
    }
    c.emit(inst)?;
    Ok(())
}

/// A recursion or subroutine call; its target is patched at the end
/// ([`finish`]).
pub(crate) fn recurse<U: CodeUnit>(
    c: &mut Compiler<'_, U>,
    r: &cg_pcre2_syntax::ir::Recurse,
    Tracked(m): Tracked<&mut super::work::Meter>,
) -> (res: Result<(), CompileError>)
    requires
        old(c).ops_inv(),
    ensures
        final(m).n <= old(m).n + 2 * super::work::ret_groups(*r),
        res is Ok ==> super::cpot(*final(c)) == super::cpot(*old(c)) + 1,
        res is Ok ==> final(c).ops_inv() && grows(&old(c).prog, &final(c).prog),
        final(c).frames == old(c).frames,
        final(c).kinds == old(c).kinds,
        final(c).exits == old(c).exits,
        final(c).tasks == old(c).tasks,
        final(c).ir == old(c).ir,
        old(c).prog.insts@.len() <= final(c).prog.insts@.len(),
        final(c).prog.captures == old(c).prog.captures,
        final(c).prog.compile_options == old(c).prog.compile_options,
{
    let returns = match &r.returns {
        Some(groups) => Some(list(c, groups, Tracked(m))?),
        None => None,
    };
    let group = checked_group(c, r.group)?;
    // Listed before it is emitted, so every `Recurse` is listed or patched.
    let at = c.pc()?;
    let ghost calls0 = c.adv.calls@;
    try_push(&mut c.adv.calls, at)?;
    proof {
        super::lemma_calls_more(c.prog.insts@, c.tasks@, c.frames@, c.adv.starts@, calls0, at);
    }
    c.emit(Inst::Recurse {
        group,
        target: 0,
        returns,
    })?;
    Ok(())
}

/// Emits the condition of a conditional group other than an assertion
/// (module documentation) and says where its "no" branch is linked in.
fn cond_site<U: CodeUnit>(c: &mut Compiler<'_, U>, other: &Condition, Tracked(m): Tracked<&mut super::work::Meter>) -> (r: Result<
    Site,
    CompileError,
>)
    requires
        old(c).ops_inv(),
    ensures
        final(m).n <= old(m).n + 2 * super::work::cond_groups(*other),
        r is Ok ==> super::cpot(*final(c)) == super::cpot(*old(c)),
        r matches Ok(Site::Jump(at)) ==> super::jump_at(final(c).prog.insts@, at as int),
        r is Ok ==> final(c).ops_inv() && grows(&old(c).prog, &final(c).prog),
        r matches Ok(s) ==> super::site_new(final(c).prog.insts@.len() as int, final(c).tasks@, final(c).frames@, s),
        final(c).tasks == old(c).tasks,
        final(c).ir == old(c).ir,
        old(c).prog.insts@.len() <= final(c).prog.insts@.len(),
        final(c).prog.captures == old(c).prog.captures,
        final(c).prog.compile_options == old(c).prog.compile_options,
{
    Ok(match other {
    Condition::Group(groups) => {
        let cond = if groups.len() == 1 {
            vm::Condition::Group(checked_group(c, groups[0])?)
        } else {
            vm::Condition::GroupList(list(c, groups, Tracked(m))?)
        };
        Site::Cond(c.emit(Inst::Cond { cond, no: 0 })?)
    },
    Condition::RecursionAny => Site::Cond(c.emit(Inst::Cond {
        cond: vm::Condition::Recursion,
        no: 0,
    })?),
    Condition::Recursion(groups) => {
        let cond = if groups.len() == 1 {
            vm::Condition::RecursionGroup(checked_group(c, groups[0])?)
        } else {
            vm::Condition::RecursionList(list(c, groups, Tracked(m))?)
        };
        Site::Cond(c.emit(Inst::Cond { cond, no: 0 })?)
    },
    Condition::Define | Condition::Version(false) => {
        Site::Jump(c.emit(Inst::Jump(0))?)
    },
    Condition::Version(true) => Site::None,
    Condition::Assertion { .. } => return Err(internal()),
    })
}

/// A backtracking verb: `(*ACCEPT)` closes the open groups first, and a
/// name is a `(*MARK)` before the verb (module documentation). PW7:
/// `(*ACCEPT)`'s closes are counted on `cl`, one step each and one more
/// ([`close_open_groups`]).
#[verifier::spinoff_prover]
fn verb<U: CodeUnit>(
    c: &mut Compiler<'_, U>,
    v: &cg_pcre2_syntax::ir::Verb,
    Tracked(m): Tracked<&mut super::work::Meter>,
    Tracked(cl): Tracked<&mut super::work::Meter>,
) -> (r: Result<(), CompileError>)
    requires
        old(c).ops_inv(),
    ensures
        final(m).n <= old(m).n + 5 * super::work::verb_chars(*v) + 1 + (final(cl).n - old(cl).n),
        old(cl).n <= final(cl).n,
        super::closes_capped(old(cl).n, final(cl).n, old(c).prog.insts@.len()),
        final(cl).n - old(cl).n <= final(c).prog.insts@.len() - old(c).prog.insts@.len(),
        r is Ok ==> super::cpot(*final(c)) == super::cpot(*old(c)),
        r is Ok ==> final(c).ops_inv() && grows(&old(c).prog, &final(c).prog),
        final(c).tasks == old(c).tasks,
        final(c).ir == old(c).ir,
        final(c).prog.captures == old(c).prog.captures,
        final(c).prog.compile_options == old(c).prog.compile_options,
{
    let ghost l0 = c.prog.insts@.len();
    let name = match &v.name {
        Some(chars) => Some(verb_name(c, chars, Tracked(m))?),
        None => None,
    };
    match v.kind {
        VerbKind::Accept => {
            if name.is_some() {
                c.emit(Inst::Verb {
                    verb: Verb::Mark,
                    name,
                })?;
            }
            // #2075: directly in a branch of a per-branch lookbehind that
            // `(*ACCEPT)` ends whole, the branch's register says so.
            if let Some((reg, at)) = behind_set(&mut c.behind, c.adv.looks)? {
                let started = match c.prog.insts.get(at as usize) {
                    Some(Inst::RegSet { reg: r0, .. }) => *r0 == reg,
                    _ => false,
                };
                if !started {
                    return Err(internal());
                }
                proof {
                    // The register's first write is a count's.
                    assert(super::reg_kind_ok(c.kinds@, c.prog.insts@[at as int]));
                }
                c.emit(Inst::RegSet { reg, value: 1 })?;
            }
            // The closes come after the name and the mark: their cap from
            // here is within the cap from the start.
            proof {
                assert(l0 <= c.prog.insts@.len());
            }
            close_open_groups(c, Tracked(m), Tracked(cl))?;
            c.emit(Inst::Verb {
                verb: Verb::Accept,
                name: None,
            })?;
        },
        VerbKind::Fail => {
            if name.is_some() {
                c.emit(Inst::Verb {
                    verb: Verb::Mark,
                    name,
                })?;
            }
            c.emit(Inst::Fail)?;
        },
        VerbKind::Mark => {
            if name.is_none() {
                return Err(internal());
            }
            c.emit(Inst::Verb {
                verb: Verb::Mark,
                name,
            })?;
        },
        VerbKind::Commit | VerbKind::Prune | VerbKind::Skip | VerbKind::Then => {
            let verb = match v.kind {
                VerbKind::Commit => Verb::Commit,
                VerbKind::Prune => Verb::Prune,
                VerbKind::Skip => Verb::Skip,
                _ => Verb::Then,
            };
            c.emit(Inst::Verb { verb, name })?;
        },
    }
    Ok(())
}

/// A callout: its point goes to the program's callouts.
fn callout<U: CodeUnit>(c: &mut Compiler<'_, U>, co: &Callout, Tracked(m): Tracked<&mut super::work::Meter>) -> (r: Result<
    (),
    CompileError,
>)
    requires
        old(c).ops_inv(),
    ensures
        final(m).n <= old(m).n + super::work::callout_text(*co),
        r is Ok ==> super::cpot(*final(c)) == super::cpot(*old(c)),
        r is Ok ==> final(c).ops_inv() && grows(&old(c).prog, &final(c).prog),
        final(c).tasks == old(c).tasks,
        final(c).ir == old(c).ir,
        old(c).prog.insts@.len() <= final(c).prog.insts@.len(),
        final(c).prog.captures == old(c).prog.captures,
        final(c).prog.compile_options == old(c).prog.compile_options,
{
    let point = match &co.kind {
        CalloutKind::Number(n) => CalloutPoint {
            number: *n,
            string: None,
            string_offset: 0,
            pattern_position: co.pattern_position,
            next_item_length: co.next_item_length,
        },
        CalloutKind::String { text, offset, .. } => {
            let mut s = Vec::new();
            if vec_try_reserve_exact(&mut s, text.len()).is_err() {
                return Err(heap_failed());
            }
            // The text is widened code units (design 4.9).
            let mut k = 0;
            while k < text.len()
                invariant
                    c.ir == old(c).ir,
                    c.tasks == old(c).tasks,
                    c.prog == old(c).prog,
                    c.adv == old(c).adv,
                    k <= text@.len(),
                    s@.len() == k,
                    crate::budget::spec_capacity(&s) >= text@.len(),
                    c.exits == old(c).exits,
                    m.n == old(m).n + k,
                    text@.len() == super::work::callout_text(*co),
                decreases text@.len() - k,
            {
                proof {
                    m.n = m.n + 1;
                }
                match U::from_value(text[k]) {
                    Some(u) => crate::budget::push_within(&mut s, u),
                    None => return Err(internal()),
                }
                k += 1;
            }
            CalloutPoint {
                number: 0,
                string: Some(s),
                // Upstream's offset is one past the delimiter.
                string_offset: match offset.checked_add(1) {
                    Some(o) => o,
                    None => return Err(internal()),
                },
                pattern_position: co.pattern_position,
                next_item_length: co.next_item_length,
            }
        },
        CalloutKind::Auto => CalloutPoint {
            number: 255,
            string: None,
            string_offset: 0,
            pattern_position: co.pattern_position,
            next_item_length: co.next_item_length,
        },
    };
    let ghost p0 = c.prog;
    let i = table(&mut c.prog.callouts, point)?;
    proof {
        lemma_inv_grows(&p0, &c.prog, c.tasks@, &c.adv);
    }
    c.emit(Inst::Callout(i))?;
    Ok(())
}

/// Runs an [`AdvTask`].
#[verifier::spinoff_prover]
pub(crate) fn task<U: CodeUnit>(c: &mut Compiler<'_, U>, t: AdvTask, Tracked(m): Tracked<&mut super::work::Meter>) -> (r: Result<
    (),
    CompileError,
>)
    requires
        old(c).ir.wf(),
        old(c).ops_inv_with(Task::Adv(t)),
        super::task_reached(old(c).ir, Task::Adv(t)),
        super::task_patch(old(c).prog.insts@, Task::Adv(t)),
    ensures
        super::paid(*old(c), *final(c), old(m).n, final(m).n, r is Ok, super::work::tcost(old(c).ir, Task::Adv(t)) - 1),
        r is Ok ==> final(c).ops_inv() && grows(&old(c).prog, &final(c).prog),
        final(c).ir == old(c).ir,
        old(c).prog.insts@.len() <= final(c).prog.insts@.len(),
        final(c).prog.captures == old(c).prog.captures,
        final(c).prog.compile_options == old(c).prog.compile_options,
        r is Ok ==> sw(final(c).ir, final(c).tasks@) < sw(old(c).ir, old(c).tasks@) + tw(old(c).ir, Task::Adv(t))
            || (sw(final(c).ir, final(c).tasks@) == sw(old(c).ir, old(c).tasks@) + tw(old(c).ir, Task::Adv(t))
            && sr(final(c).ir, final(c).tasks@) < sr(old(c).ir, old(c).tasks@) + tr(old(c).ir, Task::Adv(t)) + 1),
        r is Ok ==> super::lead::post_step(
            old(c).ir,
            old(c).prog.insts@,
            old(c).tasks@,
            old(c).exits@,
            Task::Adv(t),
            final(c).prog.insts@,
            final(c).tasks@,
            final(c).exits@,
        ),
{
    let ghost (i0, t0, e0) = (c.prog.insts@, c.tasks@, c.exits@);
    let ghost lead_on = crate::linear::lead_only(c.ir) && super::lead::post(c.ir, i0, t0.push(Task::Adv(t)), e0);
    proof {
        if lead_on {
            super::lead::lemma_top(c.ir, i0, t0, e0, Task::Adv(t));
        }
    }
    proof {
        // Only a `LookEnd` or `BehindNext` patches a `LookStart` or closes a
        // begin.
        if !(t is LookEnd || t is BehindNext) {
            super::lemma_looks_drop(c.prog.insts@, c.tasks@, Task::Adv(t));
            super::lemma_balance_drop(c.prog.insts@, c.tasks@, Task::Adv(t));
            super::lemma_caps_drop(c.prog.insts@, c.tasks@, Task::Adv(t));
            super::lemma_frames_drop(c.prog.insts@, c.tasks@, Task::Adv(t), c.exits@, c.adv.exits@, c.frames@);
            super::lemma_opens_drop(c.adv.open@, c.tasks@, Task::Adv(t));
            super::lemma_nest_task(c.prog.insts@, c.tasks@, Task::Adv(t), c.frames@);
            super::lemma_calls_task(c.prog.insts@, c.tasks@, Task::Adv(t), c.frames@, c.adv.starts@, c.adv.calls@);
        }
    }
    match t {
        AdvTask::LookEnd { start } => {
            c.close_look(start, Ghost(Task::Adv(t)))?;
            proof {
                // The assertion's `None` is the list's top.
                super::lemma_opens_drop(c.adv.open@, c.tasks@, Task::Adv(t));
                assert(super::cpot(*c) == super::cpot(*old(c)));
                lemma_counted_drop(c.adv.looks, c.adv.open@);
            }
            match c.adv.open.pop() {
                Some(None) => {
                    // The assertion closes: one fewer open.
                    c.adv.looks -= 1;
                    Ok(())
                },
                _ => Err(internal()),
            }
        },
        AdvTask::Land { at } => {
            proof {
                assert(super::has_mark(Task::Adv(t), at as int));
            }
            let here = c.pc()?;
            let landed = match c.inst_at(at)? {
                Inst::Cond { cond, .. } => Inst::Cond { cond, no: here },
                _ => Inst::Jump(here),
            };
            c.set_inst(at, landed)?;
            proof {
                assert(super::cpot(*c) == super::cpot(*old(c)));
            }
            proof {
                if lead_on {
                    super::lead::lemma_patch(c.ir, i0, t0.push(Task::Adv(t)), e0, at as int, landed);
                    super::lead::lemma_drop(c.ir, c.prog.insts@, t0, e0, Task::Adv(t));
                }
            }
            Ok(())
        },
        AdvTask::CondAssertion { cond } => {
            let NodeKind::Conditional(cd) = &c.node(cond)?.kind else {
                return Err(internal());
            };
            let Condition::Assertion { assertion: a, .. } = cd.cond else {
                return Err(internal());
            };
            // The assertion's first instruction is the LookStart that
            // carries `cond_no`; its tasks go above the branches'.
            let site = Site::Look(c.pc()?);
            branches(c, cond, site)?;
            proof {
                super::prov::lemma_reached_child(c.ir, cond.spec_index() as int, a);
                let k = cond.spec_index() as int;
                assert(children_below(&c.ir.nodes@[k].kind, k));
                assert(cg_pcre2_syntax::ir::is_child(&c.ir.nodes@[k].kind, a));
                super::work::lemma_csz(c.ir.nodes@, k, a);
                assert(super::cpot(*c) + 8 <= super::cpot(*old(c)) + 1 + 8 * (
                super::work::yes_rest(c.ir, cond) + super::work::no_rest(c.ir, cond)));
                assert(super::work::assert_rest(c.ir, cond) == 1 + super::work::usz(c.ir.nodes@, a.spec_index() as int));
            }
            let r = assertion(c, a, true, Tracked(m));
            proof {
                assert(super::paid(*old(c), *c, old(m).n, m.n, r is Ok, super::work::tcost(old(c).ir, Task::Adv(t)) - 1));
            }
            r
        },
        AdvTask::CondNo { cond, site } => {
            let NodeKind::Conditional(cd) = &c.node(cond)?.kind else {
                return Err(internal());
            };
            proof {
                if let Some(a) = super::site_at(site) {
                    assert(super::has_mark(Task::Adv(t), a));
                }
            }
            match cd.no {
                Some(no) => {
                    let at = c.emit(Inst::Jump(0))?;
                    proof {
                        assert(super::jump_at(c.prog.insts@, at as int));
                    }
                    let here = c.pc()?;
                    link_no(c, site, here)?;
                    proof {
                        assert(super::cpot(*c) == super::cpot(*old(c)));
                    }
                    c.push(Task::Adv(AdvTask::Land { at }))?;
                    proof {
                        super::prov::lemma_reached_child(c.ir, cond.spec_index() as int, no);
                        let k = cond.spec_index() as int;
                        assert(children_below(&c.ir.nodes@[k].kind, k));
                        assert(cg_pcre2_syntax::ir::is_child(&c.ir.nodes@[k].kind, no));
                        super::work::lemma_csz(c.ir.nodes@, k, no);
                        assert(c.ir.nodes@[k].kind == NodeKind::Conditional(*cd));
                        assert(cd.no == Some(no));
                        assert(super::work::no_rest(c.ir, cond) == super::work::csz(c.ir.nodes@, k, no));
                        assert(no.spec_index() < k);
                        assert(super::work::no_rest(c.ir, cond) == 1 + super::work::usz(c.ir.nodes@, no.spec_index() as int));
                    }
                    let ghost mid = *c;
                    let r = c.push(Task::Node(no));
                    proof {
                        assert(super::work::tcost(old(c).ir, Task::Adv(t)) == 1 + 8 * super::work::no_rest(old(c).ir, cond));
                        if r is Ok {
                            assert(super::cpot(*c) == super::cpot(mid) + 8 * super::work::usz(c.ir.nodes@, no.spec_index() as int));
                            assert(super::cpot(mid) == super::cpot(*old(c)) + 1);
                        }
                        assert(m.n == old(m).n);
                        assert(c.ir == old(c).ir);
                        assert(super::paid(*old(c), *c, old(m).n, m.n, r is Ok, super::work::tcost(old(c).ir, Task::Adv(t)) - 1));
                    }
                    r
                },
                None => {
                    let here = c.pc()?;
                    link_no(c, site, here)
                },
            }
        },
        AdvTask::BehindNext {
            look,
            index,
            inner,
            split,
            base,
        } => behind_next(c, look, index, inner, split, base, Tracked(m)),
    }
}

/// Pushes the tasks for a conditional's branches.
fn branches<U: CodeUnit>(c: &mut Compiler<'_, U>, cond: NodeId, site: Site) -> (r: Result<(), CompileError>)
    requires
        old(c).ops_inv(),
        super::prov::reached_by(old(c).ir, cond.spec_index() as int),
        site matches Site::Jump(at) ==> super::jump_at(old(c).prog.insts@, at as int),
        super::site_new(old(c).prog.insts@.len() as int, old(c).tasks@, old(c).frames@, site),
    ensures
        r is Ok ==> final(c).ops_inv(),
        final(c).ir == old(c).ir,
        final(c).prog == old(c).prog,
        r is Ok ==> sw(final(c).ir, final(c).tasks@) == sw(old(c).ir, old(c).tasks@) + no_w(old(c).ir, cond) + yes_w(old(c).ir, cond),
        old(c).ir.wf() && r is Ok ==> super::cpot(*final(c)) + 8 <= super::cpot(*old(c)) + 1 + 8 * (
        super::work::yes_rest(old(c).ir, cond) + super::work::no_rest(old(c).ir, cond)),
{
    let NodeKind::Conditional(cd) = &c.node(cond)?.kind else {
        return Err(internal());
    };
    c.push(Task::Adv(AdvTask::CondNo { cond, site }))?;
    proof {
        super::prov::lemma_reached_child(c.ir, cond.spec_index() as int, cd.yes);
        if c.ir.wf() {
            let k = cond.spec_index() as int;
            assert(children_below(&c.ir.nodes@[k].kind, k));
            assert(cg_pcre2_syntax::ir::is_child(&c.ir.nodes@[k].kind, cd.yes));
            super::work::lemma_csz(c.ir.nodes@, k, cd.yes);
        }
    }
    c.push(Task::Node(cd.yes))
}

/// Points a condition at its "no" branch.
fn link_no<U: CodeUnit>(c: &mut Compiler<'_, U>, site: Site, no: u32) -> (r: Result<(), CompileError>)
    requires
        old(c).ops_inv(),
        site matches Site::Jump(at) ==> super::jump_at(old(c).prog.insts@, at as int),
        no <= old(c).prog.insts@.len(),
        no == old(c).prog.insts@.len(),
        super::site_at(site) matches Some(a) ==> super::starts_le(old(c).tasks@, a),
    ensures
        r is Ok ==> super::keeps_patches(old(c).prog.insts@, final(c).prog.insts@),
        r is Ok ==> final(c).ops_inv() && grows(&old(c).prog, &final(c).prog),
        final(c).tasks == old(c).tasks,
        final(c).exits == old(c).exits,
        final(c).adv == old(c).adv,
        final(c).frames == old(c).frames,
        final(c).ir == old(c).ir,
        old(c).prog.insts@.len() <= final(c).prog.insts@.len(),
        final(c).prog.captures == old(c).prog.captures,
        final(c).prog.compile_options == old(c).prog.compile_options,
{
    match site {
        Site::Cond(at) => {
            let Inst::Cond { cond: kept, .. } = c.inst_at(at)? else {
                return Err(internal());
            };
            c.set_inst(at, Inst::Cond { cond: kept, no })?;
        },
        Site::Look(at) => {
            let Inst::LookStart {
                look: kept_look,
                end: kept_end,
                cond_no: Some(_),
            } = c.inst_at(at)?
            else {
                return Err(internal());
            };
            c.set_inst(at, Inst::LookStart {
                look: kept_look,
                end: kept_end,
                cond_no: Some(no),
            })?;
        },
        Site::Jump(at) => c.set_inst(at, Inst::Jump(no))?,
        Site::None => {},
    }
    Ok(())
}

/// Node `id` is an empty negative lookahead, `(?!)`: one whose body is
/// empty in upstream's parsed pattern (`Lookaround::empty_body`, which
/// lowering takes from `Ast::empty_body`, as the driver's guard walk
/// does). Upstream's parser makes one with no quantifier `(*FAIL)`, so it
/// compiles no group and asks the recursion guard nothing for it; with a
/// quantifier it is a group (#1761).
fn empty_neg_ahead(ir: &Ir, id: NodeId) -> bool {
    match ir.nodes.get(id.index()) {
        Some(n) => match &n.kind {
            NodeKind::Lookaround(l) => l.negated && matches!(l.direction, LookDirection::Ahead) && l.empty_body,
            _ => false,
        },
        None => false,
    }
}

/// Compiles lookaround or scan-substring node `id`; `cond` when it is a
/// conditional group's condition.
fn assertion<U: CodeUnit>(c: &mut Compiler<'_, U>, id: NodeId, cond: bool, Tracked(m): Tracked<&mut super::work::Meter>) -> (r: Result<
    (),
    CompileError,
>)
    requires
        old(c).ir.wf(),
        old(c).ops_inv(),
        super::prov::reached_by(old(c).ir, id.spec_index() as int),
    ensures
        super::paid(*old(c), *final(c), old(m).n, final(m).n, r is Ok, super::work::tcost(old(c).ir, Task::Node(id)) - 1),
        r is Ok ==> final(c).ops_inv() && grows(&old(c).prog, &final(c).prog),
        final(c).ir == old(c).ir,
        old(c).prog.insts@.len() <= final(c).prog.insts@.len(),
        final(c).prog.captures == old(c).prog.captures,
        final(c).prog.compile_options == old(c).prog.compile_options,
        r is Ok ==> sw(final(c).ir, final(c).tasks@) < sw(old(c).ir, old(c).tasks@) + cw(old(c).ir, id),
{
    proof {
        super::work::lemma_usz(c.ir.nodes@, id.spec_index() as int);
    }
    let node = c.node(id)?;
    let ghost k = id.spec_index() as int;
    proof {
        assert(children_below(&c.ir.nodes@[k].kind, k));
        super::work::lemma_own(c.ir.nodes@, k);
    }
    // An empty negative lookahead is no group to the guard: upstream's
    // `(*FAIL)` without a quantifier, and with one `repeat` asks for it.
    // Without a guard the depth is not read, so it is entered as before.
    if c.guard.is_none() || !empty_neg_ahead(c.ir, id) {
        c.enter_group()?;
    }
    let cond_no = if cond { Some(0u32) } else { None };
    match &node.kind {
        NodeKind::ScanSubstring { groups, child } => {
            proof {
                lemma_one_lighter(c.ir, *child, id);
                super::prov::lemma_reached_child(c.ir, k, *child);
                super::work::lemma_one_share(c.ir, k, *child);
            }
            let look = Look {
                kind: LookKind::ScanSubstring {
                    list: list(c, groups, Tracked(m))?,
                },
                negated: false,
                // Not atomic: upstream backtracks into the body.
                atomic: false,
            };
            look_start(c, look, cond_no, *child)
        },
        NodeKind::Lookaround(l) => {
            proof {
                lemma_one_lighter(c.ir, l.child, id);
                super::prov::lemma_reached_child(c.ir, k, l.child);
                super::work::lemma_one_share(c.ir, k, l.child);
            }
            let kind = match (l.direction, l.length) {
                (LookDirection::Ahead, _) | (LookDirection::Behind, None) => LookKind::Ahead,
                (LookDirection::Behind, Some(len)) => match per_branch(l, order_free(c.ir, c.adv.quiet, l), Tracked(m)) {
                    None => {
                        // A length range out of order breaks the IR's own
                        // invariant.
                        if len.min > len.max {
                            return Err(internal());
                        }
                        LookKind::Behind {
                            min: len.min,
                            max: len.max,
                        }
                    },
                    Some(_) => return behind_branches(c, id, l, cond_no),
                },
            };
            let look = Look {
                kind,
                negated: l.negated,
                atomic: l.atomic,
            };
            look_start(c, look, cond_no, l.child)
        },
        _ => Err(internal()),
    }
}

/// `LookStart; child; LookEnd`.
fn look_start<U: CodeUnit>(
    c: &mut Compiler<'_, U>,
    look: Look,
    cond_no: Option<u32>,
    child: NodeId,
) -> (r: Result<(), CompileError>)
    requires
        old(c).ops_inv(),
        super::ops_ok(&old(c).prog, Inst::LookStart { look, end: 0, cond_no }),
        cond_no matches Some(n) ==> n == 0,
        super::prov::reached_by(old(c).ir, child.spec_index() as int),
    ensures
        r is Ok ==> super::cpot(*final(c)) == super::cpot(*old(c)) + 1 + super::work::tcost(old(c).ir, Task::Node(child)),
        r is Ok ==> final(c).ops_inv() && grows(&old(c).prog, &final(c).prog),
        final(c).ir == old(c).ir,
        old(c).prog.insts@.len() <= final(c).prog.insts@.len(),
        final(c).prog.captures == old(c).prog.captures,
        final(c).prog.compile_options == old(c).prog.compile_options,
        r is Ok ==> sw(final(c).ir, final(c).tasks@) == sw(old(c).ir, old(c).tasks@) + cw(old(c).ir, child),
{
    let ghost open0 = c.adv.open@;
    try_push(&mut c.adv.open, None)?;
    // The list's length (a `usize`) bounds the count, one more now.
    let _entries = c.adv.open.len();
    proof {
        lemma_counted_none(c.adv.looks, open0);
    }
    c.adv.looks += 1;
    let start = c.pc()?;
    proof {
        super::lemma_opens_push(open0, c.tasks@, Task::Adv(AdvTask::LookEnd { start }));
    }
    c.emit_look(Inst::LookStart { look, end: 0, cond_no }, Task::Adv(AdvTask::LookEnd { start }))?;
    c.push(Task::Node(child))
}

/// The branches of a lookbehind that must step back separately: `Some`
/// when they do not all try the same lengths, or when there are two or
/// more, they share a variable range and their order can change the
/// answer (#2063).
fn per_branch<'a>(
    l: &'a Lookaround,
    order_free: bool,
    Tracked(m): Tracked<&mut super::work::Meter>,
) -> (r: Option<&'a [cg_pcre2_syntax::ir::Length]>)
    ensures
        l.branches@.len() == 0 ==> r is None,
        final(m).n <= old(m).n + l.branches@.len(),
{
    if l.branches.is_empty() {
        return None;
    }
    let first = l.branches[0];
    let mut k = 0;
    while k < l.branches.len()
        invariant
            k <= l.branches@.len(),
            m.n == old(m).n + k,
        decreases l.branches@.len() - k,
    {
        proof {
            m.n = m.n + 1;
        }
        let b = l.branches[k];
        if b.min != first.min || b.max != first.max {
            return Some(&*l.branches);
        }
        k += 1;
    }
    // #2063: branches that share a variable range still step back per
    // branch upstream, all of one branch's lengths before the next. One
    // branch has no alternation to split, so it stays merged, and so does
    // a lookbehind whose answer the order cannot change (`order_free`).
    if first.min != first.max && l.branches.len() >= 2 && !order_free {
        return Some(&*l.branches);
    }
    None
}

/// Whether the order in which a lookbehind tries its branches cannot
/// change what it answers (#2063): an atomic assertion in a pattern with
/// no capture group, verb, mark, callout (`quiet`), `\K` or call. Then
/// only whether
/// some branch matches at some length is seen, so lengths may be tried
/// before branches.
fn order_free(ir: &Ir, quiet: bool, l: &Lookaround) -> bool {
    (l.atomic || l.negated) && quiet && ir.captures == 0 && !ir.facts.has_reset_match_start
        && !ir.facts.has_recursion
}

/// A lookbehind compiled per branch (module documentation): an outer
/// lookahead with the assertion's polarity and condition, around an
/// alternation of positive lookbehinds, one per branch.
fn behind_branches<U: CodeUnit>(
    c: &mut Compiler<'_, U>,
    id: NodeId,
    l: &Lookaround,
    cond_no: Option<u32>,
) -> (r: Result<(), CompileError>)
    requires
        old(c).ops_inv(),
        old(c).ir.wf(),
        kind_of(old(c).ir, id) matches Some(NodeKind::Lookaround(b)) && b.child == l.child,
        cond_no matches Some(n) ==> n == 0,
        super::prov::reached_by(old(c).ir, id.spec_index() as int),
    ensures
        r is Ok ==> super::cpot(*final(c)) + 2 * 8 <= super::cpot(*old(c)) + 2 + super::work::tcost(old(c).ir, Task::Node(l.child)),
        r is Ok ==> final(c).ops_inv() && grows(&old(c).prog, &final(c).prog),
        final(c).ir == old(c).ir,
        old(c).prog.insts@.len() <= final(c).prog.insts@.len(),
        final(c).prog.captures == old(c).prog.captures,
        final(c).prog.compile_options == old(c).prog.compile_options,
        r is Ok ==> sw(final(c).ir, final(c).tasks@) < sw(old(c).ir, old(c).tasks@) + cw(old(c).ir, id),
{
    proof {
        super::work::lemma_usz(c.ir.nodes@, l.child.spec_index() as int);
    }
    let ghost open0 = c.adv.open@;
    try_push(&mut c.adv.open, None)?;
    // The list's length (a `usize`) bounds the count, one more now.
    let _entries = c.adv.open.len();
    proof {
        lemma_counted_none(c.adv.looks, open0);
    }
    c.adv.looks += 1;
    let outer = c.pc()?;
    proof {
        super::lemma_opens_push(open0, c.tasks@, Task::Adv(AdvTask::LookEnd { start: outer }));
    }
    c.emit_look(
        Inst::LookStart {
            look: Look {
                kind: LookKind::Ahead,
                negated: l.negated,
                atomic: l.atomic,
            },
            end: 0,
            cond_no,
        },
        Task::Adv(AdvTask::LookEnd { start: outer }),
    )?;
    // #2075: an `(*ACCEPT)` in a branch ends the whole assertion (module
    // documentation). Where the outer lookahead's `LookEnd` would keep the
    // later branches (non-atomic), or put the mark back when no
    // `(*ACCEPT)` ended it (a condition), a register tells the exits
    // apart. Every `(*ACCEPT)` directly in a branch ends that branch's
    // lookbehind when reached there; reached through a call it ends the
    // call, which returns with the caller's registers (#2138), so it
    // cannot leave the caller's register set.
    if c.ir.facts.has_accept && (cond_no.is_some() || !(l.atomic || l.negated)) {
        let (reg, at) = c.reg(true)?;
        try_push(&mut c.behind, (c.adv.looks, reg, at, false))?;
    }
    let base = c.adv.exits.len();
    proof {
        lemma_look_lighter(c.ir, id);
    }
    behind_branch(c, id, l, 0, base)
}

/// Starts branch `index` of a per-branch lookbehind.
fn behind_branch<U: CodeUnit>(
    c: &mut Compiler<'_, U>,
    id: NodeId,
    l: &Lookaround,
    index: usize,
    base: usize,
) -> (r: Result<(), CompileError>)
    requires
        kind_of(old(c).ir, id) matches Some(NodeKind::Lookaround(b)) && b.child == l.child,
        old(c).ops_inv(),
        super::prov::reached_by(old(c).ir, id.spec_index() as int),
        forall|k: int| base <= k < old(c).adv.exits@.len() ==> super::starts_le(old(c).tasks@, #[trigger] old(c).adv.exits@[k] as int),
        // It waits above the outer lookahead's `LookEnd`.
        old(c).tasks@.len() > 0,
        old(c).tasks@.last() matches Task::Adv(AdvTask::LookEnd { .. }),
    ensures
        old(c).ir.wf() && r is Ok ==> super::cpot(*final(c)) + 8 <= super::cpot(*old(c)) + 1 + 8
            * super::work::rsum(old(c).ir.nodes@, super::work::look_child(old(c).ir, id), look_alts(old(c).ir, id), index as int),
        r is Ok ==> kind_of(old(c).ir, l.child) matches Some(NodeKind::Alternation(_)),
        r is Ok ==> final(c).ops_inv() && grows(&old(c).prog, &final(c).prog),
        final(c).ir == old(c).ir,
        old(c).prog.insts@.len() <= final(c).prog.insts@.len(),
        final(c).prog.captures == old(c).prog.captures,
        final(c).prog.compile_options == old(c).prog.compile_options,
        r is Ok ==> sw(final(c).ir, final(c).tasks@) == sw(old(c).ir, old(c).tasks@) + tail(old(c).ir, look_alts(old(c).ir, id), index as int),
        r is Ok ==> sr(final(c).ir, final(c).tasks@) == sr(old(c).ir, old(c).tasks@) + left2(look_alts(old(c).ir, id).len(), index as int) + 2,
        r is Ok ==> (index as int) < look_alts(old(c).ir, id).len(),
{
    let NodeKind::Alternation(alts) = &c.node(l.child)?.kind else {
        return Err(internal());
    };
    let (alt, len) = match (alts.get(index), l.branches.get(index)) {
        (Some(a), Some(len)) => (*a, *len),
        _ => return Err(internal()),
    };
    proof {
        assert(alts@ == look_alts(c.ir, id));
        lemma_tail_step(c.ir, alts@, index as int);
        let a = l.child.spec_index() as int;
        if c.ir.wf() {
            super::work::lemma_kids_below(c.ir, a);
            assert(child_seq(&c.ir.nodes@[a].kind)[index as int] == alts@[index as int]);
        }
        super::work::lemma_rsum(c.ir.nodes@, a, alts@, index as int);
        super::work::lemma_csz(c.ir.nodes@, a, alts@[index as int]);
    }
    if alts.len() != l.branches.len() {
        return Err(internal());
    }
    let last = match index.checked_add(1) {
        Some(n) => n == alts.len(),
        None => return Err(internal()),
    };
    // A length range out of order breaks the IR's own invariant.
    if len.min > len.max {
        return Err(internal());
    }
    let split = if last {
        None
    } else {
        let first = match c.pc()?.checked_add(1) {
            Some(f) => f,
            None => return Err(internal()),
        };
        Some(c.emit(Inst::Split { first, second: 0 })?)
    };
    // The branch's own lookbehind is positive; the outer assertion decides.
    // It keeps its choices only when the outer one does.
    let inner = c.pc()?;
    proof {
        super::lemma_opens_push(c.adv.open@, c.tasks@, Task::Adv(AdvTask::BehindNext { look: id, index, inner, split, base }));
    }
    c.emit_look(
        Inst::LookStart {
            look: Look {
                kind: LookKind::Behind {
                    min: len.min,
                    max: len.max,
                },
                negated: false,
                atomic: l.atomic || l.negated,
            },
            end: 0,
            cond_no: None,
        },
        Task::Adv(AdvTask::BehindNext {
            look: id,
            index,
            inner,
            split,
            base,
        }),
    )?;
    proof {
        // `alt` is a branch of the lookbehind's alternation.
        super::prov::lemma_reached_child(c.ir, id.spec_index() as int, l.child);
        assert(alts@[index as int] == alt);
        super::prov::lemma_reached_child(c.ir, l.child.spec_index() as int, alt);
    }
    c.push(Task::Node(alt))
}

#[verifier::spinoff_prover]
fn behind_next<U: CodeUnit>(
    c: &mut Compiler<'_, U>,
    look: NodeId,
    index: usize,
    inner: u32,
    split: Option<u32>,
    base: usize,
    Tracked(m): Tracked<&mut super::work::Meter>,
) -> (r: Result<(), CompileError>)
    requires
        old(c).ir.wf(),
        old(c).ops_inv_with(Task::Adv(AdvTask::BehindNext { look, index, inner, split, base })),
        super::prov::reached_by(old(c).ir, look.spec_index() as int),
    ensures
        super::paid(
            *old(c),
            *final(c),
            old(m).n,
            final(m).n,
            r is Ok,
            super::work::tcost(old(c).ir, Task::Adv(AdvTask::BehindNext { look, index, inner, split, base })) - 1,
        ),
        r is Ok ==> final(c).ops_inv() && grows(&old(c).prog, &final(c).prog),
        final(c).ir == old(c).ir,
        old(c).prog.insts@.len() <= final(c).prog.insts@.len(),
        final(c).prog.captures == old(c).prog.captures,
        final(c).prog.compile_options == old(c).prog.compile_options,
        r is Ok ==> sw(final(c).ir, final(c).tasks@) <= sw(old(c).ir, old(c).tasks@) + tail(old(c).ir, look_alts(old(c).ir, look), index + 1),
        r is Ok && sw(final(c).ir, final(c).tasks@) == sw(old(c).ir, old(c).tasks@) + tail(old(c).ir, look_alts(old(c).ir, look), index + 1)
            ==> sr(final(c).ir, final(c).tasks@) < sr(old(c).ir, old(c).tasks@) + left2(look_alts(old(c).ir, look).len(), index as int) + 1,
{
    let ghost current = Task::Adv(AdvTask::BehindNext { look, index, inner, split, base });
    c.close_look(inner, Ghost(current))?;
    proof {
        // The branch's lookbehind has no entry of its own.
        super::lemma_opens_drop(c.adv.open@, c.tasks@, current);
    }
    let NodeKind::Lookaround(l) = &c.node(look)?.kind else {
        return Err(internal());
    };
    // #2075: after a branch an `(*ACCEPT)` in it set the register for,
    // `Repeat { reg, 1, 1, exit: s }`, its exit jump, and `s: (*ACCEPT)`.
    let stub = behind_ended(&mut c.behind, c.adv.looks, split.is_none())?;
    match split {
        Some(at) => {
            proof {
                assert(super::has_mark(current, at as int));
            }
            let jump = exit_jump(c, stub)?;
            let ghost aex0 = c.adv.exits@;
            try_push(&mut c.adv.exits, jump)?;
            proof {
                super::lemma_frames_exits(c.prog.insts@, c.tasks@, c.exits@, aex0, c.exits@, c.adv.exits@, c.frames@);
                assert forall|k: int| base <= k < c.adv.exits@.len() implies super::starts_le(c.tasks@, #[trigger] c.adv.exits@[k] as int) by {
                    if k < aex0.len() {
                        assert(c.adv.exits@[k] == aex0[k]);
                    }
                }
            }
            let here = c.pc()?;
            let Inst::Split { first: kept, .. } = c.inst_at(at)? else {
                return Err(internal());
            };
            c.set_inst(at, Inst::Split {
                first: kept,
                second: here,
            })?;
            let next = match index.checked_add(1) {
                Some(n) => n,
                None => return Err(internal()),
            };
            proof {
                assert(super::cpot(*c) == super::cpot(*old(c)) + 1);
            }
            let r = behind_branch(c, look, l, next, base);
            proof {
                if r is Ok {
                    assert(super::cpot(*c) + 8 <= super::cpot(*old(c)) + 2 + 8
                        * super::work::rsum(c.ir.nodes@, super::work::look_child(c.ir, look), look_alts(c.ir, look), next as int));
                    assert(super::work::tcost(old(c).ir, Task::Adv(AdvTask::BehindNext { look, index, inner, split, base })) == 1
                        + 8 * super::work::rsum(c.ir.nodes@, super::work::look_child(c.ir, look), look_alts(c.ir, look), next as int));
                }
                assert(super::paid(*old(c), *c, old(m).n, m.n, r is Ok,
                    super::work::tcost(old(c).ir, Task::Adv(AdvTask::BehindNext { look, index, inner, split, base })) - 1));
            }
            r
        },
        None => {
            if let Some(reg) = stub {
                last_exit(c, reg)?;
            }
            let here = c.pc()?;
            if base > c.adv.exits.len() {
                return Err(internal());
            }
            let ghost aex0 = c.adv.exits@;
            let jumps = super::try_split_off(&mut c.adv.exits, base)?;
            proof {
                assert forall|j: int| 0 <= j < jumps@.len() implies super::starts_le(c.tasks@, #[trigger] jumps@[j] as int) by {
                    assert(jumps@[j] == aex0[base + j]);
                }
                super::lemma_frames_exits(c.prog.insts@, c.tasks@, c.exits@, aex0, c.exits@, c.adv.exits@, c.frames@);
            }
            let mut k = 0;
            while k < jumps.len()
                invariant
                    c.tasks == old(c).tasks,
                    c.ir == old(c).ir,
                    c.prog.captures == old(c).prog.captures,
                    c.prog.compile_options == old(c).prog.compile_options,
                    here <= c.prog.insts@.len(),
                    forall|j: int| 0 <= j < jumps@.len() ==> super::jump_at(c.prog.insts@, #[trigger] jumps@[j] as int),
                    forall|j: int| 0 <= j < jumps@.len() ==> super::starts_le(c.tasks@, #[trigger] jumps@[j] as int),
                    here == c.prog.insts@.len(),
                    c.ops_inv(),
                    grows(&old(c).prog, &c.prog),
                    c.adv.exits@.len() + jumps@.len() == old(c).adv.exits@.len(),
                    c.adv.calls == old(c).adv.calls,
                    c.exits == old(c).exits,
                    m.n == old(m).n + k,
                    k <= jumps@.len(),
                decreases jumps@.len() - k,
            {
                // PW7: the round, counted before its patch can fail; paid by
                // the exit jump it patches.
                proof {
                    m.n = m.n + 1;
                }
                c.set_inst(jumps[k], Inst::Jump(here))?;
                k += 1;
            }
            proof {
                assert(super::cpot(*c) + jumps@.len() == super::cpot(*old(c)));
                assert(m.n == old(m).n + jumps@.len());
                assert(super::paid(*old(c), *c, old(m).n, m.n, true,
                    super::work::tcost(old(c).ir, Task::Adv(AdvTask::BehindNext { look, index, inner, split, base })) - 1));
            }
            Ok(())
        },
    }
}

/// #2075: the entry of [`Compiler::behind`](super::Compiler) for the
/// innermost open assertion `looks`, if it is one: a per-branch
/// lookbehind whose `(*ACCEPT)` ends the whole assertion, and the
/// branch compiled now is directly in it. Its register and the index of
/// the `RegSet` that starts it, with the entry marked, for an
/// `(*ACCEPT)` there.
fn behind_set(behind: &mut Vec<(usize, u32, u32, bool)>, looks: usize) -> (r: Result<Option<(u32, u32)>, CompileError>) {
    let n = behind.len();
    if n == 0 {
        return Ok(None);
    }
    let (depth, reg, at, _) = behind[n - 1];
    if depth != looks {
        return Ok(None);
    }
    let _ = behind.pop();
    try_push(behind, (depth, reg, at, true))?;
    Ok(Some((reg, at)))
}

/// #2075: at the end of a branch of the per-branch lookbehind whose
/// outer lookahead is the innermost open assertion `looks`, its register
/// if an `(*ACCEPT)` in the branch set it ([`behind_set`]). The mark is
/// cleared for the next branch, and after the `last` branch the entry
/// goes.
fn behind_ended(behind: &mut Vec<(usize, u32, u32, bool)>, looks: usize, last: bool) -> (r: Result<Option<u32>, CompileError>) {
    let n = behind.len();
    if n == 0 {
        return Ok(None);
    }
    let (depth, reg, at, set) = behind[n - 1];
    if depth != looks {
        return Ok(None);
    }
    let _ = behind.pop();
    if !last {
        try_push(behind, (depth, reg, at, false))?;
    }
    Ok(if set {
        Some(reg)
    } else {
        None
    })
}

/// #2075: `(*ACCEPT)` at the next index, which ends the per-branch
/// lookbehind's outer lookahead, and the `Repeat` at `rp` patched to go
/// there when an `(*ACCEPT)` in the branch set register `reg`.
fn accept_stub<U: CodeUnit>(c: &mut Compiler<'_, U>, reg: u32, rp: u32) -> (r: Result<(), CompileError>)
    requires
        old(c).ops_inv(),
        reg < old(c).prog.regs,
        rp < old(c).prog.insts@.len(),
        old(c).prog.insts@[rp as int] == (Inst::Repeat { reg, min: 1, max: 1, greedy: true, exit: 0 }),
        super::starts_le(old(c).tasks@, rp as int),
    ensures
        r is Ok ==> final(c).ops_inv() && grows(&old(c).prog, &final(c).prog),
        r is Ok ==> final(c).prog.insts@.len() == old(c).prog.insts@.len() + 1,
        r is Ok ==> forall|i: int| 0 <= i < old(c).prog.insts@.len() && i != rp ==> #[trigger] final(c).prog.insts@[i] == old(c).prog.insts@[i],
        final(c).tasks == old(c).tasks,
        final(c).ir == old(c).ir,
        final(c).exits == old(c).exits,
        final(c).adv == old(c).adv,
        final(c).frames == old(c).frames,
        final(c).kinds == old(c).kinds,
        final(c).depth == old(c).depth,
        final(c).guard == old(c).guard,
        old(c).prog.insts@.len() <= final(c).prog.insts@.len(),
        final(c).prog.captures == old(c).prog.captures,
        final(c).prog.compile_options == old(c).prog.compile_options,
{
    let s = c.emit(Inst::Verb { verb: Verb::Accept, name: None })?;
    let ghost mid = c.prog.insts@;
    c.set_inst(rp, Inst::Repeat { reg, min: 1, max: 1, greedy: true, exit: s })?;
    proof {
        assert forall|i: int| 0 <= i < old(c).prog.insts@.len() && i != rp implies #[trigger] c.prog.insts@[i] == old(c).prog.insts@[i] by {
            assert(mid[i] == old(c).prog.insts@[i]);
        }
    }
    Ok(())
}

/// A branch's exit `Jump` (0 until the last branch patches it), after
/// [`behind_ended`]'s `Repeat` and before its stub when `stub` names a
/// register (#2075). Returns the jump's index.
fn exit_jump<U: CodeUnit>(c: &mut Compiler<'_, U>, stub: Option<u32>) -> (r: Result<u32, CompileError>)
    requires
        old(c).ops_inv(),
    ensures
        r is Ok ==> final(c).ops_inv() && grows(&old(c).prog, &final(c).prog),
        r is Ok ==> forall|i: int| 0 <= i < old(c).prog.insts@.len() ==> #[trigger] final(c).prog.insts@[i] == old(c).prog.insts@[i],
        r matches Ok(j) ==> old(c).prog.insts@.len() <= j < final(c).prog.insts@.len() && final(c).prog.insts@[j as int] == Inst::Jump(0),
        r matches Ok(j) ==> super::starts_le(final(c).tasks@, j as int),
        final(c).tasks == old(c).tasks,
        final(c).ir == old(c).ir,
        final(c).exits == old(c).exits,
        final(c).adv == old(c).adv,
        final(c).frames == old(c).frames,
        final(c).kinds == old(c).kinds,
        final(c).depth == old(c).depth,
        final(c).guard == old(c).guard,
        old(c).prog.insts@.len() <= final(c).prog.insts@.len(),
        final(c).prog.captures == old(c).prog.captures,
        final(c).prog.compile_options == old(c).prog.compile_options,
{
    let Some(reg) = stub else {
        return c.emit(Inst::Jump(0));
    };
    if reg >= c.prog.regs {
        return Err(internal());
    }
    let rp = c.emit(Inst::Repeat { reg, min: 1, max: 1, greedy: true, exit: 0 })?;
    let ghost p1 = c.prog.insts@;
    let jump = c.emit(Inst::Jump(0))?;
    let ghost p2 = c.prog.insts@;
    proof {
        assert(c.prog.insts@[rp as int] == p1[rp as int]);
    }
    accept_stub(c, reg, rp)?;
    proof {
        assert(c.prog.insts@[jump as int] == p2[jump as int]);
        assert forall|i: int| 0 <= i < old(c).prog.insts@.len() implies #[trigger] c.prog.insts@[i] == old(c).prog.insts@[i] by {
            assert(p2[i] == p1[i]);
            assert(p1[i] == old(c).prog.insts@[i]);
        }
    }
    Ok(jump)
}

/// The last branch's [`exit_jump`] with a stub for register `reg`, the
/// jump patched to go just past the stub (#2075).
fn last_exit<U: CodeUnit>(c: &mut Compiler<'_, U>, reg: u32) -> (r: Result<(), CompileError>)
    requires
        old(c).ops_inv(),
    ensures
        r is Ok ==> final(c).ops_inv() && grows(&old(c).prog, &final(c).prog),
        r is Ok ==> forall|i: int| 0 <= i < old(c).prog.insts@.len() ==> #[trigger] final(c).prog.insts@[i] == old(c).prog.insts@[i],
        final(c).tasks == old(c).tasks,
        final(c).ir == old(c).ir,
        final(c).exits == old(c).exits,
        final(c).adv == old(c).adv,
        final(c).frames == old(c).frames,
        final(c).kinds == old(c).kinds,
        final(c).depth == old(c).depth,
        final(c).guard == old(c).guard,
        old(c).prog.insts@.len() <= final(c).prog.insts@.len(),
        final(c).prog.captures == old(c).prog.captures,
        final(c).prog.compile_options == old(c).prog.compile_options,
{
    let jump = exit_jump(c, Some(reg))?;
    let ghost p1 = c.prog.insts@;
    let past = c.pc()?;
    c.set_inst(jump, Inst::Jump(past))?;
    proof {
        assert forall|i: int| 0 <= i < old(c).prog.insts@.len() implies #[trigger] c.prog.insts@[i] == old(c).prog.insts@[i] by {
            assert(p1[i] == old(c).prog.insts@[i]);
        }
    }
    Ok(())
}

/// Emits a `Capture` for each capture group open here, innermost first,
/// up to the innermost assertion (upstream's `OP_CLOSE` before
/// `(*ACCEPT)`): a walk of the open groups (`State::open`) down to its
/// innermost `None` ([`super::accept_closes`]). The list is as long as
/// the groups and assertions nest, so a run of `(*ACCEPT)`s costs the
/// nesting each, not the task stack (where a sequence's siblings wait).
/// The tasks say the same groups ([`super::lemma_accept_closes`]) and
/// that only atomic groups are between them and the `(*ACCEPT)`, so each
/// register is visible ([`super::caps_ok`],
/// [`super::lemma_closes_visible`]).
///
/// PW7 (#1168): each round is a step on `m`, counted at its top, and
/// each `Capture` emitted one on `cl`, the closes so far: the steps are
/// the closes and the one round that stops the walk or fails.
#[verifier::spinoff_prover]
fn close_open_groups<U: CodeUnit>(
    c: &mut Compiler<'_, U>,
    Tracked(m): Tracked<&mut super::work::Meter>,
    Tracked(cl): Tracked<&mut super::work::Meter>,
) -> (r: Result<(), CompileError>)
    requires
        old(c).ops_inv(),
    ensures
        old(cl).n <= final(cl).n,
        super::closes_capped(old(cl).n, final(cl).n, old(c).prog.insts@.len()),
        final(m).n <= old(m).n + 1 + (final(cl).n - old(cl).n),
        final(cl).n - old(cl).n <= final(c).prog.insts@.len() - old(c).prog.insts@.len(),
        r is Ok ==> final(cl).n == old(cl).n + super::accept_closes(old(c).adv.open@).len(),
        r is Ok ==> final(c).ops_inv() && grows(&old(c).prog, &final(c).prog),
        r is Ok ==> final(c).prog.insts@ == old(c).prog.insts@ + super::accept_closes(old(c).adv.open@),
        final(c).tasks == old(c).tasks,
        final(c).exits == old(c).exits,
        final(c).adv == old(c).adv,
        final(c).ir == old(c).ir,
        final(c).prog.captures == old(c).prog.captures,
        final(c).prog.compile_options == old(c).prog.compile_options,
{
    let ghost cs = super::cs_of(c.prog.insts@);
    let ghost insts0 = c.prog.insts@;
    let ghost open = c.adv.open@;
    proof {
        super::lemma_accept_closes(c.adv.open@, c.tasks@);
        super::lemma_cscan_shape(c.prog.insts@, c.prog.insts@.len());
        super::lemma_closers_take(c.tasks@, c.tasks@.len() as int);
        assert(c.tasks@.take(c.tasks@.len() as int) =~= c.tasks@);
        super::lemma_closes_visible(cs, c.tasks@, c.tasks@.len() as int);
        assert(open.take(open.len() as int) =~= open);
        if open.len() == 0 {
            assert(insts0 + super::accept_closes(open) =~= insts0);
        }
    }
    let ghost m0 = m.n;
    let ghost cl0 = cl.n;
    let mut i = c.adv.open.len();
    while i > 0
        invariant_except_break
            // What is left to emit is the walk of the list below `i`.
            c.prog.insts@ + super::accept_closes(open.take(i as int)) == insts0 + super::accept_closes(open),
            // One step per close emitted so far.
            m.n == m0 + (cl.n - cl0),
            cl.n - cl0 == c.prog.insts@.len() - insts0.len(),
            forall|k: int|
                0 <= k < super::accept_closes(open.take(i as int)).len() ==> (
                #[trigger] super::accept_closes(open.take(i as int))[k] matches Inst::Capture { reg, .. }
                    && super::visible(cs).contains(reg)
                    && super::awaited(c.tasks@, super::accept_closes(open.take(i as int))[k])),
        invariant
            i <= c.adv.open@.len(),
            c.adv.open@ == open,
            c.ir == old(c).ir,
            c.prog.captures == old(c).prog.captures,
            c.prog.compile_options == old(c).prog.compile_options,
            c.adv == old(c).adv,
            c.exits == old(c).exits,
            c.tasks == old(c).tasks,
            c.kinds == old(c).kinds,
            c.ops_inv(),
            grows(&old(c).prog, &c.prog),
            super::cs_of(c.prog.insts@) == cs,
            m0 == old(m).n,
            cl0 == old(cl).n,
            cl0 <= cl.n,
            insts0.len() == old(c).prog.insts@.len(),
            super::closes_capped(cl0, cl.n, insts0.len()),
            m.n <= m0 + 1 + (cl.n - cl0),
        ensures
            c.prog.insts@ == insts0 + super::accept_closes(open),
            cl.n - cl0 == c.prog.insts@.len() - insts0.len(),
        decreases i,
    {
        // The round, counted before the emit that may fail.
        proof {
            m.n = m.n + 1;
        }
        i -= 1;
        let entry = match c.adv.open.get(i) {
            Some(o) => *o,
            None => return Err(internal()),
        };
        note_accept_visit();
        let ghost w = open.take(i + 1);
        proof {
            assert(w.drop_last() =~= open.take(i as int));
            assert(w.last() == entry);
        }
        let Some((group, reg)) = entry else {
            proof {
                assert(super::accept_closes(w) =~= Seq::empty());
                assert(c.prog.insts@ + super::accept_closes(w) =~= c.prog.insts@);
            }
            break;
        };
        let ghost before = c.prog.insts@;
        let ghost rest = super::accept_closes(open.take(i as int));
        proof {
            assert(super::accept_closes(w) == seq![Inst::Capture { group, reg }] + rest);
            assert(super::accept_closes(w)[0] == Inst::Capture { group, reg });
            // The group is open: its frame starts before here.
            let j = choose|j: int| 0 <= j < c.tasks@.len() && #[trigger] super::closes_with(c.tasks@[j], Inst::Capture { group, reg });
            assert(super::cap_of(c.tasks@[j], Inst::Capture { group, reg }, c.prog.insts@.len() as int));
        }
        c.emit(Inst::Capture { group, reg })?;
        proof {
            cl.n = cl.n + 1;
            // The emit took an index a `u32` holds.
            assert(c.prog.insts@.len() <= super::code_cap());
            assert(c.prog.insts@ + rest =~= before + super::accept_closes(w));
            assert forall|k: int| 0 <= k < rest.len() implies (#[trigger] rest[k] matches Inst::Capture { reg, .. }
                && super::visible(cs).contains(reg) && super::awaited(c.tasks@, rest[k])) by {
                assert(rest[k] == super::accept_closes(w)[k + 1]);
            }
            if i == 0 {
                assert(open.take(0) =~= Seq::<Option<(u32, u32)>>::empty());
                assert(c.prog.insts@ + rest =~= c.prog.insts@);
            }
        }
    }
    Ok(())
}

/// Notes one entry [`close_open_groups`] visits, which the tests count;
/// nothing outside them.
#[cfg(not(test))]
#[inline(always)]
fn note_accept_visit() {}

/// Adds a group list to the program's lists.
fn list<U: CodeUnit>(c: &mut Compiler<'_, U>, groups: &[u32], Tracked(m): Tracked<&mut super::work::Meter>) -> (r: Result<u32, CompileError>)
    requires
        old(c).ops_inv(),
    ensures
        final(m).n <= old(m).n + 2 * groups@.len(),
        final(c).exits == old(c).exits,
        r is Ok ==> final(c).ops_inv() && grows(&old(c).prog, &final(c).prog),
        r matches Ok(l) ==> list_ok(&final(c).prog, l),
        final(c).tasks == old(c).tasks,
        final(c).ir == old(c).ir,
        final(c).prog.captures == old(c).prog.captures,
        final(c).prog.compile_options == old(c).prog.compile_options,
        final(c).prog.insts == old(c).prog.insts,
        final(c).prog.utf == old(c).prog.utf,
        final(c).prog.extra_options == old(c).prog.extra_options,
        final(c).prog.regs == old(c).prog.regs,
        final(c).depth == old(c).depth,
        final(c).adv == old(c).adv,
        final(c).frames == old(c).frames,
        final(c).kinds == old(c).kinds,
{
    // An empty list breaks the IR's own invariant (a reference names a
    // group).
    if groups.is_empty() {
        return Err(internal());
    }
    // One step per group copied (PW7, #1168), counted before the
    // reservation that may fail.
    proof {
        m.n = m.n + groups@.len();
    }
    let mut v = Vec::new();
    if vec_try_reserve_exact(&mut v, groups.len()).is_err() {
        return Err(heap_failed());
    }
    crate::budget::extend_within(&mut v, groups);
    // A group number above the count breaks the IR's own invariant.
    let mut k = 0;
    while k < v.len()
        invariant
            k <= v@.len(),
            v@.len() == groups@.len(),
            m.n == old(m).n + groups@.len() + k,
            forall|j: int| 0 <= j < k ==> group_ok(&c.prog, #[trigger] v@[j]),
        decreases v@.len() - k,
    {
        proof {
            m.n = m.n + 1;
        }
        if v[k] > c.prog.captures {
            return Err(internal());
        }
        k += 1;
    }
    let ghost p0 = c.prog;
    let ghost groups_v = v@;
    let l = table(&mut c.prog.lists, v)?;
    proof {
        assert forall|k: int| 0 <= k < c.prog.lists@.len() implies (#[trigger] c.prog.lists@[k])@.len() > 0 by {
            if k < p0.lists@.len() {
                assert(c.prog.lists@[k] == p0.lists@[k]);
            }
        }
        lemma_inv_grows(&p0, &c.prog, c.tasks@, &c.adv);
        assert(c.prog.lists@[l as int]@ == groups_v);
    }
    Ok(l)
}

/// Group `g` of the IR, refused unless it is 0 to the group count.
fn checked_group<U: CodeUnit>(c: &Compiler<'_, U>, g: u32) -> (r: Result<u32, CompileError>)
    ensures
        r matches Ok(x) ==> x == g && group_ok(&c.prog, g),
{
    // A group number above the count breaks the IR's own invariant.
    if g > c.prog.captures {
        return Err(internal());
    }
    Ok(g)
}

/// Adds a verb name, whose characters the IR keeps (design 4.1), to the
/// program's names in `U`'s code units.
fn verb_name<U: CodeUnit>(c: &mut Compiler<'_, U>, chars: &[u32], Tracked(m): Tracked<&mut super::work::Meter>) -> (r: Result<
    u32,
    CompileError,
>)
    requires
        old(c).ops_inv(),
    ensures
        final(m).n <= old(m).n + 5 * chars@.len(),
        final(c).exits == old(c).exits,
        r is Ok ==> final(c).ops_inv() && grows(&old(c).prog, &final(c).prog),
        r matches Ok(i) ==> i < final(c).prog.verb_names@.len(),
        final(c).adv == old(c).adv,
        final(c).tasks == old(c).tasks,
        final(c).ir == old(c).ir,
        old(c).prog.insts@.len() <= final(c).prog.insts@.len(),
        final(c).prog.captures == old(c).prog.captures,
        final(c).prog.compile_options == old(c).prog.compile_options,
{
    let mut name = Vec::new();
    let mut k = 0;
    while k < chars.len()
        invariant
            c == old(c),
            k <= chars@.len(),
            m.n <= old(m).n + 5 * k,
        decreases chars@.len() - k,
    {
        proof {
            m.n = m.n + 1;
        }
        push_char(&mut name, chars[k], c.prog.utf, Tracked(m))?;
        k += 1;
    }
    let ghost p0 = c.prog;
    let i = table(&mut c.prog.verb_names, name)?;
    proof {
        lemma_inv_grows(&p0, &c.prog, c.tasks@, &c.adv);
    }
    Ok(i)
}

} // verus!

#[cfg(test)]
thread_local! {
    /// The open-group entries `close_open_groups` has visited on this
    /// thread.
    static ACCEPT_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// [`close_open_groups`]' count of the entries it visits, in the tests.
#[cfg(test)]
fn note_accept_visit() {
    ACCEPT_VISITS.with(|v| v.set(v.get() + 1));
}

#[cfg(test)]
mod tests {
    use super::ACCEPT_VISITS;
    use crate::{CompileOptions, Regex};

    /// The entries `close_open_groups` visits compiling `pattern`.
    fn visits(pattern: &str) -> usize {
        ACCEPT_VISITS.with(|v| v.set(0));
        if let Err(e) = Regex::<u8>::new(pattern.as_bytes(), &CompileOptions::default()) {
            panic!("{pattern:?}: {e:?}");
        }
        ACCEPT_VISITS.with(|v| v.get())
    }

    // `(*ACCEPT)` closes the groups open around it by walking the
    // open-group list, as deep as the groups and assertions nest, not the
    // task stack, where each of a sequence's siblings still waits: a run
    // of `k` verbs at depth `d` visits `d` entries each, where the stack's
    // walk visits about `k * k / 2` tasks in all.
    #[test]
    fn accept_walk_is_as_deep_as_the_nesting() {
        let k = 200;
        let flat = format!("({})", "(*ACCEPT)".repeat(k));
        let got = visits(&flat);
        assert!(
            got <= 2 * k,
            "flat run: got = {got} visits, wanted = at most {}",
            2 * k
        );
        let nested = format!("(((({}))))", "(*ACCEPT)".repeat(k));
        let got = visits(&nested);
        assert!(
            got <= 5 * k,
            "depth 4: got = {got} visits, wanted = at most {}",
            5 * k
        );
        // In a lookahead the walk stops at the assertion's entry.
        let ahead = format!("(((?=({}))))", "(*ACCEPT)".repeat(k));
        let got = visits(&ahead);
        assert!(
            got <= 2 * k,
            "in a lookahead: got = {got} visits, wanted = at most {}",
            2 * k
        );
    }
}
