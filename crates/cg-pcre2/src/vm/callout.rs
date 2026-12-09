//! Callouts for the VM (design 4.3, upstream's `do_callout`).
//!
//! An [`Inst::Callout`] builds a [`CalloutBlock`] from the callout point
//! ([`Program::callouts`]) and the machine's state and calls the handler.
//! Without a handler it does nothing, so automatic callouts cost one step.
//! The handler's return value decides what happens: 0 continues, above 0
//! fails at this point (backtrack), below 0 ends the match with that
//! value as the error code, except `PCRE2_ERROR_PARTIAL`, after which the
//! driver answers as at the end of the search (#1751).
//!
//! The block only borrows the engine's state: the handler sees the capture
//! slots through a shared slice, so nothing it does can change them. The C
//! layer copies them into an ovector of its own for each call.
//!
//! **Flags.** [`STARTMATCH`] is set for the first callout of each match
//! attempt and [`BACKTRACK`] when the VM has backtracked since the last
//! callout (or since the start of the match call). Both are cleared once a
//! callout has run. The flags live in [`MatchState`] so that `BACKTRACK`
//! carries over from a failed attempt to the next, as upstream's
//! `callout_flags` does. Upstream also sets `BACKTRACK` when an assertion
//! succeeds, because it returns from a frame; cg-pcre2 sets it only for real
//! backtracking.
//!
//! **String table.** [`string_table`] lays the string callouts out once per
//! pattern as upstream stores them in its compiled code: the opening
//! delimiter, the text and a NUL, so a pointer to the text has its
//! delimiter at `[-1]` (which `pcre2test` reads).
//!
//! [`MatchState`]: super::stack::MatchState

// Verus does not support `while let` or let chains, so the verified code
// here writes them as `loop` with `let`-`else` and as nested `if`s.
#![allow(clippy::while_let_loop, clippy::collapsible_if)]

use cg_pcre2_syntax::codes;
/// `v` as a boxed slice: the parser's `into_boxed` (S-pa5, `b@ == v@`).
pub(crate) use cg_pcre2_syntax::parse::into_boxed as boxed;

use super::exec::{CodeUnit, Machine, Step};
use super::prog::{CalloutPoint, Inst};
use vstd::prelude::*;

verus! {


const INTERNAL: i32 = codes::ERROR_INTERNAL;

/// `PCRE2_CALLOUT_STARTMATCH`: the first callout of a new match attempt.
pub const STARTMATCH: u32 = 0x0000_0001;
/// `PCRE2_CALLOUT_BACKTRACK`: the matcher has backtracked since the last
/// callout.
pub const BACKTRACK: u32 = 0x0000_0002;

/// What a callout function sees: upstream's `pcre2_callout_block` version
/// 2, minus the subject (the caller has it) and with the captures as the
/// engine's slots.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct CalloutBlock<'b, U = u8> {
    /// The callout point's index in [`Program::callouts`](super::Program)
    /// (and [`crate::Regex::callouts`]).
    pub index: u32,
    /// The callout number: `n` for `(?Cn)`, 0 for a string callout, 255
    /// for an automatic callout.
    pub number: u32,
    /// A string callout's text, without delimiters (a doubled delimiter
    /// counts once).
    pub string: Option<&'b [U]>,
    /// Where the string's text starts in the pattern; 0 for a numbered
    /// callout.
    pub string_offset: usize,
    /// Offset of the next item in the pattern.
    pub pattern_position: usize,
    /// Length of the next item in the pattern (0 at the end).
    pub next_item_length: usize,
    /// Where this match attempt started.
    pub start_match: usize,
    /// The current subject position (before `start_match` inside a
    /// lookbehind).
    pub current_position: usize,
    /// One more than the highest-numbered group set so far (1 when none
    /// is).
    pub capture_top: u32,
    /// The group closed most recently (0 when none has been).
    pub capture_last: u32,
    /// The capture slots: `2 * (captures + 1)` entries, slot `2n` and
    /// `2n + 1` being group `n`'s start and end. Only groups below
    /// `capture_top` mean anything; slots 0 and 1 are not the match yet.
    pub slots: &'b [Option<usize>],
    /// The last mark name passed, kept through backtracking (upstream's
    /// `nomatch_mark`). In the VM an index into
    /// [`Program::verb_names`](super::Program); through
    /// [`crate::Regex::match_with_callout`], an index into
    /// [`crate::Regex::mark_table`] (as [`crate::MatchOutcome::mark`]).
    pub mark: Option<usize>,
    /// [`STARTMATCH`] and [`BACKTRACK`].
    pub flags: u32,
}

/// A callout function: 0 continues, above 0 fails at this point, below 0
/// aborts the match with that code, except `PCRE2_ERROR_PARTIAL`, which
/// ends the search as upstream's interpreter does: the call answers the
/// partial match `PCRE2_PARTIAL_SOFT` recorded before it, or no match
/// (#1751).
pub trait CalloutHandler<U = u8> {
    /// Called at each callout point.
    fn callout(&mut self, block: &CalloutBlock<'_, U>) -> i32;
}

/// The caller's callout handler, if any: a trait object, which verified
/// code passes on and [`step`] calls. Its field is private to this module,
/// so the machine's proofs see an abstract type.
#[verifier::reject_recursive_types(U)]
pub(crate) struct VmHook<'a, U>(Option<&'a mut dyn CalloutHandler<U>>);

impl<'a, U> VmHook<'a, U> {
    /// Whether there is a handler.
    pub(crate) closed spec fn present(&self) -> bool {
        self.0 is Some
    }
}

/// The handler, borrowed for a shorter lifetime.
#[inline(always)]
pub(crate) fn shorten<'a, 'b: 'a, U>(hook: VmHook<'b, U>) -> (r: VmHook<'a, U>)
    ensures
        r.present() == hook.present(),
{
    match hook.0 {
        Some(c) => VmHook(Some(c)),
        None => VmHook(None),
    }
}

/// The caller's handler as the machine carries it, its object lifetime
/// shortened to the borrow's.
#[inline(always)]
pub(crate) fn hook_of<'a, U>(callout: Option<&'a mut dyn CalloutHandler<U>>) -> (r: VmHook<'a, U>)
    ensures
        r.present() == callout is Some,
{
    match callout {
        Some(c) => VmHook(Some(c)),
        None => VmHook(None),
    }
}

/// No callout handler: a memoizing program has no callouts.
#[inline(always)]
pub(crate) fn no_hook<'a, U>() -> (r: VmHook<'a, U>)
    ensures
        !r.present(),
{
    VmHook(None)
}

/// Whether the caller gave a callout handler.
#[inline(always)]
fn hook_present<U>(hook: &VmHook<'_, U>) -> (r: bool)
    ensures
        r == hook.present(),
{
    hook.0.is_some()
}

/// Calls the caller's handler (there is one: [`hook_present`]) with the
/// block for callout point `point` at `index`; 0 without a handler.
#[inline(always)]
// Verus does not support `Option::map` with a closure.
#[allow(clippy::too_many_arguments, clippy::manual_map)]
fn hook_call<U>(
    hook: &mut VmHook<'_, U>,
    index: u32,
    point: &CalloutPoint<U>,
    start_match: usize,
    current_position: usize,
    capture_top: u32,
    capture_last: u32,
    slots: &[Option<usize>],
    mark: Option<usize>,
    flags: u32,
) -> (r: i32)
    ensures
        old(hook).0 is None ==> r == 0,
        final(hook).present() == old(hook).present(),
{
    let string = match &point.string {
        Some(s) => Some(s.as_slice()),
        None => None,
    };
    match &mut hook.0 {
        Some(handler) => handler.callout(
            &CalloutBlock {
                index,
                number: point.number,
                string,
                string_offset: point.string_offset,
                pattern_position: point.pattern_position,
                next_item_length: point.next_item_length,
                start_match,
                current_position,
                capture_top,
                capture_last,
                slots,
                mark,
                flags,
            },
        ),
        None => 0,
    }
}

/// What a callout point's step does with no callout function
/// (VS-callout, #1831): on, the machine as it was, so at the same
/// position with the state kept and nothing charged. The state model
/// runs a callout point so (`spec::vm_run_cv`).
pub(crate) open spec fn co_stepped<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    r: Result<Step, i32>,
) -> bool {
    &&& r == Ok::<Step, i32>(Step::Next)
    &&& *b == *a
}

/// Runs a callout instruction. With no callout function, at a callout
/// point of the program, it steps on and changes nothing
/// ([`co_stepped`], VS-callout).
pub(crate) fn step<U: CodeUnit>(m: &mut Machine<'_, '_, U>, inst: Inst) -> (r: Result<Step, i32>)
    requires
        old(m).window(),
    ensures
        r is Ok ==> final(m).same_run(old(m)),
        r is Ok ==> inst is Callout,
        r matches Ok(s) ==> (s is Next && final(m).pos == old(m).pos) || s is Fail,
        inst matches Inst::Callout(n) && (n as int) < old(m).prog.callouts@.len() && !old(m).callout.present()
            ==> co_stepped(old(m), final(m), r),
{
    let index = match inst {
        Inst::Callout(index) => index,
        _ => return Err(INTERNAL),
    };
    let point = usize::try_from(index).ok().and_then(
        |i: usize| -> (p: Option<&CalloutPoint<U>>)
            ensures
                (i as int) < m.prog.callouts@.len() ==> p is Some,
            { m.prog.callouts.get(i) },
    ).ok_or(INTERNAL)?;
    if !hook_present(&m.callout) {
        return Ok(Step::Next);
    }
    let state = &*m.state;
    let mark = match state.nomatch_mark {
        Some(i) => Some(usize::try_from(i).map_err(|_| INTERNAL)?),
        None => None,
    };
    let capture_top = capture_top(&state.slots)?;
    let rc = hook_call(
        &mut m.callout,
        index,
        point,
        m.input.at,
        m.pos,
        capture_top,
        state.capture_last,
        &state.slots,
        mark,
        state.callout_flags,
    );
    m.state.callout_flags = 0;
    if rc == 0 {
        Ok(Step::Next)
    } else if rc > 0 {
        Ok(Step::Fail)
    } else {
        Err(rc)
    }
}

/// The highest group whose end is set in `slots` below index `i`, read as
/// pairs (start, end) with a trailing odd slot ignored; 0 if none.
spec fn top_closed(slots: Seq<Option<usize>>, i: int) -> int
    decreases i,
{
    if i <= 0 {
        0
    } else if (i - 1) % 2 == 1 && slots[i - 1] is Some {
        (i - 1) / 2
    } else {
        top_closed(slots, i - 1)
    }
}

/// One more than the highest group whose end is set, as upstream's
/// `offset_top / 2 + 1`.
fn capture_top(slots: &[Option<usize>]) -> (r: Result<u32, i32>)
    ensures
        r matches Ok(v) ==> v == top_closed(slots@, slots@.len() as int) + 1,
{
    // The last pair's end slot that is set (`rposition` over the pairs).
    let mut top: usize = 0;
    let mut i = slots.len();
    while i > 0
        invariant_except_break
            top_closed(slots@, slots@.len() as int) == top_closed(slots@, i as int),
            top == 0,
        invariant
            i <= slots@.len(),
        ensures
            top == top_closed(slots@, slots@.len() as int),
        decreases i,
    {
        i -= 1;
        if i % 2 == 1 && slots.get(i).is_some_and(|s: &Option<usize>| -> (b: bool)
            ensures
                b == s.is_some(),
            { s.is_some() })
        {
            top = i / 2;
            break;
        }
    }
    u32::try_from(top).map_err(|_| INTERNAL)?.checked_add(1).ok_or(INTERNAL)
}

/// The string callouts of a pattern in upstream's layout, and where each
/// point's text starts in it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct StringTable<U> {
    /// Each string callout as its opening delimiter, the text and a NUL.
    pub table: Box<[U]>,
    /// For each callout point, the offset of its text in `table` (`None`
    /// for a numbered callout).
    pub starts: Box<[Option<usize>]>,
}

/// Builds the [`StringTable`] for `points`, reading each string's opening
/// delimiter from `pattern` (it is just before
/// [`CalloutPoint::string_offset`]). `PCRE2_ERROR_INTERNAL` if a point does
/// not fit the pattern, `PCRE2_ERROR_HEAP_FAILED` if memory runs out.
///
/// The table is in `U`'s code units, as upstream's code for that width
/// holds it: a 16- or 32-bit pattern's delimiter, text and NUL are one
/// unit each (design 4.9).
pub fn string_table<U: CodeUnit>(
    points: &[CalloutPoint<U>],
    pattern: &[U],
) -> (r: Result<StringTable<U>, i32>)
    ensures
        r matches Ok(t) ==> {
            &&& t.starts@.len() == points@.len()
            &&& forall|k: int| 0 <= k < t.starts@.len() ==> (#[trigger] t.starts@[k] matches Some(s) ==> 1 <= s <= t.table@.len())
        },
{
    let heap = |_| codes::ERROR_HEAP_FAILED;
    let nul = U::from_value(0).ok_or(INTERNAL)?;
    let mut table = Vec::new();
    let mut starts = Vec::new();
    crate::vm::verify::vec_try_reserve_exact(&mut starts, points.len()).map_err(heap)?;
    let mut k: usize = 0;
    while k < points.len()
        invariant
            k <= points@.len(),
            starts@.len() == k,
            forall|e: std::collections::TryReserveError| heap.requires((e,)),
            forall|j: int| 0 <= j < starts@.len() ==> (#[trigger] starts@[j] matches Some(s) ==> 1 <= s <= table@.len()),
        ensures
            starts@.len() == points@.len(),
            forall|j: int| 0 <= j < starts@.len() ==> (#[trigger] starts@[j] matches Some(s) ==> 1 <= s <= table@.len()),
        decreases points@.len() - k,
    {
        let Some(point) = points.get(k) else {
            break;
        };
        k += 1;
        let Some(text) = &point.string else {
            starts.push(None);
            continue;
        };
        let delimiter = point
            .string_offset
            .checked_sub(1)
            .and_then(|i: usize| pattern.get(i))
            .ok_or(INTERNAL)?;
        table
            .try_reserve(text.len().checked_add(2).ok_or(INTERNAL)?)
            .map_err(heap)?;
        table.push(*delimiter);
        starts.push(Some(table.len()));
        table.extend_from_slice(text);
        table.push(nul);
    }
    let Some(table) = crate::budget::try_boxed(table) else {
        return Err(codes::ERROR_HEAP_FAILED);
    };
    let Some(starts) = crate::budget::try_boxed(starts) else {
        return Err(codes::ERROR_HEAP_FAILED);
    };
    Ok(StringTable { table, starts })
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn capture_top_is_highest_closed_group_plus_one() {
        assert_eq!(capture_top(&[]), Ok(1));
        assert_eq!(capture_top(&[Some(0), Some(1)]), Ok(1));
        assert_eq!(capture_top(&[None, None, None, None]), Ok(1));
        assert_eq!(capture_top(&[None, None, Some(0), Some(1)]), Ok(2));
        // A group whose end is not set yet does not count.
        assert_eq!(capture_top(&[None, None, Some(0), None]), Ok(1));
        let slots = [None, None, Some(0), Some(1), None, None, Some(2), Some(3)];
        assert_eq!(capture_top(&slots), Ok(4));
    }

    fn point(string: Option<&[u8]>, string_offset: usize) -> CalloutPoint<u8> {
        CalloutPoint {
            number: 0,
            string: string.map(<[u8]>::to_vec),
            string_offset,
            pattern_position: 0,
            next_item_length: 0,
        }
    }

    #[test]
    fn string_table_layout() {
        let pattern = b"(?C1)a(?C\"xy\"\"z\")b(?C{q})";
        let points = [
            point(None, 0),
            point(Some(b"xy\"z"), 10),
            point(Some(b"q"), 22),
        ];
        let t = string_table(&points, pattern).unwrap();
        assert_eq!(&*t.table, b"\"xy\"z\0{q\0");
        assert_eq!(&*t.starts, [None, Some(1), Some(7)]);
    }

    // Negative: a string offset outside the pattern (or 0, with no room
    // for the delimiter) is an internal error, not a panic.
    #[test]
    fn string_table_refuses_bad_offsets() {
        let p = b"(?C'a')";
        assert_eq!(string_table(&[point(Some(b"a"), 0)], p), Err(INTERNAL));
        assert_eq!(string_table(&[point(Some(b"a"), 99)], p), Err(INTERNAL));
    }
}
