//! Callouts: `pcre2_callout_block` (version 2), the trampoline that calls
//! the match context's callout from the VM, and `pcre2_callout_enumerate`
//! (design 4.3, 5.3; `cves.md` 10), at every code-unit width (design 4.9
//! rule 7).
//!
//! The blocks are built here from engine values for each call and live on
//! the stack only while the function runs. Their pointers point into
//! caller-owned memory (the subject) or into tables the `Regex` keeps for
//! its whole life (the mark table and the callout string table), so they
//! stay valid as long as the code object, as upstream's do. The subject,
//! mark and callout string are `PCRE2_SPTR`s of the width, and every
//! offset and length is in its code units.
//!
//! `offset_vector` points into a scratch ovector the trampoline owns, as
//! upstream's points into its working frame rather than the match data:
//! pair 0 is unset, pairs `1..capture_top` are the captures so far, and
//! the rest are unset. It is refilled from the engine's slots before every
//! call, so a callout that writes to it (or to any field of the block)
//! changes nothing the engine reads.

use core::ffi::{c_int, c_void};
use core::ptr;

use cg_pcre2::budget;
#[cfg(verus_keep_ghost)]
use cg_pcre2::budget::spec_capacity;
use cg_pcre2::dfa::{DfaCallout, DfaCalloutBlock};
use cg_pcre2::vm::{CalloutBlock as EngineBlock, CalloutHandler};
use cg_pcre2::{Regex, codes};

use crate::code::{CCode, Code, CodeRef, mode_in, resolve_in};
use crate::context::{CalloutHook, CalloutPtr};
use crate::object::{vec_push, vec_try_reserve};
use crate::width::{self, Unit};
use crate::{PCRE2_UNSET, Pcre2Size, guard, guard_with, prepare_cancel};
use vstd::prelude::*;

verus! {

/// `pcre2_callout_block` of code units `U`, laid out as `pcre2.h`
/// declares it (design 3.3).
#[repr(C)]
#[derive(Debug)]
pub struct CalloutBlock<U = u8> {
    /// Identifies the version of the block: 2.
    pub version: u32,
    /// Number compiled into the pattern.
    pub callout_number: u32,
    /// Max current capture.
    pub capture_top: u32,
    /// Most recently closed capture.
    pub capture_last: u32,
    /// The offset vector.
    pub offset_vector: *mut Pcre2Size,
    /// Pointer to the current mark or NULL.
    pub mark: *const U,
    /// The subject being matched.
    pub subject: *const U,
    /// The length of the subject.
    pub subject_length: Pcre2Size,
    /// Offset to the start of this match attempt.
    pub start_match: Pcre2Size,
    /// Where we currently are in the subject.
    pub current_position: Pcre2Size,
    /// Offset to the next item in the pattern.
    pub pattern_position: Pcre2Size,
    /// Length of the next item in the pattern.
    pub next_item_length: Pcre2Size,
    /// Offset to the string within the pattern (version 1).
    pub callout_string_offset: Pcre2Size,
    /// Length of the string compiled into the pattern (version 1).
    pub callout_string_length: Pcre2Size,
    /// String compiled into the pattern (version 1).
    pub callout_string: *const U,
    /// `PCRE2_CALLOUT_STARTMATCH` and `PCRE2_CALLOUT_BACKTRACK`
    /// (version 2).
    pub callout_flags: u32,
}

} // verus!

verus! {

/// `pcre2_callout_enumerate_block` of code units `U`, laid out as
/// `pcre2.h` declares it.
#[repr(C)]
#[derive(Debug)]
pub struct CalloutEnumerateBlock<U = u8> {
    /// Identifies the version of the block: 0.
    pub version: u32,
    /// Offset to the next item in the pattern.
    pub pattern_position: Pcre2Size,
    /// Length of the next item in the pattern.
    pub next_item_length: Pcre2Size,
    /// Number compiled into the pattern.
    pub callout_number: u32,
    /// Offset to the string within the pattern.
    pub callout_string_offset: Pcre2Size,
    /// Length of the string compiled into the pattern.
    pub callout_string_length: Pcre2Size,
    /// String compiled into the pattern.
    pub callout_string: *const U,
}

} // verus!

/// `int (*callback)(pcre2_callout_enumerate_block *, void *)`
pub type EnumerateFn<U = u8> =
    unsafe extern "C-unwind" fn(*mut CalloutEnumerateBlock<U>, *mut c_void) -> c_int;

verus! {

/// `table.as_ptr().wrapping_add(o)`, inside the table.
///
/// Trusted (S-cr9): `<[U]>::as_ptr` and `wrapping_add`; the pointer goes
/// to C.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
fn ptr_at<U>(table: &[U], o: usize) -> *const U
    requires
        o < table@.len(),
{
    table.as_ptr().wrapping_add(o)
}

/// A pointer to the code unit at `offset` in `table`, or NULL when it is
/// outside. Taken from the table's own pointer, so C may read the units
/// before it that upstream's layout promises (a mark's length, a string's
/// delimiter).
fn table_ptr<U>(table: &[U], offset: Option<usize>) -> (r: *const U)
    ensures
        (offset is None || offset->0 >= table@.len()) ==> r@.addr == 0,
{
    match offset {
        Some(o) if o < table.len() => ptr_at(table, o),
        _ => ptr::null(),
    }
}

/// Makes the scratch ovector `n` entries long, all unset.
fn reset_scratch(ovector: &mut Vec<Pcre2Size>, n: usize) -> (r: Result<(), c_int>)
    ensures
        r is Ok ==> final(ovector)@ == Seq::new(n as nat, |_i: int| PCRE2_UNSET),
        r is Err ==> r == Err::<(), c_int>(codes::ERROR_NOMEMORY),
{
    budget::clear_copies(ovector);
    if budget::capacity(ovector) < n && vec_try_reserve(ovector, n).is_err() {
        return Err(codes::ERROR_NOMEMORY);
    }
    // Within the room it has, so it does not reallocate
    // (verus/theorems/HL2.md).
    budget::resize_within(ovector, n, PCRE2_UNSET);
    assert(ovector@ =~= Seq::new(n as nat, |_i: int| PCRE2_UNSET));
    Ok(())
}

/// An engine slot as an ovector entry: an unset slot is `PCRE2_UNSET`.
pub(crate) open spec fn slot_entry(slot: Option<usize>) -> Pcre2Size {
    match slot {
        Some(v) => v,
        None => PCRE2_UNSET,
    }
}

/// The VM's capture slots into the scratch ovector: entries 2 up to
/// `top` from the slots, an unset slot as `PCRE2_UNSET`; pair 0 and the
/// rest are left as they are.
fn copy_slots(out: &mut [Pcre2Size], slots: &[Option<usize>], top: usize)
    ensures
        final(out)@.len() == old(out)@.len(),
        forall|i: int|
            0 <= i < old(out)@.len() && (i < 2 || i >= top || i >= slots@.len()) ==> #[trigger] final(out)@[i]
                == old(out)@[i],
        forall|i: int|
            2 <= i < old(out)@.len() && i < top && i < slots@.len() ==> #[trigger] final(out)@[i]
                == slot_entry(slots@[i]),
{
    let mut i = 2;
    while i < top && i < out.len() && i < slots.len()
        invariant
            2 <= i,
            out@.len() == old(out)@.len(),
            forall|j: int|
                0 <= j < old(out)@.len() && (j < 2 || j >= i) ==> #[trigger] out@[j] == old(out)@[j],
            forall|j: int| 2 <= j < i ==> #[trigger] out@[j] == slot_entry(slots@[j]),
            i <= top || i == 2,
            i <= out@.len() || i == 2,
            i <= slots@.len() || i == 2,
        decreases out@.len() - i,
    {
        out[i] = match slots[i] {
            Some(v) => v,
            None => PCRE2_UNSET,
        };
        i += 1;
    }
}

/// The DFA's offsets into the scratch ovector, as far as both reach.
fn copy_offsets(out: &mut [Pcre2Size], offsets: &[usize])
    ensures
        final(out)@.len() == old(out)@.len(),
        forall|i: int| 0 <= i < old(out)@.len() && i < offsets@.len() ==> #[trigger] final(out)@[i] == offsets@[i],
        forall|i: int| offsets@.len() <= i < old(out)@.len() ==> #[trigger] final(out)@[i] == old(out)@[i],
{
    let ghost o0 = out@;
    let n = out.len().min(offsets.len());
    out[..n].copy_from_slice(&offsets[..n]);
    proof {
        assert forall|i: int| 0 <= i < o0.len() && i < offsets@.len() implies #[trigger] out@[i] == offsets@[i] by {
            assert(out@.subrange(0, n as int)[i] == out@[i]);
            assert(offsets@.subrange(0, n as int)[i] == offsets@[i]);
        }
        assert forall|i: int| offsets@.len() <= i < o0.len() implies #[trigger] out@[i] == o0[i] by {
            assert(out@.subrange(n as int, o0.len() as int)[i - n] == out@[i]);
            assert(o0.subrange(n as int, o0.len() as int)[i - n] == o0[i]);
        }
    }
}

/// `length` cut so that the next item, from `position`, ends within a
/// pattern of `pattern_len` code units (ABI-054). libpcre2 can report a
/// final automatic callout's length past the pattern's end.
fn next_item_within(pattern_len: usize, position: usize, length: usize) -> (r: usize)
    ensures
        r <= length,
        position <= pattern_len ==> position + r <= pattern_len,
        position + length <= pattern_len ==> r == length,
{
    length.min(pattern_len.saturating_sub(position))
}

} // verus!

verus! {

/// Calls the C callout for the VM ([`CalloutHandler`]) and for the DFA
/// matcher ([`DfaCallout`]).
#[verifier::reject_recursive_types(U)]
pub(crate) struct Trampoline<'a, U: Unit = u8> {
    /// The match context's callout; only built when one is set.
    hook: CalloutHook,
    regex: &'a Regex<U>,
    subject: &'a [U],
    /// The scratch ovector `offset_vector` points into.
    ovector: Vec<Pcre2Size>,
    /// For the DFA: each string callout's offset in the pattern and where
    /// its text starts in the string table, sorted (built on first use).
    by_offset: Option<Vec<(usize, usize)>>,
    /// For the DFA: whether it called the callout, which it does only in
    /// an attempt, so the call was past its argument and UTF checks
    /// ([`Trampoline::dfa_ran`], #1770).
    dfa_called: bool,
}

/// `v.as_mut_ptr()`.
///
/// Trusted (S-cr9): `Vec::as_mut_ptr`; the pointer goes to C.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
fn vec_ptr(v: &mut Vec<Pcre2Size>) -> *mut Pcre2Size {
    v.as_mut_ptr()
}

/// Sorts the DFA's string callout index (`v.sort_unstable()`).
///
/// Trusted (S-cr9): `sort_unstable` keeps the length.
#[verifier::external_body]
#[inline(always)]
fn sort_pairs(v: &mut [(usize, usize)])
    ensures
        final(v)@.len() == old(v)@.len(),
{
    v.sort_unstable();
}

/// Where the text of the string callout at pattern offset `offset` starts,
/// in the sorted index (`binary_search_by_key` on the offsets, S-lw1).
#[inline(always)]
fn find_start(v: &[(usize, usize)], offset: usize) -> Option<usize> {
    v.binary_search_by_key(&offset, |&(o, _)| o).ok().and_then(|i| v.get(i)).map(|&(_, start)| start)
}

/// Calls the match context's callout `f` with `cb` and its data, with
/// thread cancellation disabled (design 5.3 rule 9).
///
/// Trusted (S-cr9): a call through the match context's callout, with
/// its data, as `pcre2_set_callout`'s contract allows; the block is a
/// live `pcre2_callout_block` of the width, whose pointers point at
/// the scratch ovector, the subject and the Regex's tables, all alive
/// until the call returns.
#[verifier::external_body]
#[inline(always)]
fn call_callout<U>(f: CalloutPtr, cb: &mut CalloutBlock<U>, data: *mut c_void) -> c_int {
    crate::cancel::call_back(|| {
        // SAFETY: the contract above.
        unsafe { (f.0)(ptr::from_mut(cb).cast::<c_void>(), data) }
    })
}

/// Calls a match context's JIT stack callback `f` with its data, as
/// upstream's `pcre2_jit_match` does to get the stack for a match, with
/// thread cancellation disabled (design 5.3 rule 9). The stack it returns
/// is not used: cg-pcre2's native code keeps its own frames.
///
/// Trusted (S-cr9): a call through the callback, with its data, as
/// `pcre2_jit_stack_assign`'s contract allows.
#[verifier::external_body]
#[inline(never)]
pub(crate) fn call_jit_stack<U>(f: crate::jit::JitCallbackPtr<U>, data: *mut c_void) {
    crate::cancel::call_back(|| {
        // SAFETY: the contract above.
        let _ = unsafe { (f.0)(data) };
    });
}

impl<'a, U: Unit> Trampoline<'a, U> {
    /// A trampoline for one match call of `regex` on `subject`.
    pub(crate) fn new(hook: CalloutHook, regex: &'a Regex<U>, subject: &'a [U]) -> Self {
        Trampoline { hook, regex, subject, ovector: Vec::new(), by_offset: None, dfa_called: false }
    }

    /// Whether the DFA called the callout in this match call: it does so
    /// only in an attempt, after its argument and UTF checks (#1770).
    pub(crate) fn dfa_ran(&self) -> bool {
        self.dfa_called
    }

    /// A block with the fields every callout shares.
    fn block(&mut self, string_offset: usize, string: Option<(usize, usize)>) -> (r: CalloutBlock<U>)
        ensures
            r.version == 2 && r.capture_top == 1 && r.capture_last == 0,
            r.subject_length == old(self).subject@.len(),
            r.callout_string_offset == string_offset,
            string is None ==> r.callout_string_length == 0 && r.callout_string@.addr == 0,
            r.mark@.addr == 0,
    {
        let strings = self.regex.callout_string_table();
        let (string_length, string_start) = match string {
            Some((start, len)) => (len, Some(start)),
            None => (0, None),
        };
        CalloutBlock {
            version: 2,
            callout_number: 0,
            capture_top: 1,
            capture_last: 0,
            offset_vector: vec_ptr(&mut self.ovector),
            mark: ptr::null(),
            subject: self.subject.as_ptr(),
            subject_length: self.subject.len(),
            start_match: 0,
            current_position: 0,
            pattern_position: 0,
            next_item_length: 0,
            callout_string_offset: string_offset,
            callout_string_length: string_length,
            callout_string: table_ptr(strings, string_start),
            callout_flags: 0,
        }
    }

    /// Calls the match context's callout with `cb` ([`call_callout`]);
    /// 0, calling nothing, when none is set.
    fn invoke(&self, cb: &mut CalloutBlock<U>) -> (r: c_int)
        ensures
            self.hook.f is None ==> r == 0,
    {
        match self.hook.parts() {
            Some((function, data)) => call_callout(function, cb, data),
            None => 0,
        }
    }

    fn vm_call(&mut self, block: &EngineBlock<'_, U>) -> Result<c_int, c_int> {
        // Pair 0 and the pairs from capture_top on are unset.
        let n = if block.slots.len() < 2 { 2 } else { block.slots.len() };
        reset_scratch(&mut self.ovector, n)?;
        let twice = (block.capture_top as usize).saturating_mul(2);
        let top = if twice < n { twice } else { n };
        copy_slots(self.ovector.as_mut_slice(), block.slots, top);
        let string = match (self.regex.callout_string_start(block.index as usize), block.string) {
            (Some(start), Some(text)) => Some((start, text.len())),
            _ => None,
        };
        let mut cb = self.block(block.string_offset, string);
        cb.callout_number = block.number;
        cb.capture_top = block.capture_top;
        cb.capture_last = block.capture_last;
        cb.mark = table_ptr(self.regex.mark_table(), block.mark);
        cb.start_match = block.start_match;
        cb.current_position = block.current_position;
        cb.pattern_position = block.pattern_position;
        cb.next_item_length =
            next_item_within(self.regex.pattern().len(), block.pattern_position, block.next_item_length);
        cb.callout_flags = block.flags;
        Ok(self.invoke(&mut cb))
    }

    /// Where the text of the string callout at `offset` starts in the
    /// string table.
    fn string_start(&mut self, offset: usize) -> Result<Option<usize>, c_int> {
        if self.by_offset.is_none() {
            let points = self.regex.callouts();
            let mut v: Vec<(usize, usize)> = Vec::new();
            if vec_try_reserve(&mut v, points.len()).is_err() {
                return Err(codes::ERROR_NOMEMORY);
            }
            let mut i = 0;
            while i < points.len()
                invariant
                    v@.len() <= i <= points@.len(),
                    spec_capacity(&v) >= points@.len(),
                decreases points@.len() - i,
            {
                if let Some(start) = self.regex.callout_string_start(i) {
                    // Within the room reserved above, so it does not
                    // reallocate (verus/theorems/HL2.md).
                    vec_push(&mut v, (points[i].string_offset, start));
                }
                i += 1;
            }
            sort_pairs(v.as_mut_slice());
            self.by_offset = Some(v);
        }
        Ok(match &self.by_offset {
            Some(v) => find_start(v.as_slice(), offset),
            None => None,
        })
    }

    // Verus does not support `Option::map` with a closure.
    #[allow(clippy::manual_map)]
    fn dfa_call(&mut self, block: &DfaCalloutBlock<'_, U>) -> Result<c_int, c_int> {
        // Upstream passes the DFA's own small ovector, which holds nothing
        // useful; capture_top is 1, capture_last 0 and the mark NULL.
        self.dfa_called = true;
        let n = if block.offsets.len() < 2 { 2 } else { block.offsets.len() };
        reset_scratch(&mut self.ovector, n)?;
        copy_offsets(self.ovector.as_mut_slice(), block.offsets);
        let string = match block.string {
            Some(text) => match self.string_start(block.string_offset)? {
                Some(start) => Some((start, text.len())),
                None => None,
            },
            None => None,
        };
        let mut cb = self.block(block.string_offset, string);
        cb.callout_number = block.number;
        cb.start_match = block.start_match;
        cb.current_position = block.current_position;
        cb.pattern_position = block.pattern_position;
        cb.next_item_length =
            next_item_within(self.regex.pattern().len(), block.pattern_position, block.next_item_length);
        Ok(self.invoke(&mut cb))
    }
}

impl<'a, U: Unit> CalloutHandler<U> for Trampoline<'a, U> {
    fn callout(&mut self, block: &EngineBlock<'_, U>) -> i32 {
        guard_with(self, block, codes::ERROR_INTERNAL, |t: &mut Trampoline<'a, U>, b: &EngineBlock<'_, U>| -> (r: i32) {
            prepare_cancel();
            match t.vm_call(b) {
                Ok(rc) => rc,
                Err(rc) => rc,
            }
        })
    }
}

impl<'a, U: Unit> DfaCallout<U> for Trampoline<'a, U> {
    fn callout(&mut self, block: &DfaCalloutBlock<'_, U>) -> i32 {
        guard_with(self, block, codes::ERROR_INTERNAL, |t: &mut Trampoline<'a, U>, b: &DfaCalloutBlock<'_, U>| -> (r: i32) {
            prepare_cancel();
            match t.dfa_call(b) {
                Ok(rc) => rc,
                Err(rc) => rc,
            }
        })
    }
}

} // verus!

width::fn_ptr! {
    /// An [`EnumerateFn`] of code units `U` as a value verified code can
    /// store and move (`ExEnumeratePtr`): only `call_enumerate` calls it.
    pub struct EnumeratePtr<U>(EnumerateFn<U>);
}

verus! {

// A C function pointer, which Verus does not model: verified code moves
// it as an opaque value (S-rf3). Ordinary builds never construct this.
// Verus asks a proxy to be as visible as its type, which is `pub` as the
// exports name it.
#[doc(hidden)]
#[allow(dead_code, missing_debug_implementations)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(U)]
pub struct ExEnumeratePtr<U>(EnumeratePtr<U>);

/// The enumeration's callback and its data.
#[derive(Debug)]
#[verifier::reject_recursive_types(U)]
struct EnumHook<U> {
    f: EnumeratePtr<U>,
    data: *mut c_void,
}

/// The number of callout points in the pattern (`regex.callouts().len()`).
#[inline(always)]
fn callout_count<U: Unit>(code: &CodeRef<'_, U>) -> usize {
    code.regex().callouts().len()
}

/// The enumeration block for callout point `i`, in pattern order, or
/// `None` past the last.
///
/// The string points into the Regex's table, which the code object keeps alive.
#[inline(always)]
fn enumerate_block<U: Unit>(code: &CodeRef<'_, U>, i: usize) -> Option<CalloutEnumerateBlock<U>> {
    let regex = code.regex();
    let point = regex.callouts().get(i)?;
    Some(CalloutEnumerateBlock {
        version: 0,
        pattern_position: point.pattern_position,
        next_item_length: next_item_within(regex.pattern().len(), point.pattern_position, point.next_item_length),
        callout_number: point.number,
        callout_string_offset: point.string_offset,
        callout_string_length: point.string.as_ref().map_or(0, Vec::len),
        callout_string: table_ptr(regex.callout_string_table(), regex.callout_string_start(i)),
    })
}

/// Calls the enumeration's callback with `cb`, with cancellation disabled
/// (design 5.3 rule 9).
///
/// Trusted (S-cr9): a call through the caller's function, with its data,
/// as `pcre2_callout_enumerate`'s contract allows; the block is live for
/// the call.
#[verifier::external_body]
#[inline(always)]
fn call_enumerate<U>(hook: &EnumHook<U>, cb: &mut CalloutEnumerateBlock<U>) -> c_int {
    crate::cancel::call_back(|| {
        // SAFETY: caller contract of pcre2_callout_enumerate; the block
        // is live for the call and its string points into the Regex's
        // table, which the code object keeps alive.
        unsafe { (hook.f.0)(cb, hook.data) }
    })
}

/// `pcre2_callout_enumerate`'s body: NULL code is `PCRE2_ERROR_NULL`, a
/// foreign one `PCRE2_ERROR_BADMAGIC` (`PCRE2_ERROR_BADMODE` for a code
/// object of another width, [`crate::code::mode_in`]), and only then a NULL callback
/// `PCRE2_ERROR_NULL`; then each callout point, in pattern order, until
/// the callback returns non-zero, which is returned; otherwise 0.
/// The ensures state the first two; the rest is the body's, behind the
/// S-cr9 seams (CR5.md).
fn callout_enumerate_in<U: Unit>(code: *const Code<U>, callback: Option<EnumHook<U>>, Tracked(c): Tracked<&CCode<U>>) -> (r: c_int)
    requires
        c.ptr() == code,
    ensures
        code@.addr == 0 ==> r == codes::ERROR_NULL,
        code@.addr != 0 && !c.is_live() ==> r == crate::code::refusal::<U>(*c),
{
    let cr = match resolve_in(code, Tracked(c)) {
        Ok(cr) => cr,
        Err(rc) => return mode_in(code, rc, Tracked(c)),
    };
    let Some(callback) = callback else {
        return codes::ERROR_NULL;
    };
    let n = callout_count(&cr);
    let mut i = 0;
    while i < n
        invariant
            code@.addr != 0,
            c.is_live(),
        decreases n - i,
    {
        let Some(mut cb) = enumerate_block(&cr, i) else {
            break;
        };
        let rc = call_enumerate(&callback, &mut cb);
        if rc != 0 {
            return rc;
        }
        i += 1;
    }
    0
}

/// The body of `pcre2_callout_enumerate`.
///
/// # Safety
///
/// As the exports below.
unsafe fn callout_enumerate<U: Unit>(
    code: *const Code<U>,
    callback: Option<EnumeratePtr<U>>,
    user_data: *mut c_void,
) -> c_int {
    guard(codes::ERROR_INTERNAL, || {
        let hook = match callback {
            Some(f) => Some(EnumHook { f, data: user_data }),
            None => None,
        };
        // SAFETY: the caller contract is c_code's.
        callout_enumerate_in(code, hook, unsafe { crate::code::c_code(code) })
    })
}

} // verus!

width::exports! {
    /// `int pcre2_callout_enumerate(const pcre2_code *code,
    ///   int (*callback)(pcre2_callout_enumerate_block *, void *), void *user_data)`
    ///
    /// Calls `callback` for each callout point of `code`, in pattern order
    /// (a group with a counted repeat appears once, where upstream lists
    /// each copy it compiles: ABI-012). A non-zero return stops the walk
    /// and is returned; otherwise 0. Offsets, lengths and the string are
    /// in code units of the width. NULL `code` is `PCRE2_ERROR_NULL` and a
    /// foreign pointer `PCRE2_ERROR_BADMAGIC` and a code object of another
    /// width `PCRE2_ERROR_BADMODE`, as upstream. A NULL `callback`, which
    /// upstream calls anyway, is `PCRE2_ERROR_NULL` (ABI-012).
    ///
    /// # Safety
    ///
    /// `code` is NULL or a live code object from this library; `callback`,
    /// if given, may be called with `user_data`.
    fn callout_enumerate [
        pcre2_callout_enumerate_8,
        pcre2_callout_enumerate_16,
        pcre2_callout_enumerate_32
    ] (
        code: *const Code<U>,
        callback: Option<EnumeratePtr<U>>,
        user_data: *mut c_void,
    ) -> c_int;
}

#[cfg(test)]
#[allow(clippy::multiple_unsafe_ops_per_block)]
mod tests;

// Kani harnesses for this file's seams (`make kani`); never part of a
// build.
#[cfg(kani)]
#[path = "kani/callout.rs"]
mod kani_proofs;
