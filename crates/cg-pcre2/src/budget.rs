//! The one `Budget` that enforces PCRE2's match-time limits (design 6 rule
//! 8, design 7).
//!
//! - `match_limit` counts "match calls": the start of an attempt, every
//!   backtracking frame pushed, and every backward jump (one loop
//!   iteration). Upstream counts its internal `match()` calls; the exact
//!   numbers differ, the error code does not.
//! - `depth_limit` caps the number of frames on the backtrack stack.
//! - `heap_limit` (KiB) caps the bytes of matcher memory in use: the
//!   backtrack stack, the undo trail, the capture slots and registers.
//!
//! Matcher vectors grow only through [`reserve_one`] and
//! [`reserve_capped`], with `try_reserve` and `try_reserve_exact`: an
//! allocation failure is `PCRE2_ERROR_NOMEMORY`, never an abort.
//! Two boxes are outside that rule, and a failure to allocate either
//! aborts: the VM's match state (`engine::Scratch`, made by the first call
//! that runs the VM; its vectors still grow through `try_reserve`) and the
//! linear engine's slot (`linear::local::new_slot`, around regex-automata's
//! cache).
//!
//! The `Vec` seams the matcher and the compiler grow their vectors through
//! (`capacity`, `try_reserve`, `push_within` and the rest) are
//! `cg_pcre2_syntax::room`'s, re-exported here: the parser needs them too,
//! and it cannot depend on this crate, so they are trusted there, once.

use std::collections::TryReserveError;

use cg_pcre2_syntax::codes;
#[cfg(verus_keep_ghost)]
pub use cg_pcre2_syntax::room::spec_capacity;
pub use cg_pcre2_syntax::room::{
    boxed_exact, boxed_one, capacity, clear_copies, extend_within, insert_within, push_within,
    reserve_one, resize_within, set_copy, try_boxed, try_boxed_copy, try_reserve,
    try_reserve_exact,
};
#[cfg(verus_keep_ghost)]
use cg_pcre2_unicode::{axiom_fill_copies_option_usize, axiom_fill_copies_usize, fill_copies};
use vstd::prelude::*;

use crate::defaults;

verus! {

/// Match-time limits and the counters charged against them.
#[derive(Clone, Debug)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct Budget {
    match_limit: u32,
    depth_limit: u32,
    heap_limit_bytes: usize,
    match_calls: u32,
}

impl Budget {
    /// The match-call limit.
    pub closed spec fn spec_match_limit(&self) -> u32 {
        self.match_limit
    }

    /// The depth limit, in frames.
    pub closed spec fn spec_depth_limit(&self) -> u32 {
        self.depth_limit
    }

    /// The heap limit, in bytes.
    pub closed spec fn spec_heap_limit_bytes(&self) -> usize {
        self.heap_limit_bytes
    }

    /// Match calls charged since the last reset.
    pub closed spec fn spec_match_calls(&self) -> u32 {
        self.match_calls
    }

    /// The limits of `self` and `other` are the same.
    pub open spec fn same_limits(&self, other: &Budget) -> bool {
        &&& self.spec_match_limit() == other.spec_match_limit()
        &&& self.spec_depth_limit() == other.spec_depth_limit()
        &&& self.spec_heap_limit_bytes() == other.spec_heap_limit_bytes()
    }
}

/// `heap_limit_kib` KiB in bytes, or `usize::MAX` when that does not fit.
pub open spec fn kib_to_bytes(kib: u32) -> usize {
    if kib as int * 1024 <= usize::MAX {
        (kib as int * 1024) as usize
    } else {
        usize::MAX
    }
}

impl Budget {
    /// A budget with the given limits; `heap_limit_kib` is in KiB, as in
    /// `pcre2_set_heap_limit`.
    pub fn new(match_limit: u32, depth_limit: u32, heap_limit_kib: u32) -> (b: Budget)
        ensures
            b.spec_match_limit() == match_limit,
            b.spec_depth_limit() == depth_limit,
            b.spec_heap_limit_bytes() == kib_to_bytes(heap_limit_kib),
            b.spec_match_calls() == 0,
    {
        // In `u64` a KiB count times 1024 is below 2^42, so it cannot wrap; the
        // test against `usize::MAX` is constant on a 64-bit target and
        // clamps on a 32-bit one.
        let bytes = heap_limit_kib as u64 * 1024;
        #[allow(clippy::cast_possible_truncation)]
        let heap_limit_bytes = if bytes <= usize::MAX as u64 {
            bytes as usize
        } else {
            usize::MAX
        };
        Budget {
            match_limit,
            depth_limit,
            heap_limit_bytes,
            match_calls: 0,
        }
    }

    /// Resets the match-call counter. Upstream counts per start position,
    /// so the driver calls this before each attempt.
    pub fn reset(&mut self)
        ensures
            final(self).same_limits(old(self)),
            final(self).spec_match_calls() == 0,
    {
        self.match_calls = 0;
    }

    /// Match calls charged since the last [`Budget::reset`].
    pub fn match_calls(&self) -> (r: u32)
        ensures
            r == self.spec_match_calls(),
    {
        self.match_calls
    }

    /// The heap limit in bytes.
    pub fn heap_limit_bytes(&self) -> (r: usize)
        ensures
            r == self.spec_heap_limit_bytes(),
    {
        self.heap_limit_bytes
    }

    /// The match limit.
    pub fn match_limit(&self) -> (r: u32)
        ensures
            r == self.spec_match_limit(),
    {
        self.match_limit
    }

    /// The depth limit.
    pub fn depth_limit(&self) -> (r: u32)
        ensures
            r == self.spec_depth_limit(),
    {
        self.depth_limit
    }

    /// Charges one match call: `PCRE2_ERROR_MATCHLIMIT` once the limit is
    /// used up.
    pub fn charge_match(&mut self) -> (r: Result<(), i32>)
        ensures
            final(self).same_limits(old(self)),
            old(self).spec_match_calls() >= old(self).spec_match_limit() ==> {
                &&& r == Err::<(), i32>(codes::ERROR_MATCHLIMIT)
                &&& final(self).spec_match_calls() == old(self).spec_match_calls()
            },
            old(self).spec_match_calls() < old(self).spec_match_limit() ==> {
                &&& r == Ok::<(), i32>(())
                &&& final(self).spec_match_calls() == old(self).spec_match_calls() + 1
            },
    {
        if self.match_calls >= self.match_limit {
            return Err(codes::ERROR_MATCHLIMIT);
        }
        self.match_calls += 1;
        Ok(())
    }

    /// Checks a backtrack-stack depth (in frames) against `depth_limit`.
    pub fn check_depth(&self, frames: usize) -> (r: Result<(), i32>)
        ensures
            r == (if frames <= self.spec_depth_limit() {
                Ok::<(), i32>(())
            } else {
                Err(codes::ERROR_DEPTHLIMIT)
            }),
    {
        match u32::try_from(frames) {
            Ok(d) if d <= self.depth_limit => Ok(()),
            _ => Err(codes::ERROR_DEPTHLIMIT),
        }
    }

    /// Checks the matcher memory in use (bytes) against `heap_limit`.
    pub fn check_heap(&self, bytes: usize) -> (r: Result<(), i32>)
        ensures
            r == (if bytes <= self.spec_heap_limit_bytes() {
                Ok::<(), i32>(())
            } else {
                Err(codes::ERROR_HEAPLIMIT)
            }),
    {
        if bytes > self.heap_limit_bytes {
            Err(codes::ERROR_HEAPLIMIT)
        } else {
            Ok(())
        }
    }
}

/// The least a vector of capacity `cap` grows by, short of its cap
/// ([`reserve_capped`]): an eighth of its capacity, and at least one.
pub open spec fn floor_step(cap: usize) -> int {
    if cap / 8 >= 1 {
        (cap / 8) as int
    } else {
        1
    }
}

/// The least capacity [`reserve_capped`] grows a vector of capacity `cap`
/// to when it needs `need` elements: `need`, and at least a floor step
/// past `cap`. A `max_len` below it is a refusal.
pub open spec fn growth_target(need: int, cap: usize) -> int {
    if need >= cap + floor_step(cap) {
        need
    } else {
        cap + floor_step(cap)
    }
}

/// Makes room for `more` elements in `v` without passing `max_len`
/// elements (verus/theorems/HL4.md). It grows geometrically, to the
/// largest of the length it needs, twice its capacity and its capacity
/// plus `least`, and when that passes `max_len`, to `max_len`: upstream's
/// rule for its frames vector, which doubles and grows only to
/// `heap_limit` when doubling would pass it. Every growth adds at least a
/// floor step ([`floor_step`], an eighth of the capacity, and at least
/// one element), so a vector is reallocated a logarithmic number of
/// times; when `max_len` leaves less than that, the growth is refused.
/// Uncapped, a full vector given one more element and `least` 16 grows as
/// [`reserve_one`] grows it. A refusal is `PCRE2_ERROR_HEAPLIMIT`, with
/// `max_len` short of [`growth_target`]; an allocation failure, or a
/// length past `usize::MAX`, is `PCRE2_ERROR_NOMEMORY`.
pub fn reserve_capped<T>(v: &mut Vec<T>, more: usize, least: usize, max_len: usize) -> (r: Result<(), i32>)
    ensures
        final(v)@ == old(v)@,
        r is Ok ==> old(v)@.len() + more <= spec_capacity(final(v)),
        old(v)@.len() + more <= spec_capacity(old(v)) ==> r is Ok,
        r is Err ==> r == Err::<(), i32>(codes::ERROR_NOMEMORY) || r == Err::<(), i32>(codes::ERROR_HEAPLIMIT),
        r == Err::<(), i32>(codes::ERROR_HEAPLIMIT) ==> max_len < growth_target(
            old(v)@.len() + more,
            spec_capacity(old(v)),
        ) && growth_target(old(v)@.len() + more, spec_capacity(old(v))) <= usize::MAX,
        spec_capacity(final(v)) == spec_capacity(old(v)) || spec_capacity(final(v)) <= max_len,
        spec_capacity(final(v)) == spec_capacity(old(v)) || spec_capacity(final(v)) <= old(v)@.len() + more
            || spec_capacity(final(v)) <= 2 * spec_capacity(old(v)) || spec_capacity(final(v)) <= spec_capacity(
            old(v),
        ) + least,
        spec_capacity(final(v)) == spec_capacity(old(v)) || spec_capacity(final(v)) >= spec_capacity(old(v))
            + floor_step(spec_capacity(old(v))),
{
    let len = v.len();
    let cap = capacity(v);
    let need = match len.checked_add(more) {
        Some(n) => n,
        None => return Err(codes::ERROR_NOMEMORY),
    };
    if need <= cap {
        return Ok(());
    }
    let step = match cap.checked_add((cap / 8).max(1)) {
        Some(s) => s,
        None => return Err(codes::ERROR_NOMEMORY),
    };
    let grown = need.max(cap.saturating_mul(2)).max(cap.saturating_add(least));
    let capped = grown.min(max_len);
    if capped < need.max(step) {
        proof {
            assert(growth_target(need as int, cap) == if need >= step {
                need as int
            } else {
                step as int
            });
        }
        return Err(codes::ERROR_HEAPLIMIT);
    }
    if try_reserve_exact(v, capped - len).is_err() {
        return Err(codes::ERROR_NOMEMORY);
    }
    Ok(())
}

/// Resizes `v` to `len` copies of `value`, with `try_reserve_exact`: a
/// vector that grows holds exactly `len` (verus/theorems/HL4.md). Failure
/// is `PCRE2_ERROR_NOMEMORY`.
pub fn resize_with<T: Clone>(v: &mut Vec<T>, len: usize, value: T) -> (r: Result<(), i32>)
    ensures
        r is Ok ==> final(v)@.len() == len,
        r is Ok ==> forall|i: int| 0 <= i < len ==> cloned::<T>(value, #[trigger] final(v)@[i]),
        r is Err ==> r == Err::<(), i32>(codes::ERROR_NOMEMORY) && final(v)@.len() == 0,
{
    v.clear();
    try_reserve_exact(v, len).map_err(|_e: TryReserveError| -> (r: i32)
        ensures
            r == codes::ERROR_NOMEMORY,
        { codes::ERROR_NOMEMORY })?;
    resize_within(v, len, value);
    Ok(())
}

/// [`resize_with`], but a vector that already has `len` elements is only
/// overwritten: no allocator call, for the per-attempt reset of the
/// capture slots.
pub fn refill<T: Clone>(v: &mut Vec<T>, len: usize, value: T) -> (r: Result<(), i32>)
    ensures
        r is Ok ==> final(v)@.len() == len,
        r is Ok && fill_copies::<T>() ==> forall|i: int|
            0 <= i < len ==> cloned::<T>(value, #[trigger] final(v)@[i]),
        r is Err ==> r == Err::<(), i32>(codes::ERROR_NOMEMORY) && final(v)@.len() == 0,
{
    if v.len() == len {
        v.fill(value);
        Ok(())
    } else {
        resize_with(v, len, value)
    }
}

/// [`refill`] for the capture slots, all unset, as OV1 needs when an
/// attempt starts (S6's `Option<usize>` axiom states `fill`'s values).
#[inline(always)]
pub fn refill_slots(v: &mut Vec<Option<usize>>, len: usize) -> (r: Result<(), i32>)
    ensures
        r is Ok ==> final(v)@.len() == len && forall|i: int| 0 <= i < len ==> #[trigger] final(v)@[i] is None,
        r is Err ==> r == Err::<(), i32>(codes::ERROR_NOMEMORY) && final(v)@.len() == 0,
{
    if v.len() == len {
        // A store per slot: `fill` goes through the slice iterator one
        // element at a time.
        let mut i: usize = 0;
        while i < v.len()
            invariant
                v@.len() == len,
                i <= len,
                forall|j: int| 0 <= j < i ==> #[trigger] v@[j] is None,
            decreases len - i,
        {
            v.set(i, None);
            i += 1;
        }
        return Ok(());
    }
    let r = refill(v, len, None);
    proof {
        axiom_fill_copies_option_usize();
        if r is Ok {
            assert forall|i: int| 0 <= i < len implies #[trigger] v@[i] is None by {
                assert(cloned::<Option<usize>>(None, v@[i]));
            }
        }
    }
    r
}

/// [`refill`] for registers, which are few and mostly already zero: a
/// conditional store per element, which the compiler does not turn into a
/// `memset` call (a call costs more than the few stores).
// Nested `if let`s, not a let chain, which Verus does not support.
#[allow(clippy::collapsible_if)]
#[inline(always)]
pub fn refill_regs(v: &mut Vec<usize>, len: usize) -> (r: Result<(), i32>)
    ensures
        r is Ok ==> final(v)@.len() == len && forall|i: int| 0 <= i < len ==> #[trigger] final(v)@[i] == 0,
        r is Err ==> r == Err::<(), i32>(codes::ERROR_NOMEMORY) && final(v)@.len() == 0,
{
    if v.len() == len && len <= 16 {
        // (A `for r in v.iter_mut()` loop.)
        let mut i: usize = 0;
        while i < v.len()
            invariant
                v@.len() == len,
                i <= len,
                forall|j: int| 0 <= j < i ==> #[trigger] v@[j] == 0,
            decreases len - i,
        {
            if let Some(r) = v.get_mut(i) {
                if *r != 0 {
                    *r = 0;
                }
            }
            i += 1;
        }
        Ok(())
    } else {
        let r = refill(v, len, 0);
        proof {
            axiom_fill_copies_usize();
            if r is Ok {
                assert forall|i: int| 0 <= i < len implies #[trigger] v@[i] == 0 by {
                    assert(cloned::<usize>(0, v@[i]));
                }
            }
        }
        r
    }
}

impl Default for Budget {
    /// Upstream's build defaults (design 7).
    fn default() -> Self {
        Budget::new(
            defaults::MATCH_LIMIT,
            defaults::DEPTH_LIMIT,
            defaults::HEAP_LIMIT,
        )
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn match_limit_counts_calls() {
        let mut b = Budget::new(2, 10, 10);
        assert_eq!(b.charge_match(), Ok(()));
        assert_eq!(b.charge_match(), Ok(()));
        assert_eq!(b.charge_match(), Err(codes::ERROR_MATCHLIMIT));
        b.reset();
        assert_eq!(b.charge_match(), Ok(()));
    }

    #[test]
    fn zero_match_limit_trips_at_once() {
        let mut b = Budget::new(0, 10, 10);
        assert_eq!(b.charge_match(), Err(codes::ERROR_MATCHLIMIT));
    }

    #[test]
    fn depth_and_heap() {
        let b = Budget::new(10, 3, 1);
        assert_eq!(b.check_depth(3), Ok(()));
        assert_eq!(b.check_depth(4), Err(codes::ERROR_DEPTHLIMIT));
        assert_eq!(b.check_depth(usize::MAX), Err(codes::ERROR_DEPTHLIMIT));
        assert_eq!(b.check_heap(1024), Ok(()));
        assert_eq!(b.check_heap(1025), Err(codes::ERROR_HEAPLIMIT));
    }

    #[test]
    fn heap_limit_kib_saturates() {
        let b = Budget::new(1, 1, u32::MAX);
        assert!(b.heap_limit_bytes() >= usize::try_from(u32::MAX).unwrap_or(usize::MAX));
    }

    #[test]
    fn reserve_grows() {
        let mut v: Vec<u64> = Vec::new();
        for i in 0..100 {
            assert_eq!(reserve_one(&mut v), Ok(()));
            v.push(i);
        }
        assert_eq!(v.len(), 100);
        assert_eq!(resize_with(&mut v, 3, 7), Ok(()));
        assert_eq!(v, [7, 7, 7]);
        v[1] = 1;
        assert_eq!(refill(&mut v, 3, 2), Ok(()));
        assert_eq!(v, [2, 2, 2]);
        assert_eq!(refill(&mut v, 5, 0), Ok(()));
        assert_eq!(v, [0; 5]);
        let mut r = vec![3usize, 0, 5];
        assert_eq!(refill_regs(&mut r, 3), Ok(()));
        assert_eq!(r, [0; 3]);
        r.resize(40, 9);
        assert_eq!(refill_regs(&mut r, 40), Ok(()));
        assert_eq!(r, [0; 40]);
        assert_eq!(refill_regs(&mut r, 2), Ok(()));
        assert_eq!(r, [0; 2]);
    }

    #[test]
    fn reserve_capped_grows_as_reserve_one_below_the_cap() {
        let mut a: Vec<u64> = Vec::new();
        let mut b: Vec<u64> = Vec::new();
        for i in 0..1000 {
            assert_eq!(reserve_one(&mut a), Ok(()));
            if b.len() == b.capacity() {
                assert_eq!(reserve_capped(&mut b, 1, 16, usize::MAX), Ok(()));
            }
            assert_eq!(a.capacity(), b.capacity(), "capacity at length {i}");
            a.push(i);
            b.push(i);
        }
    }

    #[test]
    fn reserve_capped_stops_at_the_cap() {
        let cases = [
            // (capacity, more, least, max_len, result, capacity after)
            (0, 1, 16, 5, Ok(()), 5),
            (16, 1, 16, 20, Ok(()), 20),
            (16, 1, 16, 100, Ok(()), 32),
            // A floor step (2 elements) is left: all of it.
            (16, 1, 16, 18, Ok(()), 18),
            // Less than a floor step is left: a refusal.
            (16, 1, 16, 17, Err(codes::ERROR_HEAPLIMIT), 16),
            (16, 1, 16, 16, Err(codes::ERROR_HEAPLIMIT), 16),
            (16, 1, 16, 0, Err(codes::ERROR_HEAPLIMIT), 16),
            (4, 3, 0, 100, Ok(()), 8),
            (4, 9, 0, 100, Ok(()), 13),
            (4, 9, 0, 6, Err(codes::ERROR_HEAPLIMIT), 4),
            (800, 1, 16, 899, Err(codes::ERROR_HEAPLIMIT), 800),
            (800, 1, 16, 900, Ok(()), 900),
        ];
        for (cap, more, least, max_len, result, wanted) in cases {
            let mut v: Vec<u64> = Vec::with_capacity(cap);
            v.resize(cap, 7);
            let what = format!("capacity {cap}, {more} more, least {least}, cap at {max_len}");
            assert_eq!(
                reserve_capped(&mut v, more, least, max_len),
                result,
                "{what}"
            );
            assert_eq!(v.capacity(), wanted, "{what}");
            assert_eq!(v, vec![7; cap]);
        }
        // A length past `usize::MAX` is no refusal.
        let mut v: Vec<u64> = vec![1];
        assert_eq!(
            reserve_capped(&mut v, usize::MAX, 0, usize::MAX),
            Err(codes::ERROR_NOMEMORY)
        );
        assert_eq!(v, [1]);
    }

    // HL4: room that comes back an element at a time, as when another of
    // the match's vectors gives up one entry per step, still grows a vector
    // by a floor step (an eighth) at a time, so reaching a million
    // elements takes a logarithmic number of reallocations. Capped at the
    // room alone, it would reallocate on almost every element.
    #[test]
    fn reserve_capped_reallocates_logarithmically() {
        let mut v: Vec<u8> = Vec::new();
        // Elements past the length that the limit leaves.
        let mut room = 0usize;
        let (mut growths, mut refusals) = (0usize, 0usize);
        while v.len() < 1_000_000 {
            room += 1;
            if v.len() == v.capacity() {
                let cap = v.capacity();
                let max_len = v.len() + room;
                match reserve_capped(&mut v, 1, 16, max_len) {
                    Ok(()) => {
                        assert!(v.capacity() <= max_len);
                        if v.capacity() != cap {
                            growths += 1;
                        }
                    }
                    Err(e) => {
                        assert_eq!(e, codes::ERROR_HEAPLIMIT);
                        refusals += 1;
                        continue;
                    }
                }
            }
            v.push(0);
            room -= 1;
        }
        // Reallocations, and calls short of a floor step of room.
        assert_eq!((growths, refusals), (112, 120_570));
    }
}
