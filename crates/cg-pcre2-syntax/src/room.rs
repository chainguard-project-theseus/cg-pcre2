//! `Vec` growth within reserved room (verus/theorems/HL2.md, HL5.md, T2.md,
//! MR1.md).
//!
//! vstd models a `Vec` by its contents only, and its `push`, `resize` and
//! `extend_from_slice` carry no capacity precondition, so nothing verified
//! ties a growth to the reservation before it. A growth past capacity
//! reallocates through the global allocator, and a failed allocation there
//! aborts. The seams here add the capacity: [`try_reserve`] and
//! [`try_reserve_exact`] state the room they make, and [`push_within`],
//! [`resize_within`] and [`extend_within`] require it, so a growth that
//! verifies cannot reallocate.
//!
//! They are in this crate, the lowest that grows vectors at compile time,
//! so the parser and the lowering use them, and cg-pcre2's `budget`
//! re-exports them: each is trusted in one place.

use alloc::boxed::Box;
use alloc::collections::TryReserveError;
use alloc::vec::Vec;

use crate::codes;
use vstd::prelude::*;

verus! {

/// The capacity of a vector: how many elements it holds without
/// reallocating. vstd models a `Vec` by its contents only, so capacity is
/// a separate, uninterpreted function of the vector.
pub uninterp spec fn spec_capacity<T>(v: &Vec<T>) -> usize;

/// `Vec::capacity` with a contract (SEAMS.md, S-vm1): "the total number
/// of elements the vector can hold without reallocating", never fewer
/// than its length. A wrapper, not an `assume_specification`, because
/// that would have to name the unstable `Allocator` trait.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
pub fn capacity<T>(v: &Vec<T>) -> (r: usize)
    ensures
        r == spec_capacity(v),
        v@.len() <= r,
{
    v.capacity()
}

/// `Vec::try_reserve` with a contract on capacity (SEAMS.md, S-vm2): the
/// contents are unchanged, and on success "capacity will be greater than
/// or equal to `self.len() + additional`". vstd already specifies
/// `try_reserve` (contents only), so its capacity guarantee is added here.
/// It reports a failure as an error and does not unwind (`no_unwind`,
/// which the run table's type invariant needs; verus/theorems/MR1.md).
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
pub fn try_reserve<T>(v: &mut Vec<T>, additional: usize) -> (r: Result<(), TryReserveError>)
    ensures
        final(v)@ == old(v)@,
        r is Ok ==> spec_capacity(final(v)) >= old(v)@.len() + additional,
    no_unwind
{
    v.try_reserve(additional)
}

/// Makes room for one more element in `v`, growing it geometrically with
/// `try_reserve`. Failure is `PCRE2_ERROR_NOMEMORY`.
#[inline(always)]
pub fn reserve_one<T>(v: &mut Vec<T>) -> (r: Result<(), i32>)
    ensures
        final(v)@ == old(v)@,
        r is Ok ==> final(v)@.len() < spec_capacity(final(v)),
        r is Err ==> r == Err::<(), i32>(codes::ERROR_NOMEMORY),
{
    if v.len() < capacity(v) {
        return Ok(());
    }
    grow_one(v)
}

/// [`reserve_one`]'s growth, out of line so that its callers inline only
/// the capacity compare.
#[cold]
#[inline(never)]
fn grow_one<T>(v: &mut Vec<T>) -> (r: Result<(), i32>)
    ensures
        final(v)@ == old(v)@,
        r is Ok ==> final(v)@.len() < spec_capacity(final(v)),
        r is Err ==> r == Err::<(), i32>(codes::ERROR_NOMEMORY),
{
    let more = capacity(v).max(16);
    if try_reserve(v, more).is_ok() {
        return Ok(());
    }
    try_reserve(v, 1).map_err(|_e: TryReserveError| -> (r: i32)
        ensures
            r == codes::ERROR_NOMEMORY,
        { codes::ERROR_NOMEMORY })
}

/// `Vec::push` into spare capacity (theorems/HL2.md, S-vm10). With the
/// length below the capacity, the element goes into the buffer the vector
/// already has, so the push does not reallocate and cannot abort on an
/// allocation failure. vstd specifies the contents; the capacity is added
/// here.
/// Nor does it unwind (`no_unwind`, as for [`try_reserve`]).
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
pub fn push_within<T>(v: &mut Vec<T>, value: T)
    requires
        old(v)@.len() < spec_capacity(old(v)),
    ensures
        final(v)@ == old(v)@.push(value),
        spec_capacity(final(v)) == spec_capacity(old(v)),
    no_unwind
{
    v.push(value)
}

/// `Vec::clear` for elements with no drop glue (verus/theorems/MR1.md,
/// S-mr1-2): the vector is empty and keeps its buffer. A `Copy` element
/// has no destructor to run, so nothing can unwind (`no_unwind`, which
/// the run table's type invariant needs).
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
pub fn clear_copies<T: Copy>(v: &mut Vec<T>)
    ensures
        final(v)@.len() == 0,
        spec_capacity(final(v)) == spec_capacity(old(v)),
    no_unwind
{
    v.clear()
}

/// `v[i] = x` for elements with no drop glue (verus/theorems/MR1.md,
/// S-mr1-2): in bounds, and with no destructor to run, nothing can
/// unwind (`no_unwind`).
// A `Vec`, for the capacity in its contract.
#[allow(clippy::ptr_arg)]
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
pub fn set_copy<T: Copy>(v: &mut Vec<T>, i: usize, x: T)
    requires
        i < old(v)@.len(),
    ensures
        final(v)@ == old(v)@.update(i as int, x),
        spec_capacity(final(v)) == spec_capacity(old(v)),
    no_unwind
{
    v[i] = x;
}

/// `Vec::resize` within capacity (theorems/HL2.md, S-vm11). With the new
/// length at most the capacity, the resize does not reallocate and cannot
/// abort on an allocation failure. The contents are as vstd specifies
/// `resize`.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
pub fn resize_within<T: Clone>(v: &mut Vec<T>, len: usize, value: T)
    requires
        len <= spec_capacity(old(v)),
    ensures
        len <= old(v)@.len() ==> final(v)@ == old(v)@.subrange(0, len as int),
        len > old(v)@.len() ==> {
            &&& final(v)@.len() == len
            &&& final(v)@.subrange(0, old(v)@.len() as int) == old(v)@
            &&& forall|i| #![all_triggers] old(v)@.len() <= i < len ==> cloned::<T>(value, final(v)@[i])
        },
        spec_capacity(final(v)) == spec_capacity(old(v)),
{
    v.resize(len, value)
}

/// `Vec::try_reserve_exact` with a contract on capacity (theorems/HL2.md
/// and HL4.md, S-vm12). The contents are unchanged. With room for
/// `additional` more already, nothing changes; otherwise, on success, the
/// capacity is exactly the length plus `additional`, and on failure it is
/// unchanged. The documentation promises only "greater than or equal";
/// the exact figure is std's implementation (`RawVecInner::grow_exact`
/// stores the capacity it asked the allocator for), which Kani checks
/// against the release cg-pcre2 builds with (`verus/seams/kani-s-vm12.md`).
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
pub fn try_reserve_exact<T>(v: &mut Vec<T>, additional: usize) -> (r: Result<(), TryReserveError>)
    ensures
        final(v)@ == old(v)@,
        r is Ok ==> spec_capacity(final(v)) >= old(v)@.len() + additional,
        r is Ok ==> spec_capacity(final(v)) == if spec_capacity(old(v)) >= old(v)@.len() + additional {
            spec_capacity(old(v)) as int
        } else {
            old(v)@.len() + additional
        },
        r is Err ==> spec_capacity(final(v)) == spec_capacity(old(v)),
{
    v.try_reserve_exact(additional)
}

/// `Vec::extend_from_slice` into spare capacity (theorems/HL2.md, S-vm13).
/// With room for the whole slice, the units go into the buffer the vector
/// already has, so the extend does not reallocate and cannot abort on an
/// allocation failure. The units are appended in order: for a `Copy` type
/// a clone is a copy, which vstd's specification (up to `cloned`) does not
/// say for a generic `T`.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
pub fn extend_within<T: Copy>(v: &mut Vec<T>, s: &[T])
    requires
        old(v)@.len() + s@.len() <= spec_capacity(old(v)),
    ensures
        final(v)@ == old(v)@ + s@,
        spec_capacity(final(v)) == spec_capacity(old(v)),
{
    v.extend_from_slice(s)
}

/// `Vec::insert` into spare capacity for elements with no drop glue
/// (theorems/HL5.md): `x` goes in at `i` and the elements from `i` on move
/// up one. The push into spare room ([`push_within`]) is the only growth,
/// so the insert does not reallocate and cannot abort on an allocation
/// failure. Verified over [`push_within`] and [`set_copy`]; no seam of
/// its own.
pub fn insert_within<T: Copy>(v: &mut Vec<T>, i: usize, x: T)
    requires
        i <= old(v)@.len(),
        old(v)@.len() < spec_capacity(old(v)),
    ensures
        final(v)@ == old(v)@.insert(i as int, x),
        spec_capacity(final(v)) == spec_capacity(old(v)),
{
    let ghost s = v@;
    push_within(v, x);
    let mut j = v.len() - 1;
    while j > i
        invariant
            i <= j < v@.len(),
            v@.len() == s.len() + 1,
            spec_capacity(v) == spec_capacity(old(v)),
            forall|k: int| 0 <= k < j ==> #[trigger] v@[k] == s[k],
            forall|k: int| j < k < v@.len() ==> #[trigger] v@[k] == s[k - 1],
        decreases j,
    {
        let prev = v[j - 1];
        set_copy(v, j, prev);
        j -= 1;
    }
    set_copy(v, i, x);
    proof {
        assert(v@ =~= s.insert(i as int, x));
    }
}

/// `Vec::into_boxed_slice` of a full vector (theorems/HL2.md, S-vm14).
/// With the length equal to the capacity, the box takes the vector's
/// buffer as it is. A vector with spare room would be shrunk first, which
/// reallocates and can abort on an allocation failure.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
pub fn boxed_exact<T>(v: Vec<T>) -> (b: Box<[T]>)
    requires
        v@.len() == spec_capacity(&v),
    ensures
        b@ == v@,
{
    v.into_boxed_slice()
}

/// `Box::<[T; 1]>::try_from` of a full vector of one element
/// (theorems/HL2.md, S-vm15). With the length and the capacity both 1, the
/// box takes the vector's buffer as it is and allocates nothing. The box
/// is one pointer, where a boxed slice is two words. Always `Some`; the
/// `Option` keeps a panic out of the body.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
pub fn boxed_one<T>(v: Vec<T>) -> (r: Option<Box<[T; 1]>>)
    requires
        v@.len() == 1,
        spec_capacity(&v) == 1,
    ensures
        r matches Some(b) && b@ == v@,
{
    Box::<[T; 1]>::try_from(v).ok()
}

/// A copy of `s` in a box of exactly its length, or `None` when the
/// allocation fails (verus/theorems/HL5.md). The vector is reserved for
/// exactly `s`'s length, so the boxing takes its buffer as it is.
/// Verified over [`try_reserve_exact`], [`extend_within`] and
/// [`boxed_exact`]; no seam of its own.
pub fn try_boxed_copy<T: Copy>(s: &[T]) -> (r: Option<Box<[T]>>)
    ensures
        r matches Some(b) ==> b@ == s@,
{
    let mut v: Vec<T> = Vec::new();
    if try_reserve_exact(&mut v, s.len()).is_err() || capacity(&v) != s.len() {
        return None;
    }
    extend_within(&mut v, s);
    assert(v@ =~= s@);
    Some(boxed_exact(v))
}

/// `v` as a boxed slice, or `None` when the allocation fails: the box
/// takes `v`'s buffer when `v` is full, and otherwise a copy of exactly
/// its length ([`try_boxed_copy`]), where `Vec::into_boxed_slice` would
/// shrink the buffer and abort if that failed.
pub fn try_boxed<T: Copy>(v: Vec<T>) -> (r: Option<Box<[T]>>)
    ensures
        r matches Some(b) ==> b@ == v@,
{
    if capacity(&v) == v.len() {
        return Some(boxed_exact(v));
    }
    try_boxed_copy(v.as_slice())
}

} // verus!

// Kani harnesses for this file's seams (`make kani`); never part of a
// build.
#[cfg(kani)]
#[path = "kani/room.rs"]
mod kani_proofs;
