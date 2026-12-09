//! Kani harnesses for `room.rs`'s `capacity` (S-vm1), `try_reserve`
//! (S-vm2), `push_within` (S-vm10), `resize_within` (S-vm11),
//! `try_reserve_exact` (S-vm12), `extend_within` (S-vm13), `boxed_exact`
//! (S-vm14), `boxed_one` (S-vm15), `clear_copies` and `set_copy` (S-mr1-2);
//! `cfg(kani)` only.
//! The uninterpreted `spec_capacity(v)` stands for `v.capacity()`: it is
//! what `capacity` returns, and `try_reserve`'s guarantee is about it.

use super::*;

/// A vector of up to three arbitrary words with arbitrary spare room.
fn any_vec() -> Vec<u32> {
    let room: usize = kani::any();
    kani::assume(room <= 4);
    let mut v = Vec::with_capacity(room);
    let n: usize = kani::any();
    kani::assume(n <= 3);
    for _ in 0..n {
        v.push(kani::any());
    }
    v
}

/// S-vm1: `capacity` is the vector's capacity, at least its length.
#[kani::proof]
#[kani::unwind(13)]
fn room_capacity() {
    let v = any_vec();
    let r = capacity(&v);
    assert!(r == v.capacity());
    assert!(v.len() <= r);
}

/// S-vm2: `try_reserve` leaves the elements, and on success the capacity
/// is at least the old length and `additional`, small or past what can be
/// allocated.
#[kani::proof]
#[kani::unwind(13)]
fn room_try_reserve() {
    let mut v = any_vec();
    let old = v.clone();
    let additional: usize = kani::any();
    kani::assume(additional <= 8 || additional >= usize::MAX - 8);
    let r = try_reserve(&mut v, additional);
    assert!(v == old);
    if r.is_ok() {
        assert!(v.capacity() >= old.len() + additional);
    }
}

/// A vector of `u8`s for the S-vm10 and S-vm11 harnesses: at most one
/// element, in a buffer of at most two. `Vec`'s growth and clone loops are
/// what CBMC spends its memory on, so these stay smaller than [`any_vec`]
/// and keep no clone: the first element's value is saved instead.
fn tiny_vec() -> (Vec<u8>, Option<u8>) {
    let room: usize = kani::any();
    kani::assume(room <= 2);
    let mut v: Vec<u8> = Vec::with_capacity(room);
    let first = if v.capacity() > 0 && kani::any() {
        let x: u8 = kani::any();
        v.push(x);
        Some(x)
    } else {
        None
    };
    (v, first)
}

/// S-vm10: below capacity, `push_within` appends the element and keeps the
/// buffer: the same capacity and the same allocation, so no reallocation.
#[kani::proof]
#[kani::unwind(3)]
fn room_push_within() {
    let (mut v, first) = tiny_vec();
    kani::assume(v.len() < v.capacity());
    let len = v.len();
    let cap = v.capacity();
    let ptr = v.as_ptr();
    let value: u8 = kani::any();
    push_within(&mut v, value);
    assert!(v.len() == len + 1);
    if let Some(x) = first {
        assert!(v[0] == x);
    }
    assert!(v[len] == value);
    assert!(v.capacity() == cap);
    assert!(v.as_ptr() == ptr);
}

/// S-vm11: within capacity, `resize_within` truncates or fills with the
/// value and keeps the buffer: the same capacity and the same allocation.
#[kani::proof]
#[kani::unwind(3)]
fn room_resize_within() {
    let (mut v, first) = tiny_vec();
    let old_len = v.len();
    let len: usize = kani::any();
    kani::assume(len <= v.capacity());
    let cap = v.capacity();
    let ptr = v.as_ptr();
    let value: u8 = kani::any();
    resize_within(&mut v, len, value);
    assert!(v.len() == len);
    assert!(v.capacity() == cap);
    assert!(v.as_ptr() == ptr);
    let i: usize = kani::any();
    if i < len {
        if i < old_len {
            if let Some(x) = first {
                assert!(v[i] == x);
            }
        } else {
            assert!(v[i] == value);
        }
    }
}

/// S-vm12: `try_reserve_exact` leaves the elements; on success the
/// capacity is the old one when it already had room for `additional`
/// more, and otherwise exactly the old length plus `additional`; on
/// failure it is the old one. `additional` is small or past what can be
/// allocated.
#[kani::proof]
#[kani::unwind(3)]
fn room_try_reserve_exact() {
    let (mut v, first) = tiny_vec();
    let len = v.len();
    let cap = v.capacity();
    let additional: usize = kani::any();
    kani::assume(additional <= 3 || additional >= usize::MAX - 3);
    let r = try_reserve_exact(&mut v, additional);
    assert!(v.len() == len);
    if let Some(x) = first {
        assert!(v[0] == x);
    }
    if r.is_ok() {
        assert!(v.capacity() >= len + additional);
        if cap >= len + additional {
            assert!(v.capacity() == cap);
        } else {
            assert!(v.capacity() == len + additional);
        }
    } else {
        assert!(v.capacity() == cap);
    }
}

/// S-vm13: with room for the slice, `extend_within` appends its units in
/// order and keeps the buffer: the same capacity and the same allocation.
#[kani::proof]
#[kani::unwind(3)]
fn room_extend_within() {
    let (mut v, first) = tiny_vec();
    let units: [u8; 1] = [kani::any()];
    let n: usize = kani::any();
    kani::assume(n <= 1);
    let s = &units[..n];
    kani::assume(v.len() + s.len() <= v.capacity());
    let len = v.len();
    let cap = v.capacity();
    let ptr = v.as_ptr();
    extend_within(&mut v, s);
    assert!(v.len() == len + n);
    assert!(v.capacity() == cap);
    assert!(v.as_ptr() == ptr);
    if let Some(x) = first {
        assert!(v[0] == x);
    }
    if n == 1 {
        assert!(v[len] == units[0]);
    }
}

/// S-vm14: a vector with no spare room becomes a box over the same buffer,
/// with the same elements: no reallocation.
#[kani::proof]
#[kani::unwind(3)]
fn room_boxed_exact() {
    let (v, first) = tiny_vec();
    kani::assume(v.len() == v.capacity());
    let len = v.len();
    let ptr = v.as_ptr();
    let b = boxed_exact(v);
    assert!(b.len() == len);
    assert!(b.as_ptr() == ptr);
    if let Some(x) = first {
        assert!(b[0] == x);
    }
}

/// S-vm15: a full vector of one becomes a box of one over the same
/// buffer, with the same element: no reallocation, and always `Some`.
#[kani::proof]
#[kani::unwind(3)]
fn room_boxed_one() {
    let (v, first) = tiny_vec();
    kani::assume(v.len() == 1 && v.capacity() == 1);
    let ptr = v.as_ptr();
    let r = boxed_one(v);
    assert!(r.is_some());
    if let Some(b) = r {
        assert!(b.as_ptr() == ptr);
        assert!(Some(b[0]) == first);
    }
}

/// S-mr1-2: `clear_copies` empties the vector and keeps its buffer: the
/// same capacity and the same allocation. It does not panic (Kani's
/// default checks), so it does not unwind.
#[kani::proof]
#[kani::unwind(3)]
fn room_clear_copies() {
    let (mut v, _) = tiny_vec();
    let cap = v.capacity();
    let ptr = v.as_ptr();
    clear_copies(&mut v);
    assert!(v.is_empty());
    assert!(v.capacity() == cap);
    assert!(v.as_ptr() == ptr);
}

/// S-mr1-2: in bounds, `set_copy` replaces element `i` and nothing else,
/// and keeps the buffer. It does not panic (Kani's default checks), so it
/// does not unwind.
#[kani::proof]
#[kani::unwind(3)]
fn room_set_copy() {
    let (mut v, _) = tiny_vec();
    let room = v.capacity() > v.len();
    if room && kani::any() {
        v.push(kani::any());
    }
    let len = v.len();
    let i: usize = kani::any();
    kani::assume(i < len);
    let cap = v.capacity();
    let ptr = v.as_ptr();
    let other = if len > 1 { Some(v[1 - i]) } else { None };
    let x: u8 = kani::any();
    set_copy(&mut v, i, x);
    assert!(v.len() == len);
    assert!(v[i] == x);
    if let Some(y) = other {
        assert!(v[1 - i] == y);
    }
    assert!(v.capacity() == cap);
    assert!(v.as_ptr() == ptr);
}
