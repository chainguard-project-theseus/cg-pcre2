//! Kani harnesses for `callout.rs`'s `ptr_at` and `vec_ptr` (S-cr9);
//! `cfg(kani)` only. `sort_pairs` has none: `sort_unstable` on even two
//! pairs did not finish in 15 minutes.

use super::*;

/// S-cr9: `ptr_at` of an offset inside a table of up to four units is
/// that unit's address, from the table's own pointer: reading it gives
/// the unit.
#[kani::proof]
fn callout_ptr_at() {
    let table: [u16; 4] = kani::any();
    let n: usize = kani::any();
    kani::assume(n <= table.len());
    let o: usize = kani::any();
    kani::assume(o < n);
    let s = &table[..n];
    let r = ptr_at(s, o);
    assert!(r == s.as_ptr().wrapping_add(o));
    // SAFETY: `o < n`, so `r` is in the table.
    assert!(unsafe { r.read() } == table[o]);
}

/// S-cr9: `vec_ptr` is the vector's own pointer, for an empty vector or
/// one with elements.
#[kani::proof]
#[kani::unwind(3)]
fn callout_vec_ptr() {
    let mut v: Vec<Pcre2Size> = Vec::with_capacity(2);
    if kani::any() {
        v.push(kani::any());
    }
    let p = v.as_mut_ptr();
    assert!(vec_ptr(&mut v) == p);
}
