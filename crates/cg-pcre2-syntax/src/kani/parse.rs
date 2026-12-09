//! Kani harness for `parse/mod.rs`'s `into_boxed` (S-pa5); `cfg(kani)`
//! only.

use super::*;

/// S-pa5: `into_boxed` keeps the elements: the box holds the vector's
/// units in order, on vectors of up to three units with up to two spare.
#[kani::proof]
#[kani::unwind(13)]
fn parse_into_boxed() {
    let room: usize = kani::any();
    kani::assume(room <= 5);
    let mut v: Vec<u32> = Vec::with_capacity(room);
    let n: usize = kani::any();
    kani::assume(n <= 3);
    let units: [u32; 3] = kani::any();
    for &u in &units[..n] {
        v.push(u);
    }
    let b = into_boxed(v);
    assert!(b.len() == n);
    assert!(*b == units[..n]);
}
