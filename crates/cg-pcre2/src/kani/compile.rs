//! Kani harness for `compile/mod.rs`'s `clone_guard` (S-s3-2);
//! `cfg(kani)` only.

use super::*;

/// S-s3-2: `clone_guard` returns, with no contract to check beyond that.
/// The harness also checks that the copy is the same guard (the same
/// function object, `RecursionGuard`'s `==`), or none for none.
#[kani::proof]
fn compile_clone_guard() {
    let guard = if kani::any() {
        let stop: bool = kani::any();
        Some(RecursionGuard::new(move |_| stop))
    } else {
        None
    };
    let copy = clone_guard(&guard);
    assert!(copy == guard);
}
