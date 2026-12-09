//! Kani harness for `ir/class.rs`'s pair-clone axiom (S-ic2); `cfg(kani)`
//! only.

use super::*;

/// S-ic2: cloning a `(u32, u32)` gives an equal pair (`strictly_cloned(x,
/// y) ==> y == x`).
#[kani::proof]
fn class_u32_pair_clone() {
    let x: (u32, u32) = kani::any();
    #[allow(clippy::clone_on_copy)]
    let y = x.clone();
    assert!(y == x);
}
