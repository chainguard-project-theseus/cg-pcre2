//! Kani harnesses for the `core` contracts of `vspec.rs`, and for those
//! vstd states itself (S3, S5, S-ts13, S-ts36, S-cr4), on which the proofs
//! rely the same way (`cfg(kani)` only: ordinary builds and Verus never
//! see this module). Each harness checks one contract as it is stated: the
//! `requires` as an assumption, every `ensures` as an assertion, with the
//! generic parameters at the types the proofs use (or a plain `Copy` word,
//! where the function does not look at the element beyond moving or
//! comparing it), and closures as arbitrary deterministic functions. A
//! harness's comment names its seam; each seam's record is
//! `verus/seams/kani-<id>.md`. `make kani` runs them all.

mod ascii;
mod int;
mod misc;
mod opt;
mod ptr;
mod slice;
