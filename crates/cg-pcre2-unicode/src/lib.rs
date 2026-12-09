//! Unicode data for cg-pcre2 (design 4.6).
//!
//! The tables are generated from UCD 17.0.0, the version PCRE2 10.48+ ships,
//! and checked in; nothing is generated at build time. `case` has the
//! case data, `props` the per-code-point properties and the `\p{...}` name
//! table, all from `scripts/ucdgen`.
#![no_std]
// Ordinary builds forbid `unsafe`. Verus (`verus_keep_ghost`) only denies
// it, so that contracts for `core`, which it expands to `unsafe` items, can
// allow it; ordinary builds erase them (verus/README.md).
#![cfg_attr(not(verus_keep_ghost), forbid(unsafe_code))]
#![cfg_attr(verus_keep_ghost, deny(unsafe_code))]

// Verus needs its prelude imported at the crate root (verus/README.md).
#[allow(unused_imports)]
use vstd::prelude::*;

/// The Unicode version the tables implement; `PCRE2_CONFIG_UNICODE_VERSION`.
pub const UNICODE_VERSION: &str = "17.0.0";

pub mod case;
#[cfg_attr(verus_keep_ghost, allow(unsafe_code))]
mod vspec;
// S6's exactness predicate and its `usize` and `Option<usize>` axioms, for
// the proofs in cg-pcre2 that fill such a buffer (budget.rs's `refill_slots`
// and `refill_regs`). Ghost items, absent from ordinary builds.
#[cfg(verus_keep_ghost)]
pub use vspec::{axiom_fill_copies_option_usize, axiom_fill_copies_usize, fill_copies};
#[rustfmt::skip]
mod case_tables;
mod names;
pub mod props;
mod props_tables;
pub use props::{Property, Record, has_property, lookup_property, props};

// Kani harnesses for the contracts in `vspec.rs` and the `core` contracts
// vstd states (`make kani`); never part of a build.
#[cfg(kani)]
#[path = "kani/mod.rs"]
mod kani_proofs;
