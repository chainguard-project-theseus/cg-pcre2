//! The cg-pcre2 engine: compile, analysis, the linear-time engine, the
//! backtracking VM and the safe Rust API (design 4).
//!
//! [`Regex`] is the compiled pattern. Its engine (`engine.rs`) parses and
//! lowers the pattern (`cg_pcre2_syntax`), runs the [`analysis`] passes,
//! [`compile`]s and verifies a [`vm`] program and, for an eligible 8-bit
//! pattern, a [`linear`] program. Each match runs on the linear engine when
//! the match options allow it, and otherwise on the backtracking [`vm`]
//! through the match [`driver`], with a literal [`prefilter`] when the
//! pattern has one. All match-time limits go through one [`budget`].
//!
//! The other entry points: [`dfa`] (`pcre2_dfa_match`), [`substitute`]
//! (`pcre2_substitute`, `pcre2_next_match`), [`convert`]
//! (`pcre2_pattern_convert`), [`serialize`] (the serialization format),
//! and [`tables`] with [`maketables`] (the character tables).
// Ordinary builds forbid `unsafe`. Verus (`verus_keep_ghost`) only denies
// it, so that contracts for `core`, which it expands to `unsafe` items, can
// allow it; ordinary builds erase them (verus/README.md).
#![cfg_attr(not(verus_keep_ghost), forbid(unsafe_code))]
#![cfg_attr(verus_keep_ghost, deny(unsafe_code))]

// Verus needs its prelude imported at the crate root (verus/README.md).
#[allow(unused_imports)]
use vstd::prelude::*;

pub use cg_pcre2_syntax::{COMPILE_ERROR_BASE, Width, codes, error_message};
pub use cg_pcre2_unicode::UNICODE_VERSION;
mod direct;
mod engine;
pub mod options;
mod regex;
pub use options::{CompileOptions, Info, MatchLimits, MatchOptions};
#[cfg(verus_keep_ghost)]
pub use regex::regex_pattern;
pub use regex::{CompileError, FastOut, MatchError, MatchOutcome, MatchState, MatchStatus, Regex};

pub mod analysis;
pub mod budget;
pub mod compile;
pub mod convert;
pub mod dfa;
pub mod driver;
pub mod lazy;
pub mod linear;
pub mod maketables;
pub mod prefilter;
pub mod serialize;
pub mod substitute;
pub mod tables;
pub mod vm;

/// The PCRE2 release whose ABI and behaviour cg-pcre2 tracks (design 3).
pub mod tracked {
    /// `PCRE2_MAJOR`
    pub const MAJOR: u32 = 10;
    /// `PCRE2_MINOR`
    pub const MINOR: u32 = 49;
    /// `PCRE2_DATE`
    pub const DATE: &str = "2026-09-28";
}

/// cg-pcre2's own version (`cg_pcre2_version()`).
pub const CG_PCRE2_VERSION: &str = env!("CARGO_PKG_VERSION");

/// `PCRE2_CONFIG_VERSION`: the tracked release, then cg-pcre2's mark, so it
/// never equals a real libpcre2's string (design 3.2, docs/abi-changes.md
/// ABI-001). The string is fixed and carries no crate version, so it never
/// grows: through 10.47 the manual (pcre2api, PCRE2_CONFIG_VERSION) said
/// `where` "should point to a buffer that is at least 24 code units long",
/// and callers such as exim pass exactly that (#2204).
pub const CONFIG_VERSION: &str = "10.49 2026-09-28 (cg)";

// #2204: with its NUL, the string fits the 24 code units the manuals
// through 10.47 told callers to provide.
const _: () = assert!(CONFIG_VERSION.len() <= 23);

/// `PCRE2_CONFIG_JITTARGET` where the C API maps no native code (another
/// architecture, or without its `jit` feature): JIT is reported available
/// and the normal matcher runs (design 4.7).
pub const JIT_TARGET: &str = "cg-pcre2 (no machine code)";

/// Upstream's build defaults, which cg-pcre2 keeps (design 7). The `hardened`
/// Cargo feature lowers the match-time limits, as upstream's `configure
/// --with-match-limit` and `--with-heap-limit` would; this module is the
/// only place that reads it.
pub mod defaults {
    use vstd::prelude::*;

    verus! {

    /// `MATCH_LIMIT`
    #[cfg(not(feature = "hardened"))]
    pub const MATCH_LIMIT: u32 = 10_000_000;
    /// `MATCH_LIMIT` (the hardened profile)
    #[cfg(feature = "hardened")]
    pub const MATCH_LIMIT: u32 = 1_000_000;
    /// `MATCH_LIMIT_DEPTH`: the match limit, as configure's default, in
    /// both profiles (design 7).
    pub const DEPTH_LIMIT: u32 = MATCH_LIMIT;
    /// `HEAP_LIMIT`, in KiB
    #[cfg(not(feature = "hardened"))]
    pub const HEAP_LIMIT: u32 = 20_000_000;
    /// `HEAP_LIMIT`, in KiB (the hardened profile: 128 MiB)
    #[cfg(feature = "hardened")]
    pub const HEAP_LIMIT: u32 = 131_072;
    /// `PARENS_NEST_LIMIT`
    pub const PARENS_NEST_LIMIT: u32 = 250;
    /// `MAX_VARLOOKBEHIND`
    pub const MAX_VARLOOKBEHIND: u32 = 255;
    /// `NEWLINE_DEFAULT` (`PCRE2_NEWLINE_LF`)
    pub const NEWLINE: u32 = 2;
    /// `PCRE2_BSR_UNICODE`
    pub const BSR: u32 = 1;
    /// `LINK_SIZE`: a compatibility constant, cg-pcre2 has no link offsets.
    pub const LINK_SIZE: u32 = 2;
    /// `TABLES_LENGTH`: the character tables block (lcc, fcc, cbits, ctypes).
    pub const TABLES_LENGTH: u32 = 1088;

    } // verus!
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn config_version_is_not_a_real_pcre2_string() {
        // The literal must track `tracked`, and the "(cg)" suffix keeps it
        // from equalling a real libpcre2's string.
        assert_eq!(
            CONFIG_VERSION,
            format!(
                "{}.{} {} (cg)",
                tracked::MAJOR,
                tracked::MINOR,
                tracked::DATE
            )
        );
        // #2204: at most 24 code units with the NUL.
        assert!(CONFIG_VERSION.len() < 24);
    }
}
