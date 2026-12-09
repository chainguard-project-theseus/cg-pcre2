//! `\b` and `\B` where `\C` would leave the match inside a UTF character
//! (#788). In UTF-8 and UTF-16 mode `\C` does not compile (ABI-031), so no
//! match position inside a character is reachable on a valid subject, and
//! the patterns #788 checked are refused there. A UTF-32 unit is a whole
//! character, so they compile in the 32-bit library, and outside UTF mode
//! `\C` is one code unit.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic)]

use cg_pcre2::codes;
use cg_pcre2::options::UTF;
use cg_pcre2::vm::CodeUnit;
use cg_pcre2::{CompileOptions, Regex};

/// #788's patterns.
const PATTERNS: [&str; 9] = [
    r"^\C\b",
    r"^\C\B",
    r"^\C\C\b",
    r"^\C\C\B",
    r"^\C\C\C\b",
    r"^\C\C\C\B",
    r"A\C\b",
    r"A\C\B",
    r"\BC\C\b",
];

/// The compile error code of `pattern` at `U`'s width, or `None`.
fn error<U: CodeUnit>(pattern: &str, options: u32) -> Option<i32> {
    let units: Vec<U> = pattern
        .chars()
        .map(|c| U::from_value(u32::from(c)).unwrap_or_else(|| panic!("{c:?}")))
        .collect();
    Regex::new(&units, &CompileOptions::with_options(options))
        .err()
        .map(|e| e.code)
}

#[test]
fn split_boundary_patterns_are_refused_in_utf8_and_utf16_mode() {
    let refused = Some(codes::ERROR_BACKSLASH_C_LIBRARY_DISABLED);
    for p in PATTERNS {
        assert_eq!(error::<u8>(p, UTF), refused, "8: {p}");
        assert_eq!(error::<u16>(p, UTF), refused, "16: {p}");
        assert_eq!(error::<u32>(p, UTF), None, "32: {p}");
        assert_eq!(error::<u8>(p, 0), None, "8, no UTF: {p}");
    }
}
