//! A Rust-side runner for upstream PCRE2 10.49's `testinputN` files
//! (`architecture.md` 4.1, design 8).
//!
//! It reads the subset of pcre2test's input format that match results need
//! (patterns and their modifiers, subject lines with escapes and
//! modifiers), takes each line's expected results from `testoutputN`, and
//! runs the cases against the safe [`cg_pcre2::Regex`] API without the C
//! layer. It is a convenience for fast `cargo test` iteration: the
//! pcre2test route (`ci/conformance.sh testdata`) is the source of truth.
//!
//! Cases that need what the runner does not model (substitution, callouts,
//! DFA matching, copy/get, POSIX, JIT controls, locale tables, ...) are
//! skipped with a reason. So are items pcre2test itself rejected with a
//! `** ` line.
#![forbid(unsafe_code)]

mod modifiers;
mod parse;
mod run;
mod subject;
pub mod vm;

pub use modifiers::{Modifier, parse_modifiers};
pub use parse::{Block, CompileExpect, ParseError, Subject, TestFile, parse};
pub use run::{COMPILE_BITS, Case, EXTRA_BITS, MATCH_BITS, Outcome, Report, bit, run};
pub use subject::{Encoding, Piece, SubjectLine, parse_subject, utf8_values};

/// The vendored upstream testdata directory.
pub const TESTDATA: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests/upstream/testdata");

/// Reads and parses `testinputN` against `testoutputN` from [`TESTDATA`].
pub fn load(n: u32) -> std::io::Result<TestFile> {
    let input = std::fs::read(format!("{TESTDATA}/testinput{n}"))?;
    let output = std::fs::read(format!("{TESTDATA}/testoutput{n}"))?;
    Ok(parse(&format!("testinput{n}"), &input, &output))
}
