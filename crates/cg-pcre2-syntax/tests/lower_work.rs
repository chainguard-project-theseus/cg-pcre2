//! Lowering's work bound (PW6, verus/theorems/PW6.md): large patterns of
//! every shape lowering walks (long sequences and alternations,
//! conditional groups, `(?|` groups, option settings, recursion
//! conditions, group lists, named references to duplicated names) lower
//! within a time bound, as the proved bound says they do.
//!
//! The bounds are generous, for a debug build on a loaded machine; each
//! pattern lowers in milliseconds in a release build.
#![allow(clippy::unwrap_used, clippy::panic)]

use std::time::{Duration, Instant};

use cg_pcre2_syntax::ir::{LowerOptions, lower};
use cg_pcre2_syntax::parse::{ParseOptions, parse};

/// Parses and lowers `pattern`, which must compile, and returns the time
/// lowering took.
fn lower_time(pattern: &[u8]) -> Duration {
    let ast = parse(pattern, &ParseOptions::default()).unwrap();
    let start = Instant::now();
    let ir = lower(&ast, &LowerOptions::new(pattern));
    let took = start.elapsed();
    assert!(ir.is_ok(), "{:?}", ir.err());
    took
}

/// `item` `n` times, joined by `sep`, between `open` and `close`.
fn repeated(open: &str, item: &str, sep: &str, close: &str, n: usize) -> Vec<u8> {
    let mut p = String::from(open);
    for i in 0..n {
        if i > 0 {
            p.push_str(sep);
        }
        p.push_str(item);
    }
    p.push_str(close);
    p.into_bytes()
}

const LIMIT: Duration = Duration::from_secs(10);

#[test]
fn large_patterns_lower_in_bounded_time() {
    let cases: Vec<(&str, Vec<u8>)> = vec![
        // A long sequence and a wide alternation: the walk's pushes and
        // the builder's reads of the items.
        ("sequence", repeated("", "a", "", "", 100_000)),
        ("alternation", repeated("", "ab", "|", "", 50_000)),
        // Capturing groups in a `(?|` group, numbered per branch.
        ("branch reset", repeated("(?|", "(a)(b)", "|", ")", 20_000)),
        // Conditional groups, each with its condition's scan.
        ("conditions", repeated("(a)", "(?(1)b|c)", "", "", 20_000)),
        (
            "recursion conditions",
            repeated("(a)", "(?(R1)b|c)", "", "", 20_000),
        ),
        // Option settings, each read for a `J`.
        ("settings", repeated("", "(?i)a(?-i)b", "", "", 20_000)),
        // Scan-substring and recursion return lists (#1397).
        ("scan list", repeated("(a)(*scs:(", "1", ",", ")a)", 50_000)),
        ("return list", repeated("(a)(?1(", "1", ",", "))", 50_000)),
        // Many references to one of a few duplicated names.
        (
            "duplicate names",
            [
                repeated("(?J)", "(?<n>a)", "", "", 50),
                repeated("", "\\k<n>", "", "", 5_000),
            ]
            .concat(),
        ),
    ];
    for (name, pattern) in &cases {
        let took = lower_time(pattern);
        assert!(
            took < LIMIT,
            "{name}: lowering {} code units took {took:?}",
            pattern.len()
        );
    }
}
