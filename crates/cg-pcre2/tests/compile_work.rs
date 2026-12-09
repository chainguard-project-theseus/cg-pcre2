//! The compiler's work bound (PW7, verus/theorems/PW7.md): large patterns
//! of every shape the compiler's work stack and loops handle (sequences
//! and literal runs, alternations, groups and captures nested deep,
//! repeats, classes, lookarounds and per-branch lookbehinds,
//! conditionals, recursions, back references, verbs and their names,
//! callouts and their text, `(*THEN)` alternations) compile within a time
//! bound, as the proved bound says they do. Patterns of CVE-2015-8391's
//! class (POSIX classes in nested lookaheads) are among them.
//!
//! The bounds are generous, for a debug build on a loaded machine; each
//! pattern compiles in milliseconds in a release build.
#![allow(clippy::unwrap_used, clippy::panic)]

use std::time::{Duration, Instant};

use cg_pcre2::compile::{self, Settings};
use cg_pcre2_syntax::ir::{LowerOptions, lower};
use cg_pcre2_syntax::parse::{ParseOptions, parse};

/// Parses and lowers `pattern`, which must compile, and returns the time
/// the compiler took.
fn compile_time(pattern: &[u8]) -> Duration {
    let opts = ParseOptions {
        parens_nest_limit: 100_000,
        ..ParseOptions::default()
    };
    let ast = parse(pattern, &opts).unwrap();
    let ir = lower(&ast, &LowerOptions::new(pattern)).unwrap();
    let start = Instant::now();
    let prog = compile::compile::<u8>(&ir, &Settings::default());
    let took = start.elapsed();
    assert!(prog.is_ok(), "{:?}", prog.err());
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

/// `inner` inside `open` and `close` `d` times.
fn nested(open: &str, inner: &str, close: &str, d: usize) -> Vec<u8> {
    [open.repeat(d), inner.to_string(), close.repeat(d)]
        .concat()
        .into_bytes()
}

/// A class of 127 ranges, every other code unit below 255.
fn many_ranges() -> String {
    let mut p = String::from("[");
    for c in (1..255).step_by(2) {
        p.push_str(&format!("\\x{{{c:x}}}"));
    }
    p.push(']');
    p
}

const LIMIT: Duration = Duration::from_secs(10);

#[test]
fn large_patterns_compile_in_bounded_time() {
    let cases: Vec<(&str, Vec<u8>)> = vec![
        // A literal run and a sequence of items: the sequence's scan.
        ("literal run", repeated("", "a", "", "", 100_000)),
        ("sequence", repeated("", "a\\d", "", "", 50_000)),
        // A wide alternation: its exit jumps, patched at its end.
        ("alternation", repeated("", "ab", "|", "", 50_000)),
        // Groups and captures nested deep, and many captures.
        ("nested groups", nested("(?:", "a", ")", 10_000)),
        ("nested captures", nested("(", "a", ")", 5_000)),
        ("captures", repeated("", "(a)", "", "", 20_000)),
        // Repeats of every kind, and classes with many ranges.
        (
            "repeats",
            repeated("", "(?:ab){2,5}a*b+?c?", "", "", 10_000),
        ),
        ("classes", repeated("", "[a-z\\d_]", "", "", 20_000)),
        ("many ranges", repeated("", &many_ranges(), "", "", 1_000)),
        // Lookarounds, and lookbehinds compiled per branch.
        ("lookaheads", repeated("", "(?=a)(?!b)", "", "", 20_000)),
        (
            "per-branch lookbehind",
            repeated("(?<=", "a|bc", "|", ")", 500),
        ),
        // CVE-2015-8391's class: POSIX classes in nested lookaheads.
        (
            "posix classes in lookaheads",
            nested("(?=[[:alpha:][:digit:]]", "a", ")", 2_000),
        ),
        // Conditionals of every condition.
        ("conditions", repeated("(a)", "(?(1)b|c)", "", "", 20_000)),
        (
            "assertion conditions",
            repeated("", "(?(?=a)b|c)", "", "", 20_000),
        ),
        ("define", repeated("", "(?(DEFINE)(a))", "", "", 5_000)),
        // Recursions (the calls patched at the end) and references.
        ("recursions", repeated("(a)", "(?1)", "", "", 20_000)),
        ("references", repeated("(a)", "\\1", "", "", 20_000)),
        // Verbs and their names, callouts and their text.
        ("verbs", repeated("", "(*MARK:abc)(*PRUNE)", "", "", 10_000)),
        ("then", repeated("", "(?:a(*THEN)b|c)", "", "", 10_000)),
        ("callout text", repeated("(?C\"", "x", "", "\")", 50_000)),
        ("callouts", repeated("", "(?C1)", "", "", 20_000)),
        // Atomic groups, script runs and scan substrings.
        ("atomics", repeated("", "(?>a|b)", "", "", 20_000)),
        ("script runs", repeated("", "(*sr:a)", "", "", 10_000)),
        (
            "scan substrings",
            repeated("(a)", "(*scs:(1)a)", "", "", 10_000),
        ),
    ];
    for (name, pattern) in &cases {
        let took = compile_time(pattern);
        assert!(
            took < LIMIT,
            "{name}: compiling {} code units took {took:?}",
            pattern.len()
        );
    }
}

/// `\K` asks whether an assertion is open from a count kept with the
/// open-group list, not a walk of it (#1406): `d` copies of `\K` nested
/// `d` captures deep compile in time linear in `d`. The walk took
/// O(d^2), 417 ms in a release build at `d = 40000`, several seconds
/// in a debug one.
#[test]
fn backslash_k_nested_deep_is_linear() {
    let d = 40_000;
    let pattern = nested("(", &"\\K".repeat(d), ")", d);
    let took = compile_time(&pattern);
    assert!(
        took < Duration::from_secs(2),
        "\\K nested {d} deep, {d} times: compiling took {took:?}"
    );
}
