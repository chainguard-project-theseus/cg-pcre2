//! Bounded native recursion (verus/theorems/RN1.md): upstream's
//! stack-exhaustion reproducers, compiled and matched by the VM and the
//! DFA on a small thread stack. A stack overflow aborts the whole test
//! binary, so each case passing is the check; the results themselves are
//! whatever the engines say (a match, no match, or a limit's error).
//!
//! The cases are upstream's: CVE-2015-2328, CVE-2015-3217, CVE-2015-8389,
//! CVE-2017-11164, ChangeLog 10.20 items 8 and 20, GitHub issues #258 (DFA
//! recursion) and #558 (`scan_prefix`), and nesting far past the default
//! `parens_nest_limit`, which a compile context may raise to `u32::MAX`.
//!
//! The linear engine's cases (verus/theorems/RN2.md) are CVE-2015-8389's
//! class on its fragment: deep `(?:` nesting, and captures, alternations
//! and sequences nested as deep as it takes them, compiled and matched
//! through regex-automata on [`LINEAR_STACK`].
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic, clippy::expect_used)]

use cg_pcre2::linear::{is_linear, runs_linear};
use cg_pcre2::{CompileOptions, MatchLimits, MatchOptions, MatchState, MatchStatus, Regex};

/// The thread stack each case runs on: an eighth of a typical secondary
/// thread's 2 MiB. Every case fits in half of it in a debug build, whose
/// frames are the largest (and in a quarter in release); at 64 KiB a debug
/// build overflows.
const STACK: usize = 256 * 1024;

/// Compiles `pattern` with the nesting limit raised to `u32::MAX` and runs
/// it on `subject` through the VM and the DFA, on a [`STACK`]-byte thread.
fn run(pattern: String, subject: Vec<u8>) {
    let name = pattern.chars().take(40).collect::<String>();
    let worker = std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let co = CompileOptions {
                parens_nest_limit: u32::MAX,
                ..CompileOptions::default()
            };
            // Every case compiles, so the matchers' half runs too.
            let re = Regex::new(pattern.as_bytes(), &co).unwrap_or_else(|e| panic!("{e:?}"));
            // A lower match limit keeps the catastrophic cases short.
            let mo = MatchOptions {
                options: 0,
                limits: MatchLimits {
                    match_limit: 200_000,
                    ..MatchLimits::default()
                },
            };
            let mut ov = vec![0usize; 2 * 16];
            let mut state = MatchState::new();
            let _ = re.match_at(&subject, 0, &mo, &mut state, &mut ov);
            let mut ws = vec![0i32; 20_000];
            let _ = cg_pcre2::dfa::dfa_match(&re, &subject, 0, &mo, &mut ws, &mut ov, None);
        })
        .expect("spawns");
    assert!(worker.join().is_ok(), "{name}: panicked");
}

#[test]
fn upstream_reproducers_fit_a_small_stack() {
    run("((?(R)a|(?1)))+".into(), vec![b'a'; 20_000]);
    run("^(?:(?:a?)*)*$".into(), vec![b'a'; 5_000]);
    run("(?:|a|){100}x".into(), b"aaaa".to_vec());
    run("(?:(a)|b)+".into(), vec![b'a'; 200_000]);
    run("Z*(|d*){216}".into(), b"Zd".to_vec());
    run("((?2){73}(?2))((?1))".into(), b"a".to_vec());
    run(
        ".([A-Za-z](?0)wyer|(?i)i{0,6}(\\C))++[^z]{0,}".into(),
        b"abcdefghijklmnopqrstuvwxyz".repeat(100),
    );
    run("X?(R||){3335}".into(), b"XRRR".to_vec());
    run("(a(?1)?)".into(), vec![b'a'; 50_000]);
}

#[test]
fn deep_nesting_fits_a_small_stack() {
    let depth = 50_000;
    let open = |s: &str| s.repeat(depth);
    run(format!("{}a{}", open("("), open(")")), b"a".to_vec());
    run(
        format!("{}a{}", open("(?:"), open("){2}")),
        b"aaaa".to_vec(),
    );
    run(format!("{}a{}", open("(?="), open(")")), b"a".to_vec());
    // 50,000 nested lookbehinds are refused at compile time ("lookbehind
    // assertion is too complicated", error 135), so 2,000.
    run(
        format!("{}a{}", "(?<=".repeat(2_000), ")".repeat(2_000)),
        b"a".to_vec(),
    );
    run(format!("{}a{}", open("(?:b|"), open(")")), b"a".to_vec());
    run(format!("[{}a{}]", open("["), open("]")), b"a".to_vec());
    run(format!("{}a{}", open("(?>"), open(")")), b"a".to_vec());
}

/// The thread stack the linear engine's cases run on: a quarter of a
/// typical secondary thread's 2 MiB. Measured on x86-64 (2026-11): every
/// case fits in 448 KiB in a debug build (not in 416 KiB) and in 128 KiB
/// in release (not in 96 KiB).
const LINEAR_STACK: usize = 512 * 1024;

/// Compiles `pattern`, checks that its match runs on the linear engine,
/// and matches it against `subject` on a [`LINEAR_STACK`]-byte thread:
/// the first linear match lowers the pattern to an `Hir` and builds
/// regex-automata's engines from it.
fn run_linear(pattern: String, subject: Vec<u8>) {
    let name = pattern.chars().take(40).collect::<String>();
    let worker = std::thread::Builder::new()
        .stack_size(LINEAR_STACK)
        .spawn(move || {
            let co = CompileOptions {
                parens_nest_limit: u32::MAX,
                ..CompileOptions::default()
            };
            let re = Regex::new(pattern.as_bytes(), &co).unwrap_or_else(|e| panic!("{e:?}"));
            let mo = MatchOptions::default();
            assert!(runs_linear(&re, &mo), "not linear");
            let mut ov = vec![0usize; 2 * 128];
            let mut state = MatchState::new();
            let m = re
                .match_at(&subject, 0, &mo, &mut state, &mut ov)
                .unwrap_or_else(|e| panic!("{e:?}"));
            assert!(m.status == MatchStatus::Matched, "no match");
        })
        .expect("spawns");
    assert!(worker.join().is_ok(), "{name}: panicked");
}

/// A pattern around a pattern.
type Wrap = fn(&str) -> String;

/// The deepest `finish(wrap(..wrap(base)))` the linear engine takes, and
/// its number of `wrap`s: one more goes to the VM (the lowering's
/// `MAX_DEPTH`).
fn deepest_linear(
    base: &str,
    wrap: impl Fn(&str) -> String,
    finish: impl Fn(&str) -> String,
) -> (usize, String) {
    let co = CompileOptions::default();
    let linear = |p: &str| {
        is_linear(&Regex::new(finish(p).as_bytes(), &co).unwrap_or_else(|e| panic!("{e:?}")))
    };
    let mut inner = base.to_string();
    assert!(linear(&inner), "{base}: not linear");
    let mut depth = 0;
    loop {
        let deeper = wrap(&inner);
        if !linear(&deeper) {
            return (depth, finish(&inner));
        }
        inner = deeper;
        depth += 1;
        assert!(
            depth < 1_000,
            "the linear engine's depth limit did not hold"
        );
    }
}

#[test]
fn linear_nesting_fits_a_small_stack() {
    // Non-capturing groups add no level: 50,000 of them lower.
    let open = "(?:".repeat(50_000);
    let close = ")".repeat(50_000);
    run_linear(format!("{open}a{close}"), b"a".to_vec());
    run_linear(format!("{open}b|a{close}"), b"a".to_vec());

    // As deep as the linear engine takes each construct. Every pattern
    // matches the subject: the prefixed alternations' `\S+` need a unit
    // per level before the `a`.
    let subject = [vec![b'x'; 100], b"a".to_vec()].concat();
    let plain = |p: &str| p.to_string();
    let wraps: [(&str, &str, Wrap, Wrap); 5] = [
        ("captures", "a", |p| format!("({p})"), plain),
        ("alternations", "a", |p| format!("(?:b|{p})"), plain),
        ("sequences", "a", |p| format!("(?:b?{p})"), plain),
        // A common prefix that can match in more than one way (#314).
        (
            "prefixed alternations",
            "a",
            |p| format!("(?:\\S+b|\\S+{p})"),
            plain,
        ),
        // A nullable loop split around its sequence (`decompose`).
        (
            "nullable loop",
            "a?",
            |p| format!("(?:b?{p})"),
            |p| format!("(?:{p})*"),
        ),
    ];
    for (what, base, wrap, finish) in wraps {
        let (depth, pattern) = deepest_linear(base, wrap, finish);
        assert!(depth >= 2, "{what}: only {depth} levels lower");
        run_linear(pattern, subject.clone());
    }
}
