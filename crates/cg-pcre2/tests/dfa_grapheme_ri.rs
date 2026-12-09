//! `pcre2_dfa_match`'s `\X` over a long run of Regional_Indicator
//! characters (#599): a possessive repeat over the run and a search
//! through it take linear time, and give what libpcre2 10.49 gives.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic, clippy::expect_used)]

use std::time::Instant;

use cg_pcre2::dfa::dfa_match;
use cg_pcre2::{CompileOptions, MatchOptions, MatchStatus, Regex};

const UNSET: usize = usize::MAX;

/// Runs `pattern` with `pcre2_dfa_match` over 16,000 U+1F1E6: the status,
/// the first ovector pair and the time taken.
fn time_run(pattern: &[u8]) -> (MatchStatus, [usize; 2], std::time::Duration) {
    let re: Regex<u8> = Regex::new(pattern, &CompileOptions::default()).expect("compile");
    let s = "\u{1F1E6}".repeat(16_000);
    let mut ov = vec![UNSET; 2];
    let mut ws = vec![0i32; 1000];
    let t = Instant::now();
    let r = dfa_match(
        &re,
        s.as_bytes(),
        0,
        &MatchOptions::default(),
        &mut ws,
        &mut ov,
        None,
    )
    .unwrap_or_else(|e| panic!("{e:?}"));
    (r.status, [ov[0], ov[1]], t.elapsed())
}

// The DFA counts the Regional_Indicators before each pair `\X` meets, as
// libpcre2's `extuni` does. Walking back over the whole run each time
// read about n²/2 characters: 16,000 of them took 2.2 s (release, x86_64)
// for a possessive repeat and 3.2 s for an unanchored search, before #599
// kept the run a count read for the rest of the match call. Now they take
// 0.6 ms and 1.2 ms in release, and 9 ms and 19 ms in debug: CI runs
// these in debug, i686 (test32) included, and the ceiling leaves 50 times
// that.
#[test]
fn possessive_repeat_over_a_long_run_is_linear() {
    let (status, ov, took) = time_run(b"(*UTF)\\X*+$");
    assert_eq!(status, MatchStatus::Matched);
    assert_eq!(ov, [0, 64_000]);
    let ceiling_ms = if cfg!(debug_assertions) { 1_000 } else { 50 };
    assert!(
        took.as_millis() < ceiling_ms,
        "took {took:?}, ceiling {ceiling_ms} ms"
    );
}

#[test]
fn unanchored_search_through_a_long_run_is_linear() {
    let (status, _, took) = time_run(b"(*UTF)\\X\\d");
    assert_eq!(status, MatchStatus::NoMatch);
    let ceiling_ms = if cfg!(debug_assertions) { 1_000 } else { 50 };
    assert!(
        took.as_millis() < ceiling_ms,
        "took {took:?}, ceiling {ceiling_ms} ms"
    );
}

/// A subject written one letter per character: `R` U+1F1E6 (a
/// Regional_Indicator), `P` U+0600 (Prepend), `E` U+0301 (Extend), `Z`
/// U+200D (ZWJ), `X` U+1F600 (Extended_Pictographic), anything else
/// itself.
fn subject(spec: &str) -> String {
    spec.chars()
        .map(|c| match c {
            'R' => '\u{1F1E6}',
            'P' => '\u{600}',
            'E' => '\u{301}',
            'Z' => '\u{200D}',
            'X' => '\u{1F600}',
            other => other,
        })
        .collect()
}

// `\X+` from a byte offset finds, in one call, a match ending at each
// cluster boundary: the counts one call keeps, over runs alone, after
// other characters and before them, give the clusters libpcre2 10.49
// finds (`/\X/g,utf` in pcre2test, as tests/grapheme_ri.rs lists them).
// Each row is the clusters, in letters. The DFA counts a run back to the
// subject's start, where `pcre2_match` counts from the start offset's
// lookbehind floor, so the rows from an offset after an odd number of
// Regional_Indicators (4 and 12 in `RRRRR`, which also start a call inside
// a run with no kept run) are libpcre2 10.49's `pcre2_dfa_match` answers
// for this pattern, from a C probe against Wolfi's libpcre2-8-0-10.49-r4,
// not tests/grapheme_ri.rs's `pcre2_match` ones.
#[test]
fn one_call_finds_upstreams_clusters() {
    // (Auto-possessification would make the repeat `\X++`.)
    let re: Regex<u8> =
        Regex::new(b"(*UTF)(*NO_AUTO_POSSESS)\\X+", &CompileOptions::default()).expect("compile");
    let cases: &[(&str, usize, &[&str])] = &[
        ("RRRRR", 0, &["RR", "RR", "R"]),
        ("RRRRRR", 0, &["RR", "RR", "RR"]),
        ("RRRRR", 8, &["RR", "R"]),
        ("RRRRR", 4, &["R", "RR", "R"]),
        ("RRRRR", 12, &["R", "R"]),
        ("aRRR", 0, &["a", "RR", "R"]),
        ("PRRR", 0, &["PRR", "R"]),
        ("RRRERR", 0, &["RR", "R", "E", "RR"]),
        ("RZRRR", 0, &["R", "Z", "RR", "R"]),
        ("XZXRRRa", 0, &["XZX", "RR", "R", "a"]),
        ("RRRRRPRR", 0, &["RR", "RR", "R", "PRR"]),
        ("RERRR", 4, &["E", "RR", "R"]),
        ("PRPRRRR", 0, &["PR", "PRR", "RR"]),
        ("RRaRRR", 0, &["RR", "a", "RR", "R"]),
        ("ERRRE", 0, &["E", "RR", "R", "E"]),
    ];
    for &(spec, start, want) in cases {
        let s = subject(spec);
        let mut ov = vec![UNSET; 40];
        let mut ws = vec![0i32; 1000];
        let r = dfa_match(
            &re,
            s.as_bytes(),
            start,
            &MatchOptions::default(),
            &mut ws,
            &mut ov,
            None,
        )
        .unwrap_or_else(|e| panic!("{spec} from {start}: {e:?}"));
        assert_eq!(r.status, MatchStatus::Matched, "{spec} from {start}");
        // The ends, longest first, as offsets of the expected clusters.
        let mut ends = Vec::new();
        let mut at = start;
        for cluster in want {
            at += subject(cluster).len();
            ends.push(at);
        }
        ends.reverse();
        let got: Vec<usize> = (0..r.count as usize)
            .map(|i| {
                assert_eq!(ov[2 * i], start, "{spec} from {start}");
                ov[2 * i + 1]
            })
            .collect();
        assert_eq!(got, ends, "{spec} from {start}");
    }
}
