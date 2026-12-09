//! `\X` over runs of Regional_Indicator characters (#445): the clusters
//! libpcre2 10.49 finds, and a repeat over a long run and a search through
//! one in linear time.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic, clippy::expect_used)]

use std::time::Instant;

use cg_pcre2::{CompileOptions, MatchOptions, MatchState, MatchStatus, Regex};

const UNSET: usize = usize::MAX;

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

/// The clusters `\X` matches from byte offset `start` on, one after
/// another, each in [`subject`]'s letters.
fn clusters(re: &Regex, spec: &str, start: usize) -> Vec<String> {
    let s = subject(spec);
    let letters: Vec<char> = spec.chars().collect();
    // The byte offset where each letter's character starts.
    let mut starts = Vec::with_capacity(letters.len() + 1);
    let mut at = 0;
    for c in s.chars() {
        starts.push(at);
        at += c.len_utf8();
    }
    starts.push(at);
    let mut ov = vec![UNSET; 2];
    let mut st = MatchState::new();
    let mut out = Vec::new();
    let mut at = start;
    while at < s.len() {
        let r = re
            .match_at(s.as_bytes(), at, &MatchOptions::default(), &mut st, &mut ov)
            .unwrap_or_else(|e| panic!("{spec} at {at}: {e:?}"));
        assert_eq!(r.status, MatchStatus::Matched, "{spec} at {at}");
        let from = starts
            .iter()
            .position(|&b| b == ov[0])
            .expect("a character start");
        let to = starts
            .iter()
            .position(|&b| b == ov[1])
            .expect("a character start");
        out.push(letters[from..to].iter().collect());
        at = ov[1];
    }
    out
}

// Each row is what pcre2test (libpcre2 10.49) prints for `/\X/g,utf` on
// the subject from the byte offset: runs of odd and even length, alone,
// after Prepend, Extend, ZWJ and Extended_Pictographic characters, and
// started inside a run.
#[test]
fn clusters_match_upstream() {
    let re = Regex::new(b"(*UTF)\\X", &CompileOptions::default()).expect("compile");
    let cases: &[(&str, usize, &[&str])] = &[
        ("RRRRR", 0, &["RR", "RR", "R"]),
        ("RRRRRR", 0, &["RR", "RR", "RR"]),
        ("RRRRR", 4, &["RR", "RR"]),
        ("RRRRR", 8, &["RR", "R"]),
        ("aRRR", 0, &["a", "RR", "R"]),
        ("PRRR", 0, &["PRR", "R"]),
        ("RRRERR", 0, &["RR", "R", "E", "RR"]),
        ("RZRRR", 0, &["R", "Z", "RR", "R"]),
        ("XZXRRRa", 0, &["XZX", "RR", "R", "a"]),
        ("RRRRRPRR", 0, &["RR", "RR", "R", "PRR"]),
        ("RERRR", 4, &["E", "RR", "R"]),
        ("PRPRRRR", 0, &["PR", "PRR", "RR"]),
        ("RRRRRRR", 12, &["RR", "RR"]),
        ("RRaRRR", 0, &["RR", "a", "RR", "R"]),
        ("ERRRE", 0, &["E", "RR", "R", "E"]),
    ];
    for &(spec, start, want) in cases {
        assert_eq!(clusters(&re, spec, start), want, "{spec} from {start}");
    }
}

// A possessive `\X` repeat over 16,000 Regional_Indicators reads each
// character a bounded number of times: libpcre2 recounts the run before
// every pair (0.64 s here), and so did cg-pcre2 (8.5 s, #445).
#[test]
fn long_run_is_linear() {
    let re = Regex::new(b"(*UTF)^\\X*+$", &CompileOptions::default()).expect("compile");
    let s = "\u{1F1E6}".repeat(16_000);
    let mut ov = vec![UNSET; 2];
    let mut st = MatchState::new();
    let mut options = MatchOptions::default();
    options.limits.match_limit = 10;
    let t = Instant::now();
    let r = re
        .match_at(s.as_bytes(), 0, &options, &mut st, &mut ov)
        .unwrap_or_else(|e| panic!("{e:?}"));
    let took = t.elapsed();
    assert_eq!(r.status, MatchStatus::Matched);
    assert_eq!(ov, [0, s.len()]);
    // CI runs this in debug, i686 (test32) included. A debug build on an
    // M-series host takes 14 to 15 ms, under a load of 20: the ceiling
    // leaves 65 times that for a slower or busier runner. The quadratic
    // walk took 3.5 s in release.
    let ceiling_ms = if cfg!(debug_assertions) { 1_000 } else { 50 };
    assert!(
        took.as_millis() < ceiling_ms,
        "took {took:?}, ceiling {ceiling_ms} ms"
    );
}

// An unanchored search that tries every start inside a run of 16,000
// Regional_Indicators: each attempt counts the run before each of its
// pairs, which recounted the whole run per start (#445). The run a count
// read carries across the attempts of a match call, so a walk from
// anywhere in it, above or below the last one, stops at once. One `\X`
// walks from the same place each attempt; two and three walk from below
// where the last attempt's final walk began.
#[test]
fn unanchored_search_is_linear() {
    let s = "\u{1F1E6}".repeat(16_000);
    for pattern in [&b"(*UTF)\\X\\d"[..], b"(*UTF)\\X\\X\\d", b"(*UTF)\\X{3}\\d"] {
        let re = Regex::new(pattern, &CompileOptions::default()).expect("compile");
        let mut ov = vec![UNSET; 2];
        let mut st = MatchState::new();
        let mut options = MatchOptions::default();
        options.limits.match_limit = 10;
        let t = Instant::now();
        let r = re
            .match_at(s.as_bytes(), 0, &options, &mut st, &mut ov)
            .unwrap_or_else(|e| panic!("{e:?}"));
        let took = t.elapsed();
        let name = String::from_utf8_lossy(pattern);
        assert_eq!(r.status, MatchStatus::NoMatch, "{name}");
        // CI runs this in debug, i686 (test32) included. A debug build on an
        // M-series host, under a load of 20, takes 36 to 53 ms for `\X\d`,
        // 50 to 55 ms for `\X\X\d` and 92 to 104 ms for `\X{3}\d`: ten times
        // under the ceiling at the least. Recounting took 2.4 to 3.7 s each in
        // release.
        let ceiling_ms = if cfg!(debug_assertions) { 1_000 } else { 50 };
        assert!(
            took.as_millis() < ceiling_ms,
            "{name} took {took:?}, ceiling {ceiling_ms} ms"
        );
    }
}

// The count a match call keeps is its own: reusing the state for the next
// call, on another subject of the same length (`X` and `R` are both
// four bytes) or from another start, gives
// what a fresh state gives, the inspected range and partial results
// included.
#[test]
fn counts_do_not_cross_match_calls() {
    let patterns: &[&[u8]] = &[
        b"(*UTF)\\X\\d",
        b"(*UTF)\\X\\X\\d",
        b"(*UTF)\\X*+\\d",
        b"(*UTF)(\\X+)(*scan_substring:(1)\\X\\X$)",
    ];
    let specs = [
        "RRRR", "XRRR", "RRRR", "RXRR", "RRRR", "RRXR", "RRRR", "RRRX", "aRRR", "RRRa", "RaRR",
        "RRaR", "ERRR", "RRRE", "PRRRR", "RRRRP", "RRRR1", "aRRR1",
    ];
    let modes = [
        0,
        cg_pcre2::options::PARTIAL_SOFT,
        cg_pcre2::options::PARTIAL_HARD,
    ];
    let mut shared = MatchState::new();
    let mut checked = 0usize;
    for p in patterns {
        let re = Regex::new(p, &CompileOptions::default()).expect("compile");
        for spec in specs {
            let s = subject(spec);
            for start in (0..=s.len()).filter(|&i| s.is_char_boundary(i)) {
                for options in modes {
                    let mo = MatchOptions {
                        options,
                        ..MatchOptions::default()
                    };
                    let run = |st: &mut MatchState| {
                        let mut ov = vec![UNSET; 4];
                        let r = re
                            .match_at(s.as_bytes(), start, &mo, st, &mut ov)
                            .map(|o| (o.status, o.leftchar, o.rightchar))
                            .map_err(|e| e.code);
                        (r, ov)
                    };
                    let a = run(&mut shared);
                    let b = run(&mut MatchState::new());
                    assert_eq!(
                        a,
                        b,
                        "{} on {spec} from {start}, options {options:#x}",
                        String::from_utf8_lossy(p)
                    );
                    checked += 1;
                }
            }
        }
    }
    assert!(checked > 500, "{checked}");
}

// The case a count kept from the last call would get wrong: on `RRRR` the
// `\X` at byte 8 counts two Regional_Indicators before it, and on `XRRR`
// one, so there the pair does not join (pcre2test: a partial match, then
// no match).
#[test]
fn a_new_call_counts_again() {
    let re = Regex::new(b"(*UTF)^.{2}\\X\\d", &CompileOptions::default()).expect("compile");
    let mo = MatchOptions {
        options: cg_pcre2::options::PARTIAL_HARD,
        ..MatchOptions::default()
    };
    let mut st = MatchState::new();
    let mut ov = vec![UNSET; 2];
    for (spec, want) in [
        ("RRRR", MatchStatus::Partial),
        ("XRRR", MatchStatus::NoMatch),
    ] {
        let s = subject(spec);
        let r = re
            .match_at(s.as_bytes(), 0, &mo, &mut st, &mut ov)
            .unwrap_or_else(|e| panic!("{spec}: {e:?}"));
        assert_eq!(r.status, want, "{spec}");
    }
}

// The Regional_Indicator count reads back without recording, as
// libpcre2's `extuni` does (#600), whether it walks or takes a count an
// earlier attempt kept. `\X\d` on `RRRR` under PARTIAL_HARD ends in the
// attempt at byte 8, whose pair at 8 stops at the count the attempt at 4
// took (a walk down to byte 0). libpcre2 10.49 gives leftchar 8: no text
// before the partial match.
#[test]
fn the_count_leaves_the_inspected_start_alone() {
    let re = Regex::new(b"(*UTF)\\X\\d", &CompileOptions::default()).expect("compile");
    let mo = MatchOptions {
        options: cg_pcre2::options::PARTIAL_HARD,
        ..MatchOptions::default()
    };
    let s = subject("RRRR");
    let mut ov = vec![UNSET; 2];
    let r = re
        .match_at(s.as_bytes(), 0, &mo, &mut MatchState::new(), &mut ov)
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(
        (r.status, r.leftchar, r.rightchar, ov.as_slice()),
        (MatchStatus::Partial, 8, 16, [8, 16].as_slice())
    );
}

// The walk itself records nothing either. From start offset 8 with a
// fresh state no count is kept, and the first attempt, at 8, walks the
// run back to the floor. The lookbehind, in a branch that fails at its
// `z` before it reads anything, only puts that floor two characters back,
// at byte 0 (libpcre2's check_subject). The two Regional_Indicators before
// 8 make 8 start a pair, so `\X` takes 8..16 and `\d` ends partial.
// libpcre2 10.49's walk records nothing, so its leftchar is 8; on main
// ca8520bc, where the walk read through `char_before`, it is 0. (With
// `(*UTF)\X\d` alone the floor is the start offset, so a walk from 8
// reads nothing before 8 and cannot tell the two apart.)
#[test]
fn the_walk_leaves_the_inspected_start_alone() {
    let re = Regex::new(b"(*UTF)(?:z(?<=xx)|\\X\\d)", &CompileOptions::default()).expect("compile");
    let mo = MatchOptions {
        options: cg_pcre2::options::PARTIAL_HARD,
        ..MatchOptions::default()
    };
    let s = subject("RRRR");
    let mut ov = vec![UNSET; 2];
    let r = re
        .match_at(s.as_bytes(), 8, &mo, &mut MatchState::new(), &mut ov)
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(
        (r.status, r.leftchar, r.rightchar, ov.as_slice()),
        (MatchStatus::Partial, 8, 16, [8, 16].as_slice())
    );
}
