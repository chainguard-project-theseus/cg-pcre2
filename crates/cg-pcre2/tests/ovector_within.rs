//! Ovector sanity (verus/theorems/OV1.md): every pair a match writes is
//! unset or inside the subject, through the linear engine, the VM and the
//! DFA, and pair 0's start may exceed its end only by `\K` in a
//! lookaround, as upstream allows.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic, clippy::expect_used)]

use cg_pcre2::options::{CG_PCRE2_EXTRA_NO_LINEAR, EXTRA_ALLOW_LOOKAROUND_BSK, UNSET};
use cg_pcre2::{CompileOptions, MatchOptions, MatchState, MatchStatus, Regex, codes};

const SENTINEL: usize = 0xdead;

fn compile(pattern: &str, extra: u32) -> Regex {
    let co = CompileOptions {
        extra_options: extra,
        ..CompileOptions::default()
    };
    Regex::new(pattern.as_bytes(), &co).unwrap_or_else(|e| panic!("{pattern:?}: {e:?}"))
}

/// Each pair of `ov` the match changed is unset or inside `len`.
fn assert_within(name: &str, ov: &[usize], len: usize) {
    for pair in ov.as_chunks::<2>().0 {
        if *pair == [SENTINEL, SENTINEL] {
            continue;
        }
        let unset = *pair == [UNSET, UNSET];
        assert!(
            unset || (pair[0] <= len && pair[1] <= len),
            "{name}: pair {pair:?}, subject {len}"
        );
    }
}

#[test]
fn every_pair_written_is_unset_or_inside_the_subject() {
    let subjects: [&[u8]; 4] = [b"", b"abcabc", b"xaab\nab", b"aaaaaaaaaaaaaaaaaaab"];
    for pattern in [
        "a",
        "(a)|(b)",
        "(a+)(b)?",
        "(?<=a)(b)",
        "(a)(?=(b))",
        "(?:(a)|b)*c",
        "(a)\\1",
        "^(.*)$",
        "(?m)^(a)",
        "(a)?(b)?(c)?",
        "(?|(a)|(b))",
        "x\\K(a+)",
    ] {
        for extra in [0, CG_PCRE2_EXTRA_NO_LINEAR] {
            let re = compile(pattern, extra);
            for subject in subjects {
                let mut ov = [SENTINEL; 12];
                let mut st = MatchState::new();
                let r = re.match_at(subject, 0, &MatchOptions::default(), &mut st, &mut ov);
                // A refusal would leave the sentinel and pass the bound below.
                assert!(
                    !matches!(r, Err(e) if e.code == codes::ERROR_INTERNAL),
                    "{pattern:?}: {r:?}"
                );
                assert_within(pattern, &ov, subject.len());
                let mut ov = [SENTINEL; 12];
                let mut ws = vec![0i32; 1000];
                let r = cg_pcre2::dfa::dfa_match(
                    &re,
                    subject,
                    0,
                    &MatchOptions::default(),
                    &mut ws,
                    &mut ov,
                    None,
                );
                // (A `DFA_UBACK` for a backreference is the DFA's refusal, not OV1's.)
                assert!(
                    !matches!(r, Err(e) if e.code == codes::ERROR_INTERNAL),
                    "{pattern:?}: {r:?}"
                );
                assert_within(pattern, &ov, subject.len());
            }
        }
    }
}

// `\K` in a lookahead sets the match's start after its end: upstream's
// /(?=ab\K)/ with PCRE2_EXTRA_ALLOW_LOOKAROUND_BSK matches "abcd" with
// ovector [2, 0], "Start of matched string is beyond its end"
// (testinput2 line 4078, testoutput2 line 13858). OV1 bounds both offsets by the subject and
// claims no order between them.
#[test]
fn bsk_in_a_lookahead_puts_the_start_after_the_end() {
    let re = compile("(?=ab\\K)", EXTRA_ALLOW_LOOKAROUND_BSK);
    let mut ov = [SENTINEL; 2];
    let mut st = MatchState::new();
    let out = re
        .match_at(b"abcd", 0, &MatchOptions::default(), &mut st, &mut ov)
        .expect("matches");
    assert_eq!(out.status, MatchStatus::Matched);
    assert_eq!(ov, [2, 0]);
    assert_within("(?=ab\\K)", &ov, 4);
}
