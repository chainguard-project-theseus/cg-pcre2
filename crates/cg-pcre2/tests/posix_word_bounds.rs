//! Quantified `[[:<:]]` and `[[:>:]]` (#278). Upstream rewrites them as
//! `\b(?=\w)` and `\b(?<=\w)`, and a quantifier after one repeats the
//! lookaround only: the `\b` stays. That holds for matching and for the
//! lookbehind length check. The expected results are PCRE2 10.49's
//! (pcre2test).
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic)]

use cg_pcre2::codes;
use cg_pcre2::dfa::DfaPattern;
use cg_pcre2::{CompileOptions, MatchError, MatchOptions, MatchState, MatchStatus, Regex};

fn compile(pattern: &[u8]) -> Regex {
    Regex::new(pattern, &CompileOptions::with_options(0))
        .unwrap_or_else(|e| panic!("{:?}: {e:?}", String::from_utf8_lossy(pattern)))
}

/// Pair 0 of the first match from 0, or `None` for no match.
fn first(re: &Regex, subject: &[u8]) -> Option<(usize, usize)> {
    let mut ov = [7usize; 2];
    let mut st = MatchState::new();
    match re.match_at(subject, 0, &MatchOptions::with_options(0), &mut st, &mut ov) {
        Ok(out) => match out.status {
            MatchStatus::Matched => Some((ov[0], ov[1])),
            MatchStatus::NoMatch => None,
            MatchStatus::Partial => panic!("partial"),
        },
        Err(MatchError { code, offset }) => panic!("error {code} at {offset}"),
    }
}

/// A pattern, a subject and pair 0 of the first match.
type Case = (&'static [u8], &'static [u8], Option<(usize, usize)>);

#[test]
fn quantifier_repeats_the_lookaround_only() {
    let cases: &[Case] = &[
        // The \b of [[:>:]]* is not optional: no boundary in "".
        (b"[[:>:]]*", b"", None),
        (b"[[:>:]]*", b"ab", Some((0, 0))),
        (b"[[:>:]]*", b"--", None),
        (b"(*plb:[[:<:]]+)", b"ab", Some((0, 0))),
        (b"(*plb:[[:<:]]+)", b"-", None),
        (b"(*plb:[[:<:]]+)a", b"ba", None),
        (b"(*plb:[[:<:]]+)a", b"-a", Some((1, 2))),
        // {0} drops the lookaround, not the \b.
        (b"x[[:<:]]{0}y", b"xy", None),
        (b"x[[:>:]]{0}y", b"xy", None),
        (b"[[:<:]]?a", b"-a", Some((1, 2))),
        (b"[[:<:]]?a", b"ba", None),
        (b"[[:>:]]*?a", b"ba", None),
        (b"[[:<:]]*+a", b"ba", None),
        (b"[[:<:]]*+a", b"-a", Some((1, 2))),
        (b"a[[:>:]]+", b"ab", None),
        (b"a[[:>:]]+", b"a-", Some((0, 1))),
        (b"[[:<:]]{2,}b", b"ab", None),
        (b"[[:<:]]{2,}b", b"-b", Some((1, 2))),
        (b"(?<=a[[:>:]]{2})", b"a-", Some((1, 1))),
        (b"(?<=a[[:<:]]{0,3})b", b"ab", None),
    ];
    for &(pattern, subject, want) in cases {
        assert_eq!(
            first(&compile(pattern), subject),
            want,
            "{:?} on {:?}",
            String::from_utf8_lossy(pattern),
            String::from_utf8_lossy(subject)
        );
    }
}

/// A repeated lookahead adds nothing to a lookbehind's length, and a
/// bounded repeat of a lookbehind is still of limited length.
#[test]
fn lookbehind_length() {
    assert_eq!(compile(b"(*plb:[[:<:]]+)").info().max_lookbehind, 1);
    assert_eq!(compile(b"(?<=a[[:>:]]{2})").info().max_lookbehind, 1);
    assert_eq!(compile(b"(?<=a[[:<:]]{0,3})b").info().max_lookbehind, 1);
}

/// An unbounded repeat of [[:>:]]'s lookbehind inside a lookbehind is
/// still refused, as `(?<=\w)+` is.
#[test]
fn unbounded_lookbehind_repeat_is_refused() {
    let e = Regex::new(b"(?<=[[:>:]]+)", &CompileOptions::with_options(0))
        .err()
        .unwrap_or_else(|| panic!("compiled"));
    assert_eq!(
        (e.code, e.offset),
        (codes::ERROR_LOOKBEHIND_NOT_FIXED_LENGTH, 0)
    );
}

/// The DFA matcher sees the same rewrite.
#[test]
fn dfa_matches_the_same() {
    for &(pattern, subject, want) in &[
        (&b"[[:>:]]*"[..], &b""[..], None),
        (b"[[:>:]]*", b"ab", Some((0, 0))),
        (b"(*plb:[[:<:]]+)a", b"ba", None),
        (b"(*plb:[[:<:]]+)a", b"-a", Some((1, 2))),
        (b"[[:<:]]{2,}b", b"ab", None),
        (b"[[:<:]]{2,}b", b"-b", Some((1, 2))),
        (b"x[[:<:]]{0}y", b"xy", None),
    ] {
        let re = DfaPattern::new(pattern, &CompileOptions::with_options(0))
            .unwrap_or_else(|e| panic!("{:?}: {e:?}", String::from_utf8_lossy(pattern)));
        let mut ws = [0i32; 100];
        let mut ov = [7usize; 2];
        let out = re
            .dfa_match(
                subject,
                0,
                &MatchOptions::with_options(0),
                &mut ws,
                &mut ov,
                None,
            )
            .unwrap_or_else(|e| panic!("{e:?}"));
        let got = match out.status {
            MatchStatus::Matched => Some((ov[0], ov[1])),
            MatchStatus::NoMatch => None,
            MatchStatus::Partial => panic!("partial"),
        };
        assert_eq!(
            got,
            want,
            "{:?} on {:?}",
            String::from_utf8_lossy(pattern),
            String::from_utf8_lossy(subject)
        );
    }
}
