//! A group lookbehind inside a scan_substring (#2401), with and without
//! UTF. The answers are libpcre2 10.49's (a C probe over
//! `pcre2_match`, 8 bits). In UTF mode a lookbehind cannot walk back
//! past where the subject's UTF check began, `max_lookbehind`
//! characters before the start offset (libpcre2's `check_subject`),
//! unless `NO_UTF_CHECK` is set; outside UTF mode, or with
//! `NO_UTF_CHECK`, it walks back to the subject's start. A scanned
//! group's lookbehind can stand further back than the start offset, so
//! only these programs see the difference.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic, clippy::expect_used)]

use cg_pcre2::options::{ANCHORED, NO_UTF_CHECK, UNSET, UTF};
use cg_pcre2::{CompileOptions, MatchOptions, MatchState, MatchStatus, Regex};

/// The match's groups as offsets (`None` for unset ones), or `None` for no
/// match.
fn run(
    pattern: &str,
    subject: &str,
    start: usize,
    copts: u32,
    mopts: u32,
) -> Option<Vec<Option<usize>>> {
    let re = Regex::new(pattern.as_bytes(), &CompileOptions::with_options(copts))
        .unwrap_or_else(|e| panic!("{pattern:?}: {e:?}"));
    let mut st = MatchState::new();
    let mut ov = vec![UNSET; 2 * (re.capture_count() as usize + 1)];
    let o = re
        .match_at(
            subject.as_bytes(),
            start,
            &MatchOptions::with_options(mopts),
            &mut st,
            &mut ov,
        )
        .unwrap_or_else(|e| panic!("{pattern:?}: {e:?}"));
    if o.status == MatchStatus::Matched {
        ov.truncate(2 * o.captures as usize);
        Some(ov.iter().map(|&v| (v != UNSET).then_some(v)).collect())
    } else {
        assert_eq!(o.status, MatchStatus::NoMatch, "{pattern:?}");
        None
    }
}

const P1: &str = r"x(?|(*scs:(1)(?<=(.)))|()){8}";
const P2: &str = r"f(?:(*scs:(+1,+2)(?<=(.)))|()){16}";

/// Pattern, subject, start offset, compile options, match options, and
/// libpcre2's groups.
type Row = (
    &'static str,
    &'static str,
    usize,
    u32,
    u32,
    &'static [usize],
);

const ROWS: &[Row] = &[
    // From the start of the subject the check covers everything.
    (P1, "abcdefghx", 0, 0, 0, &[8, 9, 2, 3]),
    (P1, "abcdefghx", 0, UTF, 0, &[8, 9, 2, 3]),
    (P2, "1234567890abcdef", 0, 0, 0, &[15, 16, 1, 2, 16, 16]),
    (P2, "1234567890abcdef", 0, UTF, 0, &[15, 16, 1, 2, 16, 16]),
    // From offset 8 the UTF check starts at 7 (`max_lookbehind` 1).
    (P1, "zzzzzzzzx", 8, 0, 0, &[8, 9, 2, 3]),
    (P1, "zzzzzzzzx", 8, UTF, 0, &[8, 9, 8, 9]),
    (P1, "zzzzzzzzx", 8, UTF, NO_UTF_CHECK, &[8, 9, 2, 3]),
    (P2, "zzzzzzzzfab", 8, 0, 0, &[8, 9, 0, 1, 9, 9]),
    (P2, "zzzzzzzzfab", 8, UTF, 0, &[8, 9, 7, 8, 9, 9]),
    (P2, "zzzzzzzzfab", 8, UTF, NO_UTF_CHECK, &[8, 9, 0, 1, 9, 9]),
    (P1, "xxxxxxxxx", 2, 0, ANCHORED, &[2, 3, 0, 1]),
    (P1, "xxxxxxxxx", 2, UTF, ANCHORED, &[2, 3, 2, 3]),
    (
        P1,
        "xxxxxxxxx",
        2,
        UTF,
        ANCHORED | NO_UTF_CHECK,
        &[2, 3, 0, 1],
    ),
];

#[test]
fn scanned_group_lookbehind_floor_matches_libpcre2() {
    for &(pattern, subject, start, copts, mopts, want) in ROWS {
        let want: Vec<Option<usize>> = want.iter().map(|&v| Some(v)).collect();
        assert_eq!(
            run(pattern, subject, start, copts, mopts),
            Some(want),
            "{pattern:?} on {subject:?} at {start}, options {copts:#x}/{mopts:#x}"
        );
    }
}
