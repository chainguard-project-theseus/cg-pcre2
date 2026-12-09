//! Script runs (#107): `(*script_run:...)`, `(*sr:...)` and the atomic
//! forms through the whole pipeline, with subjects and results from
//! PCRE2 10.49's testinput4, plus the budget and verifier negatives.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic)]

use cg_pcre2::codes;
use cg_pcre2::options::{ANCHORED, EXTENDED, MatchLimits, NO_UTF_CHECK, UTF};
use cg_pcre2::vm::{self, Inst, Program, VerifyReason};
use cg_pcre2::{CompileOptions, MatchError, MatchOptions, MatchState, MatchStatus, Regex};

fn compile(pattern: &str, options: u32) -> Regex {
    Regex::new(pattern.as_bytes(), &CompileOptions::with_options(options))
        .unwrap_or_else(|e| panic!("{pattern:?}: {e:?}"))
}

/// The ovector pairs (as substrings) of a match from 0, `None` for no
/// match.
fn run_with(
    re: &Regex,
    subject: &str,
    options: &MatchOptions,
) -> Result<Option<Vec<String>>, MatchError> {
    let pairs = re.capture_count() as usize + 1;
    let mut ov = vec![usize::MAX; 2 * pairs];
    let mut st = MatchState::new();
    let out = re.match_at(subject.as_bytes(), 0, options, &mut st, &mut ov)?;
    Ok(match out.status {
        MatchStatus::Matched => Some(
            (0..out.captures as usize)
                .map(|i| match (ov[2 * i], ov[2 * i + 1]) {
                    (usize::MAX, _) => "<unset>".to_string(),
                    (s, e) => subject[s..e].to_string(),
                })
                .collect(),
        ),
        _ => None,
    })
}

fn find(pattern: &str, subject: &str) -> Option<Vec<String>> {
    let re = compile(pattern, UTF);
    run_with(&re, subject, &MatchOptions::default())
        .unwrap_or_else(|e| panic!("{pattern:?} on {subject:?}: {e:?}"))
}

fn whole(pattern: &str, subject: &str) -> Option<String> {
    find(pattern, subject).map(|v| v[0].clone())
}

// testinput4 2404: four-character runs.
#[test]
fn four_character_runs() {
    let pass = [
        "abcd",                              // Latin x4
        "\u{2e80}\u{2fa1d}\u{3041}\u{30a1}", // Han Han Hiragana Katakana
        "\u{3041}\u{30a1}\u{3007}\u{3007}",  // Hiragana Katakana Han Han
        "\u{1100}\u{2e80}\u{2e80}\u{1101}",  // Hangul Han Han Hangul
        "\u{2e80}\u{3105}\u{2e80}\u{3105}",  // Han Bopomofo Han Bopomofo
        "\u{02ea}\u{2e80}\u{2e80}\u{3105}",  // Bopomofo-Sk Han Han Bopomofo
        "\u{0300}cd!",                       // Inherited Latin Latin Common
        "\u{0391}12\u{03a9}",                // Greek Common-digits Greek
        "\u{0600}\u{0660}\u{0669}\u{1eef1}", // Arabic Arabic-digits Arabic
        "\u{0980}\u{09e6}\u{09e7}\u{0993}",  // Bengali Bengali-digits Bengali
        "!cde",                              // Common Latin Latin Latin
        "A..B",                              // Latin Common Common Latin
        "0abc",                              // Ascii-digit Latin Latin Latin
    ];
    for s in pass {
        assert_eq!(whole("^(*script_run:.{4})", s).as_deref(), Some(s), "{s:?}");
    }
    let fail = [
        "a\u{0391}bc",                              // Latin Greek Latin Latin
        "\u{0600}7\u{0669}\u{1eef1}",               // ASCII and Arabic digits
        "\u{2e80}\u{3105}\u{2e80}\u{30a1}",         // Han Bopomofo Han Katakana
        "A\u{1d7ce}\u{1d7ff}B",                     // two sets of fancy digits
        "\u{10fffd}\u{10fffd}\u{10fffd}\u{10fffd}", // Unknown
    ];
    for s in fail {
        assert_eq!(whole("^(*script_run:.{4})", s), None, "{s:?}");
    }
}

// testinput4 2445-2469: a failed check backtracks into the body, except
// in the atomic form (the atomic group is inside the check).
#[test]
fn backtracking_into_the_body() {
    let s = "\u{2e80}\u{3105}\u{2e80}\u{30a1}"; // Han Bopomofo Han Katakana
    assert_eq!(
        whole("^(*sr:.{4}|..)", s).as_deref(),
        Some("\u{2e80}\u{3105}")
    );
    assert_eq!(whole("^(*atomic_script_run:.{4}|..)", s), None);
    assert_eq!(whole("^(*asr:.*)", s), None);
    let three = "\u{2e80}\u{3105}\u{2e80}";
    assert_eq!(whole("^(?>(*sr:.*))", s).as_deref(), Some(three));
    assert_eq!(whole("^(*sr:.*)", s).as_deref(), Some(three));
    assert_eq!(
        whole("^(*sr:.*)", "\u{10fffd}\u{10fffd}\u{10fffd}").as_deref(),
        Some("\u{10fffd}")
    );
    let hhb = "\u{2e80}\u{2e80}\u{3105}";
    assert_eq!(
        whole("^(*sr:\u{2e80}*)", hhb).as_deref(),
        Some("\u{2e80}\u{2e80}")
    );
    assert_eq!(
        whole("^(*sr:\u{2e80}*)\u{2e80}", hhb).as_deref(),
        Some("\u{2e80}\u{2e80}")
    );
    assert_eq!(
        whole("^(*sr:.*)Test", "Test script run").as_deref(),
        Some("Test")
    );
}

// testinput4 2472: each iteration of a repeated run is checked on its own.
#[test]
fn repeated_runs_and_captures() {
    assert_eq!(
        find("^(*sr:(.{2})){2}", "\u{0600}7\u{0669}\u{1eef1}"),
        Some(vec![
            "\u{0600}7\u{0669}\u{1eef1}".to_string(),
            "\u{0669}\u{1eef1}".to_string()
        ])
    );
    assert_eq!(
        find("^(*sr:(.{2})){2}", "\u{1a80}\u{1a40}\u{1a90}\u{1a41}"),
        Some(vec![
            "\u{1a80}\u{1a40}\u{1a90}\u{1a41}".to_string(),
            "\u{1a90}\u{1a41}".to_string()
        ])
    );
    assert_eq!(
        find("^(*sr:(.{2})){2}", "\u{1100}\u{2e80}\u{3041}\u{1101}"),
        None
    );
    // testinput4 2529: an empty iteration ends the loop.
    for s in ["AABCD", "ABCD", "BCD"] {
        assert_eq!(whole("^(*sr:A|)*BCD", s).as_deref(), Some(s));
    }
}

// testinput4 2479 and 2506: Script_Extensions and the Han rules.
#[test]
fn script_extensions() {
    let cases = [
        (
            "\u{1cf4}\u{20f0}\u{900}\u{11305}",
            "\u{1cf4}\u{20f0}\u{900}",
        ),
        ("\u{1cf4}\u{20f0}ABC", "\u{1cf4}\u{20f0}"),
        ("XYZ\u{20f0}ABC", "XYZ\u{20f0}ABC"),
        (
            "\u{3001}\u{2e80}\u{3041}\u{30a1}",
            "\u{3001}\u{2e80}\u{3041}\u{30a1}",
        ),
        (
            "\u{3001}\u{3105}\u{2e80}\u{1101}",
            "\u{3001}\u{3105}\u{2e80}",
        ),
        ("\u{0363}\u{10d00}\u{10d00}", "\u{0363}"),
        ("AB\u{0363}", "AB\u{0363}"),
        ("\u{1cf7}\u{0993}", "\u{1cf7}\u{0993}"),
        ("\u{0370}\u{1abe}\u{0371}", "\u{0370}\u{1abe}\u{0371}"),
        ("\u{3400}\u{1cd5}", "\u{3400}"),
    ];
    for (s, want) in cases {
        assert_eq!(whole("^(*sr:\\S*)", s).as_deref(), Some(want), "{s:?}");
    }
}

// testinput4 2536: (*ACCEPT) ends the match before the check.
#[test]
fn accept_skips_the_check() {
    let s = "\u{1100}\u{2e80}\u{3041}\u{1101}";
    assert_eq!(whole("^(*sr:.*(*ACCEPT)ZZ)", s).as_deref(), Some(s));
}

// Outside UTF mode each byte is a Latin-1 character, as upstream checks.
#[test]
fn non_utf_runs() {
    let re = compile("^(*sr:.*)", 0);
    let mut ov = [0usize; 2];
    let mut st = MatchState::new();
    let out = re
        .match_at(
            b"ab\xe9\xd7!",
            0,
            &MatchOptions::default(),
            &mut st,
            &mut ov,
        )
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(out.status, MatchStatus::Matched);
    assert_eq!(ov, [0, 5]);
}

fn limited(match_limit: u32) -> MatchOptions {
    MatchOptions {
        limits: MatchLimits {
            match_limit,
            ..MatchLimits::default()
        },
        ..MatchOptions::default()
    }
}

/// The smallest `match_limit` under which `re` gives on `subject` what it
/// gives with no limit to speak of (`pcre2test`'s `find_limits`).
fn min_match_limit(re: &Regex, subject: &[u8]) -> u32 {
    min_calls(re, subject, 0, &MatchOptions::default())
}

/// [`min_match_limit`] from `offset`, with `base`'s options and its limits
/// but the match limit.
fn min_calls(re: &Regex, subject: &[u8], offset: usize, base: &MatchOptions) -> u32 {
    let run = |limit: u32| {
        let pairs = re.capture_count() as usize + 1;
        let mut ov = vec![usize::MAX; 2 * pairs];
        let mut st = MatchState::new();
        let options = MatchOptions {
            limits: MatchLimits {
                match_limit: limit,
                ..base.limits
            },
            ..*base
        };
        re.match_at(subject, offset, &options, &mut st, &mut ov)
            .map(|out| (out.status, ov))
            .map_err(|e| e.code)
    };
    let want = run(u32::MAX);
    assert_ne!(want, Err(codes::ERROR_MATCHLIMIT));
    let (mut lo, mut hi) = (1u32, u32::MAX);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if run(mid) == want {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    lo
}

// Negative: each character a check reads is charged a match call, so a
// long run cannot be checked past match_limit. A check after a backtrack
// from the same start reads only what no earlier check from there read,
// so backtracking over a long run costs about a call per character, where
// re-reading the run on each backtrack would cost one per character per
// backtrack (crash-43108f5e).
#[test]
fn long_run_checks_are_charged() {
    // The mismatch is at the end: the first check reads the whole run and
    // fails there, then each backtrack shrinks the run by a character.
    let subject = format!("{}a", "\u{3041}".repeat(3000));
    let re = compile("^(*sr:.*)$", UTF);
    // One check over 3,001 characters does not fit in 1,000 calls.
    assert_eq!(
        run_with(&re, &subject, &limited(1_000)).map_err(|e| e.code),
        Err(codes::ERROR_MATCHLIMIT)
    );
    // The re-checks read nothing new: no match, at about four calls a
    // character, where reading each again cost about 4.5 million.
    let calls = min_match_limit(&re, subject.as_bytes());
    assert!((3_001..4 * 3_001).contains(&calls), "{calls}");
    assert_eq!(
        run_with(&re, &subject, &limited(calls)).map_err(|e| e.code),
        Ok(None)
    );
    // A run that passes costs one pass over it: `.*` is one step and the
    // check passes the first time, so only the check's own charge, a call
    // per character read, trips 1,000 calls here.
    let ok = "\u{3041}".repeat(3000);
    assert_eq!(
        run_with(&re, &ok, &limited(1_000)).map_err(|e| e.code),
        Err(codes::ERROR_MATCHLIMIT)
    );
    assert_eq!(
        run_with(&re, &ok, &limited(4 * 3_001)).map(|m| m.is_some()),
        Ok(true)
    );
}

// Negative: the verifier rejects a check on a register that does not
// exist.
#[test]
fn verifier_rejects_a_bad_register() {
    let mut p: Program<u8> = Program::new(
        vec![
            Inst::RegSavePos { reg: 0 },
            Inst::ScriptRun { reg: 1 },
            Inst::Match,
        ],
        0,
    );
    p.regs = 1;
    let err = vm::verify(p.clone()).unwrap_err();
    assert_eq!((err.pc, err.reason), (1, VerifyReason::RegOutOfRange));
    assert_eq!(err.code, codes::ERROR_INTERNAL);
    p.insts[1] = Inst::ScriptRun { reg: 0 };
    assert!(vm::verify(p).is_ok());
}

// fuzz-diff crash-43108f5e (fuzz/seeds/diff-43108f5e-script-run-recheck):
// `(*sr:\S*)` after a chain of `\H+` repeats is entered again and again
// at a length one shorter each time. Upstream finds no match within its
// default limits, at 2,194,437 calls; cg-pcre2 read each run again on each
// check and needed 114,367,370, so it stopped at the limit. Upstream's
// default match limit, 10,000,000, is named: the hardened build's
// default is 1,000,000 (`hardened.rs`).
#[test]
fn backtracked_rechecks_fit_the_default_limits() {
    let input = include_bytes!("fixtures/crash-43108f5e.bin");
    let (header, rest) = input.split_at(18);
    let plen = usize::from(u16::from_le_bytes([header[16], header[17]]));
    let (pattern, subject) = rest.split_at(plen);
    let options = u32::from_le_bytes([header[0], header[1], header[2], header[3]]);
    assert_eq!(options, EXTENDED);
    let re = Regex::new(pattern, &CompileOptions::with_options(options))
        .unwrap_or_else(|e| panic!("{e:?}"));
    let mut ov = vec![usize::MAX; 2 * (re.capture_count() as usize + 1)];
    let mut st = MatchState::new();
    let out = re
        .match_at(subject, 0, &limited(10_000_000), &mut st, &mut ov)
        .map(|out| out.status)
        .map_err(|e| e.code);
    assert_eq!(out, Ok(MatchStatus::NoMatch));
    // 2,184,844: the 2,170,574 of the same pattern with `(?:` for `(*sr:`,
    // and each character after each start the run is checked from read
    // about once (a start that shares a slot reads again).
    let calls = min_match_limit(&re, subject);
    assert!(calls < 2_400_000, "{calls}");
}

// Nested runs check their own spans, each from its own start register:
// the outer run fails wherever its span mixes Latin and Greek, after the
// inner one has passed at many ends.
#[test]
fn nested_runs() {
    let pattern = "(*sr:(\\S+)(*sr:(\\S+)))!";
    assert_eq!(
        find(pattern, "abc\u{3b1}\u{3b2}\u{3b3}!"),
        Some(vec![
            "\u{3b1}\u{3b2}\u{3b3}!".to_string(),
            "\u{3b1}\u{3b2}".to_string(),
            "\u{3b3}".to_string()
        ])
    );
    assert_eq!(
        find(pattern, "abcdef \u{3b1}\u{3b2}\u{3b3}\u{3b4}!"),
        Some(vec![
            "\u{3b1}\u{3b2}\u{3b3}\u{3b4}!".to_string(),
            "\u{3b1}\u{3b2}\u{3b3}".to_string(),
            "\u{3b4}".to_string()
        ])
    );
    assert_eq!(find(pattern, "a\u{3b1}!"), None);
    // Five runs nested deep, each from its own start.
    let deep = "^(*sr:a(*sr:b(*sr:c(*sr:d(*sr:\\S*)))))$";
    assert_eq!(whole(deep, "abcdef").as_deref(), Some("abcdef"));
    assert_eq!(whole(deep, "abcd\u{3b1}"), None);
    assert_eq!(
        whole("^(*sr:a(*sr:b(*sr:c(*sr:d(*sr:\\S*)e))))", "abcd\u{3b1}e"),
        None
    );
    // Nine, checked in turn on each backtrack of `\S*` before a `!` that
    // only follows a space: every start comes back after the eight others.
    // Each character after each start is read once, so 1,500 characters
    // fit the default limit (re-reading each run on each check would cost
    // about 9 n²/2 calls).
    let nine = "^(*sr:a(*sr:b(*sr:c(*sr:d(*sr:e(*sr:f(*sr:g(*sr:h(*sr:\\S*)))))))))!";
    let long = format!("abcdefgh{} !", "x".repeat(1_500));
    let re = compile(nine, UTF);
    assert_eq!(
        run_with(&re, &long, &limited(10_000_000)).map_err(|e| e.code),
        Ok(None)
    );
    let calls = min_match_limit(&re, long.as_bytes());
    assert!(calls < 50_000, "{calls}");
    // Two starts that share a slot: the inner run's start, 16 units in,
    // takes slot 0 of the first 16 entries, which the outer run's start, 0,
    // takes too, and so at every power-of-two length do two starts a power
    // of two apart. The second start takes its second slot, the start
    // modulo one less than the length, so each keeps its entry rather than
    // both runs being read again on every backtrack (about 2 n² calls).
    for (outer, d, n) in [
        ("a{16}", 16u32, 4_000u32),
        ("a{4096}", 4_096, 40_000),
        ("(?:a{256}){256}", 65_536, 4_000),
    ] {
        let shared = compile(&format!("^(*sr:{outer}(*sr:\\S*))!"), UTF);
        let apart = format!("{}{} !", "a".repeat(d as usize), "x".repeat(n as usize));
        assert_eq!(
            run_with(&shared, &apart, &limited(10_000_000)).map_err(|e| e.code),
            Ok(None),
            "{d}"
        );
        let calls = min_match_limit(&shared, apart.as_bytes());
        assert!(calls < 8 * (d + n), "{d}: {calls}");
    }
    assert_eq!(whole(nine, "abcdefghxyz!").as_deref(), Some("abcdefghxyz!"));
    assert_eq!(whole(nine, "abcdefgh\u{3b1}yz!"), None);
}

// Backtracking out of a later iteration restores an earlier one's start:
// its check runs from that start again, with a shorter end, after the
// cache saw a later start in the same way.
#[test]
fn backtracking_restores_an_older_start() {
    assert_eq!(
        find("^(?:(*sr:(\\S+)))+d\u{3a9}$", "abcd\u{3a9}"),
        Some(vec!["abcd\u{3a9}".to_string(), "abc".to_string()])
    );
    assert_eq!(
        find("^(?:(*sr:(\\S+)) ?)+$", "abc\u{3b1}\u{3b2}\u{3b3}"),
        Some(vec![
            "abc\u{3b1}\u{3b2}\u{3b3}".to_string(),
            "\u{3b1}\u{3b2}\u{3b3}".to_string()
        ])
    );
    assert_eq!(find("^(?:(*sr:(\\S+)),)+x$", "ab\u{3b1},\u{3b2}c,x"), None);
    assert_eq!(
        find("^(?:(*sr:(\\S+)),)+x$", "ab,\u{3b1}\u{3b2},x"),
        Some(vec![
            "ab,\u{3b1}\u{3b2},x".to_string(),
            "\u{3b1}\u{3b2}".to_string()
        ])
    );
}

// A recursion into a group that holds a script run, and a script run
// around the recursion: each check, at every depth, is of its own span.
#[test]
fn recursion_into_a_script_run() {
    let items = "^(?<l>(*sr:[^,]+)(?:,(?&l))?)$";
    assert_eq!(
        whole(items, "abc,\u{3b1}\u{3b2}\u{3b3},def").as_deref(),
        Some("abc,\u{3b1}\u{3b2}\u{3b3},def")
    );
    assert_eq!(whole(items, "abc,\u{3b1}\u{3b2}c"), None);
    let around = "^(?<l>(*sr:[^,]+(?:,(?&l))?))$";
    assert_eq!(whole(around, "abc,def,ghi").as_deref(), Some("abc,def,ghi"));
    assert_eq!(whole(around, "abc,\u{3b1}\u{3b2}\u{3b3}"), None);
    assert_eq!(
        whole("^(?<l>(*sr:[^,]+)(?:,(?&l))?),?", "abc,\u{3b1}\u{3b2}c").as_deref(),
        Some("abc,\u{3b1}\u{3b2}")
    );
}

// A script run in a lookbehind: one that starts before the attempt's start
// is checked from its start and not stored, and one that starts at the
// attempt's start is stored. testinput4 2500 has a run in a lookahead
// inside a lookbehind, which starts before the attempt too.
#[test]
fn script_run_in_a_lookbehind() {
    let before = "(?<=(*sr:\\S\\S))x";
    assert_eq!(whole(before, "abx").as_deref(), Some("x"));
    assert_eq!(whole(before, "a\u{3b1}x"), None);
    assert_eq!(
        whole(before, "\u{3b1}\u{3b2}x\u{3b3}a\u{3b1}x").as_deref(),
        Some("x")
    );
    let at = "\\S\\S(?<=(*sr:\\S\\S))";
    assert_eq!(whole(at, "ab").as_deref(), Some("ab"));
    assert_eq!(whole(at, "a\u{3b1}"), None);
    assert_eq!(
        whole(at, "a\u{3b1}\u{3b2}").as_deref(),
        Some("\u{3b1}\u{3b2}")
    );
    assert_eq!(
        whole("(?<=abc(?=X(*sr:BCY)Z)XBCYZ).", "abcXBCYZ!").as_deref(),
        Some("!")
    );
}

// A check at each end gives what a first check there gives, after the
// checks at every longer end (`.*`) or at every shorter one (`.*?`) from
// the same start, over characters of one to four UTF-8 units.
#[test]
fn rechecks_answer_as_first_checks() {
    let subjects = [
        "a\u{e9}",
        "\u{e9}\u{e9}b\u{3b1}",
        "\u{3b1}\u{e9}b",
        "ab\u{3041}\u{3042}c",
        "\u{3041}\u{1100}\u{2e80}x\u{2e80}",
        "\u{1d7ce}1\u{1d7cf}\u{1d7ff}",
        "!\u{0300}\u{3b1}\u{10fffd}",
    ];
    for s in subjects {
        let chars = s.chars().count();
        for rest in 0..=chars {
            let first = whole(&format!("^(*sr:.{{{}}})", chars - rest), s).is_some();
            for lazy in ["", "?"] {
                let p = format!("^(*sr:.*{lazy}).{{{rest}}}$");
                assert_eq!(whole(&p, s).is_some(), first, "{p:?} on {s:?}");
            }
        }
    }
}

// A match state used again, for another subject, starts each attempt with
// nothing learned: what a check learned of one subject says nothing of
// another.
#[test]
fn reused_state_learns_each_subject_again() {
    let re = compile("^(*sr:\\S*)$", UTF);
    let mut st = MatchState::new();
    let mut run = |s: &str| {
        let mut ov = [usize::MAX; 2];
        re.match_at(s.as_bytes(), 0, &MatchOptions::default(), &mut st, &mut ov)
            .map(|out| out.status)
            .unwrap_or_else(|e| panic!("{s:?}: {e:?}"))
    };
    assert_eq!(run("abc"), MatchStatus::Matched);
    assert_eq!(run("ab\u{3b2}c"), MatchStatus::NoMatch);
    assert_eq!(run("abcd"), MatchStatus::Matched);
    assert_eq!(run("\u{3b1}bcd"), MatchStatus::NoMatch);
}

/// `heap_limit` KiB, with upstream's default match limit named: the
/// hardened build's default (1,000,000) is below what the checks cost
/// without the table here.
fn heap_limited(heap_limit: u32, options: u32) -> MatchOptions {
    MatchOptions {
        options,
        limits: MatchLimits {
            heap_limit,
            match_limit: 10_000_000,
            ..MatchLimits::default()
        },
    }
}

// The script-run table gives way to the heap limit: under a heap limit
// too small for it, every answer is the one the default limit gives, and
// the checks read their runs again. `.*?` moves the run's start on a
// character at a time, and each start's check is re-checked on each
// backtrack, so the table needs an entry per start. (`\d`, not a literal,
// so that no required-unit check answers first.)
#[test]
fn small_heap_limit_gives_the_same_answers() {
    let re = compile("^.*?(*sr:\\S*)\\d", UTF);
    let no = format!("{}a", "\u{3041}".repeat(200));
    let yes = format!("{}1", "\u{3041}".repeat(200));
    for (subject, want) in [(&no, MatchStatus::NoMatch), (&yes, MatchStatus::Matched)] {
        for heap_limit in [1, 2, 4, MatchLimits::default().heap_limit] {
            let mut ov = [usize::MAX; 2];
            let out = re
                .match_at(
                    subject.as_bytes(),
                    0,
                    &heap_limited(heap_limit, 0),
                    &mut MatchState::new(),
                    &mut ov,
                )
                .map(|out| out.status)
                .map_err(|e| e.code);
            assert_eq!(
                out,
                Ok(want),
                "{heap_limit} KiB on {:?}",
                &subject[subject.len() - 1..]
            );
        }
    }
    // With the table, a start's re-checks read nothing; without it, each
    // reads its run again, so ten times the calls are not enough.
    let cached = min_calls(&re, no.as_bytes(), 0, &MatchOptions::default());
    let mut tiny = heap_limited(1, 0);
    tiny.limits.match_limit = 10 * cached;
    let mut ov = [usize::MAX; 2];
    let out = re
        .match_at(no.as_bytes(), 0, &tiny, &mut MatchState::new(), &mut ov)
        .map(|out| out.status)
        .map_err(|e| e.code);
    assert_eq!(out, Err(codes::ERROR_MATCHLIMIT), "cached = {cached}");
}

// The table covers the starts an attempt checks, past the attempt's start,
// not the subject: an attempt late in a long subject, under a heap limit
// of 1 MiB where a table for the whole subject takes about 10 MB, checks
// as an attempt on its own text does, and as under the default limit.
#[test]
fn table_follows_the_attempt_not_the_subject() {
    let re = compile(".*?(*sr:\\S*)\\d", UTF);
    let prefix = "x".repeat(100_000);
    let subject = format!("{prefix} {}a", "\u{3041}".repeat(300));
    let at = prefix.len() + 1;
    let small = heap_limited(1024, ANCHORED);
    let mut ov = [usize::MAX; 2];
    let out = re
        .match_at(
            subject.as_bytes(),
            at,
            &small,
            &mut MatchState::new(),
            &mut ov,
        )
        .map(|out| out.status)
        .map_err(|e| e.code);
    assert_eq!(out, Ok(MatchStatus::NoMatch));
    let late = min_calls(&re, subject.as_bytes(), at, &small);
    let alone = min_calls(&re, &subject.as_bytes()[at..], 0, &small);
    let default = heap_limited(MatchLimits::default().heap_limit, ANCHORED);
    let unlimited = min_calls(&re, subject.as_bytes(), at, &default);
    assert_eq!(
        (late, alone),
        (unlimited, unlimited),
        "late, alone: got = ({late}, {alone}), wanted = {unlimited}"
    );
}

// The table's size follows the starts an attempt checks, not their
// distance from the attempt's start: here the attempt starts at 0 and
// `x*` takes 100,000 units before the first checked start, so a table
// indexed by that distance would need about 10 MB for its first entry.
// Under a heap limit of 1 MiB the checks still read nothing twice, as
// under the default limit.
#[test]
fn table_follows_the_starts_not_their_distance() {
    let re = compile("^x* .*?(*sr:\\S*)\\d", UTF);
    let subject = format!("{} {}a", "x".repeat(100_000), "\u{3041}".repeat(300));
    let small = heap_limited(1024, 0);
    let default = heap_limited(MatchLimits::default().heap_limit, 0);
    let mut ov = [usize::MAX; 2];
    let out = re
        .match_at(
            subject.as_bytes(),
            0,
            &small,
            &mut MatchState::new(),
            &mut ov,
        )
        .map(|out| out.status)
        .map_err(|e| e.code);
    assert_eq!(out, Ok(MatchStatus::NoMatch));
    let limited = min_calls(&re, subject.as_bytes(), 0, &small);
    let unlimited = min_calls(&re, subject.as_bytes(), 0, &default);
    assert_eq!(
        limited, unlimited,
        "1 MiB: got = {limited}, wanted = {unlimited}"
    );
    // Far starts are cached too: reading each run again costs about 4.6M.
    assert!(unlimited < 200_000, "{unlimited}");
}

// Under `NO_UTF_CHECK` an invalid unit is a character of its own, and a
// continuation unit in the wrong place is not a boundary the check may
// stop at, so a run can pass or fail just before one and the check
// records no end there (design 5.3 rule 6). A check at each end still
// gives what a first check there gives.
#[test]
fn unchecked_invalid_utf_rechecks() {
    let is_match = |pattern: &str, s: &[u8]| -> bool {
        let re = compile(pattern, UTF);
        let mut ov = vec![usize::MAX; 2 * (re.capture_count() as usize + 1)];
        let mut st = MatchState::new();
        let out = re
            .match_at(
                s,
                0,
                &MatchOptions::with_options(NO_UTF_CHECK),
                &mut st,
                &mut ov,
            )
            .unwrap_or_else(|e| panic!("{pattern:?} on {s:?}: {e:?}"));
        out.status == MatchStatus::Matched
    };
    let subjects: [&[u8]; 5] = [
        b"ab\x80",
        b"a\xce\xb1\x80",
        b"\x80ab",
        b"ab\x80cd\xce\xb1\x80\x80e",
        b"\xe3\x81\x81\x80\xe3\x81\x82",
    ];
    for s in subjects {
        let chars = (0..=s.len())
            .find(|&n| is_match(&format!("^.{{{n}}}$"), s))
            .unwrap_or_else(|| panic!("{s:?}"));
        for rest in 0..=chars {
            let first = is_match(&format!("^(*sr:.{{{}}}).{{{rest}}}$", chars - rest), s);
            for lazy in ["", "?"] {
                let p = format!("^(*sr:.*{lazy}).{{{rest}}}$");
                assert_eq!(is_match(&p, s), first, "{p:?} on {s:?}");
            }
        }
    }
}
