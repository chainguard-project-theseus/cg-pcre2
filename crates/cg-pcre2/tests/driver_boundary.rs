//! The start-position loop's skip of the attempts a leading `\b` or `\B`
//! fails at once (#320, design 4.3 "Driver"). The skipped attempts are
//! unobservable: every match here, at every start offset, with options
//! and limits drawn at random, gives what the loop gives when it runs every
//! attempt (`driver::without_boundary_skip`): the status, the ovector, the
//! mark, the start and the units inspected, or the same error. The
//! patterns include the cases the skip leaves alone (callouts, verbs,
//! `PCRE2_UCP`, memoizing programs, partial matching, anchoring,
//! `FIRSTLINE`), invalid UTF, CRLF newlines, tables with other word
//! characters, and all three widths.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic, clippy::expect_used)]

use std::sync::Arc;

use cg_pcre2::driver::without_boundary_skip;
use cg_pcre2::options::{
    ANCHORED, CASELESS, FIRSTLINE, MATCH_INVALID_UTF, NO_START_OPTIMIZE, NO_UTF_CHECK, NOTBOL,
    NOTEMPTY, PARTIAL_HARD, PARTIAL_SOFT, UCP, UNSET, USE_OFFSET_LIMIT, UTF,
};
use cg_pcre2::tables::{CTYPE_WORD, CTYPES_OFFSET, DEFAULT_TABLES, TABLES_LENGTH};
use cg_pcre2::vm::CodeUnit;
use cg_pcre2::{CompileOptions, MatchLimits, MatchOptions, MatchOutcome, MatchState, Regex};

const PATTERNS: &[&str] = &[
    r"\b\w+",
    r"\b(\w+) \1\b",
    r"\b\w+(?=@)",
    r"\b\w+$",
    r"\b[a-z]+\b",
    r"\b\w*",
    r"\b(?:ab|b)",
    r"\b.",
    r"\b",
    r"\B",
    r"\B\w",
    r"\B-",
    r"(?i)\bAB",
    r"\b\w{2}(?<=b.)",
    r"\b\r?\n",
    r"\b\x{e9}",
    r"\b(?:a|-)+?b",
    r"\b(*COMMIT)a",
    r"\b(?C1)a",
    r"\b(?:a|b)*+c",
    r"\b(a(?=b)|b)+(?!c)",
    // With the literal prefilter (8-bit), and a first code unit.
    r"\b(?:ab_|ba-)\w*",
    r"\bb\w",
    // Start bitmaps with LF but not CR, so the scans step over a CR the
    // CRLF advance never sees (more than three units, and three), and
    // bitmaps with continuation units.
    r"\B([\x00-\x0c])\1?",
    r"\B([\x09-\x0b])\1?",
    r"\B\C",
    r"\b(?:\C|-)b",
];

/// Byte values the subjects are made of, widened at the other widths, and
/// some only the wider widths hold.
const UNITS: &[u32] = &[
    b'a' as u32,
    b'b' as u32,
    b'c' as u32,
    b'_' as u32,
    b' ' as u32,
    b'-' as u32,
    b'9' as u32,
    b'@' as u32,
    b'\r' as u32,
    b'\n' as u32,
    b'\r' as u32,
    b'\n' as u32,
    0x09,
    0x01,
    0xc3,
    0xa9,
    0xe9,
    0x80,
];
const WIDE_UNITS: &[u32] = &[0x100, 0x3b1, 0xd800, 0xdc00, 0x10000, 0x11_0000];

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: usize) -> usize {
        usize::try_from(self.next() % u64::try_from(n).unwrap_or(1)).unwrap_or(0)
    }

    fn pick<T: Copy>(&mut self, items: &[T]) -> T {
        items[self.below(items.len())]
    }
}

/// The default tables with `-`, CR and 0xe9 made word characters, and `_`
/// not one.
fn other_words() -> Arc<[u8; TABLES_LENGTH]> {
    let mut t = DEFAULT_TABLES;
    for c in [b'-', b'\r', 0xe9] {
        t[CTYPES_OFFSET + usize::from(c)] |= CTYPE_WORD;
    }
    t[CTYPES_OFFSET + usize::from(b'_')] &= !CTYPE_WORD;
    Arc::new(t)
}

type Seen = Result<(MatchOutcome, Vec<usize>), i32>;

fn run<U: CodeUnit>(re: &Regex<U>, subject: &[U], start: usize, options: &MatchOptions) -> Seen {
    let mut state = MatchState::new();
    let mut ov = vec![usize::MAX; 2 * (re.capture_count() as usize + 1)];
    re.match_at(subject, start, options, &mut state, &mut ov)
        .map(|o| (o, ov))
        .map_err(|e| e.code)
}

fn check_width<U: CodeUnit>(seed: u64) -> usize {
    let mut rng = Rng(seed);
    let units: Vec<U> = UNITS
        .iter()
        .chain(WIDE_UNITS)
        .filter_map(|&v| U::from_value(v))
        .collect();
    let compile_sets = [
        (0, None, 2),
        (CASELESS, None, 2),
        (UTF, None, 2),
        (UTF | MATCH_INVALID_UTF, None, 2),
        (UCP, None, 2),
        (NO_START_OPTIMIZE, None, 2),
        (FIRSTLINE, None, 2),
        (USE_OFFSET_LIMIT, None, 2),
        (0, Some(other_words()), 2),
        (UTF, Some(other_words()), 2),
        // CRLF, ANY and ANYCRLF newlines: the CRLF advance.
        (0, None, 3),
        (0, None, 4),
        (0, None, 5),
        (UTF, None, 3),
        (UTF, None, 4),
        (UTF | MATCH_INVALID_UTF, None, 5),
    ];
    let match_options = [
        0,
        0,
        0,
        NOTBOL,
        NOTEMPTY,
        NO_UTF_CHECK,
        PARTIAL_SOFT,
        PARTIAL_HARD,
        ANCHORED,
    ];
    let mut compared = 0;
    for pattern in PATTERNS {
        let pattern: Vec<U> = pattern
            .bytes()
            .map(|b| U::from_value(u32::from(b)).expect("ASCII fits"))
            .collect();
        for (options, tables, newline) in &compile_sets {
            let co = CompileOptions {
                options: *options,
                newline: *newline,
                tables: tables.clone(),
                ..CompileOptions::default()
            };
            let Ok(re) = Regex::new(&pattern, &co) else {
                continue;
            };
            for _ in 0..40 {
                let len = rng.below(14);
                let subject: Vec<U> = (0..len).map(|_| rng.pick(&units)).collect();
                for start in 0..=len {
                    let mut limits = MatchLimits::default();
                    match rng.below(8) {
                        0 => limits.match_limit = u32::try_from(rng.below(3)).unwrap_or(0),
                        1 => limits.depth_limit = u32::try_from(rng.below(2)).unwrap_or(0),
                        2 => limits.heap_limit = 0,
                        _ => {}
                    }
                    if options & USE_OFFSET_LIMIT != 0 && rng.below(2) == 0 {
                        limits.offset_limit = rng.below(len + 1);
                    } else {
                        limits.offset_limit = UNSET;
                    }
                    let mo = MatchOptions {
                        options: rng.pick(&match_options),
                        limits,
                    };
                    let with = run(&re, &subject, start, &mo);
                    let without = without_boundary_skip(|| run(&re, &subject, start, &mo));
                    assert_eq!(
                        with,
                        without,
                        "pattern {:?} options {options:#x} tables {} newline {newline} \
                         subject {:x?} start {start} match options {:#x} limits {:?}",
                        pattern
                            .iter()
                            .filter_map(|u| char::from_u32(u.value()))
                            .collect::<String>(),
                        tables.is_some(),
                        subject.iter().map(|u| u.value()).collect::<Vec<_>>(),
                        mo.options,
                        mo.limits,
                    );
                    compared += 1;
                }
            }
        }
    }
    compared
}

#[test]
fn skipped_attempts_are_unobservable_8() {
    let prefixes = Regex::new(br"\b(?:ab_|ba-)\w*", &CompileOptions::default());
    assert!(prefixes.is_ok_and(|re| cg_pcre2::prefilter::has_prefilter(&re)));
    assert!(check_width::<u8>(0x9e37_79b9_7f4a_7c15) > 10_000);
}

#[test]
fn skipped_attempts_are_unobservable_16() {
    assert!(check_width::<u16>(0xd1b5_4a32_d192_ed03) > 10_000);
}

#[test]
fn skipped_attempts_are_unobservable_32() {
    assert!(check_width::<u32>(0x8cb9_2ba7_2f3d_8dd7) > 10_000);
}

/// Long subjects, where most positions are inside a word: the matches
/// found one after another from each match's end, as a scan does.
#[test]
fn scans_find_the_same_matches() {
    let text = b"the cat sat sat on the mat, alice@example.com said: Investigation \
                 investigation_of the the-matter 2024-01-02 x2 x2\r\n\xe9t\xe9 caf\xc3\xa9 caf\xc3\xa9";
    let subject: Vec<u8> = text.iter().copied().cycle().take(4096).collect();
    for pattern in [
        r"\b(\w+) \1\b",
        r"\b\w+(?=@example)",
        r"\b\w{5,}\b",
        r"\B\w+",
    ] {
        for options in [0, CASELESS, UTF | MATCH_INVALID_UTF] {
            let co = CompileOptions {
                options,
                ..CompileOptions::default()
            };
            let re = Regex::new(pattern.as_bytes(), &co).expect("pattern compiles");
            // Both scans on one engine: the VM and the linear engine report
            // different `rightchar`s for `\B\w+` (the linear engine's
            // look-ahead unit), so the pattern's first calls, which run on
            // the VM (TIER's window, 8 calls), come before them.
            for _ in 0..16 {
                let _ = run(&re, &subject, 0, &MatchOptions::default());
            }
            let scan = || {
                let mut found = Vec::new();
                let mut start = 0;
                while start <= subject.len() {
                    let seen = run(&re, &subject, start, &MatchOptions::default());
                    let Ok((outcome, ov)) = &seen else {
                        found.push(seen);
                        break;
                    };
                    if outcome.status != cg_pcre2::MatchStatus::Matched {
                        break;
                    }
                    start = if ov[1] > ov[0] { ov[1] } else { ov[1] + 1 };
                    found.push(seen);
                }
                found
            };
            let with = scan();
            assert!(!with.is_empty(), "{pattern} found nothing");
            assert_eq!(with, without_boundary_skip(scan), "{pattern} {options:#x}");
        }
    }
}

/// The skip never runs the CRLF advance for a position the loop would not
/// have tried: a start bitmap with LF but not CR steps over the CR, and
/// the LF after it is tried.
#[test]
fn a_cr_the_scans_step_over_keeps_its_lf() {
    for (pattern, subject, want) in [
        (r"\B([\x00-\x0c])\1?", &b"a\x01a\r\n"[..], (4, 5)),
        (r"\B([\x09-\x0b])\1?", b"a\tb\tb\r\n", (6, 7)),
    ] {
        for newline in [3, 4, 5] {
            let co = CompileOptions {
                newline,
                ..CompileOptions::default()
            };
            let check = |seen: Seen| {
                let (outcome, ov) = seen.expect("no error");
                assert_eq!(outcome.status, cg_pcre2::MatchStatus::Matched, "{pattern}");
                assert_eq!((ov[0], ov[1]), want, "{pattern} newline {newline}");
            };
            let re = Regex::new(pattern.as_bytes(), &co).expect("pattern compiles");
            check(run(&re, subject, 0, &MatchOptions::default()));
            let wide: Vec<u16> = subject.iter().map(|&b| u16::from(b)).collect();
            let pat: Vec<u16> = pattern.bytes().map(u16::from).collect();
            let re = Regex::new(&pat, &co).expect("pattern compiles");
            check(run(&re, &wide, 0, &MatchOptions::default()));
        }
    }
}

/// Every subject of up to five units from a few that matter here (a word
/// character, controls in and out of the bitmaps, CR, LF, a continuation
/// unit), at offsets 0 and 1, with each CRLF-advancing newline.
#[test]
fn short_subjects_exhaustively() {
    const ALPHABET: &[u8] = b"a\x01\t\r\n\xa9";
    let patterns = [
        r"\B([\x00-\x0c])\1?",
        r"\B([\x09-\x0b])\1?",
        r"\b\w+",
        r"\B\C",
    ];
    let mut subjects = vec![Vec::new()];
    let mut last = vec![Vec::new()];
    for _ in 0..5 {
        last = last
            .iter()
            .flat_map(|s: &Vec<u8>| {
                ALPHABET.iter().map(move |&u| {
                    let mut t = s.clone();
                    t.push(u);
                    t
                })
            })
            .collect();
        subjects.extend(last.iter().cloned());
    }
    for pattern in patterns {
        for (options, newline) in [(0, 3), (0, 4), (0, 5), (UTF, 3)] {
            // `\C` does not compile in UTF mode (ABI-031).
            if options & UTF != 0 && pattern.contains(r"\C") {
                continue;
            }
            let co = CompileOptions {
                options,
                newline,
                ..CompileOptions::default()
            };
            let re = Regex::new(pattern.as_bytes(), &co).expect("pattern compiles");
            let mo = MatchOptions {
                options: if options & UTF != 0 { NO_UTF_CHECK } else { 0 },
                ..MatchOptions::default()
            };
            for subject in &subjects {
                for start in 0..subject.len().min(2) {
                    assert_eq!(
                        run(&re, subject, start, &mo),
                        without_boundary_skip(|| run(&re, subject, start, &mo)),
                        "{pattern} {options:#x} newline {newline} {subject:x?} at {start}"
                    );
                }
            }
        }
    }
}
