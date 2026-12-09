//! The compile tier (`engine::Tier`): a pattern the fast tier takes runs
//! its first calls on the full compile's VM program, without the study's
//! start facts, the literal facts or the linear engine. Every such call
//! answers as the full compile's VM does, `leftchar` and `rightchar`
//! (`allusedtext`) included, and `pcre2_pattern_info`'s facts are the full
//! compile's from the first query.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic)]

use cg_pcre2::options::{
    CASELESS, CG_PCRE2_EXTRA_NO_LINEAR, CodeUnitKind, DOTALL, EXTENDED, MULTILINE, NOTEMPTY,
};
use cg_pcre2::{CompileOptions, MatchOptions, MatchState, Regex};

fn compile(pattern: &[u8], options: u32) -> Regex {
    match Regex::new(pattern, &CompileOptions::with_options(options)) {
        Ok(re) => re,
        Err(e) => panic!("{pattern:?}: {e:?}"),
    }
}

/// The full compile of `pattern` with no linear engine, so that every
/// call runs its VM: a fast-tier pattern's tier-up with
/// `CG_PCRE2_EXTRA_NO_LINEAR`.
fn full_vm(pattern: &[u8], options: u32) -> Regex {
    let mut co = CompileOptions::with_options(options);
    co.extra_options |= CG_PCRE2_EXTRA_NO_LINEAR;
    let re = match Regex::new(pattern, &co) {
        Ok(re) => re,
        Err(e) => panic!("{pattern:?}: {e:?}"),
    };
    re.tier_up_for_tests();
    assert!(!re.before_tier_up(), "{pattern:?}: tier-up for tests");
    re
}

/// One call's whole outcome: status, groups, mark, `startchar` and the
/// ovector; then `leftchar` and `rightchar`, which are the full compile's
/// VM's only for a call the fast tier answered (a call that tiers up may
/// run on the linear engine, ABI-013).
fn call(
    re: &Regex,
    st: &mut MatchState,
    subject: &[u8],
    start: usize,
    options: u32,
) -> (String, String) {
    let mut ov = [usize::MAX; 6];
    match re.match_at(
        subject,
        start,
        &MatchOptions::with_options(options),
        st,
        &mut ov,
    ) {
        Ok(m) => (
            format!(
                "{:?} {} {:?} {} {ov:?}",
                m.status, m.captures, m.mark, m.startchar
            ),
            format!("{} {}", m.leftchar, m.rightchar),
        ),
        Err(e) => (format!("{e:?}"), String::new()),
    }
}

/// Whether a fast-tier regex's call `got` answers as the full compile's
/// VM's `want`: wholly when the call stayed on the fast tier (`fast` has not
/// tiered up), else but for `leftchar` and `rightchar`.
fn agrees(fast: &Regex, got: &(String, String), want: &(String, String)) -> bool {
    got.0 == want.0 && (!fast.before_tier_up() || got.1 == want.1)
}

/// The start offsets a sweep calls `s` at: every one, or for a subject
/// longer than 64 units those around `tier_call`'s rest budget (256
/// units from the start offset) and the end.
fn starts(s: &[u8]) -> Vec<usize> {
    let n = s.len();
    if n <= 64 {
        return (0..=n).collect();
    }
    let mut v: Vec<usize> = [
        0,
        n.saturating_sub(257),
        n.saturating_sub(256),
        n.saturating_sub(255),
        n - 1,
        n,
    ]
    .to_vec();
    v.dedup();
    v
}

/// A few of [`starts`]: the first, the middle and the end.
fn some_starts(s: &[u8]) -> Vec<usize> {
    let n = s.len();
    if n > 64 {
        return starts(s);
    }
    let mut v = vec![0, n / 2, n];
    v.sort_unstable();
    v.dedup();
    v
}

/// A subject longer than the fast tier's rest budget, for [`starts`].
fn long_subject() -> Vec<u8> {
    let mut s = vec![b'x'; 290];
    s.extend_from_slice(b"abc\n12-34-5678 user.12@example.com");
    s
}

/// Every call's outcome on `subjects`, with and without `PCRE2_NOTEMPTY`,
/// but `leftchar` and `rightchar`, which depend on the engine that
/// answers (ABI-013).
fn sweep(re: &Regex, subjects: &[&[u8]]) -> Vec<String> {
    let mut st = MatchState::new();
    let mut out = Vec::with_capacity(subjects.len() * 2);
    for s in subjects {
        for o in [0, NOTEMPTY] {
            let mut ov = [usize::MAX; 6];
            let r = re.match_at(s, 0, &MatchOptions::with_options(o), &mut st, &mut ov);
            out.push(match r {
                Ok(m) => format!(
                    "{:?} {} {:?} {} {ov:?}",
                    m.status, m.captures, m.mark, m.startchar
                ),
                Err(e) => format!("{e:?}"),
            });
        }
    }
    out
}

const SUBJECTS: &[&[u8]] = &[
    b"",
    b"abc",
    b"xabcx",
    b"/api/v1/orders/12345",
    b"/api/v1/orders/x",
    b"user.12@example.com",
    b"not-an-email-7",
    b"aaa\nbbb\nabc",
    b"ABC abc AbC",
    b"12-34-5678",
];

/// A `/pattern/modifiers` line of a pcre2test input whose modifiers are
/// only `i m s x`: the pattern and its compile options.
fn testinput_pattern(line: &[u8]) -> Option<(&[u8], u32)> {
    if line.len() < 3 || line[0] != b'/' {
        return None;
    }
    let close = line.iter().rposition(|&b| b == b'/')?;
    if close == 0 || line[1..close].contains(&b'/') {
        return None;
    }
    let mut options = 0;
    for &m in &line[close + 1..] {
        options |= match m {
            b'i' => CASELESS,
            b'm' => MULTILINE,
            b's' => DOTALL,
            b'x' => EXTENDED,
            _ => return None,
        };
    }
    Some((&line[1..close], options))
}

/// A counted repeat of 100 or more: such a pattern's reference runs (the
/// VM with no linear engine, in a debug build) take seconds a call, and its
/// shapes are the smaller counts'.
fn big_count(p: &[u8]) -> bool {
    p.windows(4)
        .any(|w| w[0] == b'{' && w[1..].iter().all(u8::is_ascii_digit))
}

/// The testinput1 and testinput2 patterns the fast tier takes, but
/// [`big_count`] ones.
fn tiered_testinput_patterns() -> Vec<(Vec<u8>, u32)> {
    let root = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../tests/upstream/testdata/"
    );
    let mut out = Vec::new();
    for f in ["testinput1", "testinput2"] {
        let text = std::fs::read(format!("{root}{f}")).unwrap_or_else(|e| panic!("{f}: {e}"));
        for line in text.split(|&b| b == b'\n') {
            let Some((p, options)) = testinput_pattern(line) else {
                continue;
            };
            if !big_count(p)
                && Regex::new(p, &CompileOptions::with_options(options))
                    .is_ok_and(|re| re.fast_tier())
            {
                out.push((p.to_vec(), options));
            }
        }
    }
    out
}

#[test]
fn fast_tier_calls_answer_as_the_full_compiles_vm() {
    let patterns = tiered_testinput_patterns();
    assert!(
        patterns.len() > 1000,
        "patterns the fast tier takes: got = {}, wanted > 1000",
        patterns.len()
    );
    let mut diffs = Vec::new();
    let mut calls = 0usize;
    for (p, options) in &patterns {
        let full = full_vm(p, *options);
        let mut fast = compile(p, *options);
        // The fast compile's start bitmap (the code block's FIRSTBITMAP) is
        // its full compile's, before any tier-up.
        if fast.info_current().first_bitmap != full.info().first_bitmap {
            diffs.push(format!("{}: start bitmap", String::from_utf8_lossy(p)));
        }
        let (mut st_full, mut st_fast) = (MatchState::new(), MatchState::new());
        // The rest budget's edge (a long subject) is the option sweep's: on
        // all these patterns the full compile's VM with no linear engine
        // backtracks for seconds a call on it in a debug build.
        let mut subjects: Vec<&[u8]> = SUBJECTS.to_vec();
        subjects.push(p);
        for s in subjects {
            for (start, o) in some_starts(s)
                .into_iter()
                .flat_map(|at| [(at, 0), (at, NOTEMPTY)])
            {
                // Each call on the fast tier: a pattern that tiered up is
                // compiled again.
                if !fast.before_tier_up() {
                    fast = compile(p, *options);
                }
                let want = call(&full, &mut st_full, s, start, o);
                let got = call(&fast, &mut st_fast, s, start, o);
                assert!(fast.fast_tier(), "{p:?}: fast tier");
                calls += 1;
                if !agrees(&fast, &got, &want) {
                    diffs.push(format!(
                        "{}: {:?} at {start}: got = {got:?}, wanted = {want:?}",
                        String::from_utf8_lossy(p),
                        String::from_utf8_lossy(s)
                    ));
                }
            }
        }
    }
    eprintln!(
        "compile tier: {} patterns, {calls} calls, {} differ",
        patterns.len(),
        diffs.len()
    );
    assert!(
        diffs.is_empty(),
        "fast-tier calls: got = {} differ ({:?}), wanted = none",
        diffs.len(),
        &diffs[..diffs.len().min(12)]
    );
}

#[test]
fn recursions_are_not_fast_tier() {
    // A recursion can loop at one position in an attempt the study's
    // required unit skips: the fast tier would answer ERROR_RECURSELOOP
    // where libpcre2 and the full compile answer no match (#383).
    let cases: &[(&[u8], &[u8])] = &[(br"(?R)THEmmm", b"xxxxxx"), (br"\b(as|(?1)et)zz", b"etx y")];
    for &(p, subject) in cases {
        let re = compile(p, 0);
        assert!(
            !re.fast_tier(),
            "{p:?}: fast tier: got = true, wanted = false"
        );
        let want = call(&full_vm(p, 0), &mut MatchState::new(), subject, 0, 0);
        let got = call(&re, &mut MatchState::new(), subject, 0, 0);
        assert_eq!(got.0, want.0, "{p:?} on {subject:?}: first call");
    }
}

/// The compile options `linear.rs`'s `match_invalid_utf_matches_the_vm`
/// sweeps, each with `PCRE2_UTF | PCRE2_MATCH_INVALID_UTF`.
fn invalid_utf_options() -> Vec<u32> {
    use cg_pcre2::options::{ANCHORED, ENDANCHORED, FIRSTLINE, MATCH_INVALID_UTF, UCP, UTF};
    [
        0,
        CASELESS,
        MULTILINE,
        ANCHORED,
        FIRSTLINE,
        UCP,
        UCP | FIRSTLINE,
        ENDANCHORED,
    ]
    .iter()
    .map(|o| o | UTF | MATCH_INVALID_UTF)
    .collect()
}

/// Subjects with an invalid unit at every offset of a few valid ones, and
/// the subjects #1198 names.
fn invalid_utf_subjects() -> Vec<Vec<u8>> {
    let mut out: Vec<Vec<u8>> = [
        &b"\xffba"[..],
        b"\x80a",
        b"\x80 b_ya",
        b"\xff\nba",
        b"\xffxfoo",
        b"\xffay",
    ]
    .iter()
    .map(|s| s.to_vec())
    .collect();
    for base in [&b"ba_y foo"[..], b"x\nab"] {
        for bad in [&b"\xff"[..], b"\x80", b"\xe2\x82"] {
            for at in 0..=base.len() {
                let mut s = base[..at].to_vec();
                s.extend_from_slice(bad);
                s.extend_from_slice(&base[at..]);
                out.push(s);
            }
        }
    }
    out
}

/// Under `PCRE2_MATCH_INVALID_UTF` the study's start of line (or
/// anchoring) for a leading `.*` is observable: `.*` stops at an invalid
/// unit, so a match from the next fragment's start exists that the study's
/// rule never tries (#1198). The fast tier takes the study's start of
/// line and anchoring under that option (#1199), so it keeps every one of
/// these patterns, and a fresh pattern's first call (no query first)
/// answers as its tiered-up compile, with and without
/// `PCRE2_NO_UTF_CHECK`. The patterns with no leading `*` repeat (`+` and
/// `{2,}` ones included, which the study never reads as a leading `.*`)
/// answer alike too.
#[test]
fn match_invalid_utf_dotstar_answers_alike_before_and_after_tier_up() {
    use cg_pcre2::options::{ANCHORED, NO_UTF_CHECK};
    let patterns: &[&[u8]] = &[
        b".*a",
        b".*y",
        b".*foo",
        b"(?:.*x|.*y)",
        b"(.*a)",
        b"(?m)^a|.*b",
        b".*a|b",
        b".*?a",
        b".*+a",
        b"(?>.*)a",
        b"(?s).*a",
        b"\\N*a",
        b"[\\s\\S]*a",
        b"\\p{Any}*a",
        b"(*NO_START_OPT).*a",
        b".{0,}a",
        b"(?:.*a)+",
        b"a",
        b"a.b",
        b"(?m)^a",
        b"x?foo",
        b".+a",
        b"\\N{2,}a",
        b"\\w+a",
        b"[\\s\\S]+a",
        b"(?:.+x|.+y)",
        b"[a-z]+_y",
    ];
    let subjects = invalid_utf_subjects();
    let mut diffs = Vec::new();
    let mut tiers = Vec::new();
    let mut calls = 0usize;
    for &p in patterns {
        for options in invalid_utf_options() {
            let co = CompileOptions::with_options(options);
            let mut full_co = co.clone();
            full_co.extra_options |= CG_PCRE2_EXTRA_NO_LINEAR;
            let full = Regex::new_tiered_up(p, &full_co).unwrap_or_else(|e| panic!("{p:?}: {e:?}"));
            let up = Regex::new_tiered_up(p, &co).unwrap_or_else(|e| panic!("{p:?}: {e:?}"));
            let fresh = || Regex::new(p, &co).unwrap_or_else(|e| panic!("{p:?}: {e:?}"));
            if !fresh().fast_tier() {
                tiers.push(format!(
                    "{} {options:#x}: fast tier: got = false, wanted = true",
                    String::from_utf8_lossy(p)
                ));
            }
            // The fast tier's start of line and anchoring are the full
            // compile's, before any call or query tiers it up.
            let first = fresh();
            let (got, want) = (first.info_current(), up.info());
            let facts = |i: &cg_pcre2::options::Info| {
                (
                    i.first_code_type == CodeUnitKind::StartOfLine,
                    i.all_options & ANCHORED != 0,
                )
            };
            if facts(got) != facts(want) {
                tiers.push(format!(
                    "{} {options:#x}: (start of line, anchored): got = {:?}, wanted = {:?}",
                    String::from_utf8_lossy(p),
                    facts(got),
                    facts(want)
                ));
            }
            let (mut st_full, mut st_up, mut st_fast) =
                (MatchState::new(), MatchState::new(), MatchState::new());
            for s in &subjects {
                for start in 0..=s.len() {
                    for o in [0, NO_UTF_CHECK] {
                        // A fresh pattern each call: its first call, before
                        // any query or tier-up.
                        let first = fresh();
                        let got = call(&first, &mut st_fast, s, start, o);
                        let want = call(&full, &mut st_full, s, start, o);
                        let tiered = call(&up, &mut st_up, s, start, o);
                        calls += 1;
                        if !agrees(&first, &got, &want) || got.0 != tiered.0 {
                            diffs.push(format!(
                                "{} {options:#x} on {s:x?} at {start} {o:#x}: got = {got:?}, wanted = {want:?} (tiered up {:?})",
                                String::from_utf8_lossy(p),
                                tiered.0
                            ));
                        }
                    }
                }
            }
        }
    }
    eprintln!(
        "match invalid utf dotstar: {} patterns, {calls} calls, {} differ",
        patterns.len(),
        diffs.len()
    );
    assert!(
        diffs.is_empty(),
        "first calls: got = {} differ ({:?}), wanted = none",
        diffs.len(),
        &diffs[..diffs.len().min(12)]
    );
    assert!(tiers.is_empty(), "tiers: {tiers:?}");
}

#[test]
fn answers_alike_before_and_after_tier_up() {
    // Fast-tier patterns, and one the fast tier declines (a verb).
    let cases: &[(&[u8], u32, bool)] = &[
        (br"^/api/v1/orders/[0-9]+$", 0, true),
        (br"(a|b)c", 0, true),
        (br"(?i)abc", 0, true),
        (br"^abc$", MULTILINE, true),
        (br"[a-z.]+@[a-z]+\.com", 0, true),
        (br"(?<n>ab)c\k<n>?", 0, true),
        (br"(\d+)-(\d+?)-\d{4}", 0, true),
        (br"a(*SKIP)bc", 0, false),
    ];
    for &(p, options, tiered) in cases {
        let re = compile(p, options);
        assert_eq!(re.fast_tier(), tiered, "{p:?}: fast tier");
        let first = sweep(&re, SUBJECTS);
        // Past any tier-up budget (2500 units of work).
        for _ in 0..200 {
            sweep(&re, SUBJECTS);
        }
        assert!(!re.before_tier_up(), "{p:?}: tiered up");
        let later = sweep(&re, SUBJECTS);
        assert_eq!(
            first, later,
            "{p:?}: answers: got = changed at tier-up, wanted = the same"
        );
    }
}

#[test]
fn testinput_patterns_answer_alike_before_and_after_tier_up() {
    let mut diffs = Vec::new();
    for (p, options) in tiered_testinput_patterns() {
        let re = compile(&p, options);
        let mut subjects: Vec<&[u8]> = SUBJECTS.to_vec();
        subjects.push(&p);
        let first = sweep(&re, &subjects);
        re.tier_up_for_tests();
        // Past the linear engine's window too (8 calls; a sweep is 22).
        sweep(&re, &subjects);
        if first != sweep(&re, &subjects) {
            diffs.push(String::from_utf8_lossy(&p).into_owned());
        }
    }
    assert!(
        diffs.is_empty(),
        "answers: got = {} patterns changed at tier-up ({:?}), wanted = none",
        diffs.len(),
        &diffs[..diffs.len().min(12)]
    );
}

#[test]
fn pattern_info_is_the_full_compiles() {
    // The study's facts: a first code unit, a start bitmap, a minimum length.
    let cases: &[(&[u8], CodeUnitKind, u32)] = &[
        (br"abc", CodeUnitKind::Fixed, 3),
        (br"(?:ab|cd)e", CodeUnitKind::None, 3),
        (br"x?yz+", CodeUnitKind::None, 2),
    ];
    for &(p, kind, min) in cases {
        let re = compile(p, 0);
        assert!(re.before_tier_up(), "{p:?}: fast tier");
        let info = re.info();
        assert_eq!(info.first_code_type, kind, "{p:?}: first code type");
        assert_eq!(info.min_length, min, "{p:?}: minimum length");
        assert!(!re.before_tier_up(), "{p:?}: info() tiers up");
        let full = full_vm(p, 0);
        assert_eq!(
            re.info().first_bitmap,
            full.info().first_bitmap,
            "{p:?}: start bitmap"
        );
    }
}

/// A fast-tier pattern's first calls run on the fast tier: no path through
/// a match or the code's non-study facts tiers it up early.
#[test]
fn first_calls_stay_on_the_fast_tier() {
    for p in [
        &br"^/api/v1/orders/[0-9]+$"[..],
        br"(?:item|entry)-7-(\d+)(?:-[a-z]+)?",
        br"\*\*(.+?)\*\*",
    ] {
        let re = compile(p, 0);
        assert!(
            re.before_tier_up(),
            "{p:?}: after compile: got = tiered up, wanted = fast tier"
        );
        let _ = re.info_current();
        let _ = re.capture_count();
        sweep(&re, &SUBJECTS[..3]);
        assert!(
            re.before_tier_up(),
            "{p:?}: after three calls: got = tiered up, wanted = fast tier"
        );
        let _ = re.info();
        assert!(
            !re.before_tier_up(),
            "{p:?}: after info(): got = fast tier, wanted = tiered up"
        );
    }
}

/// What tiers a pattern up at once: a partial match, a caller's low limit,
/// a long subject.
#[test]
fn exact_counts_tier_up_at_once() {
    use cg_pcre2::options::PARTIAL_SOFT;
    let mut st = MatchState::new();
    let mut ov = [0usize; 6];
    let re = compile(br"abc", 0);
    let _ = re.match_at(
        b"xab",
        0,
        &MatchOptions::with_options(PARTIAL_SOFT),
        &mut st,
        &mut ov,
    );
    assert!(
        !re.before_tier_up(),
        "partial: got = fast tier, wanted = tiered up"
    );
    let re = compile(br"abc", 0);
    let mut mo = MatchOptions::default();
    mo.limits.match_limit = 1000;
    let _ = re.match_at(b"xabc", 0, &mo, &mut st, &mut ov);
    assert!(
        !re.before_tier_up(),
        "low limit: got = fast tier, wanted = tiered up"
    );
    let re = compile(br"abc", 0);
    let long = vec![b'x'; 300];
    let _ = re.match_at(&long, 0, &MatchOptions::default(), &mut st, &mut ov);
    assert!(
        !re.before_tier_up(),
        "long subject: got = fast tier, wanted = tiered up"
    );
}

/// A compile-option variant for the option sweep: a name and the
/// compile options (the pattern's own `i m s x` bits are added).
fn variants() -> Vec<(&'static str, CompileOptions)> {
    use cg_pcre2::options::*;
    let mut out = Vec::new();
    for (name, bit) in [
        ("ALLOW_EMPTY_CLASS", ALLOW_EMPTY_CLASS),
        ("ALT_BSUX", ALT_BSUX),
        ("ALT_CIRCUMFLEX", ALT_CIRCUMFLEX),
        ("ALT_EXTENDED_CLASS", ALT_EXTENDED_CLASS),
        ("ALT_VERBNAMES", ALT_VERBNAMES),
        ("ANCHORED", ANCHORED),
        ("DOLLAR_ENDONLY", DOLLAR_ENDONLY),
        ("DUPNAMES", DUPNAMES),
        ("ENDANCHORED", ENDANCHORED),
        ("EXTENDED_MORE", EXTENDED_MORE),
        ("FIRSTLINE", FIRSTLINE),
        ("LITERAL", LITERAL),
        ("MATCH_UNSET_BACKREF", MATCH_UNSET_BACKREF),
        ("NEVER_BACKSLASH_C", NEVER_BACKSLASH_C),
        ("NEVER_UCP", NEVER_UCP),
        ("NEVER_UTF", NEVER_UTF),
        ("NO_AUTO_CAPTURE", NO_AUTO_CAPTURE),
        ("NO_AUTO_POSSESS", NO_AUTO_POSSESS),
        ("NO_DOTSTAR_ANCHOR", NO_DOTSTAR_ANCHOR),
        ("NO_START_OPTIMIZE", NO_START_OPTIMIZE),
        ("UCP", UCP),
        ("UNGREEDY", UNGREEDY),
        ("USE_OFFSET_LIMIT", USE_OFFSET_LIMIT),
        ("UTF", UTF),
        ("UTF|UCP", UTF | UCP),
        ("UTF|CASELESS", UTF | CASELESS),
        ("MATCH_INVALID_UTF", MATCH_INVALID_UTF),
        ("UTF|NO_UTF_CHECK", UTF | NO_UTF_CHECK),
    ] {
        out.push((name, CompileOptions::with_options(bit)));
    }
    for (name, extra) in [
        ("EXTRA_MATCH_LINE", EXTRA_MATCH_LINE),
        ("EXTRA_MATCH_WORD", EXTRA_MATCH_WORD),
        ("EXTRA_CASELESS_RESTRICT", EXTRA_CASELESS_RESTRICT),
        ("EXTRA_ASCII_BSD", EXTRA_ASCII_BSD),
        ("EXTRA_ESCAPED_CR_IS_LF", EXTRA_ESCAPED_CR_IS_LF),
        ("EXTRA_BAD_ESCAPE_IS_LITERAL", EXTRA_BAD_ESCAPE_IS_LITERAL),
        ("EXTRA_ALLOW_LOOKAROUND_BSK", EXTRA_ALLOW_LOOKAROUND_BSK),
    ] {
        out.push((
            name,
            CompileOptions {
                extra_options: extra,
                ..CompileOptions::default()
            },
        ));
    }
    for (name, nl) in [("NEWLINE_CR", NEWLINE_CR), ("NEWLINE_NUL", NEWLINE_NUL)] {
        out.push((
            name,
            CompileOptions {
                newline: nl,
                ..CompileOptions::default()
            },
        ));
    }
    out.push((
        "BSR_ANYCRLF",
        CompileOptions {
            bsr: BSR_ANYCRLF,
            ..CompileOptions::default()
        },
    ));
    for (name, flags) in [
        (
            "no OPTIM_AUTO_POSSESS",
            OPTIMIZATION_ALL & !OPTIM_AUTO_POSSESS,
        ),
        (
            "no OPTIM_DOTSTAR_ANCHOR",
            OPTIMIZATION_ALL & !OPTIM_DOTSTAR_ANCHOR,
        ),
        (
            "no OPTIM_START_OPTIMIZE",
            OPTIMIZATION_ALL & !OPTIM_START_OPTIMIZE,
        ),
    ] {
        out.push((
            name,
            CompileOptions {
                optimization_flags: flags,
                ..CompileOptions::default()
            },
        ));
    }
    // Tables of the caller's (`pcre2_set_character_tables`): the C locale's,
    // with `x` and `y` swapped in the lower-case and case-flip maps.
    let mut tables = cg_pcre2::maketables::build(&cg_pcre2::maketables::CLocale);
    tables.swap(usize::from(b'x'), usize::from(b'y'));
    tables.swap(256 + usize::from(b'x'), 256 + usize::from(b'y'));
    out.push((
        "tables",
        CompileOptions {
            tables: Some(std::sync::Arc::new(tables)),
            ..CompileOptions::default()
        },
    ));
    out
}

/// Subjects for the option sweep: [`SUBJECTS`], invalid UTF-8, CR and NUL
/// line ends, and a two-byte character.
const SWEEP_SUBJECTS: &[&[u8]] = &[
    b"ab\xffcd",
    b"\xc3",
    b"x\xe2\x82yabc",
    b"a\rb\r\nc\rabc",
    b"a\0b\0abc\0",
    b"caf\xc3\xa9 abc",
    b"XY xy abc",
    b"\xffba",
    b"\x80 b_ya",
];

/// Every option `fast_ok` takes: each compile option, extra option,
/// newline, `\R` convention, optimization flag and the caller's tables, on
/// every 128th testinput pattern the fast tier takes and every fourth with
/// a lookbehind or `\G`, and two led by `.*`, whose answer under
/// `PCRE2_MATCH_INVALID_UTF` rests on the study's start of line (#1198),
/// with match options
/// that leave the call on the fast tier (`PCRE2_NO_UTF_CHECK` on invalid
/// subjects included). Every fast-tier call answers as the full compile's
/// VM, `leftchar` and `rightchar` included.
#[test]
fn fast_tier_calls_answer_as_the_full_compiles_vm_under_every_option() {
    use cg_pcre2::options::{ANCHORED, NO_UTF_CHECK, NOTBOL, NOTEMPTY_ATSTART, NOTEOL};
    // Every 128th pattern, and every fourth with a lookbehind or `\G`,
    // whose answers depend on the start offset most.
    let offset_sensitive = |p: &[u8]| {
        [&b"(?<="[..], b"(?<!", b"\\G"]
            .iter()
            .any(|k| p.windows(k.len()).any(|w| w == *k))
    };
    let mut patterns: Vec<(Vec<u8>, u32)> = tiered_testinput_patterns()
        .into_iter()
        .enumerate()
        .filter(|(i, (p, _))| i % 128 == 0 || (i % 4 == 0 && offset_sensitive(p)))
        .map(|(_, x)| x)
        .collect();
    patterns.extend([(b".*a".to_vec(), 0), (b"(?:.*x|.*y)".to_vec(), 0)]);
    let mut diffs = Vec::new();
    let mut untaken = Vec::new();
    let long = long_subject();
    let mut calls = 0usize;
    for (name, base) in variants() {
        let mut taken = 0usize;
        for (p, options) in &patterns {
            let mut co = base.clone();
            co.options |= *options;
            let Ok(mut fast) = Regex::new(p, &co) else {
                continue;
            };
            if !fast.fast_tier() {
                continue;
            }
            taken += 1;
            let mut full_co = co.clone();
            full_co.extra_options |= CG_PCRE2_EXTRA_NO_LINEAR;
            let Ok(full) = Regex::new_tiered_up(p, &full_co) else {
                diffs.push(format!(
                    "{name}: {}: the full compile fails",
                    String::from_utf8_lossy(p)
                ));
                continue;
            };
            if fast.info_current().first_bitmap != full.info().first_bitmap {
                diffs.push(format!(
                    "{name}: {}: start bitmap",
                    String::from_utf8_lossy(p)
                ));
            }
            let (mut st_full, mut st_fast) = (MatchState::new(), MatchState::new());
            for s in SUBJECTS
                .iter()
                .chain(SWEEP_SUBJECTS)
                .copied()
                .chain([p.as_slice(), long.as_slice()])
            {
                for (start, o) in starts(s).into_iter().flat_map(|at| {
                    [
                        (at, 0),
                        (at, NOTEMPTY | NOTEMPTY_ATSTART),
                        (at, NOTBOL | NOTEOL | ANCHORED | NO_UTF_CHECK),
                    ]
                }) {
                    if !fast.before_tier_up() {
                        fast = Regex::new(p, &co).unwrap_or_else(|e| panic!("{p:?}: {e:?}"));
                    }
                    let want = call(&full, &mut st_full, s, start, o);
                    let got = call(&fast, &mut st_fast, s, start, o);
                    calls += 1;
                    if !agrees(&fast, &got, &want) {
                        diffs.push(format!(
                            "{name}: {}: {:?} at {start} {o:#x}: got = {got:?}, wanted = {want:?}",
                            String::from_utf8_lossy(p),
                            String::from_utf8_lossy(s)
                        ));
                    }
                }
            }
        }
        if taken == 0 {
            untaken.push(name);
        }
    }
    eprintln!(
        "compile tier, option sweep: {} patterns, {calls} calls, {} differ",
        patterns.len(),
        diffs.len()
    );
    assert!(
        untaken.is_empty(),
        "variants the fast tier took no pattern under: got = {untaken:?}, wanted = none"
    );
    assert!(
        diffs.is_empty(),
        "fast-tier calls: got = {} differ ({:?}), wanted = none",
        diffs.len(),
        &diffs[..diffs.len().min(12)]
    );
}
