//! The driver's literal prefilters (#187, design 4.3 "Driver").
//!
//! - Differential: every pattern of upstream's testinput1, 2, 4 and 5 that
//!   compiles is matched on the VM (`CG_PCRE2_EXTRA_NO_LINEAR`) with the
//!   prefilter and without it (`prefilter::without_prefilter`, the
//!   test-only switch), at every start offset of each test subject and of
//!   random subjects made of the pattern's literals and the test's
//!   subjects (invalid UTF among them, with `MATCH_INVALID_UTF` and with
//!   `NO_UTF_CHECK`). The return code, the ovector, the mark, `startchar`
//!   and the inspected bounds must be identical, except where the run
//!   without the prefilter stops at a limit (ABI-004).
//! - Differential (#347): the same over upstream's DFA files, testinput6
//!   and testinput7, with `pcre2_dfa_match` (`cg_pcre2::dfa::dfa_match`) and
//!   pcre2test's 1000-`int` workspace: the return code, the matches in the
//!   ovector, `startchar` and the inspected bounds, except where the run
//!   without the prefilter stops at a limit or fills the workspace.
//! - Negative: patterns with callouts (automatic and string) or any verb
//!   have no prefilter and give the same callouts and results with the
//!   switch on and off; so do patterns with a recursion or subroutine
//!   call, which upstream can run into `PCRE2_ERROR_RECURSELOOP` at a
//!   position the prefilter would skip (#383); partial matching (hard and soft) gives the same
//!   results; `PCRE2_NO_START_OPTIMIZE` leaves no prefilter, so every
//!   position is an attempt (the automatic callouts' `STARTMATCH` count),
//!   and a limit it reaches is still reported; an invalid subject with
//!   `MATCH_INVALID_UTF`, or with `NO_UTF_CHECK` where a dot covers more
//!   than four units (#361), gives the same results.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic, clippy::expect_used, clippy::unwrap_used)]

use cg_pcre2::codes;
use cg_pcre2::dfa::{DFA_SHORTEST, dfa_match};
use cg_pcre2::options::*;
use cg_pcre2::prefilter::{has_prefilter, without_prefilter};
use cg_pcre2::vm::callout::STARTMATCH;
use cg_pcre2::vm::{CalloutBlock, CalloutHandler};
use cg_pcre2::{CompileOptions, MatchOptions, MatchState, MatchStatus, Regex};
use cg_pcre2_testdata::vm::MATCH_BITS;
use cg_pcre2_testdata::{Block, CompileExpect, EXTRA_BITS, Modifier, bit, load};

const COMPILE_BITS: &[(&str, u32)] = &[
    ("allow_empty_class", ALLOW_EMPTY_CLASS),
    ("alt_bsux", ALT_BSUX),
    ("alt_circumflex", ALT_CIRCUMFLEX),
    ("alt_extended_class", ALT_EXTENDED_CLASS),
    ("alt_verbnames", ALT_VERBNAMES),
    ("anchored", ANCHORED),
    ("auto_callout", AUTO_CALLOUT),
    ("caseless", CASELESS),
    ("dollar_endonly", DOLLAR_ENDONLY),
    ("dotall", DOTALL),
    ("dupnames", DUPNAMES),
    ("endanchored", ENDANCHORED),
    ("extended", EXTENDED),
    ("extended_more", EXTENDED_MORE),
    ("firstline", FIRSTLINE),
    ("literal", LITERAL),
    ("match_invalid_utf", MATCH_INVALID_UTF),
    ("match_unset_backref", MATCH_UNSET_BACKREF),
    ("multiline", MULTILINE),
    ("never_backslash_c", NEVER_BACKSLASH_C),
    ("never_ucp", NEVER_UCP),
    ("never_utf", NEVER_UTF),
    ("no_auto_capture", NO_AUTO_CAPTURE),
    ("no_auto_possess", NO_AUTO_POSSESS),
    ("no_dotstar_anchor", NO_DOTSTAR_ANCHOR),
    ("no_start_optimize", NO_START_OPTIMIZE),
    ("ucp", UCP),
    ("ungreedy", UNGREEDY),
    ("use_offset_limit", USE_OFFSET_LIMIT),
    ("utf", UTF),
];

/// Modifiers that do not change how a pattern matches.
const NO_EFFECT: &[&str] = &[
    "aftertext",
    "allaftertext",
    "allcaptures",
    "allusedtext",
    "altglobal",
    "bincode",
    "callout_info",
    "debug",
    "expand",
    "framesize",
    "fullbincode",
    "global",
    "hex",
    "info",
    "jit",
    "jitstack",
    "mark",
    "no_jit",
    "startchar",
    "subject_literal",
    "use_length",
    "copy_matched_subject",
    "callout_none",
    "zero_terminate",
];

/// The compile options a block asks for, or `None` if it uses a modifier
/// this test does not model.
fn compile_options(block: &Block, mods: &[Modifier]) -> Option<CompileOptions> {
    let mut co = CompileOptions::default();
    let mut newline_set = false;
    for m in mods {
        if let Some(b) = bit(COMPILE_BITS, m.name) {
            if m.name == "extended" && m.short && co.options & EXTENDED != 0 {
                co.options = (co.options & !EXTENDED) | EXTENDED_MORE;
            } else if m.off {
                co.options &= !b;
            } else {
                co.options |= b;
            }
        } else if let Some(b) = bit(EXTRA_BITS, m.name) {
            if m.off {
                co.extra_options &= !b;
            } else {
                co.extra_options |= b;
            }
        } else if m.name == "newline" {
            let names = ["default", "cr", "lf", "crlf", "any", "anycrlf", "nul"];
            let value = m.value.as_deref()?;
            let nl = names.iter().position(|n| n.eq_ignore_ascii_case(value))?;
            newline_set = nl != 0;
            co.newline = if nl == 0 { 2 } else { u32::try_from(nl).ok()? };
        } else if m.name == "bsr" {
            let value = m.value.as_deref()?;
            co.bsr = if value.eq_ignore_ascii_case("anycrlf") {
                2
            } else {
                1
            };
        } else if !NO_EFFECT.contains(&m.name) {
            return None;
        }
    }
    if !newline_set && block.newline_default != 0 {
        co.newline = block.newline_default;
    }
    if block.forbid_utf && co.options & LITERAL == 0 {
        co.options |= NEVER_UTF | NEVER_UCP;
    }
    co.extra_options |= CG_PCRE2_EXTRA_NO_LINEAR;
    Some(co)
}

/// Which matcher a differential run compares.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Matcher {
    /// `pcre2_match` on the VM.
    Vm,
    /// `pcre2_dfa_match`.
    Dfa,
}

/// The match options and start offset of a subject, or `None` if it uses
/// a modifier this test does not model.
fn match_options<'a>(
    mods: impl Iterator<Item = &'a Modifier>,
    matcher: Matcher,
) -> Option<(MatchOptions, usize)> {
    // The default limits: the prefilter is off below them.
    let mut mo = MatchOptions::default();
    let mut offset = 0;
    for m in mods {
        if matcher == Matcher::Dfa && m.name == "dfa_shortest" {
            if m.off {
                mo.options &= !DFA_SHORTEST;
            } else {
                mo.options |= DFA_SHORTEST;
            }
        } else if matcher == Matcher::Dfa && m.name == "dfa" {
            // The DFA files run with `-dfa` already.
        } else if let Some(b) = bit(MATCH_BITS, m.name) {
            if m.off {
                mo.options &= !b;
            } else {
                mo.options |= b;
            }
        } else if m.name == "offset" || m.name == "startoffset" {
            offset = usize::try_from(m.number()?).ok()?;
        } else if m.name == "offset_limit" {
            mo.limits.offset_limit = usize::try_from(m.number()?).ok()?;
        } else if m.name == "ovector" {
            // Both runs get room for every group.
        } else if !NO_EFFECT.contains(&m.name) {
            return None;
        }
    }
    Some((mo, offset))
}

/// One match: the error code and offset, or the status, the capture count,
/// the ovector, the mark, `startchar` and the inspected bounds.
type Res = Result<
    (
        MatchStatus,
        u32,
        Vec<usize>,
        Option<usize>,
        usize,
        usize,
        usize,
    ),
    (i32, usize),
>;

fn run(re: &Regex, subject: &[u8], start: usize, mo: &MatchOptions) -> Res {
    let pairs = re.capture_count() as usize + 1;
    let mut ov = vec![0xdead_beef; 2 * pairs];
    let mut st = MatchState::new();
    match re.match_at(subject, start, mo, &mut st, &mut ov) {
        Ok(o) => Ok((
            o.status,
            o.captures,
            ov,
            o.mark,
            o.startchar,
            o.leftchar,
            o.rightchar,
        )),
        Err(e) => Err((e.code, e.offset)),
    }
}

/// The `pcre2_dfa_match` workspace, in `int`s: pcre2test's.
const DFA_WORKSPACE: usize = 1000;

/// One DFA match, as [`run`]: the error code and offset, or the status,
/// the match count, the ovector (16 pairs), no mark, `startchar` and the
/// inspected bounds.
fn run_dfa(re: &Regex, subject: &[u8], start: usize, mo: &MatchOptions) -> Res {
    let mut ws = vec![0i32; DFA_WORKSPACE];
    let mut ov = vec![0xdead_beef; 32];
    match dfa_match(re, subject, start, mo, &mut ws, &mut ov, None) {
        Ok(o) => Ok((
            o.status,
            o.count,
            ov,
            None,
            o.startchar,
            o.leftchar,
            o.rightchar,
        )),
        Err(e) => Err((e.code, e.offset)),
    }
}

/// A limit error: where the runs may differ (ABI-004), a full DFA
/// workspace among them.
fn is_limit(r: &Res) -> bool {
    matches!(r, Err((c, _)) if [
        codes::ERROR_MATCHLIMIT,
        codes::ERROR_DEPTHLIMIT,
        codes::ERROR_HEAPLIMIT,
        codes::ERROR_DFA_WSSIZE,
    ]
    .contains(c))
}

/// xorshift64*: reproducible random subjects without a dependency.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }
    fn below(&mut self, n: usize) -> usize {
        usize::try_from(self.next() % u64::try_from(n.max(1)).unwrap()).unwrap()
    }
}

#[derive(Default, Debug)]
struct Counts {
    patterns: usize,
    prefiltered: usize,
    matches: usize,
    prefiltered_matches: usize,
}

/// Random subjects for `re`: pieces of its literals and of the test's
/// subjects, with newlines, an invalid UTF-8 byte and other units between.
fn random_subjects(re: &Regex, tests: &[Vec<u8>], rng: &mut Rng) -> Vec<Vec<u8>> {
    let lits = &re.literals();
    let mut pieces: Vec<Vec<u8>> = Vec::new();
    if let Some(p) = &lits.prefixes {
        pieces.extend(p.iter().map(|l| l.as_bytes().to_vec()));
    }
    if let Some(r) = &lits.required {
        pieces.push(r.bytes.as_bytes().to_vec());
    }
    for t in tests {
        if !t.is_empty() {
            let a = rng.below(t.len());
            let b = (a + 1 + rng.below(6)).min(t.len());
            pieces.push(t[a..b].to_vec());
        }
    }
    for unit in [&b"a"[..], b"\n", b"\r\n", b" ", b"0", b"\xff", b"\xc3\xa9"] {
        pieces.push(unit.to_vec());
    }
    (0..4)
        .map(|_| {
            let mut s = Vec::new();
            for _ in 0..rng.below(8) {
                s.extend_from_slice(&pieces[rng.below(pieces.len())]);
            }
            s
        })
        .collect()
}

/// Compares the runs with and without the prefilter at every offset of
/// `subject` (or only at `offset` for a long one).
#[allow(clippy::too_many_arguments)]
fn compare(
    re: &Regex,
    subject: &[u8],
    offset: usize,
    mo: &MatchOptions,
    what: &dyn Fn() -> String,
    counts: &mut Counts,
    prefiltered: bool,
    matcher: Matcher,
    failures: &mut Vec<String>,
) {
    let run = match matcher {
        Matcher::Vm => run,
        Matcher::Dfa => run_dfa,
    };
    let starts: Vec<usize> = if subject.len() <= 256 {
        (0..=subject.len()).collect()
    } else {
        vec![offset]
    };
    for start in starts {
        if start > subject.len() {
            continue;
        }
        counts.matches += 1;
        if prefiltered {
            counts.prefiltered_matches += 1;
        }
        let want = without_prefilter(|| run(re, subject, start, mo));
        if is_limit(&want) {
            continue;
        }
        let got = run(re, subject, start, mo);
        if got != want {
            failures.push(format!(
                "{} {:?} offset {start} options {:#x}: with {got:?}, without {want:?}",
                what(),
                String::from_utf8_lossy(subject),
                mo.options,
            ));
        }
    }
}

fn differential(file: u32, matcher: Matcher, counts: &mut Counts, failures: &mut Vec<String>) {
    let tf = load(file).unwrap();
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15 ^ u64::from(file));
    for block in &tf.blocks {
        if block.compile != CompileExpect::Compiled {
            continue;
        }
        let (Ok(pattern), Ok(mods)) = (&block.pattern, &block.modifiers) else {
            continue;
        };
        let Some(co) = compile_options(block, mods) else {
            continue;
        };
        let Ok(re) = Regex::new(pattern, &co) else {
            continue;
        };
        counts.patterns += 1;
        let prefiltered = has_prefilter(&re);
        if prefiltered {
            counts.prefiltered += 1;
        }
        let utf = re.info().all_options & UTF != 0;
        let what = |line: usize| {
            format!(
                "testinput{file}:{} /{}/ subject line {line}",
                block.line,
                String::from_utf8_lossy(pattern)
            )
        };
        let mut tests = Vec::new();
        for s in &block.subjects {
            let Ok(line) = &s.parsed else { continue };
            let Some((mo, offset)) =
                match_options(s.defaults.iter().chain(&line.modifiers), matcher)
            else {
                continue;
            };
            let Ok(subject) = line.encode(utf) else {
                continue;
            };
            compare(
                &re,
                &subject,
                offset,
                &mo,
                &|| what(s.line),
                counts,
                prefiltered,
                matcher,
                failures,
            );
            tests.push(subject);
        }
        if !prefiltered {
            continue;
        }
        let mut options = vec![MatchOptions::default()];
        if utf && re.info().all_options & MATCH_INVALID_UTF == 0 {
            options.push(MatchOptions::with_options(NO_UTF_CHECK));
        }
        for subject in random_subjects(&re, &tests, &mut rng) {
            for mo in &options {
                compare(
                    &re,
                    &subject,
                    0,
                    mo,
                    &|| what(0),
                    counts,
                    prefiltered,
                    matcher,
                    failures,
                );
            }
        }
    }
}

#[test]
fn prefilter_changes_no_result_on_upstream_tests() {
    let mut failures = Vec::new();
    for file in [1, 2, 4, 5] {
        let mut counts = Counts::default();
        differential(file, Matcher::Vm, &mut counts, &mut failures);
        println!("testinput{file}: {counts:?}");
        assert!(
            counts.prefiltered * 10 > counts.patterns,
            "testinput{file}: {counts:?}"
        );
        assert!(
            counts.prefiltered_matches > 1000,
            "testinput{file}: {counts:?}"
        );
    }
    for f in failures.iter().take(50) {
        println!("{f}");
    }
    assert!(failures.is_empty(), "{} differences", failures.len());
}

#[test]
fn prefilter_changes_no_dfa_result_on_upstream_tests() {
    let mut failures = Vec::new();
    for file in [6, 7] {
        let mut counts = Counts::default();
        differential(file, Matcher::Dfa, &mut counts, &mut failures);
        println!("testinput{file}: {counts:?}");
        assert!(
            counts.prefiltered * 10 > counts.patterns,
            "testinput{file}: {counts:?}"
        );
        assert!(
            counts.prefiltered_matches > 1000,
            "testinput{file}: {counts:?}"
        );
    }
    for f in failures.iter().take(50) {
        println!("{f}");
    }
    assert!(failures.is_empty(), "{} differences", failures.len());
}

/// Records every callout: number, position, attempt start and flags.
#[derive(Default)]
struct Recorder(Vec<(u32, usize, usize, u32)>);

impl CalloutHandler for Recorder {
    fn callout(&mut self, block: &CalloutBlock<'_>) -> i32 {
        self.0.push((
            block.number,
            block.current_position,
            block.start_match,
            block.flags,
        ));
        0
    }
}

/// The result and the callouts of one match.
fn traced(re: &Regex, subject: &[u8], mo: &MatchOptions) -> (Res, Vec<(u32, usize, usize, u32)>) {
    let pairs = re.capture_count() as usize + 1;
    let mut ov = vec![0; 2 * pairs];
    let mut rec = Recorder::default();
    let r = re
        .match_with_callout(
            subject,
            0,
            mo,
            &mut MatchState::new(),
            &mut ov,
            Some(&mut rec),
        )
        .map(|o| {
            (
                o.status,
                o.captures,
                ov.clone(),
                o.mark,
                o.startchar,
                o.leftchar,
                o.rightchar,
            )
        })
        .map_err(|e| (e.code, e.offset));
    (r, rec.0)
}

fn compile(pattern: &[u8], options: u32) -> Regex {
    let co = CompileOptions {
        extra_options: CG_PCRE2_EXTRA_NO_LINEAR,
        ..CompileOptions::with_options(options)
    };
    Regex::new(pattern, &co).unwrap_or_else(|e| panic!("{pattern:?}: {e:?}"))
}

// Negative: a callout point (automatic or written) or any verb leaves the
// pattern without a prefilter, and the callouts and results are the same
// with the switch on and off. The same patterns without the callout or
// the verb have one.
#[test]
fn callouts_and_verbs_turn_the_prefilter_off() {
    let subject = b"xx abcd abce abd xyz abcdef";
    let cases: &[(&[u8], u32, &[u8])] = &[
        (b"abc\\w+", AUTO_CALLOUT, b"abc\\w+"),
        (b"(?C1)abc\\w+", 0, b"abc\\w+"),
        (b"(?C'text')ab[cd]e", 0, b"ab[cd]e"),
        (b"(?(?C2)(?=abc)abc|abd)", 0, b"abc|abd"),
        (b"(*MARK:A)abc|xyz", 0, b"abc|xyz"),
        (b"abc(*COMMIT)d", 0, b"abcd"),
        (b"ab(*PRUNE)ce", 0, b"abce"),
        (b"ab(*SKIP)ce", 0, b"abce"),
        (b"ab(*SKIP:A)ce", 0, b"abce"),
        (b"(?:abc(*THEN)e|abd)", 0, b"(?:abce|abd)"),
        (b"abc(*ACCEPT)def", 0, b"abcdef"),
        (b"abq|xy(*FAIL)|abd", 0, b"abq|abd"),
        (b"(*:N)ab(*F)|abd", 0, b"abd"),
    ];
    for &(pattern, options, plain) in cases {
        let re = compile(pattern, options);
        assert!(
            !has_prefilter(&re),
            "{:?}",
            String::from_utf8_lossy(pattern)
        );
        assert!(
            has_prefilter(&compile(plain, 0)),
            "{:?}",
            String::from_utf8_lossy(plain)
        );
        for mo in [
            MatchOptions::default(),
            MatchOptions::with_options(PARTIAL_SOFT),
        ] {
            let with = traced(&re, subject, &mo);
            let without = without_prefilter(|| traced(&re, subject, &mo));
            assert_eq!(with, without, "{:?}", String::from_utf8_lossy(pattern));
            if options == AUTO_CALLOUT || pattern.starts_with(b"(?C") {
                assert!(!with.1.is_empty());
            }
        }
    }
}

// Negative: a recursion or subroutine call leaves the pattern without a
// prefilter (#383). A call can loop at one position, which upstream, which
// checks only the required code unit (here the last `m`, or `z`), reaches
// in an attempt the prefilter would skip for its whole required literal:
// libpcre2 10.49 returns PCRE2_ERROR_RECURSELOOP for each of these, with
// and without (*NO_START_OPT). The same patterns without the call have one.
#[test]
fn recursion_turns_the_prefilter_off() {
    let cases: &[(&[u8], &[u8], &[u8])] = &[
        (b"(?R)THEmmm", b"mmmmmm", b"THEmmm"),
        (b"\\b(as|(?1)et)zz", b"etx z", b"\\b(as|et)zz"),
        (b"(?R)(?:T)HEmmm", b"mmmmmm", b"(?:T)HEmmm"),
        (b"(?=)(?R)THEmmm", b"mmmmmm", b"(?=)THEmmm"),
        (b"(?&n)(?<n>x?(?1))THEmmm", b"mmmmmm", b"(?<n>x?)THEmmm"),
        (b"(?R)THEmmm|x^y", b"mmmmmm", b"THEmmm|x^y"),
    ];
    for &(pattern, subject, plain) in cases {
        let name = String::from_utf8_lossy(pattern);
        assert!(
            has_prefilter(&compile(plain, 0)),
            "{:?}",
            String::from_utf8_lossy(plain)
        );
        let res: Vec<Regex> = vec![
            compile(pattern, 0),
            Regex::new(pattern, &CompileOptions::default()).unwrap(),
        ];
        for re in &res {
            assert!(!has_prefilter(re), "{name:?}");
            let mo = MatchOptions::default();
            for start in 0..=subject.len() {
                let with = run(re, subject, start, &mo);
                let without = without_prefilter(|| run(re, subject, start, &mo));
                assert_eq!(with, without, "{name:?} {start}");
            }
            assert_eq!(
                run(re, subject, 0, &mo),
                Err((codes::ERROR_RECURSELOOP, 0)),
                "{name:?}"
            );
        }
    }
    // A recursion that consumes before it calls again loses the prefilter
    // too, and gives the same results.
    let re = compile(b"\\((?:[^()]|(?R))*\\)xyz", 0);
    assert!(!has_prefilter(&re));
    let r = run(&re, b"(a(b)xyzc)xyz", 0, &MatchOptions::default());
    assert!(matches!(r, Ok((MatchStatus::Matched, ..))), "{r:?}");
}

// Negative: partial matching, hard and soft, gives the same results with
// and without the prefilter, at every offset of subjects that end inside
// a possible match.
#[test]
fn partial_matching_is_unchanged() {
    for (pattern, subjects) in [
        (
            &b"abc\\d+xyz"[..],
            &[&b"xxabc12xy"[..], b"abc1xyz abc2x", b"ab", b"zzzabc", b""][..],
        ),
        (
            b"(?<=x)foo|bar\\b",
            &[b"xfo", b"ba", b"x foo bar", b"fooba"],
        ),
        (b"\\w+@example", &[b"me@exam", b"a@b me@example", b"@"]),
    ] {
        let re = compile(pattern, 0);
        assert!(has_prefilter(&re), "{:?}", String::from_utf8_lossy(pattern));
        for subject in subjects {
            for flags in [PARTIAL_HARD, PARTIAL_SOFT, PARTIAL_HARD | PARTIAL_SOFT] {
                let mo = MatchOptions::with_options(flags);
                for start in 0..=subject.len() {
                    let with = run(&re, subject, start, &mo);
                    let without = without_prefilter(|| run(&re, subject, start, &mo));
                    assert_eq!(
                        with,
                        without,
                        "{:?} {:?} {start} {flags:#x}",
                        String::from_utf8_lossy(pattern),
                        String::from_utf8_lossy(subject)
                    );
                }
            }
        }
    }
    // Some of them are partial matches the prefilter would have skipped.
    let re = compile(b"abc\\d+xyz", 0);
    let r = run(
        &re,
        b"xxabc12xy",
        0,
        &MatchOptions::with_options(PARTIAL_HARD),
    );
    assert!(matches!(r, Ok((MatchStatus::Partial, ..))), "{r:?}");
}

// Negative: with PCRE2_NO_START_OPTIMIZE (the option, the pattern item or
// pcre2_set_optimize) a pattern has no literal facts and no prefilter, so
// every position is an attempt: an automatic callout reports STARTMATCH
// once per position. A limit an attempt at a skipped position reaches is
// then reported, where the prefilter gives a no-match (ABI-004), and so it
// is with a limit lowered below the default, where the prefilter is off.
#[test]
fn no_start_optimize_attempts_every_position() {
    // No first code unit or start bitmap, so the prefilter runs before
    // the first attempt; about 2^29 match calls for that attempt, over the
    // default limit.
    let pattern = b".(?:a+)+xyz";
    let subject = [&[b'a'; 30][..], b"z"].concat();
    let subject = &subject[..];
    let on = compile(pattern, 0);
    assert!(has_prefilter(&on));
    let off = [
        compile(pattern, NO_START_OPTIMIZE),
        compile(b"(*NO_START_OPT).(?:a+)+xyz", 0),
        Regex::new(
            pattern,
            &CompileOptions {
                extra_options: CG_PCRE2_EXTRA_NO_LINEAR,
                optimization_flags: OPTIMIZATION_ALL & !OPTIM_START_OPTIMIZE,
                ..CompileOptions::default()
            },
        )
        .unwrap(),
    ];
    // The required code unit `z` is present, so only the prefilter (the
    // literal `xyz` is absent) stops before the catastrophic attempts.
    let default = MatchOptions::default();
    assert!(matches!(
        run(&on, subject, 0, &default),
        Ok((MatchStatus::NoMatch, ..))
    ));
    // Without memoization (#192), which answers it with the default limits
    // (ABI-021).
    cg_pcre2::vm::memo::set_mode(cg_pcre2::vm::memo::Mode::Off);
    let unfiltered = without_prefilter(|| run(&on, subject, 0, &default));
    cg_pcre2::vm::memo::set_mode(cg_pcre2::vm::memo::Mode::Auto);
    assert_eq!(unfiltered, Err((codes::ERROR_MATCHLIMIT, 0)));
    // A lowered limit (any of the three, or the pattern's) keeps every
    // attempt; a raised one does not.
    let mut mo = MatchOptions::default();
    mo.limits.match_limit = 10_000;
    assert_eq!(run(&on, subject, 0, &mo), Err((codes::ERROR_MATCHLIMIT, 0)));
    let mut lowered = MatchOptions::default();
    lowered.limits.depth_limit = 10;
    assert_eq!(
        run(&on, subject, 0, &lowered),
        Err((codes::ERROR_DEPTHLIMIT, 0))
    );
    let pattern_limit = compile(b"(*LIMIT_DEPTH=10).(?:a+)+xyz", 0);
    assert!(has_prefilter(&pattern_limit));
    assert_eq!(
        run(&pattern_limit, subject, 0, &default),
        Err((codes::ERROR_DEPTHLIMIT, 0))
    );
    let mut raised = MatchOptions::default();
    raised.limits.match_limit = u32::MAX;
    raised.limits.depth_limit = u32::MAX;
    raised.limits.heap_limit = u32::MAX;
    assert!(matches!(
        run(&on, subject, 0, &raised),
        Ok((MatchStatus::NoMatch, ..))
    ));
    for re in &off {
        assert!(!has_prefilter(re));
        assert_eq!(re.literals(), Default::default());
        assert_eq!(run(re, subject, 0, &mo), Err((codes::ERROR_MATCHLIMIT, 0)));
    }
    let auto = compile(b"abc\\d", AUTO_CALLOUT | NO_START_OPTIMIZE);
    let subject = b"xx abc abd x";
    let (r, calls) = traced(&auto, subject, &MatchOptions::default());
    assert!(matches!(r, Ok((MatchStatus::NoMatch, ..))));
    let starts: Vec<usize> = calls
        .iter()
        .filter(|c| c.3 & STARTMATCH != 0)
        .map(|c| c.2)
        .collect();
    assert_eq!(starts, (0..=subject.len()).collect::<Vec<_>>());
}

// Negative: MATCH_INVALID_UTF matches each valid fragment in turn; the
// prefilter searches within each, so a literal split by an invalid
// sequence never matches, and every result equals the one without it.
#[test]
fn invalid_utf_fragments_give_the_same_results() {
    let subjects: &[&[u8]] = &[
        b"ab\xffcd abcd",
        b"ab\xffcd",
        b"\xff\xfeabcd\xff",
        b"x\xc3\xa9abc\xc3d\x80abcd",
        b"abc\xe2\x82",
        b"\x80\x80abcd",
    ];
    for pattern in [&b"abcd"[..], b"(?<=\\xe9)abc|cd\\b", b"b?cd$", b"\\w+abcd"] {
        let re = compile(pattern, UTF | MATCH_INVALID_UTF);
        assert!(has_prefilter(&re), "{:?}", String::from_utf8_lossy(pattern));
        for subject in subjects {
            for start in 0..=subject.len() {
                let mo = MatchOptions::default();
                let with = run(&re, subject, start, &mo);
                let without = without_prefilter(|| run(&re, subject, start, &mo));
                assert_eq!(
                    with,
                    without,
                    "{:?} {:?} {start}",
                    String::from_utf8_lossy(pattern),
                    subject.escape_ascii().to_string()
                );
            }
        }
    }
    let re = compile(b"abcd", UTF | MATCH_INVALID_UTF);
    let r = run(&re, b"ab\xffcd abcd", 0, &MatchOptions::default());
    assert!(
        matches!(&r, Ok((MatchStatus::Matched, _, ov, ..)) if ov[..2] == [6, 10]),
        "{r:?}"
    );
}

// The CRLF advance and the offset limit with the prefilter, on the VM and
// the DFA: a candidate right after a CR is the LF the advance skips, and a
// candidate past the offset limit ends the search.
#[test]
fn crlf_and_offset_limit_are_kept() {
    // CRLF, ANY, ANYCRLF and LF.
    for newline in [3, 4, 5, 2] {
        let co = CompileOptions {
            extra_options: CG_PCRE2_EXTRA_NO_LINEAR,
            newline,
            ..CompileOptions::with_options(USE_OFFSET_LIMIT)
        };
        for pattern in [&b"[\\s]ab"[..], b"\\sab\\b", b"(?<=\\r)\\nab", b"\\x0aab"] {
            let re = Regex::new(pattern, &co).unwrap();
            for subject in [&b"x\r\nab"[..], b"\r\nab", b"\r\r\nab\nab", b"\n\nab"] {
                for limit in [UNSET, 0, 1, 2, 3] {
                    for start in 0..=subject.len() {
                        let mut mo = MatchOptions::default();
                        mo.limits.offset_limit = limit;
                        // `pcre2_match` and `pcre2_dfa_match` (#347).
                        for run in [run, run_dfa] {
                            let with = run(&re, subject, start, &mo);
                            let without = without_prefilter(|| run(&re, subject, start, &mo));
                            assert_eq!(
                                with,
                                without,
                                "{:?} nl {newline} {:?} {start} limit {limit}",
                                String::from_utf8_lossy(pattern),
                                subject.escape_ascii().to_string()
                            );
                        }
                    }
                }
            }
        }
    }
}

// Negative (#361): on a subject passed with NO_UTF_CHECK, a UTF-mode `.`
// or `\N` takes every continuation unit after its first, so it can cover
// more than four units. The prefilter skips no position the VM would
// match at, and every result equals the one without it.
#[test]
fn unchecked_invalid_subjects_give_the_same_results() {
    let subjects: &[&[u8]] = &[
        b"\xf0\x9f\x98\x80\xbf\xbfax",
        b"\xe2\x82\xac\xbf\xbf\xbfax",
        b"\xc3\xa9\xbf\xbfax",
        b"\xf0\x9f\x98\x80\xbf\xbfabx",
        b"x\xc3\xbf\xbf\xbf\xbf\xbf\xbf\xbfabab",
        b"\xf8\x80\x80\x80\x80abx",
        b"\xfc\x80\x80\x80\x80\x80abx",
        b"\xbf\xbfab\xc3\xa9\x80\x80\x80\x80\x80ab",
    ];
    let patterns: &[&[u8]] = &[
        b".a",
        b"\\Nab",
        b".{2}ab",
        b"(?s).a",
        b"x.{0,2}ab",
        b"(?:.|\\x{e9})ab",
        b"\\p{Any}ab",
        b"[^x]ab",
        b"\\Xab",
    ];
    let mo = MatchOptions {
        options: NO_UTF_CHECK,
        ..MatchOptions::default()
    };
    for pattern in patterns {
        let re = compile(pattern, UTF);
        assert!(has_prefilter(&re), "{:?}", String::from_utf8_lossy(pattern));
        for subject in subjects {
            for start in 0..=subject.len() {
                let with = run(&re, subject, start, &mo);
                let without = without_prefilter(|| run(&re, subject, start, &mo));
                assert_eq!(
                    with,
                    without,
                    "{:?} {:?} {start}",
                    String::from_utf8_lossy(pattern),
                    subject.escape_ascii().to_string()
                );
            }
        }
    }
    // The issue's case: the dot takes the emoji and two stray continuation
    // units, as it does with start-of-match optimization off.
    let subject = b"\xf0\x9f\x98\x80\xbf\xbfax";
    for pattern in [&b".a"[..], b"(*NO_START_OPT).a"] {
        let r = run(&compile(pattern, UTF), subject, 0, &mo);
        assert!(
            matches!(&r, Ok((MatchStatus::Matched, _, ov, ..)) if ov[..2] == [0, 7]),
            "{:?}: {r:?}",
            String::from_utf8_lossy(pattern)
        );
    }
}

// Negative (#347): pcre2_dfa_match skips with the prefilter only under the
// VM's conditions and a workspace of at least 1000 ints. The attempt at the
// start of this subject fills even a 1000-int workspace, which is reported
// wherever the prefilter is off; with it, `xyz` is absent and no attempt
// is made. (The required code unit `z` is present, so upstream's own scans
// do not stop the search.)
#[test]
fn dfa_prefilter_keeps_the_workspace_and_the_limits() {
    const P: &str = "(?:.{1,9}){1,30}xyz";
    let subject = [&[b'a'; 300][..], b" q z"].concat();
    let dfa = |re: &Regex, ws: usize, mo: &MatchOptions| {
        let mut w = vec![0i32; ws];
        let mut ov = vec![0usize; 4];
        dfa_match(re, &subject, 0, mo, &mut w, &mut ov, None)
            .map(|o| o.status)
            .map_err(|e| e.code)
    };
    let re = compile(P.as_bytes(), 0);
    assert!(has_prefilter(&re));
    let default = MatchOptions::default();
    let full = Err(codes::ERROR_DFA_WSSIZE);
    assert_eq!(dfa(&re, 1000, &default), Ok(MatchStatus::NoMatch));
    assert_eq!(without_prefilter(|| dfa(&re, 1000, &default)), full);
    // A larger workspace or raised limits keep the prefilter.
    assert_eq!(dfa(&re, 4000, &default), Ok(MatchStatus::NoMatch));
    let mut raised = MatchOptions::default();
    raised.limits.match_limit = u32::MAX;
    raised.limits.heap_limit = u32::MAX;
    assert_eq!(dfa(&re, 1000, &raised), Ok(MatchStatus::NoMatch));
    // Off, each on its own with the 1000-int workspace and the default
    // limits: start optimization off, partial matching, anchoring and
    // FIRSTLINE. Each makes the attempt at 0, which fills the workspace.
    let off: &[(String, u32, u32)] = &[
        (P.into(), 0, PARTIAL_SOFT),
        (P.into(), 0, PARTIAL_HARD),
        (P.into(), 0, ANCHORED),
        (P.into(), ANCHORED, 0),
        (P.into(), FIRSTLINE, 0),
        (P.into(), NO_START_OPTIMIZE, 0),
        (format!("(*NO_START_OPT){P}"), 0, 0),
    ];
    for (p, co, mo) in off {
        let re = compile(p.as_bytes(), *co);
        let mo = MatchOptions::with_options(*mo);
        assert_eq!(dfa(&re, 1000, &mo), full, "{p} {co:#x} {:#x}", mo.options);
    }
    // A smaller workspace: the same attempt, reported.
    assert_eq!(dfa(&re, 500, &default), full);
    // A lowered limit, the caller's or the pattern's: the attempts are
    // made, and a match limit of 1 stops at the second.
    let mut one = MatchOptions::default();
    one.limits.match_limit = 1;
    let short = [&b"bbbb"[..], b" q z"].concat();
    let small = |re: &Regex, mo: &MatchOptions| {
        let mut w = vec![0i32; 1000];
        let mut ov = vec![0usize; 4];
        dfa_match(re, &short, 0, mo, &mut w, &mut ov, None)
            .map(|o| o.status)
            .map_err(|e| e.code)
    };
    assert_eq!(small(&re, &default), Ok(MatchStatus::NoMatch));
    assert_eq!(small(&re, &one), Err(codes::ERROR_MATCHLIMIT));
    let pattern_limit = compile(format!("(*LIMIT_MATCH=1){P}").as_bytes(), 0);
    assert!(has_prefilter(&pattern_limit));
    assert_eq!(
        small(&pattern_limit, &default),
        Err(codes::ERROR_MATCHLIMIT)
    );
    let mut depth = MatchOptions::default();
    depth.limits.depth_limit = 999_999;
    assert_eq!(dfa(&re, 1000, &depth), full);
    let heap = compile(format!("(*LIMIT_HEAP=1000){P}").as_bytes(), 0);
    assert_eq!(dfa(&heap, 1000, &default), full);
}

// Negative (#347): the DFA raises some errors when an attempt reaches an
// item: one it cannot run (`DFA_UITEM`, `DFA_UCOND`) or a recursion
// (`DFA_RECURSE`, `RECURSELOOP`). The literal facts treat such items as
// any string, so a pattern with one runs without the prefilter, and the
// error is reported as upstream reports it.
#[test]
fn dfa_errors_in_an_attempt_turn_the_prefilter_off() {
    for (pattern, subject, code) in [
        (&b".(.)\\1xyz"[..], &b"bbbbbbbz"[..], codes::ERROR_DFA_UITEM),
        (b".(?(1)a|b)(c)xyz", b"bbbbbbbz", codes::ERROR_DFA_UCOND),
        (b".(b|(?1)c)xyz", b"bbbbbbbz", codes::ERROR_RECURSELOOP),
    ] {
        let re = compile(pattern, 0);
        // A recursion leaves the code object without a prefilter (#383).
        assert_eq!(
            has_prefilter(&re),
            code != codes::ERROR_RECURSELOOP,
            "{:?}",
            String::from_utf8_lossy(pattern)
        );
        let run = || run_dfa(&re, subject, 0, &MatchOptions::default());
        let with = run();
        assert_eq!(
            with,
            without_prefilter(run),
            "{:?}",
            String::from_utf8_lossy(pattern)
        );
        if code != codes::ERROR_NOMATCH {
            assert_eq!(
                with,
                Err((code, 0)),
                "{:?}",
                String::from_utf8_lossy(pattern)
            );
        }
    }
}

// A leading lookbehind of literal characters (#1264): the prefilter
// searches for its units, so it skips the starts they do not end at,
// including where the units lie before the start offset, and every result
// of both matchers is the one without it, a match at the subject's end
// among them (`(?<=status=)`).
#[test]
fn a_leading_lookbehind_skips_only_failing_starts() {
    let subject = b"status=5 status=503 xstatus=502b status=500\nstatus=5\n\nst=599 status=";
    // (An alternation at the top has no units before it, and here no
    // prefilter.)
    for (pattern, options, prefiltered) in [
        (&br"(?<=status=)5\d\d\b"[..], 0, true),
        (br"(?<=status=)", 0, true),
        (br"(?<=s)tatus", 0, true),
        (br"(?<=status=)(5)(\d+)", 0, true),
        (br"(?<=status=)5\d\d$", MULTILINE, true),
        (br"(?<=us=)5\d\d|x", 0, false),
    ] {
        let re = compile(pattern, options);
        assert_eq!(has_prefilter(&re), prefiltered, "{pattern:?}");
        for start in 0..=subject.len() {
            for mo in [MatchOptions::default(), MatchOptions::with_options(NOTBOL)] {
                // `pcre2_match` and `pcre2_dfa_match` (#347).
                for run in [run, run_dfa] {
                    let with = run(&re, subject, start, &mo);
                    let without = without_prefilter(|| run(&re, subject, start, &mo));
                    assert_eq!(with, without, "{pattern:?} at {start}");
                }
            }
        }
    }
}
