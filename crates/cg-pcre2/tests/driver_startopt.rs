//! Start-of-match optimizations in the match driver (#39): the start
//! positions each match attempt is made at, compared with upstream's.
//!
//! The expected start positions are the `start_match` of each "New match
//! attempt" in PCRE2 10.49 `pcre2test` traces with `auto_callout` and
//! `callout_extra` (the first callout of an attempt shows where it
//! started), for the patterns below without `auto_callout`. The first
//! group are testinput2's `no_start_optimize` pairs, then each
//! optimization: `FIRSTLINE`, start of line, the start bitmap, caseless
//! first and required units, the minimum length, anchoring, partial
//! matching, the offset limit and `MATCH_INVALID_UTF`.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic)]

use cg_pcre2::codes;
use cg_pcre2::compile::{self, Settings};
use cg_pcre2::driver::{self, Pattern, PatternFacts};
use cg_pcre2::options::{
    ANCHORED, CASELESS, DOTALL, FIRSTLINE, MATCH_INVALID_UTF, MULTILINE, NO_AUTO_POSSESS,
    NO_DOTSTAR_ANCHOR, NO_START_OPTIMIZE, OPTIM_START_OPTIMIZE, OPTIMIZATION_ALL, PARTIAL_HARD,
    PARTIAL_SOFT, UCP, UNSET, USE_OFFSET_LIMIT, UTF,
};
use cg_pcre2::vm::{self, CodeUnit, MatchState};
use cg_pcre2::{CompileOptions, MatchOptions, MatchStatus, Regex};
use cg_pcre2_syntax::ir::{self, LowerOptions};
use cg_pcre2_syntax::parse::{self, ParseOptions};

/// The expected result: a match or partial match of this text, or none.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Res {
    M(&'static [u8]),
    P(&'static [u8]),
    NO,
}

use Res::{M, NO, P};

#[derive(Clone, Debug)]
struct Case {
    name: &'static str,
    pattern: &'static [u8],
    options: u32,
    newline: Option<u32>,
    optim: Option<u32>,
    subject: Vec<u8>,
    start: usize,
    match_options: u32,
    offset_limit: Option<usize>,
    starts: Vec<usize>,
    result: Res,
}

fn c(
    name: &'static str,
    pattern: &'static [u8],
    options: u32,
    subject: &[u8],
    starts: &[usize],
    result: Res,
) -> Case {
    Case {
        name,
        pattern,
        options,
        newline: None,
        optim: None,
        subject: subject.to_vec(),
        start: 0,
        match_options: 0,
        offset_limit: None,
        starts: starts.to_vec(),
        result,
    }
}

impl Case {
    fn newline(self, newline: u32) -> Case {
        Case {
            newline: Some(newline),
            ..self
        }
    }
    fn optim(self, optim: u32) -> Case {
        Case {
            optim: Some(optim),
            ..self
        }
    }
    fn start(self, start: usize) -> Case {
        Case { start, ..self }
    }
    fn match_options(self, match_options: u32) -> Case {
        Case {
            match_options,
            ..self
        }
    }
    fn offset_limit(self, limit: usize) -> Case {
        Case {
            offset_limit: Some(limit),
            ..self
        }
    }

    fn compile_options(&self) -> CompileOptions {
        let mut o = CompileOptions::with_options(self.options);
        if let Some(nl) = self.newline {
            o.newline = nl;
        }
        if let Some(f) = self.optim {
            o.optimization_flags = f;
        }
        o
    }

    /// Compiles the pattern as `Regex::new` does and runs the driver,
    /// returning the attempts' start positions and the result.
    fn run(&self) -> (Vec<usize>, Res) {
        let options = self.compile_options();
        let re = Regex::new(self.pattern, &options)
            .unwrap_or_else(|e| panic!("{}: compile: {e:?}", self.name));
        let program = program(self.pattern, &options);
        let pattern = Pattern {
            program: &program,
            facts: PatternFacts::from_info(re.info()),
        };
        let mut mopts = MatchOptions::with_options(self.match_options);
        mopts.limits.offset_limit = self.offset_limit.unwrap_or(UNSET);
        let mut state = MatchState::new();
        let mut ovector = [UNSET; 2];
        let mut starts = Vec::new();
        let report = driver::run_traced(
            &pattern,
            &self.subject,
            self.start,
            &mopts,
            &mut state,
            &mut ovector,
            None,
            &mut |at| starts.push(at),
        )
        .unwrap_or_else(|e| panic!("{}: match: {e:?}", self.name));
        let text = || -> &'static [u8] {
            let t = self.subject.get(ovector[0]..ovector[1]).unwrap_or_default();
            Vec::leak(t.to_vec())
        };
        let res = match report.status {
            MatchStatus::Matched => M(text()),
            MatchStatus::Partial => P(text()),
            MatchStatus::NoMatch => NO,
        };
        (starts, res)
    }
}

/// The verified program the compile pipeline builds (`engine.rs`): parse,
/// lower, the analysis passes, the VM compiler.
fn program(pattern: &[u8], options: &CompileOptions) -> vm::VerifiedProgram<u8> {
    let po = ParseOptions {
        options: options.options,
        extra_options: options.extra_options,
        parens_nest_limit: options.parens_nest_limit,
        max_pattern_length: options.max_pattern_length,
        newline: options.newline,
        bsr: options.bsr,
    };
    let ast = parse::parse(pattern, &po).unwrap_or_else(|e| panic!("parse: {e:?}"));
    let lo = LowerOptions {
        pattern,
        newline: options.newline,
        bsr: options.bsr,
        max_varlookbehind: options.max_varlookbehind,
        width: cg_pcre2_syntax::Width::W8,
    };
    let mut ir = ir::lower(&ast, &lo).unwrap_or_else(|e| panic!("lower: {e:?}"));
    let mut info = cg_pcre2::Info {
        all_options: ir.options.compile,
        ..cg_pcre2::Info::default()
    };
    cg_pcre2::analysis::run(&mut ir, options, &mut info).unwrap_or_else(|e| panic!("study: {e:?}"));
    let prog =
        compile::compile(&ir, &Settings::default()).unwrap_or_else(|e| panic!("compile: {e:?}"));
    vm::verify(prog).unwrap_or_else(|e| panic!("verify: {e:?}"))
}

fn check(cases: &[Case]) {
    let mut failures = Vec::new();
    for case in cases {
        let (starts, res) = case.run();
        if starts != case.starts || res != case.result {
            failures.push(format!(
                "{}: starts {starts:?}, want {:?}; result {res:?}, want {:?}",
                case.name, case.starts, case.result
            ));
        }
    }
    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
}

// The start positions in upstream's traces (see the module comment).
#[test]
fn start_positions_match_upstream_traces() {
    check(&[
        c("xyz", b"xyz", 0, b"abcxyz", &[3], M(b"xyz")),
        c("xyz no match", b"xyz", 0, b"abc", &[], NO),
        c("xyz no req", b"xyz", 0, b"abcxypqr", &[], NO),
        c("anchored lookahead", b"^(?!AB)C", 0, b"ABC", &[], NO),
        c("(a+)b", b"(a+)b", NO_AUTO_POSSESS, b"aac", &[], NO),
        c("prune", b"a(*PRUNE:X)bc|qq", 0, b"axy", &[0], NO),
        c("then", b"a(*THEN:X)bc|qq", 0, b"axy", &[0], NO),
        c("commit", b"(*COMMIT)ABC", 0, b"DEFGABC", &[4], M(b"ABC")),
        c("(|ab)*?d abd", b"(|ab)*?d", 0, b"abd", &[0], M(b"abd")),
        c("(|ab)*?d xyd", b"(|ab)*?d", 0, b"xyd", &[2], M(b"d")),
        c(
            "asserted commit",
            b"(?=b(*COMMIT)c|)d",
            0,
            b"bd",
            &[1],
            M(b"d"),
        ),
        c(
            "asserted commit a?",
            b"a?(?=b(*COMMIT)c|)d",
            0,
            b"bd",
            &[1],
            M(b"d"),
        ),
        c(
            "anchored firstline empty",
            b"",
            ANCHORED | FIRSTLINE,
            b"\n",
            &[0],
            M(b""),
        ),
        c(
            "^a+?x",
            b"^a+?x",
            CASELESS | NO_AUTO_POSSESS,
            b"aaa",
            &[],
            NO,
        ),
        c(
            "xyz nso",
            b"xyz",
            NO_START_OPTIMIZE,
            b"abcxyz",
            &[0, 1, 2, 3],
            M(b"xyz"),
        ),
        c(
            "xyz no match nso",
            b"xyz",
            NO_START_OPTIMIZE,
            b"abc",
            &[0, 1, 2, 3],
            NO,
        ),
        c(
            "xyz no req nso",
            b"xyz",
            NO_START_OPTIMIZE,
            b"abcxypqr",
            &[0, 1, 2, 3, 4, 5, 6, 7, 8],
            NO,
        ),
        c(
            "anchored lookahead nso",
            b"^(?!AB)C",
            NO_START_OPTIMIZE,
            b"ABC",
            &[0],
            NO,
        ),
        c(
            "(a+)b nso",
            b"(a+)b",
            NO_START_OPTIMIZE | NO_AUTO_POSSESS,
            b"aac",
            &[0, 1, 2, 3],
            NO,
        ),
        c(
            "prune nso",
            b"a(*PRUNE:X)bc|qq",
            NO_START_OPTIMIZE,
            b"axy",
            &[0, 1, 2, 3],
            NO,
        ),
        c(
            "then nso",
            b"a(*THEN:X)bc|qq",
            NO_START_OPTIMIZE,
            b"axy",
            &[0, 1, 2, 3],
            NO,
        ),
        c(
            "commit nso",
            b"(*COMMIT)ABC",
            NO_START_OPTIMIZE,
            b"DEFGABC",
            &[0],
            NO,
        ),
        c(
            "(|ab)*?d abd nso",
            b"(|ab)*?d",
            NO_START_OPTIMIZE,
            b"abd",
            &[0],
            M(b"abd"),
        ),
        c(
            "(|ab)*?d xyd nso",
            b"(|ab)*?d",
            NO_START_OPTIMIZE,
            b"xyd",
            &[0, 1, 2],
            M(b"d"),
        ),
        c(
            "asserted commit nso",
            b"(?=b(*COMMIT)c|)d",
            NO_START_OPTIMIZE,
            b"bd",
            &[0],
            NO,
        ),
        c(
            "asserted commit a? nso",
            b"a?(?=b(*COMMIT)c|)d",
            NO_START_OPTIMIZE,
            b"bd",
            &[0],
            NO,
        ),
        c(
            "anchored firstline empty nso",
            b"",
            NO_START_OPTIMIZE | ANCHORED | FIRSTLINE,
            b"\n",
            &[0],
            M(b""),
        ),
        c(
            "^a+?x nso",
            b"^a+?x",
            NO_START_OPTIMIZE | CASELESS | NO_AUTO_POSSESS,
            b"aaa",
            &[0],
            NO,
        ),
        c(
            "(*NO_START_OPT)",
            b"(*NO_START_OPT)xyz",
            0,
            b"abcxyz",
            &[0, 1, 2, 3],
            M(b"xyz"),
        ),
        c(
            "start_optimize_off",
            b"xyz",
            0,
            b"abcxyz",
            &[0, 1, 2, 3],
            M(b"xyz"),
        )
        .optim(OPTIMIZATION_ALL & !OPTIM_START_OPTIMIZE),
        c(
            "firstline nl",
            b"\\n",
            FIRSTLINE,
            b"xyz\nabc",
            &[3],
            M(b"\x0a"),
        ),
        c(
            "firstline nlabc",
            b"\\nabc",
            FIRSTLINE,
            b"xyz\nabc",
            &[3],
            M(b"\x0aabc"),
        ),
        c(
            "firstline crlf",
            b"\\x{0a}abc",
            FIRSTLINE,
            b"xyz\r\nabc",
            &[3],
            NO,
        )
        .newline(3),
        c("firstline class", b"[abc]", FIRSTLINE, b"\na", &[0], NO),
        c("firstline 2nd line", b"b", FIRSTLINE, b"ax\nb", &[2], NO),
        c(
            "firstline first cu",
            b"b",
            FIRSTLINE,
            b"axb\nb",
            &[2],
            M(b"b"),
        ),
        c("startline", b"^b", MULTILINE, b"a\nb\nc", &[0, 2], M(b"b")),
        c(
            "startline anycrlf",
            b"^\\w",
            MULTILINE,
            b"-\r\nb",
            &[0, 3],
            M(b"b"),
        )
        .newline(5),
        c(
            "startline crlf",
            b"^\\w",
            MULTILINE,
            b"-\r\rb\r\nc",
            &[0, 6],
            M(b"c"),
        )
        .newline(3),
        c(
            "startline any utf",
            b"^\\w",
            MULTILINE | UTF,
            "-\u{2028}b".as_bytes(),
            &[0, 4],
            M(b"b"),
        )
        .newline(4),
        c(
            "startline offset",
            b"^b",
            MULTILINE,
            b"ab\nb",
            &[1, 3],
            M(b"b"),
        )
        .start(1),
        c("dotstar startline", b".*b", 0, b"ax\nxb", &[0, 3], M(b"xb")),
        c(
            "dotstar anchored",
            b".*b",
            DOTALL,
            b"xx\nxb",
            &[0],
            M(b"xx\x0axb"),
        ),
        c(
            "no dotstar anchor",
            b".*b",
            DOTALL | NO_DOTSTAR_ANCHOR,
            b"xx\nxb",
            &[0],
            M(b"xx\x0axb"),
        ),
        c("bitmap", b"[bc]x", 0, b"abaxcx", &[1, 4], M(b"cx")),
        c("bitmap end", b"[bc]x", 0, b"aaa", &[], NO),
        c("caseless first", b"xyz", CASELESS, b"aXyZ", &[1], M(b"XyZ")),
        c(
            "caseless first both",
            b"x\\d",
            CASELESS,
            b"XaxbX1",
            &[0, 2, 4],
            M(b"X1"),
        ),
        c(
            "caseless req",
            b"a\\d+z",
            CASELESS,
            b"a1a2Z",
            &[0, 2],
            M(b"a2Z"),
        ),
        c(
            "ucp other case",
            b"\\xe9",
            CASELESS | UCP,
            b"a\xc9",
            &[1],
            M(b"\xc9"),
        ),
        c(
            "ucp truncated other case",
            b"\\xff",
            CASELESS | UCP,
            b"ax\xff",
            &[1, 2],
            M(b"\xff"),
        ),
        c(
            "utf first unit",
            b"\\x{e9}",
            UTF,
            "aéé".as_bytes(),
            &[1],
            M(b"\xc3\xa9"),
        ),
        c(
            "utf req unit",
            b"a.\\x{e9}",
            UTF,
            "abèaéé".as_bytes(),
            &[0, 4],
            M(b"a\xc3\xa9\xc3\xa9"),
        ),
        c("min length", b"abcd", 0, b"abc", &[], NO),
        c("min length digits", b"\\d{3}", 0, b"1x12", &[0], NO),
        c(
            "min length bitmap",
            b"[ab]\\d{2}",
            0,
            b"a1b12",
            &[0, 2],
            M(b"b12"),
        ),
        c("anchored first cu", b"^abc", 0, b"xabc", &[], NO),
        c("anchored option", b"abc", 0, b"xabc", &[], NO).match_options(ANCHORED),
        c("anchored bitmap", b"[ab]c", ANCHORED, b"cbc", &[], NO),
        c("anchored empty subject", b"^a?", 0, b"", &[0], M(b"")),
        c(
            "partial lookbehind",
            b"(?<=abc)def",
            0,
            b"abc",
            &[3],
            P(b""),
        )
        .match_options(PARTIAL_HARD),
        c("partial req", b"xyz", 0, b"abxy", &[2, 4], P(b"xy")).match_options(PARTIAL_SOFT),
        c("partial min length", b"abcd", 0, b"zab", &[1, 3], P(b"ab")).match_options(PARTIAL_SOFT),
        c(
            "offset limit",
            b"abc",
            USE_OFFSET_LIMIT,
            b"xxxxabc",
            &[],
            NO,
        )
        .offset_limit(2),
        c(
            "offset limit ok",
            b"abc",
            USE_OFFSET_LIMIT,
            b"xxxxabc",
            &[4],
            M(b"abc"),
        )
        .offset_limit(4),
    ]);
}

// `MATCH_INVALID_UTF`: each fragment gets the optimizations, with its own
// end. pcre2test cannot show callouts in an invalid subject, so these
// counts come from `(?C1)` and `callout_extra,callout_no_where`.
#[test]
fn invalid_utf_fragments_are_optimized_separately() {
    check(&[
        // "a" is shorter than the minimum length; "xab" starts at its "a".
        c(
            "fragments",
            b"ab",
            MATCH_INVALID_UTF,
            b"a\xffxab",
            &[3],
            M(b"ab"),
        ),
        c(
            "fragments 2",
            b"ab",
            MATCH_INVALID_UTF,
            b"a\xffxaab",
            &[3, 4],
            M(b"ab"),
        ),
        c(
            "fragment req",
            b"a\\d",
            MATCH_INVALID_UTF,
            b"a\xffa1",
            &[2],
            M(b"a1"),
        ),
    ]);
}

// The required code unit is searched for only within upstream's distance:
// 5,000 code units for an anchored pattern (verified with pcre2test: the
// attempt runs from 5,000 code units on), 5,000,000 otherwise.
#[test]
fn required_unit_distance_limit() {
    let ones = |n: usize| vec![b'1'; n];
    let mut cases = vec![
        c("anchored short", b"^\\d+C", 0, &ones(4999), &[], NO),
        c("anchored long", b"^\\d+C", 0, &ones(5000), &[0], NO),
        c("unanchored", b"\\d+C", 0, &ones(5000), &[], NO),
        c("anchored first", b"^1C", 0, &ones(6000), &[0], NO),
    ];
    // Without the optimizations every position is tried.
    let mut off = c("off", b"\\d+C", NO_START_OPTIMIZE, &ones(20), &[], NO);
    off.starts = (0..=20).collect();
    cases.push(off);
    check(&cases);
}

// `PCRE2_NO_START_OPTIMIZE` leaves the study's start facts empty, so the
// driver tries every position (negative: none of the optimizations may
// apply). Anchoring is not an optimization: `^b` without multiline is
// still tried only at the start, as upstream does.
#[test]
fn no_start_optimize_tries_every_position() {
    let subjects: [&[u8]; 4] = [b"abcxypqr", b"zzz", b"\n\nab", b""];
    for pattern in [&b"xyz"[..], b"^b", b"[bc]x", b"a\\d{5}", b"(?i)x"] {
        for multiline in [0, MULTILINE] {
            if pattern == b"^b" && multiline == 0 {
                let case = c("^b", pattern, NO_START_OPTIMIZE, b"ab", &[0], NO);
                check(&[case]);
                continue;
            }
            for subject in subjects {
                let mut case = c(
                    "off",
                    pattern,
                    NO_START_OPTIMIZE | multiline,
                    subject,
                    &[],
                    NO,
                );
                // Every position up to the match, or to the end.
                let (starts, res) = case.run();
                let last = match res {
                    NO => subject.len(),
                    _ => starts.last().copied().unwrap_or_default(),
                };
                let all: Vec<usize> = (0..=last).collect();
                assert_eq!(starts, all, "{:?}", String::from_utf8_lossy(pattern));
                // pcre2_set_optimize(PCRE2_START_OPTIMIZE_OFF) is the same.
                case.options = multiline;
                case.optim = Some(OPTIMIZATION_ALL & !OPTIM_START_OPTIMIZE);
                assert_eq!(case.run(), (all, res));
            }
        }
    }
}

/// xorshift64*: reproducible random subjects without a dependency.
struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        let r = self.0.wrapping_mul(0x2545_f491_4f6c_dd1d);
        usize::try_from(r % u64::try_from(n.max(1)).unwrap_or(1)).unwrap_or(0)
    }
}

// The memchr scans (#184) through the driver, over random subjects: the
// attempts are the positions of the first unit (either case), of a start
// bitmap unit (one, two, three or more units) and, with a required unit,
// only those with the unit after them, up to the first match. Where that
// match is comes from the same pattern without the optimizations, which
// tries every position (negative: `NO_START_OPTIMIZE` still does).
#[test]
fn memchr_scans_try_the_unit_positions() {
    type Starts = fn(&[u8], usize) -> bool;
    let patterns: [(&[u8], Starts); 7] = [
        (b"(?<=x)H", |s, p| s[p] == b'H'),
        (b"(?i)(?<=x)h", |s, p| matches!(s[p], b'h' | b'H')),
        (b"(?<=x)(?:H|W)", |s, p| matches!(s[p], b'H' | b'W')),
        (b"(?<=x)(?:H|W|S)", |s, p| {
            matches!(s[p], b'H' | b'W' | b'S')
        }),
        (b"(?<=x)[HWSs]", |s, p| {
            matches!(s[p], b'H' | b'W' | b'S' | b's')
        }),
        (b"(?<=x)H\\w*S", |s, p| {
            s[p] == b'H' && s[p + 1..].contains(&b'S')
        }),
        (b"(?i)(?<=x)h\\w*s", |s, p| {
            matches!(s[p], b'h' | b'H') && s[p + 1..].iter().any(|c| matches!(c, b's' | b'S'))
        }),
    ];
    let alphabet = b"xxHhWSs ";
    let mut rng = Rng(0x2545_f491_4f6c_dd1d);
    let mut attempts = 0usize;
    for _ in 0..2_000 {
        let len = rng.below(48);
        let subject: Vec<u8> = (0..len)
            .map(|_| alphabet[rng.below(alphabet.len())])
            .collect();
        for &(pattern, starts_at) in &patterns {
            let off = c("off", pattern, NO_START_OPTIMIZE, &subject, &[], NO);
            let (all, res) = off.run();
            let last = match res {
                NO => subject.len(),
                _ => all.last().copied().unwrap_or_default(),
            };
            assert_eq!(all, (0..=last).collect::<Vec<_>>());
            // Up to the match, or every unit to the end.
            let mut case = c("on", pattern, 0, &subject, &[], res);
            case.starts = (0..subject.len())
                .filter(|&p| p <= last && starts_at(&subject, p))
                .collect();
            attempts += case.starts.len();
            check(&[case]);
        }
    }
    assert!(attempts > 2_000, "{attempts}");
}

// Partial matching still tries the end of the subject when the first
// unit, either case of a caseless one, or a bitmap unit is missing
// (negative: the scans must not end the search early).
#[test]
fn memchr_scans_partial_without_the_unit() {
    check(&[
        c("first", b"(?<=ab)cd", 0, b"zab", &[3], P(b"")).match_options(PARTIAL_HARD),
        c("caseless", b"(?i)(?<=ab)cd", 0, b"zab", &[3], P(b"")).match_options(PARTIAL_SOFT),
        c("two", b"(?<=ab)(?:c|d)e", 0, b"zab", &[3], P(b"")).match_options(PARTIAL_SOFT),
        c("many", b"(?<=ab)[cdef]g", 0, b"zab", &[3], P(b"")).match_options(PARTIAL_HARD),
    ]);
}

/// `text`, ASCII, as code units of `U`'s width.
fn ascii<U: CodeUnit>(text: &str) -> Vec<U> {
    text.bytes()
        .map(|b| U::from_value(u32::from(b)).unwrap_or_else(|| panic!("{b:#x}")))
        .collect()
}

/// A match call's status, or its error code.
type Answer = Result<MatchStatus, i32>;

/// `pattern` (compiled with `options`) on `subject` under a heap limit
/// (KiB), if one: the status, or the error code.
fn heap_run<U: CodeUnit>(
    pattern: &str,
    options: u32,
    subject: &str,
    heap_limit: Option<u32>,
) -> Answer {
    let re = Regex::<U>::new(&ascii(pattern), &CompileOptions::with_options(options))
        .unwrap_or_else(|e| panic!("{pattern:?} at {:?}: {e:?}", U::WIDTH));
    let mut mo = MatchOptions::default();
    if let Some(h) = heap_limit {
        mo.limits.heap_limit = h;
    }
    let mut st = cg_pcre2::MatchState::new();
    let mut ov = vec![0; 2 * (re.capture_count() as usize + 1)];
    re.match_at(&ascii::<U>(subject), 0, &mo, &mut st, &mut ov)
        .map(|m| m.status)
        .map_err(|e| e.code)
}

fn heap_limit_precedes_start_optimizations_at<U: CodeUnit>() {
    let heap = Err(codes::ERROR_HEAPLIMIT);
    let none = Ok(MatchStatus::NoMatch);
    // (pattern, compile options, subject, the caller's heap limit, PCRE2
    // 10.49 pcre2test's answer at every width). The callout and the
    // backreference keep each pattern off the linear-time engine.
    let cases: [(&str, u32, &str, Option<u32>, Answer); 10] = [
        // The required unit `z` is missing.
        ("(*LIMIT_HEAP=0)(?C1)a.*z", 0, "abc", None, heap),
        ("(?C1)a.*z", 0, "abc", Some(0), heap),
        ("(*LIMIT_HEAP=0)(a)\\1.*z", 0, "abc", None, heap),
        // The subject is shorter than the minimum length.
        ("(?C1)a.*z", 0, "", Some(0), heap),
        ("(?C1)xyz", 0, "ab", Some(0), heap),
        // An anchored pattern whose first unit is missing.
        ("(?C1)^xyz", 0, "abc", Some(0), heap),
        // Attempts made, with the optimizations or without them.
        ("(?C1)a.*z", 0, "abz", Some(0), heap),
        ("(?C1)a.*z", NO_START_OPTIMIZE, "abc", Some(0), heap),
        // Negative: 1 KiB holds the first frames of a pattern this small,
        // so the start-of-match optimizations decide.
        ("(?C1)a.*z", 0, "abc", Some(1), none),
        ("(*LIMIT_HEAP=1)(a)\\1.*z", 0, "abc", None, none),
    ];
    for (pattern, options, subject, heap_limit, want) in cases {
        assert_eq!(
            heap_run::<U>(pattern, options, subject, heap_limit),
            want,
            "{pattern:?} on {subject:?}, heap limit {heap_limit:?}, at {:?}",
            U::WIDTH
        );
    }
    // ABI-004: above 0 the smallest limit to trip is cg-pcre2's own, from its
    // slots and registers, so the group count that trips a KiB depends on
    // the target's word size (25 groups on a 64-bit target). A KiB holds
    // upstream's frame up to 56 groups, so libpcre2 answers no match below
    // 57; cg-pcre2 trips at some count below that and at every count above it.
    let trips = |groups: usize| {
        let pattern = format!("(*LIMIT_HEAP=1){}xyz", "()".repeat(groups));
        heap_run::<U>(&pattern, 0, "ab", None)
    };
    let first = (1..57)
        .find(|&g| trips(g) == heap)
        .unwrap_or_else(|| panic!("no group count below 57 trips a KiB at {:?}", U::WIDTH));
    assert_eq!(
        trips(first - 1),
        none,
        "{} groups at {:?}",
        first - 1,
        U::WIDTH
    );
    for groups in first..57 {
        assert_eq!(trips(groups), heap, "{groups} groups at {:?}", U::WIDTH);
    }
    if size_of::<usize>() == 8 {
        assert_eq!(
            first,
            25,
            "first group count to trip a KiB at {:?}",
            U::WIDTH
        );
    }
}

// Upstream sizes its frame vector against the heap limit before its
// start-of-match optimizations (pcre2_match.c, `heapframes_size`), so a
// heap limit of 0 reports PCRE2_ERROR_HEAPLIMIT on a call that the
// required unit, the minimum length or an anchored first unit ends
// without an attempt. The VM's search checks its attempts' slots and
// registers against the limit before it starts.
#[test]
fn heap_limit_precedes_start_optimizations() {
    heap_limit_precedes_start_optimizations_at::<u8>();
    heap_limit_precedes_start_optimizations_at::<u16>();
    heap_limit_precedes_start_optimizations_at::<u32>();
}
