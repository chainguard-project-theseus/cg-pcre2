//! The match driver over 16- and 32-bit code units (#177, design 4.9).
//!
//! First a differential test: 8-bit programs for ASCII patterns, compiled
//! by the pipeline and widened unit for unit, run over the same subjects
//! widened to `u16` and `u32`. Every width must make the same attempts
//! (every start-of-match optimization, the bumpalong loop, anchoring,
//! `FIRSTLINE`, the offset limit, partial matching), return the same
//! result, and trip `match_limit` and `heap_limit` at the same values.
//! Then what only the wide libraries have: start-of-match facts above
//! 0xff, upstream's start bitmap rule for units above 255, the other case
//! of a caseless unit, `REQ_CU_MAX`, the UTF-16 and UTF-32 subject checks
//! with upstream's codes and offsets, `MATCH_INVALID_UTF` fragments around
//! a lone surrogate and partial matching at a split pair.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic, clippy::expect_used)]

use cg_pcre2::codes;
use cg_pcre2::compile::{self, Settings};
use cg_pcre2::driver::{self, MatchReport, Pattern, PatternFacts, UnitFact};
use cg_pcre2::options::{
    ANCHORED, CASELESS, DOTALL, FIRSTLINE, MATCH_INVALID_UTF, MULTILINE, NO_UTF_CHECK, NOTBOL,
    NOTEOL, PARTIAL_HARD, PARTIAL_SOFT, UNSET, USE_OFFSET_LIMIT, UTF,
};
use cg_pcre2::vm::{
    self, Anchor, CodeUnit, GroupName, Inst, MatchState, Newline, Program, VerifiedProgram,
};
use cg_pcre2::{CompileOptions, MatchError, MatchOptions, MatchStatus, Regex};
use cg_pcre2_syntax::ir::{self, LowerOptions};
use cg_pcre2_syntax::parse::{self, ParseOptions};

use Inst::*;

/// The verified 8-bit program the compile pipeline builds (`engine.rs`),
/// and the facts `pcre2_pattern_info` reports.
fn compile8(pattern: &str, options: &CompileOptions) -> (VerifiedProgram<u8>, PatternFacts) {
    let pattern = pattern.as_bytes();
    let re = Regex::new(pattern, options).unwrap_or_else(|e| panic!("compile: {e:?}"));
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
    let prog = vm::verify(prog).unwrap_or_else(|e| panic!("verify: {e:?}"));
    (prog, PatternFacts::from_info(re.info()))
}

/// Widens a code unit sequence.
fn widen_units<U: CodeUnit>(s: &[u8]) -> Vec<U> {
    s.iter()
        .map(|&b| U::from_value(u32::from(b)).expect("every width holds a byte"))
        .collect()
}

/// An 8-bit program as the wide compiler would build it for an ASCII
/// pattern: the same instructions, with its text widened unit for unit.
fn widen<U: CodeUnit>(p: &Program<u8>) -> Program<U> {
    Program {
        insts: p.insts.clone(),
        captures: p.captures,
        regs: p.regs,
        names: p
            .names
            .iter()
            .map(|n| GroupName {
                name: widen_units(&n.name),
                group: n.group,
            })
            .collect(),
        classes: p.classes.clone(),
        literals: p.literals.iter().map(|l| widen_units(l)).collect(),
        lists: p.lists.clone(),
        sets: p.sets.clone(),
        verb_names: p.verb_names.iter().map(|l| widen_units(l)).collect(),
        callouts: Vec::new(),
        utf: p.utf,
        ucp: p.ucp,
        newline: p.newline,
        bsr: p.bsr,
        compile_options: p.compile_options,
        extra_options: p.extra_options,
        tables: p.tables.clone(),
    }
}

/// Everything a run shows: the attempts' starts, then the result.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Run {
    starts: Vec<usize>,
    result: Result<(MatchReport, Vec<usize>), MatchError>,
}

fn run_traced<U: CodeUnit>(
    pattern: &Pattern<'_, U>,
    subject: &[U],
    start: usize,
    options: &MatchOptions,
) -> Run {
    let mut state = MatchState::new();
    let mut ovector = vec![UNSET; 2 * (pattern.program.captures as usize + 1)];
    let mut starts = Vec::new();
    let result = driver::run_traced(
        pattern,
        subject,
        start,
        options,
        &mut state,
        &mut ovector,
        None,
        &mut |at| starts.push(at),
    );
    Run {
        starts,
        result: result.map(|r| (r, ovector)),
    }
}

/// The smallest limit (by `set`) under which the run gives the same
/// result as with the default limits: where the limit stops tripping. A
/// limit that does not trip leaves the run as it is, so the answer is
/// found by bisection.
fn smallest_limit<U: CodeUnit>(
    pattern: &Pattern<'_, U>,
    subject: &[U],
    start: usize,
    options: &MatchOptions,
    set: fn(&mut MatchOptions, u32),
) -> u32 {
    let want = run_traced(pattern, subject, start, options).result;
    let same = |limit| {
        let mut o = *options;
        set(&mut o, limit);
        run_traced(pattern, subject, start, &o).result == want
    };
    let (mut lo, mut hi) = (0u32, 10_000_000u32);
    assert!(same(hi), "the default limits trip");
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if same(mid) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    lo
}

struct Case {
    pattern: &'static str,
    compile: u32,
    newline: Option<Newline>,
    subjects: &'static [&'static str],
    start: usize,
    options: u32,
    offset_limit: Option<usize>,
}

fn case(pattern: &'static str, compile: u32, subjects: &'static [&'static str]) -> Case {
    Case {
        pattern,
        compile,
        newline: None,
        subjects,
        start: 0,
        options: 0,
        offset_limit: None,
    }
}

impl Case {
    fn options(self, options: u32) -> Case {
        Case { options, ..self }
    }
    fn start(self, start: usize) -> Case {
        Case { start, ..self }
    }
    fn newline(self, nl: Newline) -> Case {
        Case {
            newline: Some(nl),
            ..self
        }
    }
    fn offset_limit(self, limit: usize) -> Case {
        Case {
            offset_limit: Some(limit),
            ..self
        }
    }
}

/// Runs one width and returns what it showed for each subject: the run,
/// and the smallest match and heap limits.
fn observe<U: CodeUnit>(
    prog: &VerifiedProgram<u8>,
    facts: PatternFacts,
    c: &Case,
) -> Vec<(Run, u32, u32)> {
    let program = vm::verify(widen::<U>(prog)).unwrap_or_else(|e| panic!("verify: {e:?}"));
    let pattern = Pattern {
        program: &program,
        facts,
    };
    let mut options = MatchOptions::with_options(c.options);
    options.limits.offset_limit = c.offset_limit.unwrap_or(UNSET);
    c.subjects
        .iter()
        .map(|s| {
            let subject: Vec<U> = widen_units(s.as_bytes());
            (
                run_traced(&pattern, &subject, c.start, &options),
                smallest_limit(&pattern, &subject, c.start, &options, |o, l| {
                    o.limits.match_limit = l;
                }),
                smallest_limit(&pattern, &subject, c.start, &options, |o, l| {
                    o.limits.heap_limit = l;
                }),
            )
        })
        .collect()
}

/// 336 "ab"s and a "c": a deep backtracking stack.
const LONG_AB: &str = concat!(
    "abababababababababababababababababababababababababababababababababababababababababab",
    "abababababababababababababababababababababababababababababababababababababababababab",
    "abababababababababababababababababababababababababababababababababababababababababab",
    "abababababababababababababababababababababababababababababababababababababababababab",
    "abababababababababababababababababababababababababababababababababababababababababab",
    "abababababababababababababababababababababababababababababababababababababababababab",
    "abababababababababababababababababababababababababababababababababababababababababab",
    "abababababababababababababababababababababababababababababababababababababababababab",
    "c"
);

#[test]
fn every_width_makes_the_same_attempts_and_trips_the_same_limits() {
    let cases = vec![
        // The first code unit, caseful and caseless.
        case("abc", 0, &["xxabcx", "ab", "xabxabc", ""]),
        case("(?i)abc", 0, &["xxABcx", "xAbxaBC", "aB"]),
        // The required unit, caseful and caseless, and the minimum length.
        case("x+?yz", 0, &["xxxyz", "xxxy", "abxyzx"]),
        case("(?i)a.*Z", 0, &["bbbAz", "bbba", "aaaaaaZ"]),
        case("a.{5}", DOTALL, &["aaaa", "baaaaaa", "xa\nbcdef"]),
        // The start bitmap, at most three units and more.
        case("[xyz]q", 0, &["aazqxq", "aaa"]),
        case("(?i)[xy]q|[a-f]r", 0, &["zzYqcr", "zzz", "Fr"]),
        // Start of line, under several newline conventions.
        case("(?m)^abc", 0, &["xabc\nabc", "x\r\nabc"]),
        case("(?m)^abc", 0, &["xabc\r\nabc", "x\rabc\nabc"]).newline(Newline::Any),
        case("(?m)^abc", 0, &["xabc\r\nabc", "\r\nabc"]).newline(Newline::AnyCrLf),
        case("(?m)^b", 0, &["a\r\nb", "\r\nb"]).newline(Newline::CrLf),
        // The CRLF advance after a failed attempt at a CR.
        case("\\nb|x", 0, &["a\r\nb\r\nx"]).newline(Newline::Any),
        case(".b", 0, &["\r\nb", "a\r\r\nb"]).newline(Newline::CrLf),
        // FIRSTLINE and anchoring.
        case("abc", FIRSTLINE, &["xabc\nabc", "x\nabc"]),
        case("[ab]c|z", FIRSTLINE, &["xxbc", "x\nbc"]),
        case("[ab]c", 0, &["bc", "xbc"]).options(ANCHORED),
        case("abc", ANCHORED, &["abc", "xabc"]),
        case(".*abc", 0, &["xxabc", "xx\nabc"]),
        // The start offset, the offset limit and NOTBOL/NOTEOL.
        case("b", 0, &["abab"]).start(2),
        case("b", USE_OFFSET_LIMIT, &["aaab", "ab"]).offset_limit(2),
        case("^a|b$", 0, &["ab", "aab"]).options(NOTBOL | NOTEOL),
        // Lookbehind, \b, \K and verbs.
        case("(?<=a)b", 0, &["xbab", "b"]).start(1),
        case("\\babc", 0, &["xabc abc"]),
        case("a\\Kb", 0, &["aab"]),
        case("a(*COMMIT)b", 0, &["xaxab", "ab"]),
        case("a(*SKIP)b|.", 0, &["aac"]),
        case("(*MARK:m)a(*PRUNE)x|.", 0, &["ab"]),
        // Partial matching.
        case("abc", 0, &["xxab", "xxabd", "abc"]).options(PARTIAL_HARD),
        case("abc|b", 0, &["xxab", "zab"]).options(PARTIAL_SOFT),
        case("(?<=x)ab", 0, &["xa"]).options(PARTIAL_HARD),
        // Backtracking that the limits see.
        case("(a|b)*c", 0, &[LONG_AB, "ababc"]),
        case("(?:a|b)*?c", 0, &[LONG_AB]),
        case("(?:a+)+[bc]", 0, &["aaaaaaaaaaaa", "aaaaaaaaaaab"]),
        case("^(\\w+\\s?)*$", 0, &["one two three four!"]),
        // UTF mode and MATCH_INVALID_UTF over ASCII.
        case("a.c", UTF, &["xabcx", "a\nc"]),
        case("(?i)b+", UTF | MATCH_INVALID_UTF, &["aaBbB"]),
        case("\\X\\R", UTF, &["ab\r\nc"]),
        case(
            "abc",
            UTF | FIRSTLINE | MULTILINE | CASELESS,
            &["x\nabc", "ABC"],
        ),
    ];
    for c in &cases {
        let mut co = CompileOptions::with_options(c.compile);
        if let Some(nl) = c.newline {
            co.newline = nl as u32;
        }
        let (prog, facts) = compile8(c.pattern, &co);
        let narrow = observe::<u8>(&prog, facts, c);
        let w16 = observe::<u16>(&prog, facts, c);
        let w32 = observe::<u32>(&prog, facts, c);
        for (i, subject) in c.subjects.iter().enumerate() {
            assert_eq!(
                narrow[i], w16[i],
                "{:?} on {subject:?} at 16 bits",
                c.pattern
            );
            assert_eq!(
                narrow[i], w32[i],
                "{:?} on {subject:?} at 32 bits",
                c.pattern
            );
        }
    }
}

// ---- start-of-match facts in wide units ----

/// A hand-built pattern with the given facts.
struct P<U> {
    program: VerifiedProgram<U>,
    facts: PatternFacts,
}

fn pat<U: CodeUnit>(insts: Vec<Inst>, utf: bool, facts: PatternFacts) -> P<U> {
    let mut p = Program::new(insts, 0);
    p.utf = utf;
    p.ucp = utf;
    if utf {
        p.compile_options |= UTF;
    }
    let program = vm::verify(p).unwrap_or_else(|e| panic!("verify: {e:?}"));
    P { program, facts }
}

impl<U: CodeUnit> P<U> {
    fn newline(mut self, nl: Newline) -> P<U> {
        let mut p = (*self.program).clone();
        p.newline = nl;
        self.program = vm::verify(p).unwrap_or_else(|e| panic!("verify: {e:?}"));
        self
    }

    fn compile_options(mut self, options: u32) -> P<U> {
        let mut p = (*self.program).clone();
        p.compile_options |= options;
        if options & MATCH_INVALID_UTF != 0 {
            p.utf = true;
        }
        self.program = vm::verify(p).unwrap_or_else(|e| panic!("verify: {e:?}"));
        self
    }

    fn run_at(&self, subject: &[U], start: usize, options: u32) -> Run {
        let pattern = Pattern {
            program: &self.program,
            facts: self.facts,
        };
        run_traced(
            &pattern,
            subject,
            start,
            &MatchOptions::with_options(options),
        )
    }

    fn run(&self, subject: &[U]) -> Run {
        self.run_at(subject, 0, 0)
    }

    /// The attempts' starts and the match (group 0), if any.
    fn attempts(&self, subject: &[U]) -> (Vec<usize>, Option<(usize, usize)>) {
        let r = self.run(subject);
        let m = match r.result {
            Ok((rep, ov)) if rep.status == MatchStatus::Matched => Some((ov[0], ov[1])),
            Ok(_) => None,
            Err(e) => panic!("error {e:?}"),
        };
        (r.starts, m)
    }

    fn error(&self, subject: &[U], start: usize, options: u32) -> MatchError {
        match self.run_at(subject, start, options).result {
            Err(e) => e,
            Ok(r) => panic!("expected an error, got {r:?}"),
        }
    }

    fn status(&self, subject: &[U], start: usize, options: u32) -> (MatchStatus, Vec<usize>) {
        match self.run_at(subject, start, options).result {
            Ok((rep, ov)) => (rep.status, ov),
            Err(e) => panic!("error {e:?}"),
        }
    }
}

fn first(unit: u32, caseless: bool) -> PatternFacts {
    PatternFacts {
        first_unit: Some(UnitFact { unit, caseless }),
        ..PatternFacts::default()
    }
}

fn u16s(s: &str) -> Vec<u16> {
    s.encode_utf16().collect()
}

#[test]
fn first_code_unit_above_0xff() {
    // 0x1234 and 0x34 differ: no attempt at 0x34.
    let p = pat::<u16>(vec![Char(0x1234), Match], false, first(0x1234, false));
    assert_eq!(
        p.attempts(&[0x34, 0x12, 0x1234, 0x34]),
        (vec![2], Some((2, 3)))
    );
    assert_eq!(p.attempts(&[0x34, 0x12]), (vec![], None));
    let p = pat::<u32>(vec![Char(0x10_1234), Match], false, first(0x10_1234, false));
    assert_eq!(p.attempts(&[0x1234, 0x10_1234]), (vec![1], Some((1, 2))));
    // A fact the width cannot hold is no fact.
    let p = pat::<u16>(vec![Char(0x41), Match], false, first(0x1_0041, false));
    assert_eq!(p.attempts(&[0x42, 0x41]), (vec![0, 1], Some((1, 2))));
}

#[test]
fn caseless_first_unit_other_case_per_width() {
    // Sigma, in UTF (or UCP) mode: both cases from Unicode.
    let sigma = vec![CharCaseless(0x3a3, 0x3c3), Match];
    let p = pat::<u16>(sigma.clone(), true, first(0x3a3, true));
    assert_eq!(p.attempts(&[0x61, 0x3c3]), (vec![1], Some((1, 2))));
    let p = pat::<u32>(sigma.clone(), true, first(0x3a3, true));
    assert_eq!(p.attempts(&[0x61, 0x3c3]), (vec![1], Some((1, 2))));
    // Neither UTF nor UCP: the tables do not cover 0x3a3, so it is its
    // own other case and 0x3c3 is never tried.
    let p = pat::<u16>(sigma, false, first(0x3a3, true));
    assert_eq!(p.attempts(&[0x61, 0x3c3]), (vec![], None));
    // E-acute in UTF-16: a single unit, with its Unicode other case (the
    // 8-bit library's first unit would be the UTF-8 lead byte).
    let p = pat::<u16>(
        vec![CharCaseless(0xe9, 0xc9), Match],
        true,
        first(0xe9, true),
    );
    assert_eq!(p.attempts(&[0x61, 0xc9]), (vec![1], Some((1, 2))));
    // ASCII through the tables, as at 8 bits.
    let p = pat::<u32>(
        vec![CharCaseless(0x61, 0x41), Match],
        false,
        first(0x61, true),
    );
    assert_eq!(p.attempts(&[0x62, 0x41]), (vec![1], Some((1, 2))));
}

#[test]
fn start_bitmap_units_above_255_test_bit_255() {
    let mut bits = [0u8; 32];
    bits[0x61 / 8] |= 1 << (0x61 % 8);
    let facts = |bits| PatternFacts {
        start_bitmap: Some(bits),
        ..PatternFacts::default()
    };
    let any = vec![Any, Match];
    // Without bit 255: 0x161 (low byte 'a') is skipped.
    let p = pat::<u16>(any.clone(), false, facts(bits));
    assert_eq!(p.attempts(&[0x161, 0x62, 0x61]), (vec![2], Some((2, 3))));
    // With it: every unit above 255 is a candidate, as upstream's scan.
    let mut with255 = bits;
    with255[31] |= 0x80;
    let p = pat::<u16>(any.clone(), false, facts(with255));
    assert_eq!(p.attempts(&[0x62, 0x161, 0x61]), (vec![1], Some((1, 2))));
    let p = pat::<u32>(any.clone(), false, facts(with255));
    assert_eq!(p.attempts(&[0x62, 0xffff_ffff]), (vec![1], Some((1, 2))));
    // Anchored: the first unit is tested the same way.
    let p = pat::<u16>(any.clone(), false, facts(bits));
    assert_eq!(p.status(&[0x161], 0, ANCHORED).0, MatchStatus::NoMatch);
    let p = pat::<u16>(any, false, facts(with255));
    assert_eq!(p.status(&[0x161], 0, ANCHORED).0, MatchStatus::Matched);
}

#[test]
fn required_unit_min_length_and_req_cu_max() {
    let req = |unit| PatternFacts {
        req_unit: Some(UnitFact {
            unit,
            caseless: false,
        }),
        ..PatternFacts::default()
    };
    let p = pat::<u16>(vec![Any, Char(0x2028), Match], false, req(0x2028));
    assert_eq!(p.attempts(&[0x61, 0x28, 0x20]), (vec![], None));
    assert_eq!(p.attempts(&[0x61, 0x2028]), (vec![0], Some((0, 2))));
    // The minimum length counts code units: a pair is two.
    let min2 = PatternFacts {
        min_length: 2,
        ..PatternFacts::default()
    };
    let p = pat::<u16>(vec![Any, Match], true, min2);
    assert_eq!(p.attempts(&u16s("\u{1f600}")), (vec![0], Some((0, 2))));
    assert_eq!(p.attempts(&u16s("\u{e9}")), (vec![], None));
    // REQ_CU_MAX is 2000 units in the wide libraries (5000 at 8 bits): an
    // anchored search with 2000 or more units left does not scan for the
    // required unit, and makes its attempt.
    let mut facts = req(0x7a);
    facts.anchored = true;
    let p = pat::<u16>(vec![Any, Match], false, facts);
    let short = vec![0x61u16; 1999];
    let long = vec![0x61u16; 2000];
    assert_eq!(p.run(&short).starts, Vec::<usize>::new());
    assert_eq!(p.run(&long).starts, [0]);
    let p = pat::<u32>(vec![Any, Match], false, facts);
    assert_eq!(p.run(&vec![0x61u32; 2000]).starts, [0]);
    let p = pat::<u8>(vec![Any, Match], false, facts);
    assert_eq!(p.run(&vec![0x61u8; 2000]).starts, Vec::<usize>::new());
}

#[test]
fn start_of_line_and_firstline_with_wide_newlines() {
    let startline = PatternFacts {
        startline: true,
        ..PatternFacts::default()
    };
    let circ = vec![
        Assert(Anchor::CircMultiline {
            alt_circumflex: false,
        }),
        Any,
        Match,
    ];
    // After a failed attempt the search skips to just after a newline:
    // LS, NEL or PS, and not a unit whose low byte is LF.
    let s: Vec<u16> = vec![0x61, 0x120a, 0x62, 0x2029, 0x63, 0x85, 0x64];
    let p = pat::<u16>(circ.clone(), false, startline).newline(Newline::Any);
    assert_eq!(p.run_at(&s, 0, NOTBOL).starts, [0, 4]);
    let p = pat::<u32>(circ, true, startline).newline(Newline::Any);
    let s32: Vec<u32> = vec![0x61, 0x1_000a, 0x62, 0x2028, 0x63];
    assert_eq!(p.run_at(&s32, 0, NOTBOL).starts, [0, 4]);
    // FIRSTLINE: the first unit scan stops at the first newline (PS
    // here), where the last attempt is made, as upstream's.
    let p = pat::<u16>(vec![Char(0x64), Match], false, first(0x64, false))
        .newline(Newline::Any)
        .compile_options(FIRSTLINE);
    assert_eq!(p.attempts(&[0x61, 0x2029, 0x64]), (vec![1], None));
    assert_eq!(p.attempts(&[0x61, 0x1029, 0x64]), (vec![2], Some((2, 3))));
    assert_eq!(p.attempts(&[0x61, 0x64, 0x2029]), (vec![1], Some((1, 2))));
}

// ---- the UTF subject check ----

#[test]
fn utf16_subject_check_codes_and_offsets() {
    let p = pat::<u16>(vec![Char(0x61), Match], true, PatternFacts::default());
    let err = |code, offset| MatchError { code, offset };
    assert_eq!(
        p.error(&[0x61, 0xdc00], 0, 0),
        err(codes::ERROR_UTF16_ERR3, 1)
    );
    assert_eq!(
        p.error(&[0x61, 0xd800], 0, 0),
        err(codes::ERROR_UTF16_ERR1, 1)
    );
    assert_eq!(
        p.error(&[0xd800, 0x61], 0, 0),
        err(codes::ERROR_UTF16_ERR2, 0)
    );
    assert_eq!(
        p.error(&[0xdc00, 0x61], 0, 0),
        err(codes::ERROR_UTF16_ERR3, 0)
    );
    // A start offset on the low half of a pair.
    let pair = u16s("\u{1f600}a");
    assert_eq!(p.error(&pair, 1, 0), err(codes::ERROR_BADUTFOFFSET, 0));
    // The check starts max_lookbehind characters back, stepping over a
    // pair as one: a bad unit just before is outside it.
    let mut p = p;
    p.facts.max_lookbehind = 1;
    let s = [0xdc00, 0xd83d, 0xde00, 0x61];
    assert_eq!(p.status(&s, 3, 0).0, MatchStatus::Matched);
    p.facts.max_lookbehind = 2;
    assert_eq!(p.error(&s, 3, 0), err(codes::ERROR_UTF16_ERR3, 0));
    // NO_UTF_CHECK skips the check.
    assert_eq!(
        p.status(&[0x61, 0xdc00], 0, NO_UTF_CHECK).0,
        MatchStatus::Matched
    );
}

#[test]
fn utf32_subject_check_codes_and_offsets() {
    let p = pat::<u32>(vec![Char(0x61), Match], true, PatternFacts::default());
    let err = |code, offset| MatchError { code, offset };
    assert_eq!(
        p.error(&[0x61, 0xd800], 0, 0),
        err(codes::ERROR_UTF32_ERR1, 1)
    );
    assert_eq!(
        p.error(&[0x61, 0x11_0000], 0, 0),
        err(codes::ERROR_UTF32_ERR2, 1)
    );
    assert_eq!(
        p.error(&[0xffff_ffff], 0, 0),
        err(codes::ERROR_UTF32_ERR2, 0)
    );
    // No unit continues a character, so no offset is inside one.
    assert_eq!(p.status(&[0x1_f600, 0x61], 1, 0).0, MatchStatus::Matched);
    let mut p = p;
    p.facts.max_lookbehind = 1;
    assert_eq!(
        p.status(&[0xd800, 0x62, 0x61], 2, 0).0,
        MatchStatus::Matched
    );
    p.facts.max_lookbehind = 2;
    assert_eq!(
        p.error(&[0xd800, 0x62, 0x61], 2, 0),
        err(codes::ERROR_UTF32_ERR1, 0)
    );
}

// ---- MATCH_INVALID_UTF ----

#[test]
fn invalid_utf_fragments_around_a_lone_surrogate() {
    let facts = PatternFacts::default();
    let c = pat::<u16>(vec![Char(0x63), Match], true, facts).compile_options(MATCH_INVALID_UTF);
    let s = [0x61, 0x62, 0xd800, 0x63, 0x64];
    assert_eq!(c.attempts(&s), (vec![0, 1, 2, 3], Some((3, 4))));
    // A fragment that ends at a bad unit is NOTEOL; the next one NOTBOL.
    let b_end = pat::<u16>(
        vec![Char(0x62), Assert(Anchor::Dollar { endonly: false }), Match],
        true,
        facts,
    )
    .compile_options(MATCH_INVALID_UTF);
    assert_eq!(b_end.attempts(&s).1, None);
    let c_start = pat::<u16>(vec![Assert(Anchor::Circ), Char(0x63), Match], true, facts)
        .compile_options(MATCH_INVALID_UTF);
    assert_eq!(c_start.attempts(&s).1, None);
    // No match crosses the bad unit; `.` never takes it.
    let dot2 = pat::<u16>(vec![Any, Any, Match], true, facts).compile_options(MATCH_INVALID_UTF);
    assert_eq!(dot2.attempts(&[0x61, 0xdc00, 0x62]).1, None);
    assert_eq!(
        dot2.attempts(&[0x61, 0xdc00, 0xdc00, 0x62, 0x63]).1,
        Some((3, 5))
    );
    // Reversed surrogates, and a high one at the end.
    assert_eq!(dot2.attempts(&[0xdc00, 0xd800, 0x61, 0x62]).1, Some((2, 4)));
    assert_eq!(dot2.attempts(&[0x61, 0x62, 0xd800]).1, Some((0, 2)));
    // UTF-32: surrogates and values above U+10FFFF.
    let dot2 = pat::<u32>(vec![Any, Any, Match], true, facts).compile_options(MATCH_INVALID_UTF);
    assert_eq!(
        dot2.attempts(&[0x61, 0x11_0000, 0x62, 0x63]).1,
        Some((2, 4))
    );
    assert_eq!(dot2.attempts(&[0xd800, 0x61, 0xdfff, 0x62]).1, None);
}

// ---- partial matching at a split pair ----

#[test]
fn partial_matching_at_a_split_pair() {
    let p = pat::<u16>(
        vec![Char(0x78), Char(0x1_f600), Match],
        true,
        PatternFacts::default(),
    );
    for mode in [PARTIAL_HARD, PARTIAL_SOFT] {
        // The subject ends before the pair: partial.
        let (st, ov) = p.status(&[0x61, 0x78], 0, mode);
        assert_eq!((st, &ov[..2]), (MatchStatus::Partial, &[1, 2][..]));
        // It ends inside the pair: the UTF check rejects the subject...
        let s = [0x61, 0x78, 0xd83d];
        assert_eq!(
            p.error(&s, 0, mode),
            MatchError {
                code: codes::ERROR_UTF16_ERR1,
                offset: 2
            }
        );
        // ...and unchecked, the lone high surrogate is a character that is
        // not U+1F600, as upstream reads it: no partial match.
        assert_eq!(p.status(&s, 0, mode | NO_UTF_CHECK).0, MatchStatus::NoMatch);
    }
    // A literal run holding the pair: the same.
    let mut lit = Program::<u16>::new(vec![Literal(0), Match], 0);
    lit.utf = true;
    lit.compile_options = UTF;
    lit.literals.push(u16s("x\u{1f600}"));
    let lit = P {
        program: vm::verify(lit).unwrap_or_else(|e| panic!("verify: {e:?}")),
        facts: PatternFacts::default(),
    };
    assert_eq!(
        lit.status(&[0x61, 0x78], 0, PARTIAL_HARD).0,
        MatchStatus::Partial
    );
    let s = [0x61, 0x78, 0xd83d];
    assert_eq!(
        lit.status(&s, 0, PARTIAL_HARD | NO_UTF_CHECK).0,
        MatchStatus::NoMatch
    );
}
