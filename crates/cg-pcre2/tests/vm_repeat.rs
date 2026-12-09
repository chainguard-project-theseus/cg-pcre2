//! One-character repeats (#100): `Inst::RepeatOne` takes a run of
//! one-character items in one step and keeps one frame for backtracking
//! (design 4.3).
//!
//! - Long subjects match within the default limits, with O(1) heap for a
//!   repeat that does not backtrack; catastrophic patterns and
//!   `heap_limit=0` still trip.
//! - Differential: `X{q}` (a `RepeatOne`) and `(?:X){q}` (the general loop)
//!   give the same ovector, status and inspected range for every item,
//!   quantifier, template, subject and match mode in the tables.
//! - The verifier refuses a `RepeatOne` without a one-character item.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic, clippy::expect_used)]

use cg_pcre2::budget::Budget;
use cg_pcre2::codes;
use cg_pcre2::compile::{self, Settings};
use cg_pcre2::options::{
    CASELESS, DOTALL, NO_AUTO_POSSESS, NO_START_OPTIMIZE, NO_UTF_CHECK, NOTEMPTY, PARTIAL_HARD,
    PARTIAL_SOFT, UCP, UNSET, UTF,
};
use cg_pcre2::vm::memo;
use cg_pcre2::vm::{
    self, Bounds, Class, CodeUnit, Input, Inst, MatchState as VmState, Outcome, PartialMode,
    Program, RepeatMode, VerifyReason,
};
use cg_pcre2::{CompileOptions, MatchOptions, MatchState, MatchStatus, Regex};
use cg_pcre2_syntax::ir::{self, LowerOptions};
use cg_pcre2_syntax::parse::{self, ParseOptions};

/// Compiles for the VM only: these tests are about the VM's repeats, and
/// the linear engine would take the regular patterns (design 4.4).
fn compile_re(pattern: &[u8], options: u32) -> Regex {
    let co = CompileOptions {
        extra_options: cg_pcre2::options::CG_PCRE2_EXTRA_NO_LINEAR,
        ..CompileOptions::with_options(options)
    };
    match Regex::new(pattern, &co) {
        Ok(re) => re,
        Err(e) => panic!("{:?}: {e:?}", String::from_utf8_lossy(pattern)),
    }
}

/// The program `compile::compile` builds for `pattern`.
fn program(pattern: &[u8], options: u32) -> Program<u8> {
    let popts = ParseOptions {
        options,
        ..ParseOptions::default()
    };
    let ast = parse::parse(pattern, &popts).unwrap_or_else(|e| panic!("parse: {e:?}"));
    let ir = ir::lower(&ast, &LowerOptions::new(pattern)).unwrap_or_else(|e| panic!("{e:?}"));
    compile::compile(&ir, &Settings::default()).unwrap_or_else(|e| panic!("compile: {e:?}"))
}

fn has_repeat_one(p: &Program<u8>) -> bool {
    p.insts.iter().any(|i| matches!(i, Inst::RepeatOne { .. }))
}

/// `a` + `n` x `x` + `b`.
fn long_line(n: usize) -> Vec<u8> {
    let mut s = Vec::with_capacity(n + 2);
    s.push(b'a');
    s.resize(n + 1, b'x');
    s.push(b'b');
    s
}

// The issue's case: upstream matches `a.*b` on a 6 MB line with the
// default limits, and so does cg-pcre2 now, with a heap that does not grow
// with the subject.
#[test]
fn long_line_matches_with_default_limits() {
    let subject = long_line(6_000_000);
    let re = compile_re(b"a.*b", 0);
    let mut ov = vec![UNSET; 2];
    let mut st = MatchState::new();
    let out = re
        .match_at(&subject, 0, &MatchOptions::default(), &mut st, &mut ov)
        .expect("a.*b matches");
    assert_eq!(out.status, MatchStatus::Matched);
    assert_eq!(ov, [0, subject.len()]);
    assert!(st.heap_size() < 64 * 1024, "heap {}", st.heap_size());

    // A run that has to give back to find its follower: still one frame.
    let mut subject = long_line(1_000_000);
    subject.extend_from_slice(&[b'x'; 1000]);
    let re = compile_re(b"a[^b]*+b|a.*b", 0);
    let out = re
        .match_at(&subject, 0, &MatchOptions::default(), &mut st, &mut ov)
        .expect("matches");
    assert_eq!(out.status, MatchStatus::Matched);
    assert_eq!(ov, [0, 1_000_002]);
    assert!(st.heap_size() < 64 * 1024, "heap {}", st.heap_size());
}

// At the VM level: a greedy repeat that does not backtrack costs the
// attempt and one frame, whatever the length of the run; a greedy one that
// gives back n items costs one match call per item given back, also in a
// run of give-backs where what follows fails at once (#2240), which skips
// the loop's dispatch but not the charge.
#[test]
fn match_calls_follow_the_backtracking() {
    let calls = |pattern: &[u8], subject: &[u8]| {
        let prog = vm::verify(program(pattern, 0)).expect("verifies");
        let mut st = VmState::new();
        let mut budget = Budget::default();
        let out = vm::exec(&prog, &Input::new(subject, 0), &mut st, &mut budget, None);
        (out, budget.match_calls())
    };
    let subject = long_line(100_000);
    let (out, n) = calls(b"a.*", &subject);
    assert_eq!(
        out,
        Outcome::Match {
            start: 0,
            end: subject.len()
        }
    );
    assert!(n <= 2, "{n} match calls");
    let (out, n) = calls(b"a.*b", &subject);
    assert_eq!(
        out,
        Outcome::Match {
            start: 0,
            end: subject.len()
        }
    );
    assert!(n <= 3, "{n} match calls");
    // `x*[yz]` on 1000 x: 1000 items given back, one call each.
    let (out, n) = calls(b"x*[yz]", &[b'x'; 1000]);
    assert_eq!(out, Outcome::NoMatch);
    assert!((1000..=1002).contains(&n), "{n} match calls");
    // `x*y` and `x*\R` on 1000 x: what follows fails at once at each
    // item given back, so the run gives them back without going round
    // the loop (#1144), and still charges one call each (#2240).
    for pattern in [&b"x*y"[..], b"x*\\R"] {
        let (out, n) = calls(pattern, &[b'x'; 1000]);
        assert_eq!(out, Outcome::NoMatch);
        assert!((1000..=1002).contains(&n), "{n} match calls");
    }
    // Lazy: one call per item taken.
    let (out, n) = calls(b"x*?y", b"xxxxxxxxxxy");
    assert_eq!(out, Outcome::Match { start: 0, end: 11 });
    assert!((10..=12).contains(&n), "{n} match calls");
    // Possessive: no frame at all.
    let (out, n) = calls(b"x*+", &[b'x'; 1000]);
    assert_eq!(
        out,
        Outcome::Match {
            start: 0,
            end: 1000
        }
    );
    assert_eq!(n, 1);
}

// A `\R` after a greedy `\S+` fails at once only at a unit that starts
// no newline (`Machine::newline_fails`): the give-back to the NEL's (or
// LS's) lead byte in UTF mode, above the minimum's end, is not such a
// unit, so `\R` runs there and matches. A guard that let a UTF lead byte
// through would give back past the newline and answer no match.
#[test]
fn newline_follower_keeps_its_newlines() {
    for (pattern, options, subject, end) in [
        (&br"\S+\R"[..], UTF, "ab\u{85}".as_bytes(), 4),
        (br"\S+\R", UTF, "ab\u{2028}".as_bytes(), 5),
        (br"\S+\R", 0, b"ab\x85".as_slice(), 3),
        (br"\S+\R", 0, b"ab\r\n".as_slice(), 4),
    ] {
        let re = compile_re(pattern, options);
        let mut st = MatchState::new();
        let mut ov = vec![UNSET; 2];
        let out = re
            .match_at(subject, 0, &MatchOptions::default(), &mut st, &mut ov)
            .expect("answers");
        assert_eq!(out.status, MatchStatus::Matched, "{subject:?}");
        assert_eq!(
            ov,
            [0, end],
            "{subject:?}: got = {ov:?}, wanted = [0, {end}]"
        );
    }
}

// Negative: a catastrophic pattern still trips match_limit with the
// default limits without memoization (with it, it answers: #192,
// ABI-021), and a heap limit of 0 still trips at once. The subject has the
// required "b", so the start optimizations let the attempt run.
#[test]
fn limits_still_trip() {
    let mut st = MatchState::new();
    let mut ov = vec![UNSET; 4];
    let re = compile_re(b"(a+)+b", 0);
    let subject = [&[b'a'; 30][..], b"cb"].concat();
    cg_pcre2::vm::memo::set_mode(cg_pcre2::vm::memo::Mode::Off);
    let err = re
        .match_at(&subject, 0, &MatchOptions::default(), &mut st, &mut ov)
        .unwrap_err();
    cg_pcre2::vm::memo::set_mode(cg_pcre2::vm::memo::Mode::Auto);
    assert_eq!(err.code, codes::ERROR_MATCHLIMIT);
    assert_eq!(ov, [UNSET; 4]);
    // Upstream's default limits (a hardened build's are lower, which keeps
    // libpcre2's behaviour).
    let mut upstream = MatchOptions::default();
    upstream.limits.match_limit = cg_pcre2::vm::memo::UPSTREAM_LIMIT;
    upstream.limits.depth_limit = cg_pcre2::vm::memo::UPSTREAM_LIMIT;
    let out = re
        .match_at(&subject, 0, &upstream, &mut st, &mut ov)
        .expect("answers");
    assert_eq!(out.status, MatchStatus::NoMatch);

    let re = compile_re(b"a.*b", 0);
    let mut options = MatchOptions::default();
    options.limits.heap_limit = 0;
    let err = re
        .match_at(&long_line(10), 0, &options, &mut st, &mut ov)
        .unwrap_err();
    assert_eq!(err.code, codes::ERROR_HEAPLIMIT);

    // Giving back is charged: x*[yz] on many x trips a small match limit
    // (and a small depth limit never sees more than one frame; 2 is the
    // least that runs an attempt, #1775). The
    // start optimizations and auto-possessification are off, or the
    // missing `y` or `z` would end the match before any giving back.
    let unoptimized = NO_AUTO_POSSESS | NO_START_OPTIMIZE;
    let re = compile_re(b"x*[yz]", unoptimized);
    let mut options = MatchOptions::default();
    options.limits.match_limit = 100;
    let err = re
        .match_at(&[b'x'; 1000], 0, &options, &mut st, &mut ov)
        .unwrap_err();
    assert_eq!(err.code, codes::ERROR_MATCHLIMIT);
    let mut options = MatchOptions::default();
    options.limits.depth_limit = 2;
    let out = re
        .match_at(b"xxxxxxxxxxy", 0, &options, &mut st, &mut ov)
        .expect("matches");
    assert_eq!(out.status, MatchStatus::Matched);
    // The lazy form is charged per item taken.
    let re = compile_re(b"x*?y", unoptimized);
    let mut options = MatchOptions::default();
    options.limits.match_limit = 100;
    let err = re
        .match_at(&[b'x'; 1000], 0, &options, &mut st, &mut ov)
        .unwrap_err();
    assert_eq!(err.code, codes::ERROR_MATCHLIMIT);
}

// A lazy repeat's counts that the unit after it rules out are not tried,
// with or without a capture between the item and that unit, and each is
// charged as the count would be: every shape here answers at the least
// match limit and the least depth limit it needs when each count is
// tried, and not one below either (a repeat keeps one frame at a time).
// In `x{0,3}?y` on `xxxz` the last count, with no counts left after it,
// is ruled out too, and the repeat fails without a frame; in
// `(x{0,3}?)y|q` that count also leaves out its capture's writes with the
// alternation's frame below it.
//
// libpcre2 10.49 needs more of both (pcre2test's `find_limits`, the last
// two figures of each row): its lazy repeat calls `match()` for each count
// it tries, and the call is a frame on its chain while the count runs,
// where a `RepeatOne` keeps one frame for all its counts (ABI-004). So
// each shape also answers at libpcre2's least limits. A depth limit
// below 2 trips every attempt before its first item, as libpcre2's
// (#1775), so the least depth limit is 2 where the frames need fewer.
#[test]
fn ruled_out_lazy_counts_are_charged() {
    let unoptimized = NO_AUTO_POSSESS | NO_START_OPTIMIZE;
    for (pattern, options, subject, status, least, depth, upstream) in [
        (
            &b"x*?y"[..],
            unoptimized,
            &b"xxxxxxxxxxy"[..],
            MatchStatus::Matched,
            12,
            2,
            (13, 3),
        ),
        (
            br"\*\*(.+?)\*\*",
            0,
            b"a **bold text here** b",
            MatchStatus::Matched,
            16,
            2,
            (17, 4),
        ),
        (
            br"\*\*(.+?)\*\*",
            0,
            b"**abcdefghij",
            MatchStatus::NoMatch,
            12,
            2,
            (13, 4),
        ),
        (
            b"x{0,3}?y",
            unoptimized,
            b"xxxz",
            MatchStatus::NoMatch,
            4,
            2,
            (6, 3),
        ),
        (
            br"(x{0,3}?)y|q",
            unoptimized,
            b"xxxz",
            MatchStatus::NoMatch,
            6,
            2,
            (8, 4),
        ),
    ] {
        let re = compile_re(pattern, options);
        let run = |match_limit: u32, depth_limit: u32| {
            let mut mo = MatchOptions::default();
            mo.limits.match_limit = match_limit;
            mo.limits.depth_limit = depth_limit;
            let mut ov = vec![UNSET; 4];
            re.match_at(subject, 0, &mo, &mut MatchState::new(), &mut ov)
                .map(|o| o.status)
                .map_err(|e| e.code)
        };
        let name = String::from_utf8_lossy(pattern);
        let limits = MatchOptions::default().limits;
        let got = run(least, limits.depth_limit);
        assert_eq!(
            got,
            Ok(status),
            "{name} at match limit {least}: got = {got:?}"
        );
        let got = run(least - 1, limits.depth_limit);
        assert_eq!(
            got,
            Err(codes::ERROR_MATCHLIMIT),
            "{name} at match limit {}: got = {got:?}",
            least - 1
        );
        let got = run(limits.match_limit, depth);
        assert_eq!(
            got,
            Ok(status),
            "{name} at depth limit {depth}: got = {got:?}"
        );
        let got = run(limits.match_limit, depth - 1);
        assert_eq!(
            got,
            Err(codes::ERROR_DEPTHLIMIT),
            "{name} at depth limit {}: got = {got:?}",
            depth - 1
        );
        let got = run(upstream.0, upstream.1);
        assert_eq!(
            got,
            Ok(status),
            "{name} at libpcre2's least limits {upstream:?}: got = {got:?}"
        );
    }
}

// The heap limit where a count's frame and its capture's two trail
// entries pass it and the frame alone does not, answered as on main. On
// `**abcdefghij`, every count of `(.+?)` but the first is ruled out. With
// 22 empty groups in front (64-bit layouts), a count's check passes 1 KiB
// (1048 bytes) where the frame alone does not (984), so 1 KiB is the heap
// limit and 2 KiB is no match. With 21 groups the check comes to 1008
// bytes, and 1 KiB is no match. The first count is tried, from the same
// stack and trail as the ruled-out ones, and reaches the limit itself, so
// this does not tell whether a ruled-out count is charged its trail
// entries; `vm::exec`'s `a_ruled_out_lazy_count_is_charged_its_capture_writes`
// pins that.
#[cfg(target_pointer_width = "64")]
#[test]
fn ruled_out_lazy_counts_meet_the_heap_limit() {
    let run = |groups: usize, kib: u32| {
        let mut pattern = b"()".repeat(groups);
        pattern.extend_from_slice(br"\*\*(.+?)\*\*");
        let re = compile_re(&pattern, NO_START_OPTIMIZE);
        let mut mo = MatchOptions::default();
        mo.limits.heap_limit = kib;
        let mut ov = vec![UNSET; 2];
        re.match_at(b"**abcdefghij", 0, &mo, &mut MatchState::new(), &mut ov)
            .map(|o| o.status)
            .map_err(|e| e.code)
    };
    for (groups, kib, want) in [
        (22, 1, Err(codes::ERROR_HEAPLIMIT)),
        (22, 2, Ok(MatchStatus::NoMatch)),
        (21, 1, Ok(MatchStatus::NoMatch)),
    ] {
        let got = run(groups, kib);
        assert_eq!(
            got, want,
            "{groups} groups at {kib} KiB: got = {got:?}, wanted = {want:?}"
        );
    }
}

/// A callout handler that lets every callout go on.
struct Proceed;

impl vm::CalloutHandler for Proceed {
    fn callout(&mut self, _: &vm::CalloutBlock<'_, u8>) -> i32 {
        0
    }
}

// A ruled-out lazy count inspects what its failing literal would: in UTF
// mode the two-unit `é` does not fit after `a` at 1, so nothing there is
// compared, and the inspected end stays at 1 (libpcre2 10.49's
// `rightchar`). The callout makes the VM run, without memoization.
#[test]
fn ruled_out_lazy_counts_keep_the_inspected_range() {
    let re = compile_re("(*UTF)(?C1)(?:.{0,1}?\u{e9}|)".as_bytes(), UTF);
    let mut ov = vec![UNSET; 2];
    let out = re
        .match_with_callout(
            b"ab",
            0,
            &MatchOptions::default(),
            &mut MatchState::new(),
            &mut ov,
            Some(&mut Proceed),
        )
        .expect("matches");
    assert_eq!(out.status, MatchStatus::Matched);
    assert_eq!(ov, [0, 0]);
    assert_eq!(
        out.rightchar, 1,
        "rightchar: got = {}, wanted = 1",
        out.rightchar
    );
}

// A one-unit character tested at a UTF character longer than one unit
// inspects that unit alone, as libpcre2 10.49's `OP_CHAR` does: it
// compares unit by unit and moves past the unit that differs. After a
// lazy, greedy or no repeat, and in a repeat's minimum, `rightchar` ends
// one unit into the subject's character. A `Literal` (`é`) still counts up
// to the unit that differs. The callout makes the VM run, without
// memoization; each figure is pcre2test's `allusedtext`.
#[test]
fn a_one_unit_character_inspects_one_unit_of_a_wider_one() {
    for (pattern, subject, rightchar) in [
        ("(*UTF)(?C1)(?:.{0,1}?a|)", "x\u{e9}", 2),
        ("(*UTF)(?C1)(?:.{0,1}?a|)", "x\u{20ac}", 2),
        ("(*UTF)(?C1)(?:.{0,1}?[a]|)", "x\u{e9}", 2),
        ("(*UTF)(?C1)(?:.?a|)", "x\u{e9}", 2),
        ("(*UTF)(?C1)(?:x?b|)", "x\u{e9}", 2),
        ("(*UTF)(?C1)(?:xa+|)", "x\u{e9}", 2),
        ("(*UTF)(?C1)(?:.{0,1}?a|)", "xy", 2),
        ("(*UTF)(?C1)(?:.{0,1}?\u{e9}|)", "x\u{e8}", 3),
    ] {
        let re = compile_re(pattern.as_bytes(), UTF);
        let mut ov = vec![UNSET; 2];
        let out = re
            .match_with_callout(
                subject.as_bytes(),
                0,
                &MatchOptions::default(),
                &mut MatchState::new(),
                &mut ov,
                Some(&mut Proceed),
            )
            .expect("matches");
        assert_eq!(out.status, MatchStatus::Matched, "{pattern} on {subject}");
        assert_eq!(ov, [0, 0], "{pattern} on {subject}");
        assert_eq!(
            out.rightchar, rightchar,
            "{pattern} on {subject}: rightchar: got = {}, wanted = {rightchar}",
            out.rightchar
        );
    }
}

// Which repeats compile to RepeatOne.
#[test]
fn compiled_shapes() {
    for (pattern, options) in [
        ("a*", 0),
        ("a+?", 0),
        ("a{2,5}+", 0),
        ("[a-z]{2,}", 0),
        ("\\d*", 0),
        (".?", 0),
        ("\\C*", 0),
        ("\\x{e9}*", UTF),
        ("(?i)\\x{e9}+", UTF),
        ("\\p{L}*", UTF),
        ("[^a]*", 0),
        ("\\h+", 0),
        ("\\V+", UTF),
        ("\\R*", 0),
        ("\\R{2,}?", UTF),
        ("\\X*", UTF),
        ("\\X{2,5}", 0),
        ("\\X+?", UTF),
    ] {
        let p = program(pattern.as_bytes(), options);
        assert!(has_repeat_one(&p), "/{pattern}/: {:?}", p.insts);
        vm::verify(p).unwrap_or_else(|e| panic!("/{pattern}/: {e:?}"));
    }
    for (pattern, options) in [
        ("(?:a)*", 0),
        ("(?:\\S)*", 0),
        ("(ab)*", 0),
        ("(?:\\X)*", UTF),
    ] {
        let p = program(pattern.as_bytes(), options);
        assert!(!has_repeat_one(&p), "/{pattern}/: {:?}", p.insts);
    }
    let p = program(b"a{1}", 0);
    assert_eq!(p.insts.first(), Some(&Inst::Char(u32::from(b'a'))));
    let p = program(b"a{2,5}?", 0);
    assert_eq!(
        p.insts.first(),
        Some(&Inst::RepeatOne {
            min: 2,
            max: 5,
            mode: RepeatMode::Lazy
        })
    );
}

/// One match: the status, ovector, captures and inspected range, or the
/// error code.
#[derive(Debug, PartialEq, Eq)]
enum Res {
    Matched(Vec<usize>, u32, usize, usize),
    Partial(Vec<usize>, usize, usize),
    NoMatch,
    Error(i32),
}

fn run(re: &Regex, subject: &[u8], options: u32) -> Res {
    run_with(re, subject, &MatchOptions::with_options(options))
}

fn run_with(re: &Regex, subject: &[u8], mo: &MatchOptions) -> Res {
    let mut ov = vec![UNSET; 2 * (re.capture_count() as usize + 1)];
    let mut st = MatchState::new();
    match re.match_at(subject, 0, mo, &mut st, &mut ov) {
        Err(e) => Res::Error(e.code),
        Ok(out) => match out.status {
            MatchStatus::Matched => Res::Matched(ov, out.captures, out.leftchar, out.rightchar),
            MatchStatus::Partial => Res::Partial(ov, out.leftchar, out.rightchar),
            MatchStatus::NoMatch => Res::NoMatch,
        },
    }
}

/// One-character items, with the compile options they need.
const ITEMS: &[(&str, u32)] = &[
    ("a", 0),
    ("a", CASELESS),
    ("[ab]", 0),
    ("[^b]", 0),
    ("[^b]", CASELESS),
    (".", 0),
    (".", DOTALL),
    ("\\d", 0),
    ("\\w", 0),
    ("\\s", 0),
    ("\\h", 0),
    ("\\v", 0),
    ("\\N", 0),
    ("a", UTF),
    ("[^a]", UTF),
    (".", UTF),
    ("\\x{e9}", UTF),
    ("\\x{e9}", UTF | CASELESS),
    ("\\x{100}", UTF | CASELESS),
    ("[\\x{e9}a]", UTF),
    ("[^\\x{e9}]", UTF),
    ("\\p{L}", UTF),
    ("\\P{L}", UTF),
    ("\\w", UTF | UCP),
    ("\\C", 0),
    ("\\H", UTF),
    ("\\x{2c65}", UTF | CASELESS),
    // Outside UTF mode a run of these is scanned unit by unit (#308).
    ("\\H", 0),
    ("\\V", 0),
    ("\\S", 0),
    ("\\D", 0),
    ("\\W", 0),
    ("\\xff", 0),
    ("[^\\x00]", 0),
    ("[\\x00\\xff]", 0),
    // Outside UTF mode a run of a character, caseless or not, is scanned
    // in one loop too (#407).
    ("\\x00", 0),
    ("\\xff", CASELESS),
    // Classes with properties: the loop tests them with `class_has`.
    ("\\d", UCP),
    ("\\D", UCP),
    ("\\w", UCP),
    ("\\S", UCP),
    ("\\p{L}", 0),
    ("\\P{Lu}", 0),
    ("[\\p{Lu}a-c]", 0),
];

const QUANTIFIERS: &[&str] = &[
    "*", "+", "?", "{2}", "{2,}", "{1,3}", "{0,2}", "{3,}", "*?", "+?", "??", "{2}?", "{2,}?",
    "{1,3}?", "{0,2}?", "*+", "++", "?+", "{2,}+", "{1,3}+",
];

/// `Q` is the quantified item.
const TEMPLATES: &[&str] = &[
    "Q",
    "(Q)b",
    "^(Q)(Q)$",
    "(Q)(a|\\x{e9}|b)?c",
    "x(Q)y",
    "(Q)\\z",
    "(?:(Q)b)+",
    "(Q)(?=b)",
    "(Q)(*SKIP)b|.",
    "(Q)(*COMMIT)a",
];

const SUBJECTS: &[&str] = &[
    "",
    "a",
    "aaab",
    "aAab",
    "abcabc",
    "bbb",
    "xaaay",
    "xay",
    "a\nb\n",
    "a\r\nb",
    "12 34\tb",
    "\u{e9}\u{c9}b",
    "a\u{e9}\u{100}\u{101}b",
    "\u{e9}\u{e9}\u{e9}",
    "\u{2c65}\u{23a}\u{2c65}c",
    "aa\u{e9}c",
    "  \u{a0}\u{2000}b",
    "x\u{e9}\u{e9}y",
];

/// Subjects with bytes that are not UTF-8, for items outside UTF mode: NUL
/// and 0xFF, at the start, inside a run and at the end.
const BYTE_SUBJECTS: &[&[u8]] = &[
    b"\x00",
    b"\xff",
    b"\xff\xff\x00b",
    b"a\x00\xffa\xff",
    b"\x00\x00\xff\xff\x00",
    b" \t\xa0\x0b\x85\xffb",
];

// Differential: the RepeatOne form and the general loop agree.
#[test]
fn repeat_one_matches_the_general_loop() {
    let mut checked = 0usize;
    for &(item, options) in ITEMS {
        for q in QUANTIFIERS {
            let fast_q = format!("{item}{q}");
            let slow_q = format!("(?:{item}){q}");
            for t in TEMPLATES {
                let fast = t.replace('Q', &fast_q);
                let slow = t.replace('Q', &slow_q);
                if options & UTF == 0 && fast.contains("\\x{") {
                    continue;
                }
                let fast_re = compile_re(fast.as_bytes(), options);
                let slow_re = compile_re(slow.as_bytes(), options);
                let bytes: &[&[u8]] = if options & UTF == 0 {
                    BYTE_SUBJECTS
                } else {
                    &[]
                };
                for subject in SUBJECTS
                    .iter()
                    .map(|s| s.as_bytes())
                    .chain(bytes.iter().copied())
                {
                    for mode in [0, NOTEMPTY, PARTIAL_SOFT, PARTIAL_HARD] {
                        let a = run(&fast_re, subject, mode);
                        let b = run(&slow_re, subject, mode);
                        // Upstream's `OP_ALLANY` and `OP_ANYBYTE` repeats
                        // fail a minimum the subject cannot meet without
                        // inspecting the units left, so without the
                        // partial match the general loop can find, and
                        // with less text used (#280,
                        // `tests/match_semantics.rs`).
                        if any_unit(item, options) && a != b {
                            let partial = mode & (PARTIAL_SOFT | PARTIAL_HARD) != 0;
                            let ok = match (&a, &b) {
                                (Res::Matched(o1, c1, l1, r1), Res::Matched(o2, c2, l2, r2)) => {
                                    (o1, c1, l1) == (o2, c2, l2) && r1 < r2
                                }
                                (_, Res::Partial(..)) => partial,
                                _ => false,
                            };
                            assert!(
                                ok,
                                "/{fast}/ vs /{slow}/ options {options:#x} mode {mode:#x}: {a:?} {b:?}"
                            );
                            continue;
                        }
                        assert_eq!(
                            a,
                            b,
                            "/{fast}/ vs /{slow}/ options {options:#x} mode {mode:#x} on {:?}",
                            String::from_utf8_lossy(subject)
                        );
                        checked += 1;
                    }
                }
            }
        }
    }
    assert!(checked > 100_000, "{checked}");
}

/// An item upstream compiles to `OP_ALLANY` or `OP_ANYBYTE`.
fn any_unit(item: &str, options: u32) -> bool {
    item == "\\C" || (item == "." && options & DOTALL != 0 && options & UTF == 0)
}

/// A program over `U` for one item under `rep`: the item as a `RepeatOne`
/// when `rep` is set, otherwise the same count as a general loop (`Split`
/// back to the item), then `Match`.
fn wide_program<U>(item: Inst, class: Class, rep: Option<RepeatMode>) -> vm::VerifiedProgram<U> {
    let insts = match rep {
        Some(mode) => vec![
            Inst::RepeatOne {
                min: 1,
                max: u32::MAX,
                mode,
            },
            item,
            Inst::Match,
        ],
        // `item+`: the item, then a choice between another and the end.
        None => vec![
            item,
            Inst::Split {
                first: 0,
                second: 2,
            },
            Inst::Match,
        ],
    };
    let mut p = Program::<U>::new(insts, 0);
    p.classes.push(class);
    vm::verify(p).expect("verifies")
}

// Differential (#308, #192): a greedy class repeat inside a lookaround or
// an atomic group gives back in place without memoization and through
// its popped frame with it (`repeat_back` checks each count against the
// memo table). Both agree with the general loop, and with each other,
// with memoization off, on from the first step and automatic.
#[test]
fn greedy_repeats_in_memoized_groups_match_the_general_loop() {
    let pairs = [
        ("(?=[\\p{L}a-c]+c)\\w", "(?=(?:[\\p{L}a-c])+c)\\w"),
        ("(?>[^\\d]+)\\d", "(?>(?:[^\\d])+)\\d"),
        ("(?:(?=[\\p{Lu}x]*y)\\w)+z", "(?:(?=(?:[\\p{Lu}x])*y)\\w)+z"),
        ("(?![a-z\\p{N}]+!)[a-z]+", "(?!(?:[a-z\\p{N}])+!)[a-z]+"),
        ("(?:(?>[\\w\\p{P}]+)b|a)+$", "(?:(?>(?:[\\w\\p{P}])+)b|a)+$"),
    ];
    let subjects: [&[u8]; 6] = [
        b"abcabcab",
        b"xyz!12ab!",
        b"XXxXyXxz",
        b"aaaaaaaaaaaaaaaaaaaaaaaab",
        b"ab.cd,ab",
        b"aaaaaaaaaaaaaaaaaaaaaaaa!",
    ];
    // Memoization runs only at upstream's limits or above, which a
    // hardened build's defaults are not.
    let mut mo = MatchOptions::default();
    mo.limits.match_limit = memo::UPSTREAM_LIMIT;
    mo.limits.depth_limit = memo::UPSTREAM_LIMIT;
    let mut memoized = 0u64;
    for options in [0, UCP] {
        for (fast, slow) in pairs {
            // The full compiles: a fast-tier call runs under a match limit too
            // low to memoize (`engine::TIER_MATCH_LIMIT`).
            let fast_re = compile_re(fast.as_bytes(), options);
            fast_re.tier_up_for_tests();
            let slow_re = compile_re(slow.as_bytes(), options);
            slow_re.tier_up_for_tests();
            for subject in subjects {
                let mut results = Vec::new();
                for mode in [memo::Mode::Off, memo::Mode::Always, memo::Mode::Auto] {
                    memo::set_mode(mode);
                    memo::take_stats();
                    let a = run_with(&fast_re, subject, &mo);
                    memoized += memo::take_stats().activations;
                    let b = run_with(&slow_re, subject, &mo);
                    memo::set_mode(memo::Mode::Auto);
                    assert_eq!(
                        a,
                        b,
                        "/{fast}/ options {options:#x} {mode:?} on {:?}",
                        String::from_utf8_lossy(subject)
                    );
                    results.push(a);
                }
                assert!(
                    results.windows(2).all(|w| w[0] == w[1]),
                    "/{fast}/ on {:?}: {results:?}",
                    String::from_utf8_lossy(subject)
                );
            }
        }
    }
    // Memoization ran on the fast forms.
    assert!(memoized > 0);
}

// Differential (#308): classes that share a property item, plain and
// negated, each get their own table (`verify` evaluates each distinct
// item once), so every RepeatOne still agrees with its general loop.
#[test]
fn classes_sharing_a_property_keep_their_own_tables() {
    let pairs = [
        ("[\\p{Lu}1]+[\\P{Lu}1]+", "(?:[\\p{Lu}1])+(?:[\\P{Lu}1])+"),
        ("[\\P{Lu}1]+[\\p{Lu}1]+", "(?:[\\P{Lu}1])+(?:[\\p{Lu}1])+"),
        ("[^\\p{N}a]+[\\p{N}a]+$", "(?:[^\\p{N}a])+(?:[\\p{N}a])+$"),
    ];
    let subjects: [&[u8]; 6] = [
        b"AB1cd",
        b"ab1CD",
        b"\xc0\xc1\xe0\xe1",
        b"\xe0\xe1\xc0\xc1",
        b"xy12a3",
        b"12xy",
    ];
    let mut checked = 0usize;
    for options in [0, UCP] {
        for (fast, slow) in pairs {
            let fast_re = compile_re(fast.as_bytes(), options);
            let slow_re = compile_re(slow.as_bytes(), options);
            for subject in subjects {
                for mode in [0, PARTIAL_SOFT, PARTIAL_HARD] {
                    assert_eq!(
                        run(&fast_re, subject, mode),
                        run(&slow_re, subject, mode),
                        "/{fast}/ options {options:#x} mode {mode:#x} on {subject:x?}"
                    );
                    checked += 1;
                }
            }
        }
    }
    assert_eq!(checked, 108);
}

// Differential (#308): outside UTF mode a 16-bit or 32-bit run is scanned
// unit by unit; units of 256 and above go through the class's ranges, as
// the item's own step does, so the RepeatOne and the general loop give
// the same outcome and the same inspected range, partial matching
// included.
#[test]
fn wide_unit_runs_match_the_general_loop() {
    let subjects: [&[u16]; 7] = [
        &[],
        &[0x61, 0x100, 0x17f, 0x180, 0x61],
        &[0x2c65, 0x2c65, 0x41],
        &[0x2000, 0x3000, 0x20, 0x09, 0x0a],
        &[0x62, 0x63, 0x17f],
        &[0xffff, 0x00, 0x2028, 0x61],
        &[0x61, 0x62, 0xff, 0x100, 0x63],
    ];
    let checked = wide_runs(&subjects);
    assert!(checked >= 200, "{checked}");
    // The same subjects in 32-bit units, and units above 0xffff.
    let mut wide: Vec<Vec<u32>> = subjects
        .iter()
        .map(|s| s.iter().map(|&u| u32::from(u)).collect())
        .collect();
    wide.push(vec![0x10000, 0x61, 0x10ffff, 0x17f]);
    wide.push(vec![0x62, 0x1f600, 0x2c65, 0x2c65]);
    let wide: Vec<&[u32]> = wide.iter().map(Vec::as_slice).collect();
    assert!(wide_runs(&wide) > checked);
}

/// [`wide_unit_runs_match_the_general_loop`] over `U`: compares each item's
/// RepeatOne with its general loop on `subjects` and returns how many
/// comparisons it made.
fn wide_runs<U: CodeUnit + std::fmt::LowerHex>(subjects: &[&[U]]) -> usize {
    let mut class = Class::new();
    class.add_range(u32::from(b'a'), u32::from(b'c'));
    class.add_range(0x100, 0x17f);
    let mut negated = class.clone();
    negated.negated = true;
    // `add_range` puts everything below 256 in the bitmap, but a program
    // may also carry a range there: membership is bits, ranges and props.
    let low_range = Class {
        ranges: vec![(u32::from(b'a'), u32::from(b'b')), (0xff, 0x101)],
        ..Class::new()
    };
    let mut low_range_negated = low_range.clone();
    low_range_negated.negated = true;
    let items = [
        (Inst::Class(0), class.clone()),
        (Inst::Class(0), negated),
        (Inst::Class(0), low_range),
        (Inst::Class(0), low_range_negated),
        (Inst::Char(0x2c65), Class::new()),
        (Inst::NotChar(0x2c65), Class::new()),
        (Inst::HSpace { negated: false }, Class::new()),
        (Inst::HSpace { negated: true }, Class::new()),
        (Inst::VSpace { negated: false }, Class::new()),
        (Inst::VSpace { negated: true }, Class::new()),
        (Inst::AnyUnit, Class::new()),
    ];
    let mut checked = 0usize;
    for (item, class) in &items {
        let slow = wide_program::<U>(*item, class.clone(), None);
        for mode in [RepeatMode::Greedy, RepeatMode::Possessive] {
            let fast = wide_program::<U>(*item, class.clone(), Some(mode));
            for &subject in subjects {
                for partial in [PartialMode::Off, PartialMode::Soft, PartialMode::Hard] {
                    let bounds = Bounds {
                        partial,
                        ..Bounds::default()
                    };
                    let run = |p: &vm::VerifiedProgram<U>| {
                        let mut st = VmState::new();
                        let mut budget = Budget::default();
                        vm::exec_with(
                            p,
                            &Input::new(subject, 0),
                            &bounds,
                            &mut st,
                            &mut budget,
                            None,
                        )
                    };
                    let a = run(&fast);
                    let b = run(&slow);
                    // A possessive run never gives an item back, so it can
                    // only differ from the loop where the loop does.
                    if mode == RepeatMode::Greedy || a.0 == b.0 {
                        assert_eq!(a, b, "{item:?} {mode:?} {partial:?} on {subject:x?}");
                    }
                    checked += 1;
                }
            }
        }
    }
    checked
}

// Unchecked invalid UTF never breaks the matcher: every result stays inside
// the subject with its start before its end.
#[test]
fn invalid_utf_without_check_stays_in_bounds() {
    let subjects: &[&[u8]] = &[
        b"\x80\x80\x80b",
        b"a\x80\x80\xc3\xa9\x80b",
        b"\xc3\xc3\xa9\xe2\x82",
        b"\xff\xfe\x80a\x80",
        b"\xe2\x82\xac\x80\x80\x80\x80\x80\x80x",
    ];
    for pattern in [
        ".*b",
        ".*?b",
        ".+x",
        ".{2,}\\z",
        "[^a]*a",
        "(.*)(.)",
        "(.+?)(\\x80)",
        "(\\x{e9}*)b",
    ] {
        let re = compile_re(pattern.as_bytes(), UTF);
        for &subject in subjects {
            for mode in [NO_UTF_CHECK, NO_UTF_CHECK | PARTIAL_SOFT] {
                match run(&re, subject, mode) {
                    Res::Matched(ov, ..) | Res::Partial(ov, ..) => {
                        for pair in ov.chunks(2) {
                            if pair[0] != UNSET {
                                assert!(pair[0] <= pair[1] && pair[1] <= subject.len());
                            }
                        }
                    }
                    Res::NoMatch => {}
                    Res::Error(e) => panic!("/{pattern}/ on {subject:?}: {e}"),
                }
            }
        }
    }
}

fn verify_err(insts: Vec<Inst>) -> VerifyReason {
    match vm::verify(Program::<u8>::new(insts, 0)) {
        Ok(_) => panic!("verified"),
        Err(e) => {
            assert_eq!(e.code, codes::ERROR_INTERNAL);
            e.reason
        }
    }
}

// Negative: the verifier refuses a RepeatOne whose next instruction is not
// an item it repeats (a one-character item or `\X`), one at the end, one
// whose item is last, and `min > max`.
#[test]
fn verifier_checks_repeat_one() {
    let rep = |min, max| Inst::RepeatOne {
        min,
        max,
        mode: RepeatMode::Greedy,
    };
    let a = Inst::Char(u32::from(b'a'));
    let ok = vm::verify(Program::<u8>::new(vec![rep(0, 3), a, Inst::Match], 0));
    assert!(ok.is_ok());
    // `\X` in every mode (#1332).
    for mode in [RepeatMode::Greedy, RepeatMode::Lazy, RepeatMode::Possessive] {
        let p = Program::<u8>::new(
            vec![
                Inst::RepeatOne {
                    min: 0,
                    max: 3,
                    mode,
                },
                Inst::ExtGrapheme,
                Inst::Match,
            ],
            0,
        );
        assert!(vm::verify(p).is_ok(), "{mode:?}");
    }
    for bad in [
        Inst::Split {
            first: 0,
            second: 0,
        },
        rep(0, 1),
        Inst::Match,
        Inst::Fail,
        Inst::Save(0),
        Inst::AtomicStart,
    ] {
        assert_eq!(
            verify_err(vec![rep(0, 1), bad, a, Inst::Match]),
            VerifyReason::BadOperand,
            "{bad:?}"
        );
    }
    assert_eq!(
        verify_err(vec![Inst::Match, rep(0, 1)]),
        VerifyReason::FallsOffEnd
    );
    assert_eq!(verify_err(vec![rep(0, 1), a]), VerifyReason::FallsOffEnd);
    assert_eq!(
        verify_err(vec![rep(3, 2), a, Inst::Match]),
        VerifyReason::BadOperand
    );
}

// Hand-built programs: a literal run item gives back its whole length, and
// `\C` gives back one unit in UTF mode.
#[test]
fn fixed_width_items_give_back_their_width() {
    let mut p = Program::<u8>::new(
        vec![
            Inst::RepeatOne {
                min: 0,
                max: u32::MAX,
                mode: RepeatMode::Greedy,
            },
            Inst::Literal(0),
            Inst::Literal(1),
            Inst::Match,
        ],
        0,
    );
    p.literals = vec![b"ab".to_vec(), b"abc".to_vec()];
    let p = vm::verify(p).expect("verifies");
    let mut st = VmState::new();
    let out = vm::exec(
        &p,
        &Input::new(b"abababc", 0),
        &mut st,
        &mut Budget::default(),
        None,
    );
    assert_eq!(out, Outcome::Match { start: 0, end: 7 });

    let re = compile_re(b"(\\C*)(\\xc3\\xa9)", 0);
    assert_eq!(
        run(&re, "a\u{e9}\u{e9}".as_bytes(), 0),
        Res::Matched(vec![0, 5, 0, 3, 3, 5], 3, 0, 5)
    );
}

// ---- `\X` runs (#1332) ----

/// The least `match_limit` and the least `depth_limit` (the other at its
/// default) with which `re` matches `subject`, searched up from 1.
fn least_limits(re: &Regex, subject: &[u8]) -> [u32; 2] {
    let least = |set: fn(&mut MatchOptions, u32)| {
        let mut st = MatchState::new();
        let mut ov = vec![UNSET; 2 * (re.capture_count() as usize + 1)];
        (1..=64)
            .find(|&v| {
                let mut mo = MatchOptions::default();
                set(&mut mo, v);
                matches!(
                    re.match_at(subject, 0, &mo, &mut st, &mut ov),
                    Ok(out) if out.status == MatchStatus::Matched
                )
            })
            .unwrap_or_else(|| panic!("{:?}: no match up to 64", re.pattern()))
    };
    [
        least(|mo, v| mo.limits.match_limit = v),
        least(|mo, v| mo.limits.depth_limit = v),
    ]
}

// A greedy `\X` repeat is one run with one frame: `^\X*$` matches a line
// longer than the default match limit, as libpcre2 10.49 does, and needs
// the least limits libpcre2 does. As a counted loop it took a frame and a
// match call per cluster: 4,000,002 and 4,000,001 on 4,000,000 `a`, and
// `PCRE2_ERROR_MATCHLIMIT` on 12,000,000 (#1332).
#[test]
fn cluster_runs_match_long_lines() {
    let re = compile_re(b"^\\X*$", 0);
    let subject = vec![b'a'; 12_000_000];
    let mut ov = vec![UNSET; 2];
    let mut st = MatchState::new();
    let out = re
        .match_at(&subject, 0, &MatchOptions::default(), &mut st, &mut ov)
        .expect("^\\X*$ matches");
    assert_eq!(out.status, MatchStatus::Matched);
    assert_eq!(ov, [0, subject.len()]);
    assert!(st.heap_size() < 64 * 1024, "heap {}", st.heap_size());

    // libpcre2 10.49 needs 3 and 3 here, 4 and 3 for `\X*\D`. A depth
    // limit below 2 trips every attempt, as libpcre2's (#1775).
    assert_eq!(least_limits(&re, &vec![b'a'; 4_000_000]), [2, 2]);
    let re = compile_re(b"\\X*\\D", 0);
    assert_eq!(least_limits(&re, &[0xff; 10]), [3, 2]);
}

// libpcre2 10.49 gives a greedy `\X` repeat back over a Regional_Indicator
// run, or a ZWJ and the Extended_Pictographic after it, in one step, so
// `^\X*\X$` fails where `^\X\X$` matches (#1331). The run gives back to
// the boundary its forward walk found.
#[test]
fn cluster_runs_give_back_at_their_boundaries() {
    let flags = "\u{1F1E6}\u{1F1E7}\u{1F1E8}\u{1F1E9}";
    let zwj = "a\u{200D}\u{1F600}";
    for (subject, split) in [(flags, 8), (zwj, 4)] {
        let s = subject.as_bytes();
        for pattern in [
            &b"^\\X\\X$"[..],
            b"^\\X+\\X$",
            b"^\\X*\\X$",
            b"^\\X{0,2}\\X$",
            b"^\\X*?\\X$",
        ] {
            let re = compile_re(pattern, UTF);
            assert!(
                matches!(run(&re, s, 0), Res::Matched(..)),
                "{:?} on {subject:?}",
                String::from_utf8_lossy(pattern)
            );
        }
        for pattern in [
            &b"^(\\X*)(\\X)$"[..],
            b"^(\\X*?)(\\X)$",
            b"^(\\X{0,5})(\\X)$",
        ] {
            let re = compile_re(pattern, UTF);
            match run(&re, s, 0) {
                Res::Matched(ov, ..) => assert_eq!(
                    ov,
                    [0, s.len(), 0, split, split, s.len()],
                    "{:?} on {subject:?}",
                    String::from_utf8_lossy(pattern)
                ),
                other => panic!(
                    "{:?} on {subject:?}: {other:?}",
                    String::from_utf8_lossy(pattern)
                ),
            }
        }
    }
}

/// `\X` repeated as a run against `(?:\X)` repeated as the general loop,
/// which gives back one iteration, a cluster of the forward walk, at a
/// time. Those that start after `.` start inside a cluster, after the
/// Extended_Pictographic before a ZWJ or inside a Regional_Indicator run.
const CLUSTER_PAIRS: &[(&str, &str)] = &[
    ("^\\X*(\\X)$", "^(?:\\X)*(\\X)$"),
    ("^.(\\X*)(\\X)$", "^.((?:\\X)*)(\\X)$"),
    ("^..\\X*?(\\X)\\X$", "^..(?:\\X)*?(\\X)\\X$"),
    ("^\\X*?(\\X)$", "^(?:\\X)*?(\\X)$"),
    ("^\\X{2,5}(\\X)\\X?$", "^(?:\\X){2,5}(\\X)\\X?$"),
    ("\\X*\\d", "(?:\\X)*\\d"),
    ("(\\X*)a", "((?:\\X)*)a"),
    ("^(\\X+)(\\X)", "^((?:\\X)+)(\\X)"),
    ("(\\X{0,2})\\X$", "((?:\\X){0,2})\\X$"),
    ("^\\X+?(\\X\\X)$", "^(?:\\X)+?(\\X\\X)$"),
    ("^(\\X*)\\X{2}$", "^((?:\\X)*)\\X{2}$"),
    ("(\\X{2,})(\\X)", "((?:\\X){2,})(\\X)"),
];

/// Characters of each grapheme break class the forward walk treats apart:
/// Regional_Indicators, Extended_Pictographic, Extend, ZWJ, SpacingMark,
/// CR, LF, Control, Hangul L, V, T, LV and LVT, Prepend and letters.
const CLUSTER_CHARS: &[u32] = &[
    0x1F1E6, 0x1F1E7, 0x1F600, 0xA9, 0x301, 0x200D, 0x903, 0x0D, 0x0A, 0x01, 0x1100, 0x1161,
    0x11A8, 0xAC00, 0xAC01, 0x600, 0x61, 0x31,
];

/// The classes below 256, for 8-bit units outside UTF mode:
/// Extended_Pictographic (U+00A9, U+00AE), Control (U+00AD, U+0001), CR,
/// LF, letters and a digit.
const CLUSTER_BYTES: &[u32] = &[0xA9, 0xAE, 0xAD, 0x01, 0x0D, 0x0A, 0x61, 0xFF, 0x31];

/// A random subject from `chars` in runs of up to four of a character, so
/// Regional_Indicator runs come odd and even, ZWJ and Extend chains long.
/// `None` stands for an invalid unit, written as `bad`.
fn cluster_subject<U: CodeUnit>(
    seed: &mut u64,
    chars: &[u32],
    utf: bool,
    bad: Option<u32>,
) -> Vec<U> {
    let mut next = |n: usize| {
        *seed ^= *seed << 13;
        *seed ^= *seed >> 7;
        *seed ^= *seed << 17;
        usize::try_from(*seed % n as u64).expect("below n")
    };
    let mut out = Vec::new();
    for _ in 0..next(7) {
        let pick = next(chars.len() + usize::from(bad.is_some()));
        let times = 1 + next(4);
        for _ in 0..times {
            match chars.get(pick) {
                Some(&v) if utf => {
                    U::encode_utf(char::from_u32(v).expect("a character"), &mut out);
                }
                Some(&v) => out.push(U::from_value(v).expect("fits")),
                None => out.push(U::from_value(bad.expect("bad unit")).expect("fits")),
            }
        }
    }
    out
}

/// One match at `U`'s width, as [`run`] gives it.
fn run_units<U: CodeUnit>(re: &Regex<U>, subject: &[U], options: u32) -> Res {
    let mut ov = vec![UNSET; 2 * (re.capture_count() as usize + 1)];
    let mut st = MatchState::new();
    match re.match_at(
        subject,
        0,
        &MatchOptions::with_options(options),
        &mut st,
        &mut ov,
    ) {
        Err(e) => Res::Error(e.code),
        Ok(out) => match out.status {
            MatchStatus::Matched => Res::Matched(ov, out.captures, out.leftchar, out.rightchar),
            MatchStatus::Partial => Res::Partial(ov, out.leftchar, out.rightchar),
            MatchStatus::NoMatch => Res::NoMatch,
        },
    }
}

/// Runs [`CLUSTER_PAIRS`] over `count` random subjects at `U`'s width;
/// the number of answers compared.
fn cluster_runs<U: CodeUnit>(options: u32, chars: &[u32], bad: Option<u32>, count: usize) -> usize {
    let utf = options & UTF != 0;
    let mut seed = 0x9e37_79b9_7f4a_7c15u64 ^ u64::from(options) ^ (U::WIDTH as u64);
    let subjects: Vec<Vec<U>> = (0..count)
        .map(|_| cluster_subject::<U>(&mut seed, chars, utf, bad))
        .collect();
    cluster_pairs(
        options,
        &subjects,
        &[0, NOTEMPTY, PARTIAL_SOFT, PARTIAL_HARD],
    )
}

/// Runs [`CLUSTER_PAIRS`] over `subjects` in each match mode of `modes`;
/// the number of answers compared.
fn cluster_pairs<U: CodeUnit>(options: u32, subjects: &[Vec<U>], modes: &[u32]) -> usize {
    let compile = |pattern: &str| {
        let units: Vec<U> = pattern
            .chars()
            .map(|c| U::from_value(u32::from(c)).expect("ASCII"))
            .collect();
        let co = CompileOptions {
            extra_options: cg_pcre2::options::CG_PCRE2_EXTRA_NO_LINEAR,
            ..CompileOptions::with_options(options)
        };
        Regex::<U>::new(&units, &co).unwrap_or_else(|e| panic!("{pattern:?}: {e:?}"))
    };
    let mut checked = 0;
    for &(fast, slow) in CLUSTER_PAIRS {
        let fast_re = compile(fast);
        let slow_re = compile(slow);
        for subject in subjects {
            for &mode in modes {
                let a = run_units(&fast_re, subject, mode);
                let b = run_units(&slow_re, subject, mode);
                assert_eq!(
                    a,
                    b,
                    "/{fast}/ vs /{slow}/ at {:?} options {options:#x} mode {mode:#x} on {:x?}",
                    U::WIDTH,
                    subject.iter().map(|u| u.value()).collect::<Vec<_>>()
                );
                checked += 1;
            }
        }
    }
    checked
}

// Differential: a greedy or lazy `\X` run answers as the general loop over
// `(?:\X)`, captures and inspected range included, at each width, in and
// outside UTF mode, and with invalid units under `PCRE2_MATCH_INVALID_UTF`.
#[test]
fn cluster_runs_match_the_general_loop() {
    let invalid = UTF | cg_pcre2::options::MATCH_INVALID_UTF;
    let mut checked = 0;
    checked += cluster_runs::<u8>(UTF, CLUSTER_CHARS, None, 300);
    checked += cluster_runs::<u8>(invalid, CLUSTER_CHARS, Some(0xFF), 300);
    checked += cluster_runs::<u8>(0, CLUSTER_BYTES, None, 300);
    checked += cluster_runs::<u16>(UTF, CLUSTER_CHARS, None, 300);
    checked += cluster_runs::<u16>(invalid, CLUSTER_CHARS, Some(0xDC00), 300);
    checked += cluster_runs::<u32>(UTF, CLUSTER_CHARS, None, 300);
    checked += cluster_runs::<u32>(invalid, CLUSTER_CHARS, Some(0xD800), 300);
    checked += cluster_runs::<u32>(0, CLUSTER_CHARS, None, 300);
    assert!(checked > 90_000, "{checked}");

    // Every subject of up to five characters from the classes the
    // backward walk's rules read: Regional_Indicator, Extended_Pictographic,
    // Extend, ZWJ, SpacingMark and a letter.
    let chars = [
        '\u{1F1E6}',
        '\u{1F600}',
        '\u{301}',
        '\u{200D}',
        '\u{903}',
        'a',
    ];
    let mut subjects: Vec<Vec<u8>> = vec![Vec::new()];
    let mut last = 0;
    for _ in 0..5 {
        let grown: Vec<Vec<u8>> = subjects[last..]
            .iter()
            .flat_map(|s| {
                chars.iter().map(move |c| {
                    let mut t = s.clone();
                    t.extend_from_slice(c.encode_utf8(&mut [0; 4]).as_bytes());
                    t
                })
            })
            .collect();
        last = subjects.len();
        subjects.extend(grown);
    }
    assert_eq!(subjects.len(), 9331);
    let checked = cluster_pairs::<u8>(UTF, &subjects, &[0, PARTIAL_HARD]);
    assert!(checked > 200_000, "{checked}");
}

// ---- fixed counts of anchor groups (#1711) ----

// A fixed count of a group of anchors (`(?:^){100}`) is compiled as the
// group once, as upstream's copies of a one-branch `OP_BRA` cost no match
// call. As a counted loop it charged each iteration's jump back, so the
// differential fuzzer's crash-a05c87eb, a repeated non-atomic lookahead
// before `(?:^){100}b`, hit the match limit even at twice the default
// where libpcre2 10.49 answers no match. The least match limits are now
// within one call of libpcre2's (found by bisecting
// `pcre2_set_match_limit` through the C ABI: 804,976, 10 and 13 on
// libpcre2; 804,975, 10 and 12 here; 40,239,575, 59 and 61 before).
#[test]
fn anchor_group_counts_cost_no_calls() {
    let mut st = MatchState::new();
    let mut ov = vec![UNSET; 2];
    let re = compile_re(b"^(?:x|(?*\\S*(?:.{8,16})+?){2,}(?:^){100}b)$", 0);
    let subject = [b'a'; 18];
    let mut upstream = MatchOptions::default();
    upstream.limits.match_limit = cg_pcre2::vm::memo::UPSTREAM_LIMIT;
    upstream.limits.depth_limit = cg_pcre2::vm::memo::UPSTREAM_LIMIT;
    // Without memoization, which would answer here at upstream's limits
    // and which libpcre2 does not have.
    cg_pcre2::vm::memo::set_mode(cg_pcre2::vm::memo::Mode::Off);
    let got = re.match_at(&subject, 0, &upstream, &mut st, &mut ov);
    cg_pcre2::vm::memo::set_mode(cg_pcre2::vm::memo::Mode::Auto);
    let out = got.expect("answers under the default limits");
    assert_eq!(out.status, MatchStatus::NoMatch);
    for (limit, answer) in [
        (804_975, Ok(MatchStatus::NoMatch)),
        (804_974, Err(codes::ERROR_MATCHLIMIT)),
    ] {
        let mut mo = upstream;
        mo.limits.match_limit = limit;
        let got = re
            .match_at(&subject, 0, &mo, &mut st, &mut ov)
            .map(|o| o.status)
            .map_err(|e| e.code);
        assert_eq!(got, answer, "match limit {limit}");
    }
    let words = b"ab ab ab x";
    assert_eq!(
        least_limits(&compile_re(b"^(?:\\w+\\s?)*+(?:$){50}", 0), words)[0],
        10
    );
    assert_eq!(
        least_limits(&compile_re(b"^(?:\\w+\\s?)*(?:$){50}", 0), words)[0],
        12
    );

    // The same answers as the group once, alone and before a capture
    // group. A capture group of anchors keeps its counted loop: upstream's
    // `OP_CBRA` costs a call per copy.
    let subjects: [&[u8]; 6] = [b"", b"a", b"ab", b"a b", b"\n", b"ab\n"];
    for (counted, once) in [
        ("(?:^){100}", "(?:^)"),
        ("a?(?:\\b){3}", "a?\\b"),
        ("(?:\\b\\B){2}|b", "\\b\\B|b"),
        ("\\w*(?:$\\Z){4}+", "\\w*$\\Z"),
        ("(?:){7}a", "a"),
        ("\\w*?(?:\\G\\b){5}?b", "\\w*?\\G\\bb"),
        ("(?:\\B)(?:^){9}", "\\B^"),
    ] {
        let a = compile_re(counted.as_bytes(), 0);
        let b = compile_re(once.as_bytes(), 0);
        let cap = compile_re(format!("(?:{counted})()").as_bytes(), 0);
        let cap_once = compile_re(format!("(?:{once})()").as_bytes(), 0);
        for s in subjects {
            for start in 0..=s.len() {
                let mo = MatchOptions::default();
                let at = |re: &Regex| {
                    let mut ov = vec![UNSET; 2 * (re.capture_count() as usize + 1)];
                    let r = re.match_at(s, start, &mo, &mut MatchState::new(), &mut ov);
                    (r.map(|o| o.status).map_err(|e| e.code), ov)
                };
                assert_eq!(at(&a), at(&b), "{counted} on {s:?} at {start}");
                assert_eq!(at(&cap), at(&cap_once), "{counted}() on {s:?} at {start}");
            }
        }
    }
}

// ---- fixed counts of non-capturing groups (#1718) ----

// The least match limit at which `re` answers on `subject`, with no depth
// limit, and the answer there (lim.c's bisection over the C ABI).
fn least_match_limit(re: &Regex, subject: &[u8]) -> (u32, MatchStatus) {
    let mut st = MatchState::new();
    let mut ov = vec![UNSET; 2 * (re.capture_count() as usize + 1)];
    let mut run = |limit: u32| {
        let mut mo = MatchOptions::default();
        mo.limits.match_limit = limit;
        mo.limits.depth_limit = u32::MAX;
        re.match_at(subject, 0, &mo, &mut st, &mut ov)
            .map(|o| o.status)
            .map_err(|e| e.code)
    };
    let (mut lo, mut hi) = (1u32, 1u32);
    while run(hi) == Err(codes::ERROR_MATCHLIMIT) {
        lo = hi + 1;
        hi = hi.checked_mul(2).expect("answers below u32::MAX");
    }
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if run(mid) == Err(codes::ERROR_MATCHLIMIT) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    let status = run(hi).expect("answers at the least limit");
    (hi, status)
}

// A fixed count of a non-capturing group is a counted loop, whose jump back
// costs a match call for each iteration that pushed no frame, where
// libpcre2 10.49 copies the group and a copy with one branch costs no call
// (ABI-004, #1718). Copying would grow the program and the compile's
// proved work with the count, so the difference is recorded, and these
// rows pin it beside libpcre2's least limits (bisected through its C ABI,
// depth limit unlimited; cg-pcre2's C ABI gives the figures here): a
// one-branch body costs a call per iteration more, a body that pushes a
// frame each iteration (alternatives, a capture group, an atomic group)
// agrees within one call or a few percent. A change to the charge shows
// here and must update ABI-004's figures. The answers are those of the
// group written out.
#[test]
fn fixed_count_groups_charge_their_iterations() {
    let s = b"aaaaaaaaXzy";
    let mut ab_d = b"ab".repeat(100);
    ab_d.extend_from_slice(b"d c");
    let mut a_d = vec![b'a'; 100];
    a_d.extend_from_slice(b"d c");
    // (pattern, subject, libpcre2's least limit, cg-pcre2's)
    let rows: [(&str, &[u8], u32, u32); 12] = [
        ("^()\\1.*(?:z?){1}Xy", s, 14, 13),
        ("^()\\1.*(?:z?){100}Xy", s, 113, 6_253),
        ("^()\\1.*(?:z*){100}Xy", s, 113, 6_253),
        ("^()\\1.*(?:z?y?){100}Xy", s, 5_162, 183_104),
        ("^()\\1.*(?:(?:z?){10}){100}Xy", s, 1_014, 564_203),
        ("^()\\1(?:ab){100}c", &ab_d, 3, 101),
        ("^()\\1(?:a|b){100}c", &a_d, 103, 102),
        ("^()\\1(ab){100}c", &ab_d, 103, 102),
        // (178,063 before a resumed choice point paid for the jump back,
        // #2197.)
        ("^()\\1.*(?:z?|y){100}Xy", s, 172_913, 172_915),
        ("^()\\1.*(?:(z?)){100}Xy", s, 6_263, 6_363),
        ("^()\\1.*(?:zz|){100}Xy", s, 1_214, 1_213),
        ("^()\\1.*(?:(?>z?)){100}Xy", s, 1_214, 1_213),
    ];
    for (p, subject, upstream, ours) in rows {
        let re = compile_re(p.as_bytes(), 0);
        assert_eq!(
            least_match_limit(&re, subject),
            (ours, MatchStatus::NoMatch),
            "{p} (libpcre2 {upstream})"
        );
    }

    // The same answers and captures as the copies written out.
    let subjects: [&[u8]; 7] = [b"", b"z", b"zz", b"zzzb", b"ab", b"ababab", b"zyzyb"];
    for (counted, copies) in [
        ("(?:z?){3}b?", "z?z?z?b?"),
        ("(?:z?y?){2}b", "z?y?z?y?b"),
        ("(?:ab){2}", "abab"),
        ("(?:(?:z?){2}){2}b", "z?z?z?z?b"),
        ("(?:z??){3}b", "z??z??z??b"),
        ("(?:z?){3}+b", "(?>z?z?z?)b"),
        ("(?:z?(a)?){2}", "z?(a)?z?(a)?"),
    ] {
        let a = compile_re(counted.as_bytes(), 0);
        let b = compile_re(copies.as_bytes(), 0);
        for subject in subjects {
            for start in 0..=subject.len() {
                let mo = MatchOptions::default();
                let at = |re: &Regex| {
                    let mut ov = vec![UNSET; 2 * (re.capture_count() as usize + 1)];
                    let r = re.match_at(subject, start, &mo, &mut MatchState::new(), &mut ov);
                    (r.map(|o| o.status).map_err(|e| e.code), ov[..2].to_vec())
                };
                assert_eq!(at(&a), at(&b), "{counted} on {subject:?} at {start}");
            }
        }
    }
}

// ---- an alternation's last branch (#2197) ----

// A choice point's push pays for the next jump back of the branch it
// resumes, as upstream's `OP_BRA` tries its last branch in the same frame:
// a counted loop of alternatives charges one call for each branch point it
// passes, where it charged the last branch's jump back as well, about twice
// libpcre2 10.49's calls wherever each leaf of the search ends in a
// one-character test (ABI-021). Least match limits on 30 `a` (libpcre2's
// bisected through its C ABI): each is at most libpcre2's, where the VM
// needed the figure in the last column.
#[test]
fn alternation_last_branch_costs_no_call() {
    let s = [b'a'; 30];
    // (pattern, libpcre2's least limit, cg-pcre2's, cg-pcre2's before)
    let rows: [(&str, u32, u32, u32); 6] = [
        ("^(?:a|a){10}b(?=)", 1_025, 1_024, 2_047),
        ("^(?=(?:a|a){10}b)", 1_026, 1_025, 2_048),
        ("^(?:a|a|a){6}b(?=)", 730, 729, 1_093),
        ("^(?=(?:a|a|a){6}b)", 731, 730, 1_094),
        ("^(?:a|aa){5}b(?=)", 33, 32, 63),
        ("^(?:a|a){10}?b(?=)", 1_025, 1_024, 2_047),
    ];
    for (p, upstream, ours, before) in rows {
        let re = compile_re(p.as_bytes(), 0);
        assert_eq!(
            least_match_limit(&re, &s),
            (ours, MatchStatus::NoMatch),
            "{p} (libpcre2 {upstream}, before {before})"
        );
        assert!(ours <= upstream, "{p}");
    }
    // Under the default limits, without memoization (libpcre2 has none),
    // 2^23 leaves fit the match limit as on libpcre2, which returns no
    // match; the VM returned `PCRE2_ERROR_MATCHLIMIT` at twice the calls.
    let re = compile_re(b"^(?=(?:a|a){23}b)", 0);
    let mut ov = vec![UNSET; 2];
    // Upstream's default limits (a hardened build's are lower).
    let mut upstream = MatchOptions::default();
    upstream.limits.match_limit = memo::UPSTREAM_LIMIT;
    upstream.limits.depth_limit = memo::UPSTREAM_LIMIT;
    memo::set_mode(memo::Mode::Off);
    let got = re.match_at(&s, 0, &upstream, &mut MatchState::new(), &mut ov);
    memo::set_mode(memo::Mode::Auto);
    assert_eq!(
        got.map(|o| o.status).map_err(|e| e.code),
        Ok(MatchStatus::NoMatch)
    );
}
