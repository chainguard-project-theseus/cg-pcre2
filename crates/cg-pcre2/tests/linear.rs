//! The linear-time engine (#41, design 4.4) against the VM.
//!
//! - Differential: every pattern of upstream's testinput1, 2, 4 and 5 that
//!   the linear engine takes is compiled twice, once with
//!   `CG_PCRE2_EXTRA_NO_LINEAR`, and each subject is matched by both at the
//!   offset the test asks for and at every other offset of a short
//!   subject. The return code, the ovector (with room for every group, and
//!   with each smaller number of pairs down to none) and `startchar` must
//!   be identical. One pair can take the match-only search (#188), so the
//!   linear engine's inspected bounds (`allusedtext`) must also be the
//!   same at every ovector size as with room for every group (the capture
//!   search). They differ from the VM's by design (ABI-013).
//! - The opt-out reaches the C ABI layer's option checks.
//! - A catastrophic pattern runs in a bounded number of steps per subject
//!   position (time-independent: the match limit is the step counter).
//! - Properties against the VM: generated alternations of overlapping
//!   repeats (#314), and generated invalid subjects under
//!   `PCRE2_NO_UTF_CHECK` (#298, and #1255 for a required literal at a
//!   variable distance) and `PCRE2_MATCH_INVALID_UTF`.
//! - Groups CAP places after a separator (#1288), GLib's key and value
//!   among them, through its window and past it.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic, clippy::expect_used, clippy::unwrap_used)]

use cg_pcre2::codes;
use cg_pcre2::linear::{is_linear, runs_linear};
use cg_pcre2::options::*;
use cg_pcre2::prefilter::without_prefilter;
use cg_pcre2::{CompileOptions, MatchOptions, MatchState, MatchStatus, Regex};
use cg_pcre2_testdata::{CompileExpect, load, vm};

/// One match: the error code and offset, or the status, the capture count,
/// the ovector and `startchar`.
type Res = Result<(MatchStatus, u32, Vec<usize>, usize), (i32, usize)>;

/// The left and right bounds of the text a match inspected (`allusedtext`),
/// `None` without a match.
type Bounds = Option<(usize, usize)>;

fn run(re: &Regex, subject: &[u8], start: usize, mo: &MatchOptions, pairs: usize) -> Res {
    run_bounds(re, subject, start, mo, pairs).0
}

fn run_bounds(
    re: &Regex,
    subject: &[u8],
    start: usize,
    mo: &MatchOptions,
    pairs: usize,
) -> (Res, Bounds) {
    let mut ov = vec![0xdead_beef; 2 * pairs];
    let mut st = MatchState::new();
    match re.match_at(subject, start, mo, &mut st, &mut ov) {
        Ok(o) if o.status == MatchStatus::NoMatch => (Ok((o.status, o.captures, ov, 0)), None),
        Ok(o) => (
            Ok((o.status, o.captures, ov, o.startchar)),
            Some((o.leftchar, o.rightchar)),
        ),
        Err(e) => (Err((e.code, e.offset)), None),
    }
}

#[derive(Default, Debug)]
struct Counts {
    patterns: usize,
    linear_patterns: usize,
    matches: usize,
    linear_matches: usize,
}

fn differential(file: u32, counts: &mut Counts, failures: &mut Vec<String>) {
    let tf = load(file).unwrap();
    for block in &tf.blocks {
        if block.compile != CompileExpect::Compiled {
            continue;
        }
        let (Ok(pattern), Ok(mods)) = (&block.pattern, &block.modifiers) else {
            continue;
        };
        let Some(co) = vm::compile_options(block, mods) else {
            continue;
        };
        let Ok(lin) = Regex::new(pattern, &co) else {
            continue;
        };
        counts.patterns += 1;
        if !is_linear(&lin) {
            continue;
        }
        counts.linear_patterns += 1;
        let vm = Regex::new(
            pattern,
            &CompileOptions {
                extra_options: co.extra_options | CG_PCRE2_EXTRA_NO_LINEAR,
                ..co.clone()
            },
        )
        .unwrap();
        assert!(!is_linear(&vm));
        let utf = lin.info().all_options & UTF != 0;
        let pairs = lin.capture_count() as usize + 1;
        for s in &block.subjects {
            let Ok(line) = &s.parsed else { continue };
            let Some((mo, offset)) = vm::match_options_from(
                MatchOptions::default(),
                s.defaults.iter().chain(&line.modifiers),
            ) else {
                continue;
            };
            let Ok(subject) = line.encode(utf) else {
                continue;
            };
            let mut starts = vec![offset];
            if subject.len() <= 64 {
                starts.extend((0..=subject.len()).filter(|&o| o != offset));
            }
            for start in starts {
                if start > subject.len() {
                    continue;
                }
                counts.matches += 1;
                if runs_linear(&lin, &mo) {
                    counts.linear_matches += 1;
                }
                let (_, full) = run_bounds(&lin, &subject, start, &mo, pairs);
                for p in (0..=pairs).rev() {
                    let (got, bounds) = run_bounds(&lin, &subject, start, &mo, p);
                    if bounds != full {
                        failures.push(format!(
                            "testinput{file}:{} /{}/ subject line {} {:?} offset {start} \
                             options {:#x}: linear bounds {bounds:?} with {p} pairs, \
                             {full:?} with {pairs}",
                            block.line,
                            String::from_utf8_lossy(pattern),
                            s.line,
                            String::from_utf8_lossy(&subject),
                            mo.options,
                        ));
                    }
                    let want = run(&vm, &subject, start, &mo, p);
                    // The VM's limit errors are where the engines differ by
                    // design (ABI-013).
                    if let Err((code, _)) = want
                        && [
                            codes::ERROR_MATCHLIMIT,
                            codes::ERROR_DEPTHLIMIT,
                            codes::ERROR_HEAPLIMIT,
                        ]
                        .contains(&code)
                    {
                        continue;
                    }
                    if got != want {
                        failures.push(format!(
                            "testinput{file}:{} /{}/ subject line {} {:?} offset {start} \
                             options {:#x}: linear {got:?}, VM {want:?}",
                            block.line,
                            String::from_utf8_lossy(pattern),
                            s.line,
                            String::from_utf8_lossy(&subject),
                            mo.options,
                        ));
                    }
                }
            }
        }
    }
}

#[test]
fn linear_engine_matches_the_vm_on_upstream_tests() {
    let mut failures = Vec::new();
    for file in [1, 2, 4, 5] {
        let mut counts = Counts::default();
        differential(file, &mut counts, &mut failures);
        println!("testinput{file}: {counts:?}");
        // Most of testinput1 and 4 is regular.
        if file == 1 || file == 4 {
            assert!(
                counts.linear_patterns * 2 > counts.patterns,
                "testinput{file}: {counts:?}"
            );
        }
        assert!(counts.linear_matches > 0, "testinput{file}: {counts:?}");
    }
    for f in failures.iter().take(50) {
        println!("{f}");
    }
    assert!(failures.is_empty(), "{} differences", failures.len());
}

// Negative: the opt-out bit is cg-pcre2's own: accepted with any pattern,
// including PCRE2_LITERAL, and reported by the pattern info.
#[test]
fn opt_out_bit() {
    let co = CompileOptions {
        extra_options: CG_PCRE2_EXTRA_NO_LINEAR,
        ..CompileOptions::with_options(LITERAL)
    };
    let re = Regex::new(b"a+b", &co).unwrap();
    assert!(!is_linear(&re));
    assert_eq!(re.info().extra_options, CG_PCRE2_EXTRA_NO_LINEAR);
    assert!(is_linear(
        &Regex::new(b"a+b", &CompileOptions::with_options(LITERAL)).unwrap()
    ));
    // Bits next to it stay undefined.
    let co = CompileOptions {
        extra_options: CG_PCRE2_EXTRA_NO_LINEAR << 1,
        ..CompileOptions::default()
    };
    assert_eq!(
        Regex::new(b"a", &co).unwrap_err().code,
        codes::ERROR_BAD_OPTIONS
    );
}

// A catastrophic pattern with a match limit of 100 per position: the VM
// trips it, the linear engine does not, whatever the subject's length.
#[test]
fn catastrophic_patterns_stay_within_a_per_position_limit() {
    let mut mo = MatchOptions::default();
    mo.limits.match_limit = 100;
    for (pattern, subject) in [
        (&b"(a*)*b"[..], [&[b'a'; 100_000][..], b"c"].concat()),
        (b"(a|aa)+$", [&[b'a'; 100_000][..], b"!"].concat()),
        (b"(\\w+\\s?)+;", [&b"word "[..]; 20_000].concat()),
        (
            b"^(([a-z])+.)+[A-Z]([a-z])+$",
            [&[b'a'; 50_000][..], b"!"].concat(),
        ),
    ] {
        let re = Regex::new(pattern, &CompileOptions::default()).unwrap();
        assert!(
            runs_linear(&re, &mo),
            "{}",
            String::from_utf8_lossy(pattern)
        );
        let mut ov = [0usize; 10];
        let out = re
            .match_at(&subject, 0, &mo, &mut MatchState::new(), &mut ov)
            .unwrap_or_else(|e| panic!("{}: {e:?}", String::from_utf8_lossy(pattern)));
        assert_eq!(out.status, MatchStatus::NoMatch);
    }
}

// Repeats of bodies that can match empty, where PCRE ends the loop after an
// empty iteration and keeps its captures, against the VM at every offset;
// and the bodies whose order the linear engine cannot keep go to the VM.
#[test]
fn nullable_loops_match_the_vm() {
    let patterns = [
        "(a|)*b",
        "(a|)+b",
        "(a|)*?b",
        "(a|)+?b",
        "(a*)*",
        "(a*)+",
        "(a*)*?b",
        "(a*){2,}b",
        "(a*){3,}?",
        "(a?)*c",
        "((a)|b|)*c",
        "(?:(a)|(b)|())*c",
        "(a*)+$",
        "(\\b|a)*x",
        "(a|\\b)*x",
        "(?:a|b?)*c",
        "(?:(a)|b?)+?c",
        "(a*b*)*c",
        "((?:a|)*)*b",
        "(?:a(b|)|c)*",
        "(\\d*,?)*$",
    ];
    let subjects = [
        "", "a", "b", "c", "aab", "ba", "bab", "aaac", "abc", "a,1,22", "acbacb",
    ];
    let options = [0, ANCHORED];
    let mut linear = 0;
    for p in patterns {
        let lin = Regex::new(p.as_bytes(), &CompileOptions::default()).unwrap();
        let vm = Regex::new(
            p.as_bytes(),
            &CompileOptions {
                extra_options: CG_PCRE2_EXTRA_NO_LINEAR,
                ..CompileOptions::default()
            },
        )
        .unwrap();
        if is_linear(&lin) {
            linear += 1;
        }
        let pairs = lin.capture_count() as usize + 1;
        for s in subjects {
            for start in 0..=s.len() {
                for o in options {
                    let mo = MatchOptions::with_options(o);
                    assert_eq!(
                        run(&lin, s.as_bytes(), start, &mo, pairs),
                        run(&vm, s.as_bytes(), start, &mo, pairs),
                        "/{p}/ on {s:?} at {start} options {o:#x}"
                    );
                }
            }
        }
    }
    assert!(linear >= patterns.len() - 3, "{linear} linear");
    // Bodies with an empty path before a consuming one stay on the VM.
    for p in ["(?:b||a)*", "(|a)*", "(a??)*", "(a*?)*b"] {
        let re = Regex::new(p.as_bytes(), &CompileOptions::default()).unwrap();
        assert!(!is_linear(&re), "{p}");
    }
}

// Upstream's anchoring, start of line and asserted first code unit can
// come from the second branch of a group repeated {0} (#272), which the
// pattern's items never match: such a pattern stays on the VM, which
// obeys them as libpcre2 does.
#[test]
fn zero_repeat_group_start_facts_stay_on_the_vm() {
    let d = MatchOptions::default();
    for (p, options, s) in [
        ("(?:a|^b){0}c", 0, "xc"),
        ("(?:a|^b){0}c", MULTILINE, "xc"),
        ("(?:a|.*b){0}c", 0, "xc"),
        ("(?=(?:x|i){0}k)", 0, "k"),
        ("(?=(?:x|i){0}k)", 0, "ik"),
    ] {
        let re = Regex::new(p.as_bytes(), &CompileOptions::with_options(options)).unwrap();
        assert!(!is_linear(&re), "/{p}/");
        let got = run(&re, s.as_bytes(), 0, &d, 1);
        assert!(
            matches!(got, Ok((MatchStatus::NoMatch, ..))),
            "/{p}/ on {s:?}: {got:?}"
        );
    }
    // A {0} group of one branch is skipped whole, and stays linear.
    let re = Regex::new(b"(?:^b){0}c", &CompileOptions::default()).unwrap();
    assert!(is_linear(&re));
}

fn vm_regex(pattern: &[u8]) -> Regex {
    Regex::new(
        pattern,
        &CompileOptions {
            extra_options: CG_PCRE2_EXTRA_NO_LINEAR,
            ..CompileOptions::default()
        },
    )
    .unwrap()
}

// Only group 0 wanted (#188): one pair, or no groups. Patterns whose
// groups are all set in every match take the match-only search; the
// others, and a tail `$` or `\Z` (synthetic group), the capture search.
// Every ovector size gives the VM's return code, ovector and `startchar`,
// and the bounds of the capture search.
#[test]
fn group_zero_only_matches_the_vm() {
    let patterns = [
        "abc",
        "a+b|c",
        "(a)(b)",
        "(a|b)+c",
        "(?:(a)|(b))c",
        "(a)?b",
        "(a)|b",
        "(?|(a)|(b))c",
        "(a*)*b",
        "(a)$",
        "a$",
        "(a|b)\\Z",
        "^(\\d+)-(\\d+)$",
        "\\b(\\w+)\\b",
        "(?m)^(b)$",
        // A nullable loop's copies of a group standing in for a dropped
        // group or for another branch's groups: the capture search.
        "(){2,}(a){0}b",
        "(?:(){2,}(){2,}a|(){2,}(){2,}b)",
        "(a){0}(b)",
        "(a)(b){0}",
    ];
    let subjects = ["", "a", "b", "ab", "abc", "ba\n", "xbc", "12-34", "a\nb\n"];
    for p in patterns {
        let lin = Regex::new(p.as_bytes(), &CompileOptions::default()).unwrap();
        assert!(is_linear(&lin), "{p}");
        let vm = vm_regex(p.as_bytes());
        let pairs = lin.capture_count() as usize + 1;
        for s in subjects {
            for start in 0..=s.len() {
                for o in [0, ANCHORED] {
                    let mo = MatchOptions::with_options(o);
                    let s = s.as_bytes();
                    let (_, full) = run_bounds(&lin, s, start, &mo, pairs);
                    for n in 0..=pairs {
                        let (got, bounds) = run_bounds(&lin, s, start, &mo, n);
                        let at = format!("/{p}/ on {s:?} at {start} options {o:#x}, {n} pairs");
                        assert_eq!(got, run(&vm, s, start, &mo, n), "{at}");
                        assert_eq!(bounds, full, "{at}");
                    }
                }
            }
        }
    }
    // The return code when the ovector is too small is the capture count:
    // `pcre2_match` returns 0 when it exceeds the pairs.
    let mut ov = [0usize; 2];
    let mut st = MatchState::new();
    let d = MatchOptions::default();
    for (p, s, captures) in [
        ("(a)(b)", "ab", 3),
        ("(a)?b", "b", 1),
        ("(a)?b", "ab", 2),
        ("(a)$", "a\n", 2),
        ("ab", "ab", 1),
        ("(){2,}(a){0}b", "b", 2),
        ("(?:(){2,}(){2,}a|(){2,}(){2,}b)", "a", 3),
        ("(?:(){2,}(){2,}a|(){2,}(){2,}b)", "b", 5),
    ] {
        let re = Regex::new(p.as_bytes(), &CompileOptions::default()).unwrap();
        let o = re.match_at(s.as_bytes(), 0, &d, &mut st, &mut ov).unwrap();
        assert_eq!(
            (o.status, o.captures),
            (MatchStatus::Matched, captures),
            "/{p}/"
        );
    }
}

// Negative: the limits trip whichever search runs, and write nothing. A
// match limit of 0 is below the one call each position charges (design
// 4.4), so it goes to the VM, which trips it. A `heap_limit` of 0 is
// below what the lowering's `Hir` takes, so it goes to the VM before the
// automaton is built, which trips it too (#2070); above 0, a search the dense DFA runs takes no heap check after it, and
// a meta engine search whose cache passes the limit goes to the VM
// (`the_heap_limit_does_not_pick_the_answer_by_route`).
#[test]
fn group_zero_only_keeps_the_limits() {
    let mut st = MatchState::new();
    // (A bare literal needs no cache, so it would not trip `heap_limit`.)
    for p in ["(a|b)*c", "(?:a|b)*c", "(a)(b)c", "a+bc"] {
        let re = Regex::new(p.as_bytes(), &CompileOptions::default()).unwrap();
        for pairs in [1, 4] {
            let mut ov = vec![7usize; 2 * pairs];
            let mut mo = MatchOptions::default();
            mo.limits.heap_limit = 0;
            assert!(!runs_linear(&re, &mo));
            let e = re.match_at(b"abc", 0, &mo, &mut st, &mut ov).unwrap_err();
            assert_eq!(e.code, codes::ERROR_HEAPLIMIT, "/{p}/ {pairs}");
            assert!(ov.iter().all(|&v| v == 7), "/{p}/ {pairs}");
            let mut mo = MatchOptions::default();
            mo.limits.match_limit = 0;
            assert!(!runs_linear(&re, &mo));
            let e = re.match_at(b"abc", 0, &mo, &mut st, &mut ov).unwrap_err();
            assert_eq!(e.code, codes::ERROR_MATCHLIMIT, "/{p}/ {pairs}");
            assert!(ov.iter().all(|&v| v == 7), "/{p}/ {pairs}");
            // A limit of 1 runs linear and matches.
            mo.limits.match_limit = 1;
            assert!(runs_linear(&re, &mo));
            let o = re.match_at(b"abc", 0, &mo, &mut st, &mut ov).unwrap();
            assert_eq!(o.status, MatchStatus::Matched);
            assert_eq!(ov[..2], [0, 3]);
        }
    }
}

// The heap limit does not pick the answer by route (design 4.4, ABI-013):
// under a limit above the fallback matcher's estimate that the meta
// engine's cache passes, `(a)c` matches when only group 0 is asked for
// (the dense DFA, which takes no heap check) and with two pairs (the meta
// engine, whose cache bound past the limit sends the call to the VM
// before the search, #954), on every call on one match data.
#[test]
fn the_heap_limit_does_not_pick_the_answer_by_route() {
    let re = Regex::new(b"(a)c", &CompileOptions::default()).unwrap();
    let mut mo = MatchOptions::default();
    mo.limits.heap_limit = 1;
    assert!(runs_linear(&re, &mo));
    let mut st = MatchState::new();
    for _ in 0..3 {
        let mut one = vec![7usize; 2];
        let m = re.match_at(b"ac", 0, &mo, &mut st, &mut one).unwrap();
        assert_eq!(m.status, MatchStatus::Matched);
        assert_eq!(one, [0, 2]);
        let mut two = vec![7usize; 4];
        let m = re.match_at(b"ac", 0, &mo, &mut st, &mut two).unwrap();
        assert_eq!(m.status, MatchStatus::Matched);
        assert_eq!(two, [0, 2, 0, 1]);
    }
}

// A call's answer does not depend on earlier calls on the code object
// (#954). Under `PCRE2_MATCH_INVALID_UTF` the leading `.*?` stops at the
// invalid byte, so the automaton matches `xa` after it, away from a line
// start, where the VM's start-of-line rule never tries: the search hands
// that call to the VM, whose answer under a match limit of 3,000 is
// `PCRE2_ERROR_MATCHLIMIT`, as libpcre2's is. Start-position tries that
// skip the match would answer no match, on the calls the slot's backoff
// let them run. Under the default limits every call is no match.
#[test]
fn invalid_utf_line_start_answers_alike_on_every_call() {
    let re = Regex::new(
        br"(?:.*?){2}\B(?:a|b|!c|e)",
        &CompileOptions::with_options(MATCH_INVALID_UTF),
    )
    .unwrap();
    let mut subject = vec![b'x'; 100];
    subject.extend_from_slice(b"\xffxa");
    let mut limited = MatchOptions::default();
    limited.limits.match_limit = 3000;
    let mut st = MatchState::new();
    for call in 0..12 {
        let mut ov = vec![7usize; 2];
        let got = re
            .match_at(&subject, 0, &limited, &mut st, &mut ov)
            .map(|o| o.status)
            .map_err(|e| e.code);
        assert_eq!(
            got,
            Err(codes::ERROR_MATCHLIMIT),
            "call {call}: got = {got:?}, wanted = MATCHLIMIT"
        );
    }
    for call in 0..12 {
        let mut ov = vec![7usize; 2];
        let got = re
            .match_at(&subject, 0, &MatchOptions::default(), &mut st, &mut ov)
            .map(|o| o.status)
            .map_err(|e| e.code);
        assert_eq!(got, Ok(MatchStatus::NoMatch), "call {call}");
    }
}

/// Both engines on `pattern` (compiled with `options`) against `subject`
/// at every offset, with room for every group, under the match options
/// `mo`; the first difference is returned.
fn first_difference(
    pattern: &[u8],
    options: u32,
    subjects: &[&[u8]],
    mo: &MatchOptions,
) -> Option<String> {
    let lin = Regex::new(pattern, &CompileOptions::with_options(options)).unwrap();
    let vm = Regex::new(
        pattern,
        &CompileOptions {
            extra_options: CG_PCRE2_EXTRA_NO_LINEAR,
            ..CompileOptions::with_options(options)
        },
    )
    .unwrap();
    let pairs = lin.capture_count() as usize + 1;
    for s in subjects {
        for start in 0..=s.len() {
            for o in [0, ANCHORED] {
                let mo = MatchOptions {
                    options: mo.options | o,
                    ..*mo
                };
                let (got, want) = (
                    run(&lin, s, start, &mo, pairs),
                    run(&vm, s, start, &mo, pairs),
                );
                if got != want {
                    return Some(format!(
                        "/{}/ on {s:?} at {start} options {:#x}: linear {got:?}, VM {want:?}",
                        String::from_utf8_lossy(pattern),
                        mo.options
                    ));
                }
            }
        }
    }
    None
}

/// [`first_difference`] for the inspected text (`allusedtext`) of each
/// match, with room for every group.
fn first_bounds_difference(
    pattern: &[u8],
    options: u32,
    subjects: &[&[u8]],
    mo: &MatchOptions,
) -> Option<String> {
    let lin = Regex::new(pattern, &CompileOptions::with_options(options)).unwrap();
    let vm = Regex::new(
        pattern,
        &CompileOptions {
            extra_options: CG_PCRE2_EXTRA_NO_LINEAR,
            ..CompileOptions::with_options(options)
        },
    )
    .unwrap();
    let pairs = lin.capture_count() as usize + 1;
    for s in subjects {
        for start in 0..=s.len() {
            let (got, want) = (
                run_bounds(&lin, s, start, mo, pairs).1,
                run_bounds(&vm, s, start, mo, pairs).1,
            );
            if got != want {
                return Some(format!(
                    "/{}/ on {s:?} at {start}: linear bounds {got:?}, VM {want:?}",
                    String::from_utf8_lossy(pattern)
                ));
            }
        }
    }
    None
}

// An anchored search skips the one-pass table where no match fits the
// span (`linear::impossible`): patterns anchored at both ends, on subjects
// at, over and under their lengths.
#[test]
fn anchored_spans_no_match_fits_match_the_vm() {
    let patterns: [&[u8]; 4] = [
        br"^/api/v1/users$",
        br"^(/admin/x)$",
        br"^(/a/[0-9]+)$",
        br"\A(ab|abc)\z",
    ];
    let subjects: [&[u8]; 9] = [
        b"/api/v1/users",
        b"/api/v1/users\n",
        b"/api/v1/usersx",
        b"/admin/x\n\n",
        b"/admin/",
        b"/a/12",
        b"/a/",
        b"ab",
        b"abcd",
    ];
    for p in patterns {
        if let Some(d) = first_difference(p, 0, &subjects, &MatchOptions::default()) {
            panic!("{d}");
        }
    }
}

// A greedy repeat may give back a unit when what follows it needs one:
// `(\w+)\B` on `abc` matches `ab`, which a possessive `\w++` would not.
// Auto-possessification must decline there (AP1's criterion), and the
// linear engine's one-pass table answers as the greedy loop
// (verus/theorems/OP1.md item 7). Each of these answers as the VM, with
// the follows the criterion allows (`\z`, a final `$`, the end) and those
// it does not (`\b`, `\B`, `^`, a multiline `$` after a newline).
// Under UCP, auto-possessification takes the matcher's `\w` (L, N, Mn and
// Pc, ABI-027), so `\w+\x{300}` stays greedy and matches `a\x{300}`, which
// pcre2 10.49 misses; with no possessive repeat it runs on the linear
// engine, which answers as the VM.
#[test]
fn repeats_before_assertions_match_the_vm() {
    let patterns: [(&[u8], u32); 16] = [
        (br"(\w+)\B", 0),
        (br"^(\w+)\B", 0),
        (br"^(a+)\B", 0),
        (br"(\d+)\b", 0),
        (br"(\w+)\b", 0),
        (br"(a+)$", 0),
        (br"(a+)\z", 0),
        (br"(a+)\Z", 0),
        (br"(a+)$", MULTILINE),
        (br"([a\n]+)$", MULTILINE),
        (br"(a*)\Ba", 0),
        (br"(\w*)\Bx", 0),
        (br"(a+)(?:b|$)", 0),
        (br"([^,]+),", 0),
        (br"(\w+)\x{300}", UTF),
        (br"(\w+)\x{300}", UTF | UCP),
    ];
    let subjects: [&[u8]; 10] = [
        b"abc",
        b"aaa",
        b"123",
        b"aa\n",
        b"a\na\n",
        b"aab",
        b"ax",
        b"a,b,",
        b"",
        "a\u{300}".as_bytes(),
    ];
    for (p, o) in patterns {
        if let Some(d) = first_difference(p, o, &subjects, &MatchOptions::default()) {
            panic!("{d}");
        }
    }
    let re = Regex::new(br"(\w+)\B", &CompileOptions::default()).unwrap();
    let r = run(&re, b"abc", 0, &MatchOptions::default(), 2).unwrap();
    assert_eq!(
        &r.2[..4],
        &[0, 2, 0, 2],
        "(\\w+)\\B on abc: got = {r:?}, wanted = 0..2"
    );
    let ucp = Regex::new(br"(\w+)\x{300}", &CompileOptions::with_options(UTF | UCP)).unwrap();
    assert!(
        is_linear(&ucp),
        "(\\w+)\\x{{300}} under UCP: got = the VM, wanted = linear"
    );
    let r = run(&ucp, "a\u{300}".as_bytes(), 0, &MatchOptions::default(), 2).unwrap();
    assert_eq!(
        &r.2[..4],
        &[0, 3, 0, 1],
        "(\\w+)\\x{{300}} under UCP on a\\x{{300}}: got = {r:?}, wanted = 0..3"
    );
}

// The one-pass matcher reads its NFA from the VM's program (OP1 layer B,
// `linear/vm_nodes.rs`): one pattern per instruction it maps, each with a
// group so that it runs the one-pass table.
#[test]
fn one_pass_patterns_read_from_the_program_match_the_vm() {
    let patterns: [(&[u8], u32); 30] = [
        (br"^(abc){1,2}zz", 0),
        (br"(a|b){2,3}c", 0),
        (br"(ab){2,}c", 0),
        (br"(?:(a)b){2,3}?c", 0),
        (br"a(?:b|c|d){2}(.)", 0),
        (br"^(a){0,2}", 0),
        (br"(x[^,]y)", 0),
        (br"(x[^b]y)", CASELESS),
        (br"(abc)", CASELESS),
        (br"(a.c)", 0),
        (br"(a.c)", DOTALL),
        (br"([b-d]x)", 0),
        (br"^(ab)", 0),
        (br"\A(ab)", 0),
        (br"(ab)\z", 0),
        (br"^(ab)$", MULTILINE),
        (br"(a)\b", 0),
        (br"(a)\B", 0),
        (br"(ab|cd)", 0),
        (br"(a|b)(c)", 0),
        (br"(a+?)b", 0),
        (br"(a{2,4})", 0),
        (br"(a{2,4}?)b", 0),
        (br"(a{3})", 0),
        (br"(ab)$", 0),
        (br"(ab)\Z", 0),
        (br"^(https?)://", 0),
        (br"(\d+)-(\d+)", 0),
        (br"([^,]*),", 0),
        (br"(a?)b", 0),
    ];
    let subjects: [&[u8]; 18] = [
        b"x,y",
        b"xby",
        b"xBy",
        b"ABC",
        b"a\nc",
        b"cx",
        b"ab\n",
        b"ab\nab",
        b"aaaab",
        b"cdab",
        b"https://",
        b"12-34,",
        b"abcabczz",
        b"abczz",
        b"abababc",
        b"ababc",
        b"abbc",
        b"aaa",
    ];
    for (p, o) in patterns {
        if let Some(d) = first_difference(p, o, &subjects, &MatchOptions::default()) {
            panic!("{d}");
        }
    }
}

// In UTF mode the one-pass matcher reads a character set as its UTF-8
// automaton (`vm_nodes::chars_node`): characters of every length, caseless
// pairs whose encodings share a lead byte, ranges across encoding lengths,
// and negated classes.
#[test]
fn utf_one_pass_patterns_read_from_the_program_match_the_vm() {
    let patterns: [(&[u8], u32); 8] = [
        (br"^(\x{c0})$", UTF | CASELESS),
        (br"(\x{100}+)x", UTF),
        (br"([\x{7f}-\x{801}]+)", UTF),
        (br"([\x{ffff}\x{10000}\x{10ffff}])z", UTF),
        (br"([^a]b)", UTF),
        (br"(\x{20ac}|\x{20ad})(\x{1f600})", UTF),
        (br"^([a-z\x{e9}]+)\b", UTF),
        (br"(\x{e9}{2,3})", UTF),
    ];
    let subjects = [
        "\u{c0}",
        "\u{e0}",
        "\u{100}\u{100}x",
        "\u{7f}\u{80}\u{7ff}\u{800}\u{801}\u{802}",
        "\u{ffff}z\u{10000}z\u{10ffff}z",
        "\u{e9}b ab",
        "\u{20ac}\u{1f600}\u{20ad}\u{1f600}",
        "caf\u{e9} x",
        "\u{e9}\u{e9}\u{e9}\u{e9}",
    ];
    let subjects: Vec<&[u8]> = subjects.iter().map(|s| s.as_bytes()).collect();
    for (p, o) in patterns {
        if let Some(d) = first_difference(p, o, &subjects, &MatchOptions::default()) {
            panic!("{d}");
        }
    }
}

// The UTF-8 automaton `vm_nodes::chars_node` reads a character set as decides
// matches on subjects the UTF check did not see (`PCRE2_NO_UTF_CHECK`), and
// must match nothing in an invalid sequence there, as the VM does (design
// 5.3 rule 6): overlong forms (`\xc0\x80`, `\xc1\xbf`), a surrogate
// (`\xed\xa0\x80`), past U+10FFFF (`\xf5\x80\x80\x80`, `\xf4\x90\x80\x80`), truncated
// sequences (`\xe2\x82`) and stray continuation units, alone and around valid
// characters.
#[test]
fn utf_one_pass_patterns_on_invalid_subjects_match_the_vm() {
    let patterns: [(&[u8], u32); 8] = [
        (br"^(\x{c0})$", UTF | CASELESS),
        (br"(\x{100}+)x", UTF),
        (br"([\x{7f}-\x{801}]+)", UTF),
        (br"([\x{ffff}\x{10000}\x{10ffff}])z", UTF),
        (br"([^a]b)", UTF),
        (br"(\x{20ac}|\x{20ad})(\x{1f600})", UTF),
        (br"^([a-z\x{e9}]+)\b", UTF),
        (br"(\x{e9}{2,3})", UTF),
    ];
    let subjects: [&[u8]; 17] = [
        b"\xed\xa0\x80b",
        b"\xf4\x90\x80\x80b",
        b"\xf5\x80\x80\x80b",
        b"\xc0\x80",
        b"\xc0\x80b",
        b"\xc1\xbfb",
        b"\xed\xa0\x80",
        b"\xed\xa0\x80z",
        b"\xf5\x80\x80\x80",
        b"\xf4\x90\x80\x80z",
        b"\xe2\x82",
        b"\xe2\x82z",
        b"\x80",
        b"\x80b",
        b"caf\xc3\xa9\x80 x",
        b"\xc3\xa9\xc3\xa9\xe2\x82",
        b"\xc3\x80\xc0\x80",
    ];
    for (p, o) in patterns {
        let re = Regex::new(p, &CompileOptions::with_options(o)).unwrap();
        assert!(
            runs_linear(&re, &MatchOptions::with_options(NO_UTF_CHECK)),
            "/{}/: got = the VM, wanted = linear",
            String::from_utf8_lossy(p)
        );
        if let Some(d) =
            first_difference(p, o, &subjects, &MatchOptions::with_options(NO_UTF_CHECK))
        {
            panic!("{d}");
        }
    }
}

// Under PCRE2_MATCH_INVALID_UTF the VM, as pcre2, matches no item on an
// invalid sequence, a surrogate's units among them, where under
// NO_UTF_CHECK it decodes a surrogate as its code point. Each subject has
// at least 64 units after its invalid sequence, so the search takes the
// start-position tries (`TRIES_MIN_REST`).
#[test]
fn invalid_utf_one_pass_patterns_match_the_vm() {
    let patterns: [&[u8]; 10] = [
        br"x(.)",
        br"x([^a])",
        br"(\x{100}+)x",
        br"([\x{7f}-\x{801}]+)",
        br"([\x{ffff}\x{10000}\x{10ffff}])z",
        br"([^a]b)",
        br"(\x{20ac}|\x{20ad})(\x{1f600})",
        br"x(.{2})y",
        br"x([^a]+)",
        br"(\x{e9}{2,3})",
    ];
    let invalid: [&[u8]; 10] = [
        b"x\xed\xa0\x80",
        b"x\xed\xbf\xbfb",
        b"\xed\xa0\x80b",
        b"x\xf4\x90\x80\x80b",
        b"x\xc0\x80b",
        b"x\xe2\x82z",
        b"x\x80b",
        b"x\xc3\xa9\xed\xa0\x80y",
        b"\xc3\xa9\xc3\xa9\xed\xa0\x80",
        b"x\xee\x80\x80y",
    ];
    let subjects: Vec<Vec<u8>> = invalid
        .iter()
        .map(|s| {
            let mut v = s.to_vec();
            v.extend_from_slice(&[b'y'; 64]);
            v
        })
        .collect();
    let subjects: Vec<&[u8]> = subjects.iter().map(Vec::as_slice).collect();
    for p in patterns {
        let o = UTF | MATCH_INVALID_UTF;
        let re = Regex::new(p, &CompileOptions::with_options(o)).unwrap();
        assert!(
            runs_linear(&re, &MatchOptions::default()),
            "/{}/: got = the VM, wanted = linear",
            String::from_utf8_lossy(p)
        );
        if let Some(d) = first_difference(p, o, &subjects, &MatchOptions::default()) {
            panic!("{d}");
        }
    }
}

// UTF-mode dots read from the program (`vm_nodes::dot_states`): after a
// character a dot may start on a stray continuation unit, after a dot or
// at the start it may not, and a repeated dot does so only in its first
// iteration. Each runs the one-pass table on unchecked subjects that are
// not valid UTF-8, as the VM does.
#[test]
fn unit_dots_read_from_the_program_match_the_vm() {
    let patterns: [&[u8]; 10] = [
        br"a(.)",
        br"(.)(.)",
        br"a(.{2})x",
        br"a(.+)",
        br"(...)",
        br"a(.?)b",
        br"x(.*?)y",
        br"a(\N)",
        br"(a.)(.)",
        br"a(.{0,2})",
    ];
    let subjects: [&[u8]; 10] = [
        b"a\x80",
        b"a\x80\x80x",
        b"a\xbf\xbfb",
        b"\x80ab",
        b"a\xc3\xa9",
        b"x\x80\x80y",
        b"\xe2\x82\xac",
        b"aa\x80\x80",
        b"a\nb",
        b"\xff\x80a",
    ];
    for p in patterns {
        let re = Regex::new(p, &CompileOptions::with_options(UTF)).unwrap();
        assert!(
            runs_linear(&re, &MatchOptions::with_options(NO_UTF_CHECK)),
            "/{}/: got = the VM, wanted = linear",
            String::from_utf8_lossy(p)
        );
        for mo in [
            MatchOptions::with_options(NO_UTF_CHECK),
            MatchOptions::default(),
        ] {
            if let Some(d) = first_difference(p, UTF, &subjects, &mo) {
                panic!("{d}");
            }
        }
    }
}

// #314: the first alternative that matches at the leftmost start wins,
// even when a later one, sharing a leading repeat with it, matches more.
// regex-syntax factors a common prefix out of an alternation
// (`\S+b|\S+c` into `\S+(?:b|c)`), which is the same only when the prefix
// can match in one way; the lowering keeps the others apart.
#[test]
fn later_alternatives_keep_their_priority() {
    let d = MatchOptions::default();
    for (p, s, want) in [
        (&br"\S+b|\S+c"[..], &b"abac"[..], [0, 2]),
        (br"[ab]+b|[ab]+c", b"abac", [0, 2]),
        (br"\S+bd|\S+c", b"abdac", [0, 3]),
        (br".+\]|.+X", b"a]X1", [0, 2]),
        (br"(?:x|\S+b|\S+c)", b"abac", [0, 2]),
        (br"z?(?:\S+b|\S+c)", b"abac", [0, 2]),
        (br"ab\S+c|ab\S+d", b"abxcd", [0, 4]),
        (br"(\S+)b|(\S+)c", b"abac", [0, 2]),
        (br"(?:)?\S+b|(?:)?\S+c", b"abac", [0, 2]),
        (br"\S+?b|\S+c", b"abac", [0, 2]),
        (b"a+b|a+c", b"aabac", [0, 3]),
        (br"\S+b|x\S+c", b"abac", [0, 2]),
    ] {
        let re = Regex::new(p, &CompileOptions::default()).unwrap();
        assert!(is_linear(&re), "{}", String::from_utf8_lossy(p));
        let got = run(&re, s, 0, &d, 1);
        assert!(
            matches!(&got, Ok((MatchStatus::Matched, _, ov, _)) if ov[..] == want),
            "/{}/ on {s:?}: {got:?}",
            String::from_utf8_lossy(p)
        );
        assert_eq!(
            first_difference(p, 0, &[s], &d),
            None,
            "{}",
            String::from_utf8_lossy(p)
        );
    }
    // A prefix that matches in one way is still factored, and agrees.
    for p in [&b"foo\\d|foo\\w"[..], b"(?i)word1|(?i)word2", b"(a)b|(a)c"] {
        assert_eq!(
            first_difference(p, 0, &[b"foo1", b"WORD2", b"ac"], &d),
            None
        );
    }
}

/// A small deterministic generator (xorshift), so the property below needs
/// no dependency and fails the same way every run.
struct Gen(u64);

impl Gen {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        usize::try_from(self.0 % u64::try_from(n).unwrap()).unwrap()
    }

    fn pick<'a>(&mut self, items: &[&'a str]) -> &'a str {
        items[self.below(items.len())]
    }
}

// Property (#314): alternations of overlapping greedy and lazy repeats,
// with and without groups, prefixes they share and items after them, give
// the VM's result at every offset of short subjects.
#[test]
fn alternations_of_overlapping_repeats_match_the_vm() {
    let repeats = [
        r"\S+",
        r"\S*",
        r"[ab]+",
        r"[ab]*",
        r".+",
        r".*",
        r"a+",
        r"\w+",
        r"[^c]+",
        r"\S+?",
        r"[ab]*?",
        r"a{1,2}",
        r"(?:ab)+",
        r"(\S+)",
        r"(a|b)+",
        r"b?",
        r"(?:a|ab)",
    ];
    let items = [
        "", "a", "b", "c", "bd", "]", r"\b", "$", r"\S", "(c)", "[bc]",
    ];
    let shared = ["", "a", r"\S+", "(a)", r"[ab]+", r"x?"];
    let subjects: [&[u8]; 10] = [
        b"abac", b"abdac", b"a]X1", b"aabac", b"ab ab", b"bcbc", b"abc\n", b"cab", b"aaa", b"",
    ];
    let d = MatchOptions::default();
    let mut g = Gen(0x9e37_79b9_7f4a_7c15);
    let mut linear = 0;
    for _ in 0..1500 {
        let prefix = g.pick(&shared);
        let n = 2 + g.below(2);
        let alts: Vec<String> = (0..n)
            .map(|_| {
                let mut a = String::from(prefix);
                for _ in 0..1 + g.below(2) {
                    a.push_str(g.pick(&repeats));
                }
                a.push_str(g.pick(&items));
                a
            })
            .collect();
        let pattern = if g.below(3) == 0 {
            format!("z?(?:{})c?", alts.join("|"))
        } else {
            alts.join("|")
        };
        let re = Regex::new(pattern.as_bytes(), &CompileOptions::default()).unwrap();
        if is_linear(&re) {
            linear += 1;
        }
        let diff = first_difference(pattern.as_bytes(), 0, &subjects, &d);
        assert_eq!(diff, None);
    }
    assert!(linear > 1000, "{linear} linear");
}

// #298: with PCRE2_NO_UTF_CHECK an invalid subject is still defined, an
// invalid sequence being no character (design 6 rule 6). The linear engine
// matches it as the VM does, at every offset, continuation units included.
// A UTF pattern with `.` or `\N`, which the VM lets match an invalid
// sequence (one unit and the continuation units after it), does the same
// with unit dots (#330).
#[test]
fn unchecked_invalid_utf_matches_the_vm() {
    let o = UTF | CASELESS;
    let unchecked = MatchOptions::with_options(NO_UTF_CHECK);
    // The fuzz reproducers: the empty pattern on stray continuation units,
    // and `3?.*` before a truncated sequence.
    let s1 = [&[0xb0u8; 81][..], b"\\D"].concat();
    let s2 = [&b"x".repeat(94)[..], b"\xaa\xe2", b"abc"].concat();
    for (p, s, linear, want) in [
        (&b""[..], &s1[..], true, [0, 0]),
        (b"3?.*", &s2[..], true, [0, 99]),
        (b"3?.*", &s2[..96], true, [0, 96]),
    ] {
        let re = Regex::new(p, &CompileOptions::with_options(o)).unwrap();
        assert_eq!(runs_linear(&re, &unchecked), linear);
        let got = run(&re, s, 0, &unchecked, 1);
        assert!(
            matches!(&got, Ok((MatchStatus::Matched, _, ov, _)) if ov[..] == want),
            "{got:?}"
        );
        assert_eq!(first_difference(p, o, &[s], &unchecked), None);
    }
    // `.` stays linear with a checked subject, or outside UTF mode.
    let re = Regex::new(b"3?.*", &CompileOptions::with_options(o)).unwrap();
    assert!(runs_linear(&re, &MatchOptions::default()));
    let re = Regex::new(b"3?.*", &CompileOptions::with_options(CASELESS)).unwrap();
    assert!(runs_linear(&re, &unchecked));
    // A dot entered both right after a dot and right after a character, or
    // a `\b` after a dot that can end the match, keeps `.` as a class of
    // characters and runs on the VM under PCRE2_NO_UTF_CHECK (#330).
    for (p, linear) in [
        ("a.", true),
        ("..", true),
        ("a.*", true),
        ("a.+?b", true),
        ("a.{2,5}", true),
        ("(.+)@(.+)", true),
        ("(?:a|.).", false),
        (".a?.", false),
        ("a(.)+", false),
        (".\\b", false),
        (".*\\bfoo", true),
    ] {
        let re = Regex::new(p.as_bytes(), &CompileOptions::with_options(UTF)).unwrap();
        assert!(runs_linear(&re, &MatchOptions::default()), "/{p}/");
        assert_eq!(runs_linear(&re, &unchecked), linear, "/{p}/");
    }

    let subjects: [&[u8]; 13] = [
        b"\xb0\xb0ab",
        b"ab\xaa\xe2",
        b"\xe2\x82a b",
        b"\xc3\xa9\x80b",
        b"\xed\xa0\x80a",
        b"\xff",
        b"a\xc3",
        b"\xc3\xa9\xa9x\n",
        b"\xf0\x9f\x98\x80\x80",
        b"a\xc0\xafb",
        b"\xc3\xa9",
        b"ab",
        b"a\x80\x80\n\x80",
    ];
    let mut linear = 0;
    for p in [
        "",
        "3?.*",
        "a*",
        "x?",
        "\\B",
        "\\b",
        ".",
        ".+",
        "\\N*",
        "[^a]+",
        "a|",
        "(?m)^.",
        "(?m)^a?",
        "(?m)a?$",
        "$",
        "\\z",
        "\\w+",
        "\\W*",
        "\\S*",
        "\u{e9}*",
        "(a)?",
        "\\S*$",
        "(?:b|\\B)",
        "\\p{L}*",
        "\\P{L}+",
        "[^\\x{100}]?",
        "\\Ga?",
        "(?:a|\\b)*",
        "[\\x{80}-\\x{10ffff}]*",
        "\\x{d800}?",
    ] {
        for options in [o, UTF, UTF | EXTRA_ALLOW_SURROGATE_ESCAPES] {
            let Ok(re) = Regex::new(p.as_bytes(), &CompileOptions::with_options(options)) else {
                continue;
            };
            if runs_linear(&re, &unchecked) {
                linear += 1;
            }
            assert_eq!(
                first_difference(p.as_bytes(), options, &subjects, &unchecked),
                None
            );
        }
    }
    assert!(linear >= 50, "{linear} linear");
}

// #375: upstream compiles `\p{Any}` and a class of every character to
// OP_ALLANY, which in UTF mode steps over the stray continuation units of
// an unchecked subject as a dotall `.` does, so a leading `\p{Any}*` that
// anchors the pattern by itself still reaches the end. libpcre2 10.49
// matches `\p{Any}*\x{100}` on 23 80 C4 80 at 0..4. The VM runs such an
// item as `.`, and the linear engine lowers it as a unit dot.
#[test]
fn unchecked_allany_takes_stray_continuation_units() {
    let unchecked = MatchOptions::with_options(NO_UTF_CHECK);
    for (p, options, subject, want) in [
        ("\\p{Any}*\\x{100}", UTF, &b"#\x80\xc4\x80"[..], [0, 4]),
        (
            "[\\x00-\\x{10ffff}]*\\x{100}",
            UTF,
            b"#\x80\xc4\x80",
            [0, 4],
        ),
        ("\\p{Any}*?\\x{100}", UTF, b"#\x80\xc4\x80", [0, 4]),
        ("\\p{Any}\\x{100}", UTF, b"#\x80\xc4\x80", [0, 4]),
        ("[\\s\\S]*\\x{100}", UTF, b"#\x80\xc4\x80", [0, 4]),
        // Folded classes with property tests, and `[^]`.
        (
            "[\\p{Nd}\\x00-\\x{10ffff}]*\\x{100}",
            UTF,
            b"#\x80\xc4\x80",
            [0, 4],
        ),
        ("[\\p{Any}\\p{Lu}]*\\x{100}", UTF, b"#\x80\xc4\x80", [0, 4]),
        (
            "[^]*\\x{100}",
            UTF | ALLOW_EMPTY_CLASS,
            b"#\x80\xc4\x80",
            [0, 4],
        ),
        // The stray unit at the start offset (libpcre2: 0..3).
        ("\\p{Any}*\\x{100}", UTF, b"\x80\xc4\x80", [0, 3]),
    ] {
        let re = Regex::new(p.as_bytes(), &CompileOptions::with_options(options)).unwrap();
        let got = run(&re, subject, 0, &unchecked, 1);
        assert!(
            matches!(&got, Ok((MatchStatus::Matched, _, ov, _)) if ov[..] == want),
            "/{p}/: {got:?}"
        );
        assert_eq!(
            first_difference(p.as_bytes(), options, &[subject], &unchecked),
            None,
            "/{p}/"
        );
    }
    // As unit dots they stay linear on unchecked subjects; one entered
    // both after a dot and after a character goes to the VM, as `.` does.
    for (p, linear) in [
        ("\\p{Any}*\\x{100}", true),
        ("a[\\s\\S]+b", true),
        ("(?:a|\\p{Any})\\p{Any}", false),
    ] {
        let re = Regex::new(p.as_bytes(), &CompileOptions::with_options(UTF)).unwrap();
        assert_eq!(runs_linear(&re, &unchecked), linear, "/{p}/");
    }
    // Negative: a class of every character that upstream keeps as an
    // XCLASS (property tests, no folding) is not OP_ALLANY. It stays a
    // class, which per design 6 rule 6 does not match an invalid sequence
    // (libpcre2 reads the stray unit as U+0080 there and gives 0..4), and
    // the engines agree.
    let p = "[\\p{L}\\P{L}]*\\x{100}";
    let re = Regex::new(p.as_bytes(), &CompileOptions::with_options(UTF)).unwrap();
    assert!(runs_linear(&re, &unchecked));
    let got = run(&re, b"#\x80\xc4\x80", 0, &unchecked, 1);
    assert!(
        matches!(&got, Ok((MatchStatus::Matched, _, ov, _)) if ov[..] == [2, 4]),
        "{got:?}"
    );
    let subject: &[u8] = b"#\x80\xc4\x80";
    assert_eq!(
        first_difference(p.as_bytes(), UTF, &[subject], &unchecked),
        None
    );
}

// Property (#298): generated subjects of valid characters, stray
// continuation units and truncated sequences, at every offset, under
// PCRE2_NO_UTF_CHECK.
#[test]
fn unchecked_invalid_subjects_match_the_vm() {
    let pieces: [&[u8]; 10] = [
        b"a",
        b"b",
        b" ",
        b"\n",
        b"\xc3\xa9",
        b"\x80",
        b"\xbf",
        b"\xe2\x82",
        b"\xff",
        b"\xed\xa0\x80",
    ];
    let patterns = [
        "",
        "a?",
        "b*",
        "\\b",
        "\\B",
        "\\w*",
        "[^b]*",
        "\\S+",
        "(a|)\\B",
        "(?m)^a",
        "(?m)$",
        "$",
        "(?:a|\\B)+",
        "\u{e9}?",
        "\\W?",
        "(b)?\\b",
    ];
    let mut g = Gen(0x2545_f491_4f6c_dd1d);
    let subjects: Vec<Vec<u8>> = (0..40)
        .map(|_| {
            (0..1 + g.below(5))
                .flat_map(|_| pieces[g.below(pieces.len())].to_vec())
                .collect()
        })
        .collect();
    let subjects: Vec<&[u8]> = subjects.iter().map(Vec::as_slice).collect();
    let unchecked = MatchOptions::with_options(NO_UTF_CHECK);
    for p in patterns {
        let re = Regex::new(p.as_bytes(), &CompileOptions::with_options(UTF)).unwrap();
        assert!(runs_linear(&re, &unchecked), "/{p}/");
        assert_eq!(
            first_difference(p.as_bytes(), UTF, &subjects, &unchecked),
            None
        );
    }
}

// Property (#1255): a UTF pattern without a dot keeps its required
// literal's variable distance on a PCRE2_NO_UTF_CHECK subject
// (`Required::max_unchecked`), and the linear engine's prefilter reads it.
// On generated subjects with stray continuation units, at every offset,
// the linear engine with its prefilter gives what the VM gives without
// one (`without_prefilter`, which the linear engine does not read).
#[test]
fn unchecked_variable_distance_without_a_dot_matches_the_vm() {
    let pieces: [&[u8]; 12] = [
        b"a",
        b"1",
        b".",
        b"=x",
        b"@abcx",
        b" ",
        b"\xc3\xa9",
        b"\xc3",
        b"\x80",
        b"\xbf\xbf\xbf",
        b"\xff",
        b"\xe2\x82",
    ];
    let patterns = [
        "\\w{1,3}@abcx",
        "[^\\n]{1,3}=x",
        "[^x]{1,3}=x",
        "\\b(\\d{1,3})\\.(\\d{1,3})\\.(\\d{1,3})\\.(\\d{1,3})\\b",
    ];
    let mut g = Gen(0x6a09_e667_f3bc_c908);
    let mut subjects: Vec<Vec<u8>> = (0..60)
        .map(|_| {
            (0..1 + g.below(7))
                .flat_map(|_| pieces[g.below(pieces.len())].to_vec())
                .collect()
        })
        .collect();
    subjects.extend([
        b"x\xc3\xbf\xbf\xbf\xbf\xbf@abcx".to_vec(),
        b"\xbf\xbf1.2.3.4\xbf".to_vec(),
        b"ab\xe2\x82\xac\xbf\xbf=x".to_vec(),
        // Matches at the greatest distance.
        b"\xbfa1a@abcx".to_vec(),
        b"\xbf\xf0\x9f\x98\x80\xf0\x9f\x98\x80\xf0\x9f\x98\x80=x".to_vec(),
        b"\xbf123.4.5.6".to_vec(),
    ]);
    let unchecked = MatchOptions::with_options(NO_UTF_CHECK);
    for p in patterns {
        let lin = Regex::new(p.as_bytes(), &CompileOptions::with_options(UTF)).unwrap();
        let vm = Regex::new(
            p.as_bytes(),
            &CompileOptions {
                extra_options: CG_PCRE2_EXTRA_NO_LINEAR,
                ..CompileOptions::with_options(UTF)
            },
        )
        .unwrap();
        assert!(runs_linear(&lin, &unchecked), "/{p}/");
        let r = lin.literals().required.unwrap();
        assert!(
            r.max_unchecked.is_some_and(|m| m > r.min),
            "/{p}/: a variable distance: {r:?}"
        );
        let pairs = lin.capture_count() as usize + 1;
        for s in &subjects {
            for start in 0..=s.len() {
                let got = run(&lin, s, start, &unchecked, pairs);
                let want = without_prefilter(|| run(&vm, s, start, &unchecked, pairs));
                assert_eq!(
                    got,
                    want,
                    "/{p}/ on {:?} at {start}: got = linear, wanted = VM",
                    s.escape_ascii().to_string()
                );
            }
        }
    }
}

// Property: under `PCRE2_MATCH_INVALID_UTF` a pattern that cannot match
// empty runs on the linear engine, and gives what the VM gives on
// generated subjects of valid characters, stray continuation units,
// truncated, overlong and surrogate sequences, at every offset. The VM
// matches fragment by fragment; the linear engine searches the whole
// subject, where no item matches a unit of an invalid sequence.
#[test]
fn match_invalid_utf_matches_the_vm() {
    let pieces: [&[u8]; 19] = [
        b"a",
        b"b",
        b"x",
        b"y",
        b"foo",
        b"_",
        b" ",
        b"\n",
        b"\xc3\xa9",
        b"\xe2\x82\xac",
        b"\xf0\x9f\x98\x80",
        b"\x80",
        b"\xbf",
        b"\xe2\x82",
        b"\xff",
        b"\xed\xa0\x80",
        b"\xc0\xaf",
        b"\xc3",
        b"\xf4\x90\x80\x80",
    ];
    // (pattern, linear): every non-empty one is linear; the empty ones
    // and those that can match empty stay on the VM.
    let patterns = [
        ("a", true),
        ("ab", true),
        ("[^a]", true),
        ("[^a]+", true),
        ("[^\\x00-\\x7f]+", true),
        (".", true),
        (".+", true),
        ("a.b", true),
        ("\\N{2}", true),
        ("\\w+", true),
        ("\\W", true),
        ("\\S+", true),
        ("\\bab", true),
        ("a\\b", true),
        ("\\Ba", true),
        ("a\\B", true),
        ("\\b\\w+\\b", true),
        ("(?m)^a", true),
        ("(?m)^.", true),
        ("(?m)a$", true),
        ("a$", true),
        ("\\Aa", true),
        ("a\\z", true),
        ("a\\Z", true),
        ("(?:a|b)+", true),
        ("(?:ab|a)b?", true),
        ("\u{e9}+", true),
        ("(?i)\u{e9}", true),
        ("[\\x{80}-\\x{10ffff}]", true),
        ("\\p{L}+", true),
        ("\\P{L}", true),
        ("\\p{Any}", true),
        ("[\\s\\S]", true),
        ("(?s).", true),
        ("a.*b", true),
        ("(?s)a.*", true),
        ("\\Ga", false),
        ("(a)(b)?", true),
        ("", false),
        ("a*", false),
        ("\\b", false),
        ("a|", false),
        ("(?m)^", false),
        // The study gives these a start of line: the VM tries only the
        // start offset and line starts.
        (".*a", true),
        (".*foo", true),
        ("(?:.*x|.*y)", true),
        ("(.*a)", true),
        ("(?m)^a|.*b", true),
        (".*a|b", true),
        ("(*NO_START_OPT).*a", true),
        ("(?s).*a", true),
    ];
    let mut g = Gen(0x9e37_79b9_7f4a_7c15);
    let subjects: Vec<Vec<u8>> = (0..60)
        .map(|_| {
            (0..1 + g.below(6))
                .flat_map(|_| pieces[g.below(pieces.len())].to_vec())
                .collect()
        })
        .collect();
    let subjects: Vec<&[u8]> = subjects.iter().map(Vec::as_slice).collect();
    let mo = MatchOptions::default();
    // An anchored search goes to the VM: upstream's interpreter anchors at
    // each fragment's start (`a` on `_\xffa` matches at 2).
    let re = Regex::new(b"a", &CompileOptions::with_options(UTF | MATCH_INVALID_UTF)).unwrap();
    assert!(!runs_linear(&re, &MatchOptions::with_options(ANCHORED)));
    let got = run(&re, b"_\xffa", 0, &MatchOptions::with_options(ANCHORED), 1);
    assert!(
        matches!(&got, Ok((MatchStatus::Matched, _, ov, _)) if ov[..] == [2, 3]),
        "{got:?}"
    );
    // Compile-time ENDANCHORED goes to the VM: upstream's interpreter ends
    // the subject at each fragment's end (`a` on `a\xffb` matches at 0).
    let re = Regex::new(
        b"a",
        &CompileOptions::with_options(UTF | MATCH_INVALID_UTF | ENDANCHORED),
    )
    .unwrap();
    assert!(!runs_linear(&re, &mo));
    for (subject, ov) in [(&b"a\xffb"[..], [0, 1]), (b"\xffa\xffb", [1, 2])] {
        let got = run(&re, subject, 0, &mo, 1);
        assert!(
            matches!(&got, Ok((MatchStatus::Matched, _, o, _)) if o[..] == ov),
            "{got:?}"
        );
    }
    // FIRSTLINE goes to the VM: upstream's interpreter applies it again
    // from each fragment's start (`a` on `\n\xffa` matches at 2).
    let re = Regex::new(
        b"a",
        &CompileOptions::with_options(UTF | MATCH_INVALID_UTF | FIRSTLINE),
    )
    .unwrap();
    assert!(!runs_linear(&re, &mo));
    let got = run(&re, b"\n\xffa", 0, &mo, 1);
    assert!(
        matches!(&got, Ok((MatchStatus::Matched, _, ov, _)) if ov[..] == [2, 3]),
        "{got:?}"
    );
    // A match away from a line start goes to the VM when the study gives
    // a start of line: the VM tries only the start offset and line starts
    // (`.*a` on `\xffba` does not match; without the study it matches at
    // 1).
    for (p, subject, want) in [
        (&b".*a"[..], &b"\xffba"[..], None),
        (b".*a", b"\xff\nba", Some([2, 4])),
        (b".*foo", b"\xffxfoo", None),
        (b"(?:.*x|.*y)", b"\xffay", None),
        (b"(*NO_START_OPT).*a", b"\xffba", Some([1, 3])),
    ] {
        let re = Regex::new(p, &CompileOptions::with_options(UTF | MATCH_INVALID_UTF)).unwrap();
        assert!(runs_linear(&re, &mo));
        let got = run(&re, subject, 0, &mo, 1);
        match want {
            None => assert!(matches!(&got, Ok((MatchStatus::NoMatch, ..))), "{got:?}"),
            Some(w) => assert!(
                matches!(&got, Ok((MatchStatus::Matched, _, ov, _)) if ov[..] == w),
                "{got:?}"
            ),
        }
    }
    // A `\b` or `\B` reads no character across a fragment's edge, so the
    // inspected text (`allusedtext`) stops there, as pcre2test shows.
    for (p, subject, bounds) in [
        (&b"\\bab"[..], &b"x\xffab"[..], (2, 4)),
        (b"a\\b", b"a\xff", (0, 1)),
        (b"\\bab", b"x ab", (1, 4)),
        (b"a\\b", b"a b", (0, 2)),
        (b"\\Bab", b"xab", (0, 3)),
        (b"a\\B", b"ab", (0, 2)),
        (b"\\bab", b"\xc3\xa9\x80 ab", (3, 6)),
        (b"\\bab", b"\xc3\xa9\x80ab", (3, 5)),
        (b"\\b\\w+", b"\xe2\x82\xac\x80abc", (4, 7)),
        (b"a\\b", b"a\xc3\xa9\x80", (0, 3)),
        (b"a\\b", b"a\xe2\x82\xac\x80\x80", (0, 4)),
    ] {
        let re = Regex::new(p, &CompileOptions::with_options(UTF | MATCH_INVALID_UTF)).unwrap();
        assert!(runs_linear(&re, &mo));
        let (_, got) = run_bounds(&re, subject, 0, &mo, 1);
        assert_eq!(
            got,
            Some(bounds),
            "/{}/ on {subject:?}",
            String::from_utf8_lossy(p)
        );
        assert_eq!(
            first_bounds_difference(p, UTF | MATCH_INVALID_UTF, &[subject], &mo),
            None
        );
    }
    // An empty match goes to the VM: from a start offset inside a character
    // the VM goes on to the next character start, where regex-automata
    // matches at the offset.
    let re = Regex::new(b"", &CompileOptions::with_options(UTF | MATCH_INVALID_UTF)).unwrap();
    assert!(!runs_linear(&re, &mo));
    let got = run(&re, "\u{20ac}".as_bytes(), 1, &mo, 1);
    assert!(
        matches!(&got, Ok((MatchStatus::Matched, _, ov, _)) if ov[..] == [3, 3]),
        "{got:?}"
    );
    for (p, linear) in patterns {
        for options in [
            UTF | MATCH_INVALID_UTF,
            UTF | MATCH_INVALID_UTF | CASELESS,
            UTF | MATCH_INVALID_UTF | MULTILINE,
            UTF | MATCH_INVALID_UTF | ANCHORED,
            UTF | MATCH_INVALID_UTF | FIRSTLINE,
            UTF | MATCH_INVALID_UTF | UCP,
            UTF | MATCH_INVALID_UTF | UCP | FIRSTLINE,
            UTF | MATCH_INVALID_UTF | ENDANCHORED,
        ] {
            let re = Regex::new(p.as_bytes(), &CompileOptions::with_options(options)).unwrap();
            // A UCP `\b` or `\B` is linear wherever it is: none of these
            // patterns' items consume every ASCII unit.
            let linear = linear && options & (ANCHORED | FIRSTLINE | ENDANCHORED) == 0;
            assert_eq!(runs_linear(&re, &mo), linear, "/{p}/ {options:#x}");
            assert_eq!(
                first_difference(p.as_bytes(), options, &subjects, &mo),
                None,
                "/{p}/"
            );
            // PCRE2_NO_UTF_CHECK changes nothing under MATCH_INVALID_UTF: the
            // pattern stays linear, a UTF dot included, and agrees with the VM.
            let unchecked = MatchOptions::with_options(NO_UTF_CHECK);
            assert_eq!(
                runs_linear(&re, &unchecked),
                linear,
                "/{p}/ {options:#x} NO_UTF_CHECK"
            );
            assert_eq!(
                first_difference(p.as_bytes(), options, &subjects, &unchecked),
                None,
                "/{p}/ NO_UTF_CHECK"
            );
            // A look at a literal's edge reads one character, as the VM's
            // does. Elsewhere the VM's inspected text is what its
            // backtracking read, and the engines differ by design (ABI-013).
            if ["\\bab", "a\\b", "\\Ba", "a\\B"].contains(&p) {
                assert_eq!(
                    first_bounds_difference(p.as_bytes(), options, &subjects, &mo),
                    None,
                    "/{p}/"
                );
            }
        }
    }
    // Without MATCH_INVALID_UTF the same subjects are errors on both.
    let re = Regex::new(b"a", &CompileOptions::with_options(UTF)).unwrap();
    assert!(matches!(
        run(&re, b"a\xff", 0, &mo, 1),
        Err((code, _)) if code < 0 && code != codes::ERROR_NOMATCH
    ));
}

// Property: a UCP `\b` or `\B` runs on the linear engine as ASCII's, and the
// VM answers wherever the search read a unit that is not ASCII: as the
// first item up to the match's start, elsewhere up to the first unit past
// the match no item consumes ([`Facts::ascii_reach`]); a pattern whose
// items consume every ASCII unit stays on the VM. Generated subjects mix ASCII with characters
// whose word-ness pcre2's UCP and regex's Unicode `\w` disagree on (`²`
// and `½` are N, a ZWJ is Cf, `Ⓐ` is So and alphabetic, U+0903 is Mc)
// and with ones they agree on, plus invalid sequences, at every offset.
#[test]
fn ucp_boundary_matches_the_vm() {
    let pieces: [&[u8]; 16] = [
        b"a",
        b"foo",
        b"_",
        b" ",
        b"(",
        b"\n",
        "\u{e9}".as_bytes(),
        "\u{b2}".as_bytes(),
        "\u{bd}".as_bytes(),
        "\u{200d}".as_bytes(),
        "\u{24b6}".as_bytes(),
        "\u{301}".as_bytes(),
        "\u{903}".as_bytes(),
        "\u{3b1}".as_bytes(),
        b"\xff",
        b"\xe2\x82",
    ];
    let patterns = [
        ("\\bfoo", true),
        ("\\Bfoo", true),
        ("\\boo", true),
        ("\\Boo", true),
        ("\\b\\w+", true),
        ("\\B\\w+", true),
        ("\\b\\W", true),
        ("\\b(?:foo|a)", true),
        ("\\b.", true),
        ("\\b\\x{e9}", true),
        ("\\bEXPORT_SYMBOL(?:_GPL)?\\(\\w+\\)", true),
        ("\\bstruct\\s+\\w+_operations\\s*\\{", true),
        ("a\\b", true),
        ("\\bfoo\\b", true),
        ("(?:\\bfoo)+", true),
        ("x|\\bfoo", true),
        ("\\b\\w+_operations\\b", true),
        ("\\w+\\b", true),
        ("\\b\\w+\\b", true),
        ("foo\\B", true),
        ("\\w\\B\\W", false),
        ("a.*\\b", true),
        ("x\\B|y+z", true),
        ("(?:foo\\B|fo)", true),
        ("(?:foo\\b|fo)", true),
        ("(?s)a.\\b", false),
        ("[\\s\\S]\\b", false),
    ];
    let mut g = Gen(0x0123_4567_89ab_cdef);
    let subjects: Vec<Vec<u8>> = (0..80)
        .map(|_| {
            (0..1 + g.below(6))
                .flat_map(|_| pieces[g.below(pieces.len())].to_vec())
                .collect()
        })
        .collect();
    let subjects: Vec<&[u8]> = subjects.iter().map(Vec::as_slice).collect();
    let mo = MatchOptions::default();
    for (p, linear) in patterns {
        for options in [
            UCP,
            UCP | CASELESS,
            UCP | UTF | MATCH_INVALID_UTF,
            UCP | UTF | MATCH_INVALID_UTF | MULTILINE,
        ] {
            let re = Regex::new(p.as_bytes(), &CompileOptions::with_options(options)).unwrap();
            assert_eq!(runs_linear(&re, &mo), linear, "/{p}/ {options:#x}");
            assert_eq!(
                first_difference(p.as_bytes(), options, &subjects, &mo),
                None,
                "/{p}/"
            );
        }
    }
    // A match followed by more consumable units than the check reads, then
    // a character the two word tests agree is a letter.
    let long = [&b"x"[..], &b"y".repeat(5000), "\u{e9}".as_bytes()].concat();
    for p in ["x\\B|y+z", "\\w+\\b", "\\b\\w+\\b"] {
        for options in [UCP, UCP | UTF | MATCH_INVALID_UTF] {
            let lin = Regex::new(p.as_bytes(), &CompileOptions::with_options(options)).unwrap();
            let vm = Regex::new(
                p.as_bytes(),
                &CompileOptions {
                    extra_options: CG_PCRE2_EXTRA_NO_LINEAR,
                    ..CompileOptions::with_options(options)
                },
            )
            .unwrap();
            for start in [0, 1, 4000] {
                assert_eq!(
                    run(&lin, &long, start, &mo, 1),
                    run(&vm, &long, start, &mo, 1),
                    "/{p}/ {options:#x} at {start}"
                );
            }
        }
    }
    // Past the cap the VM answers: there the two word tests disagree. `\B`
    // holds between `y` and `²` for the VM, which matches 0..5003; ASCII's
    // `\B` fails there and the linear search would fall back to `x` (0..1).
    // The pattern consumes only `x`, `y` and `z`, so it stays linear, and
    // only the cap's fallback makes the answers agree.
    let p = b"(?:xy+\\B(?:\\x{b2}|z)|x)";
    let capped = [&b"x"[..], &b"y".repeat(5000), "\u{b2}".as_bytes()].concat();
    let re = Regex::new(p, &CompileOptions::with_options(UCP | UTF)).unwrap();
    assert!(runs_linear(&re, &mo));
    let got = run(&re, &capped, 0, &mo, 1);
    assert!(
        matches!(&got, Ok((MatchStatus::Matched, _, ov, _)) if ov[..] == [0, 5003]),
        "{got:?}"
    );
    // The consumable set holds a caseless literal's other cases and a
    // property's ASCII units: past the match, `Y` (the other case of `y`)
    // and `y` (`\p{Ll}`) keep the search's paths going to the `²`, where the
    // word tests disagree, so the VM answers (0..6), where the linear search
    // alone would stop at `x` (0..1).
    for (p, options, subject) in [
        (
            &b"(?:xy+\\B(?:\\x{b2}|z)|x)"[..],
            UCP | UTF | CASELESS,
            "xYYY\u{b2}",
        ),
        (b"(?:x\\p{Ll}+\\B(?:\\x{b2}|z)|x)", UCP | UTF, "xyyy\u{b2}"),
    ] {
        let re = Regex::new(p, &CompileOptions::with_options(options)).unwrap();
        assert!(runs_linear(&re, &mo));
        let got = run(&re, subject.as_bytes(), 0, &mo, 1);
        assert!(
            matches!(&got, Ok((MatchStatus::Matched, _, ov, _)) if ov[..] == [0, 6]),
            "/{}/ {got:?}",
            String::from_utf8_lossy(p)
        );
    }
    // `²` is a word character to pcre2's UCP `\w` and not to regex's: the
    // linear search reads it and the VM answers (no boundary before `foo`).
    let re = Regex::new(b"\\bfoo", &CompileOptions::with_options(UCP | UTF)).unwrap();
    let got = run(&re, "\u{b2}foo foo".as_bytes(), 0, &mo, 1);
    assert!(
        matches!(&got, Ok((MatchStatus::Matched, _, ov, _)) if ov[..] == [6, 9]),
        "{got:?}"
    );
}

// Property (#330): generated UTF patterns of dots, repeated dots,
// characters, classes and assertions, against generated subjects of valid
// characters, stray continuation units and truncated sequences, at every
// offset, checked and under PCRE2_NO_UTF_CHECK. A unit dot takes one unit
// and every continuation unit after it, as the VM's `.` does, so these
// stay on the linear engine.
#[test]
fn unit_dots_match_the_vm_on_invalid_subjects() {
    let items = [
        ".",
        ".",
        "\\N",
        ".*",
        ".+",
        ".?",
        ".{2}",
        ".{0,2}",
        ".*?",
        ".+?",
        "(.)",
        "(.+)",
        "a",
        "b",
        "\u{e9}",
        "[^a]",
        "\\w",
        "\\W",
        "\\b",
        "\\B",
        "a?",
        "(?:a|.)",
        "(?:.|b)",
        "$",
        "(?m)^",
        "(?m)$",
        "\\z",
        "(?s:.)",
        "(?s:.+)",
        "\\n",
        "x*",
        "(?:..)+",
        ".{2,}?",
        "\\N+",
        "(?s).*",
        "[\\x{100}-\\x{10ffff}]",
        ".\\b.",
        "\\b.*",
        "(?:a|)",
    ];
    let pieces: [&[u8]; 11] = [
        b"a",
        b"b",
        b"x",
        b"\n",
        b"\xc3\xa9",
        b"\x80",
        b"\xbf\xbf",
        b"\xe2\x82",
        b"\xff",
        b"\xf0\x9f\x98\x80",
        b" ",
    ];
    let mut g = Gen(0x9e37_79b9_7f4a_7c15);
    let subjects: Vec<Vec<u8>> = (0..24)
        .map(|_| {
            (0..1 + g.below(5))
                .flat_map(|_| pieces[g.below(pieces.len())].to_vec())
                .collect()
        })
        .collect();
    let subjects: Vec<&[u8]> = subjects.iter().map(Vec::as_slice).collect();
    let unchecked = MatchOptions::with_options(NO_UTF_CHECK);
    let (mut linear, mut total) = (0, 0);
    for k in 0..600 {
        let n = 1 + g.below(4);
        let mut p: String = (0..n).map(|_| g.pick(&items)).collect();
        if k % 5 == 0 {
            p = format!("{p}|{}", g.pick(&items));
        }
        let options = [UTF, UTF | CASELESS, UTF | DOTALL, UTF | MULTILINE][k % 4];
        if Regex::new(p.as_bytes(), &CompileOptions::with_options(options)).is_err() {
            continue;
        }
        let re = Regex::new(p.as_bytes(), &CompileOptions::with_options(options)).unwrap();
        total += 1;
        if runs_linear(&re, &unchecked) {
            linear += 1;
        }
        for mo in [&unchecked, &MatchOptions::default()] {
            assert_eq!(first_difference(p.as_bytes(), options, &subjects, mo), None);
        }
    }
    assert!(linear * 2 > total, "{linear} of {total} linear");
}

// A multiline `^` qualifies when anything after it in the pattern, not
// only in its own sequence, must consume a character, so it is never
// tried after a final newline, where upstream's `^` does not match and
// regex-automata's would (#275, design 4.4). Each such pattern gives the
// VM's results.
#[test]
fn multiline_circumflex_with_a_consuming_continuation_runs_linear() {
    let linear = [
        "(?:^(?:json\\.|\\\\)?|b)c",
        "(?:^|x)(?:y|zz)",
        "(?:b|^)+c",
        "(^)*a",
        "(?:(?:^)?)b",
        "(?:^|a)(?:b|$)c",
    ];
    // Something after the `^` can match empty all the way to the end.
    let vm = ["(?:^|x)y?", "a|^", "(?:^)+", "(?:^|a)(?:b|$)", "(?:^|c)?"];
    let subjects = [
        "", "\n", "c", "\nc", "a\n", "bc", "xc\n", "\\c", "json.c", "a\nyz", "\nzz", "ab\nc\n",
        "y", "\n\nbc",
    ];
    let o = CompileOptions::with_options(MULTILINE);
    let no_linear = CompileOptions {
        extra_options: CG_PCRE2_EXTRA_NO_LINEAR,
        ..o.clone()
    };
    for p in linear.iter().chain(vm.iter()) {
        let lin = Regex::new(p.as_bytes(), &o).unwrap();
        assert_eq!(is_linear(&lin), linear.contains(p), "/{p}/m");
        let back = Regex::new(p.as_bytes(), &no_linear).unwrap();
        let pairs = lin.capture_count() as usize + 1;
        for s in subjects {
            for start in 0..=s.len() {
                let mo = MatchOptions::default();
                let s = s.as_bytes();
                assert_eq!(
                    run(&lin, s, start, &mo, pairs),
                    run(&back, s, start, &mo, pairs),
                    "/{p}/m on {s:?} at {start}"
                );
            }
        }
    }
}

// #275: CRS 4.30.0 rule 932236 (`tests/fixtures/crs-932236.txt`, the
// rule's `@rx` operand) starts with a multiline `^`. libmodsecurity
// compiles it with DOTALL and MULTILINE and runs it under
// `SecPcreMatchLimit 1000`; it now runs on the linear engine, which
// answers there. (libpcre2 10.49's interpreter needs a match limit of
// 1085 for this subject, its JIT, which libmodsecurity uses, 223.)
#[test]
fn crs_932236_answers_under_match_limit_1000() {
    let rx = include_str!("fixtures/crs-932236.txt").trim_end();
    let re = Regex::new(
        rx.as_bytes(),
        &CompileOptions::with_options(DOTALL | MULTILINE),
    )
    .unwrap();
    assert!(is_linear(&re));
    let mut mo = MatchOptions::default();
    mo.limits.match_limit = 1000;
    assert!(runs_linear(&re, &mo));
    let subject = b"time curl coreruleset.org";
    assert_eq!(
        run(&re, subject, 0, &mo, 1),
        Ok((MatchStatus::Matched, 1, vec![0, 10], 0))
    );
    // The same after a newline (the `^` branch again), and no command.
    let subject = b"x\ntime curl coreruleset.org";
    assert_eq!(
        run(&re, subject, 0, &mo, 1),
        Ok((MatchStatus::Matched, 1, vec![2, 12], 2))
    );
    let o = run(&re, b"time coreruleset.org\n", 0, &mo, 1);
    assert!(matches!(o, Ok((MatchStatus::NoMatch, ..))), "{o:?}");
}

// #265: the linear engine's search caches belong to each pattern, so one
// match state used with several patterns in turn (as PHP and nginx use one
// match data) gives each pattern's results, as does each pattern's own
// state, on any thread.
#[test]
fn match_state_shared_across_patterns_and_threads() {
    let patterns: [&[u8]; 3] = [
        b"(?i)^[a-z_][a-z0-9_]{2,31}$",
        b"^(\\d{4})-(\\d{2})",
        b"(\\w+)@(\\w+)",
    ];
    let subjects: [&[u8]; 3] = [b"user_4821", b"2024-10-24", b"me@example x"];
    let res: Vec<Regex> = patterns
        .iter()
        .map(|p| Regex::new(p, &CompileOptions::default()).unwrap())
        .collect();
    let d = MatchOptions::default();
    for re in &res {
        assert!(runs_linear(re, &d));
    }
    // Each pattern on its own state: the expected results.
    let want: Vec<Vec<Res>> = res
        .iter()
        .map(|re| subjects.iter().map(|s| run(re, s, 0, &d, 3)).collect())
        .collect();
    let check = |res: &[Regex]| {
        let mut st = MatchState::new();
        for round in 0..50 {
            for (i, re) in res.iter().enumerate() {
                for (j, s) in subjects.iter().enumerate() {
                    let mut ov = vec![0xdead_beef; 6];
                    let got = match re.match_at(s, 0, &d, &mut st, &mut ov) {
                        Ok(o) if o.status == MatchStatus::NoMatch => {
                            Ok((o.status, o.captures, ov, 0))
                        }
                        Ok(o) => Ok((o.status, o.captures, ov, o.startchar)),
                        Err(e) => Err((e.code, e.offset)),
                    };
                    assert_eq!(got, want[i][j], "round {round}, pattern {i}, subject {j}");
                }
            }
        }
    };
    check(&res);
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| check(&res));
        }
    });
}

// Compile-time PCRE2_ENDANCHORED is applied by the VM as each match ends,
// not by an instruction, so the one-pass table must not be read from the
// program for such a pattern (fuzz-diff 60c5c149: `^[^bcd+c]*()` matched
// 0..4 where the match must end at the subject's end). Each pattern has a
// group, so it runs the one-pass table, on subjects where a match ends
// before the end; match-time ENDANCHORED goes to the VM.
#[test]
fn endanchored_one_pass_patterns_match_the_vm() {
    let patterns: [&[u8]; 6] = [
        br"^[^bcd+c]*()",
        br"(a+)",
        br"^(ab)",
        br"(a|b)c",
        br"(\d+)-(\d+)",
        br"^(ab)$",
    ];
    let subjects: [&[u8]; 7] = [
        b"aexyc\x00\x00]*^\x00^[^bcd+c]*()aexyc\x00\x00]*^[^bcd]*(c+)aexycd",
        b"aab",
        b"aa",
        b"abab",
        b"ab\n",
        b"12-34x",
        b"12-34",
    ];
    for p in patterns {
        for (copt, mopt) in [
            (ENDANCHORED, 0),
            (0, ENDANCHORED),
            (ENDANCHORED, ENDANCHORED),
        ] {
            if let Some(d) = first_difference(p, copt, &subjects, &MatchOptions::with_options(mopt))
            {
                panic!("{d}");
            }
        }
    }
}

// For timing compile (`/usr/bin/time -l`): a capture around a UTF class of
// `COMPILE_RANGES` disjoint ranges (default 4000), compiled `COMPILE_ITERS`
// times.
#[test]
#[ignore = "for instruction counts: run with --release --ignored"]
fn compile_many_range_class() {
    let n: u32 = std::env::var("COMPILE_RANGES")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(4000);
    let iters: usize = std::env::var("COMPILE_ITERS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(1);
    let mut p = String::from("([");
    for k in 0..n {
        p.push_str(&format!("\\x{{{:x}}}", 0x100 + 2 * k));
    }
    p.push_str("])x");
    let mut lin = 0;
    for _ in 0..iters {
        let re = Regex::new(p.as_bytes(), &CompileOptions::with_options(UTF)).unwrap();
        lin += usize::from(is_linear(&re));
    }
    println!("compiled {iters}, linear {lin}");
}

/// `((?:[c0c1...]{64}){64})x` under UTF, a class of `COMPILE_RANGES`
/// (15000) single characters from `COMPILE_BASE` (hex, 800) repeated 4096 times: the compile
/// timing of the unrolled class read (`COMPILE_ITERS` compiles).
#[test]
#[ignore]
fn compile_unrolled_range_class() {
    let n: u32 = std::env::var("COMPILE_RANGES")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(15000);
    let base = std::env::var("COMPILE_BASE")
        .ok()
        .and_then(|v| u32::from_str_radix(&v, 16).ok())
        .unwrap_or(0x800);
    let iters: usize = std::env::var("COMPILE_ITERS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(1);
    let mut p = String::from("((?:[");
    for k in 0..n {
        p.push_str(&format!("\\x{{{:x}}}", base + 2 * k));
    }
    p.push_str("]{64}){64})x");
    let mut lin = 0;
    for _ in 0..iters {
        let re = Regex::new(p.as_bytes(), &CompileOptions::with_options(UTF)).unwrap();
        lin += usize::from(is_linear(&re));
    }
    println!("compiled {iters}, linear {lin}");
}

#[test]
fn zz_probe_caseless() {
    let pats: [(&[u8], u32); 8] = [
        (br"x(\x{3a3}+)y", UTF | CASELESS),
        (br"x(k+)y", UTF | CASELESS),
        (br"x([k\x{3c3}]+)y", UTF | CASELESS),
        (br"x(\x{1e9e}|s)y", UTF | CASELESS),
        (br"x([^k])y", UTF | CASELESS),
        (br"x(k+)y", UTF | CASELESS | MATCH_INVALID_UTF),
        (br"(?m)^(ab)", UTF),
        (br"x(\x{3a3}+)y", UTF | CASELESS | MATCH_INVALID_UTF),
    ];
    let subs: [&[u8]; 6] = [
        "x\u{3a3}\u{3c3}\u{3c2}y".as_bytes(),
        "xk\u{212a}Ky".as_bytes(),
        "x\u{1e9e}y xsy xSy x\u{df}y".as_bytes(),
        "x\u{212a}y xKy".as_bytes(),
        b"ab\nab\n",
        b"x\xed\xa0\x80y xky",
    ];
    for (p, o) in pats {
        let re = Regex::new(p, &CompileOptions::with_options(o)).unwrap();
        println!(
            "{} linear={}",
            String::from_utf8_lossy(p),
            runs_linear(&re, &MatchOptions::default())
        );
        if let Some(d) = first_difference(p, o, &subs, &MatchOptions::default()) {
            panic!("{d}");
        }
    }
}

// A required literal at an unbounded distance and no prefix (`.com` of
// `\w+@\w+\.com`) gives a prefilter that cannot skip: the search runs on
// the meta engine, which searches back from the literal. Matches with
// the literal at the end, in the middle, more than once, near the start
// with no match after it, and absent, give the VM's results at every
// start.
#[test]
fn a_prefilter_that_cannot_skip_matches_the_vm() {
    let words = "alpha be. cost, data (x) each - field go ".repeat(8);
    let subjects: Vec<String> = vec![
        format!("{words}last.user@example.com"),
        format!("{words}a@b.com {words}c@d.com {words}"),
        format!("host.com {words}"),
        format!("x.com y.com {words}z@w.org"),
        format!("{words}a@b.co m@n.com"),
        words.clone(),
        String::new(),
    ];
    for pattern in [
        &b"\\w+@\\w+\\.com"[..],
        b"[a-z]+@[a-z]+\\.com",
        b"\\w+\\.com",
    ] {
        let re = Regex::new(pattern, &CompileOptions::default()).unwrap();
        assert!(is_linear(&re), "{:?}", String::from_utf8_lossy(pattern));
        let vm = vm_regex(pattern);
        for subject in &subjects {
            let s = subject.as_bytes();
            for start in 0..=s.len() {
                let mo = MatchOptions::default();
                assert_eq!(
                    run(&re, s, start, &mo, 1),
                    run(&vm, s, start, &mo, 1),
                    "{:?} on {:?} from {start}",
                    String::from_utf8_lossy(pattern),
                    subject
                );
            }
        }
    }
}

/// The dense walk's run skips against the VM (#1278, #1279): without UTF,
/// `[^\x00-\x7f]+` skips ASCII 32 units at a time (`Exit::High`), and the
/// alternation keeps its two-unit prefixes' prefilter. The subjects have
/// ASCII runs past 32 units with high units at and around block edges.
#[test]
fn dense_run_skips_match_the_vm() {
    let mut subjects: Vec<Vec<u8>> = Vec::new();
    for at in [0, 1, 31, 32, 33, 63, 64, 65, 95, 100] {
        let mut s = vec![b'a'; 130];
        s[at] = 0x80;
        s[(at + 40) % 130] = 0xff;
        subjects.push(s);
    }
    let mut long = b"x".repeat(70);
    long.extend_from_slice(b"\xc3\xa9");
    long.extend(b"y".repeat(33));
    long.push(0xfe);
    subjects.push(long);
    subjects.push(b"q".repeat(96));
    let log: Vec<u8> = b"2026 web nginx: upstream ok status=200 retry pending, "
        .repeat(3)
        .into_iter()
        .chain(
            b"timed ou reset by pee refused; unreachable xx timed out"
                .iter()
                .copied(),
        )
        .collect();
    subjects.push(log);
    let refs: Vec<&[u8]> = subjects.iter().map(Vec::as_slice).collect();
    for p in [
        &b"[^\\x00-\\x7f]+"[..],
        b"timed out|refused|unreachable|reset by peer",
    ] {
        assert!(is_linear(
            &Regex::new(p, &CompileOptions::default()).unwrap()
        ));
        assert_eq!(
            first_difference(p, 0, &refs, &MatchOptions::default()),
            None
        );
    }
}

// Groups placed after a separator (CAP, #1288): GLib's key and value and
// other separator shapes. Each pattern's regex is matched over its subjects
// at every offset for several rounds, so the calls cover CAP's window and
// the route past it. Every call gives the VM's return code, ovector and
// `startchar`.
#[test]
fn separator_groups_match_the_vm() {
    type Case<'a> = (&'a [u8], u32, &'a [&'a [u8]]);
    let cases: [Case<'_>; 9] = [
        (
            br#"(\w+)=("[^"]*"|\S+)"#,
            UTF | UCP,
            &[
                br#"2026-01-02 host=web-01 user=alice msg="a b" tags=x,y; z"#,
                "k\u{e9}y=v\u{e0}l x=\"\" y=\"".as_bytes(),
                b"==a= =b",
            ],
        ),
        (
            br#"(\w+)=("[^"]*"|\S+)"#,
            0,
            &[b"a=b c=\"d e\" f=", b"x==y"],
        ),
        (
            br"\[([^\]]+)\]\(([^)]+)\)",
            0,
            &[b"[a](b) [[c]](d)) [e]f(g)"],
        ),
        (
            br#"^(\S+) \S+ \S+ \[([^\]]+)\] "(\S+) (\S+) [^"]*" (\d{3}) (\d+)"#,
            0,
            &[
                b"1.2.3.4 - - [01/Jan] \"GET /a HTTP/1.1\" 200 512",
                b"x y z [q] \"a b c\" 404 1",
            ],
        ),
        (br"(\w+)=(\w+);(\d+)", 0, &[b"a=b;1 c=d;e=f;2 ;;=1"]),
        (br"<((\w+)=(\w+))>", 0, &[b"<a=b> <c=d=e> <=f>"]),
        (br"^#+ (.*)", 0, &[b"# a", b"## b c\n#x", b"#x y"]),
        (br"(\w+)()=(\S+)", 0, &[b"a=b c= =d e==f"]),
        // Not placed: `a+` lies between the group and the separator.
        (br"(\w+)a+=(\S+)", 0, &[b"xa=b xaa=c a=d"]),
    ];
    for (p, options, subjects) in cases {
        let co = CompileOptions::with_options(options);
        let lin = Regex::new(p, &co).unwrap();
        assert!(is_linear(&lin), "{}", String::from_utf8_lossy(p));
        let vm = Regex::new(
            p,
            &CompileOptions {
                extra_options: CG_PCRE2_EXTRA_NO_LINEAR,
                ..co
            },
        )
        .unwrap();
        let pairs = lin.capture_count() as usize + 1;
        let mo = MatchOptions::default();
        for round in 0..4 {
            for s in subjects {
                for start in 0..=s.len() {
                    assert_eq!(
                        run(&lin, s, start, &mo, pairs),
                        run(&vm, s, start, &mo, pairs),
                        "/{}/ on {:?} at {start}, round {round}",
                        String::from_utf8_lossy(p),
                        String::from_utf8_lossy(s)
                    );
                }
            }
        }
    }
}
