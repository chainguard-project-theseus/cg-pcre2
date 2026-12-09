//! cg-pcre2's literal facts (#186, design 4.1 "Literals"): required prefixes
//! and the longest required literal.
//!
//! - Table tests of patterns and the facts they get.
//! - Soundness: for every pattern of upstream's testinput1, 2, 4 and 5
//!   that compiles, every match of each subject (at the test's offset and
//!   at every offset of a short subject) starts with one of the prefixes
//!   and contains the required literal within the stated distances.
//! - Negative: a pattern near `max_pattern_length` with thousands of
//!   alternatives stays within the work bound (a step counter, so the test
//!   is time-independent), going over the bound gives no facts, and
//!   turning start-of-match optimization off gives no facts.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic, clippy::expect_used, clippy::unwrap_used)]

use cg_pcre2::analysis::literals::{
    self, Literal, Literals, MAX_LEN, MAX_PREFIXES, Required, WORK_LIMIT,
};
use cg_pcre2::options::*;
use cg_pcre2::{CompileOptions, MatchOptions, MatchState, MatchStatus, Regex};
use cg_pcre2_syntax::ir::{self, LowerOptions};
use cg_pcre2_syntax::parse::{self, ParseOptions};
use cg_pcre2_testdata::{CompileExpect, load, vm};

fn lit(b: &[u8]) -> Literal {
    Literal::new(b).unwrap()
}

/// Whether `set` holds the literal `b`.
fn has(set: &[Literal], b: &[u8]) -> bool {
    set.iter().any(|l| l.as_bytes() == b)
}

fn facts(pattern: &[u8], options: &CompileOptions) -> Literals {
    match Regex::new(pattern, options) {
        Ok(re) => re.literals(),
        Err(e) => panic!("{:?}: {e:?}", String::from_utf8_lossy(pattern)),
    }
}

/// One table row: the expected prefixes, required literal (bytes,
/// least and greatest distance) and units before the match.
struct Case {
    pattern: &'static [u8],
    options: u32,
    extra: u32,
    prefixes: Option<&'static [&'static [u8]]>,
    required: Option<(&'static [u8], usize, Option<usize>)>,
    behind: Option<&'static [u8]>,
}

const fn c(
    pattern: &'static [u8],
    prefixes: Option<&'static [&'static [u8]]>,
    required: Option<(&'static [u8], usize, Option<usize>)>,
) -> Case {
    Case {
        pattern,
        options: 0,
        extra: 0,
        prefixes,
        required,
        behind: None,
    }
}

impl Case {
    const fn o(mut self, options: u32) -> Case {
        self.options = options;
        self
    }
    const fn x(mut self, extra: u32) -> Case {
        self.extra = extra;
        self
    }
    const fn b(mut self, behind: &'static [u8]) -> Case {
        self.behind = Some(behind);
        self
    }
}

#[test]
fn table() {
    let cases = [
        c(b"foo", Some(&[b"foo"]), Some((b"foo", 0, Some(0)))),
        // Alternations of literals.
        c(b"foo|bar|baz", Some(&[b"bar", b"baz", b"foo"]), None),
        c(
            b"abc|abd",
            Some(&[b"abc", b"abd"]),
            Some((b"ab", 0, Some(0))),
        ),
        // A common suffix after a one-byte difference, and an alternative
        // that extends an earlier one.
        c(
            b"xab|yab",
            Some(&[b"xab", b"yab"]),
            Some((b"ab", 1, Some(1))),
        ),
        c(b"ab|abc", Some(&[b"ab"]), Some((b"ab", 0, Some(0)))),
        c(
            b"(?:foo|foobar)x",
            Some(&[b"foobarx", b"foox"]),
            Some((b"foo", 0, Some(0))),
        ),
        c(
            b"[ab]cd",
            Some(&[b"acd", b"bcd"]),
            Some((b"cd", 1, Some(1))),
        ),
        c(
            b"(?:ab|cd)*ef",
            Some(&[b"ab", b"cd", b"ef"]),
            Some((b"ef", 0, None)),
        ),
        // Counted and optional items.
        c(b"a{3}b", Some(&[b"aaab"]), Some((b"aaab", 0, Some(0)))),
        c(
            b"(?:abc){2,}",
            Some(&[b"abcabc"]),
            Some((b"abcabc", 0, Some(0))),
        ),
        c(
            b"colou?r",
            Some(&[b"color", b"colour"]),
            Some((b"colo", 0, Some(0))),
        ),
        c(b"a.{2,5}bcd", Some(&[b"a"]), Some((b"bcd", 3, Some(6)))),
        c(b".*foo", None, Some((b"foo", 0, None))),
        c(b"x?", None, None),
        // Zero-width items at the start.
        c(
            b"(?<=Sherlock )Holmes",
            Some(&[b"Holmes"]),
            Some((b"Holmes", 0, Some(0))),
        )
        .b(b"Sherlock "),
        // A leading lookbehind of literal characters: the units before.
        c(
            b"(?<=status=)5\\d\\d\\b",
            Some(&[b"5"]),
            Some((b"5", 0, Some(0))),
        )
        .b(b"status="),
        c(b"(?<=a)b", Some(&[b"b"]), Some((b"b", 0, Some(0)))).b(b"a"),
        c(
            b"(?<=0123456789abcdefXY)z",
            Some(&[b"z"]),
            Some((b"z", 0, Some(0))),
        )
        .b(b"23456789abcdefXY"),
        c(b"(?<=ab)", None, None).b(b"ab"),
        // Not one: negated, alternatives, caseless, UTF, not first, a class.
        c(b"(?<!ab)c", Some(&[b"c"]), Some((b"c", 0, Some(0)))),
        c(b"(?<=a|b)c", Some(&[b"c"]), Some((b"c", 0, Some(0)))),
        c(b"(?i:(?<=ab))c", Some(&[b"c"]), Some((b"c", 0, Some(0)))),
        c(b"(?<=ab)c", Some(&[b"c"]), Some((b"c", 0, Some(0)))).o(UTF),
        c(b"x(?<=x)y", Some(&[b"xy"]), Some((b"xy", 0, Some(0)))),
        c(b"(?<=a[bc])d", Some(&[b"d"]), Some((b"d", 0, Some(0)))),
        c(b"\\bfoo", Some(&[b"foo"]), Some((b"foo", 0, Some(0)))),
        c(b"^foo$", Some(&[b"foo"]), Some((b"foo", 0, Some(0)))),
        c(b"foo(?=bar)", Some(&[b"foo"]), Some((b"foo", 0, Some(0)))),
        // \K moves the match start: no facts.
        c(b"foo\\Kbar", None, None),
        c(b"a|b\\K", None, None),
        // (*ACCEPT) can end the match anywhere.
        c(b"x(*ACCEPT)yz", Some(&[b"x"]), None),
        // Backreferences, recursion and conditionals cut the analysis.
        c(b"(foo)\\1", Some(&[b"foo"]), Some((b"foo", 0, Some(0)))),
        c(b"(a|b)(?1)cd", Some(&[b"a", b"b"]), Some((b"cd", 1, None))),
        c(
            b"(?(DEFINE)(?<w>x))foo(?&w)",
            Some(&[b"foo"]),
            Some((b"foo", 0, Some(0))),
        ),
        // The condition is not tracked: `ade` is in the set too.
        c(
            b"(a)?(?(1)bc|de)",
            Some(&[b"abc", b"ade", b"bc", b"de"]),
            None,
        ),
        // No literal.
        c(b"", None, None),
        c(b"\\w+", None, None),
        // A small class expands to its members; a larger one does not.
        c(b"[a-f]+", Some(&[b"a", b"b", b"c", b"d", b"e", b"f"]), None),
        c(b"\\d+x", None, Some((b"x", 1, None))),
        c(b"[a-z]+", None, None),
        // Caseless ASCII expands to the case variants.
        c(b"(?i)ab", Some(&[b"AB", b"Ab", b"aB", b"ab"]), None),
        c(
            b"(?i:a)bc",
            Some(&[b"Abc", b"abc"]),
            Some((b"bc", 1, Some(1))),
        ),
        // UTF multi-byte literals stay whole.
        c(
            "\u{1F600}abc".as_bytes(),
            Some(&[b"\xf0\x9f\x98\x80abc"]),
            Some((b"\xf0\x9f\x98\x80abc", 0, Some(0))),
        )
        .o(UTF),
        c(
            "é+".as_bytes(),
            Some(&[b"\xc3\xa9"]),
            Some((b"\xc3\xa9", 0, Some(0))),
        )
        .o(UTF),
        c(
            b"(?i)\\x{e9}",
            Some(&[b"\xc3\x89", b"\xc3\xa9"]),
            Some((b"\xc3", 0, Some(0))),
        )
        .o(UTF),
        c(b"\\x{e9}x", Some(&[b"\xe9x"]), Some((b"\xe9x", 0, Some(0)))),
        c(
            b"a.bc",
            Some(&[b"a"]),
            Some((b"bc", 2, Some(5))), // `.` is one to four code units
        )
        .o(UTF),
        // UTF caseless: k also matches U+212A KELVIN SIGN, but not under
        // CASELESS_RESTRICT; Turkish casing pairs i with U+0130.
        c(b"(?i)k", Some(&[b"K", b"k", b"\xe2\x84\xaa"]), None).o(UTF),
        c(b"(?i)k", Some(&[b"K", b"k"]), None)
            .o(UTF)
            .x(EXTRA_CASELESS_RESTRICT),
        c(b"(?i)k", Some(&[b"K", b"k"]), None),
        c(b"(?i)i", Some(&[b"i", b"\xc4\xb0"]), None)
            .o(UTF)
            .x(EXTRA_TURKISH_CASING),
        c(b"(?i)I", Some(&[b"I", b"\xc4\xb1"]), None)
            .o(UTF)
            .x(EXTRA_TURKISH_CASING),
        c(b"(?i)i", Some(&[b"I", b"i"]), None).o(UTF),
    ];
    let mut failures = Vec::new();
    for case in &cases {
        let options = CompileOptions {
            extra_options: case.extra,
            ..CompileOptions::with_options(case.options)
        };
        let got = facts(case.pattern, &options);
        let want = Literals {
            prefixes: case.prefixes.map(|p| p.iter().map(|b| lit(b)).collect()),
            // A UTF `.` (the table's only dot) keeps only a fixed distance.
            required: case.required.map(|(b, min, max)| Required {
                bytes: lit(b),
                min,
                max,
                max_unchecked: max.filter(|&m| {
                    m == min || case.options & UTF == 0 || !case.pattern.contains(&b'.')
                }),
            }),
            behind: case.behind.map(lit),
        };
        if got != want {
            failures.push(format!(
                "/{}/ {:#x} {:#x}: got {got:?}, want {want:?}",
                String::from_utf8_lossy(case.pattern),
                case.options,
                case.extra,
            ));
        }
    }
    for f in &failures {
        println!("{f}");
    }
    assert!(failures.is_empty(), "{} failures", failures.len());
}

// A caseless word expands while the set stays within the bound, then is
// cut before the next character.
#[test]
fn caseless_expansion_is_cut_at_the_bound() {
    // Without UTF each letter has two cases: 2^6 = 64 prefixes of six.
    let got = facts(b"(?i)sherlock", &CompileOptions::default());
    let p = got.prefixes.unwrap();
    assert_eq!(p.len(), 64);
    assert!(p.iter().all(|b| b.len() == 6));
    assert!(has(&p, b"SherLo"));
    // In UTF mode s also matches U+017F: 3 * 2^4 = 48 of five, and a sixth
    // letter would make 96.
    let got = facts(b"(?i)sherlock", &CompileOptions::with_options(UTF));
    let p = got.prefixes.unwrap();
    assert_eq!(p.len(), 48);
    assert!(has(&p, "\u{17F}HERL".as_bytes()));
    assert!(p.iter().all(|b| b.len() <= MAX_LEN));
}

// Long literals are cut at the length bound; the required literal is the
// longest window.
#[test]
fn length_bounds() {
    let long = [b'x'; 200];
    let got = facts(&long, &CompileOptions::default());
    assert_eq!(got.prefixes, Some(vec![lit(&[b'x'; MAX_LEN])]));
    let r = got.required.unwrap();
    assert_eq!(r.bytes.len(), MAX_LEN);
    assert_eq!((r.min, r.max), (0, Some(0)));
    // Too many alternatives with distinct first characters.
    let many: Vec<u8> = (0..100)
        .flat_map(|i| format!("\\x{{{:02x}}}z|", 0x80 + i).into_bytes())
        .chain(*b"q")
        .collect();
    let got = facts(&many, &CompileOptions::default());
    assert_eq!(got.prefixes, None);
    // Many alternatives sharing a few first characters are cut to them.
    let words: Vec<u8> = (0..1000)
        .flat_map(|i| format!("{}word{i}|", ["a", "b", "c"][i % 3]).into_bytes())
        .chain(*b"cat")
        .collect();
    let got = facts(&words, &CompileOptions::default());
    let p = got.prefixes.unwrap();
    assert!(p.len() <= MAX_PREFIXES);
    assert!(p.iter().all(|b| b"abc".contains(&b.as_bytes()[0])));
}

// Negative: with start-of-match optimization off the facts are empty, as
// the study's are.
#[test]
fn no_start_optimize_gives_empty_facts() {
    let full = facts(b"foobar", &CompileOptions::default());
    assert!(full.prefixes.is_some() && full.required.is_some());
    let empty = Literals::default();
    assert_eq!(
        facts(b"foobar", &CompileOptions::with_options(NO_START_OPTIMIZE)),
        empty
    );
    assert_eq!(
        facts(b"(*NO_START_OPT)foobar", &CompileOptions::default()),
        empty
    );
    let co = CompileOptions {
        optimization_flags: OPTIMIZATION_ALL & !OPTIM_START_OPTIMIZE,
        ..CompileOptions::default()
    };
    assert_eq!(facts(b"foobar", &co), empty);
}

/// The IR after auto-possessification, as the compile pipeline builds it.
fn lowered(pattern: &[u8], options: &CompileOptions) -> ir::Ir {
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
    cg_pcre2::analysis::possess::run(&mut ir, options).unwrap();
    ir
}

// Negative: a pattern near `max_pattern_length` with thousands of
// alternatives finishes within the work bound and gives no facts; a small
// bound stops the analysis with no facts.
#[test]
fn work_is_bounded() {
    const MAX_LEN: usize = 100_000;
    let mut pattern = Vec::new();
    let mut i = 0usize;
    loop {
        let alt = format!("\\x{{{:02x}}}word{i}|", 0x80 + i % 128).into_bytes();
        if pattern.len() + alt.len() + 1 > MAX_LEN {
            break;
        }
        pattern.extend_from_slice(&alt);
        i += 1;
    }
    pattern.push(b'z');
    assert!(i > 5000, "{i} alternatives");
    let co = CompileOptions {
        max_pattern_length: MAX_LEN,
        ..CompileOptions::default()
    };
    assert_eq!(facts(&pattern, &co), Literals::default());
    let ir = lowered(&pattern, &co);
    let a = literals::analyze(&ir, &co, WORK_LIMIT);
    assert_eq!(a.literals, Literals::default());
    assert!(a.steps <= WORK_LIMIT, "{} steps", a.steps);
    println!(
        "{i} alternatives, {} nodes: {} steps",
        ir.nodes.len(),
        a.steps
    );

    // Nested repeats and long caseless runs stay cheap.
    for p in [
        &b"(?:(?:a|b|c|)(?:d|)){1000}x"[..],
        b"((((a|)*){1000}){1000})b",
        &[&b"(?i)"[..], &[b'q'; 50_000][..]].concat(),
    ] {
        let ir = lowered(p, &CompileOptions::default());
        let a = literals::analyze(&ir, &CompileOptions::default(), WORK_LIMIT);
        assert!(
            a.steps < 10 * ir.nodes.len() as u64 + 2000,
            "{} steps",
            a.steps
        );
    }

    // Over the bound: no facts, and the counter stops at the bound.
    let ir = lowered(b"foo|bar|bazooka", &CompileOptions::default());
    let full = literals::analyze(&ir, &CompileOptions::default(), WORK_LIMIT);
    assert!(full.literals.prefixes.is_some());
    for limit in [0, 1, 5, full.steps - 1] {
        let a = literals::analyze(&ir, &CompileOptions::default(), limit);
        assert_eq!(a.literals, Literals::default(), "limit {limit}");
        assert!(a.steps <= limit);
    }
    let a = literals::analyze(&ir, &CompileOptions::default(), full.steps);
    assert_eq!(a, full);
}

// ---- Soundness against upstream's tests ----

#[derive(Default, Debug)]
struct Counts {
    patterns: usize,
    with_prefixes: usize,
    with_required: usize,
    matches: usize,
    prefix_checks: usize,
    required_checks: usize,
    behind_checks: usize,
}

/// Whether the match `subject[start..end]` agrees with `facts`.
fn check(facts: &Literals, subject: &[u8], start: usize, end: usize, counts: &mut Counts) -> bool {
    let Some(m) = subject.get(start..end) else {
        // The match end is before its start only with \K, which has no
        // facts.
        return facts == &Literals::default();
    };
    if let Some(p) = &facts.prefixes {
        counts.prefix_checks += 1;
        if !p.iter().any(|p| m.starts_with(p.as_bytes())) {
            return false;
        }
    }
    if let Some(b) = &facts.behind {
        counts.behind_checks += 1;
        if !subject[..start].ends_with(b.as_bytes()) {
            return false;
        }
    }
    if let Some(r) = &facts.required {
        counts.required_checks += 1;
        let last = end.saturating_sub(r.bytes.len());
        let hi = r.max.map_or(last, |max| last.min(start + max));
        let found = (start + r.min..=hi)
            .any(|pos| subject.get(pos..pos + r.bytes.len()) == Some(r.bytes.as_bytes()));
        if !found {
            return false;
        }
    }
    true
}

fn soundness(file: u32, counts: &mut Counts, failures: &mut Vec<String>) {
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
        let Ok(re) = Regex::new(pattern, &co) else {
            continue;
        };
        counts.patterns += 1;
        let facts = re.literals();
        counts.with_prefixes += usize::from(facts.prefixes.is_some());
        counts.with_required += usize::from(facts.required.is_some());
        let utf = re.info().all_options & UTF != 0;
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
                let mut ov = [0usize; 2];
                let mut st = MatchState::new();
                let Ok(out) = re.match_at(&subject, start, &mo, &mut st, &mut ov) else {
                    continue;
                };
                if out.status != MatchStatus::Matched {
                    continue;
                }
                counts.matches += 1;
                if !check(&facts, &subject, ov[0], ov[1], counts) {
                    failures.push(format!(
                        "testinput{file}:{} /{}/ subject line {} {:?} match {}..{}: {facts:?}",
                        block.line,
                        String::from_utf8_lossy(pattern),
                        s.line,
                        String::from_utf8_lossy(&subject),
                        ov[0],
                        ov[1],
                    ));
                }
            }
        }
    }
}

#[test]
fn facts_hold_for_every_match_of_upstream_tests() {
    let mut failures = Vec::new();
    let mut behind = 0;
    for file in [1, 2, 4, 5] {
        let mut counts = Counts::default();
        soundness(file, &mut counts, &mut failures);
        println!("testinput{file}: {counts:?}");
        assert!(counts.prefix_checks > 100, "testinput{file}: {counts:?}");
        assert!(counts.required_checks > 100, "testinput{file}: {counts:?}");
        behind += counts.behind_checks;
    }
    assert!(behind > 10, "{behind} matches after a leading lookbehind");
    for f in failures.iter().take(50) {
        println!("{f}");
    }
    assert!(failures.is_empty(), "{} failures", failures.len());
}

/// A literal's `Debug` is `b"..."` with its code units as `escape_ascii`
/// prints them.
#[test]
fn literal_debug_escapes_as_escape_ascii() {
    for b in 0..=u8::MAX {
        assert_eq!(
            format!("{:?}", lit(&[b])),
            format!("b\"{}\"", [b].escape_ascii())
        );
    }
    let all: Vec<u8> = (0..16).map(|k| k * 17).collect();
    assert_eq!(
        format!("{:?}", lit(&all)),
        format!("b\"{}\"", all.escape_ascii())
    );
    assert_eq!(format!("{:?}", lit(b"")), "b\"\"");
}
