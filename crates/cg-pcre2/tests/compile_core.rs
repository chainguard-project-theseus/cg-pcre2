//! The VM compiler core (#26): patterns compiled end to end through
//! `Regex::new` and matched through `Regex::match_at`, with the expected
//! ovectors; every compiled program verifies; and the compile-side limits
//! and errors.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic)]

use cg_pcre2::codes;
use cg_pcre2::compile::{self, Settings};
use cg_pcre2::options::{
    ANCHORED, CASELESS, DOLLAR_ENDONLY, DOTALL, EXTRA_BAD_ESCAPE_IS_LITERAL, MATCH_INVALID_UTF,
    MULTILINE, NEVER_BACKSLASH_C, NO_AUTO_CAPTURE, RecursionGuard, UCP, UNGREEDY, UNSET, UTF,
};
use cg_pcre2::{CompileError, CompileOptions, MatchOptions, MatchState, MatchStatus, Regex};
use cg_pcre2_syntax::ir::{self, LowerOptions};
use cg_pcre2_syntax::parse::{self, ParseOptions};

type Ovector = Vec<Option<(usize, usize)>>;

fn compile(pattern: &[u8], options: u32) -> Regex {
    match Regex::new(pattern, &CompileOptions::with_options(options)) {
        Ok(re) => re,
        Err(e) => panic!("{:?}: {e:?}", String::from_utf8_lossy(pattern)),
    }
}

/// Matches `subject` from 0: the ovector pairs up to the highest set group,
/// or `None` for no match.
fn run(re: &Regex, subject: &[u8]) -> Option<Ovector> {
    let pairs = usize::try_from(re.capture_count()).unwrap_or_else(|_| panic!()) + 1;
    let mut ov = vec![UNSET; 2 * pairs];
    let mut st = MatchState::new();
    let out = match re.match_at(subject, 0, &MatchOptions::default(), &mut st, &mut ov) {
        Ok(out) => out,
        Err(e) => panic!("match {:?}: {e:?}", String::from_utf8_lossy(subject)),
    };
    match out.status {
        MatchStatus::NoMatch => None,
        MatchStatus::Matched => {
            let n = usize::try_from(out.captures).unwrap_or_else(|_| panic!());
            Some(
                ov.chunks(2)
                    .take(n)
                    .map(|p| (p[0] != UNSET).then_some((p[0], p[1])))
                    .collect(),
            )
        }
        MatchStatus::Partial => panic!("partial"),
    }
}

/// The pattern table: (pattern, options, subject, expected ovector).
#[allow(clippy::type_complexity)]
const CASES: &[(&str, u32, &str, Option<&[Option<(usize, usize)>]>)] = &[
    // Literals and runs.
    ("abc", 0, "xxabcx", Some(&[Some((2, 5))])),
    ("abc", 0, "abx", None),
    ("", 0, "abc", Some(&[Some((0, 0))])),
    ("x.z", 0, "abc\nxyz\n", Some(&[Some((4, 7))])),
    // Dot and newlines.
    ("a.c", 0, "a\nc", None),
    ("a.c", DOTALL, "a\nc", Some(&[Some((0, 3))])),
    ("(?s)a.c", 0, "a\nc", Some(&[Some((0, 3))])),
    ("a\\Nc", DOTALL, "a\nc", None),
    // Anchors.
    ("^abc$", 0, "abc", Some(&[Some((0, 3))])),
    ("^abc$", 0, "abc\n", Some(&[Some((0, 3))])),
    ("^abc$", DOLLAR_ENDONLY, "abc\n", None),
    ("^b", 0, "a\nb", None),
    ("^b", MULTILINE, "a\nb", Some(&[Some((2, 3))])),
    ("a$", MULTILINE, "a\nb", Some(&[Some((0, 1))])),
    ("\\Aa", 0, "ba", None),
    ("a\\z", 0, "a\n", None),
    ("a\\Z", 0, "a\n", Some(&[Some((0, 1))])),
    ("\\bfoo\\b", 0, "a foo b", Some(&[Some((2, 5))])),
    ("\\Boo", 0, "foo", Some(&[Some((1, 3))])),
    ("\\Gab", 0, "xab", None),
    // Alternation.
    ("a|b|c", 0, "zzc", Some(&[Some((2, 3))])),
    ("ab|a", 0, "ab", Some(&[Some((0, 2))])),
    ("a|ab", 0, "ab", Some(&[Some((0, 1))])),
    ("x(?:a|b|)y", 0, "xy", Some(&[Some((0, 2))])),
    // Captures.
    ("(a)(b)?", 0, "ac", Some(&[Some((0, 1)), Some((0, 1))])),
    ("(a)?(b)", 0, "b", Some(&[Some((0, 1)), None, Some((0, 1))])),
    (
        "(a|ab)(c|bcd)(d*)",
        0,
        "abcd",
        Some(&[Some((0, 4)), Some((0, 1)), Some((1, 4)), Some((4, 4))]),
    ),
    ("(a)|b", NO_AUTO_CAPTURE, "a", Some(&[Some((0, 1))])),
    (
        "(?<n>a)(?<m>b)",
        0,
        "ab",
        Some(&[Some((0, 2)), Some((0, 1)), Some((1, 2))]),
    ),
    // A group is set when it closes: the last iteration's value.
    ("(a|b)*", 0, "abab", Some(&[Some((0, 4)), Some((3, 4))])),
    ("(a)*", 0, "b", Some(&[Some((0, 0))])),
    // Quantifiers.
    ("a*", 0, "aaa", Some(&[Some((0, 3))])),
    ("a*?", 0, "aaa", Some(&[Some((0, 0))])),
    ("a+", 0, "baaa", Some(&[Some((1, 4))])),
    ("a+?", 0, "aaa", Some(&[Some((0, 1))])),
    ("a?b", 0, "ab", Some(&[Some((0, 2))])),
    ("a??b", 0, "ab", Some(&[Some((0, 2))])),
    ("a??", 0, "a", Some(&[Some((0, 0))])),
    ("a{2}", 0, "aaaa", Some(&[Some((0, 2))])),
    ("a{2,3}", 0, "aaaa", Some(&[Some((0, 3))])),
    ("a{2,3}?", 0, "aaaa", Some(&[Some((0, 2))])),
    ("a{2,}", 0, "aaaaa", Some(&[Some((0, 5))])),
    ("a{2,}?", 0, "aaaaa", Some(&[Some((0, 2))])),
    ("a{0,2}b", 0, "aaab", Some(&[Some((1, 4))])),
    ("a{3}", 0, "aa", None),
    ("a{,2}", 0, "aaa", Some(&[Some((0, 2))])),
    ("xa{0}y", 0, "xy", Some(&[Some((0, 2))])),
    ("(a|ab){2}c", 0, "abac", Some(&[Some((0, 4)), Some((2, 3))])),
    ("(?:ab){2,}?c", 0, "ababababc", Some(&[Some((0, 9))])),
    ("a*", UNGREEDY, "aaa", Some(&[Some((0, 0))])),
    ("a*?", UNGREEDY, "aaa", Some(&[Some((0, 3))])),
    // Possessive: no backtracking into the loop.
    ("a++b", 0, "aaab", Some(&[Some((0, 4))])),
    ("a++a", 0, "aaa", None),
    ("a*+a", 0, "aaa", None),
    ("a?+a", 0, "a", None),
    ("a{1,2}+a", 0, "aa", None),
    ("(?:a|ab)++c", 0, "abc", None),
    ("(?:ab|a)++c", 0, "abc", Some(&[Some((0, 3))])),
    // Empty iterations of unbounded loops stop the loop.
    ("(a|)*b", 0, "aab", Some(&[Some((0, 3)), Some((2, 2))])),
    ("(a?)+b", 0, "aab", Some(&[Some((0, 3)), Some((2, 2))])),
    ("(?:a?)*?b", 0, "aab", Some(&[Some((0, 3))])),
    ("(a|){3,}b", 0, "ab", Some(&[Some((0, 2)), Some((1, 1))])),
    ("(a?){2,}", 0, "", Some(&[Some((0, 0)), Some((0, 0))])),
    ("(?:){5,}x", 0, "x", Some(&[Some((0, 1))])),
    // Nested loops.
    ("(a+)+b", 0, "aaab", Some(&[Some((0, 4)), Some((0, 3))])),
    (
        "((a{2}){2}){2}",
        0,
        "aaaaaaaaa",
        Some(&[Some((0, 8)), Some((4, 8)), Some((6, 8))]),
    ),
    // Classes and types.
    ("[a-c]+", 0, "xxbcay", Some(&[Some((2, 5))])),
    ("[^a-c]+", 0, "abxyc", Some(&[Some((2, 4))])),
    ("\\d+", 0, "ab123c", Some(&[Some((2, 5))])),
    ("\\D\\S\\W", 0, "1a b!", Some(&[Some((2, 5))])),
    ("\\w+\\s\\w+", 0, "hi there!", Some(&[Some((0, 8))])),
    ("[[:digit:]x]+", 0, "ab1x2", Some(&[Some((2, 5))])),
    ("\\h\\v", 0, "a\t\nb", Some(&[Some((1, 3))])),
    ("\\H\\V", 0, "\t\nab", Some(&[Some((1, 3))])),
    ("a\\Rb", 0, "a\r\nb", Some(&[Some((0, 4))])),
    // Caseless.
    ("abc", CASELESS, "xAbC", Some(&[Some((1, 4))])),
    ("(?i)a[b-c]", 0, "AC", Some(&[Some((0, 2))])),
    ("a(?i)b|c", 0, "C", Some(&[Some((0, 1))])),
    ("a(?i:b)c", 0, "aBC", None),
    // \K.
    ("b\\Ka", 0, "ba", Some(&[Some((1, 2))])),
    // UTF.
    ("\\x{e9}+", UTF, "x\u{e9}\u{e9}", Some(&[Some((1, 5))])),
    ("a.b", UTF, "a\u{20ac}b", Some(&[Some((0, 5))])),
    (
        "[\\x{100}-\\x{200}]",
        UTF,
        "a\u{150}",
        Some(&[Some((1, 3))]),
    ),
    ("[^a]", UTF, "a\u{150}", Some(&[Some((1, 3))])),
    (
        "\u{20ac}\u{20ac}",
        UTF,
        "\u{20ac}\u{20ac}",
        Some(&[Some((0, 6))]),
    ),
    ("(*UTF)\\x{20ac}", 0, "\u{20ac}", Some(&[Some((0, 3))])),
    ("a\\Cb", 0, "axb", Some(&[Some((0, 3))])),
    ("\\p{Lu}+", UTF, "ab\u{c9}C", Some(&[Some((2, 5))])),
    ("[\\p{Nd}x]+", UTF, "ab1x\u{663}", Some(&[Some((2, 6))])),
    ("\\X", UTF, "e\u{301}x", Some(&[Some((0, 3))])),
    // A folded class with property tests that holds every character but
    // 0x80 to 0xff is no `.` (`allany_upto` reads all four bitmap words).
    (
        "(?i)[\\p{Nd}\\x00-\\x7f\\x{100}-\\x{10ffff}]",
        UTF,
        "\u{e9}",
        None,
    ),
    ("\\bx\\b", UCP | UTF, "\u{e9}x", None),
];

#[test]
fn pattern_table() {
    let mut failures = Vec::new();
    for &(pattern, options, subject, want) in CASES {
        let re = compile(pattern.as_bytes(), options);
        let got = run(&re, subject.as_bytes());
        let want: Option<Ovector> = want.map(<[_]>::to_vec);
        if got != want {
            failures.push(format!(
                "/{pattern}/ {options:#x} on {subject:?}: got {got:?}, want {want:?}"
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// Parses and lowers `pattern` with the given options.
fn lower(pattern: &[u8], options: u32) -> ir::Ir {
    let popts = ParseOptions {
        options,
        ..ParseOptions::default()
    };
    let ast = parse::parse(pattern, &popts).unwrap_or_else(|e| panic!("parse: {e:?}"));
    ir::lower(&ast, &LowerOptions::new(pattern)).unwrap_or_else(|e| panic!("lower: {e:?}"))
}

/// The program `compile::compile` builds for `pattern`.
fn program(pattern: &[u8], options: u32) -> cg_pcre2::vm::Program<u8> {
    compile::compile(&lower(pattern, options), &Settings::default())
        .unwrap_or_else(|e| panic!("compile {:?}: {e:?}", String::from_utf8_lossy(pattern)))
}

// Every program in the table, and some extra shapes, passes the verifier
// (the pipeline also debug-asserts it).
#[test]
fn every_program_verifies() {
    let extra: &[(&str, u32)] = &[
        ("((a|b)*?c|d+?|(e{2,5})+){3,}+", 0),
        ("(?:(?:(?:a?){2,}){0,3}|x)*", 0),
        ("a|", 0),
        ("|", 0),
        ("()", 0),
        ("(|a)*+", 0),
    ];
    let table = CASES.iter().map(|&(p, o, _, _)| (p, o));
    for (pattern, options) in table.chain(extra.iter().copied()) {
        let prog = program(pattern.as_bytes(), options);
        if let Err(e) = cg_pcre2::vm::verify(prog) {
            panic!("/{pattern}/ does not verify: {e:?}");
        }
    }
}

// Counted repeats are loops on a register: the program grows with the
// pattern, not with the counts or the nesting of counted groups.
#[test]
fn counted_repeats_do_not_copy_the_body() {
    let small = program(b"a{2,3}", 0).insts.len();
    assert_eq!(program(b"a{1000,65535}", 0).insts.len(), small);
    assert_eq!(
        program(b"a{65535}", 0).insts.len(),
        program(b"a{2}", 0).insts.len()
    );
    let nested = program(b"(?:(?:(?:(?:a{2,}){2,}){2,}){2,}){2,}", 0);
    assert!(nested.insts.len() < 60, "{}", nested.insts.len());
    let re = compile(b"^(?:(?:a{2,}){2,}){2,}$", 0);
    assert_eq!(run(&re, &[b'a'; 8]), Some(vec![Some((0, 8))]));
    assert_eq!(run(&re, &[b'a'; 7]), None);
    let re = compile(b"^(?:a{1000}){3}$", 0);
    assert_eq!(run(&re, &[b'a'; 3000]), Some(vec![Some((0, 3000))]));
    assert_eq!(run(&re, &[b'a'; 2999]), None);
}

#[test]
fn info_basics() {
    let re = compile(b"(*LIMIT_MATCH=10)(?<b>x)(?<a>y)(z)", CASELESS);
    let info = re.info();
    assert_eq!(info.capture_count, 3);
    assert_eq!(info.name_count, 2);
    assert_eq!(info.name_entry_size, 4);
    assert_eq!(re.name_table(), b"\x00\x02a\0\x00\x01b\0");
    assert_eq!(info.arg_options, CASELESS);
    assert_eq!(info.all_options, CASELESS);
    assert_eq!(info.match_limit, Some(10));
    assert_eq!((info.newline, info.bsr), (2, 1));
    assert!(info.size > 0);
    let re = compile(b"(*UTF)(*CRLF)(*BSR_ANYCRLF)ab\\r", 0);
    let info = re.info();
    assert_eq!(info.all_options & UTF, UTF);
    assert_eq!((info.newline, info.bsr), (3, 2));
    assert!(!info.has_backslash_c && info.has_cr_or_lf);
    assert!(compile(b"a\\Cb", 0).info().has_backslash_c);
    assert!(!info.no_jit && !compile(b"abc", 0).info().no_jit);
    assert!(compile(b"(*NO_JIT)abc", 0).info().no_jit);
    assert!(compile(b"(*UTF)(*NO_JIT)(a|b)+", 0).info().no_jit);
}

// ABI-031: in UTF mode `\C` is error 185 at the offset after it, set by
// PCRE2_UTF or (*UTF), in a lookbehind too; a caller's
// PCRE2_NEVER_BACKSLASH_C keeps its own error 183. A `C` that is not the
// escape still compiles, and outside UTF mode `\C` is one code unit.
#[test]
fn backslash_c_is_refused_in_utf_mode() {
    let err = |p: &[u8], o| Regex::new(p, &CompileOptions::with_options(o)).unwrap_err();
    let refused = |offset| CompileError {
        code: codes::ERROR_BACKSLASH_C_LIBRARY_DISABLED,
        offset,
    };
    assert_eq!(err(b"a\\Cb", UTF), refused(3));
    assert_eq!(err(b"\\C", UTF), refused(2));
    assert_eq!(err(b"a\\C+b", UTF), refused(3));
    assert_eq!(err(b"(*UTF)a\\Cb", 0), refused(9));
    assert_eq!(err(b"(?<=ab\\Cde)X", UTF), refused(8));
    // PCRE2_MATCH_INVALID_UTF implies UTF.
    assert_eq!(err(b"a\\Cb", MATCH_INVALID_UTF), refused(3));
    // Under PCRE2_EXTRA_BAD_ESCAPE_IS_LITERAL the refused `\C` is the
    // literal `C`, as libpcre2's own refusals (183, 185) are.
    for o in [UTF, MATCH_INVALID_UTF] {
        let literal = |p: &[u8]| {
            Regex::new(
                p,
                &CompileOptions {
                    extra_options: EXTRA_BAD_ESCAPE_IS_LITERAL,
                    ..CompileOptions::with_options(o)
                },
            )
            .unwrap()
        };
        let re = literal(b"a\\Cb");
        assert_eq!(run(&re, b"aCb"), Some(vec![Some((0, 3))]));
        assert_eq!(run(&re, b"axb"), None);
        // In a lookbehind too, where libpcre2 refuses the `\C` (136).
        let re = literal(b"(?<=\\C)X");
        assert_eq!(run(&re, b"CX"), Some(vec![Some((1, 2))]));
        assert_eq!(run(&re, b"xX"), None);
    }
    for o in [UTF | NEVER_BACKSLASH_C, NEVER_BACKSLASH_C] {
        assert_eq!(
            err(b"a\\Cb", o).code,
            codes::ERROR_BACKSLASH_C_CALLER_DISABLED
        );
    }
    // In a class `\C` is error 107 in either mode, as upstream.
    for o in [0, UTF] {
        assert_eq!(
            err(b"a[\\C]b", o).code,
            codes::ERROR_ESCAPE_INVALID_IN_CLASS
        );
    }
    // Not the escape: an escaped backslash, a quoted run.
    for (p, subject) in [(&b"a\\\\Cb"[..], &b"a\\Cb"[..]), (b"a\\Q\\C\\Eb", b"a\\Cb")] {
        let re = compile(p, UTF);
        assert_eq!(
            run(&re, subject),
            Some(vec![Some((0, subject.len()))]),
            "{p:?}"
        );
    }
    // Outside UTF mode `\C` takes one code unit, at or above 0x80 too.
    let re = compile(b"a\\Cb", 0);
    assert_eq!(run(&re, b"axb"), Some(vec![Some((0, 3))]));
    assert_eq!(run(&re, b"a\xc3b"), Some(vec![Some((0, 3))]));
    assert_eq!(run(&re, b"a\xc3\xa9b"), None);
    let re = compile(b"(\\C)(\\C)", 0);
    assert_eq!(
        run(&re, b"\xc3\xa9"),
        Some(vec![Some((0, 2)), Some((0, 1)), Some((1, 2))])
    );
}

// Under PCRE2_ANCHORED, an option setting with one of the letters a or r
// and a subroutine call in a lookbehind compile and run as without the
// option. libpcre2 10.49 refuses them, with its internal error 190 at the
// top level and 125 in a group (#724, #1139; fuzz/diff/known.c).
#[test]
fn anchored_option_letters_with_a_call_in_a_lookbehind() {
    for p in [
        &b"(?a)(?<=(?1))(x)"[..],
        b"(?aS)(?<=(?1))(x)",
        b"(?r)(?<=(?1))(x)",
        b"(?a:(?<=(?1)))(x)",
        b"(?a)(?<!(?1))(x)",
        b"(?a)(?<=(?&n))(?<n>x)",
        b"(?<=(?1))(?a)(x)",
    ] {
        compile(p, ANCHORED);
    }
    let re = compile(b"(?a)x(?<=(?1))(x)", ANCHORED);
    assert_eq!(run(&re, b"xx"), Some(vec![Some((0, 2)), Some((1, 2))]));
    assert_eq!(run(&re, b"yx"), None);
    assert_eq!(run(&re, b"xy"), None);
}

// (*NOTEMPTY) reaches the driver.
#[test]
fn pattern_notempty() {
    let re = compile(b"(*NOTEMPTY)a*", 0);
    assert_eq!(run(&re, b"bab"), Some(vec![Some((1, 2))]));
}

// Negative: a pattern whose compiled size exceeds max_pattern_compiled_length
// is refused with error 201 at offset 0; the limit is inclusive.
#[test]
fn compiled_length_limit() {
    let size = compile(b"(a|b)+c", 0).info().size;
    let limited = |limit| CompileOptions {
        max_pattern_compiled_length: limit,
        ..CompileOptions::default()
    };
    assert!(Regex::new(b"(a|b)+c", &limited(size)).is_ok());
    assert_eq!(
        Regex::new(b"(a|b)+c", &limited(size - 1)).unwrap_err(),
        CompileError {
            code: codes::ERROR_PATTERN_COMPILED_SIZE_TOO_BIG,
            offset: 0
        }
    );
    assert_eq!(
        Regex::new(b"", &limited(0)).unwrap_err().code,
        codes::ERROR_PATTERN_COMPILED_SIZE_TOO_BIG
    );
    // Syntax errors win: the size is only known after compiling.
    assert_eq!(
        Regex::new(b"a(", &limited(0)).unwrap_err().code,
        codes::ERROR_MISSING_CLOSING_PARENTHESIS
    );
}

// Negative: an invalid UTF-8 pattern returns upstream's UTF8_ERRn code and
// the offset of the bad sequence, with PCRE2_UTF or (*UTF).
#[test]
fn invalid_utf_pattern() {
    let err = |p: &[u8], o| Regex::new(p, &CompileOptions::with_options(o)).unwrap_err();
    assert_eq!(
        err(b"ab\xffc", UTF),
        CompileError {
            code: codes::ERROR_UTF8_ERR21,
            offset: 2
        }
    );
    assert_eq!(
        err(b"abc\xc3", UTF),
        CompileError {
            code: codes::ERROR_UTF8_ERR1,
            offset: 3
        }
    );
    assert_eq!(
        err(b"(*UTF)a\xc3\x28", 0),
        CompileError {
            code: codes::ERROR_UTF8_ERR6,
            offset: 7
        }
    );
    // Without UTF the same bytes are characters.
    let re = compile(b"ab\xffc", 0);
    assert_eq!(run(&re, b"xab\xffc"), Some(vec![Some((1, 5))]));
}

// Negative: the compile recursion guard is asked with each group's depth;
// a `true` answer is error 133 at offset 0.
#[test]
fn recursion_guard() {
    let guarded = |max: u32| CompileOptions {
        recursion_guard: Some(RecursionGuard::new(move |depth| depth > max)),
        ..CompileOptions::default()
    };
    assert!(Regex::new(b"((a))", &guarded(2)).is_ok());
    assert_eq!(
        Regex::new(b"((a))", &guarded(1)).unwrap_err(),
        CompileError {
            code: codes::ERROR_PARENTHESES_STACK_CHECK,
            offset: 0
        }
    );
    assert!(Regex::new(b"(a)(b)(?:c)", &guarded(1)).is_ok());
    assert_eq!(
        Regex::new(b"a", &guarded(0)).map(|_| ()),
        Ok(()),
        "depth 0 is the whole pattern"
    );
    let never = CompileOptions {
        recursion_guard: Some(RecursionGuard::new(|_| true)),
        ..CompileOptions::default()
    };
    assert_eq!(
        Regex::new(b"a", &never).unwrap_err().code,
        codes::ERROR_PARENTHESES_STACK_CHECK
    );
}

// Negative: an error libpcre2 10.49 finds in its compile pass comes after
// the guard calls for the pattern and the groups compiled before it, so a
// refusal among them is error 133 (#1757); an error of its parse pass or
// lookbehind check comes before any call. Each row: the pattern, whether
// the guard refuses only `depth == limit` (else `depth >= limit`), the
// limit, and libpcre2 10.49's code and offset.
#[test]
fn recursion_guard_before_compile_pass_errors() {
    let rows: &[(&str, bool, u32, i32, usize)] = &[
        // The issue's table.
        (r"\8", false, 0, 133, 0),
        (r"\8", false, 1, 115, 2),
        (r"(?<=a\Kb)c", false, 0, 133, 0),
        (r"(?<=a\Kb)c", false, 1, 133, 0),
        (r"(?<=a\Kb)c", false, 2, 199, 10),
        (r"(a)\3", false, 1, 133, 0),
        (r"(a)\3", false, 2, 115, 5),
        (r"(?:(a)|\2)", false, 2, 133, 0),
        (r"(?:(a)|\2)", false, 3, 115, 9),
        (r"(?<=(?<=a\Kb))c", false, 2, 133, 0),
        (r"(a)(?3)", false, 1, 133, 0),
        (r"(a)(?3)", false, 2, 115, 6),
        (r"(?&n)", false, 0, 133, 0),
        (r"(?&n)", false, 1, 115, 3),
        (r"(?(1)a|b)", false, 0, 133, 0),
        (r"(?(1)a|b)", false, 1, 115, 2),
        (r"abc", false, 0, 133, 0),
        // `(?(Rdigits)` too big, a scan-substring list, a forward relative
        // reference: compile-pass errors at their place.
        (r"(a)(?(R99999)a)", false, 1, 133, 0),
        (r"(a)(?(R99999)a)", false, 2, 161, 11),
        (r"(a)(*scs:(3)b)", false, 1, 133, 0),
        (r"(a)(*scs:(3)b)", false, 2, 115, 10),
        (r"(a)\g{+1}", false, 1, 133, 0),
        (r"(a)\g{+1}", false, 2, 115, 9),
        // The real compile pass: after every group.
        (r"(a)(?(1)a|b|c)", false, 1, 133, 0),
        (r"(a)(?(1)a|b|c)", false, 2, 127, 3),
        (r"(a)(?(DEFINE)a|b)", false, 1, 133, 0),
        (r"(a)(?(DEFINE)a|b)", false, 2, 154, 6),
        (r"(a)(?(1)a|b|(c))", false, 2, 133, 0),
        (r"(a)(?(DEFINE)a|(b))", false, 2, 133, 0),
        // Groups after the error, or a condition's own group, are not
        // reached; an assertion condition's group is, before its assertion.
        (r"\9(a)", true, 1, 115, 2),
        (r"(a)\4((b))", true, 2, 115, 5),
        (r"(?<=a\Kb)c((x))", true, 2, 199, 15),
        (r"(a(?(5)b))(c)", true, 2, 115, 4),
        (r"(?(5)(b))(c)", true, 1, 115, 2),
        (r"(a)(?(?<=x\K)b)", true, 2, 133, 0),
        (r"(?(?=(a)\9)b)", true, 3, 133, 0),
        // A scan-substring group is compiled before its list is checked.
        (r"(*scs:(3)b)", true, 1, 133, 0),
        // `(?!)` with no quantifier is `(*FAIL)` upstream, no group; with
        // one it is a group.
        (r"(?!)\8", true, 1, 115, 6),
        (r"(*nla:)\8", true, 1, 115, 9),
        (r"(?x)(?! )\8", true, 1, 115, 11),
        (r"(?(?!)a)\8", true, 2, 115, 10),
        (r"(?!)+\8", true, 1, 133, 0),
        (r"(?!){0}\8", true, 1, 133, 0),
        // An atomic script run is two groups, its body one deeper.
        (r"(*asr:\8)", true, 2, 133, 0),
        (r"(*asr:(a)\8)", true, 3, 133, 0),
        (r"(*atomic_script_run:\8)", true, 2, 133, 0),
        (r"(*sr:(a)\8)", true, 3, 115, 10),
        // Parse-pass and lookbehind-check errors: no call.
        (r"(a)\g{-2}", false, 0, 115, 5),
        (r"(a)(?<=\2)", false, 0, 115, 9),
        (r"(a)(?<=a+)", false, 0, 125, 3),
        (r"(?<n>a)(?<n>b)", false, 0, 143, 12),
    ];
    for &(pattern, exactly, limit, code, offset) in rows {
        let options = CompileOptions {
            recursion_guard: Some(RecursionGuard::new(move |depth| {
                if exactly {
                    depth == limit
                } else {
                    depth >= limit
                }
            })),
            ..CompileOptions::default()
        };
        let got = Regex::new(pattern.as_bytes(), &options).map(|_| ());
        let want = if code == 0 {
            Ok(())
        } else {
            Err(CompileError { code, offset })
        };
        assert_eq!(got, want, "{pattern} exactly={exactly} limit={limit}");
        // Without a guard the error is the same pattern error.
        if code == codes::ERROR_PARENTHESES_STACK_CHECK {
            let plain = Regex::new(pattern.as_bytes(), &CompileOptions::default()).map(|_| ());
            assert!(
                plain.is_ok() || plain.unwrap_err().code != code,
                "{pattern}"
            );
        }
    }
}

// The depths the guard is asked about, in order (ABI-049): once per group,
// for a pattern that compiles and before an error libpcre2 finds in its
// compile pass. libpcre2 asks again in its real pass, except after a
// length-pass error, where the sequences agree.
#[test]
fn recursion_guard_records_its_calls() {
    use std::sync::{Arc, Mutex};
    let rows: &[(&str, &[u32], Result<(), CompileError>)] = &[
        (r"(a)((b))(c)", &[0, 1, 1, 2, 1], Ok(())),
        (
            r"(a)((b))\9(c)",
            &[0, 1, 1, 2],
            Err(CompileError {
                code: codes::ERROR_BAD_SUBPATTERN_REFERENCE,
                offset: 10,
            }),
        ),
        (
            r"(a)(?(1)a|b|c)",
            &[0, 1, 1],
            Err(CompileError {
                code: codes::ERROR_TOO_MANY_CONDITION_BRANCHES,
                offset: 3,
            }),
        ),
    ];
    for (pattern, want, result) in rows {
        let calls = Arc::new(Mutex::new(Vec::new()));
        let seen = Arc::clone(&calls);
        let options = CompileOptions {
            recursion_guard: Some(RecursionGuard::new(move |depth| {
                seen.lock().unwrap().push(depth);
                false
            })),
            ..CompileOptions::default()
        };
        let got = Regex::new(pattern.as_bytes(), &options).map(|_| ());
        assert_eq!(&got, result, "{pattern}");
        assert_eq!(calls.lock().unwrap().as_slice(), *want, "{pattern}");
    }
}

// The compiler's guard calls for a pattern that compiles count groups as
// libpcre2 10.49 compiles them (#1761): an unquantified `(?!)` is its
// `(*FAIL)`, no group; a quantified one is a group; an atomic script run
// is two; a `{0}` item's groups are compiled. Each row: the pattern, the
// depth a guard refuses (only that one), and libpcre2's code (0 for a
// compile); then the depths a recording guard is asked about, libpcre2's
// first pass.
#[test]
fn recursion_guard_empty_lookahead_bodies() {
    // A negative lookahead's body is empty to upstream when it holds
    // nothing but option settings that change no option (its parser
    // records `META_OPTIONS` only for a change), white space or comments:
    // that lookahead is `(*FAIL)`, no group. The compiler (a pattern that
    // compiles) and the driver's walk (a pattern with a compile-pass
    // error, `\8`) agree. A guard refusing only depth 1; libpcre2 10.49's
    // answers.
    let rows: &[(&str, i32, usize)] = &[
        (r"(?!(?i))", 133, 0),
        (r"(?!(?i))\8", 133, 0),
        (r"(?i)(?!(?i))", 0, 0),
        (r"(?i)(?!(?i))\8", 115, 14),
        (r"(?!(?i)(?s))", 133, 0),
        (r"(?!(?i)(?s))\8", 133, 0),
        (r"(?!(?-i))", 0, 0),
        (r"(?!(?-i))\8", 115, 11),
        (r"(?i)(?!(?-i))", 133, 0),
        (r"(?i)(?!(?-i))\8", 133, 0),
        (r"(?!(?^))", 0, 0),
        (r"(?!(?^))\8", 115, 10),
        (r"(?!(?J))", 133, 0),
        (r"(?!(?J))\8", 133, 0),
        (r"(?x)(?! )", 0, 0),
        (r"(?x)(?! )\8", 115, 11),
        (r"(?!(?#c))", 0, 0),
        (r"(?!(?#c))\8", 115, 11),
        (r"(?!\Q\E)", 0, 0),
        (r"(?!\Q\E)\8", 115, 10),
    ];
    for &(pattern, code, offset) in rows {
        let options = CompileOptions {
            recursion_guard: Some(RecursionGuard::new(|depth| depth == 1)),
            ..CompileOptions::default()
        };
        let got = Regex::new(pattern.as_bytes(), &options).map(|_| ());
        let want = if code == 0 {
            Ok(())
        } else {
            Err(CompileError { code, offset })
        };
        assert_eq!(got, want, "{pattern}");
    }
}

#[test]
fn recursion_guard_counts_groups_as_upstream_compiles() {
    use std::sync::{Arc, Mutex};
    let rows: &[(&str, u32, i32)] = &[
        (r"(?!)", 1, 0),
        (r"(?!)a", 1, 0),
        (r"(*nla:)", 1, 0),
        (r"((?!))", 2, 0),
        (r"(?(?!)a)", 2, 0),
        (r"(?!)+", 1, 133),
        (r"(?!){0}", 1, 133),
        (r"(*asr:a)", 2, 133),
        (r"(*asr:(a))", 3, 133),
        (r"(*atomic_script_run:(a))", 3, 133),
        (r"(*sr:(a))", 3, 0),
        (r"(a){0}", 1, 133),
        (r"((a)){0}b", 2, 133),
        (r"(?:(a)|(b)){0}", 2, 133),
        (r"(?=(a)){0}", 2, 133),
    ];
    for &(pattern, limit, code) in rows {
        let options = CompileOptions {
            recursion_guard: Some(RecursionGuard::new(move |depth| depth == limit)),
            ..CompileOptions::default()
        };
        let got = Regex::new(pattern.as_bytes(), &options).map(|_| ());
        let want = if code == 0 {
            Ok(())
        } else {
            Err(CompileError { code, offset: 0 })
        };
        assert_eq!(got, want, "{pattern} refusing depth {limit}");
    }
    let recorded: &[(&str, &[u32])] = &[
        (r"(?!)", &[0]),
        (r"((?!))", &[0, 1]),
        (r"(?!)+", &[0, 1]),
        (r"(*asr:(a))", &[0, 1, 2, 3]),
        (r"((a)){0}b", &[0, 1, 2]),
    ];
    for (pattern, want) in recorded {
        let calls = Arc::new(Mutex::new(Vec::new()));
        let seen = Arc::clone(&calls);
        let options = CompileOptions {
            recursion_guard: Some(RecursionGuard::new(move |depth| {
                seen.lock().unwrap().push(depth);
                false
            })),
            ..CompileOptions::default()
        };
        let re =
            Regex::new(pattern.as_bytes(), &options).unwrap_or_else(|e| panic!("{pattern}: {e:?}"));
        assert_eq!(calls.lock().unwrap().as_slice(), *want, "{pattern}");
        drop(re);
    }
    // A `{0}` item compiled for the guard is still never run.
    let guarded = CompileOptions {
        recursion_guard: Some(RecursionGuard::new(|_| false)),
        ..CompileOptions::default()
    };
    let re = Regex::new(br"x((a)){0}b", &guarded).unwrap();
    let plain = Regex::new(br"x((a)){0}b", &CompileOptions::default()).unwrap();
    for subject in [&b"xab xb"[..], b"xb", b"xab"] {
        assert_eq!(run(&re, subject), run(&plain, subject), "{subject:?}");
    }
    assert_eq!(run(&re, b"xab xb"), Some(vec![Some((4, 6))]));
}

// Negative: a pattern nested to `parens_nest_limit` goes through the
// whole pipeline (study, auto-possessification, linear lowering, the VM
// compiler) without native recursion, on a small stack; one level more is
// error 119. A guard that refuses a deep group still stops the compile.
#[test]
fn deep_nesting_at_the_limit_on_a_small_stack() {
    let nest = |depth: usize, open: &str| {
        let mut p = open.repeat(depth);
        p.push_str("a+b");
        p.push_str(&")".repeat(depth));
        p.into_bytes()
    };
    let limit = 250;
    let handle = std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(move || {
            for open in ["(", "(?:", "(?:x|", "(?:x"] {
                let options = CompileOptions::default();
                let re = Regex::new(&nest(limit, open), &options);
                assert!(re.is_ok(), "{open}: {re:?}");
                let e = Regex::new(&nest(limit + 1, open), &options).map(|_| ());
                assert_eq!(
                    e.map_err(|e| e.code),
                    Err(codes::ERROR_PARENTHESES_NEST_TOO_DEEP),
                    "{open}"
                );
            }
        })
        .unwrap_or_else(|e| panic!("spawn: {e}"));
    handle.join().unwrap_or_else(|_| panic!("compile panicked"));

    let guarded = CompileOptions {
        recursion_guard: Some(RecursionGuard::new(|depth| depth > 200)),
        ..CompileOptions::default()
    };
    assert_eq!(
        Regex::new(&nest(limit, "(?:x"), &guarded).unwrap_err(),
        CompileError {
            code: codes::ERROR_PARENTHESES_STACK_CHECK,
            offset: 0
        }
    );
    assert!(Regex::new(&nest(200, "(?:x"), &guarded).is_ok());
}

// Match limits reach the VM through the driver. The subject has the
// required "b", so the start-of-match optimizations let the attempt run.
// The pattern is regular, so it opts out of the linear engine, where it
// would not trip (design 4.4).
#[test]
fn match_limit_trips() {
    let vm_only = |pattern: &[u8]| {
        let options = CompileOptions {
            extra_options: cg_pcre2::options::CG_PCRE2_EXTRA_NO_LINEAR,
            ..CompileOptions::default()
        };
        Regex::new(pattern, &options).unwrap_or_else(|e| panic!("{e:?}"))
    };
    let re = vm_only(b"(a+)+b");
    let mut ov = vec![UNSET; 4];
    let mut st = MatchState::new();
    let mut options = MatchOptions::default();
    options.limits.match_limit = 1000;
    let subject = [&[b'a'; 30][..], b"cb"].concat();
    let err = re
        .match_at(&subject, 0, &options, &mut st, &mut ov)
        .unwrap_err();
    assert_eq!(err.code, codes::ERROR_MATCHLIMIT);
    assert_eq!(ov, vec![UNSET; 4]);
    let re = vm_only(b"(*LIMIT_MATCH=1000)(a+)+b");
    let err = re
        .match_at(&subject, 0, &MatchOptions::default(), &mut st, &mut ov)
        .unwrap_err();
    assert_eq!(err.code, codes::ERROR_MATCHLIMIT);
}

// A lookbehind with fewer characters before it than its shortest length
// cannot match, and is charged one match call for finding that out, as
// upstream's assertion `match()` is (its `OP_REVERSE` fails). Twenty such
// lookbehinds at each start position trip a limit of 10, as on libpcre2
// 10.49; uncharged, a long chain of them was a scan the limit never saw.
#[test]
fn too_close_lookbehind_is_charged() {
    let pattern = [
        &b"(*UTF)(*NO_START_OPT)"[..],
        &b"(?<!\\x{100}{1000})".repeat(20),
        b"x",
    ]
    .concat();
    let re = Regex::new(&pattern, &CompileOptions::default()).unwrap_or_else(|e| panic!("{e:?}"));
    let subject = "\u{101}".repeat(999).into_bytes();
    let mut ov = vec![UNSET; 2];
    let mut st = MatchState::new();
    let mut options = MatchOptions::default();
    options.limits.match_limit = 10;
    let err = re
        .match_at(&subject, 0, &options, &mut st, &mut ov)
        .unwrap_err();
    assert_eq!(err.code, codes::ERROR_MATCHLIMIT);
    let out = re
        .match_at(&subject, 0, &MatchOptions::default(), &mut st, &mut ov)
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(out.status, MatchStatus::NoMatch);
}

// The ovector protocol: rc 0 when the pairs do not fit, startchar after \K.
#[test]
fn ovector_and_startchar() {
    let re = compile(b"(a)(b)(c)", 0);
    let mut ov = vec![UNSET; 4];
    let mut st = MatchState::new();
    let out = re
        .match_at(b"xabc", 0, &MatchOptions::default(), &mut st, &mut ov)
        .unwrap();
    assert_eq!(out.captures, 4);
    assert_eq!(ov, vec![1, 4, 1, 2]);
    let re = compile(b"ab\\Kc", 0);
    let mut ov = vec![UNSET; 2];
    let out = re
        .match_at(b"xabc", 0, &MatchOptions::default(), &mut st, &mut ov)
        .unwrap();
    assert_eq!((out.startchar, ov[0], ov[1]), (1, 3, 4));
    assert!(st.heap_size() < 1 << 20);
}

// ---- Compile results of upstream's test patterns (#191) ----
//
// Every pattern of testinput1, 2, 4 and 5 is compiled with the compile
// modifiers this test models, once with the default character tables and
// once with a Latin-1 tables block, and the results are compared with
// `compile_fingerprint.txt`: hashes of the `Info` (every
// `pcre2_pattern_info` answer but the pointer-width-dependent
// `PCRE2_INFO_SIZE`) and of the whole compiled pattern's `Debug`
// text (the VM program, the linear engine's `Hir`, the tables of names,
// marks and callouts), whether the pattern runs on the linear engine, or
// the error code and offset. A speed change to the compile pipeline must
// leave every line as it is. An intended change regenerates the file:
//
// ```sh
// CG_PCRE2_UPDATE_COMPILE_FINGERPRINTS=1 cargo test -p cg-pcre2 --test compile_core
// ```
//
// and the PR says which lines changed and why.

mod fingerprint {
    use std::fmt::Write as _;
    use std::path::PathBuf;
    use std::sync::Arc;

    use cg_pcre2::options::*;
    use cg_pcre2::{CompileOptions, Regex};
    use cg_pcre2_testdata::{Block, Modifier, load};

    const FILES: &[u32] = &[1, 2, 4, 5];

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

    const EXTRA_BITS: &[(&str, u32)] = &[
        ("allow_lookaround_bsk", EXTRA_ALLOW_LOOKAROUND_BSK),
        ("allow_surrogate_escapes", EXTRA_ALLOW_SURROGATE_ESCAPES),
        (
            "ascii_all",
            EXTRA_ASCII_BSD | EXTRA_ASCII_BSS | EXTRA_ASCII_BSW | EXTRA_ASCII_POSIX,
        ),
        ("ascii_bsd", EXTRA_ASCII_BSD),
        ("ascii_bss", EXTRA_ASCII_BSS),
        ("ascii_bsw", EXTRA_ASCII_BSW),
        ("ascii_digit", EXTRA_ASCII_DIGIT),
        ("ascii_posix", EXTRA_ASCII_POSIX),
        ("bad_escape_is_literal", EXTRA_BAD_ESCAPE_IS_LITERAL),
        ("caseless_restrict", EXTRA_CASELESS_RESTRICT),
        ("escaped_cr_is_lf", EXTRA_ESCAPED_CR_IS_LF),
        ("extra_alt_bsux", EXTRA_ALT_BSUX),
        ("match_line", EXTRA_MATCH_LINE),
        ("match_word", EXTRA_MATCH_WORD),
        ("never_callout", EXTRA_NEVER_CALLOUT),
        ("no_bs0", EXTRA_NO_BS0),
        ("python_octal", EXTRA_PYTHON_OCTAL),
        ("turkish_casing", EXTRA_TURKISH_CASING),
    ];

    fn bit(table: &[(&str, u32)], name: &str) -> Option<u32> {
        table.iter().find(|(n, _)| *n == name).map(|&(_, b)| b)
    }

    /// The compile options of a block: the modifiers above, `newline`,
    /// `bsr` and the optimization switches; the others are ignored.
    fn compile_options(block: &Block, mods: &[Modifier]) -> CompileOptions {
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
                let value = m.value.as_deref().unwrap_or_default();
                if let Some(nl) = names.iter().position(|n| n.eq_ignore_ascii_case(value)) {
                    newline_set = nl != 0;
                    co.newline = if nl == 0 {
                        2
                    } else {
                        u32::try_from(nl).unwrap_or(2)
                    };
                }
            } else if m.name == "bsr" {
                let value = m.value.as_deref().unwrap_or_default();
                co.bsr = if value.eq_ignore_ascii_case("anycrlf") {
                    2
                } else {
                    1
                };
            } else if m.name == "optimization_none" {
                co.optimization_flags = 0;
            } else if m.name == "auto_possess_off" {
                co.optimization_flags &= !OPTIM_AUTO_POSSESS;
            } else if m.name == "dotstar_anchor_off" {
                co.optimization_flags &= !OPTIM_DOTSTAR_ANCHOR;
            } else if m.name == "start_optimize_off" {
                co.optimization_flags &= !OPTIM_START_OPTIMIZE;
            }
        }
        if !newline_set && block.newline_default != 0 {
            co.newline = block.newline_default;
        }
        if block.forbid_utf && co.options & LITERAL == 0 {
            co.options |= NEVER_UTF | NEVER_UCP;
        }
        co
    }

    /// A tables block for an ISO 8859-1 locale, in upstream's layout (as
    /// `cg-pcre2-syntax`'s `ir_fingerprint.rs` builds it).
    fn latin1_tables() -> Arc<[u8; 1088]> {
        let upper = |c: u8| c.is_ascii_uppercase() || ((0xc0..=0xde).contains(&c) && c != 0xd7);
        let lower = |c: u8| c.is_ascii_lowercase() || (c >= 0xdf && c != 0xf7);
        let alpha = |c: u8| upper(c) || lower(c);
        let digit = |c: u8| c.is_ascii_digit();
        let space = |c: u8| matches!(c, 0x09..=0x0d | 0x20 | 0xa0);
        let graph = |c: u8| (0x21..=0x7e).contains(&c) || c >= 0xa1;
        let print = |c: u8| graph(c) || c == 0x20 || c == 0xa0;
        let punct = |c: u8| graph(c) && !alpha(c) && !digit(c);
        let cntrl = |c: u8| c < 0x20 || (0x7f..=0x9f).contains(&c);
        let xdigit = |c: u8| c.is_ascii_hexdigit();
        let word = |c: u8| alpha(c) || digit(c) || c == b'_';
        let flip = |c: u8| {
            if upper(c) {
                c + 0x20
            } else if lower(c) && c != 0xdf && c != 0xff {
                c - 0x20
            } else {
                c
            }
        };
        let mut block = [0u8; 1088];
        let maps: [&dyn Fn(u8) -> bool; 10] = [
            &space, &xdigit, &digit, &upper, &lower, &word, &graph, &print, &punct, &cntrl,
        ];
        for c in 0..=255u8 {
            let i = usize::from(c);
            block[i] = if upper(c) { flip(c) } else { c };
            block[256 + i] = flip(c);
            for (k, map) in maps.iter().enumerate() {
                if map(c) {
                    block[512 + k * 32 + i / 8] |= 1 << (i % 8);
                }
            }
            let mut t = 0;
            if space(c) {
                t |= 0x01;
            }
            if alpha(c) {
                t |= 0x02;
            }
            if lower(c) {
                t |= 0x04;
            }
            if digit(c) {
                t |= 0x08;
            }
            if word(c) {
                t |= 0x10;
            }
            block[832 + i] = t;
        }
        Arc::new(block)
    }

    /// FNV-1a, 64 bits.
    fn fnv(bytes: &[u8]) -> u64 {
        bytes.iter().fold(0xcbf2_9ce4_8422_2325, |h, &b| {
            (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3)
        })
    }

    /// The `Debug` text of the `Info` without `PCRE2_INFO_SIZE`, which
    /// depends on the pointer width (the 32-bit check runs this test too)
    /// and follows from the program pinned with it. The literal facts are the
    /// prefilter's (`Regex::literals`): a pattern for the linear engine
    /// leaves them out of its `Info` at compile and makes them from its
    /// IR at the prefilter's build, so its line also pins that those are
    /// the facts the compiler made. `no_jit` is printed only when set, so
    /// the lines of patterns without `(*NO_JIT)` do not depend on it.
    fn info_text(re: &Regex) -> String {
        let mut info = re.info().clone();
        info.size = 0;
        info.literals = re.literals();
        format!("{info:?}").replacen(", no_jit: false", "", 1)
    }

    /// The `Debug` text of a compiled pattern, with [`info_text`] for its
    /// `Info`, without its compile options (the test's input, whose
    /// `usize` limits depend on the pointer width) and without the linear
    /// program's id, which counts compiles. Non-ASCII characters are
    /// [`escaped`], so the text does not depend on the toolchain's Unicode
    /// version.
    fn debug_text(re: &Regex) -> String {
        // The full compile's, as `pcre2_pattern_info` reports it.
        re.tier_up_for_tests();
        let text = format!("{re:?}")
            .replacen(&format!("{:?}", re.options()), "_", 1)
            .replacen(&format!("{:?}", re.info()), &info_text(re), 1);
        let key = "Linear { id: ";
        let Some(at) = text.find(key) else {
            return escaped(&text);
        };
        let from = at + key.len();
        let digits = text[from..].bytes().take_while(u8::is_ascii_digit).count();
        escaped(&format!("{}_{}", &text[..from], &text[from + digits..]))
    }

    /// `text` with each non-ASCII character written as `\u{<hex>}`. The
    /// `Debug` text of a `char` (the linear program's class ranges) escapes
    /// it or not by std's Unicode tables, which change between Rust
    /// releases (#566: 1.98 escapes U+FF9E, 1.99 does not).
    fn escaped(text: &str) -> String {
        let mut out = String::with_capacity(text.len());
        for c in text.chars() {
            if c.is_ascii() {
                out.push(c);
            } else {
                write!(out, "\\u{{{:x}}}", u32::from(c)).unwrap_or_default();
            }
        }
        out
    }

    /// `<info>.<pattern>.<L|V>` (48-bit hashes; `L` when the pattern runs
    /// on the linear engine), or `e<code>@<offset>`.
    fn fingerprint(pattern: &[u8], co: &CompileOptions) -> String {
        match Regex::new(pattern, co) {
            Ok(re) => format!(
                "{:012x}.{:012x}.{}",
                fnv(info_text(&re).as_bytes()) >> 16,
                fnv(debug_text(&re).as_bytes()) >> 16,
                if cg_pcre2::linear::is_linear(&re) {
                    'L'
                } else {
                    'V'
                }
            ),
            Err(e) => format!("e{}@{}", e.code, e.offset),
        }
    }

    #[test]
    fn escaped_text_does_not_depend_on_std_unicode_tables() {
        // U+FF9E as one toolchain prints it and as another escapes it.
        assert_eq!(escaped("'\u{ff9e}'"), "'\\u{ff9e}'");
        assert_eq!(escaped("'\\u{ff9e}'"), "'\\u{ff9e}'");
        assert_eq!(escaped("'a'..='\u{10ffff}'"), "'a'..='\\u{10ffff}'");
    }

    fn expected_path() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/compile_fingerprint.txt")
    }

    #[test]
    fn compile_results_of_upstream_patterns_are_unchanged() {
        let latin1 = latin1_tables();
        let mut got = String::from(
            "# Compile results of upstream's test patterns (tests/compile_core.rs), one\n\
             # line per pattern: <testinput number> <line> <result with the default\n\
             # tables> <result with the Latin-1 tables, or = when it is the same>\n",
        );
        for &file in FILES {
            let tf = load(file).unwrap_or_else(|e| panic!("testinput{file}: {e}"));
            let mut count = 0;
            for block in &tf.blocks {
                let (Ok(pattern), Ok(mods)) = (&block.pattern, &block.modifiers) else {
                    continue;
                };
                count += 1;
                let co = compile_options(block, mods);
                let default = fingerprint(pattern, &co);
                let other = fingerprint(
                    pattern,
                    &CompileOptions {
                        tables: Some(latin1.clone()),
                        ..co
                    },
                );
                let other = if other == default { "=" } else { &other };
                writeln!(got, "{file} {} {default} {other}", block.line).unwrap_or_default();
            }
            assert!(count > 20, "testinput{file}: only {count} patterns read");
        }
        let path = expected_path();
        if std::env::var_os("CG_PCRE2_UPDATE_COMPILE_FINGERPRINTS").is_some() {
            std::fs::write(&path, &got).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            println!("wrote {}", path.display());
            return;
        }
        let want =
            std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        if got == want {
            return;
        }
        let mut report = String::new();
        let mut diffs = 0;
        let got_lines: Vec<&str> = got.lines().collect();
        let want_lines: Vec<&str> = want.lines().collect();
        for k in 0..got_lines.len().max(want_lines.len()) {
            let (g, w) = (got_lines.get(k), want_lines.get(k));
            if g == w {
                continue;
            }
            diffs += 1;
            if diffs <= 20 {
                writeln!(report, "  want {w:?}\n  got  {g:?}").unwrap_or_default();
            }
        }
        panic!(
            "{diffs} compile fingerprints differ from {}:\n{report}\
             If the change is intended, rerun with CG_PCRE2_UPDATE_COMPILE_FINGERPRINTS=1 \
             and explain it in the PR.",
            path.display()
        );
    }
}
