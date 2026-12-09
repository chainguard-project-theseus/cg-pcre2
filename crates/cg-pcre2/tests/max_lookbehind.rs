//! `PCRE2_INFO_MAXLOOKBEHIND` (#118) and what the match driver does with
//! it: the UTF check region, the lookbehind floor (upstream's
//! `check_subject`) and the empty partial match a lookbehind allows. The
//! cases are upstream's, from testinput2 and testinput10 (the line of the
//! pattern is in the comment).
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic)]

use cg_pcre2::codes;
use cg_pcre2::options::{
    ALT_EXTENDED_CLASS, MATCH_INVALID_UTF, NO_UTF_CHECK, PARTIAL_HARD, UCP, UTF,
};
use cg_pcre2::{CompileOptions, MatchError, MatchOptions, MatchState, MatchStatus, Regex};

fn compile(pattern: &[u8], options: u32) -> Regex {
    Regex::new(pattern, &CompileOptions::with_options(options))
        .unwrap_or_else(|e| panic!("{:?}: {e:?}", String::from_utf8_lossy(pattern)))
}

fn max_lookbehind(pattern: &[u8], options: u32) -> u32 {
    compile(pattern, options).info().max_lookbehind
}

/// What a match call returned: pair 0 of a match or a partial match, no
/// match, or the error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum R {
    M(usize, usize),
    P(usize, usize),
    No,
    E(i32, usize),
}

use R::{E, M, No, P};

fn run(re: &Regex, subject: &[u8], start: usize, options: u32) -> R {
    let mut ov = [7usize; 4];
    let mut st = MatchState::new();
    match re.match_at(
        subject,
        start,
        &MatchOptions::with_options(options),
        &mut st,
        &mut ov,
    ) {
        Ok(out) => match out.status {
            MatchStatus::Matched => M(ov[0], ov[1]),
            MatchStatus::Partial => P(ov[0], ov[1]),
            MatchStatus::NoMatch => No,
        },
        Err(MatchError { code, offset }) => E(code, offset),
    }
}

#[test]
fn longest_lookbehind_branch() {
    let cases: &[(&[u8], u32)] = &[
        (br"(?<!bar|cattle)foo", 6),       // 2:185
        (br"(?<=foo)[ab]", 3),             // 2:259
        (br"(?<=foo\n)^bar", 4),           // 2:265
        (br"(?<=bullock|donkey)-cart", 7), // 2:291
        (br"(?<=ab(?i)x|y|z)", 3),         // 2:298
        (br"(?>.*)(?<=(abcd)|(xyz))", 4),  // 2:300
        (br"(?<!(foo)a)bar", 4),           // 2:317
        (br"...(?<=abc)", 3),              // 2:521
        (br"(?<=a{1,3})b", 3),             // variable length: the longest
        (br"(?<=(?<=a)b)c.*", 1),          // 2:6117: nesting adds nothing
        (br"(?<=a(?<=a|ba)c)", 2),         // 2:6129
        (br"(?=(?<=abcd))x", 4),           // inside a lookahead
        (br"(?(DEFINE)(?<=abcde))x", 5),   // never used, still measured
        (br"(?<!a{65535})x", 65535),       // 2:5056
        (br"abc", 0),
        (br"(?=abc)", 0),
    ];
    for &(pattern, want) in cases {
        assert_eq!(
            max_lookbehind(pattern, 0),
            want,
            "{:?}",
            String::from_utf8_lossy(pattern)
        );
    }
}

/// `\b`, `\B` and `\A` make it at least 1; a longer lookbehind wins.
#[test]
fn word_boundary_and_subject_start_look_back_one() {
    assert_eq!(max_lookbehind(br"\Aabc", 0), 1); // 2:252
    assert_eq!(max_lookbehind(br"\Biss\B", 0), 1); // 2:447
    assert_eq!(max_lookbehind(br"x\b", 0), 1);
    assert_eq!(max_lookbehind(br"(?<=abc)\b", 0), 3);
    // [[:<:]] is \b(?=\w).
    assert_eq!(max_lookbehind(br"[[:<:]]x", 0), 1);
    // ^, \G, \z and $ do not look back.
    assert_eq!(max_lookbehind(br"^a\G$\z", 0), 0);
    // An extended class is not an assertion.
    assert_eq!(max_lookbehind(br"[\w&&[^b]]", ALT_EXTENDED_CLASS), 0);
    // PCRE2_EXTRA_MATCH_WORD wraps the pattern in \b.
    let o = CompileOptions {
        extra_options: cg_pcre2::options::EXTRA_MATCH_WORD,
        ..CompileOptions::default()
    };
    let re = Regex::new(b"cat|dog", &o).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(re.info().max_lookbehind, 1); // 2:5783
}

/// The UTF check starts `max_lookbehind` characters before the start
/// offset, so an invalid sequence there is reported (10:120 to 10:136).
#[test]
fn utf_check_covers_the_lookbehind() {
    let err = |offset| E(codes::ERROR_UTF8_ERR6, offset);
    let x = compile(br"(?<=x)badutf", UTF);
    assert_eq!(run(&x, b"X\xdfabcd", 2, 0), err(1));
    assert_eq!(run(&x, b"X\xdfabcd", 3, 0), No);
    let xx = compile(br"(?<=xx)badutf", UTF);
    assert_eq!(run(&xx, b"X\xdfabcd", 3, 0), err(1));
    let xxxx = compile(br"(?<=xxxx)badutf", UTF);
    assert_eq!(run(&xxxx, b"X\xdfabcd", 3, 0), err(1));
    assert_eq!(
        run(&xxxx, b"X\xdfabc\xdf", 6, 0),
        E(codes::ERROR_UTF8_ERR1, 5)
    );
    // Without a lookbehind the bytes before the start are not checked.
    let plain = compile(br"badutf", UTF);
    assert_eq!(run(&plain, b"X\xdfabcd", 2, 0), No);
    // Negative: PCRE2_NO_UTF_CHECK skips the check, with a defined result.
    assert_eq!(run(&x, b"X\xdfabcd", 2, NO_UTF_CHECK), No);
}

/// Lookbehind and `\b` never look before where the UTF check started, as
/// upstream's `check_subject`, even when the subject there is valid.
#[test]
fn lookbehind_stops_at_the_check_start() {
    // The inner lookbehind reaches 3 back, but max_lookbehind is 2.
    let re = compile(br"(?<=(?<=ab)c)d", UTF);
    assert_eq!(re.info().max_lookbehind, 2);
    assert_eq!(run(&re, b"abcd", 0, 0), M(3, 4));
    assert_eq!(run(&re, b"abcd", 3, 0), No);
    // Without UTF, or without the check, lookbehind reaches the start.
    assert_eq!(run(&compile(br"(?<=(?<=ab)c)d", 0), b"abcd", 3, 0), M(3, 4));
    assert_eq!(run(&re, b"abcd", 3, NO_UTF_CHECK), M(3, 4));
    // A lookbehind and \b within max_lookbehind still see the text before
    // a start offset.
    assert_eq!(run(&compile(br"(?<=ab)c", UTF), b"abc", 2, 0), M(2, 3));
    assert_eq!(run(&compile(br"\Bc", UTF), b"abc", 2, 0), M(2, 3));
    assert_eq!(run(&compile(br"\bc", UTF), b"abc", 2, 0), No);
    // With PCRE2_MATCH_INVALID_UTF too.
    let re = compile(br"(?<=(?<=ab)c)d", UTF | MATCH_INVALID_UTF);
    assert_eq!(run(&re, b"abcd", 3, 0), No);
    assert_eq!(run(&re, b"abcd", 0, 0), M(3, 4));
}

/// `\b` and `\B` read the multi-unit character before a start offset from
/// the floor on (SW1): `\B` needs one character back, so the floor is that
/// character's start, and the character read is the one the subject has
/// there.
#[test]
fn boundary_reads_a_multi_unit_character_from_the_floor() {
    // "a\u{e9}x": the floor at offset 3 is 1, where the two-unit \u{e9}
    // starts. With UCP it is a word character, so \B holds before x.
    let e = b"a\xc3\xa9x";
    assert_eq!(run(&compile(br"\Bx", UTF | UCP), e, 3, 0), M(3, 4));
    assert_eq!(run(&compile(br"\bx", UTF | UCP), e, 3, 0), No);
    // Without UCP it is not, so \b holds instead.
    assert_eq!(run(&compile(br"\bx", UTF), e, 3, 0), M(3, 4));
    assert_eq!(run(&compile(br"\Bx", UTF), e, 3, 0), No);
    // A three-unit character: "a\u{20ac}x" at offset 4 has its floor at 1.
    // \u{20ac} is a symbol, never a word character.
    let euro = b"a\xe2\x82\xacx";
    assert_eq!(run(&compile(br"\bx", UTF | UCP), euro, 4, 0), M(4, 5));
    assert_eq!(run(&compile(br"\Bx", UTF | UCP), euro, 4, 0), No);
    // The same from offset 0, where the floor is 0.
    assert_eq!(run(&compile(br"\Bx", UTF | UCP), e, 0, 0), M(3, 4));
    assert_eq!(run(&compile(br"\bx", UTF | UCP), euro, 0, 0), M(4, 5));
}

/// A pattern with a lookbehind can match an empty partial match at the end
/// of the subject (`allowemptypartial`).
#[test]
fn empty_partial_match_after_a_lookbehind() {
    let re = compile(br"c++(?<=[bc])", 0); // 2:6222
    assert_eq!(run(&re, b"abc", 0, PARTIAL_HARD), P(2, 3));
    assert_eq!(run(&re, b"ab", 0, PARTIAL_HARD), P(2, 2));
    let re = compile(br"(?<=(?<=a)b)c.*", 0); // 2:6117
    assert_eq!(run(&re, b"abc", 0, PARTIAL_HARD), P(2, 3));
    assert_eq!(run(&re, b"xbc", 0, PARTIAL_HARD), No);
}
