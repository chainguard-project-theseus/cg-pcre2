//! The VM compiler for the advanced constructs (#28): backreferences,
//! atomic groups and possessive quantifiers, lookaround, non-atomic
//! assertions and `(*scan_substring:)`, recursion and subroutine calls,
//! conditional groups, verbs and callouts. Patterns are compiled end to end
//! through `Regex::new` and matched through `Regex::match_at`; the expected
//! ovectors and marks are PCRE2 10.49's. Every compiled program verifies.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic)]

use std::sync::Arc;
use std::sync::atomic::{AtomicU32, Ordering};

use cg_pcre2::codes;
use cg_pcre2::compile::{self, Settings};
use cg_pcre2::options::{
    AUTO_CALLOUT, CASELESS, EXTRA_ALLOW_LOOKAROUND_BSK, MATCH_UNSET_BACKREF, MatchLimits,
    RecursionGuard, UNSET, UTF,
};
use cg_pcre2::vm::{CalloutPoint, Inst, LookKind, Verb};
use cg_pcre2::{CompileOptions, MatchOptions, MatchState, MatchStatus, Regex};
use cg_pcre2_syntax::ir::{self, LowerOptions};
use cg_pcre2_syntax::parse::{self, ParseOptions};

type Ovector = Vec<Option<(usize, usize)>>;

fn compile(pattern: &[u8], options: u32) -> Regex {
    match Regex::new(pattern, &CompileOptions::with_options(options)) {
        Ok(re) => re,
        Err(e) => panic!("{:?}: {e:?}", String::from_utf8_lossy(pattern)),
    }
}

/// Matches `subject` from 0: the ovector pairs up to the highest set group
/// (or `None` for no match), and the mark.
fn run_with(
    re: &Regex,
    subject: &[u8],
    options: &MatchOptions,
) -> Result<(Option<Ovector>, Option<Vec<u8>>), i32> {
    let pairs = usize::try_from(re.capture_count()).unwrap_or_else(|_| panic!()) + 1;
    let mut ov = vec![UNSET; 2 * pairs];
    let mut st = MatchState::new();
    let out = re
        .match_at(subject, 0, options, &mut st, &mut ov)
        .map_err(|e| e.code)?;
    let mark = out.mark.and_then(|i| re.mark(i)).map(<[u8]>::to_vec);
    let ovector = match out.status {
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
    };
    Ok((ovector, mark))
}

fn run(re: &Regex, subject: &[u8]) -> (Option<Ovector>, Option<Vec<u8>>) {
    run_with(re, subject, &MatchOptions::default())
        .unwrap_or_else(|e| panic!("match {:?}: {e}", String::from_utf8_lossy(subject)))
}

/// (pattern, options, subject, expected ovector, expected mark), from
/// PCRE2 10.49.
#[allow(clippy::type_complexity)]
const CASES: &[(
    &str,
    u32,
    &str,
    Option<&[Option<(usize, usize)>]>,
    Option<&str>,
)] = &[
    ("(a)\\1", 0, "aa", Some(&[Some((0, 2)), Some((0, 1))]), None),
    ("(a)\\1", 0, "ab", None, None),
    (
        "(a|b)\\1+",
        0,
        "xabbb",
        Some(&[Some((2, 5)), Some((2, 3))]),
        None,
    ),
    (
        "(a)\\1",
        CASELESS,
        "aA",
        Some(&[Some((0, 2)), Some((0, 1))]),
        None,
    ),
    (
        "(?i)(ab)\\1",
        0,
        "abAB",
        Some(&[Some((0, 4)), Some((0, 2))]),
        None,
    ),
    (
        "(a)(?i:\\1)",
        0,
        "aA",
        Some(&[Some((0, 2)), Some((0, 1))]),
        None,
    ),
    (
        "(a)(b)\\g{-2}\\g-1",
        0,
        "abab",
        Some(&[Some((0, 4)), Some((0, 1)), Some((1, 2))]),
        None,
    ),
    (
        "(?<n>a)\\k<n>\\k{n}\\g{n}(?P=n)",
        0,
        "aaaaa",
        Some(&[Some((0, 5)), Some((0, 1))]),
        None,
    ),
    (
        "(?J)(?:(?<n>a)|(?<n>b))\\k<n>",
        0,
        "bb",
        Some(&[Some((0, 2)), None, Some((0, 1))]),
        None,
    ),
    ("(?J)(?:(?<n>a)|(?<n>b))\\k<n>", 0, "ba", None, None),
    ("(?J)(?<n>a)?(?<n>b)?\\k<n>x", 0, "x", None, None),
    ("\\1(a)", 0, "aa", None, None),
    (
        "\\1(a)",
        MATCH_UNSET_BACKREF,
        "aa",
        Some(&[Some((0, 1)), Some((0, 1))]),
        None,
    ),
    (
        "(a)?b\\1",
        MATCH_UNSET_BACKREF,
        "b",
        Some(&[Some((0, 1))]),
        None,
    ),
    (
        "(a\\1?){4}",
        0,
        "aaaaaaaaaa",
        Some(&[Some((0, 10)), Some((6, 10))]),
        None,
    ),
    (
        "^(a\\1?)(a\\1?)(a\\2?)(a\\3?)$",
        0,
        "aaaaaa",
        Some(&[
            Some((0, 6)),
            Some((0, 1)),
            Some((1, 3)),
            Some((3, 4)),
            Some((4, 6)),
        ]),
        None,
    ),
    (
        "(?i)(k)\\1",
        UTF,
        "k\u{212a}",
        Some(&[Some((0, 4)), Some((0, 1))]),
        None,
    ),
    (
        "(?i)(\\x{3a3})\\1\\1",
        UTF,
        "\u{3a3}\u{3c3}\u{3c2}",
        Some(&[Some((0, 6)), Some((0, 2))]),
        None,
    ),
    (
        "(.)\\1",
        UTF,
        "\u{e9}\u{e9}x",
        Some(&[Some((0, 4)), Some((0, 2))]),
        None,
    ),
    ("(?:(a)|b)\\1", 0, "ba", None, None),
    ("(?>a+)b", 0, "aaab", Some(&[Some((0, 4))]), None),
    ("(?>a+)ab", 0, "aaab", None, None),
    ("a++b", 0, "aab", Some(&[Some((0, 3))]), None),
    ("a++a", 0, "aa", None, None),
    ("(?>a|ab)c", 0, "abc", None, None),
    (
        "(?>(a)|(ab))c",
        0,
        "ac",
        Some(&[Some((0, 2)), Some((0, 1))]),
        None,
    ),
    (
        "(?>x(a)|x(b))*y",
        0,
        "xaxby",
        Some(&[Some((0, 5)), Some((1, 2)), Some((3, 4))]),
        None,
    ),
    ("(?:a|ab)++c", 0, "abc", None, None),
    ("(a|ab)*+c", 0, "aabc", Some(&[Some((3, 4))]), None),
    ("(?>a*)*b", 0, "aab", Some(&[Some((0, 3))]), None),
    ("a(?=b)", 0, "ab", Some(&[Some((0, 1))]), None),
    ("a(?=b)", 0, "ac", None, None),
    ("a(?!b)", 0, "abac", Some(&[Some((2, 3))]), None),
    (
        "(?=(a))a",
        0,
        "a",
        Some(&[Some((0, 1)), Some((0, 1))]),
        None,
    ),
    ("(?!(a))b", 0, "b", Some(&[Some((0, 1))]), None),
    (
        "(?=(a+))a*b\\1",
        0,
        "baaabac",
        Some(&[Some((3, 6)), Some((3, 4))]),
        None,
    ),
    (
        "^(?=.*(\\d))\\w+",
        0,
        "ab1c",
        Some(&[Some((0, 4)), Some((2, 3))]),
        None,
    ),
    ("(?=a)*b", 0, "b", Some(&[Some((0, 1))]), None),
    (
        "(?=(a))?ab",
        0,
        "ab",
        Some(&[Some((0, 2)), Some((0, 1))]),
        None,
    ),
    (
        "(?=(a)){0,3}ab",
        0,
        "ab",
        Some(&[Some((0, 2)), Some((0, 1))]),
        None,
    ),
    (
        "(?=(a)){2}ab",
        0,
        "ab",
        Some(&[Some((0, 2)), Some((0, 1))]),
        None,
    ),
    ("(?=(a))??ab", 0, "ab", Some(&[Some((0, 2))]), None),
    ("(?=(a)){0}ab", 0, "ab", Some(&[Some((0, 2))]), None),
    (
        "(?:(?=(a))a)*",
        0,
        "aa",
        Some(&[Some((0, 2)), Some((1, 2))]),
        None,
    ),
    ("(?<=a)b", 0, "ab", Some(&[Some((1, 2))]), None),
    ("(?<=a)b", 0, "cb", None, None),
    ("(?<!a)b", 0, "ab", None, None),
    ("(?<!a)b", 0, "abcb", Some(&[Some((3, 4))]), None),
    ("(?<=ab|c)d", 0, "abd", Some(&[Some((2, 3))]), None),
    ("(?<=ab|c)d", 0, "xcd", Some(&[Some((2, 3))]), None),
    (
        "(?<=(b)|(ab))c",
        0,
        "abc",
        Some(&[Some((2, 3)), Some((1, 2))]),
        None,
    ),
    (
        "(?<=(ab)|(b))c",
        0,
        "abc",
        Some(&[Some((2, 3)), Some((0, 2))]),
        None,
    ),
    ("(?<=ab?)c", 0, "abc", Some(&[Some((2, 3))]), None),
    ("(?<=ab?)c", 0, "acx", Some(&[Some((1, 2))]), None),
    ("(?<=a|bc|def)x", 0, "defx", Some(&[Some((3, 4))]), None),
    ("(?<!a|bc)d", 0, "bcd", None, None),
    ("(?<!a|bc)d", 0, "bcdxd", Some(&[Some((4, 5))]), None),
    ("(?<=\\d{1,3})x", 0, "12345x", Some(&[Some((5, 6))]), None),
    (
        "(?<=x(a|bc))y",
        0,
        "xbcy",
        Some(&[Some((3, 4)), Some((1, 3))]),
        None,
    ),
    (
        "(?<=(a|bc)?)d",
        0,
        "abcd",
        Some(&[Some((3, 4)), Some((1, 3))]),
        None,
    ),
    ("(?<=^|,)\\w+", 0, "ab,cd", Some(&[Some((0, 2))]), None),
    ("(?<=\\G|x)y", 0, "yxy", Some(&[Some((0, 1))]), None),
    (
        "\\w+(?<=(a{1,2}|b{2,3}))c",
        0,
        "xbbbc",
        Some(&[Some((0, 5)), Some((1, 4))]),
        None,
    ),
    (
        "(?<=(?:a|bc)(d|ef))g",
        0,
        "bcefg",
        Some(&[Some((4, 5)), Some((2, 4))]),
        None,
    ),
    ("(?<=\u{e9})x", UTF, "\u{e9}x", Some(&[Some((2, 3))]), None),
    (
        "(?<=\\x{100}|ab)c",
        UTF,
        "\u{100}c",
        Some(&[Some((2, 3))]),
        None,
    ),
    ("(?<=a(?=b))b", 0, "ab", Some(&[Some((1, 2))]), None),
    ("(?<=(?<!x)a)b", 0, "xabab", Some(&[Some((4, 5))]), None),
    ("a[[:>:]]", 0, "ab a", Some(&[Some((3, 4))]), None),
    ("[[:<:]]b", 0, "ab b", Some(&[Some((3, 4))]), None),
    ("(?<=a(*ACCEPT)b)c", 0, "ac", Some(&[Some((1, 2))]), None),
    (
        "(?<=(a)(*ACCEPT)|bb)c",
        0,
        "bbc",
        Some(&[Some((2, 3))]),
        None,
    ),
    (
        "(*napla:(a+))a\\1",
        0,
        "aaa",
        Some(&[Some((0, 3)), Some((0, 2))]),
        None,
    ),
    (
        "(?*(a+))a\\1",
        0,
        "aaa",
        Some(&[Some((0, 3)), Some((0, 2))]),
        None,
    ),
    ("(?=(a+))a\\1", 0, "aaa", None, None),
    ("(*naplb:(a)|(ab))c\\1", 0, "abca", None, None),
    (
        "(*naplb:(a)|(ab))c\\2",
        0,
        "abcab",
        Some(&[Some((2, 5)), None, Some((0, 2))]),
        None,
    ),
    (
        "(a+b)(*scs:(1)a{2})",
        0,
        "aab",
        Some(&[Some((0, 3)), Some((0, 3))]),
        None,
    ),
    ("(a+b)(*scs:(1)a{2})", 0, "abab", None, None),
    (
        "(a+b)(*scan_substring:(1).*b$)x",
        0,
        "aabx",
        Some(&[Some((0, 4)), Some((0, 3))]),
        None,
    ),
    (
        "(?<n>a)?(?<m>bc)(*scs:(<n>,<m>)^b)",
        0,
        "bc",
        Some(&[Some((0, 2)), None, Some((0, 2))]),
        None,
    ),
    ("(?<n>a)?(?<m>bc)(*scs:(<n>,<m>)^b)", 0, "abc", None, None),
    (
        "(\\w+)(*scs:(1)(.)\\2)",
        0,
        "abbc",
        Some(&[Some((1, 4)), Some((1, 4)), Some((1, 2))]),
        None,
    ),
    ("a(?R)?b", 0, "aaabbb", Some(&[Some((0, 6))]), None),
    (
        "(a(?1)?b)",
        0,
        "xaabbx",
        Some(&[Some((1, 5)), Some((1, 5))]),
        None,
    ),
    (
        "^(\\((?:[^()]|(?1))*\\))$",
        0,
        "(a(b)c)",
        Some(&[Some((0, 7)), Some((0, 7))]),
        None,
    ),
    (
        "(?<p>x)(?&p)",
        0,
        "xx",
        Some(&[Some((0, 2)), Some((0, 1))]),
        None,
    ),
    (
        "(?1)(a|b)",
        0,
        "ba",
        Some(&[Some((0, 2)), Some((1, 2))]),
        None,
    ),
    ("(?:(a)|b)(?1)", 0, "ba", Some(&[Some((0, 2))]), None),
    (
        "(?(DEFINE)(?<d>\\d+))(?&d)-(?&d)",
        0,
        "12-34",
        Some(&[Some((0, 5))]),
        None,
    ),
    ("(a){0}(?1)", 0, "a", Some(&[Some((0, 1))]), None),
    ("(a){0}+b(?1)", 0, "ba", Some(&[Some((0, 2))]), None),
    (
        "(?|(a)|(b))(?1)",
        0,
        "ba",
        Some(&[Some((0, 2)), Some((0, 1))]),
        None,
    ),
    ("(?|(a)|(b))(?1)", 0, "bb", None, None),
    (
        "\\g<1>(a)\\g'1'",
        0,
        "aaa",
        Some(&[Some((0, 3)), Some((1, 2))]),
        None,
    ),
    (
        "(?P<n>a)(?P>n)",
        0,
        "aa",
        Some(&[Some((0, 2)), Some((0, 1))]),
        None,
    ),
    ("(a)(?-1)(?+1)(b)", 0, "aab", None, None),
    (
        "((a)|b)(?2)",
        0,
        "ba",
        Some(&[Some((0, 2)), Some((0, 1))]),
        None,
    ),
    (
        "^(a|b(?1)c)$",
        0,
        "bbacc",
        Some(&[Some((0, 5)), Some((0, 5))]),
        None,
    ),
    (
        "(a(*ACCEPT)b)(?1)c",
        0,
        "abac",
        Some(&[Some((0, 1)), Some((0, 1))]),
        None,
    ),
    (
        "(?1)x(a(*ACCEPT)b)",
        0,
        "axab",
        Some(&[Some((0, 3)), Some((2, 3))]),
        None,
    ),
    (
        "(\\d)(?1)",
        0,
        "12",
        Some(&[Some((0, 2)), Some((0, 1))]),
        None,
    ),
    (
        "(?:(?1)|x)(a)",
        0,
        "aa",
        Some(&[Some((0, 2)), Some((1, 2))]),
        None,
    ),
    (
        "(a)(?1(1))",
        0,
        "aa",
        Some(&[Some((0, 2)), Some((0, 1))]),
        None,
    ),
    (
        "(a)(b)(?1(2))",
        0,
        "aba",
        Some(&[Some((0, 3)), Some((0, 1)), Some((1, 2))]),
        None,
    ),
    (
        "(?<A>a)(?<B>b)(?&A(<B>))",
        0,
        "aba",
        Some(&[Some((0, 3)), Some((0, 1)), Some((1, 2))]),
        None,
    ),
    ("x(?R)?", 0, "xxx", Some(&[Some((0, 3))]), None),
    ("^(?:(a)|b)(?(1)(?R)|c)", 0, "abc", None, None),
    (
        "(a)?(?(1)b|c)",
        0,
        "ab",
        Some(&[Some((0, 2)), Some((0, 1))]),
        None,
    ),
    ("(a)?(?(1)b|c)", 0, "c", Some(&[Some((0, 1))]), None),
    ("(a)?(?(1)b)c", 0, "c", Some(&[Some((0, 1))]), None),
    ("(?<n>a)?(?(<n>)b|c)", 0, "xc", Some(&[Some((1, 2))]), None),
    (
        "(?<n>a)?(?('n')b|c)",
        0,
        "ab",
        Some(&[Some((0, 2)), Some((0, 1))]),
        None,
    ),
    ("(?<n>a)?(?(n)b|c)", 0, "c", Some(&[Some((0, 1))]), None),
    (
        "(?J)(?:(?<n>a)|(?<n>b))(?(<n>)c|d)",
        0,
        "bc",
        Some(&[Some((0, 2)), None, Some((0, 1))]),
        None,
    ),
    (
        "(a)(?(-1)b|c)",
        0,
        "ab",
        Some(&[Some((0, 2)), Some((0, 1))]),
        None,
    ),
    (
        "(?(+1)a|b)(c)",
        0,
        "bc",
        Some(&[Some((0, 2)), Some((1, 2))]),
        None,
    ),
    ("(?(R)a|b(?R))", 0, "ba", Some(&[Some((0, 2))]), None),
    (
        "(x(?(R1)y|z(?1)))",
        0,
        "xzxy",
        Some(&[Some((0, 4)), Some((0, 4))]),
        None,
    ),
    (
        "(?<g>x(?(R&g)y|z(?&g)))",
        0,
        "xzxy",
        Some(&[Some((0, 4)), Some((0, 4))]),
        None,
    ),
    (
        "(?(R1)a|b)(c)",
        0,
        "bc",
        Some(&[Some((0, 2)), Some((1, 2))]),
        None,
    ),
    ("(?(?=a)ab|cd)", 0, "ab", Some(&[Some((0, 2))]), None),
    ("(?(?=a)ab|cd)", 0, "cd", Some(&[Some((0, 2))]), None),
    ("(?(?!a)cd|ab)", 0, "xab", Some(&[Some((1, 3))]), None),
    ("(?(?<=a)b|c)", 0, "ab", Some(&[Some((1, 2))]), None),
    ("(?(?<=a)b|c)", 0, "c", Some(&[Some((0, 1))]), None),
    ("(?(?<=x|yz)a|b)", 0, "yza", Some(&[Some((2, 3))]), None),
    ("(?(?<=x|yz)a|b)", 0, "zb", Some(&[Some((1, 2))]), None),
    ("(?(?<!x|yz)a|b)", 0, "yzb", Some(&[Some((2, 3))]), None),
    (
        "(?(?=(a))a|(b))",
        0,
        "a",
        Some(&[Some((0, 1)), Some((0, 1))]),
        None,
    ),
    (
        "(?(?=(a))a|(b))",
        0,
        "b",
        Some(&[Some((0, 1)), None, Some((0, 1))]),
        None,
    ),
    ("(?(?!(a))b|(a))", 0, "b", Some(&[Some((0, 1))]), None),
    (
        "(?(VERSION>=10.0)yes|no)",
        0,
        "yesno",
        Some(&[Some((0, 3))]),
        None,
    ),
    (
        "(?(VERSION=99)yes|no)",
        0,
        "yesno",
        Some(&[Some((3, 5))]),
        None,
    ),
    ("(?(DEFINE)a)b", 0, "ab", Some(&[Some((1, 2))]), None),
    ("(?(DEFINE)a)*b", 0, "b", Some(&[Some((0, 1))]), None),
    ("(?(VERSION=1)a)+b", 0, "b", Some(&[Some((0, 1))]), None),
    (
        "(?(1)a|b)+(c)",
        0,
        "bbc",
        Some(&[Some((0, 3)), Some((2, 3))]),
        None,
    ),
    (
        "([a-z]++)(*scs:(1)(stx)|(ne))(.)",
        0,
        "__aastxaa:__",
        Some(&[
            Some((4, 10)),
            Some((4, 9)),
            Some((4, 7)),
            None,
            Some((9, 10)),
        ]),
        None,
    ),
    (
        "(?<XX>[a-z]++)##(*scan_substring:('XX').*(..)$)\\2",
        0,
        "##string##next!##",
        None,
        None,
    ),
    ("^(?(?=(a))a(*THEN)x|ay)", 0, "ay", None, None),
    ("a(*COMMIT)b|ac", 0, "ac", None, None),
    ("a+(*COMMIT)b", 0, "aaab", Some(&[Some((0, 4))]), None),
    ("(*COMMIT)abc", 0, "abc", Some(&[Some((0, 3))]), None),
    ("a(*COMMIT)bc|xabc", 0, "xabc", Some(&[Some((0, 4))]), None),
    ("a+(*PRUNE)c|aaab", 0, "aaab", None, None),
    ("a+(*SKIP)b|.", 0, "aaac", Some(&[Some((3, 4))]), None),
    ("a(*SKIP)b|.", 0, "ac", Some(&[Some((1, 2))]), None),
    (
        "(*MARK:A)a(*MARK:B)b|c",
        0,
        "ab",
        Some(&[Some((0, 2))]),
        Some("B"),
    ),
    (
        "(*MARK:A)a(*MARK:B)b|c",
        0,
        "c",
        Some(&[Some((0, 1))]),
        None,
    ),
    ("(*:m)ab|(*:n)ac", 0, "ad", None, Some("n")),
    (
        "(*:A)a(*:B)(*FAIL)|(*:C)b",
        0,
        "ab",
        Some(&[Some((1, 2))]),
        Some("C"),
    ),
    ("a(*THEN)b|ac", 0, "ac", Some(&[Some((0, 2))]), None),
    ("(?:a(*THEN)b|ac)", 0, "ac", Some(&[Some((0, 2))]), None),
    ("^(?:a(*THEN)b|a)c", 0, "ac", Some(&[Some((0, 2))]), None),
    (
        "^.*?(a(*THEN)b|c)",
        0,
        "aac",
        Some(&[Some((0, 3)), Some((2, 3))]),
        None,
    ),
    ("^(?:x(?:a(*THEN)q|b|bb)(*THEN)c|xy)", 0, "xbbc", None, None),
    (
        "^(?:x(?:a(*THEN)q|b|bb)(*THEN)c|xy)",
        0,
        "xy",
        Some(&[Some((0, 2))]),
        None,
    ),
    ("^(?:a(*THEN)b)|ac", 0, "ac", Some(&[Some((0, 2))]), None),
    (
        "^(?:(?:a(*THEN)b)|ac)",
        0,
        "ac",
        Some(&[Some((0, 2))]),
        None,
    ),
    (
        "^(?:(?(1)x|a(*THEN)b)|ac)(z)?",
        0,
        "ac",
        Some(&[Some((0, 2))]),
        None,
    ),
    (
        "^(?:a(?=b(*THEN)c)|ab)",
        0,
        "ab",
        Some(&[Some((0, 2))]),
        None,
    ),
    (
        "^(?:a(?=b(*THEN)c|bd)|ab)",
        0,
        "abd",
        Some(&[Some((0, 1))]),
        None,
    ),
    (
        "(a(*ACCEPT)b)c",
        0,
        "ac",
        Some(&[Some((0, 1)), Some((0, 1))]),
        None,
    ),
    (
        "(a(b(*ACCEPT)c)d)e",
        0,
        "abx",
        Some(&[Some((0, 2)), Some((0, 2)), Some((1, 2))]),
        None,
    ),
    ("a(?=b(*ACCEPT)c)", 0, "ab", Some(&[Some((0, 1))]), None),
    (
        "(?=(a)(*ACCEPT)b)a",
        0,
        "a",
        Some(&[Some((0, 1)), Some((0, 1))]),
        None,
    ),
    ("a(*ACCEPT:X)b", 0, "ac", Some(&[Some((0, 1))]), Some("X")),
    ("a(*ACCEPT)?b", 0, "ac", Some(&[Some((0, 1))]), None),
    ("a(*F:X)|b", 0, "ab", Some(&[Some((1, 2))]), None),
    ("a(*FAIL:X)", 0, "a", None, Some("X")),
    ("(*COMMIT:N)a|b", 0, "b", None, Some("N")),
    ("(*PRUNE:P)a", 0, "a", Some(&[Some((0, 1))]), Some("P")),
    ("a(*THEN:T)b|ac", 0, "ac", Some(&[Some((0, 2))]), None),
    ("(*:A)a(*SKIP:A)b|.", 0, "aac", Some(&[Some((2, 3))]), None),
    ("a(*:X)b(*SKIP:X)c|.", 0, "abd", Some(&[Some((1, 2))]), None),
    ("(*SKIP:Z)a|b", 0, "b", Some(&[Some((0, 1))]), None),
    ("(?>a(*COMMIT)b)|ac", 0, "ac", None, None),
    ("(?!a(*COMMIT)b)ac|ad", 0, "ad", Some(&[Some((0, 2))]), None),
    ("(?=a(*COMMIT)b)ab|ac", 0, "ac", None, None),
    (
        "(?(?=a(*COMMIT)b)ab|ac)",
        0,
        "ac",
        Some(&[Some((0, 2))]),
        None,
    ),
    ("(a(*COMMIT)b|ac)(?1)?", 0, "ac", None, None),
    (
        "(*MARK:\\x{100})a",
        UTF,
        "a",
        Some(&[Some((0, 1))]),
        Some("\\x{100}"),
    ),
    ("(*:\\xe9)a", 0, "a", Some(&[Some((0, 1))]), Some("\\xe9")),
    (
        "(?<=a(?(DEFINE)(?<n>(?<=bc)b)))x(?&n)c",
        0,
        "axbc",
        Some(&[Some((1, 4))]),
        None,
    ),
    (
        "(?<=a|bc(*ACCEPT)d)x",
        0,
        "bcx",
        Some(&[Some((2, 3))]),
        None,
    ),
    ("(?<=ab|c(*ACCEPT)d)x", 0, "cx", Some(&[Some((1, 2))]), None),
    (
        "(?<=(*naplb:(a)|(bc)))x",
        0,
        "bcx",
        Some(&[Some((2, 3)), None, Some((0, 2))]),
        None,
    ),
    ("(?<=x(?<!b|cd)y)z", 0, "xyz", Some(&[Some((2, 3))]), None),
    ("^(?:(a)|b)(?(1)(?R)|c)", 0, "c", None, None),
    ("(?(R)a+|(?R)b)", 0, "aaab", Some(&[Some((0, 4))]), None),
    (
        "(?>(a+)(*THEN)b|a+c)",
        0,
        "aac",
        Some(&[Some((0, 3))]),
        None,
    ),
    ("^(?>a(*THEN)b|ac)", 0, "ac", Some(&[Some((0, 2))]), None),
    (
        "(?:a(*THEN)(?:b|x)|ac)",
        0,
        "ac",
        Some(&[Some((0, 2))]),
        None,
    ),
    (
        "(?:a(?:b|x(*THEN)y)c|axz)",
        0,
        "axz",
        Some(&[Some((0, 3))]),
        None,
    ),
    ("(a(*THEN)b|c)+d", 0, "ccad", None, None),
    (
        "(?:(?:a|b)(*THEN)c|ad)",
        0,
        "ad",
        Some(&[Some((0, 2))]),
        None,
    ),
    (
        "(?(?=a)a(*THEN)b|ac)|ac",
        0,
        "ac",
        Some(&[Some((0, 2))]),
        None,
    ),
    (
        "(?i)(?:(?<a>x)|(?<b>y))\\k<a>?",
        0,
        "yy",
        Some(&[Some((0, 1)), None, Some((0, 1))]),
        None,
    ),
    (
        "(a)(?=(*ACCEPT)b)(c)",
        0,
        "ac",
        Some(&[Some((0, 2)), Some((0, 1)), Some((1, 2))]),
        None,
    ),
    (
        "(a(?=b(*ACCEPT)))bc",
        0,
        "abc",
        Some(&[Some((0, 3)), Some((0, 1))]),
        None,
    ),
    (
        "((a)(*ACCEPT)b)?c",
        0,
        "ac",
        Some(&[Some((0, 1)), Some((0, 1)), Some((0, 1))]),
        None,
    ),
    // `(*ACCEPT)` closes the groups around it through an atomic group, but
    // not past a per-branch lookbehind's branch.
    (
        "(a(?>b(*ACCEPT))c)d",
        0,
        "abx",
        Some(&[Some((0, 2)), Some((0, 2))]),
        None,
    ),
    (
        "(a(?<=a(*ACCEPT)|bc))x",
        0,
        "ax",
        Some(&[Some((0, 2)), Some((0, 1))]),
        None,
    ),
    (
        "(?1)(?(DEFINE)(a(*ACCEPT)b))c",
        0,
        "ac",
        Some(&[Some((0, 2))]),
        None,
    ),
    (
        "a(?(?=(*:2)b).)",
        0,
        "abc",
        Some(&[Some((0, 2))]),
        Some("2"),
    ),
    ("a(?=(*:2)b).", 0, "abc", Some(&[Some((0, 2))]), Some("2")),
    (
        "a(?(?=(*:2)b).|x)",
        0,
        "abc",
        Some(&[Some((0, 2))]),
        Some("2"),
    ),
    ("a(?(?!(*:2)c).)", 0, "abc", Some(&[Some((0, 2))]), None),
    (
        "^(?=.*(?=(([A-Z]).*(?(1)\\1)))(?!.+\\2)){26}",
        CASELESS,
        "The quick brown fox jumps over the lazy dog.",
        Some(&[Some((0, 0)), Some((4, 44)), Some((4, 5))]),
        None,
    ),
    (
        "^(?=.*(?=(([A-Z]).*(?(1)\\1)))(?!.+\\2)){26}",
        CASELESS,
        "The quick brown fox jumps over the lazy cat.",
        None,
        None,
    ),
    ("(?=(a)|b)+\\w", 0, "b", Some(&[Some((0, 1))]), None),
    (
        "(?:x(?=(a)))*+(?=a)*?a",
        0,
        "xxa",
        Some(&[Some((1, 3)), Some((2, 3))]),
        None,
    ),
    ("(?<=a|bc){2,}d", 0, "bcd", Some(&[Some((2, 3))]), None),
    // #1993: an atomic script run repeated {0} does not anchor the
    // pattern; the non-atomic form's second branch does (#272).
    ("(*asr:b|^c){0}b", 0, "ab", Some(&[Some((1, 2))]), None),
    (
        "(*atomic_script_run:b|^c){0}b",
        0,
        "xxb",
        Some(&[Some((2, 3))]),
        None,
    ),
    ("(*asr:b|\\Ac){0}b", 0, "ab", Some(&[Some((1, 2))]), None),
    ("(*sr:b|^c){0}b", 0, "ab", None, None),
    ("(?>(*sr:b|^c)){0}b", 0, "ab", Some(&[Some((1, 2))]), None),
    ("(*asr:b|c){0}b", 0, "ab", Some(&[Some((1, 2))]), None),
];

#[test]
fn pattern_table() {
    let mut failures = Vec::new();
    for &(pattern, options, subject, want, want_mark) in CASES {
        let re = compile(pattern.as_bytes(), options);
        let got = run(&re, subject.as_bytes());
        let want = (
            want.map(<[_]>::to_vec),
            want_mark.map(|m| m.as_bytes().to_vec()),
        );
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
fn program(pattern: &str, options: u32) -> cg_pcre2::vm::Program<u8> {
    compile::compile(&lower(pattern.as_bytes(), options), &Settings::default())
        .unwrap_or_else(|e| panic!("compile {pattern:?}: {e:?}"))
}

// Every program in the table, and some extra shapes, passes the verifier
// (the pipeline also debug-asserts it).
#[test]
fn every_program_verifies() {
    let extra: &[(&str, u32)] = &[
        ("(?(?C1)(?=a)b)", 0),
        ("(?C\"s\")a(?C99)", 0),
        ("a(b|c)\\d(?=x)(?<=y|zz)(?(1)p|q)(*THEN)", AUTO_CALLOUT),
        ("(?<!a|bc|def)(?<=a|bc){2}x(?!y)?", 0),
        ("((?1)|(?2)(a))(?R)?(?(R2)x)(?(R&n)y)(?<n>z)", 0),
        ("(?J)(?<n>a)(?<n>b)(?(<n>)\\k<n>)(?(R&n)c)", 0),
        ("(?(DEFINE)(?<a>a(*ACCEPT)))(?&a){0}(?&a){2,3}+", 0),
        ("(*napla:(?<=a|bc)(*THEN)x|y)(*naplb:a|bc)", 0),
    ];
    let table = CASES.iter().map(|&(p, o, _, _, _)| (p, o));
    for (pattern, options) in table.chain(extra.iter().copied()) {
        let prog = program(pattern, options);
        if let Err(e) = cg_pcre2::vm::verify(prog) {
            panic!("/{pattern}/ does not verify: {e:?}");
        }
    }
}

/// The `LookStart` kinds and polarities of a program, in order.
fn looks(prog: &cg_pcre2::vm::Program<u8>) -> Vec<(LookKind, bool)> {
    prog.insts
        .iter()
        .filter_map(|i| match *i {
            Inst::LookStart { look, .. } => Some((look.kind, look.negated)),
            _ => None,
        })
        .collect()
}

// A lookbehind whose branches step back different lengths becomes one
// positive lookbehind per branch inside a lookahead with the assertion's
// polarity; one whose branches agree stays a single lookbehind.
#[test]
fn lookbehind_shapes() {
    let behind = |min, max| LookKind::Behind { min, max };
    assert_eq!(looks(&program("(?<=ab|cd)x", 0)), [(behind(2, 2), false)]);
    assert_eq!(
        looks(&program("(?<!a|bc)x", 0)),
        [
            (LookKind::Ahead, true),
            (behind(1, 1), false),
            (behind(2, 2), false)
        ]
    );
    assert_eq!(
        looks(&program("(?<=ab?|c)x", 0)),
        [
            (LookKind::Ahead, false),
            (behind(1, 2), false),
            (behind(1, 1), false)
        ]
    );
    assert_eq!(looks(&program("(?<=ab?)x", 0)), [(behind(1, 2), false)]);
    // Upstream never measures a lookbehind inside a (?(DEFINE) within a
    // lookbehind: it matches forwards, as a lookahead does.
    assert_eq!(
        looks(&program("(?<=a(?(DEFINE)(?<=bc)))x", 0)),
        [(behind(1, 1), false), (LookKind::Ahead, false)]
    );
}

// (*THEN) markers go on the alternation a (*THEN) belongs to, and on no
// other.
#[test]
fn then_markers() {
    let count = |p: &str, verb: Verb| {
        program(p, 0)
            .insts
            .iter()
            .filter(|i| matches!(i, Inst::Verb { verb: v, .. } if *v == verb))
            .count()
    };
    let marks = |p: &str| (count(p, Verb::ThenBranch), count(p, Verb::ThenGroupEnd));
    assert_eq!(marks("a(*THEN)b|c|d"), (3, 1));
    assert_eq!(marks("a|b"), (0, 0));
    assert_eq!(marks("(?:a(*THEN)b)|c"), (2, 1));
    assert_eq!(marks("(?:a|b)(*THEN)c"), (0, 0));
    assert_eq!(marks("(?=a(*THEN)b)|c"), (0, 0));
    assert_eq!(marks("(?=a(*THEN)b|d)|c"), (2, 1));
    assert_eq!(marks("(?(1)a(*THEN)b|e)|c()"), (2, 1));
    assert_eq!(marks("x(?:a(*THEN)b|c)(?:d|e)"), (2, 1));
}

// Callout points carry upstream's numbers, strings, string offsets,
// pattern positions and next-item lengths (pcre2_callout_enumerate on
// PCRE2 10.49).
#[test]
fn callout_points() {
    let points = |p: &str, o: u32| -> Vec<(u32, Option<String>, usize, usize, usize)> {
        program(p, o)
            .callouts
            .iter()
            .map(|c: &CalloutPoint<u8>| {
                (
                    c.number,
                    c.string
                        .as_ref()
                        .map(|s| String::from_utf8_lossy(s).into_owned()),
                    c.string_offset,
                    c.pattern_position,
                    c.next_item_length,
                )
            })
            .collect()
    };
    let s = |t: &str| Some(t.to_owned());
    assert_eq!(
        points("(?C1)a(?C\"xy\"\"z\")b(?C{q})", 0),
        [
            (1, None, 0, 5, 1),
            (0, s("xy\"z"), 10, 17, 1),
            (0, s("q"), 22, 25, 0)
        ]
    );
    assert_eq!(
        points("a(?C)(?:b|c)(?C255)", 0),
        [(0, None, 0, 5, 3), (255, None, 0, 19, 0)]
    );
    assert_eq!(
        points("a(b|c)\\d", AUTO_CALLOUT),
        [
            (255, None, 0, 0, 1),
            (255, None, 0, 1, 1),
            (255, None, 0, 2, 1),
            (255, None, 0, 3, 1),
            (255, None, 0, 4, 1),
            (255, None, 0, 5, 1),
            (255, None, 0, 6, 2),
            (255, None, 0, 8, 0)
        ]
    );
    assert_eq!(points("(?(?C9)(?=a)ab|cd)", 0), [(9, None, 0, 7, 3)]);
    assert_eq!(
        points("(?(?C$abc$)(?=a)ab|cd)", 0),
        [(0, s("abc"), 6, 11, 3)]
    );
    // The callout comes before the condition's assertion.
    let prog = program("(?(?C9)(?=a)ab|cd)", 0);
    let first = prog
        .insts
        .iter()
        .position(|i| matches!(i, Inst::Callout(_) | Inst::LookStart { .. }));
    assert!(matches!(
        first.and_then(|i| prog.insts.get(i)),
        Some(Inst::Callout(0))
    ));
}

// A recursion target gets a GroupEnd before its Capture; calls point at
// the group's first instruction, and (?R) at 0 with a GroupEnd before
// Match. Uncalled groups get none.
#[test]
fn recursion_targets() {
    let prog = program("(a)(b(?1))(?R)?", 0);
    let ends: Vec<u32> = prog
        .insts
        .iter()
        .filter_map(|i| match *i {
            Inst::GroupEnd { group } => Some(group),
            _ => None,
        })
        .collect();
    assert_eq!(ends, [1, 0]);
    let targets: Vec<(u32, u32)> = prog
        .insts
        .iter()
        .filter_map(|i| match *i {
            Inst::Recurse { group, target, .. } => Some((group, target)),
            _ => None,
        })
        .collect();
    assert_eq!(targets, [(1, 0), (0, 0)]);
    assert!(matches!(prog.insts.first(), Some(Inst::RegSavePos { .. })));
    // A forward call into the second group of a (?| group calls the
    // first group with that number.
    let prog = program("(?1)(?|(a)|(b))", 0);
    let Some(&Inst::Recurse { target, .. }) = prog.insts.first() else {
        panic!("{:?}", prog.insts);
    };
    assert!(matches!(
        prog.insts
            .get(usize::try_from(target).unwrap_or(usize::MAX)),
        Some(Inst::RegSavePos { .. })
    ));
    let next = prog.insts.get(usize::try_from(target).unwrap_or(0) + 1);
    assert_eq!(next, Some(&Inst::Char(u32::from(b'a'))));
}

// Negative: a recursion that calls itself at the same position stops with
// PCRE2_ERROR_RECURSELOOP rather than running away, and deep recursion
// trips the depth limit instead of growing native stack.
#[test]
fn recursion_limits() {
    for (pattern, subject) in [("((?2))((?1)|a)", "a"), ("(?R)?x", "xx"), ("(a|(?R))", "b")] {
        let re = compile(pattern.as_bytes(), 0);
        assert_eq!(
            run_with(&re, subject.as_bytes(), &MatchOptions::default()),
            Err(codes::ERROR_RECURSELOOP),
            "{pattern}"
        );
    }
    let re = compile(b"^(a(?1)?b)$", 0);
    let mut subject = vec![b'a'; 5000];
    subject.extend(std::iter::repeat_n(b'b', 5000));
    let (ov, _) = run(&re, &subject);
    assert_eq!(
        ov.and_then(|o| o.first().copied().flatten()),
        Some((0, 10000))
    );
    let options = MatchOptions {
        limits: MatchLimits {
            depth_limit: 100,
            ..MatchLimits::default()
        },
        ..MatchOptions::default()
    };
    assert_eq!(
        run_with(&re, &subject, &options),
        Err(codes::ERROR_DEPTHLIMIT)
    );
    // Backreferences in a catastrophic loop stop at the match limit.
    let re = compile(b"^(a|\\1a)*(?:b|\\1)*$", 0);
    let options = MatchOptions {
        limits: MatchLimits {
            match_limit: 10_000,
            ..MatchLimits::default()
        },
        ..MatchOptions::default()
    };
    let mut subject = vec![b'a'; 40];
    subject.push(b'c');
    assert_eq!(
        run_with(&re, &subject, &options),
        Err(codes::ERROR_MATCHLIMIT)
    );
}

// Negative: the compile recursion guard sees assertions, atomic groups and
// conditional groups as one level each, as upstream's compile_regex does.
#[test]
fn recursion_guard_depths() {
    let deepest = |pattern: &str| {
        let max = Arc::new(AtomicU32::new(0));
        let seen = Arc::clone(&max);
        let options = CompileOptions {
            recursion_guard: Some(RecursionGuard::new(move |depth| {
                seen.fetch_max(depth, Ordering::Relaxed);
                false
            })),
            ..CompileOptions::default()
        };
        if let Err(e) = Regex::new(pattern.as_bytes(), &options) {
            panic!("{pattern}: {e:?}");
        }
        max.load(Ordering::Relaxed)
    };
    assert_eq!(deepest("(?=a)"), 1);
    assert_eq!(deepest("(?>(?<=a|bc))"), 2);
    assert_eq!(deepest("(?(?=(a))b)"), 3);
    assert_eq!(deepest("(?(1)(?!a))(b)"), 2);
    assert_eq!(deepest("(*scs:(1)(?>a))(b)"), 2);
    let stop = CompileOptions {
        recursion_guard: Some(RecursionGuard::new(|depth| depth > 2)),
        ..CompileOptions::default()
    };
    let err = Regex::new(b"(?(?=(a))b)", &stop).unwrap_err();
    assert_eq!(
        (err.code, err.offset),
        (codes::ERROR_PARENTHESES_STACK_CHECK, 0)
    );
}

// Negative: \\K inside an assertion is error 199 at the end of the
// pattern, as upstream's compile phase reports it, unless
// PCRE2_EXTRA_ALLOW_LOOKAROUND_BSK. A \\K reached through a call is the
// VM's (match time).
#[test]
fn backslash_k_in_lookaround() {
    for pattern in [
        "(?=a\\Kb)ab",
        "^abc(?<=b\\Kc)d",
        "(?(?=\\K)a)  ",
        "(?<=a|b\\K)c",
        "(*napla:\\K)",
        "(?=(?:a|\\K))",
        // Inside groups inside an assertion, and after an (*ACCEPT)
        // (#1406's count of open assertions, checked against 10.49).
        "((?=(a(\\K))))",
        "(?=a(*ACCEPT)\\K)",
        "(?(?=a\\K)b|c)",
        "(?<=(?=a)\\K)b",
        "(?<!a|b\\K)c",
        "(?:(*ACCEPT)|(?=\\K))",
        // Two assertions open, and one closed inside another.
        "(?=(?=a\\K))",
        "(?<=(?=a)(?!b\\K))",
        "(?=(?!a)(?=b)\\K)",
    ] {
        let err = Regex::new(pattern.as_bytes(), &CompileOptions::default()).unwrap_err();
        assert_eq!(
            (err.code, err.offset),
            (codes::ERROR_BACKSLASH_K_IN_LOOKAROUND, pattern.len()),
            "{pattern}"
        );
    }
    // Outside every assertion: after assertions close, in groups beside
    // them, and after an (*ACCEPT).
    for pattern in [
        "(?=a)\\Kb",
        "(?=(a))\\K",
        "(?<=a|bc)\\Kd",
        "(?:(?=a)(b)\\K)",
        "((?=a)(b(?=c)d)\\K)",
        "(?=a)(?=b)(?=c)\\K",
        "(?(?=a)\\Kb|c)",
        "(a(*ACCEPT))\\K",
        "((a)(*ACCEPT)\\K)b",
        "(?=(a)(*ACCEPT))(\\K)",
        "(?=(?=a))\\K",
    ] {
        assert!(
            Regex::new(pattern.as_bytes(), &CompileOptions::default()).is_ok(),
            "{pattern}"
        );
    }
    let options = CompileOptions {
        extra_options: EXTRA_ALLOW_LOOKAROUND_BSK,
        ..CompileOptions::default()
    };
    let re = match Regex::new(b"(?=a\\Kb)ab", &options) {
        Ok(re) => re,
        Err(e) => panic!("{e:?}"),
    };
    let pairs = 1;
    let mut ov = vec![UNSET; 2 * pairs];
    let mut st = MatchState::new();
    let out = re
        .match_at(b"ab", 0, &MatchOptions::default(), &mut st, &mut ov)
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(
        (out.status, ov.as_slice()),
        (MatchStatus::Matched, &[1, 2][..])
    );
    assert!(
        Regex::new(
            b"(?(DEFINE)(?<k>b\\K))a(?=(?&k))",
            &CompileOptions::default()
        )
        .is_ok()
    );
}

// Script runs (#107): the start in a register, the body, then the check;
// the atomic form checks after the atomic group, as upstream nests it.
#[test]
fn script_run_shapes() {
    let prog = program("(*sr:a)", 0);
    let reg = match prog.insts.first() {
        Some(&Inst::RegSavePos { reg }) => reg,
        other => panic!("{other:?}"),
    };
    assert_eq!(
        prog.insts.get(1..3),
        Some(&[Inst::Char(u32::from(b'a')), Inst::ScriptRun { reg }][..])
    );
    let prog = program("(*asr:a)", 0);
    assert_eq!(
        prog.insts.get(1..5),
        Some(
            &[
                Inst::AtomicStart,
                Inst::Char(u32::from(b'a')),
                Inst::AtomicEnd,
                Inst::ScriptRun { reg },
            ][..]
        )
    );
}

// Backreference flags: caseless comes from the options at the reference,
// a duplicated name is a list, and MATCH_UNSET_BACKREF reaches the VM.
#[test]
fn backref_instructions() {
    let prog = program("(a)(?i:\\1)\\1", 0);
    let refs: Vec<Inst> = prog
        .insts
        .iter()
        .copied()
        .filter(|i| matches!(i, Inst::Backref { .. } | Inst::BackrefList { .. }))
        .collect();
    assert_eq!(
        refs,
        [
            Inst::Backref {
                group: 1,
                caseless: true
            },
            Inst::Backref {
                group: 1,
                caseless: false
            }
        ]
    );
    let prog = program("(?J)(?<n>a)|(?<n>b)\\k<n>", CASELESS);
    assert!(
        prog.insts
            .iter()
            .any(|i| matches!(i, Inst::BackrefList { caseless: true, .. }))
    );
    assert_eq!(prog.lists, [vec![1, 2]]);
    let re = compile(b"(a)?\\1b", MATCH_UNSET_BACKREF);
    assert_eq!(run(&re, b"b").0, Some(vec![Some((0, 1))]));
    let re = compile(b"(a)?\\1b", 0);
    assert_eq!(run(&re, b"b").0, None);
    let re = compile("(?i)(\u{e9})\\1".as_bytes(), UTF);
    assert_eq!(
        run(&re, "\u{e9}\u{c9}".as_bytes()).0,
        Some(vec![Some((0, 4)), Some((0, 2))])
    );
}
