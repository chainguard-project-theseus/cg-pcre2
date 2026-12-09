//! Tests for the DFA matcher. The expected results are upstream's, taken
//! from PCRE2 10.49's testoutput6 (non-UTF) and testoutput7 (UTF); the
//! comments name the testinput line. Patterns whose results depend on
//! auto-possessification (#30) carry `NO_AUTO_POSSESS`, as testinput6 does
//! where it shows every match.

use super::*;
use crate::options::{CASELESS, EXTENDED, MULTILINE, NO_AUTO_POSSESS, NOTEMPTY, NOTEMPTY_ATSTART};
use crate::{MatchLimits, codes};

/// What a match printed, pcre2test-style.
#[derive(Debug, PartialEq, Eq)]
enum R {
    /// The matches, longest first.
    M(Vec<String>),
    /// More matches than the ovector holds; the longest ones.
    Over(Vec<String>),
    P(String),
    N,
    E(i32),
}

fn pat(p: &str, options: u32) -> DfaPattern {
    DfaPattern::new(p.as_bytes(), &CompileOptions::with_options(options))
        .unwrap_or_else(|e| panic!("{p}: compile error {e:?}"))
}

/// `\C` in UTF mode is a compile error (ABI-031).
fn refused(p: &str, options: u32) -> bool {
    DfaPattern::new(p.as_bytes(), &CompileOptions::with_options(options))
        .err()
        .map(|e| e.code)
        == Some(codes::ERROR_BACKSLASH_C_LIBRARY_DISABLED)
}

fn show(s: &[u8]) -> String {
    String::from_utf8_lossy(s).into_owned()
}

fn run_full(
    p: &DfaPattern,
    subject: &[u8],
    start: usize,
    options: MatchOptions,
    ws: &mut [i32],
    pairs: usize,
) -> R {
    let mut ov = vec![usize::MAX; pairs * 2];
    match p.dfa_match(subject, start, &options, ws, &mut ov, None) {
        Ok(o) => match o.status {
            MatchStatus::NoMatch => R::N,
            MatchStatus::Partial => R::P(show(&subject[ov[0]..ov[1]])),
            MatchStatus::Matched => {
                let n = if o.count == 0 {
                    pairs
                } else {
                    o.count as usize
                };
                let v = (0..n)
                    .map(|i| show(&subject[ov[2 * i]..ov[2 * i + 1]]))
                    .collect();
                if o.count == 0 { R::Over(v) } else { R::M(v) }
            }
        },
        Err(e) => R::E(e.code),
    }
}

fn run_opts(p: &DfaPattern, subject: &[u8], options: u32) -> R {
    let mut ws = vec![0i32; 1000];
    run_full(
        p,
        subject,
        0,
        MatchOptions::with_options(options),
        &mut ws,
        15,
    )
}

fn run(p: &DfaPattern, subject: &str) -> R {
    run_opts(p, subject.as_bytes(), 0)
}

fn m(v: &[&str]) -> R {
    R::M(v.iter().map(|s| s.to_string()).collect())
}

#[test]
fn simple_matches() {
    // testinput6:9-21
    assert_eq!(run(&pat("abc", 0), "abc"), m(&["abc"]));
    let p = pat("ab*c", 0);
    assert_eq!(run(&p, "abbbbc"), m(&["abbbbc"]));
    assert_eq!(run(&p, "ac"), m(&["ac"]));
    let p = pat("ab+c", 0);
    assert_eq!(run(&p, "abbbbbbc"), m(&["abbbbbbc"]));
    assert_eq!(run(&p, "ac"), R::N);
    // testinput6:30: every match at the first start position, longest
    // first.
    let p = pat("(a|abcd|african)", 0);
    assert_eq!(run(&p, "a"), m(&["a"]));
    assert_eq!(run(&p, "abcd"), m(&["abcd", "a"]));
    assert_eq!(run(&p, "african"), m(&["african", "a"]));
}

#[test]
fn all_matches_and_ovector_overflow() {
    // testinput6:24-28
    let p = pat("a*", NO_AUTO_POSSESS);
    assert_eq!(run(&p, "a"), m(&["a", ""]));
    let mut ws = vec![0i32; 1000];
    let r = run_full(&p, &[b'a'; 30], 0, MatchOptions::default(), &mut ws, 10);
    let want: Vec<String> = (21..=30).rev().map(|n| "a".repeat(n)).collect();
    assert_eq!(r, R::Over(want));
    assert_eq!(run_opts(&p, &[b'a'; 30], DFA_SHORTEST), m(&[""]));
    let p = pat("ab+", NO_AUTO_POSSESS);
    assert_eq!(run(&p, "abbb"), m(&["abbb", "abb", "ab"]));
}

#[test]
fn anchors_and_newlines() {
    // testinput6:35-60
    let p = pat("^abc", 0);
    assert_eq!(run(&p, "abcdef"), m(&["abc"]));
    assert_eq!(run(&p, "xyz\nabc"), R::N);
    let p = pat("^abc", MULTILINE);
    assert_eq!(run(&p, "xyz\nabc"), m(&["abc"]));
    assert_eq!(run(&pat("\\Aabc", MULTILINE), "xyz\nabc"), R::N);
    // \G is the start offset.
    let p = pat("\\Gabc", 0);
    let mut ws = vec![0i32; 100];
    let r = run_full(&p, b"xyzabc", 3, MatchOptions::default(), &mut ws, 2);
    assert_eq!(r, m(&["abc"]));
    assert_eq!(run(&p, "xyzabc"), R::N);
    // testinput6:120-128
    let p = pat("a\\d\\Z", 0);
    assert_eq!(run(&p, "ba0\n"), m(&["a0"]));
    assert_eq!(run(&p, "ba0\ncd"), R::N);
    assert_eq!(run(&pat("x.y", 0), "x\ny"), R::N);
}

#[test]
fn lookaround_and_atomic_groups() {
    // testinput6 /a(?!b)./ and friends
    assert_eq!(run(&pat("a(?!b).", 0), "abad"), m(&["ad"]));
    assert_eq!(run(&pat("a(?=c|d).", 0), "abad"), m(&["ad"]));
    let p = pat("(?<!bar)foo", 0);
    assert_eq!(run(&p, "catfood"), m(&["foo"]));
    assert_eq!(run(&p, "barfoo"), R::N);
    assert_eq!(run(&pat("(?<=a|bc)x", 0), "bcx"), m(&["x"]));
    // testinput6:613
    let p = pat("^(?>a*)\\d", 0);
    assert_eq!(run(&p, "aaaa9876"), m(&["aaaa9"]));
    assert_eq!(run(&p, "aaaa"), R::N);
    // testinput6 /(?>(\.\d\d[1-9]?))\d+/, without auto-possessification.
    assert_eq!(
        run(
            &pat("(?>(\\.\\d\\d[1-9]?))\\d+", NO_AUTO_POSSESS),
            "1.230003938"
        ),
        m(&[
            ".230003938",
            ".23000393",
            ".2300039",
            ".230003",
            ".23000",
            ".2300",
            ".230"
        ])
    );
    // A possessive group repeat.
    assert_eq!(run(&pat("(?:ab)*+b", 0), "ababb"), m(&["ababb"]));
    assert_eq!(run(&pat("(?:ab)*+ab", 0), "abab"), R::N);
}

#[test]
fn conditions_and_recursion() {
    // testinput6:637
    let p = pat("^(?(?=abc)\\w{3}:|\\d\\d)$", 0);
    assert_eq!(run(&p, "abc:"), m(&["abc:"]));
    assert_eq!(run(&p, "12"), m(&["12"]));
    assert_eq!(run(&p, "123"), R::N);
    // testinput6:620
    let p = pat("< (?: (?(R) \\d++  | [^<>]*+) | (?R)) * >", EXTENDED);
    assert_eq!(run(&p, "<abc <123> hij>"), m(&["<abc <123> hij>"]));
    assert_eq!(run(&p, "<abc <def> hij>"), m(&["<def>"]));
    // testinput6:4944
    assert_eq!(run(&pat("^(a(?2))(b)(?1)", 0), "abbab"), m(&["abbab"]));
    // A DEFINE group is skipped but callable.
    let p = pat("(?(DEFINE)(?<d>\\d+))x(?&d)y", 0);
    assert_eq!(run(&p, "x12y"), m(&["x12y"]));
}

#[test]
fn utf_and_unicode() {
    // testinput7:7-24
    assert_eq!(run(&pat("\\x{100}ab", UTF), "\u{100}ab"), m(&["\u{100}ab"]));
    let p = pat("a\\x{100}+b", UTF);
    assert_eq!(run(&p, "a\u{100}\u{100}b"), m(&["a\u{100}\u{100}b"]));
    assert_eq!(run(&p, "ab"), R::N);
    // testinput7 /\bX/utf
    let p = pat("\\bX", UTF);
    assert_eq!(run(&p, "\u{300}Xoanon"), m(&["X"]));
    assert_eq!(run(&p, "YXoanon"), R::N);
    // testinput7:2114: \X takes a whole grapheme cluster.
    let p = pat("^\\X", UTF);
    assert_eq!(run(&p, "A\u{300}BC"), m(&["A\u{300}"]));
    assert_eq!(
        run(&p, "A\u{300}\u{301}\u{302}BC"),
        m(&["A\u{300}\u{301}\u{302}"])
    );
    assert_eq!(
        run(
            &pat("^(\\X*)C", UTF),
            "A\u{300}\u{301}\u{302}BCA\u{300}\u{301}"
        ),
        m(&["A\u{300}\u{301}\u{302}BC"])
    );
    // Regional Indicators pair up: \X takes the first two of three, which
    // counts the indicators before the second through `char_before`.
    assert_eq!(
        run(&p, "\u{1F1E6}\u{1F1E7}\u{1F1E8}"),
        m(&["\u{1F1E6}\u{1F1E7}"])
    );
    // Caseless sets: K, k and the Kelvin sign.
    let p = pat("k+x", UTF | CASELESS);
    assert_eq!(run(&p, "Kk\u{212a}x"), m(&["Kk\u{212a}x"]));
    // \R takes CRLF as one item.
    assert_eq!(run(&pat("a\\Rb", 0), "a\r\nb"), m(&["a\r\nb"]));
}

#[test]
fn partial_matching_and_restart() {
    let p = pat("abc", 0);
    assert_eq!(run_opts(&p, b"xab", PARTIAL_SOFT), R::P("ab".into()));
    assert_eq!(run_opts(&p, b"xab", PARTIAL_HARD), R::P("ab".into()));
    // testinput6:484: restart from the workspace a partial match left.
    let p = pat("^abcdef", 0);
    let mut ws = vec![0i32; 1000];
    let ps = MatchOptions::with_options(PARTIAL_SOFT);
    assert_eq!(run_full(&p, b"abc", 0, ps, &mut ws, 15), R::P("abc".into()));
    let restart = MatchOptions::with_options(DFA_RESTART);
    assert_eq!(run_full(&p, b"def", 0, restart, &mut ws, 15), m(&["def"]));
    // testinput6:488: a lookbehind across the restart.
    let p = pat("(?<=foo)bar", 0);
    // The partial match starts at "b"; the lookbehind inspected "foo".
    assert_eq!(run_full(&p, b"foob", 2, ps, &mut ws, 15), R::P("b".into()));
    let o = MatchOptions::with_options(PARTIAL_SOFT | DFA_RESTART);
    assert_eq!(run_full(&p, b"foobar...", 4, o, &mut ws, 15), m(&["ar"]));
    // Hard partial at the end beats a complete match.
    let p = pat("abc|abcd", 0);
    assert_eq!(run_opts(&p, b"abc", PARTIAL_HARD), R::P("abc".into()));
    assert_eq!(run_opts(&p, b"abc", PARTIAL_SOFT), m(&["abc"]));
}

// Upstream quirks, checked against pcre2test 10.49 with -dfa.
#[test]
fn upstream_quirks() {
    // An empty possessive group repeat that is not the last state waits
    // one character before the rest of the pattern runs.
    let p = pat("(?:(?:ab)*+c|x)", 0);
    assert_eq!(run(&p, "c"), R::N);
    assert_eq!(run(&p, "xc"), m(&["xc", "x"]));
    assert_eq!(run(&pat("(?:x|(?:ab)*+c)", 0), "c"), m(&["c"]));
    // A repeated `.` takes characters above 255 without the newline test;
    // a single one does not.
    let p = pat("a.*b", UTF | crate::options::NO_AUTO_POSSESS);
    let mut nl_any = CompileOptions::with_options(UTF);
    nl_any.newline = 4;
    let p_any = DfaPattern::new(b"a.*b", &nl_any).unwrap();
    assert_eq!(run(&p, "a\u{2029}b"), m(&["a\u{2029}b"]));
    assert_eq!(run(&p_any, "a\u{2029}b"), m(&["a\u{2029}b"]));
    let single = DfaPattern::new(b"a.b", &nl_any).unwrap();
    assert_eq!(run(&single, "a\u{2029}b"), R::N);
    // A loop of empty possessive matches ends at the match limit.
    let p = pat("(?:(?:a)*+)*", 0);
    let mut options = MatchOptions::default();
    options.limits.match_limit = 1000;
    let mut ws = vec![0i32; 1000];
    assert_eq!(
        run_full(&p, b"aab", 0, options, &mut ws, 2),
        R::E(codes::ERROR_MATCHLIMIT)
    );
}

#[test]
fn notempty_and_endanchored() {
    let p = pat("a*", NO_AUTO_POSSESS);
    assert_eq!(run_opts(&p, b"aa", NOTEMPTY), m(&["aa", "a"]));
    assert_eq!(run_opts(&p, b"b", NOTEMPTY), R::N);
    // Not empty at the start offset; an empty match later is fine.
    assert_eq!(run_opts(&p, b"b", NOTEMPTY_ATSTART), m(&[""]));
    // testinput6 /abc|bcd/endanchored
    let p = pat("abc|bcd", ENDANCHORED);
    assert_eq!(run(&p, "xyzabcd"), m(&["bcd"]));
    assert_eq!(run(&p, "xyzabcdef"), R::N);
}

#[test]
fn callouts() {
    // testinput6:423: the trace shows state order, as upstream's.
    let p = pat("(ab|cd){3,4}", crate::options::AUTO_CALLOUT);
    let mut trace = Vec::new();
    let mut cb = |b: &DfaCalloutBlock<'_>| {
        trace.push((b.pattern_position, b.current_position));
        0
    };
    let mut ws = vec![0i32; 1000];
    let mut ov = vec![0usize; 30];
    let o = p
        .dfa_match(
            b"ababab",
            0,
            &MatchOptions::default(),
            &mut ws,
            &mut ov,
            Some(&mut cb),
        )
        .unwrap();
    assert_eq!((o.status, o.count), (MatchStatus::Matched, 1));
    assert_eq!(&ov[..2], &[0, 6]);
    let want = [
        (0, 0),
        (1, 0),
        (4, 0),
        (2, 1),
        (3, 2),
        (1, 2),
        (4, 2),
        (2, 3),
        (3, 4),
        (1, 4),
        (4, 4),
        (2, 5),
        (3, 6),
        (12, 6),
        (1, 6),
        (4, 6),
    ];
    assert_eq!(trace, want);

    // A positive return fails that path; a negative one ends the match.
    let p = pat("a(?C1)b|ac", 0);
    let mut fail = |_: &DfaCalloutBlock<'_>| 1;
    let r = p.dfa_match(
        b"ab",
        0,
        &MatchOptions::default(),
        &mut ws,
        &mut ov,
        Some(&mut fail),
    );
    assert_eq!(r.unwrap().status, MatchStatus::NoMatch);
    let mut abort = |b: &DfaCalloutBlock<'_>| {
        assert_eq!(b.number, 1);
        -37
    };
    let r = p.dfa_match(
        b"ab",
        0,
        &MatchOptions::default(),
        &mut ws,
        &mut ov,
        Some(&mut abort),
    );
    assert_eq!(r.unwrap_err().code, -37);
    // String callouts carry their text and offset.
    let p = pat("x(?C'hi')y", 0);
    let mut seen = None;
    let mut s = |b: &DfaCalloutBlock<'_>| {
        seen = Some((b.number, b.string.map(<[u8]>::to_vec), b.string_offset));
        0
    };
    p.dfa_match(
        b"xy",
        0,
        &MatchOptions::default(),
        &mut ws,
        &mut ov,
        Some(&mut s),
    )
    .unwrap();
    assert_eq!(seen, Some((0, Some(b"hi".to_vec()), 5)));
}

// Negative: what the DFA cannot run fails with upstream's codes when a
// state reaches it.
#[test]
fn unsupported_items() {
    let uitem = R::E(codes::ERROR_DFA_UITEM);
    // A backreference.
    assert_eq!(run(&pat("(a)\\1", 0), "aa"), uitem);
    // testinput6:6862
    assert_eq!(run(&pat("abc\\K123", 0), "xyzabc123pqr"), uitem);
    // testinput6:6978
    assert_eq!(run(&pat("^(?!a(*SKIP)b)", 0), "ac"), uitem);
    assert_eq!(run(&pat("a(*COMMIT)b", 0), "ab"), uitem);
    assert_eq!(run(&pat("a(*MARK:x)b", 0), "ab"), uitem);
    assert_eq!(run(&pat("(*napla:a)a", 0), "a"), uitem);
    assert_eq!(run(&pat("(?<=ab?)c", 0), "abc"), uitem);
    // `\C` in UTF mode does not compile (ABI-031).
    assert!(refused("a\\Cb", UTF));
    // \C outside UTF mode is any code unit.
    assert_eq!(run(&pat("a\\Cb", 0), "axb"), m(&["axb"]));
    // testinput6:5925
    assert_eq!(
        run(&pat("^(?(2)a|(1)(2))+$", 0), "123a"),
        R::E(codes::ERROR_DFA_UCOND)
    );
    // testinput6:7201
    assert_eq!(
        run(&pat("((?(R2)a+|(?1)b))()", 0), "aaaabcde"),
        R::E(codes::ERROR_DFA_UCOND)
    );
    // Not reached: no error.
    assert_eq!(run(&pat("x(a)\\1", 0), "aa"), R::N);
    // testinput1:6346: (*FAIL:NAME) is a mark and a fail.
    assert_eq!(run(&pat("a(*F:X)b", 0), "abc"), uitem);
    // testinput4:2865: a condition with a variable-length lookbehind.
    assert_eq!(
        run(&pat("(?(?<=\\x{e1}b?c)d|\\x{e8})", UTF), "\u{e1}cd\u{e8}"),
        uitem
    );
    // (*FAIL) is supported.
    assert_eq!(run(&pat("a(*FAIL)|b", 0), "a"), R::N);
    assert_eq!(run(&pat("a(*FAIL)|b", 0), "b"), m(&["b"]));
}

// Negative: argument errors are refused before matching and write
// nothing.
#[test]
fn argument_checks() {
    let p = pat("abc", 0);
    let mut ov = [7usize; 4];
    let mut ws = vec![0i32; 100];
    let call = |subject: &[u8], start, options: u32, ws: &mut [i32], ov: &mut [usize]| {
        p.dfa_match(
            subject,
            start,
            &MatchOptions::with_options(options),
            ws,
            ov,
            None,
        )
        .unwrap_err()
        .code
    };
    assert_eq!(
        call(b"abc", 0, 0x100_0000, &mut ws, &mut ov),
        codes::ERROR_BADOPTION
    );
    // A tiny workspace.
    let mut small = [0i32; MIN_WORKSPACE - 1];
    assert_eq!(
        call(b"abc", 0, 0, &mut small, &mut ov),
        codes::ERROR_DFA_WSSIZE
    );
    assert_eq!(call(b"abc", 4, 0, &mut ws, &mut ov), codes::ERROR_BADOFFSET);
    assert_eq!(
        call(b"abc", 0, PARTIAL_SOFT | ENDANCHORED, &mut ws, &mut ov),
        codes::ERROR_BADOPTION
    );
    assert_eq!(ov, [7; 4]);
    let inv = pat("abc", MATCH_INVALID_UTF);
    assert_eq!(
        inv.dfa_match(b"abc", 0, &MatchOptions::default(), &mut ws, &mut ov, None)
            .unwrap_err()
            .code,
        codes::ERROR_DFA_UINVALID_UTF
    );
    let mut limited = MatchOptions::default();
    limited.limits.offset_limit = 1;
    assert_eq!(
        p.dfa_match(b"abc", 0, &limited, &mut ws, &mut ov, None)
            .unwrap_err()
            .code,
        codes::ERROR_BADOFFSETLIMIT
    );
    // Invalid UTF in the subject.
    let u = pat("a", UTF);
    let e = u
        .dfa_match(
            b"xa\xff",
            0,
            &MatchOptions::default(),
            &mut ws,
            &mut ov,
            None,
        )
        .unwrap_err();
    assert_eq!((e.code, e.offset), (codes::ERROR_UTF8_ERR21, 2));
    let e = u
        .dfa_match(
            "\u{100}".as_bytes(),
            1,
            &MatchOptions::default(),
            &mut ws,
            &mut ov,
            None,
        )
        .unwrap_err();
    assert_eq!(e.code, codes::ERROR_BADUTFOFFSET);
    assert_eq!(ov, [7; 4]);
}

// Negative: a full workspace is PCRE2_ERROR_DFA_WSSIZE, never a short
// buffer.
#[test]
fn workspace_size() {
    // 20 words hold 3 states per vector.
    let p = pat("a|b|c|d|e", 0);
    let mut ws = vec![0i32; MIN_WORKSPACE];
    let r = run_full(&p, b"e", 0, MatchOptions::default(), &mut ws, 2);
    assert_eq!(r, R::E(codes::ERROR_DFA_WSSIZE));
    let mut ws = vec![0i32; 40];
    let r = run_full(&p, b"e", 0, MatchOptions::default(), &mut ws, 2);
    assert_eq!(r, m(&["e"]));
    // testinput6:2130: upstream nests optional group copies, so 300 of
    // them fit in pcre2test's 1000 words.
    let p = pat("word (?:[a-zA-Z0-9]+ ){0,300}otherword", 0);
    let subject =
        "word cat dog elephant mussel cow horse canary baboon snake shark the quick brown fox";
    assert_eq!(run(&p, subject), R::N);
    // A nested match has upstream's own 1000-word workspace.
    let p = pat("(?=(a|b|c|d|e|f|g|h)*)", 0);
    assert_eq!(run(&p, "abc"), m(&[""]));
}

// Negative: a restart needs the states a partial match left.
#[test]
fn bad_restart() {
    let p = pat("abcdef", 0);
    let restart = MatchOptions::with_options(DFA_RESTART);
    let bad = R::E(codes::ERROR_DFA_BADRESTART);
    // testinput6:4767: pcre2test's -1 in word 0.
    let mut ws = vec![0i32; 1000];
    ws[0] = -1;
    assert_eq!(run_full(&p, b"abc", 0, restart, &mut ws, 2), bad);
    let mut ws = vec![0i32; 1000];
    assert_eq!(run_full(&p, b"abc", 0, restart, &mut ws, 2), bad);
    // A state count beyond one vector.
    ws[1] = 500;
    assert_eq!(run_full(&p, b"abc", 0, restart, &mut ws, 2), bad);
    // Upstream reads the states unchecked; cg-pcre2 refuses a state that is
    // not one of this pattern's ops.
    let ps = MatchOptions::with_options(PARTIAL_SOFT);
    assert_eq!(run_full(&p, b"abc", 0, ps, &mut ws, 2), R::P("abc".into()));
    let which = usize::try_from(ws[0]).unwrap();
    let base = 2 + which * 3 * 166;
    for off in [0, i32::MAX, -i32::MAX, 10_000] {
        let mut w = ws.clone();
        w[base] = off;
        assert_eq!(run_full(&p, b"def", 0, restart, &mut w, 2), bad, "{off}");
    }
    let mut w = ws.clone();
    w[base + 1] = -1;
    assert_eq!(run_full(&p, b"def", 0, restart, &mut w, 2), bad);
    assert_eq!(run_full(&p, b"def", 0, restart, &mut ws, 2), m(&["def"]));
}

// Negative: the limits trip with upstream's codes (testinput6:4929-4943).
#[test]
fn limits() {
    let deep = format!("a{}[00]", "[00](".repeat(23));
    let deep = deep.as_bytes();
    let p = pat("(*LIMIT_DEPTH=100)^((.)(?1)|.)$", 0);
    assert_eq!(run_opts(&p, deep, 0), R::E(codes::ERROR_DEPTHLIMIT));
    let p = pat("(*LIMIT_HEAP=0)^((.)(?1)|.)$", 0);
    assert_eq!(run_opts(&p, deep, 0), R::E(codes::ERROR_HEAPLIMIT));
    let p = pat("(*LIMIT_HEAP=50000)^((.)(?1)|.)$", 0);
    assert_eq!(run_opts(&p, deep, 0), R::M(vec![show(deep)]));
    // match_limit counts nested matches, as upstream's find_limits shows
    // (testinput6:4944: minimum 4, depth 2).
    let p = pat("^(a(?2))(b)(?1)", 0);
    let with = |match_limit, depth_limit| {
        let options = MatchOptions {
            options: 0,
            limits: MatchLimits {
                match_limit,
                depth_limit,
                ..MatchLimits::default()
            },
        };
        let mut ws = vec![0i32; 1000];
        run_full(&p, b"abbab", 0, options, &mut ws, 2)
    };
    assert_eq!(with(4, 100), m(&["abbab"]));
    assert_eq!(with(3, 100), R::E(codes::ERROR_MATCHLIMIT));
    assert_eq!(with(100, 2), m(&["abbab"]));
    assert_eq!(with(100, 1), R::E(codes::ERROR_DEPTHLIMIT));
}

// Nested assertions run on the explicit frame stack, not the Rust stack.
#[test]
fn deep_nesting_uses_no_native_recursion() {
    let depth = 200;
    let pattern = format!("{}a{}", "(?=".repeat(depth), ")".repeat(depth));
    let options = CompileOptions {
        parens_nest_limit: 1000,
        ..CompileOptions::default()
    };
    let p = DfaPattern::new(pattern.as_bytes(), &options).unwrap();
    let mut ws = vec![0i32; 100];
    let mut ov = [0usize; 2];
    let r = std::thread::Builder::new()
        .stack_size(64 * 1024)
        .spawn(move || {
            p.dfa_match(b"a", 0, &MatchOptions::default(), &mut ws, &mut ov, None)
                .map(|o| o.status)
        })
        .unwrap()
        .join()
        .unwrap();
    assert_eq!(r, Ok(MatchStatus::Matched));
}

// Negative: group repeats are copied, but a program past MAX_OPS fails
// instead of growing without bound.
#[test]
fn program_size_is_bounded() {
    let e = DfaPattern::new(
        b"((((a)){0,200}){0,200}){0,200}",
        &CompileOptions::default(),
    )
    .unwrap_err();
    assert_eq!(e.code, codes::ERROR_HEAP_FAILED);
}

#[test]
fn regex_entry_point() {
    let re = Regex::new(b"a(b|bc)", &CompileOptions::default()).unwrap();
    let mut ws = vec![0i32; 100];
    let mut ov = vec![0usize; 6];
    let o = dfa_match(
        &re,
        b"xabcd",
        0,
        &MatchOptions::default(),
        &mut ws,
        &mut ov,
        None,
    )
    .unwrap();
    assert_eq!(
        (o.status, o.count, o.startchar),
        (MatchStatus::Matched, 2, 1)
    );
    assert_eq!(&ov[..4], &[1, 4, 1, 3]);
    // Negative: the argument checks run before the pattern is compiled.
    let e = dfa_match(
        &re,
        b"x",
        0,
        &MatchOptions::default(),
        &mut ws[..5],
        &mut ov,
        None,
    )
    .unwrap_err();
    assert_eq!(e.code, codes::ERROR_DFA_WSSIZE);
    let e = dfa_match(
        &re,
        b"x",
        0,
        &MatchOptions::with_options(DFA_RESTART | PARTIAL_HARD | 0x8000),
        &mut ws,
        &mut ov,
        None,
    )
    .unwrap_err();
    assert_eq!(e.code, codes::ERROR_BADOPTION);
}

/// The start positions of the callouts an auto-callout run of `p` on
/// `subject` reaches (one per attempt and item), and the result.
fn callout_starts(p: &DfaPattern, subject: &[u8], options: u32) -> (Vec<usize>, R) {
    let mut starts = Vec::new();
    let mut cb = |b: &DfaCalloutBlock<'_>| {
        starts.push(b.start_match);
        0
    };
    let mut ws = vec![0i32; 1000];
    let mut ov = vec![0usize; 2];
    let r = match p.dfa_match(
        subject,
        0,
        &MatchOptions::with_options(options),
        &mut ws,
        &mut ov,
        Some(&mut cb),
    ) {
        Ok(o) if o.status == MatchStatus::Matched => m(&[&show(&subject[ov[0]..ov[1]])]),
        Ok(o) if o.status == MatchStatus::Partial => R::P(show(&subject[ov[0]..ov[1]])),
        Ok(_) => R::N,
        Err(e) => R::E(e.code),
    };
    starts.dedup();
    (starts, r)
}

#[test]
fn start_of_match_optimizations() {
    use crate::options::{AUTO_CALLOUT, NO_START_OPTIMIZE};
    // testinput6 /xyz/auto_callout: the first code unit skips to the "x",
    // and without one (or the required "z") there is no attempt at all.
    let p = pat("xyz", AUTO_CALLOUT);
    assert_eq!(callout_starts(&p, b"abcxyz", 0), (vec![3], m(&["xyz"])));
    assert_eq!(callout_starts(&p, b"abc", 0), (vec![], R::N));
    assert_eq!(callout_starts(&p, b"abcxypqr", 0), (vec![], R::N));
    // Partial matching neither stops at a missing first unit nor checks
    // the required unit.
    assert_eq!(
        callout_starts(&p, b"abcxy", PARTIAL_HARD),
        (vec![3], R::P("xy".into()))
    );
    // Off with PCRE2_NO_START_OPTIMIZE and (*NO_START_OPT): every start.
    let all = vec![0, 1, 2, 3, 4, 5, 6, 7, 8];
    let p = pat("xyz", AUTO_CALLOUT | NO_START_OPTIMIZE);
    assert_eq!(callout_starts(&p, b"abcxypqr", 0), (all.clone(), R::N));
    let p = pat("(*NO_START_OPT)xyz", AUTO_CALLOUT);
    assert_eq!(callout_starts(&p, b"abcxypqr", 0), (all, R::N));
    // The start bitmap and the minimum length.
    let p = pat("[yz]ab", AUTO_CALLOUT);
    assert_eq!(callout_starts(&p, b"xxzab", 0), (vec![2], m(&["zab"])));
    assert_eq!(callout_starts(&p, b"xxz", 0), (vec![], R::N));
    // A caseless first code unit finds either case.
    let p = pat("x", AUTO_CALLOUT | CASELESS);
    assert_eq!(callout_starts(&p, b"abX", 0), (vec![2], m(&["X"])));
}

#[test]
fn start_optimizations_are_off_for_a_restart() {
    // The restart continues where the partial match stopped, even though
    // the rest of the subject has no "a" (the first code unit).
    let p = pat("abc", 0);
    let mut ws = vec![0i32; 100];
    let r = run_full(
        &p,
        b"ab",
        0,
        MatchOptions::with_options(PARTIAL_HARD),
        &mut ws,
        2,
    );
    assert_eq!(r, R::P("ab".into()));
    let r = run_full(
        &p,
        b"c",
        0,
        MatchOptions::with_options(DFA_RESTART),
        &mut ws,
        2,
    );
    assert_eq!(r, m(&["c"]));
}

#[test]
fn multiline_start_skips_the_lf_of_a_crlf() {
    // testinput6 /(?m)^$|^\r\n/g,newline=any: a start-of-line pattern
    // under NEWLINE_ANY or ANYCRLF never starts between CR and LF.
    for newline in [4, 5] {
        let mut o = CompileOptions::with_options(MULTILINE);
        o.newline = newline;
        let p = DfaPattern::new(b"^$|^\\r\\n", &o).unwrap();
        let mut ws = vec![0i32; 100];
        let r = run_full(&p, b"abc\r\n\r\n", 1, MatchOptions::default(), &mut ws, 3);
        assert_eq!(r, m(&["\r\n", ""]), "newline {newline}");
    }
    // NEWLINE_LF: the first line start is after the LF, where `$` does not
    // match (a CR follows).
    let p = pat("^$|^\\r\\n", MULTILINE);
    let mut ws = vec![0i32; 100];
    let r = run_full(&p, b"abc\r\n\r\n", 1, MatchOptions::default(), &mut ws, 3);
    assert_eq!(r, m(&["\r\n"]));
}

#[test]
fn no_linear_extra_option_is_accepted() {
    // CG_PCRE2_EXTRA_NO_LINEAR picks the backtracking matcher for
    // pcre2_match; the DFA compiles such a pattern as any other.
    let mut o = CompileOptions {
        extra_options: crate::options::CG_PCRE2_EXTRA_NO_LINEAR,
        ..CompileOptions::default()
    };
    let p = DfaPattern::new(b"a+", &o).unwrap();
    assert_eq!(run(&p, "xaa"), m(&["aa"]));
    // Negative: an undefined extra bit is still refused.
    o.extra_options = 0x2000_0000;
    let e = DfaPattern::new(b"a+", &o).unwrap_err();
    assert_eq!(e.code, codes::ERROR_BAD_OPTIONS);
}

/// A DFA match from `start` with `options`: the result and the leftmost
/// code unit inspected (`allusedtext`'s start).
fn run_left(p: &DfaPattern, subject: &[u8], start: usize, options: u32) -> (R, usize) {
    let mut ws = vec![0i32; 1000];
    let mut ov = vec![usize::MAX; 30];
    let o = MatchOptions::with_options(options);
    let left = p
        .dfa_match(subject, start, &o, &mut ws, &mut ov, None)
        .map_or(usize::MAX, |o| o.leftchar);
    let r = run_full(p, subject, start, o, &mut ws, 15);
    (r, left)
}

// #282: upstream's backward-assertion start reads the step back of an
// empty branch (which has no OP_REVERSE) from the next op's link, so it
// steps back that many characters (as far as it can) before it holds the
// branch for them again. The leftmost inspected character moves back,
// which makes a partial match at the end possible, and the empty branch
// is no longer an empty match under PCRE2_NOTEMPTY. Checked against
// pcre2test 10.49 with -dfa.
#[test]
fn empty_lookbehind_steps_back() {
    // The fuzz/diff reproducer: x, offset 1, hard partial.
    let p = pat("(?<=)a", 0);
    assert_eq!(
        run_left(&p, b"x", 1, PARTIAL_HARD),
        (R::P(String::new()), 0)
    );
    assert_eq!(
        run_left(&p, b"x", 1, PARTIAL_SOFT),
        (R::P(String::new()), 0)
    );
    let p = pat("(?<=)a", crate::options::NO_START_OPTIMIZE);
    assert_eq!(
        run_left(&p, b"x", 1, PARTIAL_HARD),
        (R::P(String::new()), 0)
    );
    let p = pat("(*plb:)a", 0);
    assert_eq!(
        run_left(&p, b"x", 1, PARTIAL_HARD),
        (R::P(String::new()), 0)
    );
    // `(?<=)` steps back 3 (its Ket's link), in characters.
    let p = pat("(?<=)c", 0);
    assert_eq!(run_left(&p, b"xyzabc", 0, 0), (m(&["c"]), 2));
    assert_eq!(
        run_left(&p, b"xyzabc", 6, PARTIAL_HARD),
        (R::P(String::new()), 3)
    );
    let p = pat("(?<=)c", UTF);
    let s = "\u{1000}\u{1000}\u{1000}c".as_bytes();
    assert_eq!(run_left(&p, s, 0, 0), (m(&["c"]), 0));
    // An empty branch beside others: upstream steps back by the next
    // Alt's or the Ket's link (here to 0), cg-pcre2 by 3 (design 4.5). The
    // matches are the same.
    for p in ["(?<=|ab)c", "(?<=ab|)c"] {
        let p = pat(p, 0);
        assert_eq!(run_left(&p, b"xyzabc", 0, 0), (m(&["c"]), 2));
        assert_eq!(
            run_left(&p, b"xyzab", 5, PARTIAL_HARD).0,
            R::P(String::new())
        );
    }
    // Other zero-length branches step back too.
    let p = pat("(?<=\\b)c", 0);
    assert_eq!(
        run_left(&p, b"xyzab ", 6, PARTIAL_HARD).0,
        R::P(String::new())
    );
    assert_eq!(run_opts(&p, b"xyzabc", 0), R::N);
    assert_eq!(run_opts(&p, b"xyzab c", 0), m(&["c"]));
    // Nested: the inner empty lookbehind steps back from the outer one's
    // start.
    let p = pat("(?<=(?<=)x)c", 0);
    assert_eq!(
        run_left(&p, b"yyyx", 4, PARTIAL_HARD),
        (R::P(String::new()), 0)
    );
    // PCRE2_NOTEMPTY: the empty branch matches when it could step back.
    let p = pat("(?<=)a", 0);
    assert_eq!(run_opts(&p, b"xa", NOTEMPTY), m(&["a"]));
    assert_eq!(run_opts(&p, b"a", NOTEMPTY), R::N);
    assert_eq!(run_opts(&p, b"xa", NOTEMPTY_ATSTART), m(&["a"]));
    assert_eq!(run_opts(&p, b"a", NOTEMPTY_ATSTART), R::N);
    let p = pat("(?<=|b)a", 0);
    assert_eq!(run_opts(&p, b"a", NOTEMPTY), R::N);
    assert_eq!(run_left(&p, b"ba", 0, NOTEMPTY), (m(&["a"]), 0));
    // Negative: without an empty branch nothing changes.
    let p = pat("a", 0);
    assert_eq!(run_left(&p, b"x", 1, PARTIAL_HARD), (R::N, 0));
    let p = pat("(?<=x)a", 0);
    assert_eq!(
        run_left(&p, b"x", 1, PARTIAL_HARD),
        (R::P(String::new()), 0)
    );
    // A negative empty lookbehind steps back too, and still fails.
    let p = pat("(?<!)a", 0);
    assert_eq!(run_opts(&p, b"xa", 0), R::N);
}

// #283: PCRE2_ERROR_DFA_UITEM comes when a state reaches the item, in
// upstream's state order, and a match recorded only after that point is
// not written to the ovector first.
#[test]
fn unsupported_item_order() {
    // fuzz/diff reproducer 1: the empty first branch reaches the Ket only
    // after the backreference has failed the match (upstream's OP_ALT adds
    // the Ket to the end of the active list).
    let p = pat("|\\1*()", 0);
    let mut ws = vec![0i32; 1000];
    let mut ov = vec![usize::MAX; 30];
    let r = p.dfa_match(b"", 0, &MatchOptions::default(), &mut ws, &mut ov, None);
    assert_eq!(r.map_err(|e| e.code), Err(codes::ERROR_DFA_UITEM));
    assert!(ov.iter().all(|&o| o == usize::MAX), "{ov:?}");
    // The same for the other repeats of one op, possessive too.
    for (p, options) in [("|\\1{2,3}?()", 0), ("|\\1++()", 0)] {
        let p = pat(p, options);
        ov.fill(usize::MAX);
        let r = p.dfa_match(b"", 0, &MatchOptions::default(), &mut ws, &mut ov, None);
        assert_eq!(r.map_err(|e| e.code), Err(codes::ERROR_DFA_UITEM));
        assert!(ov.iter().all(|&o| o == usize::MAX), "{ov:?}");
    }
    // A group around the backreference stays a group: its bracket's states
    // come after the empty branch's Ket, which writes the match first.
    let p = pat("|(?:\\1)*()", 0);
    ov.fill(usize::MAX);
    let r = p.dfa_match(b"", 0, &MatchOptions::default(), &mut ws, &mut ov, None);
    assert_eq!(r.map_err(|e| e.code), Err(codes::ERROR_DFA_UITEM));
    assert_eq!(&ov[..3], &[0, 0, usize::MAX]);
    // Repeated {0} times, it is not compiled.
    assert_eq!(run(&pat("|\\1{0}()", 0), ""), m(&[""]));
    // Not reached: a match ends the search first.
    assert_eq!(run(&pat("(a)|b\\1*", 0), "ab"), m(&["a"]));
    // fuzz/diff reproducer 2: the start-of-match optimizations rule the
    // match out before a state reaches the backreference.
    let options = CASELESS | UCP | crate::options::ALT_EXTENDED_CLASS | ENDANCHORED;
    let p = pat("^(?>.*?([A-Z])(?!.*\\1)){2*s", options);
    assert_eq!(run_opts(&p, b"cs\0", 0), R::N);
    let p = pat(
        "^(?>.*?([A-Z])(?!.*\\1)){2*s",
        options | crate::options::NO_START_OPTIMIZE,
    );
    assert_eq!(run_opts(&p, b"cs\0", 0), R::E(codes::ERROR_DFA_UITEM));
}

// #2452: in a variable-length lookbehind, upstream's DFA fails with
// PCRE2_ERROR_DFA_UITEM at a branch that starts with OP_VREVERSE (one whose
// length is not the body's shortest) when its state is reached, where the
// lookbehind is; the other branches run before that, in state order, so
// their callouts are called. Traces (number, start_match,
// current_position) checked against libpcre2 10.49's pcre2_dfa_match.
#[test]
fn variable_lookbehind_fails_at_its_vreverse_branch() {
    type Trace = &'static [(u32, usize, usize)];
    let cases: [(&str, &[u8], Trace); 11] = [
        // A zero-length branch before the variable one.
        ("(?<=(?C1)|x{1,2})", b"ab", &[(1, 0, 0)]),
        ("(?<!(?C1)|x{1,2})", b"ab", &[(1, 0, 0)]),
        // A branch of the shortest length steps back and runs first.
        ("b(?<=(?C1)a|x{1,2})", b"ab", &[(1, 1, 1)]),
        // After the variable branch, too, when it starts earlier.
        ("b(?<=x{1,2}|(?C1)a)", b"ab", &[(1, 1, 1)]),
        (
            "ab(?<=(?C1)b|(?C2)b|x{1,3})",
            b"ab",
            &[(1, 1, 1), (2, 1, 1)],
        ),
        // A fixed branch longer than the shortest is OP_VREVERSE too.
        ("ab(?<=(?C1)ab|x{1,2})", b"ab", &[]),
        // What a callout adds to the active list comes after the variable
        // branch's state, as does a zero-length branch after it.
        ("(?<=(?C1)(?C2)|x{1,2})", b"ab", &[(1, 0, 0)]),
        ("ab(?<=(?C1)b(?C2)|x{1,3})", b"ab", &[(1, 1, 1)]),
        ("(?<=x{1,2}|(?C1))", b"ab", &[]),
        // As a condition.
        ("ab(?(?<=(?C1)b|x{1,3})c|d)", b"abd", &[(1, 1, 1)]),
        // States before the lookbehind's run first.
        ("(?:(?C5)|(?<=x{1,2}))(?C6)", b"ab", &[(5, 0, 0)]),
    ];
    let mut ws = vec![0i32; 1000];
    let mut ov = vec![0usize; 30];
    for (p, subject, want) in cases {
        let mut trace = Vec::new();
        let mut cb = |b: &DfaCalloutBlock<'_>| {
            trace.push((b.number, b.start_match, b.current_position));
            0
        };
        let r = pat(p, 0).dfa_match(
            subject,
            0,
            &MatchOptions::default(),
            &mut ws,
            &mut ov,
            Some(&mut cb),
        );
        assert_eq!(r.map_err(|e| e.code), Err(codes::ERROR_DFA_UITEM), "{p}");
        assert_eq!(trace, want, "{p}");
    }
}

// #2466: upstream replicates a repeated call as bare OP_RECURSE copies,
// `min` of them, and wraps only the rest (`{0,max-min}`, `{0,}`) in a
// group; `{1,}` alone is one wrapped copy. Bare calls add their states
// earlier than a bracket around them would, which orders the callouts and
// decides whether a recursion loop or an unsupported item fails the match
// first. Traces (number, current_position) and results checked against
// libpcre2 10.49's pcre2_dfa_match.
#[test]
fn repeated_calls_are_bare_copies() {
    let p1 = |k: &[usize]| -> Vec<(u32, usize)> { k.iter().map(|&k| (1, k)).collect() };
    type Case = (&'static str, &'static str, Vec<(u32, usize)>, R);
    let cases: [Case; 6] = [
        (
            "(?:a|)(?C1)|.(?R){2}",
            "ac",
            p1(&[0, 1, 2, 2, 1, 2, 2, 1, 2]),
            m(&["ac", "a", ""]),
        ),
        (
            "(?:a|)(?C1)|.(?R){2,3}",
            "ac",
            p1(&[0, 1, 2, 2, 2, 1, 2, 2, 2, 1, 1, 2, 2, 2, 2, 2]),
            m(&["ac", "a", ""]),
        ),
        (
            "(?C1)|.(?R){2,}",
            "ac",
            p1(&[0, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 2, 2]),
            m(&["ac", "a", ""]),
        ),
        ("a*(?C1)|.(?R){1}", "ac", p1(&[1, 2, 1]), m(&["ac", "a"])),
        (
            "((?:a|)(?C1)|.(?1){3})",
            "ac",
            p1(&[0, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2]),
            m(&["ac", "a", ""]),
        ),
        (
            "x|((?C1)|.(?1))(?C2)(?1){2}",
            "ac",
            [
                (1, 0),
                (2, 0),
                (1, 0),
                (1, 1),
                (1, 2),
                (1, 0),
                (1, 1),
                (1, 2),
                (1, 1),
                (1, 2),
                (1, 1),
                (1, 2),
                (2, 1),
                (1, 1),
                (1, 2),
                (1, 2),
                (2, 2),
                (1, 2),
            ]
            .to_vec(),
            m(&["ac", "a", ""]),
        ),
    ];
    let mut ws = vec![0i32; 1000];
    let mut ov = vec![0usize; 30];
    for (p, subject, want, result) in cases {
        let mut trace = Vec::new();
        let mut cb = |b: &DfaCalloutBlock<'_>| {
            trace.push((b.number, b.current_position));
            0
        };
        let r = pat(p, 0).dfa_match(
            subject.as_bytes(),
            0,
            &MatchOptions::default(),
            &mut ws,
            &mut ov,
            Some(&mut cb),
        );
        assert!(r.is_ok(), "{p}");
        assert_eq!(trace, want, "{p}");
        assert_eq!(run(&pat(p, 0), subject), result, "{p}");
    }
    // The bare calls reach the recursion loop before the backreference;
    // a group around the call is a bracket, whose states come after it.
    let errors: [(&str, u32, &str, i32); 4] = [
        ("(?:(?R){2}|\\1(a))", 0, "bb", codes::ERROR_RECURSELOOP),
        ("(?:(?:(?R)){2}|\\1(a))", 0, "bb", codes::ERROR_DFA_UITEM),
        (
            "(?:(?R){1,3}(?C1)|(?C2)\\1(a))",
            0,
            "bb",
            codes::ERROR_RECURSELOOP,
        ),
        // EXTENDED, NO_AUTO_POSSESS, UNGREEDY.
        (
            "b|c(?|((?1){1,3}\\db)|(\\1\\s.?+))",
            0x48080,
            "a aacba",
            codes::ERROR_RECURSELOOP,
        ),
    ];
    for (p, options, subject, code) in errors {
        assert_eq!(run(&pat(p, options), subject), R::E(code), "{p}");
    }
}

// #339: upstream compiles `(?!)` to OP_FAIL unless a quantifier follows
// it, and its DFA applies PCRE2_NOTEMPTY to nested matches, so an empty
// assertion body never matches under NOTEMPTY. Checked against pcre2test
// 10.49 with -dfa.
#[test]
fn empty_negative_lookahead_fails() {
    // The fuzz/diff reproducers.
    for options in [NOTEMPTY, NOTEMPTY_ATSTART] {
        assert_eq!(run_opts(&pat("(?!)a", 0), b"a", options), R::N);
        assert_eq!(run_opts(&pat("(?!)!", 0), b"!", options), R::N);
    }
    assert_eq!(run_opts(&pat("(?!)a|b", 0), b"ab", NOTEMPTY), m(&["b"]));
    assert_eq!(run_opts(&pat("(?!)a", 0), b"xa", NOTEMPTY), R::N);
    // Other spellings of `(?!)`.
    for p in [
        "(*nla:)a",
        "(*negative_lookahead:)a",
        "(?x)(?! )a",
        "(?!(?#c))a",
        r"(?!\Q\E)a",
    ] {
        assert_eq!(run_opts(&pat(p, 0), b"a", NOTEMPTY), R::N, "{p}");
    }
    // As a condition it is always false, after the condition's callout.
    let p = pat("(?(?!)a|b)", 0);
    assert_eq!(run_opts(&p, b"a", NOTEMPTY), R::N);
    assert_eq!(run_opts(&p, b"b", NOTEMPTY), m(&["b"]));
    assert_eq!(run_opts(&p, b"b", 0), m(&["b"]));
    let p = pat("(?(?C1)(?!)a|b)", 0);
    let mut calls = 0;
    let mut cb = |_: &DfaCalloutBlock<'_>| {
        calls += 1;
        0
    };
    let mut ws = vec![0i32; 1000];
    let mut ov = vec![0usize; 30];
    let o = MatchOptions::with_options(NOTEMPTY);
    let r = p.dfa_match(b"a", 0, &o, &mut ws, &mut ov, Some(&mut cb));
    assert_eq!(r.map(|o| o.status), Ok(MatchStatus::NoMatch));
    assert_eq!(calls, 1);
    // The empty lookbehind `(?<!)` stays an assertion, as upstream's does
    // (its step back, #282, makes it fail after a character).
    let p = pat("(?<!)a", 0);
    assert_eq!(run_opts(&p, b"xa", NOTEMPTY), R::N);
    assert_eq!(run_opts(&p, b"a", NOTEMPTY), m(&["a"]));
    // Negative: a repeated `(?!)`, one with a group in it, and one with an
    // automatic callout in it are assertions upstream too, and its DFA
    // matches past them under NOTEMPTY.
    for p in ["(?!)?a", "(?!){1}a", "(?!)+a", "(?!(?:))a"] {
        assert_eq!(run_opts(&pat(p, 0), b"a", NOTEMPTY), m(&["a"]), "{p}");
    }
    let p = pat("(?!)a", crate::options::AUTO_CALLOUT);
    assert_eq!(run_opts(&p, b"a", NOTEMPTY), m(&["a"]));
    // Without NOTEMPTY nothing changes.
    assert_eq!(run_opts(&pat("(?!)a", 0), b"a", 0), R::N);
    assert_eq!(run_opts(&pat("(?!)?a", 0), b"a", 0), m(&["a"]));
}

// #334: outside UTF mode upstream compiles `\C` to OP_ALLANY, which
// auto-possessification makes possessive at the end of the pattern, so
// the DFA reports only the longest match. Checked against pcre2test 10.49
// with -dfa.
#[test]
fn non_utf_any_code_unit_is_allany() {
    // The fuzz/diff reproducers.
    assert_eq!(run(&pat(r"\C?", 0), "a"), m(&["a"]));
    assert_eq!(run(&pat(r"a\C?", 0), "ab"), m(&["ab"]));
    let mut ws = vec![0i32; 1000];
    let p = pat("\\C?|\\x00", 0);
    assert_eq!(
        run_full(&p, b"\0\0", 0, MatchOptions::default(), &mut ws, 1),
        m(&["\0"])
    );
    let subject = [b'a'; 36];
    let p = pat(r"Z*()\C*|d{21", 0);
    assert_eq!(
        run_full(&p, &subject, 0, MatchOptions::default(), &mut ws, 1),
        m(&[&"a".repeat(36)])
    );
    for p in [r"\C{0,1}", r"\C?+", r"(?s).?"] {
        assert_eq!(run(&pat(p, 0), "a"), m(&["a"]), "{p}");
    }
    assert_eq!(run(&pat(r"\C*", 0), "aa"), m(&["aa"]));
    assert_eq!(run(&pat(r"\C{0,2}", 0), "aa"), m(&["aa"]));
    // Negative: lazy repeats, repeats something can follow, and
    // NO_AUTO_POSSESS keep every match.
    assert_eq!(run(&pat(r"\C??", 0), "a"), m(&["a", ""]));
    assert_eq!(run(&pat(r"\C*?", 0), "aa"), m(&["aa", "a", ""]));
    assert_eq!(run(&pat(r"\C*a", 0), "aa"), m(&["aa", "a"]));
    assert_eq!(run(&pat(r"\C?", NO_AUTO_POSSESS), "a"), m(&["a", ""]));
    // Negative: in UTF mode `\C` does not compile (ABI-031).
    assert!(refused(r"\C?", UTF));
    assert!(refused(r"(*UTF)\C?", 0));
}

/// #1419: skipping a sequence's items that compile to nothing (an empty
/// item, an item repeated `{0}`, a sequence of them) and deciding
/// `utf_allany` once per node change no program: each pattern's program
/// equals the one built walking every item, as the builder did before.
#[test]
fn skipping_quiet_items_changes_no_program() {
    let fragments = [
        "a{0}",
        "\\d{0}",
        "[a-z]{0}",
        "[^a]{0}",
        "\\p{L}{0}",
        "\\P{L}{0}",
        "(?i:k){0}",
        ".{0}",
        "\\R{0}",
        "\\X{0}",
        "\\C{0}",
        "(a)\\1{0}",
        "(?:)",
        "(?:a{0}){0}",
        "(?:a{0}b{0})",
        "a{0}b{0}",
        "(?:a{0}|b{0})",
        "(?=a{0})",
        "(?<=a{0}b)",
        "(?(1)a{0}|b{0})",
        "(?C1)a{0}",
        "[\\x{0}-\\x{10ffff}]",
        "[\\x{0}-\\x{10ffff}]{2}",
        "\\p{Any}",
        "[^\\x{100}]",
        "a{0,0}?",
        "a{0}+",
        "a{1}",
        "a?",
        "a{0,}",
        "\\d*",
        "[a-z]{0,2}",
        "\\C?",
        "(a)\\1*",
        "(?:){0}",
        "(?:a)?",
        "x",
    ];
    let mut patterns: Vec<String> = Vec::new();
    for f in fragments {
        patterns.push(f.to_string());
        patterns.push(format!("x{f}y{f}"));
        patterns.push(format!("(?:{f}{f}c){{3}}"));
        patterns.push(format!("(?:{f}(?:{f}{f})z){{2,4}}"));
        patterns.push(format!("(?:{f}|{f}d){{0,3}}+"));
        patterns.push(format!("({f}{f})*{f}"));
        patterns.push(format!("(?>{f}e{f})?"));
        patterns.push(format!("((?:{f}){{0}}x(?1))"));
    }
    let mut built = 0;
    for p in patterns {
        for options in [0, UTF] {
            let Ok(dp) =
                DfaPattern::<u8>::new(p.as_bytes(), &CompileOptions::with_options(options))
            else {
                continue;
            };
            let all =
                prog::build_all::<u8>(&dp.ir, &dp.copies).unwrap_or_else(|e| panic!("{p}: {e}"));
            assert_eq!(
                format!("{:?}", dp.prog),
                format!("{:?}", all.0),
                "{p} ({options:#x})"
            );
            built += 1;
        }
    }
    // Negative: the patterns compile (only `\C` in UTF mode is refused).
    assert!(built > 400, "{built}");
    // The tables' answer for `.` (#375): a class or property of every
    // character is `AllAny` in UTF mode, repeated or not, in each copy;
    // outside UTF mode, or missing a character, it is not.
    for (p, options, allany) in [
        ("(?:[\\x{0}-\\x{10ffff}]{2}x\\p{Any}){2}", UTF, true),
        ("(?:[\\x{0}-\\x{10ffff}]x){2}", UTF, true),
        ("(?:\\p{Any}x){2}", UTF, true),
        ("(?:[\\x{0}-\\x{10fffe}]{2}x){2}", UTF, false),
        ("(?:[\\x00-\\xff]{2}x){2}", 0, false),
    ] {
        let dp = pat(p, options);
        let shown = format!("{:?}", dp.prog.ops);
        assert_eq!(shown.contains("AllAny"), allany, "{p}: {shown}");
    }
}

/// #1419: a repeated group's copies cost what they emit, not the nodes
/// that compile to nothing in them: 20000 `a{0}` repeated `{60000}` (an
/// 80 KB pattern, which upstream refuses with error 120 and cg-pcre2
/// accepts, ABI-007) took seconds. The bound is generous, for a debug
/// build on a loaded machine.
#[test]
fn copies_of_quiet_items_are_cheap() {
    let body = "a{0}".repeat(20000);
    let mut cls = String::from("[\\x{0}-\\x{ff}");
    for c in (0x100u32..0x1100).step_by(2) {
        cls.push_str(&format!("\\x{{{c:x}}}"));
    }
    cls.push(']');
    for (p, options) in [
        (format!("(?:{body}){{60000}}"), 0),
        (format!("(?:{body}b){{60000}}"), 0),
        (format!("(?:{cls}{{2}}){{60000}}"), UTF),
    ] {
        let start = std::time::Instant::now();
        let dp = DfaPattern::<u8>::new(p.as_bytes(), &CompileOptions::with_options(options));
        assert!(dp.is_ok());
        assert!(
            start.elapsed() < std::time::Duration::from_secs(20),
            "{:?}",
            start.elapsed()
        );
    }
}

/// #1419: the build asks `compile::utf_allany` once per class node, not
/// once per copy. The class is a folded one with property tests and many
/// ranges (`ClassShape::Folded`), for which the answer walks the ranges
/// (`covers_from_256`) and the bitmap below 256. Repeated (`*`, a
/// `Repeat` node) it is `simple_peek`'s, alone `simple`'s; in 300 copies
/// each, a builder that asked per copy would ask at least 300 times.
#[test]
fn allany_is_asked_once_per_class_node() {
    use cg_pcre2_syntax::ir::{ClassShape, NodeId};
    let mut cls = String::from("[\\p{Lu}");
    for c in (1u32..0xff).step_by(2) {
        cls.push_str(&format!("\\x{{{c:x}}}"));
    }
    cls.push_str("\\x{100}-\\x{10ffff}]");
    for (name, p, repeated) in [
        ("simple_peek", format!("(?i)(?:{cls}*x){{300}}"), true),
        ("simple", format!("(?i)(?:{cls}x){{300}}"), false),
    ] {
        let before = crate::compile::allany_calls::get();
        let dp = pat(&p, UTF);
        let calls = crate::compile::allany_calls::get() - before;
        let nodes = &dp.ir.nodes;
        // The fixture reaches the folded path: a class with property
        // tests and many ranges, folded.
        let folded = |id: NodeId| match &nodes[id.index()].kind {
            NodeKind::Class(set) => {
                !set.props.is_empty()
                    && set.ranges.len() > 100
                    && dp.ir.class_shape(id) == Some(ClassShape::Folded)
            }
            _ => false,
        };
        assert!((0..nodes.len()).any(|i| folded(NodeId::new(i))), "{name}");
        // The repeated one is a `Repeat` of it, which `repeat` asks
        // `simple_peek` about.
        let in_repeat = nodes.iter().any(|n| match &n.kind {
            NodeKind::Repeat(r) => folded(r.child),
            _ => false,
        });
        assert_eq!(in_repeat, repeated, "{name}");
        assert!((1..20).contains(&calls), "{name}: {calls} calls");
    }
}

/// Upstream copies a bounded group repeat and then auto-possessifies
/// each copy on its own (#2469), so a greedy item becomes possessive in
/// the copies whose walk reaches the end of the pattern, and the DFA
/// drops its skip state there. The results are libpcre2-8 10.49's.
#[test]
fn last_copies_are_auto_possessified() {
    let cases: [(&str, u32, &str, &[&str]); 33] = [
        // The last copy's `a?` is possessive; with NO_AUTO_POSSESS
        // nothing is.
        ("(?:a?){2}", 0, "a", &["a"]),
        ("(?:a?){2}", NO_AUTO_POSSESS, "a", &["a", ""]),
        ("(?:a?){3}", 0, "ac", &["a"]),
        ("(?:a?){2}", 0, "aac", &["aa", "a"]),
        ("(a?){2}", 0, "ac", &["a"]),
        ("(?:a*){2}", 0, "ac", &["a"]),
        ("(?:a{0,3}){2}", 0, "aa", &["aa"]),
        ("(?:[ab]?){2}", 0, "a", &["a"]),
        ("(?:\\d?){2}", 0, "1", &["1"]),
        ("(?:a?){2}?", 0, "a", &["a"]),
        ("(?:a?){2}b?", 0, "a", &["a"]),
        ("(?:a?){2}(?C1)", 0, "a", &["a"]),
        ("(?:a?){2}|z", 0, "a", &["a"]),
        ("(?:a?b?){2}", 0, "ab", &["ab"]),
        // `{n,m}`: the last optional copy.
        ("(?:ab?|b){1,2}", 0, "abab", &["abab", "ab", "a"]),
        (
            "(?:ab?|b){2,3}",
            0,
            "ababab",
            &["ababab", "abab", "aba", "ab"],
        ),
        // Nested: the inner group's last copy in the outer's last copy,
        // and in an outer copy followed by an optional one.
        ("(?:(?:a?){2}){2}", 0, "aa", &["aa", "a"]),
        ("(?:x(?:a?){2}){2}", 0, "xaxa", &["xaxa"]),
        ("(?:x(?:a?){2}){1,3}", 0, "xaxa", &["xaxa", "xa"]),
        ("(?:x(?:a?){2}){0,3}", 0, "xaxa", &["xaxa", "xa", ""]),
        ("(?:x(?:a?){2}){0,2}", 0, "xaxa", &["xaxa", "xa", ""]),
        ("(?:ab?|b){0,2}", 0, "abab", &["abab", "ab", "a", ""]),
        ("(?:xa?){0,2}", 0, "xaxa", &["xaxa", "xa", ""]),
        ("(?:(?:a?){2}b?){2}", 0, "ab", &["ab"]),
        (
            "(?:y(?:x(?:a?){2}){1,2}){1,2}",
            0,
            "yxaxayxa",
            &["yxaxayxa", "yxaxa", "yxa"],
        ),
        // Controls: what follows can match the item, a repeating last
        // copy, an optional copy, a lazy item, a recursion into the
        // capture, an assertion that can fail.
        ("(?:a?){2}a", 0, "aa", &["aa", "a"]),
        ("(?:a?){2,}", 0, "a", &["a", ""]),
        ("(?:a?){1,2}", 0, "a", &["a", ""]),
        ("(?:a??){2}", 0, "a", &["a", ""]),
        ("(?:a+){2}", 0, "aa", &["aa"]),
        ("(a?){2}(?1)", 0, "a", &["a", ""]),
        ("(?:a?){2}(?!c)", 0, "a", &["a", ""]),
        ("(?:(?:a?){2})?", 0, "a", &["a", ""]),
    ];
    for (p, options, subject, want) in cases {
        assert_eq!(
            run_opts(&pat(p, options), subject.as_bytes(), 0),
            m(want),
            "{p}"
        );
    }
}

/// `copy_levels` runs no height with auto-possessification off, and at
/// most `LEVELS_MAX` heights however deep the copied groups nest (#2469
/// review): a nest of 30 copied groups is refused as too large
/// (`prog::MAX_OPS`), even under `{0}`.
#[test]
fn copy_levels_are_bounded() {
    let dp = pat("(?:a?){2}", NO_AUTO_POSSESS);
    assert!(dp.copies.level.is_empty());
    let dp = pat("(?:(?:(?:a?){2}){2}){2}", 0);
    assert!(dp.copies.level.iter().any(|&l| l > 0));
    assert!(dp.copies.level.iter().all(|&l| l <= 3));
    let deep = |tail: &str| format!("{}a?{}{tail}", "(?:".repeat(31), "){2}".repeat(30) + ")");
    for tail in ["", "{0}b"] {
        let err = DfaPattern::new(deep(tail).as_bytes(), &CompileOptions::with_options(0)).err();
        assert_eq!(
            err.map(|e| e.code),
            Some(codes::ERROR_HEAP_FAILED),
            "{tail}"
        );
    }
    // The cap itself: `a?` in a nest of `n` copied groups becomes
    // possessive only when all `n` are cut (each uncut copy around it
    // has a next copy that can match `a`), so its level is `n` up to
    // `LEVELS_MAX` and 0 above it, where no height that high is run.
    let level_of_a = |n: usize| {
        let p = format!("{}a?{}", "(?:".repeat(n), "){2}".repeat(n));
        let options = CompileOptions::with_options(0);
        let parse_options = ParseOptions {
            options: options.options,
            extra_options: options.extra_options,
            parens_nest_limit: options.parens_nest_limit,
            max_pattern_length: options.max_pattern_length,
            newline: options.newline,
            bsr: options.bsr,
        };
        let ast = parse::parse_with_tables(p.as_bytes(), &parse_options, None).unwrap();
        let lower_options = LowerOptions {
            pattern: p.as_bytes(),
            newline: options.newline,
            bsr: options.bsr,
            max_varlookbehind: options.max_varlookbehind,
            width: Width::W8,
        };
        let mut ir = ir::lower_with_tables(&ast, &lower_options, None).unwrap();
        let copies = copy_levels(&mut ir, &options, Width::W8).unwrap();
        let a = ir
            .nodes
            .iter()
            .position(|node| matches!(&node.kind, NodeKind::Repeat(r) if r.max == Some(1)))
            .unwrap();
        copies.level[a]
    };
    assert_eq!(level_of_a(3), 3);
    assert_eq!(level_of_a(LEVELS_MAX as usize), LEVELS_MAX);
    assert_eq!(level_of_a(LEVELS_MAX as usize + 1), 0);
    assert_eq!(level_of_a(30), 0);
}
