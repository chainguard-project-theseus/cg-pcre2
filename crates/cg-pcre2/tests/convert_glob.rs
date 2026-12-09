//! Glob conversion (#172): each rule `pcre2convert.3` and upstream's
//! `convert_glob()` implement, checked against the converted patterns in
//! testoutput24 and 25, plus the separator and escape choices, the error
//! codes and offsets, and the buffer checks.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic, clippy::expect_used)]

use cg_pcre2::Width;
use cg_pcre2::codes;
use cg_pcre2::convert::{
    self, ConvertError, GLOB, GLOB_NO_STARSTAR, GLOB_NO_WILD_SEPARATOR, NO_UTF_CHECK, Settings, UTF,
};

const SLASH: u32 = b'/' as u32;
const BACKSLASH: u32 = b'\\' as u32;

fn widen(p: &[u8]) -> Vec<u32> {
    p.iter().map(|&b| u32::from(b)).collect()
}

fn settings(separator: u8, escape: u8) -> Settings {
    Settings {
        glob_separator: u32::from(separator),
        glob_escape: u32::from(escape),
    }
}

/// Converts with every argument given; returns the units written.
fn run_with(
    pattern: &[u32],
    options: u32,
    width: Width,
    settings: &Settings,
    limit: Option<usize>,
) -> (Result<(), ConvertError>, Vec<u32>) {
    let mut out = Vec::new();
    let r = convert::convert(pattern, options, width, settings, limit, &mut out);
    (r, out)
}

/// Converts an 8-bit glob with no buffer bound.
fn run(pattern: &[u8], options: u32, settings: &Settings) -> Result<String, ConvertError> {
    let (r, out) = run_with(&widen(pattern), options, Width::W8, settings, None);
    r?;
    let bytes: Vec<u8> = out
        .iter()
        .map(|&u| u8::try_from(u).expect("8-bit output"))
        .collect();
    Ok(String::from_utf8(bytes).expect("ASCII output"))
}

/// Converts with options and the given separator and escape, expecting
/// success.
fn conv(pattern: &str, options: u32, separator: u8, escape: u8) -> String {
    run(pattern.as_bytes(), options, &settings(separator, escape))
        .unwrap_or_else(|e| panic!("{pattern:?}: {e:?}"))
}

/// testinput24's default: separator `/`, escape `\`.
fn glob(pattern: &str) -> String {
    conv(pattern, GLOB, b'/', b'\\')
}

fn err(code: i32, offset: usize) -> Result<String, ConvertError> {
    Err(ConvertError { code, offset })
}

#[test]
fn default_settings_are_upstreams() {
    assert_eq!(Settings::default(), settings(b'/', b'\\'));
}

// Every glob of testinput24 with separator `/` and escape `\`, and its
// converted form in testoutput24 (pcre2test keeps the backslash of `\/`).
#[test]
fn testoutput24_glob() {
    for (input, output) in [
        (r#"[ab/cd]"#, r#"(?s)\A[ab/cd](?<!/)\z"#),
        (r#"[,-/]"#, r#"(?s)\A[,-/](?<!/)\z"#),
        (r#"abc"#, r#"(?s)\Aabc\z"#),
        (r#"a?b[]xy]*c"#, r#"(?s)\Aa[^/]b[\]xy](*COMMIT)[^/]*?c\z"#),
        (r#"foo"#, r#"(?s)\Afoo\z"#),
        (r#""#, r#"(?s)\A\z"#),
        (r#"???"#, r#"(?s)\A[^/][^/][^/]\z"#),
        (r#"*"#, r#"(?s)\A[^/]*+\z"#),
        (r#"f*"#, r#"(?s)\Af(*COMMIT)[^/]*+\z"#),
        (r#"*f"#, r#"(?s)\A[^/]*?f\z"#),
        (r#"*foo*"#, r#"(?s)\A[^/]*?foo(*COMMIT)[^/]*+\z"#),
        (
            r#"*ob*a*r*"#,
            r#"(?s)\A[^/]*?ob(*COMMIT)[^/]*?a(*COMMIT)[^/]*?r(*COMMIT)[^/]*+\z"#,
        ),
        (r#"*ab"#, r#"(?s)\A[^/]*?ab\z"#),
        (r#"foo\*"#, r#"(?s)\Afoo\*\z"#),
        (r#"foo\*bar"#, r#"(?s)\Afoo\*bar\z"#),
        (r#"f\\oo"#, r#"(?s)\Af\\oo\z"#),
        (r#"*[al]?"#, r#"(?s)\A[^/]*?[al][^/]\z"#),
        (r#"[ten]"#, r#"(?s)\A[ten]\z"#),
        (r#"t[a-g]n"#, r#"(?s)\At[a-g]n\z"#),
        (r#"a[]]b"#, r#"(?s)\Aa[\]]b\z"#),
        (r#"a[]a-]b"#, r#"(?s)\Aa[\]a\-]b\z"#),
        (r#"a[]-]b"#, r#"(?s)\Aa[\]\-]b\z"#),
        (r#"a[]a-z]b"#, r#"(?s)\Aa[\]a-z]b\z"#),
        (r#"]"#, r#"(?s)\A\]\z"#),
        (r#"t[!a-g]n"#, r#"(?s)\At[^/a-g]n\z"#),
        (
            r#"[[:alpha:]][[:digit:]][[:upper:]]"#,
            r#"(?s)\A[[:alpha:]][[:digit:]][[:upper:]]\z"#,
        ),
        (
            r#"[[:digit:][:upper:][:space:]]"#,
            r#"(?s)\A[[:digit:][:upper:][:space:]]\z"#,
        ),
        (r#"[a-c[:digit:]x-z]"#, r#"(?s)\A[a-c[:digit:]x-z]\z"#),
        (r#"*.j?g"#, r#"(?s)\A[^/]*?\.j[^/]g\z"#),
        (r#"A[+-0]B"#, r#"(?s)\AA[+-0](?<!/)B\z"#),
        (r#"*x?z"#, r#"(?s)\A[^/]*?x[^/]z\z"#),
        (r#"?x?z"#, r#"(?s)\A[^/]x[^/]z\z"#),
        (r#"[,-0]x?z"#, r#"(?s)\A[,-0](?<!/)x[^/]z\z"#),
        (r#".x*"#, r#"(?s)\A\.x(*COMMIT)[^/]*+\z"#),
        (r#"a[--0]z"#, r#"(?s)\Aa[\--0](?<!/)z\z"#),
        (r#"<[a-c-d]>"#, r#"(?s)\A<[a-c\-d]>\z"#),
        (r#"a[[:digit:].]z"#, r#"(?s)\Aa[[:digit:].]z\z"#),
        (r#"a[[:digit].]z"#, r#"(?s)\Aa[\[:digit]\.\]z\z"#),
        (r#"<[[:a[:digit:]b]>"#, r#"(?s)\A<[\[:a[:digit:]b]>\z"#),
        (r#"a*b"#, r#"(?s)\Aa(*COMMIT)[^/]*?b\z"#),
        (r#"A\B\\C\D"#, r#"(?s)\AAB\\CD\z"#),
        (
            r#"\\{}\?\*+\[\]()|.^$"#,
            r#"(?s)\A\\\{\}\?\*\+\[\]\(\)\|\.\^\$\z"#,
        ),
        (
            r#"*a*\/*b*"#,
            r#"(?s)\A[^/]*?a(*COMMIT)[^/]*?/(*COMMIT)[^/]*?b(*COMMIT)[^/]*+\z"#,
        ),
        (r#"?a?\/?b?"#, r#"(?s)\A[^/]a[^/]/[^/]b[^/]\z"#),
        (
            r#"[a\\b\c][]][-][\]\-]"#,
            r#"(?s)\A[a\\bc][\]][\-][\]\-]\z"#,
        ),
        (
            r#"[^a\\b\c][!]][!-][^\]\-]"#,
            r#"(?s)\A[^/a\\bc][^/\]][^/\-][^/\]\-]\z"#,
        ),
        (
            r#"[[:alnum:][:alpha:][:blank:][:cntrl:][:digit:][:graph:][:lower:][:print:][:punct:][:space:][:upper:][:word:][:xdigit:]]"#,
            r#"(?s)\A[[:alnum:][:alpha:][:blank:][:cntrl:][:digit:][:graph:][:lower:][:print:][:punct:][:space:][:upper:][:word:][:xdigit:]](?<!/)\z"#,
        ),
        (r#"[/-/]"#, r#"(?s)\A[/-/](?<!/)\z"#),
        (r#"[-----]"#, r#"(?s)\A[\--\-\-\-]\z"#),
        (r#"[------]"#, r#"(?s)\A[\--\-\--\-]\z"#),
        (r#"[!------]"#, r#"(?s)\A[^/\--\-\--\-]\z"#),
        (r#"[[:alpha:]-a]"#, r#"(?s)\A[[:alpha:]\-a]\z"#),
        (
            r#"[[:alpha:]][[:punct:]][[:ascii:]]"#,
            r#"(?s)\A[[:alpha:]][[:punct:]](?<!/)[[:ascii:]](?<!/)\z"#,
        ),
        (r#"[[:alphaa:]]"#, r#"(?s)\A[\[:alphaa:]\]\z"#),
        (r#"[[:xdigi:]]"#, r#"(?s)\A[\[:xdigi:]\]\z"#),
        (r#"[[:xdigit::]]"#, r#"(?s)\A[\[:xdigit::]\]\z"#),
        (r#"****"#, r#"(?s)"#),
        (r#"**\/abc"#, r#"(?s)(?:\A|/)abc\z"#),
        (r#"abc\/**"#, r#"(?s)\Aabc/"#),
        (r#"abc\/**\/abc"#, r#"(?s)\Aabc/(*COMMIT)(?:.*?/)??abc\z"#),
        (
            r#"**\/*a*b*g*n*t"#,
            r#"(?s)(?:\A|/)(?>[^/]*?a)(?>[^/]*?b)(?>[^/]*?g)(?>[^/]*?n)(?>[^/]*?t\z)"#,
        ),
        (r#"**\/*a*\/**"#, r#"(?s)(?:\A|/)(?>[^/]*?a)(?>[^/]*?/)"#),
        (r#"**\/*a*"#, r#"(?s)(?:\A|/)(?>[^/]*?a)(?>[^/]*+\z)"#),
        (
            r#"**\/*a*\/**\/*b*"#,
            r#"(?s)(?:\A|/)(?>[^/]*?a)(?>[^/]*?/)(*COMMIT)(?:.*?/)??(?>[^/]*?b)(?>[^/]*+\z)"#,
        ),
        (r#"**a"#, r#"(?s)a\z"#),
        (r#"a**/b"#, r#"(?s)\Aa(*COMMIT).*?/b\z"#),
        (r#"a/**b"#, r#"(?s)\Aa/(*COMMIT).*?b\z"#),
    ] {
        assert_eq!(glob(input), output, "{input:?}");
    }
}

// testoutput24's `glob_no_starstar` and `glob_no_wild_separator` blocks.
#[test]
fn testoutput24_glob_options() {
    for (input, output) in [
        ("***", r#"(?s)\A[^/]*+\z"#),
        ("**a**", r#"(?s)\A[^/]*?a(*COMMIT)[^/]*+\z"#),
    ] {
        assert_eq!(
            conv(input, GLOB_NO_STARSTAR, b'/', b'\\'),
            output,
            "{input:?}"
        );
    }
    for (input, output) in [
        ("*", "(?s)"),
        ("*a*", "(?s)a"),
        ("**a**", "(?s)a"),
        ("a*b", r#"(?s)\Aa(*COMMIT).*?b\z"#),
        ("*a*b*", "(?s)a(*COMMIT).*?b"),
        ("??a??", r#"(?s)\A..a..\z"#),
        // No lookbehind after a class (a negated one: the quirk below).
        ("[!a][/]", r#"(?s)\A[^sa][/]\z"#),
    ] {
        assert_eq!(
            conv(input, GLOB_NO_WILD_SEPARATOR, b'/', b'\\'),
            output,
            "{input:?}"
        );
    }
    // Both: the stars are one `*`, and a leading or trailing one is
    // dropped.
    let both = GLOB_NO_WILD_SEPARATOR | GLOB_NO_STARSTAR;
    assert_eq!(conv("**", both, b'/', b'\\'), "(?s)");
    assert_eq!(conv("a**b", both, b'/', b'\\'), r#"(?s)\Aa(*COMMIT).*?b\z"#);
}

// The separator: `\` and `.` are escaped wherever it is printed.
#[test]
fn separator_choices() {
    assert_eq!(
        conv("a*b", GLOB, b'\\', b'\\'),
        r#"(?s)\Aa(*COMMIT)[^\\]*?b\z"#
    );
    assert_eq!(
        conv("a*b", GLOB, b'.', b'\\'),
        r#"(?s)\Aa(*COMMIT)[^\.]*?b\z"#
    );
    assert_eq!(
        conv("a*b", GLOB, b'/', b'\\'),
        r#"(?s)\Aa(*COMMIT)[^/]*?b\z"#
    );
    assert_eq!(
        conv("**.a?[!b][.]", GLOB, b'.', b'`'),
        r#"(?s)(?:\A|\.)a[^\.][^\.b][.](?<!\.)\z"#
    );
    assert_eq!(
        conv(r"x\**\y", GLOB, b'\\', b'`'),
        r#"(?s)\Ax\\(*COMMIT)(?:.*?\\)??y\z"#
    );
    // A range over the separator, and a class holding it.
    assert_eq!(conv("[+-0]", GLOB, b'.', 0), r#"(?s)\A[+-0](?<!\.)\z"#);
    assert_eq!(conv("[[:alpha:]]", GLOB, b'.', 0), r#"(?s)\A[[:alpha:]]\z"#);
    assert_eq!(
        conv("[[:punct:]]", GLOB, b'\\', 0),
        r#"(?s)\A[[:punct:]](?<!\\)\z"#
    );
}

// The escape: testoutput24's escape blocks, an escape inside a bracket, and
// no escape at all.
#[test]
fn escape_choices() {
    assert_eq!(conv(r"a\b\cd", GLOB, b'/', 0), r#"(?s)\Aa\\b\\cd\z"#);
    assert_eq!(conv(r"**\/a", GLOB, b'/', 0), r#"(?s)\\/a\z"#);
    assert_eq!(conv("a`*b", GLOB, b'/', b'`'), r#"(?s)\Aa\*b\z"#);
    assert_eq!(conv("a`*b", GLOB, b'/', 0), r#"(?s)\Aa`(*COMMIT)[^/]*?b\z"#);
    assert_eq!(conv("[`]`-]", GLOB, b'/', b'`'), r#"(?s)\A[\]\-]\z"#);
    assert_eq!(conv("[a-`z]", GLOB, b'/', b'`'), r#"(?s)\A[a-z]\z"#);
    // `*`, `?` and `[` keep their meaning even when they are the escape.
    assert_eq!(conv("a?b", GLOB, b'/', b'?'), r#"(?s)\Aa[^/]b\z"#);
    // An escaped separator after `**/` start is the separator.
    assert_eq!(conv("**`/a", GLOB, b'/', b'`'), r#"(?s)(?:\A|/)a\z"#);
}

// A NUL is escaped (upstream's strchr finds the terminator); units above
// 0xff in the wider libraries are copied.
#[test]
fn nul_and_wide_units() {
    assert_eq!(glob("a\0b"), "(?s)\\Aa\\\0b\\z");
    let wide = [0x100 + u32::from(b'$'), 0x1_f600];
    let (r, out) = run_with(&wide, GLOB, Width::W32, &Settings::default(), None);
    assert_eq!(r, Ok(()));
    let mut want = widen(b"(?s)\\A");
    want.extend(wide);
    want.extend(widen(b"\\z"));
    assert_eq!(out, want);
}

// testoutput25: UTF-8 output fits 13 units, and a character's units are
// copied whole.
#[test]
fn testoutput25_utf() {
    let p = widen(b">\xc4\xa3<");
    let want = widen(b"(?s)\\A>\xc4\xa3<\\z");
    let (r, out) = run_with(&p, GLOB | UTF, Width::W8, &Settings::default(), Some(12));
    assert_eq!((r, out), (Ok(()), want.clone()));
    let (r, out) = run_with(&p, GLOB | UTF, Width::W8, &Settings::default(), Some(11));
    let nomem = ConvertError {
        code: codes::ERROR_NOMEMORY,
        offset: 4,
    };
    assert_eq!((r, out.as_slice()), (Err(nomem), &want[..11]));

    // `\[()]{65535}()` expanded: 65536 `()`, each escaped.
    let p = widen(&b"()".repeat(65536));
    let (r, out) = run_with(&p, GLOB | UTF, Width::W8, &Settings::default(), None);
    assert_eq!(r, Ok(()));
    assert_eq!(out.len(), 6 + 4 * 65536 + 2);
    assert_eq!(&out[..10], &widen(b"(?s)\\A\\(\\)")[..]);
}

// Bracket ranges compare characters in UTF mode and units otherwise.
#[test]
fn ranges_compare_characters() {
    let s = Settings::default();
    // à-é in UTF-8: a range of two characters; reversed, a syntax error at
    // the offset after the second.
    let fwd = b"[\xc3\xa0-\xc3\xa9]";
    assert_eq!(
        run_with(&widen(fwd), GLOB | UTF, Width::W8, &s, None).0,
        Ok(())
    );
    let rev = widen(b"[\xc3\xa9-\xc3\xa0]");
    let syntax = |offset| ConvertError {
        code: codes::ERROR_CONVERT_SYNTAX,
        offset,
    };
    assert_eq!(
        run_with(&rev, GLOB | UTF, Width::W8, &s, None).0,
        Err(syntax(6))
    );
    // Without UTF the bytes are separate members: a0-c3 is a range.
    assert_eq!(run_with(&rev, GLOB, Width::W8, &s, None).0, Ok(()));
    // UTF-16 surrogate pairs.
    let fwd16 = [0x5b, 0xd800, 0xdc00, 0x2d, 0xdbff, 0xdfff, 0x5d];
    let (r, out) = run_with(&fwd16, GLOB | UTF, Width::W16, &s, None);
    assert_eq!(r, Ok(()));
    assert_eq!(&out[6..13], &fwd16[..]);
    let rev16 = [0x5b, 0xdbff, 0xdfff, 0x2d, 0xd800, 0xdc00, 0x5d];
    assert_eq!(
        run_with(&rev16, GLOB | UTF, Width::W16, &s, None).0,
        Err(syntax(6))
    );
    // Reversed ASCII.
    assert_eq!(run(b"[z-a]", GLOB, &s), err(codes::ERROR_CONVERT_SYNTAX, 4));
}

// Negative: upstream's codes and offsets for each syntax error.
#[test]
fn syntax_errors() {
    let s = Settings::default();
    let msb = codes::ERROR_MISSING_SQUARE_BRACKET;
    let syn = codes::ERROR_CONVERT_SYNTAX;
    for (pattern, code, offset) in [
        (&b"[ab"[..], msb, 3),
        (b"[a-[:alpha:]]", syn, 4),
        (b"[[:alpha:", msb, 9),
        (b"[[:alpha:]", msb, 10),
        (b"[", msb, 1),
        (b"[!", msb, 2),
        (b"[]", msb, 2),
        (b"ab[c\\", msb, 5),
        (b"ab\\", syn, 3),
        (b"x[a-", msb, 4),
        (b"[[:", msb, 3),
    ] {
        assert_eq!(
            run(pattern, GLOB, &s),
            err(code, offset),
            "{:?}",
            String::from_utf8_lossy(pattern)
        );
    }
}

// Negative: a separator or escape outside ASCII in UTF mode is a syntax
// error at offset 0, before anything is written. (The C setters refuse
// anything but `/`, `\` and `.`, and 0 or ASCII punctuation, with
// PCRE2_ERROR_BADDATA: cg-pcre2-capi's convert tests and tests/abi/smoke.c.)
#[test]
fn non_ascii_separator_or_escape_in_utf() {
    for s in [
        Settings {
            glob_separator: 0xa7,
            glob_escape: BACKSLASH,
        },
        Settings {
            glob_separator: SLASH,
            glob_escape: 0x80,
        },
    ] {
        let (r, out) = run_with(&widen(b"a*b"), GLOB | UTF, Width::W8, &s, None);
        assert_eq!(r, Err(ConvertError::at_start(codes::ERROR_CONVERT_SYNTAX)));
        assert!(out.is_empty());
    }
}

// Negative: invalid UTF without the check is converted safely; a cut
// character ends at the end of the pattern.
#[test]
fn invalid_utf_without_check_stays_in_bounds() {
    let s = Settings::default();
    let opts = GLOB | UTF | NO_UTF_CHECK;
    for (p, offset) in [
        (&b"[\xc3"[..], 2),
        (b"[a-\xf0", 4),
        (b"[\xfd\x80", 3),
        (b"[a`\xe0", 4),
    ] {
        let s = if p.contains(&b'`') {
            settings(b'/', b'`')
        } else {
            s
        };
        let (r, _) = run_with(&widen(p), opts, Width::W8, &s, None);
        assert_eq!(
            r,
            Err(ConvertError {
                code: codes::ERROR_MISSING_SQUARE_BRACKET,
                offset
            }),
            "{p:?}"
        );
    }
    let (r, _) = run_with(&[0x5b, 0xd800], opts, Width::W16, &s, None);
    assert_eq!(r.map_err(|e| e.offset), Err(2));
    // A lone lead byte outside a bracket is copied as it is.
    assert_eq!(
        run_with(&widen(b"\xc3"), opts, Width::W8, &s, None).1,
        widen(b"(?s)\\A\xc3\\z")
    );
}

// Negative: a short caller buffer is NOMEMORY at the pattern's end, found
// after the whole pattern is scanned (so a later syntax error wins), and
// nothing is stored past the buffer.
#[test]
fn short_buffer() {
    let s = Settings::default();
    let p = widen(b"abc");
    let want = widen(b"(?s)\\Aabc\\z");
    // testoutput24: convert_length 0, 1 and 11 fail; 12 fits.
    for limit in 0..=10 {
        let (r, out) = run_with(&p, GLOB, Width::W8, &s, Some(limit));
        let nomem = ConvertError {
            code: codes::ERROR_NOMEMORY,
            offset: 3,
        };
        assert_eq!(r, Err(nomem), "limit {limit}");
        assert_eq!(out, want[..limit], "limit {limit}");
    }
    assert_eq!(run_with(&p, GLOB, Width::W8, &s, Some(11)), (Ok(()), want));
    // A syntax error after the buffer is full is still reported.
    let (r, out) = run_with(&widen(b"abc[d"), GLOB, Width::W8, &s, Some(3));
    assert_eq!(
        r,
        Err(ConvertError {
            code: codes::ERROR_MISSING_SQUARE_BRACKET,
            offset: 5
        })
    );
    assert_eq!(out.len(), 3);
}

// Negative: a pattern of many `**` segments converts in linear time, with
// output bounded by a constant per pattern unit; a quadratic scan would
// not finish.
#[test]
fn many_starstar_segments_are_linear() {
    let segments = 200_000;
    let mut p = b"**/".repeat(segments);
    p.extend_from_slice(b"*a*");
    let (r, out) = run_with(&widen(&p), GLOB, Width::W8, &Settings::default(), None);
    assert_eq!(r, Ok(()));
    assert!(out.len() <= 21 * p.len() + 8, "{} units", out.len());
    let text: String = out
        .iter()
        .map(|&u| char::from(u8::try_from(u).unwrap()))
        .collect();
    assert!(text.starts_with(r#"(?s)(?:\A|/)(*COMMIT)(?:.*?/)??"#));
    assert!(text.ends_with(r#"(?>[^/]*?a)(?>[^/]*+\z)"#));
    // The same length of bracket and class openings.
    let p = b"[[:".repeat(segments);
    let (r, _) = run_with(&widen(&p), GLOB, Width::W8, &Settings::default(), None);
    assert_eq!(
        r.map_err(|e| e.code),
        Err(codes::ERROR_MISSING_SQUARE_BRACKET)
    );
}

// Upstream's quirk with PCRE2_CONVERT_GLOB_NO_WILD_SEPARATOR: a negated
// bracket gains the third unit of the last fragment of three or more that
// upstream wrote (`(?s)`, `(*COMMIT)`, `(?:\A|`, `)??`, `.*?`). Checked
// against libpcre2-8 10.49.
#[test]
fn no_wild_separator_negated_bracket_quirk() {
    for (input, output) in [
        ("[!a]", r#"(?s)\A[^sa]\z"#),
        ("?[^b]", r#"(?s)\A.[^sb]\z"#),
        ("[a/][!b]", r#"(?s)\A[a/][^sb]\z"#),
        ("a*[!b]", r#"(?s)\Aa(*COMMIT).*?[^Cb]\z"#),
        ("**/[!b]", r#"(?s)(?:\A|/)[^:b]\z"#),
        ("x/**/[!b]", r#"(?s)\Ax/(*COMMIT)(?:.*?/)??[^?b]\z"#),
        ("a**[!b]", r#"(?s)\Aa(*COMMIT).*?[^?b]\z"#),
    ] {
        assert_eq!(
            conv(input, GLOB_NO_WILD_SEPARATOR, b'/', b'\\'),
            output,
            "{input:?}"
        );
    }
}
