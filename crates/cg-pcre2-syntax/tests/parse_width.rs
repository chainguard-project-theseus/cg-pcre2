//! The parser at the 16- and 32-bit widths (issue #176, design 4.9):
//! characters above 0xff and 0xffff, surrogate pairs, names and callout
//! strings in code units, and the per-width compile errors with upstream's
//! codes and offsets (in code units of the pattern's width).
//!
//! Expected errors cite the PCRE2 10.49 `testdata/testoutputN` line that
//! shows them. Pairs without a citation were checked against PCRE2 10.49's
//! `pcre2_compile_16` and `pcre2_compile_32`, called with the same code
//! units and options.
#![allow(clippy::unwrap_used, clippy::panic)]

use cg_pcre2_syntax::ast::{Ast, CalloutKind, CharType, GroupKind, NodeKind};
use cg_pcre2_syntax::codes::*;
use cg_pcre2_syntax::parse::{ParseError, ParseOptions, opt, parse, parse_with_tables, xopt};
use cg_pcre2_syntax::units::CodeUnit;

fn options(options: u32, extra: u32) -> ParseOptions {
    ParseOptions {
        options,
        extra_options: extra,
        ..ParseOptions::default()
    }
}

/// `s` in UTF-16 code units (a non-UTF 16-bit pattern of BMP characters
/// is the same units).
fn w16(s: &str) -> Vec<u16> {
    s.encode_utf16().collect()
}

/// `s` in UTF-32 code units.
fn w32(s: &str) -> Vec<u32> {
    s.chars().map(u32::from).collect()
}

/// Text and raw units, concatenated.
fn cat16(parts: &[&[u16]]) -> Vec<u16> {
    parts.concat()
}

fn cat32(parts: &[&[u32]]) -> Vec<u32> {
    parts.concat()
}

fn ast_with<U: CodeUnit>(pattern: &[U], o: u32, x: u32) -> Ast {
    match parse(pattern, &options(o, x)) {
        Ok(ast) => ast,
        Err(e) => panic!("{pattern:x?}: unexpected {e:?}"),
    }
}

fn snap<U: CodeUnit>(pattern: &[U], o: u32, x: u32) -> String {
    ast_with(pattern, o, x).to_string()
}

fn err<U: CodeUnit>(pattern: &[U], o: u32, x: u32) -> (i32, usize) {
    match parse(pattern, &options(o, x)) {
        Ok(ast) => panic!("{pattern:x?}: expected an error, got {ast}"),
        Err(ParseError { code, offset }) => (code, offset),
    }
}

/// The root node's kind.
fn root(ast: &Ast) -> &NodeKind {
    &ast.root_node().unwrap().kind
}

const UTF: u32 = opt::UTF;

#[test]
fn characters_above_0xff_outside_utf() {
    // Escapes may name any character that fits one code unit.
    assert_eq!(snap(&w16(r"\x{ffff}"), 0, 0), r"\x{ffff}");
    assert_eq!(snap(&w16(r"\o{177777}"), 0, 0), r"\x{ffff}");
    assert_eq!(
        snap(&w16(r"\u{ffff}"), opt::ALT_BSUX, xopt::ALT_BSUX),
        r"\x{ffff}"
    );
    assert_eq!(snap(&w32(r"\x{10000}"), 0, 0), r"\x{10000}");
    assert_eq!(snap(&w32(r"\x{ffffffff}"), 0, 0), r"\x{ffffffff}");
    assert_eq!(snap(&w32(r"\o{37777777777}"), 0, 0), r"\x{ffffffff}");
    assert_eq!(
        snap(&w32(r"\u{10000}"), opt::ALT_BSUX, xopt::ALT_BSUX),
        r"\x{10000}"
    );
    // \777 is 0x1ff: an error only in the 8-bit library.
    assert_eq!(snap(&w16(r"\777"), 0, 0), r"\x{1ff}");
    assert_eq!(snap(&w32(r"\777"), 0, 0), r"\x{1ff}");
    assert_eq!(err(br"\777", 0, 0), (ERROR_OCTAL_BYTE_TOO_BIG, 4));

    // Literal units above 0xff, a lone surrogate included, are characters.
    let p = cat16(&[&w16("a"), &[0x100, 0xffff, 0xd800], &w16("b")]);
    assert_eq!(snap(&p, 0, 0), r"(cat 'a' \x{100} \x{ffff} \x{d800} 'b')");
    let p = cat32(&[&w32("a"), &[0x1_0000, 0xffff_ffff], &w32("b")]);
    assert_eq!(snap(&p, 0, 0), r"(cat 'a' \x{10000} \x{ffffffff} 'b')");
    let p = cat16(&[&w16("["), &[0xd800], &w16("-"), &[0xdfff], &w16("]")]);
    assert_eq!(snap(&p, 0, 0), r"[\x{d800}-\x{dfff}]");
    // Extended mode skips U+2028 written as one unit.
    let p = cat16(&[&w16("a"), &[0x2028], &w16("b")]);
    assert_eq!(snap(&p, opt::EXTENDED, 0), "(cat 'a' 'b')");
}

/// A unit whose low byte is a metacharacter is a literal, never syntax.
#[test]
fn wide_units_are_never_syntax() {
    let p: Vec<u16> = br"(\*[|)".iter().map(|&b| 0x100 | u16::from(b)).collect();
    assert_eq!(
        snap(&p, 0, 0),
        r"(cat \x{128} \x{15c} \x{12a} \x{15b} \x{17c} \x{129})"
    );
    let p: Vec<u32> = b"(?)".iter().map(|&b| 0x1_0000 | u32::from(b)).collect();
    assert_eq!(snap(&p, 0, 0), r"(cat \x{10028} \x{1003f} \x{10029})");
    // \c needs a printable ASCII character: 0x100 is not "@".
    let p = cat16(&[&w16(r"\c"), &[0x100]]);
    assert_eq!(err(&p, 0, 0), (ERROR_BACKSLASH_C_SYNTAX, 3));
    // An alpha assertion needs a lower-case letter: 0x161 is not "a".
    let p = cat16(&[&w16("(*"), &[0x161], &w16("a:x)")]);
    assert_eq!(err(&p, 0, 0), (ERROR_VERB_UNKNOWN, 2));
    // A callout string delimiter is ASCII: 0x122 is not '"'.
    let p = cat16(&[&w16("(?C"), &[0x122], &w16("x"), &[0x122], &w16(")")]);
    assert_eq!(err(&p, 0, 0), (ERROR_CALLOUT_BAD_STRING_DELIMITER, 4));
}

/// Negative: one past the largest character of each width is error 134.
#[test]
fn code_point_too_big_one_past_each_width() {
    assert_eq!(err(br"\x{100}", 0, 0), (ERROR_CODE_POINT_TOO_BIG, 6));
    // testoutput11-16:533 /\x{10000}/
    assert_eq!(err(&w16(r"\x{10000}"), 0, 0), (ERROR_CODE_POINT_TOO_BIG, 8));
    // testoutput11-16:554 /\x{ffffffff}/
    assert_eq!(
        err(&w16(r"\x{ffffffff}"), 0, 0),
        (ERROR_CODE_POINT_TOO_BIG, 11)
    );
    assert_eq!(
        err(&w16(r"\o{200000}"), 0, 0),
        (ERROR_CODE_POINT_TOO_BIG, 9)
    );
    // testoutput11-32:548 /\x{100000000}/ and :558 /\o{40000000000}/
    assert_eq!(
        err(&w32(r"\x{100000000}"), 0, 0),
        (ERROR_CODE_POINT_TOO_BIG, 12)
    );
    assert_eq!(
        err(&w32(r"\o{40000000000}"), 0, 0),
        (ERROR_CODE_POINT_TOO_BIG, 14)
    );
    // \u{} has its own error.
    assert_eq!(
        err(&w16(r"\u{10000}"), opt::ALT_BSUX, xopt::ALT_BSUX),
        (ERROR_BACKSLASH_U_CODE_POINT_TOO_BIG, 9)
    );
    // In UTF mode the limit is 0x10ffff at every width (testoutput12-16
    // and -32: /\x{110000}/utf and /\o{4200000}/utf).
    assert_eq!(snap(&w16(r"\x{10ffff}"), UTF, 0), r"\x{10ffff}");
    assert_eq!(snap(&w32(r"\x{10ffff}"), UTF, 0), r"\x{10ffff}");
    for o in [UTF, UTF | opt::NO_UTF_CHECK] {
        assert_eq!(
            err(&w16(r"\x{110000}"), o, 0),
            (ERROR_CODE_POINT_TOO_BIG, 9)
        );
        assert_eq!(
            err(&w32(r"\x{110000}"), o, 0),
            (ERROR_CODE_POINT_TOO_BIG, 9)
        );
        assert_eq!(
            err(&w16(r"\o{4200000}"), o, 0),
            (ERROR_CODE_POINT_TOO_BIG, 10)
        );
    }
}

#[test]
fn surrogate_escapes_per_width() {
    // A surrogate escape is refused in UTF mode at both widths...
    assert_eq!(
        err(&w16(r"\x{d800}"), UTF, 0),
        (ERROR_UNICODE_DISALLOWED_CODE_POINT, 7)
    );
    assert_eq!(
        err(&w32(r"\x{d800}"), UTF, 0),
        (ERROR_UNICODE_DISALLOWED_CODE_POINT, 7)
    );
    // ...PCRE2_EXTRA_ALLOW_SURROGATE_ESCAPES allows it in UTF-32...
    let sur = xopt::ALLOW_SURROGATE_ESCAPES;
    assert_eq!(snap(&w32(r"\x{d800}"), UTF, sur), r"\x{d800}");
    // ...and is itself an error in UTF-16, at the end of the start items
    // (testoutput12-16:1435 /\x{d800}/I,utf,allow_surrogate_escapes).
    assert_eq!(
        err(&w16(r"\x{d800}"), UTF, sur),
        (ERROR_NO_SURROGATES_IN_UTF16, 0)
    );
    assert_eq!(
        err(&w16("(*UTF)a"), 0, sur),
        (ERROR_NO_SURROGATES_IN_UTF16, 6)
    );
    // Outside UTF mode it is no error.
    assert_eq!(snap(&w16("a"), 0, sur), "'a'");
}

#[test]
fn surrogate_pairs_in_utf16_patterns() {
    let ast = ast_with(&w16("a\u{1f600}b"), UTF, 0);
    assert_eq!(ast.to_string(), r"(cat 'a' \x{1f600} 'b')");
    // Spans and offsets are in code units: the pair is units 1..3.
    let NodeKind::Concat(items) = root(&ast) else {
        panic!("{ast}")
    };
    let pair = ast.get(items[1]).unwrap();
    assert_eq!((pair.span.start, pair.span.end), (1, 3));
    assert_eq!(err(&w16("\u{1f600}\\"), UTF, 0), (ERROR_END_BACKSLASH, 3));
    assert_eq!(
        err(&w16("\u{1f600})"), UTF, 0),
        (ERROR_UNMATCHED_CLOSING_PARENTHESIS, 3)
    );
    // In a class and a range.
    assert_eq!(
        snap(&w16("[\u{1f600}-\u{1f64f}]"), UTF, 0),
        r"[\x{1f600}-\x{1f64f}]"
    );
    // UTF-32 has no pairs.
    assert_eq!(snap(&w32("a\u{1f600}"), UTF, 0), r"(cat 'a' \x{1f600})");
}

/// Negative: invalid UTF-16 and UTF-32 patterns return upstream's UTF
/// error and the code-unit offset of the bad character.
#[test]
fn invalid_utf_patterns_are_refused() {
    // testoutput12-16:775 a lone low surrogate.
    assert_eq!(err(&[0xdc00u16], UTF, 0), (ERROR_UTF16_ERR3, 0));
    // A high surrogate truncated at the end, and one before a non-low.
    assert_eq!(
        err(&cat16(&[&w16("a"), &[0xd800]]), UTF, 0),
        (ERROR_UTF16_ERR1, 1)
    );
    assert_eq!(
        err(&cat16(&[&[0xd800], &w16("A")]), UTF, 0),
        (ERROR_UTF16_ERR2, 0)
    );
    // The check runs after the start items, over the whole pattern.
    assert_eq!(
        err(&cat16(&[&w16("(*UTF)ab"), &[0xdc00]]), 0, 0),
        (ERROR_UTF16_ERR3, 8)
    );
    // testoutput12-32:770 a surrogate, and a value above 0x10ffff.
    assert_eq!(err(&[0xd800u32], UTF, 0), (ERROR_UTF32_ERR1, 0));
    assert_eq!(
        err(&cat32(&[&w32("A"), &[0x11_0000]]), UTF, 0),
        (ERROR_UTF32_ERR2, 1)
    );
    // Under PCRE2_NO_UTF_CHECK decoding is total: a bad unit reads as the
    // character of its value.
    let unchecked = UTF | opt::NO_UTF_CHECK;
    assert_eq!(
        snap(&cat16(&[&[0xdc00], &w16("a"), &[0xd800]]), unchecked, 0),
        r"(cat \x{dc00} 'a' \x{d800})"
    );
    assert_eq!(snap(&[0x11_0000u32], unchecked, 0), r"\x{110000}");
}

#[test]
fn start_items_name_the_width() {
    // (*UTFn) is (*UTF16) or (*UTF32); the others are unknown verbs.
    assert_eq!(snap(&w16(r"(*UTF16)\x{11234}"), 0, 0), r"\x{11234}");
    assert_eq!(snap(&w32(r"(*UTF32)\x{11234}"), 0, 0), r"\x{11234}");
    assert_eq!(err(&w16("(*UTF8)a"), 0, 0), (ERROR_VERB_UNKNOWN, 6));
    // testoutput12-32:525 /(*UTF16)\x{11234}/
    assert_eq!(
        err(&w32(r"(*UTF16)\x{11234}"), 0, 0),
        (ERROR_VERB_UNKNOWN, 7)
    );
    // testoutput12-16:564 /(*CRLF)(*UTF32)(*BSR_UNICODE)a\Rb/I
    assert_eq!(
        err(&w16(r"(*CRLF)(*UTF32)(*BSR_UNICODE)a\Rb"), 0, 0),
        (ERROR_VERB_UNKNOWN, 14)
    );
    // testoutput12-16:544 /(*UTF-32)\x{11234}/
    assert_eq!(
        err(&w16(r"(*UTF-32)\x{11234}"), 0, 0),
        (ERROR_VERB_UNKNOWN, 5)
    );
    // The 8-bit library keeps (*UTF8).
    assert_eq!(err(b"(*UTF16)a", 0, 0), (ERROR_VERB_UNKNOWN, 7));
    assert_eq!(snap(b"(*UTF8)a", 0, 0), "'a'");
    // testoutput12-16:915 and 922: the lockouts.
    assert_eq!(
        err(&w16("(*UTF)abc"), opt::NEVER_UTF, 0),
        (ERROR_UTF_IS_DISABLED, 6)
    );
    assert_eq!(
        err(&w32("(*UCP)abc"), opt::NEVER_UCP, 0),
        (ERROR_UCP_IS_DISABLED, 6)
    );
}

#[test]
fn turkish_casing_needs_utf_only_in_8_bit() {
    let turkish = xopt::TURKISH_CASING;
    assert_eq!(snap(&w16("i"), opt::UCP, turkish), "'i'");
    assert_eq!(snap(&w32("i"), opt::UCP, turkish), "'i'");
    assert_eq!(
        err(b"i", opt::UCP, turkish),
        (ERROR_TURKISH_CASING_REQUIRES_UTF, 0)
    );
    // testoutput11-16:769 /i/turkish_casing
    assert_eq!(
        err(&w16("i"), 0, turkish),
        (ERROR_EXTRA_CASING_REQUIRES_UNICODE, 0)
    );
}

/// Group names are code units, widened, at every width.
#[test]
fn group_names_are_code_units() {
    let name_of = |ast: &Ast| -> Vec<u32> {
        let NodeKind::Group(g) = root(ast) else {
            panic!("{ast}")
        };
        let GroupKind::Capture { name: Some(name) } = &g.kind else {
            panic!("{ast}")
        };
        name.text.to_vec()
    };
    // A UTF-16 name: é is one unit, U+1D400 (a letter) two.
    assert_eq!(name_of(&ast_with(&w16("(?<\u{e9}>a)"), UTF, 0)), [0xe9]);
    let ast = ast_with(&w16("(?<\u{1d400}x>a)"), UTF, 0);
    assert_eq!(name_of(&ast), [0xd835, 0xdc00, 0x78]);
    assert_eq!(ast.to_string(), r"(capture <\x{d835}\x{dc00}x> 'a')");
    let ast = ast_with(&w32("(?<\u{1d400}x>a)"), UTF, 0);
    assert_eq!(name_of(&ast), [0x1d400, 0x78]);
    // References keep the name as units too.
    assert_eq!(
        snap(&w16("(?<\u{e9}>a)\\k<\u{e9}>"), UTF, 0),
        r"(cat (capture <\x{e9}> 'a') (backref <\x{e9}>))"
    );

    // The 128-unit limit counts the width's units: 64 pairs fit UTF-16,
    // 65 do not; 65 characters fit UTF-32, 129 do not.
    let bold = |n: usize| "\u{1d400}".repeat(n);
    let _ = ast_with(&w16(&format!("(?<{}>a)", bold(64))), UTF, 0);
    assert_eq!(
        err(&w16(&format!("(?<{}>a)", bold(65))), UTF, 0),
        (ERROR_SUBPATTERN_NAME_TOO_LONG, 133)
    );
    let _ = ast_with(&w32(&format!("(?<{}>a)", bold(65))), UTF, 0);
    assert_eq!(
        err(&w32(&format!("(?<{}>a)", bold(129))), UTF, 0),
        (ERROR_SUBPATTERN_NAME_TOO_LONG, 132)
    );
    let _ = ast_with(&w16(&format!("(?<{}>x)", "a".repeat(128))), 0, 0);
    assert_eq!(
        err(&w16(&format!("(?<{}>x)", "a".repeat(129))), 0, 0),
        (ERROR_SUBPATTERN_NAME_TOO_LONG, 132)
    );

    // testoutput12-16 and -32: /(?'٠ABC'...)/utf, /(?(á/utf
    assert_eq!(
        err(&w16("(?'\u{660}ABC'...)"), UTF, 0),
        (ERROR_INVALID_SUBPATTERN_NAME, 4)
    );
    assert_eq!(
        err(&w32("(?(\u{e1}"), UTF, 0),
        (ERROR_MISSING_NAME_TERMINATOR, 4)
    );
}

/// Negative: outside UTF mode a name character is a unit below 256 that
/// the tables mark as a word character. A wide unit is never one, even
/// when its low byte is a letter.
#[test]
fn wide_units_end_a_non_utf_name() {
    for wide in [0x141u16, 0x100] {
        let p = cat16(&[&w16("(?<a"), &[wide], &w16(">x)")]);
        assert_eq!(err(&p, 0, 0), (ERROR_MISSING_NAME_TERMINATOR, 4));
    }
    let p = cat32(&[&w32("(?<a"), &[0x1_0041], &w32(">x)")]);
    assert_eq!(err(&p, 0, 0), (ERROR_MISSING_NAME_TERMINATOR, 4));
    // Tables that mark every character below 256 as a word character.
    let mut tables = std::vec![0u8; 1088];
    for b in &mut tables[832..1088] {
        *b = 0x10; // ctype_word
    }
    let p = cat16(&[&w16("(?<a"), &[0xe9, 0x141], &w16(">x)")]);
    assert_eq!(
        parse_with_tables(&p, &options(0, 0), Some(&tables)),
        Err(ParseError {
            code: ERROR_MISSING_NAME_TERMINATOR,
            offset: 5
        })
    );
}

#[test]
fn verb_names_per_width() {
    let mark = |ast: &Ast| -> Vec<u32> {
        let NodeKind::Verb(v) = root(ast) else {
            panic!("{ast}")
        };
        v.name.as_deref().unwrap().to_vec()
    };
    // Verb names are characters; the compiler encodes them.
    assert_eq!(
        mark(&ast_with(&w16("(*MARK:\u{1f600})"), UTF, 0)),
        [0x1f600]
    );
    let p = cat16(&[&w16("(*MARK:a"), &[0x100], &w16(")")]);
    assert_eq!(mark(&ast_with(&p, 0, 0)), [0x61, 0x100]);

    // The limit is 255 code units in the 8-bit library, 65535 in the
    // others (MAX_MARK).
    let long = |n: usize| format!("(*MARK:{})", "a".repeat(n));
    assert_eq!(
        err(long(256).as_bytes(), 0, 0),
        (ERROR_VERB_NAME_TOO_LONG, 263)
    );
    let _ = ast_with(&w16(&long(256)), 0, 0);
    let _ = ast_with(&w32(&long(256)), 0, 0);
    // A 65535-unit name parses (upstream's compiler then reports the
    // pattern too large, error 120, which is not the parser's).
    let _ = ast_with(&w16(&long(65535)), 0, 0);
    assert_eq!(
        err(&w16(&long(65536)), 0, 0),
        (ERROR_VERB_NAME_TOO_LONG, 65543)
    );
    assert_eq!(
        err(&w32(&long(65536)), 0, 0),
        (ERROR_VERB_NAME_TOO_LONG, 65543)
    );
    // In UTF-16 the limit counts the encoded units: 32768 pairs are 65536.
    let pairs = format!("(*MARK:{})", "\u{1f600}".repeat(32768));
    assert_eq!(err(&w16(&pairs), UTF, 0), (ERROR_VERB_NAME_TOO_LONG, 65543));
    // The same characters are 32768 units in UTF-32.
    let _ = ast_with(&w32(&pairs), UTF, 0);
}

/// Callout strings are code units, widened.
#[test]
fn callout_strings_are_code_units() {
    let text_of = |ast: &Ast| -> Vec<u32> {
        let NodeKind::Callout(c) = root(ast) else {
            panic!("{ast}")
        };
        let CalloutKind::String { text, .. } = &c.kind else {
            panic!("{ast}")
        };
        text.to_vec()
    };
    let p = cat16(&[&w16("(?C\"a"), &[0x100], &w16("b\")")]);
    assert_eq!(text_of(&ast_with(&p, 0, 0)), [0x61, 0x100, 0x62]);
    assert_eq!(snap(&p, 0, 0), r#"(callout "'a'\x{100}'b'")"#);
    // In UTF-16 a pair stays two units.
    let ast = ast_with(&w16("(?C\"\u{1f600}\")"), UTF, 0);
    assert_eq!(text_of(&ast), [0xd83d, 0xde00]);
    let ast = ast_with(&w32("(?C{\u{1f600}}}})"), UTF, 0);
    assert_eq!(text_of(&ast), [0x1f600, 0x7d]);
}

#[test]
fn backslash_c_is_one_code_unit() {
    let ast = ast_with(&w16(r"a\Cb"), 0, 0);
    let NodeKind::Concat(items) = root(&ast) else {
        panic!("{ast}")
    };
    assert_eq!(
        ast.get(items[1]).unwrap().kind,
        NodeKind::CharType(CharType::CodeUnit)
    );
    assert_eq!(snap(&w32(r"a\Cb"), 0, 0), r"(cat 'a' \C 'b')");
    // In UTF-16 mode it does not parse (ABI-031); a UTF-32 unit is a whole
    // character, so it stays there.
    assert_eq!(
        err(&w16(r"a\Cb"), UTF, 0),
        (ERROR_BACKSLASH_C_LIBRARY_DISABLED, 3)
    );
    assert_eq!(snap(&w32(r"a\Cb"), UTF, 0), r"(cat 'a' \C 'b')");
    // testoutput12-16:1514 /^\cģ/utf
    assert_eq!(
        err(&w16("^\\c\u{123}"), UTF, 0),
        (ERROR_BACKSLASH_C_SYNTAX, 4)
    );
    // testoutput12-16:1423 /\p{  Aሴ}/utf
    assert_eq!(
        err(&w16("\\p{  A\u{1234}}"), UTF, 0),
        (ERROR_MALFORMED_UNICODE_PROPERTY, 7)
    );
}

/// Negative: nesting is still bounded by `parens_nest_limit` at the wide
/// widths, and deep nesting does not recurse.
#[test]
fn deep_nesting_stops_at_the_limit() {
    let nested = |n: usize| format!("{}{}", "(".repeat(n), ")".repeat(n));
    let _ = ast_with(&w16(&nested(250)), 0, 0);
    assert_eq!(
        err(&w16(&nested(251)), 0, 0),
        (ERROR_PARENTHESES_NEST_TOO_DEEP, 251)
    );
    assert_eq!(
        err(&w32(&nested(251)), 0, 0),
        (ERROR_PARENTHESES_NEST_TOO_DEEP, 251)
    );
    assert_eq!(
        err(&w16(&"(".repeat(100_000)), 0, 0),
        (ERROR_PARENTHESES_NEST_TOO_DEEP, 251)
    );
    let opts = ParseOptions {
        parens_nest_limit: u32::MAX,
        ..ParseOptions::default()
    };
    let deep = format!("{}a{}", "(?:".repeat(100_000), ")".repeat(100_000));
    assert!(parse(&w32(&deep), &opts).is_ok());
}
