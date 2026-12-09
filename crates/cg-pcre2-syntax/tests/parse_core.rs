//! Parser core (issue #4): AST snapshots for the core constructs, and every
//! error they can raise with upstream's code and offset.
//!
//! Expected errors cite the PCRE2 10.49 `testdata/testoutputN` line that
//! shows them (`Failed: error NNN at offset M`). Pairs without a citation
//! were checked against Wolfi's libpcre2-8 10.49 (`pcre2_compile`).
#![allow(clippy::unwrap_used, clippy::panic)]

use cg_pcre2_syntax::ast::{
    Ast, CharType, Greed, GroupKind, NodeKind, OptionBits, Reference, Span,
};
use cg_pcre2_syntax::codes::*;
use cg_pcre2_syntax::parse::{ParseError, ParseOptions, opt, parse, xopt};

fn options(options: u32, extra: u32) -> ParseOptions {
    ParseOptions {
        options,
        extra_options: extra,
        ..ParseOptions::default()
    }
}

fn ast_with(pattern: &[u8], opts: &ParseOptions) -> Ast {
    match parse(pattern, opts) {
        Ok(ast) => ast,
        Err(e) => panic!("{:?}: unexpected {e:?}", String::from_utf8_lossy(pattern)),
    }
}

/// The S-expression snapshot of `pattern` under `options`/`extra`.
fn snap_with(pattern: &[u8], o: u32, x: u32) -> String {
    ast_with(pattern, &options(o, x)).to_string()
}

fn snap(pattern: &[u8]) -> String {
    snap_with(pattern, 0, 0)
}

fn err_with(pattern: &[u8], o: u32, x: u32) -> (i32, usize) {
    match parse(pattern, &options(o, x)) {
        Ok(ast) => panic!(
            "{:?}: expected an error, got {ast}",
            String::from_utf8_lossy(pattern)
        ),
        Err(ParseError { code, offset }) => (code, offset),
    }
}

fn err(pattern: &[u8]) -> (i32, usize) {
    err_with(pattern, 0, 0)
}

// ---- Snapshots ----

#[test]
fn literals_and_concatenation() {
    assert_eq!(snap(b""), "empty");
    assert_eq!(snap(b"a"), "'a'");
    assert_eq!(snap(b"abc"), "(cat 'a' 'b' 'c')");
    assert_eq!(snap(b" #"), "(cat \\x{20} '#')");
    // A byte above 0x7f is one character outside UTF mode.
    assert_eq!(snap(b"\xc3\xa9"), "(cat \\x{c3} \\x{a9})");
    // In UTF mode it is decoded.
    assert_eq!(snap_with(b"\xc3\xa9", opt::UTF, 0), "\\x{e9}");
    assert_eq!(snap_with(b"\xf0\x9f\x98\x80", opt::UTF, 0), "\\x{1f600}");
    // Characters that are only special elsewhere are literals here.
    assert_eq!(snap(b"}]-,:"), "(cat '}' ']' '-' ',' ':')");
}

#[test]
fn simple_escapes() {
    assert_eq!(
        snap(b"\\a\\e\\f\\n\\r\\t"),
        "(cat \\x{7} \\x{1b} \\x{c} \\x{a} \\x{d} \\x{9})"
    );
    // Non-alphanumerics are literal after a backslash.
    assert_eq!(snap(b"\\.\\*\\\\\\["), "(cat '.' '*' \\x{5c} '[')");
    assert_eq!(
        snap(b"\\cA\\cz\\c?\\c@"),
        "(cat \\x{1} \\x{1a} \\x{7f} \\x{0})"
    );
    // PCRE2_EXTRA_ESCAPED_CR_IS_LF
    assert_eq!(snap_with(b"\\r", 0, xopt::ESCAPED_CR_IS_LF), "\\x{a}");
    // A non-ASCII character after a backslash is a literal.
    assert_eq!(snap_with(b"\\\xc3\xa9", opt::UTF, 0), "\\x{e9}");
}

#[test]
fn octal_escapes() {
    assert_eq!(snap(b"\\0"), "\\x{0}");
    assert_eq!(snap(b"\\012"), "\\x{a}");
    // At most three octal digits: \0123 is \012 then 3.
    assert_eq!(snap(b"\\0123"), "(cat \\x{a} '3')");
    assert_eq!(snap(b"\\377"), "\\x{ff}");
    assert_eq!(snap(b"\\o{101}"), "'A'");
    assert_eq!(snap(b"\\o{ 0101 }"), "'A'");
    // \12 is octal while there are fewer than 12 captures, else a
    // backreference.
    assert_eq!(snap(b"\\12"), "\\x{a}");
    assert!(snap(b"((((((((((((a))))))))))))\\12").ends_with("(backref 12))"));
    // In UTF mode octal values above \377 are allowed.
    assert_eq!(snap_with(b"\\400", opt::UTF, 0), "\\x{100}");
    assert_eq!(snap_with(b"\\o{20000}", opt::UTF, 0), "\\x{2000}");
}

#[test]
fn python_octal() {
    let x = xopt::PYTHON_OCTAL;
    // Three octal digits, or a leading zero, make an octal escape.
    assert_eq!(snap_with(b"\\101", 0, x), "'A'");
    assert_eq!(snap_with(b"\\01", 0, x), "\\x{1}");
    // Anything else is a backreference, however many groups exist.
    assert_eq!(snap_with(b"\\12", 0, x), "(backref 12)");
    assert_eq!(snap_with(b"\\1012", 0, x), "(cat 'A' '2')");
    assert_eq!(snap_with(b"\\81", 0, x), "(backref 81)");
}

#[test]
fn hex_escapes() {
    assert_eq!(snap(b"\\x41"), "'A'");
    assert_eq!(snap(b"\\x4"), "\\x{4}");
    assert_eq!(snap(b"\\x41g"), "(cat 'A' 'g')");
    assert_eq!(snap(b"\\x{41}"), "'A'");
    assert_eq!(snap(b"\\x{ 41 }"), "'A'");
    assert_eq!(snap(b"\\x{0000000000041}"), "'A'");
    assert_eq!(snap(b"\\x{ff}"), "\\x{ff}");
    assert_eq!(snap_with(b"\\x{10ffff}", opt::UTF, 0), "\\x{10ffff}");
    assert_eq!(snap_with(b"\\N{U+0041}", opt::UTF, 0), "'A'");
    assert_eq!(snap_with(b"\\N{ U+41 }", opt::UTF, 0), "'A'");
    // Surrogates are allowed with PCRE2_EXTRA_ALLOW_SURROGATE_ESCAPES.
    assert_eq!(
        snap_with(b"\\x{d800}", opt::UTF, xopt::ALLOW_SURROGATE_ESCAPES),
        "\\x{d800}"
    );
}

#[test]
fn alt_bsux() {
    for (o, x) in [(opt::ALT_BSUX, 0), (0, xopt::ALT_BSUX)] {
        assert_eq!(snap_with(b"\\u0041", o, x), "'A'");
        assert_eq!(snap_with(b"\\u004", o, x), "(cat 'u' '0' '0' '4')");
        assert_eq!(snap_with(b"\\U", o, x), "'U'");
        assert_eq!(snap_with(b"\\x41", o, x), "'A'");
        // \x needs exactly two hex digits, else it is a literal x.
        assert_eq!(snap_with(b"\\x4", o, x), "(cat 'x' '4')");
        // ... so "{41}" quantifies it.
        assert_eq!(snap_with(b"\\x{41}", o, x), "(repeat {41,41} 'x')");
    }
    // PCRE2_ALT_BSUX: \u{ is a literal u, then a quantifier.
    assert_eq!(snap_with(b"\\u{3}", opt::ALT_BSUX, 0), "(repeat {3,3} 'u')");
    // PCRE2_EXTRA_ALT_BSUX: \u{hh..} is a code point, and a malformed \u{
    // is the two literals "u{".
    assert_eq!(snap_with(b"\\u{41}", 0, xopt::ALT_BSUX), "'A'");
    assert_eq!(
        snap_with(b"\\u{ 41}", 0, xopt::ALT_BSUX),
        "(cat 'u' '{' \\x{20} '4' '1' '}')"
    );
    assert_eq!(snap_with(b"\\u{}", 0, xopt::ALT_BSUX), "(cat 'u' '{' '}')");
}

#[test]
fn character_types() {
    assert_eq!(
        snap(b"\\d\\D\\s\\S\\w\\W\\h\\H\\v\\V\\R\\N\\X\\C."),
        "(cat \\d \\D \\s \\S \\w \\W \\h \\H \\v \\V \\R \\N \\X \\C dot)"
    );
    // \N followed by a quantifier.
    assert_eq!(snap(b"\\N{2,3}"), "(repeat {2,3} \\N)");
}

#[test]
fn anchors() {
    assert_eq!(
        snap(b"^\\A\\Z\\z\\b\\B\\G\\K$"),
        "(cat ^ \\A \\Z \\z \\b \\B \\G \\K $)"
    );
}

#[test]
fn alternation() {
    assert_eq!(snap(b"a|b"), "(alt 'a' 'b')");
    assert_eq!(snap(b"ab|c|"), "(alt (cat 'a' 'b') 'c' empty)");
    assert_eq!(snap(b"|"), "(alt empty empty)");
}

#[test]
fn groups() {
    assert_eq!(snap(b"(a)"), "(capture 'a')");
    assert_eq!(snap(b"()"), "(capture empty)");
    assert_eq!(snap(b"(a|b)c"), "(cat (capture (alt 'a' 'b')) 'c')");
    assert_eq!(snap(b"(?:a|)"), "(group (alt 'a' empty))");
    assert_eq!(snap(b"(?<n>a)"), "(capture <n> 'a')");
    assert_eq!(snap(b"(?'n_1'a)"), "(capture <n_1> 'a')");
    assert_eq!(snap(b"(?P<N>a)"), "(capture <N> 'a')");
    assert_eq!(
        snap(b"((a)(?:b))"),
        "(capture (cat (capture 'a') (group 'b')))"
    );
    // PCRE2_NO_AUTO_CAPTURE turns plain ( ) into non-capturing groups.
    assert_eq!(
        snap_with(b"(a)(?<n>b)", opt::NO_AUTO_CAPTURE, 0),
        "(cat (group 'a') (capture <n> 'b'))"
    );
    // UTF group names may hold letters beyond ASCII.
    assert_eq!(
        snap_with("(?<été>a)".as_bytes(), opt::UTF, 0),
        "(capture <\\x{c3}\\x{a9}t\\x{c3}\\x{a9}> 'a')"
    );
}

#[test]
fn quantifiers() {
    assert_eq!(snap(b"a*"), "(repeat {0,} 'a')");
    assert_eq!(snap(b"a+"), "(repeat {1,} 'a')");
    assert_eq!(snap(b"a?"), "(repeat {0,1} 'a')");
    assert_eq!(snap(b"a{3}"), "(repeat {3,3} 'a')");
    assert_eq!(snap(b"a{3,}"), "(repeat {3,} 'a')");
    assert_eq!(snap(b"a{3,5}"), "(repeat {3,5} 'a')");
    assert_eq!(snap(b"a{,5}"), "(repeat {0,5} 'a')");
    assert_eq!(snap(b"a{ 3 , 5 }"), "(repeat {3,5} 'a')");
    assert_eq!(snap(b"a{65535}"), "(repeat {65535,65535} 'a')");
    // Lazy and possessive.
    assert_eq!(snap(b"a*?"), "(repeat {0,}? 'a')");
    assert_eq!(snap(b"a++"), "(repeat {1,}+ 'a')");
    assert_eq!(snap(b"a{2,3}?"), "(repeat {2,3}? 'a')");
    assert_eq!(snap(b"a{2}+"), "(repeat {2,2}+ 'a')");
    // The quantifier binds to the last item only.
    assert_eq!(snap(b"ab*"), "(cat 'a' (repeat {0,} 'b'))");
    assert_eq!(snap(b"(ab)*"), "(repeat {0,} (capture (cat 'a' 'b')))");
    assert_eq!(
        snap(b"\\d+\\X?"),
        "(cat (repeat {1,} \\d) (repeat {0,1} \\X))"
    );
    assert_eq!(snap(b"\\Qa+\\E+"), "(cat 'a' (repeat {1,} '+'))");
    // \Q\E is invisible to quantification, as in Perl.
    assert_eq!(snap(b"a\\Q\\E+"), "(repeat {1,} 'a')");
    assert_eq!(snap(b"a+\\Q\\E+"), "(repeat {1,}+ 'a')");
}

#[test]
fn brace_literals() {
    // { that does not start a valid quantifier is a literal.
    assert_eq!(snap(b"a{"), "(cat 'a' '{')");
    assert_eq!(snap(b"a{,}"), "(cat 'a' '{' ',' '}')");
    assert_eq!(snap(b"a{1"), "(cat 'a' '{' '1')");
    assert_eq!(snap(b"a{1,"), "(cat 'a' '{' '1' ',')");
    assert_eq!(snap(b"a{x}"), "(cat 'a' '{' 'x' '}')");
    // Not "number too big": the syntax is checked first.
    assert_eq!(
        snap(b"X{123456ABC"),
        "(cat 'X' '{' '1' '2' '3' '4' '5' '6' 'A' 'B' 'C')"
    );
    assert_eq!(snap(b"{"), "'{'");
}

#[test]
fn quoting() {
    assert_eq!(snap(b"\\Qa.b\\E"), "(cat 'a' '.' 'b')");
    assert_eq!(snap(b"\\Q(a"), "(cat '(' 'a')");
    assert_eq!(snap(b"\\Q\\Ea"), "'a'");
    assert_eq!(snap(b"a\\E"), "'a'");
    assert_eq!(snap(b"\\Q\\\\E"), "\\x{5c}");
}

#[test]
fn literal_option() {
    assert_eq!(
        snap_with(b"(a)\\1*", opt::LITERAL, 0),
        "(cat '(' 'a' ')' \\x{5c} '1' '*')"
    );
    assert_eq!(snap_with(b"a\\", opt::LITERAL, 0), "(cat 'a' \\x{5c})");
    assert_eq!(snap_with(b"", opt::LITERAL, 0), "empty");
    assert_eq!(
        snap_with(b"\xc3\xa9", opt::LITERAL | opt::UTF, 0),
        "\\x{e9}"
    );
}

#[test]
fn bad_escape_is_literal() {
    let x = xopt::BAD_ESCAPE_IS_LITERAL;
    assert_eq!(snap_with(b"\\j", 0, x), "'j'");
    assert_eq!(snap_with(b"\\x{zz}", 0, x), "(cat 'x' '{' 'z' 'z' '}')");
    assert_eq!(snap_with(b"a\\", 0, x), "(cat 'a' \\x{5c})");
    assert_eq!(snap_with(b"\\C", opt::NEVER_BACKSLASH_C, x), "'C'");
    // The rest is parsed normally: here "{8}" quantifies the literal o.
    assert_eq!(snap_with(b"\\o{8}", 0, x), "(repeat {8,8} 'o')");
}

#[test]
fn spans_and_options() {
    let ast = ast_with(b"ab(c)+|d", &options(opt::CASELESS, 0));
    let root = ast.root_node().unwrap();
    assert_eq!(root.span, Span::new(0, 8));
    let NodeKind::Alternation(branches) = &root.kind else {
        panic!("{ast}");
    };
    let first = ast.get(branches[0]).unwrap();
    assert_eq!(first.span, Span::new(0, 6));
    let NodeKind::Concat(items) = &first.kind else {
        panic!("{ast}");
    };
    let repeat = ast.get(items[2]).unwrap();
    assert_eq!(repeat.span, Span::new(2, 6));
    let NodeKind::Repeat(r) = &repeat.kind else {
        panic!("{ast}");
    };
    assert_eq!((r.min, r.max, r.greed), (1, None, Greed::Greedy));
    let group = ast.get(r.child).unwrap();
    assert_eq!(group.span, Span::new(2, 5));
    let NodeKind::Group(g) = &group.kind else {
        panic!("{ast}");
    };
    assert_eq!(g.kind, GroupKind::Capture { name: None });
    assert_eq!(ast.get(g.child).unwrap().span, Span::new(3, 4));
    assert_eq!(ast.get(branches[1]).unwrap().span, Span::new(7, 8));
    // Every node records the options in force.
    let caseless = OptionBits {
        compile: opt::CASELESS,
        extra: 0,
    };
    assert!(ast.nodes.iter().all(|n| n.options == caseless));
    assert_eq!(ast.options, caseless);
    // Children always precede their parents; the root is last.
    assert_eq!(ast.root.index(), ast.nodes.len() - 1);
}

#[test]
fn escape_spans() {
    let ast = ast_with(b"\\x{41}\\d\\1", &options(0, 0));
    let NodeKind::Concat(items) = &ast.root_node().unwrap().kind else {
        panic!("{ast}");
    };
    let spans: Vec<Span> = items.iter().map(|i| ast.get(*i).unwrap().span).collect();
    assert_eq!(spans, [Span::new(0, 6), Span::new(6, 8), Span::new(8, 10)]);
    assert_eq!(
        ast.get(items[1]).unwrap().kind,
        NodeKind::CharType(CharType::Digit)
    );
    // The backreference keeps its offset: a reference to a missing group
    // is reported at the end of it (the IR's check).
    assert_eq!(
        ast.get(items[2]).unwrap().kind,
        NodeKind::Backref(Reference::Number(1))
    );
}

// ---- Errors ----

#[test]
fn backslash_errors() {
    // testoutput2:984 /abc/\ -> 101 at 4
    assert_eq!(err(b"abc\\"), (ERROR_END_BACKSLASH, 4));
    assert_eq!(err(b"\\"), (ERROR_END_BACKSLASH, 1));
    // testoutput2:123 /ab\idef/ -> 103 at 4
    assert_eq!(err(b"ab\\idef"), (ERROR_UNKNOWN_ESCAPE, 4));
    for letter in b"IJMOTYijmqy" {
        assert_eq!(err(&[b'\\', *letter]), (ERROR_UNKNOWN_ESCAPE, 2));
    }
    // testoutput2:3355 /\F/ -> 137 at 2, and \l, \L, \u, \U (3359-3375)
    for letter in b"FlLuU" {
        assert_eq!(
            err(&[b'\\', *letter]),
            (ERROR_UNSUPPORTED_ESCAPE_SEQUENCE, 2)
        );
    }
    // testoutput2:3367 /\N{name}/ -> 137 at 3; 3383 /\N{,}/; 3387 /\N{25,ab}/
    assert_eq!(err(b"\\N{name}"), (ERROR_UNSUPPORTED_ESCAPE_SEQUENCE, 3));
    assert_eq!(err(b"\\N{,}"), (ERROR_UNSUPPORTED_ESCAPE_SEQUENCE, 3));
    assert_eq!(err(b"\\N{25,ab}"), (ERROR_UNSUPPORTED_ESCAPE_SEQUENCE, 3));
    // A bad number in a \N quantifier is reported at the "{".
    assert_eq!(err(b"\\N{99999}"), (ERROR_QUANTIFIER_TOO_BIG, 2));
}

#[test]
fn backslash_c_errors() {
    // testoutput2:10862 /^\c/ -> 102 at 3
    assert_eq!(err(b"^\\c"), (ERROR_END_BACKSLASH_C, 3));
    // testoutput2:10856 /^\cģ/ -> 168 at 4 (two bytes outside UTF mode)
    assert_eq!(err("^\\cģ".as_bytes()), (ERROR_BACKSLASH_C_SYNTAX, 4));
    // testoutput10:1642 /^\cģ/utf -> 168 at 5 (the whole character)
    assert_eq!(
        err_with("^\\cģ".as_bytes(), opt::UTF, 0),
        (ERROR_BACKSLASH_C_SYNTAX, 5)
    );
    assert_eq!(err(b"\\c\x01"), (ERROR_BACKSLASH_C_SYNTAX, 3));
    assert_eq!(err(b"\\c\x7f"), (ERROR_BACKSLASH_C_SYNTAX, 3));
}

#[test]
fn hex_errors() {
    // testoutput2:13630 /^A\x{/ -> 178 at 5; 13634 /\x{2/ -> 167 at 4
    assert_eq!(err(b"^A\\x{"), (ERROR_MISSING_OCTAL_OR_HEX_DIGITS, 5));
    assert_eq!(err(b"\\x{"), (ERROR_MISSING_OCTAL_OR_HEX_DIGITS, 3));
    assert_eq!(err(b"\\x{2"), (ERROR_INVALID_HEXADECIMAL, 4));
    // testoutput2:13622 /^A\x{zz}B/ -> 167 at 6; 13626 /^A\x{12Z/ -> 167 at 8
    assert_eq!(err(b"^A\\x{zz}B"), (ERROR_INVALID_HEXADECIMAL, 6));
    assert_eq!(err(b"^A\\x{12Z"), (ERROR_INVALID_HEXADECIMAL, 8));
    // testoutput2:13928 /\x{whatever}/ -> 167 at 4; 13924 /\x{}/ -> 178 at 3
    assert_eq!(err(b"\\x{whatever}"), (ERROR_INVALID_HEXADECIMAL, 4));
    assert_eq!(err(b"\\x{}"), (ERROR_MISSING_OCTAL_OR_HEX_DIGITS, 3));
    // testoutput2:13912 /\xthing/ -> 178 at 2; 13916 /^A\xZ/; 13920 /^A\x/
    assert_eq!(err(b"\\xthing"), (ERROR_MISSING_OCTAL_OR_HEX_DIGITS, 2));
    assert_eq!(err(b"^A\\xZ"), (ERROR_MISSING_OCTAL_OR_HEX_DIGITS, 4));
    assert_eq!(err(b"^A\\x"), (ERROR_MISSING_OCTAL_OR_HEX_DIGITS, 4));
    // Above 0xff outside UTF mode.
    assert_eq!(err(b"\\x{100}"), (ERROR_CODE_POINT_TOO_BIG, 6));
    // testoutput5:126 /\x{110000}/utf -> 134 at 9; 134 /\x{ffffffff}/ at 11;
    // 142 /\x{100000000}/ at 12
    let u = opt::UTF;
    assert_eq!(
        err_with(b"\\x{110000}", u, 0),
        (ERROR_CODE_POINT_TOO_BIG, 9)
    );
    assert_eq!(
        err_with(b"\\x{ffffffff}", u, 0),
        (ERROR_CODE_POINT_TOO_BIG, 11)
    );
    assert_eq!(
        err_with(b"\\x{100000000}", u, 0),
        (ERROR_CODE_POINT_TOO_BIG, 12)
    );
    // testoutput5:150 /\x{d800}/utf -> 173 at 7; 158 /\x{dfff}/ at 7
    assert_eq!(
        err_with(b"\\x{d800}", u, 0),
        (ERROR_UNICODE_DISALLOWED_CODE_POINT, 7)
    );
    assert_eq!(
        err_with(b"\\x{dfff}", u, 0),
        (ERROR_UNICODE_DISALLOWED_CODE_POINT, 7)
    );
}

#[test]
fn octal_errors() {
    // testoutput2:13613 /^A\o{1239}B/ -> 164 at 9; 13618 /^A\oB/ -> 155 at 4
    assert_eq!(err(b"^A\\o{1239}B"), (ERROR_INVALID_OCTAL, 9));
    assert_eq!(err(b"^A\\oB"), (ERROR_BACKSLASH_O_MISSING_BRACE, 4));
    // testoutput2:13638 /\o{7/ -> 164 at 4; 13900 /\othing/ -> 155 at 2
    assert_eq!(err(b"\\o{7"), (ERROR_INVALID_OCTAL, 4));
    assert_eq!(err(b"\\othing"), (ERROR_BACKSLASH_O_MISSING_BRACE, 2));
    assert_eq!(err(b"\\o"), (ERROR_BACKSLASH_O_MISSING_BRACE, 2));
    // testoutput2:13904 /\o{}/ -> 178 at 3; 13908 /\o{whatever}/ -> 164 at 4
    assert_eq!(err(b"\\o{}"), (ERROR_MISSING_OCTAL_OR_HEX_DIGITS, 3));
    assert_eq!(err(b"\\o{"), (ERROR_MISSING_OCTAL_OR_HEX_DIGITS, 3));
    assert_eq!(err(b"\\o{whatever}"), (ERROR_INVALID_OCTAL, 4));
    // testoutput10:2031 /\400/ -> 151 at 4
    assert_eq!(err(b"\\400"), (ERROR_OCTAL_BYTE_TOO_BIG, 4));
    assert_eq!(err(b"\\o{400}"), (ERROR_CODE_POINT_TOO_BIG, 6));
    // testoutput5:130 /\o{4200000}/utf -> 134 at 10; 138 /\o{37777777777}/
    // at 14; 146 /\o{77777777777}/ at 14
    let u = opt::UTF;
    assert_eq!(
        err_with(b"\\o{4200000}", u, 0),
        (ERROR_CODE_POINT_TOO_BIG, 10)
    );
    assert_eq!(
        err_with(b"\\o{37777777777}", u, 0),
        (ERROR_CODE_POINT_TOO_BIG, 14)
    );
    assert_eq!(
        err_with(b"\\o{77777777777}", u, 0),
        (ERROR_CODE_POINT_TOO_BIG, 14)
    );
    // testoutput5:154 /\o{154000}/utf -> 173 at 9; 162 /\o{157777}/ at 9
    assert_eq!(
        err_with(b"\\o{154000}", u, 0),
        (ERROR_UNICODE_DISALLOWED_CODE_POINT, 9)
    );
    assert_eq!(
        err_with(b"\\o{157777}", u, 0),
        (ERROR_UNICODE_DISALLOWED_CODE_POINT, 9)
    );
    // testoutput2:20742 /a\0b/no_bs0 -> 198 at 3; \00 and \x00 are fine
    let x = xopt::NO_BS0;
    assert_eq!(err_with(b"a\\0b", 0, x), (ERROR_MISSING_OCTAL_DIGIT, 3));
    assert_eq!(snap_with(b"\\00\\x00", 0, x), "(cat \\x{0} \\x{0})");
    // PCRE2_EXTRA_PYTHON_OCTAL rejects values above \377 even in UTF mode.
    let x = xopt::PYTHON_OCTAL;
    assert_eq!(err_with(b"\\400", 0, x), (ERROR_OVERSIZE_PYTHON_OCTAL, 4));
    assert_eq!(err_with(b"\\777", u, x), (ERROR_OVERSIZE_PYTHON_OCTAL, 4));
    assert_eq!(
        err_with(b"\\86666666", 0, x),
        (ERROR_SUBPATTERN_NUMBER_TOO_BIG, 9)
    );
}

#[test]
fn backreference_number_errors() {
    // testoutput2:20720 /a\800000b/ -> 161 at 8; 20725 at 11; 20730 at 12
    assert_eq!(err(b"a\\800000b"), (ERROR_SUBPATTERN_NUMBER_TOO_BIG, 8));
    assert_eq!(err(b"a\\800000000b"), (ERROR_SUBPATTERN_NUMBER_TOO_BIG, 11));
    assert_eq!(
        err(b"a\\8000000000b"),
        (ERROR_SUBPATTERN_NUMBER_TOO_BIG, 12)
    );
    // \1 to \7 followed by more digits than a group number fall back to
    // octal: \100000 is \100 then "000".
    assert_eq!(snap(b"\\100000"), "(cat '@' '0' '0' '0')");
}

#[test]
fn unicode_mode_errors() {
    // testoutput5:4798 /\N{U+}/ -> 193 at 6; 4814 /\N{U+1}/ at 7; 4818 at 8
    assert_eq!(err(b"\\N{U+}"), (ERROR_SUPPORTED_ONLY_IN_UNICODE, 6));
    assert_eq!(err(b"\\N{U+1}"), (ERROR_SUPPORTED_ONLY_IN_UNICODE, 7));
    assert_eq!(err(b"\\N{U+1 }"), (ERROR_SUPPORTED_ONLY_IN_UNICODE, 8));
    // testoutput5:4802 /\N{U+}/utf -> 178 at 5; 4806 /\N{U}/ -> 137 at 3
    assert_eq!(
        err_with(b"\\N{U+}", opt::UTF, 0),
        (ERROR_MISSING_OCTAL_OR_HEX_DIGITS, 5)
    );
    assert_eq!(err(b"\\N{U}"), (ERROR_UNSUPPORTED_ESCAPE_SEQUENCE, 3));
    // testoutput5:8342 /(*UTF)\N{U+2/ -> 167 at 12 (here as UTF without the
    // start item, which is #12's: offset 12 - 6)
    assert_eq!(
        err_with(b"\\N{U+2", opt::UTF, 0),
        (ERROR_INVALID_HEXADECIMAL, 6)
    );
}

#[test]
fn bsux_errors() {
    // testoutput5:1774 /\ud800/utf,alt_bsux -> 173 at 6
    assert_eq!(
        err_with(b"\\ud800", opt::UTF | opt::ALT_BSUX, 0),
        (ERROR_UNICODE_DISALLOWED_CODE_POINT, 6)
    );
    assert_eq!(
        err_with(b"\\u0100", opt::ALT_BSUX, 0),
        (ERROR_BACKSLASH_U_CODE_POINT_TOO_BIG, 6)
    );
    assert_eq!(
        err_with(b"\\u{110000}", opt::UTF, xopt::ALT_BSUX),
        (ERROR_BACKSLASH_U_CODE_POINT_TOO_BIG, 10)
    );
    // 32-bit overflow inside \u{...}.
    assert_eq!(
        err_with(b"\\u{123456789}", 0, xopt::ALT_BSUX),
        (ERROR_BACKSLASH_U_CODE_POINT_TOO_BIG, 12)
    );
}

#[test]
fn never_backslash_c() {
    assert_eq!(
        err_with(b"a\\C+", opt::NEVER_BACKSLASH_C, 0),
        (ERROR_BACKSLASH_C_CALLER_DISABLED, 3)
    );
}

#[test]
fn quantifier_errors() {
    // testoutput2:131 /x{5,4}/ -> 104 at 5; 980 /a{37,17}/ -> 104 at 7
    assert_eq!(err(b"x{5,4}"), (ERROR_QUANTIFIER_OUT_OF_ORDER, 5));
    assert_eq!(err(b"a{37,17}"), (ERROR_QUANTIFIER_OUT_OF_ORDER, 7));
    // testoutput2:135 /z{65536}/ -> 105 at 7
    assert_eq!(err(b"z{65536}"), (ERROR_QUANTIFIER_TOO_BIG, 7));
    assert_eq!(err(b"a{1,65536}"), (ERROR_QUANTIFIER_TOO_BIG, 9));
    assert_eq!(err(b"a{,65536}"), (ERROR_QUANTIFIER_TOO_BIG, 8));
    // testoutput2:5670 /a{11111111111111111111}/ -> 105 at 22
    assert_eq!(
        err(b"a{11111111111111111111}"),
        (ERROR_QUANTIFIER_TOO_BIG, 22)
    );
    // testoutput2:5674 /(){64294967295}/ -> 105 at 14; 5678 at 15
    assert_eq!(err(b"(){64294967295}"), (ERROR_QUANTIFIER_TOO_BIG, 14));
    assert_eq!(err(b"(){2,4294967295}"), (ERROR_QUANTIFIER_TOO_BIG, 15));
    // Issue #4 acceptance: a{99999999999} -> 105.
    assert_eq!(err(b"a{99999999999}"), (ERROR_QUANTIFIER_TOO_BIG, 13));
}

#[test]
fn quantifier_placement_errors() {
    // testoutput2:159 /^*/ -> 109 at 2; 247 /{4,5}abc/ -> 109 at 5
    assert_eq!(err(b"^*"), (ERROR_QUANTIFIER_INVALID, 2));
    assert_eq!(err(b"{4,5}abc"), (ERROR_QUANTIFIER_INVALID, 5));
    // testoutput2:868 /*a/ -> 109 at 1; 872 /(*)b/ -> 109 at 2
    assert_eq!(err(b"*a"), (ERROR_QUANTIFIER_INVALID, 1));
    assert_eq!(err(b"(*)b"), (ERROR_QUANTIFIER_INVALID, 2));
    // testoutput2:16588 /'(*'/hex -> 109 at 2
    assert_eq!(err(b"(*"), (ERROR_QUANTIFIER_INVALID, 2));
    // testoutput2:884 /a**/ -> 109 at 3
    assert_eq!(err(b"a**"), (ERROR_QUANTIFIER_INVALID, 3));
    // testoutput2:3232 /a+?+/ -> 109 at 4; 3236 /a{2,3}?+b/ -> 109 at 8
    assert_eq!(err(b"a+?+"), (ERROR_QUANTIFIER_INVALID, 4));
    assert_eq!(err(b"a{2,3}?+b"), (ERROR_QUANTIFIER_INVALID, 8));
    // testoutput2:19339 /A+{,3}/ -> 109 at 6
    assert_eq!(err(b"A+{,3}"), (ERROR_QUANTIFIER_INVALID, 6));
    assert_eq!(err(b"a{1,2}{3}"), (ERROR_QUANTIFIER_INVALID, 9));
    // Anchors, \K and the start of a group or branch cannot be quantified.
    assert_eq!(err(b"$*"), (ERROR_QUANTIFIER_INVALID, 2));
    for anchor in [
        b"\\A+", b"\\b*", b"\\B?", b"\\Z+", b"\\z+", b"\\K+", b"\\G+",
    ] {
        assert_eq!(err(anchor), (ERROR_QUANTIFIER_INVALID, 3));
    }
    assert_eq!(err(b"(+)"), (ERROR_QUANTIFIER_INVALID, 2));
    assert_eq!(err(b"a|*"), (ERROR_QUANTIFIER_INVALID, 3));
    assert_eq!(err(b"\\Q\\E*"), (ERROR_QUANTIFIER_INVALID, 5));
}

#[test]
fn parenthesis_errors() {
    // testoutput2:163 /(abc/ -> 114 at 4; 940 /:(?:/ -> 114 at 4
    assert_eq!(err(b"(abc"), (ERROR_MISSING_CLOSING_PARENTHESIS, 4));
    assert_eq!(err(b":(?:"), (ERROR_MISSING_CLOSING_PARENTHESIS, 4));
    // testoutput2:16592 /'('/hex -> 114 at 1
    assert_eq!(err(b"("), (ERROR_MISSING_CLOSING_PARENTHESIS, 1));
    assert_eq!(err(b"(?"), (ERROR_MISSING_CLOSING_PARENTHESIS, 2));
    assert_eq!(err(b"(?P"), (ERROR_MISSING_CLOSING_PARENTHESIS, 3));
    assert_eq!(err(b"(?<n>a"), (ERROR_MISSING_CLOSING_PARENTHESIS, 6));
    // testoutput2:396 /)/ -> 122 at 1; 876 /abc)/ -> 122 at 4; 888 /)(/ at 1
    assert_eq!(err(b")"), (ERROR_UNMATCHED_CLOSING_PARENTHESIS, 1));
    assert_eq!(err(b"abc)"), (ERROR_UNMATCHED_CLOSING_PARENTHESIS, 4));
    assert_eq!(err(b")("), (ERROR_UNMATCHED_CLOSING_PARENTHESIS, 1));
    assert_eq!(err(b"(a))"), (ERROR_UNMATCHED_CLOSING_PARENTHESIS, 4));
    // An unknown character after (?P.
    assert_eq!(err(b"(?Px"), (ERROR_UNRECOGNIZED_AFTER_QUERY_P, 4));
    assert_eq!(
        err_with("(?Pé".as_bytes(), opt::UTF, 0),
        (ERROR_UNRECOGNIZED_AFTER_QUERY_P, 5)
    );
}

#[test]
fn too_many_captures() {
    // Group 65536 is refused just after its "(" or its name.
    assert_eq!(
        err(&b"()".repeat(65536)),
        (ERROR_TOO_MANY_CAPTURES, 131_071)
    );
    let mut named = b"()".repeat(65535);
    named.extend_from_slice(b"(?<n>)");
    assert_eq!(err(&named), (ERROR_TOO_MANY_CAPTURES, 131_075));
    assert!(parse(&b"()".repeat(65535), &ParseOptions::default()).is_ok());
}

#[test]
fn name_errors() {
    assert_eq!(err(b"(?<1n>a)"), (ERROR_INVALID_SUBPATTERN_NAME, 4));
    assert_eq!(err(b"(?<>a)"), (ERROR_SUBPATTERN_NAME_EXPECTED, 3));
    assert_eq!(err(b"(?<"), (ERROR_SUBPATTERN_NAME_EXPECTED, 3));
    assert_eq!(err(b"(?'n"), (ERROR_MISSING_NAME_TERMINATOR, 4));
    assert_eq!(err(b"(?<n!"), (ERROR_MISSING_NAME_TERMINATOR, 4));
    assert_eq!(err(b"(?P<n'"), (ERROR_MISSING_NAME_TERMINATOR, 5));
    // A name of 128 code units is fine, 129 is too long.
    let mut long = b"(?<".to_vec();
    long.extend(std::iter::repeat_n(b'n', 128));
    long.extend_from_slice(b">a)");
    assert!(parse(&long, &ParseOptions::default()).is_ok());
    long.insert(3, b'n');
    assert_eq!(err(&long), (ERROR_SUBPATTERN_NAME_TOO_LONG, 132));
    // UTF names: a leading decimal digit (here U+0661) is invalid; a
    // character that is neither a letter nor a digit ends the name.
    assert_eq!(
        err_with("(?<١>a)".as_bytes(), opt::UTF, 0),
        (ERROR_INVALID_SUBPATTERN_NAME, 5)
    );
    assert_eq!(
        err_with("(?<a·>a)".as_bytes(), opt::UTF, 0),
        (ERROR_MISSING_NAME_TERMINATOR, 4)
    );
    // Letters and decimal digits are by General_Category (L, Nd): a spacing
    // mark (Mc), a letter number (Nl) and an other number (No) end the name.
    for name in ["a\u{93e}", "a\u{2160}", "a\u{b2}"] {
        let pattern = format!("(?<{name}>a)");
        assert_eq!(
            err_with(pattern.as_bytes(), opt::UTF, 0),
            (ERROR_MISSING_NAME_TERMINATOR, 4),
            "{name}"
        );
    }
    assert_eq!(
        snap_with("(?<ǅ_ʰ٣>a)".as_bytes(), opt::UTF, 0),
        "(capture <\\x{c7}\\x{85}_\\x{ca}\\x{b0}\\x{d9}\\x{a3}> 'a')"
    );
}

#[test]
fn option_argument_errors() {
    // testoutput2:17530 //literal,extended -> 192 at 0; 17637
    // /(cat)|dog/literal,no_auto_possess -> 192 at 0
    assert_eq!(
        err_with(b"", opt::LITERAL | opt::EXTENDED, 0),
        (ERROR_BAD_LITERAL_OPTIONS, 0)
    );
    assert_eq!(
        err_with(b"(cat)|dog", opt::LITERAL | opt::NO_AUTO_POSSESS, 0),
        (ERROR_BAD_LITERAL_OPTIONS, 0)
    );
    assert_eq!(
        err_with(b"a", opt::LITERAL, xopt::BAD_ESCAPE_IS_LITERAL),
        (ERROR_BAD_LITERAL_OPTIONS, 0)
    );
    // Undefined option bits.
    assert_eq!(err_with(b"a", 0x1000_0000, 0), (ERROR_BAD_OPTIONS, 0));
    assert_eq!(err_with(b"a", 0, 0x8000_0000), (ERROR_BAD_OPTIONS, 0));
    // testoutput2:16101 /abcd/max_pattern_length=3 -> 188 at 0
    let opts = ParseOptions {
        max_pattern_length: 3,
        ..ParseOptions::default()
    };
    assert_eq!(
        parse(b"abcd", &opts),
        Err(ParseError {
            code: ERROR_PATTERN_STRING_TOO_LONG,
            offset: 0
        })
    );
    assert!(parse(b"abc", &opts).is_ok());
}

// ---- Negative tests: limits and resource use (design 6) ----

/// Runs `f` on a thread with a small stack: a parser that recursed per
/// nesting level would overflow it.
fn on_small_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(f)
        .unwrap()
        .join()
        .unwrap()
}

#[test]
fn deep_nesting_is_refused_at_the_limit() {
    // testoutput2:14116 /(((((a)))))/parens_nest_limit=2 -> 119 at 3
    let opts = ParseOptions {
        parens_nest_limit: 2,
        ..ParseOptions::default()
    };
    assert_eq!(
        parse(b"(((((a)))))", &opts),
        Err(ParseError {
            code: ERROR_PARENTHESES_NEST_TOO_DEEP,
            offset: 3
        })
    );
    assert!(parse(b"((a))", &opts).is_ok());
    // Exactly at the limit with nothing after: the pattern ends first.
    assert_eq!(
        parse(b"(((", &opts),
        Err(ParseError {
            code: ERROR_MISSING_CLOSING_PARENTHESIS,
            offset: 3
        })
    );

    // Issue #4 acceptance: 100,000 nested ( with the default limit (250).
    let result = on_small_stack(|| parse(&vec![b'('; 100_000], &ParseOptions::default()));
    assert_eq!(
        result,
        Err(ParseError {
            code: ERROR_PARENTHESES_NEST_TOO_DEEP,
            offset: 251
        })
    );
}

#[test]
fn deep_nesting_within_a_raised_limit_does_not_recurse() {
    // With the limit raised, 100,000 levels parse, print, compare and drop
    // on a small stack.
    let ok = on_small_stack(|| {
        let mut pattern = b"(?:".repeat(100_000);
        pattern.push(b'a');
        pattern.extend(std::iter::repeat_n(b')', 100_000));
        let opts = ParseOptions {
            parens_nest_limit: u32::MAX,
            ..ParseOptions::default()
        };
        let ast = parse(&pattern, &opts).unwrap();
        let text = ast.to_string();
        let same = ast.clone() == ast;
        drop(ast);
        same && text.starts_with("(group (group")
            && text.ends_with(&format!("'a'{}", ")".repeat(100_000)))
    });
    assert!(ok);
}

#[test]
fn a_one_mib_literal_pattern_parses() {
    let ok = on_small_stack(|| {
        let pattern: Vec<u8> = (0..1usize << 20)
            .map(|i| b"abcdefghijklmnopqrstuvwxyz"[i % 26])
            .collect();
        let ast = parse(&pattern, &ParseOptions::default()).unwrap();
        let NodeKind::Concat(items) = &ast.root_node().unwrap().kind else {
            return false;
        };
        items.len() == 1 << 20
    });
    assert!(ok);
}

#[test]
fn node_size_stays_small() {
    // A literal costs one node; keep it compact for big patterns.
    assert!(std::mem::size_of::<cg_pcre2_syntax::ast::Node>() <= 64);
}

#[test]
fn malformed_utf8_never_faults() {
    // Validation is the caller's (PCRE2_NO_UTF_CHECK skips it); decoding is
    // total, so malformed input still gives a result or an error.
    let samples: [&[u8]; 8] = [
        b"\xff",
        b"\xc3",
        b"a\xe2\x82",
        b"\xf0\x9f\x98",
        b"\\\xc3",
        b"(?<\xc3>a)",
        b"\\c\xc3",
        b"\\x{\xe2}",
    ];
    for s in samples {
        let _ = parse(s, &options(opt::UTF | opt::NO_UTF_CHECK, 0));
    }
    // Every prefix of a pattern full of constructs.
    let pattern: &[u8] = b"(?<n>a\\x{41}|b{2,3}?)\\o{101}\\Q*\\E\\cA\\N{2}\xc3\xa9+";
    for end in 0..=pattern.len() {
        for o in [0, opt::UTF] {
            if let Err(e) = parse(&pattern[..end], &options(o, 0)) {
                assert!(e.offset <= end);
            }
        }
    }
}

#[test]
fn quantifier_lookahead_is_linear() {
    // The quantifier look-ahead (PW2): a scan from each `{` that ran on
    // past the counts, to the next `}` or the end, would make these
    // quadratic, about 10^10 steps. Each scan stops at the first unit that
    // cannot be in a quantifier's counts, so they take milliseconds; the
    // bound leaves room for a slow debug build.
    use std::time::{Duration, Instant};
    let patterns: [(String, u32); 5] = [
        // `{` openers, none closed, each after an item it could quantify.
        (format!("x{}", "{1,".repeat(200_000)), 0),
        // Long runs of digits and spaces, with no `}`.
        (format!("x{}", "{ 12345 , 6789 ".repeat(50_000)), 0),
        (format!("x{}", "{99999999999".repeat(50_000)), 0),
        // `{,` with no maximum and no `}`.
        (format!("x{}", "{,".repeat(200_000)), 0),
        // `\N{` that is not a quantifier, taken literally.
        ("\\N{1,".repeat(100_000), xopt::BAD_ESCAPE_IS_LITERAL),
    ];
    for (p, x) in &patterns {
        for o in [0, opt::EXTENDED] {
            let start = Instant::now();
            let _ = parse(p.as_bytes(), &options(o, *x));
            let took = start.elapsed();
            assert!(
                took < Duration::from_secs(10),
                "{} bytes, options {o:#x}, extra {x:#x}: {took:?}",
                p.len()
            );
        }
    }
}

#[test]
fn escape_lookahead_is_linear() {
    // The escapes' readers (PW3): under PCRE2_EXTRA_BAD_ESCAPE_IS_LITERAL
    // a bad escape is reread as the character after its `\`, and some
    // good ones read ahead and keep less (`\u{` without its `}`, `\1`
    // digits that turn out octal). A reader that ran on past the next
    // `\` would make these quadratic, about 10^10 steps. Each stops
    // before it, so they take milliseconds; the bound leaves room for a
    // slow debug build.
    use std::time::{Duration, Instant};
    let bad = xopt::BAD_ESCAPE_IS_LITERAL;
    let patterns: [(String, u32, u32); 10] = [
        // Braced hex and octal with no `}`, and too many digits.
        ("\\x{ 1234 ".repeat(50_000), 0, bad),
        ("\\x{fffffffffff".repeat(50_000), 0, bad),
        ("\\o{ 7777777777".repeat(50_000), 0, bad),
        // `\N{U+` outside Unicode mode, and in it.
        ("\\N{ U+12345 ".repeat(50_000), 0, bad),
        ("\\N{U+10ffff1".repeat(50_000), opt::UTF, bad),
        // `\u{` without its `}` is `u{` and the digits as literals; the
        // digits fit a `u32`, so every escape takes that fallback and the
        // parse succeeds (checked below).
        ("\\u{1234567".repeat(50_000), 0, xopt::ALT_BSUX),
        // A group number too big, and digits that are octal after all.
        ("\\9999999999".repeat(50_000), 0, bad),
        ("\\1234567890".repeat(50_000), 0, 0),
        ("\\4567890123".repeat(50_000), 0, xopt::PYTHON_OCTAL | bad),
        // The same in a class.
        (format!("[{}]", "\\x{ffffffff1".repeat(50_000)), 0, bad),
    ];
    for (p, o, x) in &patterns {
        let start = Instant::now();
        let r = parse(p.as_bytes(), &options(*o, *x));
        let took = start.elapsed();
        if *x == xopt::ALT_BSUX {
            assert!(r.is_ok(), "`\\u{{` fallback: {:?}", r.err());
        }
        assert!(
            took < Duration::from_secs(10),
            "{} bytes, options {o:#x}, extra {x:#x}: {took:?}",
            p.len()
        );
    }
}

#[test]
fn property_lookahead_is_linear() {
    // The property names' loop (PW3): under
    // PCRE2_EXTRA_BAD_ESCAPE_IS_LITERAL a bad `\p{..}` is reread from the
    // letter after its `\`. The loop skips spaces, tabs, `-` and `_`
    // without limit and reads up to 48 other characters, `\` among them,
    // but stops at the next `{`, so each `{` is scanned from once. These
    // take milliseconds; the bound leaves room for a slow debug build.
    use std::time::{Duration, Instant};
    let bad = xopt::BAD_ESCAPE_IS_LITERAL;
    let spaces = " ".repeat(64);
    let patterns: [(String, u32); 5] = [
        // Long skipped runs, each ended by the next `\p{`.
        (format!("\\p{{{spaces}\\p{{").repeat(10_000), 0),
        (format!("\\P{{ -_\t{spaces}\\p{{").repeat(10_000), opt::UTF),
        // Escapes in the name, each reread after the back-up.
        (format!("\\p{{{}", "\\d".repeat(20)).repeat(20_000), 0),
        // Too many significant characters, then the next `{`.
        (format!("\\p{{{}{{", "a ".repeat(60)).repeat(10_000), 0),
        // No `}` anywhere.
        ("\\p{ ".repeat(100_000), 0),
    ];
    for (p, o) in &patterns {
        let start = Instant::now();
        let _ = parse(p.as_bytes(), &options(*o, bad));
        let took = start.elapsed();
        assert!(
            took < Duration::from_secs(10),
            "{} bytes, options {o:#x}: {took:?}",
            p.len()
        );
    }
}

#[test]
fn error_offset_continuations_are_linear() {
    // An escape error's offset skips the UTF continuation units after a
    // character (`forward_char`), which in a pattern that is not valid
    // UTF (PCRE2_NO_UTF_CHECK) can be a long run. Under
    // PCRE2_EXTRA_BAD_ESCAPE_IS_LITERAL the error is taken literally and
    // the parse goes on; the run is read once (PW3), even when the
    // escape stopped at a `\` that the run follows. These take
    // milliseconds; the bound leaves room for a slow debug build.
    use std::time::{Duration, Instant};
    let utf = opt::UTF | opt::NO_UTF_CHECK;
    let run = vec![0x80u8; 64];
    let shapes: [&[u8]; 5] = [b"\\x{1", b"\\x{1\\", b"\\o{1", b"\\o{1\\", b"\\c\xc3"];
    for shape in shapes {
        let mut one = shape.to_vec();
        one.extend_from_slice(&run);
        let p = one.repeat(10_000);
        let start = Instant::now();
        let _ = parse(&p, &options(utf, xopt::BAD_ESCAPE_IS_LITERAL));
        let took = start.elapsed();
        assert!(
            took < Duration::from_secs(10),
            "{:?}: {took:?}",
            String::from_utf8_lossy(shape)
        );
    }
    // The offsets are upstream's: after the unit the reading stopped at
    // and its continuation units.
    assert_eq!(
        err_with(b"\\x{1\\\x80\x80z", utf, 0),
        (ERROR_INVALID_HEXADECIMAL, 7)
    );
    assert_eq!(
        err_with(b"\\o{1\x80\x80z", utf, 0),
        (ERROR_INVALID_OCTAL, 6)
    );
    assert_eq!(
        err_with(b"\\c\xc3\x80\x80z", utf, 0),
        (ERROR_BACKSLASH_C_SYNTAX, 5)
    );
}
