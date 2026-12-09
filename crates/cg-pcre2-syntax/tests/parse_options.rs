//! Option settings and pattern-level items (issue #12): inline options and
//! their scoping, start-of-pattern items, extended mode and comments, and
//! the syntax extra options, with every error at upstream's code and offset.
//!
//! Expected errors cite the PCRE2 10.49 `testdata/testoutputN` line that
//! shows them. Pairs without a citation were checked against libpcre2-8
//! 10.49 with `pcre2test` (patterns with raw newline bytes through its
//! `hex` modifier).
#![allow(clippy::unwrap_used, clippy::panic)]

use cg_pcre2_syntax::ast::{
    Ast, NodeKind, OptionBits, Span, StartItem, StartItemKind, StartItemKind as K,
};
use cg_pcre2_syntax::codes::*;
use cg_pcre2_syntax::parse::options::{
    BSR_ANYCRLF, BSR_UNICODE, NEWLINE_ANY, NEWLINE_ANYCRLF, NEWLINE_CR, NEWLINE_CRLF, NEWLINE_LF,
    NEWLINE_NUL,
};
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

fn parsed(pattern: &[u8]) -> Ast {
    ast_with(pattern, &options(0, 0))
}

fn snap_with(pattern: &[u8], o: u32, x: u32) -> String {
    ast_with(pattern, &options(o, x)).to_string()
}

fn snap(pattern: &[u8]) -> String {
    snap_with(pattern, 0, 0)
}

fn err_opts(pattern: &[u8], opts: &ParseOptions) -> (i32, usize) {
    match parse(pattern, opts) {
        Ok(ast) => panic!(
            "{:?}: expected an error, got {ast}",
            String::from_utf8_lossy(pattern)
        ),
        Err(ParseError { code, offset }) => (code, offset),
    }
}

fn err_with(pattern: &[u8], o: u32, x: u32) -> (i32, usize) {
    err_opts(pattern, &options(o, x))
}

fn err(pattern: &[u8]) -> (i32, usize) {
    err_with(pattern, 0, 0)
}

fn bits(compile: u32, extra: u32) -> OptionBits {
    OptionBits { compile, extra }
}

/// The option bits of the first node that is the literal `c`.
fn literal_options(ast: &Ast, c: u8) -> OptionBits {
    ast.nodes
        .iter()
        .find(|n| n.kind == NodeKind::Literal(u32::from(c)))
        .unwrap_or_else(|| panic!("no literal {} in {ast}", char::from(c)))
        .options
}

fn kinds(ast: &Ast) -> Vec<StartItemKind> {
    ast.start_items.iter().map(|i| i.kind).collect()
}

// ---- Inline options ----

#[test]
fn each_option_letter() {
    for (pattern, compile, extra) in [
        (&b"(?i)"[..], opt::CASELESS, 0),
        (b"(?m)", opt::MULTILINE, 0),
        (b"(?n)", opt::NO_AUTO_CAPTURE, 0),
        (b"(?s)", opt::DOTALL, 0),
        (b"(?x)", opt::EXTENDED, 0),
        (b"(?xx)", opt::EXTENDED | opt::EXTENDED_MORE, 0),
        (b"(?J)", opt::DUPNAMES, 0),
        (b"(?U)", opt::UNGREEDY, 0),
        (b"(?r)", 0, xopt::CASELESS_RESTRICT),
        (b"(?aD)", 0, xopt::ASCII_BSD),
        (b"(?aS)", 0, xopt::ASCII_BSS),
        (b"(?aW)", 0, xopt::ASCII_BSW),
        (b"(?aP)", 0, xopt::ASCII_POSIX | xopt::ASCII_DIGIT),
        (b"(?aT)", 0, xopt::ASCII_DIGIT),
        (
            b"(?a)",
            0,
            xopt::ASCII_BSD
                | xopt::ASCII_BSS
                | xopt::ASCII_BSW
                | xopt::ASCII_DIGIT
                | xopt::ASCII_POSIX,
        ),
        (
            b"(?imnsxJUr)",
            opt::CASELESS
                | opt::MULTILINE
                | opt::NO_AUTO_CAPTURE
                | opt::DOTALL
                | opt::EXTENDED
                | opt::DUPNAMES
                | opt::UNGREEDY,
            xopt::CASELESS_RESTRICT,
        ),
    ] {
        let ast = parsed(pattern);
        let root = ast.root_node().unwrap();
        assert_eq!(
            root.kind,
            NodeKind::SetOptions(bits(compile, extra)),
            "{}",
            String::from_utf8_lossy(pattern)
        );
        assert_eq!(root.span, Span::new(0, pattern.len()));
        assert_eq!(root.options, bits(compile, extra));
    }
    // "(?xxx)" is xx then x: x alone does not undo xx in the same setting.
    assert_eq!(snap(b"(?xxx)"), "(options 0x1000080 0x0)");
    // "(?aDx)": "a" takes only the next letter.
    assert_eq!(snap(b"(?aDx)"), "(options 0x80 0x100)");
    // An empty setting is allowed.
    assert_eq!(snap(b"(?)"), "(options 0x0 0x0)");
    assert_eq!(snap(b"(?-)"), "(options 0x0 0x0)");
}

#[test]
fn unsetting_options() {
    let all = opt::CASELESS | opt::MULTILINE | opt::DOTALL | opt::UNGREEDY;
    assert_eq!(snap_with(b"(?-i)", all, 0), "(options 0x40420 0x0)");
    assert_eq!(snap_with(b"(?m-is)", all, 0), "(options 0x40400 0x0)");
    assert_eq!(snap_with(b"(?-U)", all, 0), "(options 0x428 0x0)");
    // Unsetting x also unsets xx; setting x alone turns xx off.
    let xx = opt::EXTENDED | opt::EXTENDED_MORE;
    assert_eq!(snap_with(b"(?-x)", xx, 0), "(options 0x0 0x0)");
    assert_eq!(snap_with(b"(?x)", xx, 0), "(options 0x80 0x0)");
    assert_eq!(snap(b"(?xx-x)"), "(options 0x0 0x0)");
    // The extra options too.
    assert_eq!(
        snap_with(b"(?-raP)", 0, xopt::CASELESS_RESTRICT | xopt::ASCII_POSIX),
        "(options 0x0 0x0)"
    );
    assert_eq!(
        snap_with(b"(?-a)", 0, xopt::ASCII_BSD | xopt::ASCII_BSW),
        "(options 0x0 0x0)"
    );
}

#[test]
fn caret_resets_options() {
    // "^" unsets imnsx, xx and r, but not U, J or the ASCII options.
    let before = opt::CASELESS
        | opt::MULTILINE
        | opt::NO_AUTO_CAPTURE
        | opt::DOTALL
        | opt::EXTENDED
        | opt::EXTENDED_MORE
        | opt::UNGREEDY
        | opt::DUPNAMES;
    let extra = xopt::CASELESS_RESTRICT | xopt::ASCII_BSD;
    assert_eq!(snap_with(b"(?^)", before, extra), "(options 0x40040 0x100)");
    // Letters after "^" set options again.
    assert_eq!(snap_with(b"(?^i)", before, 0), "(options 0x40048 0x0)");
}

#[test]
fn scoped_option_groups() {
    assert_eq!(snap(b"(?i:a)b"), "(cat (group options 0x8 0x0 'a') 'b')");
    let ast = parsed(b"(?i:a)b");
    assert_eq!(literal_options(&ast, b'a'), bits(opt::CASELESS, 0));
    assert_eq!(literal_options(&ast, b'b'), bits(0, 0));
    // The group node carries the options at its "(".
    let NodeKind::Concat(items) = &ast.root_node().unwrap().kind else {
        panic!("{ast}");
    };
    let group = ast.get(items[0]).unwrap();
    assert_eq!(group.options, bits(0, 0));
    assert_eq!(group.span, Span::new(0, 6));
    // "(?:" is an ordinary group; "(?-:" and "(?^:" are scoped groups.
    assert_eq!(
        snap_with(b"(?-i:a)", opt::CASELESS, 0),
        "(group options 0x0 0x0 'a')"
    );
    assert_eq!(
        snap_with(b"(?^:a)", opt::DOTALL, 0),
        "(group options 0x0 0x0 'a')"
    );
    // A scoped group can be quantified.
    assert_eq!(
        snap(b"(?s:.)+"),
        "(repeat {1,} (group options 0x20 0x0 dot))"
    );
    // Nested scopes restore their own options.
    let ast = parsed(b"(?i:a(?m:b)c)d");
    assert_eq!(literal_options(&ast, b'a'), bits(opt::CASELESS, 0));
    assert_eq!(
        literal_options(&ast, b'b'),
        bits(opt::CASELESS | opt::MULTILINE, 0)
    );
    assert_eq!(literal_options(&ast, b'c'), bits(opt::CASELESS, 0));
    assert_eq!(literal_options(&ast, b'd'), bits(0, 0));
}

#[test]
fn option_scope_spans_alternation_and_ends_with_the_group() {
    // (a(?i)b|c)D: b and c are caseless, D is not (pcre2test: "Cd" does
    // not match, "CD" and "cD" do).
    let ast = parsed(b"(a(?i)b|c)D");
    assert_eq!(literal_options(&ast, b'a'), bits(0, 0));
    assert_eq!(literal_options(&ast, b'b'), bits(opt::CASELESS, 0));
    assert_eq!(literal_options(&ast, b'c'), bits(opt::CASELESS, 0));
    assert_eq!(literal_options(&ast, b'D'), bits(0, 0));
    assert_eq!(
        ast.to_string(),
        "(cat (capture (alt (cat 'a' (options 0x8 0x0) 'b') 'c')) 'D')"
    );
    // At the top level a setting lasts to the end of the pattern, across |.
    let ast = parsed(b"a(?s)b|c");
    assert_eq!(literal_options(&ast, b'a'), bits(0, 0));
    assert_eq!(literal_options(&ast, b'b'), bits(opt::DOTALL, 0));
    assert_eq!(literal_options(&ast, b'c'), bits(opt::DOTALL, 0));
    // The pattern-level options are not changed by an inline setting.
    assert_eq!(ast.options, bits(0, 0));
    // A later setting in the same group overrides an earlier one.
    let ast = parsed(b"((?i)a(?-i)b)c");
    assert_eq!(literal_options(&ast, b'a'), bits(opt::CASELESS, 0));
    assert_eq!(literal_options(&ast, b'b'), bits(0, 0));
}

#[test]
fn settings_change_parsing() {
    // (?n): a plain group does not capture.
    assert_eq!(snap(b"(?n)(a)"), "(cat (options 0x2000 0x0) (group 'a'))");
    // (?x) turns on extended mode for the rest of the group only.
    assert_eq!(snap(b"(?x)a b"), "(cat (options 0x80 0x0) 'a' 'b')");
    assert_eq!(
        snap(b"((?x) a ) b"),
        "(cat (capture (cat (options 0x80 0x0) 'a')) \\x{20} 'b')"
    );
    assert_eq!(
        snap(b"(?x)a b(?-x) c"),
        "(cat (options 0x80 0x0) 'a' 'b' (options 0x0 0x0) \\x{20} 'c')"
    );
    // A setting is not quantifiable and does not pass a quantifier on.
    assert_eq!(err(b"(?i)+"), (ERROR_QUANTIFIER_INVALID, 5));
    assert_eq!(err(b"a(?i)*"), (ERROR_QUANTIFIER_INVALID, 6));
}

#[test]
fn option_setting_errors() {
    assert_eq!(err(b"(?i-m-s)"), (ERROR_INVALID_HYPHEN_IN_OPTIONS, 6));
    assert_eq!(err(b"(?^-i)"), (ERROR_INVALID_HYPHEN_IN_OPTIONS, 4));
    assert_eq!(err(b"(?z)"), (ERROR_INVALID_AFTER_PARENS_QUERY, 3));
    assert_eq!(err(b"(?aQ)"), (ERROR_INVALID_AFTER_PARENS_QUERY, 4));
    assert_eq!(err(b"(?i-z:a)"), (ERROR_INVALID_AFTER_PARENS_QUERY, 5));
    // testoutput2: "(?i" and "(?i:" with no ")".
    assert_eq!(err(b"(?i"), (ERROR_MISSING_CLOSING_PARENTHESIS, 3));
    assert_eq!(err(b"(?^"), (ERROR_MISSING_CLOSING_PARENTHESIS, 3));
    assert_eq!(err(b"(?i:a"), (ERROR_MISSING_CLOSING_PARENTHESIS, 5));
    // Letters are read one code unit at a time, so the offset is just
    // after the first byte of a multi-byte character, as upstream reports.
    assert_eq!(
        err(b"(*UTF)(?\xc3\xa9)"),
        (ERROR_INVALID_AFTER_PARENS_QUERY, 9)
    );
    assert_eq!(
        err_with(b"(?\xc3\xa9)", opt::UTF, 0),
        (ERROR_INVALID_AFTER_PARENS_QUERY, 3)
    );
}

// ---- Start-of-pattern items ----

#[test]
fn each_start_item() {
    for (pattern, kind, compile, extra) in [
        (&b"(*UTF)"[..], K::Utf, opt::UTF, 0),
        (b"(*UTF8)", K::Utf, opt::UTF, 0),
        (b"(*UCP)", K::Ucp, opt::UCP, 0),
        (b"(*NOTEMPTY)", K::NotEmpty, 0, 0),
        (b"(*NOTEMPTY_ATSTART)", K::NotEmptyAtStart, 0, 0),
        (
            b"(*NO_AUTO_POSSESS)",
            K::NoAutoPossess,
            opt::NO_AUTO_POSSESS,
            0,
        ),
        (
            b"(*NO_DOTSTAR_ANCHOR)",
            K::NoDotstarAnchor,
            opt::NO_DOTSTAR_ANCHOR,
            0,
        ),
        (b"(*NO_JIT)", K::NoJit, 0, 0),
        (b"(*NO_START_OPT)", K::NoStartOpt, opt::NO_START_OPTIMIZE, 0),
        (
            b"(*CASELESS_RESTRICT)",
            K::CaselessRestrict,
            0,
            xopt::CASELESS_RESTRICT,
        ),
        (b"(*CR)", K::Newline(NEWLINE_CR), 0, 0),
        (b"(*LF)", K::Newline(NEWLINE_LF), 0, 0),
        (b"(*CRLF)", K::Newline(NEWLINE_CRLF), 0, 0),
        (b"(*ANYCRLF)", K::Newline(NEWLINE_ANYCRLF), 0, 0),
        (b"(*ANY)", K::Newline(NEWLINE_ANY), 0, 0),
        (b"(*NUL)", K::Newline(NEWLINE_NUL), 0, 0),
        (b"(*BSR_ANYCRLF)", K::Bsr(BSR_ANYCRLF), 0, 0),
        (b"(*BSR_UNICODE)", K::Bsr(BSR_UNICODE), 0, 0),
        (b"(*LIMIT_MATCH=10)", K::LimitMatch(10), 0, 0),
        (b"(*LIMIT_DEPTH=0)", K::LimitDepth(0), 0, 0),
        (b"(*LIMIT_RECURSION=7)", K::LimitDepth(7), 0, 0),
        (b"(*LIMIT_HEAP=123)", K::LimitHeap(123), 0, 0),
    ] {
        let mut p = pattern.to_vec();
        p.push(b'a');
        let ast = parsed(&p);
        let name = String::from_utf8_lossy(pattern);
        assert_eq!(
            ast.start_items,
            vec![StartItem {
                kind,
                span: Span::new(0, pattern.len())
            }],
            "{name}"
        );
        assert_eq!(ast.options, bits(compile, extra), "{name}");
        assert_eq!(ast.to_string(), "'a'", "{name}");
        assert_eq!(literal_options(&ast, b'a'), bits(compile, extra), "{name}");
    }
    // (*TURKISH_CASING) needs UTF.
    let ast = parsed(b"(*UTF)(*TURKISH_CASING)a");
    assert_eq!(kinds(&ast), [K::Utf, K::TurkishCasing]);
    assert_eq!(ast.options, bits(opt::UTF, xopt::TURKISH_CASING));
}

#[test]
fn start_item_sequences() {
    let ast = parsed(b"(*CRLF)(*BSR_ANYCRLF)(*NOTEMPTY)(*LIMIT_MATCH=5)(*LIMIT_MATCH=3)ab");
    assert_eq!(
        kinds(&ast),
        [
            K::Newline(NEWLINE_CRLF),
            K::Bsr(BSR_ANYCRLF),
            K::NotEmpty,
            K::LimitMatch(5),
            K::LimitMatch(3),
        ]
    );
    assert_eq!(ast.start_items[3].span, Span::new(32, 48));
    assert_eq!(ast.to_string(), "(cat 'a' 'b')");
    // The body starts after the last item.
    let ast = parsed(b"(*UTF)\xc3\xa9");
    assert_eq!(kinds(&ast), [K::Utf]);
    assert_eq!(ast.to_string(), "\\x{e9}");
    // A start item turns UTF on for the body.
    assert_eq!(snap(b"(*UTF)\xc4\x80"), "\\x{100}");
    assert_eq!(snap(b"(*UTF)"), "empty");
}

#[test]
fn limits_are_bounded_as_upstream() {
    // testoutput15: the largest value read is 4294967289; reading stops at
    // the digit that would go past u32::MAX / 10 - 1.
    assert_eq!(
        kinds(&parsed(b"(*LIMIT_HEAP=4294967289)")),
        [K::LimitHeap(4_294_967_289)]
    );
    assert_eq!(
        kinds(&parsed(b"(*LIMIT_DEPTH=4294967280)abc")),
        [K::LimitDepth(4_294_967_280)]
    );
    assert_eq!(
        kinds(&parsed(b"(*LIMIT_MATCH=0000000000000000000001)")),
        [K::LimitMatch(1)]
    );
}

// Negative: an oversized or malformed limit is refused with upstream's code
// and offset, never wrapped or truncated.
#[test]
fn limit_errors() {
    // testoutput15
    assert_eq!(
        err(b"(*LIMIT_MATCH=4294967290)abc"),
        (ERROR_VERB_UNKNOWN, 23)
    );
    assert_eq!(
        err(b"(*LIMIT_MATCH=99999999999999)abc"),
        (ERROR_VERB_UNKNOWN, 23)
    );
    assert_eq!(
        err(b"(*LIMIT_HEAP=99999999999999999999999999999)"),
        (ERROR_VERB_UNKNOWN, 22)
    );
    assert_eq!(err(b"(*LIMIT_DEPTH=4294967296)"), (ERROR_VERB_UNKNOWN, 23));
    // testoutput2
    assert_eq!(err(b"(*LIMIT_MATCH=)abc"), (ERROR_VERB_UNKNOWN, 14));
    assert_eq!(err(b"(*CRLF)(*LIMIT_MATCH=)abc"), (ERROR_VERB_UNKNOWN, 21));
    assert_eq!(err(b"(*LIMIT_MATCH=12"), (ERROR_VERB_UNKNOWN, 16));
    assert_eq!(err(b"(*LIMIT_MATCH=1x)"), (ERROR_VERB_UNKNOWN, 15));
    assert_eq!(err(b"(*LIMIT_MATCH=-1)"), (ERROR_VERB_UNKNOWN, 14));
    assert_eq!(err(b"(*LIMIT_RECURSION="), (ERROR_VERB_UNKNOWN, 18));
}

// Negative: the application's NEVER_UTF and NEVER_UCP lock-outs.
#[test]
fn never_utf_and_never_ucp() {
    assert_eq!(
        err_with(b"(*UTF)a", opt::NEVER_UTF, 0),
        (ERROR_UTF_IS_DISABLED, 6)
    );
    assert_eq!(
        err_with(b"(*UTF8)(*UCP)a", opt::NEVER_UTF, 0),
        (ERROR_UTF_IS_DISABLED, 13)
    );
    // The caller's own UTF is refused too, at offset 0.
    assert_eq!(
        err_with(b"a", opt::UTF | opt::NEVER_UTF, 0),
        (ERROR_UTF_IS_DISABLED, 0)
    );
    assert_eq!(
        err_with(b"a", opt::MATCH_INVALID_UTF | opt::NEVER_UTF, 0),
        (ERROR_UTF_IS_DISABLED, 0)
    );
    // NEVER_UTF comes before the UTF check of the pattern.
    assert_eq!(
        err_with(b"(*UTF)\xff", opt::NEVER_UTF, 0),
        (ERROR_UTF_IS_DISABLED, 6)
    );
    assert_eq!(
        err_with(b"(*UCP)a", opt::NEVER_UCP, 0),
        (ERROR_UCP_IS_DISABLED, 6)
    );
    assert_eq!(
        err_with(b"(*CR)(*UTF)(*UCP)a", opt::NEVER_UCP, 0),
        (ERROR_UCP_IS_DISABLED, 17)
    );
    assert_eq!(
        err_with(b"a", opt::UCP | opt::NEVER_UCP, 0),
        (ERROR_UCP_IS_DISABLED, 0)
    );
    // Without the item, NEVER_UTF/NEVER_UCP alone are fine.
    assert_eq!(snap_with(b"a", opt::NEVER_UTF | opt::NEVER_UCP, 0), "'a'");
}

// Negative: (*UTF) makes the parser check the pattern's UTF-8, so invalid
// UTF-8 is refused with the UTF error code and its offset.
#[test]
fn utf_pattern_check() {
    assert_eq!(err(b"(*UTF)\xff"), (ERROR_UTF8_ERR21, 6));
    assert_eq!(err(b"(*UTF)a\xc3"), (ERROR_UTF8_ERR1, 7));
    assert_eq!(err_with(b"a\xff", opt::UTF, 0), (ERROR_UTF8_ERR21, 1));
    // The UTF check comes before NEVER_UCP.
    assert_eq!(
        err_with(b"(*UTF)a\xff", opt::UCP | opt::NEVER_UCP, 0),
        (ERROR_UTF8_ERR21, 7)
    );
    // ... and before the items' later syntax errors.
    assert_eq!(err(b"(*UTF)(?z)\xff"), (ERROR_UTF8_ERR21, 10));
    // PCRE2_NO_UTF_CHECK skips it; decoding stays total.
    assert_eq!(snap_with(b"(*UTF)\xff", opt::NO_UTF_CHECK, 0), "\\x{ff}");
    // Without UTF the bytes are just characters.
    assert_eq!(snap(b"\xff"), "\\x{ff}");
}

#[test]
fn turkish_casing_checks() {
    assert_eq!(
        err_with(b"a", 0, xopt::TURKISH_CASING),
        (ERROR_EXTRA_CASING_REQUIRES_UNICODE, 0)
    );
    assert_eq!(
        err(b"(*TURKISH_CASING)a"),
        (ERROR_EXTRA_CASING_REQUIRES_UNICODE, 17)
    );
    assert_eq!(
        err_with(b"(*UCP)a", 0, xopt::TURKISH_CASING),
        (ERROR_TURKISH_CASING_REQUIRES_UTF, 6)
    );
    assert_eq!(
        err_with(
            b"(*UTF)a",
            0,
            xopt::TURKISH_CASING | xopt::CASELESS_RESTRICT
        ),
        (ERROR_EXTRA_CASING_INCOMPATIBLE, 6)
    );
    assert_eq!(
        err(b"(*UTF)(*TURKISH_CASING)(*CASELESS_RESTRICT)a"),
        (ERROR_EXTRA_CASING_INCOMPATIBLE, 43)
    );
    assert_eq!(snap_with(b"a", opt::UTF, xopt::TURKISH_CASING), "'a'");
    // (?r) inside the pattern is not checked against Turkish casing.
    assert_eq!(
        snap_with(b"(?r)a", opt::UTF, xopt::TURKISH_CASING),
        "(cat (options 0x80000 0x10080) 'a')"
    );
    // Under PCRE2_LITERAL the same checks apply, at offset 0.
    assert_eq!(
        err_with(b"a", opt::LITERAL, xopt::TURKISH_CASING),
        (ERROR_EXTRA_CASING_REQUIRES_UNICODE, 0)
    );
    assert_eq!(
        err_with(
            b"a",
            opt::LITERAL | opt::UTF,
            xopt::TURKISH_CASING | xopt::CASELESS_RESTRICT
        ),
        (ERROR_EXTRA_CASING_INCOMPATIBLE, 0)
    );
    assert_eq!(
        err_with(b"a\xff", opt::LITERAL | opt::UTF, 0),
        (ERROR_UTF8_ERR21, 1)
    );
}

// Negative: a newline convention outside PCRE2_NEWLINE_CR..NUL (which the
// compile context setter never stores) is refused, not guessed.
#[test]
fn unknown_newline_convention() {
    let opts = ParseOptions {
        newline: 7,
        ..ParseOptions::default()
    };
    assert_eq!(err_opts(b"a", &opts), (ERROR_INTERNAL_UNKNOWN_NEWLINE, 0));
    // A newline item replaces it.
    assert_eq!(ast_with(b"(*LF)a", &opts).to_string(), "'a'");
}

// ---- Extended mode and comments ----

#[test]
fn extended_white_space() {
    let x = opt::EXTENDED;
    assert_eq!(
        snap_with(b" a\tb\nc\x0bd\x0ce\rf ", x, 0),
        "(cat 'a' 'b' 'c' 'd' 'e' 'f')"
    );
    // NEL is Pattern White Space as a byte outside UTF mode.
    assert_eq!(snap_with(b"a\x85b", x, 0), "(cat 'a' 'b')");
    // NBSP is not.
    assert_eq!(snap_with(b"a\xa0b", x, 0), "(cat 'a' \\x{a0} 'b')");
    // In UTF mode: NEL, LRM, RLM, LS and PS.
    assert_eq!(
        snap_with(
            "a\u{85}b\u{2028}c\u{200e}d\u{200f}\u{2029}e".as_bytes(),
            x | opt::UTF,
            0
        ),
        "(cat 'a' 'b' 'c' 'd' 'e')"
    );
    assert_eq!(
        snap_with("a\u{a0}\u{2000}b".as_bytes(), x | opt::UTF, 0),
        "(cat 'a' \\x{a0} \\x{2000} 'b')"
    );
    // White space does not separate an item from its quantifier.
    assert_eq!(snap_with(b"a +", x, 0), "(repeat {1,} 'a')");
    assert_eq!(snap_with(b"a+ ?", x, 0), "(repeat {1,}? 'a')");
    // An escaped space is a literal.
    assert_eq!(snap_with(b"a\\ b", x, 0), "(cat 'a' \\x{20} 'b')");
    // \Q...\E is literal even in extended mode.
    assert_eq!(snap_with(b"\\Q a\\E", x, 0), "(cat \\x{20} 'a')");
    // PCRE2_EXTENDED_MORE implies PCRE2_EXTENDED.
    assert_eq!(snap_with(b"a b", opt::EXTENDED_MORE, 0), "(cat 'a' 'b')");
    // ...for the parser only: the pattern's options (PCRE2_INFO_ALLOPTIONS)
    // keep what was passed (testinput2 `/[a b c]/BxxI` shows "Options:
    // extended_more").
    let xx = opt::EXTENDED_MORE;
    assert_eq!(ast_with(b"[a b c]", &options(xx, 0)).options, bits(xx, 0));
    let both = opt::EXTENDED | opt::EXTENDED_MORE;
    assert_eq!(
        ast_with(b"[a b c]", &options(both, 0)).options,
        bits(both, 0)
    );
}

#[test]
fn extended_comments_follow_the_newline_convention() {
    let x = opt::EXTENDED;
    // Default LF: the comment ends after "\n"; "\r" is then white space.
    assert_eq!(snap_with(b"a#c\nb\rc", x, 0), "(cat 'a' 'b' 'c')");
    assert_eq!(snap_with(b"a#comment", x, 0), "'a'");
    assert_eq!(snap_with(b"a#", x, 0), "'a'");
    // (*CR): the comment runs to "\r".
    assert_eq!(snap_with(b"(*CR)a#c\nb\rc", x, 0), "(cat 'a' 'c')");
    // (*CRLF): a lone "\r" does not end it.
    assert_eq!(snap_with(b"(*CRLF)a#c\rb\r\nc", x, 0), "(cat 'a' 'c')");
    // (*ANYCRLF) and (*ANY).
    assert_eq!(snap_with(b"(*ANYCRLF)a#c\rb", x, 0), "(cat 'a' 'b')");
    assert_eq!(snap_with(b"(*ANYCRLF)a#c\x0bb", x, 0), "'a'");
    assert_eq!(snap_with(b"(*ANY)a#c\x0bb", x, 0), "(cat 'a' 'b')");
    assert_eq!(snap_with(b"(*ANY)a#c\x85b", x, 0), "(cat 'a' 'b')");
    assert_eq!(
        snap_with("(*UTF)(*ANY)a#c\u{2028}b".as_bytes(), x, 0),
        "(cat 'a' 'b')"
    );
    // (*NUL).
    assert_eq!(snap_with(b"(*NUL)a#c\nb\x00c", x, 0), "(cat 'a' 'c')");
    // (*LF) with CRLF text: the "\r" is part of the comment.
    assert_eq!(snap_with(b"(*LF)a#c\r\nb", x, 0), "(cat 'a' 'b')");
    // The compile context's convention applies without an item.
    let opts = ParseOptions {
        options: x,
        newline: NEWLINE_CR,
        ..ParseOptions::default()
    };
    assert_eq!(ast_with(b"a#c\nb\rc", &opts).to_string(), "(cat 'a' 'c')");
    // A comment does not change the quantification state.
    assert_eq!(snap_with(b"a#c\n+", x, 0), "(repeat {1,} 'a')");
    // In UTF mode a comment steps over whole characters.
    assert_eq!(
        snap_with("a#\u{e9}\nb".as_bytes(), x | opt::UTF, 0),
        "(cat 'a' 'b')"
    );
    // Malformed UTF-8 in a comment (with NO_UTF_CHECK) is skipped safely.
    assert_eq!(
        snap_with(b"a#\xe2\x80\nb", x | opt::UTF | opt::NO_UTF_CHECK, 0),
        "(cat 'a' 'b')"
    );
    assert_eq!(
        snap_with(b"a#\xe2", x | opt::UTF | opt::NO_UTF_CHECK, 0),
        "'a'"
    );
    // "#" is literal outside extended mode.
    assert_eq!(snap(b"a#b"), "(cat 'a' '#' 'b')");
}

#[test]
fn parenthesized_comments() {
    assert_eq!(snap(b"a(?#comment)b"), "(cat 'a' 'b')");
    assert_eq!(snap(b"(?#)"), "empty");
    // Up to the first ")": there is no nesting or escaping.
    assert_eq!(snap(b"(?#a(b\\)c"), "'c'");
    assert_eq!(
        err(b"(?#a(b\\)c)"),
        (ERROR_UNMATCHED_CLOSING_PARENTHESIS, 10)
    );
    // A comment does not change the quantification state.
    assert_eq!(snap(b"ab(?#xx)+"), "(cat 'a' (repeat {1,} 'b'))");
    // Works in extended mode too.
    assert_eq!(snap_with(b"a (?#x) b", opt::EXTENDED, 0), "(cat 'a' 'b')");
    // testoutput2: missing ")".
    assert_eq!(err(b"(?#abc"), (ERROR_MISSING_COMMENT_CLOSING, 6));
    assert_eq!(err(b"(?#"), (ERROR_MISSING_COMMENT_CLOSING, 3));
    assert_eq!(err(b"a(?#\xc3\xa9"), (ERROR_MISSING_COMMENT_CLOSING, 6));
}

// ---- Extra options ----

#[test]
fn match_line_and_match_word() {
    // A root alternation is grouped; any other root is not: its sequence's
    // items, or the item itself, stand between the assertions (#2265).
    assert_eq!(
        snap_with(b"abc", 0, xopt::MATCH_LINE),
        "(cat ^ 'a' 'b' 'c' $)"
    );
    assert_eq!(
        snap_with(b"a|b", 0, xopt::MATCH_WORD),
        "(cat \\b (group (alt 'a' 'b')) \\b)"
    );
    // MATCH_LINE wins over MATCH_WORD.
    assert_eq!(
        snap_with(b"a", 0, xopt::MATCH_LINE | xopt::MATCH_WORD),
        "(cat ^ 'a' $)"
    );
    assert_eq!(snap_with(b"", 0, xopt::MATCH_LINE), "(cat ^ empty $)");
    assert_eq!(
        snap_with(b"(a|b)c", 0, xopt::MATCH_LINE),
        "(cat ^ (capture (alt 'a' 'b')) 'c' $)"
    );
    // Under PCRE2_LITERAL too.
    assert_eq!(
        snap_with(b"a|", opt::LITERAL, xopt::MATCH_WORD),
        "(cat \\b 'a' '|' \\b)"
    );
    // The added nodes carry the pattern-level options, not those set
    // inside the pattern; the root is still the last node.
    let ast = ast_with(b"(*UTF)a(?m)b", &options(0, xopt::MATCH_LINE));
    let root = ast.root_node().unwrap();
    assert_eq!(ast.root.index(), ast.nodes.len() - 1);
    let NodeKind::Concat(items) = &root.kind else {
        panic!("{ast}");
    };
    let utf = bits(opt::UTF, xopt::MATCH_LINE);
    let (first, last) = (items[0], items[items.len() - 1]);
    assert_eq!(ast.get(first).unwrap().options, utf);
    assert_eq!(ast.get(last).unwrap().options, utf);
    assert_eq!(root.options, utf);
    assert_eq!(root.span, Span::new(0, 12));
    assert_eq!(ast.get(first).unwrap().span, Span::new(0, 0));
    assert_eq!(ast.get(last).unwrap().span, Span::new(12, 12));
    assert!(matches!(
        ast.get(first).unwrap().kind,
        NodeKind::Assertion(_)
    ));
    assert!(matches!(
        ast.get(last).unwrap().kind,
        NodeKind::Assertion(_)
    ));
    assert_eq!(
        literal_options(&ast, b'b'),
        bits(opt::UTF | opt::MULTILINE, xopt::MATCH_LINE)
    );
}

#[test]
fn recorded_extra_options() {
    // Options the IR uses are recorded on every node as given.
    for x in [
        xopt::ASCII_BSD,
        xopt::ASCII_BSS,
        xopt::ASCII_BSW,
        xopt::ASCII_POSIX,
        xopt::ASCII_DIGIT,
        xopt::NEVER_CALLOUT,
        xopt::ALLOW_LOOKAROUND_BSK,
        xopt::CASELESS_RESTRICT,
    ] {
        let ast = ast_with(b"ab", &options(opt::ALT_CIRCUMFLEX, x));
        assert!(
            ast.nodes
                .iter()
                .all(|n| n.options == bits(opt::ALT_CIRCUMFLEX, x)),
            "{x:#x}"
        );
        assert_eq!(ast.options, bits(opt::ALT_CIRCUMFLEX, x));
    }
    // (?aD) etc. add to the caller's extra options; (?-aD) removes them.
    let ast = ast_with(b"(?aD)a(?-a)b", &options(0, xopt::ASCII_BSW));
    assert_eq!(
        literal_options(&ast, b'a'),
        bits(0, xopt::ASCII_BSD | xopt::ASCII_BSW)
    );
    assert_eq!(literal_options(&ast, b'b'), bits(0, 0));
}

// ---- Robustness ----

// Negative: many settings and comments never recurse or fault, and every
// prefix of a pattern full of them parses or fails cleanly.
#[test]
fn prefixes_never_fault() {
    let pattern: &[u8] = b"(*UTF)(*LIMIT_MATCH=12)(*CRLF)(?x)a #c\r\n(?i-m:b(?#c)c)(?^aDxx)[x](?J)";
    for end in 0..=pattern.len() {
        let _ = parse(&pattern[..end], &options(0, 0));
        let _ = parse(&pattern[..end], &options(opt::EXTENDED, xopt::MATCH_WORD));
    }
}

#[test]
fn many_settings_stay_linear() {
    let mut pattern = Vec::new();
    for _ in 0..20_000 {
        pattern.extend_from_slice(b"(?i)a(?#c)(?-i:b)");
    }
    let ast = parsed(&pattern);
    assert_eq!(ast.root.index(), ast.nodes.len() - 1);
}
