//! Verbs, callouts and automatic callouts (issue #14): AST snapshots, the
//! callout block fields, and every error with upstream's code and offset.
//!
//! Expected results were checked against PCRE2 10.49's `pcre2test`
//! (`Failed: error NNN at offset M`, and the `Callout n offset length`
//! lines of `/B` output for callout fields).
#![allow(clippy::unwrap_used, clippy::panic)]

use cg_pcre2_syntax::ast::{Ast, CalloutKind, NodeKind, Span, VerbKind};
use cg_pcre2_syntax::codes::*;
use cg_pcre2_syntax::parse::{ParseError, ParseOptions, opt, parse, xopt};

fn options(options: u32, extra: u32) -> ParseOptions {
    ParseOptions {
        options,
        extra_options: extra,
        ..ParseOptions::default()
    }
}

fn ast_with(pattern: &[u8], o: u32, x: u32) -> Ast {
    match parse(pattern, &options(o, x)) {
        Ok(ast) => ast,
        Err(e) => panic!("{:?}: unexpected {e:?}", String::from_utf8_lossy(pattern)),
    }
}

fn snap_with(pattern: &[u8], o: u32, x: u32) -> String {
    ast_with(pattern, o, x).to_string()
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

/// Each callout in pattern order as (number, `pattern_position`,
/// `next_item_length`), as pcre2test's `/B` output prints them: automatic
/// callouts are number 255 and string callouts are -1.
fn callouts_with(pattern: &[u8], o: u32, x: u32) -> Vec<(i32, usize, usize)> {
    let ast = ast_with(pattern, o, x);
    ast.nodes
        .iter()
        .filter_map(|n| match &n.kind {
            NodeKind::Callout(c) => {
                let number = match c.kind {
                    CalloutKind::Number(n) => i32::try_from(n).unwrap(),
                    CalloutKind::Auto => 255,
                    CalloutKind::String { .. } => -1,
                };
                Some((number, c.pattern_position, c.next_item_length))
            }
            _ => None,
        })
        .collect()
}

fn auto(pattern: &[u8]) -> Vec<(i32, usize, usize)> {
    callouts_with(pattern, opt::AUTO_CALLOUT, 0)
}

// ---- Verbs ----

#[test]
fn verbs_without_arguments() {
    assert_eq!(snap(b"(*ACCEPT)"), "(*Accept)");
    assert_eq!(snap(b"(*FAIL)"), "(*Fail)");
    assert_eq!(snap(b"(*F)"), "(*Fail)");
    assert_eq!(snap(b"(*COMMIT)"), "(*Commit)");
    assert_eq!(snap(b"(*PRUNE)"), "(*Prune)");
    assert_eq!(snap(b"(*SKIP)"), "(*Skip)");
    assert_eq!(snap(b"(*THEN)"), "(*Then)");
    assert_eq!(snap(b"a(*COMMIT)b"), "(cat 'a' (*Commit) 'b')");
    assert_eq!(snap(b"a(*THEN)|b"), "(alt (cat 'a' (*Then)) 'b')");
}

#[test]
fn verbs_with_arguments() {
    assert_eq!(snap(b"(*MARK:ab)"), "(*Mark:'a''b')");
    assert_eq!(snap(b"(*:ab)"), "(*Mark:'a''b')");
    assert_eq!(snap(b"(*PRUNE:n)"), "(*Prune:'n')");
    assert_eq!(snap(b"(*SKIP:n)"), "(*Skip:'n')");
    assert_eq!(snap(b"(*THEN:n)"), "(*Then:'n')");
    // ERROR_VERB_ARGUMENT_NOT_ALLOWED is never raised by 10.49: every verb
    // but (*MARK) takes an optional argument, (*COMMIT) included.
    assert_eq!(snap(b"(*COMMIT:n)"), "(*Commit:'n')");
    // (*ACCEPT:n) and (*FAIL:n) keep the name; the IR emits (*MARK:n) first.
    assert_eq!(snap(b"(*ACCEPT:n)"), "(*Accept:'n')");
    assert_eq!(snap(b"(*FAIL:n)"), "(*Fail:'n')");
    assert_eq!(snap(b"(*F:n)"), "(*Fail:'n')");
    // An empty argument is no argument.
    assert_eq!(snap(b"(*PRUNE:)"), "(*Prune)");
    assert_eq!(snap(b"(*ACCEPT:)"), "(*Accept)");
    // Without PCRE2_ALT_VERBNAMES anything but ")" is part of the name,
    // backslashes and white space included.
    assert_eq!(
        snap(b"(*MARK:a\\b c(d)"),
        "(*Mark:'a'\\x{5c}'b'\\x{20}'c''(''d')"
    );
    assert_eq!(snap(b"(*MARK:a b)"), "(*Mark:'a'\\x{20}'b')");
    // Span and the stored name.
    let ast = ast_with(b"x(*MARK:ab)", 0, 0);
    let verb = ast
        .nodes
        .iter()
        .find(|n| matches!(n.kind, NodeKind::Verb(_)))
        .unwrap();
    assert_eq!(verb.span, Span::new(1, 11));
    let NodeKind::Verb(v) = &verb.kind else {
        unreachable!()
    };
    assert_eq!(v.kind, VerbKind::Mark);
    assert_eq!(
        v.name.as_deref(),
        Some(&[u32::from(b'a'), u32::from(b'b')][..])
    );
}

#[test]
fn verb_names_are_characters() {
    // A UTF-8 sequence is one character in UTF mode, else two code units.
    assert_eq!(
        snap_with(b"(*MARK:\xc3\xa9)", opt::UTF, 0),
        "(*Mark:\\x{e9})"
    );
    assert_eq!(snap(b"(*MARK:\xc3\xa9)"), "(*Mark:\\x{c3}\\x{a9})");
}

#[test]
fn verb_names_with_alt_verbnames() {
    let alt = |p: &[u8]| snap_with(p, opt::ALT_VERBNAMES, 0);
    // /(*MARK:a\)b)/alt_verbnames -> *MARK a)b
    assert_eq!(alt(b"(*MARK:a\\)b)"), "(*Mark:'a'')''b')");
    // /(*MARK:\Qa)b\E)/alt_verbnames -> *MARK a)b
    assert_eq!(alt(b"(*MARK:\\Qa)b\\E)"), "(*Mark:'a'')''b')");
    // /(*MARK:\Qab\E\E)/alt_verbnames -> *MARK ab (a lone \E is ignored)
    assert_eq!(alt(b"(*MARK:\\Qab\\E\\E)"), "(*Mark:'a''b')");
    assert_eq!(alt(b"(*MARK:\\x41\\n\\o{102})"), "(*Mark:'A'\\x{a}'B')");
    // In a quote a backslash is literal until \E.
    assert_eq!(alt(b"(*MARK:\\Q\\d\\E)"), "(*Mark:\\x{5c}'d')");
    // An argument that escapes to nothing is an empty name, not no name.
    assert_eq!(alt(b"(*MARK:\\Q\\E)"), "(*Mark:)");
    // /(*MARK:\x{41}\u{42})/alt_verbnames,extra_alt_bsux -> *MARK x{41}B
    assert_eq!(
        snap_with(
            b"(*MARK:\\x{41}\\u{42})",
            opt::ALT_VERBNAMES,
            xopt::ALT_BSUX
        ),
        "(*Mark:'x''{''4''1''}''B')"
    );
    // /(*MARK:\u{)/alt_verbnames,extra_alt_bsux -> *MARK u{
    assert_eq!(
        snap_with(b"(*MARK:\\u{)", opt::ALT_VERBNAMES, xopt::ALT_BSUX),
        "(*Mark:'u''{')"
    );
    // Without PCRE2_EXTENDED, white space is part of the name.
    assert_eq!(alt(b"(*MARK:a b)"), "(*Mark:'a'\\x{20}'b')");
}

#[test]
fn verb_names_in_extended_mode() {
    // PCRE2_EXTENDED alone keeps white space in a name: /(*MARK:a b)/x.
    let r = parse(b"(*MARK:a b)", &options(opt::EXTENDED, 0));
    assert_eq!(r.unwrap().to_string(), "(*Mark:'a'\\x{20}'b')");
    // With PCRE2_ALT_VERBNAMES too, white space and # comments are skipped.
    let both = opt::EXTENDED | opt::ALT_VERBNAMES;
    let r = parse(b"(*MARK:a b#c\n d\\ e)", &options(both, 0));
    assert_eq!(r.unwrap().to_string(), "(*Mark:'a''b''d'\\x{20}'e')");
    // /(*MARK:a b#c\n)/alt_verbnames,extended (a literal "\n") -> 160 at 15
    let r = parse(b"(*MARK:a b#c\\n)", &options(both, 0));
    assert_eq!(
        r,
        Err(ParseError {
            code: ERROR_VERB_UNKNOWN,
            offset: 15
        })
    );
}

#[test]
fn quantified_accept() {
    // /(*ACCEPT)+/ and /(*ACCEPT){2}/ compile; upstream wraps the verb in a
    // non-capturing group, which the IR does for this Repeat.
    assert_eq!(snap(b"(*ACCEPT)+"), "(repeat {1,} (*Accept))");
    assert_eq!(snap(b"(*ACCEPT)??"), "(repeat {0,1}? (*Accept))");
    assert_eq!(snap(b"(*ACCEPT){2}"), "(repeat {2,2} (*Accept))");
    assert_eq!(snap(b"(*ACCEPT:x)+"), "(repeat {1,} (*Accept:'x'))");
    // Other verbs may not be quantified.
    // /(*COMMIT)+/ -> 109 at 10; /(*FAIL)+/ -> 109 at 8;
    // /(*MARK:x)*/ -> 109 at 10
    assert_eq!(err(b"(*COMMIT)+"), (ERROR_QUANTIFIER_INVALID, 10));
    assert_eq!(err(b"(*FAIL)+"), (ERROR_QUANTIFIER_INVALID, 8));
    assert_eq!(err(b"(*MARK:x)*"), (ERROR_QUANTIFIER_INVALID, 10));
}

#[test]
fn verb_errors() {
    // /(*MARK)/ -> 166 at 6; /(*:)/ -> 166 at 3; /(*MARK:)/ -> 166 at 7
    assert_eq!(err(b"(*MARK)"), (ERROR_MARK_MISSING_ARGUMENT, 6));
    assert_eq!(err(b"(*:)"), (ERROR_MARK_MISSING_ARGUMENT, 3));
    assert_eq!(err(b"(*MARK:)"), (ERROR_MARK_MISSING_ARGUMENT, 7));
    // /(*ACCEPT/ -> 160 at 8; /(*ACC-/ -> 160 at 5; /(*1)/ -> 160 at 3;
    // /(*Mark)/ -> 160 at 6; /(*:/ -> 160 at 3; /(*X/ -> 160 at 3
    assert_eq!(err(b"(*ACCEPT"), (ERROR_VERB_UNKNOWN, 8));
    assert_eq!(err(b"(*ACC-"), (ERROR_VERB_UNKNOWN, 5));
    assert_eq!(err(b"(*1)"), (ERROR_VERB_UNKNOWN, 3));
    assert_eq!(err(b"(*Mark)"), (ERROR_VERB_UNKNOWN, 6));
    assert_eq!(err(b"(*:"), (ERROR_VERB_UNKNOWN, 3));
    assert_eq!(err(b"(*X"), (ERROR_VERB_UNKNOWN, 3));
    // An unterminated name: /(*MARK:abc/ -> 160 at 10
    assert_eq!(err(b"(*MARK:abc"), (ERROR_VERB_UNKNOWN, 10));
    // /(*MARK:\Qab)/alt_verbnames -> 160 at 12; /(*MARK:\)/ -> 160 at 9
    assert_eq!(
        err_with(b"(*MARK:\\Qab)", opt::ALT_VERBNAMES, 0),
        (ERROR_VERB_UNKNOWN, 12)
    );
    assert_eq!(
        err_with(b"(*MARK:\\)", opt::ALT_VERBNAMES, 0),
        (ERROR_VERB_UNKNOWN, 9)
    );
    // Without ALT_VERBNAMES "\" does not escape the ")":
    // /(*MARK:a\)b)/ -> 122 at 12
    assert_eq!(
        err(b"(*MARK:a\\)b)"),
        (ERROR_UNMATCHED_CLOSING_PARENTHESIS, 12)
    );
    // A verb name longer than a group name: /(*AAA...)/ (129) -> 148 at 131
    let mut long = b"(*".to_vec();
    long.extend([b'A'; 129]);
    long.push(b')');
    assert_eq!(err(&long), (ERROR_SUBPATTERN_NAME_TOO_LONG, 131));
}

#[test]
fn verb_name_length_limit() {
    // /(*MARK:a{255})/ compiles; 256 -> 176 at 263, the ")".
    let mark = |n: usize, unit: &[u8]| {
        let mut p = b"(*MARK:".to_vec();
        for _ in 0..n {
            p.extend_from_slice(unit);
        }
        p.push(b')');
        p
    };
    assert!(parse(&mark(255, b"a"), &ParseOptions::default()).is_ok());
    assert_eq!(err(&mark(256, b"a")), (ERROR_VERB_NAME_TOO_LONG, 263));
    // The limit is in code units: 128 two-unit characters are too many.
    assert_eq!(
        err_with(&mark(128, b"\xc3\xa9"), opt::UTF, 0),
        (ERROR_VERB_NAME_TOO_LONG, 263)
    );
    assert!(parse(&mark(127, b"\xc3\xa9"), &options(opt::UTF, 0)).is_ok());
    // Escapes count as written.
    assert_eq!(
        err_with(&mark(128, b"\\a"), opt::ALT_VERBNAMES, 0),
        (ERROR_VERB_NAME_TOO_LONG, 263)
    );
}

// Negative (#138): under PCRE2_NO_UTF_CHECK an invalid byte reads as the
// character of its value, two bytes once encoded, so 128 of them are 256
// code units: error 176 at the ")", never an internal error at compile.
#[test]
fn invalid_utf8_verb_name_length() {
    let unchecked = opt::UTF | opt::NO_UTF_CHECK;
    for verb in [&b"(*:"[..], b"(*MARK:", b"(*PRUNE:", b"(*ACCEPT:"] {
        let name = |n: usize, byte: u8| {
            let mut p = verb.to_vec();
            p.extend(std::iter::repeat_n(byte, n));
            p.push(b')');
            p
        };
        let close = verb.len() + 128;
        for byte in [0xff, 0x80, 0xc3, 0xf4] {
            assert_eq!(
                err_with(&name(128, byte), unchecked, 0),
                (ERROR_VERB_NAME_TOO_LONG, close),
                "{byte:x}"
            );
            // 127 of them encode as 254 code units, within the limit.
            assert!(parse(&name(127, byte), &options(unchecked, 0)).is_ok());
        }
        // Without UTF the bytes are one code unit each.
        assert!(parse(&name(255, 0xff), &options(0, 0)).is_ok());
    }
    // Mixed with valid characters, the limit is on the encoded total:
    // 200 + 2 * 28 = 256 code units from 228 as written.
    let mixed = |n: usize| {
        let mut p = b"(*MARK:".to_vec();
        p.extend([b'a'; 200]);
        p.extend(std::iter::repeat_n(0xfe, n));
        p.push(b')');
        p
    };
    assert_eq!(
        err_with(&mixed(28), unchecked, 0),
        (ERROR_VERB_NAME_TOO_LONG, 7 + 228)
    );
    assert!(parse(&mixed(27), &options(unchecked, 0)).is_ok());
}

#[test]
fn escapes_invalid_in_verb_names() {
    let alt = |p: &[u8]| err_with(p, opt::ALT_VERBNAMES, 0);
    // /(*MARK:a\d)/alt_verbnames -> 140 at 10; \K, \pL, \1, \N -> 140 at 9
    assert_eq!(alt(b"(*MARK:a\\d)"), (ERROR_ESCAPE_INVALID_IN_VERB, 10));
    assert_eq!(alt(b"(*MARK:\\K)"), (ERROR_ESCAPE_INVALID_IN_VERB, 9));
    assert_eq!(alt(b"(*MARK:\\pL)"), (ERROR_ESCAPE_INVALID_IN_VERB, 9));
    assert_eq!(alt(b"(*MARK:\\1)"), (ERROR_ESCAPE_INVALID_IN_VERB, 9));
    assert_eq!(alt(b"(*MARK:\\N)"), (ERROR_ESCAPE_INVALID_IN_VERB, 9));
    assert_eq!(alt(b"(*MARK:\\b)"), (ERROR_ESCAPE_INVALID_IN_VERB, 9));
    assert_eq!(alt(b"(*MARK:\\k<n>)"), (ERROR_ESCAPE_INVALID_IN_VERB, 9));
    // Escape errors are reported as such: /(*MARK:\x{zz})/ -> 167 at 11
    assert_eq!(alt(b"(*MARK:\\x{zz})"), (ERROR_INVALID_HEXADECIMAL, 11));
    assert_eq!(alt(b"(*MARK:\\"), (ERROR_END_BACKSLASH, 8));
    // PCRE2_EXTRA_BAD_ESCAPE_IS_LITERAL does not apply in a verb name.
    assert_eq!(
        err_with(
            b"(*MARK:\\d)",
            opt::ALT_VERBNAMES,
            xopt::BAD_ESCAPE_IS_LITERAL
        ),
        (ERROR_ESCAPE_INVALID_IN_VERB, 9)
    );
}

#[test]
fn backslash_g_in_verb_names() {
    // \g reads its reference before it is refused, as upstream's
    // check_escape() does; the results are pcre2test's.
    let alt = |p: &[u8]| err_with(p, opt::ALT_VERBNAMES, 0);
    assert_eq!(alt(b"(*MARK:a\\g{1})"), (ERROR_ESCAPE_INVALID_IN_VERB, 13));
    assert_eq!(alt(b"(*MARK:a\\g{x})"), (ERROR_ESCAPE_INVALID_IN_VERB, 10));
    assert_eq!(
        alt(b"(*MARK:a\\g{1x)"),
        (ERROR_MISSING_NUMBER_TERMINATOR, 12)
    );
    assert_eq!(alt(b"(*MARK:a\\g)"), (ERROR_BACKSLASH_G_SYNTAX, 10));
    assert_eq!(alt(b"(*MARK:a\\g"), (ERROR_BACKSLASH_G_SYNTAX, 10));
    assert_eq!(alt(b"(*MARK:a\\g1)"), (ERROR_ESCAPE_INVALID_IN_VERB, 11));
    assert_eq!(alt(b"(*MARK:a\\g0)"), (ERROR_BAD_SUBPATTERN_REFERENCE, 11));
    assert_eq!(
        alt(b"(*MARK:a\\g{0})"),
        (ERROR_BAD_SUBPATTERN_REFERENCE, 13)
    );
    assert_eq!(
        alt(b"(*MARK:a\\g{+0})"),
        (ERROR_ZERO_RELATIVE_REFERENCE, 10)
    );
    assert_eq!(
        alt(b"(*MARK:a\\g{-1})"),
        (ERROR_BAD_SUBPATTERN_REFERENCE, 10)
    );
    assert_eq!(alt(b"(*MARK:a\\g-1)"), (ERROR_BAD_SUBPATTERN_REFERENCE, 12));
    assert_eq!(alt(b"(*MARK:a\\gx)"), (ERROR_BACKSLASH_G_SYNTAX, 10));
    assert_eq!(alt(b"(*MARK:a\\g<x>)"), (ERROR_ESCAPE_INVALID_IN_VERB, 10));
    assert_eq!(
        alt(b"(*MARK:a\\g99999)"),
        (ERROR_SUBPATTERN_NUMBER_TOO_BIG, 15)
    );
}

// ---- Callouts ----

#[test]
fn numbered_callouts() {
    assert_eq!(snap(b"(?C)"), "(callout 0)");
    assert_eq!(snap(b"(?C0)"), "(callout 0)");
    assert_eq!(snap(b"(?C255)"), "(callout 255)");
    assert_eq!(snap(b"(?C007)"), "(callout 7)");
    assert_eq!(snap(b"a(?C1)b"), "(cat 'a' (callout 1) 'b')");
    // /(?C)/ -> Callout 0 4 0; /(?C0)/ -> 0 5 0; /(?C255)/ -> 255 7 0
    assert_eq!(callouts_with(b"(?C)", 0, 0), [(0, 4, 0)]);
    assert_eq!(callouts_with(b"(?C0)", 0, 0), [(0, 5, 0)]);
    assert_eq!(callouts_with(b"(?C255)", 0, 0), [(255, 7, 0)]);
    let ast = ast_with(b"a(?C1)", 0, 0);
    let node = ast
        .nodes
        .iter()
        .find(|n| matches!(n.kind, NodeKind::Callout(_)))
        .unwrap();
    assert_eq!(node.span, Span::new(1, 6));
}

#[test]
fn string_callouts() {
    // Every delimiter upstream allows; "{" closes with "}".
    for (pattern, delimiter) in [
        (&b"(?C`ab`)"[..], b'`'),
        (b"(?C'ab')", b'\''),
        (b"(?C\"ab\")", b'"'),
        (b"(?C^ab^)", b'^'),
        (b"(?C%ab%)", b'%'),
        (b"(?C#ab#)", b'#'),
        (b"(?C$ab$)", b'$'),
        (b"(?C{ab})", b'{'),
    ] {
        let ast = ast_with(pattern, 0, 0);
        let NodeKind::Callout(c) = &ast.root_node().unwrap().kind else {
            panic!("{}", ast)
        };
        assert_eq!(
            c.kind,
            CalloutKind::String {
                delimiter: u32::from(delimiter),
                text: [u32::from(b'a'), u32::from(b'b')].into(),
                offset: 3,
            }
        );
        assert_eq!((c.pattern_position, c.next_item_length), (8, 0));
    }
    // Doubled closing delimiters stand for one:
    // /(?C'a''b')/ -> 'a'b'; /(?C{a}}b})/ -> {a}b}
    assert_eq!(snap(b"(?C'a''b')"), "(callout \"'a'\\x{27}'b'\")");
    assert_eq!(snap(b"(?C{a}}b})"), "(callout \"'a''}''b'\")");
    // An opening "{" inside is not special.
    assert_eq!(snap(b"(?C{a{b})"), "(callout \"'a''{''b'\")");
    // /(?C'')/ -> an empty string
    assert_eq!(snap(b"(?C'')"), "(callout \"\")");
    // Any code units, ")" included, are allowed inside.
    assert_eq!(snap(b"(?C'(a)\xff')"), "(callout \"'(''a'')'\\x{ff}\")");
    // /a(?C"x")/ -> CalloutStr "x" 5 8 0
    assert_eq!(callouts_with(b"a(?C\"x\")", 0, 0), [(-1, 8, 0)]);
}

#[test]
fn callout_errors() {
    // /(?C256)/ -> 138 at 6; /(?C2567)/ -> 138 at 6
    assert_eq!(err(b"(?C256)"), (ERROR_CALLOUT_NUMBER_TOO_BIG, 6));
    assert_eq!(err(b"(?C2567)"), (ERROR_CALLOUT_NUMBER_TOO_BIG, 6));
    assert_eq!(
        err(b"(?C99999999999999999999)"),
        (ERROR_CALLOUT_NUMBER_TOO_BIG, 6)
    );
    // /(?C1/ -> 139 at 4; /(?C"a"/ -> 139 at 6; /(?C'a'x)/ -> 139 at 6;
    // /(?C12x)/ -> 139 at 5
    assert_eq!(err(b"(?C1"), (ERROR_MISSING_CALLOUT_CLOSING, 4));
    assert_eq!(err(b"(?C\"a\""), (ERROR_MISSING_CALLOUT_CLOSING, 6));
    assert_eq!(err(b"(?C'a'x)"), (ERROR_MISSING_CALLOUT_CLOSING, 6));
    assert_eq!(err(b"(?C12x)"), (ERROR_MISSING_CALLOUT_CLOSING, 5));
    // /(?C/ -> 114 at 3
    assert_eq!(err(b"(?C"), (ERROR_MISSING_CLOSING_PARENTHESIS, 3));
    // /(?Cx)/ -> 182 at 4; /(?C(a))/ -> 182 at 4
    assert_eq!(err(b"(?Cx)"), (ERROR_CALLOUT_BAD_STRING_DELIMITER, 4));
    assert_eq!(err(b"(?C(a))"), (ERROR_CALLOUT_BAD_STRING_DELIMITER, 4));
    // In UTF mode the offset is after the whole character.
    assert_eq!(
        err_with(b"(?C\xc3\xa9)", opt::UTF, 0),
        (ERROR_CALLOUT_BAD_STRING_DELIMITER, 5)
    );
    // /(?C"abc/ -> 181 at 3; /(?C'a''/ -> 181 at 3 (the opening delimiter)
    assert_eq!(err(b"(?C\"abc"), (ERROR_CALLOUT_NO_STRING_DELIMITER, 3));
    assert_eq!(err(b"(?C'a''"), (ERROR_CALLOUT_NO_STRING_DELIMITER, 3));
    // /(?C1)*/ -> 109 at 6: a callout may not be quantified.
    assert_eq!(err(b"(?C1)*"), (ERROR_QUANTIFIER_INVALID, 6));
    // ERROR_CALLOUT_STRING_TOO_LONG needs a string over 4 GiB; the check is
    // in parse_callout but cannot be exercised here.
}

#[test]
fn callouts_disabled_by_the_caller() {
    // /(?C1)/never_callout -> 203 at 3, whatever follows.
    for pattern in [&b"(?C1)"[..], b"(?C", b"(?C'a'", b"(?C999)"] {
        assert_eq!(
            err_with(pattern, 0, xopt::NEVER_CALLOUT),
            (ERROR_CALLOUT_CALLER_DISABLED, 3),
            "{}",
            String::from_utf8_lossy(pattern)
        );
    }
    // Automatic callouts are not refused.
    assert!(parse(b"a", &options(opt::AUTO_CALLOUT, xopt::NEVER_CALLOUT)).is_ok());
}

#[test]
fn next_item_length() {
    // /a(?C1)b*c/ -> Callout 1 6 2 (the quantifier is part of the item)
    assert_eq!(callouts_with(b"a(?C1)b*c", 0, 0), [(1, 6, 2)]);
    // /(?C1)(ab)c/ -> Callout 1 5 1 (the item is the "(")
    assert_eq!(callouts_with(b"(?C1)(ab)c", 0, 0), [(1, 5, 1)]);
    // /(?C1)\d+x/ -> Callout 1 5 3
    assert_eq!(callouts_with(b"(?C1)\\d+x", 0, 0), [(1, 5, 3)]);
    // /(?C1)/ -> Callout 1 5 0
    assert_eq!(callouts_with(b"(?C1)", 0, 0), [(1, 5, 0)]);
    // A callout right after another leaves its length at zero.
    assert_eq!(callouts_with(b"(?C1)(?C2)a", 0, 0), [(1, 5, 0), (2, 10, 1)]);
    // In a quote each character is an item: /(?C1)\Qab\E/ -> Callout 1 5 3
    assert_eq!(callouts_with(b"(?C1)\\Qab\\E", 0, 0), [(1, 5, 3)]);
}

// ---- Automatic callouts ----

#[test]
fn automatic_callouts() {
    // /a*b?/auto_callout -> 255 0 2, 255 2 2, 255 4 0
    assert_eq!(auto(b"a*b?"), [(255, 0, 2), (255, 2, 2), (255, 4, 0)]);
    assert_eq!(
        snap_with(b"ab", opt::AUTO_CALLOUT, 0),
        "(cat (callout auto) 'a' (callout auto) 'b' (callout auto))"
    );
    // //auto_callout -> 255 0 0
    assert_eq!(auto(b""), [(255, 0, 0)]);
    // /a||b/auto_callout -> one before each item and at the end
    assert_eq!(
        auto(b"a||b"),
        [
            (255, 0, 1),
            (255, 1, 1),
            (255, 2, 1),
            (255, 3, 1),
            (255, 4, 0)
        ]
    );
    // /((a))/auto_callout: the callout before a ")" is inside its group.
    assert_eq!(
        auto(b"((a))"),
        [
            (255, 0, 1),
            (255, 1, 1),
            (255, 2, 1),
            (255, 3, 1),
            (255, 4, 1),
            (255, 5, 0)
        ]
    );
    assert_eq!(
        snap_with(b"(a)", opt::AUTO_CALLOUT, 0),
        "(cat (callout auto) (capture (cat (callout auto) 'a' (callout auto))) (callout auto))"
    );
    // /a(*ACCEPT)b/auto_callout and /(*MARK:x)a/auto_callout
    assert_eq!(
        auto(b"a(*ACCEPT)b"),
        [(255, 0, 1), (255, 1, 9), (255, 10, 1), (255, 11, 0)]
    );
    assert_eq!(
        auto(b"(*MARK:x)a"),
        [(255, 0, 9), (255, 9, 1), (255, 10, 0)]
    );
    // /a(b/literal,auto_callout -> one per character and one at the end
    assert_eq!(
        callouts_with(b"a(b", opt::LITERAL | opt::AUTO_CALLOUT, 0),
        [(255, 0, 1), (255, 1, 1), (255, 2, 1), (255, 3, 0)]
    );
    // Automatic callouts have an empty span at their position.
    let ast = ast_with(b"ab", opt::AUTO_CALLOUT, 0);
    let spans: Vec<Span> = ast
        .nodes
        .iter()
        .filter(|n| matches!(n.kind, NodeKind::Callout(_)))
        .map(|n| n.span)
        .collect();
    assert_eq!(spans, [Span::new(0, 0), Span::new(1, 1), Span::new(2, 2)]);
}

#[test]
fn quoted_and_literal_items_get_automatic_callouts() {
    // "(?)" inside \Q...\E or under PCRE2_LITERAL is three literals, not an
    // option setting, so each gets its own callout:
    // /\Q(?)\E/auto_callout -> 255 2 1, 255 3 1, 255 4 3, 255 7 0
    assert_eq!(
        auto(b"\\Q(?)\\E"),
        [(255, 2, 1), (255, 3, 1), (255, 4, 3), (255, 7, 0)]
    );
    assert_eq!(
        callouts_with(b"(?)", opt::LITERAL | opt::AUTO_CALLOUT, 0),
        [(255, 0, 1), (255, 1, 1), (255, 2, 1), (255, 3, 0)]
    );
}

#[test]
fn explicit_callouts_replace_automatic_ones() {
    // /(?C1)/auto_callout -> Callout 1 5 0, 255 5 0
    assert_eq!(auto(b"(?C1)"), [(1, 5, 0), (255, 5, 0)]);
    // /(?C1)(?C2)/auto_callout -> 1 5 0, 2 10 0, 255 10 0
    assert_eq!(auto(b"(?C1)(?C2)"), [(1, 5, 0), (2, 10, 0), (255, 10, 0)]);
    assert_eq!(
        snap_with(b"(?C1)a", opt::AUTO_CALLOUT, 0),
        "(cat (callout 1) 'a' (callout auto))"
    );
    // /\Qab\E(?C1)\Qcd\E/auto_callout: the item after a callout has no
    // automatic callout of its own.
    assert_eq!(
        auto(b"\\Qab\\E(?C1)\\Qcd\\E"),
        [
            (255, 2, 1),
            (255, 3, 3),
            (1, 11, 3),
            (255, 14, 3),
            (255, 17, 0)
        ]
    );
    let ast = ast_with(b"a(?C1)", opt::AUTO_CALLOUT, 0);
    let spans: Vec<Span> = ast
        .nodes
        .iter()
        .filter(|n| matches!(n.kind, NodeKind::Callout(_)))
        .map(|n| n.span)
        .collect();
    assert_eq!(spans, [Span::new(0, 0), Span::new(1, 6), Span::new(6, 6)]);
}

#[test]
fn moved_automatic_callouts_start_with_length_0() {
    // An automatic callout before items that compile to nothing moves past
    // them. Moved to the end of the pattern, it has length 0, where
    // pcre2test prints the length from its old position (ABI-054):
    // /a(?)/auto_callout -> 255 0 1, 255 4 3 upstream.
    assert_eq!(auto(b"a(?)"), [(255, 0, 1), (255, 4, 0)]);
    let a = opt::AUTO_CALLOUT;
    assert_eq!(
        callouts_with(b"a(?i)", a | opt::CASELESS, 0),
        [(255, 0, 1), (255, 5, 0)]
    );
    assert_eq!(callouts_with(b"(?s)", a | opt::DOTALL, 0), [(255, 4, 0)]);
    assert_eq!(
        callouts_with(b"def|d(?m)", a | opt::MULTILINE, 0),
        [
            (255, 0, 1),
            (255, 1, 1),
            (255, 2, 1),
            (255, 3, 1),
            (255, 4, 1),
            (255, 9, 0)
        ]
    );
    assert_eq!(
        callouts_with(b"a (?#c) ", a | opt::EXTENDED, 0).last(),
        Some(&(255, 8, 0))
    );
    // Moved mid-pattern, the next item sets the length.
    assert_eq!(
        callouts_with(b"a(?i)b", a | opt::CASELESS, 0),
        [(255, 0, 1), (255, 5, 1), (255, 6, 0)]
    );
}

// ---- Negative tests: resource use (design 6) ----

#[test]
fn long_names_and_strings_are_linear() {
    // A long callout string and many verbs parse without recursion or
    // fixed buffers.
    let mut p = b"(?C'".to_vec();
    p.extend(std::iter::repeat_n(b'x', 1 << 20));
    p.extend_from_slice(b"')");
    let ast = ast_with(&p, 0, 0);
    let NodeKind::Callout(c) = &ast.root_node().unwrap().kind else {
        panic!()
    };
    let CalloutKind::String { text, .. } = &c.kind else {
        panic!()
    };
    assert_eq!(text.len(), 1 << 20);

    let verbs = b"(*MARK:abc)".repeat(10_000);
    let ast = ast_with(&verbs, opt::AUTO_CALLOUT, 0);
    assert_eq!(ast.nodes.len(), 20_000 + 1 + 1);
}
