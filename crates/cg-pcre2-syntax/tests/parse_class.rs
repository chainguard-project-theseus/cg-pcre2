//! Character classes (issue #11): AST snapshots for `[...]`, POSIX classes,
//! `\p{..}` and both extended class syntaxes, and every error they can
//! raise with upstream's code and offset.
//!
//! Expected errors cite the PCRE2 10.49 `testdata/testoutputN` line that
//! shows them (`Failed: error NNN at offset M`). Pairs without a citation
//! were checked against PCRE2 10.49's `pcre2test`.
#![allow(clippy::unwrap_used, clippy::panic)]

use cg_pcre2_syntax::ast::{Ast, ClassOperator, NodeId, NodeKind, Span};
use cg_pcre2_syntax::codes::*;
use cg_pcre2_syntax::parse::{ParseError, ParseOptions, opt, parse, xopt};

const ALT: u32 = opt::ALT_EXTENDED_CLASS;
const EMPTY: u32 = opt::ALLOW_EMPTY_CLASS;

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

/// The S-expression of node `id`, with nested classes (`<node N>` in the
/// AST's own printing) expanded in place. Recursive: for small test
/// patterns only.
fn expand(ast: &Ast, id: NodeId) -> String {
    let sub = Ast {
        nodes: ast.nodes.clone(),
        root: id,
        options: ast.options,
        start_items: Vec::new(),
    };
    let text = sub.to_string();
    let mut out = String::new();
    let mut rest = text.as_str();
    while let Some(i) = rest.find("<node ") {
        out.push_str(&rest[..i]);
        let j = i + rest[i..].find('>').unwrap();
        let n: usize = rest[i + 6..j].parse().unwrap();
        out.push_str(&expand(ast, NodeId::new(n)));
        rest = &rest[j + 1..];
    }
    out.push_str(rest);
    out
}

fn snap_with(pattern: &[u8], o: u32, x: u32) -> String {
    let ast = ast_with(pattern, o, x);
    expand(&ast, ast.root)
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

// ---- Snapshots: ordinary classes ----

#[test]
fn simple_classes() {
    assert_eq!(snap(b"[abc]"), "['a' 'b' 'c']");
    assert_eq!(snap(b"[^abc]"), "[^'a' 'b' 'c']");
    // "]" first is a literal, also after "^".
    assert_eq!(snap(b"[]a]"), "[']' 'a']");
    assert_eq!(snap(b"[^]a]"), "[^']' 'a']");
    // "[" is a literal in an ordinary class.
    assert_eq!(snap(b"[a[]"), "['a' '[']");
    // A class is quantifiable.
    assert_eq!(snap(b"x[ab]+"), "(cat 'x' (repeat {1,} ['a' 'b']))");
    // In UTF mode characters are decoded.
    assert_eq!(
        snap_with("[é€]".as_bytes(), opt::UTF, 0),
        "[\\x{e9} \\x{20ac}]"
    );
    // Outside UTF mode each byte is a character.
    assert_eq!(snap("[é]".as_bytes()), "[\\x{c3} \\x{a9}]");
}

#[test]
fn ranges() {
    assert_eq!(snap(b"[a-z0-9]"), "['a'-'z' '0'-'9']");
    // A one-character range is that character.
    assert_eq!(snap(b"[a-a]"), "['a']");
    // A hyphen first, last, or after a range is a literal.
    assert_eq!(snap(b"[a-]"), "['a' '-']");
    assert_eq!(snap(b"[-a]"), "['-' 'a']");
    assert_eq!(snap(b"[a-b-c]"), "['a'-'b' '-' 'c']");
    // After a class item, "-]" is a literal hyphen.
    assert_eq!(snap(b"[\\d-]"), "[\\d '-']");
    assert_eq!(snap(b"[[:digit:]-]"), "[[:Digit:] '-']");
    assert_eq!(snap(b"[\\pL-]"), "[\\p{L} '-']");
    // Escapes on either side.
    assert_eq!(snap(b"[\\x41-\\x{5a}]"), "['A'-'Z']");
    assert_eq!(snap(b"[\\101-\\132]"), "['A'-'Z']");
    assert_eq!(snap(b"[\\o{101}-Z]"), "['A'-'Z']");
    assert_eq!(snap(b"[\\0-\\x7f]"), "[\\x{0}-\\x{7f}]");
    assert_eq!(
        snap_with(b"[\\N{U+41}-\\N{U+5A}]", opt::UTF, 0),
        "['A'-'Z']"
    );
    assert_eq!(
        snap_with("[é-ü]".as_bytes(), opt::UTF, 0),
        "[\\x{e9}-\\x{fc}]"
    );
    assert_eq!(
        snap_with(b"[\\x{100}-\\x{10ffff}]", opt::UTF, 0),
        "[\\x{100}-\\x{10ffff}]"
    );
    // \Q..\E characters can be range ends, and an empty \Q\E is nothing.
    assert_eq!(snap(b"[\\Qa\\E-\\Qz\\E]"), "['a'-'z']");
    assert_eq!(snap(b"[a\\Q\\E-z]"), "['a'-'z']");
}

#[test]
fn escapes_in_a_class() {
    // \b is a backspace, \k and \g are letters.
    assert_eq!(snap(b"[\\b\\k\\g\\n]"), "[\\x{8} 'k' 'g' \\x{a}]");
    assert_eq!(
        snap(b"[\\d\\D\\s\\S\\w\\W\\h\\H\\v\\V]"),
        "[\\d \\D \\s \\S \\w \\W \\h \\H \\v \\V]"
    );
    // Digits are octal (or literal 8 and 9), never backreferences.
    assert_eq!(snap(b"[\\1\\8]"), "[\\x{1} '8']");
    assert_eq!(snap(b"[\\]\\-\\\\]"), "[']' '-' \\x{5c}]");
    assert_eq!(snap(b"[\\cA\\e]"), "[\\x{1} \\x{1b}]");
    assert_eq!(snap_with(b"[\\N{U+20AC}]", opt::UTF, 0), "[\\x{20ac}]");
}

#[test]
fn quoting_in_a_class() {
    assert_eq!(snap(b"[\\Q]\\E]"), "[']']");
    assert_eq!(snap(b"[\\Qa-\\E]"), "['a' '-']");
    assert_eq!(snap(b"[\\Q^\\E]"), "['^']");
    // \E and \Q\E before or after "^" are skipped.
    assert_eq!(snap(b"[\\E^a]"), "[^'a']");
    assert_eq!(snap(b"[\\Q\\E^a]"), "[^'a']");
    assert_eq!(snap(b"[^\\E]]"), "[^']']");
    // An orphan \E inside is ignored.
    assert_eq!(snap(b"[a\\Eb]"), "['a' 'b']");
}

#[test]
fn posix_classes() {
    assert_eq!(snap(b"[[:alpha:][:^digit:]]"), "[[:Alpha:] [:^Digit:]]");
    assert_eq!(
        snap(
            b"[[:lower:][:upper:][:alnum:][:ascii:][:blank:][:cntrl:][:graph:]\
              [:print:][:punct:][:space:][:word:][:xdigit:]]"
        ),
        "[[:Lower:] [:Upper:] [:Alnum:] [:Ascii:] [:Blank:] [:Cntrl:] [:Graph:] \
         [:Print:] [:Punct:] [:Space:] [:Word:] [:Xdigit:]]"
    );
    assert_eq!(snap(b"[a[:digit:]b]"), "['a' [:Digit:] 'b']");
    // Not POSIX syntax: "[" and ":" are literals.
    assert_eq!(snap(b"[[:a]"), "['[' ':' 'a']");
    assert_eq!(snap(b"[[:a]:]]"), "(cat ['[' ':' 'a'] ':' ']' ']')");
}

#[test]
fn word_boundary_forms() {
    assert_eq!(snap(b"[[:<:]]"), "[[:<:]]");
    assert_eq!(snap(b"[[:>:]]"), "[[:>:]]");
    // Upstream allows them to be quantified.
    assert_eq!(snap(b"[[:>:]]+"), "(repeat {1,} [[:>:]])");
    let ast = ast_with(b"a[[:<:]]", 0, 0);
    let root = ast.root_node().unwrap();
    let NodeKind::Concat(items) = &root.kind else {
        panic!("{root:?}")
    };
    assert_eq!(ast.get(items[1]).unwrap().span, Span::new(1, 8));
}

#[test]
fn properties() {
    assert_eq!(
        snap(b"[\\pL\\P{Greek}\\p{^Lu}\\P{^ Lu}]"),
        "[\\p{L} \\P{Greek} \\P{Lu} \\p{\\x{20}Lu}]"
    );
    // Outside a class. The name is kept as written; loose matching is the
    // lookup's.
    assert_eq!(snap(b"\\p{ Greek }"), "\\p{\\x{20}Greek\\x{20}}");
    assert_eq!(snap(b"\\pN+"), "(repeat {1,} \\p{N})");
    assert_eq!(snap(b"\\p{L&}"), "\\p{L&}");
    assert_eq!(snap(b"\\p{sc:Greek}"), "\\p{sc:Greek}");
    assert_eq!(snap(b"\\p{Bidi_Class=L}"), "\\p{Bidi_Class=L}");
    assert_eq!(snap(b"\\p{ ^ Lu}"), "\\P{\\x{20}Lu}");
    // 48 significant characters is the most (the name is still checked).
    let long = format!("\\p{{{}}}", "a".repeat(48));
    assert_eq!(err(long.as_bytes()), (ERROR_UNKNOWN_UNICODE_PROPERTY, 52));
}

#[test]
fn bad_escape_is_literal() {
    let x = xopt::BAD_ESCAPE_IS_LITERAL;
    assert_eq!(snap_with(b"[\\j]", 0, x), "['j']");
    assert_eq!(snap_with(b"[a-\\j]", 0, x), "['a'-'j']");
    assert_eq!(snap_with(b"[\\N{4}]", 0, x), "['N' '{' '4' '}']");
    // Outside a class an unknown property is a literal "p".
    assert_eq!(
        snap_with(b"\\p{Foo}", 0, x),
        "(cat 'p' '{' 'F' 'o' 'o' '}')"
    );
}

#[test]
fn empty_classes() {
    assert_eq!(snap_with(b"[]", EMPTY, 0), "[]");
    assert_eq!(snap_with(b"[^]", EMPTY, 0), "[^]");
    assert_eq!(snap_with(b"[]a", EMPTY, 0), "(cat [] 'a')");
    assert_eq!(snap_with(b"[\\Q\\E]", EMPTY, 0), "[]");
    // Without the option "]" first is a literal.
    assert_eq!(snap(b"[]]"), "[']']");
}

// ---- Snapshots: PCRE2_ALT_EXTENDED_CLASS ----

#[test]
fn alt_extended_classes() {
    let s = |p: &[u8]| snap_with(p, ALT, 0);
    assert_eq!(s(b"[a&&b]"), "[(Intersection ['a'] ['b'])]");
    assert_eq!(s(b"[ab&&[^c]]"), "[(Intersection ['a' 'b'] [^'c'])]");
    assert_eq!(
        s(b"[^a-z&&[aeiou]]"),
        "[^(Intersection ['a'-'z'] ['a' 'e' 'i' 'o' 'u'])]"
    );
    assert_eq!(s(b"[a||b||c]"), "[(Union ['a'] ['b'] ['c'])]");
    assert_eq!(s(b"[a--b--c]"), "[(Difference ['a'] ['b'] ['c'])]");
    assert_eq!(s(b"[a~~b]"), "[(SymmetricDifference ['a'] ['b'])]");
    // Nesting groups mixed operators.
    assert_eq!(
        s(b"[[a--b]&&[c||d]]"),
        "[(Intersection [(Difference ['a'] ['b'])] [(Union ['c'] ['d'])])]"
    );
    // Juxtaposed nested classes are a union.
    assert_eq!(s(b"[[a][b]]"), "[['a'] ['b']]");
    assert_eq!(s(b"[[:alpha:]]"), "[[:Alpha:]]");
    // A dangling hyphen before an operator or a nested class is literal.
    assert_eq!(s(b"[a-&&b]"), "[(Intersection ['a' '-'] ['b'])]");
    assert_eq!(s(b"[a-[b]]"), "['a' '-' ['b']]");
    assert_eq!(
        snap_with(b"[a&&[]]", ALT | EMPTY, 0),
        "[(Intersection ['a'] [])]"
    );
    // Without the option these are literals.
    assert_eq!(snap(b"[a&&b]"), "['a' '&' '&' 'b']");
    assert_eq!(err(b"[a--b]"), (ERROR_CLASS_RANGE_ORDER, 4));
}

// ---- Snapshots: Perl (?[...]) ----

#[test]
fn perl_extended_classes() {
    assert_eq!(snap(b"(?[ [a] + [b] ])"), "[(Union ['a'] ['b'])]");
    assert_eq!(snap(b"(?[ [a] | [b] ])"), "[(Union ['a'] ['b'])]");
    // Operators of one level apply left to right.
    assert_eq!(
        snap(b"(?[ [a] + [b] - [c] ])"),
        "[(Difference (Union ['a'] ['b']) ['c'])]"
    );
    assert_eq!(
        snap(b"(?[ [a] ^ [b] ^ [c] ])"),
        "[(SymmetricDifference ['a'] ['b'] ['c'])]"
    );
    // "&" binds tighter, and "!" tighter still.
    assert_eq!(
        snap(b"(?[ [a] + [b] & [c] ])"),
        "[(Union ['a'] (Intersection ['b'] ['c']))]"
    );
    assert_eq!(
        snap(b"(?[ [a] & [b] + [c] & [d] ])"),
        "[(Union (Intersection ['a'] ['b']) (Intersection ['c'] ['d']))]"
    );
    assert_eq!(snap(b"(?[ ![a] ])"), "[(Not ['a'])]");
    assert_eq!(
        snap(b"(?[ !![a] & [b] ])"),
        "[(Intersection (Not (Not ['a'])) ['b'])]"
    );
    // Parentheses around an operation group it, and have no node of their
    // own. Around a single operand they are a nested class, as upstream
    // parses them (#286).
    assert_eq!(
        snap(b"(?[ ( [a] + [b] ) & [c] ])"),
        "[(Intersection (Union ['a'] ['b']) ['c'])]"
    );
    assert_eq!(snap(b"(?[ (\\d) ])"), "[[\\d]]");
    assert_eq!(snap(b"(?[ (\\x61) ])"), "[['a']]");
    // Escapes and POSIX classes are operands.
    assert_eq!(snap(b"(?[ \\d ])"), "[\\d]");
    assert_eq!(
        snap(b"(?[ [:alpha:] ^ \\x41 ])"),
        "[(SymmetricDifference [[:Alpha:]] ['A'])]"
    );
    assert_eq!(
        snap(b"(?[ \\p{Lu} - \\x41 ])"),
        "[(Difference [\\p{Lu}] ['A'])]"
    );
    // Inside a nested [...] the contents are ordinary, but white space is
    // ignored.
    assert_eq!(snap(b"(?[ [^ a] ])"), "[[^'a']]");
    assert_eq!(snap(b"(?[ [a-c] ])"), "[['a'-'c']]");
    assert_eq!(snap(b"(?[ [] a] ])"), "[[']' 'a']]");
    assert_eq!(snap(b"(?[ [\\Qa\\E] ])"), "[['a']]");
    // An empty \Q\E is allowed.
    assert_eq!(snap(b"(?[ \\Q\\E[a] ])"), "[['a']]");
    // Quantifiable.
    assert_eq!(snap(b"(?[[a]])+"), "(repeat {1,} [['a']])");
}

#[test]
fn class_spans() {
    let ast = ast_with(b"x[ab]+", 0, 0);
    let root = ast.root_node().unwrap();
    let NodeKind::Concat(items) = &root.kind else {
        panic!("{root:?}")
    };
    let NodeKind::Repeat(r) = &ast.get(items[1]).unwrap().kind else {
        panic!()
    };
    assert_eq!(ast.get(r.child).unwrap().span, Span::new(1, 5));

    // The outer class of (?[...]) spans from the "(" to the ")". Operand
    // and operator nodes span their operands.
    let ast = ast_with(b"(?[ [a] + [bc] ])", 0, 0);
    let root = ast.root_node().unwrap();
    assert_eq!(root.span, Span::new(0, 17));
    let NodeKind::Class(class) = &root.kind else {
        panic!("{root:?}")
    };
    let cg_pcre2_syntax::ast::ClassItem::Nested(op) = class.items[0] else {
        panic!()
    };
    let op = ast.get(op).unwrap();
    assert_eq!(op.span, Span::new(4, 14));
    let NodeKind::ClassSetOp(set) = &op.kind else {
        panic!()
    };
    assert_eq!(set.op, ClassOperator::Union);
    assert_eq!(ast.get(set.operands[0]).unwrap().span, Span::new(4, 7));
    assert_eq!(ast.get(set.operands[1]).unwrap().span, Span::new(10, 14));

    let ast = ast_with(b"[ab&&c]", ALT, 0);
    let root = ast.root_node().unwrap();
    assert_eq!(root.span, Span::new(0, 7));
    let NodeKind::Class(class) = &root.kind else {
        panic!()
    };
    let cg_pcre2_syntax::ast::ClassItem::Nested(op) = class.items[0] else {
        panic!()
    };
    let NodeKind::ClassSetOp(set) = &ast.get(op).unwrap().kind else {
        panic!()
    };
    assert_eq!(ast.get(set.operands[0]).unwrap().span, Span::new(1, 3));
    assert_eq!(ast.get(set.operands[1]).unwrap().span, Span::new(5, 6));
}

// ---- Errors ----

#[test]
fn missing_bracket() {
    // testoutput2:139
    assert_eq!(err(b"[abcd"), (ERROR_MISSING_SQUARE_BRACKET, 5));
    // testoutput2:400
    assert_eq!(err(b"a[]b"), (ERROR_MISSING_SQUARE_BRACKET, 4));
    // At the end of the pattern, wherever the class stops.
    assert_eq!(err(b"["), (ERROR_MISSING_SQUARE_BRACKET, 1));
    assert_eq!(err(b"[^"), (ERROR_MISSING_SQUARE_BRACKET, 2));
    assert_eq!(err(b"[a-"), (ERROR_MISSING_SQUARE_BRACKET, 3));
    assert_eq!(err(b"[\\Qabc"), (ERROR_MISSING_SQUARE_BRACKET, 6));
    assert_eq!(err(b"[[:alpha:"), (ERROR_MISSING_SQUARE_BRACKET, 9));
    assert_eq!(err(b"(?["), (ERROR_MISSING_SQUARE_BRACKET, 3));
    assert_eq!(err(b"(?[ [a]"), (ERROR_MISSING_SQUARE_BRACKET, 7));
    // Upstream sets "missing )" here and then overwrites it.
    assert_eq!(err(b"(?[ ( [a]"), (ERROR_MISSING_SQUARE_BRACKET, 9));
    // testoutput10:721
    assert_eq!(
        err_with("^[\\QĀ\\E-\\QŐ\\E".as_bytes(), opt::UTF, 0),
        (ERROR_MISSING_SQUARE_BRACKET, 15)
    );
    // A backslash at the end.
    assert_eq!(err(b"[\\"), (ERROR_END_BACKSLASH, 2));
    assert_eq!(
        err_with(b"[a\\", 0, xopt::BAD_ESCAPE_IS_LITERAL),
        (ERROR_MISSING_SQUARE_BRACKET, 3)
    );
}

#[test]
fn escapes_invalid_in_class() {
    // testoutput2:143, 147, 151
    assert_eq!(err(b"[\\B]"), (ERROR_ESCAPE_INVALID_IN_CLASS, 3));
    assert_eq!(err(b"[\\R]"), (ERROR_ESCAPE_INVALID_IN_CLASS, 3));
    assert_eq!(err(b"[\\X]"), (ERROR_ESCAPE_INVALID_IN_CLASS, 3));
    for p in [b"[\\A]", b"[\\z]", b"[\\Z]", b"[\\G]", b"[\\K]", b"[\\C]"] {
        assert_eq!(err(p), (ERROR_ESCAPE_INVALID_IN_CLASS, 3));
    }
    // testoutput2:3391, 11831, 11836
    assert_eq!(err(b"[\\N]"), (ERROR_BACKSLASH_N_IN_CLASS, 3));
    assert_eq!(err(b"a[\\NB]c"), (ERROR_BACKSLASH_N_IN_CLASS, 4));
    assert_eq!(err(b"a[B-\\Nc]"), (ERROR_BACKSLASH_N_IN_CLASS, 6));
    // testoutput2:3395, 3399
    assert_eq!(err(b"[\\N{4}]"), (ERROR_UNSUPPORTED_ESCAPE_SEQUENCE, 4));
    assert_eq!(err(b"[\\N{name}]"), (ERROR_UNSUPPORTED_ESCAPE_SEQUENCE, 4));
    assert_eq!(err(b"[\\N{U+41}]"), (ERROR_SUPPORTED_ONLY_IN_UNICODE, 9));
    // testoutput2:21852
    assert_eq!(err(b"[ \\j ]"), (ERROR_UNKNOWN_ESCAPE, 4));
    // Escape errors keep their own codes.
    assert_eq!(err(b"[\\x{100}]"), (ERROR_CODE_POINT_TOO_BIG, 7));
    assert_eq!(err(b"[a-\\x{100}]"), (ERROR_CODE_POINT_TOO_BIG, 9));
    assert_eq!(err(b"[\\400]"), (ERROR_OCTAL_BYTE_TOO_BIG, 5));
    assert_eq!(
        err_with(b"[\\x{d800}]", opt::UTF, 0),
        (ERROR_UNICODE_DISALLOWED_CODE_POINT, 8)
    );
}

#[test]
fn range_errors() {
    // testoutput2:155, 856, 2288
    assert_eq!(err(b"[z-a]"), (ERROR_CLASS_RANGE_ORDER, 4));
    assert_eq!(err(b"a[b-a]"), (ERROR_CLASS_RANGE_ORDER, 5));
    assert_eq!(err(b"[\\200-\\110]"), (ERROR_CLASS_RANGE_ORDER, 10));
    assert_eq!(err(b"[\\x{7a}-\\x{61}]"), (ERROR_CLASS_RANGE_ORDER, 14));
    // testoutput2:13674, 13678, 13682
    assert_eq!(err(b"[a-[:digit:]]+"), (ERROR_CLASS_INVALID_RANGE, 12));
    assert_eq!(err(b"[A-[:digit:]]+"), (ERROR_CLASS_INVALID_RANGE, 12));
    assert_eq!(err(b"[a-[.xxx.]]+"), (ERROR_CLASS_INVALID_RANGE, 10));
    // A class item cannot end a range...
    assert_eq!(err(b"[a-\\d]"), (ERROR_CLASS_INVALID_RANGE, 5));
    assert_eq!(err(b"[a-\\pL]"), (ERROR_CLASS_INVALID_RANGE, 6));
    // ...or start one: the offset is after the hyphen.
    assert_eq!(err(b"[\\d-z]"), (ERROR_CLASS_INVALID_RANGE, 4));
    assert_eq!(err(b"[\\d-\\d]"), (ERROR_CLASS_INVALID_RANGE, 4));
    assert_eq!(err(b"[\\pL-a]"), (ERROR_CLASS_INVALID_RANGE, 5));
    assert_eq!(err(b"[[:digit:]-z]"), (ERROR_CLASS_INVALID_RANGE, 11));
}

#[test]
fn posix_errors() {
    // testoutput2:3351, 3343
    assert_eq!(err(b"[:x:]"), (ERROR_POSIX_CLASS_NOT_IN_CLASS, 5));
    assert_eq!(err(b"[.x.]"), (ERROR_POSIX_NO_SUPPORT_COLLATING, 5));
    assert_eq!(err(b"[=a=]"), (ERROR_POSIX_NO_SUPPORT_COLLATING, 5));
    assert_eq!(err(b"[:^alpha:]"), (ERROR_POSIX_CLASS_NOT_IN_CLASS, 10));
    // testoutput2:2237, 2241
    assert_eq!(err(b"[[.ch.]]"), (ERROR_POSIX_NO_SUPPORT_COLLATING, 7));
    assert_eq!(err(b"[[=ch=]]"), (ERROR_POSIX_NO_SUPPORT_COLLATING, 7));
    // testoutput2:2245, 9044, 9048
    assert_eq!(err(b"[[:rhubarb:]]"), (ERROR_UNKNOWN_POSIX_CLASS, 12));
    assert_eq!(err(b"[[:foo:]]"), (ERROR_UNKNOWN_POSIX_CLASS, 8));
    assert_eq!(err(b"[[:1234:]]"), (ERROR_UNKNOWN_POSIX_CLASS, 9));
    assert_eq!(err(b"[[:^foo:]]"), (ERROR_UNKNOWN_POSIX_CLASS, 9));
    assert_eq!(err(b"[[:ALPHA:]]"), (ERROR_UNKNOWN_POSIX_CLASS, 10));
    // The word-boundary forms only stand alone.
    assert_eq!(err(b"[[:<:]a]"), (ERROR_UNKNOWN_POSIX_CLASS, 6));
    assert_eq!(err(b"[a[:<:]]"), (ERROR_UNKNOWN_POSIX_CLASS, 7));
}

#[test]
fn property_errors() {
    let malformed = ERROR_MALFORMED_UNICODE_PROPERTY;
    assert_eq!(err(b"\\p"), (malformed, 2));
    assert_eq!(err(b"\\p{"), (malformed, 3));
    assert_eq!(err(b"\\p{L"), (malformed, 4));
    assert_eq!(err(b"[\\p]"), (malformed, 4));
    assert_eq!(err(b"[\\p{]"), (malformed, 5));
    assert_eq!(err(b"[\\p{L]"), (malformed, 6));
    assert_eq!(err(b"[\\p{L!}]"), (malformed, 6));
    assert_eq!(err(b"[\\p1]"), (malformed, 4));
    // testoutput5:5087
    assert_eq!(err(b"\\p{\\2b[:x\xc2igi:t:_"), (malformed, 10));
    // 49 significant characters are too many.
    let long = format!("\\p{{{}}}", "a".repeat(49));
    assert_eq!(err(long.as_bytes()), (malformed, 52));
    // Non-ASCII: the offset is after the whole character.
    assert_eq!(err_with("\\p{é}".as_bytes(), opt::UTF, 0), (malformed, 5));
    assert_eq!(err_with("\\pé".as_bytes(), opt::UTF, 0), (malformed, 4));

    // An unknown name, after the item. testoutput5:838
    let unknown = ERROR_UNKNOWN_UNICODE_PROPERTY;
    assert_eq!(err(b"[\\p{InvalidOrBadProperty}]"), (unknown, 25));
    assert_eq!(err(b"\\p{Foo}"), (unknown, 7));
    assert_eq!(err(b"\\p{^}"), (unknown, 5));
    assert_eq!(err(b"(?[ \\pL - \\p{Foo} ])"), (unknown, 17));
    // Inside a class, PCRE2_EXTRA_BAD_ESCAPE_IS_LITERAL does not apply.
    assert_eq!(
        err_with(b"[\\p{Foo}]", 0, xopt::BAD_ESCAPE_IS_LITERAL),
        (unknown, 8)
    );
}

#[test]
fn alt_extended_class_errors() {
    let e = |p: &[u8]| err_with(p, ALT, 0);
    // testoutput2:21671, 21675, 21679
    assert_eq!(e(b"[a---b]"), (ERROR_ECLASS_INVALID_OPERATOR, 5));
    assert_eq!(e(b"[a----b]"), (ERROR_ECLASS_INVALID_OPERATOR, 6));
    assert_eq!(e(b"[a&&&b]"), (ERROR_ECLASS_INVALID_OPERATOR, 5));
    // testoutput2:21659, 21663, 21667
    assert_eq!(e(b"[--a]"), (ERROR_ECLASS_UNEXPECTED_OPERATOR, 3));
    assert_eq!(e(b"[^--a]"), (ERROR_ECLASS_UNEXPECTED_OPERATOR, 4));
    assert_eq!(e(b"[--]"), (ERROR_ECLASS_UNEXPECTED_OPERATOR, 3));
    // testoutput2:21655
    assert_eq!(e(b"[a--]"), (ERROR_ECLASS_EXPECTED_OPERAND, 5));
    assert_eq!(e(b"[a&&]"), (ERROR_ECLASS_EXPECTED_OPERAND, 5));
    // testoutput2:21707, 21711, 21715
    assert_eq!(e(b"[a||b&&c]"), (ERROR_ECLASS_MIXED_OPERATORS, 7));
    assert_eq!(e(b"[a||b~~c]"), (ERROR_ECLASS_MIXED_OPERATORS, 7));
    assert_eq!(e(b"[a~~b&&c]"), (ERROR_ECLASS_MIXED_OPERATORS, 7));
    // Mixing is checked per level.
    assert_eq!(e(b"[a&&[b&&c]--d]"), (ERROR_ECLASS_MIXED_OPERATORS, 12));
    // testoutput2:20836, 21647, 21651
    assert_eq!(e(b"[a[B]"), (ERROR_ECLASS_HINT_SQUARE_BRACKET, 5));
    assert_eq!(e(b"[a--[a]"), (ERROR_ECLASS_HINT_SQUARE_BRACKET, 7));
    assert_eq!(e(b"[a--[a]--"), (ERROR_ECLASS_HINT_SQUARE_BRACKET, 9));
    // The hint is only for one level of nesting.
    assert_eq!(e(b"[[[a]]"), (ERROR_MISSING_SQUARE_BRACKET, 6));
}

#[test]
fn perl_extended_class_errors() {
    // testoutput2:21969, 21973, 21977
    assert_eq!(
        err(b"(?[ \\n \\t ])"),
        (ERROR_PERL_ECLASS_UNEXPECTED_EXPR, 9)
    );
    assert_eq!(
        err(b"(?[ \\d \\t ])"),
        (ERROR_PERL_ECLASS_UNEXPECTED_EXPR, 9)
    );
    assert_eq!(
        err(b"(?[ [\\n] \\t ])"),
        (ERROR_PERL_ECLASS_UNEXPECTED_EXPR, 11)
    );
    // No implicit union, whatever the operands.
    assert_eq!(
        err(b"(?[ [a] [b] ])"),
        (ERROR_PERL_ECLASS_UNEXPECTED_EXPR, 9)
    );
    assert_eq!(
        err(b"(?[ [a] \\d ])"),
        (ERROR_PERL_ECLASS_UNEXPECTED_EXPR, 10)
    );
    assert_eq!(
        err(b"(?[ [a] [:alpha:] ])"),
        (ERROR_PERL_ECLASS_UNEXPECTED_EXPR, 17)
    );
    assert_eq!(
        err(b"(?[ [a] ( [b] ) ])"),
        (ERROR_PERL_ECLASS_UNEXPECTED_EXPR, 9)
    );
    assert_eq!(
        err(b"(?[ [a] ! [b] ])"),
        (ERROR_PERL_ECLASS_UNEXPECTED_EXPR, 9)
    );
    // Operators need operands.
    assert_eq!(err(b"(?[ + [a] ])"), (ERROR_ECLASS_UNEXPECTED_OPERATOR, 5));
    assert_eq!(err(b"(?[ [a] + ])"), (ERROR_ECLASS_EXPECTED_OPERAND, 11));
    assert_eq!(err(b"(?[ [a] ^ ])"), (ERROR_ECLASS_EXPECTED_OPERAND, 11));
    assert_eq!(err(b"(?[ ! ])"), (ERROR_ECLASS_EXPECTED_OPERAND, 7));
    // testoutput2:21897, 21905, 21925, 21937, 21953, 21957
    assert_eq!(err(b"(?[])"), (ERROR_PERL_ECLASS_EMPTY_EXPR, 4));
    assert_eq!(err(b"(?[]"), (ERROR_PERL_ECLASS_EMPTY_EXPR, 4));
    assert_eq!(err(b"(?[("), (ERROR_MISSING_CLOSING_PARENTHESIS, 4));
    assert_eq!(err(b"(?[ \\n + () ])"), (ERROR_PERL_ECLASS_EMPTY_EXPR, 11));
    assert_eq!(err(b"(?[(])"), (ERROR_MISSING_CLOSING_PARENTHESIS, 4));
    assert_eq!(err(b"(?[(\\n])"), (ERROR_MISSING_CLOSING_PARENTHESIS, 6));
    assert_eq!(err(b"(?[ ])"), (ERROR_PERL_ECLASS_EMPTY_EXPR, 5));
    // testoutput2:21913, 21917, 21921
    assert_eq!(err(b"(?[\\n]"), (ERROR_PERL_ECLASS_MISSING_CLOSE, 6));
    assert_eq!(err(b"(?[\\n]z)"), (ERROR_PERL_ECLASS_MISSING_CLOSE, 6));
    assert_eq!(err(b"(?[\\n] )"), (ERROR_PERL_ECLASS_MISSING_CLOSE, 6));
    // testoutput2:21941, 21945, 21949
    assert_eq!(err(b"(?[1])"), (ERROR_PERL_ECLASS_UNEXPECTED_CHAR, 4));
    assert_eq!(err(b"(?[a])"), (ERROR_PERL_ECLASS_UNEXPECTED_CHAR, 4));
    assert_eq!(err(b"(?[a-c])"), (ERROR_PERL_ECLASS_UNEXPECTED_CHAR, 4));
    // A non-empty \Q..\E is not allowed at the expression level.
    assert_eq!(
        err(b"(?[ \\Qa\\E ])"),
        (ERROR_PERL_ECLASS_UNEXPECTED_CHAR, 7)
    );
    // testoutput2:21961: ")" without "(".
    assert_eq!(err(b"(?[\\n)])"), (ERROR_UNMATCHED_CLOSING_PARENTHESIS, 6));
    assert_eq!(
        err(b"(?[ [a] ) ])"),
        (ERROR_UNMATCHED_CLOSING_PARENTHESIS, 9)
    );
    // "]" inside "(": the offset is at the "]".
    assert_eq!(
        err(b"(?[ ( [a] ])"),
        (ERROR_MISSING_CLOSING_PARENTHESIS, 10)
    );
    // No empty classes, even with PCRE2_ALLOW_EMPTY_CLASS: "]" first is a
    // literal, so these run on.
    assert_eq!(err(b"(?[ [] ])"), (ERROR_UNMATCHED_CLOSING_PARENTHESIS, 9));
    assert_eq!(
        err_with(b"(?[ [] ])", EMPTY, 0),
        (ERROR_UNMATCHED_CLOSING_PARENTHESIS, 9)
    );
    assert_eq!(
        err(b"(?[ [^] ])"),
        (ERROR_UNMATCHED_CLOSING_PARENTHESIS, 10)
    );
    // testoutput2:21860, 21879: escapes are never literal here.
    assert_eq!(err(b"(?[ \\j ])"), (ERROR_UNKNOWN_ESCAPE, 6));
    assert_eq!(
        err_with(b"(?[ \\j ])", 0, xopt::BAD_ESCAPE_IS_LITERAL),
        (ERROR_UNKNOWN_ESCAPE, 6)
    );
}

// ---- Nesting limits (negative) ----

#[test]
fn nesting_is_bounded_without_recursion() {
    // 15 levels are allowed; the 16th "[" or "(" is the error, at itself.
    let ok = format!("{}a{}", "[".repeat(15), "]".repeat(15));
    let ast = ast_with(ok.as_bytes(), ALT, 0);
    assert_eq!(ast.nodes.len(), 15);
    let deep = format!("{}a{}", "[".repeat(16), "]".repeat(16));
    assert_eq!(
        err_with(deep.as_bytes(), ALT, 0),
        (ERROR_ECLASS_NEST_TOO_DEEP, 15)
    );

    // 10,000 deep: the error, at the first level too deep, and no
    // recursion (this would overflow the test thread's stack otherwise).
    let deep = "[".repeat(10_000);
    assert_eq!(
        err_with(deep.as_bytes(), ALT, 0),
        (ERROR_ECLASS_NEST_TOO_DEEP, 15)
    );
    let deep = format!("(?[{}", "(".repeat(10_000));
    assert_eq!(err(deep.as_bytes()), (ERROR_ECLASS_NEST_TOO_DEEP, 17));
    // In (?[...]) a "[" inside a "[" is a literal, so "(?[[[[..." is one
    // unterminated class, as upstream reports.
    let deep = format!("(?[{}", "[".repeat(10_000));
    assert_eq!(err(deep.as_bytes()), (ERROR_MISSING_SQUARE_BRACKET, 10_003));

    // The limit counts open levels, not brackets in the pattern.
    let mut p = String::from("(?[");
    for _ in 0..14 {
        p.push_str(" [a] & (");
    }
    p.push_str(" [a] + ( [b] ");
    assert_eq!(err(p.as_bytes()), (ERROR_ECLASS_NEST_TOO_DEEP, 116));
}

#[test]
fn long_expressions_do_not_recurse() {
    // 10,000 operands make one n-ary node, and 10,000 "!"s a chain of Not
    // nodes; both are built, printed and dropped without recursion.
    let mut p = String::from("(?[ [a]");
    for _ in 0..10_000 {
        p.push_str(" + [a]");
    }
    p.push_str(" ])");
    let ast = ast_with(p.as_bytes(), 0, 0);
    assert_eq!(ast.nodes.len(), 10_003);
    let p = format!("(?[ {}[a] ])", "!".repeat(10_000));
    let ast = ast_with(p.as_bytes(), 0, 0);
    assert_eq!(ast.nodes.len(), 10_002);
    let nots = ast
        .nodes
        .iter()
        .filter(|n| matches!(&n.kind, NodeKind::ClassSetOp(op) if op.op == ClassOperator::Not));
    assert_eq!(nots.count(), 10_000);
    assert!(ast.to_string().starts_with('['));
    drop(ast);
}

#[test]
fn posix_lookahead_is_linear() {
    // CVE-2015-8391's class (PW1): a POSIX-class look-ahead that rescans
    // the rest of the pattern from every opener makes compile time
    // quadratic, about 10^10 steps for these. Each scan stops at the next
    // `[` and the same terminator, so they take milliseconds; the bound
    // leaves room for a slow debug build.
    use std::time::{Duration, Instant};
    let patterns = [
        // `[:` openers inside one class, none closed.
        format!("[{}", "[:".repeat(200_000)),
        // Every terminator, interleaved.
        format!("[{}", "[:[.[=".repeat(100_000)),
        // `[[:` nesting, with escaped `]`s the scan steps over.
        format!("[{}", "[[:\\]".repeat(100_000)),
    ];
    for p in &patterns {
        for o in [0, ALT] {
            let start = Instant::now();
            // No `]` closes the class: the parse fails (err_with checks).
            err_with(p.as_bytes(), o, 0);
            let took = start.elapsed();
            assert!(
                took < Duration::from_secs(10),
                "{} bytes, options {o:#x}: {took:?}",
                p.len()
            );
        }
    }
}
