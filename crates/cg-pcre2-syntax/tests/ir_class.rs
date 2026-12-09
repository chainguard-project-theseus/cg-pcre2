//! IR classes, Unicode properties and case folding (issue #24).
//!
//! Each expectation was checked against PCRE2 10.49's `pcre2test` (the
//! subject either matches the one-character pattern or not); the
//! upstream `testdata` file is cited where it has the case.
#![allow(clippy::unwrap_used, clippy::panic)]

use cg_pcre2_syntax::ast::{Ast, Class, ClassItem, Node, NodeId, NodeKind, OptionBits, Span};
use cg_pcre2_syntax::codes::*;
use cg_pcre2_syntax::ir::{self, ClassSet, Ir, LowerOptions, PropItem, Property, lower};
use cg_pcre2_syntax::parse::{ParseError, ParseOptions, opt, parse, xopt};
use cg_pcre2_unicode::props::{CategoryGroup, GeneralCategory};

// ---- Helpers ----

fn lower_with(pattern: &str, o: u32, x: u32) -> Result<Ir, ParseError> {
    let options = ParseOptions {
        options: o,
        extra_options: x,
        ..ParseOptions::default()
    };
    let ast = parse(pattern.as_bytes(), &options)?;
    lower(&ast, &LowerOptions::new(pattern.as_bytes()))
}

fn ir_with(pattern: &str, o: u32, x: u32) -> Ir {
    lower_with(pattern, o, x).unwrap_or_else(|e| panic!("{pattern:?}: {e:?}"))
}

/// The root node of a one-item pattern.
fn root(pattern: &str, o: u32, x: u32) -> ir::NodeKind {
    let ir = ir_with(pattern, o, x);
    ir.root_node().unwrap().kind.clone()
}

/// The set of a one-class pattern.
fn set(pattern: &str, o: u32, x: u32) -> ClassSet {
    match root(pattern, o, x) {
        ir::NodeKind::Class(s) => *s,
        k => panic!("{pattern:?}: not a class: {k:?}"),
    }
}

/// Whether the one-character pattern matches `c`, whatever node it became.
fn matches(pattern: &str, o: u32, x: u32, c: u32) -> bool {
    match root(pattern, o, x) {
        ir::NodeKind::Literal(l) => l == c,
        ir::NodeKind::CaselessLiteral(l) => l.c == c || l.others.contains(&c),
        ir::NodeKind::Class(s) => s.contains(c),
        ir::NodeKind::Property(p) => p.contains(c),
        k => panic!("{pattern:?}: {k:?}"),
    }
}

/// The characters of `0..=max` the pattern matches, as ranges.
fn members(pattern: &str, o: u32, x: u32, max: u32) -> Vec<(u32, u32)> {
    let s = set(pattern, o, x);
    let mut out: Vec<(u32, u32)> = Vec::new();
    for c in 0..=max {
        if !s.contains(c) {
            continue;
        }
        match out.last_mut() {
            Some((_, hi)) if *hi + 1 == c => *hi = c,
            _ => out.push((c, c)),
        }
    }
    out
}

fn others(pattern: &str, o: u32, x: u32) -> Vec<u32> {
    match root(pattern, o, x) {
        ir::NodeKind::CaselessLiteral(l) => l.others.to_vec(),
        ir::NodeKind::Literal(_) => Vec::new(),
        k => panic!("{pattern:?}: {k:?}"),
    }
}

fn err(pattern: &str, o: u32, x: u32) -> (i32, usize) {
    match lower_with(pattern, o, x) {
        Ok(ir) => panic!("{pattern:?}: expected an error, got {ir}"),
        Err(e) => (e.code, e.offset),
    }
}

const UTF: u32 = opt::UTF;
const UCP: u32 = opt::UCP;
const I: u32 = opt::CASELESS;
const EXT: u32 = opt::ALT_EXTENDED_CLASS;

fn prop(prop: Property, negated: bool) -> PropItem {
    PropItem { prop, negated }
}

// ---- Acceptance ----

#[test]
fn extended_class_intersection() {
    // [a-z&&[^aeiou]]: the consonants.
    let consonants = [
        (0x62, 0x64),
        (0x66, 0x68),
        (0x6a, 0x6e),
        (0x70, 0x74),
        (0x76, 0x7a),
    ];
    assert_eq!(members("[a-z&&[^aeiou]]", EXT, 0, 0xff), consonants);
    assert_eq!(set("[a-z&&[^aeiou]]", EXT, 0).ranges, consonants);
    // The Perl form, and caseless: each operand folds before the operation.
    assert_eq!(members("(?[ [a-z] & ![aeiou] ])", 0, 0, 0xff), consonants);
    let s = set("[a-z&&[^aeiou]]", EXT | I, 0);
    assert!(s.contains(u32::from(b'B')) && !s.contains(u32::from(b'E')));
    assert!(!s.contains(u32::from(b'e')));
}

#[test]
fn extended_class_properties() {
    // [\p{Greek}--\p{Lu}]: Greek but not uppercase.
    let s = set(r"[\p{Greek}--\p{Lu}]", UTF | EXT, 0);
    assert!(s.contains(0x3b1)); // alpha
    assert!(!s.contains(0x391)); // ALPHA
    assert!(!s.contains(u32::from(b'a')));
    assert!(s.contains(0x1f00) && !s.contains(0x1f08));
    // Resolved to plain ranges: a few dozen, not one per character.
    assert!(s.props.is_empty() && !s.negated);
    assert!(s.ranges.len() < 100, "{}", s.ranges.len());
    // Every operator, against a direct per-character evaluation.
    let greek =
        |c| cg_pcre2_unicode::has_property(c, cg_pcre2_unicode::lookup_property(b"Greek").unwrap());
    let lu = |c| cg_pcre2_unicode::has_property(c, Property::Category(GeneralCategory::Lu));
    let cases: [(&str, &dyn Fn(u32) -> bool); 4] = [
        (r"[\p{Greek}&&\p{Lu}]", &|c| greek(c) && lu(c)),
        (r"[\p{Greek}--\p{Lu}]", &|c| greek(c) && !lu(c)),
        (r"[\p{Greek}~~\p{Lu}]", &|c| greek(c) != lu(c)),
        (r"[\p{Greek}\p{Lu}]", &|c| greek(c) || lu(c)),
    ];
    for (pattern, want) in cases {
        let s = set(pattern, UTF | EXT, 0);
        for c in (0..0x3000).chain(0x1_0000..0x1_0200).chain([0x10_ffff]) {
            assert_eq!(s.contains(c), want(c), "{pattern} {c:#x}");
        }
    }
}

#[test]
fn kelvin_sign_and_caseless_restrict() {
    // (?i)k in UTF mode matches U+212A KELVIN SIGN (testinput4/5).
    assert_eq!(others("(?i)k", UTF, 0), [0x4b, 0x212a]);
    assert_eq!(others("(?i)\\x{212a}", UTF, 0), [0x4b, 0x6b]);
    assert!(matches("[k]", UTF | I, 0, 0x212a));
    assert!(matches("[a-z]", UTF | I, 0, 0x212a));
    // ... but not under PCRE2_EXTRA_CASELESS_RESTRICT, or (?r).
    let r = xopt::CASELESS_RESTRICT;
    assert_eq!(others("(?i)k", UTF, r), [0x4b]);
    assert_eq!(others("(?i)\\x{212a}", UTF, r), []);
    assert!(!matches("[a-z]", UTF | I, r, 0x212a));
    assert!(matches("[a-z]", UTF | I, r, u32::from(b'K')));
    assert_eq!(others("(?ir)k", UTF, 0), [0x4b]);
    // Without UTF, the partners beyond 0xff do not exist.
    assert_eq!(others("(?i)k", UCP, 0), [0x4b]);
    assert_eq!(others("(?i)\\x{b5}", UCP, 0), []);
    assert_eq!(others("(?i)\\x{b5}", UTF, 0), [0x39c, 0x3bc]);
}

#[test]
fn turkish_casing() {
    let t = xopt::TURKISH_CASING;
    // (?i)i matches U+0130, not I; (?i)I matches U+0131, not i.
    assert_eq!(others("(?i)i", UTF, t), [0x130]);
    assert_eq!(others("(?i)I", UTF, t), [0x131]);
    assert_eq!(others("(?i)\\x{130}", UTF, t), [0x69]);
    assert_eq!(others("(?i)\\x{131}", UTF, t), [0x49]);
    assert!(matches("[i]", UTF | I, t, 0x130));
    assert!(!matches("[hij]", UTF | I, t, u32::from(b'I')));
    assert!(matches("[hij]", UTF | I, t, u32::from(b'H')));
    // Without Turkish casing: the Unicode pairs.
    assert_eq!(others("(?i)i", UTF, 0), [0x49]);
    assert_eq!(others("(?i)\\x{130}", UTF, 0), []);
    // The two options together are a parse error (206), but (?r) turns the
    // Turkish rule off.
    assert_eq!(others("(?ir)i", UTF, t), [0x49]);
    assert!(!matches("(?r)[i]", UTF | I, t, 0x130));
    // UCP without UTF: Turkish casing needs UTF (error 205).
    assert_eq!(others("(?i)i", UTF | UCP, t), [0x130]);
}

#[test]
fn posix_alpha_and_ucp() {
    // [[:alpha:]] is ASCII outside UCP mode; in UCP mode it is \p{L}.
    assert_eq!(
        set("[[:alpha:]]", 0, 0).ranges,
        [(0x41, 0x5a), (0x61, 0x7a)]
    );
    assert!(!matches("[[:alpha:]]", UTF, 0, 0xe9));
    let s = set("[[:alpha:]]", UCP, 0);
    assert_eq!(s.props, [prop(Property::Group(CategoryGroup::L), false)]);
    assert!(s.contains(0xe9) && !s.contains(0xd7));
    assert!(matches("[[:alpha:]]", UTF | UCP, 0, 0x3b1));
    assert!(matches("[[:^alpha:]]", UTF | UCP, 0, u32::from(b'1')));
    // PCRE2_EXTRA_ASCII_POSIX, and (?aP), keep it ASCII.
    assert!(!matches("[[:alpha:]]", UTF | UCP, xopt::ASCII_POSIX, 0xe9));
    assert!(!matches("(?aP)[[:alpha:]]", UTF | UCP, 0, 0xe9));
    // ASCII_DIGIT affects only [:digit:] and [:xdigit:].
    assert!(!matches("[[:digit:]]", UTF | UCP, xopt::ASCII_DIGIT, 0x661));
    assert!(matches("[[:digit:]]", UTF | UCP, 0, 0x661));
    assert!(matches("[[:alpha:]]", UTF | UCP, xopt::ASCII_DIGIT, 0xe9));
}

#[test]
fn posix_ucp_forms() {
    let graph = set("[[:graph:]]", UTF | UCP, 0);
    assert!(graph.contains(u32::from(b'a')) && graph.contains(0xad));
    assert!(!graph.contains(0x20) && !graph.contains(0x2066) && !graph.contains(0x180e));
    let print = set("[[:print:]]", UTF | UCP, 0);
    assert!(print.contains(0x20) && print.contains(0x180e) && !print.contains(0x2066));
    assert!(!print.contains(0x2028));
    let punct = set("[[:punct:]]", UTF | UCP, 0);
    assert!(punct.contains(u32::from(b'$')) && punct.contains(0x2010));
    assert!(!punct.contains(0x20ac)); // a symbol beyond ASCII
    let xdigit = set("[[:xdigit:]]", UTF | UCP, 0);
    assert!(xdigit.contains(0xff21) && !xdigit.contains(0xff27));
    assert!(matches("[[:blank:]]", UTF | UCP, 0, 0x3000));
    // A union that keeps a complemented POSIX set compact.
    let s = set("[[:graph:]a]", UTF | UCP, 0);
    assert!(s.negated && !s.props.is_empty());
    // One that must be resolved: the space is in Z.
    let s = set("[[:graph:] ]", UTF | UCP, 0);
    assert!(!s.negated && s.contains(0x20) && !s.contains(0x3000));
}

#[test]
fn caseless_posix_and_properties() {
    // Outside UCP mode, caseless [:upper:] and [:lower:] are [:alpha:].
    assert!(matches("[[:upper:]]", I, 0, u32::from(b'a')));
    assert!(matches("[[:lower:]]", I, 0, u32::from(b'A')));
    // In UCP mode they become \p{Lu} and \p{Ll}, which do not fold.
    assert!(!matches("[[:upper:]]", UCP | I, 0, u32::from(b'a')));
    // Caseless \p{Lu}, \p{Ll} and \p{Lt} are \p{L&}, in a class or not.
    assert_eq!(
        root(r"\p{Lu}", I, 0),
        ir::NodeKind::Property(prop(Property::LAmp, false))
    );
    assert_eq!(set(r"[\P{Ll}]", I, 0).props, [prop(Property::LAmp, true)]);
    assert_eq!(
        root(r"\p{Lu}", 0, 0),
        ir::NodeKind::Property(prop(Property::Category(GeneralCategory::Lu), false))
    );
    // Types and properties do not fold: (?i)[\W] does not match k in UTF
    // mode, though U+212A is in \W.
    assert!(!matches(r"[\W]", UTF | I, 0, u32::from(b'k')));
    assert!(matches(r"[\W]", UTF | I, 0, 0x212a));
}

#[test]
fn types_by_mode() {
    let nd = prop(Property::Category(GeneralCategory::Nd), false);
    assert_eq!(set(r"\d", UCP, 0).props, [nd]);
    assert_eq!(
        set(r"[\D]", UTF | UCP, 0).props,
        [PropItem {
            negated: true,
            ..nd
        }]
    );
    assert_eq!(set(r"\s", UCP, 0).props, [prop(Property::Xsp, false)]);
    assert_eq!(set(r"\w", UCP, 0).props, [prop(Property::Xwd, false)]);
    assert_eq!(set(r"\d", UCP, xopt::ASCII_BSD).ranges, [(0x30, 0x39)]);
    assert_eq!(set(r"(?aD)\d", UCP, 0).ranges, [(0x30, 0x39)]);
    assert!(
        set(r"(?aD)\w", UCP, 0)
            .props
            .contains(&prop(Property::Xwd, false))
    );
    assert!(set(r"(?a)\s", UCP, 0).props.is_empty());
    // Without UCP, \w is ASCII even in UTF mode, and \W holds the rest.
    assert!(!matches(r"\w", UTF, 0, 0xe9));
    assert!(matches(r"[\W]", UTF, 0, 0x10_ffff));
    // [[:<:]] uses the UCP \w.
    let ir = ir_with("[[:<:]]", UCP, 0);
    assert!(ir.nodes.iter().any(|n| matches!(&n.kind,
        ir::NodeKind::Class(s) if s.props == [prop(Property::Xwd, false)])));
}

#[test]
fn non_utf_limits() {
    // [^\x{100}] without UTF is upstream's error 134 at offset 8, from the
    // parser (testoutput2); [\x{100}] likewise at 7.
    assert_eq!(err(r"[^\x{100}]", 0, 0), (ERROR_CODE_POINT_TOO_BIG, 8));
    assert_eq!(err(r"[\x{100}]", 0, 0), (ERROR_CODE_POINT_TOO_BIG, 7));
    // Sets are limited to 0..=0xff without UTF.
    assert_eq!(set(r"[\D]", 0, 0).ranges, [(0, 0x2f), (0x3a, 0xff)]);
    assert_eq!(set(r"[^\x{ff}]", 0, 0).ranges, [(0xff, 0xff)]);
    assert_eq!(
        set(r"[\x00-\xff--[a]]", EXT, 0).ranges,
        [(0, 0x60), (0x62, 0xff)]
    );
    // In UTF mode [^\x{100}] is a one-range complement.
    let s = set(r"[^\x{100}]", UTF, 0);
    assert_eq!(
        (s.ranges.as_slice(), s.negated),
        (&[(0x100, 0x100)][..], true)
    );
}

// ---- Negative and compactness ----

#[test]
fn unknown_property_offsets() {
    // The parser rejects an unknown name where upstream does (offset after
    // the name).
    assert_eq!(err(r"[\p{Xx}]", 0, 0), (ERROR_UNKNOWN_UNICODE_PROPERTY, 7));
    assert_eq!(
        err(r"a\p{Bogus}", 0, 0),
        (ERROR_UNKNOWN_UNICODE_PROPERTY, 10)
    );
    assert_eq!(
        err(r"[[a]--\p{gc=L}]", EXT, 0),
        (ERROR_UNKNOWN_UNICODE_PROPERTY, 14)
    );
    // An AST built by hand with an unknown name: lowering refuses it at the
    // start of the outermost class, nested or not.
    let bogus = ClassItem::Property(cg_pcre2_syntax::ast::Property {
        negated: false,
        name: b"Bogus".as_slice().into(),
    });
    let ast = hand(vec![
        node(
            NodeKind::Class(Class {
                negated: false,
                items: vec![bogus],
            }),
            3,
            12,
        ),
        node(
            NodeKind::Class(Class {
                negated: true,
                items: vec![ClassItem::Literal(0x61), ClassItem::Nested(NodeId::new(0))],
            }),
            1,
            14,
        ),
    ]);
    assert_eq!(
        hand_err(&ast, b"x[^a[\\p{Bogus}]]"),
        (ERROR_UNKNOWN_UNICODE_PROPERTY, 1)
    );
}

#[test]
fn malformed_ast_is_refused() {
    // A nested class that is not before its parent, or is shared, is an
    // internal error, never a loop.
    let lit = ClassItem::Literal(0x61);
    let forward = hand(vec![node(
        NodeKind::Class(Class {
            negated: false,
            items: vec![lit.clone(), ClassItem::Nested(NodeId::new(0))],
        }),
        0,
        5,
    )]);
    assert_eq!(hand_err(&forward, b"[a[]]").0, ERROR_INTERNAL_BAD_CODE);
    let shared = hand(vec![
        node(
            NodeKind::Class(Class {
                negated: false,
                items: vec![lit.clone()],
            }),
            1,
            4,
        ),
        node(
            NodeKind::Class(Class {
                negated: false,
                items: vec![
                    ClassItem::Nested(NodeId::new(0)),
                    ClassItem::Nested(NodeId::new(0)),
                ],
            }),
            0,
            9,
        ),
    ]);
    assert_eq!(hand_err(&shared, b"[[a][a]]").0, ERROR_INTERNAL_BAD_CODE);
    let not = hand(vec![
        node(
            NodeKind::Class(Class {
                negated: false,
                items: vec![lit],
            }),
            1,
            4,
        ),
        node(
            NodeKind::ClassSetOp(cg_pcre2_syntax::ast::ClassSetOp {
                op: cg_pcre2_syntax::ast::ClassOperator::Not,
                operands: vec![NodeId::new(0), NodeId::new(0)],
            }),
            0,
            5,
        ),
    ]);
    assert_eq!(hand_err(&not, b"[![a]]").0, ERROR_INTERNAL_BAD_CODE);
}

#[test]
fn huge_sets_stay_compact() {
    // Complements and full ranges take a handful of ranges, caseless or
    // not: nothing is expanded per character.
    let cases = [
        (r"[^\x{100}]", UTF | I),
        (r"[\x{0}-\x{10ffff}]", UTF | I),
        // K, S, k and s join: the partners of U+212A and U+017F.
        (r"[^\x{80}-\x{10ffff}]", UTF | I),
        (r"[\x{100}-\x{10ffff}--[\x{200}]]", UTF | EXT),
        (r"[^\D]", UTF),
        (r"[\H]", UTF),
        (r"[^\p{L}]", UTF),
        (r"[^[:^alpha:]]", UTF | UCP),
        (r"[^\x{100}-\x{10ffff}\P{L}]", UTF),
    ];
    for (pattern, o) in cases {
        let s = set(pattern, o, 0);
        assert!(
            s.ranges.len() <= 10 && s.props.len() <= 1,
            "{pattern}: {s:?}"
        );
    }
    // The caseless full range is still the full range.
    assert_eq!(
        set(r"[\x{0}-\x{10ffff}]", UTF | I, 0).ranges,
        [(0, 0x10_ffff)]
    );
    // A caseless huge range picks up exactly the partners.
    let s = set(r"[\x{100}-\x{10ffff}]", UTF | I, 0);
    for c in [0x4b, 0x6b, 0x53, 0x73, 0xb5, 0xff, 0xe5, 0xc5, 0xdf] {
        assert!(s.contains(c), "{c:#x}");
    }
    assert!(!s.contains(0x61) && !s.contains(0xe9));
}

// ---- Upstream details ----

#[test]
fn any_property_without_utf() {
    // Without UTF, upstream loses a positive \p{Any} when the rest of the
    // class is property tests ([\p{Any}\p{Nd}] is [\p{Nd}]), unless an
    // item sets bitmap bits.
    let nd = prop(Property::Category(GeneralCategory::Nd), false);
    let s = set(r"[\p{Any}\p{Nd}]", 0, 0);
    assert_eq!(
        (s.ranges.as_slice(), s.props.as_slice()),
        (&[][..], &[nd][..])
    );
    assert_eq!(
        members(r"[^\p{Any}\d]", UCP, 0, 0xff),
        [(0, 0x2f), (0x3a, 0xff)]
    );
    assert!(matches(r"[\p{Any}a\p{Nd}]", 0, 0, u32::from(b'b')));
    assert!(matches(r"[\p{Any}\d\p{Nd}]", 0, 0, u32::from(b'b')));
    assert!(matches(r"[\p{Any}\p{Nd}]", UTF, 0, u32::from(b'b')));
    assert!(matches(r"[\p{Any}]", 0, 0, u32::from(b'b')));
    // In an extended class it depends on whether any operand needs a
    // bitmap.
    assert!(!matches(
        r"[\p{Any}\p{Nd}&&\p{Lu}]",
        EXT,
        0,
        u32::from(b'A')
    ));
    assert!(matches(
        r"[[\p{Nd}\p{Any}]--[^\P{L}i]]",
        UCP | I | EXT,
        0,
        0
    ));
    assert!(!matches(r"(?[ [\p{Any}\p{Nd}] ])", 0, 0, u32::from(b'b')));
}

#[test]
fn facts_from_nested_classes() {
    let ir = ir_with(r"[a[\p{L}]]", EXT, 0);
    assert!(ir.facts.has_property_or_grapheme);
    let ir = ir_with(r"[[:alpha:]\d]", UCP, 0);
    assert!(!ir.facts.has_property_or_grapheme);
    let ir = ir_with(r"[\n-\x20]", 0, 0);
    assert!(ir.facts.has_cr_or_lf);
    let ir = ir_with(r"[\x00-\xff]", 0, 0);
    assert!(!ir.facts.has_cr_or_lf);
}

// ---- Hand-built ASTs ----

fn node(kind: NodeKind, start: usize, end: usize) -> Node {
    Node {
        kind,
        span: Span::new(start, end),
        options: OptionBits::default(),
    }
}

fn hand(nodes: Vec<Node>) -> Ast {
    let root = NodeId::new(nodes.len() - 1);
    Ast {
        nodes,
        root,
        options: OptionBits::default(),
        start_items: Vec::new(),
    }
}

fn hand_err(ast: &Ast, pattern: &[u8]) -> (i32, usize) {
    match lower(ast, &LowerOptions::new(pattern)) {
        Ok(ir) => panic!("expected an error, got {ir}"),
        Err(e) => (e.code, e.offset),
    }
}

// ---- Class shapes (#125) ----

/// The shape recorded for the root of a one-item pattern.
fn shape(pattern: &str, o: u32, x: u32) -> Option<ir::ClassShape> {
    let ir = ir_with(pattern, o, x);
    ir.class_shape(ir.root)
}

#[test]
fn class_shapes() {
    use ir::{CharType, ClassShape::*};
    let alt = opt::ALT_EXTENDED_CLASS;
    // The characters as written, before case folding.
    let pair = |a: u8, b: u8| {
        Some(Literals {
            first: u32::from(a),
            second: Some(u32::from(b)),
        })
    };
    assert_eq!(shape("[aA]", 0, 0), pair(b'a', b'A'));
    assert_eq!(shape("[Aa]", opt::CASELESS, 0), pair(b'A', b'a'));
    assert_eq!(
        shape("[^b]", 0, 0),
        Some(Literals {
            first: u32::from(b'b'),
            second: None
        })
    );
    // Not one negated or two positive literals.
    for p in ["[^ab]", "[aaA]", "[a-b]", "[ab-]", r"[\d]", "[[:alpha:]]"] {
        assert_eq!(shape(p, 0, 0), None, "{p}");
    }
    // Type escapes outside a class, whatever the mode.
    assert_eq!(shape(r"\d", 0, 0), Some(Type(CharType::Digit)));
    assert_eq!(shape(r"\S", opt::UTF, 0), Some(Type(CharType::NotSpace)));
    assert_eq!(shape(r"\H", opt::UCP, 0), Some(Type(CharType::NotHSpace)));
    assert_eq!(shape(r"\x{12}", 0, 0), None);
    // Extended classes: folded to a plain class, or kept.
    assert_eq!(shape(r"[\w&&[^a]]", alt, 0), Some(Folded));
    assert_eq!(shape(r"[\w&&[^a]]", alt | opt::UTF, 0), Some(Folded));
    assert_eq!(shape("[[a][A]]", alt, 0), Some(Folded));
    assert_eq!(shape(r"(?[ [a-z] & [k-q] ])", 0, 0), Some(Folded));
    let wide = r"[[a-z\x{100}-\x{200}]&&[k-\x{150}]]";
    assert_eq!(shape(wide, alt | opt::UTF, 0), Some(Eclass));
    // Negated: not-A or not-B, still two wide operands.
    let wide = r"[^[a-z\x{100}-\x{200}]&&[k-\x{150}]]";
    assert_eq!(shape(wide, alt | opt::UTF, 0), Some(Eclass));
    // A wide operand and one with no characters above 255 fold.
    let narrow = r"[[a-z\x{100}-\x{200}]&&[k-q]]";
    assert_eq!(shape(narrow, alt | opt::UTF, 0), Some(Folded));
    // One operand with property tests left after folding.
    assert_eq!(shape(r"[\p{Lu}&&[^a]]", alt | opt::UTF, 0), Some(Eclass));
    assert_eq!(shape(r"[\p{Lu}&&[a-z]]", alt | opt::UTF, 0), Some(Folded));
    assert_eq!(shape(r"[\p{Lu}[\p{Ll}]]", alt | opt::UTF, 0), Some(Eclass));
    // Without UTF in the 8-bit library, a negated leaf with a negated type
    // is an OP_CLASS (`[^\D]` is the digits), whose intersection with a
    // property leaf folds to a plain class; only a negated leaf of no
    // character is OP_ALLANY (#378).
    assert_eq!(shape(r"[^\P{Nd}[\D]]", alt, 0), Some(Folded));
    assert_eq!(shape(r"[^\S[^ \pN]]", alt, 0), Some(Folded));
    assert_eq!(shape(r"[^\pL[\d\W]]", alt | opt::CASELESS, 0), Some(Folded));
    assert_eq!(shape(r"[^\pN[\D]]", alt | opt::UTF, 0), Some(Folded));
    assert_eq!(shape(r"[\pN[\D]]", alt, 0), Some(Folded));
    assert_eq!(shape(r"[\pN[\d]]", alt, 0), Some(Eclass));
    // A plain class with property tests whose set lost them: upstream's
    // OP_XCLASS keeps the tests (no start bits, as an extended class's)
    // unless the other items hold every character from 256 up (#357,
    // #378).
    let ucp = opt::UTF | opt::UCP;
    assert_eq!(
        shape(r"[^[:graph:]\x{200}-\x{10ffff}]", ucp, 0),
        Some(Eclass)
    );
    assert_eq!(
        shape(r"[^[:graph:]\x{100}-\x{10ffff}]", ucp, 0),
        Some(Folded)
    );
    assert_eq!(shape(r"[[:graph:]]", ucp, 0), None);
    assert_eq!(shape(r"[^[:graph:]\x{200}-\x{10ffff}]", opt::UTF, 0), None);
    // Without UTF too.
    assert_eq!(shape(r"[[:xdigit:]]", opt::UCP, 0), Some(Eclass));
    assert_eq!(shape(r"[[:xdigit:]]", 0, 0), None);
    // One OP_XCLASS left: its XCL_NOT comes from the negations pushed
    // down to its leaf, and it has a bitmap when a leaf needs one (#323).
    let x = |negated, map| Some(FoldedXclass { negated, map });
    let utf = alt | opt::UTF;
    assert_eq!(shape(r"[^[^A\x{100}]]", utf, 0), x(false, true));
    assert_eq!(shape(r"[^[A\x{100}]]", utf, 0), x(true, true));
    assert_eq!(shape(r"[[^\x{100}]]", utf, 0), x(true, false));
    assert_eq!(shape(r"[^[^\x{100}]]", utf, 0), x(false, false));
    assert_eq!(
        shape(r"[[\x{100}]~~[\x00-\x{10ffff}]]", utf, 0),
        x(true, false)
    );
    assert_eq!(
        shape(r"[^[\x{100}]--[^\x{80}-\x{10ffff}]]", utf, 0),
        x(true, true)
    );
    // Case folding adds S and s to the leaf's characters below 256.
    assert_eq!(
        shape(r"[[^\x{17f}]]", utf | opt::CASELESS, 0),
        x(true, true)
    );
}

/// `[[:<:]]` stands for `\b(?=\w)`: its class is the type `\w`.
#[test]
fn posix_word_start_is_a_type() {
    let ir = ir_with("[[:<:]]", 0, 0);
    let word = ir
        .nodes
        .iter()
        .position(|n| matches!(n.kind, ir::NodeKind::Class(_)))
        .unwrap();
    assert_eq!(
        ir.class_shape(ir::NodeId::new(word)),
        Some(ir::ClassShape::Type(ir::CharType::Word))
    );
}

/// #1743: under UCP the lookaround of `[[:<:]]` and `[[:>:]]` tests the
/// Unicode word property whatever ASCII_BSW says, as libpcre2 10.49's
/// does; only the `\b` follows it. Without UCP it is the ASCII `\w`.
#[test]
fn posix_word_class_ignores_ascii_bsw_under_ucp() {
    let word_set = |pattern: &str, o: u32, x: u32| {
        let ir = ir_with(pattern, o, x);
        let set = ir
            .nodes
            .iter()
            .find_map(|n| match &n.kind {
                ir::NodeKind::Class(s) => Some((**s).clone()),
                _ => None,
            })
            .unwrap();
        let anchor = ir
            .nodes
            .iter()
            .find_map(|n| match n.kind {
                ir::NodeKind::Assertion(ir::Anchor::WordBoundary { negated: false }) => {
                    Some(n.options.extra & xopt::ASCII_BSW != 0)
                }
                _ => None,
            })
            .unwrap();
        (set, anchor)
    };
    let ucp = opt::UTF | opt::UCP;
    let unicode = set(r"\w", ucp, 0);
    let ascii = set(r"\w", 0, 0);
    for (pattern, x) in [
        ("(?a)[[:<:]]", 0),
        ("(?aW)[[:<:]]", 0),
        ("(?aW)[[:>:]]", 0),
        ("[[:<:]]", xopt::ASCII_BSW),
        ("[[:>:]]", xopt::ASCII_BSW),
    ] {
        let (s, bsw) = word_set(pattern, ucp, x);
        assert_eq!(s, unicode, "{pattern:?}");
        // The `\b` keeps ASCII_BSW.
        assert!(bsw, "{pattern:?}");
    }
    for (pattern, x) in [("(?a)[[:<:]]", 0), ("[[:>:]]", xopt::ASCII_BSW)] {
        assert_eq!(word_set(pattern, 0, x).0, ascii, "{pattern:?}");
    }
}
