//! Groups and references (issue #13): AST snapshots for every group form
//! beyond the core set and every reference syntax, and the syntax errors
//! they raise with upstream's code and offset.
//!
//! Expected errors cite the PCRE2 10.49 `testdata/testoutputN` line that
//! shows them (`Failed: error NNN at offset M`). Pairs without a citation
//! were checked against `pcre2test` from PCRE2 10.49.
//!
//! Unknown groups and names, and too many branches in a conditional group,
//! are compile-phase errors upstream (reported only once the whole pattern
//! parses), so the parser accepts them and the IR reports them (#15, #91).
#![allow(clippy::unwrap_used, clippy::panic)]

use cg_pcre2_syntax::ast::{
    Ast, Condition, GroupKind, LookDirection, NodeId, NodeKind, Reference, Span,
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

fn ast_with(pattern: &[u8], o: u32, x: u32) -> Ast {
    match parse(pattern, &options(o, x)) {
        Ok(ast) => ast,
        Err(e) => panic!("{:?}: unexpected {e:?}", String::from_utf8_lossy(pattern)),
    }
}

fn ast(pattern: &[u8]) -> Ast {
    ast_with(pattern, 0, 0)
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

/// The snapshot of the subtree at `id`.
fn subtree(ast: &Ast, id: NodeId) -> String {
    let mut sub = ast.clone();
    sub.root = id;
    sub.to_string()
}

/// The condition of the conditional group at the root of `ast`, with its
/// assertion (and callout) rendered.
fn condition(ast: &Ast) -> (Condition, String) {
    let Some(NodeKind::Group(g)) = ast.root_node().map(|n| &n.kind) else {
        panic!("not a group: {ast}");
    };
    let GroupKind::Conditional(c) = &g.kind else {
        panic!("not a conditional group: {ast}");
    };
    let text = match c {
        Condition::Assertion { callout, assertion } => {
            assert_eq!(*callout, None);
            subtree(ast, *assertion)
        }
        _ => String::new(),
    };
    (c.clone(), text)
}

// ---- Snapshots: groups ----

#[test]
fn atomic_groups() {
    assert_eq!(snap(b"(?>ab)"), "(atomic (cat 'a' 'b'))");
    assert_eq!(snap(b"(*atomic:a|b)"), "(atomic (alt 'a' 'b'))");
    assert_eq!(snap(b"(?>)"), "(atomic empty)");
    // Groups may be quantified.
    assert_eq!(snap(b"(?>a)+"), "(repeat {1,} (atomic 'a'))");
    assert_eq!(snap(b"(*atomic:a){2}"), "(repeat {2,2} (atomic 'a'))");
}

#[test]
fn branch_reset_groups() {
    assert_eq!(
        snap(b"(?|(a)|(b)(c))"),
        "(branch-reset (alt (capture 'a') (cat (capture 'b') (capture 'c'))))"
    );
    assert_eq!(snap(b"(?|a)*"), "(repeat {0,} (branch-reset 'a'))");
    // Captures restart in each branch and continue from the highest count
    // after the group: \2 is a backreference, \13 octal.
    assert_eq!(
        snap(b"(?|(a)|(b)(c))\\2\\13"),
        "(cat (branch-reset (alt (capture 'a') (cat (capture 'b') (capture 'c')))) \
         (backref 2) \\x{b})"
    );
    // Relative references count captures as upstream does.
    assert_eq!(
        snap(b"(?|(a)|(b))(?-1)"),
        "(cat (branch-reset (alt (capture 'a') (capture 'b'))) (recurse -1))"
    );
    assert_eq!(
        err(b"(?|(a)|(b))(?-2)"),
        (ERROR_BAD_SUBPATTERN_REFERENCE, 15)
    );
}

#[test]
fn symbolic_lookaround() {
    assert_eq!(
        snap(b"(?=a)(?!b)(?<=c)(?<!d)"),
        "(cat (lookahead 'a') (lookahead negative 'b') (lookbehind 'c') \
         (lookbehind negative 'd'))"
    );
    assert_eq!(
        snap(b"(?*a)(?<*b)"),
        "(cat (lookahead non-atomic 'a') (lookbehind non-atomic 'b'))"
    );
    assert_eq!(snap(b"(?=)"), "(lookahead empty)");
    assert_eq!(snap(b"(?=a)+"), "(repeat {1,} (lookahead 'a'))");
}

#[test]
fn alphabetic_lookaround() {
    assert_eq!(
        snap(b"(*pla:a)(*plb:b)(*nla:c)(*nlb:d)"),
        "(cat (lookahead 'a') (lookbehind 'b') (lookahead negative 'c') \
         (lookbehind negative 'd'))"
    );
    assert_eq!(
        snap(
            b"(*positive_lookahead:a)(*positive_lookbehind:b)\
              (*negative_lookahead:c)(*negative_lookbehind:d)"
        ),
        "(cat (lookahead 'a') (lookbehind 'b') (lookahead negative 'c') \
         (lookbehind negative 'd'))"
    );
    assert_eq!(
        snap(
            b"(*napla:a)(*naplb:b)(*non_atomic_positive_lookahead:c)\
              (*non_atomic_positive_lookbehind:d)"
        ),
        "(cat (lookahead non-atomic 'a') (lookbehind non-atomic 'b') \
         (lookahead non-atomic 'c') (lookbehind non-atomic 'd'))"
    );
    // The node kinds behind the printing.
    let a = ast(b"(*naplb:x)");
    let Some(NodeKind::Group(g)) = a.root_node().map(|n| &n.kind) else {
        panic!("{a}");
    };
    assert_eq!(
        g.kind,
        GroupKind::Lookaround {
            direction: LookDirection::Behind,
            negated: false,
            atomic: false
        }
    );
}

#[test]
fn scan_substring() {
    assert_eq!(
        snap(b"(a)(*scs:(1)x)"),
        "(cat (capture 'a') (scan-substring 1 'x'))"
    );
    assert_eq!(
        snap(b"(a)(*scan_substring:(1,-1,+1,<n>,'m')x)(b)"),
        "(cat (capture 'a') (scan-substring 1 -1 +1 <n> <m> 'x') (capture 'b'))"
    );
    // Unknown groups are the IR's to report.
    assert_eq!(snap(b"(*scs:(+1)a)"), "(scan-substring +1 'a')");
}

#[test]
fn script_runs() {
    assert_eq!(
        snap(b"(*sr:a)(*asr:b)(*script_run:c)(*atomic_script_run:d)"),
        "(cat (script-run 'a') (atomic-script-run 'b') (script-run 'c') \
         (atomic-script-run 'd'))"
    );
    assert_eq!(
        snap(b"(*sr:\\d+)?"),
        "(repeat {0,1} (script-run (repeat {1,} \\d)))"
    );
}

// ---- Snapshots: recursion and subroutine calls ----

#[test]
fn recursion_by_number() {
    assert_eq!(snap(b"(?R)"), "(recurse 0)");
    assert_eq!(snap(b"(?0)"), "(recurse 0)");
    assert_eq!(snap(b"(a)(?1)"), "(cat (capture 'a') (recurse 1))");
    // Relative numbers are kept as written.
    assert_eq!(snap(b"(a)(?-1)"), "(cat (capture 'a') (recurse -1))");
    assert_eq!(snap(b"(?+1)(a)"), "(cat (recurse +1) (capture 'a'))");
    assert_eq!(
        snap(b"(a)(?1)+"),
        "(cat (capture 'a') (repeat {1,} (recurse 1)))"
    );
    assert_eq!(snap(b"(?R)?"), "(repeat {0,1} (recurse 0))");
    // An unknown group is the IR's to report.
    assert_eq!(snap(b"(?2)"), "(recurse 2)");
}

#[test]
fn recursion_by_name() {
    assert_eq!(snap(b"(?&name)"), "(recurse <name>)");
    assert_eq!(snap(b"(?P>name)"), "(recurse <name>)");
    assert_eq!(snap(b"\\g<name>"), "(recurse <name>)");
    assert_eq!(snap(b"\\g'name'"), "(recurse <name>)");
    assert_eq!(snap(b"(?&n)*"), "(repeat {0,} (recurse <n>))");
}

#[test]
fn backslash_g_calls() {
    assert_eq!(snap(b"(a)\\g<1>"), "(cat (capture 'a') (recurse 1))");
    assert_eq!(snap(b"(a)\\g'1'"), "(cat (capture 'a') (recurse 1))");
    assert_eq!(snap(b"\\g<0>"), "(recurse 0)");
    assert_eq!(snap(b"\\g'0'"), "(recurse 0)");
    assert_eq!(snap(b"(a)\\g<-1>"), "(cat (capture 'a') (recurse -1))");
    assert_eq!(snap(b"\\g<+1>(a)"), "(cat (recurse +1) (capture 'a'))");
}

#[test]
fn recursion_return_lists() {
    // The 10.47 (?n(grouplist)) form.
    assert_eq!(
        snap(b"(a)(b)(?1(2))"),
        "(cat (capture 'a') (capture 'b') (recurse 1 returns 2))"
    );
    assert_eq!(
        snap(b"(a)(?1(1,-1,<n>,'m'))"),
        "(cat (capture 'a') (recurse 1 returns 1 -1 <n> <m>))"
    );
    assert_eq!(
        snap(b"()(?R(1))"),
        "(cat (capture empty) (recurse 0 returns 1))"
    );
    assert_eq!(snap(b"(?&n(1))"), "(recurse <n> returns 1)");
    assert_eq!(snap(b"(?P>n(1))"), "(recurse <n> returns 1)");
    assert_eq!(
        snap(b"(a)(?-1(+1))(b)"),
        "(cat (capture 'a') (recurse -1 returns +1) (capture 'b'))"
    );
}

// ---- Snapshots: backreferences ----

#[test]
fn numbered_backreferences() {
    // \1 to \9 are always backreferences, even before their group.
    assert_eq!(snap(b"(a)\\1"), "(cat (capture 'a') (backref 1))");
    assert_eq!(snap(b"\\1(a)"), "(cat (backref 1) (capture 'a'))");
    assert_eq!(snap(b"\\9"), "(backref 9)");
    // \8x and \9x are backreferences; \1x to \7x are octal while there are
    // fewer than that many captures.
    assert_eq!(snap(b"\\81"), "(backref 81)");
    assert_eq!(snap(b"\\12"), "\\x{a}");
    assert!(snap(b"((((((((((((a))))))))))))\\12").ends_with("(backref 12))"));
    assert_eq!(
        snap(b"(a)\\1*"),
        "(cat (capture 'a') (repeat {0,} (backref 1)))"
    );
}

#[test]
fn backslash_g_backreferences() {
    assert_eq!(snap(b"(a)\\g1"), "(cat (capture 'a') (backref 1))");
    assert_eq!(snap(b"(a)\\g{1}"), "(cat (capture 'a') (backref 1))");
    assert_eq!(snap(b"(a)\\g{ 1 }"), "(cat (capture 'a') (backref 1))");
    assert_eq!(snap(b"(a)\\g-1"), "(cat (capture 'a') (backref -1))");
    assert_eq!(snap(b"(a)\\g{-1}"), "(cat (capture 'a') (backref -1))");
    assert_eq!(snap(b"\\g{+1}(a)"), "(cat (backref +1) (capture 'a'))");
    assert_eq!(snap(b"\\g+1(a)"), "(cat (backref +1) (capture 'a'))");
    // \g{name} is \k{name}.
    assert_eq!(snap(b"\\g{name}"), "(backref <name>)");
    assert_eq!(snap(b"\\g{ name }"), "(backref <name>)");
    // Digits after the number are literals.
    assert_eq!(snap(b"(a)\\g1x"), "(cat (capture 'a') (backref 1) 'x')");
}

#[test]
fn named_backreferences() {
    for p in [
        &b"\\k<name>"[..],
        b"\\k'name'",
        b"\\k{name}",
        b"\\k{ name }",
        b"(?P=name)",
    ] {
        assert_eq!(
            snap(p),
            "(backref <name>)",
            "{}",
            String::from_utf8_lossy(p)
        );
    }
    assert_eq!(snap(b"(?P=n)?"), "(repeat {0,1} (backref <n>))");
    // The name keeps its offset.
    let a = ast(b"ab\\k{ xy }");
    let Some(NodeKind::Concat(items)) = a.root_node().map(|n| &n.kind) else {
        panic!("{a}");
    };
    let node = a.get(items[2]).unwrap();
    assert_eq!(node.span, Span::new(2, 10));
    let NodeKind::Backref(Reference::Name(name)) = &node.kind else {
        panic!("{a}");
    };
    assert_eq!(
        (&*name.text, name.offset),
        (&[u32::from(b'x'), u32::from(b'y')][..], 6)
    );
}

#[test]
fn unicode_names() {
    // In UTF mode names hold Unicode letters and digits.
    assert_eq!(
        snap_with(
            "(?<\u{e9}\u{e8}>a)\\k<\u{e9}\u{e8}>(?&\u{e9}\u{e8})".as_bytes(),
            opt::UTF,
            0
        ),
        "(cat (capture <\\x{c3}\\x{a9}\\x{c3}\\x{a8}> 'a') \
         (backref <\\x{c3}\\x{a9}\\x{c3}\\x{a8}>) \
         (recurse <\\x{c3}\\x{a9}\\x{c3}\\x{a8}>))"
    );
    // But do not start with a digit (U+0661 ARABIC-INDIC DIGIT ONE).
    // testoutput10:1646 /(?'٠ABC'...)/utf -> 144 at 5
    assert_eq!(
        err_with("\\k<\u{661}>".as_bytes(), opt::UTF, 0),
        (ERROR_INVALID_SUBPATTERN_NAME, 5)
    );
    assert_eq!(
        err_with("(?&\u{661})".as_bytes(), opt::UTF, 0),
        (ERROR_INVALID_SUBPATTERN_NAME, 5)
    );
    // testoutput10:1638 /(?(á/utf -> 142 at 5
    assert_eq!(
        err_with("(?(\u{e1}".as_bytes(), opt::UTF, 0),
        (ERROR_MISSING_NAME_TERMINATOR, 5)
    );
    // Outside UTF mode the same bytes are not name characters.
    assert_eq!(
        err("\\k<\u{e9}>".as_bytes()),
        (ERROR_SUBPATTERN_NAME_EXPECTED, 3)
    );
}

#[test]
fn bad_escape_is_literal_covers_references() {
    let b = xopt::BAD_ESCAPE_IS_LITERAL;
    assert_eq!(snap_with(b"\\g{-1}", 0, b), "(cat 'g' '{' '-' '1' '}')");
    assert_eq!(snap_with(b"\\g0", 0, b), "(cat 'g' '0')");
    assert_eq!(snap_with(b"\\g", 0, b), "'g'");
    assert_eq!(snap_with(b"\\k", 0, b), "'k'");
    assert_eq!(snap_with(b"\\k<1>", 0, b), "(cat 'k' '<' '1' '>')");
    assert_eq!(snap_with(b"\\g<-0>", 0, b), "(cat 'g' '<' '-' '0' '>')");
    // Valid references are unaffected.
    assert_eq!(
        snap_with(b"(a)\\g{-1}", 0, b),
        "(cat (capture 'a') (backref -1))"
    );
}

// ---- Snapshots: conditionals ----

#[test]
fn group_conditions() {
    assert_eq!(
        snap(b"(a)(?(1)b|c)"),
        "(cat (capture 'a') (cond 1 (alt 'b' 'c')))"
    );
    assert_eq!(
        snap(b"(?(+1)a|b)()"),
        "(cat (cond +1 (alt 'a' 'b')) (capture empty))"
    );
    assert_eq!(
        snap(b"()(?(-1)a|b)"),
        "(cat (capture empty) (cond -1 (alt 'a' 'b')))"
    );
    assert_eq!(snap(b"(?(<name>)a)"), "(cond <name> 'a')");
    assert_eq!(snap(b"(?('name')a)"), "(cond <name> 'a')");
    assert_eq!(snap(b"(?(name)a|b)"), "(cond <name> (alt 'a' 'b'))");
    // An unknown group is the IR's to report.
    assert_eq!(snap(b"(?(2)a)"), "(cond 2 'a')");
    // Quantifiable.
    assert_eq!(
        snap(b"(?(1)a)*()"),
        "(cat (repeat {0,} (cond 1 'a')) (capture empty))"
    );
}

#[test]
fn recursion_conditions() {
    let r = |p: &[u8]| condition(&ast(p)).0;
    assert_eq!(r(b"(?(R)a)"), Condition::Recursion(None));
    assert_eq!(
        r(b"(?(R1)a)"),
        Condition::Recursion(Some(Reference::Number(1)))
    );
    assert_eq!(
        r(b"(?(R12)a)"),
        Condition::Recursion(Some(Reference::Number(12)))
    );
    assert_eq!(
        r(b"(?(R0)a)"),
        Condition::Recursion(Some(Reference::Number(0)))
    );
    // A value above u32::MAX saturates; the IR reports it (#91).
    assert_eq!(
        r(b"(?(R99999999999)a)"),
        Condition::Recursion(Some(Reference::Number(u32::MAX)))
    );
    assert_eq!(snap(b"(?(R&name)a|b)"), "(cond R<name> (alt 'a' 'b'))");
    // R followed by anything but digits is a name; so is a quoted 'R'.
    assert_eq!(snap(b"(?(R1x)a)"), "(cond <R1x> 'a')");
    assert_eq!(snap(b"(?('R')a)"), "(cond <R> 'a')");
}

#[test]
fn define_conditions() {
    assert_eq!(
        snap(b"(?(DEFINE)(?<a>x))"),
        "(cond DEFINE (capture <a> 'x'))"
    );
    assert_eq!(snap(b"(?(DEFINE))"), "(cond DEFINE empty)");
    assert_eq!(snap(b"(?(DEFINEx)a)"), "(cond <DEFINEx> 'a')");
    assert_eq!(snap(b"(?(<DEFINE>)a)"), "(cond <DEFINE> 'a')");
}

#[test]
fn version_conditions() {
    assert_eq!(
        snap(b"(?(VERSION>=10.4)a|b)"),
        "(cond VERSION>=10.4 (alt 'a' 'b'))"
    );
    assert_eq!(snap(b"(?(VERSION=10.49)a)"), "(cond VERSION=10.49 'a')");
    assert_eq!(snap(b"(?(VERSION>=10)a)"), "(cond VERSION>=10.0 'a')");
    assert_eq!(
        snap(b"(?(VERSION>=1000.1000)a)"),
        "(cond VERSION>=1000.1000 'a')"
    );
    // Too short for a version test ("VERSION" then ")" or fewer than ten
    // code units): a name.
    assert_eq!(snap(b"(?(VERSION)a)"), "(cond <VERSION> 'a')");
}

#[test]
fn assertion_conditions() {
    let c = |p: &[u8]| {
        let a = ast(p);
        let (cond, assertion) = condition(&a);
        assert!(matches!(cond, Condition::Assertion { .. }));
        (assertion, a.to_string())
    };
    let (assertion, all) = c(b"(?(?=a)b|c)");
    assert_eq!(assertion, "(lookahead 'a')");
    assert!(all.ends_with(" (alt 'b' 'c'))"), "{all}");
    assert_eq!(c(b"(?(?!a)b)").0, "(lookahead negative 'a')");
    assert_eq!(c(b"(?(?<=a)b)").0, "(lookbehind 'a')");
    assert_eq!(c(b"(?(?<!a)b)").0, "(lookbehind negative 'a')");
    for p in [&b"(*pla:a)"[..], b"(*positive_lookahead:a)"] {
        let mut pattern = b"(?(".to_vec();
        pattern.extend_from_slice(&p[1..]);
        pattern.extend_from_slice(b"b)");
        assert_eq!(c(&pattern).0, "(lookahead 'a')");
    }
    assert_eq!(c(b"(?(*nlb:a)b)").0, "(lookbehind negative 'a')");

    // The yes branch keeps what follows the assertion, in the shape any
    // branch has.
    let body = |p: &[u8]| {
        let a = ast(p);
        let Some(NodeKind::Group(g)) = a.root_node().map(|n| &n.kind) else {
            panic!("{a}");
        };
        subtree(&a, g.child)
    };
    assert_eq!(body(b"(?(?=a)b)"), "'b'");
    assert_eq!(body(b"(?(?=a)bc)"), "(cat 'b' 'c')");
    assert_eq!(body(b"(?(?=a))"), "empty");
    assert_eq!(body(b"(?(?=a)|c)"), "(alt empty 'c')");
    assert_eq!(body(b"(?(?=a)bc|d)"), "(alt (cat 'b' 'c') 'd')");
    assert_eq!(body(b"(?(?=a)b|)"), "(alt 'b' empty)");
    // Nested: the inner conditional is the whole yes branch.
    let inner = body(b"(?(?=a)(?(?!b)c|d))");
    assert!(inner.starts_with("(cond <node "), "{inner}");
    assert!(inner.ends_with("> (alt 'c' 'd'))"), "{inner}");

    // The tree stays well formed: children come before their parents.
    for p in [
        &b"(?(?=a)b)"[..],
        b"(?(?=a)|c|d)",
        b"(?(?=a))",
        b"(?(?=a)bc|d)",
        b"x(?(?=a)(?(?!b)c|d))y",
    ] {
        let a = ast(p);
        assert_eq!(a.root.index(), a.nodes.len() - 1);
        for (i, node) in a.nodes.iter().enumerate() {
            let children: Vec<NodeId> = match &node.kind {
                NodeKind::Concat(v) | NodeKind::Alternation(v) => v.clone(),
                NodeKind::Group(g) => {
                    let mut v = vec![g.child];
                    if let GroupKind::Conditional(Condition::Assertion { assertion, callout }) =
                        &g.kind
                    {
                        v.push(*assertion);
                        v.extend(callout);
                    }
                    v
                }
                NodeKind::Repeat(r) => vec![r.child],
                _ => vec![],
            };
            for c in children {
                assert!(c.index() < i, "{}: node {i}", String::from_utf8_lossy(p));
            }
        }
    }
}

#[test]
fn condition_assertions_are_not_quantifiable() {
    // The conditional group may be quantified, its assertion may not.
    assert!(snap(b"(?(?=a)b)+").starts_with("(repeat {1,} (cond"));
    assert_eq!(err(b"(?(?=a)*b)"), (ERROR_QUANTIFIER_INVALID, 8));
    // Elsewhere an assertion may be.
    assert_eq!(snap(b"(?=a)*"), "(repeat {0,} (lookahead 'a'))");
}

#[test]
fn too_many_condition_branches_are_left_to_the_ir() {
    // Upstream reports 127/154 while compiling, after any syntax error
    // (/(?(DEFINE)a|b)(/ is 114 at 15), so the parser accepts them (#91).
    assert_eq!(snap(b"(?(1)a|b|c)"), "(cond 1 (alt 'a' 'b' 'c'))");
    assert_eq!(snap(b"(?(DEFINE)a|b)"), "(cond DEFINE (alt 'a' 'b'))");
    assert_eq!(
        err(b"(?(DEFINE)a|b)("),
        (ERROR_MISSING_CLOSING_PARENTHESIS, 15)
    );
    assert!(snap(b"(?(?=a)b|c|d)").ends_with(" (alt 'b' 'c' 'd'))"));
}

#[test]
fn spans() {
    let a = ast(b"x(?>ab)(?1)");
    let Some(NodeKind::Concat(items)) = a.root_node().map(|n| &n.kind) else {
        panic!("{a}");
    };
    assert_eq!(a.get(items[1]).unwrap().span, Span::new(1, 7));
    assert_eq!(a.get(items[2]).unwrap().span, Span::new(7, 11));
    let a = ast(b"(?(1)a|b)");
    assert_eq!(a.root_node().unwrap().span, Span::new(0, 9));
    let a = ast(b"(?(?=a)b)");
    assert_eq!(a.root_node().unwrap().span, Span::new(0, 9));
}

// ---- Errors: alphabetic assertions ----

#[test]
fn alpha_assertion_errors() {
    // testoutput2:18490 /(*ploo:abc)/ -> 195 at 6
    assert_eq!(err(b"(*ploo:abc)"), (ERROR_ALPHA_ASSERTION_UNKNOWN, 6));
    // testoutput2:18506 /(*pla}abc)/ -> 195 at 6 (one past the bad character)
    assert_eq!(err(b"(*pla}abc)"), (ERROR_ALPHA_ASSERTION_UNKNOWN, 6));
    assert_eq!(err(b"(*pla)"), (ERROR_ALPHA_ASSERTION_UNKNOWN, 6));
    assert_eq!(err(b"(*plax:a)"), (ERROR_ALPHA_ASSERTION_UNKNOWN, 6));
    assert_eq!(
        err_with("(*pla\u{e9}:a)".as_bytes(), opt::UTF, 0),
        (ERROR_ALPHA_ASSERTION_UNKNOWN, 7)
    );
    // testoutput2:18494 /(*pla:abc/ -> 114 at 9
    assert_eq!(err(b"(*pla:abc"), (ERROR_MISSING_CLOSING_PARENTHESIS, 9));
    // testoutput2:18498 /(*pla:/ -> 114 at 6
    assert_eq!(err(b"(*pla:"), (ERROR_MISSING_CLOSING_PARENTHESIS, 6));
    // testoutput2:18502 /(*pla/ -> 114 at 5
    assert_eq!(err(b"(*pla"), (ERROR_MISSING_CLOSING_PARENTHESIS, 5));
    assert_eq!(err(b"(*sr:a"), (ERROR_MISSING_CLOSING_PARENTHESIS, 6));
    let long = format!("(*{}:a)", "a".repeat(129));
    assert_eq!(err(long.as_bytes()), (ERROR_SUBPATTERN_NAME_TOO_LONG, 131));
}

#[test]
fn group_list_errors() {
    // testoutput2:19644 /(*scs:/ -> 218 at 6
    assert_eq!(err(b"(*scs:"), (ERROR_MISSING_OPENING_PARENTHESIS, 6));
    assert_eq!(err(b"(*scs:a)"), (ERROR_MISSING_OPENING_PARENTHESIS, 6));
    // testoutput2:19648 /(*scan_substring:(/ -> 217 at 18
    assert_eq!(
        err(b"(*scan_substring:("),
        (ERROR_EXPECTED_CAPTURE_GROUP, 18)
    );
    // testoutput2:23159 /(?1(/ -> 217 at 4
    assert_eq!(err(b"(?1("), (ERROR_EXPECTED_CAPTURE_GROUP, 4));
    // testoutput2:23167 /(?R(1,/ -> 217 at 6
    assert_eq!(err(b"(?R(1,"), (ERROR_EXPECTED_CAPTURE_GROUP, 6));
    assert_eq!(err(b"(*scs:()a)"), (ERROR_EXPECTED_CAPTURE_GROUP, 7));
    // A sign without digits is not consumed.
    assert_eq!(err(b"(*scs:(+)a)"), (ERROR_EXPECTED_CAPTURE_GROUP, 7));
    // testoutput2:19652 /(*scs:('name'/ -> 114 at 13
    assert_eq!(
        err(b"(*scs:('name'"),
        (ERROR_MISSING_CLOSING_PARENTHESIS, 13)
    );
    assert_eq!(err(b"(*scs:(1"), (ERROR_MISSING_CLOSING_PARENTHESIS, 8));
    assert_eq!(err(b"(*scs:(1x)a)"), (ERROR_MISSING_CONDITION_CLOSING, 8));
    assert_eq!(err(b"(*scs:(0)a)"), (ERROR_BAD_SUBPATTERN_REFERENCE, 8));
    assert_eq!(err(b"(*scs:(-1)a)"), (ERROR_BAD_SUBPATTERN_REFERENCE, 9));
    assert_eq!(
        err(b"(*scs:(99999)a)"),
        (ERROR_SUBPATTERN_NUMBER_TOO_BIG, 12)
    );
    assert_eq!(err(b"(?1(99999))"), (ERROR_SUBPATTERN_NUMBER_TOO_BIG, 9));
    assert_eq!(err(b"(*scs:(<a)a)"), (ERROR_MISSING_NAME_TERMINATOR, 9));
    assert_eq!(err(b"(*scs:(<1a>)a)"), (ERROR_INVALID_SUBPATTERN_NAME, 9));
    let long = format!("(*scs:(<{}>)a)", "a".repeat(129));
    assert_eq!(err(long.as_bytes()), (ERROR_SUBPATTERN_NAME_TOO_LONG, 137));
    // testoutput2:23527 ...\g<fn('ret')>... -> 142 at 39: \g takes no list.
    assert_eq!(
        err(b"(?(DEFINE)(?<fn>(?<ret>Sat)urday))\\g<fn('ret')>,\\k<ret>"),
        (ERROR_MISSING_NAME_TERMINATOR, 39)
    );
    // testoutput2:23536 ...(?1())... -> 217 at 27
    assert_eq!(
        err(b"(?(DEFINE)((Sat)urday))(?1()),\\2"),
        (ERROR_EXPECTED_CAPTURE_GROUP, 27)
    );
    assert_eq!(err(b"(a)(?1(1"), (ERROR_MISSING_CLOSING_PARENTHESIS, 8));
    assert_eq!(err(b"(a)(?1(1)x)"), (ERROR_MISSING_CLOSING_PARENTHESIS, 9));
}

// ---- Errors: condition assertions ----

#[test]
fn condition_assertion_errors() {
    // testoutput2:580 /(?(?i))/ -> 128 at 3
    assert_eq!(err(b"(?(?i))"), (ERROR_CONDITION_ASSERTION_EXPECTED, 3));
    // testoutput2:588 /(?(?<ab))/ -> 128 at 3
    assert_eq!(err(b"(?(?<ab))"), (ERROR_CONDITION_ASSERTION_EXPECTED, 3));
    for p in [&b"(?(?>a)b)"[..], b"(?(?:a)b)", b"(?(?*a)b)", b"(?(?<*a)b)"] {
        assert_eq!(
            err(p),
            (ERROR_CONDITION_ASSERTION_EXPECTED, 3),
            "{}",
            String::from_utf8_lossy(p)
        );
    }
    // Only the atomic lookaround assertions may be alphabetic conditions,
    // reported after the name.
    // testoutput2:18271 /(?(*atomic:xx)xxx)/ -> 128 at 10
    assert_eq!(
        err(b"(?(*atomic:xx)xxx)"),
        (ERROR_CONDITION_ASSERTION_EXPECTED, 10)
    );
    // testoutput2:18275 /(?(*script_run:xxx)zzz)/ -> 128 at 14
    assert_eq!(
        err(b"(?(*script_run:xxx)zzz)"),
        (ERROR_CONDITION_ASSERTION_EXPECTED, 14)
    );
    // testoutput2:18511 /(?(*napla:xx)bc)/ -> 128 at 9
    assert_eq!(
        err(b"(?(*napla:xx)bc)"),
        (ERROR_CONDITION_ASSERTION_EXPECTED, 9)
    );
    // testoutput2:19940 /(\w++)=(?(*scs:(1)(abc))pqr|xyz)(\w++)/ -> 128 at 14
    assert_eq!(
        err(b"(\\w++)=(?(*scs:(1)(abc))pqr|xyz)(\\w++)"),
        (ERROR_CONDITION_ASSERTION_EXPECTED, 14)
    );
    // An unknown name is reported first.
    assert_eq!(err(b"(?(*foo:a)b)"), (ERROR_ALPHA_ASSERTION_UNKNOWN, 7));
}

// ---- Errors: conditions ----

#[test]
fn condition_errors() {
    // testoutput2:572 /(?(1a)/ -> 124 at 4
    assert_eq!(err(b"(?(1a)"), (ERROR_MISSING_CONDITION_CLOSING, 4));
    // testoutput2:968 /(?(1?)a|b)/ -> 124 at 4
    assert_eq!(err(b"(?(1?)a|b)"), (ERROR_MISSING_CONDITION_CLOSING, 4));
    // testoutput2:6205 /(?:(?(2y)a|b)(X))+/I -> 124 at 7
    assert_eq!(
        err(b"(?:(?(2y)a|b)(X))+"),
        (ERROR_MISSING_CONDITION_CLOSING, 7)
    );
    assert_eq!(err(b"(?(1"), (ERROR_MISSING_CONDITION_CLOSING, 4));
    assert_eq!(err(b"(?(<name>x)a)"), (ERROR_MISSING_CONDITION_CLOSING, 9));
    // testoutput2:2292 /^(?(0)f|b)oo/I -> 115 at 5
    assert_eq!(err(b"^(?(0)f|b)oo"), (ERROR_BAD_SUBPATTERN_REFERENCE, 5));
    assert_eq!(err(b"(?(-1)a|b)"), (ERROR_BAD_SUBPATTERN_REFERENCE, 5));
    assert_eq!(err(b"(?(-0)a)"), (ERROR_ZERO_RELATIVE_REFERENCE, 5));
    assert_eq!(err(b"(?(+0)a)"), (ERROR_ZERO_RELATIVE_REFERENCE, 5));
    // testoutput2:15657 /(?(8000000000/ -> 161 at 13
    assert_eq!(err(b"(?(8000000000"), (ERROR_SUBPATTERN_NUMBER_TOO_BIG, 13));
    assert_eq!(err(b"(?(+99999)a)"), (ERROR_SUBPATTERN_NUMBER_TOO_BIG, 9));
    assert_eq!(
        err(b"()(?(+65535)a)"),
        (ERROR_SUBPATTERN_NUMBER_TOO_BIG, 11)
    );
    // testoutput2:7612 /(?(<bc))/ -> 142 at 6
    assert_eq!(err(b"(?(<bc))"), (ERROR_MISSING_NAME_TERMINATOR, 6));
    // testoutput2:7616 /(?(''))/ -> 162 at 4
    assert_eq!(err(b"(?(''))"), (ERROR_SUBPATTERN_NAME_EXPECTED, 4));
    // testoutput10:1634 /(?(n/utf -> 142 at 4
    assert_eq!(
        err_with(b"(?(n", opt::UTF, 0),
        (ERROR_MISSING_NAME_TERMINATOR, 4)
    );
    // testoutput2:13762 /(?(<4gh>)abc)/ -> 144 at 5
    assert_eq!(err(b"(?(<4gh>)abc)"), (ERROR_INVALID_SUBPATTERN_NAME, 5));
    // testoutput2:13766 /(?('4gh')abc)/ -> 144 at 5
    assert_eq!(err(b"(?('4gh')abc)"), (ERROR_INVALID_SUBPATTERN_NAME, 5));
    // testoutput2:13770 /(?(4gh)abc)/ -> 124 at 4 (a number, then junk)
    assert_eq!(err(b"(?(4gh)abc)"), (ERROR_MISSING_CONDITION_CLOSING, 4));
    // testoutput2:13774 /(?(R&6yh)abc)/ -> 144 at 6
    assert_eq!(err(b"(?(R&6yh)abc)"), (ERROR_INVALID_SUBPATTERN_NAME, 6));
    assert_eq!(err(b"(?(R&)a)"), (ERROR_SUBPATTERN_NAME_EXPECTED, 5));
    assert_eq!(err(b"(?(R&name"), (ERROR_MISSING_NAME_TERMINATOR, 9));
    assert_eq!(err(b"(?(R&name)"), (ERROR_MISSING_CLOSING_PARENTHESIS, 10));
    // A sign without digits starts a name, which cannot start with a sign.
    assert_eq!(err(b"(?(+a)b)"), (ERROR_SUBPATTERN_NAME_EXPECTED, 3));
    assert_eq!(err(b"(?(x"), (ERROR_MISSING_NAME_TERMINATOR, 4));
    assert_eq!(err(b"(?("), (ERROR_MISSING_CLOSING_PARENTHESIS, 3));
    assert_eq!(err(b"(?(DEFINE)"), (ERROR_MISSING_CLOSING_PARENTHESIS, 10));
    assert_eq!(err(b"(?(?=a)b"), (ERROR_MISSING_CLOSING_PARENTHESIS, 8));
    let long = format!("(?({})a)", "a".repeat(129));
    assert_eq!(err(long.as_bytes()), (ERROR_SUBPATTERN_NAME_TOO_LONG, 132));
    let ok = format!("(?({})a)", "a".repeat(128));
    assert!(parse(ok.as_bytes(), &ParseOptions::default()).is_ok());
}

#[test]
fn version_condition_errors() {
    // testoutput2:14050 /(?(VERSION<10)yes|no)/ -> 179 at 11
    assert_eq!(
        err(b"(?(VERSION<10)yes|no)"),
        (ERROR_VERSION_CONDITION_SYNTAX, 11)
    );
    // testoutput2:14054 /(?(VERSION>10)yes|no)/ -> 179 at 11
    assert_eq!(
        err(b"(?(VERSION>10)yes|no)"),
        (ERROR_VERSION_CONDITION_SYNTAX, 11)
    );
    // testoutput2:14058 /(?(VERSION>=10.0.0)yes|no)/ -> 179 at 17
    assert_eq!(
        err(b"(?(VERSION>=10.0.0)yes|no)"),
        (ERROR_VERSION_CONDITION_SYNTAX, 17)
    );
    // testoutput2:14064 /(?(VERSION=10z)yes|no)/ -> 179 at 14
    assert_eq!(
        err(b"(?(VERSION=10z)yes|no)"),
        (ERROR_VERSION_CONDITION_SYNTAX, 14)
    );
    // testoutput2:19098 /(?(VERSION=0.0/ -> 179 at 14
    assert_eq!(err(b"(?(VERSION=0.0"), (ERROR_VERSION_CONDITION_SYNTAX, 14));
    // "=" points one character further on than ">=".
    assert_eq!(
        err(b"(?(VERSION=x)a)"),
        (ERROR_VERSION_CONDITION_SYNTAX, 12)
    );
    assert_eq!(
        err(b"(?(VERSION>=x)a)"),
        (ERROR_VERSION_CONDITION_SYNTAX, 12)
    );
    assert_eq!(
        err(b"(?(VERSIONx=1)a)"),
        (ERROR_VERSION_CONDITION_SYNTAX, 11)
    );
    assert_eq!(
        err(b"(?(VERSION=10.)a)"),
        (ERROR_VERSION_CONDITION_SYNTAX, 15)
    );
    assert_eq!(
        err(b"(?(VERSION>=10.x)a)"),
        (ERROR_VERSION_CONDITION_SYNTAX, 16)
    );
    assert_eq!(
        err(b"(?(VERSION>=10.4"),
        (ERROR_VERSION_CONDITION_SYNTAX, 16)
    );
    assert_eq!(
        err(b"(?(VERSION>=10."),
        (ERROR_VERSION_CONDITION_SYNTAX, 15)
    );
    assert_eq!(
        err_with("(?(VERSION=1\u{e9})a)".as_bytes(), opt::UTF, 0),
        (ERROR_VERSION_CONDITION_SYNTAX, 14)
    );
    // Numbers are bounded at 1000, without overflow.
    assert_eq!(
        err(b"(?(VERSION>=1001)a)"),
        (ERROR_VERSION_CONDITION_SYNTAX, 16)
    );
    assert_eq!(
        err(b"(?(VERSION>=10.1001)a)"),
        (ERROR_VERSION_CONDITION_SYNTAX, 19)
    );
    assert_eq!(
        err(b"(?(VERSION>=99999999999999999999)a)"),
        (ERROR_VERSION_CONDITION_SYNTAX, 32)
    );
    assert_eq!(
        err(b"(?(VERSION=1)"),
        (ERROR_MISSING_CLOSING_PARENTHESIS, 13)
    );
}

// ---- Errors: recursion ----

#[test]
fn recursion_errors() {
    // testoutput2:15550 /(?R-:(?</ -> 158 at 3
    assert_eq!(err(b"(?R-:(?<"), (ERROR_PARENS_QUERY_R_MISSING_CLOSING, 3));
    // testoutput2:23171 /(?R0(1,2!/ -> 158 at 3
    assert_eq!(err(b"(?R0(1,2!"), (ERROR_PARENS_QUERY_R_MISSING_CLOSING, 3));
    assert_eq!(err(b"(?R"), (ERROR_PARENS_QUERY_R_MISSING_CLOSING, 3));
    // testoutput2:8095 /x(?-0)y/ -> 126 at 5
    assert_eq!(err(b"x(?-0)y"), (ERROR_ZERO_RELATIVE_REFERENCE, 5));
    // testoutput2:8103 /x(?+0)y/ -> 126 at 5
    assert_eq!(err(b"x(?+0)y"), (ERROR_ZERO_RELATIVE_REFERENCE, 5));
    // testoutput2:8992 /(?+-a)/ -> 129 at 4
    assert_eq!(err(b"(?+-a)"), (ERROR_BAD_RELATIVE_REFERENCE, 4));
    assert_eq!(
        err_with("(?+\u{e9})".as_bytes(), opt::UTF, 0),
        (ERROR_BAD_RELATIVE_REFERENCE, 5)
    );
    assert_eq!(err(b"(?+"), (ERROR_MISSING_CLOSING_PARENTHESIS, 3));
    assert_eq!(err(b"(?-1)"), (ERROR_BAD_SUBPATTERN_REFERENCE, 4));
    assert_eq!(err(b"(a)(?-2)"), (ERROR_BAD_SUBPATTERN_REFERENCE, 7));
    // testoutput2:15455 ...(?73591620449005828816)... -> 161 at 32
    assert_eq!(
        err(b"(?<=|(\\,\\$(?73591620449005828816)\\xa8.{7}){6}\\x09)"),
        (ERROR_SUBPATTERN_NUMBER_TOO_BIG, 32)
    );
    // A forward relative number may not pass the largest group number.
    assert_eq!(err(b"()(?+65535)"), (ERROR_SUBPATTERN_NUMBER_TOO_BIG, 10));
    // testoutput2:23155 /(?1/ -> 114 at 3
    assert_eq!(err(b"(?1"), (ERROR_MISSING_CLOSING_PARENTHESIS, 3));
    assert_eq!(err(b"(?1x)"), (ERROR_MISSING_CLOSING_PARENTHESIS, 3));
    // testoutput2:8980 /(?<a>)(?&)/ -> 162 at 9
    assert_eq!(err(b"(?<a>)(?&)"), (ERROR_SUBPATTERN_NAME_EXPECTED, 9));
    // testoutput2:13710 /(?&1abc)xx(?<1abc>y)/ -> 144 at 4
    assert_eq!(
        err(b"(?&1abc)xx(?<1abc>y)"),
        (ERROR_INVALID_SUBPATTERN_NAME, 4)
    );
    // testoutput2:13750 /(?P>1abc)xx(?<1abc>y)/ -> 144 at 5
    assert_eq!(
        err(b"(?P>1abc)xx(?<1abc>y)"),
        (ERROR_INVALID_SUBPATTERN_NAME, 5)
    );
    // testoutput2:9040 /(?P>)/ -> 162 at 4
    assert_eq!(err(b"(?P>)"), (ERROR_SUBPATTERN_NAME_EXPECTED, 4));
    assert_eq!(err(b"(?&name"), (ERROR_MISSING_CLOSING_PARENTHESIS, 7));
    let long = format!("(?&{})", "a".repeat(129));
    assert_eq!(err(long.as_bytes()), (ERROR_SUBPATTERN_NAME_TOO_LONG, 132));
}

// ---- Errors: references ----

#[test]
fn python_reference_errors() {
    // testoutput2:9036 /(?P=)/ -> 162 at 4
    assert_eq!(err(b"(?P=)"), (ERROR_SUBPATTERN_NAME_EXPECTED, 4));
    // testoutput2:13738 /(?P=8yuki)/ -> 144 at 5
    assert_eq!(err(b"(?P=8yuki)"), (ERROR_INVALID_SUBPATTERN_NAME, 5));
    assert_eq!(err(b"(?P=name"), (ERROR_MISSING_NAME_TERMINATOR, 8));
    // testoutput2:7334 /(?P'abc'x)(?P<xyz>y)/I -> 141 at 4
    assert_eq!(
        err(b"(?P'abc'x)(?P<xyz>y)"),
        (ERROR_UNRECOGNIZED_AFTER_QUERY_P, 4)
    );
}

#[test]
fn backslash_g_errors() {
    // testoutput2:7959 /^(a)\g/ -> 157 at 6
    assert_eq!(err(b"^(a)\\g"), (ERROR_BACKSLASH_G_SYNTAX, 6));
    assert_eq!(err(b"\\gx"), (ERROR_BACKSLASH_G_SYNTAX, 2));
    // A sign without digits is not consumed.
    assert_eq!(err(b"\\g-x"), (ERROR_BACKSLASH_G_SYNTAX, 2));
    // testoutput2:7955 /^(a)\g-2/ -> 115 at 8
    assert_eq!(err(b"^(a)\\g-2"), (ERROR_BAD_SUBPATTERN_REFERENCE, 8));
    // testoutput2:7963 /^(a)\g{0}/ -> 115 at 9
    assert_eq!(err(b"^(a)\\g{0}"), (ERROR_BAD_SUBPATTERN_REFERENCE, 9));
    assert_eq!(err(b"\\g0"), (ERROR_BAD_SUBPATTERN_REFERENCE, 3));
    assert_eq!(err(b"\\g-0"), (ERROR_ZERO_RELATIVE_REFERENCE, 4));
    // testoutput2:8688 /\g6666666666/ -> 161 at 12
    assert_eq!(err(b"\\g6666666666"), (ERROR_SUBPATTERN_NUMBER_TOO_BIG, 12));
    // testoutput2:16839 /()(\g+65534)/ -> 161 at 11
    assert_eq!(err(b"()(\\g+65534)"), (ERROR_SUBPATTERN_NUMBER_TOO_BIG, 11));
    // A bad number in braces, quotes or angle brackets is reported at the
    // delimiter.
    assert_eq!(err(b"\\g{-0}"), (ERROR_ZERO_RELATIVE_REFERENCE, 2));
    assert_eq!(err(b"\\g<-0>"), (ERROR_ZERO_RELATIVE_REFERENCE, 2));
    assert_eq!(err(b"\\g'+0'"), (ERROR_ZERO_RELATIVE_REFERENCE, 2));
    assert_eq!(err(b"\\g{99999}"), (ERROR_SUBPATTERN_NUMBER_TOO_BIG, 2));
    assert_eq!(err(b"\\g<99999>"), (ERROR_SUBPATTERN_NUMBER_TOO_BIG, 2));
    assert_eq!(err(b"\\g{-2}"), (ERROR_BAD_SUBPATTERN_REFERENCE, 2));
    assert_eq!(err(b"()\\g{+65535}"), (ERROR_SUBPATTERN_NUMBER_TOO_BIG, 4));
    // testoutput2:7967 /^(a)\g{3/ -> 219 at 8
    assert_eq!(err(b"^(a)\\g{3"), (ERROR_MISSING_NUMBER_TERMINATOR, 8));
    // testoutput2:9080 /(^(a|b\g<-1'c))/ -> 219 at 11
    assert_eq!(
        err(b"(^(a|b\\g<-1'c))"),
        (ERROR_MISSING_NUMBER_TERMINATOR, 11)
    );
    // testoutput2:13742 /\g{4df}/ -> 219 at 4
    assert_eq!(err(b"\\g{4df}"), (ERROR_MISSING_NUMBER_TERMINATOR, 4));
    // testoutput2:13754 /\g'3gh'/ -> 219 at 4
    assert_eq!(err(b"\\g'3gh'"), (ERROR_MISSING_NUMBER_TERMINATOR, 4));
    // testoutput2:13758 /\g<5fg>/ -> 219 at 4
    assert_eq!(err(b"\\g<5fg>"), (ERROR_MISSING_NUMBER_TERMINATOR, 4));
    // testoutput2:16732 /.>*?\g'0/ -> 219 at 8
    assert_eq!(err(b".>*?\\g'0"), (ERROR_MISSING_NUMBER_TERMINATOR, 8));
    // testoutput2:8219 /\g{A/ -> 142 at 4
    assert_eq!(err(b"\\g{A"), (ERROR_MISSING_NAME_TERMINATOR, 4));
    assert_eq!(err(b"\\g<name"), (ERROR_MISSING_NAME_TERMINATOR, 7));
    assert_eq!(err(b"\\g{"), (ERROR_SUBPATTERN_NAME_EXPECTED, 3));
    assert_eq!(err(b"\\g<>"), (ERROR_SUBPATTERN_NAME_EXPECTED, 3));
    assert_eq!(err(b"\\g{}"), (ERROR_SUBPATTERN_NAME_EXPECTED, 3));
}

#[test]
fn backslash_k_errors() {
    // testoutput2:9028 /\k/ -> 169 at 2
    assert_eq!(err(b"\\k"), (ERROR_BACKSLASH_K_SYNTAX, 2));
    // testoutput2:9032 /\kabc/ -> 169 at 2
    assert_eq!(err(b"\\kabc"), (ERROR_BACKSLASH_K_SYNTAX, 2));
    // testoutput2:9016 /\k''/ -> 162 at 3
    assert_eq!(err(b"\\k''"), (ERROR_SUBPATTERN_NAME_EXPECTED, 3));
    // testoutput2:9020 /\k<>/ -> 162 at 3
    assert_eq!(err(b"\\k<>"), (ERROR_SUBPATTERN_NAME_EXPECTED, 3));
    // testoutput2:9024 /\k{}/ -> 162 at 3
    assert_eq!(err(b"\\k{}"), (ERROR_SUBPATTERN_NAME_EXPECTED, 3));
    assert_eq!(err(b"\\k<"), (ERROR_SUBPATTERN_NAME_EXPECTED, 3));
    // testoutput2:13726 /\k<5ghj>/ -> 144 at 4
    assert_eq!(err(b"\\k<5ghj>"), (ERROR_INVALID_SUBPATTERN_NAME, 4));
    // testoutput2:13730 /\k'5ghj'/ -> 144 at 4
    assert_eq!(err(b"\\k'5ghj'"), (ERROR_INVALID_SUBPATTERN_NAME, 4));
    // testoutput2:13734 /\k{2fgh}/ -> 144 at 4
    assert_eq!(err(b"\\k{2fgh}"), (ERROR_INVALID_SUBPATTERN_NAME, 4));
    for p in [&b"\\k<name"[..], b"\\k'name", b"\\k{name"] {
        assert_eq!(
            err(p),
            (ERROR_MISSING_NAME_TERMINATOR, 7),
            "{}",
            String::from_utf8_lossy(p)
        );
    }
    // Names are at most 128 code units.
    let long = format!("\\k<{}>", "a".repeat(129));
    assert_eq!(err(long.as_bytes()), (ERROR_SUBPATTERN_NAME_TOO_LONG, 132));
    let ok = format!("\\k<{}>", "a".repeat(128));
    assert!(parse(ok.as_bytes(), &ParseOptions::default()).is_ok());
}

#[test]
fn unclosed_groups() {
    for p in [&b"(?|"[..], b"(?>", b"(?=", b"(?!", b"(?*"] {
        assert_eq!(
            err(p),
            (ERROR_MISSING_CLOSING_PARENTHESIS, 3),
            "{}",
            String::from_utf8_lossy(p)
        );
    }
    assert_eq!(err(b"(?<=a"), (ERROR_MISSING_CLOSING_PARENTHESIS, 5));
    assert_eq!(err(b"(*atomic:a"), (ERROR_MISSING_CLOSING_PARENTHESIS, 10));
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
fn deep_nesting_of_every_group_kind_is_refused_at_the_limit() {
    for open in [
        &b"(?>"[..],
        b"(?|",
        b"(?=",
        b"(?<!",
        b"(*atomic:",
        b"(*naplb:",
        b"(*asr:",
        b"(?(1)",
        b"(?(DEFINE)",
        b"(?(?=a)",
    ] {
        let pattern = open.repeat(100_000);
        let result = on_small_stack(move || parse(&pattern, &ParseOptions::default()));
        let Err(e) = result else {
            panic!("{}: parsed", String::from_utf8_lossy(open));
        };
        assert_eq!(
            e.code,
            ERROR_PARENTHESES_NEST_TOO_DEEP,
            "{}",
            String::from_utf8_lossy(open)
        );
    }
}

#[test]
fn deep_conditionals_within_a_raised_limit_do_not_recurse() {
    let ok = on_small_stack(|| {
        let n = 50_000;
        let mut pattern = b"(?(?=a)".repeat(n);
        pattern.push(b'b');
        pattern.extend(std::iter::repeat_n(b')', n));
        let opts = ParseOptions {
            parens_nest_limit: u32::MAX,
            ..ParseOptions::default()
        };
        let ast = parse(&pattern, &opts).unwrap();
        let text = ast.to_string();
        let same = ast.clone() == ast;
        drop(ast);
        same && text.starts_with("(cond <node ")
    });
    assert!(ok);
}

#[test]
fn long_group_lists_and_reference_chains_parse() {
    let ok = on_small_stack(|| {
        let mut pattern = b"(a)(?1(".to_vec();
        for i in 0..100_000 {
            if i > 0 {
                pattern.push(b',');
            }
            pattern.extend_from_slice(b"1");
        }
        pattern.extend_from_slice(b"))");
        let ast = parse(&pattern, &ParseOptions::default()).unwrap();
        let chain = b"(a)\\g{-1}".repeat(50_000);
        let refs = parse(&chain, &ParseOptions::default()).unwrap();
        matches!(&ast.root_node().unwrap().kind, NodeKind::Concat(v) if v.len() == 2)
            && matches!(&refs.root_node().unwrap().kind, NodeKind::Concat(v) if v.len() == 100_000)
    });
    assert!(ok);
}

#[test]
fn every_prefix_is_an_ast_or_an_error() {
    // Truncation anywhere in these constructs gives an error inside the
    // pattern, never a fault or a read past the end.
    let patterns: [&[u8]; 6] = [
        b"(?|(a)|(?<n>b))(?>c)(?=d)(?!e)(?<=f)(?<!g)(?*h)(?<*i)\\1\\g{-1}\\g<n>\\k'n'(?P=n)",
        b"(*pla:a)(*naplb:b)(*scs:(1,<n>,'n')c)(*asr:d)(?R)(?+1(1,-1))(?&n)(?P>n)(?2)()",
        b"(?(1)a|b)(?(<n>)c)(?('n')d)(?(R)e)(?(R2)f)(?(R&n)g)(?(DEFINE)h)(?(n)i)",
        b"(?(VERSION>=10.4)a|b)(?(VERSION=10)c)(?(?=a)b|c)(?(?<!x)y)(?(*nla:z)w)",
        b"\\g{ 12 }\\g+1\\g'0'\\k{ name }(?(-1)a)(?(+1)b)()",
        "(?<\u{e9}>a)\\k<\u{e9}>(?(<\u{e9}>)b)(*pla\u{e9}:c)".as_bytes(),
    ];
    for pattern in patterns {
        for end in 0..=pattern.len() {
            for (o, x) in [
                (0, 0),
                (opt::UTF, 0),
                (0, xopt::BAD_ESCAPE_IS_LITERAL),
                (opt::NO_AUTO_CAPTURE, 0),
            ] {
                if let Err(e) = parse(&pattern[..end], &options(o, x)) {
                    assert!(e.offset <= end);
                }
            }
        }
    }
}

#[test]
fn malformed_utf8_in_names_never_faults() {
    let samples: [&[u8]; 8] = [
        b"\\k<\xc3>",
        b"\\g<\xe2\x82>",
        b"(?&\xf0\x9f)",
        b"(?(<\xff>)a)",
        b"(?(\xc3)a)",
        b"(*pla\xc3:a)",
        b"(?(VERSION=1\xc3)a)",
        b"(?+\xe2)",
    ];
    for s in samples {
        if let Err(e) = parse(s, &options(opt::UTF | opt::NO_UTF_CHECK, 0)) {
            assert!(e.offset <= s.len());
        }
    }
}
