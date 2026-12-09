//! IR core (issue #15): group numbering, names, references, option
//! scoping and pattern-level facts, and every lowering error with
//! upstream's code and offset.
//!
//! Patterns the parser handles go through it. The forms whose parser has
//! not landed (branch reset, conditionals, recursion, `\k`, lookaround,
//! verbs, callouts) are built by hand with spans that match the pattern
//! text, so the error offsets are the real ones.
//!
//! Expected errors cite the PCRE2 10.49 `testdata/testoutputN` line that
//! shows them (`Failed: error NNN at offset M`).
#![allow(clippy::unwrap_used, clippy::panic)]

use cg_pcre2_syntax::Width;
use cg_pcre2_syntax::ast::{
    Assertion, Ast, Callout, CalloutKind, CharType, Class, ClassItem, Condition, Greed, Group,
    GroupKind, LookDirection, Name, Node, NodeId, NodeKind, OptionBits, PosixClass, Recurse,
    Reference, Repeat, Span, StartItem, StartItemKind, Verb, VerbKind,
};
use cg_pcre2_syntax::codes::*;
use cg_pcre2_syntax::ir::{self, Ir, LowerOptions, lower};
use cg_pcre2_syntax::parse::{ParseError, ParseOptions, opt, parse};

// ---- Helpers ----

fn options(o: u32, x: u32) -> ParseOptions {
    ParseOptions {
        options: o,
        extra_options: x,
        ..ParseOptions::default()
    }
}

/// Parses and lowers `pattern`. A parse error is returned too: the parser
/// makes upstream's name checks where upstream's parser does, and lowering
/// makes them again for hand-built ASTs.
fn ir_with(pattern: &[u8], o: u32, x: u32) -> Result<Ir, ParseError> {
    let ast = parse(pattern, &options(o, x))?;
    lower(&ast, &LowerOptions::new(pattern))
}

fn ir(pattern: &[u8]) -> Ir {
    ir_with(pattern, 0, 0)
        .unwrap_or_else(|e| panic!("{:?}: {e:?}", String::from_utf8_lossy(pattern)))
}

fn snap_with(pattern: &[u8], o: u32, x: u32) -> String {
    ir_with(pattern, o, x)
        .unwrap_or_else(|e| panic!("{:?}: {e:?}", String::from_utf8_lossy(pattern)))
        .to_string()
}

fn snap(pattern: &[u8]) -> String {
    snap_with(pattern, 0, 0)
}

fn err_with(pattern: &[u8], o: u32, x: u32) -> (i32, usize) {
    match ir_with(pattern, o, x) {
        Ok(ir) => panic!(
            "{:?}: expected an error, got {ir}",
            String::from_utf8_lossy(pattern)
        ),
        Err(ParseError { code, offset }) => (code, offset),
    }
}

fn err(pattern: &[u8]) -> (i32, usize) {
    err_with(pattern, 0, 0)
}

fn names(ir: &Ir) -> Vec<(String, u32)> {
    ir.names
        .entries()
        .iter()
        .map(|e| {
            let bytes: Vec<u8> = e.name.iter().map(|&u| u8::try_from(u).unwrap()).collect();
            (String::from_utf8_lossy(&bytes).into_owned(), e.group)
        })
        .collect()
}

/// Builds ASTs by hand. Each node gets the given span and the builder's
/// current options.
struct B {
    nodes: Vec<Node>,
    options: OptionBits,
    start_items: Vec<StartItem>,
}

impl B {
    fn new() -> B {
        B {
            nodes: Vec::new(),
            options: OptionBits::default(),
            start_items: Vec::new(),
        }
    }

    fn node(&mut self, kind: NodeKind, start: usize, end: usize) -> NodeId {
        self.nodes.push(Node {
            kind,
            span: Span::new(start, end),
            options: self.options,
        });
        NodeId::new(self.nodes.len() - 1)
    }

    fn lit(&mut self, c: u8, at: usize) -> NodeId {
        self.node(NodeKind::Literal(u32::from(c)), at, at + 1)
    }

    fn empty(&mut self, at: usize) -> NodeId {
        self.node(NodeKind::Empty, at, at)
    }

    fn cat(&mut self, items: Vec<NodeId>, start: usize, end: usize) -> NodeId {
        self.node(NodeKind::Concat(items), start, end)
    }

    fn alt(&mut self, items: Vec<NodeId>, start: usize, end: usize) -> NodeId {
        self.node(NodeKind::Alternation(items), start, end)
    }

    fn group(&mut self, kind: GroupKind, child: NodeId, start: usize, end: usize) -> NodeId {
        self.node(NodeKind::Group(Box::new(Group { kind, child })), start, end)
    }

    fn cap(&mut self, child: NodeId, start: usize, end: usize) -> NodeId {
        self.group(GroupKind::Capture { name: None }, child, start, end)
    }

    fn named(
        &mut self,
        name: &str,
        offset: usize,
        child: NodeId,
        start: usize,
        end: usize,
    ) -> NodeId {
        let name = Some(n(name, offset));
        self.group(GroupKind::Capture { name }, child, start, end)
    }

    fn backref(&mut self, r: Reference, start: usize, end: usize) -> NodeId {
        self.node(NodeKind::Backref(r), start, end)
    }

    fn recurse(&mut self, target: Reference, start: usize, end: usize) -> NodeId {
        self.node(
            NodeKind::Recurse(Box::new(Recurse {
                target,
                returns: None,
            })),
            start,
            end,
        )
    }

    fn cond(&mut self, c: Condition, body: NodeId, start: usize, end: usize) -> NodeId {
        self.group(GroupKind::Conditional(c), body, start, end)
    }

    fn finish(self) -> Ast {
        let root = NodeId::new(self.nodes.len().saturating_sub(1));
        Ast {
            nodes: self.nodes,
            root,
            options: self.options,
            start_items: self.start_items,
        }
    }
}

fn n(text: &str, offset: usize) -> Name {
    Name {
        text: text.bytes().map(u32::from).collect(),
        offset,
    }
}

fn lower_hand(ast: &Ast, pattern: &[u8]) -> Result<Ir, ParseError> {
    lower(ast, &LowerOptions::new(pattern))
}

fn hand(ast: &Ast, pattern: &[u8]) -> String {
    lower_hand(ast, pattern)
        .unwrap_or_else(|e| panic!("{:?}: {e:?}", String::from_utf8_lossy(pattern)))
        .to_string()
}

fn hand_err(ast: &Ast, pattern: &[u8]) -> (i32, usize) {
    match lower_hand(ast, pattern) {
        Ok(ir) => panic!(
            "{:?}: expected an error, got {ir}",
            String::from_utf8_lossy(pattern)
        ),
        Err(ParseError { code, offset }) => (code, offset),
    }
}

/// Checks the arena invariant: children before parents, root last.
fn check_arena(ir: &Ir) {
    assert_eq!(ir.root.index() + 1, ir.nodes.len());
    for (i, node) in ir.nodes.iter().enumerate() {
        node.kind
            .for_each_child(|c| assert!(c.index() < i, "node {i} child {c:?}"));
    }
}

// ---- Numbering ----

#[test]
fn numbering_in_pattern_order() {
    let ir = ir(b"(a)(b(c))(d)");
    assert_eq!(ir.captures, 4);
    assert_eq!(
        ir.to_string(),
        "(cat (capture 1 'a') (capture 2 (cat 'b' (capture 3 'c'))) (capture 4 'd'))"
    );
    check_arena(&ir);
    // Named groups are numbered with the others.
    assert_eq!(
        snap(b"(a)(?<n>b)(c)"),
        "(cat (capture 1 'a') (capture 2 'b') (capture 3 'c'))"
    );
    assert_eq!(snap(b"(?:a)"), "(group 'a')");
}

#[test]
fn no_auto_capture() {
    let ir = ir_with(b"(a)(?<n>b)", opt::NO_AUTO_CAPTURE, 0).unwrap();
    assert_eq!(ir.to_string(), "(cat (group 'a') (capture 1 'b'))");
    assert_eq!(ir.captures, 1);
    assert_eq!(names(&ir), [("n".into(), 1)]);

    // An unnamed capture node under the option is not a capture either.
    let mut b = B::new();
    b.options.compile = opt::NO_AUTO_CAPTURE;
    let a = b.lit(b'a', 1);
    b.cap(a, 0, 3);
    let ir = lower_hand(&b.finish(), b"(a)").unwrap();
    assert_eq!(ir.to_string(), "(group 'a')");
    assert_eq!(ir.captures, 0);
}

/// `(?|(a)|(b)(c))(d)`: each branch numbers from 1; after the group the
/// count is the highest any branch reached.
fn branch_reset_ast() -> Ast {
    let mut b = B::new();
    let a = b.lit(b'a', 4);
    let ca = b.cap(a, 3, 6);
    let bb = b.lit(b'b', 8);
    let cb = b.cap(bb, 7, 10);
    let c = b.lit(b'c', 11);
    let cc = b.cap(c, 10, 13);
    let br2 = b.cat(vec![cb, cc], 7, 13);
    let alt = b.alt(vec![ca, br2], 3, 13);
    let reset = b.group(GroupKind::BranchReset, alt, 0, 14);
    let d = b.lit(b'd', 15);
    let cd = b.cap(d, 14, 17);
    b.cat(vec![reset, cd], 0, 17);
    b.finish()
}

#[test]
fn branch_reset_numbering() {
    let ir = lower_hand(&branch_reset_ast(), b"(?|(a)|(b)(c))(d)").unwrap();
    assert_eq!(
        ir.to_string(),
        "(cat (group (alt (capture 1 'a') (cat (capture 1 'b') (capture 2 'c')))) (capture 3 'd'))"
    );
    assert_eq!(ir.captures, 3);
    assert!(ir.facts.has_branch_reset);
    check_arena(&ir);
}

#[test]
fn nested_branch_reset_numbering() {
    // (?|(a)(?|(b)|(c)(d))|(e))(f)
    let mut b = B::new();
    let a = b.lit(b'a', 0);
    let ca = b.cap(a, 0, 0);
    let bb = b.lit(b'b', 0);
    let cb = b.cap(bb, 0, 0);
    let c = b.lit(b'c', 0);
    let cc = b.cap(c, 0, 0);
    let d = b.lit(b'd', 0);
    let cd = b.cap(d, 0, 0);
    let cdd = b.cat(vec![cc, cd], 0, 0);
    let inner_alt = b.alt(vec![cb, cdd], 0, 0);
    let inner = b.group(GroupKind::BranchReset, inner_alt, 0, 0);
    let first = b.cat(vec![ca, inner], 0, 0);
    let e = b.lit(b'e', 0);
    let ce = b.cap(e, 0, 0);
    let outer_alt = b.alt(vec![first, ce], 0, 0);
    let outer = b.group(GroupKind::BranchReset, outer_alt, 0, 0);
    let f = b.lit(b'f', 0);
    let cf = b.cap(f, 0, 0);
    b.cat(vec![outer, cf], 0, 0);
    let ir = lower_hand(&b.finish(), b"").unwrap();
    assert_eq!(
        ir.to_string(),
        "(cat (group (alt (cat (capture 1 'a') (group (alt (capture 2 'b') \
         (cat (capture 2 'c') (capture 3 'd'))))) (capture 1 'e'))) (capture 4 'f'))"
    );
    assert_eq!(ir.captures, 4);
    // An alternation nested inside a branch does not reset.
    let mut b = B::new();
    let a = b.lit(b'a', 0);
    let ca = b.cap(a, 0, 0);
    let bb = b.lit(b'b', 0);
    let cb = b.cap(bb, 0, 0);
    let alt = b.alt(vec![ca, cb], 0, 0);
    let nc = b.group(GroupKind::NonCapture, alt, 0, 0);
    b.group(GroupKind::BranchReset, nc, 0, 0);
    let ir = lower_hand(&b.finish(), b"").unwrap();
    assert_eq!(
        ir.to_string(),
        "(group (group (alt (capture 1 'a') (capture 2 'b'))))"
    );
}

#[test]
fn too_many_captures() {
    // testoutput2:18321 and :18325. The parser counts captures too, so the
    // ASTs are built by hand to reach the IR's own check.
    let count = 65535usize;
    for named in [false, true] {
        let mut pattern = b"()".repeat(count);
        let mut b = B::new();
        let mut items = Vec::new();
        for i in 0..count {
            let e = b.empty(2 * i + 1);
            items.push(b.cap(e, 2 * i, 2 * i + 2));
        }
        let start = 2 * count;
        if named {
            pattern.extend_from_slice(b"(?<A>)");
            let e = b.empty(start + 5);
            items.push(b.named("A", start + 3, e, start, start + 6));
        } else {
            pattern.extend_from_slice(b"()");
            let e = b.empty(start + 1);
            items.push(b.cap(e, start, start + 2));
        }
        b.cat(items, 0, pattern.len());
        let ast = b.finish();
        let expected = if named { 131075 } else { 131071 };
        assert_eq!(
            hand_err(&ast, &pattern),
            (ERROR_TOO_MANY_CAPTURES, expected)
        );
    }
    // The maximum itself is fine.
    let ir = ir(&b"()".repeat(count));
    assert_eq!(ir.captures, 65535);
}

// ---- Names ----

#[test]
fn name_table_order_and_layout() {
    let ir = ir(b"(?<zeta>a)(?<alpha>b)(?<al>c)(?<Beta>d)(?<_x>e)");
    assert_eq!(
        names(&ir),
        [
            ("Beta".into(), 4),
            ("_x".into(), 5),
            ("al".into(), 3),
            ("alpha".into(), 2),
            ("zeta".into(), 1),
        ]
    );
    // Entry size: the longest name, a two-byte number and a NUL.
    assert_eq!(ir.names.entry_size(Width::W8), 8);
    assert_eq!(ir.names.entry_size(Width::W16), 7);
    assert_eq!(ir.names.len(), 5);
    let table = ir.names.to_bytes().unwrap();
    assert_eq!(table.len(), 5 * 8);
    assert_eq!(&table[..8], b"\x00\x04Beta\x00\x00");
    assert_eq!(&table[24..32], b"\x00\x02alpha\x00");
    assert!(!ir.facts.dupnames);

    // No names: an empty table with entry size 0.
    let ir = ir_with(b"(a)", 0, 0).unwrap();
    assert!(ir.names.is_empty());
    assert_eq!(ir.names.entry_size(Width::W8), 0);
}

#[test]
fn name_table_utf8_names() {
    let ir = ir_with("(?<é>a)(?<e>b)".as_bytes(), opt::UTF, 0).unwrap();
    assert_eq!(names(&ir), [("e".into(), 2), ("é".into(), 1)]);
    // The size counts code units.
    assert_eq!(ir.names.entry_size(Width::W8), 5);
}

#[test]
fn dupnames_allowed() {
    let ir = ir_with(b"(?<a>x)(?<b>y)(?<a>z)", opt::DUPNAMES, 0).unwrap();
    assert_eq!(
        names(&ir),
        [("a".into(), 1), ("a".into(), 3), ("b".into(), 2)]
    );
    assert!(ir.facts.dupnames);
    assert!(ir.names.has_duplicates());
}

#[test]
fn dupnames_disallowed() {
    // testoutput2:4654, :4658, :5953
    assert_eq!(
        err(b"(?P<x>eks)(?P<x>eccs)"),
        (ERROR_DUPLICATE_SUBPATTERN_NAME, 16)
    );
    assert_eq!(
        err(b"(?P<abc>abc(?P<def>def)(?P<abc>xyz))"),
        (ERROR_DUPLICATE_SUBPATTERN_NAME, 31)
    );
    assert_eq!(
        err(b"^((?P<A>a1)|(?P<A>a2)b)"),
        (ERROR_DUPLICATE_SUBPATTERN_NAME, 18)
    );
}

#[test]
fn dupnames_per_node_options() {
    // testoutput2:6147: (?J:...) allows duplicates only inside it. Built by
    // hand until inline options parse (#12):
    // ^(?P<A>a) (?J:(?P<B>b)(?P<B>c)) (?P<A>d)   (with x)
    let pattern = b"^(?P<A>a) (?J:(?P<B>b)(?P<B>c)) (?P<A>d)";
    let mut b = B::new();
    let circ = b.node(NodeKind::Assertion(Assertion::StartLine), 0, 1);
    let a = b.lit(b'a', 7);
    let ga = b.named("A", 5, a, 1, 9);
    b.options.compile = opt::DUPNAMES;
    let bb = b.lit(b'b', 20);
    let gb1 = b.named("B", 18, bb, 14, 22);
    let c = b.lit(b'c', 28);
    let gb2 = b.named("B", 26, c, 22, 30);
    let body = b.cat(vec![gb1, gb2], 14, 30);
    b.options.compile = 0;
    let scoped = b.group(
        GroupKind::ScopedOptions(OptionBits {
            compile: opt::DUPNAMES,
            extra: 0,
        }),
        body,
        10,
        31,
    );
    let d = b.lit(b'd', 38);
    let gd = b.named("A", 36, d, 32, 40);
    b.cat(vec![circ, ga, scoped, gd], 0, 40);
    assert_eq!(
        hand_err(&b.finish(), pattern),
        (ERROR_DUPLICATE_SUBPATTERN_NAME, 38)
    );
}

#[test]
fn branch_reset_names() {
    // testoutput2:10144: (?|(?<a>A)|(?<b>B))
    let pattern = b"(?|(?<a>A)|(?<b>B))";
    let build = |second: &str| {
        let mut b = B::new();
        let a = b.lit(b'A', 8);
        let ca = b.named("a", 6, a, 3, 10);
        let bb = b.lit(b'B', 16);
        let cb = b.named(second, 14, bb, 11, 18);
        let alt = b.alt(vec![ca, cb], 3, 18);
        b.group(GroupKind::BranchReset, alt, 0, 19);
        b.finish()
    };
    assert_eq!(
        hand_err(&build("b"), pattern),
        (ERROR_SUBPATTERN_NAMES_MISMATCH, 16)
    );
    // The same name on the same number is one entry.
    let ir = lower_hand(&build("a"), b"(?|(?<a>A)|(?<a>B))").unwrap();
    assert_eq!(names(&ir), [("a".into(), 1)]);
    assert!(!ir.facts.dupnames);
}

#[test]
fn too_many_names() {
    let mut pattern = Vec::new();
    for i in 0..10_000 {
        pattern.extend_from_slice(format!("(?<n{i}>)").as_bytes());
    }
    let ir = ir(&pattern);
    assert_eq!(ir.names.len(), 10_000);
    // Sorted as strings: n0, n1, n10, n100, ...
    assert_eq!(
        names(&ir)[..3],
        [("n0".into(), 1), ("n1".into(), 2), ("n10".into(), 11)]
    );

    let start = pattern.len();
    pattern.extend_from_slice(b"(?<x>)");
    assert_eq!(err(&pattern), (ERROR_TOO_MANY_NAMED_SUBPATTERNS, start + 5));
}

// ---- References ----

#[test]
fn forward_and_backward_references() {
    assert_eq!(
        snap(b"\\2(a)(b)"),
        "(cat (backref 2) (capture 1 'a') (capture 2 'b'))"
    );
    let ir = ir(b"(a)(b)\\2");
    assert_eq!(ir.facts.max_backref, 2);
    assert_eq!(
        ir.to_string(),
        "(cat (capture 1 'a') (capture 2 'b') (backref 2))"
    );
}

#[test]
fn bad_numbered_references() {
    // testoutput2:243, :344, :892, :896, :900
    assert_eq!(err(b"(ab\\2)"), (ERROR_BAD_SUBPATTERN_REFERENCE, 5));
    assert_eq!(
        err(b"(a)(b)(c)(d)(e)\\6"),
        (ERROR_BAD_SUBPATTERN_REFERENCE, 17)
    );
    assert_eq!(err(b"\\1"), (ERROR_BAD_SUBPATTERN_REFERENCE, 2));
    assert_eq!(err(b"\\2"), (ERROR_BAD_SUBPATTERN_REFERENCE, 2));
    assert_eq!(err(b"(a)|\\2"), (ERROR_BAD_SUBPATTERN_REFERENCE, 6));
    // The first bad reference in pattern order is reported.
    assert_eq!(err(b"\\3\\2(a)"), (ERROR_BAD_SUBPATTERN_REFERENCE, 2));
    // Name errors come from upstream's parse phase, so they win over an
    // earlier bad reference.
    assert_eq!(
        err(b"\\3(?<a>x)(?<a>y)"),
        (ERROR_DUPLICATE_SUBPATTERN_NAME, 14)
    );
}

#[test]
fn relative_references() {
    // (a)\g{-1}(b)\g{+1}(c)
    let pattern = b"(a)\\g{-1}(b)\\g{+1}(c)";
    let mut b = B::new();
    let a = b.lit(b'a', 1);
    let ca = b.cap(a, 0, 3);
    let r1 = b.backref(Reference::Relative(-1), 3, 9);
    let bb = b.lit(b'b', 10);
    let cb = b.cap(bb, 9, 12);
    let r2 = b.backref(Reference::Relative(1), 12, 18);
    let c = b.lit(b'c', 19);
    let cc = b.cap(c, 18, 21);
    b.cat(vec![ca, r1, cb, r2, cc], 0, 21);
    assert_eq!(
        hand(&b.finish(), pattern),
        "(cat (capture 1 'a') (backref 1) (capture 2 'b') (backref 3) (capture 3 'c'))"
    );

    // Inside a branch reset, relative to the rewound count:
    // (?|(a)|(b)\g{-1})
    let mut b = B::new();
    let a = b.lit(b'a', 4);
    let ca = b.cap(a, 3, 6);
    let bb = b.lit(b'b', 8);
    let cb = b.cap(bb, 7, 10);
    let r = b.backref(Reference::Relative(-1), 10, 16);
    let br2 = b.cat(vec![cb, r], 7, 16);
    let alt = b.alt(vec![ca, br2], 3, 16);
    b.group(GroupKind::BranchReset, alt, 0, 17);
    assert_eq!(
        hand(&b.finish(), b"(?|(a)|(b)\\g{-1})"),
        "(group (alt (capture 1 'a') (cat (capture 1 'b') (backref 1))))"
    );

    // A forward relative reference to a group that never comes.
    let mut b = B::new();
    let a = b.lit(b'a', 1);
    let ca = b.cap(a, 0, 3);
    let r = b.backref(Reference::Relative(1), 3, 9);
    b.cat(vec![ca, r], 0, 9);
    assert_eq!(
        hand_err(&b.finish(), b"(a)\\g{+1}"),
        (ERROR_BAD_SUBPATTERN_REFERENCE, 9)
    );
}

#[test]
fn named_references() {
    // (?<a>x)(?<a>y)\k<a>(?&a) with PCRE2_DUPNAMES
    let pattern = b"(?<a>x)(?<a>y)\\k<a>(?&a)";
    let mut b = B::new();
    b.options.compile = opt::DUPNAMES;
    let x = b.lit(b'x', 5);
    let g1 = b.named("a", 3, x, 0, 7);
    let y = b.lit(b'y', 12);
    let g2 = b.named("a", 10, y, 7, 14);
    let k = b.backref(Reference::Name(n("a", 17)), 14, 19);
    let r = b.recurse(Reference::Name(n("a", 22)), 19, 24);
    b.cat(vec![g1, g2, k, r], 0, 24);
    let ir = lower_hand(&b.finish(), pattern).unwrap();
    assert_eq!(
        ir.to_string(),
        "(cat (capture 1 'x') (capture 2 'y') (backref 1 2) (recurse 1))"
    );
    assert_eq!(ir.facts.max_backref, 2);
    assert!(ir.facts.has_recursion);

    // testoutput2:7351: ^(?P>abc)(?<abcd>xxx)
    let mut b = B::new();
    let circ = b.node(NodeKind::Assertion(Assertion::StartLine), 0, 1);
    let r = b.recurse(Reference::Name(n("abc", 5)), 1, 9);
    let x = b.lit(b'x', 17);
    let g = b.named("abcd", 12, x, 9, 21);
    b.cat(vec![circ, r, g], 0, 21);
    assert_eq!(
        hand_err(&b.finish(), b"^(?P>abc)(?<abcd>xxx)"),
        (ERROR_BAD_SUBPATTERN_REFERENCE, 5)
    );

    // testoutput2:8984: (?<abc>)(?&a)
    let mut b = B::new();
    let e = b.empty(7);
    let g = b.named("abc", 3, e, 0, 8);
    let r = b.recurse(Reference::Name(n("a", 11)), 8, 13);
    b.cat(vec![g, r], 0, 13);
    assert_eq!(
        hand_err(&b.finish(), b"(?<abc>)(?&a)"),
        (ERROR_BAD_SUBPATTERN_REFERENCE, 11)
    );

    // testoutput2:7971: ^(a)\g{aa}
    let mut b = B::new();
    let circ = b.node(NodeKind::Assertion(Assertion::StartLine), 0, 1);
    let a = b.lit(b'a', 2);
    let ca = b.cap(a, 1, 4);
    let k = b.backref(Reference::Name(n("aa", 7)), 4, 10);
    b.cat(vec![circ, ca, k], 0, 10);
    assert_eq!(
        hand_err(&b.finish(), b"^(a)\\g{aa}"),
        (ERROR_BAD_SUBPATTERN_REFERENCE, 7)
    );
}

#[test]
fn bad_recursions() {
    // testoutput2:4214: (?1)
    let mut b = B::new();
    b.recurse(Reference::Number(1), 0, 4);
    assert_eq!(
        hand_err(&b.finish(), b"(?1)"),
        (ERROR_BAD_SUBPATTERN_REFERENCE, 3)
    );

    // testoutput2:8107: x(?+1)y
    let mut b = B::new();
    let x = b.lit(b'x', 0);
    let r = b.recurse(Reference::Relative(1), 1, 6);
    let y = b.lit(b'y', 6);
    b.cat(vec![x, r, y], 0, 7);
    assert_eq!(
        hand_err(&b.finish(), b"x(?+1)y"),
        (ERROR_BAD_SUBPATTERN_REFERENCE, 5)
    );

    // testoutput2:9409: ^X(?5)(a)(?|(b)|(q))(c)(d)Y: the branch reset
    // leaves four groups.
    let pattern = b"^X(?5)(a)(?|(b)|(q))(c)(d)Y";
    let mut b = B::new();
    let circ = b.node(NodeKind::Assertion(Assertion::StartLine), 0, 1);
    let x = b.lit(b'X', 1);
    let r = b.recurse(Reference::Number(5), 2, 6);
    let a = b.lit(b'a', 7);
    let ca = b.cap(a, 6, 9);
    let bb = b.lit(b'b', 13);
    let cb = b.cap(bb, 12, 15);
    let q = b.lit(b'q', 17);
    let cq = b.cap(q, 16, 19);
    let alt = b.alt(vec![cb, cq], 12, 19);
    let reset = b.group(GroupKind::BranchReset, alt, 9, 20);
    let c = b.lit(b'c', 21);
    let cc = b.cap(c, 20, 23);
    let d = b.lit(b'd', 24);
    let cd = b.cap(d, 23, 26);
    let y = b.lit(b'Y', 26);
    b.cat(vec![circ, x, r, ca, reset, cc, cd, y], 0, 27);
    assert_eq!(
        hand_err(&b.finish(), pattern),
        (ERROR_BAD_SUBPATTERN_REFERENCE, 5)
    );

    // \g<2> is recorded after its closing delimiter.
    let mut b = B::new();
    b.recurse(Reference::Number(2), 0, 5);
    assert_eq!(
        hand_err(&b.finish(), b"\\g<2>"),
        (ERROR_BAD_SUBPATTERN_REFERENCE, 5)
    );

    // (?R) is always fine.
    let mut b = B::new();
    b.recurse(Reference::Number(0), 0, 4);
    assert_eq!(hand(&b.finish(), b"(?R)"), "(recurse 0)");
}

#[test]
fn group_lists() {
    // (*scs:(1,<n>)x)(a)(?<n>b): names expand to their groups.
    let pattern = b"(*scs:(1,<n>)x)(a)(?<n>b)";
    let mut b = B::new();
    let x = b.lit(b'x', 13);
    let scs = b.group(
        GroupKind::ScanSubstring {
            groups: vec![Reference::Number(1), Reference::Name(n("n", 10))],
        },
        x,
        0,
        15,
    );
    let a = b.lit(b'a', 16);
    let ca = b.cap(a, 15, 18);
    let bb = b.lit(b'b', 23);
    let cb = b.named("n", 21, bb, 18, 25);
    b.cat(vec![scs, ca, cb], 0, 25);
    let ir = lower_hand(&b.finish(), pattern).unwrap();
    assert_eq!(
        ir.to_string(),
        "(cat (scan-substring 1 2 'x') (capture 1 'a') (capture 2 'b'))"
    );
    // Only the numbered item counts toward BACKREFMAX, as upstream (#228).
    assert_eq!(ir.facts.max_backref, 1);

    // A missing group is reported where its item starts.
    let mut b = B::new();
    let x = b.lit(b'x', 11);
    let scs = b.group(
        GroupKind::ScanSubstring {
            groups: vec![Reference::Number(1), Reference::Number(3)],
        },
        x,
        0,
        13,
    );
    let a = b.lit(b'a', 14);
    let ca = b.cap(a, 13, 16);
    b.cat(vec![scs, ca], 0, 16);
    assert_eq!(
        hand_err(&b.finish(), b"(*scs:(1,3)x)(a)"),
        (ERROR_BAD_SUBPATTERN_REFERENCE, 9)
    );

    // (?1(2)): a recursion return list.
    let mut b = B::new();
    let r = b.node(
        NodeKind::Recurse(Box::new(Recurse {
            target: Reference::Number(1),
            returns: Some(vec![Reference::Number(2)]),
        })),
        0,
        7,
    );
    let a = b.lit(b'a', 8);
    let ca = b.cap(a, 7, 10);
    b.cat(vec![r, ca], 0, 10);
    assert_eq!(
        hand_err(&b.finish(), b"(?1(2))(a)"),
        (ERROR_BAD_SUBPATTERN_REFERENCE, 4)
    );
}

// ---- Conditions ----

#[test]
fn bad_condition_references() {
    // testoutput2:9008: (?(10))
    let mut b = B::new();
    let e = b.empty(6);
    b.cond(Condition::Group(Reference::Number(10)), e, 0, 7);
    assert_eq!(
        hand_err(&b.finish(), b"(?(10))"),
        (ERROR_BAD_SUBPATTERN_REFERENCE, 3)
    );

    // testoutput2:9004: (?(+10))
    let mut b = B::new();
    let e = b.empty(7);
    b.cond(Condition::Group(Reference::Relative(10)), e, 0, 8);
    assert_eq!(
        hand_err(&b.finish(), b"(?(+10))"),
        (ERROR_BAD_SUBPATTERN_REFERENCE, 4)
    );

    // testoutput2:584: (?(abc))
    let mut b = B::new();
    let e = b.empty(7);
    b.cond(Condition::Group(Reference::Name(n("abc", 3))), e, 0, 8);
    assert_eq!(
        hand_err(&b.finish(), b"(?(abc))"),
        (ERROR_BAD_SUBPATTERN_REFERENCE, 3)
    );

    // testoutput2:7620: (?('R')stuff)
    let mut b = B::new();
    let s = b.lit(b's', 7);
    b.cond(Condition::Group(Reference::Name(n("R", 4))), s, 0, 13);
    assert_eq!(
        hand_err(&b.finish(), b"(?('R')stuff)"),
        (ERROR_BAD_SUBPATTERN_REFERENCE, 4)
    );

    // testoutput2:6209: (?:(?(ZA)a|b)(?P<ZZ>X))+  -- the condition is
    // checked before the later group's body.
    let pattern = b"(?:(?(ZA)a|b)(?P<ZZ>X))+";
    let mut b = B::new();
    let a = b.lit(b'a', 9);
    let bb = b.lit(b'b', 11);
    let alt = b.alt(vec![a, bb], 9, 12);
    let cond = b.cond(Condition::Group(Reference::Name(n("ZA", 6))), alt, 3, 13);
    let x = b.lit(b'X', 21);
    let zz = b.named("ZZ", 18, x, 13, 23);
    let body = b.cat(vec![cond, zz], 3, 23);
    let g = b.group(GroupKind::NonCapture, body, 0, 24);
    b.node(
        NodeKind::Repeat(Repeat {
            child: g,
            min: 1,
            max: None,
            greed: Greed::Greedy,
        }),
        0,
        25,
    );
    assert_eq!(
        hand_err(&b.finish(), pattern),
        (ERROR_BAD_SUBPATTERN_REFERENCE, 6)
    );
}

#[test]
fn too_many_condition_branches() {
    // testoutput2:564: (a)(?(1)a|b|c)
    let pattern = b"(a)(?(1)a|b|c)";
    let mut b = B::new();
    let a = b.lit(b'a', 1);
    let ca = b.cap(a, 0, 3);
    let x = b.lit(b'a', 8);
    let y = b.lit(b'b', 10);
    let z = b.lit(b'c', 12);
    let alt = b.alt(vec![x, y, z], 8, 13);
    let cond = b.cond(Condition::Group(Reference::Number(1)), alt, 3, 14);
    b.cat(vec![ca, cond], 0, 14);
    assert_eq!(
        hand_err(&b.finish(), pattern),
        (ERROR_TOO_MANY_CONDITION_BRANCHES, 3)
    );

    // testoutput2:568: (?(?=a)a|b|c)
    let pattern = b"(?(?=a)a|b|c)";
    let mut b = B::new();
    let la = b.lit(b'a', 5);
    let look = b.group(
        GroupKind::Lookaround {
            direction: LookDirection::Ahead,
            negated: false,
            atomic: true,
        },
        la,
        2,
        7,
    );
    let x = b.lit(b'a', 7);
    let y = b.lit(b'b', 9);
    let z = b.lit(b'c', 11);
    let alt = b.alt(vec![x, y, z], 7, 12);
    b.cond(
        Condition::Assertion {
            callout: None,
            assertion: look,
        },
        alt,
        0,
        13,
    );
    assert_eq!(
        hand_err(&b.finish(), pattern),
        (ERROR_TOO_MANY_CONDITION_BRANCHES, 0)
    );

    // testoutput2:7640: ^(?(DEFINE) abc | xyz )  (with x)
    let pattern = b"^(?(DEFINE) abc | xyz ) ";
    let mut b = B::new();
    let circ = b.node(NodeKind::Assertion(Assertion::StartLine), 0, 1);
    let x = b.lit(b'a', 12);
    let y = b.lit(b'x', 18);
    let alt = b.alt(vec![x, y], 11, 22);
    let cond = b.cond(Condition::Define, alt, 1, 23);
    b.cat(vec![circ, cond], 0, 24);
    assert_eq!(
        hand_err(&b.finish(), pattern),
        (ERROR_DEFINE_TOO_MANY_BRANCHES, 4)
    );
}

#[test]
fn recursion_conditions() {
    // (?(R)a|b): no group named R, so a recursion test.
    let mut b = B::new();
    let a = b.lit(b'a', 5);
    let bb = b.lit(b'b', 7);
    let alt = b.alt(vec![a, bb], 5, 8);
    b.cond(Condition::Recursion(None), alt, 0, 9);
    assert_eq!(hand(&b.finish(), b"(?(R)a|b)"), "(cond R 'a' 'b')");

    // (?<R>x)(?(R)a): a group named R makes it a group test.
    let mut b = B::new();
    let x = b.lit(b'x', 5);
    let g = b.named("R", 3, x, 0, 7);
    let a = b.lit(b'a', 12);
    let cond = b.cond(Condition::Recursion(None), a, 7, 14);
    b.cat(vec![g, cond], 0, 14);
    let ir = lower_hand(&b.finish(), b"(?<R>x)(?(R)a)").unwrap();
    assert_eq!(ir.to_string(), "(cat (capture 1 'x') (cond set 1 'a'))");
    assert_eq!(ir.facts.max_backref, 1);

    // (a)(b)(?(R2)a) and (?(R3)a).
    let build = |num: u32, pattern: &[u8]| {
        let mut b = B::new();
        let a = b.lit(b'a', 1);
        let ca = b.cap(a, 0, 3);
        let bb = b.lit(b'b', 4);
        let cb = b.cap(bb, 3, 6);
        let body = b.lit(b'a', 6 + pattern.len() - 8);
        let cond = b.cond(
            Condition::Recursion(Some(Reference::Number(num))),
            body,
            6,
            pattern.len(),
        );
        b.cat(vec![ca, cb, cond], 0, pattern.len());
        b.finish()
    };
    assert_eq!(
        hand(&build(2, b"(a)(b)(?(R2)a)"), b"(a)(b)(?(R2)a)"),
        "(cat (capture 1 'a') (capture 2 'b') (cond R 2 'a'))"
    );
    assert_eq!(
        hand_err(&build(3, b"(a)(b)(?(R3)a)"), b"(a)(b)(?(R3)a)"),
        (ERROR_BAD_SUBPATTERN_REFERENCE, 9)
    );
    // The digits that pass the maximum are where the error is.
    assert_eq!(
        hand_err(&build(99999, b"(a)(b)(?(R99999)a)"), b"(a)(b)(?(R99999)a)"),
        (ERROR_SUBPATTERN_NUMBER_TOO_BIG, 14)
    );

    // (?(R&name)
    let mut b = B::new();
    let x = b.lit(b'x', 7);
    let g = b.named("abc", 3, x, 0, 9);
    let a = b.lit(b'a', 19);
    let cond = b.cond(
        Condition::Recursion(Some(Reference::Name(n("abc", 14)))),
        a,
        9,
        21,
    );
    b.cat(vec![g, cond], 0, 21);
    assert_eq!(
        hand(&b.finish(), b"(?<abc>x)(?(R&abc)a)"),
        "(cat (capture 1 'x') (cond R 1 'a'))"
    );
}

#[test]
fn other_conditions() {
    let version = |at_least: bool, major: u32, minor: u32| {
        let mut b = B::new();
        let a = b.lit(b'a', 0);
        let bb = b.lit(b'b', 0);
        let alt = b.alt(vec![a, bb], 0, 0);
        b.cond(
            Condition::Version {
                at_least,
                major,
                minor,
            },
            alt,
            0,
            0,
        );
        hand(&b.finish(), b"")
    };
    assert_eq!(version(true, 10, 40), "(cond VERSION true 'a' 'b')");
    assert_eq!(version(true, 10, 49), "(cond VERSION true 'a' 'b')");
    assert_eq!(version(true, 10, 50), "(cond VERSION false 'a' 'b')");
    assert_eq!(version(true, 9, 99), "(cond VERSION true 'a' 'b')");
    assert_eq!(version(true, 11, 0), "(cond VERSION false 'a' 'b')");
    assert_eq!(version(false, 10, 49), "(cond VERSION true 'a' 'b')");
    assert_eq!(version(false, 10, 48), "(cond VERSION false 'a' 'b')");

    // (?(DEFINE)(?<n>a))(?&n)
    let mut b = B::new();
    let a = b.lit(b'a', 15);
    let g = b.named("n", 13, a, 10, 17);
    let def = b.cond(Condition::Define, g, 0, 18);
    let r = b.recurse(Reference::Name(n("n", 21)), 18, 23);
    b.cat(vec![def, r], 0, 23);
    assert_eq!(
        hand(&b.finish(), b"(?(DEFINE)(?<n>a))(?&n)"),
        "(cat (cond DEFINE (capture 1 'a')) (recurse 1))"
    );
}

// ---- Wave-2 forms ----

/// Every wave-2 construct, built by hand, lowers.
#[test]
fn wave2_forms() {
    let mut b = B::new();
    let mut items = Vec::new();
    // (a)
    let a = b.lit(b'a', 0);
    items.push(b.cap(a, 0, 0));
    // (?>b)
    let x = b.lit(b'b', 0);
    items.push(b.group(GroupKind::Atomic, x, 0, 0));
    // (?<!c) and (*napla:d)
    let x = b.lit(b'c', 0);
    items.push(b.group(
        GroupKind::Lookaround {
            direction: LookDirection::Behind,
            negated: true,
            atomic: true,
        },
        x,
        0,
        0,
    ));
    let x = b.lit(b'd', 0);
    items.push(b.group(
        GroupKind::Lookaround {
            direction: LookDirection::Ahead,
            negated: false,
            atomic: false,
        },
        x,
        0,
        0,
    ));
    // (*sr:e) (*asr:f)
    let x = b.lit(b'e', 0);
    items.push(b.group(GroupKind::ScriptRun { atomic: false }, x, 0, 0));
    let x = b.lit(b'f', 0);
    items.push(b.group(GroupKind::ScriptRun { atomic: true }, x, 0, 0));
    // \1 \K
    items.push(b.backref(Reference::Number(1), 0, 0));
    items.push(b.node(NodeKind::ResetMatchStart, 0, 0));
    // (?C1)(?(?=g)h|i)
    let callout = b.node(
        NodeKind::Callout(Box::new(Callout {
            kind: CalloutKind::Number(1),
            pattern_position: 5,
            next_item_length: 6,
        })),
        0,
        0,
    );
    let g = b.lit(b'g', 0);
    let look = b.group(
        GroupKind::Lookaround {
            direction: LookDirection::Ahead,
            negated: false,
            atomic: true,
        },
        g,
        0,
        0,
    );
    let h = b.lit(b'h', 0);
    let i = b.lit(b'i', 0);
    let alt = b.alt(vec![h, i], 0, 0);
    items.push(b.cond(
        Condition::Assertion {
            callout: Some(callout),
            assertion: look,
        },
        alt,
        0,
        0,
    ));
    // (?1) (*MARK:m)(*THEN)(*ACCEPT)(?C"s")
    items.push(b.recurse(Reference::Number(1), 0, 0));
    items.push(b.node(
        NodeKind::Verb(Verb {
            kind: VerbKind::Mark,
            name: Some(vec![u32::from(b'm')].into()),
        }),
        0,
        0,
    ));
    items.push(b.node(
        NodeKind::Verb(Verb {
            kind: VerbKind::Then,
            name: None,
        }),
        0,
        0,
    ));
    items.push(b.node(
        NodeKind::Verb(Verb {
            kind: VerbKind::Accept,
            name: None,
        }),
        0,
        0,
    ));
    items.push(b.node(
        NodeKind::Callout(Box::new(Callout {
            kind: CalloutKind::String {
                delimiter: u32::from(b'"'),
                text: [u32::from(b's')].into(),
                offset: 0,
            },
            pattern_position: 0,
            next_item_length: 0,
        })),
        0,
        0,
    ));
    // j++ k{2,3}?
    let j = b.lit(b'j', 0);
    items.push(b.node(
        NodeKind::Repeat(Repeat {
            child: j,
            min: 1,
            max: None,
            greed: Greed::Possessive,
        }),
        0,
        0,
    ));
    let k = b.lit(b'k', 0);
    items.push(b.node(
        NodeKind::Repeat(Repeat {
            child: k,
            min: 2,
            max: Some(3),
            greed: Greed::Lazy,
        }),
        0,
        0,
    ));
    b.cat(items, 0, 0);
    let ir = lower_hand(&b.finish(), b"").unwrap();
    assert_eq!(
        ir.to_string(),
        "(cat (capture 1 'a') (atomic 'b') (lookbehind negative len 1..1 'c') \
         (lookahead non-atomic 'd') (script-run 'e') (atomic-script-run 'f') \
         (backref 1) \\K (cond assert (callout 1) (lookahead 'g') 'h' 'i') \
         (recurse 1) (*Mark:'m') (*Then) (*Accept) (callout \"'s'\") \
         (repeat {1,}+ 'j') (repeat {2,3}? 'k'))"
    );
    check_arena(&ir);
    let f = ir.facts;
    assert!(f.has_lookbehind && f.has_recursion && f.has_then && f.has_accept);
    assert!(f.has_reset_match_start);
    assert_eq!(f.max_backref, 1);
}

// ---- Option scoping and mode-dependent meanings ----

#[test]
fn option_dependent_meanings() {
    assert_eq!(snap(b"."), "dot");
    assert_eq!(snap_with(b".", opt::DOTALL, 0), "any");
    assert_eq!(snap_with(b"\\N", opt::DOTALL, 0), "dot");
    assert_eq!(snap(b"^$"), "(cat ^ $)");
    assert_eq!(snap_with(b"^$", opt::MULTILINE, 0), "(cat ^m $m)");
    assert_eq!(
        snap_with(b"^$", opt::MULTILINE | opt::ALT_CIRCUMFLEX, 0),
        "(cat ^m-alt $m)"
    );
    assert_eq!(snap_with(b"$", opt::DOLLAR_ENDONLY, 0), "$endonly");
    assert_eq!(snap(b"\\A\\z\\Z\\G\\b\\B"), "(cat \\A \\z \\Z \\G \\b \\B)");
    // PCRE2_UNGREEDY swaps greedy and lazy, not possessive.
    assert_eq!(
        snap_with(b"a*b*?c*+", opt::UNGREEDY, 0),
        "(cat (repeat {0,}? 'a') (repeat {0,} 'b') (repeat {0,}+ 'c'))"
    );
    assert_eq!(
        snap(b"a*b*?c*+"),
        "(cat (repeat {0,} 'a') (repeat {0,}? 'b') (repeat {0,}+ 'c'))"
    );
    // Caseless letters; other characters stay literal.
    assert_eq!(
        snap_with(b"aB1", opt::CASELESS, 0),
        "(cat (i 'a') (i 'B') '1')"
    );
}

#[test]
fn per_node_options() {
    // a(?i:b)c: only b is caseless (built by hand until #12).
    let mut b = B::new();
    let a = b.lit(b'a', 0);
    b.options.compile = opt::CASELESS;
    let bb = b.lit(b'b', 4);
    b.options.compile = 0;
    let g = b.group(
        GroupKind::ScopedOptions(OptionBits {
            compile: opt::CASELESS,
            extra: 0,
        }),
        bb,
        1,
        6,
    );
    let c = b.lit(b'c', 6);
    b.cat(vec![a, g, c], 0, 7);
    let ir = lower_hand(&b.finish(), b"a(?i:b)c").unwrap();
    assert_eq!(ir.to_string(), "(cat 'a' (group (i 'b')) 'c')");
    let bnode = ir
        .nodes
        .iter()
        .find(|n| matches!(n.kind, ir::NodeKind::CaselessLiteral(_)));
    assert_eq!(bnode.unwrap().options.compile, opt::CASELESS);

    // Option settings become nothing: a(?i) is 'a'; (?i) alone is empty;
    // as a branch it is an empty branch.
    let mut b = B::new();
    let a = b.lit(b'a', 0);
    let set = b.node(
        NodeKind::SetOptions(OptionBits {
            compile: opt::CASELESS,
            extra: 0,
        }),
        1,
        5,
    );
    b.cat(vec![a, set], 0, 5);
    assert_eq!(hand(&b.finish(), b"a(?i)"), "'a'");
    let mut b = B::new();
    b.node(NodeKind::SetOptions(OptionBits::default()), 0, 4);
    assert_eq!(hand(&b.finish(), b"(?i)"), "empty");
    let mut b = B::new();
    let set = b.node(NodeKind::SetOptions(OptionBits::default()), 0, 4);
    let x = b.lit(b'x', 5);
    b.alt(vec![set, x], 0, 6);
    let ir = lower_hand(&b.finish(), b"(?i)|x").unwrap();
    assert_eq!(ir.to_string(), "(alt empty 'x')");
    check_arena(&ir);
}

// ---- Sets ----

#[test]
fn character_types() {
    assert_eq!(
        snap(b"\\d\\D\\s\\w"),
        "(cat ['0'-'9'] [^'0'-'9'] [\\x{9}-\\x{d} \\x{20}] ['0'-'9' 'A'-'Z' '_' 'a'-'z'])"
    );
    // \h and \v are limited to the code units outside UTF mode.
    assert_eq!(snap(b"\\h"), "[\\x{9} \\x{20} \\x{a0}]");
    assert_eq!(
        snap_with(b"\\V", opt::UTF, 0),
        "[^\\x{a}-\\x{d} \\x{85} \\x{2028}-\\x{2029}]"
    );
    assert_eq!(snap(b"\\R\\X\\C"), "(cat \\R \\X \\C)");
    let ir = ir(b"\\X\\C\\n");
    assert!(ir.facts.has_property_or_grapheme && ir.facts.has_code_unit);
    assert!(ir.facts.has_cr_or_lf);
    assert!(!self::ir(b"a").facts.has_cr_or_lf);
}

#[test]
fn classes() {
    let class = |negated: bool, items: Vec<ClassItem>, compile: u32| {
        let mut b = B::new();
        b.options.compile = compile;
        b.node(NodeKind::Class(Class { negated, items }), 0, 1);
        hand(&b.finish(), b"[]")
    };
    assert_eq!(
        class(
            false,
            vec![
                ClassItem::Range {
                    first: u32::from(b'a'),
                    last: u32::from(b'c'),
                },
                ClassItem::CharType(CharType::Digit),
                ClassItem::Literal(u32::from(b'b')),
            ],
            0
        ),
        "['0'-'9' 'a'-'c']"
    );
    // A positive class of one character is that character.
    assert_eq!(class(false, vec![ClassItem::Literal(0x78)], 0), "'x'");
    assert_eq!(
        class(false, vec![ClassItem::Literal(0x78)], opt::CASELESS),
        "(i 'x')"
    );
    assert_eq!(class(true, vec![ClassItem::Literal(0x78)], 0), "[^'x']");
    // Caseless ranges fold.
    assert_eq!(
        class(
            false,
            vec![ClassItem::Range {
                first: u32::from(b'X'),
                last: u32::from(b'b'),
            }],
            opt::CASELESS
        ),
        "['A'-'B' 'X'-'b' 'x'-'z']"
    );
    // Negated types inside a class are complements.
    assert_eq!(
        class(false, vec![ClassItem::CharType(CharType::NotDigit)], 0),
        "[\\x{0}-'/' ':'-\\x{ff}]"
    );
    assert_eq!(
        class(
            false,
            vec![
                ClassItem::Posix {
                    negated: false,
                    class: PosixClass::Xdigit,
                },
                ClassItem::Posix {
                    negated: true,
                    class: PosixClass::Ascii,
                },
            ],
            0
        ),
        "['0'-'9' 'A'-'F' 'a'-'f' \\x{80}-\\x{ff}]"
    );
}

#[test]
fn posix_word_boundaries() {
    let mut b = B::new();
    let s = b.node(NodeKind::Assertion(Assertion::PosixWordStart), 0, 7);
    let e = b.node(NodeKind::Assertion(Assertion::PosixWordEnd), 7, 14);
    b.cat(vec![s, e], 0, 14);
    let ir = lower_hand(&b.finish(), b"[[:<:]][[:>:]]").unwrap();
    assert_eq!(
        ir.to_string(),
        "(cat (cat \\b (lookahead ['0'-'9' 'A'-'Z' '_' 'a'-'z'])) \
         (cat \\b (lookbehind len 1..1 ['0'-'9' 'A'-'Z' '_' 'a'-'z'])))"
    );
    assert!(ir.facts.has_lookbehind);
    check_arena(&ir);
}

// ---- Pattern-level facts ----

#[test]
fn pattern_level_facts() {
    let item = |kind| StartItem {
        kind,
        span: Span::default(),
    };
    let mut b = B::new();
    b.lit(b'a', 0);
    let mut ast = b.finish();
    let ir = lower_hand(&ast, b"a").unwrap();
    assert_eq!((ir.newline, ir.bsr), (2, 1));
    assert_eq!(ir.limits, ir::Limits::default());
    assert_eq!(ir.facts, ir::Facts::default());

    let opts = LowerOptions {
        pattern: b"a",
        newline: 5,
        bsr: 2,
        max_varlookbehind: 255,
        width: cg_pcre2_syntax::Width::W8,
    };
    let ir = lower(&ast, &opts).unwrap();
    assert_eq!((ir.newline, ir.bsr), (5, 2));
    assert!(!ir.facts.newline_set);

    ast.start_items = vec![
        item(StartItemKind::Newline(1)),
        item(StartItemKind::Newline(3)),
        item(StartItemKind::Bsr(2)),
        item(StartItemKind::LimitMatch(10)),
        item(StartItemKind::LimitMatch(5)),
        item(StartItemKind::LimitDepth(7)),
        item(StartItemKind::LimitHeap(0)),
        item(StartItemKind::NotEmpty),
        item(StartItemKind::NotEmptyAtStart),
        item(StartItemKind::NoJit),
    ];
    ast.options.compile = opt::UTF;
    let ir = lower(&ast, &opts).unwrap();
    assert_eq!((ir.newline, ir.bsr), (3, 2));
    assert_eq!(
        ir.limits,
        ir::Limits {
            heap: Some(0),
            match_limit: Some(5),
            depth: Some(7),
        }
    );
    assert!(ir.facts.newline_set && ir.facts.bsr_set);
    assert!(ir.facts.not_empty && ir.facts.not_empty_at_start && ir.facts.no_jit);
    assert_eq!(ir.options.compile, opt::UTF);
}

// ---- Robustness ----

#[test]
fn deep_nesting_does_not_recurse() {
    let depth = 50_000;
    let mut pattern = b"(".repeat(depth);
    pattern.push(b'a');
    pattern.extend(b")".repeat(depth));
    let opts = ParseOptions {
        parens_nest_limit: u32::MAX,
        ..ParseOptions::default()
    };
    let ast = parse(&pattern, &opts).unwrap();
    let ir = lower(&ast, &LowerOptions::new(&pattern)).unwrap();
    assert_eq!(ir.captures, 50_000);
    check_arena(&ir);
    let mut b = B::new();
    let mut node = b.lit(b'a', 0);
    for _ in 0..depth {
        node = b.node(
            NodeKind::Repeat(Repeat {
                child: node,
                min: 0,
                max: Some(1),
                greed: Greed::Greedy,
            }),
            0,
            0,
        );
    }
    let ir = lower_hand(&b.finish(), b"").unwrap();
    assert_eq!(ir.nodes.len(), depth + 1);
}

/// Negative: an AST that breaks its invariants is refused, never walked
/// forever or out of bounds.
#[test]
fn malformed_asts_are_refused() {
    let bad = (ERROR_INTERNAL_BAD_CODE, 0);
    let ast = |nodes: Vec<NodeKind>, root: usize| Ast {
        nodes: nodes
            .into_iter()
            .map(|kind| Node {
                kind,
                span: Span::default(),
                options: OptionBits::default(),
            })
            .collect(),
        root: NodeId::new(root),
        options: OptionBits::default(),
        start_items: Vec::new(),
    };
    let lit = || NodeKind::Literal(0x61);
    // No nodes, or a root outside the arena.
    assert_eq!(hand_err(&ast(vec![], 0), b""), bad);
    assert_eq!(hand_err(&ast(vec![lit()], 1), b""), bad);
    // A child after its parent, or itself.
    assert_eq!(
        hand_err(
            &ast(vec![NodeKind::Concat(vec![NodeId::new(1)]), lit()], 0),
            b""
        ),
        bad
    );
    assert_eq!(
        hand_err(&ast(vec![NodeKind::Concat(vec![NodeId::new(0)])], 0), b""),
        bad
    );
    // A child outside the arena.
    assert_eq!(
        hand_err(
            &ast(vec![lit(), NodeKind::Concat(vec![NodeId::new(7)])], 1),
            b""
        ),
        bad
    );
    // A shared child.
    assert_eq!(
        hand_err(
            &ast(
                vec![
                    lit(),
                    NodeKind::Concat(vec![NodeId::new(0), NodeId::new(0)])
                ],
                1
            ),
            b""
        ),
        bad
    );
    // A condition whose assertion comes after the group.
    let cond = NodeKind::Group(Box::new(Group {
        kind: GroupKind::Conditional(Condition::Assertion {
            callout: None,
            assertion: NodeId::new(2),
        }),
        child: NodeId::new(0),
    }));
    assert_eq!(hand_err(&ast(vec![lit(), cond, lit()], 1), b""), bad);
    // Error offsets never pass the end of the pattern.
    let mut b = B::new();
    b.backref(Reference::Number(3), 100, 200);
    assert_eq!(
        hand_err(&b.finish(), b"\\3"),
        (ERROR_BAD_SUBPATTERN_REFERENCE, 2)
    );
}

/// Inline options through the parser (#12): option scoping reaches the
/// IR per node.
#[test]
fn inline_options_through_the_parser() {
    // testoutput2:6147
    assert_eq!(
        err_with(
            b"^(?P<A>a) (?J:(?P<B>b)(?P<B>c)) (?P<A>d)",
            opt::EXTENDED,
            0
        ),
        (ERROR_DUPLICATE_SUBPATTERN_NAME, 38)
    );
    let ir = ir(b"(?J)(?<a>x)(?<a>y)");
    assert_eq!(names(&ir), [("a".into(), 1), ("a".into(), 2)]);
    assert_eq!(snap(b"a(?i:b)c"), "(cat 'a' (group (i 'b')) 'c')");
    assert_eq!(snap(b"a(?i)b|c"), "(alt (cat 'a' (i 'b')) (i 'c'))");
    assert_eq!(snap(b"(?s).(?-s)."), "(cat any dot)");
    assert_eq!(
        snap(b"(?U)a*(?-U)b*"),
        "(cat (repeat {0,}? 'a') (repeat {0,} 'b'))"
    );
}

// ---- Conditional group checks (issue #91) ----
//
// Each expectation was checked against PCRE2 10.49's `pcre2test`.

#[test]
fn too_many_branches_at_the_running_offset() {
    // The offset of the last item of the enclosing branch that carries
    // one in upstream's compile phase, else 0.
    for (pattern, offset) in [
        (&b"(a)(?(1)b|c|d)"[..], 3),
        (b"(?(?=a)b|c|d)", 0),
        (b"(a)\\1(?(?=a)b|c|d)", 5),
        // A backreference below 10 is where its first occurrence ended.
        (b"(a)\\1x\\1(?(?=a)b|c|d)", 5),
        (b"(a)\\1+(?(?=a)b|c|d)", 5),
        (b"(a)(b)(c)(d)(e)(f)(g)(h)(i)(j)\\10(?(?=a)b|c|d)", 33),
        (b"(a)\\g{-1}(?(?=a)b|c|d)", 9),
        (b"(a)\\g1(?(?=a)b|c|d)", 6),
        (b"(?<n>a)\\k<n>(?(?=a)b|c|d)", 10),
        (b"(?<x>a)(?P=x)(?(?=a)b|c|d)", 11),
        // Calls: after the number or R, the name, or \g<..>'s delimiter.
        (b"(a)(?1)(?(?=a)b|c|d)", 6),
        (b"(a)(?R)(?(?=a)b|c|d)", 6),
        (b"(a)(?+1)(?(?=a)b|c|d)()", 7),
        (b"(a)(?1(1))(?(?=a)b|c|d)", 6),
        (b"(?<n>a)(?&n)(?(?=a)b|c|d)", 10),
        (b"(?<x>a)(?P>x)(?(?=a)b|c|d)", 11),
        (b"(a)\\g<1>(?(?=a)b|c|d)", 8),
        // A string callout: its delimiter. A numbered one sets nothing.
        (b"(a)\\1x(?C\"s\")(?(?=a)b|c|d)", 9),
        (b"(a)(?C{x})(?(?=a)b|c|d)", 6),
        (b"(a)(?C1)(?(?=a)b|c|d)", 0),
        // A condition's string callout is in the group's first branch
        // (#335); later branches start at 0.
        (b"(?(?C'')(?!)(?(?!)||)|)", 5),
        (b"(?(?C'')(?!)(?(?C'')(?!)||)|)", 5),
        (b"(?(?C{x})(?=a)a(?(?=a)b|c|d)|e)", 5),
        (b"(?(?C'')(?!)(?(?!)||))", 5),
        (b"(?(?C'')(?!)x|(?(?!)||))", 0),
        (b"(?(?C1)(?!)(?(?C1)(?!)||)|)", 0),
        (b"(?(?!)(?(?C'')(?!)||)|)", 0),
        (b"(?(?C'')(?!)||)", 0),
        (b"a(?C1)(?(?=a)b|c|d)", 0),
        (b"(a)(*MARK:x)(?(?=a)b|c|d)", 0),
        (b"(a)(*scan_substring:(1)a)(?(?=a)b|c|d)", 0),
        // A group is a branch of its own; each alternative starts at 0.
        (b"(a)\\1(?:x)(?(?=a)b|c|d)", 5),
        (b"(a)(?:\\1|(?(?=a)b|c|d))", 0),
        (b"(a)\\1(?|(?(?=a)b|c|d))", 0),
        (b"(?(?=a)(?(?=b)x|y|z)|c|d)", 0),
        // Conditions: (?(n) is its `(`, the others set nothing.
        (b"(a)(?(-1)b|c|d)", 4),
        (b"(a)(?(+1)b|c|d)()", 4),
        (b"(a)(?(1)b|c|d)(?(1)b|c|d)", 3),
        (b"(?(VERSION>=10.0)a|b|c)", 0),
        (b"x(?(VERSION>=10.0)a|b|c)", 0),
        (b"\\d(?(R)a|b|c)", 0),
        (b"(?(R&x)a|b|c)(?<x>)", 0),
        (b"(?<x>)(?(<x>)a|b|c)", 0),
        (b"(?(R1)a|b|c)()", 0),
    ] {
        assert_eq!(
            err(pattern),
            (ERROR_TOO_MANY_CONDITION_BRANCHES, offset),
            "{:?}",
            String::from_utf8_lossy(pattern)
        );
    }
    assert_eq!(
        err(b"ab(?(DEFINE)a|b)"),
        (ERROR_DEFINE_TOO_MANY_BRANCHES, 5)
    );
    assert_eq!(
        err(b"(a)(?(DEFINE)b|c|d)"),
        (ERROR_DEFINE_TOO_MANY_BRANCHES, 6)
    );
}

#[test]
fn branch_errors_come_last() {
    // Upstream checks branches in its real compile pass, after the length
    // pass has found any reference error anywhere in the pattern.
    assert_eq!(
        err(b"(?(DEFINE)a|b)(?2)"),
        (ERROR_BAD_SUBPATTERN_REFERENCE, 17)
    );
    assert_eq!(err(b"(?(1)a|b|c)(?2)"), (ERROR_BAD_SUBPATTERN_REFERENCE, 2));
    assert_eq!(err(b"(?2)(?(1)a|b|c)"), (ERROR_BAD_SUBPATTERN_REFERENCE, 3));
    assert_eq!(
        err(b"(a)(?(1)(?3)|b|c)"),
        (ERROR_BAD_SUBPATTERN_REFERENCE, 11)
    );
    assert_eq!(
        err(b"(?(?=(?3))b|c|d)"),
        (ERROR_BAD_SUBPATTERN_REFERENCE, 8)
    );
    assert_eq!(
        err(b"(a)(?P=x)(?(?=a)b|c|d)"),
        (ERROR_BAD_SUBPATTERN_REFERENCE, 7)
    );
    assert_eq!(
        err(b"(?(R99999)a)(?(1)a|b|c)"),
        (ERROR_SUBPATTERN_NUMBER_TOO_BIG, 8)
    );
    assert_eq!(
        err(b"(?(?=a)a|b|c)(?(R99999)a)"),
        (ERROR_SUBPATTERN_NUMBER_TOO_BIG, 21)
    );
    // The inner group closes first.
    assert_eq!(
        err(b"(a)(?(?=a)(?(1)x|y|z)|c|d)"),
        (ERROR_TOO_MANY_CONDITION_BRANCHES, 10)
    );
}

#[test]
fn recursion_number_conditions() {
    // testoutput2: the digit that passes 65535, counted from the R.
    assert_eq!(
        err(b"((?(R8000000000)))"),
        (ERROR_SUBPATTERN_NUMBER_TOO_BIG, 9)
    );
    // Leading zeros are digits of the name.
    assert_eq!(err(b"(?(R012)a)"), (ERROR_BAD_SUBPATTERN_REFERENCE, 3));
    assert_eq!(
        err(b"(?(R00000000000000000001)a)"),
        (ERROR_BAD_SUBPATTERN_REFERENCE, 3)
    );
    assert_eq!(
        snap(b"(a)(?(R01)b)"),
        "(cat (capture 1 'a') (cond R 1 'b'))"
    );
}
