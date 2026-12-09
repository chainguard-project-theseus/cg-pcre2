//! Lookbehind lengths (issue #25): the lengths recorded on lookbehind
//! nodes, and every lookbehind error with upstream's code and offset.
//!
//! Expected errors come from PCRE2 10.49: the ones that cite a
//! `testoutput2` line are upstream's own tests, and the rest were checked
//! against `pcre2test` 10.49.
#![allow(clippy::unwrap_used, clippy::panic)]

use cg_pcre2_syntax::codes::*;
use cg_pcre2_syntax::ir::{Ir, Length, LookDirection, LowerOptions, NodeKind, lower};
use cg_pcre2_syntax::parse::{ParseError, ParseOptions, opt, parse};

// ---- Helpers ----

fn lower_with(pattern: &[u8], options: u32, max_varlookbehind: u32) -> Result<Ir, ParseError> {
    let parse_options = ParseOptions {
        options,
        parens_nest_limit: 100_000,
        ..ParseOptions::default()
    };
    let ast = parse(pattern, &parse_options)
        .unwrap_or_else(|e| panic!("{:?}: parse error {e:?}", String::from_utf8_lossy(pattern)));
    let opts = LowerOptions {
        max_varlookbehind,
        ..LowerOptions::new(pattern)
    };
    lower(&ast, &opts)
}

fn ok_with(pattern: &[u8], options: u32) -> Ir {
    lower_with(pattern, options, 255)
        .unwrap_or_else(|e| panic!("{:?}: {e:?}", String::from_utf8_lossy(pattern)))
}

fn ok(pattern: &[u8]) -> Ir {
    ok_with(pattern, 0)
}

fn err_with(pattern: &[u8], options: u32, max_varlookbehind: u32) -> (i32, usize) {
    match lower_with(pattern, options, max_varlookbehind) {
        Ok(ir) => panic!(
            "{:?}: expected an error, got {ir}",
            String::from_utf8_lossy(pattern)
        ),
        Err(ParseError { code, offset }) => (code, offset),
    }
}

fn err(pattern: &[u8]) -> (i32, usize) {
    err_with(pattern, 0, 255)
}

/// Each lookbehind's (length, branch lengths), in pattern order.
type Looks = Vec<(Option<Length>, Vec<Length>)>;

fn looks(ir: &Ir) -> Looks {
    let mut found: Vec<_> = ir
        .nodes
        .iter()
        .filter_map(|n| match &n.kind {
            NodeKind::Lookaround(l) if l.direction == LookDirection::Behind => {
                Some((n.span.start, l.length, l.branches.to_vec()))
            }
            _ => None,
        })
        .collect();
    found.sort_by_key(|f| f.0);
    found.into_iter().map(|(_, l, b)| (l, b)).collect()
}

fn len(min: u32, max: u32) -> Length {
    Length { min, max }
}

/// A measured lookbehind with these branch (min, max) lengths.
fn lb(min: u32, max: u32, branches: &[(u32, u32)]) -> (Option<Length>, Vec<Length>) {
    (
        Some(len(min, max)),
        branches.iter().map(|&(a, b)| len(a, b)).collect(),
    )
}

/// One lookbehind, every branch fixed at its own length.
fn fixed(branches: &[u32]) -> Looks {
    let min = *branches.iter().min().unwrap();
    let max = *branches.iter().max().unwrap();
    vec![lb(
        min,
        max,
        &branches.iter().map(|&b| (b, b)).collect::<Vec<_>>(),
    )]
}

// ---- Lengths ----

#[test]
fn fixed_lengths() {
    for (pattern, length) in [
        (&b"(?<=abc)"[..], 3),
        (b"(?<!a.[bc]\\d)", 4),
        (b"(?<=)", 0),
        (b"(?<=\\b^$a)", 1),
        (b"(?<=a{3}(?:bc){2})", 7),
        (b"(?<=a{0}b)", 1),
        (b"(?<=a(?>bc)(?:d)(e))", 5),
        (b"(?<=ab(?=c+)d)", 3),
        (b"(?<=(?=a)*b)", 1),
        (b"(?<=a(*COMMIT)(*MARK:x)(?C1)b)", 2),
        (b"(?<=(?(DEFINE)a+)bc)", 2),
        (b"(?<=(*ACCEPT){3}a)", 1),
        (b"(?<=a(*FAIL)b+)", 1),
        (b"(?<=a(*ACCEPT)\\X)", 1),
        (b"(?<=(*scs:(1)a+)b)(c)", 1),
        (b"(?<=\\C)", 1),
        (b"(?<=\\p{L}\\N)", 2),
        // A conditional group without a "no" branch has the length of
        // its "yes" branch, as upstream.
        (b"(a)?(?<=(?(1)bc))d", 2),
        (b"(?<=(?(?=x)bc))d", 2),
    ] {
        let p = String::from_utf8_lossy(pattern);
        assert_eq!(looks(&ok(pattern)), fixed(&[length]), "{p}");
    }
    // [[:>:]] is \b(?<=\w).
    assert_eq!(looks(&ok(b"[[:>:]]")), fixed(&[1]));
}

#[test]
fn alternatives_of_different_fixed_lengths() {
    assert_eq!(looks(&ok(b"(?<=a|bc)")), fixed(&[1, 2]));
    assert_eq!(looks(&ok(b"(?<!abc|d|)")), fixed(&[3, 1, 0]));
    // A group of fixed alternatives of different lengths makes the branch
    // variable.
    assert_eq!(
        looks(&ok(b"(?<=(?(VERSION>=10.0)ab|c))")),
        vec![lb(1, 2, &[(1, 2)])]
    );
    assert_eq!(looks(&ok(b"(?<=(?(R)ab|c))")), vec![lb(1, 2, &[(1, 2)])]);
    assert_eq!(looks(&ok(b"(?<=x(?:a|bc))")), vec![lb(2, 3, &[(2, 3)])]);
}

#[test]
fn bounded_variable_lengths() {
    assert_eq!(looks(&ok(b"(?<=a?)")), vec![lb(0, 1, &[(0, 1)])]);
    assert_eq!(looks(&ok(b"(?<=\\R)")), vec![lb(1, 2, &[(1, 2)])]);
    assert_eq!(
        looks(&ok(b"(?<=\\R{2}ab|cd)")),
        vec![lb(2, 6, &[(2, 6), (2, 2)])]
    );
    // Every branch of a variable lookbehind tries down to the shortest
    // length of the whole body, as upstream's OP_VREVERSE.
    assert_eq!(
        looks(&ok(b"(?<=ab?|c{1,3}|defg)")),
        vec![lb(1, 4, &[(1, 2), (1, 3), (1, 4)])]
    );
    // (*ACCEPT) ends a branch for measuring, so the shortest length can be
    // below what the rest of the branch needs.
    assert_eq!(
        looks(&ok(b"(?<=x(?:(*ACCEPT)|y)z|w{1,5})")),
        vec![lb(1, 5, &[(1, 3), (1, 5)])]
    );
    // Up to max_varlookbehind.
    let p = b"(?<=\\d{1,255})X";
    assert_eq!(
        looks(&lower_with(p, 0, 255).unwrap()),
        vec![lb(1, 255, &[(1, 255)])]
    );
    let p = b"(?<=(\\d{1,256}))X";
    assert_eq!(
        looks(&lower_with(p, 0, 256).unwrap()),
        vec![lb(1, 256, &[(1, 256)])]
    );
    // A fixed lookbehind is not limited by max_varlookbehind.
    let ir = lower_with(b"12345(?<=abc)X", 0, 0).unwrap();
    assert_eq!(looks(&ir), fixed(&[3]));
    let ir = lower_with(b"(?<=a{300}|b)", 0, 0).unwrap();
    assert_eq!(looks(&ir), fixed(&[300, 1]));
}

#[test]
fn nested_lookbehinds() {
    // Each is measured on its own; the inner one adds nothing.
    assert_eq!(
        looks(&ok(b"(?<=a(?<=bcd|e))")),
        vec![lb(1, 1, &[(1, 1)]), lb(1, 3, &[(3, 3), (1, 1)])]
    );
    // A lookbehind inside a lookahead inside a lookbehind.
    assert_eq!(
        looks(&ok(b"(?<=a(?=b+(?<=cd)))")),
        vec![lb(1, 1, &[(1, 1)]), lb(2, 2, &[(2, 2)])]
    );
    // One in a lookahead outside any lookbehind.
    assert_eq!(looks(&ok(b"(?=a(?<=bc))")), fixed(&[2]));
    // A condition's assertion.
    assert_eq!(looks(&ok(b"(?(?<=ab)c|d)")), fixed(&[2]));
}

#[test]
fn lookbehinds_upstream_never_measures() {
    // After (*ACCEPT) in a branch, and inside (?(DEFINE) within a
    // lookbehind, upstream measures nothing; those keep no length.
    assert_eq!(
        looks(&ok(b"(?<=a(*ACCEPT)(?<=b+))c")),
        vec![lb(1, 1, &[(1, 1)]), (None, vec![])]
    );
    assert_eq!(
        looks(&ok(b"(?<=(?(DEFINE)(?<A>(?<=bc))))x(?&A)")),
        vec![lb(0, 0, &[(0, 0)]), (None, vec![])]
    );
}

#[test]
fn through_subroutine_calls_and_backreferences() {
    assert_eq!(looks(&ok(b"(?<=a(?1))(b|cd)")), vec![lb(2, 3, &[(2, 3)])]);
    assert_eq!(looks(&ok(b"(?<=(?1)x)(ab|c)")), vec![lb(2, 3, &[(2, 3)])]);
    assert_eq!(looks(&ok(b"(?<=(?&n)x)(?<n>ab)")), fixed(&[3]));
    // A call inside the called group, to another group.
    assert_eq!(looks(&ok(b"(?<=(?2))(a)(b(?1))")), fixed(&[2]));
    assert_eq!(looks(&ok(b"(?<=(?2))(a)(b(?3))(c(?1))")), fixed(&[3]));
    // A backreference has the length of its group.
    assert_eq!(looks(&ok(b"(a)(?<=\\1)")), fixed(&[1]));
    assert_eq!(looks(&ok(b"(ab|c)(?<=\\1)")), vec![lb(1, 2, &[(1, 2)])]);
    assert_eq!(looks(&ok(b"(?<=(?<A>a)\\k<A>)")), fixed(&[2]));
    // A group measured through a call is cached: its lookbehinds still get
    // their lengths.
    let ir = ok(b"(?<=(?1)(?1))(a(?<=bc))");
    assert_eq!(looks(&ir), vec![lb(2, 2, &[(2, 2)]), lb(2, 2, &[(2, 2)])]);
}

#[test]
fn lengths_print() {
    assert_eq!(
        ok(b"(?<=a|bc)").to_string(),
        "(lookbehind len 1..2 (alt 'a' (cat 'b' 'c')))"
    );
}

// ---- Errors ----

#[test]
fn not_fixed_length() {
    for (pattern, offset) in [
        // testoutput2:499, 749, 753, 976
        (&b"abc(?<=a+)b"[..], 3),
        (b"(?<=ab(c+)d)ef", 0),
        (b"(?<=ab(?<=c+)d)ef", 6),
        (b"(?<=x+)y", 0),
        // testoutput2:11015
        (b"(?<=(abc)+)X", 0),
        (b"(?<=a{1,})", 0),
        (b"(?<=(*ACCEPT)*)", 0),
        (b"(?<=(?<=a)*b)", 0),
        (b"(?<=(?:)*b)", 0),
        (b"(?<=(?:a{65535}){2,})", 0),
        (b"(?<=(?:\\X)*)", 0),
        (b"(?<=\\X|\\C)", 0),
        (b"(?<*a+)", 0),
        (b"(?<=a(?=b+(?<=c+)))", 10),
        (b"(?<=(?(?<=x+)a|b))", 6),
        (b"x(?<=a)(?(?<=a+)b)", 9),
        // Alpha forms: three before the colon, as upstream.
        (b"x(*positive_lookbehind:a+)", 19),
        (b"x(*plb:a+)", 3),
        (b"x(*nla:a+)(*naplb:b+)", 14),
    ] {
        let p = String::from_utf8_lossy(pattern);
        assert_eq!(
            err(pattern),
            (ERROR_LOOKBEHIND_NOT_FIXED_LENGTH, offset),
            "{p}"
        );
    }
    // testoutput5:4236
    assert_eq!(
        err_with(b"a(?<=A\\XB)", opt::UTF, 255),
        (ERROR_LOOKBEHIND_NOT_FIXED_LENGTH, 1)
    );
}

#[test]
fn not_fixed_through_references() {
    for (pattern, offset) in [
        // testoutput2:10002, 10006, 10010, 10018
        (&b"(a)(?<=b+(?1))"[..], 3),
        (b"(a+)(?<=b(?1))", 4),
        (b"(a(?<=b(?1)))", 2),
        (b"(?<=b(?1))xyz(b+)pqrstuvew", 0),
        // testoutput2:16612: backreferences when the pattern has (?|
        (b"(?|([ab]))...(?<=\\1)z", 13),
        // testoutput2:16622: recursion through backreferences
        (b"(a\\2)(b\\1)(?<=\\2)", 10),
        // testoutput2:16718: (?0)
        (b"()(?<=(?0))", 2),
        // testoutput2:18658
        (b"(\\2)((?=(?<=\\1)))", 8),
        // testoutput2:19049: a group in (?(DEFINE) still has its length
        (b"(?<=X(?(DEFINE)(.*))(?1)).", 0),
        // A 10.47 return list.
        (b"(?<=(?1(2)))(a)(b)", 0),
        // A duplicated name.
        (b"(?J)(?<=(?<A>a)\\k<A>)(?<A>b)", 4),
        // The error inside a called group is at the innermost lookbehind.
        (b"(?<=a(?1)b)(c(?<=d+))", 13),
        (b"(?<=a(?1))(b(?<=\\X))", 12),
        (b"(?<=(?1))(\\X)", 0),
        (b"(?<=((?1)))", 0),
    ] {
        let p = String::from_utf8_lossy(pattern);
        assert_eq!(
            err(pattern),
            (ERROR_LOOKBEHIND_NOT_FIXED_LENGTH, offset),
            "{p}"
        );
    }
    // testoutput2:16637
    assert_eq!(
        err_with(b"(?<A>[ab])...(?<=\\k'A')(?<A>)z", opt::DUPNAMES, 255),
        (ERROR_LOOKBEHIND_NOT_FIXED_LENGTH, 13)
    );
    // PCRE2_MATCH_UNSET_BACKREF makes any backreference variable.
    assert_eq!(
        err_with(b"(a)(?<=\\1)", opt::MATCH_UNSET_BACKREF, 255),
        (ERROR_LOOKBEHIND_NOT_FIXED_LENGTH, 3)
    );
}

// Negative: recursion through groups inside a lookbehind ends with an
// error, never a loop or a stack overflow.
#[test]
fn mutual_recursion_is_an_error() {
    for (pattern, offset) in [
        (&b"(?<=(?1))(a(?2))(b(?1))"[..], 0),
        // testoutput2:15150
        (b"(?<=()((?3))((?2)))", 0),
        (b"(?<=(?1))((?2)|x)(y(?1)|z)", 0),
        (b"x(?<=(?1))((?2))((?3))((?1))", 1),
        // testoutput2:15445
        (
            b"(?=!((?2)(?))({8(?<=(?1){29}8bbbb\\x16\\xd\\xc6^($(\\xa9H4){4}h}?1)B))\\x15')",
            16,
        ),
    ] {
        let p = String::from_utf8_lossy(pattern);
        assert_eq!(
            err(pattern),
            (ERROR_LOOKBEHIND_NOT_FIXED_LENGTH, offset),
            "{p}"
        );
    }
    // A long chain of calls, each group calling the next and the last
    // calling the first.
    let n = 1500;
    let mut p = String::from("(?<=(?1))");
    for i in 1..=n {
        let next = if i == n { 1 } else { i + 1 };
        p.push_str(&format!("(a(?{next}))"));
    }
    assert_eq!(err(p.as_bytes()), (ERROR_LOOKBEHIND_NOT_FIXED_LENGTH, 0));
}

#[test]
fn backslash_c_in_utf_mode() {
    // In UTF mode `\C` does not parse (ABI-031), so the lookbehind check
    // (testoutput22-8:20, error 136) is not reached: error 185 at the
    // offset after the `\C`.
    let parse_err = |p: &[u8], options| {
        let po = ParseOptions {
            options,
            ..ParseOptions::default()
        };
        parse(p, &po).map(|_| ()).unwrap_err()
    };
    for (p, options, offset) in [
        (&b"(?<=ab\\Cde)X"[..], opt::UTF, 8),
        (b"(?<=\\C|\\X)", opt::UTF, 6),
        (b"xy(?<=a(?=(?<=\\C)))", opt::UTF, 16),
        (b"(*UTF)(?<=\\C)", 0, 12),
    ] {
        assert_eq!(
            parse_err(p, options),
            ParseError {
                code: ERROR_BACKSLASH_C_LIBRARY_DISABLED,
                offset
            },
            "{:?}",
            String::from_utf8_lossy(p)
        );
    }
}

#[test]
fn too_long() {
    for (pattern, offset) in [
        // testoutput2:16076, 18479, 18484, 19317
        (&b"(?<!a{65535}a{5})x"[..], 0),
        (b"( {32742} {42})(?<!\\1{65481})", 15),
        (b"(X{65535})(?<=\\1{32770})", 10),
        (b"(?<!( {65054}){9,44965})", 0),
        (b"(?<!( {65054}){0,44965})", 0),
        // The group is added before {0} takes it out again, as upstream.
        (b"(?<=x(?:a{65535}){0})", 0),
        (b"(?<=x(?:a{65535})*)", 0),
    ] {
        let p = String::from_utf8_lossy(pattern);
        assert_eq!(err(pattern), (ERROR_LOOKBEHIND_TOO_LONG, offset), "{p}");
    }
    assert_eq!(looks(&ok(b"(?<=(?:a{65535}){0}b)")), fixed(&[1]));
    assert_eq!(looks(&ok(b"(?<!a{65535})")), fixed(&[65535]));
}

#[test]
fn max_var_lookbehind_exceeded() {
    // testoutput2:19302, 19311
    assert_eq!(
        err(b"12345(?<=\\d{1,256})X"),
        (ERROR_MAX_VAR_LOOKBEHIND_EXCEEDED, 5)
    );
    assert_eq!(
        err_with(b"12345(?<=a?bc)X", 0, 0),
        (ERROR_MAX_VAR_LOOKBEHIND_EXCEEDED, 5)
    );
    assert_eq!(
        err(b"(?<=a{1,300})"),
        (ERROR_MAX_VAR_LOOKBEHIND_EXCEEDED, 0)
    );
    assert_eq!(
        err(b"(?<=a|bb)(?<=a{1,300})"),
        (ERROR_MAX_VAR_LOOKBEHIND_EXCEEDED, 9)
    );
    // Lookbehinds are checked in order: the first error wins.
    assert_eq!(
        err(b"(?<=a{1,300})(?<=b+)"),
        (ERROR_MAX_VAR_LOOKBEHIND_EXCEEDED, 0)
    );
    assert_eq!(
        err(b"(?<=b+)(?<=a{1,300})"),
        (ERROR_LOOKBEHIND_NOT_FIXED_LENGTH, 0)
    );
    assert_eq!(
        err_with(b"(?<=\\d{1,256})", 0, 255),
        (ERROR_MAX_VAR_LOOKBEHIND_EXCEEDED, 0)
    );
}

#[test]
fn too_complicated() {
    // Upstream measures at most 2001 branches in a pattern.
    let p = "(?<=a)".repeat(2001);
    assert_eq!(looks(&ok(p.as_bytes())).len(), 2001);
    let p = "(?<=a)".repeat(2002);
    assert_eq!(err(p.as_bytes()), (ERROR_LOOKBEHIND_TOO_COMPLICATED, 12006));
    let p = format!("{}(?<=a)(?<=a)", "(?<=a|b)".repeat(1000));
    assert_eq!(err(p.as_bytes()), (ERROR_LOOKBEHIND_TOO_COMPLICATED, 8006));
    // The lookbehind [[:>:]] stands for has offset 0.
    let p = "[[:>:]]".repeat(2002);
    assert_eq!(err(p.as_bytes()), (ERROR_LOOKBEHIND_TOO_COMPLICATED, 0));
    // testoutput2:16152: (?| turns the cache off, so the calls are
    // exponential.
    let p = b"(?|()|())(?<=a()\n\
        ((?-2)(?-2))((?-2)(?-2))((?-2)(?-2))((?-2)(?-2))\n\
        ((?-2)(?-2))((?-2)(?-2))((?-2)(?-2))((?-2)(?-2))\n\
        ((?-2)(?-2))((?-2)(?-2))((?-2)(?-2))\n\
        a)";
    assert_eq!(
        err_with(p, opt::EXTENDED, 255),
        (ERROR_LOOKBEHIND_TOO_COMPLICATED, 9)
    );
    // ABI-034: the calls measure the inner lookbehind again, and the
    // error is at its offset, three before its colon. libpcre2 10.49 has
    // 0xffff in the offset's high 32 bits (fuzz-diff crash-709a7586).
    let p = b"(?|()|())(?<=a((*positive_lookbehind:-2))((?-2)(?-2))((?-2)(?-2))\n\
        ((?-2)(?-2))((?-2)(?-2))((?-2)(?-2))((?-2)(?-2))\n\
        ((?-2)(?-2))((?-2)(?-2))((?-2)(?-2))\n\
        a)";
    assert_eq!(
        err_with(p, opt::EXTENDED, 255),
        (ERROR_LOOKBEHIND_TOO_COMPLICATED, 33)
    );
    // Without (?| the cache keeps it small.
    let p = b"(?<=a()\n\
        ((?-2)(?-2))((?-2)(?-2))((?-2)(?-2))((?-2)(?-2))\n\
        ((?-2)(?-2))((?-2)(?-2))((?-2)(?-2))((?-2)(?-2))\n\
        ((?-2)(?-2))((?-2)(?-2))((?-2)(?-2))\n\
        a)";
    assert_eq!(looks(&ok_with(p, opt::EXTENDED)), vec![lb(2, 2, &[(2, 2)])]);
}

// Negative: deep nesting inside a lookbehind is measured without native
// recursion. Each nested group is a branch to measure, so past 2000 it is
// too complicated; lookaheads are not, so they can nest deeper.
#[test]
fn deep_nesting() {
    let depth = 20_000;
    let p = format!("(?<={}a{})", "(".repeat(depth), ")".repeat(depth));
    assert_eq!(err(p.as_bytes()), (ERROR_LOOKBEHIND_TOO_COMPLICATED, 0));
    let p = format!("(?<=x{}a{})", "(?=".repeat(depth), ")".repeat(depth));
    assert_eq!(looks(&ok(p.as_bytes())), fixed(&[1]));
    let p = format!("{}(?<=ab){}", "(?=".repeat(depth), ")".repeat(depth));
    assert_eq!(looks(&ok(p.as_bytes())), fixed(&[2]));
}

#[test]
fn no_lookbehind_no_pass() {
    let ir = ok(b"(a+)\\1(?=b+)");
    assert!(looks(&ir).is_empty());
}

// ---- Lookbehind errors before compile-phase errors (issue #102) ----
//
// Upstream checks lookbehinds between its parse and compile phases.
// Checked against pcre2test 10.49.

#[test]
fn lookbehind_errors_win_over_compile_phase_errors() {
    for (pattern, expected) in [
        (&b"(?<=a+)(?2)"[..], (ERROR_LOOKBEHIND_NOT_FIXED_LENGTH, 0)),
        (b"(?<=a+)(?(2)a)", (ERROR_LOOKBEHIND_NOT_FIXED_LENGTH, 0)),
        (
            b"(?(1)a|b|c)(?<=a+)",
            (ERROR_LOOKBEHIND_NOT_FIXED_LENGTH, 11),
        ),
        (
            b"(?(R99999)a)(?<=a+)",
            (ERROR_LOOKBEHIND_NOT_FIXED_LENGTH, 12),
        ),
        (b"(?(R1)a)(?<=a+)", (ERROR_LOOKBEHIND_NOT_FIXED_LENGTH, 8)),
        (b"\\3(?<=a+)", (ERROR_LOOKBEHIND_NOT_FIXED_LENGTH, 2)),
        (b"(?<=a+)\\k<x>", (ERROR_LOOKBEHIND_NOT_FIXED_LENGTH, 0)),
        (
            b"(?<=a+)(*scan_substring:(3)a)",
            (ERROR_LOOKBEHIND_NOT_FIXED_LENGTH, 0),
        ),
        (b"(?<=a+)(?1(3))(a)", (ERROR_LOOKBEHIND_NOT_FIXED_LENGTH, 0)),
        // And over the branch-count errors of upstream's real compile pass.
        (
            b"(?<=a+)(?(DEFINE)a|b)",
            (ERROR_LOOKBEHIND_NOT_FIXED_LENGTH, 0),
        ),
        (
            b"(?(DEFINE)a|b)(?<=a+)",
            (ERROR_LOOKBEHIND_NOT_FIXED_LENGTH, 14),
        ),
        (
            b"(?(?=a)a|b|c)(?<=y+)",
            (ERROR_LOOKBEHIND_NOT_FIXED_LENGTH, 13),
        ),
        // A relative reference is checked while parsing, first.
        (b"(?<=a+)(?-2)", (ERROR_BAD_SUBPATTERN_REFERENCE, 11)),
    ] {
        let parsed = parse(pattern, &ParseOptions::default());
        let got = match parsed {
            Err(e) => (e.code, e.offset),
            Ok(_) => err(pattern),
        };
        assert_eq!(got, expected, "{:?}", String::from_utf8_lossy(pattern));
    }
}

#[test]
fn missing_groups_inside_a_lookbehind() {
    // The lookbehind check reports a reference to a missing group it
    // measures, at the reference.
    assert_eq!(err(b"(?<=\\2)(a)"), (ERROR_BAD_SUBPATTERN_REFERENCE, 6));
    assert_eq!(err(b"\\3(?<=\\2)(a)"), (ERROR_BAD_SUBPATTERN_REFERENCE, 8));
    assert_eq!(err(b"(?<=(?2))(a)"), (ERROR_BAD_SUBPATTERN_REFERENCE, 7));
    assert_eq!(err(b"(?<=\\k<x>)"), (ERROR_BAD_SUBPATTERN_REFERENCE, 7));
    assert_eq!(err(b"(?<=(?&x))"), (ERROR_BAD_SUBPATTERN_REFERENCE, 7));
    assert_eq!(err(b"(?<=(?1))(\\5)"), (ERROR_BAD_SUBPATTERN_REFERENCE, 12));
    // A backreference below 10 is reported where the first one to that
    // group ended.
    assert_eq!(err(b"\\2x(?<=\\2)"), (ERROR_BAD_SUBPATTERN_REFERENCE, 2));
    // Conditions and lists are not looked at by the lookbehind check.
    assert_eq!(err(b"(?<=(?(2)a|b))"), (ERROR_BAD_SUBPATTERN_REFERENCE, 6));
    assert_eq!(
        err(b"(?<=(*scan_substring:(2)a))"),
        (ERROR_BAD_SUBPATTERN_REFERENCE, 22)
    );
    // A lookbehind not measured (in a DEFINE group of another) does not
    // report it.
    assert_eq!(
        err(b"(?<=(?(DEFINE)(?<=\\3)))(?<=a+)"),
        (ERROR_LOOKBEHIND_NOT_FIXED_LENGTH, 23)
    );
}

#[test]
fn conditional_with_too_many_branches_in_a_lookbehind() {
    // Every branch is measured before the branch count is reported.
    assert_eq!(
        err(b"(?<=(?(?=x)a|b|c+))"),
        (ERROR_LOOKBEHIND_NOT_FIXED_LENGTH, 0)
    );
    assert_eq!(
        err(b"(?<=x(?(1)a|b|c|d+))"),
        (ERROR_LOOKBEHIND_NOT_FIXED_LENGTH, 0)
    );
    assert_eq!(
        err(b"(?<=(?(?=x)a|b|c))"),
        (ERROR_TOO_MANY_CONDITION_BRANCHES, 0)
    );
    assert_eq!(
        err(b"(?<=(?(DEFINE)a|b+))"),
        (ERROR_DEFINE_TOO_MANY_BRANCHES, 7)
    );
}
