//! Which error a pattern with more than one gets, and where (#236, #237,
//! #255): upstream's phases decide it, so these patterns go through the
//! parser and lowering together, as `pcre2_compile` does.
//!
//! Every expected result was checked against libpcre2 10.49
//! (`pcre2_compile`, then the error code and offset). Most patterns come
//! from the differential fuzzer (#198).
#![allow(clippy::unwrap_used, clippy::panic)]

use cg_pcre2_syntax::codes::*;
use cg_pcre2_syntax::ir::{LowerOptions, lower};
use cg_pcre2_syntax::parse::{ParseOptions, opt, parse, xopt};

/// Compiles `pattern` as far as the IR: `None` if it compiles, else the
/// error code and offset.
fn compile(pattern: &[u8], options: u32, extra: u32) -> Option<(i32, usize)> {
    let po = ParseOptions {
        options,
        extra_options: extra,
        ..ParseOptions::default()
    };
    let result = parse(pattern, &po).and_then(|ast| lower(&ast, &LowerOptions::new(pattern)));
    result.err().map(|e| (e.code, e.offset))
}

/// A pattern, its compile options, its extra options and the result.
type Case<'a> = (&'a [u8], u32, u32, Option<(i32, usize)>);

fn check(cases: &[Case<'_>]) {
    for &(pattern, options, extra, want) in cases {
        assert_eq!(
            compile(pattern, options, extra),
            want,
            "{:?} options {options:#x} extra {extra:#x}",
            String::from_utf8_lossy(pattern)
        );
    }
}

/// #236: upstream checks a group name when its parser reads it, so a
/// duplicate name (143) or two names for one number (165) comes before any
/// later syntax error.
#[test]
fn name_errors_come_before_later_syntax_errors() {
    let mut long = b"^\\W<three>(?<four>.)\xc0W*(?&three)\\".to_vec();
    long.extend_from_slice(&[0; 50]);
    long.extend_from_slice(b"\\W<three>(?<four>");
    check(&[
        (
            b"(?<n>A)(?:(?<n>foo)|",
            0,
            0,
            Some((ERROR_DUPLICATE_SUBPATTERN_NAME, 15)),
        ),
        (
            b"(?P<B>b)(?P<B>c). (?P\xf1C>d)",
            0,
            0,
            Some((ERROR_DUPLICATE_SUBPATTERN_NAME, 14)),
        ),
        (
            b"(?P<A>a21)|(?P<A>a2)b)",
            0,
            0,
            Some((ERROR_DUPLICATE_SUBPATTERN_NAME, 17)),
        ),
        (
            &long,
            opt::CASELESS,
            0,
            Some((ERROR_DUPLICATE_SUBPATTERN_NAME, 100)),
        ),
        (
            b"(?<a>x)(?<b>y)(?|(?<a>z)|(?<c>w))(",
            0,
            0,
            Some((ERROR_DUPLICATE_SUBPATTERN_NAME, 22)),
        ),
        (
            b"(?|(?<a>x)|(?<b>y))(",
            0,
            0,
            Some((ERROR_SUBPATTERN_NAMES_MISMATCH, 16)),
        ),
        (
            b"(?<a>x)(?<a>y)[",
            0,
            0,
            Some((ERROR_DUPLICATE_SUBPATTERN_NAME, 12)),
        ),
        // Allowed duplicates leave the syntax error.
        (
            b"(?<a>x)(?<a>y)(",
            opt::DUPNAMES,
            0,
            Some((ERROR_MISSING_CLOSING_PARENTHESIS, 15)),
        ),
        (
            b"(?<a>x)(?J)(?<a>y)(",
            0,
            0,
            Some((ERROR_MISSING_CLOSING_PARENTHESIS, 19)),
        ),
        (
            b"(?|(?<a>x)|(?<a>y))(",
            0,
            0,
            Some((ERROR_MISSING_CLOSING_PARENTHESIS, 20)),
        ),
    ]);
}

/// #237: in a lookbehind, `[]` (`PCRE2_ALLOW_EMPTY_CLASS`) has no fixed
/// length, and a backreference under `PCRE2_MATCH_UNSET_BACKREF` (or a
/// numbered one after `(?|`) is not fixed before its group is looked up.
#[test]
fn lookbehind_empty_class_and_backreferences() {
    let empty = opt::ALLOW_EMPTY_CLASS;
    let unset = opt::MATCH_UNSET_BACKREF;
    let not_fixed = |at| Some((ERROR_LOOKBEHIND_NOT_FIXED_LENGTH, at));
    let missing = |at| Some((ERROR_BAD_SUBPATTERN_REFERENCE, at));
    check(&[
        (b"([]b)(?<=\\1)", empty, 0, not_fixed(5)),
        (b"(x[]b)(?<=\\1)", empty, 0, not_fixed(6)),
        (b"(?<=\\1)([]b])", empty, 0, not_fixed(0)),
        (b"(?<=[]\\5)", empty, 0, not_fixed(0)),
        (b"(?<=[](?1))", empty, 0, not_fixed(0)),
        (b"(?<=[])\\1", empty, 0, not_fixed(0)),
        (b"(?<=[]{0})", empty, 0, not_fixed(0)),
        (b"(?<=[\\Q\\E])", empty, 0, not_fixed(0)),
        (b"(?<=(?<=[])+)", empty, 0, not_fixed(4)),
        // [^] and other classes are one character.
        (b"(b)(?<=\\1)", empty, 0, None),
        (b"([^\\x00-\\xff]b)(?<=\\1)", empty, 0, None),
        (b"([^]b)(?<=\\1)", empty, 0, None),
        (b"(?<=[^])", empty, 0, None),
        (b"(?<=[[]a])", empty, 0, None),
        // Branch reset: a numbered backreference is not fixed, a missing
        // name is still missing.
        (b"(?|([ab]))(?<=\\5)z", 0, 0, not_fixed(10)),
        (b"(?|(?<x>a))(?<=\\k<x>)", 0, 0, not_fixed(11)),
        (b"(?|(a))(?<=\\k<x>)", 0, 0, missing(14)),
        (b"(?|(a))(?<=(?2))", 0, 0, missing(14)),
        (b"(a)(?<=\\2)", 0, 0, missing(9)),
        // PCRE2_MATCH_UNSET_BACKREF.
        (b"(a)(?<=\\2)", unset, 0, not_fixed(3)),
        (b"..(?<=\\1)", unset, 0, not_fixed(2)),
        (b"(a)(?<=\\1)", unset, 0, not_fixed(3)),
        (b"(?<*\\1)", unset, 0, not_fixed(0)),
        (b"(?<=\\k<x>)", unset, 0, not_fixed(0)),
        (
            b"(((?<=3]078956456|ABC)))(?<=\\2).",
            unset | opt::NO_AUTO_CAPTURE,
            0,
            not_fixed(24),
        ),
        (
            b"(((?<=3]078956456|ABC)))(?<=\\2).",
            opt::NO_AUTO_CAPTURE,
            0,
            missing(30),
        ),
        (b"(?<*\\1)", opt::NO_AUTO_CAPTURE, 0, missing(6)),
    ]);
}

/// #255: upstream refuses `\K` in an assertion (199, at the end of the
/// pattern) where its compile phase meets it, which is also inside an item
/// repeated `{0}`, and before a later missing group (115) or a conditional
/// group with too many branches (127).
#[test]
fn backslash_k_in_lookaround() {
    let bsk = |at| Some((ERROR_BACKSLASH_K_IN_LOOKAROUND, at));
    check(&[
        (b"(?=a\\K){0}b", 0, 0, bsk(11)),
        (b"((?=a\\K)){0}b", 0, 0, bsk(13)),
        (b"(?:(?=a\\K)){0}b", 0, 0, bsk(15)),
        (b"(*pla:a\\K){0}", 0, 0, bsk(13)),
        (b"(?=(?(?=\\K)a)){0}", 0, 0, bsk(17)),
        (b"(?=a\\K)\\2", 0, 0, bsk(9)),
        (b"(?=a\\K)(?2)", 0, 0, bsk(11)),
        (b"(?(?=\\Ka)b|c|d)", 0, 0, bsk(15)),
        (b"(?=a\\K)(?(1)b|c|d)", 0, 0, bsk(18)),
        (b"(*scs:(1)(\\K\\5))", 0, 0, bsk(16)),
        (b"(?(DEFINE)(?=\\K))", 0, 0, bsk(17)),
        (b"(?=a\\K)", 0, 0, bsk(7)),
        (b"(?<=a\\K)", 0, 0, bsk(8)),
        (b"(?<!\\K)", 0, 0, bsk(7)),
        (b"(?=a\\K)?b", 0, 0, bsk(9)),
        (b"(?=a\\K)*b", 0, 0, bsk(9)),
        // Errors met first still win: an earlier missing group, and the
        // lookbehind check, which runs before the compile phase.
        (
            b"\\2(?=a\\K)",
            0,
            0,
            Some((ERROR_BAD_SUBPATTERN_REFERENCE, 2)),
        ),
        (
            b"(?(1)b|c|d)(?=a\\K)",
            0,
            0,
            Some((ERROR_BAD_SUBPATTERN_REFERENCE, 2)),
        ),
        (
            b"(?=a\\K)(?<=\\2)",
            0,
            0,
            Some((ERROR_BAD_SUBPATTERN_REFERENCE, 13)),
        ),
        (
            b"(?=a\\K)(?<=a+)",
            0,
            0,
            Some((ERROR_LOOKBEHIND_NOT_FIXED_LENGTH, 7)),
        ),
        // Allowed by the option, and outside an assertion.
        (b"(?=a\\K){0}b", 0, xopt::ALLOW_LOOKAROUND_BSK, None),
        (
            b"(?=a\\K)\\2",
            0,
            xopt::ALLOW_LOOKAROUND_BSK,
            Some((ERROR_BAD_SUBPATTERN_REFERENCE, 9)),
        ),
        (b"(a\\K)(?=(?1))", 0, 0, None),
    ]);
}
