//! The parser's uses of the character tables' `ctypes` (issue #117):
//! name characters outside UTF mode, white space in a verb name under
//! `PCRE2_EXTENDED | PCRE2_ALT_VERBNAMES`, and the first letter of an
//! alpha assertion.
//!
//! The block is ISO 8859-1 with NBSP (0xA0) as white space, laid out as
//! `pcre2_maketables` builds one. Only `ctypes` matters to the parser, so
//! only that table is filled in. The expectations were checked against
//! PCRE2 10.49's `pcre2test` with the same block loaded by `#loadtables`
//! (and `tables=3`).
#![allow(clippy::unwrap_used, clippy::panic)]

use cg_pcre2_syntax::codes::*;
use cg_pcre2_syntax::parse::{ParseOptions, opt, parse_with_tables, xopt};

const TABLES_LENGTH: usize = 1088;
const CTYPES: usize = 832;

fn latin1_lower(c: u8) -> bool {
    c.is_ascii_lowercase() || matches!(c, 0xdf..=0xf6 | 0xf8..=0xff)
}

fn latin1_alpha(c: u8) -> bool {
    c.is_ascii_alphabetic() || matches!(c, 0xc0..=0xd6 | 0xd8..=0xf6 | 0xf8..=0xff)
}

/// A block whose `ctypes` are ISO 8859-1's, NBSP a space.
fn latin1() -> Vec<u8> {
    let mut t = vec![0u8; TABLES_LENGTH];
    for c in 0..=255u8 {
        let mut ty = 0;
        if matches!(c, 0x09..=0x0d | b' ' | 0xa0) {
            ty |= 0x01;
        }
        if latin1_alpha(c) {
            ty |= 0x02;
        }
        if latin1_lower(c) {
            ty |= 0x04;
        }
        if c.is_ascii_digit() {
            ty |= 0x08;
        }
        if latin1_alpha(c) || c.is_ascii_digit() || c == b'_' {
            ty |= 0x10;
        }
        t[CTYPES + usize::from(c)] = ty;
    }
    t
}

fn parse(pattern: &[u8], o: u32, tables: Option<&[u8]>) -> Result<String, (i32, usize)> {
    let options = ParseOptions {
        options: o,
        ..ParseOptions::default()
    };
    parse_with_tables(pattern, &options, tables)
        .map(|ast| ast.to_string())
        .map_err(|e| (e.code, e.offset))
}

#[test]
fn names_from_ctypes() {
    let t = latin1();
    let t = Some(&t[..]);
    // /(?<caf\xe9>x)\k<caf\xe9>/tables=3 matches "xx"; the default tables
    // stop the name at the 0xE9: 142 at 6.
    let p = b"(?<caf\xe9>x)\\k<caf\xe9>";
    assert!(parse(p, 0, t).is_ok());
    assert_eq!(parse(p, 0, None), Err((ERROR_MISSING_NAME_TERMINATOR, 6)));
    // Every kind of name reference reads the same characters.
    for p in [
        &b"(?&caf\xe9)(?<caf\xe9>a)"[..],
        b"(?(<caf\xe9>)a|b)(?<caf\xe9>c)",
        b"(?P<caf\xe9>a)(?P=caf\xe9)",
        b"(?'caf\xe9'a)\\g{caf\xe9}",
    ] {
        assert!(parse(p, 0, t).is_ok(), "{}", String::from_utf8_lossy(p));
        assert!(parse(p, 0, None).is_err(), "{}", String::from_utf8_lossy(p));
    }
    // In UTF mode a group name is Unicode letters and digits, whatever the
    // tables say.
    let p = "(?<café>x)\\k<café>".as_bytes();
    assert!(parse(p, opt::UTF, None).is_ok());
    assert!(parse(p, opt::UTF, t).is_ok());
}

#[test]
fn verb_names_from_ctypes() {
    let t = latin1();
    let t = Some(&t[..]);
    // A verb name (not a verb argument) is read as a name: /(*caf\xe9)/
    // reads "caf\xe9" with the tables (195 at 7) and "caf" without (195 at
    // 6).
    assert_eq!(
        parse(b"(*caf\xe9)", 0, t),
        Err((ERROR_ALPHA_ASSERTION_UNKNOWN, 7))
    );
    assert_eq!(
        parse(b"(*caf\xe9)", 0, None),
        Err((ERROR_ALPHA_ASSERTION_UNKNOWN, 6))
    );
    // The argument of a verb is every character up to the ")".
    assert_eq!(
        parse(b"(*MARK:caf\xe9)x", 0, t).unwrap(),
        parse(b"(*MARK:caf\xe9)x", 0, None).unwrap()
    );
}

#[test]
fn verb_name_white_space_from_ctypes() {
    let t = latin1();
    let t = Some(&t[..]);
    let both = opt::EXTENDED | opt::ALT_VERBNAMES;
    // /(*MARK:a\xa0b)x/x,alt_verbnames,tables=3 gives mark "ab"; with the
    // default tables, "a\xa0b".
    assert_eq!(
        parse(b"(*MARK:a\xa0b)x", both, t).unwrap(),
        parse(b"(*MARK:ab)x", both, None).unwrap()
    );
    assert_ne!(
        parse(b"(*MARK:a\xa0b)x", both, None).unwrap(),
        parse(b"(*MARK:ab)x", both, None).unwrap()
    );
    // Without both options the NBSP is part of the name.
    for o in [opt::EXTENDED, opt::ALT_VERBNAMES] {
        assert_eq!(
            parse(b"(*MARK:a\xa0b)x", o, t).unwrap(),
            parse(b"(*MARK:a\xa0b)x", o, None).unwrap()
        );
    }
}

#[test]
fn alpha_assertions_from_ctypes() {
    let t = latin1();
    let t = Some(&t[..]);
    // 0xE9 is a lower-case letter in the tables, so /(*\xe9:a)/ starts an
    // alpha assertion (195 at 3); with the default tables it is a verb
    // (160 at 2).
    assert_eq!(
        parse(b"(*\xe9:a)", 0, t),
        Err((ERROR_ALPHA_ASSERTION_UNKNOWN, 3))
    );
    assert_eq!(parse(b"(*\xe9:a)", 0, None), Err((ERROR_VERB_UNKNOWN, 2)));
    assert_eq!(
        parse(b"(*\xe9la:a)", 0, t),
        Err((ERROR_ALPHA_ASSERTION_UNKNOWN, 5))
    );
    // The same test decides whether (?( is followed by an assertion.
    assert_eq!(
        parse(b"(?(*\xe9:a)b)", 0, t),
        Err((ERROR_ALPHA_ASSERTION_UNKNOWN, 5))
    );
    assert_eq!(
        parse(b"(?(*\xe9:a)b)", 0, None),
        Err((ERROR_CONDITION_ASSERTION_EXPECTED, 3))
    );
    assert!(parse(b"(*pla:a)", 0, t).is_ok());
}

// Negative: a block whose ctypes are all zero has no name characters and
// no lower-case letters; the parser gives upstream's errors, never a fault.
// A short block reads as zero past its end.
#[test]
fn empty_ctypes() {
    for block in [vec![0u8; TABLES_LENGTH], vec![0u8; 100], Vec::new()] {
        let t = Some(&block[..]);
        assert_eq!(
            parse(b"(?<a>x)", 0, t),
            Err((ERROR_SUBPATTERN_NAME_EXPECTED, 3))
        );
        // "pla" is no longer an alpha assertion; as a verb its name is
        // empty and "p" ends it.
        assert_eq!(parse(b"(*pla:a)", 0, t), Err((ERROR_VERB_UNKNOWN, 2)));
        // Nor is "MARK" a name.
        assert_eq!(parse(b"(*MARK:a)", 0, t), Err((ERROR_VERB_UNKNOWN, 2)));
        assert_eq!(
            parse(b"(*:a b)", 0, t).unwrap(),
            parse(b"(*:a b)", 0, None).unwrap()
        );
    }
}

/// A block whose `ctypes` make every printable ASCII character a word
/// character: `\` and the reference delimiters can then be in a name.
fn all_word() -> Vec<u8> {
    let mut t = latin1();
    for c in 0x21..=0x7eu8 {
        t[CTYPES + usize::from(c)] |= 0x10;
    }
    t
}

fn parse_extra(
    pattern: &[u8],
    o: u32,
    x: u32,
    tables: Option<&[u8]>,
) -> Result<String, (i32, usize)> {
    let options = ParseOptions {
        options: o,
        extra_options: x,
        ..ParseOptions::default()
    };
    parse_with_tables(pattern, &options, tables)
        .map(|ast| ast.to_string())
        .map_err(|e| (e.code, e.offset))
}

#[test]
fn reference_scans_are_linear() {
    // The reference readers (PW4, #1217): with `\` and the delimiter word
    // characters, a reference's name runs to the end of the pattern. Under
    // PCRE2_EXTRA_BAD_ESCAPE_IS_LITERAL the too-long name is taken
    // literally and the next reference reads it again: read to the end,
    // these would be quadratic, about 10^10 steps. Each read stops one
    // unit past the longest name, so they take milliseconds; the bound
    // leaves room for a slow debug build.
    use std::time::{Duration, Instant};
    let t = all_word();
    let t = Some(&t[..]);
    let bad = xopt::BAD_ESCAPE_IS_LITERAL;
    let patterns = [
        "\\g{".repeat(70_000),
        "\\k{".repeat(70_000),
        "\\k<".repeat(70_000),
        "\\g'".repeat(70_000),
        // Names short enough, each followed by spaces and no `}`: every
        // reference that starts in a name reads its spaces again, at most
        // a name's length of times.
        format!("{}{}x", "\\k{".repeat(40), " ".repeat(2_000)).repeat(100),
    ];
    for p in &patterns {
        for o in [0, opt::UTF] {
            let start = Instant::now();
            let r = parse_extra(p.as_bytes(), o, bad, t);
            let took = start.elapsed();
            assert!(
                r.is_ok(),
                "{} bytes, options {o:#x}: {:?}",
                p.len(),
                r.err()
            );
            assert!(
                took < Duration::from_secs(10),
                "{} bytes, options {o:#x}: {took:?}",
                p.len()
            );
        }
    }
    // Outside PCRE2_EXTRA_BAD_ESCAPE_IS_LITERAL the first reference reads
    // its name to the end of the run, as upstream does, for the error's
    // offset, and the error ends the parse: one read.
    let run = "\\g{".repeat(70_000);
    let start = Instant::now();
    assert_eq!(
        parse_extra(run.as_bytes(), 0, 0, t),
        Err((ERROR_SUBPATTERN_NAME_TOO_LONG, run.len()))
    );
    assert!(start.elapsed() < Duration::from_secs(10));
}

#[test]
fn name_too_long_offset() {
    // Outside PCRE2_EXTRA_BAD_ESCAPE_IS_LITERAL a name too long is an
    // error at the end of the run of name characters, as upstream's
    // `read_name()` reports it: the scan that stops one unit past the
    // longest name (PW4) runs only where the error is taken literally.
    let t = all_word();
    let t = Some(&t[..]);
    let run = "\\g{".repeat(100);
    assert_eq!(
        parse_extra(run.as_bytes(), 0, 0, t),
        Err((ERROR_SUBPATTERN_NAME_TOO_LONG, 300))
    );
    let long = format!("\\k<{}>", "a".repeat(200));
    assert_eq!(
        parse_extra(long.as_bytes(), 0, 0, None),
        Err((ERROR_SUBPATTERN_NAME_TOO_LONG, 203))
    );
    // The same names taken literally.
    let bad = xopt::BAD_ESCAPE_IS_LITERAL;
    assert!(parse_extra(run.as_bytes(), 0, bad, t).is_ok());
    assert!(parse_extra(long.as_bytes(), 0, bad, None).is_ok());
    // A name of the longest length is a name either way, in both name
    // loops: the lenient scan reads it as the strict one does, so the
    // parse is the same tree, not the reference taken literally.
    let longest = format!("(?<{0}>x)\\k{{{0}}}", "a".repeat(128));
    for o in [0, opt::UTF] {
        let named = parse_extra(longest.as_bytes(), o, 0, None);
        assert!(named.is_ok());
        assert_eq!(parse_extra(longest.as_bytes(), o, bad, None), named);
    }
}

/// A compile's error code and offset, or `None` for success.
type Outcome = Option<(i32, usize)>;

const OK: Outcome = None;

const fn e(code: i32, offset: usize) -> Outcome {
    Some((code, offset))
}

/// What libpcre2 10.49's `pcre2_compile` returned for a name of `len`
/// letters `a` put in place of `@` in the form: the error code and
/// offset, or `OK`. The eight outcomes are, in order, for the default
/// tables and then `all_word`'s; within each, without and then with
/// `PCRE2_UTF`; within each, without and then with
/// `PCRE2_EXTRA_BAD_ESCAPE_IS_LITERAL`. Generated by a C program linked
/// against Wolfi's libpcre2-8 10.49 (#1217), whose word tables were
/// `pcre2_maketables` in the C locale with 0x21 to 0x7e marked as word
/// characters, as `all_word` marks them (only ASCII is read here).
#[rustfmt::skip]
const UPSTREAM_NAMES: &[(&str, usize, [Outcome; 8])] = &[
    ("\\k<@>", 128, [e(115, 3), e(115, 3), e(115, 3), e(115, 3), e(148, 132), OK, e(115, 3), e(115, 3)]),
    ("\\k<@>", 129, [e(148, 132), OK, e(148, 132), OK, e(148, 133), OK, e(148, 132), OK]),
    ("\\k<@>", 200, [e(148, 203), OK, e(148, 203), OK, e(148, 204), OK, e(148, 203), OK]),
    ("\\k{ @ }", 128, [e(115, 4), e(115, 4), e(115, 4), e(115, 4), e(115, 4), e(115, 4), e(115, 4), e(115, 4)]),
    ("\\k{ @ }", 129, [e(148, 133), OK, e(148, 133), OK, e(148, 133), OK, e(148, 133), OK]),
    ("\\k{ @ }", 200, [e(148, 204), OK, e(148, 204), OK, e(148, 204), OK, e(148, 204), OK]),
    ("\\g{  @  }", 128, [e(115, 5), e(115, 5), e(115, 5), e(115, 5), e(115, 5), e(115, 5), e(115, 5), e(115, 5)]),
    ("\\g{  @  }", 129, [e(148, 134), OK, e(148, 134), OK, e(148, 134), OK, e(148, 134), OK]),
    ("\\g{  @  }", 200, [e(148, 205), OK, e(148, 205), OK, e(148, 205), OK, e(148, 205), OK]),
    ("\\g'@'", 128, [e(115, 3), e(115, 3), e(115, 3), e(115, 3), e(148, 132), OK, e(115, 3), e(115, 3)]),
    ("\\g'@'", 129, [e(148, 132), OK, e(148, 132), OK, e(148, 133), OK, e(148, 132), OK]),
    ("\\g'@'", 200, [e(148, 203), OK, e(148, 203), OK, e(148, 204), OK, e(148, 203), OK]),
    ("\\g<@>", 128, [e(115, 3), e(115, 3), e(115, 3), e(115, 3), e(148, 132), OK, e(115, 3), e(115, 3)]),
    ("\\g<@>", 129, [e(148, 132), OK, e(148, 132), OK, e(148, 133), OK, e(148, 132), OK]),
    ("\\g<@>", 200, [e(148, 203), OK, e(148, 203), OK, e(148, 204), OK, e(148, 203), OK]),
    ("(?<@>x)", 128, [OK, OK, OK, OK, e(148, 134), e(148, 134), OK, OK]),
    ("(?<@>x)", 129, [e(148, 132), e(148, 132), e(148, 132), e(148, 132), e(148, 135), e(148, 135), e(148, 132), e(148, 132)]),
    ("(?<@>x)", 200, [e(148, 203), e(148, 203), e(148, 203), e(148, 203), e(148, 206), e(148, 206), e(148, 203), e(148, 203)]),
    ("(?P=@)", 128, [e(115, 4), e(115, 4), e(115, 4), e(115, 4), e(148, 133), e(148, 133), e(115, 4), e(115, 4)]),
    ("(?P=@)", 129, [e(148, 133), e(148, 133), e(148, 133), e(148, 133), e(148, 134), e(148, 134), e(148, 133), e(148, 133)]),
    ("(?P=@)", 200, [e(148, 204), e(148, 204), e(148, 204), e(148, 204), e(148, 205), e(148, 205), e(148, 204), e(148, 204)]),
    ("(?&@)", 128, [e(115, 3), e(115, 3), e(115, 3), e(115, 3), e(148, 132), e(148, 132), e(115, 3), e(115, 3)]),
    ("(?&@)", 129, [e(148, 132), e(148, 132), e(148, 132), e(148, 132), e(148, 133), e(148, 133), e(148, 132), e(148, 132)]),
    ("(?&@)", 200, [e(148, 203), e(148, 203), e(148, 203), e(148, 203), e(148, 204), e(148, 204), e(148, 203), e(148, 203)]),
    ("(?(<@>)x)", 128, [e(115, 4), e(115, 4), e(115, 4), e(115, 4), e(148, 136), e(148, 136), e(115, 4), e(115, 4)]),
    ("(?(<@>)x)", 129, [e(148, 133), e(148, 133), e(148, 133), e(148, 133), e(148, 137), e(148, 137), e(148, 133), e(148, 133)]),
    ("(?(<@>)x)", 200, [e(148, 204), e(148, 204), e(148, 204), e(148, 204), e(148, 208), e(148, 208), e(148, 204), e(148, 204)]),
    ("(?(@)x)", 128, [e(115, 3), e(115, 3), e(115, 3), e(115, 3), e(148, 134), e(148, 134), e(115, 3), e(115, 3)]),
    ("(?(@)x)", 129, [e(148, 132), e(148, 132), e(148, 132), e(148, 132), e(148, 135), e(148, 135), e(148, 132), e(148, 132)]),
    ("(?(@)x)", 200, [e(148, 203), e(148, 203), e(148, 203), e(148, 203), e(148, 206), e(148, 206), e(148, 203), e(148, 203)]),
    ("(*MARK:@)", 128, [OK, OK, OK, OK, e(148, 136), e(148, 136), e(148, 136), e(148, 136)]),
    ("(*MARK:@)", 129, [OK, OK, OK, OK, e(148, 137), e(148, 137), e(148, 137), e(148, 137)]),
    ("(*MARK:@)", 200, [OK, OK, OK, OK, e(148, 208), e(148, 208), e(148, 208), e(148, 208)]),
    ("x\\k<@", 128, [e(142, 132), OK, e(142, 132), OK, e(142, 132), OK, e(142, 132), OK]),
    ("x\\k<@", 129, [e(148, 133), OK, e(148, 133), OK, e(148, 133), OK, e(148, 133), OK]),
    ("x\\k<@", 200, [e(148, 204), OK, e(148, 204), OK, e(148, 204), OK, e(148, 204), OK]),
];

#[test]
fn name_errors_match_upstream() {
    // Names of the longest length, one more, and longer, in references
    // and in group, condition and verb names, under every combination of
    // tables, UTF and PCRE2_EXTRA_BAD_ESCAPE_IS_LITERAL, against libpcre2
    // 10.49 (#1217): a name too long is an error at the end of its run of
    // name characters, or, for a reference under
    // PCRE2_EXTRA_BAD_ESCAPE_IS_LITERAL, literal text. A reference to a
    // group that does not exist (ERROR_BAD_SUBPATTERN_REFERENCE) is found
    // after the parse, so the parse succeeds there.
    let t = all_word();
    for &(form, len, want) in UPSTREAM_NAMES {
        let p = form.replace('@', &"a".repeat(len));
        for (i, &w) in want.iter().enumerate() {
            let tables = if i & 4 != 0 { Some(&t[..]) } else { None };
            let o = if i & 2 != 0 { opt::UTF } else { 0 };
            let x = if i & 1 != 0 {
                xopt::BAD_ESCAPE_IS_LITERAL
            } else {
                0
            };
            let got = parse_extra(p.as_bytes(), o, x, tables).err();
            let w = w.filter(|&(code, _)| code != ERROR_BAD_SUBPATTERN_REFERENCE);
            assert_eq!(got, w, "{form} [{len}] outcome {i}");
        }
    }
}
