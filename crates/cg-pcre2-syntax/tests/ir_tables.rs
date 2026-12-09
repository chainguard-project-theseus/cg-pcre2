//! Compiling with custom character tables (issue #98): the tables' `cbits`,
//! `ctypes` and `fcc` decide `\d`, `\s`, `\w`, the POSIX classes, caseless
//! characters below 256 and extended-mode white space outside UCP mode.
//!
//! The Latin-1 block is built here the way `pcre2_maketables` lays one out
//! (`pcre2_maketables.c`), from a small ISO 8859-1 `<ctype.h>`. The
//! expectations were checked against PCRE2 10.49's `pcre2test`, with the
//! same block loaded by `#loadtables` (and `tables=3`), and for
//! `[[:alpha:]]`, `\w`, `(?i)\xe9` and `(?i)[\xe0-\xe2]` also with
//! `locale=fr_FR.ISO8859-1`.
#![allow(clippy::unwrap_used, clippy::panic)]

use cg_pcre2_syntax::codes::ERROR_MISSING_CLOSING_PARENTHESIS;
use cg_pcre2_syntax::ir::{self, Ir, LowerOptions, lower_with_tables};
use cg_pcre2_syntax::parse::{ParseError, ParseOptions, opt, parse_with_tables, xopt};

const TABLES_LENGTH: usize = 1088;

/// The `<ctype.h>` answers `pcre2_maketables` asks for.
struct Ctype {
    alpha: fn(u8) -> bool,
    lower: fn(u8) -> bool,
    upper: fn(u8) -> bool,
    space: fn(u8) -> bool,
    graph: fn(u8) -> bool,
    to_lower: fn(u8) -> u8,
    to_upper: fn(u8) -> u8,
}

/// A tables block as `pcre2_maketables` builds it.
fn make_tables(ct: &Ctype) -> Vec<u8> {
    let mut t = vec![0u8; TABLES_LENGTH];
    let (fcc, cbits, ctypes) = (256, 512, 832);
    for c in 0..=255u8 {
        let i = usize::from(c);
        let alnum = (ct.alpha)(c) || c.is_ascii_digit();
        t[i] = (ct.to_lower)(c);
        t[fcc + i] = if (ct.lower)(c) {
            (ct.to_upper)(c)
        } else {
            (ct.to_lower)(c)
        };
        let mut bit = |map: usize, on: bool| {
            if on {
                t[cbits + map + i / 8] |= 1 << (i % 8);
            }
        };
        bit(0, (ct.space)(c));
        bit(32, c.is_ascii_hexdigit());
        bit(64, c.is_ascii_digit());
        bit(96, (ct.upper)(c));
        bit(128, (ct.lower)(c));
        bit(160, alnum || c == b'_');
        bit(192, (ct.graph)(c));
        bit(224, (ct.graph)(c) || c == b' ');
        bit(256, (ct.graph)(c) && !alnum);
        bit(288, c < 0x20 || c == 0x7f);
        let mut ty = 0;
        if (ct.space)(c) {
            ty |= 0x01;
        }
        if (ct.alpha)(c) {
            ty |= 0x02;
        }
        if (ct.lower)(c) {
            ty |= 0x04;
        }
        if c.is_ascii_digit() {
            ty |= 0x08;
        }
        if alnum || c == b'_' {
            ty |= 0x10;
        }
        t[ctypes + i] = ty;
    }
    t
}

fn c_space(c: u8) -> bool {
    matches!(c, 0x09..=0x0d | b' ')
}

/// The C locale: the same block as the default tables.
fn c_locale() -> Vec<u8> {
    make_tables(&Ctype {
        alpha: |c| c.is_ascii_alphabetic(),
        lower: |c| c.is_ascii_lowercase(),
        upper: |c| c.is_ascii_uppercase(),
        space: c_space,
        graph: |c| c.is_ascii_graphic(),
        to_lower: |c| c.to_ascii_lowercase(),
        to_upper: |c| c.to_ascii_uppercase(),
    })
}

fn latin1_upper(c: u8) -> bool {
    c.is_ascii_uppercase() || matches!(c, 0xc0..=0xd6 | 0xd8..=0xde)
}

fn latin1_lower(c: u8) -> bool {
    c.is_ascii_lowercase() || matches!(c, 0xdf..=0xf6 | 0xf8..=0xff)
}

/// ISO 8859-1, with NBSP (0xA0) as white space so that the space tests
/// have a character beyond ASCII to look at.
fn latin1() -> Vec<u8> {
    make_tables(&Ctype {
        alpha: |c| latin1_upper(c) || latin1_lower(c),
        lower: latin1_lower,
        upper: latin1_upper,
        space: |c| c_space(c) || c == 0xa0,
        graph: |c| c.is_ascii_graphic() || c >= 0xa1,
        to_lower: |c| if latin1_upper(c) { c + 0x20 } else { c },
        to_upper: |c| {
            if latin1_lower(c) && c != 0xdf && c != 0xff {
                c - 0x20
            } else {
                c
            }
        },
    })
}

fn lower_tables(pattern: &[u8], o: u32, x: u32, tables: Option<&[u8]>) -> Result<Ir, ParseError> {
    let options = ParseOptions {
        options: o,
        extra_options: x,
        ..ParseOptions::default()
    };
    let ast = parse_with_tables(pattern, &options, tables)?;
    lower_with_tables(&ast, &LowerOptions::new(pattern), tables)
}

fn ir(pattern: &str, o: u32, tables: Option<&[u8]>) -> Ir {
    lower_tables(pattern.as_bytes(), o, 0, tables).unwrap_or_else(|e| panic!("{pattern:?}: {e:?}"))
}

/// Whether the one-character pattern matches `c`, whatever node it became.
fn matches(pattern: &str, o: u32, tables: Option<&[u8]>, c: u32) -> bool {
    let ir = ir(pattern, o, tables);
    match &ir.root_node().unwrap().kind {
        ir::NodeKind::Literal(l) => *l == c,
        ir::NodeKind::CaselessLiteral(l) => l.c == c || l.others.contains(&c),
        ir::NodeKind::Class(s) => s.contains(c),
        k => panic!("{pattern:?}: {k:?}"),
    }
}

/// The characters below 256 the one-character pattern matches.
fn members(pattern: &str, o: u32, tables: Option<&[u8]>) -> Vec<u32> {
    (0..256)
        .filter(|&c| matches(pattern, o, tables, c))
        .collect()
}

const ONE_CHAR: &[&str] = &[
    r"\d",
    r"\D",
    r"\s",
    r"\S",
    r"\w",
    r"\W",
    r"[\d]",
    r"[\D]",
    r"[\s]",
    r"[^\s]",
    r"[\w_-]",
    r"[\W]",
    r"[[:alpha:]]",
    r"[[:lower:]]",
    r"[[:upper:]]",
    r"[[:alnum:]]",
    r"[[:ascii:]]",
    r"[[:blank:]]",
    r"[[:cntrl:]]",
    r"[[:digit:]]",
    r"[[:graph:]]",
    r"[[:print:]]",
    r"[[:punct:]]",
    r"[[:space:]]",
    r"[[:word:]]",
    r"[[:xdigit:]]",
    r"[[:^alpha:]]",
    r"[[:^blank:]]",
    r"[^[:alnum:]]",
    r"(?i)[[:lower:]]",
    r"(?i)a",
    r"(?i)\xe9",
    r"(?i)[a-f]",
    r"(?i)[\xc0-\xff]",
];

// The default tables give the same IR as a C-locale block passed in.
#[test]
fn c_locale_block_is_the_default() {
    let block = c_locale();
    for pattern in ONE_CHAR {
        for o in [0, opt::UTF, opt::UCP, opt::UTF | opt::UCP] {
            let default = ir(pattern, o, None).to_string();
            let custom = ir(pattern, o, Some(&block)).to_string();
            assert_eq!(default, custom, "{pattern:?} {o:x}");
        }
    }
    for pattern in [r"a\x0bb", "a\u{85}b", r"[[:<:]]a", r"\bx\B"] {
        let o = opt::EXTENDED | opt::UTF;
        assert_eq!(
            ir(pattern, o, None).to_string(),
            ir(pattern, o, Some(&block)).to_string(),
            "{pattern:?}"
        );
    }
}

#[test]
fn latin1_classes() {
    let t = latin1();
    let t = Some(t.as_slice());
    // pcre2test: [[:alpha:]] matches \xe9 and \xc9 but not \xd7.
    assert!(matches("[[:alpha:]]", 0, t, 0xe9));
    assert!(matches("[[:alpha:]]", 0, t, 0xc9));
    assert!(!matches("[[:alpha:]]", 0, t, 0xd7));
    assert!(!matches("[[:alpha:]]", 0, None, 0xe9));
    // `posix_class_maps`: alpha is word minus digit minus underscore,
    // alnum is word minus underscore, blank is space minus LF..CR.
    assert!(!matches("[[:alpha:]]", 0, t, u32::from(b'_')));
    assert!(!matches("[[:alnum:]]", 0, t, u32::from(b'_')));
    assert!(matches("[[:alnum:]]", 0, t, 0xff));
    assert_eq!(members("[[:blank:]]", 0, t), [0x09, 0x20, 0xa0]);
    assert_eq!(
        members("[[:space:]]", 0, t),
        [9, 10, 11, 12, 13, 0x20, 0xa0]
    );
    assert!(matches("[[:^alpha:]]", 0, t, 0xd7));
    assert!(!matches("[[:^alpha:]]", 0, t, 0xe9));
    // A caseless [:lower:] is [:alpha:].
    assert!(matches("(?i)[[:lower:]]", 0, t, 0xc9));
    assert!(!matches("[[:lower:]]", 0, t, 0xc9));
    // [:punct:] gains the 33 graphic characters from 0xA1 that are not
    // letters.
    assert_eq!(
        members("[[:punct:]]", 0, t)
            .into_iter()
            .filter(|&c| c >= 0x80)
            .count(),
        33
    );
    assert!(matches("[[:punct:]]", 0, t, 0xd7) && !matches("[[:punct:]]", 0, t, 0xe9));
    // [:ascii:] is print plus cntrl: the Latin-1 graphics are in it.
    assert!(matches("[[:ascii:]]", 0, t, 0xe9));
    assert!(!matches("[[:ascii:]]", 0, None, 0xe9));
}

#[test]
fn latin1_types() {
    let t = latin1();
    let t = Some(t.as_slice());
    // pcre2test: \w matches \xe9.
    assert!(matches(r"\w", 0, t, 0xe9));
    assert!(matches(r"[\w]", 0, t, 0xe9));
    assert!(!matches(r"\W", 0, t, 0xe9));
    assert!(!matches(r"[^\w]", 0, t, 0xe9));
    assert!(matches(r"\s", 0, t, 0xa0));
    assert!(matches(r"[\s]", 0, t, 0xa0));
    assert!(!matches(r"\s", 0, None, 0xa0));
    assert!(!matches(r"\d", 0, t, 0xb2));
    // UTF without UCP: the tables, for characters below 256.
    assert!(matches(r"\w", opt::UTF, t, 0xe9));
    assert!(matches(r"\W", opt::UTF, t, 0x100));
    // UCP: Unicode properties, not the tables, unless an ASCII option
    // asks for the tables.
    assert!(!matches(r"\s", opt::UCP, t, 0xa1));
    let ir = lower_tables(br"\w", opt::UCP, xopt::ASCII_BSW, t).unwrap();
    let ir::NodeKind::Class(s) = &ir.root_node().unwrap().kind else {
        panic!()
    };
    assert!(s.contains(0xe9) && !s.contains(0x100));
}

#[test]
fn latin1_case() {
    let t = latin1();
    let t = Some(t.as_slice());
    // pcre2test: (?i)\xe9 matches \xc9; (?i)[\xe0-\xe2] matches \xc1.
    assert!(matches(r"(?i)\xe9", 0, t, 0xc9));
    assert!(!matches(r"(?i)\xe9", 0, None, 0xc9));
    assert!(matches(r"(?i)[\xe0-\xe2]", 0, t, 0xc1));
    assert!(!matches(r"(?i)[\xe0-\xe2]", 0, None, 0xc1));
    // fcc of \xdf and \xff is themselves.
    assert_eq!(members(r"(?i)\xdf", 0, t), [0xdf]);
    // In UTF or UCP mode, characters from 128 use Unicode, not fcc.
    assert!(matches(r"(?i)\xe9", opt::UTF, None, 0xc9));
    assert!(matches(r"(?i)[\xe0-\xe2]", opt::UCP, None, 0xc1));
}

#[test]
fn latin1_extended_space() {
    let t = latin1();
    let t = Some(t.as_slice());
    // NBSP is white space in extended mode with these tables.
    let ir = lower_tables(b"a\xa0b", opt::EXTENDED, 0, t).unwrap();
    assert_eq!(ir.to_string(), "(cat 'a' 'b')");
    let ir = lower_tables(b"a\xa0b", opt::EXTENDED, 0, None).unwrap();
    assert_eq!(ir.to_string(), "(cat 'a' \\x{a0} 'b')");
    // A table that drops VT from the space characters keeps it as a
    // literal.
    let mut no_vt = c_locale();
    no_vt[832 + 0x0b] &= !0x01;
    let ir = lower_tables(b"a\x0bb", opt::EXTENDED, 0, Some(&no_vt)).unwrap();
    assert_eq!(ir.to_string(), "(cat 'a' \\x{b} 'b')");
}

// Negative: a short or empty block is read as zeros past its end; it never
// reads out of bounds or panics.
#[test]
fn short_blocks() {
    for block in [&[][..], &[0xffu8; 100][..], &[0u8; 1087][..]] {
        for pattern in ONE_CHAR {
            let _ = lower_tables(pattern.as_bytes(), 0, 0, Some(block)).unwrap();
        }
        assert!(!matches(r"\d", 0, Some(block), u32::from(b'5')));
        assert_eq!(
            lower_tables(b"(a b", opt::EXTENDED, 0, Some(block))
                .unwrap_err()
                .code,
            ERROR_MISSING_CLOSING_PARENTHESIS
        );
    }
}
