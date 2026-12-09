//! Lowering at the 16- and 32-bit widths (issue #178, design 4.1 and 4.9):
//! the non-UTF character range, class sets, case folding and class shapes
//! on both sides of 0xff, 0xffff and 0x10ffff, `\C` in a lookbehind, and
//! the name table order.
//!
//! Each expectation was checked against PCRE2 10.49's `pcre2test -16` and
//! `-32` (and `-8` for the contrasts): whether a subject matches, the
//! compiled code (`/B`) for class shapes, and `/I` for the name table.
#![allow(clippy::unwrap_used, clippy::panic)]

use std::time::{Duration, Instant};

use cg_pcre2_syntax::Width;
use cg_pcre2_syntax::codes::*;
use cg_pcre2_syntax::ir::{
    self, CaselessChar, ClassSet, ClassShape, Ir, LowerOptions, NodeKind, lower,
};
use cg_pcre2_syntax::parse::{ParseError, ParseOptions, opt, parse, xopt};
use cg_pcre2_syntax::units::CodeUnit;

const ALL: [Width; 3] = [Width::W8, Width::W16, Width::W32];
const WIDE: [Width; 2] = [Width::W16, Width::W32];

// ---- Helpers ----

/// Lowers `pattern` (as code units of `U`) the way a caller of that width
/// does: the pattern text for error offsets has one byte per unit.
fn lower_units<U: CodeUnit>(pattern: &[U], o: u32, x: u32) -> Result<Ir, ParseError> {
    let options = ParseOptions {
        options: o,
        extra_options: x,
        ..ParseOptions::default()
    };
    let ast = parse(pattern, &options)?;
    let text: Vec<u8> = pattern
        .iter()
        .map(|u| u8::try_from(u.value()).unwrap_or(0xff))
        .collect();
    lower(
        &ast,
        &LowerOptions {
            width: U::WIDTH,
            ..LowerOptions::new(&text)
        },
    )
}

/// Lowers `pattern` at `width`: UTF-8, UTF-16 or UTF-32 code units of the
/// text (the same units as a non-UTF pattern for ASCII text).
fn lower_at(width: Width, pattern: &str, o: u32, x: u32) -> Result<Ir, ParseError> {
    match width {
        Width::W8 => lower_units(pattern.as_bytes(), o, x),
        Width::W16 => lower_units(&pattern.encode_utf16().collect::<Vec<u16>>(), o, x),
        Width::W32 => lower_units(&pattern.chars().map(u32::from).collect::<Vec<u32>>(), o, x),
    }
}

fn ir_at(width: Width, pattern: &str, o: u32, x: u32) -> Ir {
    lower_at(width, pattern, o, x).unwrap_or_else(|e| panic!("{width:?} {pattern:?}: {e:?}"))
}

fn root(width: Width, pattern: &str, o: u32, x: u32) -> NodeKind {
    ir_at(width, pattern, o, x)
        .root_node()
        .unwrap()
        .kind
        .clone()
}

/// The set of a one-class pattern.
fn set(width: Width, pattern: &str, o: u32, x: u32) -> ClassSet {
    match root(width, pattern, o, x) {
        NodeKind::Class(s) => *s,
        k => panic!("{width:?} {pattern:?}: not a class: {k:?}"),
    }
}

/// The shape of a one-class pattern.
fn shape(width: Width, pattern: &str, o: u32, x: u32) -> Option<ClassShape> {
    let ir = ir_at(width, pattern, o, x);
    assert!(matches!(ir.root_node().unwrap().kind, NodeKind::Class(_)));
    ir.class_shape(ir.root)
}

/// The largest character of the mode.
fn max(width: Width, utf: bool) -> u32 {
    match (utf, width) {
        (true, _) => 0x10_ffff,
        (false, Width::W8) => 0xff,
        (false, Width::W16) => 0xffff,
        (false, Width::W32) => u32::MAX,
    }
}

/// The characters of a set without property tests, as ranges within
/// `0..=max`.
fn plain(s: &ClassSet, max: u32) -> Vec<(u32, u32)> {
    assert!(s.props.is_empty(), "{s:?}");
    assert!(s.ranges.iter().all(|r| r.1 <= max), "{s:?} past {max:x}");
    if !s.negated {
        return s.ranges.clone();
    }
    let mut out = Vec::new();
    let mut next = Some(0u32);
    for &(lo, hi) in &s.ranges {
        let start = next.unwrap();
        if lo > start {
            out.push((start, lo - 1));
        }
        next = hi.checked_add(1);
    }
    if let Some(start) = next
        && start <= max
    {
        out.push((start, max));
    }
    out
}

fn caseless(c: u32, others: &[u32]) -> NodeKind {
    NodeKind::CaselessLiteral(CaselessChar {
        c,
        others: others.into(),
    })
}

// ---- Character range ----

#[test]
fn negated_sets_reach_the_width() {
    for width in ALL {
        for utf in [false, true] {
            let o = if utf { opt::UTF } else { 0 };
            let max = max(width, utf);
            for p in [
                "[^a]",
                r"\D",
                r"[\D]",
                r"\W",
                r"\S",
                r"[\S\d]",
                r"\H",
                r"\V",
                "[[:^alpha:]]",
                "[^[:alpha:]]",
            ] {
                let s = set(width, p, o, 0);
                let r = plain(&s, max);
                assert_eq!(r.last().map(|r| r.1), Some(max), "{width:?} {utf} {p}");
                // A bounded list: no expansion per character.
                assert!(s.ranges.len() <= 16, "{width:?} {utf} {p}: {s:?}");
            }
        }
    }
    // [^a] is a and its complement flag, whatever the width.
    for width in ALL {
        let s = set(width, "[^a]", 0, 0);
        assert_eq!(
            (s.ranges.as_slice(), s.negated),
            (&[(0x61, 0x61)][..], true)
        );
    }
}

#[test]
fn literals_above_0xff_are_kept() {
    for width in WIDE {
        assert_eq!(root(width, r"\x{100}", 0, 0), NodeKind::Literal(0x100));
        assert_eq!(root(width, r"\x{ffff}", 0, 0), NodeKind::Literal(0xffff));
        assert_eq!(root(width, r"[\x{ffff}]", 0, 0), NodeKind::Literal(0xffff));
        assert_eq!(
            set(width, r"[\xff\x{100}\x{fffe}-\x{ffff}]", 0, 0).ranges,
            [(0xff, 0x100), (0xfffe, 0xffff)]
        );
    }
    for p in [r"\x{10000}", r"\x{110000}", r"\x{ffffffff}"] {
        let c = u32::from_str_radix(&p[3..p.len() - 1], 16).unwrap();
        assert_eq!(root(Width::W32, p, 0, 0), NodeKind::Literal(c));
    }
    assert_eq!(
        set(
            Width::W32,
            r"[\x{ffff}-\x{10000}\x{10ffff}\x{110000}\x{ffffffff}]",
            0,
            0
        )
        .ranges,
        [
            (0xffff, 0x10000),
            (0x10_ffff, 0x11_0000),
            (u32::MAX, u32::MAX)
        ]
    );
    // Too large for the width: the parser's error 134.
    assert_eq!(
        lower_at(Width::W8, r"\x{100}", 0, 0).unwrap_err().code,
        ERROR_CODE_POINT_TOO_BIG
    );
    assert_eq!(
        lower_at(Width::W16, r"\x{10000}", 0, 0).unwrap_err().code,
        ERROR_CODE_POINT_TOO_BIG
    );
}

#[test]
fn types_and_posix_classes_above_255() {
    // Outside UCP mode the tables' sets are below 256; the negated ones
    // hold every wider character.
    for width in WIDE {
        assert!(
            set(width, "[[:alpha:]]", 0, 0)
                .ranges
                .iter()
                .all(|r| r.1 < 0x100)
        );
        assert!(set(width, r"\W", 0, 0).contains(0x100));
        // \h and [:xdigit:] in UCP mode reach past 0xff.
        assert!(set(width, r"\h", 0, 0).contains(0x3000));
        assert!(set(width, "[[:xdigit:]]", opt::UCP, 0).contains(0xff10));
    }
    assert!(!set(Width::W8, r"\h", 0, 0).contains(0x3000));
    assert!(!set(Width::W8, "[[:xdigit:]]", opt::UCP, 0).contains(0xff10));
}

#[test]
fn properties_above_unicode() {
    // In the 32-bit library without UTF every character above U+10FFFF has
    // the dummy record: Cn (pcre2test -32 matches \p{Cn} against
    // \x{110000} and \x{ffffffff}). U+10FFFE..U+10FFFF are Cn too.
    let s = set(
        Width::W32,
        r"(?[ \p{Cn} & [\x{10fff0}-\x{ffffffff}] ])",
        0,
        0,
    );
    assert_eq!(s.ranges, [(0x10_fffe, u32::MAX)]);
    let s = set(
        Width::W32,
        r"(?[ [^\p{Cn}] & [\x{10fff0}-\x{ffffffff}] ])",
        0,
        0,
    );
    assert_eq!(s.ranges, [(0x10_fff0, 0x10_fffd)]);
    let s = set(
        Width::W32,
        r"(?[ \p{Xuc} & [\x{10ffff}-\x{ffffffff}] ])",
        0,
        0,
    );
    assert_eq!(s.ranges, [(0x10_ffff, u32::MAX)]);
    // Bounded by the width elsewhere.
    let s = set(Width::W16, r"(?[ \p{Cn} & [\x{fff0}-\x{ffff}] ])", 0, 0);
    assert_eq!(s.ranges.last(), Some(&(0xfffe, 0xffff)));
    let s = set(
        Width::W32,
        r"(?[ \p{Cn} & [\x{fff0}-\x{10ffff}] ])",
        opt::UTF,
        0,
    );
    assert_eq!(s.ranges.last(), Some(&(0x10_fffe, 0x10_ffff)));
}

#[test]
fn any_property_is_kept_in_the_wide_libraries() {
    // pcre2test -8: [\p{Any}\p{Nd}]x does not match "zx"; -16 and -32 do.
    let s = set(Width::W8, r"[\p{Any}\p{Nd}]", 0, 0);
    assert!(!s.contains(u32::from(b'z')));
    for width in WIDE {
        let s = set(width, r"[\p{Any}\p{Nd}]", 0, 0);
        assert!(
            s.contains(u32::from(b'z')) && s.contains(0x1234),
            "{width:?}"
        );
        let s = set(width, r"(?[ [\p{Any}\p{Nd}] ])", 0, 0);
        assert!(s.contains(u32::from(b'z')), "{width:?}");
    }
}

// ---- Case folding ----

#[test]
fn caseless_literals_per_width() {
    let i = opt::CASELESS;
    let ucp = opt::CASELESS | opt::UCP;
    for width in WIDE {
        // Above 255 only UCP or UTF folds (pcre2test: /[\x{100}]x/i does
        // not match \x{101}x, /[\x{100}]x/i,ucp does).
        assert_eq!(root(width, r"\x{100}", i, 0), NodeKind::Literal(0x100));
        assert_eq!(root(width, r"\x{100}", ucp, 0), caseless(0x100, &[0x101]));
        assert_eq!(
            root(width, r"\x{100}", i | opt::UTF, 0),
            caseless(0x100, &[0x101])
        );
        // A partner above 255 survives in the wide libraries.
        assert_eq!(root(width, r"\xff", ucp, 0), caseless(0xff, &[0x178]));
        assert_eq!(root(width, r"\xff", i, 0), NodeKind::Literal(0xff));
        assert_eq!(root(width, "k", ucp, 0), caseless(0x6b, &[0x4b, 0x212a]));
        assert_eq!(root(width, "k", i, 0), caseless(0x6b, &[0x4b]));
    }
    assert_eq!(root(Width::W8, r"\xff", ucp, 0), NodeKind::Literal(0xff));
    assert_eq!(root(Width::W8, "k", ucp, 0), caseless(0x6b, &[0x4b]));
    // Across 0xffff and 0x10ffff.
    assert_eq!(
        root(Width::W32, r"\x{10400}", ucp, 0),
        caseless(0x10400, &[0x10428])
    );
    assert_eq!(
        root(Width::W16, r"\x{10400}", i | opt::UTF, 0),
        caseless(0x10400, &[0x10428])
    );
    assert_eq!(
        root(Width::W32, r"\x{110000}", ucp, 0),
        NodeKind::Literal(0x11_0000)
    );
    assert_eq!(
        root(Width::W32, r"\x{ffffffff}", ucp, 0),
        NodeKind::Literal(u32::MAX)
    );
}

#[test]
fn caseless_classes_per_width() {
    let i = opt::CASELESS;
    let ucp = opt::CASELESS | opt::UCP;
    for width in WIDE {
        // pcre2test -16/-32: /[\x{100}-\x{102}]/i matches \x{101} and
        // \x{102} but not \x{103}; with ucp the range gains \x{103}.
        assert_eq!(
            set(width, r"[\x{100}-\x{102}]", i, 0).ranges,
            [(0x100, 0x102)]
        );
        assert_eq!(
            set(width, r"[\x{100}-\x{102}]", ucp, 0).ranges,
            [(0x100, 0x103)]
        );
        // UCP classes use the Unicode tables for every character, as UTF
        // ones do: caseless sets included (/[s]/i,ucp matches \x{17f},
        // /[\xb5]/i,ucp \x{3bc}, /[\x{1e9e}]/i,ucp \xdf).
        assert!(set(width, r"[s\x01]", ucp, 0).contains(0x17f));
        let micro = set(width, r"[\xb5\x01]", ucp, 0);
        assert!(micro.contains(0x39c) && micro.contains(0x3bc));
        assert!(set(width, r"[\x{1e9e}\x01]", ucp, 0).contains(0xdf));
        assert_eq!(
            set(width, r"[\xb5\x01]", i, 0).ranges,
            [(1, 1), (0xb5, 0xb5)]
        );
        // Turkish casing and CASELESS_RESTRICT, allowed without UTF in the
        // wide libraries (/[i]x/i,ucp,turkish_casing matches \x{130}x, not
        // Ix; /(?i)(?r)[k]x/ucp matches Kx, not \x{212a}x).
        let tr = set(width, r"[i\x01]", ucp, xopt::TURKISH_CASING);
        assert!(tr.contains(0x130) && !tr.contains(0x49));
        let r = set(width, r"(?r)[k\x01]", ucp, 0);
        assert!(r.contains(0x4b) && !r.contains(0x212a));
    }
    // The 8-bit library without UTF keeps add_to_class()'s rules: no
    // partner above 255 (/[s]/i,ucp does not match \x{17f}).
    assert_eq!(
        set(Width::W8, r"[s\x01]", ucp, 0).ranges,
        [(1, 1), (0x53, 0x53), (0x73, 0x73)]
    );
    assert_eq!(
        lower_at(Width::W8, "[i]", ucp, xopt::TURKISH_CASING)
            .unwrap_err()
            .code,
        ERROR_TURKISH_CASING_REQUIRES_UTF
    );
    // Around 0xffff and 0x10ffff.
    assert_eq!(
        set(Width::W32, r"[\x{10400}\x01]", ucp, 0).ranges,
        [(1, 1), (0x10400, 0x10400), (0x10428, 0x10428)]
    );
    assert_eq!(
        set(Width::W16, r"[\x{fff0}-\x{ffff}]", ucp, 0).ranges,
        [(0xfff0, 0xffff)]
    );
    assert_eq!(
        set(Width::W32, r"[\x{10ffff}-\x{ffffffff}]", ucp, 0).ranges,
        [(0x10_ffff, u32::MAX)]
    );
    // Without UCP only the part below 256 folds, through fcc.
    assert_eq!(
        set(Width::W32, r"[\x{61}-\x{ffffffff}]", i, 0).ranges,
        [(0x41, 0x5a), (0x61, u32::MAX)]
    );
}

#[test]
fn folding_a_huge_range_is_bounded_by_the_cased_characters() {
    // Folding walks the list of characters that have a case, never the
    // 2^32 characters of the range: these finish in well under a second
    // in a release build.
    let start = Instant::now();
    let ucp = opt::CASELESS | opt::UCP;
    let s = set(Width::W32, r"[\x{0}-\x{ffffffff}]", ucp, 0);
    assert_eq!(s.ranges, [(0, u32::MAX)]);
    let s = set(Width::W32, r"[\x{100}-\x{ffffffff}]", ucp, 0);
    // The partners below 256 of the characters from 256: K and k
    // (U+212A), S and s (U+017F), the micro sign (U+039C), Å and å
    // (U+212B), ß (U+1E9E) and ÿ (U+0178). pcre2test -32 matches \xc5,
    // \xdf, \xe5, \xff and k, not \xc0, \xe0 or \xfe.
    assert_eq!(
        s.ranges,
        [
            (0x4b, 0x4b),
            (0x53, 0x53),
            (0x6b, 0x6b),
            (0x73, 0x73),
            (0xb5, 0xb5),
            (0xc5, 0xc5),
            (0xdf, 0xdf),
            (0xe5, 0xe5),
            (0xff, u32::MAX)
        ]
    );
    let s = set(Width::W32, r"[\x{100}-\x{ffffffff}]", opt::CASELESS, 0);
    assert_eq!(s.ranges, [(0x100, u32::MAX)]);
    let s = set(Width::W32, r"(?[ [\x{0}-\x{ffffffff}] - [a] ])", ucp, 0);
    assert_eq!(s.ranges, [(0, 0x40), (0x42, 0x60), (0x62, u32::MAX)]);
    let s = set(Width::W16, r"[\x{0}-\x{10ffff}]", ucp | opt::UTF, 0);
    assert_eq!(s.ranges, [(0, 0x10_ffff)]);
    assert!(start.elapsed() < Duration::from_secs(60));
}

// ---- Bounded sets ----

#[test]
fn negation_in_32_bit_mode_is_a_bounded_range_list() {
    let max = u32::MAX;
    let s = set(Width::W32, r"(?[ ![a] & ![c] ])", 0, 0);
    assert_eq!(plain(&s, max), [(0, 0x60), (0x62, 0x62), (0x64, max)]);
    assert!(s.ranges.len() <= 3);
    let s = set(Width::W32, r"(?[ [^a] ^ [b] ])", 0, 0);
    assert_eq!(plain(&s, max), [(0, 0x60), (0x63, max)]);
    // A property expands to one range per run of its records, not per
    // character, and stops at U+10FFFF when the dummy record lacks it.
    let s = set(Width::W32, r"(?[ \p{L} - [a] ])", 0, 0);
    assert!(s.ranges.len() < 5000, "{}", s.ranges.len());
    assert!(s.ranges.last().unwrap().1 <= 0x10_ffff);
    let s = set(Width::W32, r"(?[ ![\p{L}] & [\x{0}-\x{ffffffff}] ])", 0, 0);
    assert!(s.ranges.len() < 5000, "{}", s.ranges.len());
    assert_eq!(s.ranges.last().unwrap().1, max);
    // The size of the set's description does not depend on the width.
    for width in ALL {
        let s = set(width, r"[^\x00-\x{7f}\d]", 0, 0);
        assert!(s.ranges.len() <= 2 && s.negated);
    }
}

// ---- Class shapes ----

#[test]
fn bigvalue_literals_skip_the_one_and_two_character_optimizations() {
    // pcre2test -32: /[\x{7fffffff}]/I has first code unit \x{7fffffff},
    // /[\x{80000000}]/I is a class (starting code units \xff); /B shows
    // [^\x{80000000}] as a class, not a negated character.
    let w = Width::W32;
    assert_eq!(
        root(w, r"[\x{7fffffff}]", 0, 0),
        NodeKind::Literal(0x7fff_ffff)
    );
    let s = set(w, r"[\x{80000000}]", 0, 0);
    assert_eq!(
        (s.ranges.as_slice(), s.negated),
        (&[(0x8000_0000, 0x8000_0000)][..], false)
    );
    assert_eq!(shape(w, r"[\x{80000000}]", 0, 0), None);
    assert_eq!(shape(w, r"[^\x{80000000}]", 0, 0), None);
    assert_eq!(
        shape(w, r"[^\x{7fffffff}]", 0, 0),
        Some(ClassShape::Literals {
            first: 0x7fff_ffff,
            second: None
        })
    );
    assert_eq!(shape(w, r"[\x{80000000}\x{80000001}]", 0, 0), None);
    assert_eq!(shape(w, r"[a\x{80000000}]", 0, 0), None);
    // The class is otherwise compiled as any other: its property tests
    // are left out when \W holds every character from 256 up (#675).
    assert_eq!(
        shape(w, r"[^\d\x{80000000}\W\pL]", 0, 0),
        Some(ClassShape::Folded)
    );
    for width in WIDE {
        assert_eq!(
            shape(width, r"[\x{100}\x{101}]", 0, 0),
            Some(ClassShape::Literals {
                first: 0x100,
                second: Some(0x101)
            })
        );
    }
}

#[test]
fn extended_classes_fold_to_xclass_without_utf_in_the_wide_libraries() {
    use ClassShape::{Folded, FoldedXclass};
    let x = |negated| FoldedXclass { negated, map: true };
    for width in WIDE {
        // pcre2test /B: [ab\x{100}], an OP_XCLASS with a bitmap.
        assert_eq!(
            shape(width, r"(?[ [a\x{100}] + [b] ])", 0, 0),
            Some(x(false))
        );
        assert_eq!(
            shape(width, r"(?[ [^\x{100}a] + [b] ])", 0, 0),
            Some(x(true))
        );
        assert_eq!(shape(width, r"(?[ ![a\x{100}] ])", 0, 0), Some(x(true)));
        // A full bitmap is OP_ALLANY only in the 8-bit library; here it
        // is an OP_CLASS ([\x00-\xff]).
        assert_eq!(
            shape(width, r"(?[ [\x00-\xff] + [a] ])", 0, 0),
            Some(Folded)
        );
        // UTF mode as before.
        assert_eq!(
            shape(width, r"(?[ [\x{100}-\x{ffff}] + [a] ])", opt::UTF, 0),
            Some(x(false))
        );
    }
    assert_eq!(
        shape(Width::W8, r"(?[ [\x00-\xff] + [a] ])", 0, 0),
        Some(Folded)
    );
    // Every character above 255 is an OP_NCLASS in 16-bit mode
    // ([^\x00-`b-\xff]) but an OP_XCLASS in 32-bit mode
    // ([a\x{100}-\x{ffff}]).
    assert_eq!(
        shape(Width::W16, r"(?[ [\x{100}-\x{ffff}] + [a] ])", 0, 0),
        Some(Folded)
    );
    assert_eq!(
        shape(Width::W32, r"(?[ [\x{100}-\x{ffff}] + [a] ])", 0, 0),
        Some(x(false))
    );
    assert_eq!(
        shape(Width::W32, r"(?[ [\x{100}-\x{ffffffff}] + [a] ])", 0, 0),
        Some(Folded)
    );
}

// ---- Lookbehinds ----

#[test]
fn backslash_c_in_a_lookbehind_is_one_unit() {
    // In UTF-8 and UTF-16 mode `\C` does not parse (ABI-031), where
    // pcre2test gives error 136; -32 utf matches, as here.
    for width in [Width::W8, Width::W16] {
        let e = lower_at(width, r"(?<=\C)x", opt::UTF, 0).unwrap_err();
        assert_eq!((e.code, e.offset), (ERROR_BACKSLASH_C_LIBRARY_DISABLED, 6));
    }
    for (width, o) in [
        (Width::W32, opt::UTF),
        (Width::W8, 0),
        (Width::W16, 0),
        (Width::W32, 0),
    ] {
        let ir = ir_at(width, r"(?<=a\C)x", o, 0);
        let look = ir
            .nodes
            .iter()
            .find_map(|n| match &n.kind {
                NodeKind::Lookaround(l) => Some(l.length),
                _ => None,
            })
            .unwrap();
        assert_eq!(look, Some(ir::Length { min: 2, max: 2 }), "{width:?} {o:x}");
    }
}

// ---- Names ----

#[test]
fn name_table_order_per_width() {
    // pcre2test /I, utf: in 8-bit mode U+FB01 comes first; in 16- and
    // 32-bit mode U+10400, as upstream compares names with memcmp.
    let p = "(?J)(?<\u{fb01}>a)(?<\u{10400}>b)(?<\u{fb01}>c)\\k<\u{fb01}>\\k<\u{10400}>";
    let order = |width: Width| -> Vec<(char, u32)> {
        let ir = ir_at(width, p, opt::UTF, 0);
        ir.names
            .entries()
            .iter()
            .map(|e| {
                let text: String = match width {
                    Width::W8 => {
                        let b: Vec<u8> = e.name.iter().map(|&u| u8::try_from(u).unwrap()).collect();
                        String::from_utf8(b).unwrap()
                    }
                    Width::W16 => {
                        let w: Vec<u16> =
                            e.name.iter().map(|&u| u16::try_from(u).unwrap()).collect();
                        String::from_utf16(&w).unwrap()
                    }
                    Width::W32 => e.name.iter().map(|&u| char::from_u32(u).unwrap()).collect(),
                };
                (text.chars().next().unwrap(), e.group)
            })
            .collect()
    };
    assert_eq!(
        order(Width::W8),
        [('\u{fb01}', 1), ('\u{fb01}', 3), ('\u{10400}', 2)]
    );
    for width in WIDE {
        assert_eq!(
            order(width),
            [('\u{10400}', 2), ('\u{fb01}', 1), ('\u{fb01}', 3)],
            "{width:?}"
        );
        // References find their groups in that order.
        let ir = ir_at(width, p, opt::UTF, 0);
        let refs: Vec<Vec<u32>> = ir
            .nodes
            .iter()
            .filter_map(|n| match &n.kind {
                NodeKind::Backref(g) => Some(g.to_vec()),
                _ => None,
            })
            .collect();
        assert_eq!(refs, [vec![1, 3], vec![2]], "{width:?}");
    }
    // A prefix still comes first.
    let order = ir::names::name_order;
    assert!(order(&[0x61], &[0x61, 0x62]).is_lt());
    assert!(order(&[0xd801, 0xdc00], &[0xfb01]).is_lt());
    assert!(order(&[0x10400], &[0xfb01]).is_lt());
    assert!(order(&[0x61], &[0x62]).is_lt());
}
