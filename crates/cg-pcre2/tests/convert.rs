//! POSIX pattern conversion (#170): each rule `pcre2convert.3` and
//! upstream's `convert_posix()` implement, checked against the converted
//! patterns in testoutput24, plus the option, UTF and buffer checks.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic, clippy::expect_used)]

use cg_pcre2::Width;
use cg_pcre2::codes;
use cg_pcre2::convert::{
    self, ConvertError, GLOB, NO_UTF_CHECK, POSIX_BASIC, POSIX_EXTENDED, Settings, UTF,
};

fn widen(p: &[u8]) -> Vec<u32> {
    p.iter().map(|&b| u32::from(b)).collect()
}

fn narrow(units: &[u32]) -> Vec<u8> {
    units
        .iter()
        .map(|&u| u8::try_from(u).expect("8-bit output"))
        .collect()
}

/// Converts an 8-bit pattern with no buffer bound.
fn run(pattern: &[u8], options: u32) -> Result<Vec<u8>, ConvertError> {
    let mut out = Vec::new();
    convert::convert(
        &widen(pattern),
        options,
        Width::W8,
        &Settings::default(),
        None,
        &mut out,
    )?;
    Ok(narrow(&out))
}

fn ere(pattern: &[u8]) -> String {
    let out = run(pattern, POSIX_EXTENDED)
        .unwrap_or_else(|e| panic!("{:?}: {e:?}", String::from_utf8_lossy(pattern)));
    String::from_utf8(out).expect("ASCII output")
}

fn bre(pattern: &[u8]) -> String {
    let out = run(pattern, POSIX_BASIC)
        .unwrap_or_else(|e| panic!("{:?}: {e:?}", String::from_utf8_lossy(pattern)));
    String::from_utf8(out).expect("ASCII output")
}

// Every POSIX pattern of testinput24 and its converted form in testoutput24.
#[test]
fn testoutput24_extended() {
    for (input, output) in [
        (&b"<[[:a[:digit:]b]>"[..], "(*NUL)<[[:a[:digit:]b]>"),
        (b"a+\\1b\\\\c|d[ab\\c]", "(*NUL)a+1b\\\\c|d[ab\\\\c]"),
        (b"<[]bc]>", "(*NUL)<[]bc]>"),
        (b"<[^]bc]>", "(*NUL)<[^]bc]>"),
        (b"(a)\\1b", "(*NUL)(a)1b"),
        (b"(ab)c)d]", "(*NUL)(ab)c\\)d\\]"),
        (b"a***b", "(*NUL)a*b"),
        (b"a*b", "(*NUL)a*b"),
        (b"", "(*NUL)"),
    ] {
        assert_eq!(ere(input), output, "{:?}", String::from_utf8_lossy(input));
    }
}

#[test]
fn testoutput24_basic() {
    for (input, output) in [
        (
            &b"a*b+c\\+[def](ab)\\(cd\\)"[..],
            "(*NUL)a*b\\+c\\+[def]\\(ab\\)(cd)",
        ),
        (b"\\(a\\)\\1b", "(*NUL)(a)\\1b"),
        (b"how.to how\\.to", "(*NUL)how.to how\\.to"),
        (b"^how to \\^how to", "(*NUL)^how to \\^how to"),
        (b"^*abc", "(*NUL)^\\*abc"),
        (b"*abc", "(*NUL)\\*abc"),
        (b"**abc", "(*NUL)\\**abc"),
        (b"*ab\\(*cd\\)", "(*NUL)\\*ab(\\*cd)"),
        (b"^b\\(c^d\\)\\(^e^f\\)", "(*NUL)^b(c\\^d)(^e\\^f)"),
        (b"a***b", "(*NUL)a*b"),
        (b"a*b", "(*NUL)a*b"),
        (b"", "(*NUL)"),
    ] {
        assert_eq!(bre(input), output, "{:?}", String::from_utf8_lossy(input));
    }
}

// ERE: ( ) ? + { } | ^ * are metacharacters and are copied.
#[test]
fn extended_metacharacters_are_copied() {
    assert_eq!(ere(b"^(a|b)?c+d{2,3}$"), "(*NUL)^(a|b)?c+d{2,3}$");
    assert_eq!(ere(b"a^b"), "(*NUL)a^b");
    assert_eq!(ere(b"*a"), "(*NUL)*a");
}

// ERE: a backslash makes the next character literal, whatever it is.
#[test]
fn extended_backslash_makes_a_literal() {
    assert_eq!(ere(b"\\(\\)\\*\\.\\a\\1"), "(*NUL)\\(\\)\\*\\.a1");
    assert_eq!(ere(b"\\**"), "(*NUL)\\**");
    assert_eq!(ere(b"\\\\"), "(*NUL)\\\\");
}

// Both: an unmatched ) is a literal.
#[test]
fn unmatched_close_paren_is_literal() {
    assert_eq!(ere(b")"), "(*NUL)\\)");
    assert_eq!(ere(b"(a))"), "(*NUL)(a)\\)");
    assert_eq!(bre(b")"), "(*NUL)\\)");
}

// BRE: ? + | { } ( ) are literals; \( \) \{ \} are metacharacters, \1..\9
// back references, and any other escape a literal.
#[test]
fn basic_escapes() {
    assert_eq!(bre(b"a?b+c|d{e}(f)"), "(*NUL)a\\?b\\+c\\|d\\{e\\}\\(f\\)");
    assert_eq!(bre(b"\\(a\\)\\{2\\}"), "(*NUL)(a){2}");
    assert_eq!(bre(b"\\(a\\)\\9"), "(*NUL)(a)\\9");
    assert_eq!(bre(b"\\?\\+\\|\\.\\a\\0"), "(*NUL)\\?\\+\\|\\.a0");
}

// BRE: ^ is an anchor only at the start or after \(; elsewhere a literal.
#[test]
fn basic_circumflex() {
    assert_eq!(bre(b"a^"), "(*NUL)a\\^");
    assert_eq!(bre(b"\\(^a\\)"), "(*NUL)(^a)");
    assert_eq!(bre(b"^^"), "(*NUL)^\\^");
}

// BRE: * is a literal at the start, after a leading ^ or after \(.
#[test]
fn basic_leading_star() {
    assert_eq!(bre(b"*"), "(*NUL)\\*");
    assert_eq!(bre(b"^*"), "(*NUL)^\\*");
    assert_eq!(bre(b"\\(*a\\)"), "(*NUL)(\\*a)");
    assert_eq!(bre(b"a*"), "(*NUL)a*");
}

// Both: later asterisks after one are dropped, also after a bracket
// expression, which does not reset upstream's "last special".
#[test]
fn repeated_stars_collapse() {
    assert_eq!(ere(b"a**"), "(*NUL)a*");
    assert_eq!(bre(b"a**"), "(*NUL)a*");
    assert_eq!(ere(b"a*[b]*"), "(*NUL)a*[b]");
}

// Both: other PCRE2 metacharacters are escaped.
#[test]
fn literals_are_escaped() {
    assert_eq!(ere(b"a]b}"), "(*NUL)a\\]b}");
    assert_eq!(bre(b"]"), "(*NUL)\\]");
}

// Bracket expressions: copied, backslash doubled, ] first is a member,
// [:class:] kept.
#[test]
fn bracket_expressions() {
    assert_eq!(ere(b"[\\]"), "(*NUL)[\\\\]");
    assert_eq!(bre(b"[\\(]"), "(*NUL)[\\\\(]");
    assert_eq!(ere(b"[]]"), "(*NUL)[]]");
    assert_eq!(ere(b"[^]]"), "(*NUL)[^]]");
    assert_eq!(ere(b"[[:alpha:]]"), "(*NUL)[[:alpha:]]");
    assert_eq!(ere(b"[a-z.*+]"), "(*NUL)[a-z.*+]");
    assert_eq!(bre(b"[^a]*"), "(*NUL)[^a]*");
}

// NUL: a literal NUL is escaped (strchr finds the terminator), and in BRE
// a backslash before a NUL copies it bare.
#[test]
fn nul_quirks() {
    assert_eq!(run(b"a\0", POSIX_EXTENDED), Ok(b"(*NUL)a\\\0".to_vec()));
    assert_eq!(run(b"\\\0", POSIX_BASIC), Ok(b"(*NUL)\0".to_vec()));
    assert_eq!(run(b"\\\0", POSIX_EXTENDED), Ok(b"(*NUL)\\\0".to_vec()));
}

// UTF: a character of several units is copied whole and never special.
#[test]
fn utf_characters_are_copied() {
    let p = "é[ü]\\ä".as_bytes();
    let out = run(p, POSIX_BASIC | UTF).expect("valid");
    assert_eq!(out, "(*NUL)é[ü]ä".as_bytes());
}

// Negative: the two syntax errors upstream catches, reported at the end of
// the pattern.
#[test]
fn syntax_errors_report_the_pattern_end() {
    for options in [POSIX_BASIC, POSIX_EXTENDED] {
        assert_eq!(
            run(b"ab\\", options),
            Err(ConvertError {
                code: codes::ERROR_END_BACKSLASH,
                offset: 3
            })
        );
        assert_eq!(
            run(b"a[bc", options),
            Err(ConvertError {
                code: codes::ERROR_MISSING_SQUARE_BRACKET,
                offset: 4
            })
        );
        assert_eq!(
            run(b"[]", options),
            Err(ConvertError {
                code: codes::ERROR_MISSING_SQUARE_BRACKET,
                offset: 2
            })
        );
    }
}

// Negative: two conversion types, none, or an unknown bit.
#[test]
fn bad_options() {
    let bad = Err(ConvertError {
        code: codes::ERROR_BADOPTION,
        offset: 0,
    });
    for options in [
        0,
        UTF,
        POSIX_BASIC | POSIX_EXTENDED,
        GLOB | POSIX_EXTENDED,
        POSIX_BASIC | 0x100,
    ] {
        assert_eq!(run(b"a", options), bad, "{options:#x}");
    }
}

// Negative: invalid UTF with PCRE2_CONVERT_UTF is upstream's code and the
// offset of the bad character; NO_UTF_CHECK skips the check, and a cut
// character still ends at the end of the pattern.
#[test]
fn invalid_utf() {
    assert_eq!(
        run(b"ab\xc3", POSIX_EXTENDED | UTF),
        Err(ConvertError {
            code: codes::ERROR_UTF8_ERR1,
            offset: 2
        })
    );
    assert_eq!(
        run(b"a\x80", POSIX_BASIC | UTF),
        Err(ConvertError {
            code: codes::ERROR_UTF8_ERR20,
            offset: 1
        })
    );
    assert_eq!(
        run(b"ab\xf0[", POSIX_BASIC | UTF | NO_UTF_CHECK),
        Ok(b"(*NUL)ab\xf0[".to_vec())
    );
    assert_eq!(run(b"\xc3", POSIX_BASIC), Ok(b"(*NUL)\xc3".to_vec()));
}

// The 16- and 32-bit forms of the same pattern convert to the same units.
#[test]
fn wide_widths() {
    let p: Vec<u32> = vec![0x100, u32::from(b'('), 0xd800, 0xdc00, u32::from(b'*')];
    for (width, options) in [(Width::W16, POSIX_BASIC | UTF), (Width::W32, POSIX_BASIC)] {
        let mut out = Vec::new();
        let r = convert::convert(&p, options, width, &Settings::default(), None, &mut out);
        // Without UTF, 0xd800 and 0xdc00 are two plain units.
        assert_eq!(r, Ok(()));
        let mut want = widen(b"(*NUL)");
        want.extend([0x100, u32::from(b'\\'), u32::from(b'(')]);
        want.extend([0xd800, 0xdc00, u32::from(b'*')]);
        assert_eq!(out, want, "{width:?}");
    }
    let mut out = Vec::new();
    assert_eq!(
        convert::convert(
            &[0x41, 0xdc00],
            POSIX_BASIC | UTF,
            Width::W16,
            &Settings::default(),
            None,
            &mut out
        ),
        Err(ConvertError {
            code: codes::ERROR_UTF16_ERR3,
            offset: 1
        })
    );
    // 32-bit UTF: a surrogate is ERR1 (even one 16-bit UTF accepts as a
    // pair), a unit above U+10FFFF ERR2, at the offset of the bad unit.
    for (pattern, code, offset) in [
        (&[0x41, 0xd800, 0xdc00][..], codes::ERROR_UTF32_ERR1, 1),
        (&[0x41, 0x42, 0x11_0000][..], codes::ERROR_UTF32_ERR2, 2),
    ] {
        let mut out = Vec::new();
        assert_eq!(
            convert::convert(
                pattern,
                POSIX_BASIC | UTF,
                Width::W32,
                &Settings::default(),
                None,
                &mut out
            ),
            Err(ConvertError { code, offset }),
            "{pattern:x?}"
        );
    }
}

// Negative: a bounded buffer fails with NOMEMORY at the unit upstream
// fails at, keeping what upstream would have written; the error offset is
// the pattern's end.
#[test]
fn short_buffer() {
    let p = widen(b"a.b");
    let full = b"(*NUL)a.b";
    for limit in 0..full.len() {
        let mut out = Vec::new();
        let r = convert::convert(
            &p,
            POSIX_EXTENDED,
            Width::W8,
            &Settings::default(),
            Some(limit),
            &mut out,
        );
        assert_eq!(
            r,
            Err(ConvertError {
                code: codes::ERROR_NOMEMORY,
                offset: 3
            }),
            "limit {limit}"
        );
        assert_eq!(narrow(&out), full[..limit], "limit {limit}");
    }
    let mut out = Vec::new();
    let r = convert::convert(
        &p,
        POSIX_EXTENDED,
        Width::W8,
        &Settings::default(),
        Some(full.len()),
        &mut out,
    );
    assert_eq!((r, narrow(&out)), (Ok(()), full.to_vec()));
    // A two-unit character is written whole or not at all.
    let mut out = Vec::new();
    let r = convert::convert(
        &widen("aé".as_bytes()),
        POSIX_BASIC | UTF,
        Width::W8,
        &Settings::default(),
        Some(8),
        &mut out,
    );
    assert_eq!(r.map_err(|e| e.code), Err(codes::ERROR_NOMEMORY));
    assert_eq!(narrow(&out), b"(*NUL)a");
    // An escape's backslash is written before its character is checked.
    let mut out = Vec::new();
    let r = convert::convert(
        &widen(b"a+"),
        POSIX_BASIC,
        Width::W8,
        &Settings::default(),
        Some(8),
        &mut out,
    );
    assert_eq!(r.map_err(|e| e.code), Err(codes::ERROR_NOMEMORY));
    assert_eq!(narrow(&out), b"(*NUL)a\\");
    // The first error wins: a short buffer before a trailing backslash.
    let mut out = Vec::new();
    let r = convert::convert(
        &widen(b"abc\\"),
        POSIX_BASIC,
        Width::W8,
        &Settings::default(),
        Some(7),
        &mut out,
    );
    assert_eq!(r.map_err(|e| e.code), Err(codes::ERROR_NOMEMORY));
}
