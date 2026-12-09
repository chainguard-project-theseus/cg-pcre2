//! UTF-32 validation and decoding (`cg_pcre2_syntax::utf32`) and the `u32`
//! `CodeUnit` implementation.

use cg_pcre2_syntax::codes::*;
use cg_pcre2_syntax::units::{CodeUnit, UtfError};
use cg_pcre2_syntax::utf32::{
    Decoded, back_chars, decode, is_char_boundary, prev_char_start, unchecked_value_at, validate,
};
use cg_pcre2_unicode::props::{self, GeneralCategory, Script};

fn err(code: i32, offset: usize) -> Result<(), UtfError> {
    Err(UtfError { code, offset })
}

/// Every UTF-32 error code `pcre2_valid_utf.c` returns, with upstream's
/// offset: the subjects and pattern of 10.49's `testoutput12-32` and
/// `testoutput14-32`, then the edges of each rule.
#[test]
fn each_error_code_and_offset() {
    let cases: &[(&[u32], i32, usize)] = &[
        // testoutput12-32 / testoutput14-32 subjects.
        (&[0x58, 0x58, 0xd800], ERROR_UTF32_ERR1, 2),
        (&[0x58, 0x58, 0xda00], ERROR_UTF32_ERR1, 2),
        (&[0x58, 0x58, 0xdc00], ERROR_UTF32_ERR1, 2),
        (&[0x58, 0x58, 0xde00], ERROR_UTF32_ERR1, 2),
        (&[0x58, 0x58, 0xdfff], ERROR_UTF32_ERR1, 2),
        (&[0x58, 0x58, 0x11_0000], ERROR_UTF32_ERR2, 2),
        (&[0x58, 0x58, 0xd800, 0x1234], ERROR_UTF32_ERR1, 2),
        (&[0x11_0000], ERROR_UTF32_ERR2, 0),
        // testoutput12-32's pattern `\x{dc00}`.
        (&[0xdc00], ERROR_UTF32_ERR1, 0),
        // Edges: a valid pair of surrogate values is still two errors.
        (&[0xd800, 0xdc00], ERROR_UTF32_ERR1, 0),
        (&[0x41, 0xffff_ffff], ERROR_UTF32_ERR2, 1),
        (&[0x41, 0x8000_d800], ERROR_UTF32_ERR2, 1),
        (&[0x41, 0x0011_d800], ERROR_UTF32_ERR2, 1),
        (&[0x10_ffff, 0x11_0000, 0xd800], ERROR_UTF32_ERR2, 1),
    ];
    for &(units, code, offset) in cases {
        assert_eq!(validate(units), err(code, offset), "{units:x?}");
        assert_eq!(u32::validate(units), err(code, offset), "{units:x?}");
    }
    for units in [
        &[][..],
        &[0],
        &[0xd7ff],
        &[0xe000],
        &[0xffff],
        &[0x1_d800],
        &[0x10_ffff],
    ] {
        assert_eq!(validate(units), Ok(()), "{units:x?}");
    }
}

/// testoutput12-32: `/(?<=.)X/utf` on `XX\x{d800}` at offset 3 reports
/// ERR1 at offset 2.
#[test]
fn lookbehind_region_error_offset() {
    let s: &[u32] = &[0x58, 0x58, 0xd800];
    let from = back_chars(s, 3, 1);
    assert_eq!(from, 2);
    let e = validate(s.get(from..).unwrap_or_default()).unwrap_err();
    assert_eq!((e.code, from + e.offset), (ERROR_UTF32_ERR1, 2));
}

#[test]
fn decode_cases() {
    let s: &[u32] = &[0x41, 0x1_f600, 0xd800, 0x11_0000, u32::MAX, 0x10_ffff];
    assert_eq!(decode(s, 0), Some((Decoded::Char('A'), 1)));
    assert_eq!(decode(s, 1), Some((Decoded::Char('\u{1f600}'), 1)));
    assert_eq!(decode(s, 2), Some((Decoded::Invalid, 1)));
    assert_eq!(decode(s, 3), Some((Decoded::Invalid, 1)));
    assert_eq!(decode(s, 4), Some((Decoded::Invalid, 1)));
    assert_eq!(decode(s, 5), Some((Decoded::Char('\u{10ffff}'), 1)));
    assert_eq!(decode(s, 6), None);
    assert_eq!(decode(s, usize::MAX), None);
}

/// How an invalid unit reads in an unchecked subject (design 4.6): as its
/// value, one unit long, as upstream's matchers read it. A surrogate is
/// Cs; a value above U+10FFFF gets upstream's dummy record (Unknown, Cn).
#[test]
fn unchecked_values() {
    let s: &[u32] = &[0x41, 0xd800, 0xdfff, 0x11_0000, u32::MAX];
    assert_eq!(unchecked_value_at(s, 0), None);
    assert_eq!(unchecked_value_at(s, 1), Some(0xd800));
    assert_eq!(unchecked_value_at(s, 2), Some(0xdfff));
    assert_eq!(unchecked_value_at(s, 3), Some(0x11_0000));
    assert_eq!(unchecked_value_at(s, 4), Some(u32::MAX));
    assert_eq!(unchecked_value_at(s, 5), None);
    assert_eq!(u32::unchecked_char_at(s, 3), Some((0x11_0000, 1)));
    assert_eq!(u32::unchecked_char_at(s, 0), None);
    let cs = props::props(0xd800);
    assert_eq!(cs.category, GeneralCategory::Cs);
    for v in [0x11_0000, u32::MAX] {
        let r = props::props(v);
        assert!(core::ptr::eq(r, &props::DEFAULT_RECORD));
        assert_eq!(r.category, GeneralCategory::Cn);
        assert_eq!(r.script, Script::Unknown);
    }
}

#[test]
fn steps_and_boundaries() {
    let s: &[u32] = &[0x41, 0xd800, 0x11_0000];
    assert_eq!(prev_char_start(s, 0), None);
    assert_eq!(prev_char_start(s, 1), Some(0));
    assert_eq!(prev_char_start(s, 3), Some(2));
    assert_eq!(prev_char_start(s, 4), None);
    assert_eq!(prev_char_start(s, usize::MAX), None);
    for p in 0..=3 {
        assert!(is_char_boundary(s, p));
    }
    assert!(!is_char_boundary(s, 4));
    assert!(!is_char_boundary(s, usize::MAX));
}

/// Negative: `back_chars` is upstream's 32-bit rule (one unit per
/// character) and stops at 0, even for a huge lookbehind.
#[test]
fn back_chars_rule() {
    let s: &[u32] = &[0x41, 0xd800, 0x42, 0x43];
    assert_eq!(back_chars(s, 4, 1), 3);
    assert_eq!(back_chars(s, 4, 3), 1);
    assert_eq!(back_chars(s, 4, 4), 0);
    assert_eq!(back_chars(s, 4, usize::MAX), 0);
    assert_eq!(back_chars(s, 0, 1), 0);
    assert_eq!(back_chars(s, 100, 1), 3);
}

/// xorshift64.
fn next(state: &mut u64) -> u64 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    *state
}

/// Negative: random units (surrogates, values above U+10FFFF, any 32-bit
/// value) never panic or read out of bounds, and validation agrees with
/// decoding.
#[test]
fn random_sequences() {
    const UNITS: [u32; 8] = [
        0x41, 0xd7ff, 0xd800, 0xdfff, 0xe000, 0x10_ffff, 0x11_0000, 0,
    ];
    let mut state = 0x2545_f491_4f6c_dd1d_u64;
    for _ in 0..50_000 {
        let len = (next(&mut state) % 9) as usize;
        let s: Vec<u32> = (0..len)
            .map(|_| {
                let r = next(&mut state);
                match UNITS.get((r % 9) as usize) {
                    Some(&u) => u,
                    None => (r >> 32) as u32,
                }
            })
            .collect();
        let valid = s.iter().all(|&u| char::from_u32(u).is_some());
        assert_eq!(validate(&s).is_ok(), valid, "{s:x?}");
        for p in 0..len + 2 {
            match decode(&s, p) {
                Some((Decoded::Char(c), 1)) => assert_eq!(s.get(p), Some(&u32::from(c))),
                Some((Decoded::Invalid, 1)) => {
                    assert_eq!(unchecked_value_at(&s, p), s.get(p).copied());
                }
                Some(other) => panic!("{other:?}"),
                None => assert!(p >= len),
            }
            let _ = prev_char_start(&s, p);
            assert!(back_chars(&s, p, 1) <= p);
        }
    }
}

#[test]
fn code_unit_methods() {
    for u in [0u32, 0xd800, 0x11_0000, u32::MAX] {
        assert!(u.is_single());
        assert!(!u.is_continuation());
    }
    // NEL, LS and PS are one unit, UTF or not.
    let s: &[u32] = &[0x85, 0x2028, 0x2029, 0x0a, 0x1_2028];
    for utf in [false, true] {
        assert_eq!(u32::unicode_newline_at(s, 0, utf), Some(1));
        assert_eq!(u32::unicode_newline_at(s, 1, utf), Some(1));
        assert_eq!(u32::unicode_newline_at(s, 2, utf), Some(1));
        assert_eq!(u32::unicode_newline_at(s, 3, utf), None);
        assert_eq!(u32::unicode_newline_at(s, 4, utf), None);
        assert_eq!(u32::unicode_newline_at(s, 5, utf), None);
        assert!(!u32::unicode_newline_before(s, 0, utf));
        assert!(u32::unicode_newline_before(s, 3, utf));
        assert!(!u32::unicode_newline_before(s, 4, utf));
        assert!(!u32::unicode_newline_before(s, 5, utf));
        assert!(!u32::unicode_newline_before(s, 6, utf));
    }
    let mut out = Vec::new();
    u32::encode_utf('\u{1f600}', &mut out);
    assert_eq!(out, [0x1_f600]);
}
