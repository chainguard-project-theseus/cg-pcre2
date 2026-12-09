//! UTF-16 validation and decoding (`cg_pcre2_syntax::utf16`) and the `u16`
//! `CodeUnit` implementation.

use cg_pcre2_syntax::codes::*;
use cg_pcre2_syntax::units::{CodeUnit, UtfError};
use cg_pcre2_syntax::utf16::{
    Decoded, back_chars, decode, is_char_boundary, prev_char_start, surrogate_at, validate,
};

fn err(code: i32, offset: usize) -> Result<(), UtfError> {
    Err(UtfError { code, offset })
}

/// Every UTF-16 error code `pcre2_valid_utf.c` returns, with upstream's
/// offset: the subjects and pattern of 10.49's `testoutput12-16` and
/// `testoutput14-16`, then the edges of each rule.
#[test]
fn each_error_code_and_offset() {
    let cases: &[(&[u16], i32, usize)] = &[
        // testoutput12-16 / testoutput14-16 subjects.
        (&[0x58, 0x58, 0xd800], ERROR_UTF16_ERR1, 2),
        (&[0x58, 0x58, 0xda00], ERROR_UTF16_ERR1, 2),
        (&[0x58, 0x58, 0xdc00], ERROR_UTF16_ERR3, 2),
        (&[0x58, 0x58, 0xde00], ERROR_UTF16_ERR3, 2),
        (&[0x58, 0x58, 0xdfff], ERROR_UTF16_ERR3, 2),
        (&[0x58, 0x58, 0xd800, 0x1234], ERROR_UTF16_ERR2, 2),
        // testoutput12-16's pattern `\x{dc00}`.
        (&[0xdc00], ERROR_UTF16_ERR3, 0),
        // ERR1: a high surrogate is the last unit.
        (&[0xd800], ERROR_UTF16_ERR1, 0),
        (&[0xdbff], ERROR_UTF16_ERR1, 0),
        (&[0xd800, 0xdc00, 0xdbff], ERROR_UTF16_ERR1, 2),
        // ERR2: the offset is the high surrogate's, not the bad unit's.
        (&[0xd800, 0x41], ERROR_UTF16_ERR2, 0),
        (&[0x41, 0xdbff, 0xd800], ERROR_UTF16_ERR2, 1),
        (&[0xd800, 0xd800, 0xdc00], ERROR_UTF16_ERR2, 0),
        (&[0xd800, 0xe000], ERROR_UTF16_ERR2, 0),
        (&[0xd800, 0xd7ff], ERROR_UTF16_ERR2, 0),
        // ERR3: a low surrogate with no high one before it.
        (&[0x41, 0xdfff], ERROR_UTF16_ERR3, 1),
        (&[0xd800, 0xdc00, 0xdc00], ERROR_UTF16_ERR3, 2),
        (&[0xdc00, 0xd800], ERROR_UTF16_ERR3, 0),
    ];
    for &(units, code, offset) in cases {
        assert_eq!(validate(units), err(code, offset), "{units:x?}");
        assert_eq!(u16::validate(units), err(code, offset), "{units:x?}");
    }
    for units in [
        &[][..],
        &[0x0000],
        &[0xd7ff],
        &[0xe000],
        &[0xffff],
        &[0xd800, 0xdc00],
        &[0xdbff, 0xdfff],
        &[0x41, 0xd83d, 0xde00, 0x42],
    ] {
        assert_eq!(validate(units), Ok(()), "{units:x?}");
    }
}

/// testoutput12-16: `/(?<=.)X/utf` on `XX\x{d800}` at offset 3 reports
/// ERR1 at offset 2: the check starts one character before the start.
#[test]
fn lookbehind_region_error_offset() {
    let s: &[u16] = &[0x58, 0x58, 0xd800];
    let from = back_chars(s, 3, 1);
    assert_eq!(from, 2);
    let e = validate(s.get(from..).unwrap_or_default()).unwrap_err();
    assert_eq!((e.code, from + e.offset), (ERROR_UTF16_ERR1, 2));
}

#[test]
fn decode_cases() {
    let s: &[u16] = &[0x41, 0xd83d, 0xde00, 0xd800, 0x42, 0xdc00, 0xdbff];
    assert_eq!(decode(s, 0), Some((Decoded::Char('A'), 1)));
    assert_eq!(decode(s, 1), Some((Decoded::Char('\u{1f600}'), 2)));
    // Mid-pair: the low half alone is invalid.
    assert_eq!(decode(s, 2), Some((Decoded::Invalid, 1)));
    // A high surrogate followed by a non-surrogate.
    assert_eq!(decode(s, 3), Some((Decoded::Invalid, 1)));
    assert_eq!(decode(s, 4), Some((Decoded::Char('B'), 1)));
    // A lone low surrogate, then a high surrogate at the end.
    assert_eq!(decode(s, 5), Some((Decoded::Invalid, 1)));
    assert_eq!(decode(s, 6), Some((Decoded::Invalid, 1)));
    assert_eq!(decode(s, 7), None);
    assert_eq!(decode(s, usize::MAX), None);
    // High, high, low: the first high is alone, the second pairs.
    let s: &[u16] = &[0xd800, 0xdbff, 0xdfff];
    assert_eq!(decode(s, 0), Some((Decoded::Invalid, 1)));
    assert_eq!(decode(s, 1), Some((Decoded::Char('\u{10ffff}'), 2)));
}

/// How a lone surrogate reads in an unchecked subject (design 4.6): as its
/// own code point, one unit long. Upstream reads a lone low surrogate the
/// same way; for a lone high one it would combine the next unit.
#[test]
fn unchecked_surrogates() {
    let s: &[u16] = &[0xd800, 0x41, 0xdc00, 0xd83d, 0xde00, 0xdbff];
    assert_eq!(surrogate_at(s, 0), Some(0xd800));
    assert_eq!(surrogate_at(s, 1), None);
    assert_eq!(surrogate_at(s, 2), Some(0xdc00));
    assert_eq!(surrogate_at(s, 3), None);
    // The low half of a pair, decoded on its own.
    assert_eq!(surrogate_at(s, 4), Some(0xde00));
    assert_eq!(surrogate_at(s, 5), Some(0xdbff));
    assert_eq!(surrogate_at(s, 6), None);
    assert_eq!(u16::unchecked_char_at(s, 0), Some((0xd800, 1)));
    assert_eq!(u16::unchecked_char_at(s, 3), None);
}

#[test]
fn prev_char_start_cases() {
    let s: &[u16] = &[0x41, 0xd83d, 0xde00, 0xdc00, 0xd800];
    assert_eq!(prev_char_start(s, 0), None);
    assert_eq!(prev_char_start(s, 1), Some(0));
    assert_eq!(prev_char_start(s, 3), Some(1));
    assert_eq!(prev_char_start(s, 4), Some(3));
    assert_eq!(prev_char_start(s, 5), Some(4));
    assert_eq!(prev_char_start(s, 6), None);
    assert_eq!(prev_char_start(s, usize::MAX), None);
    // A low surrogate at 0 has nothing before it to pair with.
    assert_eq!(prev_char_start(&[0xdc00], 1), Some(0));
}

#[test]
fn boundaries() {
    let s: &[u16] = &[0x41, 0xd83d, 0xde00, 0xd800];
    assert!(is_char_boundary(s, 0));
    assert!(is_char_boundary(s, 1));
    assert!(!is_char_boundary(s, 2));
    assert!(is_char_boundary(s, 3));
    assert!(is_char_boundary(s, 4));
    assert!(!is_char_boundary(s, 5));
    assert!(!is_char_boundary(&[0xdc00], 0));
}

/// Negative: `back_chars` follows upstream's 16-bit rule (back one unit,
/// then over every low surrogate) and stops at 0.
#[test]
fn back_chars_rule() {
    let s: &[u16] = &[0x41, 0xd83d, 0xde00, 0x42];
    assert_eq!(back_chars(s, 4, 1), 3);
    assert_eq!(back_chars(s, 4, 2), 1);
    assert_eq!(back_chars(s, 4, 3), 0);
    assert_eq!(back_chars(s, 4, 4), 0);
    assert_eq!(back_chars(s, 4, usize::MAX), 0);
    assert_eq!(back_chars(s, 0, 1), 0);
    // Past the end counts as the end.
    assert_eq!(back_chars(s, 100, 1), 3);
    // A run of low surrogates is crossed in one step.
    let s: &[u16] = &[0x41, 0xdc00, 0xdc00, 0xdc00, 0x42];
    assert_eq!(back_chars(s, 4, 1), 0);
    // Low surrogates at the start: stops at 0.
    let s: &[u16] = &[0xdc00, 0xdc00];
    assert_eq!(back_chars(s, 2, 1), 0);
}

/// xorshift64.
fn next(state: &mut u64) -> u64 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    *state
}

/// Negative: on random sequences rich in surrogates (truncated pairs at
/// both ends, lone halves) nothing panics or reads out of bounds, decoding
/// agrees with the standard library's, and validation agrees with it too.
#[test]
fn random_sequences() {
    const UNITS: [u16; 8] = [0x41, 0xd7ff, 0xd800, 0xdbff, 0xdc00, 0xdfff, 0xe000, 0x2028];
    let mut state = 0x2545_f491_4f6c_dd1d_u64;
    for _ in 0..50_000 {
        let len = (next(&mut state) % 9) as usize;
        let s: Vec<u16> = (0..len)
            .map(|_| {
                let r = next(&mut state);
                UNITS.get((r % 8) as usize).copied().unwrap_or(0)
            })
            .collect();
        let std: Vec<Option<char>> = char::decode_utf16(s.iter().copied())
            .map(Result::ok)
            .collect();
        let mut ours = Vec::new();
        let mut p = 0;
        while let Some((d, len)) = decode(&s, p) {
            ours.push(match d {
                Decoded::Char(c) => Some(c),
                Decoded::Invalid => None,
            });
            p += len;
        }
        assert_eq!(ours, std, "{s:x?}");
        assert_eq!(validate(&s).is_ok(), String::from_utf16(&s).is_ok());
        for p in 0..len + 2 {
            let _ = decode(&s, p);
            let _ = surrogate_at(&s, p);
            let _ = prev_char_start(&s, p);
            let _ = is_char_boundary(&s, p);
            assert!(back_chars(&s, p, 1) <= p);
        }
    }
}

#[test]
fn code_unit_methods() {
    assert!(0x41u16.is_single());
    assert!(0xffffu16.is_single());
    assert!(!0xd800u16.is_single());
    assert!(!0xdfffu16.is_single());
    assert!(0xdc00u16.is_continuation());
    assert!(!0xdbffu16.is_continuation());
    assert!(!0x41u16.is_continuation());
    // NEL, LS and PS are one unit, UTF or not.
    let s: &[u16] = &[0x85, 0x2028, 0x2029, 0x0a, 0x2027];
    for utf in [false, true] {
        assert_eq!(u16::unicode_newline_at(s, 0, utf), Some(1));
        assert_eq!(u16::unicode_newline_at(s, 1, utf), Some(1));
        assert_eq!(u16::unicode_newline_at(s, 2, utf), Some(1));
        assert_eq!(u16::unicode_newline_at(s, 3, utf), None);
        assert_eq!(u16::unicode_newline_at(s, 4, utf), None);
        assert_eq!(u16::unicode_newline_at(s, 5, utf), None);
        assert!(!u16::unicode_newline_before(s, 0, utf));
        assert!(u16::unicode_newline_before(s, 1, utf));
        assert!(u16::unicode_newline_before(s, 3, utf));
        assert!(!u16::unicode_newline_before(s, 4, utf));
        assert!(!u16::unicode_newline_before(s, 6, utf));
    }
    let mut out = Vec::new();
    u16::encode_utf('\u{1f600}', &mut out);
    u16::encode_utf('a', &mut out);
    assert_eq!(out, [0xd83d, 0xde00, 0x61]);
}
