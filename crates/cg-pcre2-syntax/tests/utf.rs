//! UTF-8 validation and decoding (`cg_pcre2_syntax::utf`).

use cg_pcre2_syntax::codes::*;
use cg_pcre2_syntax::utf::{
    Decoded, Utf8Error, back_chars, decode, is_char_boundary, prev_char_start, validate,
};

fn err(code: i32, offset: usize) -> Result<(), Utf8Error> {
    Err(Utf8Error { code, offset })
}

/// Every UTF-8 error case of upstream 10.49 `testoutput10` (patterns and
/// subjects), with the code and offset upstream reports.
#[test]
fn upstream_testoutput10_cases() {
    let cases: &[(&[u8], i32, usize)] = &[
        // The five patterns with UTF-8 errors.
        (b"[\xc3]", ERROR_UTF8_ERR6, 1),
        (b"\xc3", ERROR_UTF8_ERR1, 0),
        (b"\xc3\xc3\xc3xxx", ERROR_UTF8_ERR6, 0),
        (
            b"\xc3\x82\x82\x82\x82\x82\x82\x82\x82\xc3",
            ERROR_UTF8_ERR20,
            2,
        ),
        // Subjects.
        (b"X\xdf", ERROR_UTF8_ERR1, 1),
        (b"XX\xef", ERROR_UTF8_ERR2, 2),
        (b"XXX\xef\x80", ERROR_UTF8_ERR1, 3),
        (b"X\xf7", ERROR_UTF8_ERR3, 1),
        (b"XX\xf7\x80", ERROR_UTF8_ERR2, 2),
        (b"XXX\xf7\x80\x80", ERROR_UTF8_ERR1, 3),
        (b"\xfb", ERROR_UTF8_ERR4, 0),
        (b"\xfb\x80", ERROR_UTF8_ERR3, 0),
        (b"\xfb\x80\x80", ERROR_UTF8_ERR2, 0),
        (b"\xfb\x80\x80\x80", ERROR_UTF8_ERR1, 0),
        (b"\xfd", ERROR_UTF8_ERR5, 0),
        (b"\xfd\x80", ERROR_UTF8_ERR4, 0),
        (b"\xfd\x80\x80", ERROR_UTF8_ERR3, 0),
        (b"\xfd\x80\x80\x80", ERROR_UTF8_ERR2, 0),
        (b"\xfd\x80\x80\x80\x80", ERROR_UTF8_ERR1, 0),
        (b"\xdf\x7f", ERROR_UTF8_ERR6, 0),
        (b"\xef\x7f\x80", ERROR_UTF8_ERR6, 0),
        (b"\xef\x80\x7f", ERROR_UTF8_ERR7, 0),
        (b"\xf7\x7f\x80\x80", ERROR_UTF8_ERR6, 0),
        (b"\xf7\x80\x7f\x80", ERROR_UTF8_ERR7, 0),
        (b"\xf7\x80\x80\x7f", ERROR_UTF8_ERR8, 0),
        (b"\xfb\x7f\x80\x80\x80", ERROR_UTF8_ERR6, 0),
        (b"\xfb\x80\x7f\x80\x80", ERROR_UTF8_ERR7, 0),
        (b"\xfb\x80\x80\x7f\x80", ERROR_UTF8_ERR8, 0),
        (b"\xfb\x80\x80\x80\x7f", ERROR_UTF8_ERR9, 0),
        (b"\xfd\x7f\x80\x80\x80\x80", ERROR_UTF8_ERR6, 0),
        (b"\xfd\x80\x7f\x80\x80\x80", ERROR_UTF8_ERR7, 0),
        (b"\xfd\x80\x80\x7f\x80\x80", ERROR_UTF8_ERR8, 0),
        (b"\xfd\x80\x80\x80\x7f\x80", ERROR_UTF8_ERR9, 0),
        (b"\xfd\x80\x80\x80\x80\x7f", ERROR_UTF8_ERR10, 0),
        (b"\xed\xa0\x80", ERROR_UTF8_ERR14, 0),
        (b"\xc0\x8f", ERROR_UTF8_ERR15, 0),
        (b"\xe0\x80\x8f", ERROR_UTF8_ERR16, 0),
        (b"\xf0\x80\x80\x8f", ERROR_UTF8_ERR17, 0),
        (b"\xf8\x80\x80\x80\x8f", ERROR_UTF8_ERR18, 0),
        (b"\xfc\x80\x80\x80\x80\x8f", ERROR_UTF8_ERR19, 0),
        (b"\x80", ERROR_UTF8_ERR20, 0),
        (b"\xfe", ERROR_UTF8_ERR21, 0),
        (b"\xff", ERROR_UTF8_ERR21, 0),
        (b"XX\xfb\x80\x80\x80\x80", ERROR_UTF8_ERR11, 2),
        (b"XX\xfd\x80\x80\x80\x80\x80", ERROR_UTF8_ERR12, 2),
        (b"XX\xf7\xbf\xbf\xbf", ERROR_UTF8_ERR13, 2),
        (b"XX\xdf", ERROR_UTF8_ERR1, 2),
        (b"XX\xef", ERROR_UTF8_ERR2, 2),
        (b"XX\xef\x80", ERROR_UTF8_ERR1, 2),
        (b"\xf7", ERROR_UTF8_ERR3, 0),
        (b"\xf7\x80", ERROR_UTF8_ERR2, 0),
        (b"\xf7\x80\x80", ERROR_UTF8_ERR1, 0),
        (b"X\xc0\x80", ERROR_UTF8_ERR15, 1),
        (b"XX\xc1\x8f", ERROR_UTF8_ERR15, 2),
        (b"XXX\xe0\x9f\x80", ERROR_UTF8_ERR16, 3),
        (b"\xf0\x8f\x80\x80", ERROR_UTF8_ERR17, 0),
        (b"\xf8\x87\x80\x80\x80", ERROR_UTF8_ERR18, 0),
        (b"\xfc\x83\x80\x80\x80\x80", ERROR_UTF8_ERR19, 0),
        (b"\xfe\x80\x80\x80\x80\x80", ERROR_UTF8_ERR21, 0),
        (b"\xff\x80\x80\x80\x80\x80", ERROR_UTF8_ERR21, 0),
        (b"\xf8\x88\x80\x80\x80", ERROR_UTF8_ERR11, 0),
        (b"\xf9\x87\x80\x80\x80", ERROR_UTF8_ERR11, 0),
        (b"\xfc\x84\x80\x80\x80\x80", ERROR_UTF8_ERR12, 0),
        (b"\xfd\x83\x80\x80\x80\x80", ERROR_UTF8_ERR12, 0),
        (b"X\xdfabcd", ERROR_UTF8_ERR6, 1),
        (b"X\xdfabcd\xdf", ERROR_UTF8_ERR6, 1),
    ];
    for &(bytes, code, offset) in cases {
        assert_eq!(validate(bytes), err(code, offset), "{bytes:x?}");
    }
    // testoutput10's "Expect no match" subjects are valid.
    for bytes in [
        &b"\xc3\x8f"[..],
        b"\xe0\xaf\x80",
        b"\xe1\x80\x80",
        b"\xf0\x9f\x80\x80",
        b"\xf1\x8f\x80\x80",
    ] {
        assert_eq!(validate(bytes), Ok(()), "{bytes:x?}");
    }
}

/// One case per error code, ERR1..ERR21 in order, including the
/// boundaries of each class.
#[test]
fn each_error_code() {
    let cases: &[(&[u8], i32, usize)] = &[
        (b"ab\xc2", ERROR_UTF8_ERR1, 2),
        (b"ab\xe0", ERROR_UTF8_ERR2, 2),
        (b"\xf0", ERROR_UTF8_ERR3, 0),
        (b"\xf8", ERROR_UTF8_ERR4, 0),
        (b"\xfc", ERROR_UTF8_ERR5, 0),
        (b"a\xc2a", ERROR_UTF8_ERR6, 1),
        (b"a\xe2\x82a", ERROR_UTF8_ERR7, 1),
        (b"a\xf0\x9f\x98a", ERROR_UTF8_ERR8, 1),
        (b"\xf8\x88\x80\x80a", ERROR_UTF8_ERR9, 0),
        (b"\xfc\x84\x80\x80\x80a", ERROR_UTF8_ERR10, 0),
        (b"\xfb\xbf\xbf\xbf\xbf", ERROR_UTF8_ERR11, 0),
        (b"\xfd\xbf\xbf\xbf\xbf\xbf", ERROR_UTF8_ERR12, 0),
        (b"\xf4\x90\x80\x80", ERROR_UTF8_ERR13, 0),
        (b"\xf5\x80\x80\x80", ERROR_UTF8_ERR13, 0),
        (b"\xed\xbf\xbf", ERROR_UTF8_ERR14, 0),
        (b"\xc1\xbf", ERROR_UTF8_ERR15, 0),
        (b"\xe0\x9f\xbf", ERROR_UTF8_ERR16, 0),
        (b"\xf0\x8f\xbf\xbf", ERROR_UTF8_ERR17, 0),
        (b"\xf8\x87\xbf\xbf\xbf", ERROR_UTF8_ERR18, 0),
        (b"\xfc\x83\xbf\xbf\xbf\xbf", ERROR_UTF8_ERR19, 0),
        (b"\xc3\xa9\xbf", ERROR_UTF8_ERR20, 2),
        (b"\xc3\xa9\xff", ERROR_UTF8_ERR21, 2),
    ];
    for &(bytes, code, offset) in cases {
        assert_eq!(validate(bytes), err(code, offset), "{bytes:x?}");
    }
    // The last valid value of each length and the class boundaries.
    for bytes in [
        &b""[..],
        b"\x7f",
        b"\xc2\x80",
        b"\xdf\xbf",
        b"\xe0\xa0\x80",
        b"\xed\x9f\xbf",
        b"\xee\x80\x80",
        b"\xef\xbf\xbf",
        b"\xf0\x90\x80\x80",
        b"\xf4\x8f\xbf\xbf",
    ] {
        assert_eq!(validate(bytes), Ok(()), "{bytes:x?}");
    }
}

/// Checks `validate` and `decode` against `core::str::from_utf8` on one
/// input: validity, the error offset (upstream's offset is the start of the
/// bad character, which is `valid_up_to`), and the decoded characters.
fn check_against_std(bytes: &[u8]) {
    let ours = validate(bytes);
    match core::str::from_utf8(bytes) {
        Ok(s) => {
            assert_eq!(ours, Ok(()), "{bytes:x?}");
            let mut pos = 0;
            for ch in s.chars() {
                assert_eq!(
                    decode(bytes, pos),
                    Some((Decoded::Char(ch), ch.len_utf8())),
                    "{bytes:x?} at {pos}"
                );
                pos += ch.len_utf8();
            }
            assert_eq!(decode(bytes, pos), None);
        }
        Err(e) => {
            let offset = e.valid_up_to();
            assert_eq!(ours.map_err(|e| e.offset), Err(offset), "{bytes:x?}");
            // Decoding forward meets an Invalid exactly at the error.
            let mut pos = 0;
            while let Some((Decoded::Char(_), len)) = decode(bytes, pos) {
                pos += len;
            }
            assert_eq!(pos, offset, "{bytes:x?}");
            assert_eq!(
                decode(bytes, pos),
                Some((Decoded::Invalid, 1)),
                "{bytes:x?}"
            );
        }
    }
}

/// The boundary bytes of every UTF-8 byte class, including each
/// continuation sub-range a lead byte treats differently.
const EDGES: [u8; 30] = [
    0x00, 0x7f, 0x80, 0x8f, 0x90, 0x9f, 0xa0, 0xbf, 0xc0, 0xc1, 0xc2, 0xdf, 0xe0, 0xe1, 0xec, 0xed,
    0xee, 0xef, 0xf0, 0xf1, 0xf3, 0xf4, 0xf5, 0xf7, 0xf8, 0xfb, 0xfc, 0xfd, 0xfe, 0xff,
];

#[test]
fn exhaustive_one_two_three_bytes() {
    for a in 0..=255u8 {
        check_against_std(&[a]);
        for b in 0..=255u8 {
            check_against_std(&[a, b]);
            for c in 0..=255u8 {
                check_against_std(&[a, b, c]);
            }
        }
    }
}

/// Every 4-byte sequence whose first byte is anything and whose other bytes
/// are drawn from `EDGES`. The unreduced 2^32 run is
/// `exhaustive_four_bytes_full`.
#[test]
fn exhaustive_four_bytes_classes() {
    for a in 0..=255u8 {
        for &b in &EDGES {
            for &c in &EDGES {
                for &d in &EDGES {
                    check_against_std(&[a, b, c, d]);
                }
            }
        }
    }
}

/// All 2^32 4-byte sequences. Too slow for a debug test run; run it with
/// `cargo test --release -p cg-pcre2-syntax --test utf -- --ignored`.
#[test]
#[ignore = "slow: 2^32 inputs, run with --release -- --ignored"]
fn exhaustive_four_bytes_full() {
    for a in 0..=255u8 {
        for b in 0..=255u8 {
            for c in 0..=255u8 {
                for d in 0..=255u8 {
                    let bytes = [a, b, c, d];
                    let std_ok = core::str::from_utf8(&bytes)
                        .map(|_| ())
                        .map_err(|e| e.valid_up_to());
                    let ours = validate(&bytes).map_err(|e| e.offset);
                    assert_eq!(ours, std_ok, "{bytes:x?}");
                }
            }
        }
    }
}

/// Decodes forward from 0, checking that every step stays in bounds, and
/// returns the decode positions (including the end).
fn forward_positions(bytes: &[u8]) -> Vec<usize> {
    let mut out = vec![0];
    let mut pos = 0;
    while let Some((_, len)) = decode(bytes, pos) {
        assert!((1..=4).contains(&len));
        pos += len;
        assert!(pos <= bytes.len());
        out.push(pos);
    }
    out
}

/// On any input, `prev_char_start` undoes every forward step, so stepping
/// backward from the end visits exactly the positions decoding forward
/// visits. Allocation-free: it runs on every input of up to 3 bytes.
fn check_round_trip(bytes: &[u8]) {
    let valid = validate(bytes).is_ok();
    assert_eq!(prev_char_start(bytes, 0), None);
    let mut pos = 0;
    while let Some((_, len)) = decode(bytes, pos) {
        assert!((1..=4).contains(&len), "{bytes:x?} at {pos}");
        if valid {
            assert!(is_char_boundary(bytes, pos), "{bytes:x?} at {pos}");
        }
        let next = pos + len;
        assert!(next <= bytes.len(), "{bytes:x?} at {pos}");
        assert_eq!(prev_char_start(bytes, next), Some(pos), "{bytes:x?}");
        pos = next;
    }
    assert_eq!(pos, bytes.len());
}

/// Negative: arbitrary bytes, including every invalid form and every
/// truncation, never make the decoder panic or step out of bounds, and the
/// backward walk agrees with the forward walk even on invalid text. Every
/// input of up to 2 bytes, 3-byte inputs with any first byte and the rest
/// from `EDGES`, and 4-byte inputs from `EDGES`.
#[test]
fn decoder_total_on_short_inputs() {
    for a in 0..=255u8 {
        check_round_trip(&[a]);
        for b in 0..=255u8 {
            check_round_trip(&[a, b]);
        }
        for &b in &EDGES {
            for &c in &EDGES {
                check_round_trip(&[a, b, c]);
            }
        }
    }
    for &a in &EDGES {
        for &b in &EDGES {
            for &c in &EDGES {
                for &d in &EDGES {
                    check_round_trip(&[a, b, c, d]);
                }
            }
        }
    }
}

/// A small deterministic generator (xorshift64*), so the test needs no
/// dependencies.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    /// A byte biased toward the interesting UTF-8 range.
    fn byte(&mut self) -> u8 {
        let r = self.next();
        let b = r.to_le_bytes()[1];
        match r % 4 {
            0 => b & 0x7f,
            1 => 0x80 | (b & 0x3f),
            _ => b,
        }
    }
}

#[test]
fn decoder_total_on_random_inputs() {
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    for _ in 0..20_000 {
        let len = (rng.next() % 24) as usize;
        let bytes: Vec<u8> = (0..len).map(|_| rng.byte()).collect();
        check_round_trip(&bytes);
        check_against_std(&bytes);
        // Out-of-range positions are refused, not read.
        assert_eq!(decode(&bytes, bytes.len()), None);
        assert_eq!(decode(&bytes, usize::MAX), None);
        assert_eq!(prev_char_start(&bytes, bytes.len() + 1), None);
        assert_eq!(prev_char_start(&bytes, usize::MAX), None);
        assert!(!is_char_boundary(&bytes, bytes.len() + 1));
        assert!(!is_char_boundary(&bytes, usize::MAX));
        assert!(back_chars(&bytes, usize::MAX, usize::MAX) == 0);
    }
}

#[test]
fn round_trip_on_valid_text() {
    let text =
        "a\u{7f}\u{80}é\u{7ff}\u{800}€\u{d7ff}\u{e000}\u{fffd}\u{ffff}\u{10000}😀\u{10ffff}z";
    let bytes = text.as_bytes();
    check_round_trip(bytes);
    let starts: Vec<usize> = text.char_indices().map(|(i, _)| i).collect();
    let fwd = forward_positions(bytes);
    assert_eq!(&fwd[..fwd.len() - 1], &starts[..]);
    for i in 0..=bytes.len() {
        assert_eq!(is_char_boundary(bytes, i), text.is_char_boundary(i), "{i}");
    }
    // back_chars agrees with prev_char_start on valid text.
    for (k, &p) in fwd.iter().enumerate() {
        for n in 0..=k + 1 {
            let want = fwd[k.saturating_sub(n)];
            assert_eq!(back_chars(bytes, p, n), want, "pos {p} n {n}");
        }
    }
}

/// Invalid sequences decode as one-byte `Invalid`, and the bytes after them
/// decode on their own.
#[test]
fn invalid_sequences_decode_as_single_bytes() {
    use Decoded::{Char, Invalid};
    let cases: &[(&[u8], &[Decoded])] = &[
        (b"\x80", &[Invalid]),
        (b"\xc0\x80", &[Invalid, Invalid]),
        (b"\xc1\xbf", &[Invalid, Invalid]),
        (b"\xe0\x80\x80", &[Invalid, Invalid, Invalid]),
        (b"\xed\xa0\x80", &[Invalid, Invalid, Invalid]),
        (b"\xf0\x80\x80\x80", &[Invalid, Invalid, Invalid, Invalid]),
        (b"\xf4\x90\x80\x80", &[Invalid, Invalid, Invalid, Invalid]),
        (b"\xf5\x80\x80\x80", &[Invalid, Invalid, Invalid, Invalid]),
        (b"\xe2\x82", &[Invalid, Invalid]),
        (b"\xe2\x82A", &[Invalid, Invalid, Char('A')]),
        (b"\xf0A", &[Invalid, Char('A')]),
        (b"\xfe\xff", &[Invalid, Invalid]),
        (b"\xc3\xc3\xa9", &[Invalid, Char('é')]),
    ];
    for &(bytes, want) in cases {
        let mut got = Vec::new();
        let mut pos = 0;
        while let Some((d, len)) = decode(bytes, pos) {
            got.push(d);
            pos += len;
        }
        assert_eq!(&got[..], want, "{bytes:x?}");
        check_round_trip(bytes);
    }
}

#[test]
fn char_boundaries() {
    let s = b"a\xc3\xa9b";
    assert!(is_char_boundary(s, 0));
    assert!(is_char_boundary(s, 1));
    assert!(!is_char_boundary(s, 2));
    assert!(is_char_boundary(s, 3));
    assert!(is_char_boundary(s, 4));
    assert!(!is_char_boundary(s, 5));
    assert!(is_char_boundary(b"", 0));
    // Only the continuation-byte test, as upstream's NOT_FIRSTCU: a stray
    // lead byte is a boundary, a continuation byte at 0 is not.
    assert!(is_char_boundary(b"\xff", 0));
    assert!(!is_char_boundary(b"\x80", 0));
}

/// `back_chars` reproduces upstream's lookbehind back-up, so the subject
/// check starts where upstream's does (testoutput10 "Similar tests with
/// offsets").
#[test]
fn back_chars_matches_upstream_lookbehind_start() {
    let subject = b"X\xdfabcd";
    // (?<=x)badutf, offset=2: checks from 1, ERR6 at 1.
    let from = back_chars(subject, 2, 1);
    assert_eq!(from, 1);
    assert_eq!(
        validate(&subject[from..]).map_err(|e| e.offset + from),
        Err(1)
    );
    // offset=3: checks from 2, valid.
    assert_eq!(back_chars(subject, 3, 1), 2);
    assert_eq!(validate(&subject[2..]), Ok(()));
    // (?<=xxxx)badutf on X\xdfabc\xdf, offset=6: ERR1 at 5.
    let subject = b"X\xdfabc\xdf";
    let from = back_chars(subject, 6, 4);
    assert_eq!(from, 2);
    assert_eq!(
        validate(&subject[from..]).map_err(|e| (e.code, e.offset + from)),
        Err((ERROR_UTF8_ERR1, 5))
    );
    // Runs of continuation bytes are skipped as one step, stopping at 0.
    assert_eq!(back_chars(b"a\x80\x80X", 3, 1), 0);
    assert_eq!(back_chars(b"\x80\x80\x80", 3, 1), 0);
    assert_eq!(back_chars(b"abc", 3, 0), 3);
    assert_eq!(back_chars(b"abc", 3, 100), 0);
}
