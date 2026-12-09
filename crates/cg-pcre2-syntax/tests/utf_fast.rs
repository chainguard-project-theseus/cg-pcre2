//! The UTF-8 check's fast paths (design 9 item 3), the shift DFA
//! `is_valid` (#261) and the standard library's `core::str::from_utf8`
//! (#189), against the classifying validator, upstream's `valid_utf` port.
//!
//! - `is_valid` and `core::str::from_utf8` accept exactly what the
//!   classifying validator accepts, for every byte string of up to 3 bytes
//!   and for 4-byte strings whose first two bytes are anything and whose
//!   last two run over every class boundary. `every_4_byte_string`
//!   (ignored: run it with
//!   `cargo test --release -p cg-pcre2-syntax --test utf_fast -- --ignored`)
//!   covers all 2^32 4-byte strings.
//! - `is_valid` splits long input into two halves and skips all-ASCII
//!   blocks: invalid sequences at and around the split and the block
//!   edges of both halves, and ASCII blocks inside a character, give the
//!   classifying validator's result.
//! - For the same strings, and for random strings with invalid sequences at
//!   random positions (the start, the end, and straddling 16- and 32-byte
//!   chunk boundaries), `validate` gives exactly the classifying
//!   validator's result: valid, or the same code and offset.
//! - Negative: each of `UTF8_ERR1..21` through the fast path, after valid
//!   prefixes of several lengths.
// Test helpers outside #[test] functions panic on unexpected results too.
#![allow(clippy::panic, clippy::expect_used, clippy::unwrap_used)]

use cg_pcre2_syntax::codes::*;
use cg_pcre2_syntax::utf::{Utf8Error, is_valid, validate, validate_classifying};

/// Fails with the input if the fast path, the classifying validator and
/// the standard library disagree.
fn check(bytes: &[u8]) {
    let slow = validate_classifying(bytes);
    let std_ok = core::str::from_utf8(bytes).is_ok();
    assert_eq!(std_ok, slow.is_ok(), "std vs classifying on {bytes:x?}");
    assert_eq!(
        is_valid(bytes),
        slow.is_ok(),
        "dfa vs classifying on {bytes:x?}"
    );
    assert_eq!(validate(bytes), slow, "fast vs classifying on {bytes:x?}");
}

/// Both ends of every byte interval either validator distinguishes: ASCII,
/// continuation bytes split where a second byte's checks change (0x8f/0x90,
/// 0x9f/0xa0, the 0x20/0x30/0x38/0x3c bit tests), and every lead-byte
/// class and special lead byte.
const BOUNDARIES: &[u8] = &[
    0x00, 0x01, 0x41, 0x7e, 0x7f, 0x80, 0x81, 0x83, 0x84, 0x87, 0x88, 0x8f, 0x90, 0x9f, 0xa0, 0xaf,
    0xb0, 0xbf, 0xc0, 0xc1, 0xc2, 0xc3, 0xdf, 0xe0, 0xe1, 0xec, 0xed, 0xee, 0xef, 0xf0, 0xf1, 0xf3,
    0xf4, 0xf5, 0xf7, 0xf8, 0xf9, 0xfb, 0xfc, 0xfd, 0xfe, 0xff,
];

/// Runs `f(lead)` for every lead byte on its own thread.
fn per_lead_byte(f: impl Fn(u8) + Sync) {
    let f = &f;
    std::thread::scope(|s| {
        let handles: Vec<_> = (0..=255u8).map(|a| s.spawn(move || f(a))).collect();
        for h in handles {
            h.join().unwrap();
        }
    });
}

#[test]
fn every_string_up_to_3_bytes() {
    check(b"");
    per_lead_byte(|a| {
        check(&[a]);
        for b in 0..=255u8 {
            check(&[a, b]);
            for c in 0..=255u8 {
                check(&[a, b, c]);
            }
        }
    });
}

#[test]
fn every_4_byte_string_over_boundaries() {
    per_lead_byte(|a| {
        for b in 0..=255u8 {
            for &c in BOUNDARIES {
                for &d in BOUNDARIES {
                    check(&[a, b, c, d]);
                }
            }
        }
    });
}

#[test]
#[ignore = "2^32 strings: run in release"]
fn every_4_byte_string() {
    per_lead_byte(|a| {
        for b in 0..=255u8 {
            for c in 0..=255u8 {
                for d in 0..=255u8 {
                    check(&[a, b, c, d]);
                }
            }
        }
    });
}

/// Every 5- and 6-byte string made of boundary bytes after a lead byte of
/// the 5- and 6-byte forms (upstream classifies these; std rejects them).
#[test]
fn long_forms_over_boundaries() {
    per_lead_byte(|a| {
        if a < 0xf8 {
            return;
        }
        for &b in BOUNDARIES {
            for &c in BOUNDARIES {
                for &d in BOUNDARIES {
                    check(&[a, b, c, d, 0x80]);
                    check(&[a, b, c, d, 0x7f]);
                    check(&[a, b, c, d, 0x80, 0x80]);
                    check(&[a, b, c, d, 0x80, 0xc0]);
                }
            }
        }
    });
}

/// xorshift64*: a fixed-seed generator, so failures reproduce.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }
    fn below(&mut self, n: usize) -> usize {
        usize::try_from(self.next() % n as u64).unwrap()
    }
}

/// A valid character of 1 to 4 bytes, mostly from the edges of each
/// length.
fn push_valid_char(rng: &mut Rng, out: &mut Vec<u8>) {
    const EDGES: &[u32] = &[
        0x00, 0x41, 0x7f, 0x80, 0xe9, 0x7ff, 0x800, 0xfff, 0x1000, 0xd7ff, 0xe000, 0xfffd, 0xffff,
        0x1_0000, 0x1_f600, 0x3_ffff, 0x4_0000, 0xf_ffff, 0x10_0000, 0x10_ffff,
    ];
    let v = if rng.below(4) == 0 {
        EDGES[rng.below(EDGES.len())]
    } else {
        match rng.below(4) {
            0 => u32::try_from(rng.below(0x80)).unwrap(),
            1 => u32::try_from(0x80 + rng.below(0x780)).unwrap(),
            2 => u32::try_from(0x800 + rng.below(0xf800)).unwrap(),
            _ => u32::try_from(0x1_0000 + rng.below(0x10_0000)).unwrap(),
        }
    };
    let ch = char::from_u32(v).unwrap_or('\u{fffd}');
    let mut buf = [0u8; 4];
    out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
}

/// An invalid sequence: one per class the classifying validator reports.
const INVALID: &[&[u8]] = &[
    b"\x80",
    b"\xbf",
    b"\xc0\x80",
    b"\xc1\xbf",
    b"\xc2",
    b"\xc2\x41",
    b"\xe0\x80\x80",
    b"\xe0\x9f\xbf",
    b"\xe2\x82",
    b"\xe2\x41\x80",
    b"\xe2\x82\x41",
    b"\xed\xa0\x80",
    b"\xed\xbf\xbf",
    b"\xf0\x8f\xbf\xbf",
    b"\xf0\x9f\x98",
    b"\xf0\x9f\x98\x41",
    b"\xf4\x90\x80\x80",
    b"\xf5\x80\x80\x80",
    b"\xf7\xbf\xbf\xbf",
    b"\xf8\x88\x80\x80\x80",
    b"\xf8\x87\x80\x80\x80",
    b"\xfb\x80\x80",
    b"\xfc\x84\x80\x80\x80\x80",
    b"\xfc\x83\x80\x80\x80\x80",
    b"\xfd\x80\x80\x80\x80\x41",
    b"\xfe",
    b"\xff",
];

/// Random valid text with up to three invalid sequences inserted: at a
/// random character boundary, at the start, at the end, or across a 16- or
/// 32-byte chunk boundary (the sequence starts 1 to 5 bytes before it).
#[test]
fn random_strings_with_invalid_sequences() {
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let mut invalid = 0;
    for round in 0..200_000 {
        let mut text = Vec::new();
        let chars = rng.below(80);
        for _ in 0..chars {
            push_valid_char(&mut rng, &mut text);
        }
        if round % 8 == 0 {
            check(&text);
        }
        for _ in 0..=rng.below(3) {
            let bad = INVALID[rng.below(INVALID.len())];
            let at = match rng.below(5) {
                0 => 0,
                1 => text.len(),
                2 | 3 => {
                    let chunk = if rng.below(2) == 0 { 16 } else { 32 };
                    let edge = chunk * (1 + rng.below(4));
                    edge.saturating_sub(1 + rng.below(5)).min(text.len())
                }
                _ => rng.below(text.len() + 1),
            };
            // Any position: a sequence inside a character is a test too.
            text.splice(at..at, bad.iter().copied());
        }
        check(&text);
        // A sequence spliced into a character can complete it.
        if validate(&text).is_err() {
            invalid += 1;
        }
    }
    assert!(invalid > 190_000, "only {invalid} invalid strings");
}

/// Each error code through the fast path, after valid prefixes that end at,
/// before and after 16- and 32-byte chunk boundaries: the offset is the
/// prefix length plus the classifying validator's offset.
#[test]
fn each_error_code_after_a_valid_prefix() {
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
        (b"\xed\xbf\xbf", ERROR_UTF8_ERR14, 0),
        (b"\xc1\xbf", ERROR_UTF8_ERR15, 0),
        (b"\xe0\x9f\xbf", ERROR_UTF8_ERR16, 0),
        (b"\xf0\x8f\xbf\xbf", ERROR_UTF8_ERR17, 0),
        (b"\xf8\x87\xbf\xbf\xbf", ERROR_UTF8_ERR18, 0),
        (b"\xfc\x83\xbf\xbf\xbf\xbf", ERROR_UTF8_ERR19, 0),
        (b"\xc3\xa9\xbf", ERROR_UTF8_ERR20, 2),
        (b"\xc3\xa9\xff", ERROR_UTF8_ERR21, 2),
    ];
    // ASCII and multibyte prefixes of 0..=70 bytes.
    let unit = "x\u{e9}\u{4e2d}\u{1f600}";
    let multibyte: Vec<u8> = unit.repeat(8).into_bytes();
    let mut prefixes: Vec<Vec<u8>> = (0..=70).map(|n| vec![b'a'; n]).collect();
    prefixes.extend(
        (0..=multibyte.len())
            .filter(|&n| core::str::from_utf8(&multibyte[..n]).is_ok())
            .map(|n| multibyte[..n].to_vec()),
    );
    for prefix in &prefixes {
        for &(tail, code, offset) in cases {
            let bytes = [prefix.as_slice(), tail].concat();
            let want = Err(Utf8Error {
                code,
                offset: prefix.len() + offset,
            });
            assert_eq!(validate(&bytes), want, "{bytes:x?}");
            assert_eq!(validate_classifying(&bytes), want, "{bytes:x?}");
            // Valid text after the error changes nothing.
            let more = [bytes.as_slice(), "tail \u{e9}".as_bytes()].concat();
            if tail.last().is_some_and(|&b| b < 0x80) || tail.len() > 1 {
                check(&more);
            }
        }
        check(prefix);
        assert_eq!(validate(prefix), Ok(()));
    }
}

/// The DFA's block size and its two-lane split (`is_valid`): long valid
/// texts, with invalid sequences spliced in at and around the middle, at
/// and around every 64-byte block edge of both halves, and at the ends.
/// The texts are ASCII, multibyte, or ASCII runs between multibyte
/// characters, so both lanes take every skip/feed combination.
#[test]
fn long_strings_around_the_split_and_block_edges() {
    let mut rng = Rng(0x2545_f491_4f6c_dd1d);
    for round in 0..3_000 {
        let target = 128 + rng.below(1_200);
        let mut text = Vec::new();
        while text.len() < target {
            match round % 3 {
                0 => text.push(b'a' + u8::try_from(rng.below(26)).unwrap()),
                1 => push_valid_char(&mut rng, &mut text),
                _ => {
                    if rng.below(40) == 0 {
                        push_valid_char(&mut rng, &mut text);
                    } else {
                        text.push(b' ');
                    }
                }
            }
        }
        check(&text);
        let mid = text.len() / 2;
        let mut spots = vec![0, text.len()];
        spots.extend(mid.saturating_sub(6)..=(mid + 6).min(text.len()));
        for edge in (64..text.len())
            .step_by(64)
            .chain((mid + 64..text.len()).step_by(64))
        {
            spots.extend(edge.saturating_sub(5)..=(edge + 1).min(text.len()));
        }
        // A sample of the spots per text keeps the test fast.
        for _ in 0..12 {
            let at = spots[rng.below(spots.len())];
            let bad = INVALID[rng.below(INVALID.len())];
            let mut t = text.clone();
            t.splice(at..at, bad.iter().copied());
            check(&t);
        }
    }
}

/// Negative: an all-ASCII block that starts inside a character is not
/// skipped. A partial character ends each block in turn, of the first lane
/// and of the second, and the bytes that would complete it come after the
/// next block, so skipping that block would accept the text.
#[test]
fn ascii_block_after_a_partial_character() {
    let cases: &[(&[u8], &[u8])] = &[
        (b"\xc3", b"\xa9"),
        (b"\xe2\x82", b"\xac"),
        (b"\xe2", b"\x82\xac"),
        (b"\xf0\x9f\x98", b"\x80"),
        (b"\xf0", b"\x9f\x98\x80"),
        (b"\xe0", b"\xa0\x80"),
        (b"\xf4\x8f", b"\xbf\xbf"),
    ];
    for len in [127, 128, 129, 200, 256, 257, 1_000] {
        for &(partial, rest) in cases {
            for end in (64..len).step_by(64) {
                let mut t = vec![b'a'; len];
                let start = end - partial.len();
                t.splice(start..end, partial.iter().copied());
                check(&t);
                assert!(!is_valid(&t), "{t:x?}");
                assert_eq!(validate(&t).map_err(|e| e.offset), Err(start), "{t:x?}");
                // The rest of the character after a whole ASCII block, at
                // the next block edge and in the middle of the block after.
                for gap in [64, 64 + 1, 64 + 30] {
                    let at = end + gap;
                    if at + rest.len() <= len {
                        let mut u = t.clone();
                        u.splice(at..at + rest.len(), rest.iter().copied());
                        check(&u);
                        assert!(!is_valid(&u), "{u:x?}");
                    }
                }
            }
        }
    }
}
