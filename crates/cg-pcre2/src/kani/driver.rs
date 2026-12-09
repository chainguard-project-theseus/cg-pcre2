//! Kani harnesses for `driver.rs`'s `rare_index` (S-s3-19) and `word_le`
//! (S-so1-1); `cfg(kani)` only. `memchr1` to `memchr3` (S-s3-6) have
//! none: the `memchr` crate's NEON search, which any haystack of 16 bytes
//! or more takes, uses `simd_cast`, which Kani 0.68.0 does not support.
//! `BitmapUnits::of` (S-s3-5) has none: `UnitRanges::of`'s nested scan of
//! 128 units, unwound for every bitmap, ran for over an hour without an
//! answer.

use super::*;

/// An arbitrary haystack of at most `N` bytes.
fn any_hay<const N: usize>(buf: &[u8; N]) -> &[u8] {
    let len: usize = kani::any();
    kani::assume(len <= N);
    &buf[..len]
}

/// `byte_of(w, j)`, as code.
fn byte(w: u64, j: usize) -> u64 {
    (w >> (8 * j)) & 0xff
}

/// S-so1-1: for `at + 8 <= len`, byte `j` of the word is unit `at + j`.
#[kani::proof]
#[kani::unwind(11)]
fn driver_word_le() {
    let buf: [u8; 10] = kani::any();
    let hay = any_hay(&buf);
    let at: usize = kani::any();
    kani::assume(hay.len() >= 8 && at <= hay.len() - 8);
    let r = word_le(hay, at);
    for j in 0..8 {
        assert!(byte(r, j) == u64::from(hay[at + j]));
    }
}

/// S-s3-19: `rare_index` returns on any needle of at most `LEAD_MAX`
/// units (`rare_position`'s), with no contract to check beyond that. The
/// harness also checks that the index is inside the needle, or 0.
#[kani::proof]
#[kani::unwind(34)]
fn driver_rare_index() {
    let buf: [u8; LEAD_MAX] = kani::any();
    let needle = any_hay(&buf);
    let r = rare_index(needle);
    assert!(r == 0 || r < needle.len());
}
