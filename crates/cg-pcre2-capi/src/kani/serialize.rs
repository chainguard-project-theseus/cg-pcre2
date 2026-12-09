//! Kani harnesses for `serialize.rs`'s `codes_slice`, `read_magic`,
//! `read_header` and `stream_slice` (S-cr14); `cfg(kani)` only. The
//! tokens come from `c_codes` and `c_stream`, the mints the `extern "C"`
//! bodies call, over real arrays and streams that meet their premises.
//! The streams start at any byte offset, as a C caller's buffer may.

use super::*;

/// S-cr14: `codes_slice` of up to three code pointers is the array the
/// token covers: its entries, at `codes`.
#[kani::proof]
#[kani::unwind(4)]
fn serialize_codes_slice() {
    let addrs: [usize; 3] = kani::any();
    let codes: [*const Code<u8>; 3] = addrs.map(core::ptr::without_provenance);
    let count: usize = kani::any();
    kani::assume(count <= codes.len());
    let p = codes.as_ptr();
    // SAFETY: `count` code pointers at `p`, unchanged while the token is
    // borrowed: `c_codes`'s premise (the entries' own premise is
    // `CCodes::code`'s, which `codes_slice` does not use).
    let tok = unsafe { c_codes(p, count) };
    // SAFETY: `codes_slice`'s contract: the token's pointer and count, not
    // NULL.
    let r = unsafe { codes_slice(p, count, tok) };
    assert!(r.len() == count);
    assert!(r.as_ptr() == p);
    for i in 0..count {
        assert!(r[i] == codes[i]);
    }
}

/// A stream buffer: `HEADER_LEN` bytes and 4 more, then 7 bytes of room
/// for the offset its start is moved by.
const ROOM: usize = HEADER_LEN + 4 + 7;

/// S-cr14: `read_magic` is a stream's first 8 bytes (the token's
/// `magic`).
#[kani::proof]
fn serialize_read_magic() {
    let bytes: [u8; ROOM] = kani::any();
    let at: usize = kani::any();
    kani::assume(at < 8);
    let p = bytes.as_ptr().wrapping_add(at);
    // SAFETY: at least 8 readable bytes at `p`, unchanged while the token
    // is borrowed: `c_stream`'s premise.
    let tok = unsafe { c_stream(p) };
    // SAFETY: `read_magic`'s contract: the token's pointer, not NULL.
    let r = unsafe { read_magic(p, tok) };
    for i in 0..8 {
        assert!(r[i] == bytes[at + i]);
    }
}

/// A stream at a byte offset of `bytes`, starting with cg-pcre2's magic:
/// the offset.
fn magic_at(bytes: &mut [u8; ROOM]) -> usize {
    let at: usize = kani::any();
    kani::assume(at < 8);
    bytes[at..at + MAGIC.len()].copy_from_slice(&MAGIC);
    at
}

/// S-cr14: `read_header` of a stream with cg-pcre2's magic is its first
/// `HEADER_LEN` bytes (the token's `header`).
#[kani::proof]
#[kani::unwind(29)]
fn serialize_read_header() {
    let mut bytes: [u8; ROOM] = kani::any();
    let at = magic_at(&mut bytes);
    let p = bytes.as_ptr().wrapping_add(at);
    // SAFETY: a stream from `pcre2_serialize_encode` at `p` (it starts
    // with its whole header), unchanged while the token is borrowed:
    // `c_stream`'s premise.
    let tok = unsafe { c_stream(p) };
    // SAFETY: `read_header`'s contract: the token's pointer, not NULL,
    // cg-pcre2's magic.
    let r = unsafe { read_header(p, tok) };
    for i in 0..HEADER_LEN {
        assert!(r[i] == bytes[at + i]);
    }
}

/// S-cr14: `stream_slice` of a stream with cg-pcre2's magic is the `len`
/// bytes at `bytes`, `len` the little-endian length at header offset 20
/// (`le64(header, 20)`), for every length the buffer holds.
#[kani::proof]
#[kani::unwind(33)]
fn serialize_stream_slice() {
    let mut bytes: [u8; ROOM] = kani::any();
    let at = magic_at(&mut bytes);
    let len: usize = kani::any();
    kani::assume(HEADER_LEN <= len && len <= HEADER_LEN + 4);
    bytes[at + 20..at + 28].copy_from_slice(&(len as u64).to_le_bytes());
    let p = bytes.as_ptr().wrapping_add(at);
    // SAFETY: as `serialize_read_header`, a stream of the `len` bytes its
    // header declares.
    let tok = unsafe { c_stream(p) };
    // SAFETY: `stream_slice`'s contract: as `read_header`, and `len` the
    // header's length.
    let r = unsafe { stream_slice(p, len, tok) };
    assert!(r.len() == len);
    assert!(r.as_ptr() == p);
}
