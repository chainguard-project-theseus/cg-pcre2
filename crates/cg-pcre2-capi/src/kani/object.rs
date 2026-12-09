//! Kani harnesses for `object.rs`'s `c_slice` (S-cc4), `c_subject_slice`
//! (S-cr1), `where_write` (S-cr6) and `store_ptr` (S-ce7, with the
//! verified `OutBuf::extend_ptr` over it, and the verified
//! `OutBuf::extend_addr`);
//! `cfg(kani)` only. A token comes from the mint an `extern "C"` body
//! calls (`c_buffer`, `c_subject`, `c_where`), over a real buffer that
//! meets the mint's premise, as the C caller's argument does.

use super::*;

/// S-cc4: over a buffer of four units, `c_slice` of any `len` up to the
/// token's is the `len` units at `ptr`, unchanged.
#[kani::proof]
#[kani::unwind(5)]
fn object_c_slice() {
    let mut units: [u32; 4] = kani::any();
    let before = units;
    let len: usize = kani::any();
    kani::assume(len <= units.len());
    let ptr = units.as_mut_ptr();
    // SAFETY: `ptr` points to 4 writable, aligned units that nothing else
    // accesses while the token and the slice live: `c_buffer`'s premise.
    let tok = unsafe { c_buffer(ptr, units.len()) };
    // SAFETY: `c_slice`'s contract: the token's pointer, not NULL, `len`
    // at most the token's, 16 bytes at most.
    let r = unsafe { c_slice(ptr, len, tok) };
    assert!(r.len() == len);
    assert!(r.as_mut_ptr() == ptr);
    for i in 0..len {
        assert!(r[i] == before[i]);
    }
}

/// S-cr1: over a subject of up to four units, `c_subject_slice` is those
/// units at `ptr`.
#[kani::proof]
#[kani::unwind(5)]
fn object_c_subject_slice() {
    let units: [u16; 4] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= units.len());
    let ptr = units.as_ptr();
    // SAFETY: `len` readable units at `ptr`, unchanged while borrowed:
    // `c_subject`'s premise.
    let tok = unsafe { c_subject(ptr, len) };
    // SAFETY: `c_subject_slice`'s contract: the token's pointer and
    // length, not NULL, 8 bytes at most.
    let r = unsafe { c_subject_slice(ptr, len, tok) };
    assert!(r.len() == len);
    assert!(r.as_ptr() == ptr);
    for i in 0..len {
        assert!(r[i] == units[i]);
    }
}

/// S-cr6: `where_write` of a `u64` at any byte offset (aligned or not) of
/// a 16-byte buffer writes its 8 native-order bytes there and nothing
/// else.
#[kani::proof]
#[kani::unwind(17)]
fn object_where_write() {
    let mut bytes: [u8; 16] = kani::any();
    let before = bytes;
    let at: usize = kani::any();
    kani::assume(at <= 8);
    let v: u64 = kani::any();
    let p = bytes.as_mut_ptr().wrapping_add(at).cast::<u64>();
    // SAFETY: 8 writable bytes at `p`, perhaps unaligned, that nothing
    // else accesses during the call: `c_where`'s premise for a `u64` key.
    let tok = unsafe { c_where(p) };
    // SAFETY: `where_write`'s contract: the token's address, not NULL.
    unsafe { where_write(p, v, tok) };
    let w = v.to_ne_bytes();
    for i in 0..bytes.len() {
        if at <= i && i < at + 8 {
            assert!(bytes[i] == w[i - at]);
        } else {
            assert!(bytes[i] == before[i]);
        }
    }
}

/// S-ce7: `store_ptr` writes exactly its slot, a word's bytes at any
/// offset of a buffer, which keeps its pointer and length. Beyond the
/// contract, it checks the values: the slot holds the address's
/// native-order bytes, and every other byte of the buffer is unchanged.
#[kani::proof]
fn object_store_ptr() {
    const N: usize = size_of::<*mut u8>();
    let mut bytes: [u8; N + 4] = kani::any();
    let before = bytes;
    let at: usize = kani::any();
    kani::assume(at <= 4);
    let p: *mut u8 = core::ptr::without_provenance_mut(kani::any());
    let slot = &mut bytes[at..at + N];
    let base = slot.as_mut_ptr();
    // SAFETY: `slot` is N bytes, a word's.
    unsafe { store_ptr(slot, p) };
    assert!(slot.len() == N);
    assert!(slot.as_mut_ptr() == base);
    let w = p.addr().to_ne_bytes();
    for i in 0..bytes.len() {
        if at <= i && i < at + N {
            assert!(bytes[i] == w[i - at]);
        } else {
            assert!(bytes[i] == before[i]);
        }
    }
}

/// S-ce7, the verified `extend_ptr` over the trusted `store_ptr`: beyond
/// both contracts, for any needed count (the word fits, is cut short by
/// the end, or starts past it), the writer keeps its slice, the needed
/// count grows by a word, saturating, the bytes from the needed count to
/// the end, at most a word of them, are the address's native-order bytes
/// whichever path wrote them, and every other byte is unchanged.
#[kani::proof]
#[kani::unwind(13)]
fn object_extend_ptr() {
    let mut bytes: [u8; 12] = kani::any();
    let before = bytes;
    let len: usize = kani::any();
    kani::assume(len <= bytes.len());
    let needed: usize = kani::any();
    kani::assume(needed <= 13 || needed >= usize::MAX - 9);
    let base = bytes.as_mut_ptr();
    let mut out = OutBuf {
        buf: &mut bytes[..len],
        needed,
    };
    let p: *mut u8 = core::ptr::without_provenance_mut(kani::any());
    out.extend_ptr(p);
    assert!(out.buf.len() == len);
    assert!(out.buf.as_mut_ptr() == base);
    assert!(out.needed == needed.saturating_add(size_of::<*mut u8>()));
    let w = p.addr().to_ne_bytes();
    for i in 0..bytes.len() {
        if needed <= i && i < len && i - needed < w.len() {
            assert!(bytes[i] == w[i - needed]);
        } else {
            assert!(bytes[i] == before[i]);
        }
    }
}

/// S-ce7, the verified `extend_addr` (the list's NULL terminator and
/// length words, #1446, once the trusted `substring::extend_word`):
/// beyond its contract, for any needed count, the writer keeps its
/// slice, the needed count grows by a word, saturating, the bytes from
/// the needed count to the end, at most a word of them, are the word's
/// native-order bytes, and every other byte is unchanged.
#[kani::proof]
#[kani::unwind(13)]
fn object_extend_addr() {
    let mut bytes: [u8; 12] = kani::any();
    let before = bytes;
    let len: usize = kani::any();
    kani::assume(len <= bytes.len());
    let needed: usize = kani::any();
    kani::assume(needed <= 13 || needed >= usize::MAX - 9);
    let base = bytes.as_mut_ptr();
    let mut out = OutBuf {
        buf: &mut bytes[..len],
        needed,
    };
    let x: usize = kani::any();
    out.extend_addr(x);
    assert!(out.buf.len() == len);
    assert!(out.buf.as_mut_ptr() == base);
    assert!(out.needed == needed.saturating_add(size_of::<usize>()));
    let w = x.to_ne_bytes();
    for i in 0..bytes.len() {
        if needed <= i && i < len && i - needed < w.len() {
            assert!(bytes[i] == w[i - needed]);
        } else {
            assert!(bytes[i] == before[i]);
        }
    }
}
