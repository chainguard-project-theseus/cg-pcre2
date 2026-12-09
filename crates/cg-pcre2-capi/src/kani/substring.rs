//! Kani harnesses for `substring.rs`'s `string_magic`, `list_magic`,
//! `header_of`, `unit_bytes`, `payload_of` and `zero`
//! (S-ce7), `block_magic` (S-ce8) and `entry_ptr` (S-ce11); `cfg(kani)`
//! only. A block's permission comes from `Memctl::malloc_block`, and a
//! freed pointer's token from `c_dealloc`, the mints production code
//! takes them from.

use super::*;

/// S-ce7: `string_magic` and `list_magic` are one value per width (what
/// the uninterpreted `spec_string_magic` and `spec_list_magic` need).
/// Beyond the contract: the twelve words of `block_kind` (these, and
/// convert.rs's and serialize.rs's) differ from each other and from
/// `DEAD_MAGIC`, so `free_block` tells the four block kinds and the three
/// widths apart and never takes a freed block for a live one.
#[kani::proof]
fn substring_magic_words() {
    use crate::convert::converted_magic;
    use crate::serialize::stream_magic;
    let s = [
        string_magic::<u8>(),
        string_magic::<u16>(),
        string_magic::<u32>(),
    ];
    let l = [list_magic::<u8>(), list_magic::<u16>(), list_magic::<u32>()];
    assert!(
        s == [
            string_magic::<u8>(),
            string_magic::<u16>(),
            string_magic::<u32>()
        ]
    );
    assert!(l == [list_magic::<u8>(), list_magic::<u16>(), list_magic::<u32>()]);
    let c = [
        converted_magic::<u8>(),
        converted_magic::<u16>(),
        converted_magic::<u32>(),
    ];
    let t = [
        stream_magic::<u8>(),
        stream_magic::<u16>(),
        stream_magic::<u32>(),
    ];
    let all = [
        s[0], s[1], s[2], l[0], l[1], l[2], c[0], c[1], c[2], t[0], t[1], t[2], DEAD_MAGIC,
    ];
    for i in 0..all.len() {
        for j in 0..i {
            assert!(all[i] != all[j]);
        }
    }
}

/// S-ce7: `header_of` is the pointer `HEADER` bytes before `p`, of `p`'s
/// provenance (the same allocation), for every payload pointer at least
/// `HEADER` bytes into a block, one past its end included.
#[kani::proof]
fn substring_header_of() {
    let mut block = [0u64; 6];
    let base = block.as_mut_ptr().cast::<u8>();
    let k: usize = kani::any();
    kani::assume(HEADER <= k && k <= size_of_val(&block));
    let p = base.wrapping_add(k);
    let h = header_of(p);
    assert!(h.cast::<u8>() == base.wrapping_add(k - HEADER));
    assert!(h.addr() == p.addr() - HEADER);
}

/// S-ce7: `unit_bytes` of up to three units is their
/// `len * size_of::<U>()` bytes, at the units' address, in native order.
#[kani::proof]
#[kani::unwind(5)]
fn substring_unit_bytes() {
    let units: [u32; 3] = kani::any();
    let n: usize = kani::any();
    kani::assume(n <= units.len());
    let s = &units[..n];
    let r = unit_bytes(s);
    assert!(r.len() == n * size_of::<u32>());
    assert!(r.as_ptr() == s.as_ptr().cast::<u8>());
    let i: usize = kani::any();
    kani::assume(i < n);
    let w = units[i].to_ne_bytes();
    assert!(r[4 * i..4 * i + 4] == w);
}

/// S-ce11: `entry_ptr` is the slice's own pointer.
#[kani::proof]
fn substring_entry_ptr() {
    let units: [u16; 3] = kani::any();
    let n: usize = kani::any();
    kani::assume(n <= units.len());
    let s = &units[n..];
    assert!(entry_ptr(s) == s.as_ptr());
}

/// The bytes a harness block holds after its header.
const PAYLOAD: usize = 8;

/// S-ce7: `payload_of` of a block from `Memctl::malloc_block` (the mint
/// `alloc_block` takes its permission from, over libc's allocator) of
/// `HEADER` to `HEADER + PAYLOAD` bytes is the pointer `HEADER` bytes into
/// it, in the same allocation (Kani checks the `add` stays inside it).
#[kani::proof]
fn substring_payload_of() {
    let n: usize = kani::any();
    kani::assume(n <= PAYLOAD);
    let (block, raw, _blk) = Memctl::DEFAULT.malloc_block(HEADER + n);
    kani::assume(!block.is_null());
    // SAFETY: `raw` is the block's permission, from malloc_block, over
    // its HEADER + n bytes: `payload_of`'s contract.
    let (p, _raw) = unsafe { payload_of(block, raw) };
    assert!(p == block.cast::<u8>().wrapping_add(HEADER));
    assert!(p.addr() == block.addr() + HEADER);
}

/// S-ce7: `zero` of any `len` bytes at any offset of a block from
/// `Memctl::malloc_block` of up to `HEADER + PAYLOAD` bytes writes zeros
/// there and nothing else (Kani checks the write stays inside the block).
#[kani::proof]
fn substring_zero() {
    let total: usize = kani::any();
    kani::assume(total <= HEADER + PAYLOAD);
    let (block, raw, _blk) = Memctl::DEFAULT.malloc_block(total);
    kani::assume(!block.is_null());
    let base = block.cast::<u8>();
    let fill: u8 = kani::any();
    // SAFETY: the block's `total` bytes are writable.
    unsafe { base.write_bytes(fill, total) };
    let at: usize = kani::any();
    let len: usize = kani::any();
    kani::assume(at <= total && len <= total - at);
    let p = base.wrapping_add(at);
    // SAFETY: `raw` is the block's permission, from malloc_block, and it
    // holds the `len` bytes at `p`: `zero`'s contract.
    let _raw = unsafe { zero(p, len, raw) };
    let i: usize = kani::any();
    kani::assume(i < total);
    // SAFETY: `i` is below the block's `total` bytes, so `q` is inside
    // it.
    let q = unsafe { base.add(i) };
    // SAFETY: `q` is a byte of the block, which the fill initialised.
    let b = unsafe { q.read() };
    if at <= i && i < at + len {
        assert!(b == 0);
    } else {
        assert!(b == fill);
    }
}

/// S-ce8: `block_magic` of a payload pointer at any byte offset from
/// `HEADER` to the end of a block of arbitrary bytes is the native-order
/// word of the first 8 bytes of the header before it (`magic_before`),
/// and gives back the token `c_dealloc`, the mint the frees' `extern "C"`
/// bodies call, made for it.
#[kani::proof]
fn substring_block_magic() {
    let mut bytes: [u8; HEADER + PAYLOAD] = kani::any();
    let k: usize = kani::any();
    kani::assume(HEADER <= k && k <= bytes.len());
    let p = bytes.as_mut_ptr().wrapping_add(k);
    let header = p.wrapping_sub(HEADER).cast::<Header>();
    // SAFETY: `p` is a pointer with HEADER readable bytes before it, not
    // used after: `c_dealloc`'s premise as the frees' contract gives it.
    let tok = unsafe { object::c_dealloc(p.cast::<c_void>()) };
    // SAFETY: `block_magic`'s contract: `tok` is `p`'s token, `header` is
    // HEADER bytes before `p`, and `p` is not NULL.
    let (m, _tok) = unsafe { block_magic(p, header, tok) };
    let at = k - HEADER;
    let w = [
        bytes[at],
        bytes[at + 1],
        bytes[at + 2],
        bytes[at + 3],
        bytes[at + 4],
        bytes[at + 5],
        bytes[at + 6],
        bytes[at + 7],
    ];
    assert!(m == u64::from_ne_bytes(w));
}
