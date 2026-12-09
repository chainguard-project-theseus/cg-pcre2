//! Kani harnesses for `code.rs`'s `magic_word`, `code_aligned` and
//! `magic_of` (S-ce9), `lens`, `header_memctl`, `tail_bytes` and
//! `names_of` (S-ce10), `header_modes` (S-cr5) and `copy_tail` (S-cr19);
//! `cfg(kani)` only. A code pointer's token comes from `c_code`, the mint
//! an `extern "C"` body calls, over a real block: a header followed by
//! its tail, which meets the mint's premise for a code object. A fresh
//! block's permission comes from `Memctl::malloc_block`, over libc's
//! allocator.

use super::*;

/// The tail bytes a harness block has room for.
const TAIL: usize = 16;

/// A code object block: the header, then its tail, as `create` lays it
/// out (the header's size is a multiple of 8, so the tail follows it
/// directly and is aligned for every unit).
#[repr(C)]
struct Block<U> {
    header: Code<U>,
    tail: [u8; TAIL],
}

/// A header with arbitrary fields, live (the width's magic word) unless
/// `magic` says otherwise, with no allocator functions recorded.
fn any_header<U: Unit>(magic: u64) -> Code<U> {
    Code {
        magic,
        malloc: None,
        free: None,
        data: core::ptr::without_provenance_mut(kani::any()),
        jit_modes: AtomicU32::new(kani::any()),
        version: kani::any(),
        len: kani::any(),
        name_table_len: kani::any(),
        bitmap_len: kani::any(),
        stream_len: kani::any(),
        tail_hash: kani::any(),
        origin: kani::any(),
        captures: kani::any(),
        used: AtomicU32::new(kani::any()),
        check: kani::any(),
        unit: PhantomData,
    }
}

/// A live block of `U`'s width whose lengths add up (`lens_ok`): `t` tail
/// bytes, the first `units` units of them the name table, no bitmap, the
/// rest the stream. Returns the block and `t`.
fn written_block<U: Unit>() -> (Block<U>, usize) {
    let t: usize = kani::any();
    kani::assume(t <= TAIL);
    let units: usize = kani::any();
    kani::assume(units <= t && units * size_of::<U>() <= t);
    let mut header = any_header::<U>(Code::<U>::MAGIC);
    header.len = size_of::<Code<U>>() + t;
    header.name_table_len = units * size_of::<U>();
    header.bitmap_len = 0;
    header.stream_len = t - units * size_of::<U>();
    (
        Block {
            header,
            tail: kani::any(),
        },
        t,
    )
}

/// S-ce9: `magic_word` is one value per width (what the uninterpreted
/// `code_magic::<U>()` needs). Beyond the contract: the three widths'
/// words differ from each other and from `DEAD_MAGIC`, so a pointer of
/// one width or a freed one is never taken for another.
#[kani::proof]
fn code_magic_word() {
    let (a, b, c) = (magic_word::<u8>(), magic_word::<u16>(), magic_word::<u32>());
    assert!(a == magic_word::<u8>() && b == magic_word::<u16>() && c == magic_word::<u32>());
    assert!(a != b && b != c && a != c);
    assert!(a != DEAD_MAGIC && b != DEAD_MAGIC && c != DEAD_MAGIC);
}

/// S-ce9: `code_aligned` is the address modulo `align_of::<Code<U>>()`,
/// at every address.
#[kani::proof]
fn code_code_aligned() {
    let addr: usize = kani::any();
    let p: *const Code<u16> = core::ptr::without_provenance(addr);
    assert!(code_aligned(p) == (addr % align_of::<Code<u16>>() == 0));
}

/// S-ce9: `magic_of` of a non-NULL, aligned code pointer is its first 8
/// bytes (the token's `magic`), whatever they hold.
#[kani::proof]
fn code_magic_of() {
    let block = Block::<u32> {
        header: any_header(kani::any()),
        tail: kani::any(),
    };
    let magic = block.header.magic;
    let p = &raw const block.header;
    // SAFETY: `p` is a block of at least `size_of::<Code<u32>>()` bytes,
    // unchanged during the call: `c_code`'s premise.
    let tok = unsafe { c_code(p) };
    // SAFETY: `magic_of`'s contract: the token's pointer, not NULL,
    // aligned.
    assert!(unsafe { magic_of(p, tok) } == magic);
}

/// S-ce10: `lens` is the header's plain fields (`spec_lens`, written out
/// as the field reads), for any values.
#[kani::proof]
fn code_lens() {
    let h = any_header::<u8>(kani::any());
    let r = lens(&h);
    assert!(r.version == h.version);
    assert!(r.len == h.len);
    assert!(r.name_table_len == h.name_table_len);
    assert!(r.bitmap_len == h.bitmap_len);
    assert!(r.stream_len == h.stream_len);
    assert!(r.tail_hash == h.tail_hash);
}

/// S-ce10: `header_memctl` states nothing; it returns, for any header,
/// with the header's data pointer.
#[kani::proof]
fn code_header_memctl() {
    let h = any_header::<u8>(kani::any());
    let m = header_memctl(&h);
    assert!(m.parts().2 == h.data);
}

/// S-cr5: `header_modes` states no value; it is the mode word stored.
#[kani::proof]
fn code_header_modes() {
    let h = any_header::<u16>(kani::any());
    let modes = h.jit_modes.load(Ordering::Relaxed);
    assert!(header_modes(&h) == modes);
}

/// S-ce10: `tail_bytes` of a written header whose lengths add up is the
/// `len - size_of::<Code<U>>()` bytes after the header.
#[kani::proof]
#[kani::unwind(17)]
fn code_tail_bytes() {
    let (block, t) = written_block::<u16>();
    let p = &raw const block.header;
    // SAFETY: as `code_magic_of`.
    let tok = unsafe { c_code(p) };
    // SAFETY: `tail_bytes`'s contract: a live header (non-NULL, aligned,
    // the width's magic) whose lengths add up, `t` its tail's length.
    let r = unsafe { tail_bytes(p, t, tok) };
    assert!(r.len() == t);
    assert!(r.as_ptr() == block.tail.as_ptr());
    for i in 0..t {
        assert!(r[i] == block.tail[i]);
    }
}

/// S-ce10: `names_of` is the first `units` units after the header, in
/// native byte order, for `units` within the tail.
fn names_of_at<U: Unit + kani::Arbitrary>() {
    let (block, t) = written_block::<U>();
    let units: usize = kani::any();
    kani::assume(units <= t && units * size_of::<U>() <= t);
    let p = &raw const block.header;
    // SAFETY: as `code_magic_of`.
    let tok = unsafe { c_code(p) };
    // SAFETY: `names_of`'s contract: as `tail_bytes`, with the units
    // inside the tail.
    let r = unsafe { names_of(p, units, tok) };
    assert!(r.len() == units);
    assert!(r.as_ptr().cast::<u8>() == block.tail.as_ptr());
}

#[kani::proof]
#[kani::unwind(17)]
fn code_names_of_u8() {
    names_of_at::<u8>();
}

#[kani::proof]
#[kani::unwind(17)]
fn code_names_of_u32() {
    names_of_at::<u32>();
}

/// S-cr19: `copy_tail` of a tail of up to 4 bytes, `offset` bytes (up to
/// 8) into a block from `Memctl::malloc_block` (the mint `create_from`
/// takes its permission from, over libc's allocator) of exactly
/// `offset + tail.len()` bytes, stays inside the block (Kani checks the
/// copy's bounds), puts the tail at the offset and leaves the bytes
/// before it as they were.
#[kani::proof]
fn code_copy_tail() {
    let src: [u8; 4] = kani::any();
    let n: usize = kani::any();
    kani::assume(n <= src.len());
    let tail = &src[..n];
    let offset: usize = kani::any();
    kani::assume(offset <= 8);
    let (block, raw, _blk) = Memctl::DEFAULT.malloc_block(offset + n);
    kani::assume(!block.is_null());
    let base = block.cast::<u8>();
    let fill: u8 = kani::any();
    // SAFETY: the block's `offset + n` bytes are writable.
    unsafe { base.write_bytes(fill, offset + n) };
    // SAFETY: `raw` is the fresh block's permission, from malloc_block,
    // over exactly `offset + n` bytes: `copy_tail`'s contract.
    let _raw = unsafe { copy_tail(tail, base, offset, raw) };
    let i: usize = kani::any();
    kani::assume(i < offset + n);
    // SAFETY: `i` is below the block's `offset + n` bytes, so `q` is
    // inside it.
    let q = unsafe { base.add(i) };
    // SAFETY: `q` is a byte of the block, which the fill initialised.
    let b = unsafe { q.read() };
    if i < offset {
        assert!(b == fill);
    } else {
        assert!(b == tail[i - offset]);
    }
}
