//! Kani harness for `tables.rs`'s `copy_tables` (S-cr10); `cfg(kani)`
//! only. The permission comes from `Memctl::malloc_block`, the mint
//! `make_tables_in` takes it from, over libc's allocator.

use super::*;

/// S-cr10: `copy_tables` into a fresh block of `TABLES_LENGTH` bytes
/// stays inside it (Kani checks the copy's bounds) and leaves the tables
/// there: every byte of the block is the tables' byte at its offset.
#[kani::proof]
fn tables_copy_tables() {
    let bytes: [u8; TABLES_LENGTH] = kani::any();
    let (block, raw, _blk) = object::Memctl::DEFAULT.malloc_block(TABLES_LENGTH);
    let block = block.cast::<u8>();
    kani::assume(!block.is_null());
    // SAFETY: `raw` is the fresh block's permission, from malloc_block,
    // over its TABLES_LENGTH bytes: `copy_tables`'s contract.
    unsafe { copy_tables(&bytes, block, raw) };
    let i: usize = kani::any();
    kani::assume(i < TABLES_LENGTH);
    // SAFETY: `i` is below TABLES_LENGTH, so `q` is inside the block.
    let q = unsafe { block.add(i) };
    // SAFETY: `q` is a byte of the block, which the copy initialised.
    assert!(unsafe { q.read() } == bytes[i]);
}
