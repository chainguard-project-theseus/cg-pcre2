//! Kani harnesses for `substitute.rs`'s `write_at` and `copy_within`
//! (S-s3-17); `cfg(kani)` only.

use super::*;

/// The longest buffer and source the harnesses check: every relation of
/// `at`, the source's length and the buffer's (fits, ends at the end, one
/// past, far past) occurs below it.
const MAX: usize = 5;

/// S-s3-17: `write_at` writes `src` at `at` exactly when it fits, and
/// otherwise leaves the buffer, for every buffer and source up to `MAX`
/// units and every `at` up to `MAX + 1` or within `MAX` of `usize::MAX`.
#[kani::proof]
#[kani::unwind(7)]
fn substitute_write_at() {
    let old: [u8; MAX] = kani::any();
    let n: usize = kani::any();
    kani::assume(n <= MAX);
    let src: [u8; MAX] = kani::any();
    let m: usize = kani::any();
    kani::assume(m <= MAX);
    let at: usize = kani::any();
    kani::assume(at <= MAX + 1 || at >= usize::MAX - MAX);
    kani::assume(at.checked_add(m).is_some());
    let mut buf = old;
    let r = write_at(&mut buf[..n], at, &src[..m]);
    assert!(r == (at + m <= n));
    for k in 0..n {
        let want = if r && at <= k && k < at + m {
            src[k - at]
        } else {
            old[k]
        };
        assert!(buf[k] == want);
    }
}

/// S-s3-17: `copy_within` keeps the buffer's length, for every buffer up to
/// `MAX` units and every source and target range inside it.
#[kani::proof]
#[kani::unwind(7)]
fn substitute_copy_within() {
    let mut buf: [u32; MAX] = kani::any();
    let n: usize = kani::any();
    kani::assume(n <= MAX);
    let (from, len, to): (usize, usize, usize) = (kani::any(), kani::any(), kani::any());
    kani::assume(from <= n && len <= n - from && to <= n - len);
    let b = &mut buf[..n];
    copy_within(b, from, len, to);
    assert!(b.len() == n);
}
