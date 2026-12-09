//! Kani harnesses for `substitute.rs`'s `copy_prefix` (S-cf3);
//! `cfg(kani)` only.

use super::*;

/// S-cf3: `copy_prefix` keeps `dst`'s length, for every `n` within both
/// slices of up to three entries. Beyond the contract: `dst`'s first `n`
/// entries are `src`'s and the rest are unchanged. Each `n` is passed as
/// a constant: with a symbolic `n`, Kani 0.68.0 reports a failure of the
/// copy (`copy_from_slice` of a symbolic length) that no concrete `n`
/// has, so the harness takes the four values one by one.
#[kani::proof]
#[kani::unwind(4)]
fn substitute_copy_prefix() {
    let mut dst: [Pcre2Size; 3] = kani::any();
    let before = dst;
    let src: [Pcre2Size; 3] = kani::any();
    let (dn, sn, n): (usize, usize, usize) = kani::any();
    kani::assume(dn <= dst.len() && sn <= src.len() && n <= dn && n <= sn);
    let d = &mut dst[..dn];
    match n {
        0 => copy_prefix(d, &src[..sn], 0),
        1 => copy_prefix(d, &src[..sn], 1),
        2 => copy_prefix(d, &src[..sn], 2),
        _ => copy_prefix(d, &src[..sn], 3),
    }
    assert!(d.len() == dn);
    for i in 0..dst.len() {
        assert!(dst[i] == if i < n { src[i] } else { before[i] });
    }
}
