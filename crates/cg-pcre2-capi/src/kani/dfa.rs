//! Kani harnesses for `dfa.rs`'s `workspace_slice` (S-cr16); `cfg(kani)`
//! only. The buffer token comes from `object::c_buffer`, the mint the
//! `extern "C"` body calls, over a real workspace that meets its premise.

use super::*;

/// S-cr16: `workspace_slice` of a workspace of up to four ints is the
/// `wscount` ints at `workspace` (below `MAX_WORKSPACE`, which a real
/// buffer of this size does not reach).
#[kani::proof]
#[kani::unwind(5)]
fn dfa_workspace_slice() {
    let mut ints: [c_int; 4] = kani::any();
    let before = ints;
    let wscount: usize = kani::any();
    kani::assume(wscount <= ints.len());
    let p = ints.as_mut_ptr();
    // SAFETY: `wscount` writable, aligned ints at `p` that nothing else
    // accesses while the token and the slice live: `c_buffer`'s premise.
    let tok = unsafe { object::c_buffer(p, wscount) };
    // SAFETY: `workspace_slice`'s contract: the token's buffer, not NULL.
    let r = unsafe { workspace_slice(p, wscount, tok) };
    assert!(r.len() == wscount.min(MAX_WORKSPACE));
    assert!(r.as_mut_ptr() == p);
    for i in 0..wscount {
        assert!(r[i] == before[i]);
    }
}
