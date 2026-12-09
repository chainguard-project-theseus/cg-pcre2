//! Kani harness for `utf/dfa.rs`'s `dfa_step` (S-vu10; `cfg(kani)` only).

use super::*;

/// S-vu10: from every state the DFA has in the low six bits, with any
/// high bits, `dfa_step` on every byte leads to `dstep`'s state in the low
/// six bits (`dstep_exec`, which Verus proves equal to `dstep`).
#[kani::proof]
fn utf_dfa_step() {
    let state: u64 = kani::any();
    let b: u8 = kani::any();
    let s = state & 63;
    kani::assume(
        s == ERROR
            || s == ACCEPT
            || s == CONT1
            || s == CONT2
            || s == CONT3
            || s == AFTER_E0
            || s == AFTER_ED
            || s == AFTER_F0
            || s == AFTER_F4,
    );
    assert!(dfa_step(state, b) & 63 == dstep_exec(s, b));
}
