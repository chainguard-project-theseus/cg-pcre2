//! Kani harnesses for `matching.rs`'s `ovector_ptr` and `inline_ptr` (S-cr3),
//! and `unset_ovector` (S-cr22);
//! `cfg(kani)` only.

use super::*;

/// S-cr3: `ovector_ptr` is the box's first element, the box's own
/// pointer, for an empty ovector or one of up to two units.
#[kani::proof]
#[kani::unwind(3)]
fn matching_ovector_ptr() {
    let n: usize = kani::any();
    kani::assume(n <= 2);
    let mut b: Box<[Pcre2Size]> = vec![kani::any(); n].into_boxed_slice();
    let p = b.as_mut_ptr();
    assert!(ovector_ptr(&mut b) == p);
}

/// S-cr3: `inline_ptr` of a match data block is its first inline
/// ovector unit, the block's own pointer moved on to it, at each width.
fn inline_ptr_is_the_first_unit<U: Unit>()
where
    MatchData<U>: Object,
{
    let n: usize = kani::any();
    kani::assume(n <= INLINE_SLOTS);
    let o = Ovector {
        units: kani::any(),
        len: n,
        heap: None,
    };
    let mut md = MatchData::<U>::with_ovector(MatchData::<U>::MAGIC, Memctl::DEFAULT, o);
    let p: *mut MatchData<U> = &raw mut md;
    let q = inline_ptr(p);
    assert!(q == (&raw mut md.ovector.units).cast::<Pcre2Size>());
}

#[kani::proof]
fn matching_inline_ptr() {
    inline_ptr_is_the_first_unit::<u8>();
}

#[kani::proof]
fn matching_inline_ptr_16() {
    inline_ptr_is_the_first_unit::<u16>();
}

#[kani::proof]
fn matching_inline_ptr_32() {
    inline_ptr_is_the_first_unit::<u32>();
}

/// S-cr22: `unset_ovector` of up to three slots, or of a count whose
/// layout overflows, is `None` or a box of exactly `slots` units, each
/// `PCRE2_UNSET`; dropping it frees the block with the layout it was
/// allocated with (Kani checks the deallocation).
#[kani::proof]
#[kani::unwind(4)]
fn matching_unset_ovector() {
    let slots: usize = kani::any();
    kani::assume(slots <= 3 || slots > isize::MAX as usize / size_of::<Pcre2Size>());
    if let Some(b) = unset_ovector(slots) {
        assert!(b.len() == slots);
        for u in b.iter() {
            assert!(*u == PCRE2_UNSET);
        }
        drop(b);
    }
}
