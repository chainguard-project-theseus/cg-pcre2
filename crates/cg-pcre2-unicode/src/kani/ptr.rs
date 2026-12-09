//! Raw pointer methods, on pointers with arbitrary addresses. Rust
//! exposes a pointer's address (`addr`), not its provenance, so the
//! harnesses check the address part of each contract; the provenance
//! part is the language's (the records' section 3).

/// A pointer to `T` with an arbitrary address.
fn any_ptr<T>() -> *mut T {
    core::ptr::without_provenance_mut(kani::any::<usize>())
}

/// A type with the 8-byte alignment of cg-pcre2-capi's objects, whose first
/// field is a `u64` magic word.
#[allow(dead_code)]
struct Obj {
    magic: u64,
    len: usize,
}

/// S-cc5: `<*mut T>::is_null` is `addr == 0`.
#[kani::proof]
fn mut_is_null() {
    let p: *mut u8 = any_ptr();
    assert!(p.is_null() == (p.addr() == 0));
    let q: *mut Obj = any_ptr();
    assert!(q.is_null() == (q.addr() == 0));
}

/// S-cc5: `<*const T>::is_null` is `addr == 0`.
#[kani::proof]
fn const_is_null() {
    let p: *const u8 = any_ptr::<u8>();
    assert!(p.is_null() == (p.addr() == 0));
    let q: *const Obj = any_ptr::<Obj>();
    assert!(q.is_null() == (q.addr() == 0));
}

/// S-cc12: `<*mut T>::cast::<U>` keeps the address.
#[kani::proof]
fn mut_cast() {
    let p: *mut u8 = any_ptr();
    assert!(p.cast::<u32>().addr() == p.addr());
    assert!(p.cast::<Obj>().addr() == p.addr());
    let q: *mut core::ffi::c_void = any_ptr();
    assert!(q.cast::<u8>().addr() == q.addr());
    assert!(q.cast::<Obj>().addr() == q.addr());
}

/// S-cc12: `<*mut T>::is_aligned` is `addr % align_of::<T>() == 0`.
#[kani::proof]
fn mut_is_aligned() {
    let a: usize = kani::any();
    let p: *mut u8 = core::ptr::without_provenance_mut(a);
    assert!(p.is_aligned() == (a % core::mem::align_of::<u8>() == 0));
    let q: *mut u32 = core::ptr::without_provenance_mut(a);
    assert!(q.is_aligned() == (a % core::mem::align_of::<u32>() == 0));
    let r: *mut u64 = core::ptr::without_provenance_mut(a);
    assert!(r.is_aligned() == (a % core::mem::align_of::<u64>() == 0));
    let s: *mut Obj = core::ptr::without_provenance_mut(a);
    assert!(s.is_aligned() == (a % core::mem::align_of::<Obj>() == 0));
}

/// S-ce4: `<*mut T>::wrapping_add` (no `ensures`): it returns for any
/// pointer and count.
#[kani::proof]
fn mut_wrapping_add() {
    let p: *mut u8 = any_ptr();
    let n: usize = kani::any();
    let _ = p.wrapping_add(n);
    let q: *mut u64 = any_ptr();
    let _ = q.wrapping_add(n);
}
