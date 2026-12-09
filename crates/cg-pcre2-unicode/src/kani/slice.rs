//! Slice and array methods, on slices of words or bytes up to a bound,
//! with arbitrary contents. The methods do not look at the element type
//! beyond moving, comparing or cloning it, and the proofs use them on
//! plain `Copy` words. Where a contract quantifies over the elements, the
//! harness checks one arbitrary index, which covers them all.

/// The longest slice the word harnesses check.
const MAX: usize = 5;

/// `MAX` arbitrary words and an arbitrary length up to `MAX`.
fn any_words() -> ([u32; MAX], usize) {
    let a: [u32; MAX] = kani::any();
    let n: usize = kani::any();
    kani::assume(n <= MAX);
    (a, n)
}

/// A buffer of `L` arbitrary bytes and a length up to `L`.
fn any_bytes<const L: usize>() -> ([u8; L], usize) {
    let a: [u8; L] = kani::any();
    let n: usize = kani::any();
    kani::assume(n <= L);
    (a, n)
}

/// S5 (vstd's): `<[T]>::contains` is "some element equals the value"
/// (`u32` obeys its `eq_spec`).
#[kani::proof]
#[kani::unwind(7)]
fn slice_contains() {
    let (a, n) = any_words();
    let x: u32 = kani::any();
    let s = &a[..n];
    let mut some = false;
    for k in 0..n {
        if s[k] == x {
            some = true;
        }
    }
    assert!(s.contains(&x) == some);
}

/// S6: `<[usize]>::fill` keeps the length, and every element is the value
/// (`fill_copies::<usize>()`, `axiom_fill_copies_usize`).
#[kani::proof]
#[kani::unwind(7)]
fn slice_fill_usize() {
    let a: [usize; MAX] = kani::any();
    let mut a = a;
    let n: usize = kani::any();
    kani::assume(n <= MAX);
    let v: usize = kani::any();
    let s = &mut a[..n];
    s.fill(v);
    assert!(s.len() == n);
    let i: usize = kani::any();
    if i < n {
        assert!(s[i] == v);
    }
}

/// S6: `<[Option<usize>]>::fill` keeps the length, and every element is
/// the value (`fill_copies::<Option<usize>>()`,
/// `axiom_fill_copies_option_usize`).
#[kani::proof]
#[kani::unwind(7)]
fn slice_fill_option_usize() {
    let a: [Option<usize>; MAX] = kani::any();
    let mut a = a;
    let n: usize = kani::any();
    kani::assume(n <= MAX);
    let v: Option<usize> = kani::any();
    let s = &mut a[..n];
    s.fill(v);
    assert!(s.len() == n);
    let i: usize = kani::any();
    if i < n {
        assert!(s[i] == v);
    }
}

/// S-ts42: `<&[T] as Default>::default` is empty.
#[kani::proof]
fn slice_default() {
    let r: &[u32] = Default::default();
    assert!(r.is_empty());
    let r: &[u8] = Default::default();
    assert!(r.is_empty());
}

/// `<&[u8; N]>::try_from` on `s`, against the contract.
fn ref_try_from<const N: usize>(s: &[u8]) {
    let r = <&[u8; N]>::try_from(s);
    assert!(r.is_ok() == (s.len() == N));
    if let Ok(x) = r {
        let k: usize = kani::any();
        if k < N {
            assert!(x[k] == s[k]);
        }
    }
}

/// `<[u8; N]>::try_from` on `s`, against the contract.
fn array_try_from<const N: usize>(s: &[u8]) {
    let r = <[u8; N]>::try_from(s);
    assert!(r.is_ok() == (s.len() == N));
    if let Ok(x) = r {
        let k: usize = kani::any();
        if k < N {
            assert!(x[k] == s[k]);
        }
    }
}

/// S-ts15: `<&[T; N] as TryFrom<&[T]>>::try_from` is `Ok` exactly at
/// length `N`, with the same elements, at the `N` the proofs use (8 and
/// `HEADER_LEN` 28 in `serialize.rs`, 32 in `tables.rs`) and at 4, for
/// every length up to 34.
#[kani::proof]
fn array_ref_try_from() {
    let (a, n) = any_bytes::<34>();
    let s = &a[..n];
    ref_try_from::<4>(s);
    ref_try_from::<8>(s);
    ref_try_from::<28>(s);
    ref_try_from::<32>(s);
}

/// S-ts16: `<[T; N] as TryFrom<&[T]>>::try_from` is `Ok` exactly at length
/// `N`, with the same elements, at the `N` `serialize.rs` reads (4 and 8)
/// and at 1 and 28, for every length up to 30.
#[kani::proof]
fn array_try_from_small() {
    let (a, n) = any_bytes::<30>();
    let s = &a[..n];
    array_try_from::<1>(s);
    array_try_from::<4>(s);
    array_try_from::<8>(s);
    array_try_from::<28>(s);
}

/// S-ts16, at 256 (`analysis/possess.rs`): `Ok` exactly at that length,
/// with the same elements, for slices one shorter, as long and one longer.
#[kani::proof]
fn array_try_from_256() {
    let a: [u8; 257] = kani::any();
    let d: usize = kani::any();
    kani::assume(d <= 2);
    let s = &a[..255 + d];
    array_try_from::<256>(s);
}

/// `as_chunks::<N>` on `s`, against the contract: `len / N` chunks, the
/// chunks and the remainder covering `s`, each element in place.
fn as_chunks_on<T: Copy + PartialEq, const N: usize>(s: &[T]) {
    let (chunks, rest) = s.as_chunks::<N>();
    assert!(chunks.len() == s.len() / N);
    assert!(chunks.len() * N + rest.len() == s.len());
    let i: usize = kani::any();
    let j: usize = kani::any();
    if i < chunks.len() && j < N {
        assert!(chunks[i][j] == s[i * N + j]);
    }
    if j < rest.len() {
        assert!(rest[j] == s[chunks.len() * N + j]);
    }
}

/// S-vu11: `<[T]>::as_chunks::<N>`, at the `N` the proofs use: 2 (pairs
/// of `usize` and of `u32`), 8 (bytes into words) and 64 (UTF-8
/// validation's `BLOCK`), for every length to 9, 17 and 130.
#[kani::proof]
fn slice_as_chunks() {
    let a: [usize; 9] = kani::any();
    let n: usize = kani::any();
    kani::assume(n <= 9);
    as_chunks_on::<usize, 2>(&a[..n]);
    let w: [u32; 9] = kani::any();
    as_chunks_on::<u32, 2>(&w[..n]);
    let (b, m) = any_bytes::<17>();
    as_chunks_on::<u8, 8>(&b[..m]);
    let (c, k) = any_bytes::<130>();
    as_chunks_on::<u8, 64>(&c[..k]);
}

/// The longest byte slice `is_ascii` is checked on: past two words and
/// core's word-at-a-time threshold, with every alignment of its start.
const ASCII_MAX: usize = 40;

/// S-vu12: `<[u8]>::is_ascii` is "every byte is below 0x80", for every
/// slice up to `ASCII_MAX` bytes at every start offset to 7.
#[kani::proof]
#[kani::unwind(42)]
fn slice_is_ascii() {
    let a: [u8; ASCII_MAX + 8] = kani::any();
    let off: usize = kani::any();
    kani::assume(off < 8);
    let n: usize = kani::any();
    kani::assume(n <= ASCII_MAX);
    let s = &a[off..off + n];
    let mut all = true;
    for k in 0..n {
        if s[k] >= 0x80 {
            all = false;
        }
    }
    assert!(s.is_ascii() == all);
}

/// S-s2-18: `<[T]>::binary_search_by`: `Ok(i)` with `i < len`, `Err(i)`
/// with `i <= len`, on every slice up to `MAX` words (sorted or not), with
/// an arbitrary deterministic comparison (against a key, or reversed).
#[kani::proof]
#[kani::unwind(7)]
fn slice_binary_search_by() {
    let (a, n) = any_words();
    let k: u32 = kani::any();
    let flip: bool = kani::any();
    let r = a[..n].binary_search_by(|x| if flip { k.cmp(x) } else { x.cmp(&k) });
    match r {
        Ok(i) => {
            assert!(i < n);
            assert!(a[i] == k);
        }
        Err(i) => assert!(i <= n),
    }
}

/// S-lw1: `<[T]>::binary_search_by_key`: `Ok(i)` with `i < len`, `Err(i)`
/// with `i <= len`, on every slice up to `MAX` words (sorted or not), with
/// an arbitrary deterministic key function.
#[kani::proof]
#[kani::unwind(7)]
fn slice_binary_search_by_key() {
    let (a, n) = any_words();
    let b: u32 = kani::any();
    let k: u32 = kani::any();
    match a[..n].binary_search_by_key(&b, |x| x ^ k) {
        Ok(i) => assert!(i < n),
        Err(i) => assert!(i <= n),
    }
}

/// S-aw5: `<[T]>::binary_search`: `Ok(i)` with `i < len` and the word at
/// `i` equal to the key (`u32`'s `cmp_spec` is `Equal` exactly for equal
/// words), `Err(i)` with `i <= len`, on every slice up to `MAX` words
/// (sorted or not).
#[kani::proof]
#[kani::unwind(7)]
fn slice_binary_search() {
    let (a, n) = any_words();
    let x: u32 = kani::any();
    match a[..n].binary_search(&x) {
        Ok(i) => {
            assert!(i < n);
            assert!(a[i] == x);
        }
        Err(i) => assert!(i <= n),
    }
}
