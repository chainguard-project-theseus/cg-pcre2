//! Integer conversions and arithmetic, for every input.

/// S-cc6: `isize::unsigned_abs` is `|x|`.
#[kani::proof]
fn isize_unsigned_abs() {
    let x: isize = kani::any();
    let want = if x < 0 {
        (x as i128).unsigned_abs()
    } else {
        x as u128
    };
    assert!(x.unsigned_abs() as u128 == want);
}

/// S-ce4: `i32::unsigned_abs` is `|x|`.
#[kani::proof]
fn i32_unsigned_abs() {
    let x: i32 = kani::any();
    let want: i64 = if x < 0 { -(x as i64) } else { x as i64 };
    assert!(x.unsigned_abs() as i64 == want);
}

/// S-vu8: `i32::checked_neg` is `None` at `i32::MIN`, else `Some(-x)`.
#[kani::proof]
fn i32_checked_neg() {
    let x: i32 = kani::any();
    let r = x.checked_neg();
    if x == i32::MIN {
        assert!(r.is_none());
    } else {
        assert!(r == Some(-x));
    }
}

/// S-ts13 (vstd's): `<i32 as From<u8>>::from` is the same value.
#[kani::proof]
fn i32_from_u8() {
    let b: u8 = kani::any();
    let r: i32 = i32::from(b);
    assert!(r as i64 == b as i64);
}

/// S-ts36 (vstd's): `<i32 as TryFrom<u32>>::try_from` is `Ok` with the
/// value exactly when it is at most `i32::MAX`.
#[kani::proof]
fn i32_try_from_u32() {
    let a: u32 = kani::any();
    let r = i32::try_from(a);
    assert!(r.is_ok() == (a <= i32::MAX as u32));
    if let Ok(v) = r {
        assert!(v as i64 == a as i64);
    }
}

/// S-cr4 (vstd's): `<isize as TryFrom<usize>>::try_from` is `Ok` with the
/// value exactly when it is at most `isize::MAX`.
#[kani::proof]
fn isize_try_from_usize() {
    let a: usize = kani::any();
    let r = isize::try_from(a);
    assert!(r.is_ok() == (a <= isize::MAX as usize));
    if let Ok(v) = r {
        assert!(v as i128 == a as i128);
    }
}

/// S-pa4: `i32::saturating_sub` is `x - y` clamped to `i32`.
#[kani::proof]
fn i32_saturating_sub() {
    let x: i32 = kani::any();
    let y: i32 = kani::any();
    let d = x as i64 - y as i64;
    let want = if d < i32::MIN as i64 {
        i32::MIN as i64
    } else if d > i32::MAX as i64 {
        i32::MAX as i64
    } else {
        d
    };
    assert!(x.saturating_sub(y) as i64 == want);
}
