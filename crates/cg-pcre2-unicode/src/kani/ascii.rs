//! The ASCII classification and case mapping of `u8`, for every byte.

/// S-vu7: `u8::is_ascii_lowercase` is `0x61 <= b <= 0x7a`.
#[kani::proof]
fn is_ascii_lowercase() {
    let b: u8 = kani::any();
    assert!(b.is_ascii_lowercase() == (0x61 <= b && b <= 0x7a));
}

/// S-vu7: `u8::is_ascii_uppercase` is `0x41 <= b <= 0x5a`.
#[kani::proof]
fn is_ascii_uppercase() {
    let b: u8 = kani::any();
    assert!(b.is_ascii_uppercase() == (0x41 <= b && b <= 0x5a));
}

/// S-vu7: `u8::is_ascii_alphabetic`.
#[kani::proof]
fn is_ascii_alphabetic() {
    let b: u8 = kani::any();
    assert!(b.is_ascii_alphabetic() == ((0x41 <= b && b <= 0x5a) || (0x61 <= b && b <= 0x7a)));
}

/// S-vu7: `u8::is_ascii_digit`.
#[kani::proof]
fn is_ascii_digit() {
    let b: u8 = kani::any();
    assert!(b.is_ascii_digit() == (0x30 <= b && b <= 0x39));
}

/// S-vu7: `u8::is_ascii_alphanumeric`.
#[kani::proof]
fn is_ascii_alphanumeric() {
    let b: u8 = kani::any();
    assert!(
        b.is_ascii_alphanumeric()
            == ((0x41 <= b && b <= 0x5a) || (0x61 <= b && b <= 0x7a) || (0x30 <= b && b <= 0x39))
    );
}

/// S-vu7: `u8::is_ascii_hexdigit`.
#[kani::proof]
fn is_ascii_hexdigit() {
    let b: u8 = kani::any();
    assert!(
        b.is_ascii_hexdigit()
            == ((0x30 <= b && b <= 0x39) || (0x41 <= b && b <= 0x46) || (0x61 <= b && b <= 0x66))
    );
}

/// S-vu7: `u8::to_ascii_uppercase`.
#[kani::proof]
fn to_ascii_uppercase() {
    let b: u8 = kani::any();
    let want = if 0x61 <= b && b <= 0x7a { b - 0x20 } else { b };
    assert!(b.to_ascii_uppercase() == want);
}

/// S-vu7: `u8::to_ascii_lowercase`.
#[kani::proof]
fn to_ascii_lowercase() {
    let b: u8 = kani::any();
    let want = if 0x41 <= b && b <= 0x5a { b + 0x20 } else { b };
    assert!(b.to_ascii_lowercase() == want);
}

/// S-ts7: `u8::is_ascii_control`.
#[kani::proof]
fn is_ascii_control() {
    let c: u8 = kani::any();
    assert!(c.is_ascii_control() == (c <= 0x1f || c == 0x7f));
}

/// S-ts8: `u8::is_ascii_graphic`.
#[kani::proof]
fn is_ascii_graphic() {
    let c: u8 = kani::any();
    assert!(c.is_ascii_graphic() == (0x21 <= c && c <= 0x7e));
}

/// S-ts9: `u8::is_ascii_punctuation`.
#[kani::proof]
fn is_ascii_punctuation() {
    let c: u8 = kani::any();
    assert!(
        c.is_ascii_punctuation()
            == ((0x21 <= c && c <= 0x2f)
                || (0x3a <= c && c <= 0x40)
                || (0x5b <= c && c <= 0x60)
                || (0x7b <= c && c <= 0x7e))
    );
}

/// S-ts10: `u8::is_ascii`.
#[kani::proof]
fn is_ascii() {
    let c: u8 = kani::any();
    assert!(c.is_ascii() == (c <= 0x7f));
}
