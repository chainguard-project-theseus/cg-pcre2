//! `char`, `str`, `fmt` and `mem`.

/// S1: `char::from_u32` is `Some` exactly for the scalar values (vstd's
/// `is_scalar`: at most 0x10FFFF, outside 0xD800..=0xDFFF), with that
/// value.
#[kani::proof]
fn char_from_u32() {
    let i: u32 = kani::any();
    let r = char::from_u32(i);
    let scalar = i <= 0x10ffff && !(0xd800 <= i && i <= 0xdfff);
    assert!(r.is_some() == scalar);
    if let Some(c) = r {
        assert!(c as u32 == i);
    }
}

/// S2: `<char as From<u8>>::from` has the byte's value.
#[kani::proof]
fn char_from_u8() {
    let b: u8 = kani::any();
    assert!(char::from(b) as u32 == b as u32);
}

/// S-vu4: `<u32 as From<char>>::from` is the code point.
#[kani::proof]
fn u32_from_char() {
    let c: char = kani::any();
    assert!(u32::from(c) == c as u32);
}

/// S-pa3: `char::to_digit`, for a radix from 2 to 36 (the `requires`),
/// gives a digit below the radix when it gives one.
#[kani::proof]
fn char_to_digit() {
    let c: char = kani::any();
    let radix: u32 = kani::any();
    kani::assume(2 <= radix && radix <= 36);
    if let Some(d) = c.to_digit(radix) {
        assert!(d < radix);
    }
}

/// S-pa2: `core::mem::take` returns the old value and leaves `T::default()`
/// (for `u32` and for `Option<u32>`; the proofs take vectors too, whose
/// default is empty).
#[kani::proof]
fn mem_take() {
    let mut x: u32 = kani::any();
    let old = x;
    let r = core::mem::take(&mut x);
    assert!(r == old && x == u32::default());
    let mut o: Option<u32> = kani::any();
    let old = o;
    let r = core::mem::take(&mut o);
    assert!(r == old && o == None);
}

/// S-bb1: `core::hint::black_box` returns its argument (for `bool`, the
/// type the driver uses it at, and for `u32`).
#[kani::proof]
fn hint_black_box() {
    let b: bool = kani::any();
    assert!(core::hint::black_box(b) == b);
    let x: u32 = kani::any();
    assert!(core::hint::black_box(x) == x);
}

/// S-pa7: `core::mem::replace` returns the old value and leaves `src`.
#[kani::proof]
fn mem_replace() {
    let mut x: u32 = kani::any();
    let old = x;
    let src: u32 = kani::any();
    let r = core::mem::replace(&mut x, src);
    assert!(r == old && x == src);
}

/// The longest byte string `from_utf8` is checked on.
const UTF8_MAX: usize = 5;

/// RFC 3629 UTF-8 (vstd's `valid_utf8`): every sequence is a lead byte
/// and its continuations, with no overlong form, surrogate or value past
/// U+10FFFF.
fn valid_utf8(b: &[u8]) -> bool {
    let mut i = 0;
    while i < b.len() {
        let c = b[i];
        let (n, lo, hi) = match c {
            0x00..=0x7f => (1, 0x80, 0xbf),
            0xc2..=0xdf => (2, 0x80, 0xbf),
            0xe0 => (3, 0xa0, 0xbf),
            0xe1..=0xec | 0xee..=0xef => (3, 0x80, 0xbf),
            0xed => (3, 0x80, 0x9f),
            0xf0 => (4, 0x90, 0xbf),
            0xf1..=0xf3 => (4, 0x80, 0xbf),
            0xf4 => (4, 0x80, 0x8f),
            _ => return false,
        };
        if i + n > b.len() {
            return false;
        }
        if n > 1 {
            if b[i + 1] < lo || b[i + 1] > hi {
                return false;
            }
            for k in 2..n {
                if b[i + k] < 0x80 || b[i + k] > 0xbf {
                    return false;
                }
            }
        }
        i += n;
    }
    true
}

/// S-vu1, S-vu2: `core::str::from_utf8` is `Ok` exactly for valid UTF-8;
/// on `Err`, `valid_up_to` is at most the length, the prefix it gives is
/// valid, and no longer prefix is.
#[kani::proof]
#[kani::unwind(7)]
fn str_from_utf8() {
    let a: [u8; UTF8_MAX] = kani::any();
    let n: usize = kani::any();
    kani::assume(n <= UTF8_MAX);
    let v = &a[..n];
    let r = core::str::from_utf8(v);
    assert!(r.is_ok() == valid_utf8(v));
    if let Err(e) = r {
        let up = e.valid_up_to();
        assert!(up <= n);
        assert!(valid_utf8(&v[..up]));
        for j in up + 1..=n {
            assert!(!valid_utf8(&v[..j]));
        }
    }
}

/// S-ts17: `Formatter::write_str` returns (only totality is relied on),
/// for any string a `Display` writes.
#[kani::proof]
#[kani::unwind(5)]
fn formatter_write_str() {
    struct W<'a>(&'a str);
    impl core::fmt::Display for W<'_> {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            f.write_str(self.0)
        }
    }
    struct Sink;
    impl core::fmt::Write for Sink {
        fn write_str(&mut self, _: &str) -> core::fmt::Result {
            Ok(())
        }
    }
    let b: [u8; 3] = kani::any();
    let n: usize = kani::any();
    kani::assume(n <= 3);
    if let Ok(s) = core::str::from_utf8(&b[..n]) {
        let _ = core::fmt::write(&mut Sink, format_args!("{}", W(s)));
    }
}
