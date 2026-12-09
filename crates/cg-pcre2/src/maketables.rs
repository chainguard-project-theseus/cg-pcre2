//! `pcre2_maketables`: the 1088-byte character tables block (design 3.3,
//! layout in [`crate::tables`]) built from a ctype oracle, exactly as
//! upstream's `pcre2_maketables.c` lays it out.
//!
//! The oracle ([`Ctype`]) answers the C library's `<ctype.h>` questions for
//! one byte. The C ABI asks libc in the caller's current locale (R, git,
//! grep, PHP and semgrep build per-locale tables this way); [`CLocale`] is
//! the C locale, for which the result equals [`DEFAULT_TABLES`] and
//! upstream's `pcre2_chartables.c.dist`.
//!
//! The engine never keeps a pointer to caller memory: a block reaches it
//! as a copy ([`Tables::from_bytes`], `CompileOptions::tables`).

use crate::tables::{
    CBITS_OFFSET, CTYPE_DIGIT, CTYPE_LCLETTER, CTYPE_LETTER, CTYPE_SPACE, CTYPE_WORD,
    CTYPES_OFFSET, Cbit, FCC_OFFSET, LCC_OFFSET, TABLES_LENGTH, Tables,
};

#[cfg(doc)]
use crate::tables::DEFAULT_TABLES;
use vstd::prelude::*;

verus! {


/// The `<ctype.h>` functions `pcre2_maketables` calls, for one byte value.
/// The `to_*` functions return C's `int`; values outside `0..=255` are
/// handled as upstream handles them.
pub trait Ctype {
    /// `isalnum`
    fn is_alnum(&self, c: u8) -> bool;
    /// `isalpha`
    fn is_alpha(&self, c: u8) -> bool;
    /// `iscntrl`
    fn is_cntrl(&self, c: u8) -> bool;
    /// `isdigit`
    fn is_digit(&self, c: u8) -> bool;
    /// `isgraph`
    fn is_graph(&self, c: u8) -> bool;
    /// `islower`
    fn is_lower(&self, c: u8) -> bool;
    /// `isprint`
    fn is_print(&self, c: u8) -> bool;
    /// `ispunct`
    fn is_punct(&self, c: u8) -> bool;
    /// `isspace`
    fn is_space(&self, c: u8) -> bool;
    /// `isupper`
    fn is_upper(&self, c: u8) -> bool;
    /// `isxdigit`
    fn is_xdigit(&self, c: u8) -> bool;
    /// `tolower`
    fn to_lower(&self, c: u8) -> i32;
    /// `toupper`
    fn to_upper(&self, c: u8) -> i32;
}

/// The C (POSIX) locale's `<ctype.h>`.
#[derive(Clone, Copy, Debug, Default)]
pub struct CLocale;

impl Ctype for CLocale {
    fn is_alnum(&self, c: u8) -> (r: bool)
        ensures
            r <==> (0x30 <= c <= 0x39 || 0x41 <= c <= 0x5a || 0x61 <= c <= 0x7a),
    {
        c.is_ascii_alphanumeric()
    }
    fn is_alpha(&self, c: u8) -> (r: bool)
        ensures
            r <==> (0x41 <= c <= 0x5a || 0x61 <= c <= 0x7a),
    {
        c.is_ascii_alphabetic()
    }
    fn is_cntrl(&self, c: u8) -> (r: bool)
        ensures
            r <==> (c <= 0x1f || c == 0x7f),
    {
        c.is_ascii_control()
    }
    fn is_digit(&self, c: u8) -> (r: bool)
        ensures
            r <==> 0x30 <= c <= 0x39,
    {
        c.is_ascii_digit()
    }
    fn is_graph(&self, c: u8) -> (r: bool)
        ensures
            r <==> 0x21 <= c <= 0x7e,
    {
        c.is_ascii_graphic()
    }
    fn is_lower(&self, c: u8) -> (r: bool)
        ensures
            r <==> 0x61 <= c <= 0x7a,
    {
        c.is_ascii_lowercase()
    }
    fn is_print(&self, c: u8) -> (r: bool)
        ensures
            r <==> 0x20 <= c <= 0x7e,
    {
        c.is_ascii_graphic() || c == b' '
    }
    fn is_punct(&self, c: u8) -> (r: bool)
        ensures
            r <==> (0x21 <= c <= 0x7e && !(0x30 <= c <= 0x39 || 0x41 <= c <= 0x5a || 0x61 <= c <= 0x7a)),
    {
        c.is_ascii_punctuation()
    }
    /// C's `isspace` includes VT (0x0b), unlike `u8::is_ascii_whitespace`.
    fn is_space(&self, c: u8) -> (r: bool)
        ensures
            r <==> (0x09 <= c <= 0x0d || c == 0x20),
    {
        matches!(c, 0x09..=0x0d | b' ')
    }
    fn is_upper(&self, c: u8) -> (r: bool)
        ensures
            r <==> 0x41 <= c <= 0x5a,
    {
        c.is_ascii_uppercase()
    }
    fn is_xdigit(&self, c: u8) -> (r: bool)
        ensures
            r <==> (0x30 <= c <= 0x39 || 0x41 <= c <= 0x46 || 0x61 <= c <= 0x66),
    {
        c.is_ascii_hexdigit()
    }
    fn to_lower(&self, c: u8) -> (r: i32)
        ensures
            r == crate::tables::c_lower(c as int),
    {
        i32::from(c.to_ascii_lowercase())
    }
    fn to_upper(&self, c: u8) -> (r: i32)
        ensures
            r == if 0x61 <= c <= 0x7a { c - 0x20 } else { c as int },
    {
        i32::from(c.to_ascii_uppercase())
    }
}

/// The low byte of a C `int`, as C's conversion to `uint8_t` keeps it.
// Truncation is the point: C keeps the low byte.
#[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]
fn low_byte(v: i32) -> (r: u8)
    ensures
        r == v as u8,
{
    v as u8
}

/// Sets bit `i % 8` of byte `i / 8` of `class`'s bitmap when `set` holds.
#[inline(always)]
fn set_class_bit(t: &mut [u8; TABLES_LENGTH], class: Cbit, set: bool, i: usize)
    requires
        i < 256,
{
    if set {
        t[CBITS_OFFSET + class as usize + i / 8] |= 1 << (i % 8);
    }
}

/// Builds the tables block from `ct`, in upstream's order and with its
/// rules (pcre2 10.47 and later): `lcc` is `tolower`; `fcc` is `toupper`
/// for lower-case letters and `tolower` otherwise; both keep the byte
/// itself when the result is 256 or more; the ten class bitmaps; then the
/// `ctypes` bits, where a letter is `isalpha` and a word character is
/// `isalnum` or `_`.
pub fn build(ct: &impl Ctype) -> [u8; TABLES_LENGTH] {
    let mut t = [0u8; TABLES_LENGTH];
    // Every byte value in turn, 0 to 255 (a `0..=u8::MAX` loop).
    let mut c: u8 = 0;
    loop
        decreases 255 - c,
    {
        let i = usize::from(c);
        let lower = ct.to_lower(c);
        t[LCC_OFFSET + i] = if lower < 256 { low_byte(lower) } else { c };
        let flipped = if ct.is_lower(c) {
            ct.to_upper(c)
        } else {
            ct.to_lower(c)
        };
        t[FCC_OFFSET + i] = if flipped < 256 { low_byte(flipped) } else { c };

        // The ten class bitmaps, in upstream's order. One call per class,
        // not a loop over an array of them: with the class a constant at
        // each call, the optimiser drops the index's bounds check.
        set_class_bit(&mut t, Cbit::Digit, ct.is_digit(c), i);
        set_class_bit(&mut t, Cbit::Upper, ct.is_upper(c), i);
        set_class_bit(&mut t, Cbit::Lower, ct.is_lower(c), i);
        set_class_bit(&mut t, Cbit::Word, ct.is_alnum(c) || c == b'_', i);
        set_class_bit(&mut t, Cbit::Space, ct.is_space(c), i);
        set_class_bit(&mut t, Cbit::Xdigit, ct.is_xdigit(c), i);
        set_class_bit(&mut t, Cbit::Graph, ct.is_graph(c), i);
        set_class_bit(&mut t, Cbit::Print, ct.is_print(c), i);
        set_class_bit(&mut t, Cbit::Punct, ct.is_punct(c), i);
        set_class_bit(&mut t, Cbit::Cntrl, ct.is_cntrl(c), i);

        let mut ty = 0;
        if ct.is_space(c) {
            ty |= CTYPE_SPACE;
        }
        if ct.is_alpha(c) {
            ty |= CTYPE_LETTER;
        }
        if ct.is_lower(c) {
            ty |= CTYPE_LCLETTER;
        }
        if ct.is_digit(c) {
            ty |= CTYPE_DIGIT;
        }
        if ct.is_alnum(c) || c == b'_' {
            ty |= CTYPE_WORD;
        }
        t[CTYPES_OFFSET + i] = ty;
        if c == u8::MAX {
            break;
        }
        c += 1;
    }
    t
}

/// [`build`], as the engine's [`Tables`].
pub fn make_tables(ct: &impl Ctype) -> (r: Tables)
    ensures
        !r.spec_is_default(),
{
    Tables::from_bytes(&build(ct))
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tables::DEFAULT_TABLES;

    #[test]
    fn c_locale_is_the_default_tables() {
        assert_eq!(build(&CLocale), DEFAULT_TABLES);
        assert_eq!(make_tables(&CLocale), Tables::default());
    }

    /// ISO-8859-1 as glibc's `fr_FR.ISO-8859-1` classifies it: the C
    /// locale plus Latin-1 letters (0xC0-0xFF less 0xD7 and 0xF7), with
    /// ª and º alphabetic but neither upper nor lower case, ÿ and ß lower
    /// case without a single-byte upper case, and NBSP-0xBF printable.
    struct Latin1;

    impl Latin1 {
        fn upper(c: u8) -> bool {
            CLocale.is_upper(c) || (matches!(c, 0xc0..=0xde) && c != 0xd7)
        }
        fn lower(c: u8) -> bool {
            CLocale.is_lower(c) || (matches!(c, 0xdf..=0xff) && c != 0xf7) || c == 0xb5
        }
        fn alpha(c: u8) -> bool {
            Self::upper(c) || Self::lower(c) || c == 0xaa || c == 0xba
        }
    }

    impl Ctype for Latin1 {
        fn is_alnum(&self, c: u8) -> bool {
            Self::alpha(c) || c.is_ascii_digit()
        }
        fn is_alpha(&self, c: u8) -> bool {
            Self::alpha(c)
        }
        fn is_cntrl(&self, c: u8) -> bool {
            CLocale.is_cntrl(c) || matches!(c, 0x80..=0x9f)
        }
        fn is_digit(&self, c: u8) -> bool {
            c.is_ascii_digit()
        }
        fn is_graph(&self, c: u8) -> bool {
            CLocale.is_graph(c) || c >= 0xa1
        }
        fn is_lower(&self, c: u8) -> bool {
            Self::lower(c)
        }
        fn is_print(&self, c: u8) -> bool {
            CLocale.is_print(c) || c >= 0xa0
        }
        fn is_punct(&self, c: u8) -> bool {
            self.is_graph(c) && !self.is_alnum(c)
        }
        fn is_space(&self, c: u8) -> bool {
            CLocale.is_space(c)
        }
        fn is_upper(&self, c: u8) -> bool {
            Self::upper(c)
        }
        fn is_xdigit(&self, c: u8) -> bool {
            c.is_ascii_hexdigit()
        }
        fn to_lower(&self, c: u8) -> i32 {
            i32::from(if Self::upper(c) { c | 0x20 } else { c })
        }
        fn to_upper(&self, c: u8) -> i32 {
            match c {
                // ÿ and µ: upper case outside Latin-1 (C returns the int).
                0xff => 0x178,
                0xb5 => 0x39c,
                0xdf => i32::from(c),
                _ if Self::lower(c) && c >= 0xe0 => i32::from(c & !0x20),
                _ => i32::from(c.to_ascii_uppercase()),
            }
        }
    }

    fn bit(t: &[u8; TABLES_LENGTH], class: Cbit, c: u8) -> bool {
        t[CBITS_OFFSET + class as usize + usize::from(c) / 8] & (1 << (c % 8)) != 0
    }

    #[test]
    fn locale_changes_the_bits() {
        let t = build(&Latin1);
        assert_ne!(t, DEFAULT_TABLES);
        // ASCII is unchanged.
        assert_eq!(t[..128], DEFAULT_TABLES[..128]);
        // É <-> é.
        assert_eq!(t[LCC_OFFSET + 0xc9], 0xe9);
        assert_eq!(t[FCC_OFFSET + 0xc9], 0xe9);
        assert_eq!(t[FCC_OFFSET + 0xe9], 0xc9);
        // ÿ's upper case is U+0178: fcc keeps the byte itself, as
        // upstream; lcc is tolower.
        assert_eq!(t[FCC_OFFSET + 0xff], 0xff);
        assert_eq!(t[FCC_OFFSET + 0xb5], 0xb5);
        // × is neither letter nor word, but punctuation.
        assert_eq!(t[CTYPES_OFFSET + 0xd7], 0);
        assert!(bit(&t, Cbit::Punct, 0xd7));
        assert_eq!(
            t[CTYPES_OFFSET + 0xe9],
            CTYPE_LETTER | CTYPE_LCLETTER | CTYPE_WORD
        );
        assert_eq!(t[CTYPES_OFFSET + 0xc9], CTYPE_LETTER | CTYPE_WORD);
        // ª: alphabetic and a word character, but neither case.
        assert_eq!(t[CTYPES_OFFSET + 0xaa], CTYPE_LETTER | CTYPE_WORD);
        assert!(!bit(&t, Cbit::Upper, 0xaa) && !bit(&t, Cbit::Lower, 0xaa));
        assert!(bit(&t, Cbit::Word, 0xaa));
        assert!(bit(&t, Cbit::Upper, 0xc9) && bit(&t, Cbit::Lower, 0xe9));
        assert!(bit(&t, Cbit::Cntrl, 0x85) && !bit(&t, Cbit::Cntrl, 0xa0));
        assert!(bit(&t, Cbit::Print, 0xa0) && !bit(&t, Cbit::Graph, 0xa0));
        let tables = make_tables(&Latin1);
        assert!(tables.is_word(0xe9));
        assert_eq!(tables.flip(0xe9), 0xc9);
    }

    /// An oracle returning out-of-range `int`s, as a broken libc might:
    /// every byte is still written, with C's conversions.
    struct Wild;

    impl Ctype for Wild {
        fn is_alnum(&self, _: u8) -> bool {
            true
        }
        fn is_alpha(&self, _: u8) -> bool {
            true
        }
        fn is_cntrl(&self, _: u8) -> bool {
            true
        }
        fn is_digit(&self, _: u8) -> bool {
            true
        }
        fn is_graph(&self, _: u8) -> bool {
            true
        }
        fn is_lower(&self, c: u8) -> bool {
            c.is_multiple_of(2)
        }
        fn is_print(&self, _: u8) -> bool {
            true
        }
        fn is_punct(&self, _: u8) -> bool {
            true
        }
        fn is_space(&self, _: u8) -> bool {
            true
        }
        fn is_upper(&self, _: u8) -> bool {
            true
        }
        fn is_xdigit(&self, _: u8) -> bool {
            true
        }
        fn to_lower(&self, _: u8) -> i32 {
            -1
        }
        fn to_upper(&self, _: u8) -> i32 {
            i32::MAX
        }
    }

    /// An oracle whose `tolower` answers 256 or more for odd bytes (with a
    /// low byte that is not the byte itself) and flips the low bit of even
    /// ones; nothing is lower case, so `fcc` is `tolower` too.
    struct Wide;

    impl Ctype for Wide {
        fn is_alnum(&self, _: u8) -> bool {
            false
        }
        fn is_alpha(&self, _: u8) -> bool {
            false
        }
        fn is_cntrl(&self, _: u8) -> bool {
            false
        }
        fn is_digit(&self, _: u8) -> bool {
            false
        }
        fn is_graph(&self, _: u8) -> bool {
            false
        }
        fn is_lower(&self, _: u8) -> bool {
            false
        }
        fn is_print(&self, _: u8) -> bool {
            false
        }
        fn is_punct(&self, _: u8) -> bool {
            false
        }
        fn is_space(&self, _: u8) -> bool {
            false
        }
        fn is_upper(&self, _: u8) -> bool {
            false
        }
        fn is_xdigit(&self, _: u8) -> bool {
            false
        }
        fn to_lower(&self, c: u8) -> i32 {
            if !c.is_multiple_of(2) {
                0x200 + i32::from(!c)
            } else {
                i32::from(c ^ 1)
            }
        }
        fn to_upper(&self, c: u8) -> i32 {
            i32::from(c)
        }
    }

    // pcre2 10.47+ (pcre2_maketables.c): a `tolower` of 256 or more keeps
    // the byte itself in `lcc`, as in `fcc`; below 256 the answer is kept.
    #[test]
    fn lower_case_table_keeps_the_byte_for_wide_answers() {
        let t = build(&Wide);
        for c in 0..=u8::MAX {
            let want = if c.is_multiple_of(2) { c ^ 1 } else { c };
            assert_eq!(t[LCC_OFFSET + usize::from(c)], want, "lcc[{c:#04x}]");
            assert_eq!(t[FCC_OFFSET + usize::from(c)], want, "fcc[{c:#04x}]");
        }
    }

    // Negative: nonsense from the oracle cannot make the build panic or
    // write outside the block; it gives upstream's conversions.
    #[test]
    fn out_of_range_answers() {
        let t = build(&Wild);
        assert!(t[LCC_OFFSET..FCC_OFFSET].iter().all(|&b| b == 0xff));
        for c in 0..=u8::MAX {
            let want = if c.is_multiple_of(2) { c } else { 0xff };
            assert_eq!(t[FCC_OFFSET + usize::from(c)], want);
        }
        let lower = CBITS_OFFSET + Cbit::Lower as usize;
        for (i, &b) in t[CBITS_OFFSET..CTYPES_OFFSET].iter().enumerate() {
            let in_lower = (lower..lower + 32).contains(&(CBITS_OFFSET + i));
            assert_eq!(b, if in_lower { 0x55 } else { 0xff });
        }
        for c in 0..=u8::MAX {
            let want = if c.is_multiple_of(2) {
                0x1f
            } else {
                0x1f & !CTYPE_LCLETTER
            };
            assert_eq!(t[CTYPES_OFFSET + usize::from(c)], want);
        }
    }
}
