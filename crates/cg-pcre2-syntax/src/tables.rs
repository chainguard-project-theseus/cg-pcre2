//! The character tables as compiling reads them (design 3.3, 4.6).
//!
//! A tables block is upstream's 1088 bytes: `lcc`, `fcc`, `cbits` (ten
//! 32-byte class bitmaps) and `ctypes`, back to back. `pcre2_maketables`
//! builds one from the current locale; `pcre2_set_character_tables` puts
//! it in a compile context. Upstream reads three of the tables while it
//! compiles, for characters below 256:
//!
//! - `ctypes`: the parser's extended-mode white space (verb names
//!   included), name characters and the first letter of an alpha
//!   assertion, and `\d`, `\s` and `\w` outside a class (`OP_DIGIT` and
//!   friends test it);
//! - `cbits`: `\d`, `\s`, `\w` and the POSIX classes inside a class;
//! - `fcc`: the other case of a caseless character (`ir/case.rs`).
//!
//! [`Tables`] reads a caller's block, or computes the values of upstream's
//! default (C locale) tables, `pcre2_chartables.c.dist`, when there is
//! none. A block shorter than 1088 bytes reads as zero past its end.

use crate::sort::Steps;
use vstd::prelude::*;

verus! {

/// Length of the tables block (`TABLES_LENGTH`).
pub const TABLES_LENGTH: usize = 1088;

/// Offset of the lower-case table.
pub const LCC_OFFSET: usize = 0;
/// Offset of the case-flipping table.
pub const FCC_OFFSET: usize = 256;
/// Offset of the class bitmaps.
pub const CBITS_OFFSET: usize = 512;
/// Offset of the character-type table.
pub const CTYPES_OFFSET: usize = 832;
/// Length of the class bitmaps (`cbit_length`).
pub const CBITS_LENGTH: usize = 320;

/// The ten class bitmaps inside `cbits`, by their offset (`cbit_*` in
/// upstream's `pcre2_internal.h`). Each bitmap is 32 bytes, with bit
/// `c & 7` of byte `c >> 3` set when `c` is in the class.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cbit {
    /// `[:space:]`
    Space = 0,
    /// `[:xdigit:]`
    Xdigit = 32,
    /// `[:digit:]`
    Digit = 64,
    /// `[:upper:]`
    Upper = 96,
    /// `[:lower:]`
    Lower = 128,
    /// `\w`
    Word = 160,
    /// `[:graph:]`
    Graph = 192,
    /// `[:print:]`
    Print = 224,
    /// `[:punct:]`
    Punct = 256,
    /// `[:cntrl:]`
    Cntrl = 288,
}

/// `ctypes` bit: white space (`isspace`).
pub const CTYPE_SPACE: u8 = 0x01;
/// `ctypes` bit: letter.
pub const CTYPE_LETTER: u8 = 0x02;
/// `ctypes` bit: lower-case letter.
pub const CTYPE_LCLETTER: u8 = 0x04;
/// `ctypes` bit: decimal digit.
pub const CTYPE_DIGIT: u8 = 0x08;
/// `ctypes` bit: word character (alphanumeric or `_`).
pub const CTYPE_WORD: u8 = 0x10;

/// A set of the characters below 256, as a `cbits` map: bit `c & 7` of
/// byte `c >> 3` is set when `c` is in it.
pub(crate) type Bits = [u8; 32];

/// Whether `c` is in `bits`, as a spec.
pub(crate) open spec fn has(bits: Seq<u8>, c: u8) -> bool {
    bits[(c >> 3) as int] & (1u8 << (c & 7)) != 0
}

/// The tables in force: a caller's block, or the default ones (`None`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Tables<'t>(Option<&'t [u8]>);

impl<'t> Tables<'t> {
    /// The caller's block, `None` for the default tables.
    pub(crate) closed spec fn block(self) -> Option<&'t [u8]> {
        self.0
    }

    /// Whether these are the default tables.
    pub(crate) fn is_default(self) -> (r: bool)
        ensures
            r == (self.block() is None),
    {
        self.0.is_none()
    }

    /// The tables of `block`, or the default tables for `None`.
    pub(crate) fn new(block: Option<&'t [u8]>) -> (r: Tables<'t>)
        ensures
            r.block() == block,
    {
        Tables(block)
    }

    /// Byte `c` of the table at `offset` in the caller's block, for
    /// `c < 256`.
    fn byte(block: &[u8], offset: usize, c: u8) -> (r: u8)
        ensures
            offset + c < block@.len() ==> r == block@[offset + c],
            offset + c >= block@.len() ==> r == 0,
    {
        proof {
            assert(block@.len() == block.len());
        }
        block.get(offset.saturating_add(usize::from(c))).copied().unwrap_or(0)
    }

    /// `fcc[c]`: `c` with its case flipped, which is `c` when it has no
    /// other case. Characters from 256 are their own.
    pub(crate) fn fcc(self, c: u32) -> (r: u32)
        ensures
            c >= 256 ==> r == c,
            c < 256 ==> r < 256,
            c < 256 && self.block() is None ==> r == if 0x61 <= c <= 0x7a {
                (c - 0x20) as u32
            } else if 0x41 <= c <= 0x5a {
                (c + 0x20) as u32
            } else {
                c
            },
    {
        let Ok(b) = u8::try_from(c) else {
            return c;
        };
        match self.0 {
            Some(block) => u32::from(Self::byte(block, FCC_OFFSET, b)),
            None if b.is_ascii_lowercase() => u32::from(b.to_ascii_uppercase()),
            None => u32::from(b.to_ascii_lowercase()),
        }
    }

    /// `lcc[c]`: `c` in lower case, which is `c` when it has none.
    /// Characters from 256 are their own.
    pub(crate) fn lcc(self, c: u32) -> (r: u32)
        ensures
            c >= 256 ==> r == c,
            c < 256 ==> r < 256,
    {
        let Ok(b) = u8::try_from(c) else {
            return c;
        };
        match self.0 {
            Some(block) => u32::from(Self::byte(block, LCC_OFFSET, b)),
            None => u32::from(b.to_ascii_lowercase()),
        }
    }

    /// `ctypes[c]`, 0 for characters from 256.
    pub(crate) fn ctypes(self, c: u32) -> (r: u8)
        ensures
            c >= 256 ==> r == 0,
    {
        let Ok(b) = u8::try_from(c) else {
            return 0;
        };
        match self.0 {
            Some(block) => Self::byte(block, CTYPES_OFFSET, b),
            None => default_ctypes(b),
        }
    }

    /// The characters whose `ctypes` have `bit` (the tests' entry; the
    /// lowering counts its rounds, [`ctype_bits_counted`](Self::ctype_bits_counted)).
    #[cfg(test)]
    pub(crate) fn ctype_bits(self, bit: u8) -> Bits {
        let tracked mut st = Steps { n: 0 };
        self.ctype_bits_counted(bit, Tracked(&mut st))
    }

    /// The characters whose `ctypes` have `bit`, its rounds counted on
    /// `st` (#1168, PW6): one per character below 256.
    pub(crate) fn ctype_bits_counted(self, bit: u8, Tracked(st): Tracked<&mut Steps>) -> (r: Bits)
        ensures
            final(st).n <= old(st).n + 256,
    {
        let mut bits = [0; 32];
        // (A `for c in 0..=255u8` loop.)
        let mut c: u8 = 0;
        loop
            invariant_except_break
                st.n <= old(st).n + c,
            ensures
                st.n <= old(st).n + 256,
            decreases 255 - c,
        {
            proof {
                st.n = st.n + 1;
            }
            if self.ctypes(u32::from(c)) & bit != 0 {
                set(&mut bits, c);
            }
            if c == u8::MAX {
                break;
            }
            c += 1;
        }
        bits
    }

    /// The `cbits` map `map`.
    #[inline(always)]
    // The tests' form; compile calls `cbits_counted` (PW6, #1168).
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) fn cbits(self, map: Cbit) -> Bits {
        let tracked mut st = Steps { n: 0 };
        self.cbits_counted(map, Tracked(&mut st))
    }

    /// [`cbits`](Self::cbits), its rounds counted on `st` (#1168, PW6):
    /// one per character below 256 for the default tables, none for a
    /// block's copy.
    pub(crate) fn cbits_counted(self, map: Cbit, Tracked(st): Tracked<&mut Steps>) -> (r: Bits)
        ensures
            final(st).n <= old(st).n + 256,
    {
        let mut bits = [0; 32];
        match self.0 {
            Some(block) => {
                let start = CBITS_OFFSET + map as usize;
                if let Some(src) = block.get(start..start + 32) {
                    bits.copy_from_slice(src);
                }
            },
            None => {
                // (A `for c in 0..=255u8` loop.)
                let mut c: u8 = 0;
                loop
                    invariant_except_break
                        st.n <= old(st).n + c,
                    ensures
                        st.n <= old(st).n + 256,
                    decreases 255 - c,
                {
                    proof {
                        st.n = st.n + 1;
                    }
                    if default_cbit(map, c) {
                        set(&mut bits, c);
                    }
                    if c == u8::MAX {
                        break;
                    }
                    c += 1;
                }
            },
        }
        bits
    }
}

/// Adds `c` to `bits`.
pub(crate) fn set(bits: &mut Bits, c: u8)
    ensures
        has(final(bits)@, c),
        forall|d: u8| d != c ==> (has(final(bits)@, d) <==> has(old(bits)@, d)),
{
    assert(c & 7 < 8 && c >> 3 < 32) by (bit_vector);
    if let Some(byte) = bits.get_mut(usize::from(c >> 3)) {
        *byte |= 1 << (c & 7);
    }
    proof {
        lemma_set_bit(old(bits)@, final(bits)@, c);
    }
}

/// Setting bit `c & 7` of byte `c >> 3` adds `c` and changes nothing else.
proof fn lemma_set_bit(old: Seq<u8>, new: Seq<u8>, c: u8)
    requires
        old.len() == 32,
        c >> 3 < 32,
        new == old.update((c >> 3) as int, old[(c >> 3) as int] | (1u8 << (c & 7))),
    ensures
        has(new, c),
        forall|d: u8| d != c ==> (has(new, d) <==> has(old, d)),
{
    let x = old[(c >> 3) as int];
    assert((x | (1u8 << (c & 7))) & (1u8 << (c & 7)) != 0) by (bit_vector);
    assert forall|d: u8| d != c implies (has(new, d) <==> has(old, d)) by {
        assert(d >> 3 < 32) by (bit_vector);
        if d >> 3 == c >> 3 {
            assert(((x | (1u8 << (c & 7))) & (1u8 << (d & 7)) != 0) <==> (x & (1u8 << (d & 7))
                != 0)) by (bit_vector)
                requires
                    d != c,
                    d >> 3 == c >> 3,
            ;
        }
    }
}

/// Whether `c` is in `bits`.
pub(crate) fn contains(bits: &Bits, c: u8) -> (r: bool)
    ensures
        r <==> has(bits@, c),
{
    assert(c & 7 < 8 && c >> 3 < 32) by (bit_vector);
    bits.get(usize::from(c >> 3)).is_some_and(
        |byte: &u8| -> (r: bool)
            ensures
                r <==> *byte & (1u8 << (c & 7)) != 0,
            { *byte & (1 << (c & 7)) != 0 },
    )
}

/// C-locale `isspace`: HT, LF, VT, FF, CR and space.
fn is_space(c: u8) -> (r: bool)
    ensures
        r <==> (0x09 <= c <= 0x0d || c == 0x20),
{
    matches!(c, 0x09..=0x0d | b' ')
}

/// C-locale `isgraph`.
fn is_graph(c: u8) -> (r: bool)
    ensures
        r <==> 0x21 <= c <= 0x7e,
{
    matches!(c, 0x21..=0x7e)
}

/// The default tables' `ctypes[c]` (upstream's `pcre2_maketables()` in
/// the C locale).
fn default_ctypes(c: u8) -> u8 {
    let mut t = 0;
    if is_space(c) {
        t |= CTYPE_SPACE;
    }
    if c.is_ascii_alphabetic() {
        t |= CTYPE_LETTER;
    }
    if c.is_ascii_lowercase() {
        t |= CTYPE_LCLETTER;
    }
    if c.is_ascii_digit() {
        t |= CTYPE_DIGIT;
    }
    if c == b'_' || c.is_ascii_alphanumeric() {
        t |= CTYPE_WORD;
    }
    t
}

/// Whether `c` is in the default tables' `cbits` map `map`.
fn default_cbit(map: Cbit, c: u8) -> bool {
    match map {
        Cbit::Space => is_space(c),
        Cbit::Xdigit => c.is_ascii_hexdigit(),
        Cbit::Digit => c.is_ascii_digit(),
        Cbit::Upper => c.is_ascii_uppercase(),
        Cbit::Lower => c.is_ascii_lowercase(),
        Cbit::Word => c == b'_' || c.is_ascii_alphanumeric(),
        Cbit::Graph => is_graph(c),
        Cbit::Print => is_graph(c) || c == b' ',
        Cbit::Punct => is_graph(c) && !c.is_ascii_alphanumeric(),
        Cbit::Cntrl => c < 0x20 || c == 0x7f,
    }
}

/// The 64-bit little-endian word of the bytes `b0..b7`
/// (`u64::from_le_bytes`).
spec fn le_word(b0: u8, b1: u8, b2: u8, b3: u8, b4: u8, b5: u8, b6: u8, b7: u8) -> u64 {
    (b0 as u64) | ((b1 as u64) << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64) | ((b4 as u64)
        << 32u64) | ((b5 as u64) << 40u64) | ((b6 as u64) << 48u64) | ((b7 as u64) << 56u64)
}

/// Bit `8 * j + i` of the little-endian word of `b0..b7` is bit `i` of
/// byte `j`.
proof fn lemma_le_bit(
    b0: u8,
    b1: u8,
    b2: u8,
    b3: u8,
    b4: u8,
    b5: u8,
    b6: u8,
    b7: u8,
    bj: u8,
    j: u64,
    i: u8,
    sh: u64,
)
    requires
        sh == 8 * j + i,
        j < 8,
        i < 8,
        j == 0 ==> bj == b0,
        j == 1 ==> bj == b1,
        j == 2 ==> bj == b2,
        j == 3 ==> bj == b3,
        j == 4 ==> bj == b4,
        j == 5 ==> bj == b5,
        j == 6 ==> bj == b6,
        j == 7 ==> bj == b7,
    ensures
        ((le_word(b0, b1, b2, b3, b4, b5, b6, b7) >> sh) & 1u64 == 1u64) == (bj & (1u8 << i) != 0),
{
    let w = le_word(b0, b1, b2, b3, b4, b5, b6, b7);
    assert(((w >> sh) & 1u64 == 1u64) == (bj & (1u8 << i) != 0)) by (bit_vector)
        requires
            w == (b0 as u64) | ((b1 as u64) << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64)
                | ((b4 as u64) << 32u64) | ((b5 as u64) << 40u64) | ((b6 as u64) << 48u64) | ((b7 as u64)
                << 56u64),
            sh == 8 * j + (i as u64),
            j < 8,
            i < 8,
            j == 0 ==> bj == b0,
            j == 1 ==> bj == b1,
            j == 2 ==> bj == b2,
            j == 3 ==> bj == b3,
            j == 4 ==> bj == b4,
            j == 5 ==> bj == b5,
            j == 6 ==> bj == b6,
            j == 7 ==> bj == b7,
    ;
}

/// A byte's `c >> 3` and `c & 7` are its quotient and remainder by 8.
proof fn lemma_byte_bit(c: u8)
    ensures
        (c >> 3) as int == c as int / 8,
        (c & 7) as int == c as int % 8,
{
    assert((c >> 3) == c / 8 && (c & 7) == c % 8) by (bit_vector);
}

/// Word `k` of `bits` as `class::bits_words` lays it out: bytes `8 * k ..`
/// as a 64-bit little-endian word (`u64::from_le_bytes`), so bit `c % 64`
/// of it is `c`'s bit for each `c` of the word's 64.
pub(crate) fn le_word_at(bits: &Bits, k: usize) -> (w: u64)
    requires
        k < 4,
    ensures
        forall|c: int|
            64 * k <= c < 64 * (k + 1) ==> ((w >> ((c % 64) as u64)) & 1u64 == 1u64) == #[trigger] has(
                bits@,
                c as u8,
            ),
{
    let b = 8 * k;
    let w = (bits[b] as u64) | ((bits[b + 1] as u64) << 8u64) | ((bits[b + 2] as u64) << 16u64) | ((bits[b
        + 3] as u64) << 24u64) | ((bits[b + 4] as u64) << 32u64) | ((bits[b + 5] as u64) << 40u64) | ((bits[b
        + 6] as u64) << 48u64) | ((bits[b + 7] as u64) << 56u64);
    let ghost s = bits@;
    proof {
        assert(w == le_word(s[b as int], s[b + 1], s[b + 2], s[b + 3], s[b + 4], s[b + 5], s[b + 6], s[b + 7]));
        assert forall|c: int| 64 * k <= c < 64 * (k + 1) implies ((w >> ((c % 64) as u64)) & 1u64 == 1u64)
            == #[trigger] has(bits@, c as u8) by {
            let t = c - 64 * k;
            let j = t / 8;
            let i = t % 8;
            assert(c % 64 == t) by (nonlinear_arith)
                requires
                    64 * k <= c < 64 * (k + 1),
                    t == c - 64 * k,
            ;
            assert(0 <= j < 8 && 0 <= i < 8 && t == 8 * j + i) by (nonlinear_arith)
                requires
                    0 <= t < 64,
                    j == t / 8,
                    i == t % 8,
            ;
            lemma_byte_bit(c as u8);
            assert(c / 8 == 8 * k + j) by (nonlinear_arith)
                requires
                    c == 64 * k + 8 * j + i,
                    0 <= i < 8,
            ;
            lemma_le_bit(
                s[b as int],
                s[b + 1],
                s[b + 2],
                s[b + 3],
                s[b + 4],
                s[b + 5],
                s[b + 6],
                s[b + 7],
                s[b + j],
                j as u64,
                i as u8,
                t as u64,
            );
        }
    }
    w
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec::Vec;

    /// The default tables as a block, built from the computed values.
    fn default_block() -> Vec<u8> {
        let t = Tables::default();
        let mut block = alloc::vec![0u8; TABLES_LENGTH];
        for c in 0..=255u8 {
            let i = usize::from(c);
            block[i] = c.to_ascii_lowercase();
            block[FCC_OFFSET + i] = u8::try_from(t.fcc(u32::from(c))).unwrap();
            block[CTYPES_OFFSET + i] = t.ctypes(u32::from(c));
        }
        for map in [
            Cbit::Space,
            Cbit::Xdigit,
            Cbit::Digit,
            Cbit::Upper,
            Cbit::Lower,
            Cbit::Word,
            Cbit::Graph,
            Cbit::Print,
            Cbit::Punct,
            Cbit::Cntrl,
        ] {
            let start = CBITS_OFFSET + map as usize;
            block[start..start + 32].copy_from_slice(&t.cbits(map));
        }
        block
    }

    #[test]
    fn default_values() {
        let t = Tables::default();
        assert_eq!(t.fcc(u32::from(b'a')), u32::from(b'A'));
        assert_eq!(t.fcc(u32::from(b'Z')), u32::from(b'z'));
        assert_eq!(t.fcc(0xe9), 0xe9);
        assert_eq!(t.fcc(0x100), 0x100);
        assert_eq!(t.ctypes(u32::from(b'_')), CTYPE_WORD);
        assert_eq!(t.ctypes(0x0b), CTYPE_SPACE);
        assert_eq!(t.ctypes(0x100), 0);
        // The same bytes as pcre2_chartables.c.dist's cbits for \d and \w.
        assert_eq!(t.cbits(Cbit::Digit)[6], 0xff);
        assert_eq!(t.cbits(Cbit::Word)[11], 0x87);
        assert_eq!(t.cbits(Cbit::Space)[1], 0x3e);
        assert_eq!(t.cbits(Cbit::Punct)[4], 0xfe);
    }

    #[test]
    fn block_reads_like_default() {
        let block = default_block();
        let custom = Tables::new(Some(&block));
        let default = Tables::default();
        for c in 0..=0x1ffu32 {
            assert_eq!(custom.fcc(c), default.fcc(c), "{c:x}");
            assert_eq!(custom.ctypes(c), default.ctypes(c), "{c:x}");
        }
        assert_eq!(
            custom.ctype_bits(CTYPE_WORD),
            default.ctype_bits(CTYPE_WORD)
        );
    }

    // Negative: a short block reads as zero past its end, never out of
    // bounds.
    #[test]
    fn short_block() {
        let block = [0x41u8; 300];
        let t = Tables::new(Some(&block));
        assert_eq!(t.fcc(0x10), 0x41);
        assert_eq!(t.ctypes(0x10), 0);
        assert_eq!(t.cbits(Cbit::Cntrl), [0; 32]);
        let empty = Tables::new(Some(&[]));
        assert_eq!(empty.fcc(0x61), 0);
        assert!(!contains(&empty.ctype_bits(CTYPE_SPACE), b' '));
    }
}
