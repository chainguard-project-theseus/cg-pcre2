//! Character tables: the 1088-byte block PCRE2 uses for code points below
//! 256 when not in UCP mode (design 3.3). The layout is ABI: consumers build
//! their own blocks with `pcre2_maketables` and pass them in.
//!
//! The block is four tables, back to back:
//!
//! | offset | length | table |
//! |---|---|---|
//! | 0 | 256 | `lcc`: lower-case mapping |
//! | 256 | 256 | `fcc`: case flipping |
//! | 512 | 320 | `cbits`: ten 32-byte class bitmaps |
//! | 832 | 256 | `ctypes`: per-character type bits |
//!
//! [`DEFAULT_TABLES`] is byte-identical to upstream's
//! `pcre2_chartables.c.dist` (the C locale); `tests/vm_core.rs` checks it
//! against a copy of that file.

use std::fmt;
use std::sync::Arc;
use vstd::prelude::*;

// The block layout is defined once, in cg-pcre2-syntax, which reads it while
// compiling.
pub use cg_pcre2_syntax::tables::{
    CBITS_LENGTH, CBITS_OFFSET, CTYPE_DIGIT, CTYPE_LCLETTER, CTYPE_LETTER, CTYPE_SPACE, CTYPE_WORD,
    CTYPES_OFFSET, Cbit, FCC_OFFSET, LCC_OFFSET, TABLES_LENGTH,
};

verus! {

/// The `Cbit` bitmap's offset inside `cbits`, as the discriminant gives it.
pub open spec fn cbit_offset(class: Cbit) -> int {
    match class {
        Cbit::Space => 0,
        Cbit::Xdigit => 32,
        Cbit::Digit => 64,
        Cbit::Upper => 96,
        Cbit::Lower => 128,
        Cbit::Word => 160,
        Cbit::Graph => 192,
        Cbit::Print => 224,
        Cbit::Punct => 256,
        Cbit::Cntrl => 288,
    }
}

/// C-locale `tolower` of a byte: ASCII `A`..`Z` to `a`..`z`.
pub open spec fn c_lower(c: int) -> int {
    if 0x41 <= c <= 0x5a {
        c + 0x20
    } else {
        c
    }
}

/// C-locale case flip of a byte, as `pcre2_maketables` builds `fcc`:
/// `toupper` for a lower-case letter, `tolower` otherwise.
pub open spec fn c_flip(c: int) -> int {
    if 0x61 <= c <= 0x7a {
        c - 0x20
    } else {
        c_lower(c)
    }
}

const fn is_upper(c: u8) -> (r: bool)
    ensures
        r <==> 0x41 <= c <= 0x5a,
{
    c.is_ascii_uppercase()
}

const fn is_lower(c: u8) -> (r: bool)
    ensures
        r <==> 0x61 <= c <= 0x7a,
{
    c.is_ascii_lowercase()
}

const fn is_digit(c: u8) -> (r: bool)
    ensures
        r <==> 0x30 <= c <= 0x39,
{
    c.is_ascii_digit()
}

const fn is_alnum(c: u8) -> (r: bool)
    ensures
        r <==> (0x30 <= c <= 0x39 || 0x41 <= c <= 0x5a || 0x61 <= c <= 0x7a),
{
    is_upper(c) || is_lower(c) || is_digit(c)
}

/// C-locale `isspace`: HT, LF, VT, FF, CR and space.
const fn is_space(c: u8) -> (r: bool)
    ensures
        r <==> (0x09 <= c <= 0x0d || c == 0x20),
{
    matches!(c, 0x09..=0x0d | b' ')
}

const fn is_graph(c: u8) -> (r: bool)
    ensures
        r <==> 0x21 <= c <= 0x7e,
{
    matches!(c, 0x21..=0x7e)
}

/// Whether byte `c` is in the `k`th class bitmap of `cbits` (`Cbit`'s
/// order: space, xdigit, digit, upper, lower, word, graph, print, punct,
/// cntrl), in the C locale.
pub open spec fn c_in_class(k: int, c: int) -> bool {
    let space = 0x09 <= c <= 0x0d || c == 0x20;
    let digit = 0x30 <= c <= 0x39;
    let upper = 0x41 <= c <= 0x5a;
    let lower = 0x61 <= c <= 0x7a;
    let alnum = digit || upper || lower;
    let graph = 0x21 <= c <= 0x7e;
    if k == 0 {
        space
    } else if k == 1 {
        digit || 0x41 <= c <= 0x46 || 0x61 <= c <= 0x66
    } else if k == 2 {
        digit
    } else if k == 3 {
        upper
    } else if k == 4 {
        lower
    } else if k == 5 {
        c == 0x5f || alnum
    } else if k == 6 {
        graph
    } else if k == 7 {
        graph || c == 0x20
    } else if k == 8 {
        graph && !alnum
    } else {
        c < 0x20 || c == 0x7f
    }
}

/// Byte `byte` of the `k`th class bitmap, with the bytes below `n` added:
/// bit `c % 8` of byte `c / 8` is set for each `c < n` in the class.
pub open spec fn c_cbits_byte(k: int, byte: int, n: int) -> u8
    decreases n,
{
    if n <= 0 {
        0
    } else {
        let prev = c_cbits_byte(k, byte, n - 1);
        if (n - 1) / 8 == byte && c_in_class(k, n - 1) {
            prev | (1u8 << (((n - 1) % 8) as u8))
        } else {
            prev
        }
    }
}

/// The `ctypes` byte of `c` in the C locale.
pub open spec fn c_ctype(c: int) -> u8 {
    let space = 0x09 <= c <= 0x0d || c == 0x20;
    let digit = 0x30 <= c <= 0x39;
    let upper = 0x41 <= c <= 0x5a;
    let lower = 0x61 <= c <= 0x7a;
    let t0 = if space { 0u8 | CTYPE_SPACE } else { 0u8 };
    let t1 = if upper || lower { t0 | CTYPE_LETTER } else { t0 };
    let t2 = if lower { t1 | CTYPE_LCLETTER } else { t1 };
    let t3 = if digit { t2 | CTYPE_DIGIT } else { t2 };
    if c == 0x5f || digit || upper || lower { t3 | CTYPE_WORD } else { t3 }
}

/// Builds the C-locale tables exactly as upstream's `pcre2_dftables` does
/// in the C locale (`pcre2_maketables.c`). It has a prover of
/// its own: in the module's shared one, the layout constants imported from
/// cg-pcre2-syntax push it past verus/RLIMIT's max-share.
#[verifier::spinoff_prover]
const fn build_default() -> (t: [u8; TABLES_LENGTH])
    ensures
        t@ == default_block(),
{
    let mut t = [0u8; TABLES_LENGTH];
    let mut i = 0usize;
    while i < 256
        invariant
            i <= 256,
            forall|j: int| 0 <= j < i ==> #[trigger] t@[LCC_OFFSET + j] == c_lower(j),
            forall|j: int| 0 <= j < i ==> #[trigger] t@[FCC_OFFSET + j] == c_flip(j),
            forall|j: int|
                0 <= j < CBITS_LENGTH ==> #[trigger] t@[CBITS_OFFSET + j] == c_cbits_byte(
                    j / 32,
                    j % 32,
                    i as int,
                ),
            forall|j: int| 0 <= j < i ==> #[trigger] t@[CTYPES_OFFSET + j] == c_ctype(j),
        decreases 256 - i,
    {
        // `i < 256`, so the conversion is exact.
        #[allow(clippy::cast_possible_truncation)]
        let c = i as u8;
        t[LCC_OFFSET + i] = c.to_ascii_lowercase();
        t[FCC_OFFSET + i] = if is_lower(c) {
            c.to_ascii_uppercase()
        } else {
            c.to_ascii_lowercase()
        };
        add_class_bits(&mut t, i);
        let mut ty = 0u8;
        if is_space(c) {
            ty |= CTYPE_SPACE;
        }
        if is_upper(c) || is_lower(c) {
            ty |= CTYPE_LETTER;
        }
        if is_lower(c) {
            ty |= CTYPE_LCLETTER;
        }
        if is_digit(c) {
            ty |= CTYPE_DIGIT;
        }
        if c == b'_' || is_alnum(c) {
            ty |= CTYPE_WORD;
        }
        t[CTYPES_OFFSET + i] = ty;
        i += 1;
    }
    proof {
        lemma_default_block(t@);
    }
    t
}

/// [`build_default`]'s class bitmaps after byte `i`: `i`'s bit set in the
/// byte of each class it is in, every other byte of `t` as it was. A
/// function of its own so that the bitmap's ten updates are not in the
/// rest of the build's context.
#[verifier::spinoff_prover]
const fn add_class_bits(t: &mut [u8; TABLES_LENGTH], i: usize)
    requires
        i < 256,
        forall|j: int|
            0 <= j < CBITS_LENGTH ==> #[trigger] old(t)@[CBITS_OFFSET + j] == c_cbits_byte(j / 32, j % 32, i as int),
    ensures
        forall|j: int|
            0 <= j < CBITS_LENGTH ==> #[trigger] final(t)@[CBITS_OFFSET + j] == c_cbits_byte(
                j / 32,
                j % 32,
                i + 1,
            ),
        forall|j: int|
            0 <= j < TABLES_LENGTH && !(CBITS_OFFSET <= j < CBITS_OFFSET + CBITS_LENGTH) ==> #[trigger] final(t)@[j]
                == old(t)@[j],
{
    // `i < 256`, so the conversion is exact.
    #[allow(clippy::cast_possible_truncation)]
    let c = i as u8;
    let byte = i / 8;
    assert((i % 8) < 8);
    let bit = 1u8 << (i % 8);
    let ghost before = t@;
    let b = CBITS_OFFSET;
    if is_space(c) {
        t[b + Cbit::Space as usize + byte] |= bit;
    }
    if c.is_ascii_hexdigit() {
        t[b + Cbit::Xdigit as usize + byte] |= bit;
    }
    if is_digit(c) {
        t[b + Cbit::Digit as usize + byte] |= bit;
    }
    if is_upper(c) {
        t[b + Cbit::Upper as usize + byte] |= bit;
    }
    if is_lower(c) {
        t[b + Cbit::Lower as usize + byte] |= bit;
    }
    if c == b'_' || is_alnum(c) {
        t[b + Cbit::Word as usize + byte] |= bit;
    }
    if is_graph(c) {
        t[b + Cbit::Graph as usize + byte] |= bit;
    }
    if is_graph(c) || c == b' ' {
        t[b + Cbit::Print as usize + byte] |= bit;
    }
    if is_graph(c) && !is_alnum(c) {
        t[b + Cbit::Punct as usize + byte] |= bit;
    }
    if c < 0x20 || c == 0x7f {
        t[b + Cbit::Cntrl as usize + byte] |= bit;
    }
    proof {
        assert(bit == (1u8 << ((i % 8) as u8))) by (bit_vector)
            requires
                bit == 1u8 << (i % 8),
                i % 8 < 8,
        ;
        assert forall|j: int| 0 <= j < CBITS_LENGTH implies #[trigger] t@[CBITS_OFFSET + j]
            == c_cbits_byte(j / 32, j % 32, i + 1) by {
            if j % 32 == byte && c_in_class(j / 32, i as int) {
                assert(t@[CBITS_OFFSET + j] == before[CBITS_OFFSET + j] | bit);
            } else {
                assert(t@[CBITS_OFFSET + j] == before[CBITS_OFFSET + j]);
            }
        }
    }
}

/// [`build_default`]'s result: the four regions as its loop leaves them
/// are [`default_block`].
#[verifier::spinoff_prover]
proof fn lemma_default_block(t: Seq<u8>)
    requires
        t.len() == TABLES_LENGTH,
        forall|j: int| 0 <= j < 256 ==> #[trigger] t[LCC_OFFSET + j] == c_lower(j),
        forall|j: int| 0 <= j < 256 ==> #[trigger] t[FCC_OFFSET + j] == c_flip(j),
        forall|j: int| 0 <= j < CBITS_LENGTH ==> #[trigger] t[CBITS_OFFSET + j] == c_cbits_byte(j / 32, j % 32, 256),
        forall|j: int| 0 <= j < 256 ==> #[trigger] t[CTYPES_OFFSET + j] == c_ctype(j),
    ensures
        t == default_block(),
{
    assert(t =~= default_block()) by {
        assert forall|j: int| 0 <= j < TABLES_LENGTH implies #[trigger] t[j] == default_block()[j] by {
            if j < FCC_OFFSET {
                assert(t[LCC_OFFSET + (j - LCC_OFFSET)] == c_lower(j - LCC_OFFSET));
            } else if j < CBITS_OFFSET {
                assert(t[FCC_OFFSET + (j - FCC_OFFSET)] == c_flip(j - FCC_OFFSET));
            } else if j < CTYPES_OFFSET {
                assert(t[CBITS_OFFSET + (j - CBITS_OFFSET)] == c_cbits_byte((j - CBITS_OFFSET) / 32, (j - CBITS_OFFSET) % 32, 256));
            } else {
                assert(t[CTYPES_OFFSET + (j - CTYPES_OFFSET)] == c_ctype(j - CTYPES_OFFSET));
            }
        }
    }
}

/// The default (C locale) tables, byte-identical to upstream's
/// `pcre2_chartables.c.dist`.
pub exec static DEFAULT_TABLES: [u8; TABLES_LENGTH]
    ensures
        DEFAULT_TABLES@ == default_block(),
{
    build_default()
}

/// The bytes of [`DEFAULT_TABLES`] outside `lcc` and `fcc`: the class
/// bitmaps and `ctypes` of the C locale.
pub closed spec fn default_rest(j: int) -> u8 {
    if CBITS_OFFSET <= j < CTYPES_OFFSET {
        c_cbits_byte((j - CBITS_OFFSET) / 32, (j - CBITS_OFFSET) % 32, 256)
    } else {
        c_ctype(j - CTYPES_OFFSET)
    }
}

/// The bytes of [`DEFAULT_TABLES`]: `lcc` and `fcc` as C's `tolower` and
/// case flip of each byte, the rest [`default_rest`] (verus/theorems/TS1.md).
pub open spec fn default_block() -> Seq<u8> {
    Seq::new(
        TABLES_LENGTH as nat,
        |j: int|
            if LCC_OFFSET <= j < LCC_OFFSET + 256 {
                c_lower(j - LCC_OFFSET) as u8
            } else if FCC_OFFSET <= j < FCC_OFFSET + 256 {
                c_flip(j - FCC_OFFSET) as u8
            } else {
                default_rest(j)
            },
    )
}

/// The default tables' `ctypes` mark ASCII's word characters (letters,
/// digits and `_`) `CTYPE_WORD`, and nothing else.
pub proof fn lemma_default_word(c: int)
    requires
        0 <= c < 256,
    ensures
        (default_block()[CTYPES_OFFSET + c] & CTYPE_WORD != 0) == ((0x30 <= c <= 0x39) || (0x41 <= c <= 0x5a) || (0x61
            <= c <= 0x7a) || c == 0x5f),
{
    reveal(default_rest);
    let space = 0x09 <= c <= 0x0d || c == 0x20;
    let digit = 0x30 <= c <= 0x39;
    let upper = 0x41 <= c <= 0x5a;
    let lower = 0x61 <= c <= 0x7a;
    let t0 = if space { 0u8 | CTYPE_SPACE } else { 0u8 };
    let t1 = if upper || lower { t0 | CTYPE_LETTER } else { t0 };
    let t2 = if lower { t1 | CTYPE_LCLETTER } else { t1 };
    let t3 = if digit { t2 | CTYPE_DIGIT } else { t2 };
    lemma_or_word(0u8);
    lemma_or_word(t0);
    lemma_or_word(t1);
    lemma_or_word(t2);
    lemma_or_word(t3);
    assert(c_ctype(c) == if c == 0x5f || digit || upper || lower { t3 | CTYPE_WORD } else { t3 });
}

/// Setting a bit other than `CTYPE_WORD`'s keeps that bit; setting it
/// sets it.
proof fn lemma_or_word(x: u8)
    ensures
        (x | 1u8) & 16u8 == x & 16u8,
        (x | 2u8) & 16u8 == x & 16u8,
        (x | 4u8) & 16u8 == x & 16u8,
        (x | 8u8) & 16u8 == x & 16u8,
        (x | 16u8) & 16u8 != 0u8,
        0u8 & 16u8 == 0u8,
{
    assert((x | 1u8) & 16u8 == x & 16u8) by (bit_vector);
    assert((x | 2u8) & 16u8 == x & 16u8) by (bit_vector);
    assert((x | 4u8) & 16u8 == x & 16u8) by (bit_vector);
    assert((x | 8u8) & 16u8 == x & 16u8) by (bit_vector);
    assert((x | 16u8) & 16u8 != 0u8) by (bit_vector);
    assert(0u8 & 16u8 == 0u8) by (bit_vector);
}

/// The default tables' `ctypes` mark the digits `CTYPE_DIGIT`, and
/// nothing else.
pub proof fn lemma_default_digit(c: int)
    requires
        0 <= c < 256,
    ensures
        (default_block()[CTYPES_OFFSET + c] & CTYPE_DIGIT != 0) == (0x30 <= c <= 0x39),
{
    reveal(default_rest);
    let space = 0x09 <= c <= 0x0d || c == 0x20;
    let digit = 0x30 <= c <= 0x39;
    let upper = 0x41 <= c <= 0x5a;
    let lower = 0x61 <= c <= 0x7a;
    let t0 = if space { 0u8 | CTYPE_SPACE } else { 0u8 };
    let t1 = if upper || lower { t0 | CTYPE_LETTER } else { t0 };
    let t2 = if lower { t1 | CTYPE_LCLETTER } else { t1 };
    let t3 = if digit { t2 | CTYPE_DIGIT } else { t2 };
    lemma_or_digit(0u8);
    lemma_or_digit(t0);
    lemma_or_digit(t1);
    lemma_or_digit(t2);
    lemma_or_digit(t3);
    assert(c_ctype(c) == if c == 0x5f || digit || upper || lower { t3 | CTYPE_WORD } else { t3 });
}

/// The default tables' `ctypes` mark C's white space (TAB to CR and
/// space) `CTYPE_SPACE`, and nothing else.
pub proof fn lemma_default_space(c: int)
    requires
        0 <= c < 256,
    ensures
        (default_block()[CTYPES_OFFSET + c] & CTYPE_SPACE != 0) == ((0x09 <= c <= 0x0d) || c == 0x20),
{
    reveal(default_rest);
    let space = 0x09 <= c <= 0x0d || c == 0x20;
    let digit = 0x30 <= c <= 0x39;
    let upper = 0x41 <= c <= 0x5a;
    let lower = 0x61 <= c <= 0x7a;
    let t0 = if space { 0u8 | CTYPE_SPACE } else { 0u8 };
    let t1 = if upper || lower { t0 | CTYPE_LETTER } else { t0 };
    let t2 = if lower { t1 | CTYPE_LCLETTER } else { t1 };
    let t3 = if digit { t2 | CTYPE_DIGIT } else { t2 };
    lemma_or_space(0u8);
    lemma_or_space(t0);
    lemma_or_space(t1);
    lemma_or_space(t2);
    lemma_or_space(t3);
    assert(c_ctype(c) == if c == 0x5f || digit || upper || lower { t3 | CTYPE_WORD } else { t3 });
}

/// Setting a bit other than `CTYPE_SPACE`'s keeps that bit; setting it
/// sets it.
proof fn lemma_or_space(x: u8)
    ensures
        (x | 2u8) & 1u8 == x & 1u8,
        (x | 4u8) & 1u8 == x & 1u8,
        (x | 8u8) & 1u8 == x & 1u8,
        (x | 16u8) & 1u8 == x & 1u8,
        (x | 1u8) & 1u8 != 0u8,
        0u8 & 1u8 == 0u8,
{
    assert((x | 2u8) & 1u8 == x & 1u8) by (bit_vector);
    assert((x | 4u8) & 1u8 == x & 1u8) by (bit_vector);
    assert((x | 8u8) & 1u8 == x & 1u8) by (bit_vector);
    assert((x | 16u8) & 1u8 == x & 1u8) by (bit_vector);
    assert((x | 1u8) & 1u8 != 0u8) by (bit_vector);
    assert(0u8 & 1u8 == 0u8) by (bit_vector);
}

/// Setting a bit other than `CTYPE_DIGIT`'s keeps that bit; setting it
/// sets it.
proof fn lemma_or_digit(x: u8)
    ensures
        (x | 1u8) & 8u8 == x & 8u8,
        (x | 2u8) & 8u8 == x & 8u8,
        (x | 4u8) & 8u8 == x & 8u8,
        (x | 16u8) & 8u8 == x & 8u8,
        (x | 8u8) & 8u8 != 0u8,
        0u8 & 8u8 == 0u8,
{
    assert((x | 1u8) & 8u8 == x & 8u8) by (bit_vector);
    assert((x | 2u8) & 8u8 == x & 8u8) by (bit_vector);
    assert((x | 4u8) & 8u8 == x & 8u8) by (bit_vector);
    assert((x | 16u8) & 8u8 == x & 8u8) by (bit_vector);
    assert((x | 8u8) & 8u8 != 0u8) by (bit_vector);
    assert(0u8 & 8u8 == 0u8) by (bit_vector);
}

/// Bit `c & 7` of byte `c >> 3` of the default tables' `k`th class
/// bitmap is set just when `c` is in that class.
pub proof fn lemma_default_cbit(k: int, c: u32)
    requires
        0 <= k < 10,
        c < 256,
    ensures
        default_block()[CBITS_OFFSET + 32 * k + (c >> 3)] & (1u8 << (c & 7)) != 0 <==> c_in_class(k, c as int),
{
    reveal(default_rest);
    assert(c >> 3 == c / 8 && c & 7 == c % 8 && c / 8 < 32) by (bit_vector)
        requires
            c < 256u32,
    ;
    let j = CBITS_OFFSET + 32 * k + c / 8;
    assert((j - CBITS_OFFSET) / 32 == k && (j - CBITS_OFFSET) % 32 == c / 8);
    lemma_cbits_byte_bit(k, c, 256);
}

/// Bit `c % 8` of the `k`th class bitmap's byte `c / 8`, with the bytes
/// below `n` added, is set just when `c` is below `n` and in the class.
proof fn lemma_cbits_byte_bit(k: int, c: u32, n: int)
    requires
        c < 256,
        0 <= n <= 256,
    ensures
        c_cbits_byte(k, (c / 8) as int, n) & (1u8 << ((c % 8) as u8)) != 0 <==> (c < n && c_in_class(k, c as int)),
    decreases n,
{
    let b0 = (c % 8) as u8;
    assert(0u8 & (1u8 << b0) == 0) by (bit_vector);
    if n > 0 {
        lemma_cbits_byte_bit(k, c, n - 1);
        let p = c_cbits_byte(k, (c / 8) as int, n - 1);
        let d = (n - 1) as u32;
        let a = (d % 8) as u8;
        let b = (c % 8) as u8;
        assert(d as int == n - 1);
        assert((d / 8) as int == (n - 1) / 8 && (d % 8) as int == (n - 1) % 8);
        assert(a == (((n - 1) % 8) as u8));
        if (n - 1) / 8 == (c / 8) as int && c_in_class(k, n - 1) {
            assert(c_cbits_byte(k, (c / 8) as int, n) == p | (1u8 << a));
            assert(((p | (1u8 << a)) & (1u8 << b) != 0) == ((p & (1u8 << b) != 0) || a == b)) by (bit_vector)
                requires
                    a < 8u8,
                    b < 8u8,
            ;
            assert(d / 8 == c / 8 ==> (d % 8 == c % 8 <==> d == c)) by (bit_vector);
        }
    }
}

/// `&DEFAULT_TABLES`, as [`default_block`].
pub(crate) fn default_tables() -> (r: &'static [u8; TABLES_LENGTH])
    ensures
        r@ == default_block(),
{
    &DEFAULT_TABLES
}

/// A tables block: the built-in default, or a caller's block (from
/// `pcre2_maketables` or `pcre2_set_character_tables`), copied in.
#[derive(Clone, Default)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct Tables(Repr);

#[derive(Clone, Default)]
#[verifier::allow(autoderive_clone_without_spec)]
enum Repr {
    #[default]
    Default,
    Custom(Arc<[u8; TABLES_LENGTH]>),
}

impl fmt::Debug for Tables {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.0 {
            Repr::Default => f.write_str("Tables(default)"),
            Repr::Custom(_) => f.write_str("Tables(custom)"),
        }
    }
}

// Two blocks are equal when their bytes are.
#[cfg(verus_keep_ghost)]
impl vstd::std_specs::cmp::PartialEqSpecImpl for Tables {
    open spec fn obeys_eq_spec() -> bool {
        true
    }

    open spec fn eq_spec(&self, other: &Tables) -> bool {
        self@ == other@
    }
}

impl PartialEq for Tables {
    fn eq(&self, other: &Self) -> bool {
        let (a, b) = (self.bytes(), other.bytes());
        proof {
            assert((forall|i: int| 0 <= i < TABLES_LENGTH ==> a@[i] == b@[i]) <==> a@ =~= b@);
        }
        a == b
    }
}

impl Eq for Tables {}

impl Tables {
    /// The block's 1088 bytes: [`DEFAULT_TABLES`] or the caller's copy.
    pub closed spec fn view(&self) -> Seq<u8> {
        match self.0 {
            Repr::Default => default_block(),
            Repr::Custom(b) => (*b)@,
        }
    }

    /// True for the built-in default tables.
    pub closed spec fn spec_is_default(&self) -> bool {
        self.0 is Default
    }

    /// A copy of a caller's tables block.
    pub fn from_bytes(bytes: &[u8; TABLES_LENGTH]) -> (r: Tables)
        ensures
            r@ == bytes@,
            !r.spec_is_default(),
    {
        Tables(Repr::Custom(Arc::new(*bytes)))
    }

    /// The default tables' block is [`default_block`].
    pub proof fn lemma_default_view(t: &Tables)
        requires
            t.spec_is_default(),
        ensures
            t@ == default_block(),
    {
    }

    /// The built-in default tables (`Tables::default()`).
    pub fn builtin() -> (r: Tables)
        ensures
            r.spec_is_default(),
            r@ == default_block(),
    {
        Tables(Repr::Default)
    }

    /// A copy of `self` with the same bytes. A caller's block is copied
    /// into a block of its own rather than shared through the `Arc`: vstd
    /// gives `Arc::clone` no specification, and tables are copied only
    /// when a pattern is compiled.
    pub fn copy(&self) -> (r: Tables)
        ensures
            r@ == self@,
            r.spec_is_default() == self.spec_is_default(),
    {
        match &self.0 {
            Repr::Default => Tables(Repr::Default),
            Repr::Custom(b) => Tables::from_bytes(b),
        }
    }

    /// True for the built-in default tables.
    pub fn is_default(&self) -> (r: bool)
        ensures
            r == self.spec_is_default(),
    {
        matches!(self.0, Repr::Default)
    }

    /// The whole 1088-byte block.
    pub fn bytes(&self) -> (r: &[u8; TABLES_LENGTH])
        ensures
            r@ == self@,
    {
        match &self.0 {
            Repr::Default => default_tables(),
            Repr::Custom(b) => b,
        }
    }

    fn at(&self, offset: usize, c: u8) -> (r: u8)
        requires
            offset + 256 <= TABLES_LENGTH,
        ensures
            r == self@[offset + c],
    {
        // offset + c < TABLES_LENGTH for every offset used below; `get`
        // keeps the access checked anyway.
        self.bytes()
            .get(offset + usize::from(c))
            .copied()
            .unwrap_or(0)
    }

    /// `lcc[c]`: the lower-case form of `c`.
    pub fn lower(&self, c: u8) -> (r: u8)
        ensures
            r == self@[LCC_OFFSET + c],
    {
        self.at(LCC_OFFSET, c)
    }

    /// `fcc[c]`: `c` with its case flipped.
    pub fn flip(&self, c: u8) -> (r: u8)
        ensures
            r == self@[FCC_OFFSET + c],
    {
        self.at(FCC_OFFSET, c)
    }

    /// `ctypes[c]`: the `CTYPE_*` bits of `c`.
    pub fn ctypes(&self, c: u8) -> (r: u8)
        ensures
            r == self@[CTYPES_OFFSET + c],
    {
        self.at(CTYPES_OFFSET, c)
    }

    /// True if `c` is a word character (`ctypes` word bit).
    pub fn is_word(&self, c: u8) -> (r: bool)
        ensures
            r <==> self@[CTYPES_OFFSET + c] & CTYPE_WORD != 0,
    {
        self.ctypes(c) & CTYPE_WORD != 0
    }

    /// One of the ten class bitmaps.
    pub fn cbits(&self, class: Cbit) -> (r: &[u8; 32])
        ensures
            r@ == self@.subrange(
                CBITS_OFFSET + cbit_offset(class),
                CBITS_OFFSET + cbit_offset(class) + 32,
            ),
    {
        let start = CBITS_OFFSET + class as usize;
        match self
            .bytes()
            .get(start..start + 32)
            .and_then(|s| -> (a: Option<&[u8; 32]>)
                ensures
                    s@.len() == 32 ==> (a matches Some(m) && m@ == s@),
                { <&[u8; 32]>::try_from(s).ok() })
        {
            Some(map) => map,
            None => &[0; 32],
        }
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn length_matches_config() {
        assert_eq!(TABLES_LENGTH, crate::defaults::TABLES_LENGTH as usize);
        assert_eq!(CTYPES_OFFSET, CBITS_OFFSET + CBITS_LENGTH);
        assert_eq!(CTYPES_OFFSET + 256, TABLES_LENGTH);
    }

    #[test]
    fn accessors() {
        let t = Tables::default();
        assert_eq!(t.lower(b'A'), b'a');
        assert_eq!(t.flip(b'a'), b'A');
        assert_eq!(t.flip(b'Z'), b'z');
        assert_eq!(t.flip(0xc0), 0xc0);
        assert!(t.is_word(b'_'));
        assert!(!t.is_word(b'-'));
        assert_eq!(t.cbits(Cbit::Digit)[6], 0xff);
        assert_eq!(t.cbits(Cbit::Word)[11], 0x87);
        let custom = Tables::from_bytes(&DEFAULT_TABLES);
        assert!(!custom.is_default());
        assert_eq!(custom, t);
    }

    #[test]
    fn copy_keeps_bytes() {
        let mut bytes = DEFAULT_TABLES;
        bytes[CTYPES_OFFSET + usize::from(b'-')] |= CTYPE_WORD;
        let custom = Tables::from_bytes(&bytes);
        let copy = custom.copy();
        assert!(!copy.is_default());
        assert_eq!(copy.bytes(), &bytes);
        assert!(copy.is_word(b'-'));
        assert!(Tables::default().copy().is_default());
    }
}
