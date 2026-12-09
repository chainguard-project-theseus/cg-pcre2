//! UTF-8 validation and total decoding (design 5.3 rule 6, design 6 rule 7).
//!
//! [`validate`] is upstream's `valid_utf` for the 8-bit library: the same
//! `PCRE2_ERROR_UTF8_ERR1..21` code for each malformation and the same
//! offset (the start of the bad character), so `pcre2_compile` can check a
//! pattern and `pcre2_match` a subject with upstream's results.
//!
//! [`decode`] and [`prev_char_start`] are total: they never read outside the
//! slice and never panic, whatever the bytes are. A malformed sequence
//! decodes as [`Decoded::Invalid`] with length 1, which no pattern item
//! matches. That gives `PCRE2_MATCH_INVALID_UTF` its semantics and makes
//! `PCRE2_NO_UTF_CHECK` with invalid input defined behaviour.

use crate::codes;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{
    codepoint_width_2, codepoint_width_3, codepoint_width_4, decode_first_scalar,
    is_continuation_byte, is_leading_byte_width_2, is_leading_byte_width_4, is_scalar,
    length_of_first_scalar, pop_first_scalar, valid_first_scalar, valid_utf8,
};

mod dfa;
pub use dfa::is_valid;

verus! {

/// A UTF-8 validity error: upstream's code and the offset of the start of
/// the bad character.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Utf8Error {
    /// One of `codes::ERROR_UTF8_ERR1..=ERROR_UTF8_ERR21`.
    pub code: i32,
    /// Code-unit offset of the start of the bad character.
    pub offset: usize,
}

/// `ERR1..ERR5`: 1 to 5 bytes missing at the end.
const MISSING: [i32; 5] = [
    codes::ERROR_UTF8_ERR1,
    codes::ERROR_UTF8_ERR2,
    codes::ERROR_UTF8_ERR3,
    codes::ERROR_UTF8_ERR4,
    codes::ERROR_UTF8_ERR5,
];

/// `ERR6..ERR10`: byte 2 to 6 is not a continuation byte.
const BAD_CONTINUATION: [i32; 5] = [
    codes::ERROR_UTF8_ERR6,
    codes::ERROR_UTF8_ERR7,
    codes::ERROR_UTF8_ERR8,
    codes::ERROR_UTF8_ERR9,
    codes::ERROR_UTF8_ERR10,
];

/// Whether `b` is a continuation byte (`10xx xxxx`), upstream's
/// `NOT_FIRSTCU` for the 8-bit library.
#[inline]
pub const fn is_continuation(b: u8) -> (r: bool)
    ensures
        r <==> is_continuation_byte(b),
{
    assert(b & 0xc0 == 0x80 <==> 0x80 <= b <= 0xbf) by (bit_vector);
    b & 0xc0 == 0x80
}

/// Whether `s` is valid UTF-8 (vstd's `valid_utf8`: a sequence of
/// well-formed characters) up to `pos`, and no well-formed character starts
/// at `pos`: `pos` is the offset of the first malformation.
pub open spec fn first_error(s: Seq<u8>, pos: int) -> bool {
    &&& 0 <= pos < s.len()
    &&& valid_utf8(s.subrange(0, pos))
    &&& !char_at(s, pos)
}

/// The continuation bytes a lead byte `C0..=FD` announces (upstream's
/// `utf8_table4`): 1 to 5, counting the 5- and 6-byte forms of RFC 2279.
pub open spec fn lead_extra(c: u8) -> int {
    if c <= 0xdf {
        1
    } else if c <= 0xef {
        2
    } else if c <= 0xf7 {
        3
    } else if c <= 0xfb {
        4
    } else {
        5
    }
}

/// `ERR1..ERR5` for 1 to 5 bytes missing at the end.
pub open spec fn missing_code(n: int) -> i32 {
    if n == 1 {
        codes::ERROR_UTF8_ERR1
    } else if n == 2 {
        codes::ERROR_UTF8_ERR2
    } else if n == 3 {
        codes::ERROR_UTF8_ERR3
    } else if n == 4 {
        codes::ERROR_UTF8_ERR4
    } else {
        codes::ERROR_UTF8_ERR5
    }
}

/// Upstream's code for the malformation at the start of `r`, the bytes
/// from a position where no well-formed character starts (`valid_utf`'s
/// order of checks):
///
/// - `ERR20`: a continuation byte; `ERR21`: `FE` or `FF`;
/// - `ERR1..ERR5`: the form the lead byte announces runs 1 to 5 bytes past
///   the end;
/// - `ERR6..ERR10`: its byte 2 to 6 is not a continuation byte (the
///   first such);
/// - otherwise by the form: `ERR15` a 2-byte overlong (`C0`, `C1`);
///   `ERR16` a 3-byte overlong (`E0 80..9F`), `ERR14` a surrogate
///   (`ED A0..BF`); `ERR17` a 4-byte overlong (`F0 80..8F`), `ERR13` above
///   U+10FFFF; `ERR18` a 5-byte overlong (`F8 80..87`), `ERR11` any other
///   5-byte form; `ERR19` a 6-byte overlong (`FC 80..83`), `ERR12` any
///   other 6-byte form.
pub open spec fn utf8_error_code(r: Seq<u8>) -> i32 {
    let c = r[0];
    let extra = lead_extra(c);
    let d = r[1];
    if c < 0xc0 {
        codes::ERROR_UTF8_ERR20
    } else if c >= 0xfe {
        codes::ERROR_UTF8_ERR21
    } else if r.len() - 1 < extra {
        missing_code(extra - (r.len() - 1))
    } else if !is_continuation_byte(r[1]) {
        codes::ERROR_UTF8_ERR6
    } else if extra >= 2 && !is_continuation_byte(r[2]) {
        codes::ERROR_UTF8_ERR7
    } else if extra >= 3 && !is_continuation_byte(r[3]) {
        codes::ERROR_UTF8_ERR8
    } else if extra >= 4 && !is_continuation_byte(r[4]) {
        codes::ERROR_UTF8_ERR9
    } else if extra >= 5 && !is_continuation_byte(r[5]) {
        codes::ERROR_UTF8_ERR10
    } else if extra == 1 {
        codes::ERROR_UTF8_ERR15
    } else if extra == 2 {
        if c == 0xe0 {
            codes::ERROR_UTF8_ERR16
        } else {
            codes::ERROR_UTF8_ERR14
        }
    } else if extra == 3 {
        if c == 0xf0 && d < 0x90 {
            codes::ERROR_UTF8_ERR17
        } else {
            codes::ERROR_UTF8_ERR13
        }
    } else if extra == 4 {
        if c == 0xf8 && d < 0x88 {
            codes::ERROR_UTF8_ERR18
        } else {
            codes::ERROR_UTF8_ERR11
        }
    } else if c == 0xfc && d < 0x84 {
        codes::ERROR_UTF8_ERR19
    } else {
        codes::ERROR_UTF8_ERR12
    }
}

/// What [`validate`] and [`validate_classifying`] return: `Ok` exactly for
/// valid UTF-8, and otherwise the first malformation's offset and
/// upstream's code for it. [`lemma_first_error_unique`] shows this pins the
/// result down, so the two functions agree.
pub open spec fn validate_spec(s: Seq<u8>, r: Result<(), Utf8Error>) -> bool {
    &&& r is Ok <==> valid_utf8(s)
    &&& r matches Err(e) ==> {
        &&& first_error(s, e.offset as int)
        &&& e.code == utf8_error_code(rest(s, e.offset as int))
        &&& codes::ERROR_UTF8_ERR21 <= e.code <= codes::ERROR_UTF8_ERR1
    }
}

/// Upstream's `valid_utf` for the 8-bit library, byte at a time: the slow
/// path of [`validate`], which classifies the error.
///
/// On failure the error carries the code upstream returns and the offset of
/// the start of the bad character. Like upstream, a lead byte of a 5- or
/// 6-byte form is checked as such, so its truncation, continuation and
/// overlong errors take precedence over `ERR11`/`ERR12`; for each
/// character the continuation bytes are checked before the value.
// The loops are `loop`s with a `let`-`else` break, not `while let`s:
// Verus learns nothing from a `while let`'s exit, and a `loop`'s `ensures`
// carries what its break knows.
#[allow(clippy::while_let_loop)]
pub fn validate_classifying(bytes: &[u8]) -> (r: Result<(), Utf8Error>)
    ensures
        validate_spec(bytes@, r),
{
    let mut i = 0;
    proof {
        assert(bytes@.subrange(0, 0) =~= Seq::<u8>::empty());
    }
    loop
        invariant
            i <= bytes@.len(),
            valid_utf8(bytes@.subrange(0, i as int)),
        ensures
            i == bytes@.len(),
        decreases bytes@.len() - i,
    {
        let Some(&c) = bytes.get(i) else {
            break;
        };
        let ghost r = self::rest(bytes@, i as int);
        proof {
            assert(i < bytes@.len());
            assert(bytes@.len() == bytes.len());
            lemma_rest_index(bytes@, i as int, 0);
            assert(r.len() >= 1 && r[0] == c);
        }
        if c < 0x80 {
            proof {
                lemma_extend(bytes@, i as int);
            }
            i += 1;
            continue;
        }
        if c < 0xc0 {
            proof {
                lemma_fail(bytes@, i as int);
            }
            return Err(Utf8Error { code: codes::ERROR_UTF8_ERR20, offset: i });
        }
        if c >= 0xfe {
            proof {
                lemma_fail(bytes@, i as int);
            }
            return Err(Utf8Error { code: codes::ERROR_UTF8_ERR21, offset: i });
        }
        // Additional bytes the lead byte announces (upstream's utf8_table4).
        let extra: usize = match c {
            0xc0..=0xdf => 1,
            0xe0..=0xef => 2,
            0xf0..=0xf7 => 3,
            0xf8..=0xfb => 4,
            _ => 5,
        };
        let rest = bytes.get(i + 1..).unwrap_or_default();
        proof {
            assert(rest@ =~= r.subrange(1, r.len() as int));
        }
        let Some(tail) = rest.get(..extra) else {
            // 1 <= extra - rest.len() <= 5 here.
            let missing = extra - rest.len();
            proof {
                lemma_fail(bytes@, i as int);
            }
            return Err(Utf8Error {
                code: MISSING.get(missing - 1).copied().unwrap_or(codes::ERROR_UTF8_ERR5),
                offset: i,
            });
        };
        let mut k = 0;
        loop
            invariant
                i < bytes@.len(),
                r == self::rest(bytes@, i as int),
                valid_utf8(bytes@.subrange(0, i as int)),
                r.len() >= 1 + extra,
                r[0] == c,
                0xc0 <= c <= 0xfd,
                extra == lead_extra(c),
                k <= extra,
                tail@ == r.subrange(1, 1 + extra as int),
                forall|t: int| 1 <= t <= k ==> is_continuation_byte(#[trigger] r[t]),
            ensures
                k == extra,
            decreases extra - k,
        {
            let (Some(&b), Some(&code)) = (tail.get(k), BAD_CONTINUATION.get(k)) else {
                break;
            };
            if !is_continuation(b) {
                proof {
                    lemma_fail(bytes@, i as int);
                }
                return Err(Utf8Error { code, offset: i });
            }
            k += 1;
        }
        proof {
            assert(tail@.len() == extra);
            assert(k == extra);
        }
        let d = tail.first().copied().unwrap_or(0);
        let code = match extra {
            1 if c & 0x3e == 0 => Some(codes::ERROR_UTF8_ERR15),
            2 if c == 0xe0 && d & 0x20 == 0 => Some(codes::ERROR_UTF8_ERR16),
            2 if c == 0xed && d >= 0xa0 => Some(codes::ERROR_UTF8_ERR14),
            3 if c == 0xf0 && d & 0x30 == 0 => Some(codes::ERROR_UTF8_ERR17),
            3 if c > 0xf4 || (c == 0xf4 && d > 0x8f) => Some(codes::ERROR_UTF8_ERR13),
            4 if c == 0xf8 && d & 0x38 == 0 => Some(codes::ERROR_UTF8_ERR18),
            4 => Some(codes::ERROR_UTF8_ERR11),
            5 if c == 0xfc && d & 0x3c == 0 => Some(codes::ERROR_UTF8_ERR19),
            5 => Some(codes::ERROR_UTF8_ERR12),
            _ => None,
        };
        proof {
            lemma_form(r, extra as int);
        }
        if let Some(code) = code {
            proof {
                lemma_fail(bytes@, i as int);
            }
            return Err(Utf8Error { code, offset: i });
        }
        proof {
            lemma_extend(bytes@, i as int);
        }
        // i + 1 + extra <= bytes.len(): `tail` exists.
        i += 1 + extra;
    }
    proof {
        assert(bytes@.subrange(0, bytes@.len() as int) =~= bytes@);
    }
    Ok(())
}

/// A string has at most one first malformation, so [`validate_spec`]
/// determines the result: any two functions that meet it (as [`validate`]
/// and [`validate_classifying`] do) return the same.
pub proof fn lemma_first_error_unique(s: Seq<u8>, p: int, q: int)
    requires
        first_error(s, p),
        first_error(s, q),
    ensures
        p == q,
{
    if p < q {
        lemma_valid_prefixes(s, 0, p, q);
        lemma_scalar_prefix(s.subrange(p, q), rest(s, p));
    } else if q < p {
        lemma_valid_prefixes(s, 0, q, p);
        lemma_scalar_prefix(s.subrange(q, p), rest(s, q));
    }
}

/// Whether a well-formed character starts `a` depends only on its bytes:
/// `b`, which starts with the same bytes, starts with the same character.
proof fn lemma_scalar_prefix(a: Seq<u8>, b: Seq<u8>)
    requires
        valid_first_scalar(a),
        a.len() <= b.len(),
        forall|t: int| 0 <= t < a.len() ==> a[t] == b[t],
    ensures
        valid_first_scalar(b),
        length_of_first_scalar(b) == length_of_first_scalar(a),
{
    assert(a[0] == b[0]);
    if a.len() >= 2 {
        assert(a[1] == b[1]);
    }
    if a.len() >= 3 {
        assert(a[2] == b[2]);
    }
    if a.len() >= 4 {
        assert(a[3] == b[3]);
    }
}

/// A well-formed character is its own `n` bytes: `b`, which starts with
/// the same `n` bytes, starts with the same character (LZ1).
pub proof fn lemma_scalar_same(a: Seq<u8>, b: Seq<u8>, n: int)
    requires
        valid_first_scalar(a),
        n == length_of_first_scalar(a),
        n <= b.len(),
        forall|t: int| 0 <= t < n ==> a[t] == b[t],
    ensures
        valid_first_scalar(b),
        length_of_first_scalar(b) == n,
{
    assert(a[0] == b[0]);
    if n >= 2 {
        assert(a[1] == b[1]);
    }
    if n >= 3 {
        assert(a[2] == b[2]);
    }
    if n >= 4 {
        assert(a[3] == b[3]);
    }
}

/// Two valid strings from `i`, one ending at `p` and a longer one at `q`:
/// decoding the longer one passes through `p`, so a well-formed character
/// starts there.
proof fn lemma_valid_prefixes(s: Seq<u8>, i: int, p: int, q: int)
    requires
        0 <= i <= p < q <= s.len(),
        valid_utf8(s.subrange(i, p)),
        valid_utf8(s.subrange(i, q)),
    ensures
        valid_first_scalar(s.subrange(p, q)),
    decreases p - i,
{
    if i < p {
        let a = s.subrange(i, p);
        let b = s.subrange(i, q);
        lemma_scalar_prefix(a, b);
        let n = length_of_first_scalar(a);
        assert(pop_first_scalar(a) =~= s.subrange(i + n, p));
        assert(pop_first_scalar(b) =~= s.subrange(i + n, q));
        lemma_valid_prefixes(s, i + n, p, q);
    } else {
        assert(s.subrange(i, q) =~= s.subrange(p, q));
    }
}

/// A valid prefix extends over the well-formed character at `pos`.
pub proof fn lemma_extend(s: Seq<u8>, pos: int)
    requires
        valid_utf8(s.subrange(0, pos)),
        char_at(s, pos),
    ensures
        step(s, pos) <= s.len(),
        valid_utf8(s.subrange(0, step(s, pos))),
{
    lemma_char_shape(s, pos);
    assert(rest(s, pos) =~= s.subrange(pos, s.len() as int));
    vstd::utf8::partial_valid_utf8_extend(s, pos);
}

/// A valid prefix followed by a position where no well-formed character
/// starts is the first malformation, and the whole is not valid UTF-8.
pub proof fn lemma_fail(s: Seq<u8>, pos: int)
    requires
        0 <= pos < s.len(),
        valid_utf8(s.subrange(0, pos)),
        !char_at(s, pos),
    ensures
        first_error(s, pos),
        !valid_utf8(s),
{
    assert(!valid_utf8(s.subrange(pos, s.len() as int)));
    vstd::utf8::partial_valid_partial_invalid_utf8(s, pos);
}

/// For a lead byte `C0..=FD` whose form fits and whose continuation bytes
/// are all there, the form is a well-formed character exactly when the
/// classifying validator's checks find no error, and it is the whole form.
proof fn lemma_form(r: Seq<u8>, extra: int)
    requires
        0xc0 <= r[0] <= 0xfd,
        extra == lead_extra(r[0]),
        r.len() >= 1 + extra,
        forall|t: int| 1 <= t <= extra ==> is_continuation_byte(#[trigger] r[t]),
    ensures
        valid_first_scalar(r) <==> {
            let c = r[0];
            let d = r[1];
            if extra == 1 {
                c & 0x3e != 0
            } else if extra == 2 {
                !(c == 0xe0 && d & 0x20 == 0) && !(c == 0xed && d >= 0xa0)
            } else if extra == 3 {
                !(c == 0xf0 && d & 0x30 == 0) && !(c > 0xf4 || (c == 0xf4 && d > 0x8f))
            } else {
                false
            }
        },
        valid_first_scalar(r) ==> length_of_first_scalar(r) == 1 + extra,
        extra == 3 ==> (r[0] == 0xf0 && r[1] & 0x30 == 0 <==> r[0] == 0xf0 && r[1] < 0x90),
        extra == 4 ==> (r[0] == 0xf8 && r[1] & 0x38 == 0 <==> r[0] == 0xf8 && r[1] < 0x88),
        extra == 5 ==> (r[0] == 0xfc && r[1] & 0x3c == 0 <==> r[0] == 0xfc && r[1] < 0x84),
{
    let c = r[0];
    let d = r[1];
    assert(is_continuation_byte(d));
    if extra == 1 {
        assert(codepoint_width_2(c, d) >= 0x80 <==> c & 0x3e != 0) by (bit_vector)
            requires
                0xc0 <= c <= 0xdf,
                0x80 <= d <= 0xbf,
        ;
        assert(codepoint_width_2(c, d) <= 0x7ff) by (bit_vector)
            requires
                0xc0 <= c <= 0xdf,
        ;
    } else if extra == 2 {
        let e = r[2];
        assert(is_continuation_byte(e));
        assert(codepoint_width_3(c, d, e) >= 0x800 <==> !(c == 0xe0 && d & 0x20 == 0))
            by (bit_vector)
            requires
                0xe0 <= c <= 0xef,
                0x80 <= d <= 0xbf,
                0x80 <= e <= 0xbf,
        ;
        assert(0xd800 <= codepoint_width_3(c, d, e) <= 0xdfff <==> (c == 0xed && d >= 0xa0))
            by (bit_vector)
            requires
                0xe0 <= c <= 0xef,
                0x80 <= d <= 0xbf,
                0x80 <= e <= 0xbf,
        ;
    } else if extra == 3 {
        let e = r[2];
        let f = r[3];
        assert(is_continuation_byte(e));
        assert(is_continuation_byte(f));
        assert(0x1_0000 <= codepoint_width_4(c, d, e, f) <= 0x10_ffff <==> (!(c == 0xf0 && d
            & 0x30 == 0) && !(c > 0xf4 || (c == 0xf4 && d > 0x8f)))) by (bit_vector)
            requires
                0xf0 <= c <= 0xf7,
                0x80 <= d <= 0xbf,
                0x80 <= e <= 0xbf,
                0x80 <= f <= 0xbf,
        ;
        assert(c == 0xf0 && d & 0x30 == 0 <==> c == 0xf0 && d < 0x90) by (bit_vector)
            requires
                0x80 <= d <= 0xbf,
        ;
    } else if extra == 4 {
        assert(c == 0xf8 && d & 0x38 == 0 <==> c == 0xf8 && d < 0x88) by (bit_vector)
            requires
                0x80 <= d <= 0xbf,
        ;
    } else {
        assert(c == 0xfc && d & 0x3c == 0 <==> c == 0xfc && d < 0x84) by (bit_vector)
            requires
                0x80 <= d <= 0xbf,
        ;
    }
}

/// Checks that `bytes` is valid UTF-8 (RFC 3629: at most U+10FFFF, no
/// surrogates, no overlongs), the way upstream's `valid_utf` does.
///
/// On failure the error carries the code upstream returns and the offset of
/// the start of the bad character, exactly as [`validate_classifying`]
/// reports them.
///
/// Fast path (design 9 item 3): [`is_valid`], a table-driven DFA that
/// accepts exactly the byte strings upstream accepts, decides. Only when
/// it rejects does the error get classified: the standard library's
/// `core::str::from_utf8` (#189), which accepts the same strings, finds
/// `valid_up_to`, the end of a valid prefix and so a character boundary
/// that the classifying validator would also reach; running the
/// classifying validator from there gives upstream's code, and its offset
/// plus `valid_up_to` is upstream's offset. `tests/utf_fast.rs` checks the
/// equivalence exhaustively and differentially.
pub fn validate(bytes: &[u8]) -> (r: Result<(), Utf8Error>)
    ensures
        validate_spec(bytes@, r),
{
    if is_valid(bytes) {
        return Ok(());
    }
    let Err(e) = core::str::from_utf8(bytes) else {
        return Ok(());
    };
    let start = e.valid_up_to();
    let rest = bytes.get(start..).unwrap_or_default();
    proof {
        assert(rest@ =~= self::rest(bytes@, start as int));
        assert(bytes@ =~= bytes@.subrange(0, start as int) + rest@);
        if valid_utf8(rest@) {
            vstd::utf8::valid_utf8_concat(bytes@.subrange(0, start as int), rest@);
        }
    }
    // The classifying validator always fails on `rest` (the three accept
    // the same strings); if it did not, its verdict is the one that stands.
    validate_classifying(rest).map_err(
        |err: Utf8Error| -> (out: Utf8Error)
            requires
                first_error(rest@, err.offset as int),
            ensures
                out.code == err.code,
                out.offset == start + err.offset,
                first_error(bytes@, out.offset as int),
                self::rest(bytes@, out.offset as int) == self::rest(rest@, err.offset as int),
            {
                proof {
                    lemma_shift(bytes@, start as int, err.offset as int);
                }
                Utf8Error {
                    code: err.code,
                    // err.offset <= rest.len() == bytes.len() - start: no overflow.
                    offset: start + err.offset,
                }
            },
    )
}

/// A malformation first in the bytes from `start`, after a valid prefix,
/// is the first in the whole string, with the same bytes from it on.
proof fn lemma_shift(s: Seq<u8>, start: int, o: int)
    requires
        0 <= start <= s.len(),
        valid_utf8(s.subrange(0, start)),
        first_error(rest(s, start), o),
    ensures
        start + o < s.len(),
        first_error(s, start + o),
        rest(s, start + o) == rest(rest(s, start), o),
{
    let t = rest(s, start);
    assert(rest(s, start + o) =~= rest(t, o));
    assert(s.subrange(0, start + o) =~= s.subrange(0, start) + t.subrange(0, o));
    vstd::utf8::valid_utf8_concat(s.subrange(0, start), t.subrange(0, o));
}

/// The bytes of `s` from `pos` on, as a sequence.
pub open spec fn rest(s: Seq<u8>, pos: int) -> Seq<u8> {
    s.subrange(pos, s.len() as int)
}

/// Whether a well-formed character (vstd's `valid_first_scalar`: RFC 3629
/// UTF-8, no overlongs, no surrogates, at most U+10FFFF) starts at `pos`.
pub open spec fn char_at(s: Seq<u8>, pos: int) -> bool {
    0 <= pos < s.len() && valid_first_scalar(rest(s, pos))
}

/// Where [`decode`] goes next from `pos`: past the character there, or one
/// byte on.
pub open spec fn step(s: Seq<u8>, pos: int) -> int {
    if char_at(s, pos) {
        pos + length_of_first_scalar(rest(s, pos))
    } else {
        pos + 1
    }
}

/// Whether `pos` is strictly inside a well-formed character, which starts
/// at most 3 bytes before it.
pub open spec fn inside(s: Seq<u8>, pos: int) -> bool {
    exists|q: int| pos - 4 < q < pos && #[trigger] char_at(s, q) && pos < step(s, q)
}

/// A decode position: one that decoding forward from 0 reaches. Position 0
/// is one ([`lemma_start_is_decode_pos`]) and so is every [`step`] from one
/// ([`lemma_step_is_decode_pos`]).
pub open spec fn decode_pos(s: Seq<u8>, pos: int) -> bool {
    0 <= pos <= s.len() && !inside(s, pos)
}

// Helpers for decode's proof.

/// The data bits of a lead byte of a 2-, 3- or 4-byte form.
spec fn lead_bits(c: u8) -> u8 {
    if 0xc0 <= c <= 0xdf {
        c & 0x1f
    } else if 0xe0 <= c <= 0xef {
        c & 0x0f
    } else {
        c & 0x07
    }
}

/// The value [`decode`] has accumulated after the first `i` bytes of a
/// multi-byte form at `pos`.
spec fn prefix_value(s: Seq<u8>, pos: int, i: int) -> u32
    decreases i,
{
    if i <= 1 {
        lead_bits(s[pos]) as u32
    } else {
        ((prefix_value(s, pos, i - 1) << 6) | ((s[pos + i - 1] & 0x3f) as u32)) as u32
    }
}

/// The smallest value a `len`-byte form may encode (shorter is overlong).
spec fn min_value(len: int) -> u32 {
    if len == 2 {
        0x80
    } else if len == 3 {
        0x800
    } else {
        0x1_0000
    }
}

/// The lead byte ranges [`decode`] accepts for each length.
spec fn lead_len(c: u8) -> int {
    if 0xc2 <= c <= 0xdf {
        2
    } else if 0xe0 <= c <= 0xef {
        3
    } else if 0xf0 <= c <= 0xf4 {
        4
    } else {
        0
    }
}
/// The result of decoding one character.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Decoded {
    /// A well-formed character.
    Char(char),
    /// A byte that does not start a well-formed character: a continuation
    /// byte, `0xC0`, `0xC1`, `0xF5..=0xFF`, or the lead byte of a
    /// truncated, overlong, surrogate or above-U+10FFFF sequence. It never
    /// matches anything.
    Invalid,
}

/// Decodes the character at `pos`: the character (or [`Decoded::Invalid`])
/// and its length in bytes, which is at least 1. `None` when `pos` is at or
/// past the end.
///
/// Total: any bytes are accepted and nothing outside `bytes` is read. An
/// invalid sequence is always one byte long, so the next decode starts at
/// the following byte and every non-continuation byte is a decode position.
pub fn decode(bytes: &[u8], pos: usize) -> (r: Option<(Decoded, usize)>)
    ensures
        r is None <==> pos >= bytes@.len(),
        r matches Some((d, n)) ==> {
            &&& pos + n == step(bytes@, pos as int)
            &&& (d is Invalid <==> !char_at(bytes@, pos as int))
            &&& (d matches Decoded::Char(ch) ==> ch as u32 == decode_first_scalar(
                rest(bytes@, pos as int),
            ))
        },
{
    if pos >= bytes.len() {
        return None;
    }
    let c = bytes[pos];
    proof {
        lemma_rest_index(bytes@, pos as int, 0);
    }
    if c < 0x80 {
        proof {
            lemma_ascii(bytes@, pos as int);
        }
        return Some((Decoded::Char(char::from(c)), 1));
    }
    const INVALID: Option<(Decoded, usize)> = Some((Decoded::Invalid, 1));
    let (len, min, init): (usize, u32, u8) = match c {
        0xc2..=0xdf => (2, 0x80, c & 0x1f),
        0xe0..=0xef => (3, 0x800, c & 0x0f),
        0xf0..=0xf4 => (4, 0x1_0000, c & 0x07),
        _ => {
            proof {
                lemma_bad_lead(bytes@, pos as int);
            }
            return INVALID;
        },
    };
    if bytes.len() - pos < len {
        proof {
            lemma_truncated(bytes@, pos as int, len as int);
        }
        return INVALID;
    }
    let tail = &bytes[pos + 1..pos + len];
    let mut v = u32::from(init);
    for &b in it: tail
        invariant
            2 <= len <= 4,
            pos + len <= bytes@.len(),
            tail@ == bytes@.subrange(pos + 1, pos + len),
            c == bytes@[pos as int],
            v == prefix_value(bytes@, pos as int, 1 + it.index()),
            forall|t: int| pos < t < pos + 1 + it.index() ==> is_continuation_byte(#[trigger] bytes@[t]),
            init == lead_bits(c),
            len == lead_len(c),
            min == min_value(len as int),
    {
        if !is_continuation(b) {
            proof {
                lemma_bad_continuation(bytes@, pos as int, len as int, 1 + it.index());
            }
            return INVALID;
        }
        v = (v << 6) | u32::from(b & 0x3f);
    }
    proof {
        lemma_value(bytes@, pos as int, len as int);
    }
    if v < min {
        return INVALID;
    }
    // from_u32 rejects surrogates and values above U+10FFFF.
    match char::from_u32(v) {
        Some(ch) => Some((Decoded::Char(ch), len)),
        None => INVALID,
    }
}


/// The code point the three-byte surrogate form at `pos` encodes
/// ([`surrogate_at`]; VS2).
pub open spec fn surrogate_value8(s: Seq<u8>, pos: int) -> u32 {
    0xd000 | (((s[pos + 1] & 0x3f) as u32) << 6) | ((s[pos + 2] & 0x3f) as u32)
}

/// `s` moved back from `s` over continuation bytes, down to `floor`
/// ([`prev_char_start`]'s loop; VS2).
pub open spec fn scan_back8(b: Seq<u8>, s: int, floor: int) -> int
    decreases s,
{
    if s > floor && 0 < s < b.len() && is_continuation_byte(b[s]) {
        scan_back8(b, s - 1, floor)
    } else {
        s
    }
}

/// [`prev_char_start`]'s result for `0 < pos <= b.len()` (VS2): the
/// nearest byte at most four back that starts a character ending at `pos`,
/// or `pos - 1`.
pub open spec fn prev_start8(b: Seq<u8>, pos: int) -> int {
    let prev = pos - 1;
    let floor = if pos >= 4 {
        pos - 4
    } else {
        0
    };
    let s = scan_back8(b, prev, floor);
    if !(0 <= s < b.len() && is_continuation_byte(b[s])) && char_at(b, s) && step(b, s) == pos {
        s
    } else {
        prev
    }
}

/// [`scan_back8`] in a prefix that keeps `s` is the same (VS2).
pub proof fn lemma_scan_back8_prefix(b: Seq<u8>, m: int, s: int, floor: int)
    requires
        s < m <= b.len(),
    ensures
        scan_back8(b.subrange(0, m), s, floor) == scan_back8(b, s, floor),
    decreases s,
{
    if s > floor && 0 < s {
        lemma_scan_back8_prefix(b, m, s - 1, floor);
    }
}

/// A character that ends by `m` is the same in the prefix of `m` bytes
/// (VS2).
pub proof fn lemma_char_prefix8(b: Seq<u8>, m: int, s: int)
    requires
        0 <= s < m <= b.len(),
    ensures
        char_at(b, s) && step(b, s) <= m ==> char_at(b.subrange(0, m), s) && step(b.subrange(0, m), s)
            == step(b, s),
        char_at(b.subrange(0, m), s) ==> char_at(b, s) && step(b, s) == step(b.subrange(0, m), s),
{
    let p = b.subrange(0, m);
    if char_at(b, s) && step(b, s) <= m {
        lemma_char_shape(b, s);
        let n = step(b, s) - s;
        assert forall|j: int| 0 <= j < n implies rest(b, s)[j] == rest(p, s)[j] by {
            assert(rest(b, s)[j] == b[s + j]);
            assert(rest(p, s)[j] == p[s + j]);
        }
        lemma_scalar_same(rest(b, s), rest(p, s), n);
    }
    if char_at(p, s) {
        lemma_char_shape(p, s);
        let n = step(p, s) - s;
        assert forall|j: int| 0 <= j < n implies rest(p, s)[j] == rest(b, s)[j] by {
            assert(rest(b, s)[j] == b[s + j]);
            assert(rest(p, s)[j] == p[s + j]);
        }
        lemma_scalar_same(rest(p, s), rest(b, s), n);
    }
}

/// [`prev_start8`] in a prefix that keeps `pos` is the same (VS2).
pub proof fn lemma_prev_start8_prefix(b: Seq<u8>, m: int, pos: int)
    requires
        0 < pos <= m <= b.len(),
    ensures
        prev_start8(b.subrange(0, m), pos) == prev_start8(b, pos),
{
    let prev = pos - 1;
    let floor = if pos >= 4 {
        pos - 4
    } else {
        0
    };
    lemma_scan_back8_prefix(b, m, prev, floor);
    let s = scan_back8(b, prev, floor);
    lemma_scan_back8_range(b, prev, floor);
    if 0 <= s {
        lemma_char_prefix8(b, m, s);
    }
}

/// [`scan_back8`] stays between the floor (or 0) and where it starts (VS2).
pub proof fn lemma_scan_back8_range(b: Seq<u8>, s: int, floor: int)
    requires
        0 <= floor <= s,
    ensures
        floor <= scan_back8(b, s, floor) <= s,
    decreases s,
{
    if s > floor && 0 < s < b.len() && is_continuation_byte(b[s]) {
        lemma_scan_back8_range(b, s - 1, floor);
    }
}

/// The surrogate code point encoded at `pos` in the three-byte
/// `ED A0..BF 80..BF` form, which [`decode`] rejects. A checked subject
/// never has one, but with `PCRE2_NO_UTF_CHECK` upstream's matchers read
/// it as its code point (so `\x{d800}` under
/// `PCRE2_EXTRA_ALLOW_SURROGATE_ESCAPES`, or `\p{Cs}`, matches it), and
/// cg-pcre2's matchers do too.
pub fn surrogate_at(bytes: &[u8], pos: usize) -> (r: Option<u32>)
    ensures
        r is Some <==> (pos + 3 <= bytes@.len() && bytes@[pos as int] == 0xed && 0xa0
            <= bytes@[pos + 1] <= 0xbf && 0x80 <= bytes@[pos + 2] <= 0xbf),
        r matches Some(v) ==> 0xd800 <= v <= 0xdfff,
        r matches Some(v) ==> v == surrogate_value8(bytes@, pos as int),
{
    let rest = bytes.get(pos..)?;
    match (rest.first(), rest.get(1), rest.get(2)) {
        (Some(&0xed), Some(&b1 @ 0xa0..=0xbf), Some(&b2 @ 0x80..=0xbf)) => {
            assert(0xd800 <= 0xd000 | (((b1 & 0x3f) as u32) << 6) | ((b2 & 0x3f) as u32)
                <= 0xdfff) by (bit_vector)
                requires
                    0xa0 <= b1 <= 0xbf,
            ;
            Some(0xd000 | (u32::from(b1 & 0x3f) << 6) | u32::from(b2 & 0x3f))
        },
        _ => None,
    }
}

/// The start of the character that ends at `pos`, for stepping backward.
/// `None` when `pos` is 0 or past the end.
///
/// It is the inverse of [`decode`]: if `pos` is a position reached by
/// decoding forward from 0, the result is the previous such position, on
/// valid and invalid text alike. Only the 4 bytes before `pos` are looked
/// at.
pub fn prev_char_start(bytes: &[u8], pos: usize) -> (r: Option<usize>)
    ensures
        r is None <==> (pos == 0 || pos > bytes@.len()),
        r matches Some(p) ==> p < pos && pos - p <= 4,
        forall|q: int|
            #![trigger step(bytes@, q)]
            decode_pos(bytes@, q) && q < bytes@.len() && step(bytes@, q) == pos ==> r == Some(
                q as usize,
            ),
        r matches Some(p) ==> p == prev_start8(bytes@, pos as int),
{
    if pos == 0 || pos > bytes.len() {
        return None;
    }
    let prev = pos - 1;
    let floor = pos.saturating_sub(4);
    // The nearest non-continuation byte in [floor, prev], if any.
    let mut s = prev;
    while s > floor && cont_at(bytes, s)
        invariant
            floor <= s <= prev < pos <= bytes@.len(),
            floor == if pos >= 4 {
                pos - 4
            } else {
                0
            },
            forall|t: int| s < t <= prev ==> is_continuation_byte(#[trigger] bytes@[t]),
            scan_back8(bytes@, s as int, floor as int) == scan_back8(bytes@, prev as int, floor as int),
        decreases s,
    {
        s -= 1;
    }
    if !cont_at(bytes, s) {
        match decode(bytes, s) {
            Some((Decoded::Char(_), len)) if s + len == pos => {
                proof {
                    lemma_prev_found(bytes@, pos as int, s as int);
                }
                return Some(s);
            },
            _ => {},
        }
    }
    proof {
        lemma_prev_byte(bytes@, pos as int, s as int);
    }
    Some(prev)
}

/// Whether the byte at `i` is a continuation byte; `false` past the end.
#[inline]
fn cont_at(bytes: &[u8], i: usize) -> (r: bool)
    ensures
        r <==> (i < bytes@.len() && is_continuation_byte(bytes@[i as int])),
{
    match bytes.get(i) {
        Some(&b) => is_continuation(b),
        None => false,
    }
}

/// Whether `pos` is at a character boundary: the end of `bytes`, or a byte
/// that is not a continuation byte. `false` past the end.
///
/// `pcre2_match` returns `PCRE2_ERROR_BADUTFOFFSET` for a nonzero start
/// offset that is not a boundary (`ERR20` for offset 0).
pub fn is_char_boundary(bytes: &[u8], pos: usize) -> (r: bool)
    ensures
        r <==> (pos == bytes@.len() || (pos < bytes@.len() && !is_continuation_byte(
            bytes@[pos as int],
        ))),
{
    match bytes.get(pos) {
        Some(&b) => !is_continuation(b),
        None => pos == bytes.len(),
    }
}

/// The UTF-8 decode walk from `i` (LZ1): where it first meets a position
/// where no well-formed character starts, or the end.
pub open spec fn bad_from8(s: Seq<u8>, i: int) -> int
    decreases s.len() - i,
{
    if 0 <= i < s.len() && char_at(s, i) && i < step(s, i) <= s.len() {
        bad_from8(s, step(s, i))
    } else if 0 <= i < s.len() {
        i
    } else {
        s.len() as int
    }
}

/// `p` moved back over continuation bytes, stopping at 0
/// ([`back_chars`]'s inner loop).
pub open spec fn skip_back8(s: Seq<u8>, p: int) -> int
    decreases p,
{
    if 0 < p < s.len() && is_continuation_byte(s[p]) {
        skip_back8(s, p - 1)
    } else {
        p
    }
}

/// `n` characters back from `p` by upstream's rule ([`back_chars`]).
pub open spec fn back_n8(s: Seq<u8>, p: int, n: int) -> int
    decreases n,
{
    if n <= 0 || p <= 0 {
        p
    } else {
        back_n8(s, skip_back8(s, p - 1), n - 1)
    }
}

/// [`back_chars`]'s result.
pub open spec fn back_chars_spec8(s: Seq<u8>, pos: int, n: int) -> int {
    back_n8(
        s,
        if pos < s.len() {
            pos
        } else {
            s.len() as int
        },
        n,
    )
}

/// [`back_chars_spec8`] stays between 0 and the start (LZ1).
pub proof fn lemma_back_chars8(s: Seq<u8>, p: int, n: int)
    requires
        0 <= p,
    ensures
        0 <= back_n8(s, p, n) <= p,
    decreases n,
{
    if n > 0 && p > 0 {
        lemma_skip_back8(s, p - 1);
        lemma_back_chars8(s, skip_back8(s, p - 1), n - 1);
    }
}

/// [`skip_back8`] stays between 0 and where it starts.
pub proof fn lemma_skip_back8(s: Seq<u8>, p: int)
    requires
        0 <= p,
    ensures
        0 <= skip_back8(s, p) <= p,
    decreases p,
{
    if 0 < p < s.len() && is_continuation_byte(s[p]) {
        lemma_skip_back8(s, p - 1);
    }
}

/// Moves back `n` characters from `pos` the way upstream's `pcre2_match`
/// does before checking a subject (`max_lookbehind` characters before the
/// start offset): each step goes back one byte and then over continuation
/// bytes, stopping at 0. `pos` past the end counts as the end.
///
/// On valid text this is `n` steps of [`prev_char_start`]. On invalid text
/// it gives the start upstream checks from, so a UTF error offset in the
/// lookbehind region matches upstream's.
pub fn back_chars(bytes: &[u8], pos: usize, n: usize) -> (r: usize)
    ensures
        r <= pos,
        r <= bytes@.len(),
        r == back_chars_spec8(bytes@, pos as int, n as int),
{
    let mut p = pos.min(bytes.len());
    for _i in 0..n
        invariant
            p <= pos,
            p <= bytes@.len(),
            back_n8(bytes@, p as int, n - _i) == back_chars_spec8(
                bytes@,
                pos as int,
                n as int,
            ),
        ensures
            p == back_chars_spec8(bytes@, pos as int, n as int),
    {
        if p == 0 {
            break;
        }
        p -= 1;
        let ghost q = p;
        while p > 0 && cont_at(bytes, p)
            invariant
                p < bytes@.len(),
                p <= pos,
                skip_back8(bytes@, p as int) == skip_back8(bytes@, q as int),
            decreases p,
        {
            p -= 1;
        }
    }
    p
}
// Lemmas: decode positions and stepping back.

/// A character at `q` is a non-continuation lead byte followed by its
/// continuation bytes, 1 to 4 bytes in all.
pub proof fn lemma_char_shape(s: Seq<u8>, q: int)
    requires
        char_at(s, q),
    ensures
        q < step(s, q) <= q + 4,
        step(s, q) <= s.len(),
        !is_continuation_byte(s[q]),
        forall|t: int| q < t < step(s, q) ==> is_continuation_byte(#[trigger] s[t]),
{
    let r = rest(s, q);
    lemma_rest_index(s, q, 0);
    if r.len() >= 2 {
        lemma_rest_index(s, q, 1);
    }
    if r.len() >= 3 {
        lemma_rest_index(s, q, 2);
    }
    if r.len() >= 4 {
        lemma_rest_index(s, q, 3);
    }
    assert forall|t: int| q < t < step(s, q) implies is_continuation_byte(#[trigger] s[t]) by {
        lemma_rest_index(s, q, t - q);
    }
}

/// Position 0 is a decode position.
pub proof fn lemma_start_is_decode_pos(s: Seq<u8>)
    ensures
        decode_pos(s, 0),
{
}

/// A [`step`] from a decode position is a decode position, so every
/// position decoding forward from 0 reaches is one.
pub proof fn lemma_step_is_decode_pos(s: Seq<u8>, p: int)
    requires
        decode_pos(s, p),
        p < s.len(),
    ensures
        decode_pos(s, step(s, p)),
{
    let p2 = step(s, p);
    if char_at(s, p) {
        lemma_char_shape(s, p);
    }
    if inside(s, p2) {
        let q = choose|q: int| p2 - 4 < q < p2 && #[trigger] char_at(s, q) && p2 < step(s, q);
        lemma_char_shape(s, q);
        if q > p {
            // q would be a continuation byte inside the character at p.
            assert(char_at(s, p));
            assert(is_continuation_byte(s[q]));
        } else if q < p {
            // p would be inside the character at q.
            assert(inside(s, p));
        }
    }
}

/// When the scan stops at a character ending exactly at `pos`, that start
/// is the only decode position stepping to `pos`.
proof fn lemma_prev_found(s: Seq<u8>, pos: int, start: int)
    requires
        char_at(s, start),
        step(s, start) == pos,
    ensures
        forall|q: int|
            #![trigger step(s, q)]
            decode_pos(s, q) && q < s.len() && step(s, q) == pos ==> q == start,
{
    lemma_char_shape(s, start);
    assert forall|q: int|
        #![trigger step(s, q)]
        decode_pos(s, q) && q < s.len() && step(s, q) == pos implies q == start by {
        if char_at(s, q) {
            lemma_char_shape(s, q);
            if q < start {
                assert(is_continuation_byte(s[start]));
            } else if q > start {
                assert(is_continuation_byte(s[q]));
            }
        } else {
            // q == pos - 1, inside the character at start unless it is start.
            if q != start {
                assert(inside(s, q));
            }
        }
    }
}

/// When the scan finds no character ending at `pos`, the decode position
/// stepping to `pos` is `pos - 1`.
proof fn lemma_prev_byte(s: Seq<u8>, pos: int, start: int)
    requires
        0 < pos <= s.len(),
        pos - 4 <= start < pos,
        0 <= start,
        forall|t: int| start < t < pos ==> is_continuation_byte(#[trigger] s[t]),
        start > 0 && start > pos - 4 ==> !is_continuation_byte(s[start]),
        !is_continuation_byte(s[start]) ==> !(char_at(s, start) && step(s, start) == pos),
    ensures
        forall|q: int|
            #![trigger step(s, q)]
            decode_pos(s, q) && q < s.len() && step(s, q) == pos ==> q == pos - 1,
{
    assert forall|q: int|
        #![trigger step(s, q)]
        decode_pos(s, q) && q < s.len() && step(s, q) == pos implies q == pos - 1 by {
        if char_at(s, q) {
            lemma_char_shape(s, q);
            if q < pos - 1 {
                assert(!is_continuation_byte(s[q]));
                assert(q >= start);
            }
        }
    }
}

// Lemmas: decode against vstd's definition of UTF-8.

/// `rest(s, pos)` is the bytes from `pos` on.
pub(crate) proof fn lemma_rest_index(s: Seq<u8>, pos: int, j: int)
    requires
        0 <= pos,
        0 <= j,
        pos + j < s.len(),
    ensures
        rest(s, pos).len() == s.len() - pos,
        rest(s, pos)[j] == s[pos + j],
{
}

/// A byte that is neither ASCII nor a lead byte [`decode`] accepts starts
/// no character: a continuation byte, an overlong 2-byte lead (C0, C1) or
/// a lead above U+10FFFF (F5 to FF).
proof fn lemma_bad_lead(s: Seq<u8>, pos: int)
    requires
        0 <= pos < s.len(),
        s[pos] >= 0x80,
        lead_len(s[pos]) == 0,
    ensures
        !char_at(s, pos),
{
    let r = rest(s, pos);
    lemma_rest_index(s, pos, 0);
    let c = s[pos];
    if r.len() >= 2 && is_leading_byte_width_2(c) && is_continuation_byte(r[1]) {
        let d = r[1];
        assert((((c & 0x1f) as u32) << 6) | ((d & 0x3f) as u32) < 0x80) by (bit_vector)
            requires
                0xc0 <= c <= 0xc1,
        ;
    }
    if r.len() >= 4 && is_leading_byte_width_4(c) && is_continuation_byte(r[1])
        && is_continuation_byte(r[2]) && is_continuation_byte(r[3]) {
        let (b1, b2, b3) = (r[1], r[2], r[3]);
        assert((((c & 0x07) as u32) << 18) | (((b1 & 0x3f) as u32) << 12) | (((b2 & 0x3f) as u32)
            << 6) | ((b3 & 0x3f) as u32) > 0x10ffff) by (bit_vector)
            requires
                0xf5 <= c <= 0xf7,
        ;
    }
}

/// A lead byte whose form runs past the end starts no character.
proof fn lemma_truncated(s: Seq<u8>, pos: int, len: int)
    requires
        0 <= pos < s.len(),
        len == lead_len(s[pos]),
        len > 0,
        s.len() - pos < len,
    ensures
        !char_at(s, pos),
{
    lemma_rest_index(s, pos, 0);
}

/// A form whose `i`th byte is not a continuation byte is no character.
proof fn lemma_bad_continuation(s: Seq<u8>, pos: int, len: int, i: int)
    requires
        0 <= pos,
        pos + len <= s.len(),
        len == lead_len(s[pos]),
        1 <= i < len,
        !is_continuation_byte(s[pos + i]),
    ensures
        !char_at(s, pos),
{
    lemma_rest_index(s, pos, 0);
    lemma_rest_index(s, pos, i);
}

/// The value [`decode`] accumulates over a whole form is the code point
/// vstd decodes, and the form is a character exactly when that value is
/// at least the form's minimum and a scalar.
proof fn lemma_value(s: Seq<u8>, pos: int, len: int)
    requires
        0 <= pos,
        pos < s.len(),
        pos + len <= s.len(),
        len == lead_len(s[pos]),
        len > 0,
        forall|t: int| pos < t < pos + len ==> is_continuation_byte(#[trigger] s[t]),
    ensures
        char_at(s, pos) <==> (prefix_value(s, pos, len) >= min_value(len) && is_scalar(
            prefix_value(s, pos, len),
        )),
        char_at(s, pos) ==> decode_first_scalar(rest(s, pos)) == prefix_value(s, pos, len)
            && length_of_first_scalar(rest(s, pos)) == len,
{
    let r = rest(s, pos);
    lemma_rest_index(s, pos, 0);
    lemma_rest_index(s, pos, 1);
    let c = s[pos];
    let b1 = s[pos + 1];
    assert(prefix_value(s, pos, 1) == lead_bits(c) as u32);
    if len == 2 {
        assert(prefix_value(s, pos, 2) == codepoint_width_2(c, b1));
        assert(codepoint_width_2(c, b1) <= 0x7ff) by (bit_vector)
            requires
                0xc2 <= c <= 0xdf,
        ;
        assert(codepoint_width_2(c, b1) >= 0x80) by (bit_vector)
            requires
                0xc2 <= c <= 0xdf,
        ;
    } else if len == 3 {
        lemma_rest_index(s, pos, 2);
        let b2 = s[pos + 2];
        assert(prefix_value(s, pos, 2) == ((((c & 0x0f) as u32) << 6) | ((b1 & 0x3f) as u32)));
        assert(prefix_value(s, pos, 3) == codepoint_width_3(c, b1, b2)) by {
            let p2 = prefix_value(s, pos, 2);
            assert((((((c & 0x0f) as u32) << 6) | ((b1 & 0x3f) as u32)) << 6) | ((b2 & 0x3f)
                as u32) == (((c & 0x0f) as u32) << 12) | (((b1 & 0x3f) as u32) << 6) | ((b2
                & 0x3f) as u32)) by (bit_vector);
        }
        assert(codepoint_width_3(c, b1, b2) <= 0xffff) by (bit_vector)
            requires
                0xe0 <= c <= 0xef,
        ;
    } else {
        lemma_rest_index(s, pos, 2);
        lemma_rest_index(s, pos, 3);
        let b2 = s[pos + 2];
        let b3 = s[pos + 3];
        assert(prefix_value(s, pos, 2) == ((((c & 0x07) as u32) << 6) | ((b1 & 0x3f) as u32)));
        assert(prefix_value(s, pos, 3) == (((((c & 0x07) as u32) << 6) | ((b1 & 0x3f) as u32))
            << 6) | ((b2 & 0x3f) as u32));
        assert(prefix_value(s, pos, 4) == codepoint_width_4(c, b1, b2, b3)) by {
            assert((((((((c & 0x07) as u32) << 6) | ((b1 & 0x3f) as u32)) << 6) | ((b2 & 0x3f)
                as u32)) << 6) | ((b3 & 0x3f) as u32) == (((c & 0x07) as u32) << 18) | (((b1
                & 0x3f) as u32) << 12) | (((b2 & 0x3f) as u32) << 6) | ((b3 & 0x3f) as u32))
                by (bit_vector);
        }
    }
}


/// An ASCII byte is a one-byte character whose value is the byte.
pub proof fn lemma_ascii(s: Seq<u8>, pos: int)
    requires
        0 <= pos < s.len(),
        s[pos] < 0x80,
    ensures
        char_at(s, pos),
        step(s, pos) == pos + 1,
        decode_first_scalar(rest(s, pos)) == s[pos] as u32,
{
    lemma_rest_index(s, pos, 0);
    let c = s[pos];
    assert((c & 0x7f) as u32 == c as u32) by (bit_vector)
        requires
            c < 0x80,
    ;
}

} // verus!
