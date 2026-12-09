//! The PCRE2 pattern language for cg-pcre2: parser, AST, IR (design 4.1), and
//! PCRE2's error codes and messages.
//!
//! - [`parse`]: the single-pass parser, into growable `Vec`s with explicit
//!   work stacks (design 6), building the [`ast`].
//! - [`ir`]: the intermediate representation lowered from the AST, the
//!   semantic contract every backend implements.
//! - [`units`]: the `CodeUnit` trait over `u8`, `u16` and `u32` (design
//!   4.9), with UTF validation and decoding in [`utf`], [`utf16`] and
//!   [`utf32`].
//! - [`room`]: `Vec` growth within reserved room, the seams the compile
//!   path and the matcher grow their vectors through.
//! - [`sort`]: the verified heap sort the compile-time sorts use.
//! - [`tables`]: the character tables block, its layout and how compiling
//!   reads it.
//! - [`codes`] and [`error_message`]: PCRE2's error codes and texts.
#![no_std]
// Ordinary builds forbid `unsafe`. Verus (`verus_keep_ghost`) only denies
// it, so that contracts for `core`, which it expands to `unsafe` items, can
// allow it; ordinary builds erase them (verus/README.md).
#![cfg_attr(not(verus_keep_ghost), forbid(unsafe_code))]
#![cfg_attr(verus_keep_ghost, deny(unsafe_code))]

extern crate alloc;

// Verus needs its prelude imported at the crate root (verus/README.md).
#[allow(unused_imports)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

pub mod ast;
mod error_tables;
pub mod ir;
pub mod parse;
mod render;
pub mod room;
pub mod sort;
pub mod subset;
pub mod tables;
pub mod units;
pub mod utf;
pub mod utf16;
pub mod utf32;
pub mod xw;

/// Error codes: PCRE2's, generated from `pcre2.h`.
pub mod codes {
    pub use crate::error_tables::codes::*;
}

verus! {

/// Code-unit width of a PCRE2 library: 8, 16 or 32 bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
pub enum Width {
    /// `libpcre2-8`
    W8,
    /// `libpcre2-16`
    W16,
    /// `libpcre2-32`
    W32,
}

impl Width {
    fn digits(self) -> &'static str {
        match self {
            Width::W8 => "8",
            Width::W16 => "16",
            Width::W32 => "32",
        }
    }
}

/// The base of the compile error numbers: text `n` of the compile table is
/// error `COMPILE_ERROR_BASE + n`.
pub const COMPILE_ERROR_BASE: i32 = 100;

/// The text of a PCRE2 error code, as `pcre2_get_error_message` returns it,
/// in up to three pieces to concatenate (only one text depends on the
/// width). `None` for a number that is not an error code (upstream returns
/// `PCRE2_ERROR_BADDATA` then).
///
/// Compile errors are `100..=220` (100 is "no error"), match and UTF errors
/// `-1..=-76`; `0..=99` are not error codes. Upstream's match table starts
/// with "no error" too, but `pcre2_get_error_message` reaches it only for a
/// negative code, so 0 is `PCRE2_ERROR_BADDATA` (testoutput2's `-error`
/// listing). `i32::MIN` is "no error" too (#2385): upstream skips `-code`
/// texts with `for (; n > 0; n--)`, and in the shipped library `-INT_MIN`
/// wraps to `INT_MIN`, so the loop does not run and the match table's
/// first text is copied.
pub fn error_message(code: i32, width: Width) -> (r: Option<[&'static str; 3]>)
    ensures
        r is Some <==> (COMPILE_ERROR_BASE <= code <= 220 || -76 <= code <= -1 || code
            == i32::MIN),
{
    let text = if code >= COMPILE_ERROR_BASE {
        let n = usize::try_from(code.checked_sub(COMPILE_ERROR_BASE)?).ok()?;
        *error_tables::COMPILE_ERROR_TEXTS.get(n)?
    } else if code < 0 {
        let n = match code.checked_neg() {
            Some(m) => usize::try_from(m).ok()?,
            None => 0,
        };
        *error_tables::MATCH_ERROR_TEXTS.get(n)?
    } else {
        return None;
    };
    Some(match split_width_mark(text) {
        Some((pre, post)) => [pre, width.digits(), post],
        None => [text, "", ""],
    })
}

/// The text before and after the first [`WIDTH_MARK`](error_tables::WIDTH_MARK)
/// in `text` (`text.split_once(WIDTH_MARK)`), or `None` if it has none.
/// The mark is one byte (U+0001), and the two pieces with it between them
/// are `text`.
fn split_width_mark(text: &'static str) -> (r: Option<(&'static str, &'static str)>)
    ensures
        r matches Some((pre, post)) ==> text.spec_bytes() == pre.spec_bytes() + seq![1u8]
            + post.spec_bytes(),
{
    broadcast use vstd::utf8::encode_utf8_valid_utf8;

    let bytes = text.as_bytes();
    let mut i: usize = 0;
    while i < bytes.len()
        invariant
            bytes@ == text.spec_bytes(),
            i <= bytes@.len(),
        decreases bytes@.len() - i,
    {
        if bytes[i] == error_tables::WIDTH_MARK as u8 {
            proof {
                // 0x01 is not a continuation byte, so a character starts
                // at `i`; it is one byte long, so another starts after it.
                vstd::utf8::encode_utf8_valid_utf8(text@);
                vstd::utf8::is_char_boundary_iff_not_is_continuation_byte(bytes@, i as int);
            }
            let (pre, rest) = text.split_at(i);
            proof {
                let rb = rest.spec_bytes();
                vstd::utf8::encode_utf8_valid_utf8(rest@);
                assert(rb =~= bytes@.subrange(i as int, bytes@.len() as int));
                assert(rb[0] == 1u8);
                reveal_with_fuel(vstd::utf8::is_char_boundary, 2);
                assert(vstd::utf8::length_of_first_scalar(rb) == 1);
                vstd::utf8::is_char_boundary_start_end_of_seq(
                    vstd::utf8::pop_first_scalar(rb),
                );
            }
            let (_mark, post) = rest.split_at(1);
            proof {
                assert(_mark.spec_bytes() =~= seq![1u8]);
                assert(text.spec_bytes() =~= pre.spec_bytes() + seq![1u8] + post.spec_bytes());
            }
            return Some((pre, post));
        }
        i += 1;
    }
    None
}

} // verus!

#[cfg(test)]
mod tests {
    extern crate alloc;
    use super::*;
    use alloc::string::String;

    fn msg(code: i32, width: Width) -> Option<String> {
        error_message(code, width).map(|p| p.concat())
    }

    #[test]
    fn known_texts() {
        assert_eq!(msg(COMPILE_ERROR_BASE, Width::W8).unwrap(), "no error");
        assert_eq!(msg(codes::ERROR_NOMATCH, Width::W8).unwrap(), "no match");
        assert_eq!(
            msg(codes::ERROR_END_BACKSLASH, Width::W8).unwrap(),
            "\\ at end of pattern"
        );
        assert_eq!(
            msg(codes::ERROR_NULL_ERROROFFSET, Width::W8).unwrap(),
            "erroroffset passed as NULL"
        );
        assert_eq!(
            msg(codes::ERROR_PARTIALSUBS, Width::W8).unwrap(),
            "replacement $' or $_ not supported with partial match"
        );
        assert_eq!(
            msg(136, Width::W16).unwrap(),
            "\\C is not allowed in a lookbehind assertion in UTF-16 mode"
        );
        assert_eq!(
            msg(149, Width::W8).unwrap(),
            "too many named subpatterns (maximum 10000)"
        );
    }

    // Negative: numbers that are not error codes have no text (including
    // 999 and -999, the retired skeleton codes, ABI-003), and the extremes
    // do not overflow.
    #[test]
    fn non_codes_have_no_text() {
        for code in [
            0,
            1,
            50,
            99,
            221,
            998,
            999,
            1000,
            -77,
            -998,
            -999,
            -1000,
            i32::MIN + 1,
            i32::MAX,
        ] {
            assert!(error_message(code, Width::W8).is_none(), "{code}");
        }
    }

    // i32::MIN is "no error", as libpcre2 10.49's shipped library answers
    // it (#2385), and does not overflow.
    #[test]
    fn int_min_is_no_error() {
        for width in [Width::W8, Width::W16, Width::W32] {
            assert_eq!(msg(i32::MIN, width).unwrap(), "no error");
        }
    }

    #[test]
    fn every_named_code_has_a_text() {
        for code in (COMPILE_ERROR_BASE..=220).chain(-76..=-1) {
            assert!(error_message(code, Width::W8).is_some(), "{code}");
        }
    }
}
