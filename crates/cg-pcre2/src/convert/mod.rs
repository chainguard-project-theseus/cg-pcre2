//! `pcre2_pattern_convert`: globs and POSIX basic and extended patterns to
//! PCRE2 syntax (design 4.5, upstream's `pcre2_convert.c`).
//!
//! The converter reads the pattern as code units widened to `u32` and
//! writes `u32` units, so one converter serves every library width; the C
//! layer widens the caller's pattern and narrows the result. Conversion is
//! cold, so the copies cost nothing that matters.
//!
//! [`check_options`] is upstream's option check, which the C layer runs
//! before it measures the pattern; [`convert`] repeats it, checks UTF and
//! dispatches. Output goes into a growable `Vec` (design 6), bounded by the
//! caller's buffer when there is one, so a short buffer fails with
//! `PCRE2_ERROR_NOMEMORY` at the unit upstream fails at, with the units
//! upstream would have written so far left in the `Vec`. Glob conversion
//! stores what fits and reports a short buffer at the end, as upstream's
//! does (`glob`).

use cg_pcre2_syntax::units::UtfError;
use cg_pcre2_syntax::{Width, codes, utf, utf32};
use vstd::prelude::*;

mod glob;
mod posix;

verus! {

/// `PCRE2_CONVERT_UTF`
pub const UTF: u32 = 0x0000_0001;
/// `PCRE2_CONVERT_NO_UTF_CHECK`
pub const NO_UTF_CHECK: u32 = 0x0000_0002;
/// `PCRE2_CONVERT_POSIX_BASIC`
pub const POSIX_BASIC: u32 = 0x0000_0004;
/// `PCRE2_CONVERT_POSIX_EXTENDED`
pub const POSIX_EXTENDED: u32 = 0x0000_0008;
/// `PCRE2_CONVERT_GLOB`
pub const GLOB: u32 = 0x0000_0010;
/// `PCRE2_CONVERT_GLOB_NO_WILD_SEPARATOR` (includes `GLOB`)
pub const GLOB_NO_WILD_SEPARATOR: u32 = 0x0000_0030;
/// `PCRE2_CONVERT_GLOB_NO_STARSTAR` (includes `GLOB`)
pub const GLOB_NO_STARSTAR: u32 = 0x0000_0050;

/// Upstream's `TYPE_OPTIONS`.
const TYPE_OPTIONS: u32 = GLOB | POSIX_BASIC | POSIX_EXTENDED;
/// Upstream's `ALL_OPTIONS`.
const ALL_OPTIONS: u32 =
    UTF | NO_UTF_CHECK | GLOB_NO_WILD_SEPARATOR | GLOB_NO_STARSTAR | TYPE_OPTIONS;

/// A failed conversion: upstream's error code (positive compile codes and
/// negative match codes both occur) and the offset it reports in
/// `*blength`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConvertError {
    /// The PCRE2 error code.
    pub code: i32,
    /// Code-unit offset into the pattern.
    pub offset: usize,
}

impl ConvertError {
    /// An error reported at offset 0, as upstream reports option, context
    /// and allocation failures.
    pub const fn at_start(code: i32) -> (r: Self)
        ensures
            r == (ConvertError { code, offset: 0 }),
    {
        ConvertError { code, offset: 0 }
    }
}

/// The conversion an option word asks for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// `PCRE2_CONVERT_GLOB` (with or without its glob options).
    Glob,
    /// `PCRE2_CONVERT_POSIX_BASIC`
    PosixBasic,
    /// `PCRE2_CONVERT_POSIX_EXTENDED`
    PosixExtended,
}

/// The convert context's settings (upstream's `pcre2_convert_context`
/// without its allocator). Only glob conversion reads them; the C setters
/// allow `/`, `\` or `.` as the separator and 0 or ASCII punctuation as
/// the escape.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Settings {
    /// `pcre2_set_glob_separator`
    pub glob_separator: u32,
    /// `pcre2_set_glob_escape` (0 for none)
    pub glob_escape: u32,
}

impl Default for Settings {
    /// Upstream's `default_convert_context` (not Windows): `/` and `\`.
    fn default() -> Self {
        Settings {
            glob_separator: u32::from(b'/'),
            glob_escape: u32::from(b'\\'),
        }
    }
}

/// The kind an option word names, if it is well formed.
pub closed spec fn spec_kind(options: u32) -> Option<Kind> {
    if options & !ALL_OPTIONS != 0 {
        None
    } else if options & TYPE_OPTIONS == GLOB {
        Some(Kind::Glob)
    } else if options & TYPE_OPTIONS == POSIX_BASIC {
        Some(Kind::PosixBasic)
    } else if options & TYPE_OPTIONS == POSIX_EXTENDED {
        Some(Kind::PosixExtended)
    } else {
        None
    }
}

/// Upstream's option check: no undefined bit, and exactly one of
/// `PCRE2_CONVERT_GLOB`, `_POSIX_BASIC` and `_POSIX_EXTENDED`. Otherwise
/// `PCRE2_ERROR_BADOPTION` at offset 0.
pub fn check_options(options: u32) -> (r: Result<Kind, ConvertError>)
    ensures
        r matches Ok(k) ==> spec_kind(options) == Some(k),
        r is Err ==> spec_kind(options) is None,
        r matches Err(e) ==> e == (ConvertError { code: codes::ERROR_BADOPTION, offset: 0 }),
{
    match (options & !ALL_OPTIONS, options & TYPE_OPTIONS) {
        (0, GLOB) => Ok(Kind::Glob),
        (0, POSIX_BASIC) => Ok(Kind::PosixBasic),
        (0, POSIX_EXTENDED) => Ok(Kind::PosixExtended),
        _ => Err(ConvertError::at_start(codes::ERROR_BADOPTION)),
    }
}

/// Converts `pattern` (code units of a `width` library, widened) as
/// `options` asks, appending the converted pattern, without its
/// terminating zero, to `out`.
///
/// `limit` is the room in a caller's buffer, in units, not counting the
/// terminating zero (`*blength - 1`, or 0); `None` means no bound (the
/// length query and the allocating mode). Past it the conversion fails
/// with `PCRE2_ERROR_NOMEMORY`, and `out` keeps what upstream would have
/// written into the buffer by then, as it does after any other error.
///
/// Checks run in upstream's order: options, then (with
/// `PCRE2_CONVERT_UTF` and without `PCRE2_CONVERT_NO_UTF_CHECK`) the
/// pattern's UTF validity, with upstream's code and the offset of the bad
/// character. Without the check, invalid UTF is still converted safely:
/// a character never extends past the end of the pattern.
pub fn convert(
    pattern: &[u32],
    options: u32,
    width: Width,
    settings: &Settings,
    limit: Option<usize>,
    out: &mut Vec<u32>,
) -> Result<(), ConvertError> {
    let kind = check_options(options)?;
    let utf = options & UTF != 0;
    if utf && options & NO_UTF_CHECK == 0 {
        check_utf(pattern, width)?;
    }
    let mut writer = Writer { out, limit };
    match kind {
        Kind::Glob => glob::convert(pattern, options, utf, width, settings, &mut writer),
        Kind::PosixBasic | Kind::PosixExtended => {
            let extended = kind == Kind::PosixExtended;
            // Upstream sets the error offset to the end of the pattern
            // before converting, so every POSIX error reports it.
            posix::convert(pattern, extended, utf, width, &mut writer).map_err(
                |code: i32| -> (e: ConvertError)
                    ensures
                        e == (ConvertError { code, offset: pattern@.len() as usize }),
                    {
                        ConvertError { code, offset: pattern.len() }
                    },
            )
        },
    }
}

/// A UTF validity error as a `ConvertError`: the same code and offset.
fn utf_error(e: UtfError) -> (r: ConvertError)
    ensures
        r == (ConvertError { code: e.code, offset: e.offset }),
{
    ConvertError {
        code: e.code,
        offset: e.offset,
    }
}

/// Upstream's `valid_utf` for the library width: `cg_pcre2_syntax`'s
/// validators (T1c for UTF-8, `utf32::validate` for UTF-32), except for
/// UTF-16, whose check here differs (`check_utf16`).
fn check_utf(pattern: &[u32], width: Width) -> Result<(), ConvertError> {
    match width {
        Width::W8 => {
            let mut bytes = Vec::new();
            crate::vm::verify::vec_try_reserve_exact(&mut bytes, pattern.len()).map_err(
                |_| -> (e: ConvertError)
                    ensures
                        e == (ConvertError { code: codes::ERROR_NOMEMORY, offset: 0 }),
                    { ConvertError::at_start(codes::ERROR_NOMEMORY) },
            )?;
            // A unit above 0xff cannot come from an 8-bit pattern; 0xff is
            // invalid UTF-8 just as it is (a `bytes.extend(..map(..))`).
            let mut i = 0;
            while i < pattern.len()
                invariant
                    i <= pattern@.len(),
                    bytes@.len() == i,
                    crate::budget::spec_capacity(&bytes) >= pattern@.len(),
                decreases pattern@.len() - i,
            {
                crate::budget::push_within(&mut bytes, u8::try_from(pattern[i]).unwrap_or(0xff));
                i += 1;
            }
            match utf::validate(&bytes) {
                Ok(()) => Ok(()),
                Err(e) => Err(utf_error(UtfError::from(e))),
            }
        },
        Width::W16 => check_utf16(pattern),
        Width::W32 => match utf32::validate(pattern) {
            Ok(()) => Ok(()),
            Err(e) => Err(utf_error(e)),
        },
    }
}

/// Upstream's `valid_utf` for the 16-bit library: a lead surrogate at the
/// end (`ERR1`), a lead surrogate not followed by a trail one (`ERR2`), or
/// a lone trail surrogate (`ERR3`), at the offset of the lead or lone unit.
fn check_utf16(pattern: &[u32]) -> (r: Result<(), ConvertError>)
    ensures
        r matches Err(e) ==> e.offset < pattern@.len() && pattern@[e.offset as int] & 0xf800
            == 0xd800,
{
    let mut i = 0;
    while let Some(&c) = pattern.get(i)
        invariant
            i <= pattern.len(),
        decreases pattern@.len() - i,
    {
        // `move`: Verus loses track of a local a closure borrows; `i` does not
        // change before `fail` runs.
        let fail = move |code: i32| -> (r: Result<(), ConvertError>)
            ensures
                r == Err::<(), ConvertError>(ConvertError { code, offset: i }),
            { Err(ConvertError { code, offset: i }) };
        if c & 0xf800 != 0xd800 {
            i += 1;
            continue;
        }
        if c >= 0xdc00 {
            return fail(codes::ERROR_UTF16_ERR3);
        }
        match pattern.get(i + 1) {
            None => return fail(codes::ERROR_UTF16_ERR1),
            Some(&d) if d & 0xfc00 != 0xdc00 => return fail(codes::ERROR_UTF16_ERR2),
            Some(_) => i += 2,
        }
    }
    Ok(())
}

/// A `&[u32]` has at most `isize::MAX / 4` units: its size, `len * 4`
/// bytes (vstd's `layout_of_slices`), is a valid layout's, at most
/// `isize::MAX` (`layout_for_val_is_valid`). A no-op at run time.
// Ordinary builds erase the body, which only reads `s` as ghost.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
#[inline(always)]
pub(super) fn units_len_bound(s: &[u32])
    ensures
        s@.len() <= isize::MAX / 4,
{
    vstd::layout::layout_for_val_is_valid::<[u32]>(Tracked(s));
    proof {
        broadcast use vstd::layout::layout_of_slices, vstd::layout::layout_of_primitives;

        assert(vstd::layout::spec_size_of_val::<[u32]>(s) == s@.len() * 4);
        assert(s@.len() * 4 <= isize::MAX);
        assert(s@.len() <= isize::MAX / 4) by (nonlinear_arith)
            requires
                s@.len() * 4 <= isize::MAX,
        ;
    }
}

/// `len.min(left).max(1)`: a character's length, cut at the end of the
/// pattern and never 0. (`Ord::min` and `Ord::max` are provided trait
/// methods, which Verus cannot specify.)
fn cut_len(len: usize, left: usize) -> (r: usize)
    ensures
        r == if len <= left {
            if len >= 1 { len } else { 1 }
        } else {
            if left >= 1 { left } else { 1 }
        },
{
    let m = if len <= left { len } else { left };
    if m >= 1 { m } else { 1 }
}

/// Whether `n` more units fit after `len` under `limit`.
pub open spec fn spec_fits(len: int, limit: Option<usize>, n: int) -> bool {
    &&& len + n <= usize::MAX
    &&& limit matches Some(l) ==> len + n <= l
}

/// The units of ASCII text.
pub open spec fn widen(text: Seq<u8>) -> Seq<u32> {
    text.map_values(|b: u8| b as u32)
}

/// The output of a conversion, with upstream's buffer check: at most
/// `limit` units (`None`: unbounded).
#[derive(Debug)]
struct Writer<'a> {
    out: &'a mut Vec<u32>,
    limit: Option<usize>,
}

impl Writer<'_> {
    /// Whether `n` more units fit.
    fn fits(&self, n: usize) -> (r: bool)
        ensures
            r == spec_fits(old(self.out)@.len() as int, self.limit, n as int),
    {
        match (self.limit, self.out.len().checked_add(n)) {
            (Some(limit), Some(total)) => total <= limit,
            (None, Some(_)) => true,
            (_, None) => false,
        }
    }

    /// Appends `units` whole, or fails with `PCRE2_ERROR_NOMEMORY` writing
    /// none of them (upstream's `memcpy` paths).
    fn units(&mut self, units: &[u32]) -> (r: Result<(), i32>)
        ensures
            final(self).limit == old(self).limit,
            r is Ok ==> spec_fits(old(self).out@.len() as int, old(self).limit, units@.len() as int),
            !spec_fits(old(self).out@.len() as int, old(self).limit, units@.len() as int) ==> r is Err,
            r is Ok ==> final(self).out@ == old(self).out@ + units@,
            r matches Err(e) ==> e == codes::ERROR_NOMEMORY && final(self).out@ == old(self).out@,
    {
        if !self.fits(units.len()) {
            return Err(codes::ERROR_NOMEMORY);
        }
        crate::budget::try_reserve(self.out, units.len()).map_err(|_| -> (e: i32)
            ensures
                e == codes::ERROR_NOMEMORY,
            { codes::ERROR_NOMEMORY })?;
        crate::budget::extend_within(self.out, units);
        Ok(())
    }

    /// Appends one unit.
    fn unit(&mut self, unit: u32) -> (r: Result<(), i32>)
        ensures
            final(self).limit == old(self).limit,
            r is Ok ==> spec_fits(old(self).out@.len() as int, old(self).limit, 1),
            !spec_fits(old(self).out@.len() as int, old(self).limit, 1) ==> r is Err,
            r is Ok ==> final(self).out@ == old(self).out@.push(unit),
            r matches Err(e) ==> e == codes::ERROR_NOMEMORY && final(self).out@ == old(self).out@,
    {
        self.units(&[unit])
    }

    /// Appends ASCII text one character at a time, failing at the first
    /// that does not fit (upstream's `PUTCHARS`, which leaves the
    /// characters before it written).
    fn ascii(&mut self, text: &[u8]) -> (r: Result<(), i32>)
        ensures
            final(self).limit == old(self).limit,
            r is Ok ==> final(self).out@ == old(self).out@ + widen(text@),
            r matches Err(e) ==> e == codes::ERROR_NOMEMORY,
            old(self).out@.len() <= final(self).out@.len() <= old(self).out@.len() + text@.len(),
            old(self).limit matches Some(l) ==> old(self).out@.len() <= l ==> final(self).out@.len()
                <= l,
    {
        // Each byte in turn (a `text.iter().try_for_each(..)`).
        let ghost start = self.out@;
        let mut i = 0;
        while i < text.len()
            invariant
                i <= text@.len(),
                self.limit == old(self).limit,
                start == old(self).out@,
                self.out@ == start + widen(text@.subrange(0, i as int)),
                self.limit matches Some(l) ==> start.len() <= l ==> self.out@.len() <= l,
            decreases text@.len() - i,
        {
            self.unit(u32::from(text[i]))?;
            proof {
                assert(widen(text@.subrange(0, i + 1)) =~= widen(text@.subrange(0, i as int)).push(
                    text@[i as int] as u32,
                ));
            }
            i += 1;
        }
        proof {
            assert(text@.subrange(0, text@.len() as int) =~= text@);
        }
        Ok(())
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn options_need_exactly_one_known_type() {
        assert_eq!(check_options(GLOB), Ok(Kind::Glob));
        assert_eq!(check_options(GLOB_NO_STARSTAR | UTF), Ok(Kind::Glob));
        assert_eq!(
            check_options(POSIX_BASIC | NO_UTF_CHECK),
            Ok(Kind::PosixBasic)
        );
        assert_eq!(check_options(POSIX_EXTENDED), Ok(Kind::PosixExtended));
        let bad = Err(ConvertError::at_start(codes::ERROR_BADOPTION));
        for options in [
            0,
            UTF,
            POSIX_BASIC | POSIX_EXTENDED,
            GLOB | POSIX_BASIC,
            POSIX_BASIC | 0x80,
            POSIX_EXTENDED | 0x8000_0000,
            u32::MAX,
        ] {
            assert_eq!(check_options(options), bad, "{options:#x}");
        }
    }

    #[test]
    fn utf16_check_follows_upstream() {
        assert_eq!(check_utf16(&[0x41, 0xd800, 0xdc00, 0x42]), Ok(()));
        let err = |code, offset| Err(ConvertError { code, offset });
        assert_eq!(
            check_utf16(&[0x41, 0xd800]),
            err(codes::ERROR_UTF16_ERR1, 1)
        );
        assert_eq!(
            check_utf16(&[0xd800, 0x41]),
            err(codes::ERROR_UTF16_ERR2, 0)
        );
        assert_eq!(
            check_utf16(&[0x41, 0xdc00]),
            err(codes::ERROR_UTF16_ERR3, 1)
        );
    }

    #[test]
    fn writer_stops_at_the_limit() {
        let mut out = Vec::new();
        let mut w = Writer {
            out: &mut out,
            limit: Some(3),
        };
        assert_eq!(w.ascii(b"(*NUL)"), Err(codes::ERROR_NOMEMORY));
        assert_eq!(w.units(&[1]), Err(codes::ERROR_NOMEMORY));
        assert_eq!(out, b"(*N".map(u32::from));
        let mut out = vec![0; 2];
        let mut w = Writer {
            out: &mut out,
            limit: Some(3),
        };
        assert_eq!(w.units(&[1, 2]), Err(codes::ERROR_NOMEMORY));
        assert_eq!(w.units(&[1]), Ok(()));
        assert_eq!(out.len(), 3);
    }
}
