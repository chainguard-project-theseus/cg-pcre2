//! `pcre2_substitute` and `pcre2_next_match` (design 4.5), following
//! upstream 10.49's `pcre2_substitute.c` and `pcre2_match_next.c`.
//!
//! [`substitute`] runs the replacement language over the matches a
//! [`Matcher`] produces: `$n`, `${n}`, `$name`, `${name}`, `$<name>`, `$$`,
//! `$&`, `` $` ``, `$'`, `$_`, `$+`, `${*MARK}`, and with
//! [`SUBSTITUTE_EXTENDED`] the escapes, `\g<n>`, `\Q..\E`,
//! `${n:-default}`, `${n:+set:unset}` and the case forcing `\u \l \U \L \E`.
//! The C layer supplies the matcher (its match data) and the callouts; the
//! output goes into the caller's buffer through [`Output`], which never
//! writes past it and counts what the full result needs for
//! [`SUBSTITUTE_OVERFLOW_LENGTH`].
//!
//! Without a case callout, case forcing uses the character tables below
//! 256 (below 128 in UTF or UCP mode) and
//! [`cg_pcre2_unicode::case::substitute_case`] above, which is upstream's
//! "other case" rule, not the Unicode case mappings.
//!
//! Everything is generic over the code unit `U` (design 4.9): subjects,
//! replacements, output and the callouts' buffers are `U` units, and every
//! offset and length is in units. The defaults (`U = u8`) keep the 8-bit
//! signatures.

use core::fmt;
use core::ops::Range;

use cg_pcre2_syntax::Width;
use cg_pcre2_syntax::units::CodeUnit;
use cg_pcre2_syntax::utf::Decoded;
use cg_pcre2_unicode::case;
use cg_pcre2_unicode::props::{self, GeneralCategory};

use crate::Regex;
use crate::codes;
use crate::options::{
    EXTRA_ALLOW_SURROGATE_ESCAPES, EXTRA_ESCAPED_CR_IS_LF, EXTRA_NO_BS0, EXTRA_PYTHON_OCTAL,
    NEWLINE_ANY, NEWLINE_ANYCRLF, NEWLINE_CRLF, NO_UTF_CHECK, NOTEMPTY_ATSTART, PARTIAL_HARD,
    PARTIAL_SOFT, UCP, UNSET, UTF,
};
use crate::tables::{CBITS_OFFSET, CTYPE_WORD, CTYPES_OFFSET, Cbit, FCC_OFFSET};
use crate::vm::exec::slices_equal;

use cg_pcre2_syntax::units::units_len;

use vstd::prelude::*;

verus! {

/// `PCRE2_SUBSTITUTE_GLOBAL`
pub const SUBSTITUTE_GLOBAL: u32 = 0x0000_0100;
/// `PCRE2_SUBSTITUTE_EXTENDED`
pub const SUBSTITUTE_EXTENDED: u32 = 0x0000_0200;
/// `PCRE2_SUBSTITUTE_UNSET_EMPTY`
pub const SUBSTITUTE_UNSET_EMPTY: u32 = 0x0000_0400;
/// `PCRE2_SUBSTITUTE_UNKNOWN_UNSET`
pub const SUBSTITUTE_UNKNOWN_UNSET: u32 = 0x0000_0800;
/// `PCRE2_SUBSTITUTE_OVERFLOW_LENGTH`
pub const SUBSTITUTE_OVERFLOW_LENGTH: u32 = 0x0000_1000;
/// `PCRE2_SUBSTITUTE_LITERAL`
pub const SUBSTITUTE_LITERAL: u32 = 0x0000_8000;
/// `PCRE2_SUBSTITUTE_MATCHED`
pub const SUBSTITUTE_MATCHED: u32 = 0x0001_0000;
/// `PCRE2_SUBSTITUTE_REPLACEMENT_ONLY`
pub const SUBSTITUTE_REPLACEMENT_ONLY: u32 = 0x0002_0000;

/// Upstream's `SUBSTITUTE_OPTIONS`: the bits `pcre2_substitute` keeps for
/// itself; the rest of the options word goes to `pcre2_match`.
pub const SUBSTITUTE_OPTIONS: u32 = SUBSTITUTE_EXTENDED
    | SUBSTITUTE_GLOBAL
    | SUBSTITUTE_LITERAL
    | SUBSTITUTE_MATCHED
    | SUBSTITUTE_OVERFLOW_LENGTH
    | SUBSTITUTE_REPLACEMENT_ONLY
    | SUBSTITUTE_UNKNOWN_UNSET
    | SUBSTITUTE_UNSET_EMPTY;

/// `PCRE2_SUBSTITUTE_CASE_LOWER`: passed to the case callout.
pub const CASE_LOWER: i32 = 1;
/// `PCRE2_SUBSTITUTE_CASE_UPPER`
pub const CASE_UPPER: i32 = 2;
/// `PCRE2_SUBSTITUTE_CASE_TITLE_FIRST`
pub const CASE_TITLE_FIRST: i32 = 3;
/// No case forcing (upstream's private `PCRE2_SUBSTITUTE_CASE_NONE`).
const CASE_NONE: i32 = 0;
/// `\l\U`: first character lower, the rest upper (upstream's private
/// `PCRE2_SUBSTITUTE_CASE_REVERSE_TITLE_FIRST`). Never passed to a
/// callout.
const CASE_REVERSE_TITLE_FIRST: i32 = 4;

/// Upstream's `PTR_STACK_SIZE / 2`: how deeply `${n:+..}` and `${n:-..}`
/// texts may nest; deeper is `PCRE2_ERROR_BADREPLACEMENT`.
const NEST_LIMIT: usize = 10;
/// `MAX_NAME_SIZE`: the longest group name, in code units.
const MAX_NAME_SIZE: usize = 128;
/// Upstream's `MAX_GROUP_NUMBER`.
const MAX_GROUP_NUMBER: u32 = 65535;

/// The matches `substitute` works on: in C, `pcre2_match` into a match
/// data block. Declared inside `verus!` so the C API's implementation is
/// verified (CX1); `substitute` still calls it through `dyn Matcher`
/// (S-s3-18).
pub trait Matcher<U: CodeUnit = u8> {
    /// Runs one match from code-unit offset `start` with the match
    /// `options` and returns what `pcre2_match` returns (pairs set, 0 when
    /// the ovector is too small, or a negative code).
    fn run(&mut self, start: usize, options: u32) -> i32;
    /// The ovector after the last match, as pairs of offsets.
    fn ovector(&self) -> &[usize];
    /// The last match's `(*MARK)` name.
    fn mark(&self) -> Option<&[U]>;
}

/// What the substitute callout sees (`pcre2_substitute_callout_block`).
#[derive(Clone, Copy, Debug)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct CalloutBlock<'a, U = u8> {
    /// The subject.
    pub input: &'a [U],
    /// The output written so far; `output_offsets` index into it.
    pub output: &'a [U],
    /// The replacement just written: `output[o[0]..o[1]]`.
    pub output_offsets: [usize; 2],
    /// The ovector of the match.
    pub ovector: &'a [usize],
    /// Pairs set in the ovector.
    pub oveccount: u32,
    /// Substitution number, from 1.
    pub subscount: u32,
}

} // verus!

/// A substitute callout: 0 accepts the substitution, a positive value
/// rejects it (the matched text is kept), a negative value rejects it and
/// ends a global substitution.
pub type SubstituteCallout<'a, U = u8> = &'a mut dyn FnMut(&CalloutBlock<'_, U>) -> i32;

verus! {

/// Where a case callout's input is (see [`CaseCallout`]).
#[derive(Clone, Copy, Debug)]
#[verifier::allow(autoderive_clone_without_spec)]
pub enum CaseInput<'i, U = u8> {
    /// `len` units at `start` of the callout's buffer, which the output
    /// may overlap, as upstream's documented contract allows.
    InPlace {
        /// Offset in the buffer.
        start: usize,
        /// Length in units.
        len: usize,
    },
    /// A separate copy (a single character upstream copies out first).
    Copy(&'i [U]),
}

} // verus!

/// A case callout (`pcre2_set_substitute_case_callout`), given the output
/// buffer, where the input is, the output range in the buffer (both
/// within it), and the case: [`CASE_LOWER`], [`CASE_UPPER`] or
/// [`CASE_TITLE_FIRST`]. It transforms the input into the output range,
/// writing nothing outside it, and returns the length the result needs
/// (which may exceed the range), or `usize::MAX` for failure
/// (`PCRE2_ERROR_REPLACECASE`). Input and output overlap as they do
/// upstream, so a C callout sees the same buffers.
pub type CaseCallout<'a, U = u8> =
    &'a mut dyn FnMut(&mut [U], CaseInput<'_, U>, Range<usize>, i32) -> usize;

/// The callouts of a substitution; `Callouts::default()` is none.
pub struct Callouts<'a, U = u8> {
    /// `pcre2_set_substitute_callout`
    pub substitute: Option<SubstituteCallout<'a, U>>,
    /// `pcre2_set_substitute_case_callout`
    pub case: Option<CaseCallout<'a, U>>,
}

impl<U> Default for Callouts<'_, U> {
    fn default() -> Self {
        Callouts {
            substitute: None,
            case: None,
        }
    }
}

impl<U> fmt::Debug for Callouts<'_, U> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Callouts")
            .field("substitute", &self.substitute.is_some())
            .field("case", &self.case.is_some())
            .finish()
    }
}

verus! {

/// The arguments of one substitution, after the C layer's checks.
#[derive(Clone, Copy, Debug)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct Request<'a, U = u8> {
    /// The subject.
    pub subject: &'a [U],
    /// Where matching starts.
    pub start_offset: usize,
    /// The options word: `PCRE2_SUBSTITUTE_*` plus match options.
    pub options: u32,
    /// The replacement string.
    pub replacement: &'a [U],
    /// With [`SUBSTITUTE_MATCHED`]: the return code of the match already
    /// in the matcher, used instead of running the first match.
    pub existing: Option<i32>,
}

} // verus!

verus! {

/// The result of [`substitute`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Substituted {
    /// What `pcre2_substitute` returns: the number of substitutions, or a
    /// negative error code.
    pub rc: i32,
    /// What `*blength` is set to: the output length without the
    /// terminating NUL on success; the length needed (with the NUL) for
    /// `PCRE2_ERROR_NOMEMORY` under [`SUBSTITUTE_OVERFLOW_LENGTH`]; the
    /// offset in the replacement of a replacement syntax error; otherwise
    /// `PCRE2_UNSET`.
    pub length: usize,
    /// For a UTF error in the replacement, its offset (which upstream
    /// stores as the match data's `startchar`).
    pub utf_error_offset: Option<usize>,
}

impl Substituted {
    fn error(rc: i32) -> (r: Self)
        ensures
            r.rc == rc && r.length == UNSET && r.utf_error_offset is None,
    {
        Substituted { rc, length: UNSET, utf_error_offset: None }
    }
}

/// How a substitution stops early.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Fail {
    /// An error with `*blength` left `PCRE2_UNSET`.
    Exit(i32),
    /// A replacement error at an offset in the replacement (upstream's
    /// `PTREXIT`).
    At(i32, usize),
}

const NOROOM: Fail = Fail::Exit(codes::ERROR_NOMEMORY);
const TOOLARGE: Fail = Fail::Exit(codes::ERROR_TOOLARGEREPLACE);
const CASEERROR: Fail = Fail::Exit(codes::ERROR_REPLACECASE);
const INTERNAL: Fail = Fail::Exit(codes::ERROR_INTERNAL);

/// The value of `s[i]`, or `None` past the end.
// A match, not `Option::map` with a closure, which the proof would need a
// contract for.
#[allow(clippy::manual_map)]
#[inline]
fn unit<U: CodeUnit>(s: &[U], i: usize) -> (r: Option<u32>)
    ensures
        i < s@.len() ==> r == Some(s@[i as int].spec_value()),
        i >= s@.len() ==> r is None,
{
    match s.get(i) {
        Some(u) => Some(u.value()),
        None => None,
    }
}

/// `s[i]` is the ASCII character `c` (a wide unit never is one by its low
/// bits alone).
#[inline]
fn unit_is<U: CodeUnit>(s: &[U], i: usize, c: u8) -> (r: bool)
    ensures
        r ==> i < s@.len(),
{
    unit(s, i) == Some(c as u32)
}

/// `v` as an ASCII byte, or 0 for anything else: for matching on the
/// replacement language's syntax characters, none of which is NUL.
#[inline]
fn ascii(v: u32) -> u8 {
    match u8::try_from(v) {
        Ok(b) => if b.is_ascii() {
            b
        } else {
            0
        },
        Err(_) => 0,
    }
}

/// `s` is the ASCII text `text`.
fn is_text<U: CodeUnit>(s: &[U], text: &[u8]) -> bool {
    if s.len() != text.len() {
        return false;
    }
    let mut i = 0;
    while i < s.len()
        invariant
            s@.len() == text@.len(),
        decreases s@.len() - i,
    {
        if s[i].value() != text[i] as u32 {
            return false;
        }
        i += 1;
    }
    true
}

fn is_space_or_tab(v: Option<u32>) -> (r: bool)
    ensures
        r ==> v is Some,
{
    matches!(v, Some(0x20 | 0x09))
}

/// The digit value of `v` in `radix` (ASCII digits and letters only, as
/// upstream's `XDIGIT` and range checks).
fn digit_in(v: Option<u32>, radix: u32) -> (r: Option<u32>)
    requires
        2 <= radix <= 36,
    ensures
        r is Some ==> v is Some,
        r matches Some(d) ==> d < radix,
{
    let c = char::from_u32(v?)?;
    c.to_digit(radix)
}

fn hex_value(v: Option<u32>) -> (r: Option<u32>)
    ensures
        r is Some ==> v is Some,
        r matches Some(d) ==> d < 16,
{
    digit_in(v, 16)
}

fn octal_value(v: Option<u32>) -> (r: Option<u32>)
    ensures
        r is Some ==> v is Some,
        r matches Some(d) ==> d < 8,
{
    digit_in(v, 8)
}

fn digit_value(v: Option<u32>) -> (r: Option<u32>)
    ensures
        r is Some ==> v is Some,
        r matches Some(d) ==> d < 10,
{
    digit_in(v, 10)
}

/// The unit at `i` is a continuation unit (false past the end).
fn is_cont<U: CodeUnit>(s: &[U], i: usize) -> (r: bool)
    ensures
        r ==> i < s@.len(),
{
    match s.get(i) {
        Some(u) => u.is_continuation(),
        None => false,
    }
}

/// The character at `pos` and its length (upstream's `GETCHARINCTEST`).
/// Outside UTF mode, or on invalid UTF (possible only with
/// `PCRE2_NO_UTF_CHECK`), it is one code unit. Inside the slice the
/// length is at least one unit and stays inside it.
// Nested `if`s, not a let chain, which Verus does not support.
#[allow(clippy::collapsible_if)]
fn char_at<U: CodeUnit>(s: &[U], pos: usize, utf: bool) -> (r: (u32, usize))
    ensures
        pos < s@.len() ==> 1 <= r.1 && pos + r.1 <= s@.len(),
        pos >= s@.len() ==> r == (0u32, 1usize),
{
    let Some(v) = unit(s, pos) else {
        return (0, 1);
    };
    if utf {
        if let Some((Decoded::Char(c), len)) = U::decode(s, pos) {
            return (c as u32, len);
        }
    }
    (v, 1)
}

/// The character at `pos` and its length for case forcing
/// (`default_substitute_case_callout` and `do_case_copy`), read only
/// inside `s` (ABI-025, #411). Valid UTF is [`char_at`]. On invalid UTF,
/// which `PCRE2_MATCH_INVALID_UTF` lets through, a UTF-8 lead byte at or
/// above 0xc0 takes the bytes its value says follow as continuation
/// bytes, and a UTF-16 high surrogate takes the next unit as its low
/// half. Where those units are not all in `s`, or (UTF-8) they decode a
/// value above 0x10ffff, the lead unit is one character on its own, as
/// any other invalid unit.
// Nested `if`s, not a let chain, which Verus does not support.
#[allow(clippy::collapsible_if)]
fn case_char_at<U: CodeUnit>(s: &[U], pos: usize, utf: bool) -> (r: (u32, usize))
    ensures
        pos < s@.len() ==> 1 <= r.1 && pos + r.1 <= s@.len(),
        pos >= s@.len() ==> r == (0u32, 1usize),
{
    units_len(s);
    let (c, len) = char_at(s, pos, utf);
    if !utf || len != 1 || pos >= s.len() {
        return (c, len);
    }
    match U::WIDTH {
        Width::W8 => {
            // Upstream's `GETUTF8INC`: the number of bytes that follow,
            // and the lead's value bits (`c & 0x1f` .. `c & 0x01`).
            let (extra, lead_mod): (usize, u32) = if c < 0xc0 {
                return (c, 1);
            } else if c < 0xe0 {
                (1, 32)
            } else if c < 0xf0 {
                (2, 16)
            } else if c < 0xf8 {
                (3, 8)
            } else if c < 0xfc {
                (4, 4)
            } else {
                (5, 2)
            };
            let mut v = c % lead_mod;
            let mut k: usize = 1;
            while k <= extra
                invariant
                    pos < s@.len() <= isize::MAX,
                    pos + k <= s@.len(),
                    1 <= k <= extra + 1,
                    extra <= 5,
                    v <= 0xffffff,
                decreases extra + 1 - k,
            {
                let Some(b) = unit(s, pos + k) else {
                    return (c, 1);
                };
                if v > 0x3ffff {
                    return (c, 1);
                }
                v = v * 64 + b % 64;
                k += 1;
            }
            if v > 0x10ffff {
                return (c, 1);
            }
            (v, extra + 1)
        },
        Width::W16 => {
            // Upstream's `GETUTF16INC`.
            // A high surrogate, 0xd800..0xdc00.
            if c / 1024 == 0x36 {
                if let Some(lo) = unit(s, pos + 1) {
                    return ((c % 1024) * 1024 + lo % 1024 + 0x10000, 2);
                }
            }
            (c, 1)
        },
        Width::W32 => (c, 1),
    }
}

/// Skips continuation units after `pos` (upstream's `FORWARDCHARTEST` in
/// UTF mode): UTF-8 continuation bytes, a UTF-16 low surrogate, none in
/// UTF-32.
fn forward_char<U: CodeUnit>(s: &[U], from: usize, utf: bool) -> (r: usize)
    ensures
        r >= from,
        from <= s@.len() ==> r <= s@.len(),
{
    units_len(s);
    let mut pos = from;
    if utf {
        while is_cont(s, pos)
            invariant
                s@.len() <= isize::MAX,
                from <= pos,
                from <= s@.len() ==> pos <= s@.len(),
            decreases s@.len() - pos,
        {
            pos += 1;
        }
    }
    pos
}

/// The unit holding the low bits of `v` that fit (upstream's store of a
/// `uint32_t` into a `PCRE2_UCHAR`); `nul` only if the width could not
/// hold its own maximum, which none does.
#[inline]
fn truncate<U: CodeUnit>(v: u32, nul: U) -> U {
    U::from_value(v & U::MAX).unwrap_or(nul)
}

/// The units of character `c` (upstream's `PRIV(ord2utf)` in UTF mode,
/// else the one unit `temp[0] = ch` stores) into `buf`; returns how many,
/// one to six. UTF-8 encodes surrogates and values up to 31 bits, as
/// upstream; UTF-16 splits a value above 0xffff into a surrogate pair;
/// UTF-32 stores it.
fn encode_char<U: CodeUnit>(c: u32, utf: bool, nul: U, buf: &mut [U; 6]) -> (r: usize)
    ensures
        1 <= r <= 6,
{
    if !utf {
        buf[0] = truncate(c, nul);
        return 1;
    }
    match U::WIDTH {
        Width::W8 => {
            let mut bytes = [0u8; 6];
            let n = ord2utf(c, &mut bytes);
            let mut k = 0;
            while k < n
                invariant
                    n <= 6,
                decreases n - k,
            {
                buf[k] = truncate(bytes[k] as u32, nul);
                k += 1;
            }
            n
        },
        Width::W16 => {
            if c > 0xffff {
                let v = c - 0x1_0000;
                buf[0] = truncate(0xd800 | (v >> 10), nul);
                buf[1] = truncate(0xdc00 | (v & 0x3ff), nul);
                2
            } else {
                buf[0] = truncate(c, nul);
                1
            }
        },
        Width::W32 => {
            buf[0] = truncate(c, nul);
            1
        },
    }
}

/// Upstream's `ord2utf`: `c` as UTF-8 (surrogates included, which
/// `PCRE2_EXTRA_ALLOW_SURROGATE_ESCAPES` lets through) into `buf`;
/// returns the length, one to six units by the value's range.
fn ord2utf(c: u32, buf: &mut [u8; 6]) -> (r: usize)
    ensures
        1 <= r <= 6,
        c <= 0x7f ==> r == 1,
{
    let (len, lead): (usize, u8) = if c <= 0x7f {
        (1, 0)
    } else if c <= 0x7ff {
        (2, 0xc0)
    } else if c <= 0xffff {
        (3, 0xe0)
    } else if c <= 0x1f_ffff {
        (4, 0xf0)
    } else if c <= 0x3ff_ffff {
        (5, 0xf8)
    } else {
        (6, 0xfc)
    };
    let mut v = c;
    let mut i = len;
    while i > 1
        invariant
            1 <= i <= len <= 6,
        decreases i,
    {
        i -= 1;
        buf[i] = 0x80 | low_byte(v & 0x3f);
        v >>= 6;
    }
    buf[0] = if len == 1 {
        low_byte(c)
    } else {
        lead | low_byte(v)
    };
    len
}

/// The low eight bits of `v`.
// The truncation is the point.
#[allow(clippy::cast_possible_truncation)]
fn low_byte(v: u32) -> (r: u8)
    ensures
        r == v % 256,
{
    proof {
        assert((v as u8) as u32 == v % 256) by (bit_vector);
    }
    v as u8
}

/// The facts about the pattern that the replacement language reads.
#[derive(Clone, Copy, Debug)]
#[verifier::reject_recursive_types(U)]
#[verifier::allow(autoderive_clone_without_spec)]
struct Pattern<'r, U: CodeUnit> {
    regex: &'r Regex<U>,
    tables: &'r [u8],
    utf: bool,
    ucp: bool,
    extra: u32,
    top_bracket: usize,
    /// The zero unit (the output's terminator).
    nul: U,
}

impl<'r, U: CodeUnit> Pattern<'r, U> {
    /// `None` only if the width had no zero unit.
    fn new(regex: &'r Regex<U>) -> Option<Self> {
        let info = regex.info_current();
        let tables: &[u8] = regex.options().tables_or_default().as_slice();
        Some(
            Pattern {
                regex,
                tables,
                utf: info.all_options & UTF != 0,
                ucp: info.all_options & UCP != 0,
                extra: info.extra_options,
                top_bracket: usize::try_from(info.capture_count).unwrap_or(usize::MAX),
                nul: U::from_value(0)?,
            },
        )
    }

    fn table(&self, offset: usize, c: u32) -> u8 {
        let Ok(c) = usize::try_from(c) else {
            return 0;
        };
        let Some(at) = offset.checked_add(c) else {
            return 0;
        };
        match self.tables.get(at) {
            Some(b) => *b,
            None => 0,
        }
    }

    /// `c` (below 256) is in the `cbits` class starting at `class`.
    fn in_cbits(&self, class: Cbit, c: u32) -> bool {
        let at = CBITS_OFFSET + class as usize;
        let bit = c % 8;
        proof {
            assert(bit < 8);
        }
        self.table(at, c / 8) & (1u8 << bit) != 0
    }

    /// Upstream's `read_name_subst`: a group name at `ptr` (letters,
    /// digits and underscores; Unicode letters and decimal digits in UTF
    /// mode), at most `MAX_NAME_SIZE` units. Returns the end, or `Err`
    /// with where the scan stopped; either way at or after `from` and
    /// within the replacement.
    fn read_name(&self, rep: &[U], from: usize) -> (r: Result<usize, usize>)
        requires
            from <= rep@.len(),
        ensures
            r matches Ok(p) ==> from < p <= rep@.len(),
            r matches Err(p) ==> from <= p <= rep@.len(),
    {
        units_len(rep);
        let mut ptr = from;
        let start = ptr;
        if self.utf {
            while ptr < rep.len()
                invariant
                    rep@.len() <= isize::MAX,
                    from <= ptr <= rep@.len(),
                    start == from,
                decreases rep@.len() - ptr,
            {
                let (c, _) = char_at(rep, ptr, true);
                let category = props::props(c).category;
                let letter = matches!(
                    category,
                    GeneralCategory::Ll | GeneralCategory::Lm | GeneralCategory::Lo
                        | GeneralCategory::Lt | GeneralCategory::Lu
                );
                if category != GeneralCategory::Nd && !letter && c != b'_' as u32 {
                    break;
                }
                ptr = forward_char(rep, ptr + 1, true);
            }
        } else {
            // Only units below 256 are in the tables (`MAX_255`).
            while let Some(v) = unit(rep, ptr)
                invariant
                    rep@.len() <= isize::MAX,
                    from <= ptr <= rep@.len(),
                    start == from,
                decreases rep@.len() - ptr,
            {
                if v > 0xff || self.table(CTYPES_OFFSET, v) & CTYPE_WORD == 0 {
                    break;
                }
                ptr += 1;
            }
        }
        if ptr - start > MAX_NAME_SIZE || ptr == start {
            return Err(ptr);
        }
        Ok(ptr)
    }
}

/// What an escape in a replacement is (upstream's `check_escape` called
/// with no compile block).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Esc {
    /// A data character.
    Data(u32),
    /// An escape such as `\d` or `\Q`, by its letter.
    Code(u8),
    /// A group reference: `\1` or `\g<1>`.
    Group(u32),
    /// `\g<` followed by a name.
    G,
    /// A bad escape (`PCRE2_ERROR_BADREPESCAPE`).
    Error,
}

/// A number read by upstream's `read_number` (no sign allowed).
enum Number {
    /// No digit at the position.
    None,
    /// More than `MAX_GROUP_NUMBER`; the position after every digit.
    TooBig(usize),
    /// The value and the position after it.
    Ok(u32, usize),
}

/// The decimal number at `at`: at most `MAX_GROUP_NUMBER`, ending after
/// its last digit, inside `s`.
fn read_number<U: CodeUnit>(s: &[U], at: usize) -> (r: Number)
    ensures
        r matches Number::Ok(n, p) ==> n <= MAX_GROUP_NUMBER && at < p <= s@.len(),
        r matches Number::TooBig(p) ==> at < p <= s@.len(),
{
    units_len(s);
    let mut ptr = at;
    if digit_value(unit(s, ptr)).is_none() {
        return Number::None;
    }
    let mut n: u32 = 0;
    // A loop, not `while let`, for the `ensures` at its exit.
    #[allow(clippy::while_let_loop)]
    loop
        invariant
            s@.len() <= isize::MAX,
            n <= MAX_GROUP_NUMBER,
            at <= ptr <= s@.len(),
            at < s@.len(),
        ensures
            at < ptr <= s@.len(),
            n <= MAX_GROUP_NUMBER,
        decreases s@.len() - ptr,
    {
        let Some(d) = digit_value(unit(s, ptr)) else {
            if ptr == at {
                // Unreachable: the first unit is a digit (checked above).
                return Number::None;
            }
            break;
        };
        n = n * 10 + d;
        ptr += 1;
        if n > MAX_GROUP_NUMBER {
            while digit_value(unit(s, ptr)).is_some()
                invariant
                    s@.len() <= isize::MAX,
                    at < ptr <= s@.len(),
                decreases s@.len() - ptr,
            {
                ptr += 1;
            }
            return Number::TooBig(ptr);
        }
    }
    Number::Ok(n, ptr)
}

/// [`forward_char`] after the unit at `p` (upstream's
/// `ESCAPE_FAILED_FORWARD`: the error position is after the next
/// character).
fn forward_after<U: CodeUnit>(rep: &[U], p: usize, utf: bool) -> (r: usize)
    requires
        p < rep@.len(),
    ensures
        p < r <= rep@.len(),
{
    units_len(rep);
    forward_char(rep, p + 1, utf)
}

/// A surrogate code point (U+D800 to U+DFFF).
// Comparisons, not `RangeInclusive::contains`: vstd states it only through `contains_spec`.
#[allow(clippy::manual_range_contains)]
fn is_surrogate(c: u32) -> bool {
    0xd800 <= c && c <= 0xdfff
}

/// Upstream's `check_escape` for a replacement (no compile block, not in
/// a class, `PCRE2_ALT_BSUX` ignored): reads the escape whose backslash
/// ends just before `ptr` in `rep` (which ends at the current text's end).
/// Returns the escape and the position after it, or for [`Esc::Error`]
/// the position upstream reports: at or after `ptr`, within `rep`, and
/// after `ptr` whenever there was an escape to read.
// Comparisons, not `RangeInclusive::contains`: vstd states it only through `contains_spec`.
#[allow(clippy::manual_range_contains)]
fn check_escape<U: CodeUnit>(rep: &[U], at: usize, pat: &Pattern<'_, U>) -> (r: (Esc, usize))
    requires
        at <= rep@.len(),
    ensures
        at <= r.1 <= rep@.len(),
        at < rep@.len() ==> at < r.1,
{
    units_len(rep);
    let mut ptr = at;
    let utf = pat.utf;
    let end = rep.len();
    if ptr >= end {
        return (Esc::Error, ptr);
    }
    let (c, len) = char_at(rep, ptr, utf);
    ptr += len;
    if !(b'0' as u32 <= c && c <= b'z' as u32) {
        return (Esc::Data(c), ptr);
    }
    let b = low_byte(c);  // c is in '0'..='z' (checked above)
    let surrogate_ok = pat.extra & EXTRA_ALLOW_SURROGATE_ESCAPES != 0;

    match b {
        b'a' => (Esc::Data(0x07), ptr),
        b'e' => (Esc::Data(0x1b), ptr),
        b'f' => (Esc::Data(0x0c), ptr),
        b'n' => (Esc::Data(0x0a), ptr),
        b'r' => (
            Esc::Data(
                if pat.extra & EXTRA_ESCAPED_CR_IS_LF != 0 {
                    0x0a
                } else {
                    0x0d
                },
            ),
            ptr,
        ),
        b't' => (Esc::Data(0x09), ptr),
        b'A' | b'B' | b'C' | b'D' | b'E' | b'G' | b'H' | b'K' | b'P' | b'Q' | b'R' | b'S'
        | b'V' | b'W' | b'X' | b'Z' | b'b' | b'd' | b'h' | b'k' | b'p' | b's' | b'v' | b'w'
        | b'z' => (Esc::Code(b), ptr),
        b'N' => {
            if !unit_is(rep, ptr, b'{') {
                return (Esc::Code(b'N'), ptr);
            }
            let mut p = ptr + 1;
            while is_space_or_tab(unit(rep, p))
                invariant
                    rep@.len() <= isize::MAX,
                    ptr < p <= rep@.len(),
                decreases rep@.len() - p,
            {
                p += 1;
            }
            if unit_is(rep, p, b'U') && unit_is(rep, p + 1, b'+') {
                if utf {
                    return hex_brace(rep, p + 2, pat);
                }
                ptr = p + 2;
                while hex_value(unit(rep, ptr)).is_some()
                    invariant
                        rep@.len() <= isize::MAX,
                        at < ptr <= rep@.len(),
                    decreases rep@.len() - ptr,
                {
                    ptr += 1;
                }
                while is_space_or_tab(unit(rep, ptr))
                    invariant
                        rep@.len() <= isize::MAX,
                        at < ptr <= rep@.len(),
                    decreases rep@.len() - ptr,
                {
                    ptr += 1;
                }
                if unit_is(rep, ptr, b'}') {
                    ptr += 1;
                }
                return (Esc::Error, ptr);
            }
            // \N{ is a quantifier, which a replacement cannot have.
            (Esc::Error, ptr + 1)
        },
        b'1' | b'2' | b'3' | b'4' | b'5' | b'6' | b'7' | b'8' | b'9' => {
            let python = pat.extra & EXTRA_PYTHON_OCTAL != 0;
            if python {
                let three_octal = b <= b'7' && octal_value(unit(rep, ptr)).is_some()
                    && octal_value(unit(rep, ptr + 1)).is_some();
                if !three_octal {
                    return match read_number(rep, ptr - 1) {
                        Number::Ok(s, p) => (Esc::Group(s), p),
                        Number::TooBig(p) => (Esc::Error, p),
                        Number::None => (Esc::Error, ptr),
                    };
                }
            } else {
                let (s, after) = match read_number(rep, ptr - 1) {
                    Number::Ok(s, p) => (Some(s), p),
                    Number::TooBig(p) => (None, p),
                    Number::None => (None, ptr),
                };
                let backref = match s {
                    Some(s) => s < 10 || match usize::try_from(s) {
                        Ok(s) => s <= pat.top_bracket,
                        Err(_) => false,
                    },
                    None => false,
                };
                if backref || b >= b'8' {
                    return match s {
                        Some(s) => (Esc::Group(s), after),
                        None => (Esc::Error, after),
                    };
                }
            }
            octal(rep, ptr, (b - b'0') as u32, pat)
        },
        b'0' => octal(rep, ptr, 0, pat),
        b'c' => {
            // One unit, whatever the mode: a wide one is never printable
            // ASCII.
            let Some(mut c) = unit(rep, ptr) else {
                return (Esc::Error, ptr);
            };
            if b'a' as u32 <= c && c <= b'z' as u32 {
                c -= 0x20;
            }
            if !(32 <= c && c <= 126) {
                return (Esc::Error, forward_after(rep, ptr, utf));
            }
            (Esc::Data(c ^ 0x40), ptr + 1)
        },
        b'o' => {
            if !unit_is(rep, ptr, b'{') {
                return (Esc::Error, ptr);
            }
            ptr += 1;
            while is_space_or_tab(unit(rep, ptr))
                invariant
                    rep@.len() <= isize::MAX,
                    at < ptr <= rep@.len(),
                decreases rep@.len() - ptr,
            {
                ptr += 1;
            }
            if ptr >= end || unit_is(rep, ptr, b'}') {
                return (Esc::Error, ptr);
            }
            let max = if utf {
                0x10_ffff
            } else {
                U::MAX
            };
            let mut c: u32 = 0;
            let mut overflow = false;
            while let Some(d) = octal_value(unit(rep, ptr))
                invariant
                    rep@.len() <= isize::MAX,
                    at < ptr <= rep@.len(),
                    end == rep@.len(),
                decreases rep@.len() - ptr,
            {
                ptr += 1;
                if c == 0 && d == 0 {
                    continue;
                }
                // Another digit would not fit 32 bits (reachable only in
                // the 32-bit library outside UTF mode).
                if c >= 0x2000_0000 {
                    overflow = true;
                    break;
                }
                proof {
                    assert(c < 0x2000_0000 ==> c << 3u32 == c * 8) by (bit_vector);
                }
                c = (c << 3) + d;
                if c > max {
                    overflow = true;
                    break;
                }
            }
            while is_space_or_tab(unit(rep, ptr))
                invariant
                    rep@.len() <= isize::MAX,
                    at < ptr <= rep@.len(),
                    end == rep@.len(),
                decreases rep@.len() - ptr,
            {
                ptr += 1;
            }
            if overflow {
                while octal_value(unit(rep, ptr)).is_some()
                    invariant
                        rep@.len() <= isize::MAX,
                        at < ptr <= rep@.len(),
                    decreases rep@.len() - ptr,
                {
                    ptr += 1;
                }
                (Esc::Error, ptr)
            } else if utf && is_surrogate(c) && !surrogate_ok {
                (Esc::Error, ptr)
            } else if unit_is(rep, ptr, b'}') {
                (Esc::Data(c), ptr + 1)
            } else if ptr < end {
                (Esc::Error, forward_after(rep, ptr, utf))
            } else {
                (Esc::Error, ptr)
            }
        },
        b'x' => {
            if unit_is(rep, ptr, b'{') {
                ptr += 1;
                while is_space_or_tab(unit(rep, ptr))
                    invariant
                        rep@.len() <= isize::MAX,
                        at < ptr <= rep@.len(),
                    decreases rep@.len() - ptr,
                {
                    ptr += 1;
                }
                return hex_brace(rep, ptr, pat);
            }
            let Some(hi) = hex_value(unit(rep, ptr)) else {
                return (Esc::Error, ptr);
            };
            ptr += 1;
            match hex_value(unit(rep, ptr)) {
                Some(lo) => (Esc::Data((hi << 4) | lo), ptr + 1),
                None => (Esc::Data(hi), ptr),
            }
        },
        b'g' => {
            if !unit_is(rep, ptr, b'<') {
                return (Esc::Error, ptr);
            }
            match read_number(rep, ptr + 1) {
                Number::None => (Esc::G, ptr),
                Number::TooBig(_) => (Esc::Error, ptr),
                Number::Ok(s, p) => {
                    if unit_is(rep, p, b'>') {
                        (Esc::Group(s), p + 1)
                    } else {
                        (Esc::Error, p)
                    }
                },
            }
        },
        _ => {
            if !b.is_ascii_alphanumeric() {
                // Punctuation between '0' and 'z' is literal.
                (Esc::Data(c), ptr)
            } else {
                // Every other letter is unrecognized in a replacement.
                (Esc::Error, ptr)
            }
        },
    }
}

/// The body of `\x{...}` (and `\N{U+...}` in UTF mode) from `ptr`, after
/// the brace and any spaces. The largest value is 0x10ffff in UTF mode,
/// else the width's largest unit.
fn hex_brace<U: CodeUnit>(rep: &[U], at: usize, pat: &Pattern<'_, U>) -> (r: (Esc, usize))
    requires
        at <= rep@.len(),
    ensures
        at <= r.1 <= rep@.len(),
{
    units_len(rep);
    let mut ptr = at;
    let utf = pat.utf;
    if ptr >= rep.len() || unit_is(rep, ptr, b'}') {
        return (Esc::Error, ptr);
    }
    let max = if utf {
        0x10_ffff
    } else {
        U::MAX
    };
    let mut c: u32 = 0;
    let mut overflow = false;
    while let Some(d) = hex_value(unit(rep, ptr))
        invariant
            rep@.len() <= isize::MAX,
            at <= ptr <= rep@.len(),
        decreases rep@.len() - ptr,
    {
        ptr += 1;
        if c == 0 && d == 0 {
            continue;
        }
        // Another digit would not fit 32 bits (reachable only in the
        // 32-bit library outside UTF mode).
        if c >= 0x1000_0000 {
            overflow = true;
            break;
        }
        c = (c << 4) | d;
        if c > max {
            overflow = true;
            break;
        }
    }
    while is_space_or_tab(unit(rep, ptr))
        invariant
            rep@.len() <= isize::MAX,
            at <= ptr <= rep@.len(),
        decreases rep@.len() - ptr,
    {
        ptr += 1;
    }
    if overflow {
        while hex_value(unit(rep, ptr)).is_some()
            invariant
                rep@.len() <= isize::MAX,
                at <= ptr <= rep@.len(),
            decreases rep@.len() - ptr,
        {
            ptr += 1;
        }
        (Esc::Error, ptr)
    } else if utf && is_surrogate(c) && pat.extra & EXTRA_ALLOW_SURROGATE_ESCAPES == 0 {
        (Esc::Error, ptr)
    } else if unit_is(rep, ptr, b'}') {
        (Esc::Data(c), ptr + 1)
    } else if ptr < rep.len() {
        (Esc::Error, forward_after(rep, ptr, utf))
    } else {
        (Esc::Error, ptr)
    }
}

/// An octal escape whose first digit's value is `first`, with up to two
/// more digits from `ptr`. Above 0xff it is an error with
/// `PCRE2_EXTRA_PYTHON_OCTAL`, and in the 8-bit library outside UTF mode.
fn octal<U: CodeUnit>(rep: &[U], at: usize, first: u32, pat: &Pattern<'_, U>) -> (r: (
    Esc,
    usize,
))
    requires
        at <= rep@.len(),
        first <= 9,
    ensures
        at <= r.1 <= rep@.len(),
{
    units_len(rep);
    let mut ptr = at;
    let mut c = first;
    let mut more: u32 = 0;
    while more < 2
        invariant
            rep@.len() <= isize::MAX,
            at <= ptr <= rep@.len(),
            more <= 2,
            c <= 639,
            more == 0 ==> c <= 9,
            more == 1 ==> c <= 79,
        decreases 2 - more,
    {
        let Some(d) = octal_value(unit(rep, ptr)) else {
            break;
        };
        c = c * 8 + d;
        ptr += 1;
        more += 1;
    }
    if c > 0xff && (pat.extra & EXTRA_PYTHON_OCTAL != 0 || (!pat.utf && U::WIDTH == Width::W8)) {
        return (Esc::Error, ptr);
    }
    if pat.extra & EXTRA_NO_BS0 != 0 && c == 0 && more == 0 {
        return (Esc::Error, ptr);
    }
    (Esc::Data(c), ptr)
}

/// Upstream's `find_text_end`: from `ptr`, the unescaped `}` (or `:` when
/// `last` is false) that ends a `${n:+..}`/`${n:-..}` text, skipping
/// nested `${`. `Ok` is its position; `Err` is the code and position of
/// the failure. Both are at or after `ptr`, inside the replacement (a
/// missing brace is reported at its end).
fn find_text_end<U: CodeUnit>(rep: &[U], at: usize, last: bool, pat: &Pattern<'_, U>) -> (r:
    Result<usize, (i32, usize)>)
    requires
        at <= rep@.len(),
    ensures
        r matches Ok(p) ==> at <= p < rep@.len(),
        r matches Err((_, p)) ==> at <= p <= rep@.len(),
{
    units_len(rep);
    let mut ptr = at;
    let mut nest: usize = 0;
    let mut literal = false;
    while ptr < rep.len()
        invariant
            rep@.len() <= isize::MAX,
            at <= ptr <= rep@.len(),
            nest <= ptr,
        decreases rep@.len() - ptr,
    {
        if literal {
            if unit_is(rep, ptr, b'\\') && unit_is(rep, ptr + 1, b'E') {
                literal = false;
                ptr += 1;
            }
        } else if unit_is(rep, ptr, b'}') {
            if nest == 0 {
                return Ok(ptr);
            }
            nest -= 1;
        } else if unit_is(rep, ptr, b':') && !last && nest == 0 {
            return Ok(ptr);
        } else if unit_is(rep, ptr, b'$') {
            if unit_is(rep, ptr + 1, b'{') {
                nest += 1;
                ptr += 1;
            }
        } else if unit_is(rep, ptr, b'\\') {
            if unit_is(rep, ptr + 1, b'L') || unit_is(rep, ptr + 1, b'l') || unit_is(rep, ptr + 1, b'U') || unit_is(
                rep,
                ptr + 1,
                b'u',
            ) {
                ptr += 2;
                continue;
            }
            let (esc, after) = check_escape(rep, ptr + 1, pat);
            match esc {
                Esc::Error => return Err((codes::ERROR_BADREPESCAPE, after)),
                Esc::Code(b'Q') => literal = true,
                Esc::Data(_) | Esc::Code(b'b') | Esc::Code(b'v') | Esc::Code(b'E') | Esc::G
                | Esc::Group(_) => {},
                Esc::Code(_) => return Err((codes::ERROR_BADREPESCAPE, after)),
            }
            ptr = after;
            continue;
        }
        ptr += 1;
    }
    Err((codes::ERROR_REPMISSINGBRACE, ptr))
}

/// Case forcing in effect (upstream's `case_state`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct CaseState {
    to_case: i32,
    single_char: bool,
}

const NO_CASE: CaseState = CaseState { to_case: CASE_NONE, single_char: false };

/// Upstream's `pessimistic_case_inflation`: the guess at how much a case
/// callout grows `len` units, when the buffer has already overflowed.
fn pessimistic_case_inflation(len: usize) -> (r: usize)
    ensures
        r == len / 8 + 10,
{
    proof {
        assert(len >> 3usize == len / 8) by (bit_vector);
    }
    (len >> 3) + 10
}

/// Writes `src` into `output` at `at` when it fits whole
/// (`output.get_mut(at..at + src.len())`, then `copy_from_slice`), and
/// says whether it did.
///
/// Trusted (verus/theorems/EN5.md, S-s3-17): `<[T]>::copy_from_slice`,
/// which vstd does not specify.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
fn write_at<U: CodeUnit>(output: &mut [U], at: usize, src: &[U]) -> (r: bool)
    requires
        at + src@.len() <= usize::MAX,
    ensures
        r == (at + src@.len() <= old(output)@.len()),
        r ==> final(output)@ == old(output)@.subrange(0, at as int) + src@ + old(output)@.subrange(
            at + src@.len(),
            old(output)@.len() as int,
        ),
        !r ==> final(output)@ == old(output)@,
{
    match output.get_mut(at..at + src.len()) {
        Some(dst) => {
            dst.copy_from_slice(src);
            true
        },
        None => false,
    }
}

/// `s[from..to]`.
fn units_range<U>(s: &[U], from: usize, to: usize) -> (r: &[U])
    requires
        from <= to <= s@.len(),
    ensures
        r@ == s@.subrange(from as int, to as int),
{
    vstd::slice::slice_subrange(s, from, to)
}

/// Upstream's `default_substitute_case_callout`: case-forces `input` into
/// `output` (writing what fits), updating `state`, and returns the length
/// the result needs.
fn default_case<U: CodeUnit>(
    input: &[U],
    output: &mut [U],
    state: &mut CaseState,
    pat: &Pattern<'_, U>,
) -> (r: usize)
    ensures
        final(output)@.len() == old(output)@.len(),
{
    units_len(input);
    units_len(&*output);
    if input.is_empty() {
        return 0;
    }
    let (mut next_to_upper, rest_to_upper) = match state.to_case {
        CASE_LOWER => (false, false),
        CASE_UPPER => (true, true),
        CASE_TITLE_FIRST => {
            state.to_case = CASE_LOWER;
            (true, false)
        },
        CASE_REVERSE_TITLE_FIRST => {
            state.to_case = CASE_UPPER;
            (false, true)
        },
        _ => return 0,
    };
    let single_char = state.single_char;
    if single_char {
        state.to_case = CASE_NONE;
    }
    let mut pos = 0;
    let mut out = 0;
    let mut overflow = false;
    let mut written: usize = 0;
    while pos < input.len()
        invariant
            output@.len() <= isize::MAX,
            pos <= input@.len() <= isize::MAX,
            out <= output@.len() <= isize::MAX,
            output@.len() == old(output)@.len(),
        decreases input@.len() - pos,
    {
        let (mut ch, len) = case_char_at(input, pos, pat.utf);
        pos += len;
        if (pat.utf || pat.ucp) && ch >= 128 {
            ch = case::substitute_case(ch, next_to_upper);
        } else if ch <= 0xff {
            let class = if next_to_upper {
                Cbit::Upper
            } else {
                Cbit::Lower
            };
            if !pat.in_cbits(class, ch) {
                ch = pat.table(FCC_OFFSET, ch) as u32;
            }
        }
        // Outside UTF mode upstream stores the result in one code unit, so
        // a non-UTF UCP character that changes to one above the width's
        // largest unit (0xff in the 8-bit library) is truncated.
        let mut temp = [pat.nul; 6];
        let n = encode_char(ch, pat.utf, pat.nul, &mut temp);
        if !overflow && write_at(output, out, units_range(&temp, 0, n)) {
            out += n;
        } else {
            overflow = true;
        }
        written = written.saturating_add(n);
        next_to_upper = rest_to_upper;
        if single_char {
            let rest: &[U] = if pos <= input.len() {
                units_range(input, pos, input.len())
            } else {
                &[]
            };
            if !overflow {
                write_at(output, out, rest);
            }
            return written.saturating_add(rest.len());
        }
    }
    written
}

/// `memmove` of `len` units from `from` to `to` within `buf`
/// (`<[T]>::copy_within`); both ranges must be inside it.
///
/// Trusted (verus/theorems/EN5.md, S-s3-17): `copy_within`, which vstd
/// does not specify.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
fn copy_within<U: CodeUnit>(buf: &mut [U], from: usize, len: usize, to: usize)
    requires
        from + len <= old(buf)@.len(),
        to + len <= old(buf)@.len(),
    ensures
        final(buf)@.len() == old(buf)@.len(),
{
    buf.copy_within(from..from + len, to);
}

/// `memmove` of `len` units from `from` to `to` within `buf`.
fn move_within<U: CodeUnit>(buf: &mut [U], from: usize, len: usize, to: usize) -> (r: Result<
    (),
    Fail,
>)
    ensures
        final(buf)@.len() == old(buf)@.len(),
        r is Err ==> r == Err::<(), Fail>(INTERNAL),
{
    let fits_from = match from.checked_add(len) {
        Some(end) => end <= buf.len(),
        None => false,
    };
    let fits_to = match to.checked_add(len) {
        Some(end) => end <= buf.len(),
        None => false,
    };
    if !fits_from || !fits_to {
        return Err(INTERNAL);
    }
    copy_within(buf, from, len, to);
    Ok(())
}

/// The capacity-checked output (upstream's `CHECKMEMCPY` protocol): it
/// writes into the caller's buffer until something does not fit, then
/// either fails (`PCRE2_ERROR_NOMEMORY`) or, with
/// [`SUBSTITUTE_OVERFLOW_LENGTH`], stops writing and counts the units
/// still needed.
#[derive(Debug)]
struct Output<'b, U> {
    buf: &'b mut [U],
    /// Units written (upstream's `buff_offset`).
    offset: usize,
    overflowed: bool,
    /// Units needed beyond the buffer, once overflowed.
    extra: usize,
    overflow_length: bool,
}

impl<U: CodeUnit> Output<'_, U> {
    /// The output is consistent: what was written is inside the buffer.
    spec fn wf(&self) -> bool {
        self.offset <= self.buf@.len()
    }

    /// The units the output needs so far: those written, or, once it has
    /// overflowed, the whole buffer and the units beyond it.
    spec fn needed(&self) -> int {
        if self.overflowed {
            self.buf@.len() + self.extra
        } else {
            self.offset as int
        }
    }

    /// The buffer's units after what was written.
    spec fn room(&self) -> int {
        self.buf@.len() - self.offset
    }

    /// Room left (upstream's `lengthleft`).
    fn left(&self) -> (r: usize)
        ensures
            r == (if self.wf() {
                self.room()
            } else {
                0
            }),
    {
        self.buf.len().saturating_sub(self.offset)
    }

    /// Writes `from` after what was written, or, when it does not fit,
    /// fails or starts counting. Either way the units needed grow by
    /// exactly `from`'s length, and nothing is written outside the
    /// buffer or over what was written.
    fn copy(&mut self, from: &[U]) -> (r: Result<(), Fail>)
        ensures
            final(self).buf@.len() == old(self).buf@.len(),
            final(self).overflow_length == old(self).overflow_length,
            old(self).wf() ==> final(self).wf(),
            old(self).overflowed ==> final(self).overflowed,
            r is Ok && old(self).wf() ==> final(self).needed() == old(self).needed()
                + from@.len(),
            r is Ok && !final(self).overflowed ==> final(self).buf@ == old(self).buf@.subrange(
                0,
                old(self).offset as int,
            ) + from@ + old(self).buf@.subrange(
                old(self).offset + from@.len(),
                old(self).buf@.len() as int,
            ),
            final(self).buf@.subrange(0, old(self).offset as int) == old(self).buf@.subrange(
                0,
                old(self).offset as int,
            ) || old(self).offset > old(self).buf@.len(),
            r matches Err(e) ==> e == TOOLARGE || e == INTERNAL || (e == NOROOM
                && !old(self).overflow_length),
    {
        let len = from.len();
        if self.overflowed {
            self.extra = match self.extra.checked_add(len) {
                Some(x) => x,
                None => return Err(TOOLARGE),
            };
        } else if self.left() < len {
            if !self.overflow_length {
                return Err(NOROOM);
            }
            self.overflowed = true;
            self.extra = len - self.left();
        } else {
            if self.offset > self.buf.len() {
                return Err(INTERNAL);
            }
            let end = self.offset + len;
            if !write_at(self.buf, self.offset, from) {
                return Err(INTERNAL);
            }
            proof {
                assert(self.buf@.subrange(0, old(self).offset as int) =~= old(self).buf@.subrange(
                    0,
                    old(self).offset as int,
                ));
            }
            self.offset = end;
        }
        Ok(())
    }

    /// Accounts for `needed` units a case transformation just wrote at
    /// `offset` (upstream's `CHECKCASECPY_BASE`): before an overflow, the
    /// units needed grow by exactly `needed`.
    fn advance(&mut self, needed: usize) -> (r: Result<(), Fail>)
        ensures
            final(self).buf@ == old(self).buf@,
            final(self).overflow_length == old(self).overflow_length,
            old(self).wf() ==> final(self).wf(),
            old(self).overflowed ==> final(self).overflowed,
            r is Ok && old(self).wf() && !old(self).overflowed ==> final(self).needed() == old(
                self,
            ).needed() + needed,
            r matches Err(e) ==> e == NOROOM && !old(self).overflow_length,
    {
        units_len(&*self.buf);
        let left = self.left();
        if left < needed {
            if !self.overflow_length {
                return Err(NOROOM);
            }
            self.overflowed = true;
            self.extra = needed - left;
        } else {
            self.offset += needed;
        }
        Ok(())
    }

    /// Copies `from` case-forced by the default rules
    /// (`CHECKCASECPY_DEFAULT`).
    fn copy_cased(&mut self, from: &[U], state: &mut CaseState, pat: &Pattern<'_, U>) -> (r:
        Result<(), Fail>)
        ensures
            final(self).buf@.len() == old(self).buf@.len(),
            final(self).overflow_length == old(self).overflow_length,
            old(self).wf() ==> final(self).wf(),
            old(self).overflowed ==> final(self).overflowed,
    {
        let overflowed = self.overflowed;
        let start = if self.offset < self.buf.len() {
            self.offset
        } else {
            self.buf.len()
        };
        let needed = if overflowed {
            default_case(from, &mut [], state, pat)
        } else {
            match self.buf.get_mut(start..) {
                Some(out) => default_case(from, out, state, pat),
                None => return Err(INTERNAL),
            }
        };
        if overflowed {
            self.extra = match self.extra.checked_add(needed) {
                Some(x) => x,
                None => return Err(TOOLARGE),
            };
            return Ok(());
        }
        self.advance(needed)
    }
}


// The matcher and callouts wrappers (below, outside `verus!`), opaque
// (verus/theorems/CB3.md, S-s3-18).
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(U)]
#[allow(missing_debug_implementations, unreachable_pub)]
pub struct ExMatcherRef<'m, U: CodeUnit>(MatcherRef<'m, U>);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(U)]
#[allow(missing_debug_implementations, unreachable_pub)]
pub struct ExCalloutsRef<'m, 'c, U>(CalloutsRef<'m, 'c, U>);

/// One match from `start` (`Matcher::run`).
///
/// Trusted (verus/theorems/CB3.md, S-s3-18): the caller's `dyn Matcher`.
#[verifier::external_body]
#[inline(always)]
fn matcher_run<U: CodeUnit>(m: &mut MatcherRef<'_, U>, start: usize, options: u32) -> i32 {
    m.0.run(start, options)
}

/// The ovector after the last match (`Matcher::ovector`).
///
/// Trusted (verus/theorems/CB3.md, S-s3-18): the caller's `dyn Matcher`.
#[verifier::external_body]
#[inline(always)]
fn matcher_ovector<'a, U: CodeUnit>(m: &'a MatcherRef<'_, U>) -> &'a [usize] {
    m.0.ovector()
}

/// The last match's mark (`Matcher::mark`).
///
/// Trusted (verus/theorems/CB3.md, S-s3-18): the caller's `dyn Matcher`.
#[verifier::external_body]
#[inline(always)]
fn matcher_mark<'a, U: CodeUnit>(m: &'a MatcherRef<'_, U>) -> Option<&'a [U]> {
    m.0.mark()
}

/// A substitute callout is set.
///
/// Trusted (verus/theorems/CB3.md, S-s3-18): reads the opaque callouts.
#[verifier::external_body]
#[inline(always)]
fn has_substitute_callout<U>(c: &CalloutsRef<'_, '_, U>) -> bool {
    c.0.substitute.is_some()
}

/// A case callout is set.
///
/// Trusted (verus/theorems/CB3.md, S-s3-18): reads the opaque callouts.
#[verifier::external_body]
#[inline(always)]
fn has_case_callout<U>(c: &CalloutsRef<'_, '_, U>) -> bool {
    c.0.case.is_some()
}

/// Calls the substitute callout (0 when none is set).
///
/// Trusted (verus/theorems/CB3.md, S-s3-18): the caller's `dyn FnMut`.
#[verifier::external_body]
#[inline(always)]
fn call_substitute<U>(c: &mut CalloutsRef<'_, '_, U>, block: &CalloutBlock<'_, U>) -> i32 {
    match c.0.substitute.as_mut() {
        Some(f) => f(block),
        None => 0,
    }
}

/// Calls the case callout over `buf` (`usize::MAX`, failure, when none
/// is set). It writes only inside `buf`.
///
/// Trusted (verus/theorems/CB3.md, S-s3-18): the caller's `dyn FnMut`,
/// under its contract (it writes nothing outside the output range it is
/// given).
#[verifier::external_body]
#[inline(always)]
fn call_case<U>(
    c: &mut CalloutsRef<'_, '_, U>,
    buf: &mut [U],
    input: CaseInput<'_, U>,
    output: Range<usize>,
    to_case: i32,
) -> (r: usize)
    ensures
        final(buf)@.len() == old(buf)@.len(),
{
    match c.0.case.as_mut() {
        Some(f) => f(buf, input, output, to_case),
        None => usize::MAX,
    }
}

/// Upstream's `do_case_copy`: case-forces the `input_len` units at the
/// start of `region` in place through the caller's case callout, which
/// only knows lower, upper and title case, so `\l` and `\l\U` are done a
/// character at a time. `region` is the rest of the output buffer; the
/// buffers the callout sees overlap exactly as upstream's do. Returns the
/// length the result needs, or `usize::MAX` if the callout failed. The
/// first character's loop ends: each round offers it more room, up to
/// what the region has.
fn do_case_copy<U: CodeUnit>(
    region: &mut [U],
    input_len: usize,
    state: &mut CaseState,
    utf: bool,
    callouts: &mut CalloutsRef<'_, '_, U>,
) -> (r: Result<usize, Fail>)
    ensures
        final(region)@.len() == old(region)@.len(),
{
    let output_cap = region.len();
    if input_len > output_cap {
        return Err(INTERNAL);
    }
    let (ch1_to_case, rest_to_case) = match state.to_case {
        CASE_LOWER | CASE_UPPER | CASE_TITLE_FIRST => {
            if !state.single_char {
                let input = CaseInput::InPlace { start: 0, len: input_len };
                let rc = call_case(callouts, region, input, 0..output_cap, state.to_case);
                if state.to_case == CASE_TITLE_FIRST {
                    state.to_case = CASE_LOWER;
                }
                return Ok(rc);
            }
            (state.to_case, CASE_NONE)
        },
        CASE_REVERSE_TITLE_FIRST => (CASE_LOWER, CASE_UPPER),
        _ => return Err(INTERNAL),
    };

    // The first character (a whole surrogate pair in UTF-16) is copied
    // out: its transformation is written where it was, possibly growing
    // over the rest.
    let input = units_range(region, 0, input_len);
    let (_, ch1_len) = case_char_at(input, 0, utf);
    let ch1_len = if ch1_len < input_len {
        ch1_len
    } else {
        input_len
    };
    if input.is_empty() {
        return Err(INTERNAL);
    }
    let mut ch1 = [input[0]; 6];
    if ch1_len > 6 || !write_at(&mut ch1, 0, units_range(region, 0, ch1_len)) {
        return Err(INTERNAL);
    }
    let ch1 = units_range(&ch1, 0, ch1_len);
    let mut rest = ch1_len;
    let rest_len = input_len - ch1_len;
    let max_ch1_cap = output_cap - rest_len;
    let mut ch1_cap = ch1_len;
    let mut ch1_overflow = false;
    let rc: usize;
    loop
        invariant
            ch1_cap <= max_ch1_cap,
            output_cap == old(region)@.len(),
            region@.len() == output_cap,
        decreases max_ch1_cap - ch1_cap,
    {
        let r = call_case(callouts, region, CaseInput::Copy(ch1), 0..ch1_cap, ch1_to_case);
        if r == usize::MAX {
            return Ok(r);
        }
        if r <= ch1_cap {
            rc = r;
            break;
        }
        if r > max_ch1_cap {
            ch1_overflow = true;
            rc = r;
            break;
        }
        // Move the rest right to make room, and offer what was asked
        // for. ch1_cap grows each time and is bounded by max_ch1_cap.
        move_within(region, rest, rest_len, r)?;
        rest = r;
        ch1_cap = r;
    }

    let rc2 = if rest_to_case == CASE_NONE {
        if !ch1_overflow {
            move_within(region, rest, rest_len, rc)?;
        }
        state.to_case = CASE_NONE;
        rest_len
    } else {
        let output = if ch1_overflow {
            0..0
        } else {
            rc..output_cap
        };
        let input = CaseInput::InPlace { start: rest, len: rest_len };
        let mut rc2 = call_case(callouts, region, input, output, rest_to_case);
        if rc2 == usize::MAX {
            return Ok(rc2);
        }
        // If the first character did not fit, the total must still say
        // "does not fit", even if the rest shrank.
        if ch1_overflow && rc2 < rest_len {
            rc2 = rest_len;
        }
        state.to_case = CASE_UPPER;
        rc2
    };
    Ok(rc.saturating_add(rc2))
}

/// Upstream's `DELAYEDFORCECASE`: with a case callout, case forcing is
/// applied to everything written since `start` when the forcing changes
/// or the replacement ends. Nothing is written outside the buffer.
fn delayed_force_case<U: CodeUnit>(
    out: &mut Output<'_, U>,
    state: &mut CaseState,
    start: (usize, usize),
    utf: bool,
    callouts: &mut CalloutsRef<'_, '_, U>,
) -> (r: Result<(), Fail>)
    ensures
        final(out).buf@.len() == old(out).buf@.len(),
        final(out).overflow_length == old(out).overflow_length,
        old(out).wf() ==> final(out).wf(),
        old(out).overflowed ==> final(out).overflowed,
{
    let (start_offset, start_extra) = start;
    let written = match out.offset.checked_sub(start_offset) {
        Some(a) => a,
        None => return Err(INTERNAL),
    };
    let extra = match out.extra.checked_sub(start_extra) {
        Some(e) => e,
        None => return Err(INTERNAL),
    };
    let outstanding = match written.checked_add(extra) {
        Some(o) => o,
        None => return Err(INTERNAL),
    };
    if outstanding == 0 {
        return Ok(());
    }
    if out.overflowed {
        let guess = pessimistic_case_inflation(outstanding);
        out.extra = match out.extra.checked_add(guess) {
            Some(x) => x,
            None => return Err(TOOLARGE),
        };
        return Ok(());
    }
    out.offset = start_offset;
    let needed = match out.buf.get_mut(start_offset..) {
        Some(region) => do_case_copy(region, outstanding, state, utf, callouts)?,
        None => return Err(INTERNAL),
    };
    if needed == usize::MAX {
        return Err(CASEERROR);
    }
    out.advance(needed)
}

/// What [`next_match`] says to do after a match.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Next {
    /// No further match is possible.
    Done,
    /// Match again from `start` with the extra match `options`
    /// (`PCRE2_NOTEMPTY_ATSTART` after an empty match).
    At {
        /// The next start offset.
        start: usize,
        /// The options to add.
        options: u32,
    },
    /// A non-empty match that did not advance (`\K` in a lookbehind):
    /// match again, without extra options, one character after `offset`
    /// ([`bumpalong`]).
    Bump {
        /// Where the match ended.
        offset: usize,
    },
}

/// Upstream's `pcre2_next_match` rule: given the last match's return code
/// `rc`, its start offset, its ovector pair 0 and the subject length,
/// where the next match of a global iteration starts.
pub fn next_match(rc: i32, start_offset: usize, pair0: (usize, usize), subject_len: usize) -> (r: Next)
    ensures
        r matches Next::Bump { offset } ==> offset < subject_len,
        r matches Next::At { start, .. } ==> start == pair0.1,
{
    if rc < 0 {
        return Next::Done;
    }
    let (start, end) = pair0;
    if start != start_offset && end == start_offset {
        if start_offset >= subject_len {
            return Next::Done;
        }
        return Next::Bump { offset: end };
    }
    if start == end {
        if start >= subject_len {
            return Next::Done;
        }
        return Next::At { start: end, options: NOTEMPTY_ATSTART };
    }
    Next::At { start: end, options: 0 }
}

/// Upstream's `do_bumpalong`: the offset one character after `offset`
/// (which is inside `subject`), treating CRLF as one character when the
/// newline convention `newline` includes it.
pub fn bumpalong<U: CodeUnit>(subject: &[U], offset: usize, newline: u32, utf: bool) -> (r: usize)
    requires
        offset < subject@.len(),
    ensures
        offset < r <= subject@.len(),
{
    units_len(subject);
    if unit_is(subject, offset, b'\r') && unit_is(subject, offset + 1, b'\n') && matches!(
        newline,
        NEWLINE_CRLF | NEWLINE_ANY | NEWLINE_ANYCRLF
    ) {
        return offset + 2;
    }
    forward_char(subject, offset + 1, utf)
}


/// A group to substitute: by number, or by name (resolved against the
/// name table).
#[derive(Clone, Copy, Debug)]
#[verifier::allow(autoderive_clone_without_spec)]
enum Target<'n, U> {
    Number(usize),
    Name(&'n [U]),
}

/// Upstream's `pcre2_substitute` after the C layer's argument checks: the
/// partial-matching and UTF checks of the replacement, the start offset,
/// then the global loop, and the result's length (see
/// [`Substituted::length`]).
// Nested `if`s, not a let chain, which Verus does not support.
#[allow(clippy::collapsible_if)]
fn substitute_in<U: CodeUnit>(
    regex: &Regex<U>,
    req: &Request<'_, U>,
    buffer: &mut [U],
    matcher: MatcherRef<'_, U>,
    callouts: CalloutsRef<'_, '_, U>,
) -> (r: Substituted)
    ensures
        req.options & (PARTIAL_HARD | PARTIAL_SOFT) != 0 && req.options
            & SUBSTITUTE_REPLACEMENT_ONLY == 0 ==> r.rc == codes::ERROR_INTERNAL
            || (r.rc == codes::ERROR_BADOPTION && r.length == UNSET),
{
    let Some(pat) = Pattern::new(regex) else {
        return Substituted::error(codes::ERROR_INTERNAL);
    };
    let options = req.options;
    if options & (PARTIAL_HARD | PARTIAL_SOFT) != 0 && options & SUBSTITUTE_REPLACEMENT_ONLY == 0 {
        return Substituted::error(codes::ERROR_BADOPTION);
    }
    if pat.utf && options & NO_UTF_CHECK == 0 {
        if let Err(e) = U::validate(req.replacement) {
            return Substituted { rc: e.code, length: UNSET, utf_error_offset: Some(e.offset) };
        }
    }
    if req.start_offset > req.subject.len() {
        return Substituted::error(codes::ERROR_BADOFFSET);
    }
    let mut out = Output {
        buf: buffer,
        offset: 0,
        overflowed: false,
        extra: 0,
        overflow_length: options & SUBSTITUTE_OVERFLOW_LENGTH != 0,
    };
    let mut run = Run {
        pat,
        req,
        sub_options: options & SUBSTITUTE_OPTIONS,
        partial: options & (PARTIAL_HARD | PARTIAL_SOFT) != 0,
        matcher,
        callouts,
        escaped_literal: false,
    };
    match run.all(&mut out, options & !SUBSTITUTE_OPTIONS) {
        Ok(subs) => {
            if out.overflowed {
                match out.buf.len().checked_add(out.extra) {
                    Some(needed) => Substituted {
                        rc: codes::ERROR_NOMEMORY,
                        length: needed,
                        utf_error_offset: None,
                    },
                    None => Substituted::error(codes::ERROR_TOOLARGEREPLACE),
                }
            } else {
                Substituted {
                    rc: subs,
                    // The terminating NUL was written, so offset >= 1.
                    length: out.offset.saturating_sub(1),
                    utf_error_offset: None,
                }
            }
        },
        Err(Fail::Exit(rc)) => Substituted::error(rc),
        Err(Fail::At(rc, at)) => Substituted { rc, length: at, utf_error_offset: None },
    }
}

/// Copies `text` to `out`, case-forced by the default rules when forcing
/// is on and there is no case callout (which applies later instead).
fn emit<U: CodeUnit>(
    out: &mut Output<'_, U>,
    text: &[U],
    f: &mut Forcing,
    case_callout: bool,
    pat: &Pattern<'_, U>,
) -> (r: Result<(), Fail>)
    ensures
        final(out).buf@.len() == old(out).buf@.len(),
        final(out).overflow_length == old(out).overflow_length,
        old(out).wf() ==> final(out).wf(),
{
    if f.state.to_case != CASE_NONE && !case_callout {
        out.copy_cased(text, &mut f.state, pat)
    } else {
        out.copy(text)
    }
}

/// A parsed `$` item (see [`Run::dollar_item`]).
#[derive(Clone, Copy, Debug)]
#[verifier::allow(autoderive_clone_without_spec)]
struct DollarItem<'n, U> {
    /// The group; `None` for `${*MARK}`.
    target: Option<Target<'n, U>>,
    /// `+`, `-` or 0.
    special: u8,
    /// The set (or default) text and the unset text, as replacement
    /// offsets.
    texts: [(usize, usize); 2],
    /// The position after the item.
    end: usize,
}

/// One substitution call's state.
#[verifier::reject_recursive_types(U)]
struct Run<'a, 'r, 'm, 'k, 'c, U: CodeUnit> {
    pat: Pattern<'r, U>,
    req: &'a Request<'a, U>,
    sub_options: u32,
    partial: bool,
    matcher: MatcherRef<'m, U>,
    callouts: CalloutsRef<'k, 'c, U>,
    /// Inside `\Q..\E`. As upstream, this carries over from one
    /// substitution to the next.
    escaped_literal: bool,
}

/// The case forcing of one substitution: the state and, with a case
/// callout, where the text it applies to starts (output offset, extra).
#[derive(Clone, Copy, Debug)]
struct Forcing {
    state: CaseState,
    start: (usize, usize),
}

/// The work left in the replacement scan: the current text from `ptr`,
/// and every text the nesting stack returns to.
spec fn work(stack: Seq<(usize, usize)>, ptr: int, repend: int) -> int {
    stacked(stack) + (repend - ptr)
}

/// The texts the nesting stack returns to, in units.
spec fn stacked(stack: Seq<(usize, usize)>) -> int
    decreases stack.len(),
{
    if stack.len() == 0 {
        0
    } else {
        stacked(stack.drop_last()) + (stack.last().1 - stack.last().0)
    }
}

impl<U: CodeUnit> Run<'_, '_, '_, '_, '_, U> {
    fn has(&self, option: u32) -> bool {
        self.sub_options & option != 0
    }

    fn ovector_at(&self, i: usize) -> usize {
        match matcher_ovector(&self.matcher).get(i) {
            Some(v) => *v,
            None => UNSET,
        }
    }

    fn ovector_pairs(&self) -> (r: usize)
        ensures
            r * 2 <= usize::MAX,
    {
        matcher_ovector(&self.matcher).len() / 2
    }

    /// The global loop. Returns the number of substitutions after the
    /// output (with its NUL) is complete or has overflowed. It ends: each
    /// round is one more substitution, and there are at most `i32::MAX`.
    fn all(&mut self, out: &mut Output<'_, U>, options: u32) -> (r: Result<i32, Fail>)
        requires
            old(out).wf(),
        ensures
            final(out).wf(),
            final(out).buf@.len() == old(out).buf@.len(),
            r matches Ok(n) ==> n >= 0,
    {
        let mut options = options;
        let subject = self.req.subject;
        let replacement_only = self.has(SUBSTITUTE_REPLACEMENT_ONLY);
        let mut start = self.req.start_offset;
        let mut goptions = 0;
        let mut existing = self.req.existing;
        let mut saved = (0usize, 0usize);
        let mut subs: i32 = 0;

        if !replacement_only {
            match subject.get(..start) {
                Some(s) => out.copy(s)?,
                None => return Err(INTERNAL),
            }
        }
        loop
            invariant
                out.wf(),
                out.buf@.len() == old(out).buf@.len(),
                0 <= subs,
            decreases i32::MAX - subs,
        {
            let rc = match existing.take() {
                Some(rc) => rc,
                None => matcher_run(&mut self.matcher, start, options | goptions),
            };
            if self.pat.utf {
                options |= NO_UTF_CHECK;
            }
            if rc == codes::ERROR_NOMATCH {
                break;
            }
            if rc < 0 {
                return Err(Fail::Exit(rc));
            }
            let m0 = self.ovector_at(0);
            let m1 = self.ovector_at(1);
            // \K ending a match before it starts, or starting it before
            // the start offset, is not supported.
            if m1 < m0 || m0 < start {
                return Err(Fail::Exit(codes::ERROR_BADSUBSPATTERN));
            }
            // Each match must advance, or be empty after a non-empty one.
            if subs > 0 && !(m1 > saved.1 || (m1 == m0 && saved.1 > saved.0 && m1 == saved.1)) {
                return Err(Fail::Exit(codes::ERROR_INTERNAL_DUPMATCH));
            }
            saved = (m0, m1);
            if subs == i32::MAX {
                return Err(Fail::Exit(codes::ERROR_TOOMANYREPLACE));
            }
            subs += 1;

            let pairs_set = if rc == 0 {
                u32::try_from(self.ovector_pairs()).unwrap_or(u32::MAX)
            } else {
                rc.unsigned_abs()
            };
            if !replacement_only {
                match subject.get(start..m0) {
                    Some(s) => out.copy(s)?,
                    None => return Err(INTERNAL),
                }
            }
            let sub_start = (out.offset, out.extra);

            if self.has(SUBSTITUTE_LITERAL) {
                out.copy(self.req.replacement)?;
            } else {
                self.replace(out)?;
            }

            if has_substitute_callout(&self.callouts) {
                self.substitute_callout(out, sub_start, (m0, m1), pairs_set, subs)?;
            }

            if !self.has(SUBSTITUTE_GLOBAL) {
                start = m1;
                break;
            }
            match next_match(rc, start, (m0, m1), subject.len()) {
                Next::At { start: s, options } => {
                    start = s;
                    goptions = options;
                },
                // A bumpalong would need m0 < start, refused above.
                Next::Bump { .. } | Next::Done => {
                    start = m1;
                    break;
                },
            }
        }
        if !replacement_only {
            match subject.get(start..) {
                Some(s) => out.copy(s)?,
                None => return Err(INTERNAL),
            }
        }
        out.copy(&[self.pat.nul])?;
        Ok(subs)
    }

    /// The substitute callout after one replacement; `sub_start` is the
    /// output position (offset, extra) where the replacement began.
    fn substitute_callout(
        &mut self,
        out: &mut Output<'_, U>,
        sub_start: (usize, usize),
        matched: (usize, usize),
        oveccount: u32,
        subs: i32,
    ) -> (r: Result<(), Fail>)
        requires
            old(out).wf(),
            matched.0 <= matched.1,
            subs >= 1,
        ensures
            final(out).wf(),
            final(out).buf@.len() == old(out).buf@.len(),
    {
        let (m0, m1) = matched;
        let old_len = m1 - m0;
        if out.overflowed {
            // The callout cannot run without the output, so assume the
            // larger of accepting and rejecting the substitution.
            let new_len = (out.offset.saturating_sub(sub_start.0)).saturating_add(
                out.extra.saturating_sub(sub_start.1),
            );
            if old_len > new_len {
                out.extra = match out.extra.checked_add(old_len - new_len) {
                    Some(x) => x,
                    None => return Err(TOOLARGE),
                };
            }
            return Ok(());
        }
        if !has_substitute_callout(&self.callouts) {
            return Ok(());
        }
        let output: &[U] = match out.buf.get(..out.offset) {
            Some(o) => o,
            None => return Err(INTERNAL),
        };
        let block = CalloutBlock {
            input: self.req.subject,
            output,
            output_offsets: [sub_start.0, out.offset],
            ovector: matcher_ovector(&self.matcher),
            oveccount,
            subscount: subs.unsigned_abs(),
        };
        let rc = call_substitute(&mut self.callouts, &block);
        if rc != 0 {
            // Rejected: put back the matched text instead. (An offset past
            // the current one is unreachable: the replacement only adds.)
            if sub_start.0 > out.offset {
                return Err(INTERNAL);
            }
            out.offset = sub_start.0;
            if !self.has(SUBSTITUTE_REPLACEMENT_ONLY) {
                match self.req.subject.get(m0..m1) {
                    Some(s) => out.copy(s)?,
                    None => return Err(INTERNAL),
                }
            }
            if rc < 0 {
                self.sub_options &= !SUBSTITUTE_GLOBAL;
            }
        }
        Ok(())
    }

    /// Copies `text`, case-forced by the default rules when forcing is on
    /// and there is no case callout (which applies later).
    fn emit(&mut self, out: &mut Output<'_, U>, text: &[U], f: &mut Forcing) -> (r: Result<
        (),
        Fail,
    >)
        ensures
            final(out).buf@.len() == old(out).buf@.len(),
            old(out).wf() ==> final(out).wf(),
    {
        emit(out, text, f, has_case_callout(&self.callouts), &self.pat)
    }

    /// Changes the case forcing to `new`, first applying a case callout to
    /// the text the old forcing covered.
    fn set_forcing(&mut self, out: &mut Output<'_, U>, f: &mut Forcing, new: CaseState) -> (r:
        Result<(), Fail>)
        ensures
            final(out).buf@.len() == old(out).buf@.len(),
            old(out).wf() ==> final(out).wf(),
    {
        if has_case_callout(&self.callouts) && f.state.to_case != CASE_NONE {
            delayed_force_case(out, &mut f.state, f.start, self.pat.utf, &mut self.callouts)?;
        }
        f.state = new;
        f.start = (out.offset, out.extra);
        Ok(())
    }

    /// Upstream's `pcre2_substring_length_bynumber` on the current match.
    fn group_length(&self, group: usize) -> (r: Result<usize, i32>) {
        if group > self.pat.top_bracket {
            return Err(codes::ERROR_NOSUBSTRING);
        }
        if group >= self.ovector_pairs() {
            return Err(codes::ERROR_UNAVAILABLE);
        }
        let left = self.ovector_at(group * 2);
        let right = self.ovector_at(group * 2 + 1);
        if left == UNSET {
            return Err(codes::ERROR_UNSET);
        }
        let len = self.req.subject.len();
        if left > len || right > len {
            return Err(codes::ERROR_INVALIDOFFSET);
        }
        Ok(right.saturating_sub(left))
    }

    /// The group a name refers to: of the groups with that name in the
    /// ovector, the first that is set, else the first; `None` if no group
    /// has the name. The table is walked as `Regex::names` reads it:
    /// whole entries of `name_entry_size` units, each the group number
    /// (two big-endian bytes in the 8-bit library, one unit in the
    /// others) then the NUL-padded name; an entry whose number does not
    /// fit a `u16` is skipped.
    fn group_by_name(&self, name: &[U]) -> Option<usize> {
        let pairs = self.ovector_pairs();
        let mut first: Option<usize> = None;
        let mut group: Option<usize> = None;
        let re = self.pat.regex;
        // Units the group number takes (upstream's `IMM2_SIZE`).
        let head: usize = if U::WIDTH == Width::W8 {
            2
        } else {
            1
        };
        let size = usize::try_from(re.info_current().name_entry_size).unwrap_or(0);
        if size > head {
            let table = re.name_table();
            let mut at: usize = 0;
            while at <= table.len() && size <= table.len() - at
                invariant
                    head <= 2,
                    head < size,
                decreases table@.len() - at,
            {
                let entry = units_range(table, at, at + size);
                // The group number, unit by unit as `n * 256 + u`.
                let mut num: u32 = 0;
                let mut fits = true;
                let mut j = 0;
                while j < head
                    invariant
                        head <= 2,
                        head < entry@.len(),
                    decreases head - j,
                {
                    num = match num.checked_mul(256) {
                        Some(n) => match n.checked_add(entry[j].value()) {
                            Some(n) => n,
                            None => {
                                fits = false;
                                break;
                            },
                        },
                        None => {
                            fits = false;
                            break;
                        },
                    };
                    j += 1;
                }
                if fits && num <= u16::MAX as u32 {
                    // The name runs to its first NUL inside the entry.
                    let mut end = head;
                    while end < entry.len() && entry[end].value() != 0
                        invariant
                            head <= end <= entry@.len(),
                        decreases entry@.len() - end,
                    {
                        end += 1;
                    }
                    if slices_equal(units_range(entry, head, end), name) {
                        let ng = num as usize;
                        if first.is_none() {
                            first = Some(ng);
                        }
                        if ng < pairs {
                            if group.is_none() {
                                group = Some(ng);
                            }
                            if self.ovector_at(ng * 2) != UNSET {
                                group = Some(ng);
                                break;
                            }
                        }
                    }
                }
                at += size;
            }
        }
        match group {
            Some(g) => Some(g),
            None => first,
        }
    }

    /// The highest group from `top` down that is set in the ovector, or 0
    /// (`(1..=top).rev().find(..)`).
    fn last_set_group(&self, top: usize) -> (r: usize)
        ensures
            r <= top,
    {
        let mut g = top;
        while g >= 1
            invariant
                g <= top,
            decreases g,
        {
            if self.ovector_at(g.saturating_mul(2)) != UNSET {
                return g;
            }
            g -= 1;
        }
        0
    }

    /// Scans the replacement once for the current match. It ends: each
    /// step consumes replacement text, and a nested text is shorter than
    /// the item it comes from ([`work`]).
    // The scan is upstream's single loop.
    #[allow(clippy::too_many_lines)]
    fn replace(&mut self, out: &mut Output<'_, U>) -> (r: Result<(), Fail>)
        requires
            old(out).wf(),
        ensures
            final(out).wf(),
            final(out).buf@.len() == old(out).buf@.len(),
    {
        units_len(self.req.replacement);
        let replacement = self.req.replacement;
        let extended = self.has(SUBSTITUTE_EXTENDED);
        let mut stack = [(0usize, 0usize); NEST_LIMIT];
        let mut depth: usize = 0;
        let mut f = Forcing { state: NO_CASE, start: (0, 0) };
        let mut ptr = 0;
        let mut repend = replacement.len();

        loop
            invariant
                out.wf(),
                out.buf@.len() == old(out).buf@.len(),
                replacement@.len() <= isize::MAX,
                ptr <= repend <= replacement@.len(),
                depth <= NEST_LIMIT,
                forall|i: int|
                    #![trigger stack@[i]]
                    0 <= i < depth as int ==> stack@[i].0 <= stack@[i].1 && stack@[i].1
                        <= replacement@.len(),
            decreases work(stack@.subrange(0, depth as int), ptr as int, repend as int), depth,
        {
            proof {
                lemma_stacked_nonneg(stack@.subrange(0, depth as int));
            }
            if ptr >= repend {
                if depth == 0 {
                    break;
                }
                let ghost pre = stack@.subrange(0, depth as int);
                depth -= 1;
                proof {
                    assert(pre.drop_last() =~= stack@.subrange(0, depth as int));
                    assert(pre.last() == stack@[depth as int]);
                }
                match stack.get(depth) {
                    Some(top) => {
                        ptr = top.0;
                        repend = top.1;
                    },
                    None => return Err(INTERNAL),
                }
                continue;
            }
            let rep: &[U] = match replacement.get(..repend) {
                Some(r) => r,
                None => return Err(INTERNAL),
            };
            proof {
                assert(rep@.len() == repend);
            }

            if self.escaped_literal {
                if unit_is(rep, ptr, b'\\') && unit_is(rep, ptr + 1, b'E') {
                    self.escaped_literal = false;
                    ptr += 2;
                    continue;
                }
                ptr = self.literal(out, rep, ptr, &mut f)?;
                continue;
            }

            // What the item at ptr substitutes, once parsed.
            let mut special = 0u8;
            let mut texts = [(0usize, 0usize); 2];
            let target: Target<'_, U>;

            if unit_is(rep, ptr, b'$') {
                ptr += 1;
                let next = match unit(rep, ptr) {
                    Some(v) => ascii(v),
                    None => return Err(Fail::At(codes::ERROR_BADREPLACEMENT, ptr)),
                };
                if next == b'$' {
                    ptr = self.literal(out, rep, ptr, &mut f)?;
                    continue;
                }
                if next == b'&' {
                    ptr += 1;
                    target = Target::Number(0);
                } else if next == b'`' || next == b'\'' {
                    ptr += 1;
                    let m0 = self.ovector_at(0);
                    let m1 = self.ovector_at(1);
                    let span = if next == b'`' {
                        0..m0
                    } else {
                        if self.partial {
                            return Err(Fail::At(codes::ERROR_PARTIALSUBS, ptr));
                        }
                        m1..self.req.subject.len()
                    };
                    let text: &[U] = match self.req.subject.get(span) {
                        Some(t) => t,
                        None => return Err(INTERNAL),
                    };
                    self.emit(out, text, &mut f)?;
                    continue;
                } else if next == b'_' {
                    ptr += 1;
                    if self.partial {
                        return Err(Fail::At(codes::ERROR_PARTIALSUBS, ptr));
                    }
                    self.emit(out, self.req.subject, &mut f)?;
                    continue;
                } else if next == b'+' && !unit_is(rep, ptr + 1, b'{') {
                    ptr += 1;
                    let top = self.pat.top_bracket;
                    let group = if top == 0 {
                        if !self.has(SUBSTITUTE_UNKNOWN_UNSET) {
                            return Err(Fail::At(codes::ERROR_NOSUBSTRING, ptr));
                        }
                        0
                    } else {
                        if self.ovector_pairs() < top.saturating_add(1) {
                            return Err(Fail::At(codes::ERROR_UNAVAILABLE, ptr));
                        }
                        self.last_set_group(top)
                    };
                    if group == 0 {
                        if self.has(SUBSTITUTE_UNSET_EMPTY) {
                            continue;
                        }
                        return Err(Fail::At(codes::ERROR_UNSET, ptr));
                    }
                    target = Target::Number(group);
                } else {
                    let item = self.dollar_item(rep, ptr)?;
                    ptr = item.end;
                    special = item.special;
                    texts = item.texts;
                    match item.target {
                        Some(t) => target = t,
                        None => {
                            // ${*MARK}
                            if let Some(mark) = matcher_mark(&self.matcher) {
                                let case_callout = has_case_callout(&self.callouts);
                                emit(out, mark, &mut f, case_callout, &self.pat)?;
                            }
                            continue;
                        },
                    }
                }
            } else if extended && unit_is(rep, ptr, b'\\') {
                let after_backslash = match unit(rep, ptr + 1) {
                    Some(v) => ascii(v),
                    None => 0,
                };
                let forcing = if after_backslash == b'L' {
                    Some((CASE_LOWER, false, 2usize))
                } else if after_backslash == b'l' {
                    if ptr + 4 < repend && unit_is(rep, ptr + 2, b'\\') && unit_is(rep, ptr + 3, b'U') {
                        // Perl's \l\U: first lower, rest upper.
                        Some((CASE_REVERSE_TITLE_FIRST, false, 4))
                    } else {
                        Some((CASE_LOWER, true, 2))
                    }
                } else if after_backslash == b'U' {
                    Some((CASE_UPPER, false, 2))
                } else if after_backslash == b'u' {
                    if ptr + 4 < repend && unit_is(rep, ptr + 2, b'\\') && unit_is(rep, ptr + 3, b'L') {
                        // Perl's \u\L: title case.
                        Some((CASE_TITLE_FIRST, false, 4))
                    } else {
                        Some((CASE_TITLE_FIRST, true, 2))
                    }
                } else {
                    None
                };
                if let Some((to_case, single_char, len)) = forcing {
                    ptr += len;
                    let new = CaseState { to_case, single_char };
                    self.set_forcing(out, &mut f, new)?;
                    continue;
                }
                let (esc, after) = check_escape(rep, ptr + 1, &self.pat);
                ptr = after;
                match esc {
                    Esc::Error => return Err(Fail::At(codes::ERROR_BADREPESCAPE, ptr)),
                    Esc::Code(b'E') => {
                        self.set_forcing(out, &mut f, NO_CASE)?;
                        continue;
                    },
                    Esc::Code(b'Q') => {
                        self.escaped_literal = true;
                        continue;
                    },
                    Esc::Data(_) | Esc::Code(b'b') | Esc::Code(b'v') => {
                        let ch = match esc {
                            Esc::Data(c) => c,
                            Esc::Code(b'b') => 0x08,
                            _ => 0x0b,
                        };
                        let nul = self.pat.nul;
                        let mut temp = [nul; 6];
                        let n = encode_char(ch, self.pat.utf, nul, &mut temp);
                        self.emit(out, units_range(&temp, 0, n), &mut f)?;
                        continue;
                    },
                    Esc::G => {
                        // \g<name>; check_escape stopped at the '<'.
                        if !unit_is(rep, ptr, b'<') {
                            return Err(Fail::At(codes::ERROR_BADREPESCAPE, ptr));
                        }
                        let name_start = ptr + 1;
                        let name_end = match self.pat.read_name(rep, name_start) {
                            Ok(e) => e,
                            Err(at) => return Err(Fail::At(codes::ERROR_BADREPESCAPE, at)),
                        };
                        if !unit_is(rep, name_end, b'>') {
                            return Err(Fail::At(codes::ERROR_BADREPESCAPE, name_end));
                        }
                        ptr = name_end + 1;
                        target = Target::Name(units_range(rep, name_start, name_end));
                    },
                    Esc::Group(n) => {
                        target = Target::Number(usize::try_from(n).unwrap_or(usize::MAX));
                    },
                    Esc::Code(_) => return Err(Fail::At(codes::ERROR_BADREPESCAPE, ptr)),
                }
            } else {
                ptr = self.literal(out, rep, ptr, &mut f)?;
                continue;
            }

            // GROUP_SUBSTITUTE
            let group = match target {
                Target::Number(n) => n,
                Target::Name(name) => match self.group_by_name(name) {
                    Some(g) => g,
                    None => {
                        if self.has(SUBSTITUTE_UNKNOWN_UNSET) {
                            self.pat.top_bracket.saturating_add(1)
                        } else {
                            return Err(Fail::At(codes::ERROR_NOSUBSTRING, ptr));
                        }
                    },
                },
            };
            let is_set = match self.group_length(group) {
                Ok(_) => true,
                Err(rc0) => {
                    let mut rc = rc0;
                    if rc == codes::ERROR_NOSUBSTRING && self.has(SUBSTITUTE_UNKNOWN_UNSET) {
                        rc = codes::ERROR_UNSET;
                    }
                    if rc != codes::ERROR_UNSET {
                        return Err(Fail::At(rc, ptr));
                    }
                    if special == 0 {
                        if self.has(SUBSTITUTE_UNSET_EMPTY) {
                            continue;
                        }
                        return Err(Fail::At(rc, ptr));
                    }
                    false
                },
            };
            if special != 0 && !(special == b'-' && is_set) {
                // Reprocess the set text, the unset text, or the default.
                let text = if special == b'+' && !is_set {
                    texts[1]
                } else {
                    texts[0]
                };
                if depth >= NEST_LIMIT {
                    return Err(Fail::At(codes::ERROR_BADREPLACEMENT, ptr));
                }
                let ghost pre = stack@.subrange(0, depth as int);
                proof {
                    lemma_work_push(pre, ptr as int, repend as int, text.0 as int, text.1 as int);
                }
                stack[depth] = (ptr, repend);
                depth += 1;
                proof {
                    assert(stack@.subrange(0, depth as int) =~= pre.push((ptr, repend)));
                }
                ptr = text.0;
                repend = text.1;
                continue;
            }
            let from = self.ovector_at(group.saturating_mul(2));
            let to = self.ovector_at(group.saturating_mul(2).saturating_add(1));
            let text: &[U] = match self.req.subject.get(from..to) {
                Some(t) => t,
                None => &[],
            };
            self.emit(out, text, &mut f)?;
        }

        if has_case_callout(&self.callouts) && f.state.to_case != CASE_NONE {
            delayed_force_case(out, &mut f.state, f.start, self.pat.utf, &mut self.callouts)?;
        }
        Ok(())
    }

    /// Copies the character at `ptr` (upstream's `LOADLITERAL`) and returns
    /// the position after it, which is past `ptr` and inside `rep`.
    fn literal(&mut self, out: &mut Output<'_, U>, rep: &[U], ptr: usize, f: &mut Forcing) -> (r:
        Result<usize, Fail>)
        requires
            ptr < rep@.len(),
            old(out).wf(),
        ensures
            final(out).wf(),
            final(out).buf@.len() == old(out).buf@.len(),
            r matches Ok(e) ==> ptr < e <= rep@.len(),
    {
        let (_, len) = char_at(rep, ptr, self.pat.utf);
        let end = if ptr + len < rep.len() {
            ptr + len
        } else {
            rep.len()
        };
        self.emit(out, units_range(rep, ptr, end), f)?;
        Ok(end)
    }

    /// Parses a `$` item other than the one-character specials, from
    /// `ptr` (after the `$`): `$n`, `${n}`, `$name`, `${name}`,
    /// `$<name>`, `${*MARK}`, and in extended mode `${n:-text}` and
    /// `${n:+set:unset}`. Its end is past `ptr`, inside `rep`, and its
    /// texts lie between them.
    fn dollar_item<'n>(&self, rep: &'n [U], at: usize) -> (r: Result<DollarItem<'n, U>, Fail>)
        requires
            at <= rep@.len(),
        ensures
            r matches Ok(item) ==> {
                &&& at < item.end <= rep@.len()
                &&& item.special != 0 ==> {
                    &&& at <= item.texts[0].0 <= item.texts[0].1 < item.end
                    &&& (item.texts[1] == (0usize, 0usize) || at <= item.texts[1].0
                        <= item.texts[1].1 < item.end)
                }
                &&& item.special == 0 ==> item.texts[0] == (0usize, 0usize) && item.texts[1] == (
                    0usize,
                    0usize,
                )
            },
    {
        units_len(rep);
        let mut ptr = at;
        let mut next = unit(rep, ptr);
        let mut inparens = false;
        let mut inangle = false;
        let mut star = false;
        if unit_is(rep, ptr, b'{') {
            ptr += 1;
            next = match unit(rep, ptr) {
                Some(v) => Some(v),
                None => return Err(Fail::At(codes::ERROR_BADREPLACEMENT, ptr)),
            };
            inparens = true;
        } else if unit_is(rep, ptr, b'<') {
            ptr += 1;
            next = match unit(rep, ptr) {
                Some(v) => Some(v),
                None => return Err(Fail::At(codes::ERROR_BADREPLACEMENT, ptr)),
            };
            inangle = true;
        }
        if !inangle && unit_is(rep, ptr, b'*') {
            ptr += 1;
            next = match unit(rep, ptr) {
                Some(v) => Some(v),
                None => return Err(Fail::At(codes::ERROR_BADREPLACEMENT, ptr)),
            };
            star = true;
        }

        let digit = if !star && !inangle {
            digit_value(next)
        } else {
            None
        };
        let target = match digit {
            Some(d) => {
                let mut group = d as usize;
                ptr += 1;
                while let Some(d) = digit_value(unit(rep, ptr))
                    invariant
                        at < ptr <= rep@.len(),
                        rep@.len() <= isize::MAX,
                    decreases rep@.len() - ptr,
                {
                    group = group.saturating_mul(10).saturating_add(d as usize);
                    if group > self.pat.top_bracket {
                        if self.has(SUBSTITUTE_UNKNOWN_UNSET) {
                            ptr += 1;
                            while digit_value(unit(rep, ptr)).is_some()
                                invariant
                                    at < ptr <= rep@.len(),
                                    rep@.len() <= isize::MAX,
                                decreases rep@.len() - ptr,
                            {
                                ptr += 1;
                            }
                            break;
                        }
                        return Err(Fail::At(codes::ERROR_NOSUBSTRING, ptr));
                    }
                    ptr += 1;
                }
                Target::Number(group)
            },
            None => {
                let start = ptr;
                ptr = match self.pat.read_name(rep, start) {
                    Ok(e) => e,
                    Err(e) => return Err(Fail::At(codes::ERROR_BADREPLACEMENT, e)),
                };
                Target::Name(units_range(rep, start, ptr))
            },
        };

        let mut special = 0u8;
        let mut texts = [(0usize, 0usize); 2];
        if inparens {
            if self.has(SUBSTITUTE_EXTENDED) && !star && ptr + 2 < rep.len() && unit_is(
                rep,
                ptr,
                b':',
            ) {
                ptr += 1;
                special = match unit(rep, ptr) {
                    Some(v) => ascii(v),
                    None => return Err(INTERNAL),
                };
                if special != b'+' && special != b'-' {
                    return Err(Fail::At(codes::ERROR_BADSUBSTITUTION, ptr));
                }
                ptr += 1;
                let text1_start = ptr;
                ptr = match find_text_end(rep, ptr, special == b'-', &self.pat) {
                    Ok(p) => p,
                    Err((rc, at)) => return Err(Fail::At(rc, at)),
                };
                texts[0] = (text1_start, ptr);
                if special == b'+' && unit_is(rep, ptr, b':') {
                    ptr += 1;
                    let text2_start = ptr;
                    ptr = match find_text_end(rep, ptr, true, &self.pat) {
                        Ok(p) => p,
                        Err((rc, at)) => return Err(Fail::At(rc, at)),
                    };
                    texts[1] = (text2_start, ptr);
                }
            } else if !unit_is(rep, ptr, b'}') {
                return Err(Fail::At(codes::ERROR_REPMISSINGBRACE, ptr));
            }
            ptr += 1;
        }
        if inangle {
            if !unit_is(rep, ptr, b'>') {
                return Err(Fail::At(codes::ERROR_BADREPLACEMENT, ptr));
            }
            ptr += 1;
        }

        let target = if star {
            match target {
                Target::Name(name) if is_text(name, b"MARK") => None,
                _ => return Err(Fail::At(codes::ERROR_BADREPLACEMENT, ptr)),
            }
        } else {
            Some(target)
        };
        Ok(DollarItem { target, special, texts, end: ptr })
    }
}

/// The stacked texts are never negative work.
proof fn lemma_stacked_nonneg(s: Seq<(usize, usize)>)
    requires
        forall|i: int| #![trigger s[i]] 0 <= i < s.len() ==> s[i].0 <= s[i].1,
    ensures
        stacked(s) >= 0,
    decreases s.len(),
{
    if s.len() > 0 {
        assert forall|i: int|
            #![trigger s.drop_last()[i]]
            0 <= i < s.drop_last().len() implies s.drop_last()[i].0 <= s.drop_last()[i].1 by {
            assert(s.drop_last()[i] == s[i]);
        }
        lemma_stacked_nonneg(s.drop_last());
        assert(s.last() == s[s.len() - 1]);
    }
}

/// Pushing the rest of the current text and moving into a nested text
/// that is no longer than what was consumed lowers the work left.
proof fn lemma_work_push(s: Seq<(usize, usize)>, ptr: int, repend: int, t0: int, t1: int)
    requires
        0 <= ptr <= usize::MAX,
        0 <= repend <= usize::MAX,
    ensures
        work(s.push((ptr as usize, repend as usize)), t0, t1) == work(s, ptr, repend) + (t1 - t0),
{
    assert(s.push((ptr as usize, repend as usize)).drop_last() =~= s);
}

} // verus!

/// The caller's matcher (`&mut dyn Matcher`), carried through verified
/// code as an opaque value.
struct MatcherRef<'m, U: CodeUnit>(&'m mut dyn Matcher<U>);

/// The caller's callouts (`&mut Callouts`), carried through verified code
/// as an opaque value.
struct CalloutsRef<'m, 'c, U>(&'m mut Callouts<'c, U>);

/// Upstream's `pcre2_substitute` after the C layer's argument checks (see
/// the module docs). The caller writes [`Substituted::length`] to
/// `*blength` and, for its own match data, `rc` to the match data's
/// return code.
///
/// Every length and offset (the buffer, `*blength`, the replacement error
/// offset, the callouts' offsets) is in code units of `U`. A shell: the
/// body is [`substitute_in`], over the opaque matcher and callouts.
pub fn substitute<U: CodeUnit>(
    regex: &Regex<U>,
    req: &Request<'_, U>,
    buffer: &mut [U],
    matcher: &mut dyn Matcher<U>,
    callouts: &mut Callouts<'_, U>,
) -> Substituted {
    substitute_in(
        regex,
        req,
        buffer,
        MatcherRef(matcher),
        CalloutsRef(callouts),
    )
}

#[cfg(test)]
mod tests;

// Kani harnesses for this file's seams (`make kani`); never part of a
// build.
#[cfg(kani)]
#[path = "kani/substitute.rs"]
mod kani_proofs;
