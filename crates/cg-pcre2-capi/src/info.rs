//! `pcre2_pattern_info` (design 5.3): the facts of a compiled pattern, read
//! from the `Regex`'s [`Info`](cg_pcre2::Info) and name table, at every
//! code-unit width (design 4.9 rule 7).
//!
//! The argument order is upstream's (`pcre2_pattern_info.c`): a NULL
//! `where` asks for the size of a known key's answer before the code
//! pointer is looked at; then NULL code is `PCRE2_ERROR_NULL`, a pointer
//! without the code magic word `PCRE2_ERROR_BADMAGIC` (a code object of
//! another width `PCRE2_ERROR_BADMODE`), and an unknown key
//! `PCRE2_ERROR_BADOPTION`, each without writing. The limit keys write
//! `UINT32_MAX` and return `PCRE2_ERROR_UNSET` when the pattern set no
//! limit, as upstream does.
//!
//! `NAMETABLE` and `FIRSTBITMAP` point into the code block itself, as
//! upstream's do, so they stay valid as long as that block (or that
//! bytewise copy) does. The name table is in code units of the width
//! (`NAMEENTRYSIZE` counts units). `SIZE` is the length of the block, which is
//! exactly what a bytewise copy needs (`code.rs`, #224); `FRAMESIZE` and
//! `JITSIZE` are cg-pcre2's own numbers (design 2).
//!
//! `cg_pcre2_pattern_flags` is a cg-pcre2 addition (`CG_PCRE2_0`): the facts
//! upstream keeps in the code's private `flags` and no key reports.

use core::ffi::{c_int, c_void};
use core::mem::size_of;
use core::ptr;

use cg_pcre2::options::CodeUnitKind;
use cg_pcre2::{Info, codes};

use crate::code::{CCode, Code, CodeRef, mode_in, resolve_in};
use crate::guard;
use crate::object::{self, CWhere, where_write};
use crate::width::{self, Unit};
use vstd::prelude::*;

verus! {

// cg-pcre2's `Info` and its `Literals` are specified by cg-pcre2 itself
// (options.rs, inside `verus!` since IN1), which capi sees through the crate.

// PCRE2_INFO_* keys (pcre2.h).
const INFO_ALLOPTIONS: u32 = 0;
const INFO_ARGOPTIONS: u32 = 1;
const INFO_BACKREFMAX: u32 = 2;
const INFO_BSR: u32 = 3;
const INFO_CAPTURECOUNT: u32 = 4;
const INFO_FIRSTCODEUNIT: u32 = 5;
const INFO_FIRSTCODETYPE: u32 = 6;
const INFO_FIRSTBITMAP: u32 = 7;
const INFO_HASCRORLF: u32 = 8;
const INFO_JCHANGED: u32 = 9;
const INFO_JITSIZE: u32 = 10;
const INFO_LASTCODEUNIT: u32 = 11;
const INFO_LASTCODETYPE: u32 = 12;
const INFO_MATCHEMPTY: u32 = 13;
const INFO_MATCHLIMIT: u32 = 14;
const INFO_MAXLOOKBEHIND: u32 = 15;
const INFO_MINLENGTH: u32 = 16;
const INFO_NAMECOUNT: u32 = 17;
const INFO_NAMEENTRYSIZE: u32 = 18;
const INFO_NAMETABLE: u32 = 19;
const INFO_NEWLINE: u32 = 20;
/// Also `PCRE2_INFO_RECURSIONLIMIT`, its obsolete synonym.
const INFO_DEPTHLIMIT: u32 = 21;
const INFO_SIZE: u32 = 22;
const INFO_HASBACKSLASHC: u32 = 23;
const INFO_FRAMESIZE: u32 = 24;
const INFO_HEAPLIMIT: u32 = 25;
const INFO_EXTRAOPTIONS: u32 = 26;

} // verus!

verus! {

/// The size of the answer to a known key, for a NULL `where`: the keys
/// are exactly 0 to 26, and each key's size is that of what [`answer`]
/// writes for it: a `size_t` for `JITSIZE`, `SIZE` and `FRAMESIZE`, a
/// pointer for `FIRSTBITMAP` and `NAMETABLE`, and a `uint32_t` for the
/// rest.
fn answer_size(what: u32) -> (r: Option<usize>)
    ensures
        r == (if what == INFO_JITSIZE || what == INFO_SIZE || what == INFO_FRAMESIZE {
            Some(size_of::<usize>())
        } else if what == INFO_FIRSTBITMAP || what == INFO_NAMETABLE {
            Some(size_of::<*const u8>())
        } else if what <= INFO_EXTRAOPTIONS {
            Some(size_of::<u32>())
        } else {
            None::<usize>
        }),
{
    Some(match what {
        INFO_ALLOPTIONS | INFO_ARGOPTIONS | INFO_BACKREFMAX | INFO_BSR | INFO_CAPTURECOUNT
        | INFO_DEPTHLIMIT | INFO_EXTRAOPTIONS | INFO_FIRSTCODETYPE | INFO_FIRSTCODEUNIT
        | INFO_HASBACKSLASHC | INFO_HASCRORLF | INFO_HEAPLIMIT | INFO_JCHANGED
        | INFO_LASTCODETYPE | INFO_LASTCODEUNIT | INFO_MATCHEMPTY | INFO_MATCHLIMIT
        | INFO_MAXLOOKBEHIND | INFO_MINLENGTH | INFO_NAMEENTRYSIZE | INFO_NAMECOUNT
        | INFO_NEWLINE => size_of::<u32>(),
        INFO_FIRSTBITMAP | INFO_NAMETABLE => size_of::<*const u8>(),
        INFO_JITSIZE | INFO_SIZE | INFO_FRAMESIZE => size_of::<usize>(),
        _ => return None,
    })
}

} // verus!

/// Where the name table pointer of a pattern without names points: any
/// valid address does (upstream's points just past its code block), and
/// nothing may be read through it. A `u32`, so it is aligned for every
/// width's units.
static EMPTY_NAME_TABLE: u32 = 0;

verus! {

/// What one key writes to `where`.
#[derive(Debug, PartialEq, Eq)]
enum Answer {
    /// A `uint32_t`.
    U32(u32),
    /// A limit the pattern did not set: `UINT32_MAX` is written and
    /// `PCRE2_ERROR_UNSET` returned.
    Unset,
    /// A `size_t`.
    Size(usize),
    /// A `const uint8_t *` (`FIRSTBITMAP`) or `PCRE2_SPTR` (`NAMETABLE`).
    Ptr(*const u8),
}

/// A resolved code object's facts (`code.regex().info()`): its full
/// compile's, so a fast-tier pattern tiers up (the study's and the
/// literal facts' keys).
#[inline(always)]
fn info_of<'b, U: Unit>(code: &'b CodeRef<'_, U>) -> &'b Info {
    code.regex().info()
}

/// A resolved code object's facts without tiering up
/// (`code.regex().info_current()`): for the keys whose answer is the same
/// either way (`cg_pcre2::same_basics`).
#[inline(always)]
fn basics_of<'b, U: Unit>(code: &'b CodeRef<'_, U>) -> &'b Info {
    code.regex().info_current()
}

/// `PCRE2_MATCH_INVALID_UTF` if `pcre2_jit_compile` set it on `code`
/// (the header's record, `jit.rs`'s `record`), else 0. Upstream sets the
/// option in the pattern's `overall_options` (`ALLOPTIONS`) and leaves its
/// `compile_options` (`ARGOPTIONS`) as they were.
fn set_by_jit<U: Unit>(code: &CodeRef<'_, U>) -> u32 {
    if crate::code::header_modes(code.header()) & crate::jit::JIT_INVALID_UTF != 0 {
        cg_pcre2::options::MATCH_INVALID_UTF
    } else {
        0
    }
}

/// The `ARGOPTIONS` bits that the pattern compiled again for
/// `pcre2_jit_compile`'s `PCRE2_MATCH_INVALID_UTF` gained: that option,
/// and `PCRE2_UTF` where the caller's options had none (`jit.rs`'s
/// `ARG_NO_UTF`, a `(*UTF)` pattern). 0 where `pcre2_jit_compile` set
/// nothing.
fn arg_gained<U: Unit>(code: &CodeRef<'_, U>) -> u32 {
    let modes = crate::code::header_modes(code.header());
    if modes & crate::jit::JIT_INVALID_UTF == 0 {
        0
    } else if modes & crate::jit::ARG_NO_UTF != 0 {
        cg_pcre2::options::MATCH_INVALID_UTF | cg_pcre2::options::UTF
    } else {
        cg_pcre2::options::MATCH_INVALID_UTF
    }
}

/// The first code unit bitmap's address inside the code block, or NULL
/// (`code.first_bitmap().map_or(ptr::null(), |b| b.as_ptr())`).
///
/// Trusted (S-cr7): code.rs's accessor, outside verus!; the pointer goes
/// to C.
#[verifier::external_body]
#[inline(always)]
fn first_bitmap_ptr<U: Unit>(code: &CodeRef<'_, U>) -> *const u8 {
    code.first_bitmap().map_or(ptr::null(), |b| b.as_ptr())
}

/// The name table's address inside the code block, or a valid address
/// nothing may be read through for a pattern without names.
///
/// Trusted (S-cr7): code.rs's accessor, outside verus!, and the static's
/// address; the pointer goes to C.
#[verifier::external_body]
#[inline(always)]
fn name_table_ptr<U: Unit>(code: &CodeRef<'_, U>) -> *const u8 {
    if code.name_table().is_empty() {
        (&raw const EMPTY_NAME_TABLE).cast()
    } else {
        code.name_table().as_ptr().cast()
    }
}

/// The code block's size (`code.size()`, `PCRE2_INFO_SIZE`).
#[inline(always)]
fn code_size<U: Unit>(code: &CodeRef<'_, U>) -> usize {
    code.size()
}

/// The size of a backtracking frame (`size_of::<cg_pcre2::vm::Frame>()`).
#[inline(always)]
fn frame_size() -> usize {
    size_of::<cg_pcre2::vm::Frame>()
}

/// A limit the pattern set, or [`Answer::Unset`].
fn limit(l: Option<u32>) -> (r: Answer)
    ensures
        l is None <==> r is Unset,
{
    match l {
        Some(n) => Answer::U32(n),
        None => Answer::Unset,
    }
}

/// A flag as a `uint32_t`: 0 or 1.
fn flag(b: bool) -> (r: u32)
    ensures
        r == if b { 1u32 } else { 0u32 },
{
    if b { 1 } else { 0 }
}

/// The answer to `what` for `code`, or `None` for an unknown key: the
/// keys are exactly [`answer_size`]'s.
fn answer<U: Unit>(code: &CodeRef<'_, U>, what: u32) -> (r: Option<Answer>)
    ensures
        r is Some <==> what <= INFO_EXTRAOPTIONS,
{
    use Answer::{Ptr, Size, U32};
    // Only the study's keys (ALLOPTIONS, whose PCRE2_ANCHORED the study may
    // add, the first and last code units, JCHANGED, MATCHEMPTY and MINLENGTH)
    // tier a fast-tier pattern up; FIRSTBITMAP is the code block's.
    let info = basics_of(code);
    Some(match what {
        INFO_ALLOPTIONS => U32(info_of(code).all_options | set_by_jit(code)),
        INFO_ARGOPTIONS => U32(info.arg_options & !arg_gained(code)),
        INFO_BACKREFMAX => U32(info.backref_max),
        INFO_BSR => U32(info.bsr),
        INFO_CAPTURECOUNT => U32(info.capture_count),
        INFO_DEPTHLIMIT => limit(info.depth_limit),
        INFO_EXTRAOPTIONS => U32(info.extra_options),
        INFO_FIRSTCODETYPE => U32(match info_of(code).first_code_type {
            CodeUnitKind::None => 0,
            CodeUnitKind::Fixed => 1,
            CodeUnitKind::StartOfLine => 2,
        }),
        INFO_FIRSTCODEUNIT => U32(match info_of(code).first_code_type {
            CodeUnitKind::Fixed => info_of(code).first_code_unit,
            _ => 0,
        }),
        INFO_FIRSTBITMAP => Ptr(first_bitmap_ptr(code)),
        // cg-pcre2 has no per-pattern frame: a backtracking frame has one size
        // and captures go on the undo trail (design 4.3).
        INFO_FRAMESIZE => Size(if info.frame_size != 0 {
            info.frame_size
        } else {
            frame_size()
        }),
        INFO_HASBACKSLASHC => U32(flag(info.has_backslash_c)),
        INFO_HASCRORLF => U32(flag(info.has_cr_or_lf)),
        INFO_HEAPLIMIT => limit(info.heap_limit),
        INFO_JCHANGED => U32(flag(info_of(code).jchanged)),
        // 0 until pcre2_jit_compile records a mode, then non-zero (ABI-008).
        INFO_JITSIZE => Size(crate::jit::jit_size(code)),
        INFO_LASTCODETYPE => U32(match info_of(code).last_code_type {
            CodeUnitKind::Fixed => 1,
            _ => 0,
        }),
        INFO_LASTCODEUNIT => U32(match info_of(code).last_code_type {
            CodeUnitKind::Fixed => info_of(code).last_code_unit,
            _ => 0,
        }),
        INFO_MATCHEMPTY => U32(flag(info_of(code).match_empty)),
        INFO_MATCHLIMIT => limit(info.match_limit),
        INFO_MAXLOOKBEHIND => U32(info.max_lookbehind),
        INFO_MINLENGTH => U32(info_of(code).min_length),
        INFO_NAMEENTRYSIZE => U32(info.name_entry_size),
        INFO_NAMECOUNT => U32(info.name_count),
        INFO_NAMETABLE => Ptr(name_table_ptr(code)),
        INFO_NEWLINE => U32(info.newline),
        INFO_SIZE => Size(code_size(code)),
        _ => return None,
    })
}

/// `pcre2_pattern_info`'s body, in upstream's order: a NULL `where` with
/// a known key gives the answer's size without looking at `code`; then
/// NULL `code` is `PCRE2_ERROR_NULL`, a foreign one
/// `PCRE2_ERROR_BADMAGIC` (another width's `PCRE2_ERROR_BADMODE`,
/// [`crate::code::mode_in`]), and an unknown key `PCRE2_ERROR_BADOPTION`,
/// none of them writing; otherwise the answer goes to `where`, and a limit
/// the pattern did not set writes `UINT32_MAX` and returns
/// `PCRE2_ERROR_UNSET`.
///
/// # Safety
///
/// `w` is the token of `where_` ([`object::c_where`]'s contract) for the
/// key `what`.
// Verus does not support the let chain clippy asks for.
#[allow(clippy::collapsible_if)]
unsafe fn pattern_info_in<U: Unit>(
    code: *const Code<U>,
    what: u32,
    where_: *mut c_void,
    Tracked(c): Tracked<&CCode<U>>,
    Tracked(w): Tracked<&CWhere>,
) -> (r: c_int)
    requires
        c.ptr() == code,
        w.addr() == where_@.addr,
    ensures
        where_@.addr == 0 && what <= INFO_EXTRAOPTIONS ==> r > 0,
        !(where_@.addr == 0 && what <= INFO_EXTRAOPTIONS) && code@.addr == 0 ==> r == codes::ERROR_NULL,
        !(where_@.addr == 0 && what <= INFO_EXTRAOPTIONS) && code@.addr != 0 && !c.is_live() ==> r
            == crate::code::refusal::<U>(*c),
{
    broadcast use vstd::raw_ptr::axiom_ptr_mut_from_data;

    if where_.is_null() {
        if let Some(size) = answer_size(what) {
            proof {
                broadcast use vstd::layout::layout_of_primitives, vstd::layout::layout_of_references_and_pointers_for_sized_types;
            }
            return c_int::try_from(size).unwrap_or(codes::ERROR_INTERNAL);
        }
    }
    let code = match resolve_in(code, Tracked(c)) {
        Ok(cr) => cr,
        Err(e) => return mode_in(code, e, Tracked(c)),
    };
    let Some(answer) = answer(&code, what) else {
        return codes::ERROR_BADOPTION;
    };
    // A known key with a NULL `where` returned its size above.
    if where_.is_null() {
        return codes::ERROR_INTERNAL;
    }
    // Each write is unaligned: upstream does not require alignment
    // either, and nothing else refers to `where` during the call.
    match answer {
        Answer::U32(n) => {
            // SAFETY: the caller contract above, for this key's type.
            unsafe { where_write(where_.cast::<u32>(), n, Tracked(w)) };
            0
        },
        Answer::Unset => {
            // SAFETY: the caller contract above, for this key's type.
            unsafe { where_write(where_.cast::<u32>(), u32::MAX, Tracked(w)) };
            codes::ERROR_UNSET
        },
        Answer::Size(n) => {
            // SAFETY: the caller contract above, for this key's type.
            unsafe { where_write(where_.cast::<usize>(), n, Tracked(w)) };
            0
        },
        Answer::Ptr(p) => {
            // SAFETY: the caller contract above, for this key's type.
            unsafe { where_write(where_.cast::<*const u8>(), p, Tracked(w)) };
            0
        },
    }
}

/// `CG_PCRE2_FIRSTCASELESS` (pcre2.h, cg-pcre2 additions): the first code unit
/// is matched caselessly.
const CG_PCRE2_FIRSTCASELESS: u32 = 0x1;
/// `CG_PCRE2_LASTCASELESS`: the last code unit is matched caselessly.
const CG_PCRE2_LASTCASELESS: u32 = 0x2;

/// The `cg_pcre2_pattern_flags` bits of `code`. Each caseless bit is set only
/// when the matching code unit type is 1 (a fixed unit), as upstream's
/// `PCRE2_FIRSTCASELESS` and `PCRE2_LASTCASELESS` are.
fn pattern_flags<U: Unit>(code: &CodeRef<'_, U>) -> (r: u32)
    ensures
        r & !(CG_PCRE2_FIRSTCASELESS | CG_PCRE2_LASTCASELESS) == 0,
{
    let info = info_of(code);
    let mut flags = 0;
    if info.first_code_type == CodeUnitKind::Fixed && info.first_code_caseless {
        flags |= CG_PCRE2_FIRSTCASELESS;
    }
    if info.last_code_type == CodeUnitKind::Fixed && info.last_code_caseless {
        flags |= CG_PCRE2_LASTCASELESS;
    }
    proof {
        assert(0u32 & !3u32 == 0) by (bit_vector);
        assert(1u32 & !3u32 == 0) by (bit_vector);
        assert(2u32 & !3u32 == 0) by (bit_vector);
        assert(3u32 & !3u32 == 0) by (bit_vector);
        assert(0u32 | 1u32 == 1u32) by (bit_vector);
        assert(0u32 | 2u32 == 2u32) by (bit_vector);
        assert(1u32 | 2u32 == 3u32) by (bit_vector);
    }
    flags
}

/// `cg_pcre2_pattern_flags`'s body: NULL `flags` or `code` is
/// `PCRE2_ERROR_NULL` and a foreign code `PCRE2_ERROR_BADMAGIC`; neither
/// writes.
///
/// # Safety
///
/// `w` is the token of `flags` ([`object::c_where`]'s contract) for a
/// `uint32_t`.
unsafe fn pattern_flags_in<U: Unit>(
    code: *const Code<U>,
    flags: *mut u32,
    Tracked(c): Tracked<&CCode<U>>,
    Tracked(w): Tracked<&CWhere>,
) -> (r: c_int)
    requires
        c.ptr() == code,
        w.addr() == flags@.addr,
    ensures
        flags@.addr == 0 || code@.addr == 0 ==> r == codes::ERROR_NULL,
        flags@.addr != 0 && code@.addr != 0 && !c.is_live() ==> r == codes::ERROR_BADMAGIC,
{
    if flags.is_null() {
        return codes::ERROR_NULL;
    }
    let code = match resolve_in(code, Tracked(c)) {
        Ok(c) => c,
        Err(e) => return e,
    };
    let value = pattern_flags(&code);
    // SAFETY: the caller contract above; write_unaligned does not need
    // alignment.
    unsafe { where_write(flags, value, Tracked(w)) };
    0
}

/// The body of `pcre2_pattern_info`.
///
/// # Safety
///
/// As the exports below.
unsafe fn pattern_info<U: Unit>(code: *const Code<U>, what: u32, where_: *mut c_void) -> c_int {
    guard(codes::ERROR_INTERNAL, || {
        // SAFETY: the caller contract is c_code's.
        let c = unsafe { crate::code::c_code(code) };
        // SAFETY: the caller contract is c_where's: a NULL `where`, or one
        // that holds this key's answer.
        let w = unsafe { object::c_where(where_) };
        // SAFETY: `w` is `where_`'s token.
        unsafe { pattern_info_in(code, what, where_, c, w) }
    })
}

/// The body of `cg_pcre2_pattern_flags`.
///
/// # Safety
///
/// As the exports below.
unsafe fn pattern_flags_of<U: Unit>(code: *const Code<U>, flags: *mut u32) -> c_int {
    guard(codes::ERROR_INTERNAL, || {
        // SAFETY: the caller contract is c_code's.
        let c = unsafe { crate::code::c_code(code) };
        // SAFETY: the caller contract is c_where's: NULL or a writable
        // uint32_t.
        let w = unsafe { object::c_where(flags) };
        // SAFETY: `w` is `flags`' token.
        unsafe { pattern_flags_in(code, flags, c, w) }
    })
}

} // verus!

width::exports! {
    /// `int pcre2_pattern_info(const pcre2_code *code, uint32_t what, void *where)`
    ///
    /// With `where` NULL and a known key, returns the size in bytes of the
    /// answer (4, or the size of a `size_t` or pointer) without looking at
    /// `code`. Otherwise writes the answer to `where` and returns 0, or
    /// `PCRE2_ERROR_UNSET` for a limit the pattern did not set (after
    /// writing `UINT32_MAX`). NULL `code` is `PCRE2_ERROR_NULL`, a foreign
    /// or freed one `PCRE2_ERROR_BADMAGIC`, one of another width
    /// `PCRE2_ERROR_BADMODE`, and an unknown key
    /// `PCRE2_ERROR_BADOPTION`; none of them writes.
    ///
    /// # Safety
    ///
    /// `code` is NULL or a live code object from this library; `where` is
    /// NULL or points to writable storage of the size this function returns
    /// for a NULL `where` and the same key.
    fn pattern_info [pcre2_pattern_info_8, pcre2_pattern_info_16, pcre2_pattern_info_32]
        (code: *const Code<U>, what: u32, where_: *mut c_void) -> c_int;

    /// `int cg_pcre2_pattern_flags(const pcre2_code *code, uint32_t *flags)`, a
    /// cg-pcre2 addition: writes the `CG_PCRE2_FIRSTCASELESS` and
    /// `CG_PCRE2_LASTCASELESS` bits of `code` (upstream's private
    /// `PCRE2_FIRSTCASELESS` and `PCRE2_LASTCASELESS`, which `pcre2test`
    /// shows as ` (caseless)` after the first and last code units) and
    /// returns 0. NULL `code` or `flags` is `PCRE2_ERROR_NULL` and a foreign
    /// or freed code `PCRE2_ERROR_BADMAGIC`; neither writes.
    ///
    /// # Safety
    ///
    /// `code` is NULL or a live code object from this library; `flags` is NULL
    /// or points to a writable `uint32_t`.
    fn pattern_flags_of [cg_pcre2_pattern_flags_8, cg_pcre2_pattern_flags_16, cg_pcre2_pattern_flags_32]
        (code: *const Code<U>, flags: *mut u32) -> c_int;
}

#[cfg(test)]
#[allow(clippy::multiple_unsafe_ops_per_block)]
mod tests {
    use super::*;
    use crate::object::DEAD_MAGIC;
    use cg_pcre2::{CompileOptions, Regex};

    /// A code object, freed on drop. The tests pass its raw pointer, as C
    /// callers do: its provenance covers the whole block (the name table
    /// and tail after the header), where a `&Code`'s covers the header
    /// only.
    struct Owned(*mut Code);

    impl Drop for Owned {
        fn drop(&mut self) {
            // SAFETY: live, and freed only here.
            unsafe { crate::code::pcre2_code_free_8(self.0) };
        }
    }

    fn compile(pattern: &[u8]) -> Owned {
        Owned(Code::raw_for_tests(
            Regex::new(pattern, &CompileOptions::default()).unwrap(),
        ))
    }

    fn u32_info(code: &Owned, what: u32) -> (c_int, u32) {
        let mut n = 0x5a5a_5a5au32;
        // SAFETY: a live code object and a u32 out-parameter.
        let rc = unsafe { pcre2_pattern_info_8(code.0, what, (&raw mut n).cast()) };
        (rc, n)
    }

    fn ptr_info(code: &Owned, what: u32) -> *const u8 {
        let mut p: *const u8 = ptr::dangling();
        // SAFETY: a live code object and a pointer out-parameter.
        let rc = unsafe { pcre2_pattern_info_8(code.0, what, (&raw mut p).cast()) };
        assert_eq!(rc, 0);
        p
    }

    #[test]
    fn sizes_need_no_code() {
        for what in 0..=26 {
            // SAFETY: NULL `where` only asks for the size; NULL code is
            // not read.
            let rc = unsafe { pcre2_pattern_info_8(ptr::null(), what, ptr::null_mut()) };
            let want = match what {
                INFO_FIRSTBITMAP | INFO_NAMETABLE | INFO_JITSIZE | INFO_SIZE | INFO_FRAMESIZE => 8,
                _ => 4,
            };
            assert_eq!(rc, want, "key {what}");
        }
    }

    #[test]
    fn name_table_layout() {
        let code = compile(b"(?<a>.)(?<bcd>.)");
        assert_eq!(u32_info(&code, INFO_NAMECOUNT), (0, 2));
        assert_eq!(u32_info(&code, INFO_NAMEENTRYSIZE), (0, 6));
        assert_eq!(u32_info(&code, INFO_CAPTURECOUNT), (0, 2));
        let p = ptr_info(&code, INFO_NAMETABLE);
        // SAFETY: the table has NAMECOUNT * NAMEENTRYSIZE bytes and lives
        // as long as `code`.
        let table = unsafe { core::slice::from_raw_parts(p, 12) };
        assert_eq!(table, b"\x00\x01a\0\0\0\x00\x02bcd\0");
    }

    #[test]
    fn limits_and_unset() {
        let code = compile(b"(*LIMIT_MATCH=123)a");
        assert_eq!(u32_info(&code, INFO_MATCHLIMIT), (0, 123));
        assert_eq!(
            u32_info(&code, INFO_DEPTHLIMIT),
            (codes::ERROR_UNSET, u32::MAX)
        );
        assert_eq!(
            u32_info(&code, INFO_HEAPLIMIT),
            (codes::ERROR_UNSET, u32::MAX)
        );
    }

    #[test]
    fn plain_pattern_answers() {
        let code = compile(b"ab");
        assert_eq!(u32_info(&code, INFO_NAMECOUNT), (0, 0));
        assert_eq!(u32_info(&code, INFO_NEWLINE), (0, 2));
        assert_eq!(u32_info(&code, INFO_BSR), (0, 1));
        assert!(!ptr_info(&code, INFO_NAMETABLE).is_null());
        let mut size = 0usize;
        // SAFETY: a live code object and a size_t out-parameter.
        unsafe {
            assert_eq!(
                pcre2_pattern_info_8(code.0, INFO_SIZE, (&raw mut size).cast()),
                0
            );
            assert!(size > 0);
            assert_eq!(
                pcre2_pattern_info_8(code.0, INFO_FRAMESIZE, (&raw mut size).cast()),
                0
            );
            assert!(size > 0);
            assert_eq!(
                pcre2_pattern_info_8(code.0, INFO_JITSIZE, (&raw mut size).cast()),
                0
            );
            assert_eq!(size, 0);
        }
    }

    /// `FRAMESIZE` is one backtracking frame's size whatever the pattern's
    /// capture count, where libpcre2's grows with it (ABI-007).
    #[test]
    fn frame_size_is_the_same_for_every_pattern() {
        let mut sizes = [0usize; 3];
        for (i, pattern) in [&b"abc"[..], b"(a)", b"(a)(b)(c)(d)"].iter().enumerate() {
            let code = compile(pattern);
            // SAFETY: a live code object and a size_t out-parameter.
            unsafe {
                assert_eq!(
                    pcre2_pattern_info_8(code.0, INFO_FRAMESIZE, (&raw mut sizes[i]).cast()),
                    0
                );
            }
        }
        assert_eq!(sizes, [frame_size(); 3]);
    }

    /// `JITSIZE` through `pcre2_pattern_info`: 0 until `pcre2_jit_compile`
    /// records a mode, then non-zero (ABI-008; rspamd, php and varnish take
    /// their `pcre2_jit_match` path only on a non-zero size, #233).
    #[test]
    fn jit_size_follows_jit_compile() {
        use crate::jit::pcre2_jit_compile_8;
        let code = compile(b"(a+)+b");
        let jit_size = |code: &Owned| {
            let mut size = 7usize;
            // SAFETY: a live code object and a size_t out-parameter.
            let rc = unsafe { pcre2_pattern_info_8(code.0, INFO_JITSIZE, (&raw mut size).cast()) };
            (rc, size)
        };
        assert_eq!(jit_size(&code), (0, 0));
        // SAFETY: a live code object.
        unsafe {
            // Negative: a refused call and a call with no mode record nothing.
            assert_eq!(
                pcre2_jit_compile_8(code.0, 0x8000),
                codes::ERROR_JIT_BADOPTION
            );
            assert_eq!(pcre2_jit_compile_8(code.0, 0), 0);
        }
        assert_eq!(jit_size(&code), (0, 0));
        // SAFETY: a live code object.
        assert_eq!(unsafe { pcre2_jit_compile_8(code.0, 1) }, 0);
        let (rc, size) = jit_size(&code);
        assert_eq!(rc, 0);
        assert!(size > 0);
    }

    // Negative: NULL, foreign and freed code, and unknown keys, are refused
    // with upstream's codes and nothing is written.
    #[test]
    fn refuses_bad_arguments() {
        let code = compile(b"a");
        let mut n = 7u32;
        // SAFETY: NULL or live objects (the bad-magic ones on the stack,
        // never freed); `n` is a valid u32.
        unsafe {
            for what in [INFO_CAPTURECOUNT, 27, 100, u32::MAX] {
                assert_eq!(
                    pcre2_pattern_info_8(ptr::null(), what, (&raw mut n).cast()),
                    codes::ERROR_NULL
                );
            }
            for what in [27, 100, u32::MAX] {
                assert_eq!(
                    pcre2_pattern_info_8(code.0, what, (&raw mut n).cast()),
                    codes::ERROR_BADOPTION
                );
                // An unknown key with NULL `where` is not a size query.
                assert_eq!(
                    pcre2_pattern_info_8(code.0, what, ptr::null_mut()),
                    codes::ERROR_BADOPTION
                );
                assert_eq!(
                    pcre2_pattern_info_8(ptr::null(), what, ptr::null_mut()),
                    codes::ERROR_NULL
                );
            }
            let re = || Regex::new(b"a", &CompileOptions::default()).unwrap();
            let dead = Code::with_magic(re(), DEAD_MAGIC);
            let foreign = Code::with_magic(re(), 42);
            for bad in [&raw const dead, &raw const foreign] {
                assert_eq!(
                    pcre2_pattern_info_8(bad, INFO_CAPTURECOUNT, (&raw mut n).cast()),
                    codes::ERROR_BADMAGIC
                );
            }
        }
        assert_eq!(n, 7, "a refused call must not write");
    }

    fn flags_of(code: &Owned) -> u32 {
        let mut f = 0x5a5a_5a5au32;
        // SAFETY: a live code object and a u32 out-parameter.
        let rc = unsafe { cg_pcre2_pattern_flags_8(code.0, &raw mut f) };
        assert_eq!(rc, 0);
        f
    }

    #[test]
    fn caseless_flags() {
        assert_eq!(flags_of(&compile(b"abc")), 0);
        assert_eq!(
            flags_of(&compile(b"(?i)abc")),
            CG_PCRE2_FIRSTCASELESS | CG_PCRE2_LASTCASELESS
        );
        assert_eq!(flags_of(&compile(b"(?i)a(?-i)bc")), CG_PCRE2_FIRSTCASELESS);
        assert_eq!(flags_of(&compile(b"ab(?i)c")), CG_PCRE2_LASTCASELESS);
        // A caseless unit with no other case is not flagged, as upstream.
        assert_eq!(flags_of(&compile(b"(?i)1")), 0);
    }

    // Negative: NULL arguments and foreign or freed code are refused
    // without writing.
    #[test]
    fn pattern_flags_refuses_bad_arguments() {
        let code = compile(b"(?i)a");
        let mut n = 7u32;
        // SAFETY: NULL or live objects (the bad-magic ones on the stack,
        // never freed); `n` is a valid u32.
        unsafe {
            assert_eq!(
                cg_pcre2_pattern_flags_8(ptr::null(), &raw mut n),
                codes::ERROR_NULL
            );
            assert_eq!(
                cg_pcre2_pattern_flags_8(code.0, ptr::null_mut()),
                codes::ERROR_NULL
            );
            let re = || Regex::new(b"(?i)a", &CompileOptions::default()).unwrap();
            let dead = Code::with_magic(re(), DEAD_MAGIC);
            let foreign = Code::with_magic(re(), 42);
            for bad in [&raw const dead, &raw const foreign] {
                assert_eq!(
                    cg_pcre2_pattern_flags_8(bad, &raw mut n),
                    codes::ERROR_BADMAGIC
                );
            }
        }
        assert_eq!(n, 7, "a refused call must not write");
    }
}
