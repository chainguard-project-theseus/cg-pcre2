//! The POSIX wrapper, `libpcre2-posix.so.3` (design 4.8): `pcre2_regcomp`,
//! `pcre2_regexec`, `pcre2_regerror` and `pcre2_regfree`, following
//! upstream 10.49's `src/pcre2posix.c` call for call.
//!
//! Like upstream, the wrapper is a client of `libpcre2-8.so.0`: it calls the
//! public `pcre2_*_8` functions through the imports in [`ffi`], which name
//! the `PCRE2_10.47` version of each symbol. `scripts/link-so.sh` links
//! `libpcre2-posix.so.3` from this crate's archive with
//! `maps/libpcre2-posix.map` and `-lpcre2-8`, so those imports become
//! versioned `DT_NEEDED` references and `--gc-sections` drops the engine
//! copy the archive also holds. Inside `libpcre2-8.so.0` the same imports
//! bind to its own definitions, and the map keeps the `pcre2_reg*` names
//! local there.
//!
//! What upstream leaves undefined is refused (design 5.3): a NULL `preg`, a
//! `REG_PEND` end before the pattern, `REG_STARTEND` bounds that are
//! negative or reversed, a subject longer than `INT_MAX` (its offsets do
//! not fit a `regoff_t`), and an `nmatch` no array can have. `regfree`
//! clears the two pointers it frees, so `regexec` or `regfree` on a freed
//! `regex_t` fails cleanly (`REG_INVARG`, no-op).

use core::ffi::{CStr, c_char, c_int, c_void};
use core::ptr;

use cg_pcre2::codes;
use cg_pcre2::options::{
    CASELESS as PCRE2_CASELESS, DOTALL as PCRE2_DOTALL, LITERAL as PCRE2_LITERAL,
    MULTILINE as PCRE2_MULTILINE, NOTBOL as PCRE2_NOTBOL, NOTEMPTY as PCRE2_NOTEMPTY,
    NOTEOL as PCRE2_NOTEOL, UCP as PCRE2_UCP, UNGREEDY as PCRE2_UNGREEDY, UTF as PCRE2_UTF,
};

use crate::object::{self, CBuf, CStruct, OutBuf};
use crate::width;
use crate::{PCRE2_UNSET, Pcre2Size, guard};
use vstd::prelude::*;
use vstd::raw_ptr::{ptr_mut_ref, ptr_ref};

verus! {

/// `regex_t` (`pcre2posix.h`, design 3.3).
#[repr(C)]
#[derive(Debug)]
pub struct RegexT {
    re_pcre2_code: *mut c_void,
    re_match_data: *mut c_void,
    re_endp: *const c_char,
    re_nsub: usize,
    re_erroffset: usize,
    re_cflags: c_int,
}

/// `regmatch_t` (`pcre2posix.h`); `regoff_t` is `int`.
#[repr(C)]
#[derive(Debug, Clone, Copy)]
pub struct RegmatchT {
    rm_so: c_int,
    rm_eo: c_int,
}

// REG_* option bits (pcre2posix.h).
const REG_ICASE: c_int = 0x0001;
const REG_NEWLINE: c_int = 0x0002;
const REG_NOTBOL: c_int = 0x0004;
const REG_NOTEOL: c_int = 0x0008;
const REG_DOTALL: c_int = 0x0010;
const REG_NOSUB: c_int = 0x0020;
const REG_UTF: c_int = 0x0040;
const REG_STARTEND: c_int = 0x0080;
const REG_NOTEMPTY: c_int = 0x0100;
const REG_UNGREEDY: c_int = 0x0200;
const REG_UCP: c_int = 0x0400;
const REG_PEND: c_int = 0x0800;
const REG_NOSPEC: c_int = 0x1000;

// REG_* error codes (pcre2posix.h's enum).
const REG_ASSERT: c_int = 1;
const REG_BADBR: c_int = 2;
const REG_BADPAT: c_int = 3;
const REG_BADRPT: c_int = 4;
const REG_EBRACK: c_int = 6;
const REG_ECTYPE: c_int = 8;
const REG_EESCAPE: c_int = 9;
const REG_EPAREN: c_int = 11;
const REG_ERANGE: c_int = 12;
const REG_ESIZE: c_int = 13;
const REG_ESPACE: c_int = 14;
const REG_ESUBREG: c_int = 15;
const REG_INVARG: c_int = 16;
const REG_NOMATCH: c_int = 17;

/// `PCRE2_INFO_CAPTURECOUNT` (pcre2.h).
const PCRE2_INFO_CAPTURECOUNT: u32 = 4;

/// Upstream's `eint1`: compile errors 100..=123 by `code - 100`.
const EINT1: [c_int; 24] = [
    0,
    REG_EESCAPE,
    REG_EESCAPE,
    REG_EESCAPE,
    REG_BADBR,
    REG_BADBR,
    REG_EBRACK,
    REG_ECTYPE,
    REG_ERANGE,
    REG_BADRPT,
    REG_ASSERT,
    REG_BADPAT,
    REG_BADPAT,
    REG_BADPAT,
    REG_EPAREN,
    REG_ESUBREG,
    REG_INVARG,
    REG_INVARG,
    REG_EPAREN,
    REG_ESIZE,
    REG_ESIZE,
    REG_ESPACE,
    REG_EPAREN,
    REG_ASSERT,
];

/// Upstream's `eint2`: the later compile errors (`code - 100`) that do not
/// become `REG_BADPAT`.
const EINT2: [(c_int, c_int); 8] = [
    (30, REG_ECTYPE),
    (32, REG_INVARG),
    (37, REG_EESCAPE),
    (56, REG_INVARG),
    (92, REG_INVARG),
    (98, REG_EESCAPE),
    (99, REG_EESCAPE),
    (102, REG_EESCAPE),
];

/// Upstream's `pstring`: the text of each `REG_*` code, index 0 unused.
// `'static` spelled out: verus! asks for it.
#[allow(clippy::redundant_static_lifetimes)]
const PSTRING: [&'static str; 18] = [
    "",
    "internal error",
    "invalid repeat counts in {}",
    "pattern error",
    "? * + invalid",
    "unbalanced {}",
    "unbalanced []",
    "collation error - not relevant",
    "bad class",
    "bad escape sequence",
    "empty expression",
    "unbalanced ()",
    "bad range inside []",
    "expression too big",
    "failed to get memory",
    "bad back reference",
    "bad argument",
    "match failed",
];

} // verus!

/// The `libpcre2-8` functions the wrapper calls, with opaque object
/// pointers as a client sees them.
///
/// Each import names the `PCRE2_10.47` version (`name@PCRE2_10.47`, the
/// ELF spelling of a versioned reference), so a link that has both this
/// archive and `-lpcre2-8` binds it to the shared library's symbol rather
/// than to the archive's own unversioned copy (design 4.8). Unit tests link
/// no version script, so there the plain names bind to this crate's
/// definitions.
mod ffi {
    use super::Pcre2Size;
    use core::ffi::{c_int, c_void};

    unsafe extern "C" {
        #[cfg_attr(not(test), link_name = "pcre2_compile_8@PCRE2_10.47")]
        pub(super) fn pcre2_compile_8(
            pattern: *const u8,
            length: Pcre2Size,
            options: u32,
            errorcode: *mut c_int,
            erroroffset: *mut Pcre2Size,
            ccontext: *mut c_void,
        ) -> *mut c_void;
        #[cfg_attr(not(test), link_name = "pcre2_code_free_8@PCRE2_10.47")]
        pub(super) fn pcre2_code_free_8(code: *mut c_void);
        #[cfg_attr(not(test), link_name = "pcre2_pattern_info_8@PCRE2_10.47")]
        pub(super) fn pcre2_pattern_info_8(
            code: *const c_void,
            what: u32,
            where_: *mut c_void,
        ) -> c_int;
        #[cfg_attr(not(test), link_name = "pcre2_match_data_create_8@PCRE2_10.47")]
        pub(super) fn pcre2_match_data_create_8(
            ovecsize: u32,
            gcontext: *mut c_void,
        ) -> *mut c_void;
        #[cfg_attr(not(test), link_name = "pcre2_match_data_free_8@PCRE2_10.47")]
        pub(super) fn pcre2_match_data_free_8(match_data: *mut c_void);
        #[cfg_attr(not(test), link_name = "pcre2_match_8@PCRE2_10.47")]
        pub(super) fn pcre2_match_8(
            code: *const c_void,
            subject: *const u8,
            length: Pcre2Size,
            start_offset: Pcre2Size,
            options: u32,
            match_data: *mut c_void,
            mcontext: *mut c_void,
        ) -> c_int;
        #[cfg_attr(not(test), link_name = "pcre2_get_ovector_pointer_8@PCRE2_10.47")]
        pub(super) fn pcre2_get_ovector_pointer_8(match_data: *mut c_void) -> *mut Pcre2Size;
        #[cfg_attr(not(test), link_name = "pcre2_get_ovector_count_8@PCRE2_10.47")]
        pub(super) fn pcre2_get_ovector_count_8(match_data: *mut c_void) -> u32;
    }
}

#[cfg(test)]
thread_local! {
    /// Test hook: makes the next entry body on this thread panic, to show
    /// that `guard` stops it at the boundary.
    static FORCE_PANIC: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
}

/// [`test_hook`] in the tests: panics if this thread's test asked for it.
#[cfg(test)]
fn test_hook() {
    if FORCE_PANIC.with(|f| f.replace(false)) {
        panic!("forced panic (test hook)");
    }
}

verus! {

/// The tests' panic hook: nothing outside them.
#[cfg(not(test))]
#[inline(always)]
fn test_hook() {}

/// Upstream's compile error to `REG_*` translation.
// `n` is not negative where it is cast (checked first).
#[allow(clippy::cast_sign_loss)]
fn compile_error(errorcode: c_int) -> (r: c_int)
    ensures
        errorcode < cg_pcre2::COMPILE_ERROR_BASE ==> r == REG_BADPAT,
        cg_pcre2::COMPILE_ERROR_BASE <= errorcode < cg_pcre2::COMPILE_ERROR_BASE + 24 ==> r
            == EINT1[errorcode - cg_pcre2::COMPILE_ERROR_BASE],
{
    // A negative code is a UTF error; every compile error is above the base.
    if errorcode < cg_pcre2::COMPILE_ERROR_BASE {
        return REG_BADPAT;
    }
    let n = errorcode - cg_pcre2::COMPILE_ERROR_BASE;
    if (n as usize) < EINT1.len() {
        return EINT1[n as usize];
    }
    let mut i = 0;
    while i < EINT2.len()
        invariant
            errorcode >= cg_pcre2::COMPILE_ERROR_BASE,
            n == errorcode - cg_pcre2::COMPILE_ERROR_BASE,
            n >= 24,
        decreases EINT2.len() - i,
    {
        let (e, code) = EINT2[i];
        if e == n {
            return code;
        }
        i += 1;
    }
    REG_BADPAT
}

/// Upstream's `pcre2_match` result to `REG_*` translation (`rc < 0`).
// Comparisons, not `RangeInclusive::contains`: vstd states it only through `contains_spec`.
#[allow(clippy::manual_range_contains)]
fn match_error(rc: c_int) -> (r: c_int)
    ensures
        rc == codes::ERROR_NOMATCH ==> r == REG_NOMATCH,
{
    if codes::ERROR_UTF8_ERR21 <= rc && rc <= codes::ERROR_UTF8_ERR1 {
        return REG_INVARG;
    }
    if rc == codes::ERROR_HEAPLIMIT || rc == codes::ERROR_MATCHLIMIT || rc == codes::ERROR_NOMEMORY {
        REG_ESPACE
    } else if rc == codes::ERROR_NOMATCH {
        REG_NOMATCH
    } else if rc == codes::ERROR_BADMODE || rc == codes::ERROR_BADMAGIC || rc == codes::ERROR_BADOPTION
        || rc == codes::ERROR_BADUTFOFFSET || rc == codes::ERROR_NULL {
        REG_INVARG
    } else {
        REG_ASSERT
    }
}

} // verus!

verus! {

/// `regcomp`'s option table: each `REG_*` flag and the `PCRE2_*` option it
/// sets.
const COMP_FLAGS: [(c_int, u32); 7] = [
    (REG_ICASE, PCRE2_CASELESS),
    (REG_NEWLINE, PCRE2_MULTILINE),
    (REG_DOTALL, PCRE2_DOTALL),
    (REG_NOSPEC, PCRE2_LITERAL),
    (REG_UTF, PCRE2_UTF),
    (REG_UCP, PCRE2_UCP),
    (REG_UNGREEDY, PCRE2_UNGREEDY),
];

/// `regexec`'s option table.
const EXEC_FLAGS: [(c_int, u32); 3] = [
    (REG_NOTBOL, PCRE2_NOTBOL),
    (REG_NOTEOL, PCRE2_NOTEOL),
    (REG_NOTEMPTY, PCRE2_NOTEMPTY),
];

/// The `PCRE2_*` options of the flags in `flags` that `table` maps.
fn options_of<const N: usize>(table: &[(c_int, u32); N], flags: c_int) -> u32 {
    let mut options = 0u32;
    let mut i = 0;
    while i < N
        decreases N - i,
    {
        let (flag, option) = table[i];
        if flags & flag != 0 {
            options |= option;
        }
        i += 1;
    }
    options
}

/// Compiles the pattern (`pcre2_compile_8`): the code, or NULL with the
/// error code and offset.
///
/// Trusted (S-cr13): the versioned import.
///
/// # Safety
///
/// `pattern` is NULL, NUL-terminated (`patlen` `PCRE2_UNSET`), or
/// `patlen` readable bytes.
#[verifier::external_body]
unsafe fn compile_pattern(pattern: *const c_char, patlen: Pcre2Size, options: u32) -> (*mut c_void, c_int, Pcre2Size) {
    let mut errorcode: c_int = 0;
    let mut erroroffset: Pcre2Size = 0;
    // SAFETY: the contract above; the out-pointers are locals.
    let code = unsafe {
        ffi::pcre2_compile_8(
            pattern.cast::<u8>(),
            patlen,
            options,
            &raw mut errorcode,
            &raw mut erroroffset,
            ptr::null_mut(),
        )
    };
    (code, errorcode, erroroffset)
}

/// The code's capture count (`pcre2_pattern_info_8(CAPTURECOUNT)`).
///
/// Trusted (S-cr13): the versioned import, on a code from
/// [`compile_pattern`].
///
/// # Safety
///
/// `code` is a live code object from [`compile_pattern`].
#[verifier::external_body]
unsafe fn capture_count(code: *mut c_void) -> u32 {
    let mut nsub: u32 = 0;
    // SAFETY: `code` came from pcre2_compile; CAPTURECOUNT writes a
    // uint32_t into the local.
    unsafe {
        ffi::pcre2_pattern_info_8(code, PCRE2_INFO_CAPTURECOUNT, (&raw mut nsub).cast());
    }
    nsub
}

/// A match data block with `pairs` pairs (`pcre2_match_data_create_8`),
/// or NULL.
///
/// Trusted (S-cr13): the versioned import, with the default allocator.
#[verifier::external_body]
fn match_data_create(pairs: u32) -> *mut c_void {
    // SAFETY: NULL general context means the default allocator.
    unsafe { ffi::pcre2_match_data_create_8(pairs, ptr::null_mut()) }
}

/// `pcre2_regcomp`'s body: `REG_INVARG` for a NULL `preg`; otherwise the
/// `regex_t` is written only through its permission: both objects, the
/// flags, the capture count and the error offset.
///
/// # Safety
///
/// `s` is `preg`'s token; `pattern` is as `pcre2_regcomp` requires.
unsafe fn regcomp_in(preg: *mut RegexT, pattern: *const c_char, cflags: c_int, Tracked(s): Tracked<&mut CStruct<RegexT>>) -> (r: c_int)
    requires
        old(s).ptr() == preg,
    ensures
        preg@.addr == 0 ==> r == REG_INVARG,
{
    if preg.is_null() {
        return REG_INVARG;
    }
    let p: &mut RegexT = ptr_mut_ref(preg, Tracked(s.perm_mut()));
    p.re_match_data = ptr::null_mut();
    p.re_pcre2_code = ptr::null_mut();

    let patlen = if cflags & REG_PEND != 0 {
        match p.re_endp.addr().checked_sub(pattern.addr()) {
            Some(n) => n,
            None => return REG_INVARG,
        }
    } else {
        PCRE2_UNSET
    };
    let options = options_of(&COMP_FLAGS, cflags);

    p.re_cflags = cflags;
    // SAFETY: the caller's pattern contract is pcre2_compile's (NULL,
    // NUL-terminated, or `patlen` readable bytes).
    let (code, errorcode, erroroffset) = unsafe { compile_pattern(pattern, patlen, options) };
    p.re_pcre2_code = code;
    p.re_erroffset = erroroffset;
    if code.is_null() {
        return compile_error(errorcode);
    }

    // SAFETY: `code` is the live code compile_pattern just returned.
    let nsub = unsafe { capture_count(code) };
    p.re_nsub = nsub as usize;
    let md = if nsub < u32::MAX {
        match_data_create(nsub + 1)
    } else {
        ptr::null_mut()
    };
    p.re_match_data = md;
    p.re_erroffset = usize::MAX;
    if md.is_null() {
        // SAFETY: `code` came from compile_pattern and is dropped from the
        // regex_t just below.
        unsafe { code_free(code) };
        p.re_pcre2_code = ptr::null_mut();
        return REG_ESPACE;
    }
    0
}

/// The body of `pcre2_regcomp`.
///
/// # Safety
///
/// As `pcre2_regcomp`.
unsafe fn regcomp(preg: *mut RegexT, pattern: *const c_char, cflags: c_int) -> c_int {
    guard(REG_ASSERT, || {
        test_hook();
        // SAFETY: the caller contract is c_struct's: NULL or a writable
        // regex_t.
        let s = unsafe { object::c_struct(preg) };
        // SAFETY: `s` is `preg`'s token; the pattern contract is the
        // caller's.
        unsafe { regcomp_in(preg, pattern, cflags, s) }
    })
}

/// The subject's length up to its NUL (`CStr::count_bytes`).
///
/// Trusted (S-cr13): `strlen` on a NUL-terminated string.
///
/// # Safety
///
/// `string` is non-NULL and NUL-terminated.
#[verifier::external_body]
unsafe fn subject_len(string: *const c_char) -> usize {
    // SAFETY: the contract above.
    unsafe { CStr::from_ptr(string) }.count_bytes()
}

/// `pmatch[0]`'s bounds, for `REG_STARTEND` (`pmatch.read()`).
///
/// Trusted (S-cr13): with `REG_STARTEND` the caller's `pmatch[0]` holds
/// the subject's bounds.
///
/// # Safety
///
/// `pmatch` is non-NULL and its first entry is readable.
#[verifier::external_body]
unsafe fn startend_bounds(pmatch: *const RegmatchT) -> (c_int, c_int) {
    // SAFETY: the contract above.
    let b = unsafe { pmatch.read() };
    (b.rm_so, b.rm_eo)
}

/// Runs one match (`pcre2_match_8`) on the `len` bytes at
/// `string + start`.
///
/// Trusted (S-cr13): the versioned import, on regcomp's code and match
/// data (or NULL, which pcre2_match refuses).
///
/// # Safety
///
/// `string + start` has `len` readable bytes.
#[verifier::external_body]
unsafe fn run_posix_match(code: *mut c_void, string: *const c_char, start: usize, len: usize, options: u32, md: *mut c_void) -> c_int {
    let subject = string.cast::<u8>().wrapping_add(start);
    // SAFETY: the contract above.
    unsafe { ffi::pcre2_match_8(code, subject, len, 0, options, md, ptr::null_mut()) }
}

/// The ovector of the match that just succeeded, as `2 * pairs` offsets,
/// or `None` when its pointer is NULL.
///
/// Trusted (S-cr13): the versioned imports; the ovector stays unchanged
/// until the next match on this regex_t.
///
/// # Safety
///
/// `md` is the match data the match just succeeded with.
#[verifier::external_body]
unsafe fn ovector_of<'a>(md: *mut c_void) -> Option<&'a [Pcre2Size]> {
    // SAFETY: the contract above.
    let ovector = unsafe { ffi::pcre2_get_ovector_pointer_8(md) };
    // SAFETY: as above.
    let pairs = unsafe { ffi::pcre2_get_ovector_count_8(md) } as usize;
    if ovector.is_null() {
        return None;
    }
    // SAFETY: the ovector holds `pairs` pairs of PCRE2_SIZE.
    Some(unsafe { core::slice::from_raw_parts(ovector, pairs.saturating_mul(2)) })
}

/// An ovector offset as a `regoff_t` relative to `string`: -1 for unset,
/// `None` if it does not fit.
// The cast follows the check that bounds it.
#[allow(clippy::cast_possible_truncation, clippy::cast_possible_wrap)]
fn offset_of(v: Pcre2Size, so: c_int) -> Option<c_int> {
    if v == PCRE2_UNSET {
        return Some(-1);
    }
    if v > i32::MAX as usize {
        return None;
    }
    (v as c_int).checked_add(so)
}

/// `pcre2_regexec`'s body: `REG_INVARG` for a NULL `preg` or `string`,
/// refused bounds, or an `nmatch` no array can have; otherwise the match,
/// with `pmatch` written only through its token, within `nmatch` entries.
///
/// # Safety
///
/// The tokens are the arguments' own, and `string` and `pmatch` are as
/// `pcre2_regexec` requires.
// Each cast follows the check that bounds it.
#[allow(
    clippy::too_many_arguments,
    clippy::cast_possible_truncation,
    clippy::cast_possible_wrap,
    clippy::cast_sign_loss
)]
unsafe fn regexec_in(
    preg: *const RegexT,
    string: *const c_char,
    nmatch: usize,
    pmatch: *mut RegmatchT,
    eflags: c_int,
    Tracked(s): Tracked<&CStruct<RegexT>>,
    Tracked(pm): Tracked<CBuf<RegmatchT>>,
) -> (r: c_int)
    requires
        s.ptr() == preg as *mut RegexT,
        pm.is(pmatch, nmatch),
    ensures
        preg@.addr == 0 ==> r == REG_INVARG,
        preg@.addr != 0 && string@.addr == 0 ==> r == REG_INVARG,
{
    if preg.is_null() {
        return REG_INVARG;
    }
    let p: &RegexT = ptr_ref(preg as *mut RegexT, Tracked(s.perm()));
    let md = p.re_match_data;
    if string.is_null() {
        return REG_INVARG;
    }
    let options = options_of(&EXEC_FLAGS, eflags);
    let n = if p.re_cflags & REG_NOSUB != 0 || pmatch.is_null() { 0 } else { nmatch };

    let (so, eo) = if eflags & REG_STARTEND != 0 {
        if pmatch.is_null() {
            return REG_INVARG;
        }
        // SAFETY: with REG_STARTEND the caller's pmatch[0] holds the
        // subject bounds (pmatch is not NULL).
        unsafe { startend_bounds(pmatch) }
    } else {
        // SAFETY: without REG_STARTEND `string` is NUL-terminated.
        let len = unsafe { subject_len(string) };
        if len > i32::MAX as usize {
            return REG_INVARG;
        }
        (0, len as c_int)
    };
    if so < 0 {
        return REG_INVARG;
    }
    let Some(span) = eo.checked_sub(so) else {
        return REG_INVARG;
    };
    if span < 0 {
        return REG_INVARG;
    }
    let (start, len) = (so as usize, span as usize);

    // SAFETY: the subject is `len` readable bytes from `string + so` by the
    // caller's contract.
    let rc = unsafe { run_posix_match(p.re_pcre2_code, string, start, len, options, md) };
    if rc < 0 {
        return match_error(rc);
    }
    if n == 0 {
        return 0;
    }
    if width::byte_len::<RegmatchT>(n).is_none() {
        return REG_INVARG;
    }
    // SAFETY: `md` is the match data the match just succeeded with.
    let Some(ovector) = (unsafe { ovector_of(md) }) else {
        return REG_ASSERT;
    };
    // SAFETY: `pm` is the token of pmatch's `nmatch` entries, and
    // n <= nmatch, within a slice's limit (checked above).
    let slots = unsafe { object::c_slice(pmatch, n, Tracked(pm)) };
    let set = if rc as usize <= n { rc as usize } else { n };
    let mut i = 0;
    while i < n
        invariant
            slots@.len() == n,
            set <= n,
            preg@.addr != 0,
            string@.addr != 0,
        decreases n - i,
    {
        slots[i] = if i < set {
            if i >= ovector.len() / 2 {
                return REG_ASSERT;
            }
            // The same bound again, in the form the optimiser uses to drop the
            // index checks below.
            let j = 2 * i;
            if j + 1 >= ovector.len() {
                return REG_ASSERT;
            }
            let (Some(rm_so), Some(rm_eo)) = (offset_of(ovector[j], so), offset_of(ovector[j + 1], so)) else {
                return REG_ASSERT;
            };
            RegmatchT { rm_so, rm_eo }
        } else {
            RegmatchT { rm_so: -1, rm_eo: -1 }
        };
        i += 1;
    }
    0
}

/// The body of `pcre2_regexec`.
///
/// # Safety
///
/// As `pcre2_regexec`.
unsafe fn regexec(preg: *const RegexT, string: *const c_char, nmatch: usize, pmatch: *mut RegmatchT, eflags: c_int) -> c_int {
    guard(REG_ASSERT, || {
        test_hook();
        // SAFETY: the caller contract is c_struct_ref's: NULL or a valid
        // regex_t.
        let s = unsafe { object::c_struct_ref(preg) };
        // SAFETY: the caller contract is c_buffer's: pmatch is NULL or has
        // `nmatch` writable entries.
        let pm = unsafe { object::c_buffer(pmatch, nmatch) };
        // SAFETY: the tokens are the arguments' own.
        unsafe { regexec_in(preg, string, nmatch, pmatch, eflags, s, pm) }
    })
}

} // verus!

verus! {

/// `int pcre2_regcomp(regex_t *preg, const char *pattern, int cflags)`
///
/// Returns 0 or a `REG_*` code. On failure `re_erroffset` holds the compile
/// error offset; on success it is `(size_t)-1` and `re_nsub` the number of
/// capture groups. A NULL `preg` returns `REG_INVARG` (upstream crashes).
/// With `REG_PEND`, an `re_endp` before `pattern` returns `REG_INVARG`
/// (upstream reads a wrapped length).
///
/// # Safety
///
/// `preg` is NULL or points to a writable `regex_t`. `pattern` is NULL, or
/// NUL-terminated, or with `REG_PEND` valid up to `preg->re_endp`.
#[verifier::assume_unsupported_attributes]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn pcre2_regcomp(
    preg: *mut RegexT,
    pattern: *const c_char,
    cflags: c_int,
) -> c_int {
    // SAFETY: caller contract.
    unsafe { regcomp(preg, pattern, cflags) }
}

/// `int pcre2_regexec(const regex_t *preg, const char *string, size_t nmatch, regmatch_t pmatch[], int eflags)`
///
/// Returns 0 on a match (filling `pmatch[0..nmatch]`, unset groups as -1),
/// `REG_NOMATCH`, or another `REG_*` code. With `REG_NOSUB` or a NULL
/// `pmatch`, nothing is written. With `REG_STARTEND`, `pmatch[0]` gives the
/// subject bounds and offsets stay relative to `string`.
///
/// Refused with `REG_INVARG` where upstream is undefined: a NULL `preg`,
/// `REG_STARTEND` bounds with `rm_so < 0` or `rm_eo < rm_so`, a subject
/// longer than `INT_MAX` without `REG_STARTEND`, and an `nmatch` larger than
/// any array. A `regex_t` that `regfree` freed, or one that is zeroed, has
/// NULL objects and gives `REG_INVARG`.
///
/// # Safety
///
/// `preg` is NULL or a `regex_t` from `pcre2_regcomp` (or zeroed, or
/// freed by `pcre2_regfree`). `string` is NULL, NUL-terminated, or with
/// `REG_STARTEND` readable from `rm_so` to `rm_eo`. `pmatch` is NULL or
/// has `nmatch` writable entries (at least one with `REG_STARTEND`), as
/// upstream requires.
#[verifier::assume_unsupported_attributes]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn pcre2_regexec(
    preg: *const RegexT,
    string: *const c_char,
    nmatch: usize,
    pmatch: *mut RegmatchT,
    eflags: c_int,
) -> c_int {
    // SAFETY: caller contract.
    unsafe { regexec(preg, string, nmatch, pmatch, eflags) }
}

/// Appends `n` in decimal, most significant digit first, as `{}` prints
/// it: at least one byte, each an ASCII digit.
fn push_dec(out: &mut Vec<u8>, n: u64)
    ensures
        final(out)@.len() > old(out)@.len(),
        final(out)@.subrange(0, old(out)@.len() as int) == old(out)@,
        forall|i: int| old(out)@.len() <= i < final(out)@.len() ==> b'0' <= #[trigger] final(out)@[i] <= b'9',
{
    // The largest power of 10 that is at most `n` (1 for 0).
    let mut p: u64 = 1;
    while p <= n / 10
        invariant
            1 <= p,
            p == 1 || p <= n,
        decreases n + 1 - p,
    {
        assert(p * 10 <= n && p * 10 > p) by (nonlinear_arith)
            requires
                p <= n / 10,
                1 <= p,
        ;
        p *= 10;
    }
    let ghost start = out@.len();
    loop
        invariant
            1 <= p,
            start == old(out)@.len(),
            start <= out@.len(),
            out@.subrange(0, start as int) == old(out)@,
            forall|i: int| start <= i < out@.len() ==> b'0' <= #[trigger] out@[i] <= b'9',
        ensures
            out@.len() > start,
            out@.subrange(0, start as int) == old(out)@,
            forall|i: int| start <= i < out@.len() ==> b'0' <= #[trigger] out@[i] <= b'9',
        decreases p,
    {
        let ghost before = out@;
        out.push(b'0' + (n / p % 10) as u8);
        assert(out@.subrange(0, start as int) =~= before.subrange(0, start as int));
        if p < 10 {
            break;
        }
        p /= 10;
    }
}

/// `" at offset N"`, upstream's suffix for a set error offset: `N` as
/// `{}` prints an `i32`, a `-` for a negative value and then the
/// magnitude.
// The cast is of a non-negative value.
#[allow(clippy::cast_sign_loss)]
fn offset_text(low: i32) -> (r: Vec<u8>)
    ensures
        r@.len() > 11,
        r@.subrange(0, 11) == b" at offset "@,
{
    let mut out = vstd::slice::slice_to_vec(b" at offset ");
    if low < 0 {
        out.push(b'-');
        push_dec(&mut out, (0 - low as i64) as u64);
    } else {
        push_dec(&mut out, low as u64);
    }
    out
}

/// `pcre2_regerror`'s body: the text of `errcode` (outside 1..=17,
/// "unknown error code"), then the offset when `preg` has one set,
/// written only through the buffer's token and NUL-terminated when there
/// is room; the full text's length plus 1.
///
/// # Safety
///
/// The tokens are the arguments' own ([`object::c_struct_ref`]'s and
/// [`object::c_buffer`]'s contracts).
// `errcode` is positive where it is cast (checked first).
#[allow(clippy::cast_sign_loss)]
unsafe fn regerror_in(
    errcode: c_int,
    preg: *const RegexT,
    errbuf: *mut u8,
    errbuf_size: usize,
    Tracked(s): Tracked<&CStruct<RegexT>>,
    Tracked(b): Tracked<CBuf<u8>>,
) -> (r: usize)
    requires
        s.ptr() == preg as *mut RegexT,
        b.is(errbuf, errbuf_size),
    ensures
        r >= 1,
{
    let message: &str = if 0 < errcode && (errcode as usize) < PSTRING.len() {
        PSTRING[errcode as usize]
    } else {
        "unknown error code"
    };
    let erroffset = if preg.is_null() {
        usize::MAX
    } else {
        let p: &RegexT = ptr_ref(preg as *mut RegexT, Tracked(s.perm()));
        p.re_erroffset
    };
    // SAFETY: `b` is the buffer's token.
    let mut out = unsafe { OutBuf::from_c(errbuf, errbuf_size, Tracked(b)) };
    out.extend(message.as_bytes());
    if erroffset != usize::MAX {
        // Upstream prints `(int)re_erroffset`: the low 32 bits, signed.
        #[allow(clippy::cast_possible_truncation, clippy::cast_possible_wrap)]
        let low = (erroffset & 0xffff_ffff) as u32 as i32;
        let text = offset_text(low);
        out.extend(text.as_slice());
    }
    match out.finish_nul(0) {
        Ok(len) => len.saturating_add(1),
        Err(needed) => needed,
    }
}

/// The body of `pcre2_regerror`.
///
/// # Safety
///
/// As `pcre2_regerror`.
unsafe fn regerror(errcode: c_int, preg: *const RegexT, errbuf: *mut c_char, errbuf_size: usize) -> usize {
    guard(0, || {
        test_hook();
        // SAFETY: the caller contract is c_struct_ref's: NULL or a readable
        // regex_t.
        let s = unsafe { object::c_struct_ref(preg) };
        let e = errbuf.cast::<u8>();
        // SAFETY: the caller contract is c_buffer's: `errbuf_size` writable
        // bytes at `errbuf`.
        let b = unsafe { object::c_buffer(e, errbuf_size) };
        // SAFETY: the tokens are the arguments' own.
        unsafe { regerror_in(errcode, preg, e, errbuf_size, s, b) }
    })
}

/// Frees the code object `pcre2_regcomp` stored (`pcre2_code_free_8`).
///
/// Trusted (S-cr13): the versioned import; NULL is ignored.
///
/// # Safety
///
/// `code` is NULL or the code `pcre2_regcomp` stored, not used after.
#[verifier::external_body]
unsafe fn code_free(code: *mut c_void) {
    // SAFETY: NULL or the code pcre2_regcomp stored, freed once.
    unsafe { ffi::pcre2_code_free_8(code) };
}

/// Frees the match data `pcre2_regcomp` stored (`pcre2_match_data_free_8`).
///
/// Trusted (S-cr13): the versioned import; NULL is ignored.
///
/// # Safety
///
/// `md` is NULL or the match data `pcre2_regcomp` stored, not used after.
#[verifier::external_body]
unsafe fn match_data_free(md: *mut c_void) {
    // SAFETY: NULL or the match data pcre2_regcomp stored, freed once.
    unsafe { ffi::pcre2_match_data_free_8(md) };
}

/// `pcre2_regfree`'s body: frees the code and match data and clears both
/// pointers, so a second free or a match on the freed `regex_t` is
/// harmless; a NULL `preg` is ignored.
///
/// # Safety
///
/// `s` is `preg`'s token, and `preg`'s objects are NULL or those
/// `pcre2_regcomp` stored (`pcre2_regfree`'s contract).
unsafe fn regfree_in(preg: *mut RegexT, Tracked(s): Tracked<&mut CStruct<RegexT>>)
    requires
        old(s).ptr() == preg,
{
    if preg.is_null() {
        return;
    }
    let p: &mut RegexT = ptr_mut_ref(preg, Tracked(s.perm_mut()));
    let md = p.re_match_data;
    p.re_match_data = ptr::null_mut();
    let code = p.re_pcre2_code;
    p.re_pcre2_code = ptr::null_mut();
    // SAFETY: the caller contract above; both pointers are cleared in the
    // regex_t just above, so neither is used again.
    unsafe { match_data_free(md) };
    // SAFETY: as just above.
    unsafe { code_free(code) };
}

/// The body of `pcre2_regfree`.
///
/// # Safety
///
/// As `pcre2_regfree`.
unsafe fn regfree(preg: *mut RegexT) {
    guard((), || {
        test_hook();
        // SAFETY: the caller contract is c_struct's: NULL or a writable
        // regex_t.
        let s = unsafe { object::c_struct(preg) };
        // SAFETY: as above: its objects are pcre2_regcomp's.
        unsafe { regfree_in(preg, s) }
    })
}

/// `size_t pcre2_regerror(int errcode, const regex_t *preg, char *errbuf, size_t errbuf_size)`
///
/// Upstream's text for `errcode` ("unknown error code" outside 1..=17),
/// followed by " at offset N" when `preg` is not NULL and its
/// `re_erroffset` is set. The text is truncated to `errbuf_size - 1` bytes
/// and always NUL-terminated when `errbuf_size` is not 0. Returns the
/// length of the full text plus 1. A NULL `errbuf` is treated as a
/// zero-size buffer (upstream writes through it).
///
/// # Safety
///
/// `preg` is NULL or points to a readable `regex_t`. `errbuf` is NULL or
/// has `errbuf_size` writable bytes.
#[verifier::assume_unsupported_attributes]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn pcre2_regerror(
    errcode: c_int,
    preg: *const RegexT,
    errbuf: *mut c_char,
    errbuf_size: usize,
) -> usize {
    // SAFETY: caller contract.
    unsafe { regerror(errcode, preg, errbuf, errbuf_size) }
}

/// `void pcre2_regfree(regex_t *preg)`
///
/// Frees the code and match data and, unlike upstream, clears both
/// pointers, so a second `regfree` or a `regexec` on the freed `regex_t` is
/// harmless. A NULL `preg` is ignored (upstream crashes).
///
/// # Safety
///
/// `preg` is NULL or points to a writable `regex_t` from `pcre2_regcomp`,
/// zeroed, or already freed.
#[verifier::assume_unsupported_attributes]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn pcre2_regfree(preg: *mut RegexT) {
    // SAFETY: caller contract.
    unsafe { regfree(preg) }
}

} // verus!

#[cfg(test)]
#[allow(clippy::multiple_unsafe_ops_per_block)]
mod tests;
