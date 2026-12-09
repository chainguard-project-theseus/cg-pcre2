//! The `_8`, `_16` and `_32` exports called through function pointers, as
//! C calls them (design 4.9 rule 7, #196): compile, match, the ovector,
//! the name table, the substring functions in code units, the error texts
//! of each width and every context setter; and the negative cases: an
//! object of one width given to another width's functions, NULL
//! arguments, zero-terminated wide strings, short buffers and lengths no
//! buffer can have.

#![allow(
    clippy::multiple_unsafe_ops_per_block,
    clippy::undocumented_unsafe_blocks,
    clippy::unwrap_used,
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    clippy::type_complexity,
    unreachable_pub
)]

use core::ffi::{c_int, c_void};
use core::fmt::Debug;
use core::ptr;
use core::sync::atomic::{AtomicUsize, Ordering};

use cg_pcre2::codes;
use cg_pcre2::options::{EXTRA_ALT_BSUX, UTF};
use cg_pcre2::vm::CodeUnit;
use cg_pcre2_capi::code::*;
use cg_pcre2_capi::context::*;
use cg_pcre2_capi::info::*;
use cg_pcre2_capi::matching::*;
use cg_pcre2_capi::substring::*;
use cg_pcre2_capi::tables::*;
use cg_pcre2_capi::*;

const ZERO_TERMINATED: usize = usize::MAX;
const UNSET: usize = usize::MAX;

// pcre2.h constants the tests use.
const CONFIG_VERSION: u32 = 11;
const CONFIG_COMPILED_WIDTHS: u32 = 14;
const CONFIG_EFFECTIVE_LINKSIZE: u32 = 16;
const INFO_BSR: u32 = 3;
const INFO_CAPTURECOUNT: u32 = 4;
const INFO_FIRSTCODEUNIT: u32 = 5;
const INFO_JITSIZE: u32 = 10;
const INFO_MINLENGTH: u32 = 16;
const INFO_NAMECOUNT: u32 = 17;
const INFO_NAMEENTRYSIZE: u32 = 18;
const INFO_NAMETABLE: u32 = 19;
const INFO_NEWLINE: u32 = 20;
const INFO_SIZE: u32 = 22;
const INFO_EXTRAOPTIONS: u32 = 26;
const NEWLINE_CRLF: u32 = 3;
const BSR_ANYCRLF: u32 = 2;

type Gc<A> = *mut GeneralContext<<A as Api>::U>;
type Cc<A> = *mut CompileContext<<A as Api>::U>;
type Mc<A> = *mut MatchContext<<A as Api>::U>;
type Co<A> = *mut Code<<A as Api>::U>;
type Md<A> = *mut MatchData<<A as Api>::U>;

/// Declares [`Api`], one width's exports as function pointers, and its
/// three implementations from one list of (name, type, exports).
macro_rules! api {
    ($($k:ident: $t:ty = [$f8:ident, $f16:ident, $f32:ident];)*) => {
        trait Api {
            type U: CodeUnit + Debug + Into<u32> + TryFrom<u32>;
            const BITS: u32;
            $(const $k: $t;)*
        }
        struct W8;
        impl Api for W8 {
            type U = u8;
            const BITS: u32 = 8;
            $(const $k: $t = $f8;)*
        }
        struct W16;
        impl Api for W16 {
            type U = u16;
            const BITS: u32 = 16;
            $(const $k: $t = $f16;)*
        }
        struct W32;
        impl Api for W32 {
            type U = u32;
            const BITS: u32 = 32;
            $(const $k: $t = $f32;)*
        }
    };
}

api! {
    CONFIG: unsafe extern "C" fn(u32, *mut c_void) -> c_int =
        [pcre2_config_8, pcre2_config_16, pcre2_config_32];
    ERROR_MESSAGE: unsafe extern "C" fn(c_int, *mut Self::U, usize) -> c_int =
        [pcre2_get_error_message_8, pcre2_get_error_message_16, pcre2_get_error_message_32];

    GC_CREATE: unsafe extern "C" fn(Option<MallocPtr>, Option<FreePtr>, *mut c_void)
        -> *mut GeneralContext<Self::U> = [
        pcre2_general_context_create_8,
        pcre2_general_context_create_16,
        pcre2_general_context_create_32
    ];
    GC_COPY: unsafe extern "C" fn(*mut GeneralContext<Self::U>) -> *mut GeneralContext<Self::U> = [
        pcre2_general_context_copy_8,
        pcre2_general_context_copy_16,
        pcre2_general_context_copy_32
    ];
    GC_FREE: unsafe extern "C" fn(*mut GeneralContext<Self::U>) = [
        pcre2_general_context_free_8,
        pcre2_general_context_free_16,
        pcre2_general_context_free_32
    ];

    CC_CREATE: unsafe extern "C" fn(*mut GeneralContext<Self::U>) -> *mut CompileContext<Self::U> = [
        pcre2_compile_context_create_8,
        pcre2_compile_context_create_16,
        pcre2_compile_context_create_32
    ];
    CC_COPY: unsafe extern "C" fn(*mut CompileContext<Self::U>) -> *mut CompileContext<Self::U> = [
        pcre2_compile_context_copy_8,
        pcre2_compile_context_copy_16,
        pcre2_compile_context_copy_32
    ];
    CC_FREE: unsafe extern "C" fn(*mut CompileContext<Self::U>) = [
        pcre2_compile_context_free_8,
        pcre2_compile_context_free_16,
        pcre2_compile_context_free_32
    ];
    SET_BSR: unsafe extern "C" fn(*mut CompileContext<Self::U>, u32) -> c_int =
        [pcre2_set_bsr_8, pcre2_set_bsr_16, pcre2_set_bsr_32];
    SET_NEWLINE: unsafe extern "C" fn(*mut CompileContext<Self::U>, u32) -> c_int =
        [pcre2_set_newline_8, pcre2_set_newline_16, pcre2_set_newline_32];
    SET_TABLES: unsafe extern "C" fn(*mut CompileContext<Self::U>, *const u8) -> c_int = [
        pcre2_set_character_tables_8,
        pcre2_set_character_tables_16,
        pcre2_set_character_tables_32
    ];
    SET_EXTRA: unsafe extern "C" fn(*mut CompileContext<Self::U>, u32) -> c_int = [
        pcre2_set_compile_extra_options_8,
        pcre2_set_compile_extra_options_16,
        pcre2_set_compile_extra_options_32
    ];
    SET_PARENS: unsafe extern "C" fn(*mut CompileContext<Self::U>, u32) -> c_int = [
        pcre2_set_parens_nest_limit_8,
        pcre2_set_parens_nest_limit_16,
        pcre2_set_parens_nest_limit_32
    ];
    SET_MAX_LEN: unsafe extern "C" fn(*mut CompileContext<Self::U>, usize) -> c_int = [
        pcre2_set_max_pattern_length_8,
        pcre2_set_max_pattern_length_16,
        pcre2_set_max_pattern_length_32
    ];
    SET_MAX_COMPILED: unsafe extern "C" fn(*mut CompileContext<Self::U>, usize) -> c_int = [
        pcre2_set_max_pattern_compiled_length_8,
        pcre2_set_max_pattern_compiled_length_16,
        pcre2_set_max_pattern_compiled_length_32
    ];
    SET_MAX_LOOKBEHIND: unsafe extern "C" fn(*mut CompileContext<Self::U>, u32) -> c_int = [
        pcre2_set_max_varlookbehind_8,
        pcre2_set_max_varlookbehind_16,
        pcre2_set_max_varlookbehind_32
    ];
    SET_GUARD: unsafe extern "C" fn(*mut CompileContext<Self::U>, Option<RecursionGuardPtr>, *mut c_void)
        -> c_int = [
        pcre2_set_compile_recursion_guard_8,
        pcre2_set_compile_recursion_guard_16,
        pcre2_set_compile_recursion_guard_32
    ];
    SET_OPTIMIZE: unsafe extern "C" fn(*mut CompileContext<Self::U>, u32) -> c_int =
        [pcre2_set_optimize_8, pcre2_set_optimize_16, pcre2_set_optimize_32];

    MC_CREATE: unsafe extern "C" fn(*mut GeneralContext<Self::U>) -> *mut MatchContext<Self::U> = [
        pcre2_match_context_create_8,
        pcre2_match_context_create_16,
        pcre2_match_context_create_32
    ];
    MC_COPY: unsafe extern "C" fn(*mut MatchContext<Self::U>) -> *mut MatchContext<Self::U> = [
        pcre2_match_context_copy_8,
        pcre2_match_context_copy_16,
        pcre2_match_context_copy_32
    ];
    MC_FREE: unsafe extern "C" fn(*mut MatchContext<Self::U>) = [
        pcre2_match_context_free_8,
        pcre2_match_context_free_16,
        pcre2_match_context_free_32
    ];
    SET_MATCH_LIMIT: unsafe extern "C" fn(*mut MatchContext<Self::U>, u32) -> c_int =
        [pcre2_set_match_limit_8, pcre2_set_match_limit_16, pcre2_set_match_limit_32];
    SET_DEPTH_LIMIT: unsafe extern "C" fn(*mut MatchContext<Self::U>, u32) -> c_int =
        [pcre2_set_depth_limit_8, pcre2_set_depth_limit_16, pcre2_set_depth_limit_32];
    SET_RECURSION_LIMIT: unsafe extern "C" fn(*mut MatchContext<Self::U>, u32) -> c_int = [
        pcre2_set_recursion_limit_8,
        pcre2_set_recursion_limit_16,
        pcre2_set_recursion_limit_32
    ];
    SET_HEAP_LIMIT: unsafe extern "C" fn(*mut MatchContext<Self::U>, u32) -> c_int =
        [pcre2_set_heap_limit_8, pcre2_set_heap_limit_16, pcre2_set_heap_limit_32];
    SET_OFFSET_LIMIT: unsafe extern "C" fn(*mut MatchContext<Self::U>, usize) -> c_int =
        [pcre2_set_offset_limit_8, pcre2_set_offset_limit_16, pcre2_set_offset_limit_32];
    SET_RECURSION_MM: unsafe extern "C" fn(
        *mut MatchContext<Self::U>,
        Option<MallocPtr>,
        Option<FreePtr>,
        *mut c_void,
    ) -> c_int = [
        pcre2_set_recursion_memory_management_8,
        pcre2_set_recursion_memory_management_16,
        pcre2_set_recursion_memory_management_32
    ];
    SET_CALLOUT: unsafe extern "C" fn(*mut MatchContext<Self::U>, Option<CalloutPtr>, *mut c_void)
        -> c_int = [pcre2_set_callout_8, pcre2_set_callout_16, pcre2_set_callout_32];
    SET_SUB_CALLOUT: unsafe extern "C" fn(
        *mut MatchContext<Self::U>,
        Option<CalloutPtr>,
        *mut c_void,
    ) -> c_int = [
        pcre2_set_substitute_callout_8,
        pcre2_set_substitute_callout_16,
        pcre2_set_substitute_callout_32
    ];
    SET_CASE_CALLOUT: unsafe extern "C" fn(
        *mut MatchContext<Self::U>,
        Option<CaseCalloutPtr<Self::U>>,
        *mut c_void,
    ) -> c_int = [
        pcre2_set_substitute_case_callout_8,
        pcre2_set_substitute_case_callout_16,
        pcre2_set_substitute_case_callout_32
    ];

    COMPILE: unsafe extern "C" fn(
        *const Self::U,
        usize,
        u32,
        *mut c_int,
        *mut usize,
        *mut CompileContext<Self::U>,
    ) -> *mut Code<Self::U> = [pcre2_compile_8, pcre2_compile_16, pcre2_compile_32];
    CODE_FREE: unsafe extern "C" fn(*mut Code<Self::U>) =
        [pcre2_code_free_8, pcre2_code_free_16, pcre2_code_free_32];
    CODE_COPY: unsafe extern "C" fn(*const Code<Self::U>) -> *mut Code<Self::U> =
        [pcre2_code_copy_8, pcre2_code_copy_16, pcre2_code_copy_32];
    CODE_COPY_TABLES: unsafe extern "C" fn(*const Code<Self::U>) -> *mut Code<Self::U> = [
        pcre2_code_copy_with_tables_8,
        pcre2_code_copy_with_tables_16,
        pcre2_code_copy_with_tables_32
    ];
    PATTERN_INFO: unsafe extern "C" fn(*const Code<Self::U>, u32, *mut c_void) -> c_int =
        [pcre2_pattern_info_8, pcre2_pattern_info_16, pcre2_pattern_info_32];
    PATTERN_FLAGS: unsafe extern "C" fn(*const Code<Self::U>, *mut u32) -> c_int =
        [cg_pcre2_pattern_flags_8, cg_pcre2_pattern_flags_16, cg_pcre2_pattern_flags_32];

    MD_CREATE: unsafe extern "C" fn(u32, *mut GeneralContext<Self::U>) -> *mut MatchData<Self::U> =
        [pcre2_match_data_create_8, pcre2_match_data_create_16, pcre2_match_data_create_32];
    MD_FROM_PATTERN: unsafe extern "C" fn(
        *const Code<Self::U>,
        *mut GeneralContext<Self::U>,
    ) -> *mut MatchData<Self::U> = [
        pcre2_match_data_create_from_pattern_8,
        pcre2_match_data_create_from_pattern_16,
        pcre2_match_data_create_from_pattern_32
    ];
    MD_FREE: unsafe extern "C" fn(*mut MatchData<Self::U>) =
        [pcre2_match_data_free_8, pcre2_match_data_free_16, pcre2_match_data_free_32];
    OVECTOR_COUNT: unsafe extern "C" fn(*mut MatchData<Self::U>) -> u32 =
        [pcre2_get_ovector_count_8, pcre2_get_ovector_count_16, pcre2_get_ovector_count_32];
    OVECTOR_POINTER: unsafe extern "C" fn(*mut MatchData<Self::U>) -> *mut usize = [
        pcre2_get_ovector_pointer_8,
        pcre2_get_ovector_pointer_16,
        pcre2_get_ovector_pointer_32
    ];
    STARTCHAR: unsafe extern "C" fn(*mut MatchData<Self::U>) -> usize =
        [pcre2_get_startchar_8, pcre2_get_startchar_16, pcre2_get_startchar_32];
    LEFTCHAR: unsafe extern "C" fn(*mut MatchData<Self::U>) -> usize =
        [cg_pcre2_get_leftchar_8, cg_pcre2_get_leftchar_16, cg_pcre2_get_leftchar_32];
    RIGHTCHAR: unsafe extern "C" fn(*mut MatchData<Self::U>) -> usize =
        [cg_pcre2_get_rightchar_8, cg_pcre2_get_rightchar_16, cg_pcre2_get_rightchar_32];
    MARK: unsafe extern "C" fn(*mut MatchData<Self::U>) -> *const Self::U =
        [pcre2_get_mark_8, pcre2_get_mark_16, pcre2_get_mark_32];
    MD_SIZE: unsafe extern "C" fn(*mut MatchData<Self::U>) -> usize = [
        pcre2_get_match_data_size_8,
        pcre2_get_match_data_size_16,
        pcre2_get_match_data_size_32
    ];
    HEAPFRAMES: unsafe extern "C" fn(*mut MatchData<Self::U>) -> usize = [
        pcre2_get_match_data_heapframes_size_8,
        pcre2_get_match_data_heapframes_size_16,
        pcre2_get_match_data_heapframes_size_32
    ];
    MATCH: unsafe extern "C" fn(
        *const Code<Self::U>,
        *const Self::U,
        usize,
        usize,
        u32,
        *mut MatchData<Self::U>,
        *mut MatchContext<Self::U>,
    ) -> c_int = [pcre2_match_8, pcre2_match_16, pcre2_match_32];

    LENGTH_BYNUMBER: unsafe extern "C" fn(*mut MatchData<Self::U>, u32, *mut usize) -> c_int = [
        pcre2_substring_length_bynumber_8,
        pcre2_substring_length_bynumber_16,
        pcre2_substring_length_bynumber_32
    ];
    LENGTH_BYNAME: unsafe extern "C" fn(*mut MatchData<Self::U>, *const Self::U, *mut usize)
        -> c_int = [
        pcre2_substring_length_byname_8,
        pcre2_substring_length_byname_16,
        pcre2_substring_length_byname_32
    ];
    COPY_BYNUMBER: unsafe extern "C" fn(*mut MatchData<Self::U>, u32, *mut Self::U, *mut usize)
        -> c_int = [
        pcre2_substring_copy_bynumber_8,
        pcre2_substring_copy_bynumber_16,
        pcre2_substring_copy_bynumber_32
    ];
    COPY_BYNAME: unsafe extern "C" fn(
        *mut MatchData<Self::U>,
        *const Self::U,
        *mut Self::U,
        *mut usize,
    ) -> c_int = [
        pcre2_substring_copy_byname_8,
        pcre2_substring_copy_byname_16,
        pcre2_substring_copy_byname_32
    ];
    GET_BYNUMBER: unsafe extern "C" fn(*mut MatchData<Self::U>, u32, *mut *mut Self::U, *mut usize)
        -> c_int = [
        pcre2_substring_get_bynumber_8,
        pcre2_substring_get_bynumber_16,
        pcre2_substring_get_bynumber_32
    ];
    GET_BYNAME: unsafe extern "C" fn(
        *mut MatchData<Self::U>,
        *const Self::U,
        *mut *mut Self::U,
        *mut usize,
    ) -> c_int = [
        pcre2_substring_get_byname_8,
        pcre2_substring_get_byname_16,
        pcre2_substring_get_byname_32
    ];
    SUBSTRING_FREE: unsafe extern "C" fn(*mut Self::U) =
        [pcre2_substring_free_8, pcre2_substring_free_16, pcre2_substring_free_32];
    LIST_GET: unsafe extern "C" fn(*mut MatchData<Self::U>, *mut *mut *mut Self::U, *mut *mut usize)
        -> c_int = [
        pcre2_substring_list_get_8,
        pcre2_substring_list_get_16,
        pcre2_substring_list_get_32
    ];
    LIST_FREE: unsafe extern "C" fn(*mut *mut Self::U) = [
        pcre2_substring_list_free_8,
        pcre2_substring_list_free_16,
        pcre2_substring_list_free_32
    ];
    NAMETABLE_SCAN: unsafe extern "C" fn(
        *const Code<Self::U>,
        *const Self::U,
        *mut *const Self::U,
        *mut *const Self::U,
    ) -> c_int = [
        pcre2_substring_nametable_scan_8,
        pcre2_substring_nametable_scan_16,
        pcre2_substring_nametable_scan_32
    ];
    NUMBER_FROM_NAME: unsafe extern "C" fn(*const Code<Self::U>, *const Self::U) -> c_int = [
        pcre2_substring_number_from_name_8,
        pcre2_substring_number_from_name_16,
        pcre2_substring_number_from_name_32
    ];

    MAKETABLES: unsafe extern "C" fn(*mut GeneralContext<Self::U>) -> *const u8 =
        [pcre2_maketables_8, pcre2_maketables_16, pcre2_maketables_32];
    MAKETABLES_FREE: unsafe extern "C" fn(*mut GeneralContext<Self::U>, *const u8) =
        [pcre2_maketables_free_8, pcre2_maketables_free_16, pcre2_maketables_free_32];
}

/// `s` (ASCII, or `\u{...}` characters that fit a unit) as units of `A`.
fn units<A: Api>(s: &str) -> Vec<A::U> {
    s.chars()
        .map(|c| A::U::try_from(u32::from(c)).ok().unwrap())
        .collect()
}

/// `s` and a zero unit.
fn units_z<A: Api>(s: &str) -> Vec<A::U> {
    let mut v = units::<A>(s);
    v.push(unit::<A>(0));
    v
}

fn unit<A: Api>(n: u32) -> A::U {
    A::U::try_from(n).ok().unwrap()
}

fn values<A: Api>(s: &[A::U]) -> Vec<u32> {
    s.iter().map(|&u| u.into()).collect()
}

/// Compiles `pattern` with `options` and `ccontext`: the code, the error
/// code and the error offset.
fn compile_cx<A: Api>(pattern: &[A::U], options: u32, cc: Cc<A>) -> (Co<A>, c_int, usize) {
    let (mut rc, mut off) = (-7, 99usize);
    let code = unsafe {
        (A::COMPILE)(
            pattern.as_ptr(),
            pattern.len(),
            options,
            &raw mut rc,
            &raw mut off,
            cc,
        )
    };
    (code, rc, off)
}

fn compile<A: Api>(pattern: &str) -> Co<A> {
    let (code, rc, off) = compile_cx::<A>(&units::<A>(pattern), 0, ptr::null_mut());
    assert!(!code.is_null(), "{pattern}: error {rc} at {off}");
    assert_eq!(rc, 100);
    code
}

fn info_u32<A: Api>(code: Co<A>, what: u32) -> (c_int, u32) {
    let mut n = 0x5a5a_5a5au32;
    let rc = unsafe { (A::PATTERN_INFO)(code, what, (&raw mut n).cast()) };
    (rc, n)
}

/// Matches `subject` from `start`: the return code and the ovector.
fn run<A: Api>(code: Co<A>, subject: &[A::U], start: usize, md: Md<A>, mc: Mc<A>) -> c_int {
    unsafe { (A::MATCH)(code, subject.as_ptr(), subject.len(), start, 0, md, mc) }
}

fn ovector<A: Api>(md: Md<A>) -> Vec<usize> {
    unsafe {
        let n = (A::OVECTOR_COUNT)(md) as usize * 2;
        core::slice::from_raw_parts((A::OVECTOR_POINTER)(md), n).to_vec()
    }
}

/// Every export of the width works on its own objects.
fn round_trip<A: Api>() {
    let code = compile::<A>("(?<year>\\d+)-(?<m>\\d\\d)(*MARK:mk)");
    let md = unsafe { (A::MD_FROM_PATTERN)(code, ptr::null_mut()) };
    assert!(!md.is_null());
    unsafe {
        assert_eq!((A::OVECTOR_COUNT)(md), 3);
        assert!((A::MD_SIZE)(md) > 0);
        assert_eq!((A::HEAPFRAMES)(md), 0);
    }
    let subject = units::<A>("on 2026-10 ok");
    assert_eq!(run::<A>(code, &subject, 0, md, ptr::null_mut()), 3);
    assert_eq!(ovector::<A>(md), [3, 10, 3, 7, 8, 10]);
    unsafe {
        assert_eq!((A::STARTCHAR)(md), 3);
        assert_eq!((A::LEFTCHAR)(md), 3);
        assert!((A::RIGHTCHAR)(md) >= 10);
        // The mark: its length unit, the name and a zero unit.
        let mark = (A::MARK)(md);
        assert!(!mark.is_null());
        let with_len = core::slice::from_raw_parts(mark.sub(1), 4);
        assert_eq!(values::<A>(with_len), [2, 'm' as u32, 'k' as u32, 0]);
    }

    // Substrings, in code units.
    let mut len = 0usize;
    unsafe {
        assert_eq!((A::LENGTH_BYNUMBER)(md, 1, &raw mut len), 0);
        assert_eq!(len, 4);
        let name = units_z::<A>("m");
        assert_eq!((A::LENGTH_BYNAME)(md, name.as_ptr(), &raw mut len), 0);
        assert_eq!(len, 2);

        let mut buf = vec![unit::<A>(0x5a); 8];
        let mut size = buf.len();
        assert_eq!(
            (A::COPY_BYNUMBER)(md, 1, buf.as_mut_ptr(), &raw mut size),
            0
        );
        assert_eq!(size, 4);
        assert_eq!(values::<A>(&buf[..6]), [50, 48, 50, 54, 0, 0x5a]);
        let mut size = buf.len();
        assert_eq!(
            (A::COPY_BYNAME)(md, name.as_ptr(), buf.as_mut_ptr(), &raw mut size),
            0
        );
        assert_eq!((size, values::<A>(&buf[..3])), (2, vec![49, 48, 0]));

        let mut got: *mut A::U = ptr::null_mut();
        let mut size = 0;
        assert_eq!((A::GET_BYNUMBER)(md, 0, &raw mut got, &raw mut size), 0);
        assert_eq!(size, 7);
        let s = core::slice::from_raw_parts(got, 8);
        assert_eq!(values::<A>(s), [50, 48, 50, 54, 45, 49, 48, 0]);
        (A::SUBSTRING_FREE)(got);
        let year = units_z::<A>("year");
        assert_eq!(
            (A::GET_BYNAME)(md, year.as_ptr(), &raw mut got, &raw mut size),
            0
        );
        assert_eq!(size, 4);
        (A::SUBSTRING_FREE)(got);

        let mut list: *mut *mut A::U = ptr::null_mut();
        let mut lengths: *mut usize = ptr::null_mut();
        assert_eq!((A::LIST_GET)(md, &raw mut list, &raw mut lengths), 0);
        let lens = core::slice::from_raw_parts(lengths, 3);
        assert_eq!(lens, [7, 4, 2]);
        let ptrs = core::slice::from_raw_parts(list, 4);
        assert!(ptrs[3].is_null());
        for (i, want) in ["2026-10", "2026", "10"].iter().enumerate() {
            assert_eq!(ptrs[i].addr() % align_of::<A::U>(), 0);
            let s = core::slice::from_raw_parts(ptrs[i], want.len() + 1);
            assert_eq!(s, units_z::<A>(want).as_slice());
        }
        (A::LIST_FREE)(list);

        assert_eq!((A::NUMBER_FROM_NAME)(code, year.as_ptr()), 1);
        let (mut first, mut last) = (ptr::null(), ptr::null());
        let size = (A::NAMETABLE_SCAN)(code, name.as_ptr(), &raw mut first, &raw mut last);
        assert_eq!(first, last);
        let entry = core::slice::from_raw_parts(first, size as usize);
        // The group number: two big-endian bytes at 8 bits, one unit wider.
        let head: &[u32] = if A::BITS == 8 { &[0, 2] } else { &[2] };
        assert_eq!(&values::<A>(entry)[..head.len()], head);
    }

    // Copies share the pattern.
    unsafe {
        let a = (A::CODE_COPY)(code);
        let b = (A::CODE_COPY_TABLES)(code);
        assert!(!a.is_null() && !b.is_null());
        (A::CODE_FREE)(code);
        assert_eq!(run::<A>(a, &subject, 0, md, ptr::null_mut()), 3);
        assert_eq!(info_u32::<A>(b, INFO_CAPTURECOUNT), (0, 2));
        let mut flags = 7u32;
        assert_eq!((A::PATTERN_FLAGS)(b, &raw mut flags), 0);
        assert_eq!(flags, 0);
        let mut size = 0usize;
        assert_eq!(
            (A::PATTERN_INFO)(a, INFO_JITSIZE, (&raw mut size).cast()),
            0
        );
        assert_eq!(size, 0);
        (A::CODE_FREE)(a);
        (A::CODE_FREE)(b);
        (A::MD_FREE)(md);
    }
}

#[test]
fn round_trip_every_width() {
    round_trip::<W8>();
    round_trip::<W16>();
    round_trip::<W32>();
}

/// The name table in the width's layout (upstream's `add_name_to_table`).
fn name_table<A: Api>(want: &[u32]) {
    let code = compile::<A>("(?<a>.)(?<bcd>.)");
    assert_eq!(info_u32::<A>(code, INFO_NAMECOUNT), (0, 2));
    let (_, entry) = info_u32::<A>(code, INFO_NAMEENTRYSIZE);
    let mut table: *const A::U = ptr::null();
    unsafe {
        assert_eq!(
            (A::PATTERN_INFO)(code, INFO_NAMETABLE, (&raw mut table).cast()),
            0
        );
        assert_eq!(table.addr() % align_of::<A::U>(), 0);
        let units = core::slice::from_raw_parts(table, 2 * entry as usize);
        assert_eq!(values::<A>(units), want);
        let mut size = 0usize;
        assert_eq!(
            (A::PATTERN_INFO)(code, INFO_SIZE, (&raw mut size).cast()),
            0
        );
        // The table lives inside the code block.
        assert!(table.addr() > code.addr() && table.addr() < code.addr() + size);
        (A::CODE_FREE)(code);
    }
}

#[test]
fn name_table_per_width() {
    let (a, b, c, d) = ('a' as u32, 'b' as u32, 'c' as u32, 'd' as u32);
    name_table::<W8>(&[0, 1, a, 0, 0, 0, 0, 2, b, c, d, 0]);
    name_table::<W16>(&[1, a, 0, 0, 0, 2, b, c, d, 0]);
    name_table::<W32>(&[1, a, 0, 0, 0, 2, b, c, d, 0]);
}

// Characters above 0xff, UTF-16 surrogate pairs and UTF-32 units: offsets
// are in code units.
#[test]
fn wide_characters() {
    let code = compile::<W16>("\\x{100}+");
    let md = unsafe { (W16::MD_CREATE)(2, ptr::null_mut()) };
    let subject = [0x41u16, 0x100, 0x100, 0x42];
    assert_eq!(run::<W16>(code, &subject, 0, md, ptr::null_mut()), 1);
    assert_eq!(&ovector::<W16>(md)[..2], [1, 3]);
    assert_eq!(info_u32::<W16>(code, INFO_FIRSTCODEUNIT), (0, 0x100));
    unsafe { (W16::CODE_FREE)(code) };

    // UTF-16: one character is two units.
    let (code, rc, _) = compile_cx::<W16>(&units::<W16>("^.b"), UTF, ptr::null_mut());
    assert_eq!(rc, 100);
    let subject = [0xd83d, 0xde00, 0x62];
    assert_eq!(run::<W16>(code, &subject, 0, md, ptr::null_mut()), 1);
    assert_eq!(&ovector::<W16>(md)[..2], [0, 3]);
    unsafe {
        (W16::CODE_FREE)(code);
        (W16::MD_FREE)(md);
    }

    let code = compile::<W32>("\\x{10ffff}");
    let md = unsafe { (W32::MD_CREATE)(1, ptr::null_mut()) };
    assert_eq!(run::<W32>(code, &[1, 0x10_ffff], 0, md, ptr::null_mut()), 1);
    assert_eq!(ovector::<W32>(md), [1, 2]);
    unsafe {
        (W32::CODE_FREE)(code);
        (W32::MD_FREE)(md);
    }
}

/// `pcre2_get_error_message` and `pcre2_config` write units of the width.
fn texts<A: Api>() {
    let want = format!(
        "\\C is not allowed in a lookbehind assertion in UTF-{} mode",
        A::BITS
    );
    let mut buf = vec![unit::<A>(0x5a); 100];
    let rc = unsafe { (A::ERROR_MESSAGE)(136, buf.as_mut_ptr(), buf.len()) };
    assert_eq!(rc as usize, want.len());
    assert_eq!(buf[..=want.len()], units_z::<A>(&want)[..]);
    assert_eq!(buf[want.len() + 1], unit::<A>(0x5a));
    // Negative: truncated (still terminated), and nothing past the
    // buffer; an unknown code writes nothing.
    let mut buf = vec![unit::<A>(0x5a); 6];
    let rc = unsafe { (A::ERROR_MESSAGE)(codes::ERROR_NOMATCH, buf.as_mut_ptr(), 4) };
    assert_eq!(rc, codes::ERROR_NOMEMORY);
    assert_eq!(values::<A>(&buf), [110, 111, 32, 0, 0x5a, 0x5a]);
    let rc = unsafe { (A::ERROR_MESSAGE)(50, buf.as_mut_ptr(), 6) };
    assert_eq!(rc, codes::ERROR_BADDATA);
    assert_eq!(values::<A>(&buf), [110, 111, 32, 0, 0x5a, 0x5a]);
    // INT_MIN is "no error", as libpcre2 10.49's shipped library answers
    // it (#2385); INT_MIN + 1 is not a code.
    let mut buf = vec![unit::<A>(0x5a); 10];
    let rc = unsafe { (A::ERROR_MESSAGE)(i32::MIN, buf.as_mut_ptr(), 10) };
    assert_eq!(rc, 8);
    assert_eq!(buf[..9], units_z::<A>("no error")[..]);
    assert_eq!(buf[9], unit::<A>(0x5a));
    let rc = unsafe { (A::ERROR_MESSAGE)(i32::MIN + 1, buf.as_mut_ptr(), 10) };
    assert_eq!(rc, codes::ERROR_BADDATA);
    let rc = unsafe { (A::ERROR_MESSAGE)(codes::ERROR_NOMATCH, ptr::null_mut(), 0) };
    assert_eq!(rc, codes::ERROR_NOMEMORY);
    let rc = unsafe { (A::ERROR_MESSAGE)(codes::ERROR_NOMATCH, ptr::null_mut(), 9) };
    assert_eq!(rc, codes::ERROR_NULL);

    unsafe {
        let len = (A::CONFIG)(CONFIG_VERSION, ptr::null_mut());
        // #2204: manuals through 10.47 let a caller pass 24 code units.
        assert!(len <= 24, "{len}");
        let mut buf = vec![unit::<A>(0x5a); len as usize + 1];
        assert_eq!((A::CONFIG)(CONFIG_VERSION, buf.as_mut_ptr().cast()), len);
        let text: String = values::<A>(&buf[..len as usize - 1])
            .into_iter()
            .map(|v| char::from_u32(v).unwrap())
            .collect();
        assert_eq!(text, "10.49 2026-09-28 (cg)");
        assert_eq!(values::<A>(&buf[len as usize - 1..]), [0, 0x5a]);
        let mut n = 0u32;
        assert_eq!(
            (A::CONFIG)(CONFIG_EFFECTIVE_LINKSIZE, (&raw mut n).cast()),
            0
        );
        assert_eq!(n, if A::BITS == 32 { 4 } else { 2 });
        assert_eq!((A::CONFIG)(CONFIG_COMPILED_WIDTHS, (&raw mut n).cast()), 0);
        assert_eq!(n, 7);
        assert_eq!((A::CONFIG)(99, (&raw mut n).cast()), codes::ERROR_BADOPTION);
    }
}

#[test]
fn texts_per_width() {
    texts::<W8>();
    texts::<W16>();
    texts::<W32>();
}

unsafe extern "C-unwind" fn count_guard(_depth: u32, data: *mut c_void) -> c_int {
    unsafe { *data.cast::<u32>() += 1 };
    0
}

unsafe extern "C-unwind" fn no_callout(_block: *mut c_void, _data: *mut c_void) -> c_int {
    0
}

/// Every compile and match context setter reaches the engine at the
/// width.
fn setters<A: Api>() {
    unsafe {
        let gc = (A::GC_CREATE)(None, None, ptr::null_mut());
        let gc2 = (A::GC_COPY)(gc);
        assert!(!gc.is_null() && !gc2.is_null());
        let cc = (A::CC_CREATE)(gc);
        let mc = (A::MC_CREATE)(gc2);
        assert!(!cc.is_null() && !mc.is_null());

        let pattern = units::<A>("(a)\\r\\n");
        assert_eq!((A::SET_BSR)(cc, BSR_ANYCRLF), 0);
        assert_eq!((A::SET_NEWLINE)(cc, NEWLINE_CRLF), 0);
        assert_eq!((A::SET_EXTRA)(cc, EXTRA_ALT_BSUX), 0);
        let tables = (A::MAKETABLES)(gc);
        assert!(!tables.is_null());
        assert_eq!((A::SET_TABLES)(cc, tables), 0);
        assert_eq!((A::SET_OPTIMIZE)(cc, 0), 0);
        assert_eq!((A::SET_MAX_LOOKBEHIND)(cc, 1000), 0);
        let mut calls = 0u32;
        assert_eq!(
            (A::SET_GUARD)(
                cc,
                Some(RecursionGuardPtr(count_guard)),
                (&raw mut calls).cast()
            ),
            0
        );
        let (code, rc, _) = compile_cx::<A>(&pattern, 0, cc);
        assert_eq!(rc, 100);
        assert!(calls > 0, "the recursion guard was called");
        assert_eq!(info_u32::<A>(code, INFO_BSR), (0, BSR_ANYCRLF));
        assert_eq!(info_u32::<A>(code, INFO_NEWLINE), (0, NEWLINE_CRLF));
        assert_eq!(info_u32::<A>(code, INFO_EXTRAOPTIONS), (0, EXTRA_ALT_BSUX));
        // PCRE2_OPTIMIZATION_NONE skips the study: no minimum length.
        assert_eq!(info_u32::<A>(code, INFO_MINLENGTH), (0, 0));
        (A::CODE_FREE)(code);

        // The copy carries the settings; the limits refuse patterns.
        let cc2 = (A::CC_COPY)(cc);
        assert_eq!((A::SET_MAX_LEN)(cc2, 2), 0);
        let (code, rc, _) = compile_cx::<A>(&pattern, 0, cc2);
        assert!(code.is_null());
        assert_eq!(rc, codes::ERROR_PATTERN_STRING_TOO_LONG);
        assert_eq!((A::SET_MAX_LEN)(cc2, 100), 0);
        assert_eq!((A::SET_PARENS)(cc2, 0), 0);
        let (_, rc, _) = compile_cx::<A>(&pattern, 0, cc2);
        assert_eq!(rc, codes::ERROR_PARENTHESES_NEST_TOO_DEEP);
        assert_eq!((A::SET_PARENS)(cc2, 250), 0);
        assert_eq!((A::SET_MAX_COMPILED)(cc2, 1), 0);
        let (code, rc, _) = compile_cx::<A>(&pattern, 0, cc2);
        assert!(code.is_null() && rc != 100);
        (A::CC_FREE)(cc2);
        // The contexts point at the tables until here: the caller keeps
        // them alive while a compile can read them.
        (A::MAKETABLES_FREE)(gc, tables);

        // Match context: limits reach the matcher.
        // Upstream's minimum match limit for this one is 7803 (#240).
        let chain = compile::<A>("(*NO_START_OPT)\\D+\\C+\\C\\w+\\C.+\\C\\R+!");
        let md = (A::MD_CREATE)(2, ptr::null_mut());
        let subject = units::<A>(&"r".repeat(24));
        if cfg!(miri) {
            // Under Miri the 15,000 steps take minutes, past the shard's
            // budget under Tree Borrows (#2154, #1697): the first 8 units,
            // which need about 50 steps, are refused at 20 and finish at
            // 7803.
            assert_eq!((A::SET_MATCH_LIMIT)(mc, 20), 0);
            assert_eq!(
                run::<A>(chain, &subject[..8], 0, md, mc),
                codes::ERROR_MATCHLIMIT
            );
            assert_eq!((A::SET_MATCH_LIMIT)(mc, 7803), 0);
            assert_eq!(
                run::<A>(chain, &subject[..8], 0, md, mc),
                codes::ERROR_NOMATCH
            );
        } else {
            assert_eq!((A::SET_MATCH_LIMIT)(mc, 7000), 0);
            assert_eq!(
                run::<A>(chain, &subject, 0, md, mc),
                codes::ERROR_MATCHLIMIT
            );
            assert_eq!((A::SET_MATCH_LIMIT)(mc, 7803), 0);
            assert_eq!(run::<A>(chain, &subject, 0, md, mc), codes::ERROR_NOMATCH);
        }
        (A::CODE_FREE)(chain);
        let code = compile::<A>("(a+)+b");
        assert_eq!((A::SET_DEPTH_LIMIT)(mc, 1000), 0);
        assert_eq!((A::SET_RECURSION_LIMIT)(mc, 1000), 0);
        assert_eq!((A::SET_HEAP_LIMIT)(mc, 1000), 0);
        assert_eq!(run::<A>(code, &units::<A>("aab"), 0, md, mc), 2);
        assert_eq!((A::SET_OFFSET_LIMIT)(mc, 1), 0);
        assert_eq!(
            run::<A>(code, &subject, 0, md, mc),
            codes::ERROR_BADOFFSETLIMIT
        );
        assert_eq!((A::SET_OFFSET_LIMIT)(mc, UNSET), 0);
        assert_eq!(
            (A::SET_RECURSION_MM)(ptr::null_mut(), None, None, ptr::null_mut()),
            0
        );
        assert_eq!(
            (A::SET_CALLOUT)(mc, Some(CalloutPtr(no_callout)), ptr::null_mut()),
            0
        );
        assert_eq!(
            (A::SET_SUB_CALLOUT)(mc, Some(CalloutPtr(no_callout)), ptr::null_mut()),
            0
        );
        assert_eq!((A::SET_CASE_CALLOUT)(mc, None, ptr::null_mut()), 0);
        let mc2 = (A::MC_COPY)(mc);
        assert!(!mc2.is_null());
        assert_eq!(run::<A>(code, &units::<A>("ab"), 0, md, mc2), 2);
        (A::MC_FREE)(mc2);

        (A::MD_FREE)(md);
        (A::CODE_FREE)(code);
        (A::MC_FREE)(mc);
        (A::CC_FREE)(cc);
        (A::GC_FREE)(gc);
        (A::GC_FREE)(gc2);
    }
}

#[test]
fn every_setter_per_width() {
    setters::<W8>();
    setters::<W16>();
    setters::<W32>();
}

/// Negative: every object of width `A` is refused by width `B`'s
/// functions with `PCRE2_ERROR_BADMAGIC` (NULL from the constructors and
/// copies, ignored by the free functions), and is left working. A code
/// object given to `pcre2_match` or `pcre2_pattern_info` is
/// `PCRE2_ERROR_BADMODE` instead, as libpcre2 checks the width after the
/// magic number (#392); any other block there stays `PCRE2_ERROR_BADMAGIC`.
fn cross<A: Api, B: Api>() {
    let counts = Counts::default();
    let data = (&raw const counts).cast_mut().cast::<c_void>();
    let code_a = compile::<A>("(?<n>a)");
    let gc_a = unsafe {
        (A::GC_CREATE)(
            Some(MallocPtr(count_malloc)),
            Some(FreePtr(count_free)),
            data,
        )
    };
    // The match data and the substring blocks come from the counting
    // allocator, so a free that should be ignored can be seen not to
    // happen.
    let md_a = unsafe { (A::MD_FROM_PATTERN)(code_a, gc_a) };
    let cc_a = unsafe { (A::CC_CREATE)(ptr::null_mut()) };
    let mc_a = unsafe { (A::MC_CREATE)(ptr::null_mut()) };
    let subject_a = units::<A>("a");
    assert_eq!(run::<A>(code_a, &subject_a, 0, md_a, mc_a), 2);
    let mut got: *mut A::U = ptr::null_mut();
    let mut size = 0;
    assert_eq!(
        unsafe { (A::GET_BYNUMBER)(md_a, 1, &raw mut got, &raw mut size) },
        0
    );
    let mut list: *mut *mut A::U = ptr::null_mut();
    assert_eq!(
        unsafe { (A::LIST_GET)(md_a, &raw mut list, ptr::null_mut()) },
        0
    );

    let code: Co<B> = code_a.cast();
    let md: Md<B> = md_a.cast();
    let gc: Gc<B> = gc_a.cast();
    let cc: Cc<B> = cc_a.cast();
    let mc: Mc<B> = mc_a.cast();
    let bad = codes::ERROR_BADMAGIC;
    let mode = codes::ERROR_BADMODE;
    // Nothing of width A reaches its allocator's free from here on.
    let frees = counts.frees.load(Ordering::Relaxed);
    let subject = units::<B>("a");
    let name = units_z::<B>("n");
    let mut n = 7u32;
    let mut sz = 7usize;
    let mut buf = vec![unit::<B>(0x5a); 4];
    unsafe {
        // Code.
        assert_eq!(
            (B::PATTERN_INFO)(code, INFO_CAPTURECOUNT, (&raw mut n).cast()),
            mode
        );
        assert_eq!((B::PATTERN_FLAGS)(code, &raw mut n), bad);
        assert_eq!(n, 7);
        assert!((B::CODE_COPY)(code).is_null());
        assert!((B::CODE_COPY_TABLES)(code).is_null());
        assert!((B::MD_FROM_PATTERN)(code, ptr::null_mut()).is_null());
        assert_eq!((B::NUMBER_FROM_NAME)(code, name.as_ptr()), bad);
        (B::CODE_FREE)(code);
        let md_b = (B::MD_CREATE)(2, ptr::null_mut());
        assert_eq!(run::<B>(code, &subject, 0, md_b, ptr::null_mut()), mode);
        // Negative: a block that is not a code object, of either width,
        // stays PCRE2_ERROR_BADMAGIC.
        let cc_b = (B::CC_CREATE)(ptr::null_mut());
        for other in [cc.cast::<Code<B::U>>(), cc_b.cast()] {
            assert_eq!(run::<B>(other, &subject, 0, md_b, ptr::null_mut()), bad);
            assert_eq!(
                (B::PATTERN_INFO)(other, INFO_CAPTURECOUNT, (&raw mut n).cast()),
                bad
            );
        }
        (B::CC_FREE)(cc_b);
        (B::MD_FREE)(md_b);

        // Match data.
        let code_b = compile::<B>("a");
        assert_eq!(run::<B>(code_b, &subject, 0, md, ptr::null_mut()), bad);
        assert_eq!((B::OVECTOR_COUNT)(md), 0);
        assert!((B::OVECTOR_POINTER)(md).is_null());
        assert_eq!((B::STARTCHAR)(md), 0);
        assert_eq!((B::LEFTCHAR)(md), 0);
        assert_eq!((B::RIGHTCHAR)(md), 0);
        assert!((B::MARK)(md).is_null());
        assert_eq!((B::MD_SIZE)(md), 0);
        assert_eq!((B::HEAPFRAMES)(md), 0);
        assert_eq!((B::LENGTH_BYNUMBER)(md, 0, &raw mut sz), bad);
        assert_eq!((B::LENGTH_BYNAME)(md, name.as_ptr(), &raw mut sz), bad);
        let mut cap = buf.len();
        assert_eq!(
            (B::COPY_BYNUMBER)(md, 0, buf.as_mut_ptr(), &raw mut cap),
            bad
        );
        assert_eq!(
            (B::COPY_BYNAME)(md, name.as_ptr(), buf.as_mut_ptr(), &raw mut cap),
            bad
        );
        let mut out: *mut B::U = ptr::null_mut();
        assert_eq!((B::GET_BYNUMBER)(md, 0, &raw mut out, &raw mut sz), bad);
        assert_eq!(
            (B::GET_BYNAME)(md, name.as_ptr(), &raw mut out, &raw mut sz),
            bad
        );
        let mut l: *mut *mut B::U = ptr::null_mut();
        assert_eq!((B::LIST_GET)(md, &raw mut l, ptr::null_mut()), bad);
        assert!(out.is_null() && l.is_null());
        assert_eq!((sz, cap), (7, 4));
        assert!(values::<B>(&buf).iter().all(|&v| v == 0x5a));
        (B::MD_FREE)(md);

        // Contexts.
        assert!((B::GC_COPY)(gc).is_null());
        assert!((B::CC_CREATE)(gc).is_null());
        assert!((B::MC_CREATE)(gc).is_null());
        assert!((B::MD_CREATE)(1, gc).is_null());
        assert!((B::MD_FROM_PATTERN)(code_b, gc).is_null());
        assert!((B::MAKETABLES)(gc).is_null());
        (B::MAKETABLES_FREE)(gc, ptr::null());
        (B::GC_FREE)(gc);
        assert!((B::CC_COPY)(cc).is_null());
        assert_eq!((B::SET_BSR)(cc, 1), bad);
        assert_eq!((B::SET_NEWLINE)(cc, 2), bad);
        assert_eq!((B::SET_TABLES)(cc, ptr::null()), bad);
        assert_eq!((B::SET_EXTRA)(cc, 0), bad);
        assert_eq!((B::SET_PARENS)(cc, 0), bad);
        assert_eq!((B::SET_MAX_LEN)(cc, 0), bad);
        assert_eq!((B::SET_MAX_COMPILED)(cc, 0), bad);
        assert_eq!((B::SET_MAX_LOOKBEHIND)(cc, 0), bad);
        assert_eq!((B::SET_GUARD)(cc, None, ptr::null_mut()), bad);
        assert_eq!((B::SET_OPTIMIZE)(cc, 0), bad);
        let (re, rc, off) = compile_cx::<B>(&subject, 0, cc);
        assert!(re.is_null());
        assert_eq!((rc, off), (bad, 0));
        (B::CC_FREE)(cc);
        assert!((B::MC_COPY)(mc).is_null());
        assert_eq!((B::SET_MATCH_LIMIT)(mc, 0), bad);
        assert_eq!((B::SET_DEPTH_LIMIT)(mc, 0), bad);
        assert_eq!((B::SET_RECURSION_LIMIT)(mc, 0), bad);
        assert_eq!((B::SET_HEAP_LIMIT)(mc, 0), bad);
        assert_eq!((B::SET_OFFSET_LIMIT)(mc, 0), bad);
        assert_eq!((B::SET_CALLOUT)(mc, None, ptr::null_mut()), bad);
        assert_eq!((B::SET_SUB_CALLOUT)(mc, None, ptr::null_mut()), bad);
        assert_eq!((B::SET_CASE_CALLOUT)(mc, None, ptr::null_mut()), bad);
        let md_b = (B::MD_CREATE)(2, ptr::null_mut());
        assert_eq!(run::<B>(code_b, &subject, 0, md_b, mc), bad);
        (B::MC_FREE)(mc);
        (B::MD_FREE)(md_b);
        (B::CODE_FREE)(code_b);

        // Substring blocks, of either kind.
        (B::SUBSTRING_FREE)(got.cast());
        (B::LIST_FREE)(list.cast());
        (B::SUBSTRING_FREE)(list.cast());
        (B::LIST_FREE)(got.cast());
        assert_eq!(counts.frees.load(Ordering::Relaxed), frees);
    }

    // Everything still works at its own width, and frees there.
    unsafe {
        assert_eq!(run::<A>(code_a, &subject_a, 0, md_a, mc_a), 2);
        assert_eq!((A::SET_BSR)(cc_a, 1), 0);
        let cc = (A::CC_CREATE)(gc_a);
        assert!(!cc.is_null());
        (A::CC_FREE)(cc);
        (A::SUBSTRING_FREE)(got);
        (A::LIST_FREE)(list);
        (A::MD_FREE)(md_a);
        (A::CODE_FREE)(code_a);
        (A::MC_FREE)(mc_a);
        (A::CC_FREE)(cc_a);
        (A::GC_FREE)(gc_a);
    }
    let (mallocs, frees) = (
        counts.mallocs.load(Ordering::Relaxed),
        counts.frees.load(Ordering::Relaxed),
    );
    assert_eq!(mallocs, frees);
    assert!(mallocs >= 4, "{mallocs}");
}

/// Allocation counts for [`count_malloc`] and [`count_free`].
#[derive(Default)]
struct Counts {
    mallocs: AtomicUsize,
    frees: AtomicUsize,
}

unsafe extern "C" {
    fn malloc(size: usize) -> *mut c_void;
    fn free(block: *mut c_void);
}

unsafe extern "C-unwind" fn count_malloc(size: usize, data: *mut c_void) -> *mut c_void {
    unsafe { &*data.cast::<Counts>() }
        .mallocs
        .fetch_add(1, Ordering::Relaxed);
    unsafe { malloc(size) }
}

unsafe extern "C-unwind" fn count_free(block: *mut c_void, data: *mut c_void) {
    if !block.is_null() {
        unsafe { &*data.cast::<Counts>() }
            .frees
            .fetch_add(1, Ordering::Relaxed);
    }
    unsafe { free(block) }
}

#[test]
fn objects_of_another_width_are_refused() {
    cross::<W8, W16>();
    cross::<W8, W32>();
    cross::<W16, W8>();
    cross::<W16, W32>();
    cross::<W32, W8>();
    cross::<W32, W16>();
}

/// Negative: NULL arguments get upstream's codes at the width.
fn nulls<A: Api>() {
    let pattern = units::<A>("a");
    let mut rc = 0;
    let mut off = 99usize;
    unsafe {
        let p = pattern.as_ptr();
        assert!((A::COMPILE)(p, 1, 0, ptr::null_mut(), &raw mut off, ptr::null_mut()).is_null());
        assert_eq!(off, 0);
        assert!((A::COMPILE)(p, 1, 0, &raw mut rc, ptr::null_mut(), ptr::null_mut()).is_null());
        assert_eq!(rc, codes::ERROR_NULL_ERROROFFSET);
        let re = (A::COMPILE)(
            ptr::null(),
            1,
            0,
            &raw mut rc,
            &raw mut off,
            ptr::null_mut(),
        );
        assert!(re.is_null());
        assert_eq!((rc, off), (codes::ERROR_NULL_PATTERN, 0));
        // NULL with length 0 is the empty pattern.
        let re = (A::COMPILE)(
            ptr::null(),
            0,
            0,
            &raw mut rc,
            &raw mut off,
            ptr::null_mut(),
        );
        assert!(!re.is_null());
        (A::CODE_FREE)(re);

        let code = compile::<A>("(?<n>a)");
        let md = (A::MD_CREATE)(2, ptr::null_mut());
        let null = codes::ERROR_NULL;
        let mc = ptr::null_mut();
        assert_eq!((A::MATCH)(code, p, 1, 0, 0, ptr::null_mut(), mc), null);
        assert_eq!((A::MATCH)(ptr::null(), p, 1, 0, 0, md, mc), null);
        assert_eq!((A::MATCH)(code, ptr::null(), 1, 0, 0, md, mc), null);
        assert_eq!(
            (A::MATCH)(code, ptr::null(), 0, 0, 0, md, mc),
            codes::ERROR_NOMATCH
        );
        let mut n = 0u32;
        assert_eq!(
            (A::PATTERN_INFO)(ptr::null(), INFO_CAPTURECOUNT, (&raw mut n).cast()),
            null
        );
        assert_eq!(
            (A::PATTERN_INFO)(ptr::null(), INFO_CAPTURECOUNT, ptr::null_mut()),
            4
        );
        assert_eq!((A::PATTERN_FLAGS)(code, ptr::null_mut()), null);
        assert_eq!(
            (A::LENGTH_BYNUMBER)(ptr::null_mut(), 0, ptr::null_mut()),
            null
        );
        assert_eq!(run::<A>(code, &pattern, 0, md, mc), 2);
        assert_eq!((A::LENGTH_BYNAME)(md, ptr::null(), ptr::null_mut()), null);
        assert_eq!(
            (A::COPY_BYNUMBER)(md, 0, ptr::null_mut(), ptr::null_mut()),
            null
        );
        assert_eq!(
            (A::GET_BYNUMBER)(md, 0, ptr::null_mut(), ptr::null_mut()),
            null
        );
        assert_eq!((A::LIST_GET)(md, ptr::null_mut(), ptr::null_mut()), null);
        assert_eq!((A::NUMBER_FROM_NAME)(code, ptr::null()), null);
        assert_eq!((A::NUMBER_FROM_NAME)(ptr::null(), ptr::null()), null);
        assert_eq!((A::SET_BSR)(ptr::null_mut(), 1), null);
        assert_eq!((A::SET_MATCH_LIMIT)(ptr::null_mut(), 1), null);
        assert_eq!((A::OVECTOR_COUNT)(ptr::null_mut()), 0);
        assert!((A::CODE_COPY)(ptr::null()).is_null());
        assert!((A::CC_COPY)(ptr::null_mut()).is_null());
        assert!((A::MC_COPY)(ptr::null_mut()).is_null());
        assert!((A::GC_COPY)(ptr::null_mut()).is_null());
        assert!((A::MD_FROM_PATTERN)(ptr::null(), ptr::null_mut()).is_null());
        (A::CODE_FREE)(ptr::null_mut());
        (A::MD_FREE)(ptr::null_mut());
        (A::GC_FREE)(ptr::null_mut());
        (A::CC_FREE)(ptr::null_mut());
        (A::MC_FREE)(ptr::null_mut());
        (A::SUBSTRING_FREE)(ptr::null_mut());
        (A::LIST_FREE)(ptr::null_mut());
        (A::MD_FREE)(md);
        (A::CODE_FREE)(code);
    }
}

#[test]
fn nulls_per_width() {
    nulls::<W8>();
    nulls::<W16>();
    nulls::<W32>();
}

// Negative: PCRE2_ZERO_TERMINATED stops at the first zero unit, not the
// first zero byte (0x100 and 0x10000 have zero bytes).
#[test]
fn zero_terminated_wide_strings() {
    let pattern = [0x100u16, 'a' as u16, 0, 'b' as u16];
    let (mut rc, mut off) = (0, 0);
    let code = unsafe {
        pcre2_compile_16(
            pattern.as_ptr(),
            ZERO_TERMINATED,
            0,
            &raw mut rc,
            &raw mut off,
            ptr::null_mut(),
        )
    };
    assert_eq!(rc, 100);
    assert_eq!(info_u32::<W16>(code, INFO_MINLENGTH), (0, 2));
    let md = unsafe { pcre2_match_data_create_16(1, ptr::null_mut()) };
    let subject = [0x41u16, 0x100, 'a' as u16, 0, 0x100, 'a' as u16];
    let m = unsafe {
        pcre2_match_16(
            code,
            subject.as_ptr(),
            ZERO_TERMINATED,
            0,
            0,
            md,
            ptr::null_mut(),
        )
    };
    assert_eq!(m, 1);
    assert_eq!(ovector::<W16>(md), [1, 3]);
    // The subject ends at its zero unit: offset 4 is past it.
    let m = unsafe {
        pcre2_match_16(
            code,
            subject.as_ptr(),
            ZERO_TERMINATED,
            4,
            0,
            md,
            ptr::null_mut(),
        )
    };
    assert_eq!(m, codes::ERROR_BADOFFSET);
    let name = [0x100u16, 0];
    assert_eq!(
        unsafe { pcre2_substring_number_from_name_16(code, name.as_ptr()) },
        codes::ERROR_NOSUBSTRING
    );
    unsafe {
        pcre2_code_free_16(code);
        pcre2_match_data_free_16(md);
    }

    let pattern = [0x1_0000u32, 0, 'b' as u32];
    let code = unsafe {
        pcre2_compile_32(
            pattern.as_ptr(),
            ZERO_TERMINATED,
            0,
            &raw mut rc,
            &raw mut off,
            ptr::null_mut(),
        )
    };
    assert_eq!(rc, 100);
    assert_eq!(info_u32::<W32>(code, INFO_MINLENGTH), (0, 1));
    assert_eq!(info_u32::<W32>(code, INFO_FIRSTCODEUNIT), (0, 0x1_0000));
    unsafe { pcre2_code_free_32(code) };
}

/// Negative: a short buffer is left untouched, at the width.
fn short_buffer<A: Api>() {
    let code = compile::<A>("(abc)");
    let md = unsafe { (A::MD_FROM_PATTERN)(code, ptr::null_mut()) };
    let subject = units::<A>("xabc");
    assert_eq!(run::<A>(code, &subject, 0, md, ptr::null_mut()), 2);
    let mut buf = vec![unit::<A>(0x5a); 8];
    let mut size = 3usize;
    let rc = unsafe { (A::COPY_BYNUMBER)(md, 1, buf.as_mut_ptr(), &raw mut size) };
    assert_eq!(rc, codes::ERROR_NOMEMORY);
    assert_eq!(size, 3);
    assert!(values::<A>(&buf).iter().all(|&v| v == 0x5a));
    let mut size = 4usize;
    let rc = unsafe { (A::COPY_BYNUMBER)(md, 1, buf.as_mut_ptr(), &raw mut size) };
    assert_eq!((rc, size), (0, 3));
    assert_eq!(values::<A>(&buf[..5]), [97, 98, 99, 0, 0x5a]);
    unsafe {
        (A::MD_FREE)(md);
        (A::CODE_FREE)(code);
    }
}

#[test]
fn short_buffers_per_width() {
    short_buffer::<W8>();
    short_buffer::<W16>();
    short_buffer::<W32>();
}

/// Names and the groups they name: a name that is a strict prefix of
/// another, and names that first differ in their last unit, each in both
/// pattern orders. The name table is sorted in `PRIV(strcmp)`'s order
/// (the prefix first, then the smaller unit), so a lookup that compares
/// the other way misses a name. With three names the binary chop's first
/// probe is the middle one, so a lookup compares both ways round.
const NAME_SETS: [(&str, &[(&str, c_int)]); 8] = [
    ("(?<al>c)(?<alpha>b)", &[("al", 1), ("alpha", 2)]),
    ("(?<alpha>b)(?<al>c)", &[("al", 2), ("alpha", 1)]),
    ("(?<abc>x)(?<abd>y)", &[("abc", 1), ("abd", 2)]),
    ("(?<abd>x)(?<abc>y)", &[("abc", 2), ("abd", 1)]),
    (
        "(?<a>x)(?<al>y)(?<alpha>z)",
        &[("a", 1), ("al", 2), ("alpha", 3)],
    ),
    (
        "(?<alpha>x)(?<al>y)(?<a>z)",
        &[("a", 3), ("al", 2), ("alpha", 1)],
    ),
    (
        "(?<abb>x)(?<abc>y)(?<abd>z)",
        &[("abb", 1), ("abc", 2), ("abd", 3)],
    ),
    (
        "(?<abd>x)(?<abc>y)(?<abb>z)",
        &[("abb", 3), ("abc", 2), ("abd", 1)],
    ),
];

/// Each name of [`NAME_SETS`] is found, by number and in the name
/// table, at the width.
fn name_order<A: Api>() {
    for (pattern, names) in NAME_SETS {
        let code = compile::<A>(pattern);
        for &(name, group) in names {
            let n = units_z::<A>(name);
            unsafe {
                assert_eq!(
                    (A::NUMBER_FROM_NAME)(code, n.as_ptr()),
                    group,
                    "{pattern} {name}"
                );
                let (mut first, mut last) = (ptr::null(), ptr::null());
                let size = (A::NAMETABLE_SCAN)(code, n.as_ptr(), &raw mut first, &raw mut last);
                assert!(size > 0, "{pattern} {name}: {size}");
                assert_eq!(first, last);
                let entry = values::<A>(core::slice::from_raw_parts(first, size as usize));
                // The group number, one unit wide past 8 bits, then the name.
                assert_eq!(entry[0], group as u32, "{pattern} {name}");
                assert_eq!(entry[1..=name.len()], values::<A>(&units::<A>(name))[..]);
            }
        }
        unsafe { (A::CODE_FREE)(code) };
    }
}

#[test]
fn name_order_per_width() {
    name_order::<W16>();
    name_order::<W32>();
}

/// Negative: a length no buffer can have (above `isize::MAX` bytes) is
/// refused before anything is read.
fn huge_lengths<A: Api>() {
    let pattern = units::<A>("a");
    let units_max = isize::MAX.unsigned_abs() / size_of::<A::U>();
    for len in [units_max + 1, isize::MAX.unsigned_abs() + 1, usize::MAX - 1] {
        let (mut rc, mut off) = (0, 9usize);
        let re = unsafe {
            (A::COMPILE)(
                pattern.as_ptr(),
                len,
                0,
                &raw mut rc,
                &raw mut off,
                ptr::null_mut(),
            )
        };
        assert!(re.is_null());
        assert_eq!(
            (rc, off),
            (codes::ERROR_PATTERN_STRING_TOO_LONG, 0),
            "{len}"
        );
    }
    let code = compile::<A>("a");
    let md = unsafe { (A::MD_CREATE)(1, ptr::null_mut()) };
    for len in [units_max + 1, usize::MAX - 1] {
        let rc = unsafe { (A::MATCH)(code, pattern.as_ptr(), len, 0, 0, md, ptr::null_mut()) };
        assert_eq!(rc, codes::ERROR_BADDATA, "{len}");
    }
    assert_eq!(ovector::<A>(md), [UNSET, UNSET]);
    unsafe {
        (A::MD_FREE)(md);
        (A::CODE_FREE)(code);
    }
}

#[test]
fn huge_lengths_per_width() {
    huge_lengths::<W8>();
    huge_lengths::<W16>();
    huge_lengths::<W32>();
}

// The code object of each width is self-contained (#224): a bytewise copy
// works after the original is freed.
fn bytewise_copy<A: Api>() {
    let code = compile::<A>("(?<x>b+)");
    let mut size = 0usize;
    unsafe {
        assert_eq!(
            (A::PATTERN_INFO)(code, INFO_SIZE, (&raw mut size).cast()),
            0
        );
        let mut buf = vec![0u64; size.div_ceil(8)];
        ptr::copy_nonoverlapping(code.cast::<u8>(), buf.as_mut_ptr().cast(), size);
        (A::CODE_FREE)(code);
        let copy: Co<A> = buf.as_mut_ptr().cast();
        let md = (A::MD_CREATE)(2, ptr::null_mut());
        assert_eq!(
            run::<A>(copy, &units::<A>("abbc"), 0, md, ptr::null_mut()),
            2
        );
        assert_eq!(ovector::<A>(md), [1, 3, 1, 3]);
        let x = units_z::<A>("x");
        assert_eq!((A::NUMBER_FROM_NAME)(copy, x.as_ptr()), 1);
        (A::MD_FREE)(md);
        // A copy of another width's block is refused, as libpcre2 does
        // (#392).
        let mut n = 0u32;
        if A::BITS != 16 {
            let other: Co<W16> = buf.as_mut_ptr().cast();
            assert_eq!(
                (W16::PATTERN_INFO)(other, INFO_CAPTURECOUNT, (&raw mut n).cast()),
                codes::ERROR_BADMODE
            );
        }
    }
}

#[test]
fn bytewise_copies_per_width() {
    bytewise_copy::<W8>();
    bytewise_copy::<W16>();
    bytewise_copy::<W32>();
}
