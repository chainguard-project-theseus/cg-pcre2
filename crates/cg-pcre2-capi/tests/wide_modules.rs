//! The callout, substitute, DFA, JIT, serialize and convert exports at
//! every code-unit width, called through function pointers as C calls
//! them (design 4.9 rule 7, #197): a callout sees units and offsets of
//! its width, substitute writes units, the DFA and the JIT emulation give
//! the 8-bit results, streams round-trip, globs and POSIX patterns
//! convert; and the negative cases: objects of another width, a stream of
//! another width, short buffers. `exported_names` checks the archive's
//! symbols against upstream's export lists.

#![allow(
    clippy::multiple_unsafe_ops_per_block,
    clippy::undocumented_unsafe_blocks,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    clippy::type_complexity,
    unreachable_pub
)]

use core::ffi::{c_int, c_void};
use core::fmt::Debug;
use core::ptr;
use core::sync::atomic::{AtomicUsize, Ordering};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use cg_pcre2::codes;
use cg_pcre2::vm::CodeUnit;
use cg_pcre2_capi::callout::*;
use cg_pcre2_capi::code::*;
use cg_pcre2_capi::context::*;
use cg_pcre2_capi::convert::*;
use cg_pcre2_capi::dfa::*;
use cg_pcre2_capi::info::*;
use cg_pcre2_capi::jit::*;
use cg_pcre2_capi::matching::*;
use cg_pcre2_capi::serialize::*;
use cg_pcre2_capi::substitute::*;

const UNSET: usize = usize::MAX;
const ZERO_TERMINATED: usize = usize::MAX;

// pcre2.h constants the tests use.
const INFO_JITSIZE: u32 = 10;
const PARTIAL_SOFT: u32 = 0x0000_0010;
const DFA_RESTART: u32 = 0x0000_0040;
const NOTEMPTY_ATSTART: u32 = 0x0000_0008;
const JIT_COMPLETE: u32 = 0x0000_0001;
const JIT_PARTIAL_SOFT: u32 = 0x0000_0002;
const SUBSTITUTE_GLOBAL: u32 = 0x0000_0100;
const SUBSTITUTE_EXTENDED: u32 = 0x0000_0200;
const SUBSTITUTE_OVERFLOW_LENGTH: u32 = 0x0000_1000;
const CONVERT_UTF: u32 = 0x0000_0001;
const CONVERT_POSIX_BASIC: u32 = 0x0000_0004;
const CONVERT_POSIX_EXTENDED: u32 = 0x0000_0008;
const CONVERT_GLOB: u32 = 0x0000_0010;
const UTF: u32 = 0x0008_0000;

type Gc<A> = *mut GeneralContext<<A as Api>::U>;
type Mc<A> = *mut MatchContext<<A as Api>::U>;
type Co<A> = *mut Code<<A as Api>::U>;
type Md<A> = *mut MatchData<<A as Api>::U>;
type Cv<A> = *mut ConvertContext<<A as Api>::U>;
type Js<A> = *mut JitStack<<A as Api>::U>;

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
    GC_CREATE: unsafe extern "C" fn(Option<MallocPtr>, Option<FreePtr>, *mut c_void)
        -> *mut GeneralContext<Self::U> = [
        pcre2_general_context_create_8,
        pcre2_general_context_create_16,
        pcre2_general_context_create_32
    ];
    GC_FREE: unsafe extern "C" fn(*mut GeneralContext<Self::U>) = [
        pcre2_general_context_free_8,
        pcre2_general_context_free_16,
        pcre2_general_context_free_32
    ];
    MC_CREATE: unsafe extern "C" fn(*mut GeneralContext<Self::U>) -> *mut MatchContext<Self::U> = [
        pcre2_match_context_create_8,
        pcre2_match_context_create_16,
        pcre2_match_context_create_32
    ];
    MC_FREE: unsafe extern "C" fn(*mut MatchContext<Self::U>) = [
        pcre2_match_context_free_8,
        pcre2_match_context_free_16,
        pcre2_match_context_free_32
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
    PATTERN_INFO: unsafe extern "C" fn(*const Code<Self::U>, u32, *mut c_void) -> c_int =
        [pcre2_pattern_info_8, pcre2_pattern_info_16, pcre2_pattern_info_32];
    MD_CREATE: unsafe extern "C" fn(u32, *mut GeneralContext<Self::U>) -> *mut MatchData<Self::U> =
        [pcre2_match_data_create_8, pcre2_match_data_create_16, pcre2_match_data_create_32];
    MD_FREE: unsafe extern "C" fn(*mut MatchData<Self::U>) =
        [pcre2_match_data_free_8, pcre2_match_data_free_16, pcre2_match_data_free_32];
    OVECTOR_POINTER: unsafe extern "C" fn(*mut MatchData<Self::U>) -> *mut usize = [
        pcre2_get_ovector_pointer_8,
        pcre2_get_ovector_pointer_16,
        pcre2_get_ovector_pointer_32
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

    CALLOUT_ENUMERATE: unsafe extern "C" fn(
        *const Code<Self::U>,
        Option<EnumeratePtr<Self::U>>,
        *mut c_void,
    ) -> c_int = [
        pcre2_callout_enumerate_8,
        pcre2_callout_enumerate_16,
        pcre2_callout_enumerate_32
    ];

    SUBSTITUTE: unsafe extern "C" fn(
        *const Code<Self::U>,
        *const Self::U,
        usize,
        usize,
        u32,
        *mut MatchData<Self::U>,
        *mut MatchContext<Self::U>,
        *const Self::U,
        usize,
        *mut Self::U,
        *mut usize,
    ) -> c_int = [pcre2_substitute_8, pcre2_substitute_16, pcre2_substitute_32];
    NEXT_MATCH: unsafe extern "C" fn(*mut MatchData<Self::U>, *mut usize, *mut u32) -> c_int =
        [pcre2_next_match_8, pcre2_next_match_16, pcre2_next_match_32];

    DFA_MATCH: unsafe extern "C" fn(
        *const Code<Self::U>,
        *const Self::U,
        usize,
        usize,
        u32,
        *mut MatchData<Self::U>,
        *mut MatchContext<Self::U>,
        *mut c_int,
        usize,
    ) -> c_int = [pcre2_dfa_match_8, pcre2_dfa_match_16, pcre2_dfa_match_32];

    JIT_COMPILE: unsafe extern "C" fn(*mut Code<Self::U>, u32) -> c_int =
        [pcre2_jit_compile_8, pcre2_jit_compile_16, pcre2_jit_compile_32];
    JIT_MATCH: unsafe extern "C" fn(
        *const Code<Self::U>,
        *const Self::U,
        usize,
        usize,
        u32,
        *mut MatchData<Self::U>,
        *mut MatchContext<Self::U>,
    ) -> c_int = [pcre2_jit_match_8, pcre2_jit_match_16, pcre2_jit_match_32];
    JIT_STACK_CREATE: unsafe extern "C" fn(usize, usize, *mut GeneralContext<Self::U>)
        -> *mut JitStack<Self::U> = [
        pcre2_jit_stack_create_8,
        pcre2_jit_stack_create_16,
        pcre2_jit_stack_create_32
    ];
    JIT_STACK_ASSIGN: unsafe extern "C" fn(
        *mut MatchContext<Self::U>,
        Option<JitCallbackPtr<Self::U>>,
        *mut c_void,
    ) = [
        pcre2_jit_stack_assign_8,
        pcre2_jit_stack_assign_16,
        pcre2_jit_stack_assign_32
    ];
    JIT_STACK_FREE: unsafe extern "C" fn(*mut JitStack<Self::U>) =
        [pcre2_jit_stack_free_8, pcre2_jit_stack_free_16, pcre2_jit_stack_free_32];
    JIT_FREE_UNUSED: unsafe extern "C" fn(*mut GeneralContext<Self::U>) = [
        pcre2_jit_free_unused_memory_8,
        pcre2_jit_free_unused_memory_16,
        pcre2_jit_free_unused_memory_32
    ];

    SER_ENCODE: unsafe extern "C" fn(
        *const *const Code<Self::U>,
        i32,
        *mut *mut u8,
        *mut usize,
        *mut GeneralContext<Self::U>,
    ) -> i32 = [
        pcre2_serialize_encode_8,
        pcre2_serialize_encode_16,
        pcre2_serialize_encode_32
    ];
    SER_DECODE: unsafe extern "C" fn(
        *mut *mut Code<Self::U>,
        i32,
        *const u8,
        *mut GeneralContext<Self::U>,
    ) -> i32 = [
        pcre2_serialize_decode_8,
        pcre2_serialize_decode_16,
        pcre2_serialize_decode_32
    ];
    SER_COUNT: unsafe extern "C" fn(*const u8) -> i32 = [
        pcre2_serialize_get_number_of_codes_8,
        pcre2_serialize_get_number_of_codes_16,
        pcre2_serialize_get_number_of_codes_32
    ];
    SER_FREE: unsafe extern "C" fn(*mut u8) =
        [pcre2_serialize_free_8, pcre2_serialize_free_16, pcre2_serialize_free_32];

    CV_CREATE: unsafe extern "C" fn(*mut GeneralContext<Self::U>) -> *mut ConvertContext<Self::U> = [
        pcre2_convert_context_create_8,
        pcre2_convert_context_create_16,
        pcre2_convert_context_create_32
    ];
    CV_COPY: unsafe extern "C" fn(*mut ConvertContext<Self::U>) -> *mut ConvertContext<Self::U> = [
        pcre2_convert_context_copy_8,
        pcre2_convert_context_copy_16,
        pcre2_convert_context_copy_32
    ];
    CV_FREE: unsafe extern "C" fn(*mut ConvertContext<Self::U>) = [
        pcre2_convert_context_free_8,
        pcre2_convert_context_free_16,
        pcre2_convert_context_free_32
    ];
    SET_GLOB_SEPARATOR: unsafe extern "C" fn(*mut ConvertContext<Self::U>, u32) -> c_int = [
        pcre2_set_glob_separator_8,
        pcre2_set_glob_separator_16,
        pcre2_set_glob_separator_32
    ];
    SET_GLOB_ESCAPE: unsafe extern "C" fn(*mut ConvertContext<Self::U>, u32) -> c_int =
        [pcre2_set_glob_escape_8, pcre2_set_glob_escape_16, pcre2_set_glob_escape_32];
    CONVERT: unsafe extern "C" fn(
        *const Self::U,
        usize,
        u32,
        *mut *mut Self::U,
        *mut usize,
        *mut ConvertContext<Self::U>,
    ) -> c_int = [pcre2_pattern_convert_8, pcre2_pattern_convert_16, pcre2_pattern_convert_32];
    CONVERTED_FREE: unsafe extern "C" fn(*mut Self::U) = [
        pcre2_converted_pattern_free_8,
        pcre2_converted_pattern_free_16,
        pcre2_converted_pattern_free_32
    ];
}

// ---- Helpers ----

fn unit<A: Api>(n: u32) -> A::U {
    A::U::try_from(n).ok().unwrap()
}

/// `s` (ASCII, or characters that fit a unit of `A`) as units of `A`.
fn units<A: Api>(s: &str) -> Vec<A::U> {
    s.chars().map(|c| unit::<A>(u32::from(c))).collect()
}

fn values<A: Api>(s: &[A::U]) -> Vec<u32> {
    s.iter().map(|&u| u.into()).collect()
}

/// Units as text, one character per unit (`?` for a lone surrogate).
fn text<A: Api>(s: &[A::U]) -> String {
    s.iter()
        .map(|&u| char::from_u32(u.into()).unwrap_or('?'))
        .collect()
}

/// `n` units at `p` (NULL is no units).
///
/// # Safety
///
/// `p` is NULL or points to `n` readable units.
unsafe fn slice<'a, U>(p: *const U, n: usize) -> &'a [U] {
    if p.is_null() {
        &[]
    } else {
        unsafe { core::slice::from_raw_parts(p, n) }
    }
}

/// The first unit of a wide subject: a character no 8-bit unit holds,
/// so a callout that reads the subject as bytes would see something else.
fn lead<A: Api>() -> u32 {
    if A::BITS == 8 { u32::from(b'x') } else { 0x3b1 }
}

/// "x" (8-bit) or "α" (wide), then `rest`.
fn led<A: Api>(rest: &str) -> Vec<A::U> {
    let mut v = vec![unit::<A>(lead::<A>())];
    v.extend(units::<A>(rest));
    v
}

/// `s` encoded in UTF-8, UTF-16 or UTF-32 by the width of `A`.
fn utf<A: Api>(s: &str) -> Vec<A::U> {
    match A::BITS {
        8 => s.bytes().map(|b| unit::<A>(u32::from(b))).collect(),
        16 => s.encode_utf16().map(|u| unit::<A>(u32::from(u))).collect(),
        _ => units::<A>(s),
    }
}

fn compile_units<A: Api>(p: &[A::U], options: u32) -> Co<A> {
    let (mut rc, mut off) = (0, 0usize);
    let code = unsafe {
        (A::COMPILE)(
            p.as_ptr(),
            p.len(),
            options,
            &raw mut rc,
            &raw mut off,
            ptr::null_mut(),
        )
    };
    assert!(!code.is_null(), "{}: error {rc} at {off}", text::<A>(p));
    code
}

fn compile<A: Api>(pattern: &str) -> Co<A> {
    compile_units::<A>(&units::<A>(pattern), 0)
}

fn ovector<A: Api>(md: Md<A>, pairs: usize) -> Vec<usize> {
    unsafe { core::slice::from_raw_parts((A::OVECTOR_POINTER)(md), 2 * pairs).to_vec() }
}

/// Allocation counts for [`count_malloc`] and [`count_free`].
#[derive(Default)]
struct Counts {
    mallocs: AtomicUsize,
    frees: AtomicUsize,
}

impl Counts {
    fn frees(&self) -> usize {
        self.frees.load(Ordering::Relaxed)
    }
    fn mallocs(&self) -> usize {
        self.mallocs.load(Ordering::Relaxed)
    }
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

/// A general context of width `A` on the counting allocator.
fn counting_gc<A: Api>(counts: &Counts) -> Gc<A> {
    let data = ptr::from_ref(counts).cast_mut().cast::<c_void>();
    let gc = unsafe {
        (A::GC_CREATE)(
            Some(MallocPtr(count_malloc)),
            Some(FreePtr(count_free)),
            data,
        )
    };
    assert!(!gc.is_null());
    gc
}

// ---- The export lists ----

/// The newest `libcg_pcre2_capi*.a` cargo built next to this test binary.
fn archive() -> PathBuf {
    let exe = std::env::current_exe().unwrap();
    let deps = exe.parent().unwrap();
    let mut found: Vec<(std::time::SystemTime, PathBuf)> = Vec::new();
    for dir in [deps, deps.parent().unwrap()] {
        for entry in std::fs::read_dir(dir).unwrap().flatten() {
            let name = entry.file_name().to_string_lossy().into_owned();
            if name.starts_with("libcg_pcre2_capi") && name.ends_with(".a") {
                let modified = entry.metadata().unwrap().modified().unwrap();
                found.push((modified, entry.path()));
            }
        }
    }
    found.sort();
    found
        .pop()
        .unwrap_or_else(|| panic!("no libcg_pcre2_capi*.a near {}", deps.display()))
        .1
}

/// The global functions `archive` defines, per `nm` (Mach-O's leading
/// underscore dropped). The exit status is not checked: an `nm` older
/// than rustc's LLVM complains about the bitcode in std's members, and
/// still lists every other member's symbols.
fn defined_functions(archive: &Path) -> BTreeSet<String> {
    let out = std::process::Command::new("nm")
        .arg(archive)
        .output()
        .expect("nm runs");
    String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter_map(|line| {
            let mut fields = line.split_whitespace().rev();
            let name = fields.next()?;
            let kind = fields.next()?;
            (kind == "T").then(|| name.strip_prefix('_').unwrap_or(name).to_owned())
        })
        .collect()
}

/// Every one of the 79 functions of each width is defined in the
/// archive. The 8-bit list is `maps/libpcre2-8.map`, upstream's
/// `libpcre2-8.sym.in`; upstream's `libpcre2-16.sym.in` and
/// `libpcre2-32.sym.in` (PCRE2 10.49) are the same list with `_16` and
/// `_32` for `_8`.
#[test]
#[cfg_attr(
    miri,
    ignore = "reads the export map and the archive, and runs nm: Miri isolates tests from files and processes"
)]
fn exported_names() {
    let map =
        std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("maps/libpcre2-8.map"))
            .unwrap();
    let names: Vec<&str> = map
        .lines()
        .filter_map(|l| l.trim().strip_suffix(';'))
        .filter_map(|n| n.strip_prefix("pcre2_"))
        .filter_map(|n| n.strip_suffix("_8"))
        .collect();
    assert_eq!(names.len(), 79);
    let defined = defined_functions(&archive());
    for width in [8, 16, 32] {
        let missing: Vec<String> = names
            .iter()
            .map(|n| format!("pcre2_{n}_{width}"))
            .filter(|n| !defined.contains(n))
            .collect();
        assert!(missing.is_empty(), "missing at {width} bits: {missing:?}");
    }
}

// ---- Callouts ----

/// What [`record`] logs from each callout block.
#[derive(Default)]
struct Log {
    lines: Vec<String>,
}

/// Logs a callout block of width `A`: the number, the string with its
/// delimiter and terminator, the offsets, the captures, the mark with its
/// length unit, the flags, and the subject's first unit.
unsafe extern "C-unwind" fn record<A: Api>(block: *mut c_void, data: *mut c_void) -> c_int {
    let (cb, log) = unsafe {
        (
            &*block.cast::<CalloutBlock<A::U>>(),
            &mut *data.cast::<Log>(),
        )
    };
    assert_eq!(cb.version, 2);
    let subject = unsafe { slice(cb.subject, cb.subject_length) };
    // Pair 0 is not the match yet (callout.rs); the captures follow it.
    let n = cb.capture_top as usize * 2;
    let ov = unsafe { slice(cb.offset_vector, n) };
    let mut caps = vec!["-".to_owned()];
    caps.extend(ov.chunks(2).skip(1).map(|p| {
        if p[0] == UNSET {
            "-".to_owned()
        } else {
            text::<A>(&subject[p[0]..p[1]])
        }
    }));
    let string = if cb.callout_string.is_null() {
        String::new()
    } else {
        // The delimiter before the string and a zero unit after it.
        text::<A>(unsafe { slice(cb.callout_string.sub(1), cb.callout_string_length + 2) })
    };
    let mark = if cb.mark.is_null() {
        String::new()
    } else {
        // A mark has its length unit before it and a zero unit after it.
        let len: u32 = unsafe { *cb.mark.sub(1) }.into();
        text::<A>(unsafe { slice(cb.mark, len as usize + 1) })
    };
    log.lines.push(format!(
        "{} {string:?} {}..{} @{}+{} top={} last={} {caps:?} {mark:?} f={} s0={:#x}",
        cb.callout_number,
        cb.start_match,
        cb.current_position,
        cb.pattern_position,
        cb.next_item_length,
        cb.capture_top,
        cb.capture_last,
        cb.callout_flags,
        subject.first().map_or(0, |&u| u.into()),
    ));
    0
}

fn callouts<A: Api>() {
    let code = compile::<A>("(a)(?C1)(*MARK:M)b(?C'x''y')c");
    let md = unsafe { (A::MD_CREATE)(4, ptr::null_mut()) };
    let mc = unsafe { (A::MC_CREATE)(ptr::null_mut()) };
    let mut log = Log::default();
    let data = (&raw mut log).cast::<c_void>();
    assert_eq!(
        unsafe { (A::SET_CALLOUT)(mc, Some(CalloutPtr(record::<A>)), data) },
        0
    );
    let s = led::<A>("abc");
    let rc = unsafe { (A::MATCH)(code, s.as_ptr(), s.len(), 0, 0, md, mc) };
    assert_eq!(rc, 2);
    let s0 = lead::<A>();
    // The 8-bit test in callout.rs has the same lines, one unit earlier.
    assert_eq!(
        log.lines,
        [
            format!(r#"1 "" 1..2 @8+9 top=2 last=1 ["-", "a"] "" f=1 s0={s0:#x}"#),
            format!(r#"0 "'x'y\0" 1..3 @28+1 top=2 last=1 ["-", "a"] "M\0" f=0 s0={s0:#x}"#),
        ],
        "{} bits",
        A::BITS
    );

    // The JIT emulation and the DFA call the same callout.
    log.lines.clear();
    assert_eq!(unsafe { (A::JIT_COMPILE)(code, JIT_COMPLETE) }, 0);
    let rc = unsafe { (A::JIT_MATCH)(code, s.as_ptr(), s.len(), 0, 0, md, mc) };
    assert_eq!((rc, log.lines.len()), (2, 2));
    let dfa_code = compile::<A>("a(?C3)b(?C'q')");
    log.lines.clear();
    let mut ws = [0 as c_int; 64];
    let rc = unsafe {
        (A::DFA_MATCH)(
            dfa_code,
            s.as_ptr(),
            s.len(),
            0,
            0,
            md,
            mc,
            ws.as_mut_ptr(),
            ws.len(),
        )
    };
    assert_eq!(rc, 1);
    assert_eq!(
        log.lines,
        [
            format!(r#"3 "" 1..2 @6+1 top=1 last=0 ["-"] "" f=0 s0={s0:#x}"#),
            format!(r#"0 "'q\0" 1..3 @14+0 top=1 last=0 ["-"] "" f=0 s0={s0:#x}"#),
        ],
        "{} bits",
        A::BITS
    );
    unsafe {
        (A::MC_FREE)(mc);
        (A::MD_FREE)(md);
        (A::CODE_FREE)(code);
        (A::CODE_FREE)(dfa_code);
    }
}

#[test]
fn callouts_per_width() {
    callouts::<W8>();
    callouts::<W16>();
    callouts::<W32>();
}

unsafe extern "C-unwind" fn list<A: Api>(
    block: *mut CalloutEnumerateBlock<A::U>,
    data: *mut c_void,
) -> c_int {
    let (cb, out) = unsafe { (&*block, &mut *data.cast::<Vec<String>>()) };
    let string = text::<A>(unsafe { slice(cb.callout_string, cb.callout_string_length) });
    out.push(format!(
        "{} {} {} {} {string:?} {} {}",
        cb.version,
        cb.callout_number,
        cb.callout_string_offset,
        cb.callout_string_length,
        cb.pattern_position,
        cb.next_item_length
    ));
    0
}

fn enumerate<A: Api>() {
    let code = compile::<A>("(?C1)a(?C{xy})b");
    let mut out: Vec<String> = Vec::new();
    let data = (&raw mut out).cast::<c_void>();
    let rc = unsafe { (A::CALLOUT_ENUMERATE)(code, Some(EnumeratePtr(list::<A>)), data) };
    assert_eq!(rc, 0);
    assert_eq!(out, [r#"0 1 0 0 "" 5 1"#, r#"0 0 10 2 "xy" 14 1"#]);
    // Negative: NULL code and NULL callback.
    let rc = unsafe { (A::CALLOUT_ENUMERATE)(ptr::null(), Some(EnumeratePtr(list::<A>)), data) };
    assert_eq!(rc, codes::ERROR_NULL);
    let rc = unsafe { (A::CALLOUT_ENUMERATE)(code, None, data) };
    assert_eq!(rc, codes::ERROR_NULL);
    unsafe { (A::CODE_FREE)(code) };
}

#[test]
fn enumerate_per_width() {
    enumerate::<W8>();
    enumerate::<W16>();
    enumerate::<W32>();
}

// ---- Substitute ----

/// `pcre2_substitute_callout_block` of units `U`, as `pcre2.h` lays it
/// out.
#[repr(C)]
struct SubstituteBlock<U> {
    version: u32,
    input: *const U,
    output: *const U,
    output_offsets: [usize; 2],
    ovector: *mut usize,
    oveccount: u32,
    subscount: u32,
}

/// Logs a substitute callout block of width `A`: the substitution
/// number, the replacement just written, and the subject's first unit.
unsafe extern "C-unwind" fn sub_record<A: Api>(block: *mut c_void, data: *mut c_void) -> c_int {
    let (cb, log) = unsafe {
        (
            &*block.cast::<SubstituteBlock<A::U>>(),
            &mut *data.cast::<Log>(),
        )
    };
    let [from, to] = cb.output_offsets;
    let written = text::<A>(unsafe { slice(cb.output.add(from), to - from) });
    let ov = unsafe { slice(cb.ovector, 2) };
    let first: u32 = unsafe { *cb.input }.into();
    log.lines.push(format!(
        "{} {} {written:?} {ov:?} {} {first:#x}",
        cb.version, cb.subscount, cb.oveccount
    ));
    0
}

/// Upper-cases ASCII and α (U+03B1), whatever the width.
unsafe extern "C-unwind" fn upper<A: Api>(
    input: *const A::U,
    len: usize,
    output: *mut A::U,
    cap: usize,
    _to_case: c_int,
    _data: *mut c_void,
) -> usize {
    let src: Vec<u32> = values::<A>(unsafe { slice(input, len) });
    if src.len() <= cap {
        for (i, &c) in src.iter().enumerate() {
            let up = match c {
                0x3b1 => 0x391,
                c => char::from_u32(c).map_or(c, |c| u32::from(c.to_ascii_uppercase())),
            };
            unsafe { output.add(i).write(unit::<A>(up)) };
        }
    }
    src.len()
}

/// Substitutes with `options` into a buffer of `cap` units (sentinels
/// after it): the code, `*outlengthptr` and the whole buffer.
fn sub<A: Api>(
    code: Co<A>,
    subject: &[A::U],
    options: u32,
    mc: Mc<A>,
    replacement: &[A::U],
    cap: usize,
) -> (c_int, usize, Vec<u32>) {
    let mut buf = vec![unit::<A>(0x5a); cap + 4];
    let mut len = cap;
    let rc = unsafe {
        (A::SUBSTITUTE)(
            code,
            subject.as_ptr(),
            subject.len(),
            0,
            options,
            ptr::null_mut(),
            mc,
            replacement.as_ptr(),
            replacement.len(),
            buf.as_mut_ptr(),
            &raw mut len,
        )
    };
    (rc, len, values::<A>(&buf))
}

fn substitute<A: Api>() {
    let code = compile::<A>("(b)");
    let s = led::<A>("bcb");
    let a = lead::<A>();
    let mut repl = units::<A>("[$1");
    repl.push(unit::<A>(a));
    repl.extend(units::<A>("]"));
    let (rc, len, buf) = sub::<A>(code, &s, SUBSTITUTE_GLOBAL, ptr::null_mut(), &repl, 16);
    assert_eq!((rc, len), (2, 10));
    let b = u32::from(b'b');
    let mut want = vec![a, u32::from(b'['), b, a, u32::from(b']'), u32::from(b'c')];
    want.extend([u32::from(b'['), b, a, u32::from(b']'), 0]);
    assert_eq!(&buf[..11], want);

    // Negative: a short buffer is never written past its length, and the
    // overflow length is in units, terminator included.
    for cap in 0..10 {
        let (rc, len, buf) = sub::<A>(code, &s, SUBSTITUTE_GLOBAL, ptr::null_mut(), &repl, cap);
        assert_eq!((rc, len), (codes::ERROR_NOMEMORY, UNSET), "cap {cap}");
        assert!(buf[cap..].iter().all(|&u| u == 0x5a), "cap {cap}: {buf:?}");
        let options = SUBSTITUTE_GLOBAL | SUBSTITUTE_OVERFLOW_LENGTH;
        let (rc, len, buf) = sub::<A>(code, &s, options, ptr::null_mut(), &repl, cap);
        assert_eq!((rc, len), (codes::ERROR_NOMEMORY, 11), "cap {cap}");
        assert!(buf[cap..].iter().all(|&u| u == 0x5a), "cap {cap}: {buf:?}");
    }

    // The substitute callout sees units of the width; the case callout
    // gets and writes them.
    let mc = unsafe { (A::MC_CREATE)(ptr::null_mut()) };
    let mut log = Log::default();
    let data = (&raw mut log).cast::<c_void>();
    unsafe {
        assert_eq!(
            (A::SET_SUB_CALLOUT)(mc, Some(CalloutPtr(sub_record::<A>)), data),
            0
        );
        assert_eq!(
            (A::SET_CASE_CALLOUT)(mc, Some(CaseCalloutPtr(upper::<A>)), data),
            0
        );
    }
    let (rc, len, buf) = sub::<A>(code, &s, SUBSTITUTE_GLOBAL, mc, &repl, 16);
    assert_eq!((rc, len), (2, 10));
    assert_eq!(&buf[..10], &want[..10]);
    assert_eq!(
        log.lines,
        [
            format!("0 1 \"[b{}]\" [1, 2] 2 {a:#x}", char::from_u32(a).unwrap()),
            format!("0 2 \"[b{}]\" [3, 4] 2 {a:#x}", char::from_u32(a).unwrap()),
        ]
    );
    let mut upper_repl = units::<A>("\\U$1");
    upper_repl.push(unit::<A>(a));
    let (rc, len, buf) = sub::<A>(code, &s, SUBSTITUTE_EXTENDED, mc, &upper_repl, 16);
    let up = if A::BITS == 8 { u32::from(b'X') } else { 0x391 };
    assert_eq!((rc, len), (1, 5));
    assert_eq!(&buf[..6], [a, u32::from(b'B'), up, u32::from(b'c'), b, 0]);

    // pcre2_next_match after an empty match, in units.
    let empty = compile::<A>("x*");
    let md = unsafe { (A::MD_CREATE)(2, ptr::null_mut()) };
    let (mut start, mut opts) = (7usize, 7u32);
    unsafe {
        assert_eq!((A::NEXT_MATCH)(md, &raw mut start, &raw mut opts), 0);
        let s = units::<A>("ab");
        assert_eq!(
            (A::MATCH)(empty, s.as_ptr(), 2, 1, 0, md, ptr::null_mut()),
            1
        );
        assert_eq!((A::NEXT_MATCH)(md, &raw mut start, &raw mut opts), 1);
        assert_eq!((start, opts), (1, NOTEMPTY_ATSTART));
        (A::MD_FREE)(md);
        (A::MC_FREE)(mc);
        (A::CODE_FREE)(empty);
        (A::CODE_FREE)(code);
    }
}

#[test]
fn substitute_per_width() {
    substitute::<W8>();
    substitute::<W16>();
    substitute::<W32>();
}

// ---- DFA ----

fn dfa<A: Api>(code: Co<A>, s: &[A::U], options: u32, md: Md<A>, ws: &mut [c_int]) -> c_int {
    unsafe {
        (A::DFA_MATCH)(
            code,
            s.as_ptr(),
            s.len(),
            0,
            options,
            md,
            ptr::null_mut(),
            ws.as_mut_ptr(),
            ws.len(),
        )
    }
}

fn dfa_results<A: Api>() {
    let code = compile::<A>("(a|abcd|african)");
    let md = unsafe { (A::MD_CREATE)(4, ptr::null_mut()) };
    let mut ws = [0 as c_int; 100];
    assert_eq!(dfa::<A>(code, &led::<A>("abcd"), 0, md, &mut ws), 2);
    assert_eq!(ovector::<A>(md, 2), [1, 5, 1, 2]);
    assert_eq!(
        dfa::<A>(code, &units::<A>("xyz"), 0, md, &mut ws),
        codes::ERROR_NOMATCH
    );
    // Zero-terminated wide subjects stop at the first zero unit.
    let mut z = led::<A>("abcd");
    z.extend([unit::<A>(0), unit::<A>(u32::from(b'a'))]);
    let rc = unsafe {
        (A::DFA_MATCH)(
            code,
            z.as_ptr(),
            ZERO_TERMINATED,
            0,
            0,
            md,
            ptr::null_mut(),
            ws.as_mut_ptr(),
            ws.len(),
        )
    };
    assert_eq!(rc, 2);
    // Partial, then restart.
    let p = compile::<A>("^abcdef");
    assert_eq!(
        dfa::<A>(p, &units::<A>("abc"), PARTIAL_SOFT, md, &mut ws),
        codes::ERROR_PARTIAL
    );
    assert_eq!(ovector::<A>(md, 1), [0, 3]);
    assert_eq!(dfa::<A>(p, &units::<A>("def"), DFA_RESTART, md, &mut ws), 1);
    assert_eq!(ovector::<A>(md, 1), [0, 3]);
    // Negative: a short workspace.
    assert_eq!(
        dfa::<A>(code, &units::<A>("a"), 0, md, &mut ws[..19]),
        codes::ERROR_DFA_WSSIZE
    );
    // UTF: a character of four 8-bit units, two 16-bit units or one
    // 32-bit unit.
    let wide = compile_units::<A>(&utf::<A>("\u{1F600}|\u{1F600}\u{1F600}"), UTF);
    let s = utf::<A>("a\u{1F600}\u{1F600}");
    assert_eq!(dfa::<A>(wide, &s, 0, md, &mut ws), 2);
    let w = (32 / A::BITS) as usize;
    assert_eq!(ovector::<A>(md, 2), [1, 1 + 2 * w, 1, 1 + w]);
    unsafe {
        (A::MD_FREE)(md);
        (A::CODE_FREE)(code);
        (A::CODE_FREE)(p);
        (A::CODE_FREE)(wide);
    }
}

#[test]
fn dfa_per_width() {
    dfa_results::<W8>();
    dfa_results::<W16>();
    dfa_results::<W32>();
}

// ---- JIT emulation ----

fn jit_size<A: Api>(code: Co<A>) -> usize {
    let mut n = 77usize;
    let rc = unsafe { (A::PATTERN_INFO)(code, INFO_JITSIZE, (&raw mut n).cast()) };
    assert_eq!(rc, 0);
    n
}

fn jit<A: Api>() {
    let code = compile::<A>("(\\d+)-([a-z]+)");
    let md = unsafe { (A::MD_CREATE)(4, ptr::null_mut()) };
    let s = led::<A>("42-abc!");
    unsafe {
        // Negative: no mode recorded yet.
        let rc = (A::JIT_MATCH)(code, s.as_ptr(), s.len(), 0, 0, md, ptr::null_mut());
        assert_eq!(rc, codes::ERROR_JIT_BADOPTION);
        assert_eq!(jit_size::<A>(code), 0);
        assert_eq!((A::JIT_COMPILE)(code, JIT_COMPLETE), 0);
        assert_eq!(jit_size::<A>(code), 4);
        let rc = (A::JIT_MATCH)(code, s.as_ptr(), s.len(), 0, 0, md, ptr::null_mut());
        assert_eq!(rc, 3);
        let jit = ovector::<A>(md, 3);
        assert_eq!(jit, [1, 7, 1, 3, 4, 7]);
        let rc = (A::MATCH)(code, s.as_ptr(), s.len(), 0, 0, md, ptr::null_mut());
        assert_eq!((rc, ovector::<A>(md, 3)), (3, jit));
        let rc = (A::JIT_MATCH)(
            code,
            s.as_ptr(),
            s.len(),
            0,
            PARTIAL_SOFT,
            md,
            ptr::null_mut(),
        );
        assert_eq!(rc, codes::ERROR_JIT_BADOPTION);
        assert_eq!((A::JIT_COMPILE)(code, JIT_PARTIAL_SOFT), 0);
        let rc = (A::JIT_MATCH)(
            code,
            s.as_ptr(),
            s.len(),
            0,
            PARTIAL_SOFT,
            md,
            ptr::null_mut(),
        );
        assert_eq!(rc, 3);
        // Negative: undefined option bits.
        assert_eq!((A::JIT_COMPILE)(code, 0x8), codes::ERROR_JIT_BADOPTION);
        assert_eq!((A::JIT_COMPILE)(ptr::null_mut(), 1), codes::ERROR_NULL);

        // Stacks: from the general context's allocator, assigned and
        // freed.
        let counts = Counts::default();
        let gc = counting_gc::<A>(&counts);
        assert!((A::JIT_STACK_CREATE)(0, 1, gc).is_null());
        let js = (A::JIT_STACK_CREATE)(32 * 1024, 512 * 1024, gc);
        assert!(!js.is_null());
        let mc = (A::MC_CREATE)(ptr::null_mut());
        (A::JIT_STACK_ASSIGN)(mc, None, js.cast());
        let rc = (A::JIT_MATCH)(code, s.as_ptr(), s.len(), 0, 0, md, mc);
        assert_eq!(rc, 3);
        (A::JIT_FREE_UNUSED)(gc);
        (A::JIT_STACK_FREE)(js);
        (A::JIT_STACK_FREE)(ptr::null_mut());
        (A::MC_FREE)(mc);
        (A::GC_FREE)(gc);
        assert_eq!((counts.mallocs(), counts.frees()), (2, 2));
        (A::MD_FREE)(md);
        (A::CODE_FREE)(code);
    }
}

#[test]
fn jit_per_width() {
    jit::<W8>();
    jit::<W16>();
    jit::<W32>();
}

// ---- Serialize ----

fn encode<A: Api>(codes: &[Co<A>], gc: Gc<A>) -> (i32, *mut u8, usize) {
    let mut bytes = ptr::null_mut();
    let mut size = 0usize;
    let rc = unsafe {
        (A::SER_ENCODE)(
            codes.as_ptr().cast(),
            i32::try_from(codes.len()).unwrap(),
            &raw mut bytes,
            &raw mut size,
            gc,
        )
    };
    (rc, bytes, size)
}

fn decode<A: Api>(bytes: *const u8, out: &mut [Co<A>]) -> i32 {
    unsafe {
        (A::SER_DECODE)(
            out.as_mut_ptr(),
            i32::try_from(out.len()).unwrap(),
            bytes,
            ptr::null_mut(),
        )
    }
}

fn match_ov<A: Api>(code: Co<A>, s: &[A::U]) -> (c_int, Vec<usize>) {
    let md = unsafe { (A::MD_CREATE)(3, ptr::null_mut()) };
    let rc = unsafe { (A::MATCH)(code, s.as_ptr(), s.len(), 0, 0, md, ptr::null_mut()) };
    let ov = ovector::<A>(md, 3);
    unsafe { (A::MD_FREE)(md) };
    (rc, ov)
}

fn serialize<A: Api>() {
    let codes = [compile::<A>("a(b+)c"), compile::<A>("[0-9]+(x)?")];
    let (rc, bytes, size) = encode::<A>(&codes, ptr::null_mut());
    assert_eq!(rc, 2);
    assert!(!bytes.is_null() && size > 28);
    assert_eq!(unsafe { (A::SER_COUNT)(bytes) }, 2);
    let mut out = [ptr::null_mut(); 2];
    assert_eq!(decode::<A>(bytes, &mut out), 2);
    for s in ["xabbcx", "12a", "q"] {
        let s = led::<A>(s);
        for (a, b) in codes.iter().zip(&out) {
            assert_eq!(match_ov::<A>(*a, &s), match_ov::<A>(*b, &s));
        }
    }
    assert_eq!(match_ov::<A>(out[0], &led::<A>("abbc")).0, 2);
    unsafe {
        for c in codes.iter().chain(&out) {
            (A::CODE_FREE)(*c);
        }
        (A::SER_FREE)(bytes);
    }
}

#[test]
fn serialize_per_width() {
    serialize::<W8>();
    serialize::<W16>();
    serialize::<W32>();
}

/// Negative: a stream of width `A` is refused by width `B`'s decoder and
/// counter with upstream's `PCRE2_ERROR_BADMODE`, and `codes` is not
/// written.
fn stream_of_another_width<A: Api, B: Api>() {
    let code = compile::<A>("abc");
    let (rc, bytes, _) = encode::<A>(&[code], ptr::null_mut());
    assert_eq!(rc, 1);
    let mut out: [Co<B>; 1] = [ptr::null_mut()];
    assert_eq!(decode::<B>(bytes, &mut out), codes::ERROR_BADMODE);
    assert!(out[0].is_null());
    assert_eq!(unsafe { (B::SER_COUNT)(bytes) }, codes::ERROR_BADMODE);
    unsafe {
        (A::SER_FREE)(bytes);
        (A::CODE_FREE)(code);
    }
}

#[test]
fn streams_of_another_width_are_refused() {
    stream_of_another_width::<W16, W32>();
    stream_of_another_width::<W32, W16>();
    stream_of_another_width::<W8, W16>();
    stream_of_another_width::<W16, W8>();
    stream_of_another_width::<W8, W32>();
    stream_of_another_width::<W32, W8>();
}

// ---- Convert ----

/// Converts `pattern` into a buffer of `cap` units (sentinels after it):
/// the code, `*blength` and the buffer.
fn convert_into<A: Api>(
    pattern: &[A::U],
    options: u32,
    cap: usize,
    cx: Cv<A>,
) -> (c_int, usize, Vec<u32>) {
    let mut buf = vec![unit::<A>(0x5a); cap + 4];
    let mut out = buf.as_mut_ptr();
    let mut len = cap;
    let rc = unsafe {
        (A::CONVERT)(
            pattern.as_ptr(),
            pattern.len(),
            options,
            &raw mut out,
            &raw mut len,
            cx,
        )
    };
    (rc, len, values::<A>(&buf))
}

/// Converts `pattern` into a new block: the code and the text.
fn convert_alloc<A: Api>(pattern: &[A::U], options: u32, cx: Cv<A>) -> (c_int, String) {
    let mut out: *mut A::U = ptr::null_mut();
    let mut len = 0usize;
    let rc = unsafe {
        (A::CONVERT)(
            pattern.as_ptr(),
            pattern.len(),
            options,
            &raw mut out,
            &raw mut len,
            cx,
        )
    };
    if out.is_null() {
        return (rc, String::new());
    }
    let s = unsafe { slice(out, len + 1) };
    assert_eq!(values::<A>(s).last(), Some(&0));
    let t = text::<A>(&s[..len]);
    unsafe { (A::CONVERTED_FREE)(out) };
    (rc, t)
}

fn convert<A: Api>() {
    // A glob and a POSIX pattern, as the 8-bit library converts them.
    let glob = units::<A>("*.c");
    assert_eq!(
        convert_alloc::<A>(&glob, CONVERT_GLOB, ptr::null_mut()),
        (0, r"(?s)\A[^/]*?\.c\z".to_owned())
    );
    let posix = units::<A>("a.b");
    assert_eq!(
        convert_alloc::<A>(&posix, CONVERT_POSIX_EXTENDED, ptr::null_mut()),
        (0, "(*NUL)a.b".to_owned())
    );
    // The glob separator from a context of the width.
    let counts = Counts::default();
    let gc = counting_gc::<A>(&counts);
    let cx = unsafe { (A::CV_CREATE)(gc) };
    assert!(!cx.is_null());
    unsafe {
        assert_eq!((A::SET_GLOB_SEPARATOR)(cx, u32::from(b'.')), 0);
        assert_eq!((A::SET_GLOB_ESCAPE)(cx, 0), 0);
        assert_eq!((A::SET_GLOB_SEPARATOR)(cx, 0x3b1), codes::ERROR_BADDATA);
    }
    let copy = unsafe { (A::CV_COPY)(cx) };
    assert!(!copy.is_null());
    assert_eq!(
        convert_alloc::<A>(&units::<A>("*/c"), CONVERT_GLOB, copy),
        (0, r"(?s)\A[^\.]*?/c\z".to_owned())
    );
    // A wide character is converted as one unit of the width.
    if A::BITS > 8 {
        let mut p = vec![unit::<A>(0x3b1)];
        p.extend(units::<A>("+"));
        let (rc, t) = convert_alloc::<A>(&p, CONVERT_POSIX_EXTENDED | CONVERT_UTF, cx);
        assert_eq!((rc, t), (0, "(*NUL)\u{3b1}+".to_owned()));
    }
    // Into a caller's buffer of exactly the length, with its terminator.
    let (rc, len, buf) = convert_into::<A>(&posix, CONVERT_POSIX_BASIC, 10, ptr::null_mut());
    assert_eq!((rc, len), (0, 9));
    assert_eq!(
        text::<A>(&buf[..9].iter().map(|&v| unit::<A>(v)).collect::<Vec<_>>()),
        "(*NUL)a.b"
    );
    assert_eq!(&buf[9..], [0, 0x5a, 0x5a, 0x5a, 0x5a]);
    // Negative: a short buffer is NOMEMORY and never written past its
    // length.
    for cap in 0..10 {
        for (p, options) in [(&posix, CONVERT_POSIX_EXTENDED), (&glob, CONVERT_GLOB)] {
            let (rc, _, buf) = convert_into::<A>(p, options, cap, ptr::null_mut());
            assert_eq!(rc, codes::ERROR_NOMEMORY, "cap {cap}");
            assert!(buf[cap..].iter().all(|&u| u == 0x5a), "cap {cap}: {buf:?}");
        }
    }
    unsafe {
        (A::CV_FREE)(copy);
        (A::CV_FREE)(cx);
        (A::GC_FREE)(gc);
    }
    // The contexts and the converted patterns, from the context's
    // allocator.
    let blocks = if A::BITS == 8 { 4 } else { 5 };
    assert_eq!((counts.mallocs(), counts.frees()), (blocks, blocks));
}

#[test]
fn convert_per_width() {
    convert::<W8>();
    convert::<W16>();
    convert::<W32>();
}

// ---- Objects of another width ----

/// Negative: every object of width `A` given to width `B`'s functions in
/// these modules is `PCRE2_ERROR_BADMAGIC` (NULL from the constructors
/// and copies, 0 from `pcre2_next_match`, ignored by the free functions),
/// except a code object given to a function that makes upstream's mode
/// check (`pcre2_callout_enumerate`, `pcre2_substitute`,
/// `pcre2_dfa_match`, `pcre2_jit_match`), which is `PCRE2_ERROR_BADMODE`
/// as in libpcre2 (#392). Each writes nothing, and the object is left
/// working at its own width.
fn cross<A: Api, B: Api>() {
    let counts = Counts::default();
    let gc_a = counting_gc::<A>(&counts);
    let code_a = compile::<A>("(a)(?C1)");
    let md_a = unsafe { (A::MD_CREATE)(2, ptr::null_mut()) };
    let mc_a = unsafe { (A::MC_CREATE)(ptr::null_mut()) };
    let cv_a = unsafe { (A::CV_CREATE)(gc_a) };
    let js_a = unsafe { (A::JIT_STACK_CREATE)(1, 1, gc_a) };
    let (rc, stream_a, _) = encode::<A>(&[code_a], gc_a);
    assert_eq!(rc, 1);
    let mut conv_a: *mut A::U = ptr::null_mut();
    let mut len = 0usize;
    let p = units::<A>("a");
    let rc = unsafe {
        (A::CONVERT)(
            p.as_ptr(),
            1,
            CONVERT_POSIX_BASIC,
            &raw mut conv_a,
            &raw mut len,
            cv_a,
        )
    };
    assert_eq!(rc, 0);
    let s_a = units::<A>("a");
    assert_eq!(
        unsafe { (A::MATCH)(code_a, s_a.as_ptr(), 1, 0, 0, md_a, mc_a) },
        2
    );
    assert!(!cv_a.is_null() && !js_a.is_null() && !conv_a.is_null());

    let code: Co<B> = code_a.cast();
    let md: Md<B> = md_a.cast();
    let mc: Mc<B> = mc_a.cast();
    let gc: Gc<B> = gc_a.cast();
    let cv: Cv<B> = cv_a.cast();
    let js: Js<B> = js_a.cast();
    let bad = codes::ERROR_BADMAGIC;
    let mode = codes::ERROR_BADMODE;
    let frees = counts.frees();
    let s = units::<B>("a");
    let code_b = compile::<B>("a");
    let md_b = unsafe { (B::MD_CREATE)(2, ptr::null_mut()) };
    let mut ws = [0 as c_int; 32];
    let mut buf = vec![unit::<B>(0x5a); 8];
    unsafe {
        // Callouts.
        let mut seen: Vec<String> = Vec::new();
        let data = (&raw mut seen).cast::<c_void>();
        assert_eq!(
            (B::CALLOUT_ENUMERATE)(code, Some(EnumeratePtr(list::<B>)), data),
            mode
        );
        assert!(seen.is_empty());

        // Substitute and next_match.
        let mut len = buf.len();
        let mut subst = |code, md, mc, len: &mut usize| {
            (B::SUBSTITUTE)(
                code,
                s.as_ptr(),
                1,
                0,
                0,
                md,
                mc,
                s.as_ptr(),
                1,
                buf.as_mut_ptr(),
                len,
            )
        };
        assert_eq!(
            subst(code, ptr::null_mut(), ptr::null_mut(), &mut len),
            mode
        );
        assert_eq!(len, 8);
        assert_eq!(subst(code_b, md, ptr::null_mut(), &mut len), bad);
        assert_eq!(subst(code_b, ptr::null_mut(), mc, &mut len), bad);
        let (mut start, mut opts) = (7usize, 7u32);
        assert_eq!((B::NEXT_MATCH)(md, &raw mut start, &raw mut opts), 0);
        assert_eq!((start, opts), (7, 7));

        // DFA.
        let d = |code, md, mc, ws: &mut [c_int]| {
            (B::DFA_MATCH)(code, s.as_ptr(), 1, 0, 0, md, mc, ws.as_mut_ptr(), ws.len())
        };
        assert_eq!(d(code, md_b, ptr::null_mut(), &mut ws), mode);
        assert_eq!(d(code_b, md, ptr::null_mut(), &mut ws), bad);
        assert_eq!(d(code_b, md_b, mc, &mut ws), bad);

        // JIT.
        assert_eq!((B::JIT_COMPILE)(code, JIT_COMPLETE), bad);
        assert_eq!((B::JIT_COMPILE)(code_b, JIT_COMPLETE), 0);
        let j = |code, md, mc| (B::JIT_MATCH)(code, s.as_ptr(), 1, 0, 0, md, mc);
        assert_eq!(j(code, md_b, ptr::null_mut()), mode);
        assert_eq!(j(code_b, md, ptr::null_mut()), bad);
        assert_eq!(j(code_b, md_b, mc), bad);
        assert!((B::JIT_STACK_CREATE)(1, 1, gc).is_null());
        (B::JIT_STACK_ASSIGN)(mc, None, ptr::null_mut());
        (B::JIT_FREE_UNUSED)(gc);
        (B::JIT_STACK_FREE)(js);

        // Serialize.
        let mut bytes = ptr::null_mut();
        let mut size = 7usize;
        let codes = [code.cast_const()];
        let rc = (B::SER_ENCODE)(
            codes.as_ptr(),
            1,
            &raw mut bytes,
            &raw mut size,
            ptr::null_mut(),
        );
        assert_eq!(rc, bad);
        let codes_b = [code_b.cast_const()];
        let rc = (B::SER_ENCODE)(codes_b.as_ptr(), 1, &raw mut bytes, &raw mut size, gc);
        assert_eq!(rc, bad);
        assert!(bytes.is_null());
        assert_eq!(size, 7);
        let mut out: [Co<B>; 1] = [ptr::null_mut()];
        let (_, stream_b, _) = encode::<B>(&[code_b], ptr::null_mut());
        assert_eq!((B::SER_DECODE)(out.as_mut_ptr(), 1, stream_b, gc), bad);
        assert!(out[0].is_null());
        (B::SER_FREE)(stream_b);
        (B::SER_FREE)(stream_a);

        // Convert.
        assert!((B::CV_CREATE)(gc).is_null());
        assert!((B::CV_COPY)(cv).is_null());
        assert_eq!((B::SET_GLOB_SEPARATOR)(cv, u32::from(b'.')), bad);
        assert_eq!((B::SET_GLOB_ESCAPE)(cv, 0), bad);
        let mut out = buf.as_mut_ptr();
        let mut blen = buf.len();
        let rc = (B::CONVERT)(
            s.as_ptr(),
            1,
            CONVERT_POSIX_BASIC,
            &raw mut out,
            &raw mut blen,
            cv,
        );
        assert_eq!((rc, blen), (bad, 0));
        (B::CV_FREE)(cv);
        (B::CONVERTED_FREE)(conv_a.cast());

        assert!(values::<B>(&buf).iter().all(|&v| v == 0x5a));
        assert_eq!(counts.frees(), frees, "{} -> {} bits", A::BITS, B::BITS);
        (B::MD_FREE)(md_b);
        (B::CODE_FREE)(code_b);
    }

    // Everything still works at its own width, and frees there.
    unsafe {
        let mut seen: Vec<String> = Vec::new();
        let data = (&raw mut seen).cast::<c_void>();
        assert_eq!(
            (A::CALLOUT_ENUMERATE)(code_a, Some(EnumeratePtr(list::<A>)), data),
            0
        );
        assert_eq!(seen.len(), 1);
        assert_eq!((A::JIT_COMPILE)(code_a, JIT_COMPLETE), 0);
        assert_eq!((A::JIT_MATCH)(code_a, s_a.as_ptr(), 1, 0, 0, md_a, mc_a), 2);
        assert_eq!((A::SET_GLOB_ESCAPE)(cv_a, 0), 0);
        assert_eq!((A::SER_COUNT)(stream_a), 1);
        (A::SER_FREE)(stream_a);
        (A::CONVERTED_FREE)(conv_a);
        (A::JIT_STACK_FREE)(js_a);
        (A::CV_FREE)(cv_a);
        (A::MC_FREE)(mc_a);
        (A::MD_FREE)(md_a);
        (A::CODE_FREE)(code_a);
        (A::GC_FREE)(gc_a);
    }
    assert_eq!(counts.mallocs(), counts.frees());
    assert_eq!(counts.mallocs(), 5);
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
