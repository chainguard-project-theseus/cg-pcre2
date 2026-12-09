//! CVE-2026-103111 (upstream commit 2b403829, advisory
//! <https://github.com/PCRE2Project/pcre2/security/advisories/GHSA-r9hj-j2rw-4q3m>): one
//! JIT stack frame larger than a growable JIT stack's grow step. Its
//! pattern expands to 11,222 bytes, past the fuzz targets' 4096-byte
//! `-max_len`, so it is a test here (`fuzz/README.md`, "CVE inputs",
//! #1572). Upstream's case is testinput17's
//! `/((?(DEFINE)\[()\g{-1}]{1400}).{1}(?R)|)/expand,jit` on `AAAAAA` with
//! `jitstack=192`, a stack from `pcre2_jit_stack_create(1, 192 * 1024)`;
//! libpcre2 10.49's JIT answers "JIT stack limit reached" (-46), and its
//! interpreter a match setting two pairs. cg-pcre2 never uses the JIT
//! stack and never returns -46 (docs/abi-changes.md, "the stack it returns
//! is not used"), so the test runs it through `pcre2_match` and
//! `pcre2_jit_match` with that stack and expects the interpreter's 2 from
//! both. A write past a stack would be a crash, under the debug-build
//! checks and in any sanitizer run.

#![allow(
    clippy::multiple_unsafe_ops_per_block,
    clippy::undocumented_unsafe_blocks,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic
)]

use core::ptr;

use cg_pcre2_capi::code::*;
use cg_pcre2_capi::context::*;
use cg_pcre2_capi::jit::*;
use cg_pcre2_capi::matching::*;

const JIT_COMPLETE: u32 = 0x0000_0001;

/// The pattern pcre2test's `expand` makes of upstream's.
fn pattern() -> Vec<u8> {
    let mut p = b"((?(DEFINE)".to_vec();
    p.extend_from_slice(&b"()\\g{-1}".repeat(1400));
    p.extend_from_slice(b").{1}(?R)|)");
    p
}

#[test]
#[cfg_attr(
    miri,
    ignore = "compiles and matches an 11 KB pattern of 1,400 groups: past the miri shard's 1200 s"
)]
fn cve_2026_103111_large_frame_on_a_growable_jit_stack() {
    let p = pattern();
    assert_eq!(p.len(), 11_222);
    let s = b"AAAAAA";
    unsafe {
        let mut err = 0;
        let mut off = 0usize;
        let code = pcre2_compile_8(
            p.as_ptr(),
            p.len(),
            0,
            &raw mut err,
            &raw mut off,
            ptr::null_mut(),
        );
        assert!(!code.is_null(), "compile error {err} at {off}");
        let jit = pcre2_jit_compile_8(code, JIT_COMPLETE);
        assert_eq!(jit, 0, "pcre2_jit_compile");
        let md = pcre2_match_data_create_from_pattern_8(code, ptr::null_mut());
        assert!(!md.is_null());
        let js = pcre2_jit_stack_create_8(1, 192 * 1024, ptr::null_mut());
        assert!(!js.is_null());
        let mc = pcre2_match_context_create_8(ptr::null_mut());
        pcre2_jit_stack_assign_8(mc, None, js.cast());
        // libpcre2's interpreter's answer: a match setting two pairs.
        let rc = pcre2_match_8(code, s.as_ptr(), s.len(), 0, 0, md, mc);
        assert_eq!(rc, 2, "pcre2_match");
        let rc = pcre2_jit_match_8(code, s.as_ptr(), s.len(), 0, 0, md, mc);
        assert_eq!(rc, 2, "pcre2_jit_match");
        pcre2_match_context_free_8(mc);
        pcre2_jit_stack_free_8(js);
        pcre2_match_data_free_8(md);
        pcre2_code_free_8(code);
    }
}
