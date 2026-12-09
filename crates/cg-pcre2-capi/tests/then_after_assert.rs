//! A `(*THEN)` after a positive assertion in the same branch acts on its
//! own branch, through `pcre2_match` and `pcre2_jit_match`
//! (docs/abi-changes.md ABI-055, #2431). libpcre2 10.49's interpreter
//! lets the assertion catch it instead (`pcre2_match.c`, case
//! `OP_ASSERT`), so backtracking resumes before the assertion; its JIT,
//! `pcre2pattern`'s rule and cg-pcre2 give the answers below. Each row
//! was checked against libpcre2 10.49 from Wolfi (the comments give its
//! interpreter's and JIT's answers where they differ from cg-pcre2's).

#![allow(
    clippy::multiple_unsafe_ops_per_block,
    clippy::undocumented_unsafe_blocks,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic
)]

use core::ptr;

use cg_pcre2_capi::code::*;
use cg_pcre2_capi::jit::*;
use cg_pcre2_capi::matching::*;

const JIT_COMPLETE: u32 = 0x0000_0001;
const NOMATCH: i32 = -1;

/// `pattern` on `subject` from offset 0 through `pcre2_match` and, after
/// `pcre2_jit_compile`, through `pcre2_jit_match`: each call's first pair,
/// or `None` for no match (any other result fails the test).
fn both(pattern: &str, subject: &str) -> [Option<(usize, usize)>; 2] {
    let (p, s) = (pattern.as_bytes(), subject.as_bytes());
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
        assert!(!code.is_null(), "{pattern}: compile error {err} at {off}");
        assert_eq!(
            pcre2_jit_compile_8(code, JIT_COMPLETE),
            0,
            "{pattern}: pcre2_jit_compile"
        );
        let md = pcre2_match_data_create_from_pattern_8(code, ptr::null_mut());
        assert!(!md.is_null());
        let mut out = [None, None];
        for (jit, slot) in out.iter_mut().enumerate() {
            let rc = if jit == 0 {
                pcre2_match_8(code, s.as_ptr(), s.len(), 0, 0, md, ptr::null_mut())
            } else {
                pcre2_jit_match_8(code, s.as_ptr(), s.len(), 0, 0, md, ptr::null_mut())
            };
            if rc != NOMATCH {
                assert!(rc > 0, "{pattern} on {subject}: rc {rc} (jit {jit})");
                let ov = pcre2_get_ovector_pointer_8(md);
                *slot = Some((*ov, *ov.add(1)));
            }
        }
        pcre2_match_data_free_8(md);
        pcre2_code_free_8(code);
        out
    }
}

#[test]
fn then_after_a_positive_assertion_acts_on_its_own_branch() {
    for (pattern, subject, want) in [
        // libpcre2's interpreter 0..0, its JIT 1..1.
        ("(?:(?=1)(*THEN)x)?", "1", Some((1, 1))),
        ("(?:(*napla:1)(*THEN)x)?", "1", Some((1, 1))),
        ("(?:(?=1)z?(*THEN)x)?", "1", Some((1, 1))),
        // The interpreter's answer with the assertion in an atomic group,
        // which takes its frame away as a backtracking point.
        ("(?:(?>(?=1))(*THEN)x)?", "1", Some((1, 1))),
        ("(?:(?>(?=1))z?(*THEN)x)?", "1", Some((1, 1))),
        // The interpreter 0..1, its JIT no match.
        ("(?:(?=.)(*THEN)x)*+.", "a", None),
        ("(?:(?>(?=.))(*THEN)x)*+.", "a", None),
        // The interpreter 0..0, its JIT no match.
        ("(?:(?<=)(*THEN)x)?", "1", None),
        ("(?:(?>(?<=))(*THEN)x)?", "1", None),
        // No assertion: both libpcre2 matchers agree.
        ("(?:(*THEN)x)?", "1", None),
    ] {
        assert_eq!(
            both(pattern, subject),
            [want, want],
            "{pattern} on {subject}"
        );
    }
}

/// Inside a variable-length lookbehind, `(*THEN)` ends the branch with no
/// shorter lookback tried, as libpcre2's interpreter does without the
/// assertion. With `(?=)` before it the interpreter tries the shorter
/// lookbacks too (no match); libpcre2's JIT never cuts a lookbehind's
/// length retries at a `(*THEN)` (no match on all three).
#[test]
fn then_in_a_lookbehind_after_an_assertion_ends_the_branch() {
    for pattern in [
        "(?<!x|(?:bb)?(*THEN))",
        "(?<!x|(?:bb)?(?=)(*THEN))",
        "(?<!x|(?:bb)?(?:)(*THEN))",
        "(?<!x|(?:bb)?(?>(?=))(*THEN))",
    ] {
        assert_eq!(
            both(pattern, "xxb"),
            [Some((3, 3)), Some((3, 3))],
            "{pattern} on xxb"
        );
    }
}
