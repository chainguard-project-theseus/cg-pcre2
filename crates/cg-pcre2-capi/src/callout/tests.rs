use super::*;
use core::mem::{offset_of, size_of};

use cg_pcre2::options::AUTO_CALLOUT;
use cg_pcre2::{CompileOptions, MatchOptions, MatchState};

use crate::code::pcre2_code_free_8;

// The layout pcre2.h gives on LP64 (the C test checks it with
// offsetof against the header itself).
#[test]
#[cfg(target_pointer_width = "64")]
fn block_layouts() {
    assert_eq!(offset_of!(CalloutBlock, version), 0);
    assert_eq!(offset_of!(CalloutBlock, callout_number), 4);
    assert_eq!(offset_of!(CalloutBlock, capture_top), 8);
    assert_eq!(offset_of!(CalloutBlock, capture_last), 12);
    assert_eq!(offset_of!(CalloutBlock, offset_vector), 16);
    assert_eq!(offset_of!(CalloutBlock, mark), 24);
    assert_eq!(offset_of!(CalloutBlock, subject), 32);
    assert_eq!(offset_of!(CalloutBlock, subject_length), 40);
    assert_eq!(offset_of!(CalloutBlock, start_match), 48);
    assert_eq!(offset_of!(CalloutBlock, current_position), 56);
    assert_eq!(offset_of!(CalloutBlock, pattern_position), 64);
    assert_eq!(offset_of!(CalloutBlock, next_item_length), 72);
    assert_eq!(offset_of!(CalloutBlock, callout_string_offset), 80);
    assert_eq!(offset_of!(CalloutBlock, callout_string_length), 88);
    assert_eq!(offset_of!(CalloutBlock, callout_string), 96);
    assert_eq!(offset_of!(CalloutBlock, callout_flags), 104);
    assert_eq!(size_of::<CalloutBlock>(), 112);
    assert_eq!(offset_of!(CalloutEnumerateBlock, version), 0);
    assert_eq!(offset_of!(CalloutEnumerateBlock, pattern_position), 8);
    assert_eq!(offset_of!(CalloutEnumerateBlock, next_item_length), 16);
    assert_eq!(offset_of!(CalloutEnumerateBlock, callout_number), 24);
    assert_eq!(offset_of!(CalloutEnumerateBlock, callout_string_offset), 32);
    assert_eq!(offset_of!(CalloutEnumerateBlock, callout_string_length), 40);
    assert_eq!(offset_of!(CalloutEnumerateBlock, callout_string), 48);
    assert_eq!(size_of::<CalloutEnumerateBlock>(), 56);
}

/// What the test callout records from each block.
#[derive(Debug, Default)]
struct Log {
    lines: Vec<String>,
    /// Returned by the callout whose number matches `fail_on.0`.
    fail_on: (u32, c_int),
    /// Scribble over the ovector and the block.
    scribble: bool,
}

unsafe extern "C-unwind" fn record(block: *mut c_void, data: *mut c_void) -> c_int {
    // SAFETY: the trampoline passes a live block, and the tests pass a
    // live Log as the data.
    let (cb, log) = unsafe { (&mut *block.cast::<CalloutBlock>(), &mut *data.cast::<Log>()) };
    assert_eq!(cb.version, 2);
    // SAFETY: the subject pointer and length describe the subject.
    let subject = unsafe { core::slice::from_raw_parts(cb.subject, cb.subject_length) };
    let n = usize::try_from(cb.capture_top).unwrap() * 2;
    // SAFETY: the ovector holds at least capture_top pairs.
    let ov = unsafe { core::slice::from_raw_parts(cb.offset_vector, n) };
    let caps: Vec<String> = ov
        .chunks(2)
        .map(|p| {
            if p[0] == PCRE2_UNSET {
                "-".to_owned()
            } else {
                String::from_utf8_lossy(&subject[p[0]..p[1]]).into_owned()
            }
        })
        .collect();
    let string = if cb.callout_string.is_null() {
        String::new()
    } else {
        // SAFETY: the string pointer has its length, with the
        // delimiter before it and a NUL after it.
        let s = unsafe {
            core::slice::from_raw_parts(cb.callout_string.sub(1), cb.callout_string_length + 2)
        };
        String::from_utf8_lossy(s).into_owned()
    };
    let mark = if cb.mark.is_null() {
        String::new()
    } else {
        // SAFETY: a mark has its length byte before it.
        let len = usize::from(unsafe { *cb.mark.sub(1) });
        // SAFETY: and that many bytes, then a NUL.
        let s = unsafe { core::slice::from_raw_parts(cb.mark, len + 1) };
        String::from_utf8_lossy(s).into_owned()
    };
    log.lines.push(format!(
        "{} {string:?} {}..{} @{}+{} top={} last={} {caps:?} {mark:?} f={}",
        cb.callout_number,
        cb.start_match,
        cb.current_position,
        cb.pattern_position,
        cb.next_item_length,
        cb.capture_top,
        cb.capture_last,
        cb.callout_flags,
    ));
    if log.scribble {
        // SAFETY: the ovector holds 2 * (captures + 1) entries.
        unsafe { cb.offset_vector.write(7) };
        // SAFETY: as above, n <= that size.
        let ov = unsafe { core::slice::from_raw_parts_mut(cb.offset_vector, n) };
        ov.fill(0);
        cb.capture_top = 99;
        cb.mark = ptr::null();
        cb.subject_length = 0;
    }
    if cb.callout_number == log.fail_on.0 {
        log.fail_on.1
    } else {
        0
    }
}

fn run(pattern: &str, options: u32, subject: &str, log: &mut Log) -> (c_int, Vec<usize>) {
    let re = Regex::new(pattern.as_bytes(), &CompileOptions::with_options(options)).unwrap();
    let mut tramp = Trampoline::new(
        CalloutHook::new(Some(CalloutPtr(record)), ptr::from_mut(log).cast()),
        &re,
        subject.as_bytes(),
    );
    let mut state = MatchState::new();
    let mut ov = vec![PCRE2_UNSET; 2 * (re.capture_count() as usize + 1)];
    let r = re.match_with_callout(
        subject.as_bytes(),
        0,
        &MatchOptions::default(),
        &mut state,
        &mut ov,
        Some(&mut tramp),
    );
    let rc = match r {
        Ok(o) => match o.status {
            cg_pcre2::MatchStatus::Matched => c_int::try_from(o.captures).unwrap(),
            cg_pcre2::MatchStatus::NoMatch => codes::ERROR_NOMATCH,
            cg_pcre2::MatchStatus::Partial => codes::ERROR_PARTIAL,
        },
        Err(e) => e.code,
    };
    (rc, ov)
}

#[test]
fn numbered_and_string_callouts() {
    let mut log = Log::default();
    let (rc, _) = run("(a)(?C1)(*MARK:M)b(?C'x''y')c", 0, "abc", &mut log);
    assert_eq!(rc, 2);
    assert_eq!(
        log.lines,
        [
            r#"1 "" 0..1 @8+9 top=2 last=1 ["-", "a"] "" f=1"#,
            r#"0 "'x'y\0" 0..2 @28+1 top=2 last=1 ["-", "a"] "M\0" f=0"#,
        ]
    );
}

#[test]
fn auto_callouts_and_backtrack_flags() {
    let mut log = Log::default();
    // As testinput2's callout_extra test: a backtrack within the
    // attempt, then a new attempt after a failed one.
    let (rc, _) = run(
        "(*NO_START_OPT)(*NO_AUTO_POSSESS)a+b",
        AUTO_CALLOUT,
        "aac",
        &mut log,
    );
    assert_eq!(rc, codes::ERROR_NOMATCH);
    assert_eq!(
        log.lines[..4],
        [
            r#"255 "" 0..0 @33+2 top=1 last=0 ["-"] "" f=1"#,
            r#"255 "" 0..2 @35+1 top=1 last=0 ["-"] "" f=0"#,
            r#"255 "" 0..1 @35+1 top=1 last=0 ["-"] "" f=2"#,
            r#"255 "" 1..1 @33+2 top=1 last=0 ["-"] "" f=3"#,
        ]
    );
}

// Negative: a callout that returns a negative value aborts the match
// with it; a positive value fails at that point only.
#[test]
fn return_values() {
    let mut log = Log {
        fail_on: (1, codes::ERROR_CALLOUT),
        ..Log::default()
    };
    let (rc, ov) = run("a(?C1)b|ac", 0, "ac", &mut log);
    assert_eq!(rc, codes::ERROR_CALLOUT);
    assert_eq!(ov, [PCRE2_UNSET; 2]);
    let mut log = Log {
        fail_on: (1, 1),
        ..Log::default()
    };
    let (rc, ov) = run("a(?C1)|ab", 0, "ab", &mut log);
    assert_eq!((rc, ov), (1, vec![0, 2]));
}

// Negative: writes to offset_vector and the block do not reach the
// engine; the next callout and the match see the true captures.
#[test]
fn scribbling_callout_changes_nothing() {
    let mut log = Log {
        scribble: true,
        ..Log::default()
    };
    let (rc, ov) = run("(a)(?C1)(b)(?C2)", 0, "ab", &mut log);
    assert_eq!((rc, ov), (3, vec![0, 2, 0, 1, 1, 2]));
    assert_eq!(
        log.lines[1],
        r#"2 "" 0..2 @16+0 top=3 last=2 ["-", "a", "b"] "" f=0"#
    );
}

unsafe extern "C-unwind" fn list(block: *mut CalloutEnumerateBlock, data: *mut c_void) -> c_int {
    // SAFETY: a live block, and the test passes a Vec<String>.
    let (cb, out) = unsafe { (&*block, &mut *data.cast::<Vec<String>>()) };
    out.push(format!(
        "{} {} {} {} {} {}",
        cb.version,
        cb.callout_number,
        cb.callout_string_offset,
        cb.callout_string_length,
        cb.pattern_position,
        cb.next_item_length
    ));
    if out.len() == 2 { 5 } else { 0 }
}

#[test]
fn enumerate() {
    let re = Regex::new(b"(?C1)a(?C{xy})b", &CompileOptions::default()).unwrap();
    let code = Code::raw_for_tests(re);
    let mut out: Vec<String> = Vec::new();
    // SAFETY: a live code object; `list` takes a Vec<String>.
    let rc = unsafe {
        pcre2_callout_enumerate_8(
            code,
            Some(EnumeratePtr(list)),
            ptr::from_mut(&mut out).cast(),
        )
    };
    // The callback's non-zero return stops the walk.
    assert_eq!(rc, 5);
    assert_eq!(out, ["0 1 0 0 5 1", "0 0 10 2 14 1"]);
    // Negative: NULL code, NULL callback.
    // SAFETY: NULL is allowed.
    let rc = unsafe {
        pcre2_callout_enumerate_8(ptr::null(), Some(EnumeratePtr(list)), ptr::null_mut())
    };
    assert_eq!(rc, codes::ERROR_NULL);
    // SAFETY: a live code object.
    let rc = unsafe { pcre2_callout_enumerate_8(code, None, ptr::null_mut()) };
    assert_eq!(rc, codes::ERROR_NULL);
    // SAFETY: from into_raw, freed once.
    unsafe { pcre2_code_free_8(code) };
}

unsafe extern "C-unwind" fn list_all(
    block: *mut CalloutEnumerateBlock,
    data: *mut c_void,
) -> c_int {
    // SAFETY: a live block, and the test passes a Vec<(usize, usize)>.
    let (cb, out) = unsafe { (&*block, &mut *data.cast::<Vec<(usize, usize)>>()) };
    out.push((cb.pattern_position, cb.next_item_length));
    0
}

/// The (pattern_position, next_item_length) of every callout of
/// `pattern`, as `pcre2_callout_enumerate` gives them.
fn enumerate_all(pattern: &str, options: u32) -> Vec<(usize, usize)> {
    let re = Regex::new(pattern.as_bytes(), &CompileOptions::with_options(options)).unwrap();
    let code = Code::raw_for_tests(re);
    let mut out: Vec<(usize, usize)> = Vec::new();
    // SAFETY: a live code object; `list_all` takes a Vec<(usize, usize)>.
    let rc = unsafe {
        pcre2_callout_enumerate_8(
            code,
            Some(EnumeratePtr(list_all)),
            ptr::from_mut(&mut out).cast(),
        )
    };
    assert_eq!(rc, 0);
    // SAFETY: from into_raw, freed once.
    unsafe { pcre2_code_free_8(code) };
    out
}

// #1642: under AUTO_CALLOUT, a run of items that compile to nothing
// (an option setting that changes nothing, a `(?#...)` comment, blanks
// in extended mode) gets no automatic callout of its own: the next
// callout is after the run. A final callout that follows only such a
// run has length 0, where libpcre2 10.49 gives the run's length
// (ABI-054); every other row is libpcre2's.
#[test]
fn auto_callouts_skip_items_that_compile_to_nothing() {
    use cg_pcre2::options::{CASELESS, DOTALL, DUPNAMES, EXTENDED};
    /// A pattern, its options besides AUTO_CALLOUT, and its callouts.
    type Row = (&'static str, u32, &'static [(usize, usize)]);
    let rows: &[Row] = &[
        ("(?s)a", DOTALL, &[(4, 1), (5, 0)]),
        ("a(?s)b", DOTALL, &[(0, 1), (5, 1), (6, 0)]),
        ("(?s)", DOTALL, &[(4, 0)]),
        ("(?i)ab", CASELESS, &[(4, 1), (5, 1), (6, 0)]),
        ("(?s-i)a", DOTALL, &[(6, 1), (7, 0)]),
        ("(?J) a", DUPNAMES | EXTENDED, &[(5, 1), (6, 0)]),
        (
            "a(?x)(?# c)(?s)b",
            DOTALL | EXTENDED,
            &[(0, 1), (15, 1), (16, 0)],
        ),
        ("(?s)(?#c)a", DOTALL, &[(9, 1), (10, 0)]),
        ("(?x) (?s) b", DOTALL | EXTENDED, &[(10, 1), (11, 0)]),
        // Runs of several settings, at the end, and before a callout.
        ("(?s)(?s)a", DOTALL, &[(8, 1), (9, 0)]),
        ("(?s)(?s)", DOTALL, &[(8, 0)]),
        ("(?s) (?#x) (?s)", DOTALL | EXTENDED, &[(15, 0)]),
        ("a(?s)", DOTALL, &[(0, 1), (5, 0)]),
        ("(?s)(?C1)a", DOTALL, &[(9, 1), (10, 0)]),
        ("(?s)\\Q\\Ea", DOTALL, &[(8, 1), (9, 0)]),
        ("(?s)(?-s)a", DOTALL, &[(4, 5), (9, 1), (10, 0)]),
        // Where the setting changes something, it keeps its callout.
        ("(?s)a", 0, &[(0, 4), (4, 1), (5, 0)]),
        ("(?i)(?s)a", 0, &[(0, 4), (4, 4), (8, 1), (9, 0)]),
    ];
    for &(pattern, options, want) in rows {
        assert_eq!(
            enumerate_all(pattern, AUTO_CALLOUT | options),
            want,
            "{pattern:?} {options:#x}"
        );
    }
}

// #1642: a long run of unchanged settings still gives one callout, and a
// setting that changes the options after a moved callout ends the run.
// Under Miri the run is short: compiling 50,000 settings there takes
// about 10 minutes of a Miri shard's 900 s (#1697), and the run's length
// matters only for the scan's cost, which the native test covers.
#[test]
fn auto_callouts_long_runs_of_unchanged_settings() {
    use cg_pcre2::options::DOTALL;
    let n = if cfg!(miri) { 500 } else { 50_000 };
    let mut pattern = "(?s)".repeat(n);
    pattern.push('a');
    assert_eq!(
        enumerate_all(&pattern, AUTO_CALLOUT | DOTALL),
        [(4 * n, 1), (4 * n + 1, 0)]
    );
    assert_eq!(
        enumerate_all("(?s)(?s)(?-s)(?-s)a", AUTO_CALLOUT | DOTALL),
        [(8, 5), (18, 1), (19, 0)]
    );
}

// #1642: the match-time callouts agree with the enumeration.
#[test]
fn auto_callouts_skip_unchanged_options_at_match_time() {
    let mut log = Log::default();
    let (rc, _) = run(
        "(?s)a",
        AUTO_CALLOUT | cg_pcre2::options::DOTALL,
        "ab",
        &mut log,
    );
    assert_eq!(rc, 1);
    assert_eq!(
        log.lines,
        [
            r#"255 "" 0..0 @4+1 top=1 last=0 ["-"] "" f=1"#,
            r#"255 "" 0..1 @5+0 top=1 last=0 ["-"] "" f=0"#,
        ]
    );
    let mut log = Log::default();
    let (rc, _) = run(
        "(?s)",
        AUTO_CALLOUT | cg_pcre2::options::DOTALL,
        "ab",
        &mut log,
    );
    assert_eq!(rc, 1);
    assert_eq!(log.lines, [r#"255 "" 0..0 @4+0 top=1 last=0 ["-"] "" f=1"#]);
}

/// Pushes the block's (pattern_position, next_item_length) to the
/// `Vec<(usize, usize)>` the data points to.
unsafe extern "C-unwind" fn record_item(block: *mut c_void, data: *mut c_void) -> c_int {
    // SAFETY: the trampoline passes a live block, and the test a live Vec.
    let (cb, out) = unsafe {
        (
            &*block.cast::<CalloutBlock>(),
            &mut *data.cast::<Vec<(usize, usize)>>(),
        )
    };
    out.push((cb.pattern_position, cb.next_item_length));
    0
}

/// ABI-054: a callout's next item ends within the pattern, in
/// `pcre2_callout_enumerate` and at match time through `pcre2_match`,
/// `pcre2_dfa_match` and `pcre2_jit_match`. libpcre2 10.49 gives the last
/// callout of `a(?)` length 3 and of `def|d(?m)` under
/// `PCRE2_MULTILINE` length 4, both at the pattern's end.
#[cfg(not(miri))]
#[test]
fn next_item_ends_within_the_pattern() {
    use crate::context::{
        MatchContext, pcre2_match_context_create_8, pcre2_match_context_free_8, pcre2_set_callout_8,
    };
    use crate::dfa::pcre2_dfa_match_8;
    use crate::jit::{JIT_COMPLETE, pcre2_jit_compile_8, pcre2_jit_match_8};
    use crate::matching::{
        MatchData, pcre2_match_8, pcre2_match_data_create_8, pcre2_match_data_free_8,
    };
    use cg_pcre2::options::{CASELESS, DOTALL, EXTENDED, MULTILINE, UTF};
    type MatchFn = unsafe extern "C" fn(
        *const Code,
        *const u8,
        usize,
        usize,
        u32,
        *mut MatchData,
        *mut MatchContext,
    ) -> c_int;
    /// `pcre2_dfa_match` with a fixed workspace.
    unsafe extern "C" fn dfa(
        code: *const Code,
        subject: *const u8,
        length: usize,
        start: usize,
        options: u32,
        md: *mut MatchData,
        mc: *mut MatchContext,
    ) -> c_int {
        let mut ws = [0 as c_int; 1000];
        // SAFETY: the caller's arguments, and a live workspace.
        unsafe {
            pcre2_dfa_match_8(
                code,
                subject,
                length,
                start,
                options,
                md,
                mc,
                ws.as_mut_ptr(),
                ws.len(),
            )
        }
    }
    assert_eq!(enumerate_all("a(?)", AUTO_CALLOUT), [(0, 1), (4, 0)]);
    assert_eq!(
        enumerate_all("def|d(?m)", AUTO_CALLOUT | MULTILINE),
        [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (9, 0)]
    );
    /// A pattern, its options besides AUTO_CALLOUT, and a subject.
    type Row = (&'static str, u32, &'static str);
    let rows: &[Row] = &[
        ("a(?)", 0, "a"),
        ("def|d(?m)", MULTILINE, "d"),
        ("(?)", 0, ""),
        ("(?s)", DOTALL, ""),
        ("a(?i)", CASELESS, "a"),
        ("a|(?i)", CASELESS, "b"),
        ("ab(?i)(?i)", CASELESS, "ab"),
        ("\u{e9}(?i)", CASELESS | UTF, "\u{e9}"),
        ("a(?i)#x", CASELESS | EXTENDED, "a"),
        ("a (?i) ", CASELESS | EXTENDED, "a"),
        ("a(?#c)", 0, "a"),
        ("a\\Q\\E", 0, "a"),
        ("a(?C1)(?i)", CASELESS, "a"),
        ("(a)(?s)", DOTALL, "a"),
        ("a(?i)b", CASELESS, "ab"),
        ("(?i)(?s)a", 0, "a"),
    ];
    for &(pattern, options, subject) in rows {
        let len = pattern.len();
        let points = enumerate_all(pattern, AUTO_CALLOUT | options);
        assert!(
            points.iter().all(|&(p, n)| p + n <= len),
            "enumerate {pattern:?} {points:?}"
        );
        let re = Regex::new(
            pattern.as_bytes(),
            &CompileOptions::with_options(AUTO_CALLOUT | options),
        )
        .unwrap();
        let code = Code::raw_for_tests(re);
        // SAFETY: a live code object, match data and context until freed
        // below; `seen` outlives every call that calls back.
        unsafe {
            assert_eq!(pcre2_jit_compile_8(code, JIT_COMPLETE), 0);
            for (name, f) in [
                ("pcre2_match", pcre2_match_8 as MatchFn),
                ("pcre2_dfa_match", dfa as MatchFn),
                ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
            ] {
                let mut seen: Vec<(usize, usize)> = Vec::new();
                let mc = pcre2_match_context_create_8(ptr::null_mut());
                assert_eq!(
                    pcre2_set_callout_8(
                        mc,
                        Some(CalloutPtr(record_item)),
                        ptr::from_mut(&mut seen).cast()
                    ),
                    0
                );
                let md = pcre2_match_data_create_8(10, ptr::null_mut());
                f(code, subject.as_ptr(), subject.len(), 0, 0, md, mc);
                pcre2_match_data_free_8(md);
                pcre2_match_context_free_8(mc);
                assert!(!seen.is_empty(), "{name} {pattern:?}");
                assert!(
                    seen.iter().all(|&(p, n)| p + n <= len),
                    "{name} {pattern:?} {seen:?}"
                );
                // Each is a point the enumeration gives, and the
                // backtracking matchers end at the last.
                assert!(
                    seen.iter().all(|s| points.contains(s)),
                    "{name} {pattern:?} {seen:?} {points:?}"
                );
                if name != "pcre2_dfa_match" {
                    assert_eq!(seen.last(), points.last(), "{name} {pattern:?}");
                }
            }
            pcre2_code_free_8(code);
        }
    }
}

/// Returns the `c_int` the data points to.
unsafe extern "C-unwind" fn return_code(_block: *mut c_void, data: *mut c_void) -> c_int {
    // SAFETY: the test passes a live `c_int`.
    unsafe { *data.cast::<c_int>() }
}

/// #1751: a callout's `PCRE2_ERROR_PARTIAL` ends the search as libpcre2
/// 10.49's interpreter ends it, through `pcre2_match` and, after
/// `pcre2_jit_compile`, `pcre2_jit_match` (whose callout programs the VM
/// runs; ABI-008: the interpreter's answer, where libpcre2's JIT gives
/// -2 with pair 0 unset or garbage): the soft partial match recorded
/// before it, else `PCRE2_ERROR_NOMATCH`. Every other negative code is
/// returned as it is. Each row is libpcre2's `pcre2_match`.
#[cfg(not(miri))]
#[test]
fn callout_partial_ends_the_search_through_the_c_api() {
    use crate::code::pcre2_code_free_8;
    use crate::context::{
        MatchContext, pcre2_match_context_create_8, pcre2_match_context_free_8, pcre2_set_callout_8,
    };
    use crate::jit::{
        JIT_COMPLETE, JIT_PARTIAL_HARD, JIT_PARTIAL_SOFT, pcre2_jit_compile_8, pcre2_jit_match_8,
    };
    use crate::matching::{
        MatchData, pcre2_get_ovector_pointer_8, pcre2_match_8, pcre2_match_data_create_8,
        pcre2_match_data_free_8,
    };
    use cg_pcre2::options::{PARTIAL_HARD, PARTIAL_SOFT};
    type MatchFn = unsafe extern "C" fn(
        *const Code,
        *const u8,
        usize,
        usize,
        u32,
        *mut MatchData,
        *mut MatchContext,
    ) -> c_int;
    /// Pattern, subject, match options, the callout's return, and
    /// libpcre2's return code and pair 0.
    type Row = (&'static str, &'static str, u32, c_int, c_int, [usize; 2]);
    let none = PCRE2_UNSET;
    let rows: &[Row] = &[
        ("a(?C1)b", "xabc", 0, -2, codes::ERROR_NOMATCH, [none, none]),
        (
            "a(?C1)b",
            "xabc",
            PARTIAL_HARD,
            -2,
            codes::ERROR_NOMATCH,
            [none, none],
        ),
        (
            "a(?C1)b|c",
            "abc",
            0,
            -2,
            codes::ERROR_NOMATCH,
            [none, none],
        ),
        ("(?C1)a", "ba", 0, -2, codes::ERROR_NOMATCH, [none, none]),
        (
            "a.*X|b(?C1)",
            "abc",
            PARTIAL_SOFT,
            -2,
            codes::ERROR_PARTIAL,
            [0, 3],
        ),
        (
            "a.*X|b(?C1)c",
            "abcd",
            PARTIAL_SOFT,
            -2,
            codes::ERROR_PARTIAL,
            [0, 4],
        ),
        ("a(?C1)b", "ab", 0, -2, codes::ERROR_NOMATCH, [none, none]),
        ("a(?C1)b|c", "abc", 0, -3, -3, [none, none]),
        ("a(?C1)b|c", "abc", 0, -1, -1, [none, none]),
    ];
    for &(pattern, subject, mopts, ret, want_rc, want_ov) in rows {
        let re = Regex::new(pattern.as_bytes(), &CompileOptions::default()).unwrap();
        let code = Code::raw_for_tests(re);
        let mut data: c_int = ret;
        // SAFETY: a live code object, match data and context until freed
        // below; `data` outlives every call that calls back.
        unsafe {
            let modes = JIT_COMPLETE | JIT_PARTIAL_SOFT | JIT_PARTIAL_HARD;
            assert_eq!(pcre2_jit_compile_8(code, modes), 0);
            let mc = pcre2_match_context_create_8(ptr::null_mut());
            assert_eq!(
                pcre2_set_callout_8(
                    mc,
                    Some(CalloutPtr(return_code)),
                    ptr::from_mut(&mut data).cast()
                ),
                0
            );
            for (name, f) in [
                ("pcre2_match", pcre2_match_8 as MatchFn),
                ("pcre2_jit_match", pcre2_jit_match_8 as MatchFn),
            ] {
                let md = pcre2_match_data_create_8(2, ptr::null_mut());
                let ovp = pcre2_get_ovector_pointer_8(md);
                ovp.write(none);
                ovp.add(1).write(none);
                let rc = f(code, subject.as_ptr(), subject.len(), 0, mopts, md, mc);
                let ov = [ovp.read(), ovp.add(1).read()];
                pcre2_match_data_free_8(md);
                assert_eq!(
                    (rc, ov),
                    (want_rc, want_ov),
                    "{name} {pattern:?} on {subject:?} {mopts:#x}, callout {ret}"
                );
            }
            pcre2_match_context_free_8(mc);
            pcre2_code_free_8(code);
        }
    }
}
