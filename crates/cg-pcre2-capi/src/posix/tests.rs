use super::*;

// offset_text prints the offset as format! does, at the edges of
// each digit count and of i32.
#[test]
fn offset_text_is_format() {
    let mut values = vec![i32::MIN, i32::MIN + 1, i32::MAX, 0];
    let mut p: i32 = 1;
    loop {
        values.extend([p - 1, p, p + 1, -p + 1, -p, -p - 1]);
        match p.checked_mul(10) {
            Some(next) => p = next,
            None => break,
        }
    }
    for low in values {
        assert_eq!(
            offset_text(low),
            format!(" at offset {low}").into_bytes(),
            "{low}"
        );
    }
}

fn zeroed() -> RegexT {
    RegexT {
        re_pcre2_code: ptr::null_mut(),
        re_match_data: ptr::null_mut(),
        re_endp: ptr::null(),
        re_nsub: 0,
        re_erroffset: 0,
        re_cflags: 0,
    }
}

fn comp(pattern: &CStr, cflags: c_int) -> (c_int, RegexT) {
    let mut re = zeroed();
    // SAFETY: a valid regex_t and a NUL-terminated pattern.
    let rc = unsafe { pcre2_regcomp(&raw mut re, pattern.as_ptr(), cflags) };
    (rc, re)
}

fn exec(re: &RegexT, subject: &CStr, pmatch: &mut [RegmatchT], eflags: c_int) -> c_int {
    // SAFETY: a compiled regex_t, a NUL-terminated subject and a
    // pmatch of the length passed.
    unsafe {
        pcre2_regexec(
            re,
            subject.as_ptr(),
            pmatch.len(),
            pmatch.as_mut_ptr(),
            eflags,
        )
    }
}

fn free(re: &mut RegexT) {
    // SAFETY: a regex_t from comp().
    unsafe { pcre2_regfree(re) };
}

fn error_text(code: c_int, re: Option<&RegexT>, size: usize) -> (usize, Vec<u8>) {
    let mut buf = vec![0xffu8; size];
    let preg = re.map_or(ptr::null(), ptr::from_ref);
    // SAFETY: `buf` has `size` bytes.
    let n = unsafe { pcre2_regerror(code, preg, buf.as_mut_ptr().cast(), size) };
    (n, buf)
}

const UNSET: RegmatchT = RegmatchT {
    rm_so: -7,
    rm_eo: -7,
};

#[test]
fn compiles_and_matches() {
    let (rc, mut re) = comp(c"a(b)?(c)", REG_ICASE);
    assert_eq!(rc, 0);
    assert_eq!(re.re_nsub, 2);
    assert_eq!(re.re_erroffset, usize::MAX);
    let mut m = [UNSET; 4];
    assert_eq!(exec(&re, c"xxAC", &mut m, 0), 0);
    let got: Vec<_> = m.iter().map(|r| (r.rm_so, r.rm_eo)).collect();
    assert_eq!(got, [(2, 4), (-1, -1), (3, 4), (-1, -1)]);
    assert_eq!(exec(&re, c"xyz", &mut m, 0), REG_NOMATCH);
    free(&mut re);
}

#[test]
fn startend_offsets_stay_relative_to_string() {
    let (_, mut re) = comp(c"b+", 0);
    let mut m = [RegmatchT { rm_so: 2, rm_eo: 5 }];
    assert_eq!(exec(&re, c"bbbbbbbb", &mut m, REG_STARTEND), 0);
    assert_eq!((m[0].rm_so, m[0].rm_eo), (2, 5));
    free(&mut re);
}

// Negative: reversed or negative REG_STARTEND bounds are refused.
#[test]
fn startend_bad_bounds_refused() {
    let (_, mut re) = comp(c"b", 0);
    for (so, eo) in [(3, 2), (-1, 2), (-5, -1)] {
        let mut m = [RegmatchT {
            rm_so: so,
            rm_eo: eo,
        }];
        assert_eq!(exec(&re, c"bbbb", &mut m, REG_STARTEND), REG_INVARG);
        assert_eq!((m[0].rm_so, m[0].rm_eo), (so, eo), "nothing written");
    }
    free(&mut re);
}

// Negative: compile errors map to upstream's REG_* codes and keep the
// offset; regerror appends it.
#[test]
fn compile_errors() {
    for (pattern, want, offset) in [
        (c"a(b", REG_EPAREN, 3),
        (c"a)", REG_EPAREN, 2),
        (c"[a", REG_EBRACK, 2),
        (c"*", REG_BADRPT, 1),
        (c"a\\", REG_EESCAPE, 2),
        (c"[z-a]", REG_ERANGE, 4),
        (c"a{2,1}", REG_BADBR, 5),
        (c"\\2(a)", REG_ESUBREG, 2),
        (c"[[:nope:]]", REG_ECTYPE, 9),
    ] {
        let (rc, re) = comp(pattern, 0);
        assert_eq!(rc, want, "{pattern:?}");
        assert!(re.re_pcre2_code.is_null() && re.re_match_data.is_null());
        assert_eq!(re.re_erroffset, offset, "{pattern:?}");
    }
    let (_, re) = comp(c"a(b", 0);
    let (n, buf) = error_text(REG_EPAREN, Some(&re), 64);
    assert_eq!(&buf[..n], b"unbalanced () at offset 3\0");
}

// Negative: invalid UTF under REG_UTF is refused (a negative code).
#[test]
fn invalid_utf_refused() {
    let (rc, re) = comp(c"\xff", REG_UTF);
    assert_eq!(rc, REG_BADPAT);
    assert_eq!(re.re_erroffset, 0);
    let (rc, mut re) = comp(c"a", REG_UTF);
    assert_eq!(rc, 0);
    let mut m = [UNSET];
    assert_eq!(exec(&re, c"\xffa", &mut m, 0), REG_INVARG);
    free(&mut re);
}

#[test]
fn regerror_texts_and_truncation() {
    for (code, text) in PSTRING.iter().enumerate().skip(1) {
        let (n, buf) = error_text(c_int::try_from(code).unwrap(), None, 64);
        assert_eq!(n, text.len() + 1);
        assert_eq!(&buf[..n - 1], text.as_bytes());
        assert_eq!(buf[n - 1], 0);
    }
    for code in [0, -1, 18, c_int::MAX] {
        let (n, buf) = error_text(code, None, 64);
        assert_eq!(&buf[..n], b"unknown error code\0");
    }
    // Truncated, terminated, and the full length still returned.
    let (n, buf) = error_text(REG_NOMATCH, None, 4);
    assert_eq!((n, buf.as_slice()), (13, &b"mat\0"[..]));
    let (n, buf) = error_text(REG_NOMATCH, None, 1);
    assert_eq!((n, buf.as_slice()), (13, &b"\0"[..]));
    // Zero size or NULL buffer: nothing written.
    let (n, _) = error_text(REG_NOMATCH, None, 0);
    assert_eq!(n, 13);
    // SAFETY: a NULL buffer is a zero-size one.
    let n = unsafe { pcre2_regerror(REG_NOMATCH, ptr::null(), ptr::null_mut(), 99) };
    assert_eq!(n, 13);
}

// Negative: freed, zeroed and NULL regex_t fail cleanly.
#[test]
fn freed_and_zeroed_regex() {
    let (_, mut re) = comp(c"a", 0);
    free(&mut re);
    assert!(re.re_pcre2_code.is_null() && re.re_match_data.is_null());
    let mut m = [UNSET];
    assert_eq!(exec(&re, c"a", &mut m, 0), REG_INVARG);
    free(&mut re);
    assert_eq!(exec(&zeroed(), c"a", &mut m, 0), REG_INVARG);
    // SAFETY: NULL preg is refused before any access.
    unsafe {
        assert_eq!(pcre2_regcomp(ptr::null_mut(), c"a".as_ptr(), 0), REG_INVARG);
        assert_eq!(
            pcre2_regexec(ptr::null(), c"a".as_ptr(), 0, ptr::null_mut(), 0),
            REG_INVARG
        );
        pcre2_regfree(ptr::null_mut());
    }
    let (rc, mut re) = comp(c"a", 0);
    assert_eq!(rc, 0);
    // SAFETY: NULL string is refused.
    let rc = unsafe { pcre2_regexec(&re, ptr::null(), 0, ptr::null_mut(), 0) };
    assert_eq!(rc, REG_INVARG);
    free(&mut re);
}

// Negative: a panic inside each body stops at the boundary.
#[test]
fn panics_do_not_unwind() {
    let mut re = zeroed();
    let mut buf = [0u8; 8];
    FORCE_PANIC.with(|f| f.set(true));
    // SAFETY: valid arguments; the hook panics before any use.
    let rc = unsafe { pcre2_regcomp(&raw mut re, c"a".as_ptr(), 0) };
    assert_eq!(rc, REG_ASSERT);
    FORCE_PANIC.with(|f| f.set(true));
    assert_eq!(exec(&re, c"a", &mut [UNSET], 0), REG_ASSERT);
    FORCE_PANIC.with(|f| f.set(true));
    // SAFETY: an 8-byte buffer.
    let n = unsafe { pcre2_regerror(1, ptr::null(), buf.as_mut_ptr().cast(), 8) };
    assert_eq!(n, 0);
    FORCE_PANIC.with(|f| f.set(true));
    free(&mut re);
    assert!(!FORCE_PANIC.with(core::cell::Cell::get));
}

#[test]
fn error_tables() {
    assert_eq!(compile_error(-3), REG_BADPAT);
    assert_eq!(compile_error(99), REG_BADPAT);
    assert_eq!(compile_error(100), 0);
    assert_eq!(compile_error(116), REG_INVARG);
    assert_eq!(compile_error(123), REG_ASSERT);
    assert_eq!(compile_error(124), REG_BADPAT);
    assert_eq!(compile_error(130), REG_ECTYPE);
    assert_eq!(compile_error(202), REG_EESCAPE);
    assert_eq!(compile_error(c_int::MIN), REG_BADPAT);
    assert_eq!(match_error(codes::ERROR_UTF8_ERR1), REG_INVARG);
    assert_eq!(match_error(codes::ERROR_UTF8_ERR21), REG_INVARG);
    assert_eq!(match_error(codes::ERROR_HEAPLIMIT), REG_ESPACE);
    assert_eq!(match_error(codes::ERROR_INTERNAL), REG_ASSERT);
}

// POSIX `regcomp` asks `pcre2_pattern_info` for the capture count; that key
// leaves a fast-tier pattern on the fast tier (only the study's keys tier
// it up).
#[test]
fn regcomp_leaves_the_pattern_on_the_fast_tier() {
    let (rc, mut re) = comp(c"(a)(?#posix fast tier)(b)", 0);
    assert_eq!(rc, 0, "regcomp");
    assert_eq!(re.re_nsub, 2, "re_nsub");
    // SAFETY: `re_pcre2_code` is the live code object regcomp made.
    let regex = std::sync::Arc::clone(
        unsafe { crate::code::resolve(re.re_pcre2_code.cast::<crate::code::Code<u8>>()) }
            .unwrap()
            .regex(),
    );
    assert!(
        regex.fast_tier(),
        "fast tier: got = full compile, wanted = fast tier"
    );
    assert!(
        regex.before_tier_up(),
        "after regcomp: got = tiered up, wanted = fast tier"
    );
    free(&mut re);
}
