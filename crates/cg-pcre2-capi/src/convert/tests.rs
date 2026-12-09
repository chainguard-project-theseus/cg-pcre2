use super::*;
use crate::context::{pcre2_general_context_create_8, pcre2_general_context_free_8};
use crate::object::tests::{Counts, counting_free, counting_malloc};
use crate::object::{DEAD_MAGIC, FreePtr, MallocPtr};
use crate::substring::HEADER;

// PCRE2_CONVERT_* (pcre2.h).
const CONVERT_UTF: u32 = 0x1;
const CONVERT_POSIX_BASIC: u32 = 0x4;
const CONVERT_POSIX_EXTENDED: u32 = 0x8;
const CONVERT_GLOB: u32 = 0x10;

fn fields(cx: *mut ConvertContext) -> (u32, u32) {
    // SAFETY: the tests pass a live convert context.
    let cx = unsafe { object::get(cx.cast_const()) }.unwrap();
    (cx.glob_separator, cx.glob_escape)
}

#[test]
fn contexts_create_copy_free_and_set() {
    // SAFETY: every context is live until freed below.
    unsafe {
        let cx = pcre2_convert_context_create_8(ptr::null_mut());
        assert!(!cx.is_null());
        assert_eq!(fields(cx), (u32::from(b'/'), u32::from(b'\\')));
        assert_eq!(pcre2_set_glob_separator_8(cx, u32::from(b'.')), 0);
        assert_eq!(pcre2_set_glob_escape_8(cx, u32::from(b'`')), 0);
        assert_eq!(fields(cx), (u32::from(b'.'), u32::from(b'`')));
        assert_eq!(pcre2_set_glob_escape_8(cx, 0), 0);
        assert_eq!(fields(cx).1, 0);
        let copy = pcre2_convert_context_copy_8(cx);
        assert!(!copy.is_null() && copy != cx);
        assert_eq!(fields(copy), (u32::from(b'.'), 0));
        pcre2_convert_context_free_8(cx);
        assert_eq!(fields(copy), (u32::from(b'.'), 0));
        pcre2_convert_context_free_8(copy);
        pcre2_convert_context_free_8(ptr::null_mut());
    }
}

#[test]
fn contexts_use_the_general_contexts_allocator() {
    let counts = Counts::default();
    let data = counts.data();
    // SAFETY: the counting allocator is valid for `counts`, which
    // outlives every object made from it; each is freed once.
    unsafe {
        let gc = pcre2_general_context_create_8(
            Some(MallocPtr(counting_malloc)),
            Some(FreePtr(counting_free)),
            data,
        );
        let cx = pcre2_convert_context_create_8(gc);
        let copy = pcre2_convert_context_copy_8(cx);
        assert!(!cx.is_null() && !copy.is_null());
        pcre2_convert_context_free_8(copy);
        pcre2_convert_context_free_8(cx);
        pcre2_general_context_free_8(gc);
    }
    assert_eq!((counts.mallocs.get(), counts.frees.get()), (3, 3));
}

// Negative: values upstream refuses are BADDATA and change nothing.
#[test]
fn setters_refuse_bad_values() {
    // SAFETY: the context is live until freed below.
    unsafe {
        let cx = pcre2_convert_context_create_8(ptr::null_mut());
        for sep in [0, u32::from(b'a'), u32::from(b':'), 0x2f + 0x100, u32::MAX] {
            assert_eq!(pcre2_set_glob_separator_8(cx, sep), codes::ERROR_BADDATA);
        }
        for esc in [
            u32::from(b'a'),
            u32::from(b'0'),
            u32::from(b' '),
            0x7f,
            0xa1,
            0x5c + 0x100,
            u32::MAX,
        ] {
            assert_eq!(pcre2_set_glob_escape_8(cx, esc), codes::ERROR_BADDATA);
        }
        assert_eq!(fields(cx), (u32::from(b'/'), u32::from(b'\\')));
        pcre2_convert_context_free_8(cx);
    }
}

// Negative: NULL and foreign contexts are refused by the setters and
// by copy; free ignores them; a foreign general context makes create
// fail.
#[test]
fn contexts_refuse_bad_pointers() {
    let mut dead = ConvertContext::new(Memctl::DEFAULT);
    dead.magic = DEAD_MAGIC;
    let dead = &raw mut dead;
    let null: *mut ConvertContext = ptr::null_mut();
    // SAFETY: every pointer is NULL or a live object with a wrong magic
    // word, which nothing reads beyond the magic or frees.
    unsafe {
        for (cx, rc) in [(null, codes::ERROR_NULL), (dead, codes::ERROR_BADMAGIC)] {
            assert_eq!(pcre2_set_glob_separator_8(cx, u32::from(b'/')), rc);
            assert_eq!(pcre2_set_glob_escape_8(cx, 0), rc);
            assert!(pcre2_convert_context_copy_8(cx).is_null());
            pcre2_convert_context_free_8(cx);
        }
        let foreign_gc = dead.cast::<GeneralContext>();
        assert!(pcre2_convert_context_create_8(foreign_gc).is_null());
    }
}

/// Calls `pcre2_pattern_convert_8` with `*buffer` = `out` and
/// `*blength` = `blength`; returns the code, `*blength` and `*buffer`.
fn convert_with(
    pattern: *const u8,
    length: usize,
    options: u32,
    out: *mut u8,
    blength: usize,
    cx: *mut ConvertContext,
) -> (c_int, usize, *mut u8) {
    let mut out = out;
    let mut blength = blength;
    // SAFETY: valid out-parameters; `out` is NULL or has `blength`
    // writable bytes; the pattern has `length` bytes.
    let rc = unsafe {
        pcre2_pattern_convert_8(pattern, length, options, &raw mut out, &raw mut blength, cx)
    };
    (rc, blength, out)
}

fn convert(pattern: *const u8, length: usize, options: u32) -> (c_int, usize, *mut u8) {
    let (rc, len, out) = convert_with(
        pattern,
        length,
        options,
        ptr::null_mut(),
        77,
        ptr::null_mut(),
    );
    if !out.is_null() {
        // SAFETY: an allocated converted pattern, freed once.
        unsafe { pcre2_converted_pattern_free_8(out) };
    }
    (rc, len, out)
}

#[test]
fn three_output_modes() {
    let p = b"a.b";
    let want = b"(*NUL)a.b\0";
    // Length query.
    let mut len = 77;
    // SAFETY: valid pattern and blength; NULL buffer.
    let rc = unsafe {
        pcre2_pattern_convert_8(
            p.as_ptr(),
            3,
            CONVERT_POSIX_EXTENDED,
            ptr::null_mut(),
            &raw mut len,
            ptr::null_mut(),
        )
    };
    assert_eq!((rc, len), (0, 9));
    // Caller buffer, exactly long enough.
    let mut buf = [0xaa_u8; 11];
    let (rc, len, out) = convert_with(
        p.as_ptr(),
        3,
        CONVERT_POSIX_EXTENDED,
        buf.as_mut_ptr(),
        10,
        ptr::null_mut(),
    );
    assert_eq!((rc, len, out), (0, 9, buf.as_mut_ptr()));
    assert_eq!(&buf[..10], want);
    assert_eq!(buf[10], 0xaa);
    // Allocated, zero-terminated input.
    let (rc, len, out) = convert_with(
        c"a.b".as_ptr().cast(),
        crate::PCRE2_UNSET,
        CONVERT_POSIX_BASIC,
        ptr::null_mut(),
        0,
        ptr::null_mut(),
    );
    assert_eq!((rc, len), (0, 9));
    // SAFETY: the library allocated len + 1 bytes at `out`.
    assert_eq!(unsafe { core::slice::from_raw_parts(out, 10) }, want);
    // SAFETY: freed once.
    unsafe { pcre2_converted_pattern_free_8(out) };
}

#[test]
fn allocation_uses_the_contexts_allocator() {
    let counts = Counts::default();
    let data = counts.data();
    // SAFETY: the counting allocator is valid for `counts`, which
    // outlives every block made from it; each is freed once.
    unsafe {
        let gc = pcre2_general_context_create_8(
            Some(MallocPtr(counting_malloc)),
            Some(FreePtr(counting_free)),
            data,
        );
        let cx = pcre2_convert_context_create_8(gc);
        let (rc, _, out) = convert_with(
            b"ab".as_ptr(),
            2,
            CONVERT_POSIX_BASIC,
            ptr::null_mut(),
            0,
            cx,
        );
        assert_eq!(rc, 0);
        assert!(!out.is_null());
        pcre2_converted_pattern_free_8(out);
        pcre2_convert_context_free_8(cx);
        pcre2_general_context_free_8(gc);
    }
    assert_eq!((counts.mallocs.get(), counts.frees.get()), (3, 3));
    // Negative: an allocator failure is NOMEMORY at offset 0, with
    // `*buffer` left NULL.
    let counts = Counts::default();
    let data = counts.data();
    // SAFETY: as above.
    unsafe {
        let gc = pcre2_general_context_create_8(
            Some(MallocPtr(counting_malloc)),
            Some(FreePtr(counting_free)),
            data,
        );
        let cx = pcre2_convert_context_create_8(gc);
        (*data.cast::<Counts>()).fail.set(true);
        let r = convert_with(
            b"ab".as_ptr(),
            2,
            CONVERT_POSIX_BASIC,
            ptr::null_mut(),
            5,
            cx,
        );
        assert_eq!(r, (codes::ERROR_NOMEMORY, 0, ptr::null_mut()));
        (*data.cast::<Counts>()).fail.set(false);
        pcre2_convert_context_free_8(cx);
        pcre2_general_context_free_8(gc);
    }
}

// Negative: a short caller buffer is NOMEMORY with the pattern's end
// as the offset, and nothing is written past `*blength`.
#[test]
fn short_buffer_writes_nothing_past_blength() {
    for blength in 0..10 {
        let mut buf = [0xaa_u8; 12];
        let (rc, len, _) = convert_with(
            b"a.b".as_ptr(),
            3,
            CONVERT_POSIX_EXTENDED,
            buf.as_mut_ptr(),
            blength,
            ptr::null_mut(),
        );
        assert_eq!((rc, len), (codes::ERROR_NOMEMORY, 3), "blength {blength}");
        assert!(
            buf[blength..].iter().all(|&b| b == 0xaa),
            "blength {blength}"
        );
    }
}

// Negative: invalid UTF with PCRE2_CONVERT_UTF is upstream's code and
// offset, before anything is written.
#[test]
fn invalid_utf() {
    let mut buf = [0xaa_u8; 16];
    let (rc, len, _) = convert_with(
        b"ab\xc3".as_ptr(),
        3,
        CONVERT_POSIX_BASIC | CONVERT_UTF,
        buf.as_mut_ptr(),
        16,
        ptr::null_mut(),
    );
    assert_eq!((rc, len), (codes::ERROR_UTF8_ERR1, 2));
    assert!(buf.iter().all(|&b| b == 0xaa));
}

// Negative: no type, two types or an unknown bit are BADOPTION at
// offset 0.
#[test]
fn bad_options() {
    let p = b"*.c".as_ptr();
    for options in [
        CONVERT_GLOB | CONVERT_POSIX_EXTENDED,
        CONVERT_POSIX_BASIC | CONVERT_POSIX_EXTENDED,
        0,
        CONVERT_POSIX_BASIC | 0x100,
        u32::MAX,
    ] {
        let (rc, blength, out) = convert(p, 3, options);
        assert_eq!((rc, blength), (codes::ERROR_BADOPTION, 0), "{options:#x}");
        assert!(out.is_null(), "no buffer is allocated");
    }
    // NULL with length 0 is the empty pattern.
    assert_eq!(convert(ptr::null(), 0, CONVERT_POSIX_BASIC).0, 0);
}

// Negative: upstream's NULL rules, a foreign context, and a length no
// buffer can have.
#[test]
fn pattern_convert_refuses_bad_arguments() {
    let (rc, blength, _) = convert(ptr::null(), 3, CONVERT_POSIX_BASIC);
    assert_eq!((rc, blength), (codes::ERROR_NULL, 0));
    assert_eq!(
        convert(ptr::null(), crate::PCRE2_UNSET, CONVERT_POSIX_BASIC).0,
        codes::ERROR_NULL
    );
    // SAFETY: a NULL blength is checked before anything is read.
    let rc = unsafe {
        pcre2_pattern_convert_8(
            b"a".as_ptr(),
            1,
            CONVERT_POSIX_BASIC,
            ptr::null_mut(),
            ptr::null_mut(),
            ptr::null_mut(),
        )
    };
    assert_eq!(rc, codes::ERROR_NULL);
    // The length is refused before the one-byte pattern is read.
    let (rc, blength, _) = convert(b"a".as_ptr(), usize::MAX - 1, CONVERT_POSIX_BASIC);
    assert_eq!((rc, blength), (codes::ERROR_PATTERN_STRING_TOO_LONG, 0));
    let mut dead = ConvertContext::new(Memctl::DEFAULT);
    dead.magic = DEAD_MAGIC;
    let r = convert_with(
        b"a".as_ptr(),
        1,
        CONVERT_POSIX_BASIC,
        ptr::null_mut(),
        0,
        &raw mut dead,
    );
    assert_eq!(r, (codes::ERROR_BADMAGIC, 0, ptr::null_mut()));
}

// Negative: free ignores NULL and blocks that are not converted
// patterns.
#[test]
fn free_ignores_foreign_pointers() {
    // SAFETY: NULL is ignored.
    unsafe { pcre2_converted_pattern_free_8(ptr::null_mut()) };
    let mut foreign = [0_u8; 64];
    // SAFETY: the 32 bytes before the pointer are readable and lack the
    // magic word, so nothing is freed.
    unsafe { pcre2_converted_pattern_free_8(foreign.as_mut_ptr().add(HEADER)) };
    assert!(foreign.iter().all(|&b| b == 0));
}
