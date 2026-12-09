use super::*;
use crate::code::{pcre2_code_free_8, pcre2_compile_8};
use crate::context::{pcre2_general_context_create_8, pcre2_general_context_free_8};
use crate::matching::{
    pcre2_get_ovector_pointer_8, pcre2_match_8, pcre2_match_data_create_8,
    pcre2_match_data_create_from_pattern_8, pcre2_match_data_free_8,
};
use crate::object::tests::{Counts, counting_free, counting_malloc};
use crate::object::{FreePtr, MallocPtr};
use cg_pcre2::options::COPY_MATCHED_SUBJECT;

fn compile(pat: &[u8]) -> *mut Code {
    let (mut err, mut off) = (0, 0);
    // SAFETY: `pat` is `pat.len()` bytes; the out-parameters are valid.
    let code = unsafe {
        pcre2_compile_8(
            pat.as_ptr(),
            pat.len(),
            0,
            &raw mut err,
            &raw mut off,
            ptr::null_mut(),
        )
    };
    assert!(!code.is_null(), "compile {pat:?}: error {err} at {off}");
    code
}

/// Compiles `pat`, matches `subject` with a match data block of
/// `pairs` pairs (0: from the pattern) and returns both with the
/// match's return code.
fn matched(
    pat: &[u8],
    subject: &[u8],
    pairs: u32,
    opts: u32,
) -> (*mut Code, *mut MatchData, c_int) {
    let code = compile(pat);
    // SAFETY: live code; NULL general context.
    let md = unsafe {
        if pairs == 0 {
            pcre2_match_data_create_from_pattern_8(code, ptr::null_mut())
        } else {
            pcre2_match_data_create_8(pairs, ptr::null_mut())
        }
    };
    // SAFETY: live objects; `subject` is `subject.len()` bytes.
    let rc = unsafe {
        pcre2_match_8(
            code,
            subject.as_ptr(),
            subject.len(),
            0,
            opts,
            md,
            ptr::null_mut(),
        )
    };
    (code, md, rc)
}

fn done(code: *mut Code, md: *mut MatchData) {
    // SAFETY: both are live and not used again.
    unsafe {
        pcre2_match_data_free_8(md);
        pcre2_code_free_8(code);
    }
}

fn length(md: *mut MatchData, n: u32) -> Result<usize, c_int> {
    let mut len = 0xdead;
    // SAFETY: live match data, valid out-parameter.
    match unsafe { pcre2_substring_length_bynumber_8(md, n, &raw mut len) } {
        0 => Ok(len),
        rc => {
            assert_eq!(len, 0xdead, "an error must not write");
            Err(rc)
        }
    }
}

fn get(md: *mut MatchData, n: u32) -> Result<Vec<u8>, c_int> {
    let mut s: *mut u8 = ptr::null_mut();
    let mut len = 0xdead;
    // SAFETY: live match data, valid out-parameters; the block is
    // read for len + 1 bytes and freed.
    unsafe {
        let rc = pcre2_substring_get_bynumber_8(md, n, &raw mut s, &raw mut len);
        if rc != 0 {
            assert!(s.is_null() && len == 0xdead);
            return Err(rc);
        }
        let v = core::slice::from_raw_parts(s, len + 1).to_vec();
        pcre2_substring_free_8(s);
        assert_eq!(v.last(), Some(&0));
        Ok(v[..len].to_vec())
    }
}

#[test]
fn by_number() {
    let (code, md, rc) = matched(b"(x)(y)?(z)", b"-xz-", 0, 0);
    assert_eq!(rc, 4);
    assert_eq!(length(md, 0), Ok(2));
    assert_eq!(length(md, 1), Ok(1));
    assert_eq!(length(md, 2), Err(codes::ERROR_UNSET));
    assert_eq!(length(md, 3), Ok(1));
    assert_eq!(length(md, 4), Err(codes::ERROR_NOSUBSTRING));
    assert_eq!(length(md, u32::MAX), Err(codes::ERROR_NOSUBSTRING));
    assert_eq!(get(md, 0).as_deref(), Ok(&b"xz"[..]));
    assert_eq!(get(md, 3).as_deref(), Ok(&b"z"[..]));
    assert_eq!(get(md, 2), Err(codes::ERROR_UNSET));
    // SAFETY: NULL sizeptr is allowed for the length functions.
    let rc = unsafe { pcre2_substring_length_bynumber_8(md, 1, ptr::null_mut()) };
    assert_eq!(rc, 0);
    done(code, md);

    // An ovector too small for the group: UNAVAILABLE, after the
    // pattern's own group count.
    let (code, md, rc) = matched(b"(x)(y)", b"xy", 2, 0);
    assert_eq!(rc, 0);
    assert_eq!(get(md, 1).as_deref(), Ok(&b"x"[..]));
    assert_eq!(length(md, 2), Err(codes::ERROR_UNAVAILABLE));
    assert_eq!(length(md, 3), Err(codes::ERROR_NOSUBSTRING));
    done(code, md);
}

#[test]
fn failed_matches() {
    let code = compile(b"(a)");
    // SAFETY: live objects.
    let md = unsafe { pcre2_match_data_create_8(4, ptr::null_mut()) };
    // No match call yet: no pattern, so no substring.
    assert_eq!(length(md, 0), Err(codes::ERROR_NOSUBSTRING));
    assert_eq!(get(md, 0), Err(codes::ERROR_NOSUBSTRING));
    // SAFETY: live objects.
    let rc = unsafe { pcre2_match_8(code, b"b".as_ptr(), 1, 0, 0, md, ptr::null_mut()) };
    assert_eq!(rc, codes::ERROR_NOMATCH);
    assert_eq!(length(md, 0), Err(codes::ERROR_NOMATCH));
    assert_eq!(get(md, 1), Err(codes::ERROR_NOMATCH));
    let mut list: *mut *mut u8 = ptr::null_mut();
    // SAFETY: live match data, valid out-parameter.
    let rc = unsafe { pcre2_substring_list_get_8(md, &raw mut list, ptr::null_mut()) };
    assert_eq!(rc, codes::ERROR_NOMATCH);
    assert!(list.is_null());
    done(code, md);
}

#[test]
fn copy_bounds() {
    let (code, md, _) = matched(b"b(c+)", b"abccd", 0, 0);
    let mut buf = [0xffu8; 8];
    // Exactly fits: "ccc" is 2 bytes plus the NUL.
    let mut len = 3;
    // SAFETY: `buf` has at least `len` bytes.
    let rc = unsafe { pcre2_substring_copy_bynumber_8(md, 1, buf.as_mut_ptr(), &raw mut len) };
    assert_eq!((rc, len), (0, 2));
    assert_eq!(&buf[..4], b"cc\0\xff");
    // Negative: one byte short writes nothing.
    let mut buf = [0xffu8; 8];
    let mut len = 2;
    // SAFETY: as above.
    let rc = unsafe { pcre2_substring_copy_bynumber_8(md, 1, buf.as_mut_ptr(), &raw mut len) };
    assert_eq!((rc, len), (codes::ERROR_NOMEMORY, 2));
    assert_eq!(buf, [0xff; 8]);
    let mut len = 0;
    // SAFETY: zero capacity, NULL buffer is never written.
    let rc = unsafe { pcre2_substring_copy_bynumber_8(md, 1, ptr::null_mut(), &raw mut len) };
    assert_eq!(rc, codes::ERROR_NOMEMORY);
    // Negative: NULL bufflen, NULL buffer with a capacity.
    // SAFETY: NULL pointers are refused before use.
    unsafe {
        assert_eq!(
            pcre2_substring_copy_bynumber_8(md, 1, buf.as_mut_ptr(), ptr::null_mut()),
            codes::ERROR_NULL
        );
        let mut len = 8;
        assert_eq!(
            pcre2_substring_copy_bynumber_8(md, 1, ptr::null_mut(), &raw mut len),
            codes::ERROR_NULL
        );
    }
    done(code, md);
}

#[test]
fn by_name_and_dupnames() {
    let (code, md, rc) = matched(b"(?J)(?<n>a)|(?<n>b)(?<m>c)?", b"b", 0, 0);
    assert_eq!(rc, 3);
    let name = c"n".as_ptr().cast::<u8>();
    let mut len = 0;
    let mut buf = [0xffu8; 4];
    let mut s: *mut u8 = ptr::null_mut();
    // SAFETY: live objects and valid out-parameters.
    unsafe {
        // The first set group with the name: group 2.
        assert_eq!(pcre2_substring_length_byname_8(md, name, &raw mut len), 0);
        assert_eq!(len, 1);
        let mut cap = 4;
        assert_eq!(
            pcre2_substring_copy_byname_8(md, name, buf.as_mut_ptr(), &raw mut cap),
            0
        );
        assert_eq!((cap, &buf[..2]), (1, &b"b\0"[..]));
        assert_eq!(
            pcre2_substring_get_byname_8(md, name, &raw mut s, &raw mut len),
            0
        );
        assert_eq!(ptr::NonNull::new(s).unwrap().read(), b'b');
        pcre2_substring_free_8(s);
        assert_eq!(
            pcre2_substring_length_byname_8(md, c"m".as_ptr().cast(), &raw mut len),
            codes::ERROR_UNSET
        );
        assert_eq!(
            pcre2_substring_length_byname_8(md, c"zz".as_ptr().cast(), &raw mut len),
            codes::ERROR_NOSUBSTRING
        );
        assert_eq!(
            pcre2_substring_number_from_name_8(code, name),
            codes::ERROR_NOUNIQUESUBSTRING
        );
        assert_eq!(
            pcre2_substring_number_from_name_8(code, c"m".as_ptr().cast()),
            3
        );
        assert_eq!(
            pcre2_substring_number_from_name_8(code, c"".as_ptr().cast()),
            codes::ERROR_NOSUBSTRING
        );
        let (mut first, mut last) = (ptr::null(), ptr::null());
        let size = pcre2_substring_nametable_scan_8(code, name, &raw mut first, &raw mut last);
        assert_eq!(size, 4);
        let size = usize::try_from(size).unwrap();
        let f = core::slice::from_raw_parts(first, size);
        let l = core::slice::from_raw_parts(last, size);
        assert_eq!((f, l), (&b"\x00\x01n\0"[..], &b"\x00\x02n\0"[..]));
        assert_eq!(last.offset_from(first), 4);
    }
    done(code, md);

    // Only the unset group fits the ovector: UNSET; none fits:
    // UNAVAILABLE.
    let (code, md, _) = matched(b"(?J)(?<n>a)|(?<n>b)", b"b", 2, 0);
    // SAFETY: live objects.
    unsafe {
        assert_eq!(
            pcre2_substring_length_byname_8(md, c"n".as_ptr().cast(), ptr::null_mut()),
            codes::ERROR_UNSET
        );
    }
    done(code, md);
    let (code, md, _) = matched(b"x(?<n>a)?", b"x", 1, 0);
    // SAFETY: live objects.
    unsafe {
        assert_eq!(
            pcre2_substring_length_byname_8(md, c"n".as_ptr().cast(), ptr::null_mut()),
            codes::ERROR_UNAVAILABLE
        );
    }
    done(code, md);
}

// The name table is sorted in `PRIV(strcmp)`'s order: a name that is a
// strict prefix of another first, otherwise the first unit that differs
// decides. Every name is found, in either pattern order; with three
// names the binary chop's first probe is the middle one, so a lookup
// compares both ways round.
#[test]
fn prefix_and_differing_names() {
    let sets: [(&str, &[(&str, c_int)]); 8] = [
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
    for (pat, names) in sets {
        let code = compile(pat.as_bytes());
        for &(name, group) in names {
            let n = format!("{name}\0");
            let (mut first, mut last) = (ptr::null(), ptr::null());
            // SAFETY: live code, a zero-terminated name and valid
            // out-parameters; the entry is `size` units from `first`.
            unsafe {
                assert_eq!(
                    pcre2_substring_number_from_name_8(code, n.as_ptr()),
                    group,
                    "{pat} {name}"
                );
                let size = pcre2_substring_nametable_scan_8(
                    code,
                    n.as_ptr(),
                    &raw mut first,
                    &raw mut last,
                );
                assert!(size > 0, "{pat} {name}: {size}");
                assert_eq!(first, last);
                let entry = core::slice::from_raw_parts(first, usize::try_from(size).unwrap());
                // The group number in two big-endian bytes, then the name.
                assert_eq!(
                    c_int::from(entry[0]) << 8 | c_int::from(entry[1]),
                    group,
                    "{pat} {name}"
                );
                assert_eq!(&entry[2..2 + name.len()], name.as_bytes());
            }
        }
        // SAFETY: live and not used again.
        unsafe { pcre2_code_free_8(code) };
    }
}

#[test]
fn list_layout() {
    let (code, md, rc) = matched(b"(a)(x)?(b)", b"ab", 0, 0);
    assert_eq!(rc, 4);
    let mut list: *mut *mut u8 = ptr::null_mut();
    let mut lens: *mut Pcre2Size = ptr::null_mut();
    // SAFETY: live objects; the block holds 5 pointers, 4 lengths and
    // the strings, as upstream lays it out.
    unsafe {
        assert_eq!(
            pcre2_substring_list_get_8(md, &raw mut list, &raw mut lens),
            0
        );
        let ptrs = core::slice::from_raw_parts(list, 5);
        assert!(ptrs[4].is_null());
        assert_eq!(lens.cast::<u8>(), list.add(5).cast::<u8>());
        assert_eq!(core::slice::from_raw_parts(lens, 4), [2, 1, 0, 1]);
        let strings = lens.add(4).cast::<u8>();
        assert_eq!(ptrs[0], strings);
        assert_eq!(core::slice::from_raw_parts(strings, 8), b"ab\0a\0\0b\0");
        assert_eq!(ptrs[3], strings.add(6));
        pcre2_substring_list_free_8(list);
        // Without lengths, the strings follow the pointers.
        assert_eq!(
            pcre2_substring_list_get_8(md, &raw mut list, ptr::null_mut()),
            0
        );
        let strings = list.add(5).cast::<u8>();
        assert_eq!(ptr::NonNull::new(list).unwrap().read(), strings);
        assert_eq!(core::slice::from_raw_parts(strings, 8), b"ab\0a\0\0b\0");
        pcre2_substring_list_free_8(list);
        pcre2_substring_list_free_8(ptr::null_mut());
    }
    done(code, md);

    // A return code of 0 (ovector too small) lists every pair.
    let (code, md, rc) = matched(b"(a)(b)", b"ab", 2, 0);
    assert_eq!(rc, 0);
    let mut lens: *mut Pcre2Size = ptr::null_mut();
    // SAFETY: as above, two entries.
    unsafe {
        assert_eq!(
            pcre2_substring_list_get_8(md, &raw mut list, &raw mut lens),
            0
        );
        assert_eq!(core::slice::from_raw_parts(lens, 2), [2, 1]);
        assert!(ptr::NonNull::new(list).unwrap().add(2).read().is_null());
        pcre2_substring_list_free_8(list);
    }
    done(code, md);
}

#[test]
fn copied_subject() {
    let mut subject = *b"xyz";
    let code = compile(b"y");
    // SAFETY: live objects; the subject outlives the match call.
    unsafe {
        let md = pcre2_match_data_create_8(1, ptr::null_mut());
        let rc = pcre2_match_8(
            code,
            subject.as_ptr(),
            3,
            0,
            COPY_MATCHED_SUBJECT,
            md,
            ptr::null_mut(),
        );
        assert_eq!(rc, 1);
        subject = *b"---";
        assert_eq!(get(md, 0).as_deref(), Ok(&b"y"[..]));
        pcre2_match_data_free_8(md);
        pcre2_code_free_8(code);
    }
    assert_eq!(subject, *b"---");
}

// The blocks come from the match data's allocator and go back to it.
#[test]
fn match_data_allocator() {
    let counts = Counts::default();
    let data: *mut c_void = counts.data();
    let code = compile(b"(a)");
    // SAFETY: live objects; `counts` outlives them.
    unsafe {
        let gc = pcre2_general_context_create_8(
            Some(MallocPtr(counting_malloc)),
            Some(FreePtr(counting_free)),
            data,
        );
        let md = pcre2_match_data_create_from_pattern_8(code, gc);
        assert_eq!(
            pcre2_match_8(code, b"a".as_ptr(), 1, 0, 0, md, ptr::null_mut()),
            2
        );
        assert_eq!((counts.mallocs.get(), counts.frees.get()), (2, 0));
        let mut s: *mut u8 = ptr::null_mut();
        let mut list: *mut *mut u8 = ptr::null_mut();
        assert_eq!(
            pcre2_substring_get_bynumber_8(md, 1, &raw mut s, ptr::null_mut()),
            0
        );
        assert_eq!(
            pcre2_substring_list_get_8(md, &raw mut list, ptr::null_mut()),
            0
        );
        assert_eq!((counts.mallocs.get(), counts.frees.get()), (4, 0));
        // Negative: each free ignores the other kind of block.
        pcre2_substring_list_free_8(s.cast());
        pcre2_substring_free_8(list.cast());
        assert_eq!(counts.frees.get(), 0);
        pcre2_substring_free_8(s);
        pcre2_substring_list_free_8(list);
        assert_eq!(counts.frees.get(), 2);

        // Negative: a failing or misaligning allocator is NOMEMORY.
        counts.fail.set(true);
        assert_eq!(
            pcre2_substring_get_bynumber_8(md, 1, &raw mut s, ptr::null_mut()),
            codes::ERROR_NOMEMORY
        );
        assert_eq!(
            pcre2_substring_list_get_8(md, &raw mut list, ptr::null_mut()),
            codes::ERROR_NOMEMORY
        );
        counts.fail.set(false);
        counts.misalign.set(true);
        assert_eq!(
            pcre2_substring_get_bynumber_8(md, 1, &raw mut s, ptr::null_mut()),
            codes::ERROR_NOMEMORY
        );
        counts.misalign.set(false);
        pcre2_match_data_free_8(md);
        pcre2_general_context_free_8(gc);
        pcre2_code_free_8(code);
    }
    assert_eq!(counts.mallocs.get(), counts.frees.get());
}

// Negative: NULL and foreign objects and NULL required pointers are
// refused, and an ovector edited to point outside the subject is
// INVALIDOFFSET rather than an out-of-bounds read.
#[test]
fn bad_arguments() {
    let mut fake = [0u64; 16];
    let fake_md: *mut MatchData = fake.as_mut_ptr().cast();
    let fake_code: *const Code = fake.as_ptr().cast();
    let n = c"n".as_ptr().cast::<u8>();
    let mut len = 0;
    let mut s: *mut u8 = ptr::null_mut();
    let mut list: *mut *mut u8 = ptr::null_mut();
    // SAFETY: NULL and a 128-byte zeroed block, refused by the magic
    // check before anything else is read.
    unsafe {
        for md in [ptr::null_mut(), fake_md] {
            let want = if md.is_null() {
                codes::ERROR_NULL
            } else {
                codes::ERROR_BADMAGIC
            };
            assert_eq!(pcre2_substring_length_bynumber_8(md, 0, &raw mut len), want);
            assert_eq!(pcre2_substring_length_byname_8(md, n, &raw mut len), want);
            assert_eq!(
                pcre2_substring_get_bynumber_8(md, 0, &raw mut s, &raw mut len),
                want
            );
            assert_eq!(
                pcre2_substring_list_get_8(md, &raw mut list, ptr::null_mut()),
                want
            );
        }
        assert_eq!(
            pcre2_substring_number_from_name_8(ptr::null(), n),
            codes::ERROR_NULL
        );
        assert_eq!(
            pcre2_substring_number_from_name_8(fake_code, n),
            codes::ERROR_BADMAGIC
        );
        pcre2_substring_free_8(ptr::null_mut());
    }
    assert!(s.is_null() && list.is_null());

    let (code, md, _) = matched(b"(?<n>a)", b"a", 0, 0);
    // SAFETY: live objects; NULL out-pointers are refused before use.
    unsafe {
        assert_eq!(
            pcre2_substring_number_from_name_8(code, ptr::null()),
            codes::ERROR_NULL
        );
        assert_eq!(
            pcre2_substring_length_byname_8(md, ptr::null(), &raw mut len),
            codes::ERROR_NULL
        );
        assert_eq!(
            pcre2_substring_get_bynumber_8(md, 0, ptr::null_mut(), &raw mut len),
            codes::ERROR_NULL
        );
        assert_eq!(
            pcre2_substring_list_get_8(md, ptr::null_mut(), ptr::null_mut()),
            codes::ERROR_NULL
        );
        // The ovector is the caller's to write.
        let ov = pcre2_get_ovector_pointer_8(md);
        ov.add(3).write(5);
        assert_eq!(length(md, 1), Err(codes::ERROR_INVALIDOFFSET));
        assert_eq!(get(md, 1), Err(codes::ERROR_INVALIDOFFSET));
        assert_eq!(
            pcre2_substring_list_get_8(md, &raw mut list, ptr::null_mut()),
            codes::ERROR_INVALIDOFFSET
        );
        assert!(list.is_null());
        // A start beyond the end (as \K in a lookahead makes) is empty.
        ov.add(2).write(1);
        ov.add(3).write(0);
        assert_eq!(get(md, 1).as_deref(), Ok(&b""[..]));
    }
    done(code, md);
}
