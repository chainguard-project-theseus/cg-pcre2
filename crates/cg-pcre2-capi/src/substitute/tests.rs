use super::*;
use crate::code::{pcre2_code_copy_8, pcre2_code_free_8};
use crate::context::{
    pcre2_match_context_create_8, pcre2_match_context_free_8, pcre2_set_substitute_case_callout_8,
};
use crate::matching::{
    pcre2_match_8, pcre2_match_data_create_8, pcre2_match_data_create_from_pattern_8,
    pcre2_match_data_free_8,
};
use crate::object::DEAD_MAGIC;
use cg_pcre2::CompileOptions;

fn code(pattern: &str) -> *mut Code {
    let re = Regex::new(pattern.as_bytes(), &CompileOptions::default()).unwrap_or_else(|e| {
        unreachable!("compile {pattern}: {e:?}");
    });
    Code::raw_for_tests(re)
}

/// Substitutes into `buf`; returns the code and `*outlengthptr`.
///
/// # Safety
///
/// `c`, `md` and `mc` are NULL or live objects.
unsafe fn sub(
    c: *const Code,
    subject: &[u8],
    options: u32,
    md: *mut MatchData,
    mc: *mut MatchContext,
    replacement: &[u8],
    buf: &mut [u8],
) -> (c_int, usize) {
    let mut len = buf.len();
    // SAFETY: caller contract; the slices are valid for their lengths.
    let rc = unsafe {
        pcre2_substitute_8(
            c,
            subject.as_ptr(),
            subject.len(),
            0,
            options,
            md,
            mc,
            replacement.as_ptr(),
            replacement.len(),
            buf.as_mut_ptr(),
            &raw mut len,
        )
    };
    (rc, len)
}

#[test]
fn substitutes_through_the_c_abi() {
    let c = code("(b)");
    let mut buf = [0xa5u8; 16];
    // SAFETY: `c` is live; no match data or context.
    let (rc, len) = unsafe {
        sub(
            c,
            b"abcb",
            0x100,
            ptr::null_mut(),
            ptr::null_mut(),
            b"[$1]",
            &mut buf,
        )
    };
    assert_eq!((rc, len, &buf[..9]), (2, 8, &b"a[b]c[b]\0"[..]));
    // With caller match data: it records the last match, and its
    // return code becomes the result.
    // SAFETY: `c` is live; a NULL general context.
    let md = unsafe { pcre2_match_data_create_from_pattern_8(c, ptr::null_mut()) };
    // SAFETY: `c` and `md` are live.
    let (rc, _) = unsafe { sub(c, b"abcb", 0x100, md, ptr::null_mut(), b"x", &mut buf) };
    assert_eq!(rc, 2);
    // SAFETY: `md` is live until the free below.
    let block = unsafe { object::get(md.cast_const()) }
        .map(|b| (b.rc, b.start_offset, b.ovector.as_slice()[0]));
    assert_eq!(block, Ok((2, 4, 3)));
    // SAFETY: `md` is live and not used again.
    unsafe { pcre2_match_data_free_8(md) };
    // SAFETY: `c` is live and not used again.
    unsafe { pcre2_code_free_8(c) };
}

// #1749: bit 0x08000000 (the DFA's bit in a match data block, no
// public option) is refused as upstream's `pcre2_match` refuses it, with
// or without a match, with or without match data, and the length is
// left unset, as libpcre2 10.49 leaves it.
#[test]
fn refuses_the_dfa_s_bit() {
    let c = code("a");
    let mut buf = [0xa5u8; 16];
    // SAFETY: live objects.
    unsafe {
        let md = pcre2_match_data_create_from_pattern_8(c, ptr::null_mut());
        for subject in [&b"aaa"[..], b"xyz"] {
            for global in [0, 0x100] {
                for m in [ptr::null_mut(), md] {
                    let (rc, len) = sub(
                        c,
                        subject,
                        0x0800_0000 | global,
                        m,
                        ptr::null_mut(),
                        b"b",
                        &mut buf,
                    );
                    assert_eq!(
                        (rc, len),
                        (codes::ERROR_BADOPTION, PCRE2_UNSET),
                        "{subject:?} {global:#x}"
                    );
                }
            }
        }
        assert!(buf.iter().all(|&b| b == 0xa5));
        pcre2_match_data_free_8(md);
        pcre2_code_free_8(c);
    }
}

// #1752: a bit that is neither a substitute nor a match option is refused
// before the match data is written, as upstream's `pcre2_match` refuses
// it: the block records the result, -34, and keeps the previous match's
// start and mark, as libpcre2 10.49's does.
#[test]
fn a_refused_match_option_keeps_the_block_s_start_and_mark() {
    let c = code("(*MARK:M)b(c)");
    let mut buf = [0xa5u8; 16];
    // SAFETY: live objects.
    unsafe {
        let md = pcre2_match_data_create_8(4, ptr::null_mut());
        for bit in [0x40u32, 0x80, 0x0800_0000] {
            let rm = pcre2_match_8(c, b"abcd".as_ptr(), 4, 0, 0, md, ptr::null_mut());
            assert_eq!(rm, 2);
            let before = object::get(md.cast_const()).map(|b| (b.startchar, b.mark));
            assert!(matches!(before, Ok((1, m)) if !m.is_null()));
            let mut len = buf.len();
            let rc = pcre2_substitute_8(
                c,
                b"xxbc".as_ptr(),
                4,
                1,
                bit,
                md,
                ptr::null_mut(),
                b"z".as_ptr(),
                1,
                buf.as_mut_ptr(),
                &raw mut len,
            );
            assert_eq!((rc, len), (codes::ERROR_BADOPTION, PCRE2_UNSET), "{bit:#x}");
            let after = object::get(md.cast_const()).map(|b| (b.rc, b.startchar, b.mark));
            assert_eq!(
                after,
                before.map(|(s, m)| (codes::ERROR_BADOPTION, s, m)),
                "{bit:#x}"
            );
        }
        // The subject before the start offset is copied out before the
        // first match, as libpcre2 10.49 copies it; nothing after.
        assert_eq!(buf[0], b'x');
        assert!(buf[1..].iter().all(|&b| b == 0xa5));
        pcre2_match_data_free_8(md);
        pcre2_code_free_8(c);
    }
}

// Negative: what upstream dereferences unchecked is refused, and
// nothing is written.
#[test]
fn refuses_bad_arguments() {
    let c = code("a");
    let mut buf = [0xa5u8; 8];
    let mut dead = MatchData::with_magic(DEAD_MAGIC, 1);
    // SAFETY: every pointer is NULL or a live object (possibly with a
    // wrong magic word).
    unsafe {
        let mut len = 5usize;
        let rc = pcre2_substitute_8(
            ptr::null(),
            b"a".as_ptr(),
            1,
            0,
            0,
            ptr::null_mut(),
            ptr::null_mut(),
            b"x".as_ptr(),
            1,
            buf.as_mut_ptr(),
            &raw mut len,
        );
        assert_eq!((rc, len), (codes::ERROR_NULL, 5));
        let rc = pcre2_substitute_8(
            c,
            b"a".as_ptr(),
            1,
            0,
            0,
            ptr::null_mut(),
            ptr::null_mut(),
            b"x".as_ptr(),
            1,
            buf.as_mut_ptr(),
            ptr::null_mut(),
        );
        assert_eq!(rc, codes::ERROR_NULL);
        let (rc, len) = sub(c, b"a", 0, &raw mut dead, ptr::null_mut(), b"x", &mut buf);
        assert_eq!((rc, len), (codes::ERROR_BADMAGIC, 8));
        let foreign = (&raw mut dead).cast::<MatchContext>();
        let (rc, _) = sub(c, b"a", 0, ptr::null_mut(), foreign, b"x", &mut buf);
        assert_eq!(rc, codes::ERROR_BADMAGIC);
        assert!(buf.iter().all(|&b| b == 0xa5));
        // A NULL buffer is a buffer of no units, whatever the length.
        let mut len = 100usize;
        let rc = pcre2_substitute_8(
            c,
            b"a".as_ptr(),
            1,
            0,
            0x1000,
            ptr::null_mut(),
            ptr::null_mut(),
            b"xyz".as_ptr(),
            3,
            ptr::null_mut(),
            &raw mut len,
        );
        assert_eq!((rc, len), (codes::ERROR_NOMEMORY, 4));
        pcre2_code_free_8(c);
    }
    assert_eq!(dead.rc, 0);
}

// PCRE2_SUBSTITUTE_MATCHED compares the code object, as upstream: a
// pcre2_code_copy shares the compiled pattern but is another object.
#[test]
fn existing_match_and_copies() {
    let c = code("(b)");
    let other = code("(b)");
    let mut buf = [0u8; 16];
    let s = b"abc";
    // SAFETY: live objects; `s` outlives the match data's use of it.
    unsafe {
        let copy = pcre2_code_copy_8(c);
        let md = pcre2_match_data_create_from_pattern_8(c, ptr::null_mut());
        assert_eq!(
            pcre2_match_8(c, s.as_ptr(), 3, 0, 0, md, ptr::null_mut()),
            2
        );
        let matched = SUBSTITUTE_MATCHED;
        let (rc, _) = sub(copy, s, matched, md, ptr::null_mut(), b"x", &mut buf);
        assert_eq!(rc, codes::ERROR_DIFFSUBSPATTERN);
        let (rc, _) = sub(other, s, matched, md, ptr::null_mut(), b"x", &mut buf);
        assert_eq!(rc, codes::ERROR_DIFFSUBSPATTERN);
        let (rc, len) = sub(c, s, matched, md, ptr::null_mut(), b"[$1]", &mut buf);
        assert_eq!((rc, &buf[..len]), (1, &b"a[b]c"[..]));
        // A block that never matched is not a match of this pattern.
        let fresh = pcre2_match_data_create_8(2, ptr::null_mut());
        let (rc, _) = sub(c, s, matched, fresh, ptr::null_mut(), b"x", &mut buf);
        assert_eq!(rc, codes::ERROR_DIFFSUBSPATTERN);
        pcre2_match_data_free_8(fresh);
        pcre2_match_data_free_8(md);
        pcre2_code_free_8(copy);
        pcre2_code_free_8(other);
        pcre2_code_free_8(c);
    }
}

/// `pat` through `pcre2_compile`, and so through the compile cache.
fn compiled(pat: &[u8]) -> *mut Code {
    let (mut err, mut off) = (0, 0usize);
    // SAFETY: `pat` is readable for its length; the out-parameters are live.
    let c = unsafe {
        crate::code::pcre2_compile_8(
            pat.as_ptr(),
            pat.len(),
            0,
            &raw mut err,
            &raw mut off,
            ptr::null_mut(),
        )
    };
    assert!(
        !c.is_null(),
        "compile: got = error {err} at {off}, wanted = a code object"
    );
    c
}

// Two compiles of one pattern are different code objects to
// PCRE2_SUBSTITUTE_MATCHED, also when the compile cache gives them one
// compiled pattern (tests/abi/substitute.c, `matched`).
#[test]
fn existing_match_of_a_cached_compile() {
    use std::hash::{BuildHasher, RandomState};
    let tag = RandomState::new().hash_one(0u8);
    let pat = format!("(b)(?#cached-{}-{tag:x})", std::process::id()).into_bytes();
    let mut buf = [0u8; 16];
    let s = b"abc";
    // SAFETY: live objects; `s` outlives the match data's use of it.
    unsafe {
        // The first compile of a key is only noted; the next two share.
        pcre2_code_free_8(compiled(&pat));
        let (c, other) = (compiled(&pat), compiled(&pat));
        let shared = Arc::ptr_eq(
            crate::code::resolve(c).unwrap().regex(),
            crate::code::resolve(other).unwrap().regex(),
        );
        assert!(
            shared,
            "patterns: got = two, wanted = one shared by the cache"
        );
        let md = pcre2_match_data_create_from_pattern_8(c, ptr::null_mut());
        assert_eq!(
            pcre2_match_8(c, s.as_ptr(), 3, 0, 0, md, ptr::null_mut()),
            2
        );
        let (rc, _) = sub(
            other,
            s,
            SUBSTITUTE_MATCHED,
            md,
            ptr::null_mut(),
            b"x",
            &mut buf,
        );
        assert_eq!(rc, codes::ERROR_DIFFSUBSPATTERN);
        let (rc, len) = sub(
            c,
            s,
            SUBSTITUTE_MATCHED,
            md,
            ptr::null_mut(),
            b"[$1]",
            &mut buf,
        );
        assert_eq!((rc, &buf[..len]), (1, &b"a[b]c"[..]));
        pcre2_match_data_free_8(md);
        pcre2_code_free_8(other);
        pcre2_code_free_8(c);
    }
}

const SUBJECT: &[u8] = b"abc";

/// `PCRE2_SUBSTITUTE_MATCHED` of `c` with `md`'s match on [`SUBJECT`]:
/// the return code, and the output when it is 1.
///
/// # Safety
///
/// `c` and `md` are live objects.
unsafe fn matched_rc(c: *const Code, md: *mut MatchData) -> (c_int, Vec<u8>) {
    let mut buf = [0u8; 16];
    // SAFETY: caller contract.
    let (rc, len) = unsafe {
        sub(
            c,
            SUBJECT,
            SUBSTITUTE_MATCHED,
            md,
            ptr::null_mut(),
            b"[$1]",
            &mut buf,
        )
    };
    let out = if rc == 1 {
        buf[..len].to_vec()
    } else {
        Vec::new()
    };
    (rc, out)
}

/// A substitution of `c` on [`SUBJECT`] that matches into `md` itself
/// (no `PCRE2_SUBSTITUTE_MATCHED`).
///
/// # Safety
///
/// `c` and `md` are live objects.
unsafe fn substitute_into(c: *const Code, md: *mut MatchData) {
    let mut buf = [0u8; 16];
    // SAFETY: caller contract.
    let (rc, len) = unsafe { sub(c, SUBJECT, 0, md, ptr::null_mut(), b"x", &mut buf) };
    assert_eq!((rc, &buf[..len]), (1, &b"axc"[..]));
}

/// Two code objects from separate compiles of one pattern, sharing the
/// compiled pattern through the compile cache.
fn cached_pair() -> (*mut Code, *mut Code) {
    use std::hash::{BuildHasher, RandomState};
    let tag = RandomState::new().hash_one(0u8);
    let pat = format!("(b)(?#pair-{}-{tag:x})", std::process::id()).into_bytes();
    // SAFETY: the codes are live until freed here or by the caller.
    unsafe {
        pcre2_code_free_8(compiled(&pat));
        let (c, other) = (compiled(&pat), compiled(&pat));
        let shared = Arc::ptr_eq(
            crate::code::resolve(c).unwrap().regex(),
            crate::code::resolve(other).unwrap().regex(),
        );
        assert!(
            shared,
            "patterns: got = two, wanted = one shared by the cache"
        );
        (c, other)
    }
}

// A substitution without PCRE2_SUBSTITUTE_MATCHED records its match in
// the caller's block as pcre2_match would, code object included: one by
// `a` is `a`'s, whatever the block matched with before.
#[test]
fn existing_match_by_a_substitution() {
    let a = code("(b)");
    let earlier = code("(c)");
    // SAFETY: live objects; SUBJECT outlives the match data's use of it.
    unsafe {
        // After a match of another code object.
        let md = pcre2_match_data_create_8(4, ptr::null_mut());
        assert_eq!(
            pcre2_match_8(earlier, SUBJECT.as_ptr(), 3, 0, 0, md, ptr::null_mut()),
            2
        );
        substitute_into(a, md);
        assert_eq!(matched_rc(a, md), (1, b"a[b]c".to_vec()));
        assert_eq!(matched_rc(earlier, md).0, codes::ERROR_DIFFSUBSPATTERN);
        pcre2_match_data_free_8(md);
        // A block made from another code object's pattern.
        let md = pcre2_match_data_create_from_pattern_8(earlier, ptr::null_mut());
        substitute_into(a, md);
        assert_eq!(matched_rc(a, md), (1, b"a[b]c".to_vec()));
        assert_eq!(matched_rc(earlier, md).0, codes::ERROR_DIFFSUBSPATTERN);
        pcre2_match_data_free_8(md);
        pcre2_code_free_8(earlier);
        pcre2_code_free_8(a);
    }
}

// A fresh block that only a substitution matched into is that code
// object's, also against another compile sharing its pattern.
#[test]
fn existing_match_by_a_substitution_of_a_cached_compile() {
    let (c, other) = cached_pair();
    // SAFETY: live objects; SUBJECT outlives the match data's use of it.
    unsafe {
        let md = pcre2_match_data_create_8(4, ptr::null_mut());
        substitute_into(c, md);
        assert_eq!(matched_rc(other, md).0, codes::ERROR_DIFFSUBSPATTERN);
        assert_eq!(matched_rc(c, md), (1, b"a[b]c".to_vec()));
        pcre2_match_data_free_8(md);
        pcre2_code_free_8(other);
        pcre2_code_free_8(c);
    }
}

/// A bytewise copy of the code object `c` (ABI-017), in a buffer that
/// holds it while the copy is used.
fn bytewise_copy(c: *const Code) -> Vec<u64> {
    // SAFETY: `c` is a live code object or copy.
    let size = unsafe { crate::code::resolve(c) }.unwrap().size();
    let mut buf = vec![0u64; size.div_ceil(8)];
    // SAFETY: `size` readable bytes at `c` (the whole block) and at least
    // as many writable in `buf`, which does not overlap it.
    unsafe { ptr::copy_nonoverlapping(c.cast::<u8>(), buf.as_mut_ptr().cast(), size) };
    buf
}

// A match through a bytewise copy records no code object, only the
// pattern the copy cache gave it (ABI-010): the copy, another bytewise
// copy of the same block and a pcre2_code_copy of the copy share it and
// are accepted; the original has its own pattern and is not.
#[test]
fn existing_match_by_a_bytewise_copy() {
    let original = code("(b)");
    let mut first = bytewise_copy(original);
    let mut second = bytewise_copy(original);
    let (copy, again) = (
        first.as_mut_ptr().cast::<Code>(),
        second.as_mut_ptr().cast::<Code>(),
    );
    // SAFETY: live objects and copies; SUBJECT outlives the match data's
    // use of it.
    unsafe {
        let code_copy = pcre2_code_copy_8(copy);
        assert!(!code_copy.is_null());
        let md = pcre2_match_data_create_8(4, ptr::null_mut());
        assert_eq!(
            pcre2_match_8(copy, SUBJECT.as_ptr(), 3, 0, 0, md, ptr::null_mut()),
            2
        );
        let fresh = pcre2_match_data_create_8(4, ptr::null_mut());
        substitute_into(copy, fresh);
        for block in [md, fresh] {
            assert_eq!(matched_rc(copy, block), (1, b"a[b]c".to_vec()));
            assert_eq!(matched_rc(again, block), (1, b"a[b]c".to_vec()));
            assert_eq!(matched_rc(code_copy, block), (1, b"a[b]c".to_vec()));
            assert_eq!(matched_rc(original, block).0, codes::ERROR_DIFFSUBSPATTERN);
        }
        pcre2_match_data_free_8(fresh);
        pcre2_match_data_free_8(md);
        pcre2_code_free_8(code_copy);
        pcre2_code_free_8(original);
    }
}

unsafe extern "C-unwind" fn upper(
    input: *const u8,
    len: usize,
    output: *mut u8,
    cap: usize,
    _to_case: c_int,
    _data: *mut c_void,
) -> usize {
    // SAFETY: the callout contract: `len` readable input units and
    // `cap` writable output units, possibly overlapping (copied first).
    let src = unsafe { core::slice::from_raw_parts(input, len) }.to_vec();
    if src.len() <= cap {
        for (i, b) in src.iter().enumerate() {
            // SAFETY: i < len <= cap.
            unsafe { output.add(i).write(b.to_ascii_uppercase()) };
        }
    }
    src.len()
}

#[test]
fn case_callout_through_the_c_abi() {
    let c = code("(\\w+)");
    let mut buf = [0u8; 16];
    // SAFETY: live objects.
    unsafe {
        let mc = pcre2_match_context_create_8(ptr::null_mut());
        assert_eq!(
            pcre2_set_substitute_case_callout_8(
                mc,
                Some(crate::context::CaseCalloutPtr(upper)),
                ptr::null_mut()
            ),
            0
        );
        let (rc, len) = sub(
            c,
            b"ab cd",
            0x200,
            ptr::null_mut(),
            mc,
            br"\U$1-\u$1",
            &mut buf,
        );
        assert_eq!((rc, &buf[..len]), (1, &b"AB-Ab cd"[..]));
        pcre2_match_context_free_8(mc);
        pcre2_code_free_8(c);
    }
    // Negative: ranges outside the buffer never reach the callout.
    let mut b = [0u8; 4];
    let r = case_call(
        CaseCalloutPtr(upper),
        ptr::null_mut(),
        &mut b,
        CaseInput::Copy(b"x"),
        2..9,
        2,
    );
    assert_eq!(r, usize::MAX);
    let input = CaseInput::InPlace { start: 3, len: 2 };
    assert_eq!(
        case_call(
            CaseCalloutPtr(upper),
            ptr::null_mut(),
            &mut b,
            input,
            0..1,
            2
        ),
        usize::MAX
    );
}

#[test]
fn next_match_through_the_c_abi() {
    let c = code("x*");
    let mut start = 7usize;
    let mut opts = 7u32;
    // SAFETY: live objects and valid out-parameters.
    unsafe {
        let md = pcre2_match_data_create_from_pattern_8(c, ptr::null_mut());
        // Negative: never matched, NULL arguments, a foreign block.
        assert_eq!(pcre2_next_match_8(md, &raw mut start, &raw mut opts), 0);
        assert_eq!(
            pcre2_next_match_8(ptr::null_mut(), &raw mut start, &raw mut opts),
            0
        );
        assert_eq!(pcre2_next_match_8(md, ptr::null_mut(), &raw mut opts), 0);
        let mut dead = MatchData::with_magic(DEAD_MAGIC, 1);
        assert_eq!(
            pcre2_next_match_8(&raw mut dead, &raw mut start, &raw mut opts),
            0
        );
        assert_eq!((start, opts), (7, 7));
        assert_eq!(
            pcre2_match_8(c, b"ab".as_ptr(), 2, 1, 0, md, ptr::null_mut()),
            1
        );
        assert_eq!(pcre2_next_match_8(md, &raw mut start, &raw mut opts), 1);
        assert_eq!((start, opts), (1, cg_pcre2::options::NOTEMPTY_ATSTART));
        pcre2_match_data_free_8(md);
        pcre2_code_free_8(c);
    }
}
