use super::*;
use crate::code::{pcre2_code_free_8, pcre2_compile_8};
use crate::context::{pcre2_general_context_create_8, pcre2_general_context_free_8};
use crate::object::tests::{Counts, counting_free, counting_malloc};
use crate::object::{DEAD_MAGIC, FreePtr, MallocPtr};
use crate::substring::HEADER;
use cg_pcre2::{MatchOptions, MatchState};
use core::ffi::c_void;
use core::ptr;

fn compile(pattern: &[u8], options: u32) -> *mut Code {
    let (mut rc, mut off) = (0, 0usize);
    // SAFETY: a valid pattern slice and out-parameters, NULL context.
    let code = unsafe {
        pcre2_compile_8(
            pattern.as_ptr(),
            pattern.len(),
            options,
            &raw mut rc,
            &raw mut off,
            ptr::null_mut(),
        )
    };
    assert!(!code.is_null(), "compile {pattern:?}: {rc}");
    code
}

fn three() -> [*mut Code; 3] {
    [
        compile(b"a(b+)c", cg_pcre2::options::CASELESS),
        compile(b"[0-9]+", 0),
        compile(b"x|(y)z", 0),
    ]
}

fn run(code: *const Code, subject: &[u8]) -> Vec<usize> {
    // SAFETY: a live code object.
    let re = unsafe { code::resolve(code) }.map(|c| Arc::clone(c.regex()));
    let Ok(re) = re else { return vec![] };
    let mut ov = vec![usize::MAX; 6];
    let mut st = MatchState::new();
    let r = re.match_at(subject, 0, &MatchOptions::default(), &mut st, &mut ov);
    assert!(r.is_ok());
    ov
}

/// Encodes `codes` with NULL gcontext; (rc, bytes, size).
fn encode_all(codes: &[*mut Code]) -> (i32, *mut u8, usize) {
    let mut bytes = ptr::null_mut();
    let mut size = 0usize;
    let n = i32::try_from(codes.len()).unwrap_or(0);
    // SAFETY: `codes` holds n live code pointers; valid out-parameters.
    let rc = unsafe {
        pcre2_serialize_encode_8(
            codes.as_ptr().cast(),
            n,
            &raw mut bytes,
            &raw mut size,
            ptr::null_mut(),
        )
    };
    (rc, bytes, size)
}

fn decode_into(out: &mut [*mut Code], bytes: *const u8) -> i32 {
    let n = i32::try_from(out.len()).unwrap_or(0);
    // SAFETY: `out` has room for n pointers; `bytes` is a stream.
    unsafe { pcre2_serialize_decode_8(out.as_mut_ptr(), n, bytes, ptr::null_mut()) }
}

#[test]
fn round_trip() {
    let codes = three();
    let (rc, bytes, size) = encode_all(&codes);
    assert_eq!(rc, 3);
    assert!(!bytes.is_null() && size > HEADER_LEN);
    // SAFETY: a stream from encode.
    assert_eq!(unsafe { pcre2_serialize_get_number_of_codes_8(bytes) }, 3);
    let mut out = [ptr::null_mut(); 3];
    assert_eq!(decode_into(&mut out, bytes), 3);
    for (a, b) in codes.iter().zip(&out) {
        for s in [&b"xABbcx"[..], b"12a", b"yz", b"q"] {
            assert_eq!(run(*a, s), run(*b, s));
        }
    }
    assert_eq!(run(out[0], b"xABbcx")[..4], [1, 5, 2, 4]);
    // Fewer slots than codes decodes only that many; more is capped.
    let mut one = [ptr::null_mut(); 1];
    assert_eq!(decode_into(&mut one, bytes), 1);
    let mut five = [ptr::null_mut(); 5];
    assert_eq!(decode_into(&mut five, bytes), 3);
    assert!(five[3].is_null() && five[4].is_null());
    // SAFETY: every code is live and freed once; the stream likewise.
    unsafe {
        for c in codes.iter().chain(&out).chain(&one).chain(&five[..3]) {
            pcre2_code_free_8(*c);
        }
        pcre2_serialize_free_8(bytes);
    }
}

// Negative: NULL arguments and bad counts are refused, in upstream's
// order, without writing.
#[test]
fn argument_checks() {
    let code = compile(b"a", 0);
    let codes = [code];
    let mut bytes = ptr::null_mut();
    let mut size = 7usize;
    let cp = codes.as_ptr().cast::<*const Code>();
    // SAFETY: NULL or valid pointers throughout.
    unsafe {
        let e = |c, n, b, s| pcre2_serialize_encode_8(c, n, b, s, ptr::null_mut());
        assert_eq!(
            e(ptr::null(), 1, &raw mut bytes, &raw mut size),
            codes::ERROR_NULL
        );
        assert_eq!(e(cp, 1, ptr::null_mut(), &raw mut size), codes::ERROR_NULL);
        assert_eq!(e(cp, 1, &raw mut bytes, ptr::null_mut()), codes::ERROR_NULL);
        assert_eq!(
            e(cp, 0, &raw mut bytes, &raw mut size),
            codes::ERROR_BADDATA
        );
        assert_eq!(
            e(cp, -1, &raw mut bytes, &raw mut size),
            codes::ERROR_BADDATA
        );
        let with_null = [code, ptr::null_mut()];
        let wp = with_null.as_ptr().cast();
        assert_eq!(e(wp, 2, &raw mut bytes, &raw mut size), codes::ERROR_NULL);
        // A general context passed as a code.
        let gc = pcre2_general_context_create_8(None, None, ptr::null_mut());
        let foreign = [code, gc.cast::<Code>()];
        let fp = foreign.as_ptr().cast();
        assert_eq!(
            e(fp, 2, &raw mut bytes, &raw mut size),
            codes::ERROR_BADMAGIC
        );
        // A code passed as the general context.
        let rc = pcre2_serialize_encode_8(cp, 1, &raw mut bytes, &raw mut size, code.cast());
        assert_eq!(rc, codes::ERROR_BADMAGIC);
        assert!(bytes.is_null());
        assert_eq!(size, 7);

        let stream = b"pcre3sz\0 not a real stream";
        let mut out = [ptr::null_mut(); 1];
        let d = |o: *mut *mut Code, n, b| pcre2_serialize_decode_8(o, n, b, ptr::null_mut());
        assert_eq!(d(ptr::null_mut(), 1, stream.as_ptr()), codes::ERROR_NULL);
        assert_eq!(d(out.as_mut_ptr(), 1, ptr::null()), codes::ERROR_NULL);
        assert_eq!(
            d(out.as_mut_ptr(), 0, stream.as_ptr()),
            codes::ERROR_BADDATA
        );
        assert_eq!(
            d(out.as_mut_ptr(), i32::MIN, stream.as_ptr()),
            codes::ERROR_BADDATA
        );
        assert_eq!(
            pcre2_serialize_get_number_of_codes_8(ptr::null()),
            codes::ERROR_NULL
        );
        assert!(out[0].is_null());
        pcre2_serialize_free_8(ptr::null_mut());
        pcre2_general_context_free_8(gc);
        pcre2_code_free_8(code);
    }
}

/// A stream from `cg_pcre2::serialize` in a plain Vec, for corrupting.
fn raw_stream() -> Vec<u8> {
    let codes = three();
    let (rc, bytes, size) = encode_all(&codes);
    assert_eq!(rc, 3);
    // SAFETY: encode returned `size` bytes at `bytes`.
    let v = unsafe { core::slice::from_raw_parts(bytes, size) }.to_vec();
    // SAFETY: each is live and freed once.
    unsafe {
        pcre2_serialize_free_8(bytes);
        for c in codes {
            pcre2_code_free_8(c);
        }
    }
    v
}

// Negative: a stream truncated at any byte (its length field fixed up,
// since decode has no length argument) is refused and codes is not
// written; so are code counts of 0, 2^31 and more than the bytes hold.
#[test]
fn corrupt_streams_are_refused() {
    let good = raw_stream();
    for k in HEADER_LEN..good.len() {
        let mut cut = good[..k].to_vec();
        cut[20..28].copy_from_slice(&(k as u64).to_le_bytes());
        let mut out = [ptr::null_mut(); 3];
        assert_eq!(
            decode_into(&mut out, cut.as_ptr()),
            codes::ERROR_BADSERIALIZEDDATA,
            "{k}"
        );
        assert!(out.iter().all(|c| c.is_null()));
    }
    for count in [0u32, 1 << 31, 4] {
        let mut b = good.clone();
        b[16..20].copy_from_slice(&count.to_le_bytes());
        let mut out = [ptr::null_mut(); 3];
        assert_eq!(
            decode_into(&mut out, b.as_ptr()),
            codes::ERROR_BADSERIALIZEDDATA
        );
        // SAFETY: a full header.
        let n = unsafe { pcre2_serialize_get_number_of_codes_8(b.as_ptr()) };
        assert_eq!(
            n,
            if count == 4 {
                4
            } else {
                codes::ERROR_BADSERIALIZEDDATA
            }
        );
    }
    // A libpcre2 header (cg_pcre2::serialize's tests describe it).
    let mut up = vec![
        0x53, 0x32, 0x52, 0x50, 0x0a, 0x00, 0x31, 0x00, 1, 8, 2, 0, 1, 0, 0, 0,
    ];
    up.resize(1200, 0);
    let mut out = [ptr::null_mut(); 1];
    assert_eq!(decode_into(&mut out, up.as_ptr()), codes::ERROR_BADMAGIC);
    // SAFETY: a readable buffer.
    let n = unsafe { pcre2_serialize_get_number_of_codes_8(up.as_ptr()) };
    assert_eq!(n, codes::ERROR_BADMAGIC);
    let mut v2 = good;
    v2[8] = 3;
    assert_eq!(decode_into(&mut out, v2.as_ptr()), codes::ERROR_BADMODE);
    // SAFETY: a full header.
    let n = unsafe { pcre2_serialize_get_number_of_codes_8(v2.as_ptr()) };
    assert_eq!(n, codes::ERROR_BADMODE);
    assert!(out[0].is_null());
}

// The general context's allocator serves the stream and the decoded
// codes and gets them back; failures give NOMEMORY with nothing
// written or leaked.
#[test]
fn allocator_use_and_failure() {
    let counts = Counts::default();
    let data = counts.data();
    let codes = three();
    // SAFETY: the counting allocator with a live Counts; every object
    // is live until freed once.
    unsafe {
        let gc = pcre2_general_context_create_8(
            Some(MallocPtr(counting_malloc)),
            Some(FreePtr(counting_free)),
            data,
        );
        let base = counts.mallocs.get();
        let mut bytes = ptr::null_mut();
        let mut size = 0usize;
        let rc =
            pcre2_serialize_encode_8(codes.as_ptr().cast(), 3, &raw mut bytes, &raw mut size, gc);
        assert_eq!(rc, 3);
        assert_eq!(counts.mallocs.get(), base + 1);
        let mut out = [ptr::null_mut(); 3];
        assert_eq!(pcre2_serialize_decode_8(out.as_mut_ptr(), 3, bytes, gc), 3);
        assert_eq!(counts.mallocs.get(), base + 4);
        for c in out {
            pcre2_code_free_8(c);
        }
        assert_eq!(counts.frees.get(), 3);
        // The allocator fails: nothing is written.
        counts.fail.set(true);
        let mut out = [ptr::null_mut(); 3];
        let rc = pcre2_serialize_decode_8(out.as_mut_ptr(), 3, bytes, gc);
        assert_eq!(rc, codes::ERROR_NOMEMORY);
        assert!(out.iter().all(|c| c.is_null()));
        let mut b2 = ptr::null_mut();
        let mut s2 = 99usize;
        let rc = pcre2_serialize_encode_8(codes.as_ptr().cast(), 3, &raw mut b2, &raw mut s2, gc);
        assert_eq!(rc, codes::ERROR_NOMEMORY);
        assert!(b2.is_null());
        assert_eq!(s2, 99);
        counts.fail.set(false);
        pcre2_serialize_free_8(bytes);
        assert_eq!(counts.frees.get(), 4);
        // Freed already: the dead magic is not freed again. (The block
        // memory is gone, so only an identical fake header is used.)
        let mut fake = [0u64; 8];
        fake[0] = DEAD_MAGIC;
        let p = fake.as_mut_ptr().cast::<u8>().add(HEADER);
        pcre2_serialize_free_8(p);
        assert_eq!(counts.frees.get(), 4);
        pcre2_general_context_free_8(gc);
        for c in codes {
            pcre2_code_free_8(c);
        }
    }
}

/// Fails every allocation after the first `*data` ones.
unsafe extern "C-unwind" fn limited_malloc(size: usize, data: *mut c_void) -> *mut c_void {
    // SAFETY: the test passes a live usize as the data pointer.
    let left = unsafe { &mut *data.cast::<usize>() };
    if *left == 0 {
        return ptr::null_mut();
    }
    *left -= 1;
    // SAFETY: the default allocator, with the data pointer it ignores.
    Memctl::DEFAULT.alloc(size)
}

unsafe extern "C-unwind" fn limited_free(block: *mut c_void, _data: *mut c_void) {
    // SAFETY: every block came from Memctl::DEFAULT in limited_malloc.
    unsafe { Memctl::DEFAULT.dealloc(block) }
}

// Negative: when the third code's block fails, the two already made
// are freed and codes is not written.
#[test]
fn decode_frees_on_partial_failure() {
    let good = raw_stream();
    let mut left = 3usize; // the context and two codes
    // SAFETY: the limited allocator with a live usize; objects are
    // freed once.
    unsafe {
        let gc = pcre2_general_context_create_8(
            Some(MallocPtr(limited_malloc)),
            Some(FreePtr(limited_free)),
            (&raw mut left).cast(),
        );
        assert!(!gc.is_null());
        let mut out = [ptr::null_mut(); 3];
        let rc = pcre2_serialize_decode_8(out.as_mut_ptr(), 3, good.as_ptr(), gc);
        assert_eq!(rc, codes::ERROR_NOMEMORY);
        assert!(out.iter().all(|c| c.is_null()));
        assert_eq!(left, 0);
        pcre2_general_context_free_8(gc);
    }
}

/// `cg_pcre2_serialize_decode_n_8` over a copy of `bytes` in a buffer of
/// exactly its length, so a read past it is one past the allocation
/// (which Miri reports).
fn decode_n(out: &mut [*mut Code], bytes: &[u8]) -> i32 {
    let exact: Box<[u8]> = bytes.into();
    let n = i32::try_from(out.len()).unwrap_or(0);
    // SAFETY: `out` has room for n pointers; `exact` holds its length's
    // readable bytes.
    unsafe {
        cg_pcre2_serialize_decode_n_8(
            out.as_mut_ptr(),
            n,
            exact.as_ptr(),
            exact.len(),
            ptr::null_mut(),
        )
    }
}

#[test]
fn decode_n_round_trips() {
    let good = raw_stream();
    let codes = three();
    let mut out = [ptr::null_mut(); 3];
    assert_eq!(decode_n(&mut out, &good), 3);
    // Bytes after the stream are not part of it.
    let mut longer = good.clone();
    longer.extend_from_slice(b"trailing");
    let mut more = [ptr::null_mut(); 3];
    assert_eq!(decode_n(&mut more, &longer), 3);
    for (a, b) in codes.iter().zip(out.iter().zip(&more)) {
        for s in [&b"xABbcx"[..], b"12a", b"yz", b"q"] {
            assert_eq!(run(*a, s), run(*b.0, s));
            assert_eq!(run(*a, s), run(*b.1, s));
        }
    }
    // SAFETY: every code is live and freed once.
    unsafe {
        for c in codes.iter().chain(&out).chain(&more) {
            pcre2_code_free_8(*c);
        }
    }
}

// Negative: the caller's length bounds every read. A buffer cut short at
// any byte, its header still declaring the whole stream, is refused with
// nothing written; so is a header declaring more than the buffer holds,
// up to u64::MAX.
#[test]
fn decode_n_reads_only_the_callers_bytes() {
    let good = raw_stream();
    for k in 0..good.len() {
        let mut out = [ptr::null_mut(); 3];
        assert_eq!(
            decode_n(&mut out, &good[..k]),
            codes::ERROR_BADSERIALIZEDDATA,
            "{k}"
        );
        assert!(out.iter().all(|c| c.is_null()));
    }
    let len = good.len() as u64;
    for declared in [len + 1, isize::MAX as u64, isize::MAX as u64 + 1, u64::MAX] {
        let mut b = good.clone();
        b[20..28].copy_from_slice(&declared.to_le_bytes());
        let mut out = [ptr::null_mut(); 3];
        assert_eq!(
            decode_n(&mut out, &b),
            codes::ERROR_BADSERIALIZEDDATA,
            "{declared}"
        );
        assert!(out.iter().all(|c| c.is_null()));
    }
    // A foreign stream is refused after its magic word, a stream of
    // another width or version by its header.
    let mut out = [ptr::null_mut(); 1];
    assert_eq!(decode_n(&mut out, b"PCRE2\0\0\0"), codes::ERROR_BADMAGIC);
    let mut v2 = good.clone();
    v2[8] = 3;
    assert_eq!(decode_n(&mut out, &v2), codes::ERROR_BADMODE);
    let mut w16 = good;
    w16[12] = 2;
    assert_eq!(decode_n(&mut out, &w16), codes::ERROR_BADMODE);
    assert!(out[0].is_null());
}

// Negative: NULL arguments, bad counts and a length no buffer has are
// refused before anything is read.
#[test]
fn decode_n_argument_checks() {
    let stream = b"pcre3sz\0 not a real stream";
    let mut out = [ptr::null_mut(); 1];
    // SAFETY: NULL or valid pointers; a length past isize::MAX is refused
    // before the bytes are read.
    unsafe {
        let d =
            |o: *mut *mut Code, n, b, l| cg_pcre2_serialize_decode_n_8(o, n, b, l, ptr::null_mut());
        let s = stream.as_ptr();
        let l = stream.len();
        assert_eq!(d(ptr::null_mut(), 1, s, l), codes::ERROR_NULL);
        assert_eq!(d(out.as_mut_ptr(), 1, ptr::null(), l), codes::ERROR_NULL);
        assert_eq!(d(out.as_mut_ptr(), 0, s, l), codes::ERROR_BADDATA);
        assert_eq!(d(out.as_mut_ptr(), -1, s, l), codes::ERROR_BADDATA);
        let past = isize::MAX.unsigned_abs() + 1;
        assert_eq!(d(out.as_mut_ptr(), 1, s, past), codes::ERROR_BADDATA);
        assert_eq!(d(out.as_mut_ptr(), 1, s, usize::MAX), codes::ERROR_BADDATA);
        assert_eq!(d(out.as_mut_ptr(), 1, s, l), codes::ERROR_BADSERIALIZEDDATA);
        // A code passed as the general context.
        let code = compile(b"a", 0);
        let good = raw_stream();
        let rc = cg_pcre2_serialize_decode_n_8(
            out.as_mut_ptr(),
            1,
            good.as_ptr(),
            good.len(),
            code.cast(),
        );
        assert_eq!(rc, codes::ERROR_BADMAGIC);
        pcre2_code_free_8(code);
    }
    assert!(out[0].is_null());
}

/// `pcre2_match_8` of `code` on `subject` with a match data made from the
/// pattern: (rc, ovector pairs, first pair).
fn match_from_pattern(code: *const Code, subject: &[u8]) -> (i32, u32, [usize; 2]) {
    use crate::matching::{
        pcre2_get_ovector_count_8, pcre2_get_ovector_pointer_8, pcre2_match_8,
        pcre2_match_data_create_from_pattern_8, pcre2_match_data_free_8,
    };
    // SAFETY: a live code, a valid subject; the match data is freed once.
    unsafe {
        let md = pcre2_match_data_create_from_pattern_8(code, ptr::null_mut());
        assert!(!md.is_null());
        let pairs = pcre2_get_ovector_count_8(md);
        let rc = pcre2_match_8(
            code,
            subject.as_ptr(),
            subject.len(),
            0,
            0,
            md,
            ptr::null_mut(),
        );
        let ov = pcre2_get_ovector_pointer_8(md);
        let first = [*ov, *ov.add(1)];
        pcre2_match_data_free_8(md);
        (rc, pairs, first)
    }
}

/// Whether `code` (live) is a lazy decode's code not used yet.
fn pending(code: *const Code) -> bool {
    // SAFETY: a live code object.
    unsafe { code::pending_for_tests(code) }
}

/// Where the first code's pattern starts and the facts start in
/// [`raw_stream`]'s stream.
fn layout() -> (usize, usize) {
    let pattern = HEADER_LEN + 1 + serialize::CODE_FIXED_LEN;
    let facts = HEADER_LEN + 1 + 3 * serialize::CODE_FIXED_LEN + 18;
    (pattern, facts)
}

// A stream from this build decodes without a compile: each code is
// pending, its match data is sized from the stream's capture count, and
// its first match compiles it and registers it as the original's.
#[test]
fn decode_defers_each_compile_to_first_use() {
    let good = raw_stream();
    let mut out = [ptr::null_mut(); 3];
    assert_eq!(decode_into(&mut out, good.as_ptr()), 3);
    for c in out {
        assert!(pending(c));
    }
    // a(b+)c caseless: one group.
    let (rc, pairs, first) = match_from_pattern(out[0], b"xABBCx");
    assert_eq!((rc, pairs, first), (2, 2, [1, 5]));
    assert!(!pending(out[0]));
    assert_eq!(run(out[0], b"xabcx")[..4], [1, 4, 2, 3]);
    // The others still wait, and resolve (pattern_info's path) uses them.
    assert!(pending(out[1]));
    assert_eq!(run(out[1], b"a12")[..2], [1, 3]);
    assert!(!pending(out[1]));
    // A pending code's copy is a code of its own; freeing an unused one
    // forgets it.
    // SAFETY: live codes, each freed once.
    unsafe {
        let copy = code::pcre2_code_copy_8(out[2]);
        assert!(!copy.is_null());
        assert_eq!(match_from_pattern(copy, b"yz").0, 2);
        pcre2_code_free_8(copy);
        let mut again = [ptr::null_mut(); 1];
        assert_eq!(decode_into(&mut again, good.as_ptr()), 1);
        assert!(pending(again[0]));
        pcre2_code_free_8(again[0]);
        for c in out {
            pcre2_code_free_8(c);
        }
    }
}

// A bytewise copy of a pending code is at another address, so it is a
// copy: its use compiles and checks it as a copy's, and leaves the
// original pending.
#[test]
fn a_bytewise_copy_of_a_pending_code_is_a_copy() {
    let good = raw_stream();
    let mut out = [ptr::null_mut(); 3];
    assert_eq!(decode_into(&mut out, good.as_ptr()), 3);
    // SAFETY: a live code object.
    let len = unsafe { code::block_len_for_tests(out[0]) };
    let mut buf = vec![0u64; len.div_ceil(8)];
    // SAFETY: `len` bytes of the live block, into a buffer at least as
    // long that does not overlap it.
    unsafe { ptr::copy_nonoverlapping(out[0].cast::<u8>(), buf.as_mut_ptr().cast::<u8>(), len) };
    let copy: *mut Code = buf.as_mut_ptr().cast();
    assert!(!pending(copy));
    let (rc, pairs, first) = match_from_pattern(copy, b"xABBCx");
    assert_eq!((rc, pairs, first), (2, 2, [1, 5]));
    assert!(pending(out[0]));
    assert_eq!(match_from_pattern(out[0], b"xABBCx").0, 2);
    assert!(!pending(out[0]));
    for c in out {
        // SAFETY: live codes, each freed once.
        unsafe { pcre2_code_free_8(c) };
    }
}

// A corrupt bytewise copy of a pending code is refused as a copy is
// (PCRE2_ERROR_BADDATA, where first_use would give
// PCRE2_ERROR_BADSERIALIZEDDATA), and leaves the original pending. Its
// header is intact, so pcre2_code_free would hand it to the allocator,
// as any valid copy's; the buffer is not the allocator's, so it is not
// freed here (corrupt_copies_are_refused covers a forged header).
#[test]
fn a_corrupt_copy_of_a_pending_code_is_refused_as_a_copy() {
    let counts = Counts::default();
    let codes = three();
    // SAFETY: the counting allocator with a live Counts; every object is
    // live until freed once, and the copy is a buffer nothing frees.
    unsafe {
        let gc = pcre2_general_context_create_8(
            Some(MallocPtr(counting_malloc)),
            Some(FreePtr(counting_free)),
            counts.data(),
        );
        let mut bytes = ptr::null_mut();
        let mut size = 0usize;
        assert_eq!(
            pcre2_serialize_encode_8(codes.as_ptr().cast(), 3, &raw mut bytes, &raw mut size, gc),
            3
        );
        let mut out = [ptr::null_mut(); 3];
        assert_eq!(pcre2_serialize_decode_8(out.as_mut_ptr(), 3, bytes, gc), 3);
        assert!(pending(out[0]));
        let len = code::block_len_for_tests(out[0]);
        let mut buf = vec![0u64; len.div_ceil(8)];
        ptr::copy_nonoverlapping(out[0].cast::<u8>(), buf.as_mut_ptr().cast::<u8>(), len);
        *buf.as_mut_ptr().cast::<u8>().add(len - 1) ^= 0x80;
        let copy: *mut Code = buf.as_mut_ptr().cast();
        assert!(!pending(copy));
        assert_eq!(
            code::resolve(copy).map(|_| ()).unwrap_err(),
            codes::ERROR_BADDATA
        );
        assert!(pending(out[0]));
        let frees = counts.frees.get();
        for c in out {
            pcre2_code_free_8(c);
        }
        assert_eq!(counts.frees.get(), frees + 3);
        pcre2_serialize_free_8(bytes);
        pcre2_general_context_free_8(gc);
    }
    for c in codes {
        // SAFETY: live, freed once.
        unsafe { pcre2_code_free_8(c) };
    }
}

/// A stream of `patterns` from this build, freed of its codes.
fn stream_of(patterns: &[&[u8]]) -> Vec<u8> {
    let codes: Vec<*mut Code> = patterns.iter().map(|p| compile(p, 0)).collect();
    let (rc, bytes, size) = encode_all(&codes);
    assert_eq!(usize::try_from(rc).unwrap_or(0), codes.len());
    // SAFETY: encode returned `size` bytes at `bytes`.
    let v = unsafe { core::slice::from_raw_parts(bytes, size) }.to_vec();
    // SAFETY: each is live and freed once.
    unsafe {
        pcre2_serialize_free_8(bytes);
        for c in codes {
            pcre2_code_free_8(c);
        }
    }
    v
}

/// Code `k`'s name table and first bitmap in `stream`, as offsets.
fn fact_offsets(stream: &[u8], k: usize) -> (core::ops::Range<usize>, Option<usize>) {
    let p = serialize::parse_all_as::<u8>(stream).unwrap_or_else(|e| panic!("{e}"));
    assert!(p.same_build);
    let f = &p.facts[k];
    let start = f.names.as_ptr().addr() - stream.as_ptr().addr();
    let end = start + f.names.len();
    // The flag byte follows the names; the bitmap follows the flag.
    (start..end, f.bitmap.map(|_| end + 1))
}

/// Every use of the code `c` fails with PCRE2_ERROR_BADSERIALIZEDDATA,
/// and its copy is NULL.
fn refused(c: *const Code, what: &str) {
    for _ in 0..2 {
        assert_eq!(
            match_from_pattern(c, b"7ab").0,
            codes::ERROR_BADSERIALIZEDDATA,
            "{what}"
        );
    }
    let mut size = 0usize;
    // SAFETY: a live code and a writable size (PCRE2_INFO_SIZE, 22).
    let rc = unsafe { crate::info::pcre2_pattern_info_8(c, 22, (&raw mut size).cast()) };
    assert_eq!(rc, codes::ERROR_BADSERIALIZEDDATA, "{what}");
    // SAFETY: a live code.
    assert!(unsafe { code::pcre2_code_copy_8(c) }.is_null(), "{what}");
}

// Negative: a stream from this build whose pattern no longer compiles,
// or whose capture count, first bitmap or name table its compile does not
// give back, decodes; every use of that code is
// PCRE2_ERROR_BADSERIALIZEDDATA and its copy is NULL; the codes still
// free, and the stream's honest code works.
#[test]
fn a_lying_stream_fails_on_first_use() {
    let good = raw_stream();
    let (pattern, facts) = layout();
    assert_eq!(&good[pattern..pattern + 6], b"a(b+)c");
    // "a(b+)c" becomes "a(b+(c".
    let mut broken = good.clone();
    broken[pattern + 4] = b'(';
    // The first code's capture count: 1 becomes 0, or 3, the most a
    // pattern of 6 bytes can hold, which the decode takes and the first
    // use refuses; and 4, more than that, which the decode refuses.
    let mut counted = good.clone();
    assert_eq!(counted[facts + 8], 1);
    counted[facts + 8] = 0;
    let mut at_bound = good.clone();
    at_bound[facts + 8] = 3;
    let mut over = good.clone();
    over[facts + 8] = 4;
    let mut out = [ptr::null_mut(); 3];
    assert_eq!(
        decode_into(&mut out, over.as_ptr()),
        codes::ERROR_BADSERIALIZEDDATA
    );
    assert!(out.iter().all(|c| c.is_null()));
    for (what, s) in [
        ("pattern", broken),
        ("count", counted),
        ("count at the bound", at_bound),
    ] {
        let mut out = [ptr::null_mut(); 3];
        assert_eq!(decode_into(&mut out, s.as_ptr()), 3, "{what}");
        refused(out[0], what);
        assert_eq!(match_from_pattern(out[1], b"7").0, 1, "{what}");
        // SAFETY: each is live and freed once.
        unsafe {
            for c in out {
                pcre2_code_free_8(c);
            }
        }
    }
    // Facts the compile gives back only in the tail: `[0-9]+` has a first
    // bitmap, `(?<nm>a)b` a name table. Each forgery compiles and fails
    // only the tail comparison.
    let good = stream_of(&[b"[0-9]+", b"(?<nm>a)b"]);
    let (_, bitmap_at) = fact_offsets(&good, 0);
    let Some(bitmap_at) = bitmap_at else {
        panic!("[0-9]+ has no first bitmap");
    };
    let mut bitmap = good.clone();
    // The bit of 'a', which no digit sets.
    bitmap[bitmap_at + usize::from(b'a' / 8)] ^= 1 << (b'a' % 8);
    let (names, _) = fact_offsets(&good, 1);
    assert!(good[names.clone()].ends_with(b"nm\0"));
    let mut named = good.clone();
    // "nm" becomes "nn".
    named[names.end - 2] = b'n';
    for (what, s, liar, honest, subject) in [
        ("bitmap", bitmap, 0, 1, &b"ab"[..]),
        ("names", named, 1, 0, &b"7"[..]),
    ] {
        let mut out = [ptr::null_mut(); 2];
        assert_eq!(decode_into(&mut out, s.as_ptr()), 2, "{what}");
        refused(out[liar], what);
        assert!(match_from_pattern(out[honest], subject).0 > 0, "{what}");
        // SAFETY: each is live and freed once.
        unsafe {
            for c in out {
                pcre2_code_free_8(c);
            }
        }
    }
}

// Facts from another build are not used: the stream is recompiled on
// decode, so a pattern that no longer compiles is refused there.
#[test]
fn another_builds_stream_compiles_on_decode() {
    let good = raw_stream();
    let (pattern, facts) = layout();
    let mut other = good.clone();
    other[facts] ^= 1;
    let mut out = [ptr::null_mut(); 3];
    assert_eq!(decode_into(&mut out, other.as_ptr()), 3);
    for c in out {
        assert!(!pending(c));
    }
    assert_eq!(match_from_pattern(out[0], b"xABBCx").0, 2);
    // SAFETY: each is live and freed once.
    unsafe {
        for c in out {
            pcre2_code_free_8(c);
        }
    }
    other[pattern + 4] = b'(';
    let mut out = [ptr::null_mut(); 3];
    assert_eq!(
        decode_into(&mut out, other.as_ptr()),
        codes::ERROR_BADSERIALIZEDDATA
    );
    assert!(out.iter().all(|c| c.is_null()));
}

// A one-code stream, the form libselinux stores per regex, takes the
// vector-free path: from this build it decodes pending and matches; from
// another build it compiles on decode, and a pattern that no longer
// compiles is PCRE2_ERROR_BADSERIALIZEDDATA.
#[test]
fn one_code_stream_decodes_by_build() {
    let good = stream_of(&[b"a(b+)c"]);
    let pattern = HEADER_LEN + 1 + serialize::CODE_FIXED_LEN;
    let id = pattern + 6;
    let mut out = [ptr::null_mut(); 1];
    assert_eq!(decode_into(&mut out, good.as_ptr()), 1);
    assert!(pending(out[0]));
    assert_eq!(match_from_pattern(out[0], b"xabbcx").0, 2);
    assert!(!pending(out[0]));
    // SAFETY: live and freed once.
    unsafe { pcre2_code_free_8(out[0]) };
    let mut other = good.clone();
    other[id] ^= 1;
    let mut out = [ptr::null_mut(); 1];
    assert_eq!(decode_into(&mut out, other.as_ptr()), 1);
    assert!(!pending(out[0]));
    assert_eq!(match_from_pattern(out[0], b"xabbcx").0, 2);
    // SAFETY: live and freed once.
    unsafe { pcre2_code_free_8(out[0]) };
    other[pattern + 4] = b'(';
    let mut out = [ptr::null_mut(); 1];
    assert_eq!(
        decode_into(&mut out, other.as_ptr()),
        codes::ERROR_BADSERIALIZEDDATA
    );
    assert!(out[0].is_null());
}

// A stream of codes compiled with custom character tables decodes lazily
// too: each code's tail carries the tables block, which its first use
// compares with the compile's, so a match succeeds and the code stops
// being pending.
#[test]
fn custom_tables_decode_lazily() {
    use crate::context::{
        pcre2_compile_context_create_8, pcre2_compile_context_free_8, pcre2_set_character_tables_8,
    };
    let mut tables = cg_pcre2::tables::DEFAULT_TABLES;
    // A tables block that lower-cases 'Z' to 'q'.
    tables[usize::from(b'Z')] = b'q';
    let (mut rc, mut off) = (0, 0usize);
    // SAFETY: the context and codes are live until freed; `tables`
    // outlives the compiles, which copy it.
    let codes = unsafe {
        let cc = pcre2_compile_context_create_8(ptr::null_mut());
        assert_eq!(pcre2_set_character_tables_8(cc, tables.as_ptr()), 0);
        let mut v = Vec::new();
        for p in [&b"q"[..], b"a(b+)c"] {
            let c = pcre2_compile_8(p.as_ptr(), p.len(), 0, &raw mut rc, &raw mut off, cc);
            assert!(!c.is_null(), "compile {p:?}: {rc}");
            v.push(c);
        }
        pcre2_compile_context_free_8(cc);
        v
    };
    let (n, bytes, size) = encode_all(&codes);
    assert_eq!(n, 2);
    // SAFETY: encode returned `size` bytes at `bytes`.
    let stream = unsafe { core::slice::from_raw_parts(bytes, size) }.to_vec();
    // The tables follow the header, after a flag of 1.
    assert_eq!(stream[HEADER_LEN], 1);
    let mut out = [ptr::null_mut(); 2];
    assert_eq!(decode_into(&mut out, stream.as_ptr()), 2);
    for c in out {
        assert!(pending(c));
    }
    assert_eq!(match_from_pattern(out[0], b"xqx"), (1, 1, [1, 2]));
    assert_eq!(match_from_pattern(out[1], b"xabbcx"), (2, 2, [1, 5]));
    for c in out {
        assert!(!pending(c));
    }
    assert_eq!(
        match_from_pattern(out[0], b"xqx"),
        match_from_pattern(codes[0], b"xqx")
    );
    // SAFETY: each is live and freed once.
    unsafe {
        pcre2_serialize_free_8(bytes);
        for c in out.into_iter().chain(codes) {
            pcre2_code_free_8(c);
        }
    }
}

/// PCRE2_INFO_ALLOPTIONS of `code`.
fn all_options(code: *const Code) -> u32 {
    let mut all = 0u32;
    // SAFETY: a live code and a writable u32 (PCRE2_INFO_ALLOPTIONS, 0).
    let rc = unsafe { crate::info::pcre2_pattern_info_8(code, 0, (&raw mut all).cast()) };
    assert_eq!(rc, 0);
    all
}

// PCRE2_JIT_INVALID_UTF as a pending code's first use: pcre2_jit_compile
// resolves the code, which compiles and registers it, before the option
// swaps the registry's pattern. The code is then no longer pending, an
// invalid UTF-8 subject matches as on a compiled code, and
// PCRE2_INFO_ALLOPTIONS has PCRE2_MATCH_INVALID_UTF. Negative: a pending
// code of the same stream without the option refuses that subject.
#[test]
fn jit_invalid_utf_on_a_pending_code() {
    use crate::jit::{JIT_COMPLETE, JIT_INVALID_UTF, pcre2_jit_compile_8};
    use cg_pcre2::options::MATCH_INVALID_UTF;
    let stream = stream_of(&[b"(*UTF)ab", b"(*UTF)ab"]);
    let mut out = [ptr::null_mut(); 2];
    assert_eq!(decode_into(&mut out, stream.as_ptr()), 2);
    for c in out {
        assert!(pending(c));
    }
    let eager = compile(b"(*UTF)ab", 0);
    // SAFETY: live codes.
    unsafe {
        assert_eq!(
            pcre2_jit_compile_8(out[0], JIT_COMPLETE | JIT_INVALID_UTF),
            0
        );
        assert_eq!(
            pcre2_jit_compile_8(eager, JIT_COMPLETE | JIT_INVALID_UTF),
            0
        );
    }
    assert!(!pending(out[0]));
    // SAFETY: a live code.
    let re = unsafe { code::resolve(out[0]) }.map(|c| Arc::clone(c.regex()));
    let Ok(re) = re else { panic!("resolve") };
    assert_ne!(re.info_current().all_options & MATCH_INVALID_UTF, 0);
    assert_ne!(all_options(out[0]) & MATCH_INVALID_UTF, 0);
    assert_eq!(all_options(out[0]), all_options(eager));
    let lazy = match_from_pattern(out[0], b"\xffab");
    assert_eq!(lazy, (1, 1, [1, 3]));
    assert_eq!(lazy, match_from_pattern(eager, b"\xffab"));
    // The other code was never JIT-compiled: \xff is a UTF-8 error.
    assert!(match_from_pattern(out[1], b"\xffab").0 < 0);
    assert_eq!(all_options(out[1]) & MATCH_INVALID_UTF, 0);
    // SAFETY: each is live and freed once.
    unsafe {
        pcre2_code_free_8(eager);
        for c in out {
            pcre2_code_free_8(c);
        }
    }
}

/// Nanoseconds per `pcre2_match_data_create_from_pattern` and free of a
/// compiled code, on each of `threads` threads at once.
fn md_create_ns(code: *mut Code, threads: usize) -> u128 {
    use crate::matching::{pcre2_match_data_create_from_pattern_8, pcre2_match_data_free_8};
    const N: u32 = 200_000;
    let addr = code.expose_provenance();
    let start = std::time::Instant::now();
    std::thread::scope(|s| {
        for _ in 0..threads {
            s.spawn(move || {
                let c = ptr::with_exposed_provenance::<Code>(addr);
                for _ in 0..N {
                    // SAFETY: a live code; the match data is freed once.
                    unsafe {
                        pcre2_match_data_free_8(pcre2_match_data_create_from_pattern_8(
                            c,
                            ptr::null_mut(),
                        ))
                    };
                }
            });
        }
    });
    start.elapsed().as_nanos() / u128::from(N)
}

// Not a gate: how pending codes left by a lazy decode change
// pcre2_match_data_create_from_pattern of other codes across threads.
// `cargo test -p cg-pcre2-capi --lib md_create_with_pending -- --ignored
// --nocapture --test-threads=1`.
#[test]
#[ignore]
fn md_create_with_pending() {
    let code = compile(b"a(b)c", 0);
    let base: Vec<u128> = [1, 8].iter().map(|&t| md_create_ns(code, t)).collect();
    let good = raw_stream();
    let mut out = vec![ptr::null_mut(); 3 * 1000];
    for chunk in out.chunks_mut(3) {
        assert_eq!(decode_into(chunk, good.as_ptr()), 3);
    }
    let pending: Vec<u128> = [1, 8].iter().map(|&t| md_create_ns(code, t)).collect();
    println!(
        "ns per create+free: none pending 1 thread {} 8 threads {}; 3000 pending 1 thread {} 8 threads {}",
        base[0], base[1], pending[0], pending[1]
    );
    // SAFETY: each is live and freed once.
    unsafe {
        for c in out {
            pcre2_code_free_8(c);
        }
        pcre2_code_free_8(code);
    }
}

// A one-code stream from this build whose capture count is above what
// its pattern can hold (each group takes two bytes) is refused at decode.
#[test]
fn one_code_stream_capture_count_is_bounded() {
    let good = stream_of(&[b"a(b+)c"]);
    let count = HEADER_LEN + 1 + serialize::CODE_FIXED_LEN + 6 + 8;
    assert_eq!(good[count..count + 4], 1u32.to_le_bytes());
    for n in [4u32, 65536, u32::MAX] {
        let mut s = good.clone();
        s[count..count + 4].copy_from_slice(&n.to_le_bytes());
        let mut out = [ptr::null_mut(); 1];
        assert_eq!(
            decode_into(&mut out, s.as_ptr()),
            codes::ERROR_BADSERIALIZEDDATA,
            "{n}"
        );
        assert!(out[0].is_null());
    }
}

// An honest one-code stream whose capture count is the bound, `()()`'s 2
// groups in 4 bytes, decodes and matches.
#[test]
fn a_capture_count_at_the_bound_decodes() {
    let s = stream_of(&[b"()()"]);
    let mut out = [ptr::null_mut(); 1];
    assert_eq!(decode_into(&mut out, s.as_ptr()), 1);
    assert_eq!(match_from_pattern(out[0], b"x"), (3, 3, [0, 0]));
    // SAFETY: live and freed once.
    unsafe { pcre2_code_free_8(out[0]) };
}

/// Where code `k`'s capture count is in `stream`: before the name
/// table's 8-byte length.
fn count_at(stream: &[u8], k: usize) -> usize {
    fact_offsets(stream, k).0.start - 12
}

// Decoding fewer codes than a stream holds still checks every record's
// capture count: the second record's count is above its bound, and a
// decode of only the first code is refused with its slot untouched.
#[test]
fn a_partial_decode_checks_every_capture_count() {
    let good = stream_of(&[b"x", b"a(b+)c"]);
    let at = count_at(&good, 1);
    assert_eq!(good[at..at + 4], 1u32.to_le_bytes());
    let mut over = good.clone();
    over[at..at + 4].copy_from_slice(&4u32.to_le_bytes());
    let mark: *mut Code = ptr::dangling_mut();
    let mut out = [mark; 1];
    assert_eq!(
        decode_into(&mut out, over.as_ptr()),
        codes::ERROR_BADSERIALIZEDDATA
    );
    assert_eq!(out[0], mark);
    // The honest stream decodes its first code.
    let mut out = [ptr::null_mut(); 1];
    assert_eq!(decode_into(&mut out, good.as_ptr()), 1);
    // SAFETY: live and freed once.
    unsafe { pcre2_code_free_8(out[0]) };
}

/// `stream` with code `k`'s pattern grown to `len` bytes of `a`: its
/// length field and the header's total length are rewritten to match.
/// Nothing compiles the long pattern, so Miri runs this in seconds.
fn with_long_pattern(stream: &[u8], k: usize, len: usize) -> Vec<u8> {
    let p = serialize::parse_all_as::<u8>(stream).unwrap_or_else(|e| panic!("{e}"));
    let e = &p.entries[k];
    let at = e.pattern.as_ptr().addr() - stream.as_ptr().addr();
    let end = at + e.pattern.len();
    assert!(e.pattern.iter().all(|&b| b == b'a') && e.pattern.len() <= len);
    let mut v = Vec::with_capacity(stream.len() + len);
    v.extend_from_slice(&stream[..end]);
    v.resize(at + len, b'a');
    v.extend_from_slice(&stream[end..]);
    // The pattern length (u64) comes just before the pattern.
    v[at - 8..at].copy_from_slice(&(len as u64).to_le_bytes());
    // The header's total length is the u64 at offset 20.
    let total = v.len() as u64;
    v[20..28].copy_from_slice(&total.to_le_bytes());
    v
}

// A pattern of 131072 bytes has room for 65536 groups, so 65535, the
// group limit, is the binding bound: a stored count of 65535 decodes, and
// 65536 is refused at decode, in a one-code stream and as the second
// record of two. (A count at the bound that its compile does not give
// back is refused on first use: a_lying_stream_fails_on_first_use.)
#[test]
fn the_capture_count_ceiling_is_65535() {
    let len = 131_072;
    for (k, good) in [
        (0, with_long_pattern(&stream_of(&[b"a"]), 0, len)),
        (1, with_long_pattern(&stream_of(&[b"x", b"a"]), 1, len)),
    ] {
        let at = count_at(&good, k);
        assert_eq!(good[at..at + 4], 0u32.to_le_bytes());
        let mut ceiling = good.clone();
        ceiling[at..at + 4].copy_from_slice(&65535u32.to_le_bytes());
        let mut out = [ptr::null_mut(); 2];
        let n = k + 1;
        assert_eq!(
            decode_into(&mut out[..n], ceiling.as_ptr()),
            i32::try_from(n).unwrap_or(0),
            "{k}"
        );
        assert!(pending(out[k]), "{k}");
        // SAFETY: each is live and freed once.
        unsafe {
            for c in &out[..n] {
                pcre2_code_free_8(*c);
            }
        }
        let mut over = good.clone();
        over[at..at + 4].copy_from_slice(&65536u32.to_le_bytes());
        let mut out = [ptr::null_mut(); 2];
        assert_eq!(
            decode_into(&mut out[..n], over.as_ptr()),
            codes::ERROR_BADSERIALIZEDDATA,
            "{k}"
        );
        assert!(out.iter().all(|c| c.is_null()));
    }
}
