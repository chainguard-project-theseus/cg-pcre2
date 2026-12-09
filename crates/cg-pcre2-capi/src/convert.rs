//! The pattern conversion API (design 4.5), at every code-unit width
//! (design 4.9 rule 7).
//!
//! The convert context is real: create, copy and free use the general
//! context's allocator as the other contexts do (`context.rs`), and the
//! glob setters validate and store their values as upstream's.
//! `pcre2_pattern_convert` runs upstream's NULL checks, widens the pattern's
//! code units to `u32` and calls `cg_pcre2::convert` with the width, which
//! converts globs and POSIX basic and extended patterns into units of the
//! width; they are narrowed back on output. Caller buffers are written only through `OutBuf`. An
//! allocated result comes from the context's allocator behind a private
//! header, the substring blocks' scheme (design 5.3), so
//! `pcre2_converted_pattern_free` ignores NULL and foreign pointers. The
//! contexts' and the converted patterns' magic words name the width.

use core::ffi::{c_int, c_void};
use core::marker::PhantomData;
use core::ptr;

use cg_pcre2::codes;
use cg_pcre2::convert::{self, ConvertError, Settings};

#[cfg(verus_keep_ghost)]
use crate::context::context_rc;
use crate::context::{self, GeneralContext, memctl_of_in};
use crate::object::{self, CBuf, CObj, CSubject, Memctl, Object, OutBuf, vec_try_reserve};
use crate::substring;
use crate::width::{self, Unit};
use crate::{PCRE2_UNSET, Pcre2Size, guard};
use vstd::prelude::*;
use vstd::raw_ptr::PointsTo;

verus! {

/// `pcre2_convert_context` of code units `U`: opaque to C. The fields are
/// upstream's.
#[repr(C)]
#[derive(Clone, Debug)]
#[verifier::reject_recursive_types(U)]
pub struct ConvertContext<U = u8> {
    magic: u64,
    memctl: Memctl,
    glob_separator: u32,
    glob_escape: u32,
    unit: PhantomData<U>,
}

/// A separator `pcre2_set_glob_separator` accepts: `/`, `\` or `.`.
pub(crate) open spec fn glob_separator_ok(c: u32) -> bool {
    c == 0x2f || c == 0x5c || c == 0x2e
}

/// An escape `pcre2_set_glob_escape` accepts: 0 or ASCII punctuation
/// (`u8::is_ascii_punctuation`).
pub(crate) open spec fn glob_escape_ok(c: u32) -> bool {
    c == 0 || (0x21 <= c <= 0x2f) || (0x3a <= c <= 0x40) || (0x5b <= c <= 0x60) || (0x7b <= c <= 0x7e)
}

// Unit is crate-private and sealed, as is everything in this impl.
#[allow(private_bounds)]
impl<U: Unit> ConvertContext<U> {
    /// Upstream's `default_convert_context` (not Windows): separator `/`,
    /// escape `\`.
    fn new(memctl: Memctl) -> Self
        where Self: Object,
    {
        ConvertContext {
            magic: Self::MAGIC,
            memctl,
            glob_separator: 0x2f,
            glob_escape: 0x5c,
            unit: PhantomData,
        }
    }
}

/// `pcre2_set_glob_separator`'s body: `/`, `\` or `.`, and otherwise
/// `PCRE2_ERROR_BADDATA`, changing nothing.
fn set_glob_separator_in<U>(
    ccontext: *mut ConvertContext<U>,
    separator: u32,
    Tracked(obj): Tracked<&mut CObj<ConvertContext<U>>>,
) -> (r: c_int)
    where ConvertContext<U>: Object,
    requires
        old(obj).ptr() == ccontext,
    ensures
        r == context_rc(*old(obj), if glob_separator_ok(separator) { 0 } else { codes::ERROR_BADDATA }),
{
    match object::get_mut_in(ccontext, Tracked(obj)) {
        Ok(cx) => {
            if separator == 0x2f || separator == 0x5c || separator == 0x2e {
                cx.glob_separator = separator;
                0
            } else {
                codes::ERROR_BADDATA
            }
        },
        Err(rc) => rc,
    }
}

/// `pcre2_set_glob_escape`'s body: 0 or ASCII punctuation, and otherwise
/// `PCRE2_ERROR_BADDATA`, changing nothing.
// Comparisons, not `RangeInclusive::contains`: vstd states it only through `contains_spec`.
#[allow(clippy::manual_range_contains)]
fn set_glob_escape_in<U>(
    ccontext: *mut ConvertContext<U>,
    escape: u32,
    Tracked(obj): Tracked<&mut CObj<ConvertContext<U>>>,
) -> (r: c_int)
    where ConvertContext<U>: Object,
    requires
        old(obj).ptr() == ccontext,
    ensures
        r == context_rc(*old(obj), if glob_escape_ok(escape) { 0 } else { codes::ERROR_BADDATA }),
{
    match object::get_mut_in(ccontext, Tracked(obj)) {
        Ok(cx) => {
            let ok = escape == 0 || (0x21 <= escape && escape <= 0x2f) || (0x3a <= escape && escape <= 0x40)
                || (0x5b <= escape && escape <= 0x60) || (0x7b <= escape && escape <= 0x7e);
            if ok {
                cx.glob_escape = escape;
                0
            } else {
                codes::ERROR_BADDATA
            }
        },
        Err(rc) => rc,
    }
}

/// The body of `pcre2_convert_context_create`: NULL for a foreign general
/// context or no memory.
///
/// # Safety
///
/// As the exports below.
unsafe fn convert_context_create<U: Unit>(gcontext: *mut GeneralContext<U>) -> *mut ConvertContext<U>
    where ConvertContext<U>: Object, GeneralContext<U>: Object,
{
    guard(ptr::null_mut(), || {
        let g = gcontext.cast_const();
        // SAFETY: the caller contract is c_object's.
        match memctl_of_in(g, unsafe { object::c_object(g) }) {
            Ok(memctl) => object::into_raw(ConvertContext::<U>::new(memctl)),
            Err(_) => ptr::null_mut(),
        }
    })
}

/// The body of `pcre2_convert_context_copy`.
///
/// # Safety
///
/// As the exports below.
unsafe fn convert_context_copy<U: Unit>(ccontext: *mut ConvertContext<U>) -> *mut ConvertContext<U>
    where ConvertContext<U>: Object,
{
    // SAFETY: caller contract.
    unsafe { context::copy(ccontext.cast_const()) }
}

/// The body of `pcre2_convert_context_free`.
///
/// # Safety
///
/// As the exports below.
unsafe fn convert_context_free<U: Unit>(ccontext: *mut ConvertContext<U>)
    where ConvertContext<U>: Object,
{
    // SAFETY: caller contract.
    unsafe { context::free(ccontext) }
}

/// The body of `pcre2_set_glob_separator`.
///
/// # Safety
///
/// As the exports below.
unsafe fn set_glob_separator<U: Unit>(ccontext: *mut ConvertContext<U>, separator: u32) -> c_int
    where ConvertContext<U>: Object,
{
    guard(codes::ERROR_INTERNAL, || {
        // SAFETY: the caller contract is c_object_mut's.
        let obj = unsafe { object::c_object_mut(ccontext) };
        set_glob_separator_in(ccontext, separator, obj)
    })
}

/// The body of `pcre2_set_glob_escape`.
///
/// # Safety
///
/// As the exports below.
unsafe fn set_glob_escape<U: Unit>(ccontext: *mut ConvertContext<U>, escape: u32) -> c_int
    where ConvertContext<U>: Object,
{
    guard(codes::ERROR_INTERNAL, || {
        // SAFETY: the caller contract is c_object_mut's.
        let obj = unsafe { object::c_object_mut(ccontext) };
        set_glob_escape_in(ccontext, escape, obj)
    })
}

} // verus!

verus! {

// SAFETY: #[repr(C)], and the first field is the u64 magic word, set to
// MAGIC on creation and only ever changed by object::free.
unsafe impl<U: Unit> Object for ConvertContext<U> {
    // Its value is the bytes below; verified code only compares it
    // (verus/theorems/SH1.md, S-cr20).
    #[verifier::external_body]
    const MAGIC: u64 = width::magic(*b"pcre3vc", U::TAG);

    closed spec fn spec_memctl(&self) -> Memctl {
        self.memctl
    }

    fn memctl(&self) -> Memctl {
        self.memctl
    }
}

} // verus!

verus! {

/// Magic word of a `pcre2_pattern_convert` block of the width of `U`,
/// one of [`substring::block_kind`]'s.
#[verifier::allow_in_spec]
pub(crate) const fn converted_magic<U: Unit>() -> u64
    returns
        width::magic(*b"pcre3cp", U::TAG),
{
    width::magic(*b"pcre3cp", U::TAG)
}

/// The C caller's `buffer` and `blength` arguments of
/// `pcre2_pattern_convert` at one call: `blength` a read-writable
/// `size_t` holding `len0`; `buffer` NULL or a read-writable pointer
/// holding `buf0`, which is NULL or points to `len0` writable, aligned
/// units, apart from both, that nothing else accesses during the call.
// Ghost: ordinary builds keep the type but erase the code that reads it.
#[allow(dead_code)]
#[verifier::reject_recursive_types(U)]
pub(crate) tracked struct CConvertOut<U> {
    ghost buffer: *mut *mut U,
    ghost blength: *mut Pcre2Size,
    ghost len0: Pcre2Size,
    ghost buf0: *mut U,
}

impl<U> CConvertOut<U> {
    /// The `buffer` argument.
    pub(crate) closed spec fn buffer(self) -> *mut *mut U {
        self.buffer
    }

    /// The `blength` argument.
    pub(crate) closed spec fn blength(self) -> *mut Pcre2Size {
        self.blength
    }

    /// `*blength` at the call.
    pub(crate) closed spec fn len0(self) -> Pcre2Size {
        self.len0
    }

    /// `*buffer` at the call.
    pub(crate) closed spec fn buf0(self) -> *mut U {
        self.buf0
    }

    /// Trusted (S-cr11, the C contract above): with a non-NULL `buffer`,
    /// the length's and the pointer's permissions, and the token of the
    /// caller's buffer for the length it holds.
    pub(crate) axiom fn into_parts(tracked self) -> (tracked r: (PointsTo<Pcre2Size>, PointsTo<*mut U>, CBuf<U>))
        requires
            self.blength()@.addr != 0,
            self.buffer()@.addr != 0,
        ensures
            r.0.ptr() == self.blength() && r.0.is_init() && r.0.value() == self.len0(),
            r.1.ptr() == self.buffer() && r.1.is_init() && r.1.value() == self.buf0(),
            r.2.is(self.buf0(), self.len0()),
    ;

    /// Trusted (S-cr11): with a NULL `buffer`, the length's permission.
    pub(crate) axiom fn into_len(tracked self) -> (tracked r: PointsTo<Pcre2Size>)
        requires
            self.blength()@.addr != 0,
        ensures
            r.ptr() == self.blength() && r.is_init() && r.value() == self.len0(),
    ;

    /// The length's permission, and with a non-NULL `buffer` the
    /// pointer's and the caller's buffer's tokens.
    pub(crate) proof fn split(tracked self) -> (tracked r: (PointsTo<Pcre2Size>, Option<PointsTo<*mut U>>, Option<CBuf<U>>))
        requires
            self.blength()@.addr != 0,
        ensures
            r.0.ptr() == self.blength() && r.0.is_init() && r.0.value() == self.len0(),
            self.buffer()@.addr == 0 ==> r.1 is None && r.2 is None,
            self.buffer()@.addr != 0 ==> (r.1 matches Some(p) && p.ptr() == self.buffer() && p.is_init() && p.value() == self.buf0()),
            self.buffer()@.addr != 0 ==> (r.2 matches Some(c) && c.is(self.buf0(), self.len0())),
    {
        if self.buffer()@.addr != 0 {
            let tracked (l, b, c) = self.into_parts();
            (l, Some(b), Some(c))
        } else {
            (self.into_len(), None, None)
        }
    }
}

impl<U> object::CToken for CConvertOut<U> {
    type Args = (*mut *mut U, *mut Pcre2Size);

    open spec fn minted(self, args: (*mut *mut U, *mut Pcre2Size)) -> bool {
        self.buffer() == args.0 && self.blength() == args.1
    }
}

/// The token of `pcre2_pattern_convert`'s `buffer` and `blength`
/// (S-cr11), from [`object::c_mint`]. Only the `extern "C"` body calls
/// it, once, with its own arguments.
///
/// # Safety
///
/// The contract of [`CConvertOut`].
#[inline(always)]
unsafe fn c_convert_out<U>(buffer: *mut *mut U, blength: *mut Pcre2Size) -> (r: Tracked<CConvertOut<U>>)
    ensures
        r@.buffer() == buffer,
        r@.blength() == blength,
{
    // SAFETY: the caller contract above.
    unsafe { object::c_mint((buffer, blength)) }
}

/// The settings of a convert context, and the allocator for a converted
/// pattern: the context's, or libc's for NULL. `PCRE2_ERROR_BADMAGIC` for
/// a foreign context (upstream dereferences it).
fn context_of_in<U>(
    cvcontext: *const ConvertContext<U>,
    Tracked(obj): Tracked<&CObj<ConvertContext<U>>>,
) -> (r: Result<(Settings, Memctl), c_int>)
    where ConvertContext<U>: Object,
    requires
        obj.ptr() == cvcontext as *mut ConvertContext<U>,
    ensures
        cvcontext@.addr != 0 && obj.magic() != ConvertContext::<U>::MAGIC ==> r == Err::<(Settings, Memctl), c_int>(
            codes::ERROR_BADMAGIC,
        ),
{
    Ok(match object::get_opt_in(cvcontext, Tracked(obj))? {
        Some(cx) => (Settings { glob_separator: cx.glob_separator, glob_escape: cx.glob_escape }, cx.memctl),
        None => (Settings::default(), crate::context::DEFAULT_MEMCTL),
    })
}

/// The converter's units as code units of `U`. Every unit is a pattern
/// unit or ASCII, so it always fits; `PCRE2_ERROR_INTERNAL` otherwise.
fn narrow<U: Unit>(units: &[u32]) -> (r: Result<Vec<U>, ConvertError>)
    ensures
        r matches Ok(v) ==> v@.len() == units@.len(),
{
    let mut v: Vec<U> = Vec::new();
    if vec_try_reserve(&mut v, units.len()).is_err() {
        return Err(ConvertError::at_start(codes::ERROR_NOMEMORY));
    }
    let mut i = 0;
    while i < units.len()
        invariant
            v@.len() == i,
            i <= units@.len(),
        decreases units@.len() - i,
    {
        match U::from_value(units[i]) {
            Some(u) => v.push(u),
            None => return Err(ConvertError::at_start(codes::ERROR_INTERNAL)),
        }
        i += 1;
    }
    Ok(v)
}

/// The pattern's code units widened to `u32`, for the converter.
fn widen<U: Unit>(pat: &[U]) -> (r: Result<Vec<u32>, ConvertError>)
    ensures
        r matches Ok(v) ==> v@.len() == pat@.len(),
{
    let mut units: Vec<u32> = Vec::new();
    if vec_try_reserve(&mut units, pat.len()).is_err() {
        return Err(ConvertError::at_start(codes::ERROR_NOMEMORY));
    }
    let mut i = 0;
    while i < pat.len()
        invariant
            units@.len() == i,
            i <= pat@.len(),
        decreases pat@.len() - i,
    {
        units.push(pat[i].value());
        i += 1;
    }
    Ok(units)
}

/// `pcre2_pattern_convert` after upstream's NULL checks: the converted
/// length, or the error and its offset. The caller's buffer is written
/// only through its token; a new block only through its own, and its
/// pointer goes to `*buffer` only on success.
///
/// # Safety
///
/// `ps` is the pattern's token ([`object::c_subject`]'s contract), and the
/// buffer's permissions are those [`CConvertOut::into_parts`] gives.
#[allow(clippy::too_many_arguments)]
unsafe fn convert_units_in<U: Unit>(
    pattern: *const U,
    length: Pcre2Size,
    options: u32,
    buffer: *mut *mut U,
    cvcontext: *const ConvertContext<U>,
    blen: Pcre2Size,
    Tracked(ps): Tracked<&CSubject<U>>,
    Tracked(cx): Tracked<&CObj<ConvertContext<U>>>,
    Tracked(bp): Tracked<Option<PointsTo<*mut U>>>,
    Tracked(cbuf): Tracked<Option<CBuf<U>>>,
) -> (r: Result<usize, ConvertError>)
    where ConvertContext<U>: Object,
    requires
        ps.ptr() == pattern,
        ps.len() == length,
        pattern@.addr != 0 || length == 0,
        cx.ptr() == cvcontext as *mut ConvertContext<U>,
        buffer@.addr == 0 <==> bp is None,
        bp matches Some(p) ==> p.ptr() == buffer && p.is_init() && (p.value()@.addr != 0 ==> (cbuf matches Some(c) && c.is(p.value(), blen))),
{
    // Upstream checks the options before it measures the pattern.
    convert::check_options(options)?;
    let (settings, memctl) = match context_of_in(cvcontext, Tracked(cx)) {
        Ok(x) => x,
        Err(rc) => return Err(ConvertError::at_start(rc)),
    };
    // Upstream reads `*buffer` only after the option and context checks.
    let caller: *mut U = if buffer.is_null() {
        ptr::null_mut()
    } else {
        // SAFETY: `bp` is the buffer pointer's permission, from its token.
        unsafe { object::read_unaligned(buffer, Tracked(bp.tracked_borrow())) }
    };
    let pat: &[U] = if pattern.is_null() {
        &[]
    } else if length == PCRE2_UNSET {
        // SAFETY: with PCRE2_ZERO_TERMINATED the token's contract gives a
        // string ending in a zero unit (not NULL here).
        unsafe { object::c_subject_units(pattern, Tracked(ps)) }
    } else if width::byte_len::<U>(length).is_none() {
        // No buffer is that long; upstream would read past the end.
        return Err(ConvertError::at_start(codes::ERROR_PATTERN_STRING_TOO_LONG));
    } else {
        // SAFETY: the token's contract gives `length` readable, aligned
        // units at `pattern` (not NULL here), spanning at most isize::MAX
        // bytes (checked above).
        unsafe { object::c_subject_slice(pattern, length, Tracked(ps)) }
    };
    let units = widen(pat)?;

    // A NULL `buffer` asks for the length; a NULL `*buffer` for a new block.
    let limit = if caller.is_null() {
        None
    } else {
        Some(blen.saturating_sub(1))
    };
    let mut out: Vec<u32> = Vec::new();
    let result = convert::convert(units.as_slice(), options, U::WIDTH, &settings, limit, &mut out);

    if !caller.is_null() {
        // Upstream writes into the caller's buffer as it converts, so the
        // units written before an error stay there; `out` holds exactly
        // those, at most `blen - 1`.
        let narrowed = narrow::<U>(out.as_slice())?;
        let tracked c = cbuf.tracked_unwrap();
        // SAFETY: `c` is the caller's buffer's token.
        let mut buf = unsafe { OutBuf::from_c(caller, blen, Tracked(c)) };
        buf.extend(narrowed.as_slice());
        result?;
        return match buf.finish_nul(U::NUL) {
            Ok(n) => Ok(n),
            Err(_) => Err(ConvertError::at_start(codes::ERROR_NOMEMORY)),
        };
    }
    result?;
    let len = out.len();
    if buffer.is_null() {
        return Ok(len);
    }
    if len == usize::MAX {
        return Err(ConvertError::at_start(codes::ERROR_NOMEMORY));
    }
    let narrowed = narrow::<U>(out.as_slice())?;
    // The converted units and their zero unit, as bytes: the block's
    // header is a multiple of 8 bytes, so the units are aligned.
    let Some(size) = width::byte_len::<U>(len + 1) else {
        return Err(ConvertError::at_start(codes::ERROR_NOMEMORY));
    };
    let Some((block, Tracked(raw), Tracked(_fresh))) = substring::alloc_block(memctl, converted_magic::<U>(), size) else {
        return Err(ConvertError::at_start(codes::ERROR_NOMEMORY));
    };
    // SAFETY: the token is for the payload's `size` bytes, from
    // `alloc_block`, and the writer lives no longer than this call.
    let mut buf = unsafe { OutBuf::from_c(block, size, Tracked(substring::axiom_raw_cbuf(raw, block, size))) };
    buf.extend(substring::unit_bytes(narrowed.as_slice()));
    buf.extend(substring::unit_bytes(core::slice::from_ref(&U::NUL)));
    // The block and its tokens go to C with `block`;
    // pcre2_converted_pattern_free gives them back.
    let tracked mut p = bp.tracked_unwrap();
    // SAFETY: `p` is the buffer pointer's permission, from its token.
    unsafe { object::write_unaligned(buffer, block.cast::<U>(), Tracked(&mut p)) };
    Ok(len)
}

/// `pcre2_pattern_convert`'s body, in upstream's order: a NULL `blength`
/// is `PCRE2_ERROR_NULL`, writing nothing; a NULL pattern with a non-zero
/// length is `PCRE2_ERROR_NULL` with `*blength` set to 0; otherwise
/// `*blength` is the converted length, or the error's offset.
///
/// # Safety
///
/// The tokens are the arguments' own.
#[allow(clippy::too_many_arguments)]
unsafe fn pattern_convert_in<U: Unit>(
    pattern: *const U,
    length: Pcre2Size,
    options: u32,
    buffer: *mut *mut U,
    blength: *mut Pcre2Size,
    cvcontext: *const ConvertContext<U>,
    Tracked(ps): Tracked<&CSubject<U>>,
    Tracked(cx): Tracked<&CObj<ConvertContext<U>>>,
    Tracked(out): Tracked<CConvertOut<U>>,
) -> (r: c_int)
    where ConvertContext<U>: Object,
    requires
        ps.ptr() == pattern,
        ps.len() == length,
        cx.ptr() == cvcontext as *mut ConvertContext<U>,
        out.buffer() == buffer,
        out.blength() == blength,
    ensures
        blength@.addr == 0 ==> r == codes::ERROR_NULL,
        blength@.addr != 0 && pattern@.addr == 0 && length != 0 ==> r == codes::ERROR_NULL,
{
    if blength.is_null() {
        return codes::ERROR_NULL;
    }
    let tracked (mut len_perm, buf_perm, cbuf) = out.split();
    let (rc, value) = if pattern.is_null() && length != 0 {
        (codes::ERROR_NULL, 0)
    } else {
        // SAFETY: `len_perm` is the `size_t`'s permission, from its token.
        let blen = unsafe { object::read_unaligned(blength, Tracked(&len_perm)) };
        // SAFETY: the tokens are the arguments' own.
        match unsafe {
            convert_units_in(
                pattern, length, options, buffer, cvcontext, blen, Tracked(ps), Tracked(cx),
                Tracked(buf_perm), Tracked(cbuf),
            )
        } {
            Ok(len) => (0, len),
            Err(e) => (e.code, e.offset),
        }
    };
    // SAFETY: as for `blen`.
    unsafe { object::write_unaligned(blength, value, Tracked(&mut len_perm)) };
    rc
}

} // verus!

verus! {

/// The body of `pcre2_pattern_convert`.
///
/// # Safety
///
/// As the exports below.
unsafe fn pattern_convert<U: Unit>(
    pattern: *const U,
    length: Pcre2Size,
    options: u32,
    buffer: *mut *mut U,
    blength: *mut Pcre2Size,
    cvcontext: *mut ConvertContext<U>,
) -> c_int
    where ConvertContext<U>: Object,
{
    guard(codes::ERROR_INTERNAL, || {
        let cv = cvcontext.cast_const();
        // SAFETY: the caller contract is c_subject's, for the pattern.
        let ps = unsafe { object::c_subject(pattern, length) };
        // SAFETY: the caller contract is c_object's.
        let cx = unsafe { object::c_object(cv) };
        // SAFETY: the caller contract is c_convert_out's.
        let out = unsafe { c_convert_out(buffer, blength) };
        // SAFETY: the tokens are the arguments' own.
        unsafe { pattern_convert_in(pattern, length, options, buffer, blength, cv, ps, cx, out) }
    })
}

/// The body of `pcre2_converted_pattern_free`.
///
/// # Safety
///
/// As the exports below.
unsafe fn converted_pattern_free<U: Unit>(converted: *mut U) {
    guard((), || {
        let p = converted.cast::<u8>();
        // SAFETY: the caller contract is c_dealloc's (S-ce8): NULL or a
        // block from pcre2_pattern_convert, not used again.
        let tok = unsafe { object::c_dealloc(p as *mut c_void) };
        // SAFETY: `tok` is `p`'s c_dealloc token, minted just above.
        unsafe { substring::free_block::<U>(p, converted_magic::<U>(), tok) };
    })
}

} // verus!

width::exports! {
    /// `pcre2_convert_context *pcre2_convert_context_create(pcre2_general_context *gcontext)`
    ///
    /// Upstream's defaults; the block comes from `gcontext`'s allocator (libc's
    /// for NULL), which the context keeps. NULL for a foreign `gcontext` or no
    /// memory.
    ///
    /// # Safety
    ///
    /// `gcontext` is NULL or a live general context from this library.
    fn convert_context_create [
        pcre2_convert_context_create_8,
        pcre2_convert_context_create_16,
        pcre2_convert_context_create_32
    ] (gcontext: *mut GeneralContext<U>) -> *mut ConvertContext<U>;

    /// `pcre2_convert_context *pcre2_convert_context_copy(pcre2_convert_context *ccontext)`
    ///
    /// The copy's block comes from the context's own allocator. NULL for a
    /// NULL or foreign `ccontext` (upstream dereferences it), or no memory.
    ///
    /// # Safety
    ///
    /// `ccontext` is NULL or a live convert context from this library.
    fn convert_context_copy [
        pcre2_convert_context_copy_8,
        pcre2_convert_context_copy_16,
        pcre2_convert_context_copy_32
    ] (ccontext: *mut ConvertContext<U>) -> *mut ConvertContext<U>;

    /// `void pcre2_convert_context_free(pcre2_convert_context *ccontext)`
    ///
    /// NULL and foreign pointers are ignored.
    ///
    /// # Safety
    ///
    /// `ccontext` is NULL or a convert context from this library that is not
    /// used again.
    fn convert_context_free [
        pcre2_convert_context_free_8,
        pcre2_convert_context_free_16,
        pcre2_convert_context_free_32
    ] (ccontext: *mut ConvertContext<U>);

    /// `int pcre2_set_glob_separator(pcre2_convert_context *ccontext, uint32_t separator)`
    ///
    /// `/`, `\` or `.`; anything else is `PCRE2_ERROR_BADDATA` and changes
    /// nothing.
    ///
    /// # Safety
    ///
    /// `ccontext` is NULL or a live convert context from this library.
    fn set_glob_separator [
        pcre2_set_glob_separator_8,
        pcre2_set_glob_separator_16,
        pcre2_set_glob_separator_32
    ] (ccontext: *mut ConvertContext<U>, separator: u32) -> c_int;

    /// `int pcre2_set_glob_escape(pcre2_convert_context *ccontext, uint32_t escape)`
    ///
    /// 0 (no escape character) or an ASCII punctuation character, upstream's
    /// `globpunct`; anything else is `PCRE2_ERROR_BADDATA` and changes nothing.
    ///
    /// # Safety
    ///
    /// `ccontext` is NULL or a live convert context from this library.
    fn set_glob_escape [pcre2_set_glob_escape_8, pcre2_set_glob_escape_16, pcre2_set_glob_escape_32]
        (ccontext: *mut ConvertContext<U>, escape: u32) -> c_int;

    /// `int pcre2_pattern_convert(PCRE2_SPTR pattern, PCRE2_SIZE length, uint32_t options,
    ///   PCRE2_UCHAR **buffer, PCRE2_SIZE *blength, pcre2_convert_context *cvcontext)`
    ///
    /// Upstream's checks in its order: a NULL `pattern` (unless `length` is
    /// 0) or a NULL `blength` is `PCRE2_ERROR_NULL`; then the option word
    /// (`PCRE2_ERROR_BADOPTION`); then the pattern's UTF validity with
    /// `PCRE2_CONVERT_UTF`. Globs and POSIX basic and extended patterns are
    /// converted (`cg_pcre2::convert`). The result goes into the caller's
    /// buffer of `*blength` code units (`PCRE2_ERROR_NOMEMORY` if it does
    /// not fit), into a new block from the context's allocator when
    /// `*buffer` is NULL, or nowhere when `buffer` is NULL; `*blength` gets
    /// its length without the terminating zero. On failure `*blength` gets
    /// the error offset. Lengths and offsets are in code units of the
    /// width.
    ///
    /// What upstream leaves undefined is refused: a foreign `cvcontext` (or
    /// one of another width) is `PCRE2_ERROR_BADMAGIC`, and a `length`
    /// whose units would span more than `isize::MAX` bytes is error 188,
    /// both at offset 0, without reading the pattern.
    ///
    /// # Safety
    ///
    /// `blength` is NULL or points to a writable `PCRE2_SIZE`; `pattern` is
    /// NULL or points to `length` readable code units (a string ending in a
    /// zero unit for `PCRE2_ZERO_TERMINATED`); `buffer` is NULL or points
    /// to a readable and writable pointer that is NULL or points to
    /// `*blength` writable, aligned code units; `cvcontext` is NULL or a
    /// live convert context from this library.
    fn pattern_convert [pcre2_pattern_convert_8, pcre2_pattern_convert_16, pcre2_pattern_convert_32] (
        pattern: *const U,
        length: Pcre2Size,
        options: u32,
        buffer: *mut *mut U,
        blength: *mut Pcre2Size,
        cvcontext: *mut ConvertContext<U>,
    ) -> c_int;

    /// `void pcre2_converted_pattern_free(PCRE2_UCHAR *converted)`
    ///
    /// Returns a pattern from `pcre2_pattern_convert` to the allocator it came
    /// from. NULL, and pointers that are not converted patterns (their hidden
    /// header lacks its magic word, as substring blocks do), are ignored.
    ///
    /// # Safety
    ///
    /// `converted` is NULL or a block this library handed out, not used
    /// again.
    fn converted_pattern_free [
        pcre2_converted_pattern_free_8,
        pcre2_converted_pattern_free_16,
        pcre2_converted_pattern_free_32
    ] (converted: *mut U);
}

#[cfg(test)]
#[allow(clippy::multiple_unsafe_ops_per_block)]
mod tests;
