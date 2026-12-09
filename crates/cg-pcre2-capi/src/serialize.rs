//! `pcre2_serialize_*`: cg-pcre2's own stream format, recompiled on decode
//! (design 6 rule 10, `cg_pcre2::serialize`, ABI-002), at every code-unit
//! width (design 4.9 rule 7). The stream is bytes at every width, as
//! upstream's; its header names the width, and a stream of another width
//! is `PCRE2_ERROR_BADMODE`, as upstream.
//!
//! A stream handed to C sits in one block from the general context's
//! allocator (libc `malloc` for NULL), behind the header substring.rs's
//! blocks have ([`substring::alloc_block`]), which records the allocator,
//! as upstream stores its `pcre2_memctl` in front of the bytes.
//! `pcre2_serialize_free` finds the header just before the pointer it is
//! given, checks its magic word and returns the block to that allocator
//! ([`substring::free_block`]). The header's magic word names the kind and
//! the width, so a stream from another width's encoder, or a block of
//! another kind, is not freed.
//!
//! `pcre2_serialize_decode` takes no length. It reads the magic word, then
//! the rest of the fixed header, then exactly the total length the header
//! declares, and the safe decoder checks every record against that length.
//! So nothing past the length the stream itself declares is ever read, and
//! a libpcre2 stream is refused after its first 8 bytes. That length is the
//! stream's word, not the caller's: a forged cg-pcre2 header can declare more
//! bytes than the caller's buffer holds, as with libpcre2 (S-cr14).
//!
//! `cg_pcre2_serialize_decode_n` (ABI-035) takes the caller's length too. It
//! reads only those bytes, as one slice ([`object::c_subject_slice`],
//! `pcre2_compile`'s pattern contract), and the safe
//! [`serialize::stream_within_as`] refuses a header that declares more, so
//! a stream from outside the process cannot make it read past the caller's
//! buffer.

use core::ffi::c_int;
use std::sync::Arc;

use cg_pcre2::codes;
#[cfg(verus_keep_ghost)]
use cg_pcre2::serialize::le64;
use cg_pcre2::serialize::{self, HEADER_LEN, MAGIC};
use cg_pcre2::vm::CodeUnit;
use cg_pcre2::{Regex, Width};
use vstd::prelude::*;
use vstd::raw_ptr::ptr_mut_write;

#[cfg(verus_keep_ghost)]
use crate::code::CCode;
use crate::code::{self, Code, resolve_in};
use crate::context::{GeneralContext, memctl_of_in};
use crate::object::{self, CBuf, CObj, CSubject, Memctl, Object, OutBuf, vec_try_reserve};
use crate::substring;
use crate::width::{self, Unit};
use crate::{Pcre2Size, guard};

verus! {

/// The magic word of a stream block of the width of `U`, one of
/// [`substring::block_kind`]'s.
#[verifier::allow_in_spec]
pub(crate) const fn stream_magic<U: Unit>() -> u64
    returns
        width::magic(*b"pcre3sb", U::TAG),
{
    width::magic(*b"pcre3sb", U::TAG)
}

/// The C caller's `codes` array of `pcre2_serialize_encode` at one call:
/// `count` code pointers, each NULL or a live code object from this
/// library, unchanged during the call.
// Ghost: ordinary builds keep the type but erase the code that reads it.
#[allow(dead_code)]
#[verifier::reject_recursive_types(U)]
pub(crate) tracked struct CCodes<U> {
    ghost ptr: *const *const Code<U>,
    ghost entries: Seq<*const Code<U>>,
}

impl<U> CCodes<U> {
    /// The pointer C passed.
    pub(crate) closed spec fn ptr(self) -> *const *const Code<U> {
        self.ptr
    }

    /// The pointers the array holds.
    pub(crate) closed spec fn entries(self) -> Seq<*const Code<U>> {
        self.entries
    }

    /// Trusted (S-cr14, the C contract of `codes`): the token of entry
    /// `i`, a code pointer argument, borrowed with the array's.
    pub(crate) axiom fn code<'a>(tracked &'a self, i: int) -> (tracked r: &'a CCode<U>)
        requires
            0 <= i < self.entries().len(),
        ensures
            r.ptr() == self.entries()[i],
    ;
}

impl<U> object::CToken for &CCodes<U> {
    type Args = (*const *const Code<U>, usize);

    open spec fn minted(self, args: (*const *const Code<U>, usize)) -> bool {
        self.ptr() == args.0 && self.entries().len() == args.1
    }
}

/// The token of the `codes` array (S-cr14), from [`object::c_mint`]. Only
/// the `extern "C"` body calls it, once, with its own arguments.
///
/// # Safety
///
/// `codes` points to `count` pointers, each NULL or a live code object
/// from this library, unchanged while the token is borrowed.
#[inline(always)]
unsafe fn c_codes<'a, U>(codes: *const *const Code<U>, count: usize) -> (r: Tracked<&'a CCodes<U>>)
    ensures
        r@.ptr() == codes,
        r@.entries().len() == count,
{
    // SAFETY: the caller contract above.
    unsafe { object::c_mint((codes, count)) }
}

/// The `count` code pointers (`slice::from_raw_parts(codes, count)`).
///
/// Trusted (S-cr14): the token's contract; an `int32_t` count of pointers
/// is far below `isize::MAX` bytes.
///
/// # Safety
///
/// `tok` is the token of `codes` ([`c_codes`]'s contract).
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
unsafe fn codes_slice<U>(codes: *const *const Code<U>, count: usize, Tracked(tok): Tracked<&CCodes<U>>) -> (r: &[*const Code<U>])
    requires
        tok.ptr() == codes,
        tok.entries().len() == count,
        codes@.addr != 0,
    ensures
        r@ == tok.entries(),
{
    // SAFETY: the contract above.
    unsafe { core::slice::from_raw_parts(codes, count) }
}

/// The regexes, borrowed from the ones held (`held.iter().map(|re| &**re)`
/// into `regexes`).
///
/// Trusted (S-cr14): `Arc`'s deref, which vstd does not specify.
#[verifier::external_body]
#[inline(always)]
fn borrow_all<'a, U: CodeUnit>(held: &'a [Arc<Regex<U>>], regexes: &mut Vec<&'a Regex<U>>) {
    regexes.extend(held.iter().map(|re| &**re));
}

/// The stream in a fresh block from `memctl` ([`substring::alloc_block`],
/// with [`stream_magic`]), and its length; `PCRE2_ERROR_NOMEMORY` if the
/// size overflows, the allocation fails or it is not aligned for the
/// header. The stream is written only through the payload's token, into a
/// payload of exactly its length.
fn place_stream<U: Unit>(memctl: Memctl, stream: &[u8]) -> (r: Result<(*mut u8, usize), c_int>)
    ensures
        r matches Ok((p, n)) ==> p@.addr != 0 && n == stream@.len(),
        r matches Err(rc) ==> rc == codes::ERROR_NOMEMORY,
{
    let size = stream.len();
    let Some((block, Tracked(raw), Tracked(_fresh))) = substring::alloc_block(memctl, stream_magic::<U>(), size) else {
        return Err(codes::ERROR_NOMEMORY);
    };
    // SAFETY: the token is for the payload's `size` bytes, from
    // `alloc_block`, and the writer lives no longer than this call.
    let mut out = unsafe { OutBuf::from_c(block, size, Tracked(substring::axiom_raw_cbuf(raw, block, size))) };
    out.extend(stream);
    // The block and its tokens go to C with `block`;
    // pcre2_serialize_free gives them back.
    Ok((block, size))
}

/// Encodes after the argument checks: each code pointer is resolved (NULL
/// is `PCRE2_ERROR_NULL`, a foreign one `PCRE2_ERROR_BADMAGIC`), then the
/// general context (foreign: `PCRE2_ERROR_BADMAGIC`), and the stream goes
/// into a fresh block.
///
/// # Safety
///
/// `c` is the token of `codes` ([`c_codes`]'s contract).
// Verus does not support the iterator clippy asks for.
#[allow(clippy::needless_range_loop)]
unsafe fn encode_in<U: Unit>(
    codes: *const *const Code<U>,
    count: usize,
    gcontext: *const GeneralContext<U>,
    Tracked(c): Tracked<&CCodes<U>>,
    Tracked(g): Tracked<&CObj<GeneralContext<U>>>,
) -> (r: Result<(*mut u8, usize), c_int>)
    where GeneralContext<U>: Object,
    requires
        c.ptr() == codes,
        c.entries().len() == count,
        codes@.addr != 0,
        g.ptr() == gcontext as *mut GeneralContext<U>,
{
    // SAFETY: the caller contract above.
    let ptrs = unsafe { codes_slice(codes, count, Tracked(c)) };
    let mut held: Vec<Arc<Regex<U>>> = Vec::new();
    if vec_try_reserve(&mut held, count).is_err() {
        return Err(codes::ERROR_NOMEMORY);
    }
    let mut i = 0;
    while i < ptrs.len()
        invariant
            ptrs@ == c.entries(),
        decreases ptrs@.len() - i,
    {
        let p = ptrs[i];
        // Each entry is NULL or a live code object (the array's token);
        // resolve_in checks NULL and the magic word.
        let code = resolve_in(p, Tracked(c.code(i as int)))?;
        held.push(Arc::clone(code.regex()));
        i += 1;
    }
    let mut regexes: Vec<&Regex<U>> = Vec::new();
    if vec_try_reserve(&mut regexes, count).is_err() {
        return Err(codes::ERROR_NOMEMORY);
    }
    borrow_all(held.as_slice(), &mut regexes);
    let memctl = memctl_of_in(gcontext, Tracked(g))?;
    let stream = serialize::encode_facts_as(regexes.as_slice())?;
    place_stream::<U>(memctl, stream.as_slice())
}

/// The body of `pcre2_serialize_encode`, in upstream's order: a NULL
/// `codes`, `serialized_bytes` or `serialized_size` is `PCRE2_ERROR_NULL`,
/// a count below 1 `PCRE2_ERROR_BADDATA`, then [`encode_in`]'s; on success
/// the stream and its size are written through the out-pointers'
/// permissions, and on failure nothing is.
///
/// # Safety
///
/// As the exports below.
unsafe fn serialize_encode<U: Unit>(
    codes: *const *const Code<U>,
    number_of_codes: i32,
    serialized_bytes: *mut *mut u8,
    serialized_size: *mut Pcre2Size,
    gcontext: *mut GeneralContext<U>,
) -> i32
    where GeneralContext<U>: Object,
{
    guard(codes::ERROR_INTERNAL, || {
        if codes.is_null() || serialized_bytes.is_null() || serialized_size.is_null() {
            return codes::ERROR_NULL;
        }
        if number_of_codes < 1 {
            return codes::ERROR_BADDATA;
        }
        // At least 1, checked just above.
        #[allow(clippy::cast_sign_loss)]
        let count = number_of_codes as usize;
        let g = gcontext.cast_const();
        // SAFETY: the caller contract is c_codes': `count` code pointers.
        let c = unsafe { c_codes(codes, count) };
        // SAFETY: the caller contract is c_object's.
        let gt = unsafe { object::c_object(g) };
        // SAFETY: `c` is the array's token.
        match unsafe { encode_in(codes, count, g, c, gt) } {
            Ok((bytes, size)) => {
                // SAFETY: the caller contract is c_out's: writable, aligned.
                let Tracked(sb) = unsafe { object::c_out(serialized_bytes) };
                // SAFETY: as above.
                let Tracked(ss) = unsafe { object::c_out(serialized_size) };
                let tracked mut bp = sb.into_perm();
                ptr_mut_write(serialized_bytes, Tracked(&mut bp), bytes);
                let tracked mut sp = ss.into_perm();
                ptr_mut_write(serialized_size, Tracked(&mut sp), size);
                number_of_codes
            },
            Err(rc) => rc,
        }
    })
}

/// The C caller's `bytes` argument of the decode functions at one call:
/// at least 8 readable bytes holding `magic`; when that is cg-pcre2's magic,
/// a stream whose fixed header (`header`) and whole declared length are
/// readable, unchanged during the call.
// Ghost: ordinary builds keep the type but erase the code that reads it.
#[allow(dead_code)]
pub(crate) tracked struct CStream {
    ghost ptr: *const u8,
    ghost magic: [u8; 8],
    ghost header: [u8; HEADER_LEN],
}

impl CStream {
    /// The pointer C passed.
    pub(crate) closed spec fn ptr(self) -> *const u8 {
        self.ptr
    }

    /// Its first 8 bytes.
    pub(crate) closed spec fn magic(self) -> [u8; 8] {
        self.magic
    }

    /// Its fixed header, when the magic is cg-pcre2's.
    pub(crate) closed spec fn header(self) -> [u8; HEADER_LEN] {
        self.header
    }
}

impl object::CToken for &CStream {
    type Args = *const u8;

    open spec fn minted(self, bytes: *const u8) -> bool {
        self.ptr() == bytes
    }
}

/// The token of a stream argument (S-cr14), from [`object::c_mint`]. Only
/// an `extern "C"` body calls it, once, with its own argument.
///
/// # Safety
///
/// `bytes` is non-NULL and points to a stream from
/// `pcre2_serialize_encode` (or any readable buffer of at least 8 bytes
/// that does not start with cg-pcre2's magic), unchanged while the token is
/// borrowed.
#[inline(always)]
unsafe fn c_stream<'a>(bytes: *const u8) -> (r: Tracked<&'a CStream>)
    ensures
        r@.ptr() == bytes,
{
    // SAFETY: the caller contract above.
    unsafe { object::c_mint(bytes) }
}

/// The first 8 bytes (`bytes.cast::<[u8; 8]>().read_unaligned()`).
///
/// Trusted (S-cr14): the token's contract.
///
/// # Safety
///
/// `tok` is the token of `bytes` ([`c_stream`]'s contract).
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
unsafe fn read_magic(bytes: *const u8, Tracked(tok): Tracked<&CStream>) -> (r: [u8; 8])
    requires
        tok.ptr() == bytes,
        bytes@.addr != 0,
    ensures
        r == tok.magic(),
{
    // SAFETY: the contract above: the first 8 bytes are readable.
    unsafe { bytes.cast::<[u8; MAGIC.len()]>().read_unaligned() }
}

/// The fixed header (`bytes.cast::<[u8; HEADER_LEN]>().read_unaligned()`),
/// once the magic is cg-pcre2's.
///
/// Trusted (S-cr14): the token's contract.
///
/// # Safety
///
/// As [`read_magic`].
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
unsafe fn read_header(bytes: *const u8, Tracked(tok): Tracked<&CStream>) -> (r: [u8; HEADER_LEN])
    requires
        tok.ptr() == bytes,
        bytes@.addr != 0,
        tok.magic()@ == MAGIC@,
    ensures
        r == tok.header(),
{
    // SAFETY: the contract above: a cg-pcre2 stream starts with its whole
    // header.
    unsafe { bytes.cast::<[u8; HEADER_LEN]>().read_unaligned() }
}

/// The whole stream, exactly the length its header declares
/// (`slice::from_raw_parts(bytes, len)`).
///
/// Trusted (S-cr14): the token's contract: the stream is that long. That
/// is the caller's word for a stream it did not get from
/// `pcre2_serialize_encode`; `cg_pcre2_serialize_decode_n` does not take it.
///
/// # Safety
///
/// As [`read_magic`]; the slice lives no longer than the token's borrow.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
unsafe fn stream_slice(bytes: *const u8, len: usize, Tracked(tok): Tracked<&CStream>) -> (r: &[u8])
    requires
        tok.ptr() == bytes,
        bytes@.addr != 0,
        tok.magic()@ == MAGIC@,
        len == le64(tok.header()@, 20),
        len <= isize::MAX,
    ensures
        r@.len() == len,
{
    // SAFETY: the contract above; the decoder reads nothing beyond it.
    unsafe { core::slice::from_raw_parts(bytes, len) }
}

/// The stream at `bytes`, after reading its magic word and header:
/// exactly the total length it declares. A stream that is not cg-pcre2's is
/// refused after its first 8 bytes.
///
/// # Safety
///
/// As [`stream_slice`].
unsafe fn stream_in<U: Unit>(bytes: *const u8, Tracked(tok): Tracked<&CStream>) -> (r: Result<&[u8], c_int>)
    requires
        tok.ptr() == bytes,
        bytes@.addr != 0,
    ensures
        tok.magic()@ != MAGIC@ ==> (r matches Err(e) && e == codes::ERROR_BADMAGIC),
        r matches Ok(s) ==> s@.len() == le64(tok.header()@, 20),
{
    // SAFETY: the caller contract above.
    let magic = unsafe { read_magic(bytes, Tracked(tok)) };
    serialize::check_magic(&magic)?;
    // SAFETY: as above; the magic is cg-pcre2's.
    let header = unsafe { read_header(bytes, Tracked(tok)) };
    let header = serialize::parse_header_as::<U>(&header)?;
    if header.total_len > isize::MAX as u64 {
        return Err(codes::ERROR_BADSERIALIZEDDATA);
    }
    // At most isize::MAX, checked just above.
    #[allow(clippy::cast_possible_truncation)]
    let len = header.total_len as usize;
    // SAFETY: as above; `len` is the header's declared length.
    Ok(unsafe { stream_slice(bytes, len, Tracked(tok)) })
}

/// A code object for `re`, from `memctl` (`code::create`, CR11).
#[inline(always)]
pub(crate) fn create_code<U: Unit>(re: Regex<U>, memctl: Memctl) -> Result<*mut Code<U>, c_int> {
    code::create(Arc::new(re), memctl)
}

/// Frees a code object [`create_code`] made and never handed out, through
/// its width's `pcre2_code_free`.
///
/// Trusted (S-ce10): `pcre2_code_free` on a code object this call owns.
///
/// # Safety
///
/// `c` is from [`create_code`] or `code::create_pending`, not yet handed
/// out, and not used after.
#[verifier::external_body]
#[inline(always)]
unsafe fn free_code<U: Unit>(c: *mut Code<U>) {
    // Each arm is taken only for its own width, so the cast is the
    // identity.
    match U::WIDTH {
        // SAFETY: from create in decode, never handed out; U is u8.
        Width::W8 => unsafe { code::pcre2_code_free_8(c.cast()) },
        // SAFETY: as above; U is u16.
        Width::W16 => unsafe { code::pcre2_code_free_16(c.cast()) },
        // SAFETY: as above; U is u32.
        Width::W32 => unsafe { code::pcre2_code_free_32(c.cast()) },
    }
}

/// Frees every code object of `out`.
///
/// # Safety
///
/// Each of `out` is from [`create_code`] or `code::create_pending`, not yet
/// handed out, and none is used after.
unsafe fn free_codes<U: Unit>(out: Vec<*mut Code<U>>) {
    let mut i = 0;
    while i < out.len()
        decreases out@.len() - i,
    {
        // SAFETY: the caller contract above, for this entry.
        unsafe { free_code(out[i]) };
        i += 1;
    }
}

/// Code objects a decode made, not yet handed to C: one stream's single
/// code without a vector, or a vector of them.
#[verifier::reject_recursive_types(U)]
enum Decoded<U> {
    One(*mut Code<U>),
    Many(Vec<*mut Code<U>>),
}

impl<U> Decoded<U> {
    /// How many code objects there are.
    spec fn count(&self) -> nat {
        match self {
            Decoded::One(_) => 1,
            Decoded::Many(v) => v@.len(),
        }
    }

    /// [`Decoded::count`].
    fn len(&self) -> (r: usize)
        ensures
            r == self.count(),
    {
        match self {
            Decoded::One(_) => 1,
            Decoded::Many(v) => v.len(),
        }
    }
}

/// Frees every code object of `d`.
///
/// # Safety
///
/// As [`free_codes`], for each of `d`.
unsafe fn free_decoded<U: Unit>(d: Decoded<U>) {
    match d {
        // SAFETY: the caller contract above.
        Decoded::One(c) => unsafe { free_code(c) },
        // SAFETY: the caller contract above.
        Decoded::Many(v) => unsafe { free_codes(v) },
    }
}

/// Decodes after the argument checks: the codes, not yet handed to C, at
/// most `max` of them; on failure nothing is left allocated.
///
/// # Safety
///
/// As [`stream_in`].
unsafe fn decode_in<U: Unit>(
    max: usize,
    bytes: *const u8,
    gcontext: *const GeneralContext<U>,
    Tracked(s): Tracked<&CStream>,
    Tracked(g): Tracked<&CObj<GeneralContext<U>>>,
) -> (r: Result<Decoded<U>, c_int>)
    where GeneralContext<U>: Object,
    requires
        s.ptr() == bytes,
        bytes@.addr != 0,
        g.ptr() == gcontext as *mut GeneralContext<U>,
    ensures
        r matches Ok(d) ==> d.count() <= max,
{
    let memctl = memctl_of_in(gcontext, Tracked(g))?;
    // SAFETY: the caller contract above.
    let stream = unsafe { stream_in::<U>(bytes, Tracked(s)) }?;
    decode_stream(max, stream, memctl)
}

/// [`decode_in`] over the caller's `len` bytes at `bytes`: only those are
/// read, and a stream whose header declares more is
/// `PCRE2_ERROR_BADSERIALIZEDDATA` ([`serialize::stream_within_as`]).
///
/// # Safety
///
/// `s` is the token of the `len` bytes at `bytes` ([`object::c_subject`]'s
/// contract).
unsafe fn decode_n_in<U: Unit>(
    max: usize,
    bytes: *const u8,
    len: usize,
    gcontext: *const GeneralContext<U>,
    Tracked(s): Tracked<&CSubject<u8>>,
    Tracked(g): Tracked<&CObj<GeneralContext<U>>>,
) -> (r: Result<Decoded<U>, c_int>)
    where GeneralContext<U>: Object,
    requires
        s.ptr() == bytes,
        s.len() == len,
        bytes@.addr != 0,
        len * size_of::<u8>() <= isize::MAX,
        g.ptr() == gcontext as *mut GeneralContext<U>,
    ensures
        r matches Ok(d) ==> d.count() <= max,
{
    let memctl = memctl_of_in(gcontext, Tracked(g))?;
    // SAFETY: the caller contract above, with a span within a slice's
    // limit.
    let buf = unsafe { object::c_subject_slice(bytes, len, Tracked(s)) };
    let stream = serialize::stream_within_as::<U>(buf)?;
    decode_stream(max, stream, memctl)
}

/// The first `max` codes of `stream` as code objects from `memctl`, not
/// yet handed to C; on failure nothing is left allocated. A stream with
/// facts from this build is decoded lazily ([`code::create_pending`],
/// [`decode_lazy`]); any other is recompiled now. A stream of one code,
/// as libselinux writes each regex, is parsed without vectors
/// ([`serialize::parse_one_as`]).
#[allow(clippy::collapsible_if)] // Verus does not take `if let` chains.
fn decode_stream<U: Unit>(max: usize, stream: &[u8], memctl: Memctl) -> (r: Result<Decoded<U>, c_int>)
    ensures
        r matches Ok(d) ==> d.count() <= max,
{
    if max >= 1 {
        if let Some(one) = serialize::parse_one_as::<U>(stream)? {
            if one.same_build {
                let c = code::create_pending::<U>(&one.entry, &one.facts, memctl)?;
                return Ok(Decoded::One(c));
            }
        }
    }
    let parsed = serialize::parse_all_as::<U>(stream)?;
    if parsed.same_build && parsed.facts.len() == parsed.entries.len() {
        return Ok(Decoded::Many(decode_lazy(max, &parsed, memctl)?));
    }
    let regexes = serialize::decode_as::<U>(stream, max)?;
    let mut out: Vec<*mut Code<U>> = Vec::new();
    if vec_try_reserve(&mut out, regexes.len()).is_err() {
        return Err(codes::ERROR_NOMEMORY);
    }
    let ghost n = regexes@.len();
    for re in it: regexes
        invariant
            out@.len() == it.index(),
            it.seq().len() == n,
            n <= max,
    {
        let Ok(code) = create_code(re, memctl) else {
            // SAFETY: each of `out` is from create_code, not handed out.
            unsafe { free_codes(out) };
            return Err(codes::ERROR_NOMEMORY);
        };
        out.push(code);
    }
    Ok(Decoded::Many(out))
}

/// [`decode_stream`] for a stream with facts from this build
/// (verus/theorems/LD1.md): each code object is made from its record and
/// facts ([`code::create_pending`]) without a compile, and its pattern is
/// compiled and checked against them on first use. Every record's capture
/// count is checked ([`code::captures_fit`]) before anything is made,
/// including the records past `max`.
fn decode_lazy<U: Unit>(max: usize, parsed: &serialize::Parsed, memctl: Memctl) -> (r: Result<Vec<*mut Code<U>>, c_int>)
    requires
        parsed.facts@.len() == parsed.entries@.len(),
    ensures
        r matches Ok(v) ==> v@.len() <= max,
{
    let mut j = 0;
    while j < parsed.entries.len()
        invariant
            parsed.facts@.len() == parsed.entries@.len(),
            j <= parsed.entries@.len(),
        decreases parsed.entries@.len() - j,
    {
        if !code::captures_fit(&parsed.entries[j], &parsed.facts[j]) {
            return Err(codes::ERROR_BADSERIALIZEDDATA);
        }
        j += 1;
    }
    let n = if parsed.entries.len() <= max { parsed.entries.len() } else { max };
    let mut out: Vec<*mut Code<U>> = Vec::new();
    if vec_try_reserve(&mut out, n).is_err() {
        return Err(codes::ERROR_NOMEMORY);
    }
    let mut k = 0;
    while k < n
        invariant
            n <= max,
            n <= parsed.entries@.len(),
            parsed.facts@.len() == parsed.entries@.len(),
            k <= n,
            out@.len() == k,
        decreases n - k,
    {
        let e = &parsed.entries[k];
        let f = &parsed.facts[k];
        match code::create_pending::<U>(e, f, memctl) {
            Ok(c) => out.push(c),
            Err(rc) => {
                // SAFETY: each of `out` is from create_pending, not handed out.
                unsafe { free_codes(out) };
                return Err(rc);
            },
        }
        k += 1;
    }
    Ok(out)
}

/// The body of `pcre2_serialize_decode`.
///
/// # Safety
///
/// As the exports below.
unsafe fn serialize_decode<U: Unit>(
    codes: *mut *mut Code<U>,
    number_of_codes: i32,
    bytes: *const u8,
    gcontext: *mut GeneralContext<U>,
) -> i32 {
    guard(codes::ERROR_INTERNAL, || {
        if codes.is_null() || bytes.is_null() {
            return codes::ERROR_NULL;
        }
        let Ok(max) = usize::try_from(number_of_codes) else {
            return codes::ERROR_BADDATA;
        };
        if max == 0 {
            return codes::ERROR_BADDATA;
        }
        let g = gcontext.cast_const();
        // SAFETY: the caller contract is c_stream's.
        let s = unsafe { c_stream(bytes) };
        // SAFETY: the caller contract is c_object's.
        let gt = unsafe { object::c_object(g) };
        // SAFETY: `s` is the stream's token.
        let decoded = match unsafe { decode_in(max, bytes, g, s, gt) } {
            Ok(d) => d,
            Err(rc) => return rc,
        };
        // SAFETY: the caller contract is c_buffer's: `codes` (not NULL)
        // has room for number_of_codes pointers.
        let buf = unsafe { object::c_buffer(codes, max) };
        // SAFETY: `buf` is the array's token; `decoded` is from decode_in.
        unsafe { hand_out(codes, decoded, buf) }
    })
}

/// Stores `decoded` in the caller's array and returns how many there are;
/// `PCRE2_ERROR_INTERNAL`, with every code freed, when their span is past
/// a slice's limit (which an `i32` count cannot reach on a 64-bit target).
///
/// # Safety
///
/// `buf` is the token of `codes`, with a slot for each of `decoded`
/// ([`object::c_buffer`]'s contract), and each of `decoded` is from
/// [`create_code`], not yet handed out.
unsafe fn hand_out<U: Unit>(
    codes: *mut *mut Code<U>,
    decoded: Decoded<U>,
    Tracked(buf): Tracked<CBuf<*mut Code<U>>>,
) -> i32
    requires
        buf.ptr() == codes,
        codes@.addr != 0,
        decoded.count() <= buf.len(),
{
    let n = decoded.len();
    if width::byte_len::<*mut Code<U>>(n).is_none() {
        // SAFETY: the caller contract above: not handed out.
        unsafe { free_decoded(decoded) };
        return codes::ERROR_INTERNAL;
    }
    // SAFETY: `buf` is the array's token, and n entries of it,
    // within a slice's limit (checked above).
    let slots = unsafe { object::c_slice(codes, n, Tracked(buf)) };
    match decoded {
        Decoded::One(c) => slots.copy_from_slice(&[c]),
        Decoded::Many(v) => slots.copy_from_slice(v.as_slice()),
    }
    // At most the slots, the caller's number_of_codes, an i32.
    #[allow(clippy::cast_possible_truncation, clippy::cast_possible_wrap)]
    let rc = n as i32;
    rc
}

/// The body of `cg_pcre2_serialize_decode_n`: `pcre2_serialize_decode`'s
/// checks, in its order, then a `length` past `isize::MAX` (no buffer is
/// that long) is `PCRE2_ERROR_BADDATA`; only the `length` bytes at `bytes`
/// are read ([`decode_n_in`]).
///
/// # Safety
///
/// As the exports below.
unsafe fn serialize_decode_n<U: Unit>(
    codes: *mut *mut Code<U>,
    number_of_codes: i32,
    bytes: *const u8,
    length: Pcre2Size,
    gcontext: *mut GeneralContext<U>,
) -> i32 {
    guard(codes::ERROR_INTERNAL, || {
        if codes.is_null() || bytes.is_null() {
            return codes::ERROR_NULL;
        }
        let Ok(max) = usize::try_from(number_of_codes) else {
            return codes::ERROR_BADDATA;
        };
        if max == 0 || width::byte_len::<u8>(length).is_none() {
            return codes::ERROR_BADDATA;
        }
        let g = gcontext.cast_const();
        // SAFETY: the caller contract is c_subject's: `length` readable
        // bytes at `bytes`.
        let s = unsafe { object::c_subject(bytes, length) };
        // SAFETY: the caller contract is c_object's.
        let gt = unsafe { object::c_object(g) };
        // SAFETY: `s` is the bytes' token.
        let decoded = match unsafe { decode_n_in(max, bytes, length, g, s, gt) } {
            Ok(d) => d,
            Err(rc) => return rc,
        };
        // SAFETY: the caller contract is c_buffer's: `codes` (not NULL)
        // has room for number_of_codes pointers.
        let buf = unsafe { object::c_buffer(codes, max) };
        // SAFETY: `buf` is the array's token; `decoded` is from decode_n_in.
        unsafe { hand_out(codes, decoded, buf) }
    })
}


/// The body of `pcre2_serialize_get_number_of_codes`: NULL is
/// `PCRE2_ERROR_NULL`, a foreign magic word `PCRE2_ERROR_BADMAGIC`, and
/// otherwise the header's count or its error.
///
/// # Safety
///
/// As the exports below.
unsafe fn serialize_get_number_of_codes<U: Unit>(bytes: *const u8) -> i32 {
    guard(codes::ERROR_INTERNAL, || {
        if bytes.is_null() {
            return codes::ERROR_NULL;
        }
        // SAFETY: the caller contract is c_stream's.
        let tok = unsafe { c_stream(bytes) };
        // SAFETY: `tok` is the stream's token.
        let magic = unsafe { read_magic(bytes, tok) };
        if let Err(rc) = serialize::check_magic(&magic) {
            return rc;
        }
        // SAFETY: as above; the magic is cg-pcre2's.
        let header = unsafe { read_header(bytes, tok) };
        match serialize::parse_header_as::<U>(&header) {
            Ok(h) => {
                if h.code_count > i32::MAX as u32 {
                    codes::ERROR_BADSERIALIZEDDATA
                } else {
                    // At most i32::MAX, checked just above.
                    #[allow(clippy::cast_possible_wrap)]
                    let n = h.code_count as i32;
                    n
                }
            },
            Err(rc) => rc,
        }
    })
}

/// The body of `pcre2_serialize_free`: NULL, and a pointer whose header
/// lacks the stream magic of the width, are ignored; otherwise the block
/// goes back to its allocator ([`substring::free_block`]).
///
/// # Safety
///
/// As the exports below.
unsafe fn serialize_free<U: Unit>(bytes: *mut u8) {
    guard((), || {
        // SAFETY: the caller contract is c_dealloc's (S-ce8): NULL or a
        // stream from pcre2_serialize_encode, not used again.
        let tok = unsafe { object::c_dealloc(bytes as *mut core::ffi::c_void) };
        // SAFETY: `tok` is `bytes`' c_dealloc token, minted just above.
        unsafe { substring::free_block::<U>(bytes, stream_magic::<U>(), tok) };
    })
}

} // verus!

width::exports! {
    /// `int32_t pcre2_serialize_encode(const pcre2_code **codes, int32_t number_of_codes,
    ///   uint8_t **serialized_bytes, PCRE2_SIZE *serialized_size, pcre2_general_context *gcontext)`
    ///
    /// Upstream's checks, in its order: a NULL `codes`, `serialized_bytes`
    /// or `serialized_size` is `PCRE2_ERROR_NULL`, a count below 1
    /// `PCRE2_ERROR_BADDATA`, then per code NULL (`PCRE2_ERROR_NULL`) or a
    /// pointer without the code magic word of the width
    /// (`PCRE2_ERROR_BADMAGIC`), then differing character tables
    /// (`PCRE2_ERROR_MIXEDTABLES`). A foreign general context is
    /// `PCRE2_ERROR_BADMAGIC`, an allocation failure
    /// `PCRE2_ERROR_NOMEMORY`. On success the count is returned and the
    /// stream (bytes, naming the width in its header) and its size in
    /// bytes are stored; on failure nothing is written.
    ///
    /// # Safety
    ///
    /// `codes` points to `number_of_codes` pointers, each NULL or a live code
    /// object from this library; `serialized_bytes` and `serialized_size` are
    /// NULL or writable; `gcontext` is NULL or a live general context.
    fn serialize_encode [
        pcre2_serialize_encode_8,
        pcre2_serialize_encode_16,
        pcre2_serialize_encode_32
    ] (
        codes: *const *const Code<U>,
        number_of_codes: i32,
        serialized_bytes: *mut *mut u8,
        serialized_size: *mut Pcre2Size,
        gcontext: *mut GeneralContext<U>,
    ) -> i32;

    /// `int32_t pcre2_serialize_decode(pcre2_code **codes, int32_t number_of_codes,
    ///   const uint8_t *bytes, pcre2_general_context *gcontext)`
    ///
    /// Recompiles the first `number_of_codes` codes of the stream (all of them
    /// if it holds fewer) into new code objects from the general context's
    /// allocator, stores them in `codes` and returns how many. Errors, as
    /// upstream: `PCRE2_ERROR_NULL` for a NULL `codes` or `bytes`,
    /// `PCRE2_ERROR_BADDATA` for a count below 1, `PCRE2_ERROR_BADMAGIC`
    /// for a stream that is not cg-pcre2's (any libpcre2 stream) or a foreign
    /// general context, `PCRE2_ERROR_BADMODE` for another format version or
    /// a stream of another code unit width, `PCRE2_ERROR_BADSERIALIZEDDATA`
    /// for a corrupt stream and `PCRE2_ERROR_NOMEMORY` for an allocation
    /// failure. On failure `codes` is not written and nothing is left
    /// allocated.
    ///
    /// # Safety
    ///
    /// `codes` is NULL or has room for `number_of_codes` pointers; `bytes` is
    /// NULL or a stream from `pcre2_serialize_encode` (a libpcre2 stream,
    /// which is at least 8 bytes long, is refused after its magic word);
    /// `gcontext` is NULL or a live general context. The stream's own header
    /// says how many bytes are read, so a stream from outside the process
    /// belongs in `cg_pcre2_serialize_decode_n`.
    fn serialize_decode [
        pcre2_serialize_decode_8,
        pcre2_serialize_decode_16,
        pcre2_serialize_decode_32
    ] (
        codes: *mut *mut Code<U>,
        number_of_codes: i32,
        bytes: *const u8,
        gcontext: *mut GeneralContext<U>,
    ) -> i32;

    /// `int32_t cg_pcre2_serialize_decode_n(pcre2_code **codes, int32_t number_of_codes,
    ///   const uint8_t *bytes, PCRE2_SIZE length, pcre2_general_context *gcontext)`
    ///
    /// `pcre2_serialize_decode` over the `length` bytes at `bytes`, which
    /// may come from anywhere (ABI-035): nothing outside them is read. A
    /// stream shorter than its header, or whose header declares more than
    /// `length` bytes, is `PCRE2_ERROR_BADSERIALIZEDDATA`; bytes after the
    /// declared length are ignored. A `length` above `PTRDIFF_MAX` is
    /// `PCRE2_ERROR_BADDATA`. Otherwise as `pcre2_serialize_decode`.
    ///
    /// # Safety
    ///
    /// `codes` is NULL or has room for `number_of_codes` pointers; `bytes` is
    /// NULL or points to `length` readable bytes; `gcontext` is NULL or a
    /// live general context.
    fn serialize_decode_n [
        cg_pcre2_serialize_decode_n_8,
        cg_pcre2_serialize_decode_n_16,
        cg_pcre2_serialize_decode_n_32
    ] (
        codes: *mut *mut Code<U>,
        number_of_codes: i32,
        bytes: *const u8,
        length: Pcre2Size,
        gcontext: *mut GeneralContext<U>,
    ) -> i32;

    /// `int32_t pcre2_serialize_get_number_of_codes(const uint8_t *bytes)`
    ///
    /// The stream's code count, or `PCRE2_ERROR_NULL`,
    /// `PCRE2_ERROR_BADMAGIC` (any libpcre2 stream), `PCRE2_ERROR_BADMODE`
    /// (another format version or width) or `PCRE2_ERROR_BADSERIALIZEDDATA`
    /// (a count outside `1..=INT32_MAX`). Only the header is read.
    ///
    /// # Safety
    ///
    /// As for `bytes` in `pcre2_serialize_decode`.
    fn serialize_get_number_of_codes [
        pcre2_serialize_get_number_of_codes_8,
        pcre2_serialize_get_number_of_codes_16,
        pcre2_serialize_get_number_of_codes_32
    ] (bytes: *const u8) -> i32;

    /// `void pcre2_serialize_free(uint8_t *bytes)`
    ///
    /// Returns a stream from `pcre2_serialize_encode` of the same width to
    /// the allocator it came from. NULL is accepted, as upstream; a pointer
    /// whose header has no stream magic word of the width (already freed,
    /// or from another width's encoder) is ignored.
    ///
    /// # Safety
    ///
    /// `bytes` is NULL or a stream from `pcre2_serialize_encode`, not used
    /// again.
    fn serialize_free [pcre2_serialize_free_8, pcre2_serialize_free_16, pcre2_serialize_free_32]
        (bytes: *mut u8);
}

#[cfg(test)]
#[allow(clippy::multiple_unsafe_ops_per_block)]
mod tests;

// Kani harnesses for this file's seams (`make kani`); never part of a
// build.
#[cfg(kani)]
#[path = "kani/serialize.rs"]
mod kani_proofs;
